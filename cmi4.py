#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Programa en python
CMI-4: Cifrado Modelo Inteligente modulo 4
Aplicacion: arquitectura cliente-servidor de mensajeria instantanea.
Autor academico: Pablo Giaccomo Paredes Zegarra

Uso principal:
  python cmi4_cliente_servidor.py demo
  python cmi4_cliente_servidor.py benchmark --iterations 1000
  python cmi4_cliente_servidor.py ranges --iterations 1000
  python cmi4_cliente_servidor.py integrity
  python cmi4_cliente_servidor.py server --key UCSM2026-CMI4
  python cmi4_cliente_servidor.py client --key UCSM2026-CMI4 --from Pablo --to Receptor --message "Hola, este mensaje se cifra con CMI-4"

Nota academica: CMI-4 es un algoritmo experimental para fines de investigacion/curso.
No debe considerarse sustituto de algoritmos criptograficos estandarizados como AES-GCM.
"""

import argparse
import base64
import hashlib
import hmac
import json
import math
import os
import socket
import statistics
import struct
import sys
import time
from dataclasses import dataclass
from typing import Dict, List, Tuple, Optional, Any

ALG_NAME = "CMI-4"
VERSION = 2
BLOCK_MIN = 16
DEFAULT_HOST = "127.0.0.1"
DEFAULT_PORT = 5050
DEFAULT_KEY = "UCSM2026-CMI4"

# ---------------------------------------------------------------------------
# Utilidades binarias
# ---------------------------------------------------------------------------

def b64e(data: bytes) -> str:
    return base64.b64encode(data).decode("ascii")


def b64d(data: str) -> bytes:
    return base64.b64decode(data.encode("ascii"))


def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def hmac_sha256(key: bytes, data: bytes) -> bytes:
    return hmac.new(key, data, hashlib.sha256).digest()


def kdf(passphrase: str, nonce: bytes, label: bytes, length: int = 32) -> bytes:
    """Derivacion ligera deterministica para claves internas del prototipo."""
    seed = passphrase.encode("utf-8") + b"|" + nonce + b"|" + label
    out = b""
    counter = 0
    while len(out) < length:
        out += sha256(seed + counter.to_bytes(4, "big"))
        counter += 1
    return out[:length]


def stream_bytes(key: bytes, nonce: bytes, label: bytes, length: int) -> bytes:
    """Genera flujo pseudoaleatorio deterministico con SHA-256 en contador."""
    out = b""
    counter = 0
    while len(out) < length:
        out += sha256(key + nonce + label + counter.to_bytes(4, "big"))
        counter += 1
    return out[:length]


def xor_bytes(a: bytes, b: bytes) -> bytes:
    return bytes(x ^ y for x, y in zip(a, b))


def rotl8(x: int, r: int) -> int:
    r &= 7
    return ((x << r) & 0xFF) | (x >> (8 - r))


def rotr8(x: int, r: int) -> int:
    r &= 7
    return (x >> r) | ((x << (8 - r)) & 0xFF)


def mod_inverse_256(a: int) -> int:
    """Inverso modular para a impar respecto a 256."""
    # brute force pequeno y seguro para modulo 256
    for x in range(1, 256, 2):
        if (a * x) % 256 == 1:
            return x
    raise ValueError("No existe inverso modular")

# ---------------------------------------------------------------------------
# CMI-4: analisis inteligente y cubetas
# ---------------------------------------------------------------------------

def choose_bucket(byte_len: int) -> int:
    """Cubeta del texto cifrado: oculta longitud exacta y evita revelar bytes exactos."""
    if byte_len <= 0:
        return BLOCK_MIN
    if byte_len <= 16:
        return 16
    if byte_len <= 32:
        return 32
    if byte_len <= 64:
        return 64
    if byte_len <= 128:
        return 128
    if byte_len <= 256:
        return 256
    if byte_len <= 512:
        return 512
    if byte_len <= 1024:
        return 1024
    if byte_len <= 2048:
        return 2048
    if byte_len <= 4096:
        return 4096
    # Para textos muy grandes: multiplos de 1024 para controlar sobrecarga.
    return int(math.ceil(byte_len / 1024.0) * 1024)


def choose_meta_bucket(cipher_bucket: int) -> int:
    """Metadatos cifrados variables. No revelan longitud exacta, solo tamano de metadatos."""
    if cipher_bucket <= 32:
        return 32
    if cipher_bucket <= 128:
        return 64
    if cipher_bucket <= 512:
        return 128
    return 256


def analyze_message(text: str, key_material: bytes, nonce: bytes) -> Dict[str, int]:
    data = text.encode("utf-8")
    char_len = len(text)
    byte_len = len(data)
    bucket = choose_bucket(byte_len)
    padding = bucket - byte_len

    has_digit = int(any(ch.isdigit() for ch in text))
    has_space = int(any(ch.isspace() for ch in text))
    has_symbol = int(any((not ch.isalnum()) and (not ch.isspace()) for ch in text))
    has_unicode = int(any(ord(ch) > 127 for ch in text))

    if byte_len == 0:
        entropy_level = 0
    else:
        unique_ratio = len(set(data)) / max(byte_len, 1)
        if unique_ratio < 0.35:
            entropy_level = 0
        elif unique_ratio < 0.70:
            entropy_level = 1
        else:
            entropy_level = 2

    pattern_score = (
        has_digit * 3 + has_space * 5 + has_symbol * 7 + has_unicode * 11 + entropy_level * 13
    )
    first_byte = data[0] if data else 0
    last_byte = data[-1] if data else 0
    key_mod = key_material[0] ^ key_material[7] ^ nonce[0] ^ nonce[-1]

    # Seleccion inteligente modulo 4.
    mode = (char_len + byte_len + bucket + padding + pattern_score + first_byte + last_byte + key_mod) % 4

    return {
        "char_len": char_len,
        "byte_len": byte_len,
        "bucket": bucket,
        "padding": padding,
        "has_digit": has_digit,
        "has_space": has_space,
        "has_symbol": has_symbol,
        "has_unicode": has_unicode,
        "entropy_level": entropy_level,
        "pattern_score": pattern_score,
        "mode": mode,
    }

# ---------------------------------------------------------------------------
# Metadatos secretos
# ---------------------------------------------------------------------------

META_MAGIC = b"CM4M"


def pack_metadata(info: Dict[str, int], meta_bucket: int) -> bytes:
    """Metadatos compactos binarios antes de cifrar.

    Estructura base:
      magic 4B, version 1B, mode 1B, char_len 4B, byte_len 4B,
      bucket 4B, padding 4B, flags 1B, entropy 1B, pattern 2B, checksum 4B
    """
    flags = (
        (info["has_digit"] << 0)
        | (info["has_space"] << 1)
        | (info["has_symbol"] << 2)
        | (info["has_unicode"] << 3)
    )
    base = struct.pack(
        "!4sBBIIII B B H",
        META_MAGIC,
        VERSION,
        int(info["mode"]),
        int(info["char_len"]),
        int(info["byte_len"]),
        int(info["bucket"]),
        int(info["padding"]),
        int(flags),
        int(info["entropy_level"]),
        int(info["pattern_score"] & 0xFFFF),
    )
    checksum = sha256(base)[:4]
    packed = base + checksum
    if len(packed) > meta_bucket:
        raise ValueError("La cubeta de metadatos es insuficiente")
    return packed + os.urandom(meta_bucket - len(packed))


def unpack_metadata(raw: bytes) -> Dict[str, int]:
    min_len = struct.calcsize("!4sBBIIII B B H") + 4
    if len(raw) < min_len:
        raise ValueError("Metadatos invalidos: tamano insuficiente")

    base_len = struct.calcsize("!4sBBIIII B B H")
    base = raw[:base_len]
    checksum = raw[base_len:base_len + 4]
    if sha256(base)[:4] != checksum:
        raise ValueError("Metadatos invalidos: checksum interno incorrecto")

    magic, version, mode, char_len, byte_len, bucket, padding, flags, entropy_level, pattern_score = struct.unpack(
        "!4sBBIIII B B H", base
    )
    if magic != META_MAGIC or version != VERSION:
        raise ValueError("Metadatos invalidos: version o firma no reconocida")

    return {
        "mode": mode,
        "char_len": char_len,
        "byte_len": byte_len,
        "bucket": bucket,
        "padding": padding,
        "has_digit": (flags >> 0) & 1,
        "has_space": (flags >> 1) & 1,
        "has_symbol": (flags >> 2) & 1,
        "has_unicode": (flags >> 3) & 1,
        "entropy_level": entropy_level,
        "pattern_score": pattern_score,
    }


def encrypt_metadata(passphrase: str, nonce: bytes, metadata_plain: bytes) -> bytes:
    meta_key = kdf(passphrase, nonce, b"CMI4-META", 32)
    stream = stream_bytes(meta_key, nonce, b"META-STREAM", len(metadata_plain))
    return xor_bytes(metadata_plain, stream)


def decrypt_metadata(passphrase: str, nonce: bytes, metadata_cipher: bytes) -> Dict[str, int]:
    meta_key = kdf(passphrase, nonce, b"CMI4-META", 32)
    stream = stream_bytes(meta_key, nonce, b"META-STREAM", len(metadata_cipher))
    raw = xor_bytes(metadata_cipher, stream)
    return unpack_metadata(raw)

# ---------------------------------------------------------------------------
# Nucleo CMI-4
# ---------------------------------------------------------------------------

MODE_ORDERS = {
    0: ("xor", "sbox", "rot", "perm", "diff"),
    1: ("sbox", "xor", "diff", "perm", "rot"),
    2: ("perm", "xor", "rot", "sbox", "diff"),
    3: ("rot", "diff", "sbox", "xor", "perm"),
}

@dataclass
class RoundParams:
    xor_key: bytes
    sbox: bytes
    inv_sbox: bytes
    perm: List[int]
    inv_perm: List[int]
    rot_shift: int
    diff_key: bytes
    diff_iv: int


def make_permutation(length: int, seed: bytes) -> Tuple[List[int], List[int]]:
    values = []
    counter = 0
    while len(values) < length:
        digest = sha256(seed + counter.to_bytes(4, "big"))
        values.extend(digest)
        counter += 1
    # Ordena indices por valor pseudoaleatorio + indice para estabilidad.
    perm = [i for i, _ in sorted(enumerate(values[:length]), key=lambda x: (x[1], x[0]))]
    inv = [0] * length
    for new_pos, old_pos in enumerate(perm):
        inv[old_pos] = new_pos
    return perm, inv


def make_sbox(seed: bytes) -> Tuple[bytes, bytes]:
    a = (seed[0] | 1)  # impar para ser invertible mod 256
    b = seed[1]
    inv_a = mod_inverse_256(a)
    sbox = bytes(((a * x + b) & 0xFF) for x in range(256))
    inv = bytearray(256)
    for y in range(256):
        x = (inv_a * ((y - b) & 0xFF)) & 0xFF
        inv[y] = x
    return sbox, bytes(inv)


def build_rounds(passphrase: str, nonce: bytes, bucket: int, mode: int) -> List[RoundParams]:
    master = kdf(passphrase, nonce, b"CMI4-MASTER" + bytes([mode]), 32)
    rounds = []
    for r in range(4):
        label = b"ROUND" + bytes([r, mode])
        seed = sha256(master + nonce + label)
        xor_key = stream_bytes(master, nonce, b"XOR" + label, bucket)
        diff_key = stream_bytes(master, nonce, b"DIFF" + label, bucket)
        sbox, inv_sbox = make_sbox(seed)
        perm, inv_perm = make_permutation(bucket, seed + b"PERM")
        rot_shift = (seed[2] % 7) + 1
        diff_iv = seed[3]
        rounds.append(RoundParams(xor_key, sbox, inv_sbox, perm, inv_perm, rot_shift, diff_key, diff_iv))
    return rounds


def op_xor(data: bytes, rp: RoundParams) -> bytes:
    return bytes(x ^ k for x, k in zip(data, rp.xor_key))


def op_sbox(data: bytes, rp: RoundParams) -> bytes:
    return data.translate(rp.sbox)


def op_inv_sbox(data: bytes, rp: RoundParams) -> bytes:
    return data.translate(rp.inv_sbox)


def op_rot(data: bytes, rp: RoundParams) -> bytes:
    r = rp.rot_shift
    return bytes(rotl8(x, r) for x in data)


def op_inv_rot(data: bytes, rp: RoundParams) -> bytes:
    r = rp.rot_shift
    return bytes(rotr8(x, r) for x in data)


def op_perm(data: bytes, rp: RoundParams) -> bytes:
    return bytes(data[i] for i in rp.perm)


def op_inv_perm(data: bytes, rp: RoundParams) -> bytes:
    out = bytearray(len(data))
    for old_pos, new_pos in enumerate(rp.inv_perm):
        out[old_pos] = data[new_pos]
    return bytes(out)


def op_diff(data: bytes, rp: RoundParams) -> bytes:
    out = bytearray(len(data))
    prev = rp.diff_iv
    for i, x in enumerate(data):
        y = x ^ prev ^ rp.diff_key[i]
        out[i] = y
        prev = y
    return bytes(out)


def op_inv_diff(data: bytes, rp: RoundParams) -> bytes:
    out = bytearray(len(data))
    prev = rp.diff_iv
    for i, y in enumerate(data):
        x = y ^ prev ^ rp.diff_key[i]
        out[i] = x
        prev = y
    return bytes(out)


def apply_forward(data: bytes, rp: RoundParams, op_name: str) -> bytes:
    if op_name == "xor":
        return op_xor(data, rp)
    if op_name == "sbox":
        return op_sbox(data, rp)
    if op_name == "rot":
        return op_rot(data, rp)
    if op_name == "perm":
        return op_perm(data, rp)
    if op_name == "diff":
        return op_diff(data, rp)
    raise ValueError(f"Operacion no reconocida: {op_name}")


def apply_inverse(data: bytes, rp: RoundParams, op_name: str) -> bytes:
    if op_name == "xor":
        return op_xor(data, rp)  # XOR es su propio inverso
    if op_name == "sbox":
        return op_inv_sbox(data, rp)
    if op_name == "rot":
        return op_inv_rot(data, rp)
    if op_name == "perm":
        return op_inv_perm(data, rp)
    if op_name == "diff":
        return op_inv_diff(data, rp)
    raise ValueError(f"Operacion no reconocida: {op_name}")


def cmi4_core_encrypt(padded_plain: bytes, passphrase: str, nonce: bytes, mode: int) -> bytes:
    bucket = len(padded_plain)
    data = padded_plain
    rounds = build_rounds(passphrase, nonce, bucket, mode)
    order = MODE_ORDERS[mode]
    for rp in rounds:
        for op_name in order:
            data = apply_forward(data, rp, op_name)
    return data


def cmi4_core_decrypt(ciphertext: bytes, passphrase: str, nonce: bytes, mode: int) -> bytes:
    bucket = len(ciphertext)
    data = ciphertext
    rounds = build_rounds(passphrase, nonce, bucket, mode)
    order = MODE_ORDERS[mode]
    for rp in reversed(rounds):
        for op_name in reversed(order):
            data = apply_inverse(data, rp, op_name)
    return data

# ---------------------------------------------------------------------------
# API de cifrado/descifrado CMI-4
# ---------------------------------------------------------------------------

def make_auth_data(packet: Dict[str, Any]) -> bytes:
    visible = {
        "alg": packet["alg"],
        "version": packet["version"],
        "nonce": packet["nonce"],
        "meta": packet["meta"],
        "ciphertext": packet["ciphertext"],
    }
    return json.dumps(visible, sort_keys=True, separators=(",", ":")).encode("utf-8")


def encrypt_message(message: str, passphrase: str = DEFAULT_KEY, sender: str = "Pablo", receiver: str = "Receptor", nonce: Optional[bytes] = None) -> Dict[str, Any]:
    if nonce is None:
        nonce = os.urandom(16)
    key_material = kdf(passphrase, nonce, b"CMI4-ANALYSIS", 32)
    info = analyze_message(message, key_material, nonce)

    plain = message.encode("utf-8")
    bucket = info["bucket"]
    padding = info["padding"]
    padded = plain + os.urandom(padding)

    meta_bucket = choose_meta_bucket(bucket)
    metadata_plain = pack_metadata(info, meta_bucket)
    metadata_cipher = encrypt_metadata(passphrase, nonce, metadata_plain)
    ciphertext = cmi4_core_encrypt(padded, passphrase, nonce, info["mode"])

    packet = {
        "alg": ALG_NAME,
        "version": VERSION,
        "from": sender,
        "to": receiver,
        "nonce": b64e(nonce),
        "meta": b64e(metadata_cipher),
        "ciphertext": b64e(ciphertext),
    }
    auth_key = kdf(passphrase, nonce, b"CMI4-HMAC", 32)
    packet["hmac"] = b64e(hmac_sha256(auth_key, make_auth_data(packet)))
    return packet


def decrypt_packet(packet: Dict[str, Any], passphrase: str = DEFAULT_KEY) -> Tuple[str, Dict[str, int]]:
    if packet.get("alg") != ALG_NAME:
        raise ValueError("Algoritmo no soportado")
    nonce = b64d(packet["nonce"])
    auth_key = kdf(passphrase, nonce, b"CMI4-HMAC", 32)
    expected = hmac_sha256(auth_key, make_auth_data(packet))
    received = b64d(packet["hmac"])
    if not hmac.compare_digest(expected, received):
        raise ValueError("Error de integridad: el paquete fue alterado o la clave es incorrecta")

    metadata_cipher = b64d(packet["meta"])
    metadata = decrypt_metadata(passphrase, nonce, metadata_cipher)
    ciphertext = b64d(packet["ciphertext"])

    if len(ciphertext) != metadata["bucket"]:
        raise ValueError("Error de integridad estructural: cubeta y ciphertext no coinciden")

    padded_plain = cmi4_core_decrypt(ciphertext, passphrase, nonce, metadata["mode"])
    byte_len = metadata["byte_len"]
    if byte_len > len(padded_plain):
        raise ValueError("Error de metadatos: longitud invalida")
    plain = padded_plain[:byte_len]
    text = plain.decode("utf-8")
    if len(text) != metadata["char_len"]:
        raise ValueError("Error de metadatos: cantidad de caracteres no coincide")
    return text, metadata

# ---------------------------------------------------------------------------
# Cifrados comparativos clasicos y AES-GCM opcional
# ---------------------------------------------------------------------------

def caesar_encrypt(text: str, shift: int = 3) -> str:
    out = []
    for ch in text:
        o = ord(ch)
        if 32 <= o <= 126:
            out.append(chr(((o - 32 + shift) % 95) + 32))
        else:
            out.append(ch)
    return "".join(out)


def caesar_decrypt(text: str, shift: int = 3) -> str:
    return caesar_encrypt(text, -shift)


def vigenere_encrypt(text: str, key: str = DEFAULT_KEY) -> str:
    kb = key.encode("utf-8")
    data = text.encode("utf-8")
    enc = bytes((b + kb[i % len(kb)]) % 256 for i, b in enumerate(data))
    return b64e(enc)


def vigenere_decrypt(token: str, key: str = DEFAULT_KEY) -> str:
    kb = key.encode("utf-8")
    data = b64d(token)
    dec = bytes((b - kb[i % len(kb)]) % 256 for i, b in enumerate(data))
    return dec.decode("utf-8")


def aes_gcm_encrypt(text: str, key_text: str = DEFAULT_KEY) -> Optional[bytes]:
    try:
        from Crypto.Cipher import AES  # type: ignore
    except Exception:
        return None
    key = sha256(key_text.encode("utf-8"))
    nonce = os.urandom(12)
    cipher = AES.new(key, AES.MODE_GCM, nonce=nonce)
    ciphertext, tag = cipher.encrypt_and_digest(text.encode("utf-8"))
    return nonce + ciphertext + tag


def aes_gcm_decrypt(blob: bytes, key_text: str = DEFAULT_KEY) -> str:
    from Crypto.Cipher import AES  # type: ignore
    key = sha256(key_text.encode("utf-8"))
    nonce = blob[:12]
    tag = blob[-16:]
    ciphertext = blob[12:-16]
    cipher = AES.new(key, AES.MODE_GCM, nonce=nonce)
    return cipher.decrypt_and_verify(ciphertext, tag).decode("utf-8")

# ---------------------------------------------------------------------------
# Metricas
# ---------------------------------------------------------------------------

def hamming_bits(a: bytes, b: bytes) -> int:
    max_len = max(len(a), len(b))
    aa = a.ljust(max_len, b"\x00")
    bb = b.ljust(max_len, b"\x00")
    return sum((x ^ y).bit_count() for x, y in zip(aa, bb))


def avalanche_cmi4(text: str, key: str) -> float:
    if not text:
        return 0.0
    # Mismo nonce para aislar efecto del mensaje, no del nonce.
    nonce = b"\x01CMI4-FIXED-NON"[:16].ljust(16, b"\x00")
    altered = ("X" + text[1:]) if text[0] != "X" else ("Y" + text[1:])
    p1 = encrypt_message(text, key, nonce=nonce)
    p2 = encrypt_message(altered, key, nonce=nonce)
    c1 = b64d(p1["ciphertext"])
    c2 = b64d(p2["ciphertext"])
    total_bits = max(len(c1), len(c2)) * 8
    return (hamming_bits(c1, c2) / total_bits) * 100 if total_bits else 0.0


def now_ms() -> float:
    return time.perf_counter() * 1000.0


def avg_time_ms(fn, iterations: int) -> float:
    start = now_ms()
    for _ in range(iterations):
        fn()
    end = now_ms()
    return (end - start) / iterations

# ---------------------------------------------------------------------------
# Comandos experimentales
# ---------------------------------------------------------------------------

TEST_MESSAGES = [
    ("M1", "A"),
    ("M2", "Hola"),
    ("M3", "Hola Pablo, prueba CMI-4."),
    ("M4", "Mensaje operativo cliente-servidor con CMI-4."),
    ("M5", "Arquitectura cliente-servidor de mensajeria instantanea con metadatos cifrados y validacion HMAC."),
]


def demo(key: str) -> None:
    print("\nDEMO CMI-4 - CLIENTE/SERVIDOR PROPIO")
    print("=" * 90)
    msg = "Hola Pablo, este mensaje viaja cifrado con CMI-4 en una arquitectura cliente-servidor."
    packet = encrypt_message(msg, key, sender="Pablo", receiver="Receptor")
    recovered, meta = decrypt_packet(packet, key)
    print(f"Mensaje original : {msg}")
    print(f"Texto cifrado    : {packet['ciphertext']}")
    print(f"Nonce            : {packet['nonce']}")
    print(f"Meta cifrada     : {len(b64d(packet['meta']))} bytes")
    print(f"HMAC-SHA256      : {packet['hmac']}")
    print(f"Modo recuperado  : {meta['mode']}")
    print(f"Cubeta           : {meta['bucket']} bytes")
    print(f"Caracteres reales: {meta['char_len']} (solo se conocen tras descifrar metadatos)")
    print(f"Texto recuperado : {recovered}")
    print("=" * 90)
    print("Prueba de alteracion:")
    tampered = dict(packet)
    c = bytearray(b64d(tampered["ciphertext"]))
    c[0] ^= 1
    tampered["ciphertext"] = b64e(bytes(c))
    try:
        decrypt_packet(tampered, key)
        print("ERROR: no se detecto la alteracion")
    except Exception as exc:
        print(f"Alteracion detectada correctamente: {exc}")


def benchmark(key: str, iterations: int) -> None:
    print("\nRESULTADOS EXPERIMENTALES - CMI-4 EN ARQUITECTURA CLIENTE-SERVIDOR")
    print(f"Repeticiones por prueba: {iterations}")
    print("=" * 176)
    header = (
        f"{'Msg':<5}{'Algoritmo':<22}{'Orig B':>8}{'Cifrado ms':>14}{'Descifrado ms':>15}"
        f"{'Bytes cif.':>12}{'Meta cif.':>11}{'Total env.':>12}{'Sobrec.':>10}{'Ratio':>8}"
        f"{'Integridad':>12}{'Avalancha':>12}{'Modo':>7}{'Cubeta':>9}"
    )
    print(header)
    print("-" * 176)

    for msg_id, text in TEST_MESSAGES:
        original_bytes = len(text.encode("utf-8"))

        # Cesar
        ce = caesar_encrypt(text)
        enc_ms = avg_time_ms(lambda: caesar_encrypt(text), iterations)
        dec_ms = avg_time_ms(lambda: caesar_decrypt(ce), iterations)
        print(f"{msg_id:<5}{'Cesar':<22}{original_bytes:>8}{enc_ms:>14.6f}{dec_ms:>15.6f}"
              f"{len(ce.encode('utf-8')):>12}{'N/A':>11}{len(ce.encode('utf-8')):>12}"
              f"{len(ce.encode('utf-8')) - original_bytes:>10}{(len(ce.encode('utf-8'))/max(original_bytes,1)):>8.2f}"
              f"{'No':>12}{'Bajo':>12}{'-':>7}{'-':>9}")

        # Vigenere
        ve = vigenere_encrypt(text, key)
        vbytes = len(b64d(ve))
        enc_ms = avg_time_ms(lambda: vigenere_encrypt(text, key), iterations)
        dec_ms = avg_time_ms(lambda: vigenere_decrypt(ve, key), iterations)
        print(f"{msg_id:<5}{'Vigenere':<22}{original_bytes:>8}{enc_ms:>14.6f}{dec_ms:>15.6f}"
              f"{vbytes:>12}{'N/A':>11}{vbytes:>12}{vbytes-original_bytes:>10}{(vbytes/max(original_bytes,1)):>8.2f}"
              f"{'No':>12}{'Medio':>12}{'-':>7}{'-':>9}")

        # CMI-4
        sample = encrypt_message(text, key)
        rec, meta = decrypt_packet(sample, key)
        assert rec == text
        cbytes = len(b64d(sample["ciphertext"]))
        mbytes = len(b64d(sample["meta"]))
        hbytes = len(b64d(sample["hmac"]))
        nbytes = len(b64d(sample["nonce"]))
        total = cbytes + mbytes + hbytes + nbytes
        enc_ms = avg_time_ms(lambda: encrypt_message(text, key), iterations)
        # Para descifrar se usan paquetes ya generados; evita medir siempre el mismo objeto si se quisiera.
        packets = [encrypt_message(text, key) for _ in range(min(50, max(1, iterations // 20)))]
        idx = 0
        def dec_loop():
            nonlocal idx
            decrypt_packet(packets[idx % len(packets)], key)
            idx += 1
        dec_ms = avg_time_ms(dec_loop, iterations)
        av = avalanche_cmi4(text, key)
        print(f"{msg_id:<5}{'CMI-4 Optimizado':<22}{original_bytes:>8}{enc_ms:>14.6f}{dec_ms:>15.6f}"
              f"{cbytes:>12}{mbytes:>11}{total:>12}{total-original_bytes:>10}{(total/max(original_bytes,1)):>8.2f}"
              f"{'Si':>12}{(f'{av:.2f}%'):>12}{meta['mode']:>7}{meta['bucket']:>9}")

        # AES-GCM opcional
        aes_blob = aes_gcm_encrypt(text, key)
        if aes_blob is None:
            print(f"{msg_id:<5}{'AES-GCM':<22}{original_bytes:>8}{'N/D':>14}{'N/D':>15}"
                  f"{'N/D':>12}{'N/A':>11}{'N/D':>12}{'N/D':>10}{'N/D':>8}"
                  f"{'Si':>12}{'Alto':>12}{'-':>7}{'-':>9}")
        else:
            enc_ms = avg_time_ms(lambda: aes_gcm_encrypt(text, key), iterations)
            aes_samples = [aes_gcm_encrypt(text, key) for _ in range(min(50, max(1, iterations // 20)))]
            aes_samples = [x for x in aes_samples if x is not None]
            idx2 = 0
            def aes_dec_loop():
                nonlocal idx2
                aes_gcm_decrypt(aes_samples[idx2 % len(aes_samples)], key)
                idx2 += 1
            dec_ms = avg_time_ms(aes_dec_loop, iterations)
            total_aes = len(aes_blob)
            print(f"{msg_id:<5}{'AES-GCM':<22}{original_bytes:>8}{enc_ms:>14.6f}{dec_ms:>15.6f}"
                  f"{len(aes_blob):>12}{'N/A':>11}{total_aes:>12}{total_aes-original_bytes:>10}{(total_aes/max(original_bytes,1)):>8.2f}"
                  f"{'Si':>12}{'Alto':>12}{'-':>7}{'-':>9}")
    print("=" * 176)
    print("Nota: Total env. = nonce + metadatos cifrados + ciphertext + HMAC en bytes binarios.")
    print("CMI-4 oculta longitud exacta dentro de metadatos cifrados; lo visible es la cubeta aproximada por tamano del ciphertext.")


def ranges(key: str, iterations: int) -> None:
    lengths = [1, 2, 4, 8, 15, 16, 17, 24, 31, 32, 33, 48, 63, 64, 65, 96, 127, 128, 129, 192, 255, 256, 257, 384, 511, 512]
    print("\nPRUEBA DE RANGOS Y CUBETAS - CMI-4")
    print(f"Repeticiones por longitud: {iterations}")
    print("=" * 138)
    print(f"{'Len B':>7}{'Cubeta':>9}{'Meta':>8}{'Total env.':>12}{'Sobrec.':>10}{'Ratio':>8}{'Cifrado ms':>14}{'Descifrado ms':>15}{'Modo':>7}{'Avalancha':>12}")
    print("-" * 138)
    for n in lengths:
        text = ("A" * n)
        sample = encrypt_message(text, key)
        recovered, meta = decrypt_packet(sample, key)
        assert recovered == text
        cbytes = len(b64d(sample["ciphertext"]))
        mbytes = len(b64d(sample["meta"]))
        hbytes = len(b64d(sample["hmac"]))
        nbytes = len(b64d(sample["nonce"]))
        total = cbytes + mbytes + hbytes + nbytes
        enc_ms = avg_time_ms(lambda: encrypt_message(text, key), iterations)
        packets = [encrypt_message(text, key) for _ in range(min(30, max(1, iterations // 25)))]
        idx = 0
        def dec_loop():
            nonlocal idx
            decrypt_packet(packets[idx % len(packets)], key)
            idx += 1
        dec_ms = avg_time_ms(dec_loop, iterations)
        av = avalanche_cmi4(text, key)
        print(f"{n:>7}{meta['bucket']:>9}{mbytes:>8}{total:>12}{total-n:>10}{(total/max(n,1)):>8.2f}{enc_ms:>14.6f}{dec_ms:>15.6f}{meta['mode']:>7}{(f'{av:.2f}%'):>12}")
    print("=" * 138)
    print("Interpretacion: la longitud exacta no viaja visible; se protege internamente en metadatos cifrados.")
    print("La cubeta muestra el rango aproximado necesario para transportar el ciphertext.")


def integrity_test(key: str) -> None:
    print("\nPRUEBA DE INTEGRIDAD - CMI-4")
    print("=" * 80)
    packet = encrypt_message("Mensaje de prueba para validar alteraciones.", key)
    tests = []
    for field in ["nonce", "meta", "ciphertext", "hmac"]:
        tampered = dict(packet)
        raw = bytearray(b64d(tampered[field]))
        raw[0] ^= 1
        tampered[field] = b64e(bytes(raw))
        tests.append((field, tampered))

    for field, tampered in tests:
        try:
            decrypt_packet(tampered, key)
            print(f"{field:<12}: ERROR, alteracion no detectada")
        except Exception as exc:
            print(f"{field:<12}: alteracion detectada correctamente ({exc})")
    print("=" * 80)

# ---------------------------------------------------------------------------
# Cliente-servidor
# ---------------------------------------------------------------------------

def send_packet(sock: socket.socket, packet: Dict[str, Any]) -> None:
    data = json.dumps(packet, separators=(",", ":")).encode("utf-8")
    sock.sendall(struct.pack("!I", len(data)) + data)


def recv_exact(sock: socket.socket, n: int) -> bytes:
    buf = b""
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise ConnectionError("Conexion cerrada")
        buf += chunk
    return buf


def recv_packet(sock: socket.socket) -> Dict[str, Any]:
    header = recv_exact(sock, 4)
    length = struct.unpack("!I", header)[0]
    data = recv_exact(sock, length)
    return json.loads(data.decode("utf-8"))


def run_server(host: str, port: int, key: str) -> None:
    print(f"[SERVIDOR] Arquitectura cliente-servidor escuchando en {host}:{port}")
    print("[SERVIDOR] Esperando paquetes cifrados con CMI-4...")
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as srv:
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind((host, port))
        srv.listen(5)
        while True:
            conn, addr = srv.accept()
            with conn:
                try:
                    packet = recv_packet(conn)
                    text, meta = decrypt_packet(packet, key)
                    cbytes = len(b64d(packet["ciphertext"]))
                    mbytes = len(b64d(packet["meta"]))
                    total = cbytes + mbytes + len(b64d(packet["nonce"])) + len(b64d(packet["hmac"]))
                    print("\n[MENSAJE RECIBIDO]")
                    print(f"Cliente remoto : {addr[0]}:{addr[1]}")
                    print(f"Desde          : {packet.get('from', '-')}")
                    print(f"Para           : {packet.get('to', '-')}")
                    print(f"Algoritmo      : {packet.get('alg', '-')}")
                    print(f"Ciphertext B   : {cbytes}")
                    print(f"Metadata B     : {mbytes}")
                    print(f"Total enviado  : {total} bytes binarios aprox.")
                    print(f"Modo recuperado: {meta['mode']}")
                    print(f"Cubeta         : {meta['bucket']}")
                    print(f"Caracteres     : {meta['char_len']} (recuperados tras descifrar metadatos)")
                    print(f"Texto          : {text}")
                    print("-" * 80)
                    response = {"status": "OK", "message": "Paquete CMI-4 recibido, verificado y descifrado"}
                except Exception as exc:
                    print(f"[SERVIDOR] Error: {exc}")
                    response = {"status": "ERROR", "message": str(exc)}
                send_packet(conn, response)


def run_client(host: str, port: int, key: str, sender: str, receiver: str, message: str) -> None:
    packet = encrypt_message(message, key, sender=sender, receiver=receiver)
    cbytes = len(b64d(packet["ciphertext"]))
    mbytes = len(b64d(packet["meta"]))
    total = cbytes + mbytes + len(b64d(packet["nonce"])) + len(b64d(packet["hmac"]))
    print("[CLIENTE] Paquete CMI-4 generado")
    print(f"Desde         : {sender}")
    print(f"Para          : {receiver}")
    print(f"Ciphertext B  : {cbytes}")
    print(f"Metadata B    : {mbytes}")
    print(f"Total enviado : {total} bytes binarios aprox.")
    print(f"Ciphertext    : {packet['ciphertext']}")
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.connect((host, port))
        send_packet(sock, packet)
        response = recv_packet(sock)
    print(f"[CLIENTE] Respuesta servidor: {response.get('status')} - {response.get('message')}")

# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="CMI-4 aplicado a arquitectura cliente-servidor de mensajeria instantanea")
    parser.add_argument("command", choices=["demo", "benchmark", "ranges", "integrity", "server", "client"], help="Comando a ejecutar")
    parser.add_argument("--key", default=DEFAULT_KEY, help="Clave compartida")
    parser.add_argument("--host", default=DEFAULT_HOST, help="Host del servidor")
    parser.add_argument("--port", type=int, default=DEFAULT_PORT, help="Puerto del servidor")
    parser.add_argument("--iterations", type=int, default=1000, help="Repeticiones para benchmark/ranges")
    parser.add_argument("--from", dest="sender", default="Pablo", help="Nombre del emisor")
    parser.add_argument("--to", dest="receiver", default="Receptor", help="Nombre del receptor")
    parser.add_argument("--message", default="Hola, este mensaje se cifra con CMI-4.", help="Mensaje a enviar")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if args.command == "demo":
        demo(args.key)
    elif args.command == "benchmark":
        benchmark(args.key, max(1, args.iterations))
    elif args.command == "ranges":
        ranges(args.key, max(1, args.iterations))
    elif args.command == "integrity":
        integrity_test(args.key)
    elif args.command == "server":
        run_server(args.host, args.port, args.key)
    elif args.command == "client":
        run_client(args.host, args.port, args.key, args.sender, args.receiver, args.message)


if __name__ == "__main__":
    main()


