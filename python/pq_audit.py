#!/usr/bin/env python3
"""NIST FIPS 204 (ML-DSA) & Hybrid PQ E2EE Handshake reference implementation and audit CLI."""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass, field
from typing import Dict, List, Set, Tuple

Q: int = 8380417
D_BITS: int = 13
N_DIM: int = 256
ZETA: int = 1753
INV_ZETA: int = 731434
INV_256: int = 8347681
INV_2: int = 4190209


@dataclass(frozen=True)
class MLDSAParams:
    name: str
    k: int
    l: int
    eta: int
    tau: int
    beta: int
    gamma1: int
    gamma2: int
    omega: int


MLDSA44 = MLDSAParams("ML-DSA-44", 4, 4, 2, 39, 78, 131072, 95232, 80)
MLDSA65 = MLDSAParams("ML-DSA-65", 6, 5, 4, 49, 196, 524288, 261888, 55)
MLDSA87 = MLDSAParams("ML-DSA-87", 8, 7, 2, 60, 120, 524288, 261888, 75)
ALL_PARAMS: Tuple[MLDSAParams, ...] = (MLDSA44, MLDSA65, MLDSA87)


def mod_q(a: int) -> int:
    return a % Q


def mod_plus_minus(r: int, h: int) -> int:
    alpha = 2 * h
    rp = r % alpha
    return rp - alpha if rp > h else rp


def power2round(r: int) -> Tuple[int, int]:
    r0 = mod_plus_minus(r, 4096)
    r1 = (r - r0) // 8192
    return r1, r0


def decompose(gamma2: int, r: int) -> Tuple[int, int]:
    r_plus = r % Q
    r0 = mod_plus_minus(r_plus, gamma2)
    if r_plus - r0 == Q - 1:
        return 0, r0 - 1
    return (r_plus - r0) // (2 * gamma2), r0


def high_bits(gamma2: int, r: int) -> int:
    return decompose(gamma2, r)[0]


def low_bits(gamma2: int, r: int) -> int:
    return decompose(gamma2, r)[1]


def make_hint(gamma2: int, z: int, r: int) -> bool:
    return high_bits(gamma2, r) != high_bits(gamma2, r + z)


def use_hint(gamma2: int, h: bool, r: int) -> int:
    m = (Q - 1) // (2 * gamma2)
    r1, r0 = decompose(gamma2, r)
    if not h:
        return r1
    if r0 > 0:
        return (r1 + 1) % m
    return (r1 - 1) % m


def _bitrev8(x: int) -> int:
    r = 0
    for i in range(8):
        r = (r << 1) | ((x >> i) & 1)
    return r


ZETAS: Tuple[int, ...] = tuple(pow(ZETA, _bitrev8(i), Q) for i in range(256))


def ntt_forward(coeffs: List[int]) -> List[int]:
    a = [c % Q for c in coeffs]
    k = 0
    length = 128
    while length >= 1:
        for start in range(0, 256, 2 * length):
            k += 1
            w = ZETAS[k]
            for j in range(start, start + length):
                t = (w * a[j + length]) % Q
                a[j + length] = (a[j] - t) % Q
                a[j] = (a[j] + t) % Q
        length >>= 1
    return a


def ntt_inverse(coeffs: List[int]) -> List[int]:
    a = [c % Q for c in coeffs]
    k = 256
    length = 1
    while length < 256:
        for start in range(0, 256, 2 * length):
            k -= 1
            w = (-ZETAS[k]) % Q
            for j in range(start, start + length):
                t = a[j]
                a[j] = (t + a[j + length]) % Q
                a[j + length] = (w * (t - a[j + length])) % Q
        length <<= 1
    return [(v * INV_256) % Q for v in a]


def poly_mul_negacyclic(a: List[int], b: List[int]) -> List[int]:
    c = [0] * 256
    for i in range(256):
        ai = a[i] % Q
        for j in range(256):
            prod = (ai * (b[j] % Q)) % Q
            if i + j < 256:
                c[i + j] = (c[i + j] + prod) % Q
            else:
                c[i + j - 256] = (c[i + j - 256] - prod) % Q
    return c


def recover_s1_from_nonce_reuse(z1: int, z2: int, c1: int, c2: int) -> int:
    diff_c = (c1 - c2) % Q
    inv_diff = pow(diff_c, Q - 2, Q)
    return ((z1 - z2) * inv_diff) % Q


def valid_hint_weight(omega: int, hints: List[bool]) -> bool:
    return sum(1 for h in hints if h) <= omega


@dataclass(frozen=True)
class Transcript:
    ctx: Tuple[int, ...]
    mode: str  # "classical" | "hybrid"
    alg_id: int
    pk_cl: Tuple[int, ...]
    pk_pq: Tuple[int, ...]
    ct_pq: Tuple[int, ...]
    nonce: int
    epoch: int


@dataclass
class HandshakePolicy:
    require_hybrid: bool
    expected_ctx: Tuple[int, ...]


@dataclass
class HandshakeState:
    last_epoch: int = 0
    seen_nonces: Set[int] = field(default_factory=set)


def encode_transcript(t: Transcript) -> Tuple[int, ...]:
    mode_tag = 0 if t.mode == "classical" else 1
    return (
        (len(t.ctx),) + t.ctx
        + (mode_tag, t.alg_id)
        + (len(t.pk_cl),) + t.pk_cl
        + (len(t.pk_pq),) + t.pk_pq
        + (len(t.ct_pq),) + t.ct_pq
        + (t.nonce, t.epoch)
    )


def verify_handshake(
    policy: HandshakePolicy,
    state: HandshakeState,
    t: Transcript,
    sig_valid: bool,
) -> str:
    if policy.require_hybrid and t.mode == "classical":
        return "downgrade_attempt"
    if t.ctx != policy.expected_ctx:
        return "context_mismatch"
    if not sig_valid:
        return "invalid_signature"
    if t.epoch <= state.last_epoch or t.nonce in state.seen_nonces:
        return "replay_detected"
    state.last_epoch = t.epoch
    state.seen_nonces.add(t.nonce)
    return "ok"


def main() -> int:
    parser = argparse.ArgumentParser(description="NIST FIPS 204 ML-DSA & Hybrid PQ Handshake Audit CLI")
    parser.add_argument("--summary", action="store_true", help="Print verified FIPS 204 parameter summary as JSON")
    args = parser.parse_args()
    if args.summary:
        out: Dict[str, object] = {
            "q": Q,
            "d": D_BITS,
            "n": N_DIM,
            "zeta": ZETA,
            "zeta_256_mod_q": pow(ZETA, 256, Q),
            "zeta_512_mod_q": pow(ZETA, 512, Q),
            "inv256": INV_256,
            "params": [
                {
                    "name": p.name,
                    "k": p.k,
                    "l": p.l,
                    "eta": p.eta,
                    "tau": p.tau,
                    "beta": p.beta,
                    "gamma1": p.gamma1,
                    "gamma2": p.gamma2,
                    "omega": p.omega,
                    "m": (Q - 1) // (2 * p.gamma2),
                }
                for p in ALL_PARAMS
            ],
        }
        print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
