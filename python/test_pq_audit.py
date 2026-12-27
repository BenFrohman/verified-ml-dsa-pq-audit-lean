"""Cross-language differential & adversarial verification suite for PQAudit."""

from __future__ import annotations

import random
import subprocess
from pathlib import Path

import pytest

from pq_audit import (
    ALL_PARAMS,
    INV_2,
    INV_256,
    INV_ZETA,
    MLDSA44,
    MLDSA65,
    MLDSA87,
    N_DIM,
    Q,
    ZETA,
    HandshakePolicy,
    HandshakeState,
    Transcript,
    decompose,
    encode_transcript,
    high_bits,
    low_bits,
    make_hint,
    ntt_forward,
    ntt_inverse,
    poly_mul_negacyclic,
    power2round,
    recover_s1_from_nonce_reuse,
    use_hint,
    valid_hint_weight,
    verify_handshake,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
CPP_BIN = REPO_ROOT / "cpp" / "test_pq_audit"


def ensure_cpp_binary() -> Path:
    if not CPP_BIN.exists():
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(REPO_ROOT / "cpp" / "test_pq_audit.cpp"),
                "-o",
                str(CPP_BIN),
            ],
            check=True,
        )
    return CPP_BIN


def test_fips204_field_and_parameter_invariants() -> None:
    assert Q == (1 << 23) - (1 << 13) + 1
    assert pow(ZETA, 256, Q) == Q - 1
    assert pow(ZETA, 512, Q) == 1
    assert (ZETA * INV_ZETA) % Q == 1
    assert (N_DIM * INV_256) % Q == 1
    assert (2 * INV_2) % Q == 1
    for p in ALL_PARAMS:
        assert p.beta == p.tau * p.eta
        assert (Q - 1) % (2 * p.gamma2) == 0
        assert p.beta < p.gamma1
        assert p.beta < p.gamma2
        assert 2 * p.gamma2 < Q


@pytest.mark.parametrize("params", [MLDSA44, MLDSA65, MLDSA87])
def test_cpp_python_differential_decompose_and_hints(params) -> None:
    """500 differential cases per NIST parameter set (1,500 total) against C++17."""
    cpp_bin = ensure_cpp_binary()
    rng = random.Random(20400 + params.gamma2)
    cases = [
        (0, 0),
        (Q - 1, 1),
        (Q - 1, -1),
        (Q - params.gamma2, -params.gamma2),
        (Q - params.gamma2, params.gamma2),
    ]
    for _ in range(495):
        r = rng.randrange(0, Q)
        z = rng.randint(-params.gamma2, params.gamma2)
        cases.append((r, z))

    stdin_lines = [f"DEC {params.gamma2} {r} {z}" for r, z in cases]
    proc = subprocess.run(
        [str(cpp_bin), "--diff"],
        input="\n".join(stdin_lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out_lines = proc.stdout.strip().splitlines()
    assert len(out_lines) == len(cases)

    m = (Q - 1) // (2 * params.gamma2)
    for (r, z), line in zip(cases, out_lines):
        c_r1, c_r0, c_h, c_uh = map(int, line.split())
        p_r1, p_r0 = decompose(params.gamma2, r)
        p_h = make_hint(params.gamma2, z, r)
        p_uh = use_hint(params.gamma2, p_h, r)
        assert (c_r1, c_r0) == (p_r1, p_r0)
        assert bool(c_h) == p_h
        assert c_uh == p_uh
        assert (p_r1 * 2 * params.gamma2 + p_r0) % Q == r % Q
        assert 0 <= p_r1 < m
        assert -params.gamma2 <= p_r0 <= params.gamma2
        assert p_uh == high_bits(params.gamma2, r + z)


def test_cpp_python_differential_power2round() -> None:
    """200 differential Power2Round cases against C++17."""
    cpp_bin = ensure_cpp_binary()
    rng = random.Random(20435)
    vals = [0, 1, 4095, 4096, 4097, 8191, 8192, Q - 1] + [rng.randrange(-Q, 2 * Q) for _ in range(192)]
    proc = subprocess.run(
        [str(cpp_bin), "--diff"],
        input="\n".join(f"P2R {r}" for r in vals) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out_lines = proc.stdout.strip().splitlines()
    assert len(out_lines) == len(vals)
    for r, line in zip(vals, out_lines):
        c_r1, c_r0 = map(int, line.split())
        p_r1, p_r0 = power2round(r)
        assert (c_r1, c_r0) == (p_r1, p_r0)
        assert p_r1 * 8192 + p_r0 == r
        assert -4096 < p_r0 <= 4096


def test_ntt_roundtrip_and_negacyclic_homomorphism() -> None:
    """Verify 256-point negacyclic NTT/INTT round-trip and convolution in Python & C++17."""
    cpp_bin = ensure_cpp_binary()
    rng = random.Random(204512)
    for _ in range(5):
        a = [rng.randrange(0, Q) for _ in range(256)]
        b = [rng.randrange(0, Q) for _ in range(256)]
        ah = ntt_forward(a)
        bh = ntt_forward(b)
        assert ntt_inverse(ah) == a
        ch = [(ah[i] * bh[i]) % Q for i in range(256)]
        assert ntt_inverse(ch) == poly_mul_negacyclic(a, b)

    proc = subprocess.run(
        [str(cpp_bin), "--diff"],
        input="\n".join(f"NTT {1000 + i}" for i in range(5)) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    for line in proc.stdout.strip().splitlines():
        ok, _, _ = map(int, line.split())
        assert ok == 1


def test_rejection_sampling_recovery() -> None:
    rng = random.Random(20499)
    for p in ALL_PARAMS:
        checked = 0
        for _ in range(400):
            w = rng.randrange(0, Q)
            v = rng.randint(-p.beta, p.beta)
            if abs(low_bits(p.gamma2, w - v)) < p.gamma2 - p.beta:
                assert high_bits(p.gamma2, w - v) == high_bits(p.gamma2, w)
                checked += 1
        assert checked > 200


def test_nonce_reuse_key_recovery_attack() -> None:
    rng = random.Random(20477)
    s1 = [rng.randrange(0, Q) for _ in range(256)]
    y = [rng.randrange(0, Q) for _ in range(256)]
    c1 = [rng.randrange(0, Q) for _ in range(256)]
    c2 = [(c1[i] + 1 + rng.randrange(0, 500)) % Q for i in range(256)]
    z1 = [(y[i] + c1[i] * s1[i]) % Q for i in range(256)]
    z2 = [(y[i] + c2[i] * s1[i]) % Q for i in range(256)]
    recovered = [recover_s1_from_nonce_reuse(z1[i], z2[i], c1[i], c2[i]) for i in range(256)]
    assert recovered == s1


def test_hint_overflow_attack_witness() -> None:
    for p in ALL_PARAMS:
        assert not valid_hint_weight(p.omega, [True] * (p.omega + 1))
        h = make_hint(p.gamma2, p.gamma2 + 1, 0)
        assert use_hint(p.gamma2, h, 0) != high_bits(p.gamma2, p.gamma2 + 1)


def test_hybrid_handshake_downgrade_domain_separation_and_replay() -> None:
    policy = HandshakePolicy(require_hybrid=True, expected_ctx=(10, 20, 30))
    state = HandshakeState()
    t_cl = Transcript((10, 20, 30), "classical", 1, (1, 2), (), (), nonce=7, epoch=1)
    t_hy = Transcript((10, 20, 30), "hybrid", 2, (1, 2), (3, 4), (5, 6), nonce=7, epoch=1)
    t_ctx = Transcript((10, 20, 31), "hybrid", 2, (1, 2), (3, 4), (5, 6), nonce=7, epoch=1)

    assert encode_transcript(t_cl) != encode_transcript(t_hy)
    assert encode_transcript(t_hy) != encode_transcript(t_ctx)
    assert verify_handshake(policy, state, t_cl, True) == "downgrade_attempt"
    assert verify_handshake(policy, state, t_ctx, True) == "context_mismatch"
    assert verify_handshake(policy, state, t_hy, False) == "invalid_signature"
    assert verify_handshake(policy, state, t_hy, True) == "ok"
    assert state.last_epoch == 1
    assert verify_handshake(policy, state, t_hy, True) == "replay_detected"
    t_hy2 = Transcript((10, 20, 30), "hybrid", 2, (1, 2), (3, 4), (5, 6), nonce=8, epoch=2)
    assert verify_handshake(policy, state, t_hy2, True) == "ok"
    assert state.last_epoch == 2
