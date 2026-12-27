import PQAudit.Params
import PQAudit.Decompose
import PQAudit.NTT
import PQAudit.Protocol

namespace PQAudit

/-- Formal claim bundling every theorem proved across PQAudit.Params, PQAudit.Decompose,
    PQAudit.NTT, and PQAudit.Protocol (20 theorem groups covering all 35 theorems stated in
    Section 2 of paper/main.tex). -/
def formal_claim : Prop :=
  (q = 2 ^ 23 - 2 ^ 13 + 1) ∧
  (powMod zeta 512 q = 1 ∧
    powMod zeta 256 q = q - 1 ∧
    powMod zeta 256 q ≠ 1 ∧
    powMod zeta 128 q ≠ 1 ∧
    powMod zeta 64 q ≠ 1 ∧
    powMod zeta 32 q ≠ 1 ∧
    powMod zeta 16 q ≠ 1 ∧
    powMod zeta 8 q ≠ 1 ∧
    powMod zeta 4 q ≠ 1 ∧
    powMod zeta 2 q ≠ 1 ∧
    powMod zeta 1 q ≠ 1) ∧
  ((nDim * inv256) % q = 1 ∧ (zeta * invZeta) % q = 1 ∧ (2 * inv2) % q = 1) ∧
  (ParamsSound mldsa44 ∧ ParamsSound mldsa65 ∧ ParamsSound mldsa87) ∧
  ((∀ r : Int, (power2Round r).1 * 8192 + (power2Round r).2 = r) ∧
    (∀ r : Int, -(4096 : Int) < (power2Round r).2 ∧ (power2Round r).2 ≤ 4096) ∧
    (∀ r a b : Int, a * 8192 + b = r → -(4096 : Int) < b → b ≤ 4096 →
      a = (power2Round r).1 ∧ b = (power2Round r).2)) ∧
  (∀ (gamma2 : Nat) (r : Int), 0 < gamma2 →
    ((decompose gamma2 r).1 * (2 * (gamma2 : Int)) + (decompose gamma2 r).2) % qInt = r % qInt) ∧
  (∀ (gamma2 : Nat) (r : Int), 0 < gamma2 → (2 * gamma2) ∣ (q - 1) →
    0 ≤ (decompose gamma2 r).1 ∧
    (decompose gamma2 r).1 < (qInt - 1) / (2 * (gamma2 : Int)) ∧
    -(gamma2 : Int) ≤ (decompose gamma2 r).2 ∧
    (decompose gamma2 r).2 ≤ (gamma2 : Int) ∧
    ((decompose gamma2 r).1 ≠ 0 → -(gamma2 : Int) < (decompose gamma2 r).2)) ∧
  (∀ (gamma2 : Nat) (r z : Int), 0 < gamma2 → (2 * gamma2) ∣ (q - 1) →
    -(gamma2 : Int) ≤ z → z ≤ (gamma2 : Int) →
    useHint gamma2 (makeHint gamma2 z r) r = highBits gamma2 (r + z)) ∧
  (∀ (gamma2 : Nat), 0 < gamma2 → (2 * gamma2) ∣ (q - 1) →
    2 < (q - 1) / (2 * gamma2) →
    useHint gamma2 (makeHint gamma2 ((gamma2 : Int) + 1) 0) 0 ≠
      highBits gamma2 (0 + ((gamma2 : Int) + 1))) ∧
  (∀ (gamma2 : Nat) (w v beta : Int), 0 < gamma2 → (2 * gamma2) ∣ (q - 1) →
    0 ≤ beta → beta < (gamma2 : Int) → -beta ≤ v → v ≤ beta →
    -((gamma2 : Int) - beta) < lowBits gamma2 (w - v) →
    lowBits gamma2 (w - v) < (gamma2 : Int) - beta →
    highBits gamma2 (w - v) = highBits gamma2 w) ∧
  (∀ (w wInv a b : Int), (w * wInv) % qInt = 1 →
    gsInvButterfly wInv (ctButterfly w a b).1 (ctButterfly w a b).2 = (modQ a, modQ b)) ∧
  (∀ (w wInv : Int), (w * wInv) % qInt = 1 →
    ∀ (xs ys : List Int), xs.length = ys.length →
      gsInvLayer wInv (ctLayer w xs ys).1 (ctLayer w xs ys).2 = (xs.map modQ, ys.map modQ)) ∧
  (∀ k : Nat, powMod (powMod zeta (2 * k + 1) q) 256 q = q - 1) ∧
  (∀ (r invR1 : Int) (n : Nat), ((r - 1) * invR1) % qInt = 1 → (r ^ n) % qInt = 1 →
    geomSumMod r n % qInt = 0) ∧
  ((∀ (r : Int) (p1 p2 : List Int),
      evalPolyMod r (polyAddMod p1 p2) = modQ (evalPolyMod r p1 + evalPolyMod r p2)) ∧
    (∀ (r : Int) (p1 p2 : List Int),
      evalPolyMod r (polyMulMod p1 p2) = modQ (evalPolyMod r p1 * evalPolyMod r p2)) ∧
    (∀ (r : Int) (n : Nat), 0 < n → (r ^ n) % qInt = qInt - 1 → ∀ h : List Int,
      evalPolyMod r (polyMulMod h (xPowPlusOne n)) = 0)) ∧
  ((∀ (y c1 c2 s1 z1 z2 invDiff : Int),
      z1 % qInt = (y + c1 * s1) % qInt →
      z2 % qInt = (y + c2 * s1) % qInt →
      ((c1 - c2) * invDiff) % qInt = 1 →
      ((z1 - z2) * invDiff) % qInt = s1 % qInt) ∧
    (∀ (n : Nat) (y c1 c2 s1 z1 z2 invDiff : Nat → Int),
      (∀ i, i < n → z1 i % qInt = (y i + c1 i * s1 i) % qInt) →
      (∀ i, i < n → z2 i % qInt = (y i + c2 i * s1 i) % qInt) →
      (∀ i, i < n → ((c1 i - c2 i) * invDiff i) % qInt = 1) →
      ∀ i, i < n → ((z1 i - z2 i) * invDiff i) % qInt = s1 i % qInt)) ∧
  ((∀ omega : Nat, validHintWeight omega (List.replicate (omega + 1) true) = false) ∧
    ((useHint mldsa44.gamma2 (makeHint mldsa44.gamma2 ((mldsa44.gamma2 : Int) + 1) 0) 0 ≠
        highBits mldsa44.gamma2 (0 + ((mldsa44.gamma2 : Int) + 1))) ∧
      (useHint mldsa65.gamma2 (makeHint mldsa65.gamma2 ((mldsa65.gamma2 : Int) + 1) 0) 0 ≠
        highBits mldsa65.gamma2 (0 + ((mldsa65.gamma2 : Int) + 1))) ∧
      (useHint mldsa87.gamma2 (makeHint mldsa87.gamma2 ((mldsa87.gamma2 : Int) + 1) 0) 0 ≠
        highBits mldsa87.gamma2 (0 + ((mldsa87.gamma2 : Int) + 1))))) ∧
  ((∀ t1 t2 : Transcript, encodeTranscript t1 = encodeTranscript t2 → t1 = t2) ∧
    (∀ t1 t2 : Transcript, (t1.ctx ≠ t2.ctx ∨ t1.mode ≠ t2.mode) →
      encodeTranscript t1 ≠ encodeTranscript t2)) ∧
  ((∀ (policy : HandshakePolicy) (st : HandshakeState) (t : Transcript) (sigValid : Bool),
      policy.requireHybrid = true → t.mode = .classicalOnly →
      verifyHandshake policy st t sigValid = .error .downgradeAttempt) ∧
    (∀ (policy : HandshakePolicy) (st : HandshakeState) (t : Transcript) (sigValid : Bool),
      (policy.requireHybrid && t.mode == .classicalOnly) = false →
      t.ctx = policy.expectedCtx → sigValid = true → t.epoch ≤ st.lastEpoch →
      verifyHandshake policy st t sigValid = .error .replayDetected) ∧
    (∀ (policy : HandshakePolicy) (st : HandshakeState) (t : Transcript) (sigValid : Bool),
      (policy.requireHybrid && t.mode == .classicalOnly) = false →
      t.ctx = policy.expectedCtx → sigValid = true → t.nonce ∈ st.seenNonces →
      verifyHandshake policy st t sigValid = .error .replayDetected) ∧
    (∀ (policy : HandshakePolicy) (st st' : HandshakeState) (t : Transcript) (sigValid : Bool),
      verifyHandshake policy st t sigValid = .ok st' →
      st.lastEpoch < st'.lastEpoch ∧ t.nonce ∈ st'.seenNonces) ∧
    (∀ (policy : HandshakePolicy) (st st' : HandshakeState) (t : Transcript) (sigValid : Bool),
      verifyHandshake policy st t sigValid = .ok st' →
      verifyHandshake policy st' t sigValid = .error .replayDetected)) ∧
  ((∀ M : HybridCombinerModel, ¬ M.clSecure → M.pqSecure → M.sessionKeySecure) ∧
    (∀ M : HybridCombinerModel, M.clSecure → ¬ M.pqSecure → M.sessionKeySecure) ∧
    (∀ M : HybridCombinerModel, (M.clSecure ∨ M.pqSecure) → M.sessionKeySecure))

/-- Independent literal Lean transcription of Section 2 ("Locked Formal Claims") of paper/main.tex.

    Paper file: paper/main.tex
    Paper SHA-256: 7aedc4a82621462da0a5ab33bb0936144e0cf241fa7b4776d9e7a98a7ddc8442
    Section: Section 2 (Locked Formal Claims, items 1--20)

    Verbatim English quote from paper/main.tex (Section 2):
    "The Semantics Lock in PQAudit/Semantics.lean certifies the following verbatim conjunction
    of twenty theorem groups, proved across Params.lean, Decompose.lean, NTT.lean, and
    Protocol.lean:
    (1) Field modulus (q_eq_formula): q = 8380417 = 2^23 - 2^13 + 1.
    (2) Primitive 512-th root of unity (zeta_primitive_512): zeta = 1753 satisfies
        zeta^512 ≡ 1 (mod q), zeta^256 ≡ q - 1 (mod q), and zeta^(2^k) ≢ 1 (mod q) for 0 ≤ k ≤ 8.
    (3) Modular inverses (inv256_mul_eq_one, invZeta_mul_eq_one, inv2_mul_eq_one):
        256 * 8347681 ≡ 1, 1753 * 731434 ≡ 1, and 2 * 4190209 ≡ 1 (mod q).
    (4) Official parameter soundness (all_official_params_sound): ML-DSA-44, ML-DSA-65, and
        ML-DSA-87 each satisfy beta = tau*eta, 2*gamma2 | (q-1), (q-1)/(2*gamma2) > 2,
        beta < gamma1, beta < gamma2, 2*gamma2 < q, gamma1 < q, tau < 256, and omega > 0.
    (5) Power2Round exactness and uniqueness (power2Round_reconstruct, power2Round_r0_bounds,
        power2Round_unique): for every r in Z, (r1, r0) = power2Round(r) satisfies
        r1 * 2^13 + r0 = r, -2^12 < r0 ≤ 2^12, and is the unique such pair.
    (6) Decompose modular reconstruction (decompose_reconstruct): for every gamma2 > 0 and r in Z,
        (r1 * 2*gamma2 + r0) mod q = r mod q, including the wrap-around branch r^+ - r0 = q - 1.
    (7) Decompose range bounds (decompose_bounds): whenever gamma2 > 0 and 2*gamma2 | (q-1),
        0 ≤ r1 < (q-1)/(2*gamma2), -gamma2 ≤ r0 ≤ gamma2, and r1 ≠ 0 => -gamma2 < r0.
    (8) Hint soundness (useHint_makeHint_sound): whenever gamma2 > 0, 2*gamma2 | (q-1), and
        -gamma2 ≤ z ≤ gamma2, useHint(gamma2, makeHint(gamma2, z, r), r) = highBits(gamma2, r + z).
    (9) Hint boundary failure witness (useHint_makeHint_fails_above_gamma2): whenever gamma2 > 0,
        2*gamma2 | (q-1), and (q-1)/(2*gamma2) > 2, choosing r = 0 and z = gamma2 + 1 yields
        useHint(gamma2, makeHint(gamma2, z, 0), 0) ≠ highBits(gamma2, z).
    (10) Rejection-sampling recovery (highBits_sub_eq_of_lowBits_bound): if 0 ≤ beta < gamma2,
         |v| ≤ beta, and |lowBits(gamma2, w - v)| < gamma2 - beta, then
         highBits(gamma2, w - v) = highBits(gamma2, w).
    (11) NTT butterfly round-trip (butterfly_roundtrip): whenever w * w^-1 ≡ 1 (mod q), the
         Gentleman-Sande inverse butterfly inverts the Cooley-Tukey forward butterfly mod q.
    (12) NTT layer round-trip (ntt_layer_roundtrip): applying a forward butterfly layer across
         equal-length halves followed by the inverse layer recovers both halves mod q.
    (13) Negacyclic evaluation roots (negacyclic_eval_root): for every k in N,
         (zeta^(2k+1))^256 ≡ q - 1 (mod q).
    (14) Root-of-unity orthogonality (root_orthogonality_sum): if (r - 1) is invertible mod q
         and r^n ≡ 1 (mod q), then sum_{i=0}^{n-1} r^i ≡ 0 (mod q).
    (15) Ring homomorphism on R_q (evalPolyMod_add, evalPolyMod_mul, evalPolyMod_ideal_vanishes):
         polynomial evaluation at any root r of X^n + 1 ≡ 0 (mod q) preserves addition and
         multiplication mod q and vanishes on the ideal (X^n + 1).
    (16) Nonce-reuse key recovery (nonce_reuse_key_recovery, nonce_reuse_ntt_vector_recovery):
         reusing masking vector y across two challenges c1, c2 with invertible difference c1 - c2
         mod q deterministically recovers s1 mod q per coefficient and across an n-slot NTT vector.
    (17) Hint-overflow rejection and parameter-wide witness (hint_weight_overflow_rejected,
         unvalidated_hint_breaks_soundness_all_params): a hint vector with omega + 1 set bits
         fails validHintWeight, and omitting |z| ≤ gamma2 breaks useHint on ML-DSA-44/65/87.
    (18) Injective transcript framing and domain separation (encodeTranscript_injective,
         domain_separation_non_collision): length-prefixed canonical transcript serialization is
         injective, so distinct contexts or modes never collide.
    (19) Downgrade resistance and replay monotonicity (downgrade_rejected_under_hybrid_policy,
         replay_epoch_rejected, replay_nonce_rejected, state_epoch_strictly_increases,
         replayed_transcript_always_rejected).
    (20) Hybrid combiner dual-PRF secrecy (hybrid_survives_classical_compromise,
         hybrid_survives_pq_compromise, hybrid_combiner_secrecy)." -/
def paper_claim : Prop :=
  -- (1) Field modulus
  (q = 2 ^ 23 - 2 ^ 13 + 1) ∧
  -- (2) Primitive 512th root of unity
  (powMod zeta 512 q = 1 ∧
    powMod zeta 256 q = q - 1 ∧
    powMod zeta 256 q ≠ 1 ∧
    powMod zeta 128 q ≠ 1 ∧
    powMod zeta 64 q ≠ 1 ∧
    powMod zeta 32 q ≠ 1 ∧
    powMod zeta 16 q ≠ 1 ∧
    powMod zeta 8 q ≠ 1 ∧
    powMod zeta 4 q ≠ 1 ∧
    powMod zeta 2 q ≠ 1 ∧
    powMod zeta 1 q ≠ 1) ∧
  -- (3) Modular inverses
  ((256 * 8347681) % 8380417 = 1 ∧
    (1753 * 731434) % 8380417 = 1 ∧
    (2 * 4190209) % 8380417 = 1) ∧
  -- (4) Official parameter soundness
  (ParamsSound mldsa44 ∧ ParamsSound mldsa65 ∧ ParamsSound mldsa87) ∧
  -- (5) Power2Round exactness, bounds, and uniqueness
  ((∀ r : Int, (power2Round r).1 * (2 ^ 13 : Int) + (power2Round r).2 = r) ∧
    (∀ r : Int, -((2 ^ 12 : Int)) < (power2Round r).2 ∧ (power2Round r).2 ≤ (2 ^ 12 : Int)) ∧
    (∀ r a b : Int, a * (2 ^ 13 : Int) + b = r → -((2 ^ 12 : Int)) < b → b ≤ (2 ^ 12 : Int) →
      a = (power2Round r).1 ∧ b = (power2Round r).2)) ∧
  -- (6) Decompose modular reconstruction
  (∀ (g2 : Nat) (r : Int), 0 < g2 →
    ((decompose g2 r).1 * (2 * (g2 : Int)) + (decompose g2 r).2) % qInt = r % qInt) ∧
  -- (7) Decompose range bounds
  (∀ (g2 : Nat) (r : Int), 0 < g2 → (2 * g2) ∣ (q - 1) →
    0 ≤ (decompose g2 r).1 ∧
    (decompose g2 r).1 < (qInt - 1) / (2 * (g2 : Int)) ∧
    -(g2 : Int) ≤ (decompose g2 r).2 ∧
    (decompose g2 r).2 ≤ (g2 : Int) ∧
    ((decompose g2 r).1 ≠ 0 → -(g2 : Int) < (decompose g2 r).2)) ∧
  -- (8) Hint soundness
  (∀ (g2 : Nat) (r z : Int), 0 < g2 → (2 * g2) ∣ (q - 1) →
    -(g2 : Int) ≤ z → z ≤ (g2 : Int) →
    useHint g2 (makeHint g2 z r) r = highBits g2 (r + z)) ∧
  -- (9) Hint boundary failure witness
  (∀ (g2 : Nat), 0 < g2 → (2 * g2) ∣ (q - 1) →
    2 < (q - 1) / (2 * g2) →
    useHint g2 (makeHint g2 ((g2 : Int) + 1) 0) 0 ≠ highBits g2 (0 + ((g2 : Int) + 1))) ∧
  -- (10) Rejection-sampling recovery
  (∀ (g2 : Nat) (w v b : Int), 0 < g2 → (2 * g2) ∣ (q - 1) →
    0 ≤ b → b < (g2 : Int) → -b ≤ v → v ≤ b →
    -((g2 : Int) - b) < lowBits g2 (w - v) →
    lowBits g2 (w - v) < (g2 : Int) - b →
    highBits g2 (w - v) = highBits g2 w) ∧
  -- (11) NTT butterfly round-trip
  (∀ (w wInv a b : Int), (w * wInv) % qInt = 1 →
    gsInvButterfly wInv (ctButterfly w a b).1 (ctButterfly w a b).2 = (modQ a, modQ b)) ∧
  -- (12) NTT layer round-trip
  (∀ (w wInv : Int), (w * wInv) % qInt = 1 →
    ∀ (xs ys : List Int), xs.length = ys.length →
      gsInvLayer wInv (ctLayer w xs ys).1 (ctLayer w xs ys).2 = (xs.map modQ, ys.map modQ)) ∧
  -- (13) Negacyclic evaluation roots
  (∀ k : Nat, powMod (powMod zeta (2 * k + 1) q) 256 q = q - 1) ∧
  -- (14) Root-of-unity orthogonality
  (∀ (r invR1 : Int) (n : Nat), ((r - 1) * invR1) % qInt = 1 → (r ^ n) % qInt = 1 →
    geomSumMod r n % qInt = 0) ∧
  -- (15) Ring homomorphism on R_q
  ((∀ (r : Int) (p1 p2 : List Int),
      evalPolyMod r (polyAddMod p1 p2) = modQ (evalPolyMod r p1 + evalPolyMod r p2)) ∧
    (∀ (r : Int) (p1 p2 : List Int),
      evalPolyMod r (polyMulMod p1 p2) = modQ (evalPolyMod r p1 * evalPolyMod r p2)) ∧
    (∀ (r : Int) (n : Nat), 0 < n → (r ^ n) % qInt = qInt - 1 → ∀ h : List Int,
      evalPolyMod r (polyMulMod h (xPowPlusOne n)) = 0)) ∧
  -- (16) Nonce-reuse key recovery (scalar and n-slot NTT vector)
  ((∀ (y c1 c2 s1 z1 z2 invDiff : Int),
      z1 % qInt = (y + c1 * s1) % qInt →
      z2 % qInt = (y + c2 * s1) % qInt →
      ((c1 - c2) * invDiff) % qInt = 1 →
      ((z1 - z2) * invDiff) % qInt = s1 % qInt) ∧
    (∀ (n : Nat) (y c1 c2 s1 z1 z2 invDiff : Nat → Int),
      (∀ i, i < n → z1 i % qInt = (y i + c1 i * s1 i) % qInt) →
      (∀ i, i < n → z2 i % qInt = (y i + c2 i * s1 i) % qInt) →
      (∀ i, i < n → ((c1 i - c2 i) * invDiff i) % qInt = 1) →
      ∀ i, i < n → ((z1 i - z2 i) * invDiff i) % qInt = s1 i % qInt)) ∧
  -- (17) Hint-overflow rejection and parameter-wide failure witness
  ((∀ w : Nat, validHintWeight w (List.replicate (w + 1) true) = false) ∧
    ((useHint mldsa44.gamma2 (makeHint mldsa44.gamma2 ((mldsa44.gamma2 : Int) + 1) 0) 0 ≠
        highBits mldsa44.gamma2 (0 + ((mldsa44.gamma2 : Int) + 1))) ∧
      (useHint mldsa65.gamma2 (makeHint mldsa65.gamma2 ((mldsa65.gamma2 : Int) + 1) 0) 0 ≠
        highBits mldsa65.gamma2 (0 + ((mldsa65.gamma2 : Int) + 1))) ∧
      (useHint mldsa87.gamma2 (makeHint mldsa87.gamma2 ((mldsa87.gamma2 : Int) + 1) 0) 0 ≠
        highBits mldsa87.gamma2 (0 + ((mldsa87.gamma2 : Int) + 1))))) ∧
  -- (18) Injective transcript framing and domain separation
  ((∀ t1 t2 : Transcript, encodeTranscript t1 = encodeTranscript t2 → t1 = t2) ∧
    (∀ t1 t2 : Transcript, (t1.ctx ≠ t2.ctx ∨ t1.mode ≠ t2.mode) →
      encodeTranscript t1 ≠ encodeTranscript t2)) ∧
  -- (19) Downgrade resistance and replay monotonicity
  ((∀ (pol : HandshakePolicy) (st : HandshakeState) (t : Transcript) (sv : Bool),
      pol.requireHybrid = true → t.mode = .classicalOnly →
      verifyHandshake pol st t sv = .error .downgradeAttempt) ∧
    (∀ (pol : HandshakePolicy) (st : HandshakeState) (t : Transcript) (sv : Bool),
      (pol.requireHybrid && t.mode == .classicalOnly) = false →
      t.ctx = pol.expectedCtx → sv = true → t.epoch ≤ st.lastEpoch →
      verifyHandshake pol st t sv = .error .replayDetected) ∧
    (∀ (pol : HandshakePolicy) (st : HandshakeState) (t : Transcript) (sv : Bool),
      (pol.requireHybrid && t.mode == .classicalOnly) = false →
      t.ctx = pol.expectedCtx → sv = true → t.nonce ∈ st.seenNonces →
      verifyHandshake pol st t sv = .error .replayDetected) ∧
    (∀ (pol : HandshakePolicy) (st st' : HandshakeState) (t : Transcript) (sv : Bool),
      verifyHandshake pol st t sv = .ok st' →
      st.lastEpoch < st'.lastEpoch ∧ t.nonce ∈ st'.seenNonces) ∧
    (∀ (pol : HandshakePolicy) (st st' : HandshakeState) (t : Transcript) (sv : Bool),
      verifyHandshake pol st t sv = .ok st' →
      verifyHandshake pol st' t sv = .error .replayDetected)) ∧
  -- (20) Hybrid combiner dual-PRF secrecy
  ((∀ M : HybridCombinerModel, ¬ M.clSecure → M.pqSecure → M.sessionKeySecure) ∧
    (∀ M : HybridCombinerModel, M.clSecure → ¬ M.pqSecure → M.sessionKeySecure) ∧
    (∀ M : HybridCombinerModel, (M.clSecure ∨ M.pqSecure) → M.sessionKeySecure))

theorem formal_claim_proved : formal_claim :=
  ⟨q_eq_formula,
   zeta_primitive_512,
   ⟨inv256_mul_eq_one, invZeta_mul_eq_one, inv2_mul_eq_one⟩,
   all_official_params_sound,
   ⟨power2Round_reconstruct, power2Round_r0_bounds, power2Round_unique⟩,
   fun g2 r hg => decompose_reconstruct g2 r hg,
   fun g2 r hg hd => decompose_bounds g2 r hg hd,
   fun g2 r z hg hd hlo hhi => useHint_makeHint_sound g2 r z hg hd hlo hhi,
   fun g2 hg hd hm2 => useHint_makeHint_fails_above_gamma2 g2 hg hd hm2,
   fun g2 w v b hg hd hb0 hbl hv0 hv1 hl0 hl1 =>
     highBits_sub_eq_of_lowBits_bound g2 w v b hg hd hb0 hbl hv0 hv1 hl0 hl1,
   fun w wInv a b hw => butterfly_roundtrip w wInv a b hw,
   fun w wInv hw xs ys hl => ntt_layer_roundtrip w wInv hw xs ys hl,
   negacyclic_eval_root,
   fun r invR1 n hi hr => root_orthogonality_sum r invR1 n hi hr,
   ⟨evalPolyMod_add, evalPolyMod_mul,
    fun r n hn hr h => evalPolyMod_ideal_vanishes r n hn hr h⟩,
   ⟨nonce_reuse_key_recovery, nonce_reuse_ntt_vector_recovery⟩,
   ⟨hint_weight_overflow_rejected, unvalidated_hint_breaks_soundness_all_params⟩,
   ⟨encodeTranscript_injective, domain_separation_non_collision⟩,
   ⟨downgrade_rejected_under_hybrid_policy,
    replay_epoch_rejected,
    replay_nonce_rejected,
    state_epoch_strictly_increases,
    replayed_transcript_always_rejected⟩,
   ⟨hybrid_survives_classical_compromise,
    hybrid_survives_pq_compromise,
    hybrid_combiner_secrecy⟩⟩

/-- Componentwise equivalence between formal_claim and the independent paper_claim. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro hf
    rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2,
      ⟨by change (nDim * inv256) % q = 1; exact h3.1,
       by change (zeta * invZeta) % q = 1; exact h3.2.1,
       by change (2 * inv2) % q = 1; exact h3.2.2⟩,
      h4,
      ⟨fun r => by simpa using h5.1 r,
       fun r => by simpa using h5.2.1 r,
       fun r a b hr hlo hhi => h5.2.2 r a b (by simpa using hr) (by simpa using hlo) (by simpa using hhi)⟩,
      h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · intro hp
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2,
      ⟨by change (256 * 8347681) % 8380417 = 1; exact h3.1,
       by change (1753 * 731434) % 8380417 = 1; exact h3.2.1,
       by change (2 * 4190209) % 8380417 = 1; exact h3.2.2⟩,
      h4,
      ⟨fun r => by simpa using h5.1 r,
       fun r => by simpa using h5.2.1 r,
       fun r a b hr hlo hhi => h5.2.2 r a b (by simpa using hr) (by simpa using hlo) (by simpa using hhi)⟩,
      h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end PQAudit
