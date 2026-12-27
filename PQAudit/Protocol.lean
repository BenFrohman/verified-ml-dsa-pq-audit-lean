import PQAudit.Params
import PQAudit.Decompose

namespace PQAudit

/-! ## 1. Nonce-Reuse Secret Key Recovery (Exact Algebraic Theorem) -/

/-- Exact ML-DSA nonce-reuse key recovery:
    if two signatures reuse the same masking value y with distinct challenges c1, c2
    whose difference is invertible mod q, the secret s1 is deterministically recovered. -/
theorem nonce_reuse_key_recovery (y c1 c2 s1 z1 z2 invDiff : Int)
    (hz1 : z1 % qInt = (y + c1 * s1) % qInt)
    (hz2 : z2 % qInt = (y + c2 * s1) % qInt)
    (hinv : ((c1 - c2) * invDiff) % qInt = 1) :
    ((z1 - z2) * invDiff) % qInt = s1 % qInt := by
  have hdiff : (z1 - z2) % qInt = ((c1 - c2) * s1) % qInt := by
    rw [Int.sub_emod, hz1, hz2, ← Int.sub_emod]
    congr 1
    rw [Int.sub_mul]
    omega
  calc
    ((z1 - z2) * invDiff) % qInt
        = (((z1 - z2) % qInt) * invDiff) % qInt := by
          simp only [Int.mul_emod, Int.emod_emod]
    _ = ((((c1 - c2) * s1) % qInt) * invDiff) % qInt := by rw [hdiff]
    _ = (((c1 - c2) * s1) * invDiff) % qInt := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = (((c1 - c2) * invDiff) * s1) % qInt := by
          congr 1
          rw [Int.mul_assoc, Int.mul_comm s1 invDiff, ← Int.mul_assoc]
    _ = ((((c1 - c2) * invDiff) % qInt) * s1) % qInt := by
          simp only [Int.mul_emod, Int.emod_emod]
    _ = (1 * s1) % qInt := by rw [hinv]
    _ = s1 % qInt := by rw [Int.one_mul]

/-- Slot-wise NTT-domain nonce-reuse key recovery across an n-coefficient polynomial vector. -/
theorem nonce_reuse_ntt_vector_recovery (n : Nat)
    (y c1 c2 s1 z1 z2 invDiff : Nat → Int)
    (hz1 : ∀ i, i < n → z1 i % qInt = (y i + c1 i * s1 i) % qInt)
    (hz2 : ∀ i, i < n → z2 i % qInt = (y i + c2 i * s1 i) % qInt)
    (hinv : ∀ i, i < n → ((c1 i - c2 i) * invDiff i) % qInt = 1) :
    ∀ i, i < n → ((z1 i - z2 i) * invDiff i) % qInt = s1 i % qInt :=
  fun i hi => nonce_reuse_key_recovery (y i) (c1 i) (c2 i) (s1 i) (z1 i) (z2 i) (invDiff i)
    (hz1 i hi) (hz2 i hi) (hinv i hi)

/-! ## 2. Hint-Overflow & Unvalidated-Hint Forgery Witnesses -/

/-- FIPS 204 hint Hamming-weight check: ‖h‖_1 ≤ omega. -/
def validHintWeight (omega : Nat) (hints : List Bool) : Bool :=
  hints.count true ≤ omega

/-- Any hint vector with omega + 1 set bits is rejected by the weight check. -/
theorem hint_weight_overflow_rejected (omega : Nat) :
    validHintWeight omega (List.replicate (omega + 1) true) = false := by
  unfold validHintWeight
  have hcnt : (List.replicate (omega + 1) true).count true = omega + 1 := by
    simp
  rw [hcnt]
  simp

/-- Omitting the |z| ≤ gamma2 bound breaks UseHint consistency on every official
    NIST FIPS 204 parameter set (ML-DSA-44, ML-DSA-65, ML-DSA-87). -/
theorem unvalidated_hint_breaks_soundness_all_params :
    (useHint mldsa44.gamma2 (makeHint mldsa44.gamma2 ((mldsa44.gamma2 : Int) + 1) 0) 0 ≠
      highBits mldsa44.gamma2 (0 + ((mldsa44.gamma2 : Int) + 1))) ∧
    (useHint mldsa65.gamma2 (makeHint mldsa65.gamma2 ((mldsa65.gamma2 : Int) + 1) 0) 0 ≠
      highBits mldsa65.gamma2 (0 + ((mldsa65.gamma2 : Int) + 1))) ∧
    (useHint mldsa87.gamma2 (makeHint mldsa87.gamma2 ((mldsa87.gamma2 : Int) + 1) 0) 0 ≠
      highBits mldsa87.gamma2 (0 + ((mldsa87.gamma2 : Int) + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact useHint_makeHint_fails_above_gamma2 mldsa44.gamma2 (by decide) ⟨44, by decide⟩ (by decide)
  · exact useHint_makeHint_fails_above_gamma2 mldsa65.gamma2 (by decide) ⟨16, by decide⟩ (by decide)
  · exact useHint_makeHint_fails_above_gamma2 mldsa87.gamma2 (by decide) ⟨16, by decide⟩ (by decide)

/-! ## 3. Hybrid X25519 + ML-KEM + ML-DSA E2EE Handshake State Machine -/

/-- Handshake cryptographic mode. -/
inductive ProtocolMode where
  | classicalOnly
  | hybridPQ
  deriving Repr, DecidableEq

/-- Canonical encoding tag for ProtocolMode. -/
def encodeMode : ProtocolMode → Nat
  | .classicalOnly => 0
  | .hybridPQ => 1

theorem encodeMode_injective : ∀ m1 m2, encodeMode m1 = encodeMode m2 → m1 = m2
  | .classicalOnly, .classicalOnly, _ => rfl
  | .hybridPQ, .hybridPQ, _ => rfl
  | .classicalOnly, .hybridPQ, h => by cases h
  | .hybridPQ, .classicalOnly, h => by cases h

/-- Domain-separated hybrid E2EE handshake transcript. -/
structure Transcript where
  ctx : List Nat
  mode : ProtocolMode
  algId : Nat
  pkCl : List Nat
  pkPq : List Nat
  ctPq : List Nat
  nonce : Nat
  epoch : Nat
  deriving Repr, DecidableEq

/-- Length-prefixed field encoding (bijective framing prevents field-boundary collisions). -/
def encodeField (xs : List Nat) : List Nat :=
  xs.length :: xs

theorem encodeField_append_injective (xs1 xs2 rest1 rest2 : List Nat)
    (h : encodeField xs1 ++ rest1 = encodeField xs2 ++ rest2) :
    xs1 = xs2 ∧ rest1 = rest2 := by
  unfold encodeField at h
  simp only [List.cons_append] at h
  injection h with hlen htail
  exact List.append_inj htail hlen

/-- Canonical transcript serialization:
    len(ctx)||ctx || mode || algId || len(pkCl)||pkCl || len(pkPq)||pkPq || len(ctPq)||ctPq || nonce || epoch. -/
def encodeTranscript (t : Transcript) : List Nat :=
  encodeField t.ctx ++
  [encodeMode t.mode, t.algId] ++
  encodeField t.pkCl ++
  encodeField t.pkPq ++
  encodeField t.ctPq ++
  [t.nonce, t.epoch]

/-- Injectivity of canonical transcript encoding (zero framing ambiguity). -/
theorem encodeTranscript_injective (t1 t2 : Transcript)
    (h : encodeTranscript t1 = encodeTranscript t2) :
    t1 = t2 := by
  unfold encodeTranscript at h
  simp only [List.append_assoc] at h
  have ⟨hctx, h1⟩ := encodeField_append_injective t1.ctx t2.ctx _ _ h
  simp only [List.cons_append, List.nil_append] at h1
  injection h1 with hmode h2
  injection h2 with halg h3
  have ⟨hpkCl, h4⟩ := encodeField_append_injective t1.pkCl t2.pkCl _ _ h3
  have ⟨hpkPq, h5⟩ := encodeField_append_injective t1.pkPq t2.pkPq _ _ h4
  have ⟨hctPq, h6⟩ := encodeField_append_injective t1.ctPq t2.ctPq _ _ h5
  injection h6 with hnonce h7
  injection h7 with hepoch _
  have hm := encodeMode_injective t1.mode t2.mode hmode
  cases t1; cases t2
  simp only at hctx hm halg hpkCl hpkPq hctPq hnonce hepoch
  subst hctx; subst hm; subst halg; subst hpkCl; subst hpkPq; subst hctPq; subst hnonce; subst hepoch
  rfl

/-- Domain-separation non-collision: distinct contexts or modes never collide. -/
theorem domain_separation_non_collision (t1 t2 : Transcript)
    (hne : t1.ctx ≠ t2.ctx ∨ t1.mode ≠ t2.mode) :
    encodeTranscript t1 ≠ encodeTranscript t2 := by
  intro heq
  have ht := encodeTranscript_injective t1 t2 heq
  subst ht
  rcases hne with hc | hm
  · exact hc rfl
  · exact hm rfl

/-- Policy governing acceptable handshake parameters. -/
structure HandshakePolicy where
  requireHybrid : Bool
  expectedCtx : List Nat
  deriving Repr, DecidableEq

/-- Persistent verifier state for replay and epoch monotonicity enforcement. -/
structure HandshakeState where
  lastEpoch : Nat
  seenNonces : List Nat
  deriving Repr, DecidableEq

/-- Handshake rejection reasons. -/
inductive HandshakeError where
  | downgradeAttempt
  | contextMismatch
  | invalidSignature
  | replayDetected
  deriving Repr, DecidableEq

/-- Deterministic handshake verification state transition. -/
def verifyHandshake (policy : HandshakePolicy) (st : HandshakeState)
    (t : Transcript) (sigValid : Bool) : Except HandshakeError HandshakeState :=
  if policy.requireHybrid && t.mode == .classicalOnly then
    .error .downgradeAttempt
  else if t.ctx != policy.expectedCtx then
    .error .contextMismatch
  else if !sigValid then
    .error .invalidSignature
  else if t.epoch ≤ st.lastEpoch || t.nonce ∈ st.seenNonces then
    .error .replayDetected
  else
    .ok { lastEpoch := t.epoch, seenNonces := t.nonce :: st.seenNonces }

/-- Downgrade resistance: a classical-only transcript is always rejected under a hybrid-required policy. -/
theorem downgrade_rejected_under_hybrid_policy (policy : HandshakePolicy)
    (st : HandshakeState) (t : Transcript) (sigValid : Bool)
    (hreq : policy.requireHybrid = true)
    (hmode : t.mode = .classicalOnly) :
    verifyHandshake policy st t sigValid = .error .downgradeAttempt := by
  unfold verifyHandshake
  simp [hreq, hmode]

/-- Epoch monotonicity: any transcript with epoch ≤ lastEpoch is rejected as a replay
    (once mode, context, and signature pass). -/
theorem replay_epoch_rejected (policy : HandshakePolicy) (st : HandshakeState)
    (t : Transcript) (sigValid : Bool)
    (hno_dg : (policy.requireHybrid && t.mode == .classicalOnly) = false)
    (hctx : t.ctx = policy.expectedCtx)
    (hsig : sigValid = true)
    (hepoch : t.epoch ≤ st.lastEpoch) :
    verifyHandshake policy st t sigValid = .error .replayDetected := by
  unfold verifyHandshake
  simp [hno_dg, hctx, hsig, hepoch]

/-- Nonce replay rejection: any previously seen nonce is rejected as a replay. -/
theorem replay_nonce_rejected (policy : HandshakePolicy) (st : HandshakeState)
    (t : Transcript) (sigValid : Bool)
    (hno_dg : (policy.requireHybrid && t.mode == .classicalOnly) = false)
    (hctx : t.ctx = policy.expectedCtx)
    (hsig : sigValid = true)
    (hseen : t.nonce ∈ st.seenNonces) :
    verifyHandshake policy st t sigValid = .error .replayDetected := by
  unfold verifyHandshake
  simp [hno_dg, hctx, hsig, hseen]

/-- Every accepted handshake strictly advances lastEpoch and records the nonce. -/
theorem state_epoch_strictly_increases (policy : HandshakePolicy)
    (st st' : HandshakeState) (t : Transcript) (sigValid : Bool)
    (hok : verifyHandshake policy st t sigValid = .ok st') :
    st.lastEpoch < st'.lastEpoch ∧ t.nonce ∈ st'.seenNonces := by
  unfold verifyHandshake at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · rename_i hnot_rep
          injection hok with hst
          subst hst
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot_rep
          exact ⟨by dsimp; omega, List.Mem.head _⟩

/-- Replaying an accepted transcript against the resulting state always fails with replayDetected. -/
theorem replayed_transcript_always_rejected (policy : HandshakePolicy)
    (st st' : HandshakeState) (t : Transcript) (sigValid : Bool)
    (hok : verifyHandshake policy st t sigValid = .ok st') :
    verifyHandshake policy st' t sigValid = .error .replayDetected := by
  unfold verifyHandshake at hok ⊢
  split at hok
  · cases hok
  · rename_i h1
    rw [if_neg h1]
    split at hok
    · cases hok
    · rename_i h2
      rw [if_neg h2]
      split at hok
      · cases hok
      · rename_i h3
        rw [if_neg h3]
        split at hok
        · cases hok
        · injection hok with hst
          subst hst
          simp

/-! ## 4. Hybrid Combiner Dual-PRF Secrecy Invariant -/

/-- Abstract dual-PRF / IND-CCA hybrid key-combiner security model:
    derives session key K = Combine(k_cl, k_pq, H(transcript)) such that secrecy of
    either component implies PRF security of the corresponding combiner input,
    which in turn implies indistinguishability of the derived session key. -/
structure HybridCombinerModel where
  clSecure : Prop
  pqSecure : Prop
  prfLeftSecure : Prop
  prfRightSecure : Prop
  sessionKeySecure : Prop
  left_from_cl : clSecure → prfLeftSecure
  right_from_pq : pqSecure → prfRightSecure
  dual_prf : (prfLeftSecure ∨ prfRightSecure) → sessionKeySecure

theorem hybrid_survives_classical_compromise (M : HybridCombinerModel)
    (_hcomp : ¬ M.clSecure) (hpq : M.pqSecure) :
    M.sessionKeySecure :=
  M.dual_prf (Or.inr (M.right_from_pq hpq))

theorem hybrid_survives_pq_compromise (M : HybridCombinerModel)
    (hcl : M.clSecure) (_hcomp : ¬ M.pqSecure) :
    M.sessionKeySecure :=
  M.dual_prf (Or.inl (M.left_from_cl hcl))

theorem hybrid_combiner_secrecy (M : HybridCombinerModel)
    (h : M.clSecure ∨ M.pqSecure) :
    M.sessionKeySecure :=
  match h with
  | Or.inl hcl => M.dual_prf (Or.inl (M.left_from_cl hcl))
  | Or.inr hpq => M.dual_prf (Or.inr (M.right_from_pq hpq))

end PQAudit
