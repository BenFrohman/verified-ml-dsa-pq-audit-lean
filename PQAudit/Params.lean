namespace PQAudit

/-- NIST FIPS 204 modulus q = 2^23 - 2^13 + 1 = 8380417. -/
def q : Nat := 8380417

/-- NIST FIPS 204 modulus as Int. -/
def qInt : Int := (q : Int)

/-- NIST FIPS 204 dropped bits parameter d = 13. -/
def dBits : Nat := 13

/-- Polynomial ring dimension n = 256. -/
def nDim : Nat := 256

/-- Primitive 512th root of unity modulo q: zeta = 1753. -/
def zeta : Nat := 1753

/-- Multiplicative inverse of zeta modulo q. -/
def invZeta : Nat := 731434

/-- Multiplicative inverse of 256 modulo q. -/
def inv256 : Nat := 8347681

/-- Multiplicative inverse of 2 modulo q. -/
def inv2 : Nat := 4190209

/-- Structurally recursive modular exponentiation over Nat. -/
def powMod (base : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (base * powMod base e m) % m

theorem powMod_mod_base (a e m : Nat) : powMod (a % m) e m = powMod a e m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [powMod, ih, Nat.mul_mod, Nat.mod_mod]

theorem powMod_lt (a e m : Nat) (hm : 0 < m) : powMod a e m < m := by
  cases e with
  | zero => exact Nat.mod_lt 1 hm
  | succ e' => exact Nat.mod_lt _ hm

theorem powMod_mod (a e m : Nat) : powMod a e m % m = powMod a e m := by
  cases e with
  | zero => simp [powMod]
  | succ e' => simp [powMod]

theorem powMod_add (a e1 e2 m : Nat) :
    powMod a (e1 + e2) m = (powMod a e1 m * powMod a e2 m) % m := by
  induction e1 with
  | zero =>
    rw [Nat.zero_add, powMod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, powMod_mod]
  | succ e1 ih =>
    rw [Nat.succ_add, powMod, ih, powMod]
    calc
      (a * ((powMod a e1 m * powMod a e2 m) % m)) % m
          = (a * (powMod a e1 m * powMod a e2 m)) % m := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((a * powMod a e1 m) * powMod a e2 m) % m := by rw [Nat.mul_assoc]
      _ = (((a * powMod a e1 m) % m) * powMod a e2 m) % m := by
            rw [Nat.mod_mul_mod]

theorem powMod_mul (a e1 e2 m : Nat) :
    powMod a (e1 * e2) m = powMod (powMod a e1 m) e2 m := by
  induction e2 with
  | zero => simp [powMod]
  | succ e2 ih =>
    rw [Nat.mul_succ, powMod_add, ih, powMod, Nat.mul_comm]

private theorem powMod_double (a e m : Nat) :
    powMod a (2 * e) m = (powMod a e m * powMod a e m) % m := by
  have h : 2 * e = e + e := by omega
  rw [h, powMod_add]

/-- Official NIST FIPS 204 parameter set specification. -/
structure MLDSAParams where
  name : String
  k : Nat
  l : Nat
  eta : Nat
  tau : Nat
  beta : Nat
  gamma1 : Nat
  gamma2 : Nat
  omega : Nat
  deriving Repr, DecidableEq

/-- NIST FIPS 204 ML-DSA-44 (Security Category 2). -/
def mldsa44 : MLDSAParams :=
  { name := "ML-DSA-44"
    k := 4
    l := 4
    eta := 2
    tau := 39
    beta := 78
    gamma1 := 131072
    gamma2 := 95232
    omega := 80 }

/-- NIST FIPS 204 ML-DSA-65 (Security Category 3). -/
def mldsa65 : MLDSAParams :=
  { name := "ML-DSA-65"
    k := 6
    l := 5
    eta := 4
    tau := 49
    beta := 196
    gamma1 := 524288
    gamma2 := 261888
    omega := 55 }

/-- NIST FIPS 204 ML-DSA-87 (Security Category 5). -/
def mldsa87 : MLDSAParams :=
  { name := "ML-DSA-87"
    k := 8
    l := 7
    eta := 2
    tau := 60
    beta := 120
    gamma1 := 524288
    gamma2 := 261888
    omega := 75 }

/-- Soundness predicate for an ML-DSA parameter set. -/
def ParamsSound (p : MLDSAParams) : Prop :=
  p.beta = p.tau * p.eta ∧
  0 < p.gamma2 ∧
  (2 * p.gamma2) ∣ (q - 1) ∧
  2 < (q - 1) / (2 * p.gamma2) ∧
  p.beta < p.gamma1 ∧
  p.beta < p.gamma2 ∧
  2 * p.gamma2 < q ∧
  p.gamma1 < q ∧
  p.tau < nDim ∧
  0 < p.omega

theorem q_eq_formula : q = 2 ^ 23 - 2 ^ 13 + 1 := by decide

theorem q_pos : 0 < q := by decide

private theorem zeta_pow_1 : powMod zeta 1 q = 1753 := by decide
private theorem zeta_pow_2 : powMod zeta 2 q = 3073009 := by decide
private theorem zeta_pow_4 : powMod zeta 4 q = 3602218 := by
  change powMod zeta (2 * 2) q = 3602218
  rw [powMod_double, zeta_pow_2]; decide
private theorem zeta_pow_8 : powMod zeta 8 q = 5010068 := by
  change powMod zeta (2 * 4) q = 5010068
  rw [powMod_double, zeta_pow_4]; decide
private theorem zeta_pow_16 : powMod zeta 16 q = 7778734 := by
  change powMod zeta (2 * 8) q = 7778734
  rw [powMod_double, zeta_pow_8]; decide
private theorem zeta_pow_32 : powMod zeta 32 q = 5178923 := by
  change powMod zeta (2 * 16) q = 5178923
  rw [powMod_double, zeta_pow_16]; decide
private theorem zeta_pow_64 : powMod zeta 64 q = 3765607 := by
  change powMod zeta (2 * 32) q = 3765607
  rw [powMod_double, zeta_pow_32]; decide
private theorem zeta_pow_128 : powMod zeta 128 q = 4808194 := by
  change powMod zeta (2 * 64) q = 4808194
  rw [powMod_double, zeta_pow_64]; decide

theorem zeta_pow_256 : powMod zeta 256 q = q - 1 := by
  change powMod zeta (2 * 128) q = q - 1
  rw [powMod_double, zeta_pow_128]; decide

theorem zeta_pow_512 : powMod zeta 512 q = 1 := by
  change powMod zeta (2 * 256) q = 1
  rw [powMod_double, zeta_pow_256]; decide

/-- Since 512 = 2^9 and zeta^256 ≡ -1 (mod q), every proper divisor of 512
    divides 256 and yields zeta^k ≢ 1 (mod q). -/
theorem zeta_primitive_512 :
    powMod zeta 512 q = 1 ∧
    powMod zeta 256 q = q - 1 ∧
    powMod zeta 256 q ≠ 1 ∧
    powMod zeta 128 q ≠ 1 ∧
    powMod zeta 64 q ≠ 1 ∧
    powMod zeta 32 q ≠ 1 ∧
    powMod zeta 16 q ≠ 1 ∧
    powMod zeta 8 q ≠ 1 ∧
    powMod zeta 4 q ≠ 1 ∧
    powMod zeta 2 q ≠ 1 ∧
    powMod zeta 1 q ≠ 1 := by
  refine ⟨zeta_pow_512, zeta_pow_256, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zeta_pow_256]; decide
  · rw [zeta_pow_128]; decide
  · rw [zeta_pow_64]; decide
  · rw [zeta_pow_32]; decide
  · rw [zeta_pow_16]; decide
  · rw [zeta_pow_8]; decide
  · rw [zeta_pow_4]; decide
  · rw [zeta_pow_2]; decide
  · rw [zeta_pow_1]; decide

theorem inv256_mul_eq_one : (nDim * inv256) % q = 1 := by decide

theorem invZeta_mul_eq_one : (zeta * invZeta) % q = 1 := by decide

theorem inv2_mul_eq_one : (2 * inv2) % q = 1 := by decide

theorem mldsa44_sound : ParamsSound mldsa44 := by
  refine ⟨by decide, by decide, ⟨44, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem mldsa65_sound : ParamsSound mldsa65 := by
  refine ⟨by decide, by decide, ⟨16, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem mldsa87_sound : ParamsSound mldsa87 := by
  refine ⟨by decide, by decide, ⟨16, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem all_official_params_sound :
    ParamsSound mldsa44 ∧ ParamsSound mldsa65 ∧ ParamsSound mldsa87 :=
  ⟨mldsa44_sound, mldsa65_sound, mldsa87_sound⟩

end PQAudit
