import PQAudit.Params

namespace PQAudit

/-- Centered reduction modulo an even positive integer alpha = 2 * h:
    returns the unique representative r0 in (-h, h] congruent to r mod (2 * h). -/
def modPlusMinus (r : Int) (h : Nat) : Int :=
  if r % (2 * (h : Int)) > (h : Int) then
    r % (2 * (h : Int)) - 2 * (h : Int)
  else
    r % (2 * (h : Int))

theorem modPlusMinus_bounds (r : Int) (h : Nat) (hh : 0 < h) :
    -(h : Int) < modPlusMinus r h ∧ modPlusMinus r h ≤ (h : Int) := by
  unfold modPlusMinus
  have hpos : (0 : Int) < 2 * (h : Int) := by omega
  have hlo : 0 ≤ r % (2 * (h : Int)) := Int.emod_nonneg r (by omega)
  have hhi : r % (2 * (h : Int)) < 2 * (h : Int) := Int.emod_lt_of_pos r hpos
  split <;> omega

theorem modPlusMinus_congr (r : Int) (h : Nat) (_hh : 0 < h) :
    (r - modPlusMinus r h) % (2 * (h : Int)) = 0 := by
  unfold modPlusMinus
  have hdiv := Int.mul_ediv_add_emod r (2 * (h : Int))
  split
  · have h1 : r - (r % (2 * (h : Int)) - 2 * (h : Int)) =
        (2 * (h : Int)) * (r / (2 * (h : Int)) + 1) := by
      rw [Int.mul_add, Int.mul_one]; omega
    rw [h1, Int.mul_emod_right]
  · have h1 : r - r % (2 * (h : Int)) = (2 * (h : Int)) * (r / (2 * (h : Int))) := by omega
    rw [h1, Int.mul_emod_right]

/-- FIPS 204 Algorithm 35: Power2Round with d = 13 (2^d = 8192, 2^{d-1} = 4096). -/
def power2Round (r : Int) : Int × Int :=
  let r0 := modPlusMinus r 4096
  ((r - r0) / 8192, r0)

theorem power2Round_reconstruct (r : Int) :
    (power2Round r).1 * 8192 + (power2Round r).2 = r := by
  unfold power2Round
  dsimp only
  have hcongr : (r - modPlusMinus r 4096) % 8192 = 0 := by
    have h := modPlusMinus_congr r 4096 (by decide)
    simpa using h
  have hdiv := Int.mul_ediv_add_emod (r - modPlusMinus r 4096) 8192
  omega

theorem power2Round_r0_bounds (r : Int) :
    -(4096 : Int) < (power2Round r).2 ∧ (power2Round r).2 ≤ 4096 := by
  unfold power2Round
  exact modPlusMinus_bounds r 4096 (by decide)

theorem power2Round_unique (r a b : Int)
    (hrec : a * 8192 + b = r) (hlo : -(4096 : Int) < b) (hhi : b ≤ 4096) :
    a = (power2Round r).1 ∧ b = (power2Round r).2 := by
  have hrec' := power2Round_reconstruct r
  have ⟨hlo', hhi'⟩ := power2Round_r0_bounds r
  have hzero : a = (power2Round r).1 := by omega
  exact ⟨hzero, by omega⟩

/-- FIPS 204 Algorithm 36: Decompose modulo q = 8380417 for a given gamma2. -/
def decompose (gamma2 : Nat) (r : Int) : Int × Int :=
  let rPlus := r % qInt
  let r0 := modPlusMinus rPlus gamma2
  if rPlus - r0 = qInt - 1 then
    (0, r0 - 1)
  else
    ((rPlus - r0) / (2 * (gamma2 : Int)), r0)

/-- FIPS 204 Algorithm 37: HighBits. -/
def highBits (gamma2 : Nat) (r : Int) : Int :=
  (decompose gamma2 r).1

/-- FIPS 204 Algorithm 38: LowBits. -/
def lowBits (gamma2 : Nat) (r : Int) : Int :=
  (decompose gamma2 r).2

/-- FIPS 204 Algorithm 39: MakeHint. -/
def makeHint (gamma2 : Nat) (z r : Int) : Bool :=
  highBits gamma2 r != highBits gamma2 (r + z)

/-- FIPS 204 Algorithm 40: UseHint. -/
def useHint (gamma2 : Nat) (h : Bool) (r : Int) : Int :=
  let m : Int := (qInt - 1) / (2 * (gamma2 : Int))
  let (r1, r0) := decompose gamma2 r
  if !h then r1
  else if r0 > 0 then (r1 + 1) % m
  else (r1 - 1) % m

/-- Helper: exact divisibility of qInt - 1 by 2 * gamma2. -/
private theorem q_sub_one_eq_mul (gamma2 : Nat) (hdvd : (2 * gamma2) ∣ (q - 1)) :
    qInt - 1 = ((qInt - 1) / (2 * (gamma2 : Int))) * (2 * (gamma2 : Int)) := by
  rcases hdvd with ⟨k, hk⟩
  have hkInt : qInt - 1 = (k : Int) * (2 * (gamma2 : Int)) := by
    have hq1 : qInt - 1 = ((q - 1 : Nat) : Int) := by decide
    rw [hq1, hk]
    push_cast
    rw [Int.mul_comm]
  by_cases hg : gamma2 = 0
  · subst hg; simp [q] at hk
  · have hpos : (2 * (gamma2 : Int)) ≠ 0 := by omega
    have hdiv : (qInt - 1) / (2 * (gamma2 : Int)) = (k : Int) := by
      rw [hkInt, Int.mul_ediv_cancel _ hpos]
    rw [hdiv, hkInt]

theorem decompose_reconstruct (gamma2 : Nat) (r : Int) (hg : 0 < gamma2) :
    ((decompose gamma2 r).1 * (2 * (gamma2 : Int)) + (decompose gamma2 r).2) % qInt = r % qInt := by
  unfold decompose
  dsimp only
  have hcongr := modPlusMinus_congr (r % qInt) gamma2 hg
  have hdiv := Int.mul_ediv_add_emod (r % qInt - modPlusMinus (r % qInt) gamma2) (2 * (gamma2 : Int))
  split
  · rename_i hwrap
    have hval : 0 * (2 * (gamma2 : Int)) + (modPlusMinus (r % qInt) gamma2 - 1) =
        r % qInt + (-1) * qInt := by omega
    rw [hval, Int.add_mul_emod_self_right, Int.emod_emod]
  · have hmul : (r % qInt - modPlusMinus (r % qInt) gamma2) / (2 * (gamma2 : Int)) * (2 * (gamma2 : Int)) =
        (2 * (gamma2 : Int)) * ((r % qInt - modPlusMinus (r % qInt) gamma2) / (2 * (gamma2 : Int))) :=
      Int.mul_comm _ _
    have hval : (r % qInt - modPlusMinus (r % qInt) gamma2) / (2 * (gamma2 : Int)) * (2 * (gamma2 : Int)) +
        modPlusMinus (r % qInt) gamma2 = r % qInt := by omega
    rw [hval, Int.emod_emod]

theorem decompose_bounds (gamma2 : Nat) (r : Int)
    (hg : 0 < gamma2) (hdvd : (2 * gamma2) ∣ (q - 1)) :
    let m : Int := (qInt - 1) / (2 * (gamma2 : Int))
    0 ≤ (decompose gamma2 r).1 ∧
    (decompose gamma2 r).1 < m ∧
    -(gamma2 : Int) ≤ (decompose gamma2 r).2 ∧
    (decompose gamma2 r).2 ≤ (gamma2 : Int) ∧
    ((decompose gamma2 r).1 ≠ 0 → -(gamma2 : Int) < (decompose gamma2 r).2) := by
  have hm_eq := q_sub_one_eq_mul gamma2 hdvd
  generalize hm_def : (qInt - 1) / (2 * (gamma2 : Int)) = m at hm_eq ⊢
  have hm_pos : 0 < m := by
    have hq : qInt = 8380417 := rfl
    apply Classical.byContradiction
    intro hle
    have : m * (2 * (gamma2 : Int)) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  unfold decompose
  dsimp only
  have hr_lo : 0 ≤ r % qInt := Int.emod_nonneg r (by decide)
  have hr_hi : r % qInt < qInt := Int.emod_lt_of_pos r (by decide)
  have ⟨hb_lo, hb_hi⟩ := modPlusMinus_bounds (r % qInt) gamma2 hg
  have hcongr := modPlusMinus_congr (r % qInt) gamma2 hg
  have hdiv := Int.mul_ediv_add_emod (r % qInt - modPlusMinus (r % qInt) gamma2) (2 * (gamma2 : Int))
  split
  · rename_i hwrap
    exact ⟨by omega, by omega, by omega, by omega, fun hne => by contradiction⟩
  · rename_i hnowrap
    generalize hr1_def : (r % qInt - modPlusMinus (r % qInt) gamma2) / (2 * (gamma2 : Int)) = r1 at hdiv ⊢
    have hmul : r1 * (2 * (gamma2 : Int)) = r % qInt - modPlusMinus (r % qInt) gamma2 := by
      rw [Int.mul_comm]; omega
    have hr1_nonneg : 0 ≤ r1 := by
      apply Classical.byContradiction
      intro hneg
      have hle : r1 ≤ -1 := by omega
      have := Int.mul_le_mul_of_nonneg_right hle (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      omega
    have hr1_lt : r1 < m := by
      apply Classical.byContradiction
      intro hge
      have hge' : m ≤ r1 := by omega
      have hmul_ge := Int.mul_le_mul_of_nonneg_right hge' (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      have hgt_m : m + 1 ≤ r1 := by
        apply Classical.byContradiction
        intro hnot
        have heq : r1 = m := by omega
        rw [heq] at hmul
        omega
      have hmul_ge2 := Int.mul_le_mul_of_nonneg_right hgt_m (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      have hlin : (m + 1) * (2 * (gamma2 : Int)) = m * (2 * (gamma2 : Int)) + 2 * (gamma2 : Int) := by
        rw [Int.add_mul, Int.one_mul]
      omega
    exact ⟨hr1_nonneg, hr1_lt, by omega, hb_hi, fun _ => hb_lo⟩

/-- Characterization of highBits from any representation u ≡ k * (2*gamma2) + s (mod q)
    with 0 ≤ k < m and -gamma2 < s ≤ gamma2. -/
private theorem highBits_of_repr (gamma2 : Nat) (u k s : Int)
    (hg : 0 < gamma2) (hdvd : (2 * gamma2) ∣ (q - 1))
    (hk0 : 0 ≤ k) (hkm : k < (qInt - 1) / (2 * (gamma2 : Int)))
    (hs0 : -(gamma2 : Int) < s) (hs1 : s ≤ (gamma2 : Int))
    (hcongr : u % qInt = (k * (2 * (gamma2 : Int)) + s) % qInt) :
    highBits gamma2 u = k := by
  have hm_eq := q_sub_one_eq_mul gamma2 hdvd
  generalize hm_def : (qInt - 1) / (2 * (gamma2 : Int)) = m at hm_eq hkm
  unfold highBits decompose
  dsimp only
  rw [hcongr]
  by_cases hks : 0 ≤ k * (2 * (gamma2 : Int)) + s
  · have hlt_q : k * (2 * (gamma2 : Int)) + s < qInt := by
      have hkm1 : k + 1 ≤ m := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hkm1 (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      have hlin : (k + 1) * (2 * (gamma2 : Int)) = k * (2 * (gamma2 : Int)) + 2 * (gamma2 : Int) := by
        rw [Int.add_mul, Int.one_mul]
      omega
    have hmodq : (k * (2 * (gamma2 : Int)) + s) % qInt = k * (2 * (gamma2 : Int)) + s :=
      Int.emod_eq_of_lt hks hlt_q
    rw [hmodq]
    have hmp : modPlusMinus (k * (2 * (gamma2 : Int)) + s) gamma2 = s := by
      unfold modPlusMinus
      rw [Int.mul_add_emod_self_right]
      by_cases hspos : 0 ≤ s
      · have hsm : s % (2 * (gamma2 : Int)) = s := Int.emod_eq_of_lt hspos (by omega)
        rw [hsm]; split <;> omega
      · have hsm : s % (2 * (gamma2 : Int)) = s + 2 * (gamma2 : Int) := by
          have : s % (2 * (gamma2 : Int)) = (s + 1 * (2 * (gamma2 : Int))) % (2 * (gamma2 : Int)) := by
            rw [Int.add_mul_emod_self_right]
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rw [hsm]; split <;> omega
    rw [hmp]
    have hdiff : k * (2 * (gamma2 : Int)) + s - s = k * (2 * (gamma2 : Int)) := by omega
    rw [hdiff]
    have hlt_q1 : k * (2 * (gamma2 : Int)) < qInt - 1 := by
      have hkm1 : k + 1 ≤ m := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hkm1 (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      have hlin : (k + 1) * (2 * (gamma2 : Int)) = k * (2 * (gamma2 : Int)) + 2 * (gamma2 : Int) := by
        rw [Int.add_mul, Int.one_mul]
      omega
    split
    · omega
    · exact Int.mul_ediv_cancel k (by omega)
  · have hk_zero : k = 0 := by
      apply Classical.byContradiction
      intro hne
      have hk1 : 1 ≤ k := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hk1 (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      omega
    subst hk_zero
    have h2g : 2 * (gamma2 : Int) ≤ qInt - 1 := by
      have hm1 : 1 ≤ m := by omega
      have := Int.mul_le_mul_of_nonneg_right hm1 (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
      omega
    have hmodq : (0 * (2 * (gamma2 : Int)) + s) % qInt = qInt + s := by
      have : (0 * (2 * (gamma2 : Int)) + s) % qInt = (s + 1 * qInt) % qInt := by
        rw [Int.add_mul_emod_self_right]; congr 1; omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [hmodq]
    have hmp : modPlusMinus (qInt + s) gamma2 = s + 1 := by
      unfold modPlusMinus
      have hrew : qInt + s = m * (2 * (gamma2 : Int)) + (s + 1) := by omega
      rw [hrew, Int.mul_add_emod_self_right]
      by_cases hs1' : s + 1 = 0
      · rw [hs1']; simp; omega
      · have hsm : (s + 1) % (2 * (gamma2 : Int)) = (s + 1) + 2 * (gamma2 : Int) := by
          have : (s + 1) % (2 * (gamma2 : Int)) = ((s + 1) + 1 * (2 * (gamma2 : Int))) % (2 * (gamma2 : Int)) := by
            rw [Int.add_mul_emod_self_right]
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rw [hsm]; split <;> omega
    rw [hmp]
    split
    · rfl
    · omega

/-- Helper: wrap-around characterization for s = -gamma2, k = 0:
    u ≡ -gamma2 (mod q) has highBits = 0. -/
private theorem highBits_neg_gamma2 (gamma2 : Nat) (u : Int)
    (hg : 0 < gamma2) (hdvd : (2 * gamma2) ∣ (q - 1))
    (hcongr : u % qInt = (-(gamma2 : Int)) % qInt) :
    highBits gamma2 u = 0 := by
  have hm_eq := q_sub_one_eq_mul gamma2 hdvd
  generalize hm_def : (qInt - 1) / (2 * (gamma2 : Int)) = m at hm_eq
  have h2g_le : 2 * (gamma2 : Int) ≤ qInt - 1 := by
    have hm1 : 1 ≤ m := by
      apply Classical.byContradiction
      intro hle
      have hq : qInt = 8380417 := rfl
      have : m * (2 * (gamma2 : Int)) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_right hm1 (show (0 : Int) ≤ 2 * (gamma2 : Int) by omega)
    omega
  unfold highBits decompose
  dsimp only
  rw [hcongr]
  have hmodq : (-(gamma2 : Int)) % qInt = qInt - (gamma2 : Int) := by
    have : (-(gamma2 : Int)) % qInt = (-(gamma2 : Int) + 1 * qInt) % qInt := by
      rw [Int.add_mul_emod_self_right]
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [hmodq]
  have hmp : modPlusMinus (qInt - (gamma2 : Int)) gamma2 = -(gamma2 : Int) + 1 := by
    unfold modPlusMinus
    have hrew : qInt - (gamma2 : Int) = (m - 1) * (2 * (gamma2 : Int)) + ((gamma2 : Int) + 1) := by
      have hlin : (m - 1) * (2 * (gamma2 : Int)) = m * (2 * (gamma2 : Int)) - 2 * (gamma2 : Int) := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    rw [hrew, Int.mul_add_emod_self_right]
    by_cases hg1 : gamma2 = 1
    · subst hg1; decide
    · have hsm : ((gamma2 : Int) + 1) % (2 * (gamma2 : Int)) = (gamma2 : Int) + 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsm]; split <;> omega
  rw [hmp]
  split
  · rfl
  · omega

/-- FIPS 204 Hint Soundness Theorem:
    Whenever |z| ≤ gamma2, UseHint(MakeHint(z, r), r) = HighBits(r + z). -/
theorem useHint_makeHint_sound (gamma2 : Nat) (r z : Int)
    (hg : 0 < gamma2) (hdvd : (2 * gamma2) ∣ (q - 1))
    (hlo : -(gamma2 : Int) ≤ z) (hhi : z ≤ (gamma2 : Int)) :
    useHint gamma2 (makeHint gamma2 z r) r = highBits gamma2 (r + z) := by
  have hm_eq := q_sub_one_eq_mul gamma2 hdvd
  have ⟨hr1_0, hr1_m, hr0_lo, hr0_hi, hr0_strict⟩ := decompose_bounds gamma2 r hg hdvd
  have hrec := decompose_reconstruct gamma2 r hg
  unfold useHint makeHint highBits
  dsimp only
  generalize hm_def : (qInt - 1) / (2 * (gamma2 : Int)) = m at hm_eq hr1_m ⊢
  generalize hr1_def : (decompose gamma2 r).1 = r1 at hr1_0 hr1_m hr0_strict hrec ⊢
  generalize hr0_def : (decompose gamma2 r).2 = r0 at hr0_lo hr0_hi hr0_strict hrec ⊢
  by_cases heq : r1 = highBits gamma2 (r + z)
  · simp [heq, highBits]
  · have hne_bool : (r1 != (decompose gamma2 (r + z)).1) = true := by
      simp [bne_iff_ne, highBits] at heq ⊢
      exact heq
    rw [hne_bool]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrz_congr : (r + z) % qInt = (r1 * (2 * (gamma2 : Int)) + (r0 + z)) % qInt := by
      rw [Int.add_emod, ← hrec, ← Int.add_emod]
      congr 1; omega
    by_cases hr0_pos : r0 > 0
    · rw [if_pos hr0_pos]
      by_cases hsum : r0 + z ≤ (gamma2 : Int)
      · have hhb := highBits_of_repr gamma2 (r + z) r1 (r0 + z) hg hdvd hr1_0 (by rw [hm_def]; exact hr1_m) (by omega) hsum hrz_congr
        exact absurd hhb.symm heq
      · let s' := r0 + z - 2 * (gamma2 : Int)
        by_cases hwrap : r1 + 1 < m
        · have hcongr' : (r + z) % qInt = ((r1 + 1) * (2 * (gamma2 : Int)) + s') % qInt := by
            rw [hrz_congr]; congr 1
            have hlin : (r1 + 1) * (2 * (gamma2 : Int)) = r1 * (2 * (gamma2 : Int)) + 2 * (gamma2 : Int) := by
              rw [Int.add_mul, Int.one_mul]
            omega
          have hhb := highBits_of_repr gamma2 (r + z) (r1 + 1) s' hg hdvd (by omega) (by rw [hm_def]; exact hwrap) (by omega) (by omega) hcongr'
          rw [show (decompose gamma2 (r + z)).1 = highBits gamma2 (r + z) from rfl, hhb, Int.emod_eq_of_lt (by omega) hwrap]
        · have hr1_top : r1 + 1 = m := by omega
          have hmod_m : (r1 + 1) % m = 0 := by rw [hr1_top, Int.emod_self]
          rw [hmod_m]
          have hcongr_wrap : (r + z) % qInt = (0 * (2 * (gamma2 : Int)) + (s' - 1)) % qInt := by
            rw [hrz_congr]
            have hstep : r1 * (2 * (gamma2 : Int)) + (r0 + z) = (s' - 1) + 1 * qInt := by
              have hlin : (r1 + 1) * (2 * (gamma2 : Int)) = r1 * (2 * (gamma2 : Int)) + 2 * (gamma2 : Int) := by
                rw [Int.add_mul, Int.one_mul]
              rw [hr1_top] at hlin
              omega
            rw [hstep, Int.add_mul_emod_self_right]
            congr 1; omega
          by_cases hs'_eq : s' - 1 = -(gamma2 : Int)
          · have hcongr_ng : (r + z) % qInt = (-(gamma2 : Int)) % qInt := by
              rw [hcongr_wrap, hs'_eq]; simp
            exact (highBits_neg_gamma2 gamma2 (r + z) hg hdvd hcongr_ng).symm
          · have hhb := highBits_of_repr gamma2 (r + z) 0 (s' - 1) hg hdvd (by omega) (by rw [hm_def]; omega) (by omega) (by omega) hcongr_wrap
            exact hhb.symm
    · rw [if_neg hr0_pos]
      by_cases hsum : -(gamma2 : Int) < r0 + z
      · have hhb := highBits_of_repr gamma2 (r + z) r1 (r0 + z) hg hdvd hr1_0 (by rw [hm_def]; exact hr1_m) hsum (by omega) hrz_congr
        exact absurd hhb.symm heq
      · by_cases hr1_zero : r1 = 0
        · by_cases hneg_g : r0 + z = -(gamma2 : Int)
          · have hcongr_ng : (r + z) % qInt = (-(gamma2 : Int)) % qInt := by
              rw [hrz_congr, hr1_zero, hneg_g]; simp
            have hhb := highBits_neg_gamma2 gamma2 (r + z) hg hdvd hcongr_ng
            exact absurd (hr1_zero.trans hhb.symm) heq
          · have hmod_m : (r1 - 1) % m = m - 1 := by
              rw [hr1_zero]
              have : ((0 : Int) - 1) % m = (m - 1 + (-1) * m) % m := by congr 1; omega
              rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hmod_m]
            let s' := r0 + z + 2 * (gamma2 : Int) + 1
            have hcongr' : (r + z) % qInt = ((m - 1) * (2 * (gamma2 : Int)) + s') % qInt := by
              rw [hrz_congr, hr1_zero]
              have hlin : (m - 1) * (2 * (gamma2 : Int)) = m * (2 * (gamma2 : Int)) - 2 * (gamma2 : Int) := by
                rw [Int.sub_mul, Int.one_mul]
              have hstep : (m - 1) * (2 * (gamma2 : Int)) + s' = (0 * (2 * (gamma2 : Int)) + (r0 + z)) + 1 * qInt := by
                omega
              rw [hstep, Int.add_mul_emod_self_right]
            have hhb := highBits_of_repr gamma2 (r + z) (m - 1) s' hg hdvd (by omega) (by rw [hm_def]; omega) (by omega) (by omega) hcongr'
            exact hhb.symm
        · have hr0_gt := hr0_strict hr1_zero
          have hmod_m : (r1 - 1) % m = r1 - 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod_m]
          let s' := r0 + z + 2 * (gamma2 : Int)
          have hcongr' : (r + z) % qInt = ((r1 - 1) * (2 * (gamma2 : Int)) + s') % qInt := by
            rw [hrz_congr]; congr 1
            have hlin : (r1 - 1) * (2 * (gamma2 : Int)) = r1 * (2 * (gamma2 : Int)) - 2 * (gamma2 : Int) := by
              rw [Int.sub_mul, Int.one_mul]
            omega
          have hhb := highBits_of_repr gamma2 (r + z) (r1 - 1) s' hg hdvd (by omega) (by rw [hm_def]; omega) (by omega) (by omega) hcongr'
          exact hhb.symm

/-- Constructive failure counterexample when |z| > gamma2:
    for r = 0 and z = gamma2 + 1, UseHint(MakeHint(z, r), r) ≠ HighBits(r + z)
    whenever (q - 1) / (2 * gamma2) > 2. -/
theorem useHint_makeHint_fails_above_gamma2 (gamma2 : Nat)
    (hg : 0 < gamma2) (hdvd : (2 * gamma2) ∣ (q - 1))
    (hm2 : 2 < (q - 1) / (2 * gamma2)) :
    useHint gamma2 (makeHint gamma2 ((gamma2 : Int) + 1) 0) 0 ≠
      highBits gamma2 (0 + ((gamma2 : Int) + 1)) := by
  have hm_eq := q_sub_one_eq_mul gamma2 hdvd
  have hm_gt2 : 2 < (qInt - 1) / (2 * (gamma2 : Int)) := by
    have hq1 : qInt - 1 = ((q - 1 : Nat) : Int) := by decide
    have h2g : 2 * (gamma2 : Int) = ((2 * gamma2 : Nat) : Int) := by omega
    rw [hq1, h2g, ← Int.natCast_ediv]
    omega
  have hdec0 : decompose gamma2 0 = (0, 0) := by
    unfold decompose modPlusMinus
    dsimp only
    have h0q : (0 : Int) % qInt = 0 := by decide
    rw [h0q]
    have h0g : (0 : Int) % (2 * (gamma2 : Int)) = 0 := Int.zero_emod _
    rw [h0g]
    have hng : ¬((0 : Int) > (gamma2 : Int)) := by omega
    rw [if_neg hng]
    have hq : qInt = 8380417 := rfl
    have hnw : ¬((0 : Int) - 0 = qInt - 1) := by omega
    rw [if_neg hnw]
    simp
  have hhb0 : highBits gamma2 0 = 0 := by unfold highBits; rw [hdec0]
  have hhb1 : highBits gamma2 (0 + ((gamma2 : Int) + 1)) = 1 := by
    have hcongr : (0 + ((gamma2 : Int) + 1)) % qInt =
        (1 * (2 * (gamma2 : Int)) + (1 - (gamma2 : Int))) % qInt := by
      congr 1; omega
    exact highBits_of_repr gamma2 (0 + ((gamma2 : Int) + 1)) 1 (1 - (gamma2 : Int))
      hg hdvd (by omega) (by omega) (by omega) (by omega) hcongr
  unfold useHint makeHint
  rw [hhb0, hhb1, hdec0]
  dsimp only
  generalize hm_def : (qInt - 1) / (2 * (gamma2 : Int)) = m at hm_gt2 ⊢
  have hmod : ((0 : Int) - 1) % m = m - 1 := by
    have : ((0 : Int) - 1) % m = (m - 1 + (-1) * m) % m := by congr 1; omega
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have h0gt : ¬((0 : Int) > 0) := by decide
  have hne01 : ((0 : Int) != 1) = true := by decide
  rw [hne01]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0gt]
  rw [hmod]
  omega

/-- Rejection-sampling recovery theorem (FIPS 204 signing correctness):
    If |LowBits(w - v)| < gamma2 - beta and |v| ≤ beta (with 0 ≤ beta < gamma2),
    then HighBits(w - v) = HighBits(w). -/
theorem highBits_sub_eq_of_lowBits_bound (gamma2 : Nat) (w v beta : Int)
    (hg : 0 < gamma2) (hdvd : (2 * gamma2) ∣ (q - 1))
    (_hbeta0 : 0 ≤ beta) (_hbeta_lt : beta < (gamma2 : Int))
    (hv_lo : -beta ≤ v) (hv_hi : v ≤ beta)
    (hlb_lo : -((gamma2 : Int) - beta) < lowBits gamma2 (w - v))
    (hlb_hi : lowBits gamma2 (w - v) < (gamma2 : Int) - beta) :
    highBits gamma2 (w - v) = highBits gamma2 w := by
  have ⟨hr1_0, hr1_m, _, _, _⟩ := decompose_bounds gamma2 (w - v) hg hdvd
  have hrec := decompose_reconstruct gamma2 (w - v) hg
  unfold lowBits at hlb_lo hlb_hi
  unfold highBits
  generalize hr1_def : (decompose gamma2 (w - v)).1 = r1 at hr1_0 hr1_m hrec ⊢
  generalize hr0_def : (decompose gamma2 (w - v)).2 = r0 at hlb_lo hlb_hi hrec ⊢
  have hw_congr : w % qInt = (r1 * (2 * (gamma2 : Int)) + (r0 + v)) % qInt := by
    have h1 : w % qInt = ((w - v) + v) % qInt := by congr 1; omega
    rw [h1, Int.add_emod, ← hrec, ← Int.add_emod]
    congr 1; omega
  have hhb := highBits_of_repr gamma2 w r1 (r0 + v) hg hdvd hr1_0 hr1_m (by omega) (by omega) hw_congr
  exact hhb.symm

end PQAudit
