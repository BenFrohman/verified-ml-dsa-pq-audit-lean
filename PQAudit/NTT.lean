import PQAudit.Params

namespace PQAudit

/-- Canonical representative in [0, q - 1]. -/
def modQ (x : Int) : Int := x % qInt

theorem modQ_idem (x : Int) : modQ (modQ x) = modQ x := Int.emod_emod x qInt

private theorem inv2_mul_two_modQ : ((inv2 : Int) * 2) % qInt = 1 := by decide

/-- Cooley-Tukey forward NTT butterfly over Z_q. -/
def ctButterfly (w a b : Int) : Int × Int :=
  (modQ (a + w * b), modQ (a - w * b))

/-- Gentleman-Sande inverse NTT butterfly over Z_q. -/
def gsInvButterfly (wInv x y : Int) : Int × Int :=
  (modQ ((inv2 : Int) * (x + y)), modQ ((inv2 : Int) * wInv * (x - y)))

theorem butterfly_inv_left (w a b : Int) :
    modQ ((inv2 : Int) * ((ctButterfly w a b).1 + (ctButterfly w a b).2)) = modQ a := by
  unfold ctButterfly modQ
  have h1 : ((inv2 : Int) * ((a + w * b) % qInt + (a - w * b) % qInt)) % qInt =
      ((inv2 : Int) * ((a + w * b) + (a - w * b))) % qInt := by
    rw [Int.mul_emod, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
  rw [h1]
  have h2 : (inv2 : Int) * ((a + w * b) + (a - w * b)) = ((inv2 : Int) * 2) * a := by
    have hsum : (a + w * b) + (a - w * b) = 2 * a := by omega
    rw [hsum, Int.mul_assoc]
  rw [h2, Int.mul_emod, inv2_mul_two_modQ, Int.one_mul, Int.emod_emod]

theorem butterfly_inv_right (w wInv a b : Int) (hw : (w * wInv) % qInt = 1) :
    modQ ((inv2 : Int) * wInv * ((ctButterfly w a b).1 - (ctButterfly w a b).2)) = modQ b := by
  unfold ctButterfly modQ
  have h1 : ((inv2 : Int) * wInv * ((a + w * b) % qInt - (a - w * b) % qInt)) % qInt =
      ((inv2 : Int) * wInv * ((a + w * b) - (a - w * b))) % qInt := by
    rw [Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod, ← Int.mul_emod]
  rw [h1]
  have h2 : (inv2 : Int) * wInv * ((a + w * b) - (a - w * b)) =
      ((inv2 : Int) * 2) * ((w * wInv) * b) := by
    have hdiff : (a + w * b) - (a - w * b) = 2 * (w * b) := by omega
    rw [hdiff]
    calc
      (inv2 : Int) * wInv * (2 * (w * b))
          = (inv2 : Int) * (wInv * (2 * (w * b))) := by rw [Int.mul_assoc]
      _ = (inv2 : Int) * (2 * (wInv * (w * b))) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm wInv 2, Int.mul_assoc]
      _ = ((inv2 : Int) * 2) * (wInv * (w * b)) := by rw [Int.mul_assoc]
      _ = ((inv2 : Int) * 2) * ((w * wInv) * b) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm wInv w]
  rw [h2, Int.mul_emod, inv2_mul_two_modQ, Int.one_mul, Int.emod_emod]
  rw [Int.mul_emod, hw, Int.one_mul, Int.emod_emod]

theorem butterfly_roundtrip (w wInv a b : Int) (hw : (w * wInv) % qInt = 1) :
    gsInvButterfly wInv (ctButterfly w a b).1 (ctButterfly w a b).2 = (modQ a, modQ b) := by
  unfold gsInvButterfly
  exact Prod.ext (butterfly_inv_left w a b) (butterfly_inv_right w wInv a b hw)

/-- Forward NTT butterfly layer across two equal-length halves. -/
def ctLayer (w : Int) : List Int → List Int → List Int × List Int
  | [], _ => ([], [])
  | _, [] => ([], [])
  | a :: as, b :: bs =>
    let (x, y) := ctButterfly w a b
    let (xs, ys) := ctLayer w as bs
    (x :: xs, y :: ys)

/-- Inverse NTT butterfly layer across two equal-length halves. -/
def gsInvLayer (wInv : Int) : List Int → List Int → List Int × List Int
  | [], _ => ([], [])
  | _, [] => ([], [])
  | x :: xs, y :: ys =>
    let (a, b) := gsInvButterfly wInv x y
    let (as, bs) := gsInvLayer wInv xs ys
    (a :: as, b :: bs)

theorem ntt_layer_roundtrip (w wInv : Int) (hw : (w * wInv) % qInt = 1) :
    ∀ (xs ys : List Int), xs.length = ys.length →
      gsInvLayer wInv (ctLayer w xs ys).1 (ctLayer w xs ys).2 = (xs.map modQ, ys.map modQ)
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simpa using h
    have ih := ntt_layer_roundtrip w wInv hw as bs hlen
    have hbt := butterfly_roundtrip w wInv a b hw
    unfold ctLayer gsInvLayer
    dsimp only
    rw [hbt, ih]; rfl

/-- Every odd power zeta^(2k+1) is a root of X^256 + 1 ≡ 0 (mod q),
    defining the 256 evaluation points of the FIPS 204 negacyclic NTT. -/
theorem negacyclic_eval_root (k : Nat) :
    powMod (powMod zeta (2 * k + 1) q) 256 q = q - 1 := by
  rw [← powMod_mul, Nat.mul_comm (2 * k + 1) 256, powMod_mul, zeta_pow_256]
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hexp, powMod_add, ih]
    have hsq : powMod (q - 1) 2 q = 1 := by decide
    rw [hsq]
    decide

/-- Geometric sum ∑_{i=0}^{n-1} r^i modulo q. -/
def geomSumMod (r : Int) : Nat → Int
  | 0 => 0
  | n + 1 => modQ (geomSumMod r n + r ^ n)

theorem geom_sum_telescoping (r : Int) (n : Nat) :
    ((r - 1) * geomSumMod r n) % qInt = (r ^ n - 1) % qInt := by
  induction n with
  | zero =>
    simp [geomSumMod]
  | succ n ih =>
    unfold geomSumMod modQ
    have h1 : ((r - 1) * ((geomSumMod r n + r ^ n) % qInt)) % qInt =
        ((r - 1) * (geomSumMod r n + r ^ n)) % qInt := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1, Int.mul_add, Int.add_emod, ih, ← Int.add_emod]
    congr 1
    have hpow : r ^ (n + 1) = r ^ n * r := Int.pow_succ r n
    rw [hpow, Int.sub_mul, Int.one_mul, Int.mul_comm r (r ^ n)]
    omega

/-- Root-of-unity orthogonality: for any r with (r - 1) invertible mod q and r^n ≡ 1 (mod q),
    the geometric sum ∑_{i=0}^{n-1} r^i ≡ 0 (mod q). -/
theorem root_orthogonality_sum (r invR1 : Int) (n : Nat)
    (hinv : ((r - 1) * invR1) % qInt = 1)
    (hroot : (r ^ n) % qInt = 1) :
    geomSumMod r n % qInt = 0 := by
  have htel := geom_sum_telescoping r n
  have hzero : (r ^ n - 1) % qInt = 0 := by
    rw [Int.sub_emod, hroot]
    decide
  rw [hzero] at htel
  calc
    geomSumMod r n % qInt
        = (1 * geomSumMod r n) % qInt := by rw [Int.one_mul]
    _ = ((((r - 1) * invR1) % qInt) * geomSumMod r n) % qInt := by rw [hinv]
    _ = (((r - 1) * invR1) * geomSumMod r n) % qInt := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = (invR1 * ((r - 1) * geomSumMod r n)) % qInt := by
          congr 1
          rw [Int.mul_comm (r - 1) invR1, Int.mul_assoc]
    _ = (invR1 * (((r - 1) * geomSumMod r n) % qInt)) % qInt := by
          simp only [Int.mul_emod, Int.emod_emod]
    _ = (invR1 * 0) % qInt := by rw [htel]
    _ = 0 := by simp

/-- Polynomial evaluation ∑_{i} p_i r^i modulo q (Horner form). -/
def evalPolyMod (r : Int) : List Int → Int
  | [] => 0
  | c :: cs => modQ (c + r * evalPolyMod r cs)

/-- Coefficientwise polynomial addition modulo q. -/
def polyAddMod : List Int → List Int → List Int
  | [], q => q.map modQ
  | p, [] => p.map modQ
  | a :: as, b :: bs => modQ (a + b) :: polyAddMod as bs

/-- Polynomial scalar multiplication modulo q. -/
def polyScaleMod (s : Int) (p : List Int) : List Int :=
  p.map (fun c => modQ (s * c))

/-- Polynomial convolution multiplication modulo q. -/
def polyMulMod : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddMod (polyScaleMod a q) (0 :: polyMulMod as q)

theorem evalPolyMod_map_modQ (r : Int) (p : List Int) :
    evalPolyMod r (p.map modQ) = evalPolyMod r p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map, evalPolyMod, ih, modQ]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

theorem evalPolyMod_modQ (r : Int) (p : List Int) :
    modQ (evalPolyMod r p) = evalPolyMod r p := by
  cases p with
  | nil => unfold evalPolyMod modQ; decide
  | cons c cs => exact Int.emod_emod _ qInt

theorem evalPolyMod_add (r : Int) :
    ∀ (p1 p2 : List Int),
      evalPolyMod r (polyAddMod p1 p2) = modQ (evalPolyMod r p1 + evalPolyMod r p2)
  | [], p2 => by
    simp only [polyAddMod, evalPolyMod, Int.zero_add, evalPolyMod_map_modQ, evalPolyMod_modQ]
  | a :: as, [] => by
    simp only [polyAddMod, evalPolyMod, Int.add_zero, evalPolyMod_map_modQ]
    exact (evalPolyMod_modQ r (a :: as)).symm
  | a :: as, b :: bs => by
    have ih := evalPolyMod_add r as bs
    simp only [polyAddMod, evalPolyMod, ih, modQ]
    have hstep :
        ((a + b) % qInt + r * ((evalPolyMod r as + evalPolyMod r bs) % qInt)) % qInt =
        ((a + b) + r * (evalPolyMod r as + evalPolyMod r bs)) % qInt := by
      rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    have hstep2 :
        ((a + r * evalPolyMod r as) % qInt + (b + r * evalPolyMod r bs) % qInt) % qInt =
        ((a + r * evalPolyMod r as) + (b + r * evalPolyMod r bs)) % qInt := by
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    rw [hstep, hstep2, Int.mul_add]
    congr 1; omega

theorem evalPolyMod_scale (r s : Int) (p : List Int) :
    evalPolyMod r (polyScaleMod s p) = modQ (s * evalPolyMod r p) := by
  induction p with
  | nil => simp [polyScaleMod, evalPolyMod, modQ]
  | cons c cs ih =>
    simp only [polyScaleMod, List.map, evalPolyMod, ih, modQ] at *
    have h1 : ((s * c) % qInt + r * ((s * evalPolyMod r cs) % qInt)) % qInt =
        (s * c + r * (s * evalPolyMod r cs)) % qInt := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have h2 : (s * ((c + r * evalPolyMod r cs) % qInt)) % qInt =
        (s * (c + r * evalPolyMod r cs)) % qInt := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1, h2, Int.mul_add]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm r s, Int.mul_assoc]

theorem evalPolyMod_mul (r : Int) (p1 p2 : List Int) :
    evalPolyMod r (polyMulMod p1 p2) = modQ (evalPolyMod r p1 * evalPolyMod r p2) := by
  induction p1 with
  | nil => simp [polyMulMod, evalPolyMod, modQ]
  | cons a as ih =>
    simp only [polyMulMod, evalPolyMod_add, evalPolyMod_scale, evalPolyMod, ih, modQ]
    have h1 : ((a * evalPolyMod r p2) % qInt +
        (0 + r * ((evalPolyMod r as * evalPolyMod r p2) % qInt)) % qInt) % qInt =
        (a * evalPolyMod r p2 + r * (evalPolyMod r as * evalPolyMod r p2)) % qInt := by
      simp only [Int.zero_add, Int.add_emod, Int.mul_emod, Int.emod_emod]
    have h2 : (((a + r * evalPolyMod r as) % qInt) * evalPolyMod r p2) % qInt =
        ((a + r * evalPolyMod r as) * evalPolyMod r p2) % qInt := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1, h2, Int.add_mul, Int.mul_assoc]

/-- The cyclotomic negacyclic modulus polynomial X^n + 1 as a coefficient list. -/
def xPowPlusOne (n : Nat) : List Int :=
  match n with
  | 0 => [2]
  | m + 1 => 1 :: (List.replicate m 0 ++ [1])

private theorem evalPolyMod_replicate_zero_append (r : Int) (m : Nat) :
    evalPolyMod r (List.replicate m 0 ++ [1]) = modQ (r ^ m) := by
  induction m with
  | zero =>
    simp [evalPolyMod, modQ]
  | succ m ih =>
    simp only [List.replicate, List.cons_append, evalPolyMod, ih, Int.zero_add, modQ]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    congr 1
    have hpow : r ^ (m + 1) = r ^ m * r := Int.pow_succ r m
    rw [hpow, Int.mul_comm]

/-- Evaluation at any root r of X^n + 1 ≡ 0 (mod q) annihilates the ideal (X^n + 1),
    confirming that evaluation factors as a ring homomorphism from R_q = Z_q[X]/(X^n + 1) to Z_q. -/
theorem evalPolyMod_ideal_vanishes (r : Int) (n : Nat) (hn : 0 < n)
    (hroot : (r ^ n) % qInt = qInt - 1) (h : List Int) :
    evalPolyMod r (polyMulMod h (xPowPlusOne n)) = 0 := by
  rw [evalPolyMod_mul]
  cases n with
  | zero => omega
  | succ m =>
    have hxp : evalPolyMod r (xPowPlusOne (m + 1)) = 0 := by
      unfold xPowPlusOne evalPolyMod
      rw [evalPolyMod_replicate_zero_append]
      unfold modQ
      have h1 : (1 + r * (r ^ m % qInt)) % qInt = (1 + r ^ (m + 1)) % qInt := by
        rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
        congr 2
        have hpow : r ^ (m + 1) = r ^ m * r := Int.pow_succ r m
        rw [hpow, Int.mul_comm]
      rw [h1, Int.add_emod, hroot]
      decide
    rw [hxp, Int.mul_zero]
    unfold modQ; decide

end PQAudit
