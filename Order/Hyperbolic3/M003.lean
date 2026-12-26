module

public import Order.Hyperbolic3.Statement
public import Order.Hyperbolic3.CayleyHamilton
public import Order.Hyperbolic3.M003Data

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Closed hyperbolic 3-manifold `m003(-4,3)`: defining relators and failure of `UniqueProds`

This module proves Theorems 2a (`m003Group_relators`) and 2b (`m003Group_not_uniqueProds`) of
`Order.Hyperbolic3.Statement`.

## Proof architecture

1. **Evaluation homomorphism `MCHMat → M003Quat`**: Evaluate `MPoly` at `m003Theta` and map the
   4-dimensional Cayley–Hamilton algebra `MCHMat` into `M003Quat` via the basis
   `{1, a_M, b_M, a_M b_M}`. Because `m003AVal, m003BVal` are norm-1 quaternions with traces
   `(θ, 1 + 2θ - θ³, -1 + θ + θ² - θ³)`, this map preserves `1`, addition, and multiplication, and
   intertwines word evaluation in `M003Group` with `MCHMat.evalWord`.
2. **Injectivity**: `m003Poly = X⁴ - X³ - X² + X - 1` has degree `4`, so `MPoly.eval m003Theta`
   is injective, and `{1, a_M, b_M, a_M b_M}` is upper-triangular in `{1, i, j, k}` with nonzero
   diagonal entries, so `toM003Quat` is injective.
3. **Relators and non-UP**: Pull back the single kernel-checked witness theorem `m003_ch_witness`
   from `M003Data` along `toM003Quat`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Polynomial

/-! ### Evaluation of `MPoly` and `MCHMat` -/

namespace MPoly

/-- Evaluation of `p ∈ ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)` at an element `θ` of a commutative ring. -/
def eval {R : Type*} [CommRing R] (θ : R) (p : MPoly) : R :=
  (p.c0 : R) + (p.c1 : R) * θ + (p.c2 : R) * θ ^ 2 + (p.c3 : R) * θ ^ 3

lemma eval_zero {R : Type*} [CommRing R] (θ : R) : eval θ zero = 0 := by
  simp [eval, zero]

lemma eval_one {R : Type*} [CommRing R] (θ : R) : eval θ one = 1 := by
  simp [eval, one]

lemma eval_add {R : Type*} [CommRing R] (θ : R) (p q : MPoly) :
    eval θ (add p q) = eval θ p + eval θ q := by
  simp only [eval, add, Int.cast_add]
  ring

lemma eval_sub {R : Type*} [CommRing R] (θ : R) (p q : MPoly) :
    eval θ (sub p q) = eval θ p - eval θ q := by
  simp only [eval, sub, Int.cast_sub]
  ring

lemma eval_neg {R : Type*} [CommRing R] (θ : R) (p : MPoly) :
    eval θ (neg p) = -eval θ p := by
  simp only [eval, neg, Int.cast_neg]
  ring

lemma eval_mul {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p q : MPoly) :
    eval θ (mul p q) = eval θ p * eval θ q := by
  simp only [eval, mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    (-(p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1 : R)
      - (p.c2 * q.c3 + p.c3 * q.c2 : R) * (θ + 1)
      - (p.c3 * q.c3 : R) * (θ ^ 2 + θ + 2)) * hθ

lemma eval_mulX {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p : MPoly) :
    eval θ (mulX p) = eval θ p * θ := by
  simp only [eval, mulX, Int.cast_add, Int.cast_sub]
  linear_combination -(p.c3 : R) * hθ

lemma eval_mulY {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p : MPoly) :
    eval θ (mulY p) = eval θ p * (1 + 2 * θ - θ ^ 3) := by
  simp only [eval, mulY, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    ((p.c1 : R) + (p.c2 : R) * (θ + 1) + (p.c3 : R) * (θ ^ 2 + θ)) * hθ

lemma eval_mulZ {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p : MPoly) :
    eval θ (mulZ p) = eval θ p * (-1 + θ + θ ^ 2 - θ ^ 3) := by
  simp only [eval, mulZ, Int.cast_sub, Int.cast_neg]
  linear_combination ((p.c1 : R) + (p.c2 : R) * θ + (p.c3 : R) * θ ^ 2) * hθ

/-- `MPoly.eval m003Theta` is injective on `MPoly` because `m003Poly` has degree `4`. -/
lemma eval_m003Theta_injective : Function.Injective (eval m003Theta) := by
  intro p q hpq
  let d0 : ℚ := (p.c0 - q.c0 : ℤ)
  let d1 : ℚ := (p.c1 - q.c1 : ℤ)
  let d2 : ℚ := (p.c2 - q.c2 : ℤ)
  let d3 : ℚ := (p.c3 - q.c3 : ℤ)
  let f : ℚ[X] := C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3
  have hmk : AdjoinRoot.mk m003Poly f = 0 := by
    have hsub : eval m003Theta p - eval m003Theta q = 0 := sub_eq_zero.mpr hpq
    have hval : AdjoinRoot.mk m003Poly f = eval m003Theta p - eval m003Theta q := by
      simp only [f, d0, d1, d2, d3, eval, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
        Int.cast_sub, map_sub, map_intCast, m003Theta]
      ring
    rw [hval, hsub]
  have hdvd : m003Poly ∣ f := AdjoinRoot.mk_eq_zero.mp hmk
  have hf0 : f = 0 := by
    by_contra hne
    have hdeg_le : m003Poly.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg_m : m003Poly.natDegree = 4 := by
      unfold m003Poly
      compute_degree!
    have hdeg_f : f.natDegree ≤ 3 := by
      dsimp [f]
      compute_degree!
    omega
  have hc0 : f.coeff 0 = 0 := by rw [hf0]; simp
  have hc1 : f.coeff 1 = 0 := by rw [hf0]; simp
  have hc2 : f.coeff 2 = 0 := by rw [hf0]; simp
  have hc3 : f.coeff 3 = 0 := by rw [hf0]; simp
  have h0 : p.c0 = q.c0 := by
    have : d0 = 0 := by
      simpa [f, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] using hc0
    exact sub_eq_zero.mp (Int.cast_injective (α := ℚ) this)
  have h1 : p.c1 = q.c1 := by
    have : d1 = 0 := by
      simpa [f, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] using hc1
    exact sub_eq_zero.mp (Int.cast_injective (α := ℚ) this)
  have h2 : p.c2 = q.c2 := by
    have : d2 = 0 := by
      simpa [f, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] using hc2
    exact sub_eq_zero.mp (Int.cast_injective (α := ℚ) this)
  have h3 : p.c3 = q.c3 := by
    have : d3 = 0 := by
      simpa [f, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] using hc3
    exact sub_eq_zero.mp (Int.cast_injective (α := ℚ) this)
  cases p; cases q
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

end MPoly

namespace MCHMat

/-- Evaluate `u : MCHMat` in a quaternion algebra `QuaternionAlgebra K c 0 d` at `θ, a, b`. -/
def toQuat {K : Type*} [CommRing K] {c d : K}
    (θ : K) (a b : QuaternionAlgebra K c 0 d) (u : MCHMat) : QuaternionAlgebra K c 0 d :=
  MPoly.eval θ u.k0 • (1 : QuaternionAlgebra K c 0 d) +
  MPoly.eval θ u.k1 • a +
  MPoly.eval θ u.k2 • b +
  MPoly.eval θ u.k3 • (a * b)

section ToQuat

variable {K : Type*} [CommRing K] {c d : K}

lemma toQuat_zero (θ : K) (a b : QuaternionAlgebra K c 0 d) :
    toQuat θ a b zero = 0 := by
  simp [toQuat, zero, MPoly.eval_zero]

lemma toQuat_one (θ : K) (a b : QuaternionAlgebra K c 0 d) :
    toQuat θ a b one = 1 := by
  simp [toQuat, one, MPoly.eval_one, MPoly.eval_zero]

lemma toQuat_add (θ : K) (a b : QuaternionAlgebra K c 0 d) (u v : MCHMat) :
    toQuat θ a b (add u v) = toQuat θ a b u + toQuat θ a b v := by
  simp only [toQuat, add, MPoly.eval_add]
  module

lemma toQuat_smul {θ : K} (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    (a b : QuaternionAlgebra K c 0 d) (s : MPoly) (u : MCHMat) :
    toQuat θ a b (smul s u) = MPoly.eval θ s • toQuat θ a b u := by
  simp only [toQuat, smul, MPoly.eval_mul hθ]
  module

lemma toQuat_mulA {θ : K} (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    {a b : QuaternionAlgebra K c 0 d} (ha : a * star a = 1)
    (htrA : 2 * a.re = θ) (htrB : 2 * b.re = 1 + 2 * θ - θ ^ 3)
    (htrAB : 2 * (a * b).re = -1 + θ + θ ^ 2 - θ ^ 3) (u : MCHMat) :
    toQuat θ a b u * a = toQuat θ a b (mulA u) := by
  have hzxy : 2 * (a * b).re - (2 * a.re) * (2 * b.re) = -θ := by
    rw [htrA, htrB, htrAB]
    linear_combination hθ
  simp only [toQuat, mulA, MPoly.eval_add, MPoly.eval_sub, MPoly.eval_neg,
    MPoly.eval_mulX hθ, MPoly.eval_mulY hθ, MPoly.eval_mulZ hθ]
  simp only [add_mul, smul_mul_assoc, one_mul, quat_sq_eq ha, quat_ab_mul_a ha]
  rw [quat_mul_rev (a := a) (b := b), hzxy, htrA, htrB, htrAB]
  module

lemma toQuat_mulB {θ : K} (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    {a b : QuaternionAlgebra K c 0 d} (hb : b * star b = 1)
    (htrB : 2 * b.re = 1 + 2 * θ - θ ^ 3) (u : MCHMat) :
    toQuat θ a b u * b = toQuat θ a b (mulB u) := by
  simp only [toQuat, mulB, MPoly.eval_add, MPoly.eval_neg, MPoly.eval_mulY hθ]
  simp only [add_mul, smul_mul_assoc, one_mul, quat_sq_eq hb, quat_ab_mul_b hb, htrB]
  module

lemma toQuat_mul {θ : K} (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    {a b : QuaternionAlgebra K c 0 d} (ha : a * star a = 1) (hb : b * star b = 1)
    (htrA : 2 * a.re = θ) (htrB : 2 * b.re = 1 + 2 * θ - θ ^ 3)
    (htrAB : 2 * (a * b).re = -1 + θ + θ ^ 2 - θ ^ 3) (u v : MCHMat) :
    toQuat θ a b u * toQuat θ a b v = toQuat θ a b (mul u v) := by
  rw [mul, mulQuad, toQuad, toQuat_add, toQuat_add, toQuat_add,
    toQuat_smul hθ, toQuat_smul hθ, toQuat_smul hθ, toQuat_smul hθ,
    ← toQuat_mulB hθ hb htrB (mulA u),
    ← toQuat_mulB hθ hb htrB u,
    ← toQuat_mulA hθ ha htrA htrB htrAB u]
  nth_rw 2 [toQuat]
  simp only [mul_add, mul_smul_comm, mul_one, mul_assoc]
  abel

lemma toQuat_evalWord {θ : K} (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    {a b : (QuaternionAlgebra K c 0 d)ˣ}
    (ha : a.val * star a.val = 1) (hb : b.val * star b.val = 1)
    (htrA : 2 * a.val.re = θ) (htrB : 2 * b.val.re = 1 + 2 * θ - θ ^ 3)
    (htrAB : 2 * (a.val * b.val).re = -1 + θ + θ ^ 2 - θ ^ 3) (w : List Gen) :
    (evalWordGroup a b w).val = toQuat θ a.val b.val (evalWord w) := by
  have hstepA := toQuat_mulA hθ ha htrA htrB htrAB
  have hstepB := toQuat_mulB (a := a.val) hθ hb htrB
  have hstep : ∀ (u : MCHMat) (g : Gen),
      toQuat θ a.val b.val u * (evalGen a b g).val = toQuat θ a.val b.val (step u g) := by
    intro u g
    cases g with
    | a => exact hstepA u
    | b => exact hstepB u
    | ai =>
      change toQuat θ a.val b.val u * (a⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val = _
      rw [quat_inv_eq ha, mul_sub, mul_smul_comm, mul_one, hstepA u, htrA]
      simp only [step, mulAi, mulA, toQuat, MPoly.eval_add, MPoly.eval_sub, MPoly.eval_neg,
        MPoly.eval_mulX hθ, MPoly.eval_mulY hθ, MPoly.eval_mulZ hθ]
      module
    | bi =>
      change toQuat θ a.val b.val u * (b⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val = _
      rw [quat_inv_eq hb, mul_sub, mul_smul_comm, mul_one, hstepB u, htrB]
      simp only [step, mulBi, mulB, toQuat, MPoly.eval_add, MPoly.eval_neg, MPoly.eval_mulY hθ]
      module
  have hfold : ∀ (l : List Gen) (m : (QuaternionAlgebra K c 0 d)ˣ) (u : MCHMat),
      m.val = toQuat θ a.val b.val u →
      (l.foldl (fun acc g => acc * evalGen a b g) m).val =
        toQuat θ a.val b.val (l.foldl step u) := by
    intro l
    induction l with
    | nil => intro m u hmu; exact hmu
    | cons g gs ih =>
      intro m u hmu
      simp only [List.foldl_cons]
      apply ih
      rw [Units.val_mul, hmu, hstep u g]
  apply hfold w 1 one
  exact (toQuat_one θ a.val b.val).symm

end ToQuat

end MCHMat

/-! ### Specialization to `M003Quat` and Theorems 2a–2b -/

private lemma m003Theta_rel :
    m003Theta ^ 4 - m003Theta ^ 3 - m003Theta ^ 2 + m003Theta - 1 = 0 := by
  linear_combination m003Theta_pow4

private lemma m003AVal_tr : 2 * m003AVal.re = m003Theta := by
  simp [m003AVal]
  ring

private lemma m003BVal_tr : 2 * m003BVal.re = 1 + 2 * m003Theta - m003Theta ^ 3 := by
  simp [m003BVal]
  ring

private lemma m003ABVal_tr :
    2 * (m003AVal * m003BVal).re = -1 + m003Theta + m003Theta ^ 2 - m003Theta ^ 3 := by
  change 2 * (m003AVal.re * m003BVal.re + m003C * m003AVal.imI * m003BVal.imI +
    m003D * m003AVal.imJ * m003BVal.imJ + 0 * m003D * m003AVal.imJ * m003BVal.imK -
    m003C * m003D * m003AVal.imK * m003BVal.imK) =
      -1 + m003Theta + m003Theta ^ 2 - m003Theta ^ 3
  simp only [m003AVal, m003BVal, m003C, zero_mul, mul_zero, add_zero, sub_zero]
  linear_combination (7 / 34 * m003Theta - 7 / 17) * m003Theta_rel

/-- Canonical ring-preserving map `MCHMat → M003Quat`. -/
noncomputable def toM003Quat (u : MCHMat) : M003Quat :=
  MCHMat.toQuat m003Theta m003AVal m003BVal u

lemma toM003Quat_one : toM003Quat MCHMat.one = 1 :=
  MCHMat.toQuat_one m003Theta m003AVal m003BVal

lemma toM003Quat_mul (u v : MCHMat) :
    toM003Quat u * toM003Quat v = toM003Quat (MCHMat.mul u v) :=
  MCHMat.toQuat_mul m003Theta_rel (quat_mul_star_eq_one m003AVal_norm_eq_one)
    (quat_mul_star_eq_one m003BVal_norm_eq_one)
    m003AVal_tr m003BVal_tr m003ABVal_tr u v

private lemma m003GenA_val : m003GenA.val = m003AVal := rfl

private lemma m003GenB_val : m003GenB.val = m003BVal := rfl

lemma toM003Quat_evalWord (w : List Gen) :
    (evalWordGroup m003GenA m003GenB w).val = toM003Quat (MCHMat.evalWord w) := by
  have ha : m003GenA.val * star m003GenA.val = 1 := by
    rw [m003GenA_val]; exact quat_mul_star_eq_one m003AVal_norm_eq_one
  have hb : m003GenB.val * star m003GenB.val = 1 := by
    rw [m003GenB_val]; exact quat_mul_star_eq_one m003BVal_norm_eq_one
  have htrA : 2 * m003GenA.val.re = m003Theta := by
    rw [m003GenA_val]; exact m003AVal_tr
  have htrB : 2 * m003GenB.val.re = 1 + 2 * m003Theta - m003Theta ^ 3 := by
    rw [m003GenB_val]; exact m003BVal_tr
  have htrAB :
      2 * (m003GenA.val * m003GenB.val).re = -1 + m003Theta + m003Theta ^ 2 - m003Theta ^ 3 := by
    rw [m003GenA_val, m003GenB_val]; exact m003ABVal_tr
  have h := MCHMat.toQuat_evalWord m003Theta_rel ha hb htrA htrB htrAB w
  rw [m003GenA_val, m003GenB_val] at h
  exact h

/-- `toM003Quat` is injective: `MPoly.eval m003Theta` is injective and
`{1, a_M, b_M, a_M b_M}` is `M003Field`-linearly independent in `M003Quat`. -/
lemma toM003Quat_injective : Function.Injective toM003Quat := by
  have ha1 : (1 / 2 : M003Field) ≠ 0 := by norm_num
  have hb2 : (-24 + 2 * m003Theta - 8 * m003Theta ^ 2 - 3 * m003Theta ^ 3) / 85 ≠ 0 := by
    intro h
    have hnum : (-24 + 2 * m003Theta - 8 * m003Theta ^ 2 - 3 * m003Theta ^ 3 : M003Field) = 0 := by
      have h85 : (85 : M003Field) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp h).resolve_right h85
    have hev : MPoly.eval m003Theta ⟨-24, 2, -8, -3⟩ = MPoly.eval m003Theta MPoly.zero := by
      simp only [MPoly.eval, MPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
        zero_mul, add_zero]
      linear_combination hnum
    have hzero := MPoly.eval_m003Theta_injective hev
    exact (by decide : (⟨-24, 2, -8, -3⟩ : MPoly) ≠ MPoly.zero) hzero
  intro u v huv
  have hdiff :
      (MPoly.eval m003Theta u.k0 - MPoly.eval m003Theta v.k0) • (1 : M003Quat) +
      (MPoly.eval m003Theta u.k1 - MPoly.eval m003Theta v.k1) • m003AVal +
      (MPoly.eval m003Theta u.k2 - MPoly.eval m003Theta v.k2) • m003BVal +
      (MPoly.eval m003Theta u.k3 - MPoly.eval m003Theta v.k3) • (m003AVal * m003BVal) = 0 := by
    have hsub : toM003Quat u - toM003Quat v = 0 := sub_eq_zero.mpr huv
    simp only [toM003Quat, MCHMat.toQuat] at hsub
    rw [← hsub]
    module
  obtain ⟨h0, h1, h2, h3⟩ := quat_basis_injective ha1 hb2 hdiff
  have ek0 : u.k0 = v.k0 := MPoly.eval_m003Theta_injective (sub_eq_zero.mp h0)
  have ek1 : u.k1 = v.k1 := MPoly.eval_m003Theta_injective (sub_eq_zero.mp h1)
  have ek2 : u.k2 = v.k2 := MPoly.eval_m003Theta_injective (sub_eq_zero.mp h2)
  have ek3 : u.k3 = v.k3 := MPoly.eval_m003Theta_injective (sub_eq_zero.mp h3)
  cases u; cases v
  simp only at ek0 ek1 ek2 ek3
  subst ek0 ek1 ek2 ek3
  rfl

/-- **Theorem 2a (`m003(-4,3)` relators).** -/
theorem m003Group_relators :
    m003GenA * m003GenB * m003GenA * m003GenB * m003GenA⁻¹ * m003GenB ^ 2 * m003GenA⁻¹ *
        m003GenB = 1 ∧
    (m003GenA ^ 2 * m003GenB * m003GenA⁻¹ * m003GenB) ^ 3 * m003GenA ^ 2 * m003GenB⁻¹ = 1 := by
  obtain ⟨hrel1, hrel2, -, -, -⟩ := m003_ch_witness
  constructor
  · apply Units.ext
    have hw :
        m003GenA * m003GenB * m003GenA * m003GenB * m003GenA⁻¹ * m003GenB ^ 2 * m003GenA⁻¹ *
          m003GenB = evalWordGroup m003GenA m003GenB m003Rel1 := by
      simp [evalWordGroup, evalGen, m003Rel1, pow_two, mul_assoc]
    rw [hw, toM003Quat_evalWord, hrel1, toM003Quat_one, Units.val_one]
  · apply Units.ext
    have hw :
        (m003GenA ^ 2 * m003GenB * m003GenA⁻¹ * m003GenB) ^ 3 * m003GenA ^ 2 * m003GenB⁻¹ =
          evalWordGroup m003GenA m003GenB m003Rel2 := by
      simp [evalWordGroup, evalGen, m003Rel2, pow_succ, pow_zero, mul_assoc]
    rw [hw, toM003Quat_evalWord, hrel2, toM003Quat_one, Units.val_one]

/-- **Theorem 2b (`m003(-4,3)` fails `UniqueProds`).** -/
theorem m003Group_not_uniqueProds : ¬ UniqueProds M003Group := by
  obtain ⟨-, -, hA_inj, hB_inj, hcoll⟩ := m003_ch_witness
  let fA : Fin 15 → M003Group := fun i =>
    ⟨evalWordGroup m003GenA m003GenB (m003AWord i),
      evalWordGroup_mem_closure m003GenA m003GenB (m003AWord i)⟩
  let fB : Fin 21 → M003Group := fun j =>
    ⟨evalWordGroup m003GenA m003GenB (m003BWord j),
      evalWordGroup_mem_closure m003GenA m003GenB (m003BWord j)⟩
  refine not_uniqueProds_of_indexed_witness fA fB ?_ ?_ ?_
  · intro i₁ i₂ h
    have hv : (evalWordGroup m003GenA m003GenB (m003AWord i₁)).val =
        (evalWordGroup m003GenA m003GenB (m003AWord i₂)).val :=
      congrArg (fun x : M003Group => x.1.val) h
    rw [toM003Quat_evalWord, toM003Quat_evalWord] at hv
    exact hA_inj (toM003Quat_injective hv)
  · intro j₁ j₂ h
    have hv : (evalWordGroup m003GenA m003GenB (m003BWord j₁)).val =
        (evalWordGroup m003GenA m003GenB (m003BWord j₂)).val :=
      congrArg (fun x : M003Group => x.1.val) h
    rw [toM003Quat_evalWord, toM003Quat_evalWord] at hv
    exact hB_inj (toM003Quat_injective hv)
  · intro i j
    obtain ⟨hne, hmul⟩ := hcoll i j
    refine ⟨(m003Partner i j).1, (m003Partner i j).2, hne, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (evalWordGroup m003GenA m003GenB (m003AWord (m003Partner i j).1)).val *
        (evalWordGroup m003GenA m003GenB (m003BWord (m003Partner i j).2)).val =
      (evalWordGroup m003GenA m003GenB (m003AWord i)).val *
        (evalWordGroup m003GenA m003GenB (m003BWord j)).val
    rw [toM003Quat_evalWord, toM003Quat_evalWord, toM003Quat_evalWord, toM003Quat_evalWord,
      toM003Quat_mul, toM003Quat_mul, hmul]

end Collision.CraiLin.Proof
