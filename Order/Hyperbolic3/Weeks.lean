module

public import Order.Hyperbolic3.Statement
public import Order.Hyperbolic3.CayleyHamilton
public import Order.Hyperbolic3.WeeksData

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Weeks manifold `m003(-3,1)`: defining relators and failure of `UniqueProds`

This module proves Theorems 1a (`weeksGroup_relators`) and 1b (`weeksGroup_not_uniqueProds`) of
`Order.Hyperbolic3.Statement`.

## Proof architecture

1. **Evaluation homomorphism `WCHMat → WeeksQuat`**: Evaluate `WPoly` at `weeksTheta` and map the
   4-dimensional Cayley–Hamilton algebra `WCHMat` into `WeeksQuat` via the basis
   `{1, a_W, b_W, a_W b_W}`. Because `weeksAVal, weeksBVal` are norm-1 quaternions with traces
   `(θ, θ, θ² - θ)`, this map preserves `1`, addition, and multiplication, and intertwines word
   evaluation in `WeeksGroup` with `WCHMat.evalWord`.
2. **Injectivity**: `weeksPoly = X³ - X - 1` has degree `3`, so `WPoly.eval weeksTheta` is
   injective, and `{1, a_W, b_W, a_W b_W}` is upper-triangular in `{1, i, j, k}` with nonzero
   diagonal entries, so `toWeeksQuat` is injective.
3. **Relators and non-UP**: Pull back the single kernel-checked witness theorem `weeks_ch_witness`
   from `WeeksData` along `toWeeksQuat`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Polynomial

/-! ### Evaluation of `WPoly` and `WCHMat` -/

namespace WPoly

/-- Evaluation of `p ∈ ℤ[θ] / (θ³ - θ - 1)` at an element `θ` of a commutative ring `R`. -/
def eval {R : Type*} [CommRing R] (θ : R) (p : WPoly) : R :=
  (p.c0 : R) + (p.c1 : R) * θ + (p.c2 : R) * θ ^ 2

lemma eval_zero {R : Type*} [CommRing R] (θ : R) : eval θ zero = 0 := by
  simp [eval, zero]

lemma eval_one {R : Type*} [CommRing R] (θ : R) : eval θ one = 1 := by
  simp [eval, one]

lemma eval_add {R : Type*} [CommRing R] (θ : R) (p q : WPoly) :
    eval θ (add p q) = eval θ p + eval θ q := by
  simp only [eval, add, Int.cast_add]
  ring

lemma eval_sub {R : Type*} [CommRing R] (θ : R) (p q : WPoly) :
    eval θ (sub p q) = eval θ p - eval θ q := by
  simp only [eval, sub, Int.cast_sub]
  ring

lemma eval_neg {R : Type*} [CommRing R] (θ : R) (p : WPoly) :
    eval θ (neg p) = -eval θ p := by
  simp only [eval, neg, Int.cast_neg]
  ring

lemma eval_mul {R : Type*} [CommRing R] {θ : R} (hθ : θ ^ 3 - θ - 1 = 0) (p q : WPoly) :
    eval θ (mul p q) = eval θ p * eval θ q := by
  simp only [eval, mul, Int.cast_add, Int.cast_mul]
  linear_combination
    (-(p.c1 * q.c2 + p.c2 * q.c1 : R) - (p.c2 * q.c2 : R) * θ) * hθ

lemma eval_mulX {R : Type*} [CommRing R] {θ : R} (hθ : θ ^ 3 - θ - 1 = 0) (p : WPoly) :
    eval θ (mulX p) = eval θ p * θ := by
  simp only [eval, mulX, Int.cast_add]
  linear_combination -(p.c2 : R) * hθ

lemma eval_mulZ {R : Type*} [CommRing R] {θ : R} (hθ : θ ^ 3 - θ - 1 = 0) (p : WPoly) :
    eval θ (mulZ p) = eval θ p * (θ ^ 2 - θ) := by
  simp only [eval, mulZ, Int.cast_add, Int.cast_sub]
  linear_combination (-(p.c1 : R) + (p.c2 : R) * (1 - θ)) * hθ

/-- `WPoly.eval weeksTheta` is injective on `WPoly` because `weeksPoly` has degree `3`. -/
lemma eval_weeksTheta_injective : Function.Injective (eval weeksTheta) := by
  intro p q hpq
  let d0 : ℚ := (p.c0 - q.c0 : ℤ)
  let d1 : ℚ := (p.c1 - q.c1 : ℤ)
  let d2 : ℚ := (p.c2 - q.c2 : ℤ)
  let f : ℚ[X] := C d0 + C d1 * X + C d2 * X ^ 2
  have hmk : AdjoinRoot.mk weeksPoly f = 0 := by
    have hsub : eval weeksTheta p - eval weeksTheta q = 0 := sub_eq_zero.mpr hpq
    have hval : AdjoinRoot.mk weeksPoly f = eval weeksTheta p - eval weeksTheta q := by
      simp only [f, d0, d1, d2, eval, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
        Int.cast_sub, map_sub, map_intCast, weeksTheta]
      ring
    rw [hval, hsub]
  have hdvd : weeksPoly ∣ f := AdjoinRoot.mk_eq_zero.mp hmk
  have hf0 : f = 0 := by
    by_contra hne
    have hdeg_le : weeksPoly.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg_w : weeksPoly.natDegree = 3 := by
      unfold weeksPoly
      compute_degree!
    have hdeg_f : f.natDegree ≤ 2 := by
      dsimp [f]
      compute_degree!
    omega
  have hc0 : f.coeff 0 = 0 := by rw [hf0]; simp
  have hc1 : f.coeff 1 = 0 := by rw [hf0]; simp
  have hc2 : f.coeff 2 = 0 := by rw [hf0]; simp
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
  cases p; cases q
  simp only at h0 h1 h2
  subst h0 h1 h2
  rfl

end WPoly

namespace WCHMat

/-- Evaluate `u : WCHMat` in a quaternion algebra `QuaternionAlgebra K c 0 d` at `θ, a, b`. -/
def toQuat {K : Type*} [CommRing K] {c d : K}
    (θ : K) (a b : QuaternionAlgebra K c 0 d) (u : WCHMat) : QuaternionAlgebra K c 0 d :=
  WPoly.eval θ u.k0 • (1 : QuaternionAlgebra K c 0 d) +
  WPoly.eval θ u.k1 • a +
  WPoly.eval θ u.k2 • b +
  WPoly.eval θ u.k3 • (a * b)

section ToQuat

variable {K : Type*} [CommRing K] {c d : K}

lemma toQuat_zero (θ : K) (a b : QuaternionAlgebra K c 0 d) :
    toQuat θ a b zero = 0 := by
  simp [toQuat, zero, WPoly.eval_zero]

lemma toQuat_one (θ : K) (a b : QuaternionAlgebra K c 0 d) :
    toQuat θ a b one = 1 := by
  simp [toQuat, one, WPoly.eval_one, WPoly.eval_zero]

lemma toQuat_add (θ : K) (a b : QuaternionAlgebra K c 0 d) (u v : WCHMat) :
    toQuat θ a b (add u v) = toQuat θ a b u + toQuat θ a b v := by
  simp only [toQuat, add, WPoly.eval_add]
  module

lemma toQuat_smul {θ : K} (hθ : θ ^ 3 - θ - 1 = 0) (a b : QuaternionAlgebra K c 0 d)
    (s : WPoly) (u : WCHMat) :
    toQuat θ a b (smul s u) = WPoly.eval θ s • toQuat θ a b u := by
  simp only [toQuat, smul, WPoly.eval_mul hθ]
  module

lemma toQuat_mulA {θ : K} (hθ : θ ^ 3 - θ - 1 = 0)
    {a b : QuaternionAlgebra K c 0 d} (ha : a * star a = 1)
    (htrA : 2 * a.re = θ) (htrB : 2 * b.re = θ) (htrAB : 2 * (a * b).re = θ ^ 2 - θ)
    (u : WCHMat) :
    toQuat θ a b u * a = toQuat θ a b (mulA u) := by
  have hzxy : 2 * (a * b).re - (2 * a.re) * (2 * b.re) = -θ := by
    rw [htrA, htrB, htrAB]
    ring
  simp only [toQuat, mulA, WPoly.eval_add, WPoly.eval_sub, WPoly.eval_neg,
    WPoly.eval_mulX hθ, WPoly.eval_mulZ hθ]
  simp only [add_mul, smul_mul_assoc, one_mul, quat_sq_eq ha, quat_ab_mul_a ha]
  rw [quat_mul_rev (a := a) (b := b), hzxy, htrA, htrB, htrAB]
  module

lemma toQuat_mulB {θ : K} (hθ : θ ^ 3 - θ - 1 = 0)
    {a b : QuaternionAlgebra K c 0 d} (hb : b * star b = 1)
    (htrB : 2 * b.re = θ) (u : WCHMat) :
    toQuat θ a b u * b = toQuat θ a b (mulB u) := by
  simp only [toQuat, mulB, WPoly.eval_add, WPoly.eval_neg, WPoly.eval_mulX hθ]
  simp only [add_mul, smul_mul_assoc, one_mul, quat_sq_eq hb, quat_ab_mul_b hb, htrB]
  module

lemma toQuat_mul {θ : K} (hθ : θ ^ 3 - θ - 1 = 0)
    {a b : QuaternionAlgebra K c 0 d} (ha : a * star a = 1) (hb : b * star b = 1)
    (htrA : 2 * a.re = θ) (htrB : 2 * b.re = θ) (htrAB : 2 * (a * b).re = θ ^ 2 - θ)
    (u v : WCHMat) :
    toQuat θ a b u * toQuat θ a b v = toQuat θ a b (mul u v) := by
  rw [mul, mulQuad, toQuad, toQuat_add, toQuat_add, toQuat_add,
    toQuat_smul hθ, toQuat_smul hθ, toQuat_smul hθ, toQuat_smul hθ,
    ← toQuat_mulB hθ hb htrB (mulA u),
    ← toQuat_mulB hθ hb htrB u,
    ← toQuat_mulA hθ ha htrA htrB htrAB u]
  nth_rw 2 [toQuat]
  simp only [mul_add, mul_smul_comm, mul_one, mul_assoc]
  abel

lemma toQuat_evalWord {θ : K} (hθ : θ ^ 3 - θ - 1 = 0)
    {a b : (QuaternionAlgebra K c 0 d)ˣ}
    (ha : a.val * star a.val = 1) (hb : b.val * star b.val = 1)
    (htrA : 2 * a.val.re = θ) (htrB : 2 * b.val.re = θ)
    (htrAB : 2 * (a.val * b.val).re = θ ^ 2 - θ) (w : List Gen) :
    (evalWordGroup a b w).val = toQuat θ a.val b.val (evalWord w) := by
  have hstepA := toQuat_mulA hθ ha htrA htrB htrAB
  have hstepB := toQuat_mulB (a := a.val) hθ hb htrB
  have hstep : ∀ (u : WCHMat) (g : Gen),
      toQuat θ a.val b.val u * (evalGen a b g).val = toQuat θ a.val b.val (step u g) := by
    intro u g
    cases g with
    | a => exact hstepA u
    | b => exact hstepB u
    | ai =>
      change toQuat θ a.val b.val u * (a⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val = _
      rw [quat_inv_eq ha, mul_sub, mul_smul_comm, mul_one, hstepA u, htrA]
      simp only [step, mulAi, mulA, toQuat, WPoly.eval_add, WPoly.eval_sub, WPoly.eval_neg,
        WPoly.eval_mulX hθ, WPoly.eval_mulZ hθ]
      module
    | bi =>
      change toQuat θ a.val b.val u * (b⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val = _
      rw [quat_inv_eq hb, mul_sub, mul_smul_comm, mul_one, hstepB u, htrB]
      simp only [step, mulBi, mulB, toQuat, WPoly.eval_add, WPoly.eval_neg, WPoly.eval_mulX hθ]
      module
  have hfold : ∀ (l : List Gen) (m : (QuaternionAlgebra K c 0 d)ˣ) (u : WCHMat),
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

end WCHMat

/-! ### Specialization to `WeeksQuat` and Theorems 1a–1b -/

private lemma weeksTheta_rel : weeksTheta ^ 3 - weeksTheta - 1 = 0 := by
  linear_combination weeksTheta_cubed

private lemma weeksAVal_tr : 2 * weeksAVal.re = weeksTheta := by
  simp [weeksAVal]
  ring

private lemma weeksBVal_tr : 2 * weeksBVal.re = weeksTheta := by
  simp [weeksBVal]
  ring

private lemma weeksABVal_tr : 2 * (weeksAVal * weeksBVal).re = weeksTheta ^ 2 - weeksTheta := by
  change 2 * (weeksAVal.re * weeksBVal.re + weeksC * weeksAVal.imI * weeksBVal.imI +
    weeksD * weeksAVal.imJ * weeksBVal.imJ + 0 * weeksD * weeksAVal.imJ * weeksBVal.imK -
    weeksC * weeksD * weeksAVal.imK * weeksBVal.imK) = weeksTheta ^ 2 - weeksTheta
  simp only [weeksAVal, weeksBVal, weeksC, zero_mul, mul_zero, add_zero, sub_zero]
  linear_combination (-1 / 7 * weeksTheta + 2 / 7) * weeksTheta_rel

/-- Canonical ring-preserving map `WCHMat → WeeksQuat`. -/
noncomputable def toWeeksQuat (u : WCHMat) : WeeksQuat :=
  WCHMat.toQuat weeksTheta weeksAVal weeksBVal u

lemma toWeeksQuat_one : toWeeksQuat WCHMat.one = 1 :=
  WCHMat.toQuat_one weeksTheta weeksAVal weeksBVal

lemma toWeeksQuat_mul (u v : WCHMat) :
    toWeeksQuat u * toWeeksQuat v = toWeeksQuat (WCHMat.mul u v) :=
  WCHMat.toQuat_mul weeksTheta_rel (quat_mul_star_eq_one weeksAVal_norm_eq_one)
    (quat_mul_star_eq_one weeksBVal_norm_eq_one)
    weeksAVal_tr weeksBVal_tr weeksABVal_tr u v

private lemma weeksGenA_val : weeksGenA.val = weeksAVal := rfl

private lemma weeksGenB_val : weeksGenB.val = weeksBVal := rfl

lemma toWeeksQuat_evalWord (w : List Gen) :
    (evalWordGroup weeksGenA weeksGenB w).val = toWeeksQuat (WCHMat.evalWord w) := by
  have ha : weeksGenA.val * star weeksGenA.val = 1 := by
    rw [weeksGenA_val]; exact quat_mul_star_eq_one weeksAVal_norm_eq_one
  have hb : weeksGenB.val * star weeksGenB.val = 1 := by
    rw [weeksGenB_val]; exact quat_mul_star_eq_one weeksBVal_norm_eq_one
  have htrA : 2 * weeksGenA.val.re = weeksTheta := by
    rw [weeksGenA_val]; exact weeksAVal_tr
  have htrB : 2 * weeksGenB.val.re = weeksTheta := by
    rw [weeksGenB_val]; exact weeksBVal_tr
  have htrAB : 2 * (weeksGenA.val * weeksGenB.val).re = weeksTheta ^ 2 - weeksTheta := by
    rw [weeksGenA_val, weeksGenB_val]; exact weeksABVal_tr
  have h := WCHMat.toQuat_evalWord weeksTheta_rel ha hb htrA htrB htrAB w
  rw [weeksGenA_val, weeksGenB_val] at h
  exact h

/-- `toWeeksQuat` is injective: `WPoly.eval weeksTheta` is injective and
`{1, a_W, b_W, a_W b_W}` is `WeeksField`-linearly independent in `WeeksQuat`. -/
lemma toWeeksQuat_injective : Function.Injective toWeeksQuat := by
  have ha1 : (1 / 2 : WeeksField) ≠ 0 := by norm_num
  have hb2 : (-9 - weeksTheta - 3 * weeksTheta ^ 2) / 35 ≠ 0 := by
    intro h
    have hnum : (-9 - weeksTheta - 3 * weeksTheta ^ 2 : WeeksField) = 0 := by
      have h35 : (35 : WeeksField) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp h).resolve_right h35
    have hev : WPoly.eval weeksTheta ⟨-9, -1, -3⟩ = WPoly.eval weeksTheta WPoly.zero := by
      simp only [WPoly.eval, WPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero,
        zero_mul, add_zero]
      linear_combination hnum
    have hzero := WPoly.eval_weeksTheta_injective hev
    exact (by decide : (⟨-9, -1, -3⟩ : WPoly) ≠ WPoly.zero) hzero
  intro u v huv
  have hdiff :
      (WPoly.eval weeksTheta u.k0 - WPoly.eval weeksTheta v.k0) • (1 : WeeksQuat) +
      (WPoly.eval weeksTheta u.k1 - WPoly.eval weeksTheta v.k1) • weeksAVal +
      (WPoly.eval weeksTheta u.k2 - WPoly.eval weeksTheta v.k2) • weeksBVal +
      (WPoly.eval weeksTheta u.k3 - WPoly.eval weeksTheta v.k3) • (weeksAVal * weeksBVal) = 0 := by
    have hsub : toWeeksQuat u - toWeeksQuat v = 0 := sub_eq_zero.mpr huv
    simp only [toWeeksQuat, WCHMat.toQuat] at hsub
    rw [← hsub]
    module
  obtain ⟨h0, h1, h2, h3⟩ := quat_basis_injective ha1 hb2 hdiff
  have ek0 : u.k0 = v.k0 := WPoly.eval_weeksTheta_injective (sub_eq_zero.mp h0)
  have ek1 : u.k1 = v.k1 := WPoly.eval_weeksTheta_injective (sub_eq_zero.mp h1)
  have ek2 : u.k2 = v.k2 := WPoly.eval_weeksTheta_injective (sub_eq_zero.mp h2)
  have ek3 : u.k3 = v.k3 := WPoly.eval_weeksTheta_injective (sub_eq_zero.mp h3)
  cases u; cases v
  simp only at ek0 ek1 ek2 ek3
  subst ek0 ek1 ek2 ek3
  rfl

/-- **Theorem 1a (Weeks manifold relators).** -/
theorem weeksGroup_relators :
    weeksGenA ^ 2 * weeksGenB ^ 2 * weeksGenA ^ 2 * weeksGenB⁻¹ * weeksGenA * weeksGenB⁻¹ = 1 ∧
    weeksGenA ^ 2 * weeksGenB ^ 2 * weeksGenA⁻¹ * weeksGenB * weeksGenA⁻¹ * weeksGenB ^ 2 = 1 := by
  obtain ⟨hrel1, hrel2, -, -, -⟩ := weeks_ch_witness
  constructor
  · apply Units.ext
    have hw :
        weeksGenA ^ 2 * weeksGenB ^ 2 * weeksGenA ^ 2 * weeksGenB⁻¹ * weeksGenA * weeksGenB⁻¹ =
          evalWordGroup weeksGenA weeksGenB weeksRel1 := by
      simp [evalWordGroup, evalGen, weeksRel1, pow_two, mul_assoc]
    rw [hw, toWeeksQuat_evalWord, hrel1, toWeeksQuat_one, Units.val_one]
  · apply Units.ext
    have hw :
        weeksGenA ^ 2 * weeksGenB ^ 2 * weeksGenA⁻¹ * weeksGenB * weeksGenA⁻¹ * weeksGenB ^ 2 =
          evalWordGroup weeksGenA weeksGenB weeksRel2 := by
      simp [evalWordGroup, evalGen, weeksRel2, pow_two, mul_assoc]
    rw [hw, toWeeksQuat_evalWord, hrel2, toWeeksQuat_one, Units.val_one]

/-- **Theorem 1b (Weeks manifold fails `UniqueProds`).** -/
theorem weeksGroup_not_uniqueProds : ¬ UniqueProds WeeksGroup := by
  obtain ⟨-, -, hA_inj, hB_inj, hcoll⟩ := weeks_ch_witness
  let fA : Fin 24 → WeeksGroup := fun i =>
    ⟨evalWordGroup weeksGenA weeksGenB (weeksAWord i),
      evalWordGroup_mem_closure weeksGenA weeksGenB (weeksAWord i)⟩
  let fB : Fin 55 → WeeksGroup := fun j =>
    ⟨evalWordGroup weeksGenA weeksGenB (weeksBWord j),
      evalWordGroup_mem_closure weeksGenA weeksGenB (weeksBWord j)⟩
  refine not_uniqueProds_of_indexed_witness fA fB ?_ ?_ ?_
  · intro i₁ i₂ h
    have hv : (evalWordGroup weeksGenA weeksGenB (weeksAWord i₁)).val =
        (evalWordGroup weeksGenA weeksGenB (weeksAWord i₂)).val :=
      congrArg (fun x : WeeksGroup => x.1.val) h
    rw [toWeeksQuat_evalWord, toWeeksQuat_evalWord] at hv
    exact hA_inj (toWeeksQuat_injective hv)
  · intro j₁ j₂ h
    have hv : (evalWordGroup weeksGenA weeksGenB (weeksBWord j₁)).val =
        (evalWordGroup weeksGenA weeksGenB (weeksBWord j₂)).val :=
      congrArg (fun x : WeeksGroup => x.1.val) h
    rw [toWeeksQuat_evalWord, toWeeksQuat_evalWord] at hv
    exact hB_inj (toWeeksQuat_injective hv)
  · intro i j
    obtain ⟨hne, hmul⟩ := hcoll i j
    refine ⟨(weeksPartner i j).1, (weeksPartner i j).2, hne, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (evalWordGroup weeksGenA weeksGenB (weeksAWord (weeksPartner i j).1)).val *
        (evalWordGroup weeksGenA weeksGenB (weeksBWord (weeksPartner i j).2)).val =
      (evalWordGroup weeksGenA weeksGenB (weeksAWord i)).val *
        (evalWordGroup weeksGenA weeksGenB (weeksBWord j)).val
    rw [toWeeksQuat_evalWord, toWeeksQuat_evalWord, toWeeksQuat_evalWord, toWeeksQuat_evalWord,
      toWeeksQuat_mul, toWeeksQuat_mul, hmul]

end Collision.CraiLin.Proof
