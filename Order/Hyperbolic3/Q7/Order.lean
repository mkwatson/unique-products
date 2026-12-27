/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Statement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Division quaternion algebra (`R₀ ⊗ ℚ(√-7)`) and injectivity of `r0ToMat`

This file proves `Depth1.Order.r0_division`: the rank-4 `ℤ[ω]`-quaternion order `R₀` has no
nonzero element of reduced norm `0` (`∀ x : R0, r0Norm x = 0 → x = r0Zero`), and its complex
matrix representation `r0ToMat : R0 → M₂(ℂ)` is injective.

The proof uses a direct infinite descent at the prime `(ω)` above `2`: reducing `r0Norm x ≡ 0`
modulo `(ω²) ≅ ℤ/4ℤ` (`ω ↦ 2`) has zero primitive solutions among the `4⁴` tuples in `(ZMod 4)⁴`,
forcing every coordinate of `x` to be divisible by `ω` and strictly halving the positive integer
norm sum `∑ normInt x.cᵢ`.
-/

@[expose] public section

namespace Depth1.Order

open Complex Matrix Depth1

/-! ### Arithmetic helpers on `ZW = ℤ[ω]` -/

/-- `normInt x = u² + u v + 2 v²` is always nonnegative. -/
lemma zw_normInt_nonneg (x : ZW) : 0 ≤ x.normInt := by
  unfold ZW.normInt
  nlinarith [sq_nonneg (2 * x.u + x.v), sq_nonneg x.v]

/-- `normInt x = 0` iff `x = 0`. -/
lemma zw_normInt_eq_zero (x : ZW) : x.normInt = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold ZW.normInt at h
    have hv : x.v = 0 := by nlinarith [sq_nonneg (2 * x.u + x.v)]
    have hu : x.u = 0 := by rw [hv] at h; nlinarith
    exact ZW.ext hu hv
  · rintro rfl; decide

/-- `normInt` is multiplicative on `ZW`. -/
lemma zw_normInt_mul (x y : ZW) : (x * y).normInt = x.normInt * y.normInt := by
  unfold ZW.normInt
  simp only [ZW.mul_u, ZW.mul_v]
  ring

/-- `normInt ω = 2`. -/
lemma zw_normInt_omega : ZW.omega.normInt = 2 := by decide

/-- `normInt x` equals `Complex.normSq (zwToC x)`. -/
lemma zw_normInt_eq_normSq (x : ZW) : (x.normInt : ℝ) = Complex.normSq (zwToC x) := by
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  unfold ZW.normInt
  rw [Complex.normSq_apply]
  simp only [zwToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.add_re,
    Complex.intCast_re, Complex.mul_re, Complex.intCast_im, wC, zero_mul, sub_zero,
    Complex.add_im, Complex.mul_im, zero_add, add_zero]
  push_cast
  nlinarith

/-- `ZW` has no zero divisors (inherited from `ℂ` via `zwToC_injective`). -/
lemma zw_mul_eq_zero {x y : ZW} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hc : zwToC x * zwToC y = 0 := by
    rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp hc with hx | hy
  · left; exact zwToC_injective (hx.trans (map_zero zwToC).symm)
  · right; exact zwToC_injective (hy.trans (map_zero zwToC).symm)

/-- Reduction homomorphism `ℤ[ω] →+* ZMod 4` modulo `(ω²)`, sending `ω ↦ 2` (`ω̄ ↦ 3`). -/
def psi4 : ZW →+* ZMod 4 where
  toFun x := (x.u : ZMod 4) + 2 * (x.v : ZMod 4)
  map_one' := by simp
  map_mul' x y := by
    simp only [ZW.mul_u, ZW.mul_v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination -(x.v : ZMod 4) * (y.v : ZMod 4) * h4
  map_zero' := by simp
  map_add' x y := by
    simp only [ZW.add_u, ZW.add_v, Int.cast_add]
    ring

private lemma zmod4_add_two_even :
    ∀ a b : ZMod 4, (a + 2 * b).val % 2 = 0 → a.val % 2 = 0 := by
  decide

/-- Divisibility by `ω` in `ℤ[ω]` is equivalent to `2 ∣ x.u` (i.e., `2 ∣ (psi4 x).val`). -/
lemma zw_exists_omega_mul_of_psi4_even (x : ZW) (h : (psi4 x).val % 2 = 0) :
    ∃ y : ZW, x = ZW.omega * y := by
  have hu_even : 2 ∣ x.u := by
    have hmod : (x.u : ZMod 4).val % 2 = 0 :=
      zmod4_add_two_even (x.u : ZMod 4) (x.v : ZMod 4) h
    have hval : ((x.u : ZMod 4).val : ℤ) = x.u % 4 := by
      simpa using ZMod.val_intCast (n := 4) x.u
    omega
  obtain ⟨k, hk⟩ := hu_even
  refine ⟨⟨k + x.v, -k⟩, ?_⟩
  ext
  · simp [ZW.omega, hk]
  · simp [ZW.omega]

/-! ### Module operations on `R₀` -/

/-- Addition in `R₀`. -/
def r0Add (x y : R0) : R0 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

/-- Negation in `R₀`. -/
def r0Neg (x : R0) : R0 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Subtraction in `R₀`. -/
def r0Sub (x y : R0) : R0 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

/-- Scalar multiplication of `R₀` by `ℤ[ω]`. -/
def r0Smul (s : ZW) (x : R0) : R0 := ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3⟩

lemma r0ToMat_add (x y : R0) : r0ToMat (r0Add x y) = r0ToMat x + r0ToMat y := by
  simp only [r0ToMat, r0Add, map_add, add_smul]
  abel

lemma r0ToMat_neg (x : R0) : r0ToMat (r0Neg x) = -r0ToMat x := by
  simp only [r0ToMat, r0Neg, map_neg, neg_smul]
  abel

lemma r0ToMat_sub (x y : R0) : r0ToMat (r0Sub x y) = r0ToMat x - r0ToMat y := by
  simp only [r0ToMat, r0Sub, map_sub, sub_smul]
  abel

lemma r0ToMat_smul (s : ZW) (x : R0) : r0ToMat (r0Smul s x) = zwToC s • r0ToMat x := by
  simp only [r0ToMat, r0Smul, map_mul, smul_add, smul_smul]

lemma r0Norm_smul (s : ZW) (x : R0) : r0Norm (r0Smul s x) = s * s * r0Norm x := by
  apply zwToC_injective
  rw [← r0ToMat_det, r0ToMat_smul, Matrix.det_smul, Fintype.card_fin, r0ToMat_det,
    map_mul, map_mul, sq]

/-! ### Mod-`(ω²)` quadratic form obstruction and infinite descent -/

/-- The reduced norm quadratic form of `R₀` reduced modulo `(ω²) ≅ ZMod 4` (`ω ↦ 2, ω̄ ↦ 3`). -/
private def qNorm4 (a b c d : ZMod 4) : ZMod 4 :=
  a * a + b * b + c * c + d * d + 3 * (a * b + a * c - b * c + b * d + c * d)

private lemma psi4_r0Norm (x : R0) :
    psi4 (r0Norm x) = qNorm4 (psi4 x.c0) (psi4 x.c1) (psi4 x.c2) (psi4 x.c3) := by
  have hexpand : r0Norm x =
      x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3 +
      ZW.omegaBar * (x.c0 * x.c1 + x.c0 * x.c2 - x.c1 * x.c2 + x.c1 * x.c3 + x.c2 * x.c3) +
      ⟨0, -2⟩ * (x.c0 * x.c3) := by
    ext <;> simp [r0Norm, r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring
  rw [hexpand]
  simp only [qNorm4, map_add, map_sub, map_mul]
  have hwb : psi4 ZW.omegaBar = 3 := by decide
  have hm2w : psi4 ⟨0, -2⟩ = 0 := by decide
  rw [hwb, hm2w]
  ring

private lemma qNorm4_eq_zero_even :
    ∀ a b c d : ZMod 4, qNorm4 a b c d = 0 →
      a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 := by
  decide

private def r0Size (x : R0) : ℕ :=
  (x.c0.normInt + x.c1.normInt + x.c2.normInt + x.c3.normInt).toNat

private lemma r0Size_eq_zero (x : R0) : r0Size x = 0 ↔ x = r0Zero := by
  have h0 := zw_normInt_nonneg x.c0
  have h1 := zw_normInt_nonneg x.c1
  have h2 := zw_normInt_nonneg x.c2
  have h3 := zw_normInt_nonneg x.c3
  constructor
  · intro hs
    unfold r0Size at hs
    have hsum : x.c0.normInt + x.c1.normInt + x.c2.normInt + x.c3.normInt = 0 := by omega
    have hc0 : x.c0 = 0 := (zw_normInt_eq_zero x.c0).mp (by omega)
    have hc1 : x.c1 = 0 := (zw_normInt_eq_zero x.c1).mp (by omega)
    have hc2 : x.c2 = 0 := (zw_normInt_eq_zero x.c2).mp (by omega)
    have hc3 : x.c3 = 0 := (zw_normInt_eq_zero x.c3).mp (by omega)
    exact R0.ext hc0 hc1 hc2 hc3
  · rintro rfl; decide

private lemma r0Size_smul_omega (y : R0) : r0Size (r0Smul ZW.omega y) = 2 * r0Size y := by
  have h0 := zw_normInt_nonneg y.c0
  have h1 := zw_normInt_nonneg y.c1
  have h2 := zw_normInt_nonneg y.c2
  have h3 := zw_normInt_nonneg y.c3
  unfold r0Size r0Smul
  simp only [zw_normInt_mul, zw_normInt_omega]
  omega

/-- Every element of `R₀` with reduced norm `0` is `0`. -/
lemma r0Norm_eq_zero_imp : ∀ x : R0, r0Norm x = 0 → x = r0Zero := by
  intro x
  induction hn : r0Size x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    intro hnorm
    by_cases h0 : n = 0
    · exact (r0Size_eq_zero x).mp (hn.trans h0)
    · have hq : qNorm4 (psi4 x.c0) (psi4 x.c1) (psi4 x.c2) (psi4 x.c3) = 0 := by
        rw [← psi4_r0Norm, hnorm, map_zero]
      obtain ⟨he0, he1, he2, he3⟩ := qNorm4_eq_zero_even _ _ _ _ hq
      obtain ⟨y0, hy0⟩ := zw_exists_omega_mul_of_psi4_even x.c0 he0
      obtain ⟨y1, hy1⟩ := zw_exists_omega_mul_of_psi4_even x.c1 he1
      obtain ⟨y2, hy2⟩ := zw_exists_omega_mul_of_psi4_even x.c2 he2
      obtain ⟨y3, hy3⟩ := zw_exists_omega_mul_of_psi4_even x.c3 he3
      let y : R0 := ⟨y0, y1, y2, y3⟩
      have hxy : x = r0Smul ZW.omega y := R0.ext hy0 hy1 hy2 hy3
      have hny : r0Norm y = 0 := by
        rw [hxy, r0Norm_smul] at hnorm
        have hw2 : ZW.omega * ZW.omega ≠ 0 := by decide
        exact (zw_mul_eq_zero hnorm).resolve_left hw2
      have hsy_lt : r0Size y < n := by
        have h2 := r0Size_smul_omega y
        rw [← hxy, hn] at h2
        omega
      have hy0' : y = r0Zero := ih (r0Size y) hsy_lt y rfl hny
      rw [hxy, hy0']
      decide

/-- `r0ToMat : R0 → M₂(ℂ)` is injective. -/
lemma r0ToMat_injective : Function.Injective r0ToMat := by
  intro x y h
  have hsub : r0ToMat (r0Sub x y) = 0 := by
    rw [r0ToMat_sub, h, sub_self]
  have hdet : zwToC (r0Norm (r0Sub x y)) = 0 := by
    rw [← r0ToMat_det, hsub, Matrix.det_zero]
  have hnorm : r0Norm (r0Sub x y) = 0 := zwToC_injective (hdet.trans (map_zero zwToC).symm)
  have hzero : r0Sub x y = r0Zero := r0Norm_eq_zero_imp _ hnorm
  apply R0.ext
  · exact sub_eq_zero.mp (congrArg R0.c0 hzero)
  · exact sub_eq_zero.mp (congrArg R0.c1 hzero)
  · exact sub_eq_zero.mp (congrArg R0.c2 hzero)
  · exact sub_eq_zero.mp (congrArg R0.c3 hzero)

/-! ### Theorem 2 -/

/-- **Theorem 2 (Division quaternion algebra)**: the rank-4 order `R₀` has no nonzero element of
reduced norm `0`, and its complex matrix embedding `r0ToMat : R0 → M₂(ℂ)` is injective. -/
theorem r0_division :
    (∀ x : R0, r0Norm x = 0 → x = r0Zero) ∧ Function.Injective r0ToMat :=
  ⟨r0Norm_eq_zero_imp, r0ToMat_injective⟩

end Depth1.Order
end
