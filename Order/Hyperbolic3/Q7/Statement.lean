/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.SL2
public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A non-diffuse arithmetic Kleinian group with exact depth-2 unique products

This file states the headline theorems for an explicit torsion-free discrete cocompact arithmetic
subgroup `q7Group ≤ SL(2, ℂ)` (the unique characteristic index-2 cover of the closed orientable
hyperbolic 3-manifold `t12041(-1, 2)`, volume `≈ 10.6670`, invariant trace field `ℚ(√-7)`),
together with a general single-element trace-square obstruction to depth-1 peak-freeness.

## Main definitions

* `Depth1.ZW`: the ring of integers `ℤ[ω]` of `ℚ(√-7)` where `ω = (1 + √-7) / 2` satisfies
  `ω² = ω - 2`, together with its embedding `zwToC : ZW →+* ℂ` and reduction
  `ZW.phi4 : ZW →+* ZMod 4` modulo `(ω̄²)`.
* `Depth1.R0`: the rank-4 `ℤ[ω]`-quaternion order `R₀ = ℤ[ω]{I, A, C, AC}` with exact multiplication
  `r0Mul`, reduced trace `r0Tr`, conjugation `r0Conj`, reduced norm `r0Norm`, and augmentation
  character `chi4 : R0 → ZMod 4`.
* `Depth1.r0ToMat`: the explicit `ℂ`-embedding `R₀ ↪ M₂(ℂ)` with `C = diag(λ, μ)` and
  `A = !![a₀, i√2; i√2, a₃]`, sending `r0Norm X = 1` into `UPMech.SL2C`.
* `Depth1.q7Group`: the explicit arithmetic subgroup
  `{M ∈ SL(2, ℂ) | ∃ X : R0, r0Norm X = 1 ∧ chi4 X = 1 ∧ r0ToMat X = M}` of `UPMech.SL2C`.
* `Depth1.C6Pres`, `Depth1.c6Hom`: the three-relator presentation of the characteristic index-2
  cover of `t12041(-1, 2)` and its homomorphism into `q7Group`.

## Headline theorems

1. `Depth1.not_depthOne_of_trace_sq_lt_two`: general single-element obstruction to depth-1
   peak-freeness whenever a nontrivial element satisfies `‖tr g‖ < 2` and
   `tr g = 0 ∨ ‖tr g ^ 2 - 2‖ < 2`.
2. `Depth1.r0_division`: `R₀` sits in a division quaternion algebra (`r0Norm X = 0 → X = 0`) and
   `r0ToMat` is injective on `R₀`.
3. `Depth1.q7Group_trace_gap`: `q7Group` is torsion-free (`IsMulTorsionFree`), discrete with
   explicit gap `1 / 4 ≤ sl2FrobSq (g - 1)`, and every nontrivial `g ∈ q7Group` with
   `‖tr g‖ < 2 √2` satisfies `tr g = ±ω̄` (`‖tr g‖ = √2`).
4. `Depth1.q7Group_not_diffuse`: `q7Group` contains an explicit 12-element ravel and therefore
   fails `Collision.Diffuse`.
5. `Depth1.q7Group_not_depthOne`: `q7Group` fails depth-0 peak-freeness, depth-1 peak-freeness,
   and `UPMech.AxisGap`.
6. `Depth1.q7Group_depthTwo_peakFree`: `q7Group` satisfies
   `UPMech.IsDepthPeakFree (sl2Pairing ·) 2`.
7. `Depth1.q7Group_uniqueProds_not_diffuse`: `q7Group` is a torsion-free discrete subgroup of
   `SL(2, ℂ)` that has `UniqueProds`, fails `Collision.Diffuse`, and has exact peak-refutation
   depth `2`.
8. `Depth1.c6Hom_range_uniqueProds_not_diffuse`: the image of `c6Hom : C6Pres →* q7Group` has
   `UniqueProds` and fails `Collision.Diffuse`.
-/

@[expose] public section

namespace Depth1

open Complex Matrix UPMech

/-! ### Part 1: The ring of integers `ℤ[ω]` of `ℚ(√-7)` (`ω = (1 + i√7) / 2`) -/

/-- Element `u + v * ω` of `ℤ[ω]`, where `ω = (1 + i√7) / 2` satisfies `ω² = ω - 2`. -/
@[ext]
structure ZW : Type where
  /-- Rational integer part. -/
  u : ℤ
  /-- Coefficient of `ω = (1 + i√7) / 2`. -/
  v : ℤ
  deriving DecidableEq

namespace ZW

/-- Generator `ω = (1 + i√7) / 2`. -/
def omega : ZW := ⟨0, 1⟩

/-- Conjugate generator `ω̄ = 1 - ω = (1 - i√7) / 2`. -/
def omegaBar : ZW := ⟨1, -1⟩

/-- Addition in `ℤ[ω]`. -/
def add (x y : ZW) : ZW := ⟨x.u + y.u, x.v + y.v⟩

/-- Negation in `ℤ[ω]`. -/
def neg (x : ZW) : ZW := ⟨-x.u, -x.v⟩

/-- Subtraction in `ℤ[ω]`. -/
def sub (x y : ZW) : ZW := ⟨x.u - y.u, x.v - y.v⟩

/-- Multiplication in `ℤ[ω]` using `ω² = ω - 2`. -/
def mul (x y : ZW) : ZW := ⟨x.u * y.u - 2 * x.v * y.v, x.u * y.v + x.v * y.u + x.v * y.v⟩

/-- Field norm `N(u + v ω) = u² + u v + 2 v²`. -/
def normInt (x : ZW) : ℤ := x.u ^ 2 + x.u * x.v + 2 * x.v ^ 2

instance : Zero ZW := ⟨⟨0, 0⟩⟩
instance : One ZW := ⟨⟨1, 0⟩⟩
instance : Add ZW := ⟨add⟩
instance : Neg ZW := ⟨neg⟩
instance : Sub ZW := ⟨sub⟩
instance : Mul ZW := ⟨mul⟩

@[simp] lemma zero_u : (0 : ZW).u = 0 := rfl
@[simp] lemma zero_v : (0 : ZW).v = 0 := rfl
@[simp] lemma one_u : (1 : ZW).u = 1 := rfl
@[simp] lemma one_v : (1 : ZW).v = 0 := rfl
@[simp] lemma add_u (x y : ZW) : (x + y).u = x.u + y.u := rfl
@[simp] lemma add_v (x y : ZW) : (x + y).v = x.v + y.v := rfl
@[simp] lemma neg_u (x : ZW) : (-x).u = -x.u := rfl
@[simp] lemma neg_v (x : ZW) : (-x).v = -x.v := rfl
@[simp] lemma sub_u (x y : ZW) : (x - y).u = x.u - y.u := rfl
@[simp] lemma sub_v (x y : ZW) : (x - y).v = x.v - y.v := rfl
@[simp] lemma mul_u (x y : ZW) : (x * y).u = x.u * y.u - 2 * x.v * y.v := rfl
@[simp] lemma mul_v (x y : ZW) : (x * y).v = x.u * y.v + x.v * y.u + x.v * y.v := rfl

instance : CommRing ZW where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Reduction homomorphism `ℤ[ω] →+* ZMod 4` modulo `(ω̄²)`, sending `ω ↦ 3` (`ω̄ ↦ 2`). -/
def phi4 : ZW →+* ZMod 4 where
  toFun x := (x.u : ZMod 4) + 3 * (x.v : ZMod 4)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_u, mul_v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination -2 * (x.v : ZMod 4) * (y.v : ZMod 4) * h4
  map_zero' := by simp
  map_add' x y := by
    simp only [add_u, add_v, Int.cast_add]
    ring

end ZW

/-! ### Part 2: Exact complex embedding of `ℤ[ω]` and the `SL(2, ℂ)` matrices `matA`, `matC` -/

noncomputable section ComplexEmbedding

/-- Complex generator `ω = (1 + i√7) / 2`. -/
def wC : ℂ := ⟨1 / 2, Real.sqrt 7 / 2⟩

/-- Complex conjugate generator `ω̄ = (1 - i√7) / 2`. -/
def wbC : ℂ := ⟨1 / 2, -(Real.sqrt 7 / 2)⟩

lemma wC_add_wbC : wC + wbC = 1 := by
  apply Complex.ext
  · simp [wC, wbC]; ring
  · simp [wC, wbC]

lemma wC_mul_wbC : wC * wbC = 2 := by
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [wC, wbC]
    nlinarith
  · simp [wC, wbC]
    ring

lemma wC_sq : wC ^ 2 = wC - 2 := by
  have h1 := wC_add_wbC
  have h2 := wC_mul_wbC
  linear_combination wC * h1 - h2

lemma wbC_sq : wbC ^ 2 = wbC - 2 := by
  have h1 := wC_add_wbC
  have h2 := wC_mul_wbC
  linear_combination wbC * h1 - h2

/-- Ring homomorphism embedding `ℤ[ω]` into `ℂ` via `u + v ω ↦ u + v * wC`. -/
def zwToC : ZW →+* ℂ where
  toFun x := (x.u : ℂ) + (x.v : ℂ) * wC
  map_one' := by simp
  map_mul' x y := by
    simp only [ZW.mul_u, ZW.mul_v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.v : ℂ) * (y.v : ℂ) * wC_sq
  map_zero' := by simp
  map_add' x y := by
    simp only [ZW.add_u, ZW.add_v, Int.cast_add]
    ring

lemma zwToC_omega : zwToC ZW.omega = wC := by
  simp [zwToC, ZW.omega]

lemma zwToC_omegaBar : zwToC ZW.omegaBar = wbC := by
  have h := wC_add_wbC
  change ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * wC = wbC
  push_cast
  linear_combination -h

/-- Real part `√(2√2 - 11/4)` of `w₀ = √(ω̄² - 4)`. -/
def pRe : ℝ := Real.sqrt (2 * Real.sqrt 2 - 11 / 4)

/-- Negative imaginary part `√(2√2 + 11/4)` of `w₀ = √(ω̄² - 4)`. -/
def pIm : ℝ := Real.sqrt (2 * Real.sqrt 2 + 11 / 4)

lemma two_sqrt2_gt : (11 / 4 : ℝ) < 2 * Real.sqrt 2 := by
  have h2 : (11 / 4 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

lemma pRe_sq : pRe ^ 2 = 2 * Real.sqrt 2 - 11 / 4 :=
  Real.sq_sqrt (by linarith [two_sqrt2_gt])

lemma pIm_sq : pIm ^ 2 = 2 * Real.sqrt 2 + 11 / 4 :=
  Real.sq_sqrt (by linarith [Real.sqrt_nonneg 2])

lemma pRe_mul_pIm : pRe * pIm = Real.sqrt 7 / 4 := by
  have hnn : 0 ≤ pRe * pIm := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (pRe * pIm) ^ 2 = (Real.sqrt 7 / 4) ^ 2 := by
    rw [mul_pow, pRe_sq, pIm_sq, div_pow, Real.sq_sqrt (by norm_num)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [Real.sqrt_nonneg 7]

/-- Square root `w₀ = pRe - i pIm` of `ω̄² - 4 = (-11 - i√7) / 2`. -/
def w0 : ℂ := ⟨pRe, -pIm⟩

lemma w0_sq : w0 ^ 2 = wbC ^ 2 - 4 := by
  have hwb2 : wbC ^ 2 - 4 = ⟨-11 / 2, -(Real.sqrt 7 / 2)⟩ := by
    rw [wbC_sq]
    apply Complex.ext
    · simp [wbC]; ring
    · simp [wbC]
  rw [hwb2]
  apply Complex.ext
  · simp only [w0, pow_two, mul_re]
    nlinarith [pRe_sq, pIm_sq]
  · simp only [w0, pow_two, mul_im]
    linarith [pRe_mul_pIm]

lemma w0_ne_zero : w0 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [w0, Complex.zero_re] at hre
  have hpos : 0 < pRe ^ 2 := by rw [pRe_sq]; linarith [two_sqrt2_gt]
  rw [hre] at hpos
  norm_num at hpos

/-- Expanding eigenvalue `λ = (ω̄ + w₀) / 2` of `C` (`‖λ‖ ≈ 1.8832`). -/
def lamC : ℂ := (wbC + w0) / 2

/-- Contracting eigenvalue `μ = (ω̄ - w₀) / 2 = λ⁻¹` of `C`. -/
def muC : ℂ := (wbC - w0) / 2

lemma lamC_add_muC : lamC + muC = wbC := by
  dsimp only [lamC, muC]; ring

lemma lamC_sub_muC : lamC - muC = w0 := by
  dsimp only [lamC, muC]; ring

lemma lamC_mul_muC : lamC * muC = 1 := by
  dsimp only [lamC, muC]
  linear_combination -w0_sq / 4

/-- Upper-left diagonal entry `a₀ = (-2 ω - μ ω̄) / w₀` of `A` in the `C`-eigenbasis. -/
def a0C : ℂ := (-2 * wC - muC * wbC) / w0

/-- Lower-right diagonal entry `a₃ = ω̄ - a₀` of `A` in the `C`-eigenbasis. -/
def a3C : ℂ := wbC - a0C

/-- Off-diagonal entry `c₀ = i√2` of `A` in the `C`-eigenbasis. -/
def c0C : ℂ := ⟨0, Real.sqrt 2⟩

lemma a0C_add_a3C : a0C + a3C = wbC := by
  dsimp only [a3C]; ring

lemma lamC_a0C_add_muC_a3C : lamC * a0C + muC * a3C = -2 * wC := by
  have ha0 : w0 * a0C = -2 * wC - muC * wbC := mul_div_cancel₀ _ w0_ne_zero
  dsimp only [a3C]
  linear_combination a0C * lamC_sub_muC + ha0

lemma a0C_mul_a3C : a0C * a3C = -1 := by
  have ha0 : w0 * a0C = -2 * wC - muC * wbC := mul_div_cancel₀ _ w0_ne_zero
  have ha3 : w0 * a3C = 2 * wC + lamC * wbC := by
    dsimp only [a3C]
    linear_combination -ha0 - wbC * lamC_sub_muC
  have hprod : w0 ^ 2 * (a0C * a3C + 1) = 0 := by
    calc w0 ^ 2 * (a0C * a3C + 1)
        = (w0 * a0C) * (w0 * a3C) + w0 ^ 2 := by ring
      _ = (-2 * wC - muC * wbC) * (2 * wC + lamC * wbC) + w0 ^ 2 := by rw [ha0, ha3]
      _ = -4 * wC ^ 2 - 2 * (wC * wbC) * (lamC + muC) - (lamC * muC) * wbC ^ 2 + w0 ^ 2 := by ring
      _ = -4 * (wC - 2) - 2 * 2 * wbC - 1 * wbC ^ 2 + (wbC ^ 2 - 4) := by
          rw [wC_sq, wC_mul_wbC, lamC_add_muC, lamC_mul_muC, w0_sq]
      _ = -4 * (wC + wbC) + 4 := by ring
      _ = 0 := by rw [wC_add_wbC]; ring
  have hw2 : w0 ^ 2 ≠ 0 := pow_ne_zero 2 w0_ne_zero
  have h0 : a0C * a3C + 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hw2
  linear_combination h0

lemma c0C_sq : c0C ^ 2 = -2 := by
  apply Complex.ext <;> simp [c0C, pow_two]

/-- Matrix generator `A = !![a₀, i√2; i√2, a₃] ∈ SL(2, ℂ)`. -/
def matA : Matrix (Fin 2) (Fin 2) ℂ := !![a0C, c0C; c0C, a3C]

/-- Diagonal matrix generator `C = !![λ, 0; 0, μ] ∈ SL(2, ℂ)`. -/
def matC : Matrix (Fin 2) (Fin 2) ℂ := !![lamC, 0; 0, muC]

lemma matA_det : matA.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [matA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination a0C_mul_a3C - c0C_sq

lemma matC_det : matC.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [matC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero]
  exact lamC_mul_muC

lemma matA_sq : matA * matA = wbC • matA - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · linear_combination a0C * a0C_add_a3C - a0C_mul_a3C + c0C_sq
  · linear_combination c0C * a0C_add_a3C
  · linear_combination c0C * a0C_add_a3C
  · linear_combination a3C * a0C_add_a3C - a0C_mul_a3C + c0C_sq

lemma matC_sq : matC * matC = wbC • matC - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · linear_combination lamC * lamC_add_muC - lamC_mul_muC
  · ring
  · ring
  · linear_combination muC * lamC_add_muC - lamC_mul_muC

lemma matC_mul_matA : matC * matA = wbC • (1 + matA + matC) - matA * matC := by
  have htr : wbC + wbC ^ 2 = -2 * wC := by
    rw [wbC_sq]
    linear_combination 2 * wC_add_wbC
  have h00 : 2 * lamC * a0C = wbC * (1 + a0C + lamC) := by
    have hdiff := lamC_a0C_add_muC_a3C
    have hs1 := lamC_add_muC
    have hs2 := a0C_add_a3C
    linear_combination hdiff + lamC * hs2 - a3C * hs1 - wbC * hs2 - htr
  have h11 : 2 * muC * a3C = wbC * (1 + a3C + muC) := by
    have hdiff := lamC_a0C_add_muC_a3C
    have hs1 := lamC_add_muC
    have hs2 := a0C_add_a3C
    linear_combination hdiff + muC * hs2 - a0C * hs1 - wbC * hs2 - htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination h00
  · linear_combination c0C * lamC_add_muC
  · linear_combination c0C * lamC_add_muC
  · linear_combination h11

end ComplexEmbedding

/-! ### Part 3: The rank-4 `ℤ[ω]`-quaternion order `R₀ = ℤ[ω]{I, A, C, AC}` -/

/-- Element `c₀ I + c₁ A + c₂ C + c₃ AC` of the rank-4 `ℤ[ω]`-quaternion order `R₀`. -/
@[ext]
structure R0 : Type where
  /-- Coefficient of `I`. -/
  c0 : ZW
  /-- Coefficient of `A`. -/
  c1 : ZW
  /-- Coefficient of `C`. -/
  c2 : ZW
  /-- Coefficient of `AC`. -/
  c3 : ZW
  deriving DecidableEq

/-- Zero element of `R₀`. -/
def r0Zero : R0 := ⟨0, 0, 0, 0⟩

/-- Identity element `I ∈ R₀`. -/
def r0One : R0 := ⟨1, 0, 0, 0⟩

/-- Generator `A ∈ R₀`. -/
def r0A : R0 := ⟨0, 1, 0, 0⟩

/-- Generator `C ∈ R₀`. -/
def r0C : R0 := ⟨0, 0, 1, 0⟩

/-- Generator `B = -ω I - A + C ∈ R₀`. -/
def r0B : R0 := ⟨-ZW.omega, -1, 1, 0⟩

/-- Exact multiplication in `R₀`, determined uniquely by `A² = ω̄ A - I`, `C² = ω̄ C - I`,
and `C A = ω̄ (I + A + C) - A C`. -/
def r0Mul (x y : R0) : R0 :=
  let wb : ZW := ZW.omegaBar
  let m2w : ZW := ⟨0, -2⟩
  { c0 := x.c0 * y.c0 - x.c1 * y.c1 + wb * (x.c2 * y.c1) - x.c2 * y.c2 -
      wb * (x.c2 * y.c3) - wb * (x.c3 * y.c1) - x.c3 * y.c3
    c1 := x.c0 * y.c1 + x.c1 * y.c0 + wb * (x.c1 * y.c1) + wb * (x.c2 * y.c1) +
      x.c2 * y.c3 + m2w * (x.c3 * y.c1) - x.c3 * y.c2
    c2 := x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 + wb * (x.c2 * y.c1) +
      wb * (x.c2 * y.c2) + m2w * (x.c2 * y.c3) + x.c3 * y.c1
    c3 := x.c0 * y.c3 + x.c1 * y.c2 + wb * (x.c1 * y.c3) - x.c2 * y.c1 +
      x.c3 * y.c0 + wb * (x.c3 * y.c2) + m2w * (x.c3 * y.c3) }

/-- Reduced trace `tr(c₀ I + c₁ A + c₂ C + c₃ AC) = 2 c₀ + ω̄ c₁ + ω̄ c₂ - 2 ω c₃ ∈ ℤ[ω]`. -/
def r0Tr (x : R0) : ZW :=
  ⟨2, 0⟩ * x.c0 + ZW.omegaBar * x.c1 + ZW.omegaBar * x.c2 + ⟨0, -2⟩ * x.c3

/-- Quaternion conjugation `X̄ = tr(X) I - X` (which equals `X⁻¹` when `r0Norm X = 1`). -/
def r0Conj (x : R0) : R0 := ⟨r0Tr x - x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Reduced norm `N(X) ∈ ℤ[ω]`, defined as the scalar `I`-component of `X * X̄`. -/
def r0Norm (x : R0) : ZW := (r0Mul x (r0Conj x)).c0

/-- Augmentation character `χ₄ : R₀ → ZMod 4` sending `x ↦ φ₄(c₀ + c₁ + c₂ + c₃)` modulo `(ω̄²)`. -/
def chi4 (x : R0) : ZMod 4 := ZW.phi4 (x.c0 + x.c1 + x.c2 + x.c3)

/-- `chi4` is multiplicative on `R₀`. -/
lemma chi4_mul (x y : R0) : chi4 (r0Mul x y) = chi4 x * chi4 y := by
  simp only [chi4, r0Mul, map_add, map_sub, map_mul]
  have hwb : ZW.phi4 ZW.omegaBar = 2 := by decide
  have hm2w : ZW.phi4 ⟨0, -2⟩ = 2 := by decide
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [hwb, hm2w]
  linear_combination ZW.phi4 x.c2 * ZW.phi4 y.c1 * h4

/-- `chi4` is invariant under quaternion conjugation `r0Conj`. -/
lemma chi4_conj (x : R0) : chi4 (r0Conj x) = chi4 x := by
  have htr : ZW.phi4 (r0Tr x) = 2 * chi4 x := by
    simp only [r0Tr, chi4, map_add, map_mul]
    have h2 : ZW.phi4 ⟨2, 0⟩ = 2 := by decide
    have hwb : ZW.phi4 ZW.omegaBar = 2 := by decide
    have hm2w : ZW.phi4 ⟨0, -2⟩ = 2 := by decide
    rw [h2, hwb, hm2w]
    ring
  simp only [chi4, r0Conj, map_add, map_sub, map_neg] at htr ⊢
  linear_combination htr

/-- Every `x : R0` satisfies `r0Mul x (r0Conj x) = ⟨r0Norm x, 0, 0, 0⟩`. -/
lemma r0Mul_conj (x : R0) : r0Mul x (r0Conj x) = ⟨r0Norm x, 0, 0, 0⟩ := by
  dsimp only [r0Norm]
  apply R0.ext
  · rfl
  · ext <;> simp [r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring
  · ext <;> simp [r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring
  · ext <;> simp [r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring

/-- Every `x : R0` also satisfies `r0Mul (r0Conj x) x = ⟨r0Norm x, 0, 0, 0⟩`. -/
lemma r0Conj_mul (x : R0) : r0Mul (r0Conj x) x = ⟨r0Norm x, 0, 0, 0⟩ := by
  dsimp only [r0Norm]
  apply R0.ext <;> ext <;> simp [r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring

/-! ### Part 4: Explicit embedding `r0ToMat : R0 → M₂(ℂ)` and the arithmetic subgroup `q7Group` -/

noncomputable section MatEmbedding

/-- Complex matrix embedding `R₀ → M₂(ℂ)` sending `(c₀, c₁, c₂, c₃) ↦ c₀ I + c₁ A + c₂ C + c₃ AC`.
-/
def r0ToMat (x : R0) : Matrix (Fin 2) (Fin 2) ℂ :=
  zwToC x.c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    zwToC x.c1 • matA +
    zwToC x.c2 • matC +
    zwToC x.c3 • (matA * matC)

lemma r0ToMat_zero : r0ToMat r0Zero = 0 := by
  simp [r0ToMat, r0Zero]

lemma r0ToMat_one : r0ToMat r0One = 1 := by
  simp [r0ToMat, r0One]

/-- `r0ToMat` preserves multiplication. -/
lemma r0ToMat_mul (x y : R0) : r0ToMat (r0Mul x y) = r0ToMat x * r0ToMat y := by
  have hwb_add : wbC + wbC ^ 2 = -2 * wC := by
    rw [wbC_sq]; linear_combination 2 * wC_add_wbC
  have hA_AC : matA * (matA * matC) = wbC • (matA * matC) - matC := by
    rw [← Matrix.mul_assoc, matA_sq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hAC_C : (matA * matC) * matC = wbC • (matA * matC) - matA := by
    rw [Matrix.mul_assoc, matC_sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  have hC_AC : matC * (matA * matC) =
      (-wbC) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + matA + (-2 * wC) • matC := by
    rw [← Matrix.mul_assoc, matC_mul_matA, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.one_mul, matC_sq, hAC_C, smul_add, smul_add, smul_sub, smul_smul,
      ← pow_two, ← hwb_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hAC_A : (matA * matC) * matA =
      (-wbC) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-2 * wC) • matA + matC := by
    rw [Matrix.mul_assoc, matC_mul_matA, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_one, matA_sq, hA_AC, smul_add, smul_add, smul_sub, smul_smul,
      ← pow_two, ← hwb_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hAC_sq : (matA * matC) * (matA * matC) = (-2 * wC) • (matA * matC) - 1 := by
    have htrAC : Matrix.trace (matA * matC) = -2 * wC := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, matA, matC,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, zero_add]
      linear_combination lamC_a0C_add_muC_a3C
    have hdetAC : (matA * matC).det = 1 := by rw [Matrix.det_mul, matA_det, matC_det, one_mul]
    set M := matA * matC
    have htrM : M 0 0 + M 1 1 = -2 * wC := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htrAC
    have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rwa [Matrix.det_fin_two] at hdetAC
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · linear_combination M 0 0 * htrM - hdetM
    · linear_combination M 0 1 * htrM
    · linear_combination M 1 0 * htrM
    · linear_combination M 1 1 * htrM - hdetM
  have hm2w : zwToC ⟨0, -2⟩ = -2 * wC := by simp [zwToC]
  simp only [r0ToMat, r0Mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, matA_sq, matC_sq, matC_mul_matA, hA_AC, hC_AC, hAC_A, hAC_C,
    hAC_sq, map_add, map_sub, map_mul, zwToC_omegaBar, hm2w]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `r0ToMat` maps `r0Tr` to `Matrix.trace`. -/
lemma r0ToMat_trace (x : R0) : Matrix.trace (r0ToMat x) = zwToC (r0Tr x) := by
  have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp [Matrix.trace, Matrix.diag]
  have htrA : Matrix.trace matA = wbC := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matA, a0C_add_a3C]
  have htrC : Matrix.trace matC = wbC := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matC, lamC_add_muC]
  have htrAC : Matrix.trace (matA * matC) = -2 * wC := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, matA, matC,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, zero_add]
    linear_combination lamC_a0C_add_muC_a3C
  have h2 : zwToC ⟨2, 0⟩ = 2 := by simp [zwToC]
  have hm2w : zwToC ⟨0, -2⟩ = -2 * wC := by simp [zwToC]
  simp only [r0ToMat, r0Tr, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr1, htrA, htrC,
    htrAC, map_add, map_mul, h2, zwToC_omegaBar, hm2w]
  ring

/-- `r0ToMat` sends quaternion conjugation to matrix adjugate (`tr(M) I - M`). -/
lemma r0ToMat_conj (x : R0) :
    r0ToMat (r0Conj x) = Matrix.trace (r0ToMat x) • 1 - r0ToMat x := by
  rw [r0ToMat_trace]
  simp only [r0ToMat, r0Conj, map_sub, map_neg, sub_smul, neg_smul]
  abel

/-- `r0ToMat` maps `r0Norm` to `Matrix.det`. -/
lemma r0ToMat_det (x : R0) : (r0ToMat x).det = zwToC (r0Norm x) := by
  have hmul : r0ToMat x * r0ToMat (r0Conj x) =
      zwToC (r0Norm x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← r0ToMat_mul, r0Mul_conj]
    simp [r0ToMat]
  have hch : r0ToMat x * (Matrix.trace (r0ToMat x) • 1 - r0ToMat x) =
      (r0ToMat x).det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    set M := r0ToMat x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.det_fin_two,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;> ring
  rw [r0ToMat_conj] at hmul
  have heq := hch.symm.trans hmul
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simpa using h00

/-- Embed any unit-norm element `x : R0` (`r0Norm x = 1`) into `UPMech.SL2C`. -/
def r0ToSL2 (x : R0) (hx : r0Norm x = 1) : SL2C :=
  ⟨r0ToMat x, by rw [r0ToMat_det, hx, map_one]⟩

/-- `zwToC : ZW →+* ℂ` is injective. -/
lemma zwToC_injective : Function.Injective zwToC := by
  intro x y h
  have hsqrt : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have him := congrArg Complex.im h
  simp only [zwToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.add_im,
    Complex.intCast_im, Complex.mul_im, Complex.intCast_re, wC, zero_add, zero_mul,
    add_zero] at him
  have hv_real : (x.v : ℝ) = (y.v : ℝ) := by nlinarith
  have hv : x.v = y.v := Int.cast_injective hv_real
  have hre := congrArg Complex.re h
  simp only [zwToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.add_re,
    Complex.intCast_re, Complex.mul_re, Complex.intCast_im, wC, zero_mul, sub_zero] at hre
  have hu_real : (x.u : ℝ) = (y.u : ℝ) := by rw [hv] at hre; linarith
  have hu : x.u = y.u := Int.cast_injective hu_real
  exact ZW.ext hu hv

/-- Multiplicativity of `r0Norm` on `R₀`. -/
lemma r0Norm_mul (x y : R0) : r0Norm (r0Mul x y) = r0Norm x * r0Norm y := by
  apply zwToC_injective
  rw [map_mul, ← r0ToMat_det, ← r0ToMat_det, ← r0ToMat_det, r0ToMat_mul, Matrix.det_mul]

/-- Quaternion conjugation is an involution on `R₀`. -/
lemma r0Conj_conj (x : R0) : r0Conj (r0Conj x) = x := by
  have htr : r0Tr (r0Conj x) = r0Tr x := by
    ext <;> simp [r0Tr, r0Conj, ZW.omegaBar] <;> ring
  apply R0.ext
  · change r0Tr (r0Conj x) - (r0Conj x).c0 = x.c0
    rw [htr]
    dsimp only [r0Conj]
    ring
  · dsimp only [r0Conj]; ring
  · dsimp only [r0Conj]; ring
  · dsimp only [r0Conj]; ring

/-- Quaternion conjugation preserves `r0Norm`. -/
lemma r0Norm_conj (x : R0) : r0Norm (r0Conj x) = r0Norm x := by
  dsimp only [r0Norm]
  rw [r0Conj_conj, r0Conj_mul]
  rfl

/-- The explicit arithmetic Kleinian subgroup `q7Group ≤ SL(2, ℂ)`, consisting of the unit-norm
elements of `R₀` with augmentation character `chi4 X = 1`. -/
def q7Group : Subgroup SL2C where
  carrier := {M : SL2C | ∃ X : R0, r0Norm X = 1 ∧ chi4 X = 1 ∧ r0ToMat X = M.1}
  one_mem' := ⟨r0One, by decide, by decide, r0ToMat_one⟩
  mul_mem' := by
    rintro M N ⟨X, hXn, hXc, hXm⟩ ⟨Y, hYn, hYc, hYm⟩
    refine ⟨r0Mul X Y, ?_, ?_, ?_⟩
    · rw [r0Norm_mul, hXn, hYn, one_mul]
    · rw [chi4_mul, hXc, hYc, one_mul]
    · rw [r0ToMat_mul, hXm, hYm]
      rfl
  inv_mem' := by
    rintro M ⟨X, hXn, hXc, hXm⟩
    refine ⟨r0Conj X, ?_, ?_, ?_⟩
    · rw [r0Norm_conj, hXn]
    · rw [chi4_conj, hXc]
    · have hmul : r0ToMat (r0Conj X) * M.1 = 1 := by
        rw [← hXm, ← r0ToMat_mul, r0Conj_mul, hXn]
        simp [r0ToMat]
      have hinv : M.1 * M⁻¹.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      calc r0ToMat (r0Conj X)
          = r0ToMat (r0Conj X) * (M.1 * M⁻¹.1) := by rw [hinv, Matrix.mul_one]
        _ = (r0ToMat (r0Conj X) * M.1) * M⁻¹.1 := by rw [Matrix.mul_assoc]
        _ = M⁻¹.1 := by rw [hmul, Matrix.one_mul]

end MatEmbedding

/-! ### Part 5: Three-relator presentation `C6Pres` and homomorphism `c6Hom : C6Pres →* q7Group` -/

/-- Three generators of the characteristic index-2 cover of `t12041(-1, 2)`. -/
inductive C6Gen : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- Signed generator in `FreeGroup C6Gen`: `(g, true) ↦ g` and `(g, false) ↦ g⁻¹`. -/
def c6Lit : C6Gen × Bool → FreeGroup C6Gen
  | (g, true) => FreeGroup.of g
  | (g, false) => (FreeGroup.of g)⁻¹

/-- Word in `FreeGroup C6Gen` given by a list of signed generators. -/
def c6Word (l : List (C6Gen × Bool)) : FreeGroup C6Gen :=
  (l.map c6Lit).prod

/-- First relator `a b C b a b a a b a a C a a b a a b` (length 18) of `C6Pres`. -/
def c6Rel1List : List (C6Gen × Bool) :=
  [(.a, true), (.b, true), (.c, false), (.b, true), (.a, true), (.b, true),
   (.a, true), (.a, true), (.b, true), (.a, true), (.a, true), (.c, false),
   (.a, true), (.a, true), (.b, true), (.a, true), (.a, true), (.b, true)]

/-- Second relator `a C C b C C a C a a b a a C` (length 14) of `C6Pres`. -/
def c6Rel2List : List (C6Gen × Bool) :=
  [(.a, true), (.c, false), (.c, false), (.b, true), (.c, false), (.c, false), (.a, true),
   (.c, false), (.a, true), (.a, true), (.b, true), (.a, true), (.a, true), (.c, false)]

/-- Third relator `c B c c B c c A c c B c c B c B A B` (length 18) of `C6Pres`. -/
def c6Rel3List : List (C6Gen × Bool) :=
  [(.c, true), (.b, false), (.c, true), (.c, true), (.b, false), (.c, true),
   (.c, true), (.a, false), (.c, true), (.c, true), (.b, false), (.c, true),
   (.c, true), (.b, false), (.c, true), (.b, false), (.a, false), (.b, false)]

/-- Relator set of the three-relator presentation of the characteristic index-2 cover of
`t12041(-1, 2)`. -/
def c6Rels : Set (FreeGroup C6Gen) :=
  {c6Word c6Rel1List, c6Word c6Rel2List, c6Word c6Rel3List}

/-- Presented group `⟨a, b, c | c6Rel1, c6Rel2, c6Rel3⟩`. -/
abbrev C6Pres : Type := PresentedGroup c6Rels

/-- Signed generator interpreted in `R₀`. -/
def r0Lit : C6Gen × Bool → R0
  | (.a, true) => r0A
  | (.a, false) => r0Conj r0A
  | (.b, true) => r0B
  | (.b, false) => r0Conj r0B
  | (.c, true) => r0C
  | (.c, false) => r0Conj r0C

/-- Evaluate a list of signed generators in `R₀`. -/
def r0Word : List (C6Gen × Bool) → R0
  | [] => r0One
  | s :: t => r0Mul (r0Lit s) (r0Word t)

noncomputable section PresentationHom

/-- View a unit-norm, `χ₄ = 1` element of `R₀` as an element of `q7Group`. -/
def q7ElemOfR0 (x : R0) (hn : r0Norm x = 1) (hc : chi4 x = 1) : q7Group :=
  ⟨r0ToSL2 x hn, ⟨x, hn, hc, rfl⟩⟩

/-- Generator assignment `a, b, c ↦ A, B, C ∈ q7Group`. -/
def c6GenMap : C6Gen → q7Group
  | .a => q7ElemOfR0 r0A (by decide) (by decide)
  | .b => q7ElemOfR0 r0B (by decide) (by decide)
  | .c => q7ElemOfR0 r0C (by decide) (by decide)

private lemma q7ElemOfR0_inv_val (x : R0) (hn : r0Norm x = 1) (hc : chi4 x = 1) :
    ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1 = r0ToMat (r0Conj x) := by
  have hmul : r0ToMat (r0Conj x) * (q7ElemOfR0 x hn hc).1.1 = 1 := by
    change r0ToMat (r0Conj x) * r0ToMat x = 1
    rw [← r0ToMat_mul, r0Conj_mul, hn]
    simp [r0ToMat]
  have hinv : (q7ElemOfR0 x hn hc).1.1 * ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1 = 1 := by
    change (q7ElemOfR0 x hn hc).1.1 * (q7ElemOfR0 x hn hc).1⁻¹.1 = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1
      = (r0ToMat (r0Conj x) * (q7ElemOfR0 x hn hc).1.1) *
          ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1 := by rw [hmul, Matrix.one_mul]
    _ = r0ToMat (r0Conj x) *
          ((q7ElemOfR0 x hn hc).1.1 * ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1) := by
        rw [Matrix.mul_assoc]
    _ = r0ToMat (r0Conj x) := by rw [hinv, Matrix.mul_one]

private lemma lift_c6Lit_val (s : C6Gen × Bool) :
    (FreeGroup.lift c6GenMap (c6Lit s)).1.1 = r0ToMat (r0Lit s) := by
  rcases s with ⟨g, b⟩
  have hof : FreeGroup.lift c6GenMap (FreeGroup.of g) = c6GenMap g := by simp
  cases b
  · simp only [c6Lit, map_inv, hof]
    cases g <;> exact q7ElemOfR0_inv_val _ (by decide) (by decide)
  · simp only [c6Lit, hof]
    cases g <;> rfl

private lemma lift_c6Word_val (l : List (C6Gen × Bool)) :
    (FreeGroup.lift c6GenMap (c6Word l)).1.1 = r0ToMat (r0Word l) := by
  induction l with
  | nil =>
    simp [c6Word, r0Word, r0ToMat_one]
  | cons s t ih =>
    simp only [c6Word, List.map_cons, List.prod_cons, map_mul, r0Word, r0ToMat_mul]
    change (FreeGroup.lift c6GenMap (c6Lit s)).1.1 * (FreeGroup.lift c6GenMap (c6Word t)).1.1 = _
    rw [lift_c6Lit_val, ih]

private lemma c6Word_eq_one_of_r0Word (l : List (C6Gen × Bool)) (h : r0Word l = r0One) :
    FreeGroup.lift c6GenMap (c6Word l) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [lift_c6Word_val, h, r0ToMat_one]
  rfl

private lemma r0Word_c6Rel1 : r0Word c6Rel1List = r0One := by
  have h1 : r0Word [(.b, true), (.a, true), (.a, true), (.b, true)] =
      ⟨⟨4, 1⟩, ⟨2, -2⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩ := by decide
  have h2 : r0Word [(.a, true), (.c, false), (.a, true), (.a, true),
      (.b, true), (.a, true), (.a, true), (.b, true)] =
      ⟨⟨1, 1⟩, ⟨3, -1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩⟩ := by
    change r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.c, false))
      (r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.a, true)) (r0Word _)))) = _
    rw [h1]; decide
  have h3 : r0Word [(.a, true), (.a, true), (.b, true), (.a, true),
      (.a, true), (.c, false), (.a, true), (.a, true),
      (.b, true), (.a, true), (.a, true), (.b, true)] =
      ⟨⟨2, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨2, -1⟩⟩ := by
    change r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.a, true))
      (r0Mul (r0Lit (.b, true)) (r0Mul (r0Lit (.a, true)) (r0Word _)))) = _
    rw [h2]; decide
  have h4 : r0Word [(.c, false), (.b, true), (.a, true), (.b, true),
      (.a, true), (.a, true), (.b, true), (.a, true),
      (.a, true), (.c, false), (.a, true), (.a, true),
      (.b, true), (.a, true), (.a, true), (.b, true)] =
      ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩ := by
    change r0Mul (r0Lit (.c, false)) (r0Mul (r0Lit (.b, true))
      (r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.b, true)) (r0Word _)))) = _
    rw [h3]; decide
  change r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.b, true)) (r0Word _)) = r0One
  rw [h4]; decide

private lemma r0Word_c6Rel2 : r0Word c6Rel2List = r0One := by
  have h1 : r0Word [(.b, true), (.a, true), (.a, true), (.c, false)] =
      ⟨⟨-4, -1⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩ := by decide
  have h2 : r0Word [(.a, true), (.c, false), (.a, true), (.a, true),
      (.b, true), (.a, true), (.a, true), (.c, false)] =
      ⟨⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ := by
    change r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.c, false))
      (r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.a, true)) (r0Word _)))) = _
    rw [h1]; decide
  have h3 : r0Word [(.c, false), (.b, true), (.c, false), (.c, false),
      (.a, true), (.c, false), (.a, true), (.a, true),
      (.b, true), (.a, true), (.a, true), (.c, false)] =
      ⟨⟨-1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := by
    change r0Mul (r0Lit (.c, false)) (r0Mul (r0Lit (.b, true))
      (r0Mul (r0Lit (.c, false)) (r0Mul (r0Lit (.c, false)) (r0Word _)))) = _
    rw [h2]; decide
  change r0Mul (r0Lit (.a, true)) (r0Mul (r0Lit (.c, false)) (r0Word _)) = r0One
  rw [h3]; decide

private lemma r0Word_c6Rel3 : r0Word c6Rel3List = r0One := by
  have h1 : r0Word [(.c, true), (.b, false), (.a, false), (.b, false)] =
      ⟨⟨-1, -1⟩, ⟨-2, 0⟩, ⟨-3, 1⟩, ⟨0, 1⟩⟩ := by decide
  have h2 : r0Word [(.b, false), (.c, true), (.c, true), (.b, false),
      (.c, true), (.b, false), (.a, false), (.b, false)] =
      ⟨⟨-2, -2⟩, ⟨1, -1⟩, ⟨-4, 2⟩, ⟨1, 0⟩⟩ := by
    change r0Mul (r0Lit (.b, false)) (r0Mul (r0Lit (.c, true))
      (r0Mul (r0Lit (.c, true)) (r0Mul (r0Lit (.b, false)) (r0Word _)))) = _
    rw [h1]; decide
  have h3 : r0Word [(.c, true), (.a, false), (.c, true), (.c, true),
      (.b, false), (.c, true), (.c, true), (.b, false),
      (.c, true), (.b, false), (.a, false), (.b, false)] =
      ⟨⟨0, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩ := by
    change r0Mul (r0Lit (.c, true)) (r0Mul (r0Lit (.a, false))
      (r0Mul (r0Lit (.c, true)) (r0Mul (r0Lit (.c, true)) (r0Word _)))) = _
    rw [h2]; decide
  have h4 : r0Word [(.c, true), (.c, true), (.b, false), (.c, true),
      (.c, true), (.a, false), (.c, true), (.c, true),
      (.b, false), (.c, true), (.c, true), (.b, false),
      (.c, true), (.b, false), (.a, false), (.b, false)] =
      ⟨⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩ := by
    change r0Mul (r0Lit (.c, true)) (r0Mul (r0Lit (.c, true))
      (r0Mul (r0Lit (.b, false)) (r0Mul (r0Lit (.c, true)) (r0Word _)))) = _
    rw [h3]; decide
  change r0Mul (r0Lit (.c, true)) (r0Mul (r0Lit (.b, false)) (r0Word _)) = r0One
  rw [h4]; decide

/-- Canonical group homomorphism `c6Hom : C6Pres →* q7Group` sending `a, b, c` to `A, B, C`. -/
def c6Hom : C6Pres →* q7Group :=
  PresentedGroup.toGroup (f := c6GenMap) (by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · exact c6Word_eq_one_of_r0Word c6Rel1List r0Word_c6Rel1
    · exact c6Word_eq_one_of_r0Word c6Rel2List r0Word_c6Rel2
    · exact c6Word_eq_one_of_r0Word c6Rel3List r0Word_c6Rel3)

end PresentationHom

end Depth1
end
