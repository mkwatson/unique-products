/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.PeakFree.SL2
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `ℤ[ζ₁₂]` Arithmetic Holonomy of `m159(2, 3)` and Non-UP Shadow Lemma

Defines `IUPLaw.IsNonUPPair`, the exact `ℤ[ζ₁₂]` quaternion order `IUPLaw.M159R0`, and the
arithmetic `SL(2, ℂ)` holonomy image `IUPLaw.M159MatGroup`, together with the projection lemma
`IUPLaw.ShadowPeak.shadow_isNonUPPair` and ring injectivity `IUPLaw.M159.m159ToMat_injective`.
-/

@[expose] public section

namespace IUPLaw

open Complex Matrix Finset UPMech Classify


/-- A finite pair `(A, B)` witnesses failure of `UniqueProds` when both sets are nonempty and every
product `a * b` has a distinct second factorization `a' * b' = a * b`. -/
def IsNonUPPair {G : Type*} [Group G] (A B : Finset G) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
    ∀ a ∈ A, ∀ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B, (a', b') ≠ (a, b) ∧ a' * b' = a * b

/-! ### Part 2: Exact `ℤ[ζ₁₂]` arithmetic holonomy of `m159(2, 3)` (ID 275, `I_UP = 5`) -/

/-- Exact SnapPy relators `[aaabbbabbbaaab, aabaaabaabaaabaaBB]` of Hodgson–Weeks census ID 275
`m159(2, 3)` (`H₁ = ℤ/70ℤ`, `I_UP = 5`). -/
def relsM159 : List (Word 2) :=
  [ [g0, g0, g0, g1, g1, g1, g0, g1, g1, g1, g0, g0, g0, g1],
    [g0, g0, g1, g0, g0, g0, g1, g0, g0, g1, g0, g0, g0, g1,
      g0, g0, G1, G1] ]

/-- Exact presented group `π₁(m159(2, 3))` (census ID 275). -/
abbrev M159Pres : Type := PresGroup relsM159


/-- The ring `ℤ[ζ₁₂] = ℤ[z] / (z⁴ - z² + 1)`, represented in the power basis
`c0 + c1 z + c2 z² + c3 z³`. -/
@[ext]
structure ZZ12 : Type where
  /-- Coefficient of `1`. -/
  c0 : ℤ
  /-- Coefficient of `z = ζ₁₂`. -/
  c1 : ℤ
  /-- Coefficient of `z² = ω`. -/
  c2 : ℤ
  /-- Coefficient of `z³ = i`. -/
  c3 : ℤ
  deriving DecidableEq

namespace ZZ12

/-- Addition in `ℤ[ζ₁₂]`. -/
def add (x y : ZZ12) : ZZ12 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

/-- Negation in `ℤ[ζ₁₂]`. -/
def neg (x : ZZ12) : ZZ12 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Subtraction in `ℤ[ζ₁₂]`. -/
def sub (x y : ZZ12) : ZZ12 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

/-- Multiplication in `ℤ[ζ₁₂]` modulo `z⁴ = z² - 1` (`z⁵ = z³ - z`, `z⁶ = -1`). -/
def mul (x y : ZZ12) : ZZ12 :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let d4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let d5 := x.c2 * y.c3 + x.c3 * y.c2
  let d6 := x.c3 * y.c3
  ⟨d0 - d4 - d6, d1 - d5, d2 + d4, d3 + d5⟩

instance : Zero ZZ12 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One ZZ12 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add ZZ12 := ⟨add⟩
instance : Neg ZZ12 := ⟨neg⟩
instance : Sub ZZ12 := ⟨sub⟩
instance : Mul ZZ12 := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : ZZ12).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : ZZ12).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : ZZ12).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : ZZ12).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : ZZ12).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : ZZ12).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : ZZ12).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : ZZ12).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : ZZ12) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : ZZ12) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : ZZ12) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : ZZ12) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : ZZ12) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : ZZ12) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : ZZ12) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : ZZ12) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : ZZ12) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : ZZ12) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : ZZ12) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : ZZ12) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma mul_c0 (x y : ZZ12) :
    (x * y).c0 = x.c0 * y.c0 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) - x.c3 * y.c3 := rfl
@[simp] lemma mul_c1 (x y : ZZ12) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - (x.c2 * y.c3 + x.c3 * y.c2) := rfl
@[simp] lemma mul_c2 (x y : ZZ12) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 +
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] lemma mul_c3 (x y : ZZ12) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 +
      (x.c2 * y.c3 + x.c3 * y.c2) := rfl

instance : CommRing ZZ12 where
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

/-- Trace `tr(a) = ζ₁₂` in `ℤ[ζ₁₂]`. -/
def trA : ZZ12 := ⟨0, 1, 0, 0⟩

/-- Trace `tr(b) = ζ₁₂` in `ℤ[ζ₁₂]`. -/
def trB : ZZ12 := ⟨0, 1, 0, 0⟩

/-- Trace `tr(ab) = 2 - 2 ζ₁₂² = 1 - i √3` in `ℤ[ζ₁₂]`. -/
def trAB : ZZ12 := ⟨2, 0, -2, 0⟩

/-- Fricke constant `cBA = tr(ab) - tr(a) tr(b) = 2 - 3 ζ₁₂²` in `ℤ[ζ₁₂]`. -/
def cBA : ZZ12 := ⟨2, 0, -3, 0⟩

end ZZ12

/-- Primitive 12th root of unity `ζ₁₂ = (√3 + i) / 2 ∈ ℂ`. -/
noncomputable def zeta12C : ℂ :=
  ⟨Real.sqrt 3 / 2, 1 / 2⟩

lemma zeta12C_poly : zeta12C ^ 4 - zeta12C ^ 2 + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : zeta12C ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext
    · simp only [sq, zeta12C, Complex.mul_re]; nlinarith
    · simp only [sq, zeta12C, Complex.mul_im]; nlinarith
  have h4 : zeta12C ^ 4 = (zeta12C ^ 2) ^ 2 := by ring
  rw [h4, hsq]
  apply Complex.ext
  · simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.zero_re]
    nlinarith
  · simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
      Complex.zero_im]
    nlinarith

/-- Ring homomorphism `ℤ[ζ₁₂] →+* ℂ` sending `z ↦ zeta12C`. -/
noncomputable def zz12ToC : ZZ12 →+* ℂ where
  toFun x := (x.c0 : ℂ) + (x.c1 : ℂ) * zeta12C +
    (x.c2 : ℂ) * zeta12C ^ 2 + (x.c3 : ℂ) * zeta12C ^ 3
  map_one' := by simp
  map_mul' x y := by
    simp only [ZZ12.mul_c0, ZZ12.mul_c1, ZZ12.mul_c2, ZZ12.mul_c3,
      Int.cast_add, Int.cast_sub, Int.cast_mul]
    linear_combination
      -((x.c1 : ℂ) * (y.c3 : ℂ) + (x.c2 : ℂ) * (y.c2 : ℂ) + (x.c3 : ℂ) * (y.c1 : ℂ) +
        ((x.c2 : ℂ) * (y.c3 : ℂ) + (x.c3 : ℂ) * (y.c2 : ℂ)) * zeta12C +
        (x.c3 : ℂ) * (y.c3 : ℂ) * (zeta12C ^ 2 + 1)) * zeta12C_poly
  map_zero' := by simp
  map_add' x y := by
    simp only [ZZ12.add_c0, ZZ12.add_c1, ZZ12.add_c2, ZZ12.add_c3, Int.cast_add]
    ring

/-- Rank-4 `ℤ[ζ₁₂]`-quaternion order `R₁₅₉ = ℤ[ζ₁₂]{I, A, B, AB}` of `m159(2, 3)`. -/
@[ext]
structure M159R0 : Type where
  /-- Coefficient of `I`. -/
  c0 : ZZ12
  /-- Coefficient of `A`. -/
  c1 : ZZ12
  /-- Coefficient of `B`. -/
  c2 : ZZ12
  /-- Coefficient of `AB`. -/
  c3 : ZZ12
  deriving DecidableEq

/-- Identity element of `M159R0`. -/
def m159One : M159R0 := ⟨1, 0, 0, 0⟩

/-- Generator `A` of `M159R0`. -/
def m159A : M159R0 := ⟨0, 1, 0, 0⟩

/-- Generator `B` of `M159R0`. -/
def m159B : M159R0 := ⟨0, 0, 1, 0⟩

/-- Reduced trace in `M159R0`. -/
def m159Tr (x : M159R0) : ZZ12 :=
  ⟨2, 0, 0, 0⟩ * x.c0 + ZZ12.trA * x.c1 + ZZ12.trB * x.c2 + ZZ12.trAB * x.c3

/-- Quaternion conjugation `X̄ = tr(X) I - X` in `M159R0`. -/
def m159Conj (x : M159R0) : M159R0 :=
  ⟨m159Tr x - x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Exact multiplication in `M159R0` determined by `A² = trA·A - I`, `B² = trB·B - I`, and
`BA = cBA·I + trB·A + trA·B - AB`. -/
def m159Mul (x y : M159R0) : M159R0 :=
  let ta := ZZ12.trA
  let tb := ZZ12.trB
  let tab := ZZ12.trAB
  let cba := ZZ12.cBA
  { c0 := x.c0 * y.c0 - x.c1 * y.c1 + cba * (x.c2 * y.c1) - x.c2 * y.c2 -
      ta * (x.c2 * y.c3) - tb * (x.c3 * y.c1) - x.c3 * y.c3
    c1 := x.c0 * y.c1 + x.c1 * y.c0 + ta * (x.c1 * y.c1) + tb * (x.c2 * y.c1) +
      x.c2 * y.c3 + tab * (x.c3 * y.c1) - x.c3 * y.c2
    c2 := x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 + ta * (x.c2 * y.c1) +
      tb * (x.c2 * y.c2) + tab * (x.c2 * y.c3) + x.c3 * y.c1
    c3 := x.c0 * y.c3 + x.c1 * y.c2 + ta * (x.c1 * y.c3) - x.c2 * y.c1 +
      x.c3 * y.c0 + tb * (x.c3 * y.c2) + tab * (x.c3 * y.c3) }

/-- Companion parameter `c₁₅₉` satisfying `c₁₅₉² + zz12ToC cBA * c₁₅₉ + 1 = 0`. -/
lemma complex_exists_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z :=
  IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)

noncomputable def c159 : ℂ :=
  ((-zz12ToC ZZ12.cBA +
    Classical.choose (complex_exists_sq (zz12ToC ZZ12.cBA ^ 2 - 4))) / 2)

lemma c159_quad : c159 ^ 2 + zz12ToC ZZ12.cBA * c159 + 1 = 0 := by
  have hw := Classical.choose_spec (complex_exists_sq (zz12ToC ZZ12.cBA ^ 2 - 4))
  dsimp only [c159]
  linear_combination (1 / 4 : ℂ) * hw

/-- Companion generator matrix `A₁₅₉ = !![0, -1; 1, ζ₁₂] ∈ SL(2, ℂ)` of `m159(2, 3)`. -/
noncomputable def m159GenA : SL2C :=
  ⟨!![0, -1; 1, zz12ToC ZZ12.trA], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩

/-- Companion generator matrix `B₁₅₉ = !![0, c₁₅₉ + cBA; c₁₅₉, ζ₁₂] ∈ SL(2, ℂ)` of
`m159(2, 3)`. -/
noncomputable def m159GenB : SL2C :=
  ⟨!![0, c159 + zz12ToC ZZ12.cBA; c159, zz12ToC ZZ12.trB], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -c159_quad⟩

/-- Exact complex matrix embedding `M159R0 → M₂(ℂ)` sending `{I, A, B, AB}` to
`{1, m159GenA, m159GenB, m159GenA * m159GenB}`. -/
noncomputable def m159ToMat (x : M159R0) : Matrix (Fin 2) (Fin 2) ℂ :=
  zz12ToC x.c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
  zz12ToC x.c1 • m159GenA.1 +
  zz12ToC x.c2 • m159GenB.1 +
  zz12ToC x.c3 • (m159GenA.1 * m159GenB.1)

private lemma m159GenA_sq :
    m159GenA.1 * m159GenA.1 = zz12ToC ZZ12.trA • m159GenA.1 - 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m159GenA, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma m159GenB_sq :
    m159GenB.1 * m159GenB.1 = zz12ToC ZZ12.trB • m159GenB.1 - 1 := by
  have hc := c159_quad
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m159GenB, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hc
  · ring
  · linear_combination hc

private lemma m159GenB_mul_A :
    m159GenB.1 * m159GenA.1 =
      zz12ToC ZZ12.cBA • 1 + zz12ToC ZZ12.trB • m159GenA.1 +
      zz12ToC ZZ12.trA • m159GenB.1 - m159GenA.1 * m159GenB.1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m159GenA, m159GenB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma m159ToMat_one : m159ToMat m159One = 1 := by
  simp [m159ToMat, m159One]

lemma m159ToMat_mul (x y : M159R0) :
    m159ToMat (m159Mul x y) = m159ToMat x * m159ToMat y := by
  have hA2 := m159GenA_sq
  have hB2 := m159GenB_sq
  have hBA := m159GenB_mul_A
  have hAB_sum : zz12ToC ZZ12.cBA + zz12ToC ZZ12.trA * zz12ToC ZZ12.trB = zz12ToC ZZ12.trAB := by
    rw [← map_mul, ← map_add]
    congr 1
  have hB_AB : m159GenB.1 * (m159GenA.1 * m159GenB.1) =
      -(zz12ToC ZZ12.trA • 1) + m159GenA.1 + zz12ToC ZZ12.trAB • m159GenB.1 := by
    calc m159GenB.1 * (m159GenA.1 * m159GenB.1)
        = (m159GenB.1 * m159GenA.1) * m159GenB.1 := by rw [Matrix.mul_assoc]
      _ = (zz12ToC ZZ12.cBA • 1 + zz12ToC ZZ12.trB • m159GenA.1 +
            zz12ToC ZZ12.trA • m159GenB.1 - m159GenA.1 * m159GenB.1) * m159GenB.1 := by rw [hBA]
      _ = zz12ToC ZZ12.cBA • m159GenB.1 + zz12ToC ZZ12.trB • (m159GenA.1 * m159GenB.1) +
            zz12ToC ZZ12.trA • (m159GenB.1 * m159GenB.1) -
            m159GenA.1 * (m159GenB.1 * m159GenB.1) := by
          simp [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
      _ = zz12ToC ZZ12.cBA • m159GenB.1 + zz12ToC ZZ12.trB • (m159GenA.1 * m159GenB.1) +
            zz12ToC ZZ12.trA • (zz12ToC ZZ12.trB • m159GenB.1 - 1) -
            m159GenA.1 * (zz12ToC ZZ12.trB • m159GenB.1 - 1) := by rw [hB2]
      _ = -(zz12ToC ZZ12.trA • 1) + m159GenA.1 +
            (zz12ToC ZZ12.cBA + zz12ToC ZZ12.trA * zz12ToC ZZ12.trB) • m159GenB.1 := by
          simp only [smul_sub, Matrix.mul_sub, Matrix.mul_smul, smul_smul, Matrix.mul_one,
            add_smul]
          abel
      _ = -(zz12ToC ZZ12.trA • 1) + m159GenA.1 + zz12ToC ZZ12.trAB • m159GenB.1 := by rw [hAB_sum]
  have hAB_A : (m159GenA.1 * m159GenB.1) * m159GenA.1 =
      -(zz12ToC ZZ12.trB • 1) + zz12ToC ZZ12.trAB • m159GenA.1 + m159GenB.1 := by
    calc (m159GenA.1 * m159GenB.1) * m159GenA.1
        = m159GenA.1 * (m159GenB.1 * m159GenA.1) := by rw [Matrix.mul_assoc]
      _ = m159GenA.1 * (zz12ToC ZZ12.cBA • 1 + zz12ToC ZZ12.trB • m159GenA.1 +
            zz12ToC ZZ12.trA • m159GenB.1 - m159GenA.1 * m159GenB.1) := by rw [hBA]
      _ = zz12ToC ZZ12.cBA • m159GenA.1 + zz12ToC ZZ12.trB • (m159GenA.1 * m159GenA.1) +
            zz12ToC ZZ12.trA • (m159GenA.1 * m159GenB.1) -
            (m159GenA.1 * m159GenA.1) * m159GenB.1 := by
          simp [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
      _ = zz12ToC ZZ12.cBA • m159GenA.1 + zz12ToC ZZ12.trB • (zz12ToC ZZ12.trA • m159GenA.1 - 1) +
            zz12ToC ZZ12.trA • (m159GenA.1 * m159GenB.1) -
            (zz12ToC ZZ12.trA • m159GenA.1 - 1) * m159GenB.1 := by rw [hA2]
      _ = -(zz12ToC ZZ12.trB • 1) +
            (zz12ToC ZZ12.cBA + zz12ToC ZZ12.trA * zz12ToC ZZ12.trB) • m159GenA.1 +
            m159GenB.1 := by
          simp only [smul_sub, Matrix.sub_mul, Matrix.smul_mul, smul_smul, Matrix.one_mul,
            add_smul, mul_comm (zz12ToC ZZ12.trB)]
          abel
      _ = -(zz12ToC ZZ12.trB • 1) + zz12ToC ZZ12.trAB • m159GenA.1 + m159GenB.1 := by rw [hAB_sum]
  have hAB_sq : (m159GenA.1 * m159GenB.1) * (m159GenA.1 * m159GenB.1) =
      zz12ToC ZZ12.trAB • (m159GenA.1 * m159GenB.1) - 1 := by
    calc (m159GenA.1 * m159GenB.1) * (m159GenA.1 * m159GenB.1)
        = ((m159GenA.1 * m159GenB.1) * m159GenA.1) * m159GenB.1 := by simp only [Matrix.mul_assoc]
      _ = (-(zz12ToC ZZ12.trB • 1) + zz12ToC ZZ12.trAB • m159GenA.1 + m159GenB.1) *
            m159GenB.1 := by rw [hAB_A]
      _ = -(zz12ToC ZZ12.trB • m159GenB.1) + zz12ToC ZZ12.trAB • (m159GenA.1 * m159GenB.1) +
            (m159GenB.1 * m159GenB.1) := by
          simp [Matrix.add_mul]
      _ = -(zz12ToC ZZ12.trB • m159GenB.1) + zz12ToC ZZ12.trAB • (m159GenA.1 * m159GenB.1) +
            (zz12ToC ZZ12.trB • m159GenB.1 - 1) := by rw [hB2]
      _ = zz12ToC ZZ12.trAB • (m159GenA.1 * m159GenB.1) - 1 := by abel
  have hA_AB : m159GenA.1 * (m159GenA.1 * m159GenB.1) =
      zz12ToC ZZ12.trA • (m159GenA.1 * m159GenB.1) - m159GenB.1 := by
    rw [← Matrix.mul_assoc, hA2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hAB_B : (m159GenA.1 * m159GenB.1) * m159GenB.1 =
      zz12ToC ZZ12.trB • (m159GenA.1 * m159GenB.1) - m159GenA.1 := by
    rw [Matrix.mul_assoc, hB2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simp only [m159ToMat, m159Mul, map_add, map_sub, map_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hA2, hB2, hBA, hA_AB, hB_AB, hAB_A, hAB_B, hAB_sq]
  simp only [smul_add, smul_sub, smul_neg, add_smul, sub_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma m159ToMat_trace (x : M159R0) :
    Matrix.trace (m159ToMat x) = zz12ToC (m159Tr x) := by
  have htrA : Matrix.trace m159GenA.1 = zz12ToC ZZ12.trA := by
    simp [m159GenA, Matrix.trace, Matrix.diag]
  have htrB : Matrix.trace m159GenB.1 = zz12ToC ZZ12.trB := by
    simp [m159GenB, Matrix.trace, Matrix.diag]
  have htrAB : Matrix.trace (m159GenA.1 * m159GenB.1) = zz12ToC ZZ12.trAB := by
    have hsum : zz12ToC ZZ12.cBA + zz12ToC ZZ12.trA * zz12ToC ZZ12.trB = zz12ToC ZZ12.trAB := by
      rw [← map_mul, ← map_add]; congr 1
    have htr : Matrix.trace (m159GenA.1 * m159GenB.1) =
        zz12ToC ZZ12.cBA + zz12ToC ZZ12.trA * zz12ToC ZZ12.trB := by
      simp [m159GenA, m159GenB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [htr, hsum]
  have h2 : zz12ToC ⟨2, 0, 0, 0⟩ = 2 := by
    change ((2 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * zeta12C +
      ((0 : ℤ) : ℂ) * zeta12C ^ 2 + ((0 : ℤ) : ℂ) * zeta12C ^ 3 = 2
    simp
  simp only [m159ToMat, m159Tr, map_add, map_mul, h2, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, htrA, htrB, htrAB]
  ring

/-- Evaluate a single literal in `M159R0`. -/
def m159Lit (l : Fin 2 × Bool) : M159R0 :=
  match l.1, l.2 with
  | 0, true => m159A
  | 0, false => m159Conj m159A
  | 1, true => m159B
  | 1, false => m159Conj m159B

/-- Evaluate a word on `Fin 2` in `M159R0`. -/
def m159WordR0 : Word 2 → M159R0
  | [] => m159One
  | l :: rest => m159Mul (m159Lit l) (m159WordR0 rest)

private lemma m159GenA_inv_val : (m159GenA⁻¹ : SL2C).1 = m159ToMat (m159Conj m159A) := by
  have hm : m159ToMat (m159Conj m159A) * m159GenA.1 = 1 := by
    have hmul : m159Mul (m159Conj m159A) m159A = m159One := by decide
    have hA : m159ToMat m159A = m159GenA.1 := by
      simp [m159ToMat, m159A]
    rw [← hA, ← m159ToMat_mul, hmul, m159ToMat_one]
  have hinv : m159GenA.1 * (m159GenA⁻¹ : SL2C).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel m159GenA)
  calc (m159GenA⁻¹ : SL2C).1
      = (m159ToMat (m159Conj m159A) * m159GenA.1) * (m159GenA⁻¹ : SL2C).1 := by
        rw [hm, Matrix.one_mul]
    _ = m159ToMat (m159Conj m159A) * (m159GenA.1 * (m159GenA⁻¹ : SL2C).1) := by
        rw [Matrix.mul_assoc]
    _ = m159ToMat (m159Conj m159A) := by rw [hinv, Matrix.mul_one]

private lemma m159GenB_inv_val : (m159GenB⁻¹ : SL2C).1 = m159ToMat (m159Conj m159B) := by
  have hm : m159ToMat (m159Conj m159B) * m159GenB.1 = 1 := by
    have hmul : m159Mul (m159Conj m159B) m159B = m159One := by decide
    have hB : m159ToMat m159B = m159GenB.1 := by
      simp [m159ToMat, m159B]
    rw [← hB, ← m159ToMat_mul, hmul, m159ToMat_one]
  have hinv : m159GenB.1 * (m159GenB⁻¹ : SL2C).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel m159GenB)
  calc (m159GenB⁻¹ : SL2C).1
      = (m159ToMat (m159Conj m159B) * m159GenB.1) * (m159GenB⁻¹ : SL2C).1 := by
        rw [hm, Matrix.one_mul]
    _ = m159ToMat (m159Conj m159B) * (m159GenB.1 * (m159GenB⁻¹ : SL2C).1) := by
        rw [Matrix.mul_assoc]
    _ = m159ToMat (m159Conj m159B) := by rw [hinv, Matrix.mul_one]

/-- Generator assignment `Fin 2 → SL(2, ℂ)` for `m159(2, 3)`. -/
noncomputable def m159GenMap : Fin 2 → SL2C
  | 0 => m159GenA
  | 1 => m159GenB

private lemma m159Lift_word (w : Word 2) :
    (FreeGroup.lift m159GenMap (FreeGroup.mk w)).1 = m159ToMat (m159WordR0 w) := by
  induction w with
  | nil =>
    change (1 : SL2C).1 = m159ToMat m159One
    rw [m159ToMat_one]; rfl
  | cons l rest ih =>
    have hmk : FreeGroup.mk (l :: rest) =
        (if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹) * FreeGroup.mk rest := by
      cases l with
      | mk i b => cases b <;> rfl
    rw [hmk, map_mul]
    change (FreeGroup.lift m159GenMap
      (if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹)).1 *
      (FreeGroup.lift m159GenMap (FreeGroup.mk rest)).1 = _
    rw [ih, m159WordR0, m159ToMat_mul]
    rcases l with ⟨i, b⟩
    have hof : FreeGroup.lift m159GenMap (FreeGroup.of i) = m159GenMap i := by simp
    fin_cases i <;> cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hof, m159GenMap]
      rw [m159GenA_inv_val]; rfl
    · simp only [↓reduceIte, hof, m159GenMap, m159Lit, m159ToMat, m159A,
        map_zero, map_one, zero_smul, one_smul, zero_add, add_zero]
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hof, m159GenMap]
      rw [m159GenB_inv_val]; rfl
    · simp only [↓reduceIte, hof, m159GenMap, m159Lit, m159ToMat, m159B,
        map_zero, map_one, zero_smul, one_smul, zero_add, add_zero]

private lemma m159WordR0_rel1 :
    m159WordR0 [g0, g0, g0, g1, g1, g1, g0, g1, g1, g1,
      g0, g0, g0, g1] = m159One := by
  have h1 : m159WordR0 [g0, g1] =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩ := by decide
  have h2 : m159WordR0 [g0, g0, g0, g1] =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨-1, 0, 1, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g0) (m159WordR0 _)) = _
    rw [h1]; decide
  have h3 : m159WordR0 [g1, g1, g0, g0, g0, g1] =
      ⟨⟨1, 0, 1, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 0, 1⟩, ⟨1, 0, -1, 0⟩⟩ := by
    change m159Mul (m159Lit g1) (m159Mul (m159Lit g1) (m159WordR0 _)) = _
    rw [h2]; decide
  have h4 : m159WordR0 [g0, g1, g1, g1, g0, g0, g0, g1] =
      ⟨⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g1) (m159WordR0 _)) = _
    rw [h3]; decide
  have h5 : m159WordR0 [g1, g1, g0, g1, g1, g1, g0, g0, g0, g1] =
      ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, -1, 0⟩⟩ := by
    change m159Mul (m159Lit g1) (m159Mul (m159Lit g1) (m159WordR0 _)) = _
    rw [h4]; decide
  have h6 : m159WordR0 [g0, g1, g1, g1, g0, g1, g1, g1,
      g0, g0, g0, g1] =
      ⟨⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g1) (m159WordR0 _)) = _
    rw [h5]; decide
  change m159Mul (m159Lit g0) (m159Mul (m159Lit g0) (m159WordR0 _)) = m159One
  rw [h6]; decide

private lemma m159WordR0_rel2 :
    m159WordR0 [g0, g0, g1, g0, g0, g0, g1, g0, g0, g1,
      g0, g0, g0, g1, g0, g0, G1, G1] = m159One := by
  have h1 : m159WordR0 [G1, G1] =
      ⟨⟨-1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by decide
  have h2 : m159WordR0 [g0, g0, G1, G1] =
      ⟨⟨1, 0, -1, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g0) (m159WordR0 _)) = _
    rw [h1]; decide
  have h3 : m159WordR0 [g0, g1, g0, g0, G1, G1] =
      ⟨⟨1, 0, 1, 0⟩, ⟨0, -1, 0, 2⟩, ⟨0, -1, 0, 1⟩, ⟨-1, 0, 0, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g1) (m159WordR0 _)) = _
    rw [h2]; decide
  have h4 : m159WordR0 [g0, g0, g0, g1, g0, g0, G1, G1] =
      ⟨⟨1, 0, -2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, -1⟩, ⟨0, 0, -1, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g0) (m159WordR0 _)) = _
    rw [h3]; decide
  have h5 : m159WordR0 [g0, g1, g0, g0, g0, g1, g0, g0, G1, G1] =
      ⟨⟨0, 0, 1, 0⟩, ⟨0, -2, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g1) (m159WordR0 _)) = _
    rw [h4]; decide
  have h6 : m159WordR0 [g1, g0, g0, g1, g0, g0, g0, g1,
      g0, g0, G1, G1] =
      ⟨⟨-3, 0, 3, 0⟩, ⟨0, -1, 0, -1⟩, ⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩ := by
    change m159Mul (m159Lit g1) (m159Mul (m159Lit g0) (m159WordR0 _)) = _
    rw [h5]; decide
  have h7 : m159WordR0 [g0, g0, g1, g0, g0, g1, g0, g0, g0, g1,
      g0, g0, G1, G1] =
      ⟨⟨2, 0, -1, 0⟩, ⟨0, -1, 0, 2⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩ := by
    change m159Mul (m159Lit g0) (m159Mul (m159Lit g0) (m159WordR0 _)) = _
    rw [h6]; decide
  have h8 : m159WordR0 [g1, g0, g0, g0, g1, g0, g0, g1,
      g0, g0, g0, g1, g0, g0, G1, G1] =
      ⟨⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
    change m159Mul (m159Lit g1) (m159Mul (m159Lit g0) (m159WordR0 _)) = _
    rw [h7]; decide
  change m159Mul (m159Lit g0) (m159Mul (m159Lit g0) (m159WordR0 _)) = m159One
  rw [h8]; decide

/-- Exact arithmetic `SL(2, ℂ)` holonomy homomorphism of `m159(2, 3)` (census ID 275). -/
noncomputable def m159Hom : M159Pres →* SL2C :=
  PresentedGroup.toGroup (f := m159GenMap) (by
    intro r hr
    rcases hr with ⟨w, hw, rfl⟩
    simp only [relsM159, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · apply Subtype.ext
      rw [m159Lift_word, m159WordR0_rel1, m159ToMat_one]; rfl
    · apply Subtype.ext
      rw [m159Lift_word, m159WordR0_rel2, m159ToMat_one]; rfl)

/-- Arithmetic `SL(2, ℂ)` holonomy image `M159MatGroup ≤ SL(2, ℂ)` of `m159(2, 3)`. -/
noncomputable def M159MatGroup : Subgroup SL2C :=
  m159Hom.range


end IUPLaw

namespace IUPLaw.ShadowPeak

open Finset IUPLaw


/-! ### Theorem 1: Extension shadow obstruction and Cauchy–Davenport support floor -/

/-- Projection of a non-UP pair along a homomorphism with `UniqueProds` kernel remains a non-UP
pair in the quotient. -/
lemma shadow_isNonUPPair {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (π : G →* Q) (hker : UniqueProds π.ker) {A B : Finset G} (hAB : IsNonUPPair A B) :
    IsNonUPPair (A.image π) (B.image π) := by
  classical
  rcases hAB with ⟨hA, hB, hcol⟩
  refine ⟨hA.image π, hB.image π, fun x hx y hy ↦ ?_⟩
  obtain ⟨a₀, ha₀A, ha₀_eq⟩ := mem_image.mp hx
  obtain ⟨b₀, hb₀B, hb₀_eq⟩ := mem_image.mp hy
  let Ax : Finset G := A.filter fun a ↦ π a = x
  let By : Finset G := B.filter fun b ↦ π b = y
  let U : Finset π.ker := Ax.attach.image fun ⟨a, ha⟩ ↦
    ⟨a₀⁻¹ * a, by
      change π (a₀⁻¹ * a) = 1
      rw [map_mul, map_inv, ha₀_eq, (mem_filter.mp ha).2, inv_mul_cancel]⟩
  let V : Finset π.ker := By.attach.image fun ⟨b, hb⟩ ↦
    ⟨b * b₀⁻¹, by
      change π (b * b₀⁻¹) = 1
      rw [map_mul, map_inv, hb₀_eq, (mem_filter.mp hb).2, mul_inv_cancel]⟩
  have hU_ne : U.Nonempty := by
    have ha₀_Ax : a₀ ∈ Ax := mem_filter.mpr ⟨ha₀A, ha₀_eq⟩
    exact ⟨⟨a₀⁻¹ * a₀, by simp⟩, mem_image.mpr ⟨⟨a₀, ha₀_Ax⟩, mem_attach _ _, rfl⟩⟩
  have hV_ne : V.Nonempty := by
    have hb₀_By : b₀ ∈ By := mem_filter.mpr ⟨hb₀B, hb₀_eq⟩
    exact ⟨⟨b₀ * b₀⁻¹, by simp⟩, mem_image.mpr ⟨⟨b₀, hb₀_By⟩, mem_attach _ _, rfl⟩⟩
  obtain ⟨u, huU, v, hvV, huniq⟩ := hker.uniqueMul_of_nonempty hU_ne hV_ne
  obtain ⟨⟨a, haAx⟩, _, hu_eq⟩ := mem_image.mp huU
  obtain ⟨⟨b, hbBy⟩, _, hv_eq⟩ := mem_image.mp hvV
  have haA : a ∈ A := (mem_filter.mp haAx).1
  have hπa : π a = x := (mem_filter.mp haAx).2
  have hbB : b ∈ B := (mem_filter.mp hbBy).1
  have hπb : π b = y := (mem_filter.mp hbBy).2
  have ha_rep : a = a₀ * u.1 := by
    have hval : u.1 = a₀⁻¹ * a := congrArg Subtype.val hu_eq.symm
    rw [hval, mul_inv_cancel_left]
  have hb_rep : b = v.1 * b₀ := by
    have hval : v.1 = b * b₀⁻¹ := congrArg Subtype.val hv_eq.symm
    rw [hval, inv_mul_cancel_right]
  obtain ⟨a', ha'A, b', hb'B, hne, hmul⟩ := hcol a haA b hbB
  refine ⟨π a', mem_image_of_mem π ha'A, π b', mem_image_of_mem π hb'B, ?_, ?_⟩
  · intro heq
    have hπa' : π a' = x := congrArg Prod.fst heq
    have hπb' : π b' = y := congrArg Prod.snd heq
    have ha'Ax : a' ∈ Ax := mem_filter.mpr ⟨ha'A, hπa'⟩
    have hb'By : b' ∈ By := mem_filter.mpr ⟨hb'B, hπb'⟩
    let u' : π.ker := ⟨a₀⁻¹ * a', by
      change π (a₀⁻¹ * a') = 1
      rw [map_mul, map_inv, ha₀_eq, hπa', inv_mul_cancel]⟩
    let v' : π.ker := ⟨b' * b₀⁻¹, by
      change π (b' * b₀⁻¹) = 1
      rw [map_mul, map_inv, hb₀_eq, hπb', mul_inv_cancel]⟩
    have hu'U : u' ∈ U := mem_image.mpr ⟨⟨a', ha'Ax⟩, mem_attach _ _, rfl⟩
    have hv'V : v' ∈ V := mem_image.mpr ⟨⟨b', hb'By⟩, mem_attach _ _, rfl⟩
    have huv_eq : u' * v' = u * v := by
      apply Subtype.ext
      change (a₀⁻¹ * a') * (b' * b₀⁻¹) = u.1 * v.1
      have hprod : a₀ * (u.1 * v.1) * b₀ = a' * b' := by
        calc a₀ * (u.1 * v.1) * b₀ = (a₀ * u.1) * (v.1 * b₀) := by group
          _ = a * b := by rw [← ha_rep, ← hb_rep]
          _ = a' * b' := hmul.symm
      calc (a₀⁻¹ * a') * (b' * b₀⁻¹) = a₀⁻¹ * (a' * b') * b₀⁻¹ := by group
        _ = a₀⁻¹ * (a₀ * (u.1 * v.1) * b₀) * b₀⁻¹ := by rw [← hprod]
        _ = u.1 * v.1 := by group
    obtain ⟨hu'_eq, hv'_eq⟩ := huniq hu'U hv'V huv_eq
    have ha'_eq : a' = a := by
      have hval : a₀⁻¹ * a' = a₀⁻¹ * a := by
        have h1 : u'.1 = u.1 := congrArg Subtype.val hu'_eq
        have h2 : u.1 = a₀⁻¹ * a := congrArg Subtype.val hu_eq.symm
        exact h1.trans h2
      exact mul_left_cancel hval
    have hb'_eq : b' = b := by
      have hval : b' * b₀⁻¹ = b * b₀⁻¹ := by
        have h1 : v'.1 = v.1 := congrArg Subtype.val hv'_eq
        have h2 : v.1 = b * b₀⁻¹ := congrArg Subtype.val hv_eq.symm
        exact h1.trans h2
      exact mul_right_cancel hval
    exact hne (Prod.ext ha'_eq hb'_eq)
  · rw [← map_mul, hmul, map_mul, hπa, hπb]

end IUPLaw.ShadowPeak

namespace IUPLaw.M159

open Complex Matrix UPMech IUPLaw


private lemma nat_sq_eq_three_mul_sq {x y : ℕ} (h : x ^ 2 = 3 * y ^ 2) : x = 0 ∧ y = 0 := by
  suffices hall : ∀ n x y : ℕ, x + y = n → x ^ 2 = 3 * y ^ 2 → x = 0 ∧ y = 0 from
    hall (x + y) x y rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxy h
    by_cases h0 : x + y = 0
    · omega
    · have h3x : 3 ∣ x :=
        Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨y ^ 2, h⟩
      obtain ⟨x', rfl⟩ := h3x
      have hy2 : y ^ 2 = 3 * x' ^ 2 := by linarith
      have h3y : 3 ∣ y :=
        Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨x' ^ 2, hy2⟩
      obtain ⟨y', rfl⟩ := h3y
      have hx'y' : x' ^ 2 = 3 * y' ^ 2 := by linarith
      have hlt : x' + y' < n := by omega
      obtain ⟨rfl, rfl⟩ := ih (x' + y') hlt x' y' rfl hx'y'
      exact ⟨rfl, rfl⟩

private lemma int_add_sqrt3_eq_zero {a b : ℤ} (h : (a : ℝ) + (b : ℝ) * Real.sqrt 3 = 0) :
    a = 0 ∧ b = 0 := by
  have hsq : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by
    have ha : (a : ℝ) = -(b : ℝ) * Real.sqrt 3 := by linarith
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (a : ℝ) ^ 2 = (-(b : ℝ) * Real.sqrt 3) ^ 2 := by rw [ha]
      _ = (b : ℝ) ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 3 * (b : ℝ) ^ 2 := by rw [h3]; ring
  have hint : a ^ 2 = 3 * b ^ 2 := by exact_mod_cast hsq
  have hnat : a.natAbs ^ 2 = 3 * b.natAbs ^ 2 := by
    have hZ : ((a.natAbs ^ 2 : ℕ) : ℤ) = ((3 * b.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact hint
    exact Int.ofNat.inj hZ
  obtain ⟨ha0, hb0⟩ := nat_sq_eq_three_mul_sq hnat
  exact ⟨Int.natAbs_eq_zero.mp ha0, Int.natAbs_eq_zero.mp hb0⟩

private lemma zeta12C_sq : zeta12C ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, zeta12C, Complex.mul_re]; nlinarith
  · simp only [sq, zeta12C, Complex.mul_im]; nlinarith

private lemma zeta12C_cube : zeta12C ^ 3 = ⟨0, 1⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [pow_succ, zeta12C_sq]
  apply Complex.ext
  · simp only [zeta12C, Complex.mul_re]; nlinarith
  · simp only [zeta12C, Complex.mul_im]; nlinarith

/-- `zz12ToC : ZZ12 →+* ℂ` is injective. -/
lemma zz12ToC_injective : Function.Injective zz12ToC := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hre := congrArg Complex.re hx
  have him := congrArg Complex.im hx
  simp only [zz12ToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    zeta12C_sq, zeta12C_cube] at hre him
  simp only [zeta12C, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at hre him
  have hre2 : ((2 * x.c0 + x.c2 : ℤ) : ℝ) + (x.c1 : ℝ) * Real.sqrt 3 = 0 := by
    push_cast; linarith
  have him2 : ((x.c1 + 2 * x.c3 : ℤ) : ℝ) + (x.c2 : ℝ) * Real.sqrt 3 = 0 := by
    push_cast; linarith
  obtain ⟨h02, hc1⟩ := int_add_sqrt3_eq_zero hre2
  obtain ⟨h13, hc2⟩ := int_add_sqrt3_eq_zero him2
  have hc0 : x.c0 = 0 := by omega
  have hc3 : x.c3 = 0 := by omega
  ext <;> assumption

private def m159AB : M159R0 := ⟨0, 0, 0, 1⟩

private lemma m159Gram_c0 (x : M159R0) :
    (⟨-16, 0, -14, 0⟩ : ZZ12) * x.c0 =
      ⟨-10, 0, -12, 0⟩ * m159Tr x +
      ⟨0, -3, 0, -1⟩ * m159Tr (m159Mul x m159A) +
      ⟨0, -3, 0, -1⟩ * m159Tr (m159Mul x m159B) +
      ⟨-9, 0, 10, 0⟩ * m159Tr (m159Mul x m159AB) := by
  ext <;> simp [m159Tr, m159Mul, m159A, m159B, m159AB, ZZ12.trA, ZZ12.trB, ZZ12.trAB, ZZ12.cBA] <;>
    ring

private lemma m159Gram_c1 (x : M159R0) :
    (⟨-16, 0, -14, 0⟩ : ZZ12) * x.c1 =
      ⟨0, -3, 0, -1⟩ * m159Tr x +
      ⟨6, 0, 2, 0⟩ * m159Tr (m159Mul x m159A) +
      ⟨8, 0, -6, 0⟩ * m159Tr (m159Mul x m159B) +
      ⟨0, -3, 0, -1⟩ * m159Tr (m159Mul x m159AB) := by
  ext <;> simp [m159Tr, m159Mul, m159A, m159B, m159AB, ZZ12.trA, ZZ12.trB, ZZ12.trAB, ZZ12.cBA] <;>
    ring

private lemma m159Gram_c2 (x : M159R0) :
    (⟨-16, 0, -14, 0⟩ : ZZ12) * x.c2 =
      ⟨0, -3, 0, -1⟩ * m159Tr x +
      ⟨8, 0, -6, 0⟩ * m159Tr (m159Mul x m159A) +
      ⟨6, 0, 2, 0⟩ * m159Tr (m159Mul x m159B) +
      ⟨0, -3, 0, -1⟩ * m159Tr (m159Mul x m159AB) := by
  ext <;> simp [m159Tr, m159Mul, m159A, m159B, m159AB, ZZ12.trA, ZZ12.trB, ZZ12.trAB, ZZ12.cBA] <;>
    ring

private lemma m159Gram_c3 (x : M159R0) :
    (⟨-16, 0, -14, 0⟩ : ZZ12) * x.c3 =
      ⟨-9, 0, 10, 0⟩ * m159Tr x +
      ⟨0, -3, 0, -1⟩ * m159Tr (m159Mul x m159A) +
      ⟨0, -3, 0, -1⟩ * m159Tr (m159Mul x m159B) +
      ⟨6, 0, 2, 0⟩ * m159Tr (m159Mul x m159AB) := by
  ext <;> simp [m159Tr, m159Mul, m159A, m159B, m159AB, ZZ12.trA, ZZ12.trB, ZZ12.trAB, ZZ12.cBA] <;>
    ring

private lemma zz12_mul_left_cancel {d u v : ZZ12} (hd : d ≠ 0) (h : d * u = d * v) : u = v := by
  apply zz12ToC_injective
  have hc : zz12ToC d * zz12ToC u = zz12ToC d * zz12ToC v := by
    rw [← map_mul, ← map_mul, h]
  have hdC : zz12ToC d ≠ 0 := fun h0 ↦ hd (zz12ToC_injective (h0.trans (map_zero zz12ToC).symm))
  exact mul_left_cancel₀ hdC hc

/-- The quaternion-order embedding `m159ToMat : M159R0 → M₂(ℂ)` is injective. -/
lemma m159ToMat_injective : Function.Injective m159ToMat := by
  intro x y hxy
  have ht0 : m159Tr x = m159Tr y :=
    zz12ToC_injective (by rw [← m159ToMat_trace, ← m159ToMat_trace, hxy])
  have htu : ∀ u : M159R0, m159Tr (m159Mul x u) = m159Tr (m159Mul y u) := fun u ↦
    zz12ToC_injective (by
      rw [← m159ToMat_trace, ← m159ToMat_trace, m159ToMat_mul, m159ToMat_mul, hxy])
  have hd : (⟨-16, 0, -14, 0⟩ : ZZ12) ≠ 0 := by decide
  ext : 1
  · exact zz12_mul_left_cancel hd (by
      rw [m159Gram_c0, m159Gram_c0, ht0, htu m159A, htu m159B, htu m159AB])
  · exact zz12_mul_left_cancel hd (by
      rw [m159Gram_c1, m159Gram_c1, ht0, htu m159A, htu m159B, htu m159AB])
  · exact zz12_mul_left_cancel hd (by
      rw [m159Gram_c2, m159Gram_c2, ht0, htu m159A, htu m159B, htu m159AB])
  · exact zz12_mul_left_cancel hd (by
      rw [m159Gram_c3, m159Gram_c3, ht0, htu m159A, htu m159B, htu m159AB])

end IUPLaw.M159
