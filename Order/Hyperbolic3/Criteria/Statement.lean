module

public import Collision
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Definitions: Structural criteria for unique products and diffuseness in hyperbolic 3-manifold groups

Defines the geometric predicates and explicit matrix groups used by the 20 headline theorems
exported in `Order.Hyperbolic3.Criteria.Census3M` (`namespace HyperbolicUP.Proved`):

1. **Real hyperbolic bisector separation (`HypBisectorSep`, `absRotation`, `rot90`)**: the upper
   half-space distance cosine `hypCosh`, Bowditch's bisector separation predicate `HypBisectorSep`
   for axial isometries `γ(y, y₀) = (e^ℓ A y, e^ℓ y₀)` of `ℍ^{n+1}`, the absolute rotation
   `absRotation A = ‖A - I‖_op`, and the `90°` rotation `rot90 ∈ O(2)`.

2. **Closed arithmetic hyperbolic 3-manifold `m016(-2, 3)` (`M016MatGroup ≤ SL₂(ℂ)`)**: explicit
   generators `m016GenA`, `m016GenB` over `ℚ(ζ₁₂, u₀)` realizing the geometric holonomy of
   `m016(-2, 3)`.

3. **Closed arithmetic hyperbolic 3-manifold `m036(-3, 2)` and its index-5 cyclic cover `N₅`
   (`M036MatGroup`, `M036MatCover5 ≤ SL₂(ℂ)`)**: explicit generators `m036GenA`, `m036GenB` over
   `ℚ(ζ₆, u₁)` and the six Schreier generators of `M036MatCover5`.
-/

@[expose] public section

namespace HyperbolicUP

open Matrix

/-! ### Section 1: Real Hyperbolic Bisector Separation -/

/-- Hyperbolic cosine of the distance between two points `(x, x₀)` and `(y, y₀)` (`x₀, y₀ > 0`) in
the upper half-space model `ℍ^{n+1} = ℝⁿ × ℝ_{>0}` of real hyperbolic `(n+1)`-space. -/
noncomputable def hypCosh {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (x₀ y₀ : ℝ) : ℝ :=
  (‖x - y‖ ^ 2 + x₀ ^ 2 + y₀ ^ 2) / (2 * x₀ * y₀)

/-- Action of the axial isometry `γ(y, y₀) = (e^ℓ A y, e^ℓ y₀)` on `ℍ^{n+1}` obeys Bowditch's
bisector separation property `max(d(x, γ y), d(x, γ⁻¹ y)) > d(x, y)` for all `x, y ∈ ℍ^{n+1}`. -/
def HypBisectorSep (n : ℕ) (ℓ : ℝ) (A : Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  ∀ (x y : EuclideanSpace ℝ (Fin n)) (x₀ y₀ : ℝ), 0 < x₀ → 0 < y₀ →
    hypCosh x y x₀ y₀ <
      max (hypCosh x (Real.exp ℓ • (Matrix.toEuclideanLin A.1 y)) x₀ (Real.exp ℓ * y₀))
          (hypCosh x (Real.exp (-ℓ) • (Matrix.toEuclideanLin (A⁻¹).1 y)) x₀ (Real.exp (-ℓ) * y₀))

/-- Absolute rotation `r_A = ‖A - I‖_op` of an orthogonal matrix `A ∈ O(n)` acting on Euclidean
`ℝⁿ`. -/
noncomputable def absRotation {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (A.1 - (1 : Matrix (Fin n) (Fin n) ℝ))).toContinuousLinearMap‖

/-- The `90°` rotation matrix in `O(2)`. -/
def rot90 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-! ### Section 2: Closed Hyperbolic 3-Manifold `m016(-2, 3)` -/

/-- Primitive 12th root of unity `ζ₁₂ = (√3 + i) / 2 ∈ ℂ`. -/
noncomputable def zeta12 : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩

/-- Primitive 6th root of unity `ζ₆ = (1 + i √3) / 2 = ζ₁₂² ∈ ℂ`. -/
noncomputable def zeta6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- Explicit square root of a complex number via real square roots. -/
noncomputable def complexSqrt (w : ℂ) : ℂ :=
  let m : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  let x : ℝ := Real.sqrt ((m + w.re) / 2)
  let y : ℝ := Real.sqrt ((m - w.re) / 2)
  if 0 ≤ w.im then ⟨x, y⟩ else ⟨x, -y⟩

lemma complexSqrt_mul_self (w : ℂ) : complexSqrt w * complexSqrt w = w := by
  have hsq : w.re ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := le_add_of_nonneg_right (sq_nonneg w.im)
  have hm_ge : |w.re| ≤ Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have h1 : 0 ≤ (Real.sqrt (w.re ^ 2 + w.im ^ 2) + w.re) / 2 := by
    linarith [neg_abs_le w.re]
  have h2 : 0 ≤ (Real.sqrt (w.re ^ 2 + w.im ^ 2) - w.re) / 2 := by
    linarith [le_abs_self w.re]
  have hprod :
      Real.sqrt ((Real.sqrt (w.re ^ 2 + w.im ^ 2) + w.re) / 2) *
      Real.sqrt ((Real.sqrt (w.re ^ 2 + w.im ^ 2) - w.re) / 2) = |w.im| / 2 := by
    rw [← Real.sqrt_mul h1]
    have hdiff :
        (Real.sqrt (w.re ^ 2 + w.im ^ 2) + w.re) / 2 *
        ((Real.sqrt (w.re ^ 2 + w.im ^ 2) - w.re) / 2) = (w.im / 2) ^ 2 := by
      have hm2 : Real.sqrt (w.re ^ 2 + w.im ^ 2) ^ 2 = w.re ^ 2 + w.im ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith
    rw [hdiff, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold complexSqrt
  split_ifs with him
  · apply Complex.ext
    · simp only [Complex.mul_re]
      rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
      ring
    · simp only [Complex.mul_im]
      rw [mul_comm (Real.sqrt ((Real.sqrt (w.re ^ 2 + w.im ^ 2) - w.re) / 2)), hprod,
        abs_of_nonneg him]
      ring
  · push Not at him
    apply Complex.ext
    · simp only [Complex.mul_re, mul_neg, neg_mul, neg_neg]
      rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
      ring
    · simp only [Complex.mul_im, mul_neg, neg_mul]
      rw [mul_comm (Real.sqrt ((Real.sqrt (w.re ^ 2 + w.im ^ 2) - w.re) / 2)), hprod,
        abs_of_neg him]
      ring

/-- Chosen square root `r₀ ∈ ℂ` satisfying `r₀ ^ 2 = ζ₆ ^ 2 - 4`. -/
noncomputable def m016Root : ℂ := complexSqrt (zeta6 ^ 2 - 4)

/-- Scalar `u₀ = (ζ₆ + r₀) / 2 ∈ ℂ` satisfying `u₀ ^ 2 - ζ₆ * u₀ + 1 = 0`. -/
noncomputable def m016U0 : ℂ := (zeta6 + m016Root) / 2

lemma m016U0_quad : m016U0 ^ 2 - zeta6 * m016U0 + 1 = 0 := by
  have hr : m016Root * m016Root = zeta6 ^ 2 - 4 := complexSqrt_mul_self _
  unfold m016U0
  ring_nf
  rw [show m016Root ^ 2 = m016Root * m016Root from sq m016Root, hr]
  ring

lemma m016U0_ne_zero : m016U0 ≠ 0 := by
  intro h
  have hq := m016U0_quad
  rw [h] at hq
  norm_num at hq

/-- Explicit `SL₂(ℂ)` generator `a` for the holonomy of `m016(-2, 3)`. -/
noncomputable def m016GenA : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![zeta12, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- Explicit `SL₂(ℂ)` generator `b` for the holonomy of `m016(-2, 3)`. -/
noncomputable def m016GenB : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, m016U0; -m016U0⁻¹, -Complex.I], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ m016U0_ne_zero]⟩

/-- The subgroup `M016MatGroup = ⟨m016GenA, m016GenB⟩ ≤ SL₂(ℂ)` realizing the geometric holonomy of
the closed orientable arithmetic hyperbolic 3-manifold `m016(-2, 3)` (volume `2.029883`). -/
noncomputable def M016MatGroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  Subgroup.closure {m016GenA, m016GenB}

/-! ### Section 3: Index-5 Cyclic Cover `N₅` of `m036(-3, 2)` -/

/-- Conjugate Eisenstein unit `Z = 1 - ζ₆ = (1 - i √3) / 2 ∈ ℂ`. -/
noncomputable def m036Z : ℂ := 1 - zeta6

/-- Chosen square root `r₁ ∈ ℂ` satisfying `r₁ ^ 2 = m036Z ^ 2 - 4`. -/
noncomputable def m036Root : ℂ := complexSqrt (m036Z ^ 2 - 4)

/-- Scalar `u₁ = (m036Z + r₁) / 2 ∈ ℂ` satisfying `u₁ ^ 2 - m036Z * u₁ + 1 = 0`. -/
noncomputable def m036U1 : ℂ := (m036Z + m036Root) / 2

lemma m036U1_quad : m036U1 ^ 2 - m036Z * m036U1 + 1 = 0 := by
  have hr : m036Root * m036Root = m036Z ^ 2 - 4 := complexSqrt_mul_self _
  unfold m036U1
  ring_nf
  rw [show m036Root ^ 2 = m036Root * m036Root from sq m036Root, hr]
  ring

lemma m036U1_ne_zero : m036U1 ≠ 0 := by
  intro h
  have hq := m036U1_quad
  rw [h] at hq
  norm_num at hq

/-- Explicit `SL₂(ℂ)` generator `a` for the holonomy of `m036(-3, 2)`. -/
noncomputable def m036GenA : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![zeta6, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- Explicit `SL₂(ℂ)` generator `b` for the holonomy of `m036(-3, 2)`. -/
noncomputable def m036GenB : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, m036U1; -m036U1⁻¹, zeta6], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ m036U1_ne_zero]⟩

/-- The subgroup `M036MatGroup = ⟨m036GenA, m036GenB⟩ ≤ SL₂(ℂ)` realizing the geometric holonomy of
the closed orientable arithmetic hyperbolic 3-manifold `m036(-3, 2)` (volume `2.029883`). -/
noncomputable def M036MatGroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  Subgroup.closure {m036GenA, m036GenB}

/-- The index-5 subgroup `M036MatCover5 ≤ M036MatGroup ≤ SL₂(ℂ)` generated by the six Schreier
generators of `ker(χ : π₁(m036(-3, 2)) → ℤ/5ℤ)` (`χ(a) = χ(b) = 1`), realizing the fundamental
group of the closed orientable arithmetic hyperbolic 3-manifold `N₅` (volume `10.149416`, systole
`1.662886`). -/
noncomputable def M036MatCover5 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  let a := m036GenA
  let b := m036GenB
  Subgroup.closure {a ^ 5, a⁻¹ * b, a * b * a⁻¹ ^ 2, a ^ 2 * b * a⁻¹ ^ 3,
    a ^ 3 * b * a⁻¹ ^ 4, a ^ 4 * b}

end HyperbolicUP
end
