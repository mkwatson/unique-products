/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Definitions: Universal Frobenius extremal ratios and symmetric-space distance

Defines the core objects for the minimal-polynomial dichotomy of universal Frobenius extremal
ratios on `GL_n(ℂ)` and `GL_n(ℝ)` and the higher-rank symmetric-space Bowditch bisector failure
on `SL_n(ℝ)/SO(n)` (`n ≥ 3`):

* `MuPoly.frobNorm`: the Frobenius norm `‖M‖_F = √(∑ i, ∑ j, ‖M i j‖²)` of an `n × n` matrix.
* `MuPoly.frobExtremalRatio`: the ratio `max(‖a h b‖_F, ‖a h⁻¹ b‖_F) / ‖a b‖_F` at `a, b ∈ GL_n`.
* `MuPoly.muF`: the universal Frobenius extremal ratio `μ_F(h) = ⨅ (a, b), frobExtremalRatio h a b`.
* `MuPoly.toComplexGL`: the natural embedding `GL_n(ℝ) →* GL_n(ℂ)`.
* `MuPoly.logSingularValues`, `MuPoly.symSpaceRiemannianDist`, `MuPoly.omega1`: the Cartan
  projection, `SL_n(ℝ)`-invariant `CAT(0)` Riemannian distance on `SL_n(ℝ)/SO(n)`, and first
  fundamental coweight `ω₁^∨ = (1, -1/(n-1), …, -1/(n-1))`.

All 22 headline theorems on these definitions are proved in the sibling modules under
`Order.Hyperbolic3.Extremal.*` and re-exported in `Order.Hyperbolic3.Extremal.Proved`
(`namespace MuPoly.Proved`).
-/

@[expose] public section

namespace MuPoly

open Matrix

/-! ### Core definitions -/

/-- The Frobenius (Hilbert–Schmidt) norm `‖M‖_F = √(∑ i, ∑ j, ‖M i j‖²)` of an `n × n` matrix. -/
noncomputable def frobNorm {n : ℕ} {K : Type*} [NormedField K]
    (M : Matrix (Fin n) (Fin n) K) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2)

/-- The Frobenius extremal ratio `max(‖a h b‖_F, ‖a h⁻¹ b‖_F) / ‖a b‖_F` of `h ∈ GL_n(K)` at a
pair `(a, b) ∈ GL_n(K) × GL_n(K)`. -/
noncomputable def frobExtremalRatio {n : ℕ} {K : Type*} [NormedField K]
    (h a b : Matrix.GeneralLinearGroup (Fin n) K) : ℝ :=
  max (frobNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
      (frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) /
    frobNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)

/-- The universal Frobenius extremal ratio `μ_F(h)` of `h ∈ GL_n(K)`, defined as the infimum of
`max(‖a h b‖_F, ‖a h⁻¹ b‖_F) / ‖a b‖_F` over all pairs `(a, b) ∈ GL_n(K) × GL_n(K)`. -/
noncomputable def muF {n : ℕ} {K : Type*} [NormedField K]
    (h : Matrix.GeneralLinearGroup (Fin n) K) : ℝ :=
  ⨅ p : Matrix.GeneralLinearGroup (Fin n) K × Matrix.GeneralLinearGroup (Fin n) K,
    frobExtremalRatio h p.1 p.2

/-- The natural inclusion `GL_n(ℝ) →* GL_n(ℂ)` induced by `ℝ ↪ ℂ`. -/
noncomputable def toComplexGL {n : ℕ} :
    Matrix.GeneralLinearGroup (Fin n) ℝ →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Units.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom

/-! ### Symmetric-space definitions -/

/-- The Gram matrix `gᵀ g` of `g ∈ SL_n(ℝ)` is real symmetric (`IsHermitian`). -/
lemma isHermitian_symGram {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- The Cartan projection (unordered vector of log singular values `(½ log λᵢ(gᵀ g))_{i : Fin n}`)
of `g ∈ SL_n(ℝ)`. -/
noncomputable def logSingularValues {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Fin n → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * Real.log ((isHermitian_symGram g).eigenvalues i)

/-- The `SL_n(ℝ)`-invariant `CAT(0)` Riemannian distance between cosets `p SO(n)` and `q SO(n)` in
`SL_n(ℝ)/SO(n)`, given by the `ℓ₂` norm of the log singular values of `p⁻¹ q`. -/
noncomputable def symSpaceRiemannianDist {n : ℕ}
    (p q : Matrix.SpecialLinearGroup (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (logSingularValues (p⁻¹ * q) i) ^ 2)

/-- The first fundamental coweight `ω₁^∨ = (1, -1/(n-1), …, -1/(n-1)) ∈ ℝⁿ`. -/
noncomputable def omega1 (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then (1 : ℝ) else -(1 / ((n : ℝ) - 1))

end MuPoly
end
