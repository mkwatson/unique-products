/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Definitions: Non-archimedean extremal ratios and Bruhat–Tits building metrics

Defines the core objects for the non-archimedean minimal-polynomial dichotomy over a nontrivially
valued non-archimedean field `K`, its specialization to `SL₂(K)`, integral groups, and
prime-degree division algebras, and the Cartan projection and metrics on the Bruhat–Tits building
`ℬ(SL_n(K))`:

* `PadicMu.maxNorm`: the entrywise ultrametric max norm `‖M‖_∞ = max_{i, j} ‖M i j‖`.
* `PadicMu.maxExtremalRatio`: the ratio `max(‖a h b‖_∞, ‖a h⁻¹ b‖_∞) / ‖a b‖_∞`.
* `PadicMu.muUltra`: the universal non-archimedean extremal ratio
  `μ_∞(h) = ⨅ (a, b), maxExtremalRatio h a b`.
* `PadicMu.toPadicGL`, `PadicMu.splitEmbed`, `PadicMu.splitEmbedGL`: embeddings of `SL_n(ℤ)` into
  `GL_n(ℚ_[p])` and of a split division algebra `D` into `M_d(K)` and `GL_d(K)`.
* `PadicMu.exteriorMaxNorm`, `PadicMu.cartanProj`, `PadicMu.btEuclideanDist`,
  `PadicMu.btCombDist`, `PadicMu.omega1`: exterior max norms, the logarithmic Cartan projection,
  the `CAT(0)` Euclidean and combinatorial building distances, and the first fundamental coweight.

All 31 headline theorems on these definitions are proved in the sibling modules under
`Order.Hyperbolic3.Extremal.Padic.*` and re-exported in `Order.Hyperbolic3.Extremal.Padic.Proved`
(`namespace PadicMu.Proved`).
-/

@[expose] public section

namespace PadicMu

open Matrix
open scoped TensorProduct

/-! ### Core definitions -/

/-- The entrywise ultrametric max norm `‖M‖_∞ = max_{i, j} ‖M i j‖` of an `n × n` matrix over a
normed field `K`. Over a non-archimedean field, `‖a M b‖_∞` equals the exact operator norm of `M`
between the `𝒪_K`-lattices `b 𝒪_K^n` and `a⁻¹ 𝒪_K^n`. -/
noncomputable def maxNorm {n : ℕ} {K : Type*} [NormedField K]
    (M : Matrix (Fin n) (Fin n) K) : ℝ :=
  ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖M p.1 p.2‖₊ : NNReal) : ℝ)

/-- The ultrametric max-norm extremal ratio `max(‖a h b‖_∞, ‖a h⁻¹ b‖_∞) / ‖a b‖_∞` of
`h ∈ GL_n(K)` at a pair `(a, b) ∈ GL_n(K) × GL_n(K)`. -/
noncomputable def maxExtremalRatio {n : ℕ} {K : Type*} [NormedField K]
    (h a b : Matrix.GeneralLinearGroup (Fin n) K) : ℝ :=
  max (maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
      (maxNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) /
    maxNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)

/-- The universal non-archimedean extremal ratio `μ_∞(h)` of `h ∈ GL_n(K)`, defined as the infimum
of `max(‖a h b‖_∞, ‖a h⁻¹ b‖_∞) / ‖a b‖_∞` over all pairs `(a, b) ∈ GL_n(K) × GL_n(K)`. -/
noncomputable def muUltra {n : ℕ} {K : Type*} [NormedField K]
    (h : Matrix.GeneralLinearGroup (Fin n) K) : ℝ :=
  ⨅ p : Matrix.GeneralLinearGroup (Fin n) K × Matrix.GeneralLinearGroup (Fin n) K,
    maxExtremalRatio h p.1 p.2

/-- The natural group homomorphism `SL_n(ℤ) →* GL_n(ℚ_[p])` induced by `ℤ → ℚ_[p]`. -/
noncomputable def toPadicGL {n : ℕ} (p : ℕ) [Fact p.Prime] :
    Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.GeneralLinearGroup (Fin n) ℚ_[p] :=
  (Matrix.SpecialLinearGroup.toGL (n := Fin n) (R := ℚ_[p])).comp
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ_[p]))

/-- The `F`-algebra embedding `D →ₐ[F] M_d(K)` associated with a splitting isomorphism
`e : K ⊗[F] D ≃ₐ[K] M_d(K)`. -/
noncomputable def splitEmbed {d : ℕ} {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [Field K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K) :
    D →ₐ[F] Matrix (Fin d) (Fin d) K :=
  (e.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight

/-- The group homomorphism `Dˣ →* GL_d(K)` induced by a splitting `e : K ⊗[F] D ≃ₐ[K] M_d(K)`. -/
noncomputable def splitEmbedGL {d : ℕ} {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [Field K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K) :
    Dˣ →* Matrix.GeneralLinearGroup (Fin d) K :=
  Units.map (splitEmbed e).toMonoidHom

/-! ### Bruhat–Tits building definitions -/

/-- The `r`-th exterior max norm `Λ_r(M) = max_{I, J : Fin r → Fin n} ‖det (M.submatrix I J)‖`
of an `n × n` matrix over a normed field `K`. Over a discrete valuation field,
`Λ_r(g) = q^{-(k₁ + … + k_r)}` is the product of the `r` largest elementary-divisor norms of
`g`. -/
noncomputable def exteriorMaxNorm {n : ℕ} {K : Type*} [NormedField K] (r : ℕ)
    (M : Matrix (Fin n) (Fin n) K) : ℝ :=
  ((Finset.univ.sup fun p : (Fin r → Fin n) × (Fin r → Fin n) ↦
    ‖(M.submatrix p.1 p.2).det‖₊ : NNReal) : ℝ)

/-- The non-archimedean logarithmic Cartan projection `κ(g) ∈ ℝⁿ` of `g ∈ SL_n(K)`, defined by
`κ(g)_i = log Λ_{i+1}(g) - log Λ_i(g)`. Over a discrete valuation field with Smith normal form
exponents `k₁ ≤ … ≤ k_n`, `κ(g)_i = -k_{i+1} log q`. -/
noncomputable def cartanProj {n : ℕ} {K : Type*} [NormedField K]
    (g : Matrix.SpecialLinearGroup (Fin n) K) : Fin n → ℝ :=
  fun i ↦ Real.log (exteriorMaxNorm (i.val + 1) (g : Matrix (Fin n) (Fin n) K)) -
    Real.log (exteriorMaxNorm i.val (g : Matrix (Fin n) (Fin n) K))

/-- The `SL_n(K)`-invariant `CAT(0)` Euclidean distance between vertices `p SL_n(𝒪_K)` and
`q SL_n(𝒪_K)` in the Bruhat–Tits building `ℬ(SL_n(K))`, given by the `ℓ₂` norm of
`cartanProj (p⁻¹ * q)`. -/
noncomputable def btEuclideanDist {n : ℕ} {K : Type*} [NormedField K]
    (p q : Matrix.SpecialLinearGroup (Fin n) K) : ℝ :=
  Real.sqrt (∑ i : Fin n, (cartanProj (p⁻¹ * q) i) ^ 2)

/-- The `SL_n(K)`-invariant combinatorial / simplicial (Goldman–Iwahori) distance between vertices
`p SL_n(𝒪_K)` and `q SL_n(𝒪_K)` in the Bruhat–Tits building `ℬ(SL_n(K))`, given by
`log ‖p⁻¹ q‖_∞ + log ‖q⁻¹ p‖_∞`. -/
noncomputable def btCombDist {n : ℕ} {K : Type*} [NormedField K]
    (p q : Matrix.SpecialLinearGroup (Fin n) K) : ℝ :=
  Real.log (maxNorm ((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) +
    Real.log (maxNorm ((q⁻¹ * p : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))

/-- The first fundamental coweight `ω₁^∨ = (1, -1/(n-1), …, -1/(n-1)) ∈ ℝⁿ`. -/
noncomputable def omega1 (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then (1 : ℝ) else -(1 / ((n : ℝ) - 1))

end PadicMu
end
