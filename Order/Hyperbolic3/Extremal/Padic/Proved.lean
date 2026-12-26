/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Statement
public import Order.Hyperbolic3.Extremal.Padic.Basic
public import Order.Hyperbolic3.Extremal.Padic.Dichotomy
public import Order.Hyperbolic3.Extremal.Padic.Collision
public import Order.Hyperbolic3.Extremal.Padic.SL2
public import Order.Hyperbolic3.Extremal.Padic.Integral
public import Order.Hyperbolic3.Extremal.Padic.DivisionAlgebra
public import Order.Hyperbolic3.Extremal.Padic.Building

/-!
# Non-archimedean extremal ratios, ultrametric collision steps, and Bruhat–Tits buildings

Re-exports all 31 headline theorems in `namespace PadicMu.Proved` on the definitions of
`Order.Hyperbolic3.Extremal.Padic.Statement` and `Collision`.
-/

@[expose] public section

namespace PadicMu.Proved

open Matrix
open scoped TensorProduct

/-! ### Section 1: Non-archimedean minimal-polynomial dichotomy and attainment law -/

/-- **Degree-1 (scalar) case.** Over any nontrivially valued non-archimedean field `K`, if
`minpoly K h = X - C α`, then `μ_∞(h) = max ‖α‖ ‖α‖⁻¹`. -/
@[nolint unusedArguments]
theorem muUltra_eq_of_minpoly_deg_one {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α) :
    muUltra h = max ‖α‖ ‖α‖⁻¹ :=
  PadicMu.muUltra_eq_of_minpoly_deg_one_proved hn h hm

/-- For a scalar matrix (`minpoly K h = X - C α`), every pair `(a, b)` attains `μ_∞(h)`. -/
@[nolint unusedArguments]
theorem maxExtremalRatio_eq_muUltra_of_minpoly_deg_one {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α)
    (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    maxExtremalRatio h a b = muUltra h :=
  PadicMu.maxExtremalRatio_eq_muUltra_of_minpoly_deg_one_proved hn h hm a b

/-- **Degree-2 case (split, irreducible, `2`-Jordan, or trace-zero).** If
`minpoly K h = X² - C s * X + C p`, then `μ_∞(h) = ‖s‖ / max 1 ‖p‖`. -/
theorem muUltra_eq_of_minpoly_deg_two {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    muUltra h = ‖s‖ / max 1 ‖p‖ :=
  PadicMu.muUltra_eq_of_minpoly_deg_two_proved hn h hm

/-- **Newton-polygon valuation criterion for `1 < μ_∞(h)` in degree 2.** -/
theorem one_lt_muUltra_iff_straddling {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α β : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) :
    1 < muUltra h ↔ (‖β‖ < 1 ∧ 1 < ‖α‖) ∨ (‖α‖ < 1 ∧ 1 < ‖β‖) :=
  PadicMu.one_lt_muUltra_iff_straddling_proved hn h hm

/-- **Exact straddling-eigenvalue formula.** -/
theorem muUltra_eq_min_of_straddling {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α β : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β))
    (hβ : ‖β‖ < 1) (hα : 1 < ‖α‖) :
    muUltra h = min ‖α‖ ‖β‖⁻¹ :=
  PadicMu.muUltra_eq_min_of_straddling_proved hn h hm hβ hα

/-- **Exact attainment in degree 2 (`s ≠ 0`).** -/
theorem exists_attaining_pair_of_minpoly_deg_two {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p)
    (hs : s ≠ 0) :
    ∃ a b : Matrix.GeneralLinearGroup (Fin n) K, maxExtremalRatio h a b = muUltra h :=
  PadicMu.exists_attaining_pair_of_minpoly_deg_two_proved hn h hm hs

/-- **Degree-`≥ 3` vanishing.** If `3 ≤ (minpoly K h).natDegree`, then `μ_∞(h) = 0`. -/
@[nolint unusedArguments]
theorem muUltra_eq_zero_of_three_le_natDegree_minpoly {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (hm : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree) :
    muUltra h = 0 :=
  PadicMu.muUltra_eq_zero_of_three_le_natDegree_minpoly_proved hn h hm

/-- **Strict non-attainment when `μ_∞(h) = 0`.** -/
@[nolint unusedArguments]
theorem muUltra_lt_maxExtremalRatio_of_zero {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (h0 : muUltra h = 0) (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    muUltra h < maxExtremalRatio h a b :=
  PadicMu.muUltra_lt_maxExtremalRatio_of_zero_proved hn h h0 a b

/-! ### Section 2: Collision steps, ultrametric equality locus, diffuseness, and `SL₂(K)` -/

/-- **Collision-step bound at shifted max-norm maximizers.** -/
@[nolint unusedArguments]
theorem collision_step_muUltra_le_one {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (u v : Matrix.GeneralLinearGroup (Fin n) K)
    {A B : Finset Γ} {a₀ b₀ a₁ b₁ : Γ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      maxNorm ((u * (a * b : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((u * (a₀ * b₀ : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K))
    (hcoll : a₁ * b₁ = a₀ * b₀) :
    muUltra ((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) K) ≤ 1 :=
  PadicMu.collision_step_muUltra_le_one_proved hn Γ u v ha₀ hb₀ ha₁ hb₁ hmax hcoll

/-- **Midpoint-step bound at shifted max-norm maximizers of finite sets (and ravels).** -/
@[nolint unusedArguments]
theorem ravel_midpoint_muUltra_le_one {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (u v : Matrix.GeneralLinearGroup (Fin n) K)
    {A : Finset Γ} {a₀ g : Γ}
    (hmax : ∀ a ∈ A,
      maxNorm ((u * a.1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((u * a₀.1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K))
    (h₁ : g * a₀ ∈ A) (h₂ : g⁻¹ * a₀ ∈ A) :
    muUltra (g : Matrix.GeneralLinearGroup (Fin n) K) ≤ 1 :=
  PadicMu.ravel_midpoint_muUltra_le_one_proved hn Γ u v hmax h₁ h₂

/-- **Non-archimedean Diffuseness Criterion.** -/
@[nolint unusedArguments]
theorem diffuse_of_one_lt_muUltra {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hmu : ∀ g : Γ, g ≠ 1 → 1 < muUltra (g : Matrix.GeneralLinearGroup (Fin n) K)) :
    Collision.Diffuse Γ :=
  PadicMu.diffuse_of_one_lt_muUltra_proved hn Γ hmu

/-- **Non-archimedean Unique-Product Corollary.** -/
@[nolint unusedArguments]
theorem uniqueProds_of_one_lt_muUltra {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hmu : ∀ g : Γ, g ≠ 1 → 1 < muUltra (g : Matrix.GeneralLinearGroup (Fin n) K)) :
    UniqueProds Γ :=
  PadicMu.uniqueProds_of_one_lt_muUltra_proved hn Γ hmu

/-- **Exact `SL₂(K)` formula for non-scalar elements (all residue characteristics).** -/
theorem muUltra_sl2_of_nonscalar {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (h : Matrix.SpecialLinearGroup (Fin 2) K)
    (hns : 2 ≤ (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree) :
    muUltra h.toGL = ‖Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)‖ :=
  PadicMu.muUltra_sl2_of_nonscalar_proved h hns

/-- **Exact `SL₂(K)` formula in odd residue characteristic.** -/
theorem muUltra_sl2 {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (h2 : ‖(2 : K)‖ = 1)
    (h : Matrix.SpecialLinearGroup (Fin 2) K) :
    muUltra h.toGL = ‖Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)‖ :=
  PadicMu.muUltra_sl2_proved h2 h

/-- **Bruhat–Tits Tree Hyperbolicity Diffuseness Theorem.** -/
theorem sl2_diffuse_of_one_lt_norm_trace {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ, g ≠ 1 →
      1 < ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖) :
    Collision.Diffuse Γ :=
  PadicMu.sl2_diffuse_of_one_lt_norm_trace_proved Γ htr

/-- **Bruhat–Tits Tree Hyperbolicity Unique-Product Corollary.** -/
theorem sl2_uniqueProds_of_one_lt_norm_trace {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ, g ≠ 1 →
      1 < ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖) :
    UniqueProds Γ :=
  PadicMu.sl2_uniqueProds_of_one_lt_norm_trace_proved Γ htr

/-- **Failure of `2`-Jordan unipotent exclusion in ultrametric norms.** -/
theorem twoJordan_muUltra_le_one_and_attained {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = (Polynomial.X - 1) ^ 2)
    (h2 : (2 : K) ≠ 0) :
    muUltra h = ‖(2 : K)‖ ∧ muUltra h ≤ 1 ∧
      ∃ a b : Matrix.GeneralLinearGroup (Fin n) K, maxExtremalRatio h a b = ‖(2 : K)‖ :=
  PadicMu.twoJordan_muUltra_le_one_and_attained_proved hn h hm h2

/-- **Ultrametric equality locus for unit-trace `SL₂(K)` subgroups (Craig–Linnell witnesses).** -/
theorem sl2_integral_collision_equality {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (h2 : ‖(2 : K)‖ = 1)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ,
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖ = 1)
    (u v : Matrix.GeneralLinearGroup (Fin 2) K)
    {A B : Finset Γ} {a₀ b₀ a₁ b₁ : Γ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      maxNorm ((u * (a * b : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) ≤
      maxNorm ((u * (a₀ * b₀ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K))
    (hcoll : a₁ * b₁ = a₀ * b₀) :
    max (maxNorm ((u * (a₁ * b₀ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K))
        (maxNorm ((u * (a₀ * b₁ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K)) =
      maxNorm ((u * (a₀ * b₀ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) :=
  PadicMu.sl2_integral_collision_equality_proved h2 Γ htr u v ha₀ hb₀ ha₁ hb₁ hmax hcoll

/-! ### Section 3: Integral subgroups (`SL_n(𝒪_K)`, `Γ_n(M)`) and prime-degree division algebras -/

/-- **Universal non-archimedean collapse on `SL_n(𝒪_K)`.** -/
theorem muUltra_le_one_of_sl_integral {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hint : maxNorm (h : Matrix (Fin n) (Fin n) K) ≤ 1) :
    maxExtremalRatio h.toGL 1 1 = 1 ∧ muUltra h.toGL ≤ 1 :=
  PadicMu.muUltra_le_one_of_sl_integral_proved hn h hint

/-- **Universal collapse on `SL_n(ℤ)` (and `Γ₃(M)`) at every prime `p`.** -/
theorem muUltra_sl_int_padic_le_one {n : ℕ} (hn : 1 ≤ n)
    (p : ℕ) [Fact p.Prime]
    (h : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    muUltra (toPadicGL p h) ≤ 1 :=
  PadicMu.muUltra_sl_int_padic_le_one_proved hn p h

/-- **Prime-degree division algebra minimal polynomial degree.** -/
theorem divisionAlgebra_minpoly_deg_eq_prime {d : ℕ} (hd : Nat.Prime d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : D) (hns : x ∉ Set.range (algebraMap F D)) :
    (minpoly K (splitEmbed e x)).natDegree = d :=
  PadicMu.divisionAlgebra_minpoly_deg_eq_prime_proved hd e x hns

/-- **Universal vanishing of `μ_∞` on odd-prime-degree division algebras (including `SL₁(D₃)`).** -/
@[nolint unusedArguments]
theorem divisionAlgebra_muUltra_eq_zero {d : ℕ} (hd : Nat.Prime d) (h3 : 3 ≤ d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : Dˣ) (hns : (x : D) ∉ Set.range (algebraMap F D)) :
    muUltra (splitEmbedGL e x) = 0 :=
  PadicMu.divisionAlgebra_muUltra_eq_zero_proved hd h3 e x hns

/-! ### Section 4: Bruhat–Tits building Cartan projection and universal Bowditch bisector failure -/

/-- The Cartan projection `cartanProj (p⁻¹ * q)` is invariant under right multiplication by
`SL_n(𝒪_K)` in both arguments. -/
theorem cartanProj_right_integral {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    cartanProj ((p * k₁)⁻¹ * (q * k₂)) = cartanProj (p⁻¹ * q) :=
  PadicMu.cartanProj_right_integral_proved p q k₁ k₂ hk₁ hk₂

/-- The `CAT(0)` Euclidean building distance descends to `SL_n(K) / SL_n(𝒪_K)`. -/
theorem btEuclideanDist_right_integral {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    btEuclideanDist (p * k₁) (q * k₂) = btEuclideanDist p q :=
  PadicMu.btEuclideanDist_right_integral_proved p q k₁ k₂ hk₁ hk₂

/-- The combinatorial building distance descends to `SL_n(K) / SL_n(𝒪_K)`. -/
theorem btCombDist_right_integral {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    btCombDist (p * k₁) (q * k₂) = btCombDist p q :=
  PadicMu.btCombDist_right_integral_proved p q k₁ k₂ hk₁ hk₂

/-- The Cartan projection of every `g ∈ SL_n(K)` lies in the trace-zero apartment hyperplane
`∑ i, κ(g)_i = 0`. -/
@[nolint unusedArguments]
theorem cartanProj_sum_eq_zero {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (g : Matrix.SpecialLinearGroup (Fin n) K) :
    ∑ i : Fin n, cartanProj g i = 0 :=
  PadicMu.cartanProj_sum_eq_zero_proved g

/-- The combinatorial building distance equals the span `κ(p⁻¹ q)₀ - κ(p⁻¹ q)_{n-1}` of the
Cartan projection. -/
@[nolint unusedArguments]
theorem btCombDist_eq_cartan_span {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (p q : Matrix.SpecialLinearGroup (Fin n) K) :
    btCombDist p q =
      cartanProj (p⁻¹ * q) ⟨0, hn⟩ - cartanProj (p⁻¹ * q) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  PadicMu.btCombDist_eq_cartan_span_proved hn p q

/-- **Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for
`S_n`-invariant Finsler metrics.** -/
@[nolint unusedArguments]
theorem btFinsler_bowditch_failure {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 3 ≤ n)
    (N : (Fin n → ℝ) → ℝ)
    (hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hpos : 0 < N (omega1 n))
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) K,
      N (cartanProj (p⁻¹ * (h * q))) ≤ N (cartanProj (p⁻¹ * q)) - R ∧
      N (cartanProj (p⁻¹ * (h⁻¹ * q))) ≤ N (cartanProj (p⁻¹ * q)) - R :=
  PadicMu.btFinsler_bowditch_failure_proved hn N hpos_hom hperm hpos hdiff h hdeg R

/-- **Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for the
`CAT(0)` Euclidean metric.** -/
@[nolint unusedArguments]
theorem btEuclidean_bowditch_failure {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 3 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) K,
      btEuclideanDist p (h * q) ≤ btEuclideanDist p q - R ∧
      btEuclideanDist p (h⁻¹ * q) ≤ btEuclideanDist p q - R :=
  PadicMu.btEuclidean_bowditch_failure_proved hn h hdeg R

/-- **Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for the
non-differentiable combinatorial / simplicial building metric `btCombDist`.** -/
theorem btComb_bowditch_failure {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 3 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) K,
      btCombDist p (h * q) ≤ btCombDist p q - R ∧
      btCombDist p (h⁻¹ * q) ≤ btCombDist p q - R :=
  PadicMu.btComb_bowditch_failure_proved hn h hdeg R

/-- **Universal Bowditch bisector failure on `ℬ(SL_d(K))` for odd-prime-degree `SL₁(D)` (including
`SL₁(D₃)` on `ℬ(SL₃(E))`).** -/
theorem divisionAlgebra_bt_bowditch_failure {d : ℕ} (hd : Nat.Prime d) (h3 : 3 ≤ d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : D) (hns : x ∉ Set.range (algebraMap F D))
    (hdet : (splitEmbed e x).det = 1) (R : ℝ) :
    let h : Matrix.SpecialLinearGroup (Fin d) K := ⟨splitEmbed e x, hdet⟩
    (∃ p q : Matrix.SpecialLinearGroup (Fin d) K,
      btEuclideanDist p (h * q) ≤ btEuclideanDist p q - R ∧
      btEuclideanDist p (h⁻¹ * q) ≤ btEuclideanDist p q - R) ∧
    (∃ p q : Matrix.SpecialLinearGroup (Fin d) K,
      btCombDist p (h * q) ≤ btCombDist p q - R ∧
      btCombDist p (h⁻¹ * q) ≤ btCombDist p q - R) :=
  PadicMu.divisionAlgebra_bt_bowditch_failure_proved hd h3 e x hns hdet R

end PadicMu.Proved
end
