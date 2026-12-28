/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Barriers.Adelic
public import Order.Linear.Z2FreeZ.Barriers.Collapse
public import Order.Linear.Z2FreeZ.Barriers.FlagBarrier
public import Order.Linear.Z2FreeZ.Barriers.RP2Barrier
public import Order.Linear.Z2FreeZ.Barriers.Statement
public import Order.Linear.Z2FreeZ.Barriers.SymSpaceBarrier

/-!
# Collapse laws and higher-space ping-pong barriers for `ℤ² * ℤ` in `SL₃(ℤ)`

This module collects the seven theorems in `namespace Z2Z2.Proved` covering
Nielsen-shifted transvection collapse, the `D = 81` irreducible witness, open-set
ping-pong impossibility on `ℝℙ²` and adelic products, flag-variety Bruhat-wall and
Schubert-circle barriers, and the `SL₃(ℝ)/SO(3)` Busemann and Dirichlet barrier.
-/

@[expose] public section

namespace Z2Z2.Proved

open Matrix Z2Z Z2Z2

/-- If a Nielsen-shifted power `φ ((inr r * inl u₀)^m)` (`r ≠ 0`, `m ≠ 0`) is a rank-1
transvection `1 + v ⊗ ψ` (`ψ ⬝ᵥ v = 0`) and for some nontrivial `u ∈ ℤ²` the product
`(ψ ⬝ᵥ φ(inl u) v) * (ψ ⬝ᵥ φ(inl u⁻¹) v)` lies in `{0, 1, -1, 2, -2, 3, -3}`, then
`φ : Z2FreeZ →* SL₃(ℚ)` is not injective. -/
theorem nielsen_shifted_transvection_trace_product_obstruction
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ)
    (r m : ℤ) (hr : r ≠ 0) (hm : m ≠ 0)
    (u₀ : Multiplicative (ℤ × ℤ))
    (v ψ : Fin 3 → ℚ) (horth : dotProduct ψ v = 0)
    (htransv :
      (φ ((Monoid.Coprod.inr (Multiplicative.ofAdd r) * Monoid.Coprod.inl u₀) ^ m) :
        Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec v ψ)
    (u : Multiplicative (ℤ × ℤ)) (hu : u ≠ 1)
    (hP :
      dotProduct ψ ((φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ).mulVec v) *
      dotProduct ψ ((φ (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ).mulVec v)
        ∈ ({0, 1, -1, 2, -2, 3, -3} : Set ℚ)) :
    ¬ Function.Injective φ :=
  Z2Z2.Collapse.nielsen_shifted_transvection_trace_product_obstruction
    φ r m hr hm u₀ v ψ horth htransv u hu hP

/-- `cubicB81` has irreducible rational characteristic polynomial, `cubicB81 * cubicA81`
equals `I - 4 E₁₀`, and `cubic81IrredHom : Z2FreeZ →* SL₃(ℤ)` is not injective. -/
theorem cubic81_irred_nielsen_shift_collapse :
    Irreducible (sl3MapMatrix ℚ cubicB81).charpoly ∧
    ((cubicB81 * cubicA81 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, 0; -4, 1, 0; 0, 0, 1] ∧
    ¬ Function.Injective cubic81IrredHom :=
  Z2Z2.Collapse.cubic81_irred_nielsen_shift_collapse

/-- For every non-unipotent `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` and every `B ∈ SL₃(ℝ)`
whose sixth power does not commute with `Δ`, there do not exist disjoint nonempty open
`ℝˣ`-cone-invariant sets `U_Δ, U_B ⊆ ℝ³ \ {0}` with `(squaresOf Δ \ {1}) · U_B ⊆ U_Δ`
and `B^±¹ · U_Δ ⊆ U_B`. -/
theorem sl3_int_rp2_open_pingpong_impossible
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hBnc : ∃ γ ∈ Δ,
      (B ^ 6 : Matrix.SpecialLinearGroup (Fin 3) ℝ) *
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ≠
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * (B ^ 6)) :
    ¬ ∃ U_Δ U_B : Set (Fin 3 → ℝ),
      IsOpen U_Δ ∧ IsOpen U_B ∧
      U_Δ.Nonempty ∧ U_B.Nonempty ∧
      Disjoint U_Δ U_B ∧
      (∀ x ∈ U_Δ, x ≠ 0) ∧ (∀ x ∈ U_B, x ≠ 0) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ x ∈ U_Δ, c • x ∈ U_Δ) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ x ∈ U_B, c • x ∈ U_B) ∧
      (∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ x ∈ U_B,
        (sl3MapMatrix ℝ δ).mulVec x ∈ U_Δ) ∧
      (∀ x ∈ U_Δ, (B : Matrix (Fin 3) (Fin 3) ℝ).mulVec x ∈ U_B) ∧
      (∀ x ∈ U_Δ, ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec x ∈ U_B) :=
  Z2Z2.RP2Barrier.sl3_int_rp2_open_pingpong_impossible Δ hΔ hnotunip B hBnc

/-- Open-set Klein ping-pong for `(Δ, B)` on `X_ℝ × X_fin`, where `X_fin` carries a
continuous action of `∏ i, SL₃(ℤ_[p i])`, collapses to open-set Klein ping-pong on
`X_ℝ` for `(Δ ∩ Γ(N), B^m)` with `N, m > 0` and `B^m ∈ Γ(N)`. -/
theorem adelic_pingpong_collapse_to_real
    {X_ℝ X_fin : Type*} [TopologicalSpace X_ℝ] [TopologicalSpace X_fin]
    [MulAction (Matrix.SpecialLinearGroup (Fin 3) ℤ) X_ℝ]
    {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    [MulAction (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    [ContinuousSMul (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (B : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (U_Δ U_B : Set (X_ℝ × X_fin))
    (hUΔ_open : IsOpen U_Δ) (hUB_open : IsOpen U_B)
    (hUB_ne : U_B.Nonempty) (hdisj : Disjoint U_Δ U_B)
    (hΔ_pp : ∀ γ ∈ Δ, γ ≠ 1 → ∀ z ∈ U_B,
      (γ • z.1, sl3IntToProdPadicInt p γ • z.2) ∈ U_Δ)
    (hB_pp : ∀ n : ℤ, n ≠ 0 → ∀ z ∈ U_Δ,
      ((B ^ n) • z.1, sl3IntToProdPadicInt p (B ^ n) • z.2) ∈ U_B) :
    ∃ (N m : ℕ), 0 < N ∧ 0 < m ∧ B ^ m ∈ principalCongruence N ∧
      ∃ A C : Set X_ℝ,
        IsOpen A ∧ IsOpen C ∧ A.Nonempty ∧ C.Nonempty ∧ Disjoint A C ∧
        (∀ γ ∈ Δ ⊓ principalCongruence N, γ ≠ 1 → ∀ x ∈ A, γ • x ∈ C) ∧
        (∀ n : ℤ, n ≠ 0 → ∀ x ∈ C, (B ^ m) ^ n • x ∈ A) :=
  Z2Z2.Adelic.adelic_pingpong_collapse_to_real
    p Δ hΔ B U_Δ U_B hUΔ_open hUB_open hUB_ne hdisj hΔ_pp hB_pp

/-- For every non-unipotent `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²`, every `B ∈ SL₃(ℤ)` with
no positive power commuting with `Δ`, and every continuous `(∏ i, SL₃(ℤ_[p i]))`-space
`X_fin`, there do not exist disjoint nonempty open cone-invariant ping-pong sets in
`(ℝ³ \ {0}) × X_fin` for `(Δ, B)`. -/
theorem adelic_rp2_open_pingpong_impossible
    {X_fin : Type*} [TopologicalSpace X_fin]
    {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    [MulAction (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    [ContinuousSMul (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hBnc : ∀ m : ℕ, 0 < m → ∃ γ ∈ Δ, B ^ m * γ ≠ γ * B ^ m) :
    ¬ ∃ U_Δ U_B : Set ((Fin 3 → ℝ) × X_fin),
      IsOpen U_Δ ∧ IsOpen U_B ∧
      U_B.Nonempty ∧ Disjoint U_Δ U_B ∧
      (∀ z ∈ U_Δ, z.1 ≠ 0) ∧ (∀ z ∈ U_B, z.1 ≠ 0) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ z ∈ U_Δ, (c • z.1, z.2) ∈ U_Δ) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ z ∈ U_B, (c • z.1, z.2) ∈ U_B) ∧
      (∀ γ ∈ Δ, γ ≠ 1 → ∀ z ∈ U_B,
        ((sl3MapMatrix ℝ γ).mulVec z.1, sl3IntToProdPadicInt p γ • z.2) ∈ U_Δ) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ z ∈ U_Δ,
        ((sl3MapMatrix ℝ (B ^ n)).mulVec z.1,
          sl3IntToProdPadicInt p (B ^ n) • z.2) ∈ U_B) :=
  Z2Z2.RP2Barrier.adelic_rp2_open_pingpong_impossible p Δ hΔ hnotunip B hBnc

/-- For a non-unipotent `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` diagonalized over `ℝ` by `P`:
every positive-scaling-invariant open neighborhood of a generic homogeneous flag meets
both Bruhat walls under `squaresOf Δ \ {1}`; and for any loxodromic `B` with generic
eigenframe relative to `P`, the closure of `U_B` in any open 2-set ping-pong pair on
`FlagHomog` contains both Schubert circles of the attracting and repelling planes of
`B`. -/
theorem sl3_int_flag_bruhat_wall_and_schubert_barrier
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
        (P : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d) :
    (∀ u α : Fin 3 → ℝ, (u, α) ∈ FlagHomog →
      (∀ i : Fin 3, (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec u i ≠ 0) →
      (∀ i : Fin 3, (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec α i ≠ 0) →
      ∀ U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)), IsOpen U → (u, α) ∈ U →
        (∀ s t : ℝ, 0 < s → 0 < t → ∀ f ∈ U, (s • f.1, t • f.2) ∈ U) →
        (∃ δ ∈ squaresOf Δ, δ ≠ 1 ∧ ∃ f ∈ U ∩ FlagHomog,
          dotProduct α
            (flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f).1 = 0) ∧
        (∃ δ ∈ squaresOf Δ, δ ≠ 1 ∧ ∃ f ∈ U ∩ FlagHomog,
          dotProduct
            (flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f).2 u = 0)) ∧
    (∀ (B : Matrix.SpecialLinearGroup (Fin 3) ℝ)
      (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ) (d : Fin 3 → ℝ),
      (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) *
        (Q : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d →
      |d 2| < |d 1| → |d 1| < |d 0| →
      (∀ i j : Fin 3,
        ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)) i j ≠ 0) →
      (∀ i j : Fin 3,
        ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) i j ≠ 0) →
      ∀ U_Δ U_B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
        IsOpen U_Δ → IsOpen U_B →
        (U_Δ ∩ FlagHomog).Nonempty → (U_B ∩ FlagHomog).Nonempty →
        Disjoint (U_Δ ∩ FlagHomog) (U_B ∩ FlagHomog) →
        (∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∀ f ∈ U_Δ, (s • f.1, t • f.2) ∈ U_Δ) →
        (∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∀ f ∈ U_B, (s • f.1, t • f.2) ∈ U_B) →
        (∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ f ∈ U_B ∩ FlagHomog,
          flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f ∈ U_Δ) →
        (∀ n : ℤ, n ≠ 0 → ∀ f ∈ U_Δ ∩ FlagHomog, flagAct (B ^ n) f ∈ U_B) →
        (∀ v : Fin 3 → ℝ,
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ FlagHomog →
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ closure U_B) ∧
        (∀ v : Fin 3 → ℝ,
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0) ∈ FlagHomog →
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0) ∈ closure U_B)) :=
  Z2Z2.FlagBarrier.sl3_int_flag_bruhat_wall_and_schubert_barrier Δ hΔ hnotunip P hdiag

/-- For a non-unipotent `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` diagonalized over `ℝ` by `P`,
any finite-index subgroup `Δ' ≤ Δ`, and any `B ∈ SL₃(ℝ)` with a real eigenvalue `μ`
satisfying `|μ| ≠ 1`, there exist an orthogonal matrix `Q` and a strictly decreasing
trace-zero vector `μ` at which `busemann Q μ` diverges to `-∞` along `conjSL3 P B ^ N`
and along `Δ' \ {1}`, and for all sufficiently large `N` some `γ ∈ Δ' \ {1}` and
`x ∈ SL₃(ℝ)` satisfy `symDistSq x (conjSL3 P B ^ N) < symDistSq x 1` and
`symDistSq x (conjSL3 P γ) < symDistSq x 1`. -/
theorem sl3_int_symmetric_space_dirichlet_barrier
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
        (P : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ'le : Δ' ≤ Δ) (hΔ'fi : (Δ'.subgroupOf Δ).FiniteIndex)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hBspec : ∃ μ : ℝ,
      Polynomial.aeval μ (B : Matrix (Fin 3) (Fin 3) ℝ).charpoly = 0 ∧ |μ| ≠ 1) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ μ 2 < μ 1 ∧ μ 1 < μ 0 ∧ μ 0 + μ 1 + μ 2 = 0 ∧
      (∀ R : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        busemann Q μ (conjSL3 P B ^ N) < R) ∧
      (∀ R : ℝ, ∃ γ ∈ Δ', γ ≠ 1 ∧
        busemann Q μ
          (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ γ ∈ Δ', γ ≠ 1 ∧ ∃ x : Matrix.SpecialLinearGroup (Fin 3) ℝ,
          symDistSq x (conjSL3 P B ^ N) < symDistSq x 1 ∧
          symDistSq x
            (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) <
            symDistSq x 1) :=
  Z2Z2.SymSpaceBarrier.sl3_int_symmetric_space_dirichlet_barrier
    Δ hΔ hnotunip P hdiag Δ' hΔ'le hΔ'fi B hBspec

end Z2Z2.Proved
