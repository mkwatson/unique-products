/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.AlgebraicBarriers
public import Order.Linear.Z2FreeZ.Dichotomy
public import Order.Linear.Z2FreeZ.DiffuseCoprod
public import Order.Linear.Z2FreeZ.PingPongBarriers
public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Statement
public import Order.Linear.Z2FreeZ.Unipotent
public import Order.Linear.Z2FreeZ.Witness

/-!
# Theorems on embeddings of `ℤ² * ℤ` into `SL₃(ℤ)` and `SL₃(ℤ[1/2])`

This module collects the 12 main theorems in `namespace Z2Z.Proved` for embeddings of
`ℤ² * ℤ` into `SL₃(ℤ)`, `SL₃(ℚ)`, `SL₃(ℤ[1/2])`, and `SL₃(ℝ)`.
-/

@[expose] public section

namespace Z2Z.Proved

open Matrix

/-- `witnessHom : Z2FreeZ →* SL₃(ℤ[1/2])` is injective, so `SL₃(ℤ[1/2])`, `SL₃(ℚ)`,
and `SL₃(ℝ)` each contain a subgroup isomorphic to `Z2FreeZ`. -/
theorem witness_z2FreeZ_sl3_zInvTwo :
    Function.Injective witnessHom ∧
    HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ZInvTwo) ∧
    HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ℚ) ∧
    HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ℝ) :=
  Z2Z.Witness.witness_z2FreeZ_sl3_zInvTwo

/-- `GL₂(ℤ)` contains no subgroup isomorphic to `ℤ²`. -/
theorem no_z2_in_gl2_int :
    ¬ ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) :=
  Z2Z.RankOne.no_z2_in_gl2_int

/-- Every subgroup `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` is either purely unipotent, or every
nontrivial element of `Δ` has irreducible rational characteristic polynomial, strictly
positive cubic discriminant, and real eigenvalues of pairwise distinct absolute
values. -/
theorem sl3_int_z2_dichotomy
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ))) :
    (∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0) ∨
    (∀ γ ∈ Δ, γ ≠ 1 →
      Irreducible (sl3MapMatrix ℚ γ).charpoly ∧
      0 < cubicDisc γ ∧
      ∀ μ₁ μ₂ : ℝ,
        Polynomial.aeval μ₁ (sl3MapMatrix ℝ γ).charpoly = 0 →
        Polynomial.aeval μ₂ (sl3MapMatrix ℝ γ).charpoly = 0 →
        |μ₁| = |μ₂| → μ₁ = μ₂) :=
  Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ hΔ

/-- No homomorphism `Z2FreeZ →* SL₃(ℚ)` whose `ℤ²` factor consists of unipotent
matrices is injective. -/
theorem no_unipotent_z2_free_z_sl3_rat
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ)
    (hunip : ∀ u : Multiplicative (ℤ × ℤ),
      ((φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 3 = 0) :
    ¬ Function.Injective φ :=
  Z2Z.Unipotent.no_unipotent_z2_free_z_sl3_rat φ hunip

/-- No subgroup `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` preserves a nondegenerate symmetric
rational `3 × 3` matrix `Q`. -/
theorem no_z2_in_so_form_int
    (Q : Matrix (Fin 3) (Fin 3) ℚ) (hQsym : Qᵀ = Q) (hQdet : Q.det ≠ 0) :
    ¬ ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ),
      Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)) ∧
      ∀ γ ∈ Δ, (sl3MapMatrix ℚ γ)ᵀ * Q * sl3MapMatrix ℚ γ = Q :=
  Z2Z.AlgebraicBarriers.no_z2_in_so_form_int Q hQsym hQdet

/-- No injective homomorphism `Z2FreeZ →* SL₃(ℤ)` preserves a nonzero rational line or a
nonzero rational dual line. -/
theorem no_z2_free_z_preserving_rat_line_or_plane
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hφ : Function.Injective φ) :
    (∀ v : Fin 3 → ℚ, v ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ)).mulVec v = c • v) ∧
    (∀ w : Fin 3 → ℚ, w ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ))ᵀ.mulVec w = c • w) :=
  Z2Z.AlgebraicBarriers.no_z2_free_z_preserving_rat_line_or_plane φ hφ

/-- Any injective homomorphism `φ : Z2FreeZ →* SL₃(ℤ)` has purely irreducible totally
real regular `ℤ²` factor, preserves no rational line, dual line, or nondegenerate
symmetric bilinear form, has no nontrivial commuting pair across the two free factors,
and cannot map the `ℤ` generator to `1 + v ⊗ ψ` (`ψ ⬝ᵥ v = 0`) when
`ψ ⬝ᵥ (φ(inl u) v) = 0` for some nontrivial `u ∈ ℤ²`. -/
theorem sl3_int_z2_free_z_structure
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hφ : Function.Injective φ) :
    (∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 →
      Irreducible (sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).charpoly ∧
      0 < cubicDisc (φ (Monoid.Coprod.inl u)) ∧
      ∀ μ₁ μ₂ : ℝ,
        Polynomial.aeval μ₁ (sl3MapMatrix ℝ (φ (Monoid.Coprod.inl u))).charpoly = 0 →
        Polynomial.aeval μ₂ (sl3MapMatrix ℝ (φ (Monoid.Coprod.inl u))).charpoly = 0 →
        |μ₁| = |μ₂| → μ₁ = μ₂) ∧
    (∀ v : Fin 3 → ℚ, v ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ)).mulVec v = c • v) ∧
    (∀ w : Fin 3 → ℚ, w ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ))ᵀ.mulVec w = c • w) ∧
    (∀ Q : Matrix (Fin 3) (Fin 3) ℚ, Qᵀ = Q → Q.det ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, (sl3MapMatrix ℚ (φ γ))ᵀ * Q * sl3MapMatrix ℚ (φ γ) = Q) ∧
    (∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 → ∀ r : Multiplicative ℤ, r ≠ 1 →
      φ (Monoid.Coprod.inr r) * φ (Monoid.Coprod.inl u) ≠
        φ (Monoid.Coprod.inl u) * φ (Monoid.Coprod.inr r)) ∧
    (∀ v ψ : Fin 3 → ℚ, dotProduct ψ v = 0 →
      sl3MapMatrix ℚ (φ (Monoid.Coprod.inr (Multiplicative.ofAdd 1))) =
        1 + Matrix.vecMulVec v ψ →
      ∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 →
        dotProduct ψ ((sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).mulVec v) ≠ 0) :=
  Z2Z.AlgebraicBarriers.sl3_int_z2_free_z_structure φ hφ

/-- For every `k ≠ 0`, `cubic7WithTransvectionHom k : Z2FreeZ →* SL₃(ℤ)` is not
injective. -/
theorem cubic7_transvection_obstruction (k : ℤ) (hk : k ≠ 0) :
    ¬ Function.Injective (cubic7WithTransvectionHom k) :=
  Z2Z.AlgebraicBarriers.cubic7_transvection_obstruction k hk

/-- For every prime `p` and `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²`, `Δ` meets every congruence
neighborhood `I + p^k M₃(ℤ)` nontrivially, and every nonempty `p`-adically open subset
`U ⊆ ℚ_[p]³` contains a point moved back into `U` by some nontrivial `γ ∈ Δ`. -/
theorem sl3_int_nonarchimedean_pingpong_barrier
    (p : ℕ) [Fact p.Prime]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ))) :
    (∀ k : ℕ, ∃ γ ∈ Δ, γ ≠ 1 ∧
      ∀ i j : Fin 3, ((p : ℤ) ^ k) ∣ ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) i j) ∧
    (∀ U : Set (Fin 3 → ℚ_[p]), IsOpen U → U.Nonempty →
      ∃ γ ∈ Δ, γ ≠ 1 ∧ ∃ x ∈ U, (sl3MapMatrix ℚ_[p] γ).mulVec x ∈ U) :=
  Z2Z.PingPongBarriers.sl3_int_nonarchimedean_pingpong_barrier p Δ hΔ

/-- For every non-unipotent `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` diagonalized over `ℝ` by
`P : GL₃(ℝ)`, every distinct pair of root-ratio logarithms has dense image in `ℝ`, and
for every non-coordinate hyperplane `L = ker ℓ`, every `v₀ ∈ L` with all three
eigenbasis coordinates nonzero, and every positive-cone open neighborhood `U` of `v₀`,
some nontrivial `γ ∈ Δ` maps a nonzero vector of `L` into `U`. -/
theorem sl3_int_real_projective_pingpong_barrier
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
        (P : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d) :
    (∀ i j : Fin 3, i ≠ j →
      Dense {t : ℝ | ∃ γ ∈ Δ,
        t = Real.log |((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
          (P : Matrix (Fin 3) (Fin 3) ℝ)) i i /
          ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
          (P : Matrix (Fin 3) (Fin 3) ℝ)) j j|}) ∧
    (∀ ℓ v₀ : Fin 3 → ℝ,
      (∃ i j : Fin 3, i ≠ j ∧
        (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec ℓ i ≠ 0 ∧
        (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec ℓ j ≠ 0) →
      dotProduct ℓ v₀ = 0 →
      (∀ i : Fin 3, (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec v₀ i ≠ 0) →
      ∀ U : Set (Fin 3 → ℝ), IsOpen U → v₀ ∈ U →
        (∀ t : ℝ, 0 < t → ∀ x ∈ U, t • x ∈ U) →
        ∃ γ ∈ Δ, γ ≠ 1 ∧ ∃ w : Fin 3 → ℝ,
          w ≠ 0 ∧ dotProduct ℓ w = 0 ∧ (sl3MapMatrix ℝ γ).mulVec w ∈ U) :=
  Z2Z.PingPongBarriers.sl3_int_real_projective_pingpong_barrier Δ hΔ hnotunip P hdiag

/-- The free product `Monoid.Coprod G H` of two diffuse groups is diffuse. -/
theorem diffuse_coprod {G H : Type*} [Group G] [Group H]
    [Collision.Diffuse G] [Collision.Diffuse H] :
    Collision.Diffuse (Monoid.Coprod G H) :=
  Z2Z.DiffuseCoprod.diffuse_coprod

/-- `Z2FreeZ` is diffuse, has unique products, and has pairing depth `0`; every
subgroup `H ≤ SL₃(ℤ)` isomorphic to `Z2FreeZ` is diffuse, has unique products, has
pairing depth `0`, contains no ravel, and does not have finite index. -/
theorem sl3_int_z2FreeZ_thin_and_ravelFree :
    (Collision.Diffuse Z2FreeZ ∧ UniqueProds Z2FreeZ ∧ DepthInv.pairingDepth Z2FreeZ = 0) ∧
    (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ), Nonempty (H ≃* Z2FreeZ) →
      Collision.Diffuse H ∧
      UniqueProds H ∧
      DepthInv.pairingDepth H = 0 ∧
      (∀ A : Finset H, ¬ Collision.IsRavel A) ∧
      ¬ H.FiniteIndex) :=
  Z2Z.DiffuseCoprod.sl3_int_z2FreeZ_thin_and_ravelFree

end Z2Z.Proved
