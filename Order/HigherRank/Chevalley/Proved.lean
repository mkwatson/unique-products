/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.HigherRank.Chevalley.Distortion
public import Order.HigherRank.Chevalley.G2Group
public import Order.HigherRank.Chevalley.Statement

/-!
# Complete proofs of all 19 headline theorems for `G₂` and split Chevalley systems

Re-exports all 19 headline theorems in `namespace Collision.Chevalley.Proved`, kernel-verified on
the standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Collision.Chevalley.Proved

open Filter Finset Matrix

/-- **Unified Symmetric Step-3 Zero-Drift Bending.** -/
theorem step3_sym_bending {H : Type*} [Group H] {u v w z₁ z₂ : H} {k β₁ β₂ γ₁ γ₂ : ℤ}
    (huz₁ : Commute u z₁) (huz₂ : Commute u z₂)
    (hvz₁ : Commute v z₁) (hvz₂ : Commute v z₂)
    (hwz₁ : Commute w z₁) (hwz₂ : Commute w z₂)
    (hz₁₂ : Commute z₁ z₂)
    (huw : u * w * u⁻¹ * w⁻¹ = z₁ ^ γ₁)
    (hvw : v * w * v⁻¹ * w⁻¹ = z₂ ^ γ₂)
    (huv : u * v * u⁻¹ * v⁻¹ = w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂)
    (hzd₁ : 2 * β₁ = (2 * k) * γ₁)
    (hzd₂ : 2 * β₂ = (2 * k) * γ₂)
    (hw4k : w ^ (4 * k) ≠ 1)
    (p q c₁ c₂ ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    u ^ (p + 1) * v ^ (q + ε) * z₁ ^ c₁ * z₂ ^ c₂ ≠
        u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂ ∧
      (u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂) *
        (u ^ (p + 1) * v ^ (q + ε) * z₁ ^ c₁ * z₂ ^ c₂)⁻¹ *
        (u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂) =
        u ^ (p - 1) * v ^ (q - ε) * z₁ ^ c₁ * z₂ ^ c₂ :=
  Proof.step3_sym_bending huz₁ huz₂ hvz₁ hvz₂ hwz₁ hwz₂ hz₁₂ huw hvw huv hzd₁ hzd₂ hw4k
    p q c₁ c₂ ε hε

/-- **Symmetric Step-3 Power-Commutator Law.** -/
theorem step3_sym_commutator_pow {H : Type*} [Group H] {u v w z₁ z₂ : H} {α β₁ β₂ γ₁ γ₂ : ℤ}
    (huz₁ : Commute u z₁) (huz₂ : Commute u z₂)
    (hvz₁ : Commute v z₁) (hvz₂ : Commute v z₂)
    (hwz₁ : Commute w z₁) (hwz₂ : Commute w z₂)
    (hz₁₂ : Commute z₁ z₂)
    (huw : u * w * u⁻¹ * w⁻¹ = z₁ ^ γ₁)
    (hvw : v * w * v⁻¹ * w⁻¹ = z₂ ^ γ₂)
    (huv : u * v * u⁻¹ * v⁻¹ = w ^ α * z₁ ^ β₁ * z₂ ^ β₂)
    (hzd₁ : 2 * β₁ = α * γ₁)
    (hzd₂ : 2 * β₂ = α * γ₂)
    (p q : ℕ) :
    u ^ p * v ^ q * (u ^ p)⁻¹ * (v ^ q)⁻¹ =
      w ^ (α * (p : ℤ) * (q : ℤ)) *
        z₁ ^ (β₁ * (p : ℤ) ^ 2 * (q : ℤ)) *
        z₂ ^ (β₂ * (p : ℤ) * (q : ℤ) ^ 2) :=
  Proof.step3_sym_commutator_pow huz₁ huz₂ hvz₁ hvz₂ hwz₁ hwz₂ hz₁₂ huw hvw huv hzd₁ hzd₂ p q

/-- Quantitative `G₂` dodecagon criterion. -/
theorem g2Dodecagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma)
    (hinf : ∀ i : ZMod 12, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (Finset.univ.sup fun j : ZMod 6 => (lam j).natAbs) + 1610 :=
  Proof.g2Dodecagon_exists_ravel h hinf

/-- Any group containing a nontrivial `G₂` dodecagon is not diffuse. -/
theorem g2Dodecagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma) :
    ¬ Collision.Diffuse H :=
  Proof.g2Dodecagon_not_diffuse h

/-- Any group receiving a homomorphism from `G2DodecagonGroup` nontrivial on a generator is not
diffuse. -/
theorem g2DodecagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (hzd₁ : ∀ j : ZMod 6, 2 * beta1 j = alpha j * gamma j)
    (hzd₂ : ∀ j : ZMod 6, 2 * beta2 j = -(alpha j * gamma (j + 1)))
    (hlam : ∀ j : ZMod 6, lam j ≠ 0)
    (halpha : ∀ j : ZMod 6, alpha j ≠ 0)
    (hgamma : ∀ j : ZMod 6, gamma j ≠ 0)
    (φ : G2DodecagonGroup lam alpha beta1 beta2 gamma →* H)
    (hφ : ∃ i : ZMod 12, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H :=
  Proof.g2DodecagonGroup_hom_not_diffuse hzd₁ hzd₂ hlam halpha hgamma φ hφ

/-- Any group containing a copy of `G2ChevalleyDodecagonGroup N` (`N ≠ 0`) is not diffuse. -/
theorem g2ChevalleyDodecagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : G2ChevalleyDodecagonGroup N →* H)
    (hφ : Function.Injective φ) :
    ¬ Collision.Diffuse H :=
  Proof.g2ChevalleyDodecagonGroup_embed_not_diffuse hN φ hφ

/-- Every generator of a `G₂` dodecagon has zero translation length under every group length
function on `H`. -/
theorem g2Dodecagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 12) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) :=
  Proof.g2Dodecagon_zero_translation_length h hℓ i

/-- Distortion barrier for `G₂` dodecagons. -/
theorem not_isG2Dodecagon_of_pos_translation_length {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (hpos : ∀ g : H, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n))
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ} :
    ¬ IsG2Dodecagon s lam alpha beta1 beta2 gamma :=
  Proof.not_isG2Dodecagon_of_pos_translation_length hℓ hpos

/-- For every `N ≥ 1`, `G2Gamma N` has finite index in `G₂(ℤ)`. -/
theorem g2Gamma_finiteIndex {N : ℕ} (hN : 1 ≤ N) : (G2Gamma N).FiniteIndex :=
  Proof.g2Gamma_finiteIndex hN

/-- For every `N ≥ 1`, `G2Gamma N ≤ G₂(ℤ)` contains a ravel of size at most
`920 * Nat.log 2 N + 1610`. -/
theorem g2Gamma_exists_ravel {N : ℕ} (hN : 1 ≤ N) :
    ∃ A : Finset (G2Gamma N), Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 N + 1610 :=
  Proof.g2Gamma_exists_ravel hN

/-- Every finite-index subgroup `H ≤ G₂(ℤ)` contains a ravel of cardinality at most
`920 * Nat.log 2 (H.index ^ 6) + 1610`. -/
theorem g2_finiteIndex_exists_ravel (H : Subgroup (G2 ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (H.index ^ 6) + 1610 :=
  Proof.g2_finiteIndex_exists_ravel H

/-- No finite-index subgroup of `G₂(ℤ)` is diffuse. -/
theorem g2_finiteIndex_not_diffuse (H : Subgroup (G2 ℤ)) [H.FiniteIndex] :
    ¬ Collision.Diffuse H :=
  Proof.g2_finiteIndex_not_diffuse H

/-- Every finite reduced crystallographic irreducible root pairing of rank at least `2` contains
two roots whose sum is a root. -/
theorem exists_root_add_mem_of_isIrreducible {ι R M N : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (hrank : ∃ i j : ι, P.root i ≠ P.root j ∧ P.root i ≠ -P.root j) :
    ∃ α β : ι, P.root α + P.root β ∈ Set.range P.root :=
  Proof.exists_root_add_mem_of_isIrreducible hrank

/-- **Uniform Rank-2 Chevalley Non-Diffuseness Criterion.** -/
theorem chevalley_not_diffuse {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hne : ∃ r ∈ rank2Span P α β, x r 1 ≠ 1) :
    ¬ Collision.Diffuse H :=
  Proof.chevalley_not_diffuse hX hsum hne

/-- **Uniform Quantitative Chevalley Ravel Criterion.** -/
theorem chevalley_exists_ravel {ι R M N H : Type*}
    [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hinf : ∀ r ∈ rank2Span P α β, ∀ n : ℤ, n ≠ 0 → x r n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2
        (Finset.univ.sup fun p : ι × ι => (c₁₁ p.1 p.2).natAbs) + 3744 :=
  Proof.chevalley_exists_ravel hX hsum hinf

/-- **Uniform Finite-Index Quantitative Chevalley Ravel Criterion.** -/
theorem chevalley_finiteIndex_exists_ravel {ι R M N H : Type*}
    [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hinf : ∀ r ∈ rank2Span P α β, ∀ n : ℤ, n ≠ 0 → x r n ≠ 1)
    (K : Subgroup H) [K.FiniteIndex] :
    ∃ A : Finset K, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2
        ((Finset.univ.sup fun p : ι × ι => (c₁₁ p.1 p.2).natAbs) * K.index ^ 8) + 3744 :=
  Proof.chevalley_finiteIndex_exists_ravel hX hsum hinf K

/-- **Uniform Failure of Virtual Diffuseness for Higher-Rank Split Chevalley Groups.** -/
theorem chevalley_finiteIndex_not_diffuse {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hinf : ∃ r ∈ rank2Span P α β, ∀ n : ℤ, n ≠ 0 → x r n ≠ 1)
    (K : Subgroup H) [K.FiniteIndex] :
    ¬ Collision.Diffuse K :=
  Proof.chevalley_finiteIndex_not_diffuse hX hsum hinf K

/-- **Uniform Chevalley Distortion Barrier (Zero Translation Length).** -/
theorem chevalley_zero_translation_length {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    {r : ι} (hr : r ∈ rank2Span P α β) :
    Tendsto (fun n : ℕ => ℓ (x r 1 ^ n) / (n : ℝ)) atTop (nhds 0) :=
  Proof.chevalley_zero_translation_length hX hsum hℓ hr

/-- Distortion barrier for higher-rank Chevalley systems. -/
theorem not_chevalley_of_pos_translation_length {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (hpos : ∀ g : H, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n))
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hne : ∃ r ∈ rank2Span P α β, x r 1 ≠ 1) :
    ¬ IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂ :=
  Proof.not_chevalley_of_pos_translation_length hℓ hpos hsum hne

end Collision.Chevalley.Proved
