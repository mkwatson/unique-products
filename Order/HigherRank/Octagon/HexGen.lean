module

public import Order.HigherRank.Octagon.Distortion
public import Order.HigherRank.Octagon.Generalization
public import Order.HigherRank.Octagon.Sp2n

/-!
# The `B₂` octagon criterion, `Sp_{2n}(ℤ)`, and the distortion barrier

Collects all nine headline theorems of the `B₂` octagon development in
`namespace Collision.HexGen.Proved`, kernel-verified on the standard axioms alone
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Collision.HexGen.Proved

open Filter Finset Matrix

/-- Quantitative `B₂` octagon criterion: if `s : ZMod 8 → H` is a `B₂` octagon whose eight
elements have infinite order, then `H` contains an explicit ravel of cardinality at most
`1152 * Nat.log 2 M + 3744`, where `M = max_j max(|α j|, |γ j|)`. -/
theorem b2Octagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    (hinf : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤
        1152 * Nat.log 2 (Finset.univ.sup fun j : ZMod 4 => max (α j).natAbs (γ j).natAbs) +
          3744 :=
  Proof.b2Octagon_exists_ravel h hinf

/-- Any group containing a nontrivial `B₂` octagon is not diffuse. -/
theorem b2Octagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ) :
    ¬ Collision.Diffuse H :=
  Proof.b2Octagon_not_diffuse h

/-- Any group receiving a homomorphism from `OctagonGroup α β γ` (with nonzero `α, γ` and
`2 * β = α * γ`) that is nontrivial on at least one generator is not diffuse. -/
theorem octagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {α β γ : ZMod 4 → ℤ} (hzd : ∀ j : ZMod 4, 2 * β j = α j * γ j)
    (hα : ∀ j : ZMod 4, α j ≠ 0) (hγ : ∀ j : ZMod 4, γ j ≠ 0)
    (φ : OctagonGroup α β γ →* H) (hφ : ∃ i : ZMod 8, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H :=
  Proof.octagonGroup_hom_not_diffuse hzd hα hγ φ hφ

/-- Any group containing a copy of the finitely presented twenty-relator group `Sp4OctagonGroup N`
(for any nonzero integer `N`) is not diffuse. -/
theorem sp4OctagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : Sp4OctagonGroup N →* H) (hφ : Function.Injective φ) :
    ¬ Collision.Diffuse H :=
  Proof.sp4OctagonGroup_embed_not_diffuse hN φ hφ

/-- For every `n ≥ 2` and `N ≥ 1`, the principal congruence subgroup `SpGamma n N ≤ Sp_{2n}(ℤ)`
contains a ravel of cardinality at most `1152 * Nat.log 2 N + 4896`. -/
theorem spGamma_exists_ravel {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ∃ A : Finset (SpGamma n N), Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2 N + 4896 :=
  Proof.spGamma_exists_ravel hn hN

/-- For every `n ≥ 2`, every finite-index subgroup `H ≤ Sp_{2n}(ℤ)` contains a ravel of
cardinality at most `1152 * Nat.log 2 (H.index ^ 8) + 4896`. -/
theorem sp_finiteIndex_exists_ravel {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2 (H.index ^ 8) + 4896 :=
  Proof.sp_finiteIndex_exists_ravel hn H

/-- For every `n ≥ 2`, no finite-index subgroup of `Sp_{2n}(ℤ)` is diffuse; in particular,
`Sp_{2n}(ℤ)` is not virtually diffuse. -/
theorem sp_finiteIndex_not_diffuse {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ¬ Collision.Diffuse H :=
  Proof.sp_finiteIndex_not_diffuse hn H

/-- Every generator of a `B₂` octagon has zero translation length under every group length function
on `H`: the long roots grow at most as `O(n^{1/2})` and the short roots at most as `O(n^{3/4})`. -/
theorem b2Octagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 8) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) :=
  Proof.b2Octagon_zero_translation_length h hℓ i

/-- Distortion barrier: a group admitting a length function on which every nontrivial element has
positive linear translation length (such as any torsion-free group acting properly and semisimply
by isometries on a `CAT(0)` space, including Burger–Mozes lattices and cocompact Euclidean
building lattices) cannot contain a nontrivial `B₂` octagon. -/
theorem not_isB2Octagon_of_pos_translation_length {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (hpos : ∀ g : H, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n))
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} :
    ¬ IsB2Octagon s α β γ :=
  Proof.not_isB2Octagon_of_pos_translation_length hℓ hpos

end Collision.HexGen.Proved
