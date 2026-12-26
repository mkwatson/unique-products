module

public import Order.Amen.Statement
public import Order.Amen.DelayedClosure
public import Order.Amen.NilpotentCommutator
public import Order.Amen.Obstruction
public import Order.Amen.Main
public import Order.Amen.Gamma3

/-!
# Unique products for virtually solvable groups of finite Hirsch length

Re-exports all 13 headline theorems in `namespace AmenUP.Proved`, stated on the definitions of
`Order.Amen.Statement` and `Collision.Diffuse`:

* `nilpotent_subgroup_abelianizationRatMap_bijective`
* `not_uniqueProds_of_nilpotent_by_nilpotent`
* `exists_finiteIndex_nilpotent_commutator`
* `up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch`
* `equivalences_of_virtuallySolvableFiniteHirsch`
* `gamma3_torsionFree`
* `gamma3_virtuallySolvableFiniteHirsch`
* `gamma3_every_noetherian_subgroup_locallyIndicable`
* `gamma3_finite_abelianization`
* `gamma3_not_uniqueProds`
* `gamma3_fg_commutator`
* `gamma3_not_fg_second_derived`
* `gamma3_not_noetherian`
-/

@[expose] public section

namespace AmenUP.Proved

/-- Delayed subgroup closure: if `N` is nilpotent and `N₀ ≤ N` maps surjectively onto
`ℚ ⊗[ℤ] Additive (Abelianization N)`, then the induced map on rationalized abelianizations is
bijective. -/
theorem nilpotent_subgroup_abelianizationRatMap_bijective
    {N : Type} [Group N] [Group.IsNilpotent N]
    (N₀ : Subgroup N)
    (hsurj : Function.Surjective (abelianizationRatMap N₀.subtype)) :
    Function.Bijective (abelianizationRatMap N₀.subtype) :=
  AmenUP.DelayedClosure.nilpotent_subgroup_abelianizationRatMap_bijective N₀ hsurj

/-- Abstract finite-rank nilpotent-by-nilpotent obstruction with no finite-generation assumption
on the nilpotent kernel `N`. -/
theorem not_uniqueProds_of_nilpotent_by_nilpotent
    {G : Type} [Group G] [Group.FG G] [IsMulTorsionFree G] [Nontrivial G]
    [Finite (Abelianization G)]
    (H N : Subgroup G) [H.Normal] [H.FiniteIndex] [N.Normal]
    (hNH : N ≤ H)
    [Group.IsNilpotent N]
    [Group.IsNilpotent (H ⧸ N.subgroupOf H)]
    (hr : HasFiniteTorsionFreeRank (Abelianization N))
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1) :
    ¬ UniqueProds G :=
  AmenUP.Obstruction.not_uniqueProds_of_nilpotent_by_nilpotent H N hNH hr hnoinv

/-- Every torsion-free virtually solvable group of finite Hirsch length contains a normal
finite-index subgroup whose commutator subgroup is nilpotent. -/
theorem exists_finiteIndex_nilpotent_commutator
    {G : Type} [Group G] [IsMulTorsionFree G]
    (h : IsVirtuallySolvableFiniteHirsch G) :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ Group.IsNilpotent (commutator H) :=
  AmenUP.NilpotentCommutator.exists_finiteIndex_nilpotent_commutator h

/-- Every virtually solvable group of finite Hirsch length with the unique product property is
locally indicable. -/
theorem up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch
    {G : Type} [Group G] (h : IsVirtuallySolvableFiniteHirsch G) (up : UniqueProds G) :
    IsLocallyIndicable G :=
  AmenUP.Main.up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch h up

/-- For every virtually solvable group `G` of finite Hirsch length, the unique product property,
diffuseness, left-orderability, and local indicability are equivalent. -/
theorem equivalences_of_virtuallySolvableFiniteHirsch
    {G : Type} [Group G] (h : IsVirtuallySolvableFiniteHirsch G) :
    (UniqueProds G ↔ Collision.Diffuse G) ∧
    (UniqueProds G ↔ Collision.IsLeftOrderable G) ∧
    (UniqueProds G ↔ IsLocallyIndicable G) :=
  AmenUP.Main.equivalences_of_virtuallySolvableFiniteHirsch h

/-- `Γ₃` is torsion-free. -/
theorem gamma3_torsionFree : IsMulTorsionFree Gamma3 :=
  AmenUP.Gamma3Proof.gamma3_torsionFree

/-- `Γ₃` is virtually solvable of finite Hirsch length. -/
theorem gamma3_virtuallySolvableFiniteHirsch : IsVirtuallySolvableFiniteHirsch Gamma3 :=
  AmenUP.Gamma3Proof.gamma3_virtuallySolvableFiniteHirsch

/-- Every Noetherian (virtually polycyclic) subgroup of `Γ₃` is locally indicable. -/
theorem gamma3_every_noetherian_subgroup_locallyIndicable :
    ∀ K : Subgroup Gamma3, (∀ L : Subgroup K, Group.FG L) → IsLocallyIndicable K :=
  AmenUP.Gamma3Proof.gamma3_every_noetherian_subgroup_locallyIndicable

/-- `Γ₃` has finite abelianization. -/
theorem gamma3_finite_abelianization : Finite (Abelianization Gamma3) :=
  AmenUP.Gamma3Proof.gamma3_finite_abelianization

/-- `Γ₃` fails the unique product property. -/
theorem gamma3_not_uniqueProds : ¬ UniqueProds Gamma3 :=
  AmenUP.Gamma3Proof.gamma3_not_uniqueProds

/-- The first commutator subgroup of `Γ₃` is finitely generated (by Schreier's lemma, as `Γ₃` is
2-generated and has finite abelianization). -/
theorem gamma3_fg_commutator : Group.FG (commutator Gamma3) :=
  AmenUP.Gamma3Proof.gamma3_fg_commutator

/-- The second derived subgroup of `Γ₃` is not finitely generated. -/
theorem gamma3_not_fg_second_derived : ¬ Group.FG (derivedSeries Gamma3 2) :=
  AmenUP.Gamma3Proof.gamma3_not_fg_second_derived

/-- Consequently `Γ₃` is not Noetherian (hence not virtually polycyclic). -/
theorem gamma3_not_noetherian : ¬ ∀ K : Subgroup Gamma3, Group.FG K :=
  AmenUP.Gamma3Proof.gamma3_not_noetherian

end AmenUP.Proved
