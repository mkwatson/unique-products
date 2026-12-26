module

public import Collision.Capacity
public import Mathlib.Algebra.MonoidAlgebra.Defs

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Trivial units and the unit-defect collision bound

This file defines the trivial-units property for group rings `MonoidAlgebra R G`, the unit-defect
collision number `mUnit G`, and the minimal nontrivial unit support `unitSupport R G`, and proves
the fundamental lower bound `mUnit G ≤ unitSupport R G`.

## Main definitions

* `Collision.HasTrivialUnits R G`: every unit in `MonoidAlgebra R G` is a trivial monomial
  `MonoidAlgebra.single g r` with `g : G` and `r : Rˣ`.
* `Collision.mUnit G`: the minimal value of `|A| + |B|` over finite subsets `A, B ⊆ G` of
  cardinality at least `2` with at most one uniquely represented product in `A * B`.
* `Collision.unitSupport R G`: the minimal total support `|supp u| + |supp u⁻¹|` over nontrivial
  units `u : (MonoidAlgebra R G)ˣ`.

## Main results

* `Collision.hasTrivialUnits_iff_support_card_eq_one`: over a nontrivial semiring, `R[G]` has
  only trivial units if and only if every unit has singleton support.
* `Collision.hasTrivialUnits_iff_unitSupport_eq_top`:
  `HasTrivialUnits R G ↔ unitSupport R G = ⊤`.
* `Collision.hasTrivialUnits_of_uniqueProds`: every unique-product group has only trivial units
  over every nontrivial semiring without zero divisors.
* `Collision.mUnit_le_m2_two` and `Collision.uniqueProds_iff_mUnit_eq_top`: `mUnit G ≤ m2 G 2`,
  and `UniqueProds G ↔ mUnit G = ⊤`.
* `Collision.mUnit_le_unitSupport`: over every nontrivial semiring `R` without zero divisors,
  `mUnit G ≤ unitSupport R G`.
-/

@[expose] public section

namespace Collision

open Finset MonoidAlgebra
open scoped Pointwise

/-! ### Trivial units in group rings -/

/-- A group ring `MonoidAlgebra R G` has *only trivial units* if every unit is a monomial
`MonoidAlgebra.single g r` with `g : G` and `r : Rˣ`. -/
def HasTrivialUnits (R G : Type*) [Semiring R] [Group G] : Prop :=
  ∀ u : (MonoidAlgebra R G)ˣ, ∃ (g : G) (r : Rˣ), (u : MonoidAlgebra R G) = .single g (r : R)

/-- Over a nontrivial semiring, a group ring has only trivial units if and only if every unit has
support of cardinality `1`. -/
theorem hasTrivialUnits_iff_support_card_eq_one {R G : Type*} [Semiring R] [Nontrivial R]
    [Group G] :
    HasTrivialUnits R G ↔
      ∀ u : (MonoidAlgebra R G)ˣ, (u : MonoidAlgebra R G).coeff.support.card = 1 := by
  constructor
  · intro h u
    obtain ⟨g, r, hu⟩ := h u
    have hr : (r : R) ≠ 0 := r.ne_zero
    rw [hu, coeff_single]
    simp [hr]
  · intro h u
    classical
    obtain ⟨g, hg⟩ := card_eq_one.mp (h u)
    have hcoeff : ∀ x : G, x ≠ g → (u : MonoidAlgebra R G).coeff x = 0 := by
      intro x hx
      by_contra hnz
      have hmem : x ∈ (u : MonoidAlgebra R G).coeff.support := Finsupp.mem_support_iff.mpr hnz
      rw [hg, mem_singleton] at hmem
      exact hx hmem
    have hu : (u : MonoidAlgebra R G) = single g ((u : MonoidAlgebra R G).coeff g) := by
      apply coeff_injective
      ext x
      rw [coeff_single, Finsupp.single_apply]
      by_cases hx : g = x
      · subst hx; simp
      · simp [hx, hcoeff x (Ne.symm hx)]
    have hmul₁ : (u : MonoidAlgebra R G).coeff g * ((u⁻¹ : (MonoidAlgebra R G)ˣ) :
        MonoidAlgebra R G).coeff g⁻¹ = 1 := by
      have h1 := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff 1) u.mul_inv
      rw [hu, coeff_single_mul_apply, mul_one, one_def, coeff_single,
        Finsupp.single_eq_same] at h1
      exact h1
    have hmul₂ : ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g⁻¹ *
        (u : MonoidAlgebra R G).coeff g = 1 := by
      have h1 := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff 1) u.inv_mul
      rw [hu, coeff_mul_single_apply, one_mul, one_def, coeff_single,
        Finsupp.single_eq_same] at h1
      exact h1
    exact ⟨g, Units.mk _ _ hmul₁ hmul₂, hu⟩

/-- Every group with `UniqueProds` has only trivial units over any nontrivial semiring without
zero divisors. -/
theorem hasTrivialUnits_of_uniqueProds (R G : Type*) [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [UniqueProds G] : HasTrivialUnits R G := by
  classical
  rw [hasTrivialUnits_iff_support_card_eq_one]
  intro u
  let x : MonoidAlgebra R G := u
  let y : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  have hxy : x * y = 1 := u.mul_inv
  have hx0 : x ≠ 0 := u.ne_zero
  have hy0 : y ≠ 0 := (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero
  have hAx : x.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hx0 (coeff_injective (h0.trans coeff_zero.symm))
  have hAy : y.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hy0 (coeff_injective (h0.trans coeff_zero.symm))
  have hforced : ∀ p ∈ x.coeff.support ×ˢ y.coeff.support,
      UniqueMul x.coeff.support y.coeff.support p.1 p.2 → p.1 * p.2 = 1 := by
    intro p hp huniq
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have hcoeff := coeff_mul_mul_of_uniqueMul huniq
    have hnz : x.coeff p.1 * y.coeff p.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    by_contra hne
    rw [hxy, one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hcoeff
    exact hnz hcoeff.symm
  have h2 : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
  by_contra hne1
  have hne1' : x.coeff.support.card ≠ 1 := hne1
  have hcardx : 0 < x.coeff.support.card := card_pos.mpr hAx
  have hcardy : 0 < y.coeff.support.card := card_pos.mpr hAy
  have hbig : 1 < x.coeff.support.card * y.coeff.support.card := by
    rw [Nat.one_lt_mul_iff]
    exact ⟨hcardx, hcardy, Or.inl (by omega)⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hu₁, hu₂⟩ := h2.uniqueMul_of_one_lt_card hbig
  have heq : p₂.1 * p₂.2 = p₁.1 * p₁.2 :=
    (hforced p₂ hp₂ hu₂).trans (hforced p₁ hp₁ hu₁).symm
  obtain ⟨hp₂1, hp₂2⟩ := mem_product.mp hp₂
  obtain ⟨h1, h2⟩ := hu₁ hp₂1 hp₂2 heq
  exact hpne (Prod.ext h1.symm h2.symm)

/-- Every diffuse group has only trivial units over any nontrivial semiring without zero
divisors. -/
theorem hasTrivialUnits_of_diffuse (R G : Type*) [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G] [Diffuse G] : HasTrivialUnits R G :=
  hasTrivialUnits_of_uniqueProds R G

/-- Having only trivial units pulls back along injective group homomorphisms. -/
theorem HasTrivialUnits.of_injective {R G H : Type*} [Semiring R] [Nontrivial R] [Group G]
    [Group H] (f : H →* G) (hf : Function.Injective f) (h : HasTrivialUnits R G) :
    HasTrivialUnits R H := by
  rw [hasTrivialUnits_iff_support_card_eq_one] at h ⊢
  intro u
  let φ : MonoidAlgebra R H →+* MonoidAlgebra R G := mapDomainRingHom R f
  let v : (MonoidAlgebra R G)ˣ := Units.map φ.toMonoidHom u
  have hcard : (v : MonoidAlgebra R G).coeff.support.card = 1 := h v
  have hsupp : (v : MonoidAlgebra R G).coeff.support =
      (u : MonoidAlgebra R H).coeff.support.map ⟨f, hf⟩ := by
    ext g
    simp only [v, Units.coe_map, φ, Finsupp.mem_support_iff, mem_map,
      Function.Embedding.coeFn_mk]
    change Finsupp.mapDomain f (u : MonoidAlgebra R H).coeff g ≠ 0 ↔ _
    constructor
    · intro hnz
      by_cases hrange : g ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hrange
        rw [Finsupp.mapDomain_apply_of_injective hf] at hnz
        exact ⟨x, hnz, rfl⟩
      · exact (hnz (Finsupp.mapDomain_of_notMem_range _ _ hrange)).elim
    · rintro ⟨x, hx, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact hx
  rw [hsupp, card_map] at hcard
  exact hcard

/-- Having only trivial units passes to subgroups. -/
theorem HasTrivialUnits.subgroup {R G : Type*} [Semiring R] [Nontrivial R] [Group G]
    (K : Subgroup G) (h : HasTrivialUnits R G) : HasTrivialUnits R K :=
  h.of_injective K.subtype Subtype.val_injective

/-! ### Unit-defect collision number and unit support -/

/-- The unit-defect collision number `m_unit(G)`: the minimal value of `|A| + |B|` over finite
subsets `A, B ⊆ G` of cardinality at least `2` with at most one uniquely represented product in
`A * B` (`⊤` if no such pair exists). -/
noncomputable def mUnit (G : Type*) [Mul G] : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A B : Finset G, 2 ≤ A.card ∧ 2 ≤ B.card ∧
    uniqueProdCount A B ≤ 1 ∧ ((A.card + B.card : ℕ) : ℕ∞) = n }

/-- The minimal total support `|supp u| + |supp u⁻¹|` of a nontrivial unit `u` in
`MonoidAlgebra R G` (`⊤` if `R[G]` has only trivial units). -/
noncomputable def unitSupport (R G : Type*) [Semiring R] [Group G] : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ u : (MonoidAlgebra R G)ˣ,
    2 ≤ (u : MonoidAlgebra R G).coeff.support.card ∧
    (((u : MonoidAlgebra R G).coeff.support.card +
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support.card : ℕ) : ℕ∞)
      = n }

/-- Any pair `(A, B)` of sets of size at least `2` with at most one unique product upper-bounds
`mUnit G` by `A.card + B.card`. -/
theorem mUnit_le {G : Type*} [Mul G] {A B : Finset G} (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (huniq : uniqueProdCount A B ≤ 1) : mUnit G ≤ ((A.card + B.card : ℕ) : ℕ∞) :=
  sInf_le ⟨A, B, hA, hB, huniq, rfl⟩

/-- `mUnit G` is finite if and only if there exist finite subsets `A, B ⊆ G` of size at least `2`
with at most one uniquely represented product in `A * B`. -/
theorem mUnit_ne_top_iff {G : Type*} [Mul G] :
    mUnit G ≠ ⊤ ↔
      ∃ A B : Finset G, 2 ≤ A.card ∧ 2 ≤ B.card ∧ uniqueProdCount A B ≤ 1 := by
  constructor
  · intro hne
    by_contra hempty
    push Not at hempty
    apply hne
    have hS : { n : ℕ∞ | ∃ A B : Finset G, 2 ≤ A.card ∧ 2 ≤ B.card ∧
        uniqueProdCount A B ≤ 1 ∧ ((A.card + B.card : ℕ) : ℕ∞) = n } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A B hA hB huniq _
      exact (hempty A B hA hB).not_ge huniq
    rw [mUnit, hS, sInf_empty]
  · rintro ⟨A, B, hA, hB, huniq⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (mUnit_le hA hB huniq)

/-- Any nontrivial unit `u` in `MonoidAlgebra R G` upper-bounds `unitSupport R G` by
`|supp u| + |supp u⁻¹|`. -/
theorem unitSupport_le {R G : Type*} [Semiring R] [Group G] (u : (MonoidAlgebra R G)ˣ)
    (hu : 2 ≤ (u : MonoidAlgebra R G).coeff.support.card) :
    unitSupport R G ≤ (((u : MonoidAlgebra R G).coeff.support.card +
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support.card : ℕ) : ℕ∞) :=
  sInf_le ⟨u, hu, rfl⟩

/-- Over a nontrivial semiring, `R[G]` has only trivial units if and only if
`unitSupport R G = ⊤`. -/
theorem hasTrivialUnits_iff_unitSupport_eq_top {R G : Type*} [Semiring R] [Nontrivial R]
    [Group G] : HasTrivialUnits R G ↔ unitSupport R G = ⊤ := by
  rw [hasTrivialUnits_iff_support_card_eq_one]
  constructor
  · intro h
    have hS : { n : ℕ∞ | ∃ u : (MonoidAlgebra R G)ˣ,
        2 ≤ (u : MonoidAlgebra R G).coeff.support.card ∧
        (((u : MonoidAlgebra R G).coeff.support.card +
          ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support.card : ℕ) : ℕ∞)
          = n } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu _
      have := h u
      omega
    rw [unitSupport, hS, sInf_empty]
  · intro htop u
    have hne0 : (u : MonoidAlgebra R G) ≠ 0 := u.ne_zero
    have hpos : 0 < (u : MonoidAlgebra R G).coeff.support.card :=
      card_pos.mpr <| Finsupp.support_nonempty_iff.mpr fun h0 ↦
        hne0 (coeff_injective (h0.trans coeff_zero.symm))
    have hnot2 : ¬ 2 ≤ (u : MonoidAlgebra R G).coeff.support.card := by
      intro h2
      have hle := unitSupport_le u h2
      rw [htop] at hle
      exact ENat.natCast_ne_top _ (top_unique hle)
    omega

/-- In any group, the unit-defect collision number is bounded above by `m2 G 2`. -/
theorem mUnit_le_m2_two (G : Type*) [Group G] : mUnit G ≤ m2 G 2 := by
  classical
  refine sInf_le_sInf ?_
  rintro n ⟨A, B, hAB, rfl⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hmult⟩ := hAB
  have h2 : 2 ≤ repCount A B (a * b) := hmult (a * b) (mul_mem_mul ha hb)
  rw [repCount_eq_card_filter] at h2
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
  rw [mem_filter, mem_product] at hp hq
  have hne1 : p.1 ≠ q.1 := by
    intro heq
    apply hpq
    refine Prod.ext heq ?_
    exact mul_left_cancel (by rw [hp.2, ← hq.2, heq] : p.1 * p.2 = p.1 * q.2)
  have hne2 : p.2 ≠ q.2 := by
    intro heq
    apply hpq
    refine Prod.ext ?_ heq
    exact mul_right_cancel (by rw [hp.2, ← hq.2, heq] : p.1 * p.2 = q.1 * p.2)
  have hA2 : 2 ≤ A.card := one_lt_card.mpr ⟨p.1, hp.1.1, q.1, hq.1.1, hne1⟩
  have hB2 : 2 ≤ B.card := one_lt_card.mpr ⟨p.2, hp.1.2, q.2, hq.1.2, hne2⟩
  have huniq0 : uniqueProdCount A B = 0 :=
    HasMinMult.uniqueProdCount_eq_zero le_rfl ⟨⟨a, ha⟩, ⟨b, hb⟩, hmult⟩
  exact ⟨A, B, hA2, hB2, by omega, rfl⟩

/-- A group has `UniqueProds` if and only if its unit-defect collision number is `⊤`. -/
theorem uniqueProds_iff_mUnit_eq_top {G : Type*} [Group G] :
    UniqueProds G ↔ mUnit G = ⊤ := by
  classical
  constructor
  · intro hup
    have h2 : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
    by_contra hne
    obtain ⟨A, B, hA, hB, huniq⟩ := mUnit_ne_top_iff.mp hne
    have hbig : 1 < A.card * B.card := by
      rw [Nat.one_lt_mul_iff]
      exact ⟨by omega, by omega, Or.inl (by omega)⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hu₁, hu₂⟩ := h2.uniqueMul_of_one_lt_card hbig
    obtain ⟨ha₁, hb₁⟩ := mem_product.mp hp₁
    obtain ⟨ha₂, hb₂⟩ := mem_product.mp hp₂
    have hprod_ne : p₁.1 * p₁.2 ≠ p₂.1 * p₂.2 := fun heq ↦ by
      obtain ⟨h1, h2⟩ := hu₁ ha₂ hb₂ heq.symm
      exact hpne (Prod.ext h1.symm h2.symm)
    have hmem₁ : p₁.1 * p₁.2 ∈ (A * B).filter fun g ↦ repCount A B g = 1 :=
      mem_filter.mpr ⟨mul_mem_mul ha₁ hb₁, repCount_eq_one_of_uniqueMul ha₁ hb₁ hu₁⟩
    have hmem₂ : p₂.1 * p₂.2 ∈ (A * B).filter fun g ↦ repCount A B g = 1 :=
      mem_filter.mpr ⟨mul_mem_mul ha₂ hb₂, repCount_eq_one_of_uniqueMul ha₂ hb₂ hu₂⟩
    have hge2 : 2 ≤ uniqueProdCount A B :=
      one_lt_card.mpr ⟨p₁.1 * p₁.2, hmem₁, p₂.1 * p₂.2, hmem₂, hprod_ne⟩
    omega
  · intro htop
    by_contra hnu
    obtain ⟨A, B, hAB⟩ := exists_hasMinMult_two_of_not_uniqueProds hnu
    have hle : mUnit G ≤ m2 G 2 := mUnit_le_m2_two G
    rw [htop] at hle
    exact (m2_ne_top_iff.mpr ⟨A, B, hAB⟩) (top_unique hle)

/-- **Unit-defect collision bound**: over every nontrivial semiring `R` without zero divisors, the
unit-defect collision number lower-bounds the minimal total support of every nontrivial unit pair
in `MonoidAlgebra R G`. -/
theorem mUnit_le_unitSupport (R G : Type*) [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G] : mUnit G ≤ unitSupport R G := by
  classical
  refine sInf_le_sInf ?_
  rintro n ⟨u, hA2, rfl⟩
  let α : MonoidAlgebra R G := u
  let β : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  let A : Finset G := α.coeff.support
  let B : Finset G := β.coeff.support
  have hαβ : α * β = 1 := u.mul_inv
  -- Every uniquely represented product in `A * B` survives with nonzero coefficient in
  -- `α * β = 1`, so it must equal `1`.
  have hrep1 : ∀ g : G, repCount A B g = 1 → g = 1 := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl, huniq⟩ := repCount_eq_one_iff.mp hg
    have hcoeff : (α * β).coeff (a * b) = α.coeff a * β.coeff b :=
      coeff_mul_mul_of_uniqueMul huniq
    have hnz : (α * β).coeff (a * b) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    rw [hαβ, one_def, coeff_single] at hnz
    by_contra hne
    simp [Ne.symm hne] at hnz
  -- The inverse `β` also has support of cardinality at least `2`.
  have hB2 : 2 ≤ B.card := by
    by_contra hlt
    have hle1 : B.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hβ0 : β = 0 :=
        coeff_injective ((Finsupp.support_eq_empty.mp (card_eq_zero.mp h0)).trans coeff_zero.symm)
      rw [hβ0, mul_zero] at hαβ
      exact zero_ne_one hαβ
    · obtain ⟨b, hb⟩ := card_eq_one.mp h1
      have hAsub : A ⊆ {b⁻¹} := by
        intro a ha
        have huniq : UniqueMul A B a b := by
          intro x y _ hy hxy
          have hyb : y = b := mem_singleton.mp (hb ▸ hy)
          subst hyb
          exact ⟨mul_right_cancel hxy, rfl⟩
        have hbmem : b ∈ B := by rw [hb]; exact mem_singleton_self b
        have hg1 : a * b = 1 := hrep1 (a * b) (repCount_eq_one_of_uniqueMul ha hbmem huniq)
        exact mem_singleton.mpr (eq_inv_of_mul_eq_one_left hg1)
      have hAle : A.card ≤ 1 := (card_le_card hAsub).trans (by simp)
      have hA2' : 2 ≤ A.card := hA2
      omega
  have huniq : uniqueProdCount A B ≤ 1 := by
    unfold uniqueProdCount
    have hsub : (A * B).filter (fun g ↦ repCount A B g = 1) ⊆ {1} := by
      intro g hg
      exact mem_singleton.mpr (hrep1 g (mem_filter.mp hg).2)
    exact (card_le_card hsub).trans (by simp)
  exact ⟨A, B, hA2, hB2, huniq, rfl⟩

end Collision
