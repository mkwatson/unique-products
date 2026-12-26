module

public import Collision
public import Order.TwoSided.Statement

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The Strojnowski two-sided collapse barrier and torsion-free lower bound

This file proves the Strojnowski collapse barrier and torsion-free lower bound on the definitions of `Order.TwoSided.Statement`:

* `TwoSided.Proved.mUnit_le_mUnit2`, `TwoSided.Proved.mUnit2_le_unitSupport`, and
  `TwoSided.Proved.hasTrivialUnits_of_hasTwoSidedUP`: comparison between `Collision.mUnit`,
  `TwoSided.mUnit2`, and `Collision.unitSupport`.
* `TwoSided.Proved.isTwoSidedUnitSupport_equalFactor` and
  `TwoSided.Proved.isTwoSidedUnitSupport_diffSet`: the two universal explicit lifts from any
  non-UP pair `(A, B)` with `HasMinMult A B 2` to a two-sided unit support.
* `TwoSided.Proved.hasTwoSidedUP_iff_uniqueProds`,
  `TwoSided.Proved.mUnit2_eq_top_iff_uniqueProds`, and
  `TwoSided.Proved.two_mul_mUnit2_le_m2_two_sq`: the Strojnowski collapse barrier and universal
  quadratic bridge `2 * mUnit2 G ≤ (m2 G 2) ^ 2`.
* `TwoSided.Proved.six_le_mUnit_of_torsionFree`: universal lower bound `6 ≤ Collision.mUnit G`
  for every torsion-free group `G`.
-/

@[expose] public section

namespace TwoSided.Proved

open Collision Finset MonoidAlgebra
open scoped Pointwise

universe u v

/-! ### Representation counts under inversion -/

section InvSymmetry

variable {G : Type u} [Group G]

open scoped Classical in
private lemma inv_mem_of_mem_inv {A : Finset G} {x : G} (hx : x ∈ A⁻¹) : x⁻¹ ∈ A := by
  rcases mem_inv.mp hx with ⟨a, ha, rfl⟩
  simpa using ha

open scoped Classical in
/-- Inversion `(a, b) ↦ (b⁻¹, a⁻¹)` identifies the `g`-representations in `A × B` with the
`g⁻¹`-representations in `B⁻¹ × A⁻¹`. -/
lemma repCount_inv (A B : Finset G) (g : G) :
    Collision.repCount B⁻¹ A⁻¹ g⁻¹ = Collision.repCount A B g := by
  rw [repCount_eq_card_filter, repCount_eq_card_filter]
  refine card_bij (fun p _ ↦ (p.2⁻¹, p.1⁻¹)) ?_ ?_ ?_
  · rintro ⟨b, a⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨inv_mem_of_mem_inv hp.1.2, inv_mem_of_mem_inv hp.1.1⟩, ?_⟩
    have hinv := congrArg Inv.inv hp.2
    simpa [mul_inv_rev] using hinv
  · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    exact Prod.ext (inv_injective heq.2) (inv_injective heq.1)
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(b⁻¹, a⁻¹), mem_filter.mpr ⟨mem_product.mpr ⟨mem_inv.mpr ⟨b, hp.1.2, rfl⟩,
      mem_inv.mpr ⟨a, hp.1.1, rfl⟩⟩, by rw [← mul_inv_rev, hp.2]⟩, by simp⟩

open scoped Classical in
/-- Reversing and inverting a product pair preserves `uniqueProdCount`. -/
lemma uniqueProdCount_inv (A B : Finset G) :
    Collision.uniqueProdCount B⁻¹ A⁻¹ = Collision.uniqueProdCount A B := by
  unfold uniqueProdCount
  refine card_bij (fun g _ ↦ g⁻¹) ?_ ?_ ?_
  · intro g hg
    rw [mem_filter] at hg ⊢
    refine ⟨?_, ?_⟩
    · rcases mem_mul.mp hg.1 with ⟨b, hb, a, ha, rfl⟩
      rw [mul_inv_rev]
      exact mul_mem_mul (inv_mem_of_mem_inv ha) (inv_mem_of_mem_inv hb)
    · rw [← repCount_inv, inv_inv]
      exact hg.2
  · intro g₁ _ g₂ _ h
    exact inv_injective h
  · intro g hg
    rw [mem_filter] at hg
    refine ⟨g⁻¹, mem_filter.mpr ⟨?_, ?_⟩, inv_inv g⟩
    · rcases mem_mul.mp hg.1 with ⟨a, ha, b, hb, rfl⟩
      rw [mul_inv_rev]
      exact mul_mem_mul (mem_inv.mpr ⟨b, hb, rfl⟩) (mem_inv.mpr ⟨a, ha, rfl⟩)
    · rw [repCount_inv]
      exact hg.2

end InvSymmetry

/-! ### Basic facts about `mUnit2` and `HasTwoSidedUP` -/

/-- Any two-sided unit support upper-bounds `mUnit2 G` by `|A| + |B|`. -/
lemma mUnit2_le {G : Type u} [Group G] {A B : Finset G} (h : IsTwoSidedUnitSupport A B) :
    mUnit2 G ≤ ((A.card + B.card : ℕ) : ℕ∞) :=
  sInf_le ⟨A, B, h, rfl⟩

/-- `mUnit2 G = ⊤` if and only if `G` satisfies `HasTwoSidedUP`. -/
lemma mUnit2_eq_top_iff_hasTwoSidedUP {G : Type u} [Group G] :
    mUnit2 G = ⊤ ↔ HasTwoSidedUP G := by
  constructor
  · intro htop A B hAB
    have hle := mUnit2_le hAB
    rw [htop] at hle
    exact ENat.natCast_ne_top _ (top_unique hle)
  · intro h
    have hS : { n : ℕ∞ | ∃ A B : Finset G, IsTwoSidedUnitSupport A B ∧
        ((A.card + B.card : ℕ) : ℕ∞) = n } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A B hAB _
      exact h A B hAB
    rw [mUnit2, hS, sInf_empty]

/-- The one-sided unit-defect number lower-bounds the two-sided unit-defect number. -/
theorem mUnit_le_mUnit2 (G : Type u) [Group G] :
    Collision.mUnit G ≤ mUnit2 G := by
  classical
  refine sInf_le_sInf ?_
  rintro n ⟨A, B, ⟨hA, hB, _, hAB, _⟩, rfl⟩
  have huniq : uniqueProdCount A B ≤ 1 := by
    unfold uniqueProdCount
    have hsub : (A * B).filter (fun g ↦ repCount A B g = 1) ⊆ {1} := by
      intro g hg
      rw [mem_filter] at hg
      rw [mem_singleton]
      by_contra hne
      have hge := hAB g hg.1 hne
      omega
    exact (card_le_card hsub).trans (by simp)
  exact ⟨A, B, hA, hB, huniq, rfl⟩

open scoped Classical in
/-- In a group ring without zero divisors, if `α * β = 1` then `1 ∈ supp α * supp β` and every
non-identity product in `supp α * supp β` has representation count at least `2`. -/
lemma mul_eq_one_support_props {R : Type u} {G : Type v}
    [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 1) :
    (1 : G) ∈ α.coeff.support * β.coeff.support ∧
      ∀ g ∈ α.coeff.support * β.coeff.support, g ≠ 1 →
        2 ≤ Collision.repCount α.coeff.support β.coeff.support g := by
  classical
  set A : Finset G := α.coeff.support
  set B : Finset G := β.coeff.support
  have h1mem : (1 : G) ∈ A * B := by
    have h1supp : (1 : G) ∈ (α * β).coeff.support := by
      rw [hαβ, Finsupp.mem_support_iff, one_def, coeff_single, Finsupp.single_eq_same]
      exact one_ne_zero
    exact MonoidAlgebra.support_coeff_mul_subset α β h1supp
  refine ⟨h1mem, fun g hg hne ↦ ?_⟩
  have hpos : 0 < repCount A B g := by
    rcases mem_mul.mp hg with ⟨a, ha, b, hb, rfl⟩
    exact repCount_pos_iff.mpr ⟨a, ha, b, hb, rfl⟩
  have hne1 : repCount A B g ≠ 1 := by
    intro h1
    obtain ⟨a, ha, b, hb, rfl, huniq⟩ := repCount_eq_one_iff.mp h1
    have hcoeff : (α * β).coeff (a * b) = α.coeff a * β.coeff b :=
      coeff_mul_mul_of_uniqueMul huniq
    have hnz : (α * β).coeff (a * b) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    rw [hαβ, one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hnz
    exact hnz rfl
  omega

/-- Over every nontrivial semiring without zero divisors, `mUnit2 G` lower-bounds the minimal
total support of every nontrivial unit pair in `MonoidAlgebra R G`. -/
theorem mUnit2_le_unitSupport
    (R : Type u) (G : Type v) [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G] :
    mUnit2 G ≤ Collision.unitSupport R G := by
  classical
  refine sInf_le_sInf ?_
  rintro n ⟨u, hA2, rfl⟩
  set α : MonoidAlgebra R G := (u : MonoidAlgebra R G)
  set β : MonoidAlgebra R G := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  set A : Finset G := α.coeff.support
  set B : Finset G := β.coeff.support
  have hαβ : α * β = 1 := u.mul_inv
  have hβα : β * α = 1 := u.inv_mul
  obtain ⟨h1AB, hAB⟩ := mul_eq_one_support_props hαβ
  obtain ⟨_, hBA⟩ := mul_eq_one_support_props hβα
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
        have hbmem : b ∈ B := by rw [hb]; exact mem_singleton_self b
        have huniq : UniqueMul A B a b := by
          intro x y _ hy hxy
          have hyb : y = b := mem_singleton.mp (hb ▸ hy)
          subst hyb
          exact ⟨mul_right_cancel hxy, rfl⟩
        have hrep1 : repCount A B (a * b) = 1 := repCount_eq_one_of_uniqueMul ha hbmem huniq
        have hg1 : a * b = 1 := by
          by_contra hne
          have hge : 2 ≤ repCount A B (a * b) := hAB (a * b) (mul_mem_mul ha hbmem) hne
          omega
        exact mem_singleton.mpr (eq_inv_of_mul_eq_one_left hg1)
      have hAle : A.card ≤ 1 := (card_le_card hAsub).trans (by simp)
      omega
  exact ⟨A, B, ⟨hA2, hB2, h1AB, hAB, hBA⟩, rfl⟩

/-- Every group with `HasTwoSidedUP` has only trivial units over every nontrivial semiring
without zero divisors. -/
theorem hasTrivialUnits_of_hasTwoSidedUP
    (R : Type u) (G : Type v) [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    (h : HasTwoSidedUP G) : Collision.HasTrivialUnits R G := by
  rw [Collision.hasTrivialUnits_iff_unitSupport_eq_top]
  have htop : mUnit2 G = ⊤ := mUnit2_eq_top_iff_hasTwoSidedUP.mpr h
  have hle : mUnit2 G ≤ Collision.unitSupport R G := mUnit2_le_unitSupport R G
  rw [htop] at hle
  exact top_unique hle

/-! ### Helper: second representations and cardinality of `HasMinMult A B 2` -/

section MinMultTwo

variable {G : Type u} [Group G]

/-- From `HasMinMult A B 2`, any product `a * b` with `a ∈ A, b ∈ B` admits a second
representation `a' * b' = a * b` with `a' ≠ a` and `b' ≠ b`. -/
lemma exists_second_rep_of_hasMinMult {A B : Finset G} (hAB : Collision.HasMinMult A B 2)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) :
    ∃ a' ∈ A, ∃ b' ∈ B, a' ≠ a ∧ b' ≠ b ∧ a' * b' = a * b := by
  classical
  have h2 : 2 ≤ repCount A B (a * b) := hAB.le_repCount (mul_mem_mul ha hb)
  rw [repCount_eq_card_filter] at h2
  have hmem : (a, b) ∈ (A ×ˢ B).filter fun p ↦ p.1 * p.2 = a * b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩
  obtain ⟨⟨a', b'⟩, hp', hne⟩ := exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two h2) (a, b)
  rw [mem_filter, mem_product] at hp'
  dsimp only at hp'
  have ha' : a' ≠ a := by
    intro heq
    apply hne
    refine Prod.ext heq ?_
    exact mul_left_cancel (by rw [hp'.2, ← heq] : a' * b' = a' * b)
  have hb' : b' ≠ b := by
    intro heq
    apply hne
    refine Prod.ext ?_ heq
    exact mul_right_cancel (by rw [hp'.2, ← heq] : a' * b' = a * b')
  exact ⟨a', hp'.1.1, b', hp'.1.2, ha', hb', hp'.2⟩

/-- Both factors of a `HasMinMult A B 2` pair have cardinality at least `2`. -/
lemma two_le_card_of_hasMinMult {A B : Finset G} (hAB : Collision.HasMinMult A B 2) :
    2 ≤ A.card ∧ 2 ≤ B.card := by
  obtain ⟨a, ha⟩ := hAB.nonempty_left
  obtain ⟨b, hb⟩ := hAB.nonempty_right
  obtain ⟨a', ha', b', hb', hane, hbne, _⟩ := exists_second_rep_of_hasMinMult hAB ha hb
  exact ⟨one_lt_card.mpr ⟨a', ha', a, ha, hane⟩, one_lt_card.mpr ⟨b', hb', b, hb, hbne⟩⟩

end MinMultTwo

/-! ### The Strojnowski two-sided lifts and collapse barrier -/

open scoped Classical in
/-- **Equal-factor Strojnowski lift**: from any non-UP pair `(A, B)` with `HasMinMult A B 2` and
any `a₀ ∈ A`, `b₀ ∈ B`, the product `S = (B • b₀⁻¹) * (a₀⁻¹ • A)` contains `1`, satisfies
`IsTwoSidedUnitSupport S S` with representation count at least `2` on all of `S * S` (including
`1`), and has cardinality at most `A.card * B.card`. -/
theorem isTwoSidedUnitSupport_equalFactor {G : Type u} [Group G]
    {A B : Finset G} (hAB : Collision.HasMinMult A B 2)
    {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) :
    let S : Finset G := (B.image (· * b₀⁻¹)) * (A.image (a₀⁻¹ * ·))
    (1 : G) ∈ S ∧
      IsTwoSidedUnitSupport S S ∧
      (∀ g ∈ S * S, 2 ≤ Collision.repCount S S g) ∧
      S.card ≤ A.card * B.card := by
  dsimp only
  let B' : Finset G := B.image (· * b₀⁻¹)
  let A' : Finset G := A.image (a₀⁻¹ * ·)
  let S : Finset G := B' * A'
  have h1B' : (1 : G) ∈ B' := mem_image.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
  have h1A' : (1 : G) ∈ A' := mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
  have h1S : (1 : G) ∈ S := by
    simpa only [one_mul] using mul_mem_mul h1B' h1A'
  have h1SS : (1 : G) ∈ S * S := by
    simpa only [one_mul] using mul_mem_mul h1S h1S
  have hS_card_le : S.card ≤ A.card * B.card := by
    calc
      S.card ≤ B'.card * A'.card := card_mul_le
      _ ≤ B.card * A.card := Nat.mul_le_mul card_image_le card_image_le
      _ = A.card * B.card := mul_comm _ _
  have hS_card_ge : 2 ≤ S.card := by
    have hA2 : 2 ≤ A.card := (two_le_card_of_hasMinMult hAB).1
    have hA'card : A'.card = A.card :=
      card_image_of_injective A fun x y hxy ↦ mul_left_cancel hxy
    have hA'sub : A' ⊆ S := by
      intro x hx
      simpa only [one_mul] using mul_mem_mul h1B' hx
    exact hA2.trans (hA'card ▸ card_le_card hA'sub)
  -- The middle factor `a₁ * b₂` of a product `x * y ∈ S * S` lies in `A * B` and has a second
  -- representation `a₁' * b₂' = a₁ * b₂`, giving a second representation `x' * y' = x * y`.
  have hmult : ∀ g ∈ S * S, 2 ≤ Collision.repCount S S g := by
    intro g hg
    rcases mem_mul.mp hg with ⟨x, hx, y, hy, rfl⟩
    rcases mem_mul.mp hx with ⟨bx, hbx, ax, hax, rfl⟩
    rcases mem_mul.mp hy with ⟨by', hby', ay, hay, rfl⟩
    rcases mem_image.mp hbx with ⟨b₁, hb₁, rfl⟩
    rcases mem_image.mp hax with ⟨a₁, ha₁, rfl⟩
    rcases mem_image.mp hby' with ⟨b₂, hb₂, rfl⟩
    rcases mem_image.mp hay with ⟨a₂, ha₂, rfl⟩
    obtain ⟨a₁', ha₁', b₂', hb₂', ha_ne, _, hmid⟩ :=
      exists_second_rep_of_hasMinMult hAB ha₁ hb₂
    let x' : G := (b₁ * b₀⁻¹) * (a₀⁻¹ * a₁')
    let y' : G := (b₂' * b₀⁻¹) * (a₀⁻¹ * a₂)
    have hx' : x' ∈ S :=
      mul_mem_mul (mem_image.mpr ⟨b₁, hb₁, rfl⟩) (mem_image.mpr ⟨a₁', ha₁', rfl⟩)
    have hy' : y' ∈ S :=
      mul_mem_mul (mem_image.mpr ⟨b₂', hb₂', rfl⟩) (mem_image.mpr ⟨a₂, ha₂, rfl⟩)
    have hxne : x' ≠ (b₁ * b₀⁻¹) * (a₀⁻¹ * a₁) := by
      intro heq
      exact ha_ne (mul_left_cancel (mul_left_cancel heq))
    have hprod : x' * y' = ((b₁ * b₀⁻¹) * (a₀⁻¹ * a₁)) * ((b₂ * b₀⁻¹) * (a₀⁻¹ * a₂)) := by
      dsimp only [x', y']
      calc
        ((b₁ * b₀⁻¹) * (a₀⁻¹ * a₁')) * ((b₂' * b₀⁻¹) * (a₀⁻¹ * a₂))
            = (b₁ * b₀⁻¹ * a₀⁻¹) * (a₁' * b₂') * (b₀⁻¹ * (a₀⁻¹ * a₂)) := by group
        _ = (b₁ * b₀⁻¹ * a₀⁻¹) * (a₁ * b₂) * (b₀⁻¹ * (a₀⁻¹ * a₂)) := by rw [hmid]
        _ = ((b₁ * b₀⁻¹) * (a₀⁻¹ * a₁)) * ((b₂ * b₀⁻¹) * (a₀⁻¹ * a₂)) := by group
    rw [repCount_eq_card_filter]
    refine one_lt_card.mpr ⟨(x', y'),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx', hy'⟩, hprod⟩,
      ((b₁ * b₀⁻¹) * (a₀⁻¹ * a₁), (b₂ * b₀⁻¹) * (a₀⁻¹ * a₂)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩,
      fun hp ↦ hxne (congrArg Prod.fst hp)⟩
  exact ⟨h1S, ⟨hS_card_ge, hS_card_ge, h1SS, fun g hg _ ↦ hmult g hg, fun h hh _ ↦ hmult h hh⟩,
    hmult, hS_card_le⟩

open scoped Classical in
/-- **Self-inverse difference-set lift**: from any non-UP pair `(A, B)` with `HasMinMult A B 2`,
the self-inverse sets `X = A⁻¹ * A` and `Y = B * B⁻¹` contain `1`, satisfy
`IsTwoSidedUnitSupport X Y` with representation count at least `2` on all of `X * Y` and `Y * X`,
and have identical reversed multiplicity profiles `repCount Y X g = repCount X Y g⁻¹`. -/
theorem isTwoSidedUnitSupport_diffSet {G : Type u} [Group G]
    {A B : Finset G} (hAB : Collision.HasMinMult A B 2) :
    let X : Finset G := A⁻¹ * A
    let Y : Finset G := B * B⁻¹
    X⁻¹ = X ∧ Y⁻¹ = Y ∧
      (1 : G) ∈ X ∧ (1 : G) ∈ Y ∧
      IsTwoSidedUnitSupport X Y ∧
      (∀ g ∈ X * Y, 2 ≤ Collision.repCount X Y g) ∧
      (∀ g : G, Collision.repCount Y X g = Collision.repCount X Y g⁻¹) := by
  dsimp only
  let X : Finset G := A⁻¹ * A
  let Y : Finset G := B * B⁻¹
  have hXinv : X⁻¹ = X := by
    change (A⁻¹ * A)⁻¹ = A⁻¹ * A
    rw [mul_inv_rev, inv_inv]
  have hYinv : Y⁻¹ = Y := by
    change (B * B⁻¹)⁻¹ = B * B⁻¹
    rw [mul_inv_rev, inv_inv]
  obtain ⟨a₀, ha₀⟩ := hAB.nonempty_left
  obtain ⟨b₀, hb₀⟩ := hAB.nonempty_right
  have h1X : (1 : G) ∈ X := by
    simpa only [inv_mul_cancel] using mul_mem_mul (mem_inv.mpr ⟨a₀, ha₀, rfl⟩) ha₀
  have h1Y : (1 : G) ∈ Y := by
    simpa only [mul_inv_cancel] using mul_mem_mul hb₀ (mem_inv.mpr ⟨b₀, hb₀, rfl⟩)
  have h1XY : (1 : G) ∈ X * Y := by
    simpa only [one_mul] using mul_mem_mul h1X h1Y
  have hX2 : 2 ≤ X.card := by
    have hA2 : 2 ≤ A.card := (two_le_card_of_hasMinMult hAB).1
    have hcard : (A.image (a₀⁻¹ * ·)).card = A.card :=
      card_image_of_injective A fun x y hxy ↦ mul_left_cancel hxy
    have hsub : A.image (a₀⁻¹ * ·) ⊆ X := by
      intro x hx
      rcases mem_image.mp hx with ⟨a, ha, rfl⟩
      exact mul_mem_mul (mem_inv.mpr ⟨a₀, ha₀, rfl⟩) ha
    exact hA2.trans (hcard ▸ card_le_card hsub)
  have hY2 : 2 ≤ Y.card := by
    have hB2 : 2 ≤ B.card := (two_le_card_of_hasMinMult hAB).2
    have hcard : (B.image (· * b₀⁻¹)).card = B.card :=
      card_image_of_injective B fun x y hxy ↦ mul_right_cancel hxy
    have hsub : B.image (· * b₀⁻¹) ⊆ Y := by
      intro y hy
      rcases mem_image.mp hy with ⟨b, hb, rfl⟩
      exact mul_mem_mul hb (mem_inv.mpr ⟨b₀, hb₀, rfl⟩)
    exact hB2.trans (hcard ▸ card_le_card hsub)
  -- The middle factor `a₂ * b₁` of `x * y ∈ X * Y` lies in `A * B` and has a second
  -- representation `a₂' * b₁' = a₂ * b₁`.
  have hmultXY : ∀ g ∈ X * Y, 2 ≤ Collision.repCount X Y g := by
    intro g hg
    rcases mem_mul.mp hg with ⟨x, hx, y, hy, rfl⟩
    rcases mem_mul.mp hx with ⟨a₁i, ha₁i, a₂, ha₂, rfl⟩
    rcases mem_mul.mp hy with ⟨b₁, hb₁, b₂i, hb₂i, rfl⟩
    obtain ⟨a₂', ha₂', b₁', hb₁', ha_ne, _, hmid⟩ :=
      exists_second_rep_of_hasMinMult hAB ha₂ hb₁
    let x' : G := a₁i * a₂'
    let y' : G := b₁' * b₂i
    have hx' : x' ∈ X := mul_mem_mul ha₁i ha₂'
    have hy' : y' ∈ Y := mul_mem_mul hb₁' hb₂i
    have hxne : x' ≠ a₁i * a₂ := fun heq ↦ ha_ne (mul_left_cancel heq)
    have hprod : x' * y' = (a₁i * a₂) * (b₁ * b₂i) := by
      dsimp only [x', y']
      calc
        (a₁i * a₂') * (b₁' * b₂i) = a₁i * (a₂' * b₁') * b₂i := by group
        _ = a₁i * (a₂ * b₁) * b₂i := by rw [hmid]
        _ = (a₁i * a₂) * (b₁ * b₂i) := by group
    rw [repCount_eq_card_filter]
    refine one_lt_card.mpr ⟨(x', y'),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx', hy'⟩, hprod⟩,
      (a₁i * a₂, b₁ * b₂i),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩,
      fun hp ↦ hxne (congrArg Prod.fst hp)⟩
  have hsym : ∀ g : G, Collision.repCount Y X g = Collision.repCount X Y g⁻¹ := by
    intro g
    have h := repCount_inv X Y g⁻¹
    rw [hYinv, hXinv, inv_inv] at h
    exact h
  have hmultYX : ∀ h ∈ Y * X, 2 ≤ Collision.repCount Y X h := by
    intro h hh
    rw [hsym h]
    have hhinv : h⁻¹ ∈ X * Y := by
      have : h⁻¹ ∈ (Y * X)⁻¹ := mem_inv.mpr ⟨h, hh, rfl⟩
      rwa [mul_inv_rev, hXinv, hYinv] at this
    exact hmultXY h⁻¹ hhinv
  exact ⟨hXinv, hYinv, h1X, h1Y,
    ⟨hX2, hY2, h1XY, fun g hg _ ↦ hmultXY g hg, fun h hh _ ↦ hmultYX h hh⟩,
    hmultXY, hsym⟩

/-- **Strojnowski Two-Sided Collapse Barrier**: the two-sided unique product property is logically
equivalent to `UniqueProds` for every group `G`. In particular, no non-UP group satisfies
`HasTwoSidedUP`. -/
theorem hasTwoSidedUP_iff_uniqueProds (G : Type u) [Group G] :
    HasTwoSidedUP G ↔ UniqueProds G := by
  constructor
  · intro h
    by_contra hnu
    obtain ⟨A, B, hAB⟩ := Collision.exists_hasMinMult_two_of_not_uniqueProds hnu
    obtain ⟨a₀, ha₀⟩ := hAB.nonempty_left
    obtain ⟨b₀, hb₀⟩ := hAB.nonempty_right
    obtain ⟨_, hS, _, _⟩ := isTwoSidedUnitSupport_equalFactor hAB ha₀ hb₀
    exact h _ _ hS
  · intro hup
    rw [← mUnit2_eq_top_iff_hasTwoSidedUP]
    have hm : Collision.mUnit G = ⊤ := Collision.uniqueProds_iff_mUnit_eq_top.mp hup
    have hle : Collision.mUnit G ≤ mUnit2 G := mUnit_le_mUnit2 G
    rw [hm] at hle
    exact top_unique hle

/-- The two-sided unit-defect number is infinite if and only if `G` has `UniqueProds`. -/
theorem mUnit2_eq_top_iff_uniqueProds (G : Type u) [Group G] :
    mUnit2 G = ⊤ ↔ UniqueProds G :=
  mUnit2_eq_top_iff_hasTwoSidedUP.trans (hasTwoSidedUP_iff_uniqueProds G)

/-- When `m2 G k ≠ ⊤`, the infimum is attained by some finite nonempty pair `(A, B)`. -/
private lemma exists_hasMinMult_eq_m2 {G : Type u} [Group G] {k : ℕ}
    (h : Collision.m2 G k ≠ ⊤) :
    ∃ A B : Finset G, Collision.HasMinMult A B k ∧
      ((A.card + B.card : ℕ) : ℕ∞) = Collision.m2 G k := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hn]
  by_contra hno
  push Not at hno
  have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ Collision.m2 G k := by
    refine le_sInf ?_
    rintro _ ⟨A, B, hAB, rfl⟩
    have hle : n ≤ A.card + B.card := by
      have := hn ▸ Collision.m2_le_of_hasMinMult hAB
      exact_mod_cast this
    have hne : A.card + B.card ≠ n := fun heq ↦ hno A B hAB (by exact_mod_cast heq)
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hle hne.symm)
  rw [← hn] at hsucc
  have : n + 1 ≤ n := by exact_mod_cast hsucc
  omega

/-- **Universal quadratic bridge**: for every group `G`, `2 * mUnit2 G ≤ (m2 G 2) ^ 2`. -/
theorem two_mul_mUnit2_le_m2_two_sq (G : Type u) [Group G] :
    2 * mUnit2 G ≤ Collision.m2 G 2 ^ 2 := by
  classical
  by_cases htop : Collision.m2 G 2 = ⊤
  · rw [htop, sq]
    simp
  · obtain ⟨A, B, hAB, hcard⟩ := exists_hasMinMult_eq_m2 htop
    obtain ⟨a₀, ha₀⟩ := hAB.nonempty_left
    obtain ⟨b₀, hb₀⟩ := hAB.nonempty_right
    obtain ⟨_, hS, _, hScard⟩ := isTwoSidedUnitSupport_equalFactor hAB ha₀ hb₀
    set S : Finset G := (B.image (· * b₀⁻¹)) * (A.image (a₀⁻¹ * ·))
    have hScard' : S.card ≤ A.card * B.card := hScard
    have hm2 : mUnit2 G ≤ ((S.card + S.card : ℕ) : ℕ∞) := mUnit2_le hS
    have hnat : 2 * (S.card + S.card) ≤ (A.card + B.card) ^ 2 := by
      have h1 : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
        zify
        nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
      omega
    calc
      2 * mUnit2 G ≤ 2 * ((S.card + S.card : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * (S.card + S.card) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (((A.card + B.card) ^ 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
      _ = ((A.card + B.card : ℕ) : ℕ∞) ^ 2 := by push_cast; rfl
      _ = Collision.m2 G 2 ^ 2 := by rw [hcard]

/-! ### Universal torsion-free lower bound on `mUnit` -/

section TorsionFree

variable {G : Type u} [Group G]

/-- In a torsion-free group, any non-identity element has non-identity positive powers. -/
private lemma pow_ne_one_of_torsionFree (htf : IsMulTorsionFree G) {g : G} (hg : g ≠ 1)
    {n : ℕ} (hn : n ≠ 0) : g ^ n ≠ 1 := by
  intro hpow
  exact hg (htf.eq_of_pow_eq_pow_of_commute hn (Commute.one_right g) (by simpa using hpow))

/-- In a torsion-free group, any finite subset `B` misses some positive power translate `g^k * b₀`
when `g ≠ 1`. -/
private lemma exists_pow_mul_notMem (htf : IsMulTorsionFree G) {g : G} (hg : g ≠ 1)
    (B : Finset G) (b₀ : G) : ∃ k : ℕ, g ^ k * b₀ ∉ B := by
  classical
  by_contra hall
  push Not at hall
  let f : ℕ → G := fun k ↦ g ^ k * b₀
  have hfinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    have hpow : g ^ i = g ^ j := mul_right_cancel hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : g ^ (j - i) = 1 := by
        apply mul_left_cancel (a := g ^ i)
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow]
      exact pow_ne_one_of_torsionFree htf hg (by omega) hdiff
    · have hdiff : g ^ (i - j) = 1 := by
        apply mul_left_cancel (a := g ^ j)
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, ← hpow]
      exact pow_ne_one_of_torsionFree htf hg (by omega) hdiff
  have hsub : (range (B.card + 1)).image f ⊆ B := by
    intro x hx
    rcases mem_image.mp hx with ⟨k, _, rfl⟩
    exact hall k
  have hcard : B.card + 1 ≤ B.card := by
    calc
      B.card + 1 = (range (B.card + 1)).card := (card_range _).symm
      _ = ((range (B.card + 1)).image f).card := (card_image_of_injective _ hfinj).symm
      _ ≤ B.card := card_le_card hsub
  omega

/-- In a torsion-free group, if `|A| = 2` and `B` is nonempty, then `A * B` has at least `2`
uniquely represented products. -/
lemma two_le_uniqueProdCount_of_card_eq_two_left (htf : IsMulTorsionFree G)
    {A B : Finset G} (hA : A.card = 2) (hB : B.Nonempty) :
    2 ≤ Collision.uniqueProdCount A B := by
  classical
  obtain ⟨a₁, a₂, hne, rfl⟩ := card_eq_two.mp hA
  obtain ⟨b₀, hb₀⟩ := hB
  let g : G := a₁⁻¹ * a₂
  have hg : g ≠ 1 := by
    intro h1
    exact hne (inv_mul_eq_one.mp h1)
  have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
  have hex₁ : ∃ k : ℕ, g ^ k * b₀ ∉ B := exists_pow_mul_notMem htf hg B b₀
  have hex₂ : ∃ k : ℕ, (g⁻¹) ^ k * b₀ ∉ B := exists_pow_mul_notMem htf hginv B b₀
  let k₁ : ℕ := Nat.find hex₁
  let k₂ : ℕ := Nat.find hex₂
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have h0' : k₁ = 0 := by omega
    have hspec : g ^ k₁ * b₀ ∉ B := Nat.find_spec hex₁
    rw [h0', pow_zero, one_mul] at hspec
    exact hspec hb₀
  have hk₂_pos : 0 < k₂ := by
    by_contra h0
    have h0' : k₂ = 0 := by omega
    have hspec : (g⁻¹) ^ k₂ * b₀ ∉ B := Nat.find_spec hex₂
    rw [h0', pow_zero, one_mul] at hspec
    exact hspec hb₀
  let m₁ : ℕ := k₁ - 1
  let m₂ : ℕ := k₂ - 1
  have hm₁_succ : m₁ + 1 = k₁ := Nat.sub_add_cancel hk₁_pos
  have hm₂_succ : m₂ + 1 = k₂ := Nat.sub_add_cancel hk₂_pos
  let bTop : G := g ^ m₁ * b₀
  let bBot : G := (g⁻¹) ^ m₂ * b₀
  have hbTop : bTop ∈ B := by
    by_contra hnot
    exact Nat.find_min hex₁ (by omega : m₁ < k₁) hnot
  have hbBot : bBot ∈ B := by
    by_contra hnot
    exact Nat.find_min hex₂ (by omega : m₂ < k₂) hnot
  have hgbTop : g * bTop ∉ B := by
    have hspec : g ^ k₁ * b₀ ∉ B := Nat.find_spec hex₁
    have heq : g * bTop = g ^ k₁ * b₀ := by
      dsimp only [bTop]
      rw [← mul_assoc, ← pow_succ', hm₁_succ]
    rwa [heq]
  have hgibBot : g⁻¹ * bBot ∉ B := by
    have hspec : (g⁻¹) ^ k₂ * b₀ ∉ B := Nat.find_spec hex₂
    have heq : g⁻¹ * bBot = (g⁻¹) ^ k₂ * b₀ := by
      dsimp only [bBot]
      rw [← mul_assoc, ← pow_succ', hm₂_succ]
    rwa [heq]
  have huniqTop : UniqueMul ({a₁, a₂} : Finset G) B a₂ bTop := by
    intro a b ha hb hab
    rcases mem_insert.mp ha with ha1 | ha'
    · exfalso
      rw [ha1] at hab
      have hbg : b = g * bTop := by
        dsimp only [g]
        calc
          b = a₁⁻¹ * (a₁ * b) := by group
          _ = a₁⁻¹ * (a₂ * bTop) := by rw [hab]
          _ = (a₁⁻¹ * a₂) * bTop := by group
      exact hgbTop (hbg ▸ hb)
    · have ha2 : a = a₂ := mem_singleton.mp ha'
      rw [ha2] at hab
      exact ⟨ha2, mul_left_cancel hab⟩
  have huniqBot : UniqueMul ({a₁, a₂} : Finset G) B a₁ bBot := by
    intro a b ha hb hab
    rcases mem_insert.mp ha with ha1 | ha'
    · rw [ha1] at hab
      exact ⟨ha1, mul_left_cancel hab⟩
    · have ha2 : a = a₂ := mem_singleton.mp ha'
      rw [ha2] at hab
      exfalso
      have hbg : b = g⁻¹ * bBot := by
        dsimp only [g]
        calc
          b = a₂⁻¹ * (a₂ * b) := by group
          _ = a₂⁻¹ * (a₁ * bBot) := by rw [hab]
          _ = (a₁⁻¹ * a₂)⁻¹ * bBot := by group
      exact hgibBot (hbg ▸ hb)
  have hprod_ne : a₂ * bTop ≠ a₁ * bBot := by
    intro heq
    have hgb : g * bTop = bBot := by
      dsimp only [g]
      calc
        (a₁⁻¹ * a₂) * bTop = a₁⁻¹ * (a₂ * bTop) := by group
        _ = a₁⁻¹ * (a₁ * bBot) := by rw [heq]
        _ = bBot := by group
    have hpow_eq : g ^ (m₁ + 1) = (g⁻¹) ^ m₂ := by
      apply mul_right_cancel (b := b₀)
      calc
        g ^ (m₁ + 1) * b₀ = g * (g ^ m₁ * b₀) := by rw [pow_succ', mul_assoc]
        _ = g * bTop := rfl
        _ = bBot := hgb
        _ = (g⁻¹) ^ m₂ * b₀ := rfl
    have hpow1 : g ^ (m₁ + 1 + m₂) = 1 := by
      rw [pow_add, hpow_eq, inv_pow, inv_mul_cancel]
    exact pow_ne_one_of_torsionFree htf hg (by omega) hpow1
  have hmem₁ : a₂ * bTop ∈ (({a₁, a₂} : Finset G) * B).filter
      fun x ↦ repCount ({a₁, a₂} : Finset G) B x = 1 :=
    mem_filter.mpr ⟨mul_mem_mul (by simp) hbTop,
      repCount_eq_one_of_uniqueMul (by simp) hbTop huniqTop⟩
  have hmem₂ : a₁ * bBot ∈ (({a₁, a₂} : Finset G) * B).filter
      fun x ↦ repCount ({a₁, a₂} : Finset G) B x = 1 :=
    mem_filter.mpr ⟨mul_mem_mul (by simp) hbBot,
      repCount_eq_one_of_uniqueMul (by simp) hbBot huniqBot⟩
  exact one_lt_card.mpr ⟨a₂ * bTop, hmem₁, a₁ * bBot, hmem₂, hprod_ne⟩

/-- **Universal torsion-free support lower bound**: in every torsion-free group `G`, any pair
`(A, B)` of sets of size at least `2` with at most one unique product satisfies `|A| ≥ 3` and
`|B| ≥ 3`, so `6 ≤ mUnit G` (hence `6 ≤ mUnit2 G ≤ unitSupport R G`). -/
theorem six_le_mUnit_of_torsionFree (G : Type u) [Group G] (htf : IsMulTorsionFree G) :
    6 ≤ Collision.mUnit G := by
  classical
  refine le_sInf ?_
  rintro _ ⟨A, B, hA2, hB2, huniq, rfl⟩
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hA3 : 3 ≤ A.card := by
    by_contra hlt
    have hAeq : A.card = 2 := by omega
    have h2 := two_le_uniqueProdCount_of_card_eq_two_left htf hAeq hBne
    omega
  have hB3 : 3 ≤ B.card := by
    by_contra hlt
    have hBeq : B.card = 2 := by omega
    have hBinv : B⁻¹.card = 2 := by simpa using hBeq
    have hAinv : A⁻¹.Nonempty := by
      obtain ⟨a, ha⟩ := hAne
      exact ⟨a⁻¹, mem_inv.mpr ⟨a, ha, rfl⟩⟩
    have h2 := two_le_uniqueProdCount_of_card_eq_two_left htf hBinv hAinv
    rw [uniqueProdCount_inv] at h2
    omega
  exact_mod_cast (by omega : 6 ≤ A.card + B.card)

end TorsionFree

end TwoSided.Proved
