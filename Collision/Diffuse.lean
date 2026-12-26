module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.Group.Units.Equiv

import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Data.Finset.Max

/-!
# Diffuse groups, extremal points, and ravels

This file defines extremal points of finite subsets of a group, ravels, diffuse groups in the sense
of Bowditch and Kionke–Raimbault, and left-orderable groups.

## Main definitions

* `Collision.IsExtremal A a`: `a ∈ A` is extremal in `A` if for every `g ≠ 1`, at least one of
  `g * a` or `g⁻¹ * a` does not lie in `A`.
* `Collision.IsRavel A`: `A` is a nonempty finite subset with no extremal point.
* `Collision.Diffuse G`: typeclass asserting that every nonempty finite subset of `G` has an
  extremal point.
* `Collision.IsLeftOrderable G`: `G` admits a `LinearOrder` satisfying `MulLeftStrictMono`.

## Main results

* `Collision.diffuse_iff_forall_not_isRavel`: a group is diffuse if and only if it contains no
  ravel.
* `Collision.Diffuse.exists_two_isExtremal`: in a diffuse group, every finite subset of
  cardinality at least `2` has at least two distinct extremal points (Bowditch / Linnell–Witte
  Morris).
* `Collision.Diffuse.of_injective` and `Collision.Diffuse.instSubgroup`: diffuseness passes to
  subgroups and injective homomorphisms.
* `Collision.Diffuse.toIsMulTorsionFree`: every diffuse group is torsion-free.
* `Collision.Diffuse.of_mulLeftStrictMono` and `Collision.IsLeftOrderable.diffuse`: every
  left-orderable group is diffuse.
* `Collision.Diffuse.toUniqueProds`: every diffuse group has the unique product property
  (`UniqueProds`).

## References

* B. H. Bowditch, *A variation on the unique product property*, J. London Math. Soc. 62 (2000),
  813–826.
* S. Kionke and J. Raimbault, *On geometric aspects of diffuse groups*, Doc. Math. 21 (2016),
  873–915.
* P. Linnell and D. Witte Morris, *Amenable groups with a locally invariant order are locally
  indicable*, Groups Geom. Dyn. 8 (2014), 467–478.
-/

@[expose] public section

namespace Collision

open Finset

variable {G H : Type*} [Group G] [Group H]

/-! ### Extremal points -/

/-- An element `a ∈ A` is *extremal* in a finite subset `A` of a group `G` if for every `g ≠ 1`,
at least one of `g * a` or `g⁻¹ * a` does not belong to `A`. -/
def IsExtremal (A : Finset G) (a : G) : Prop :=
  a ∈ A ∧ ∀ g : G, g ≠ 1 → g * a ∉ A ∨ g⁻¹ * a ∉ A

namespace IsExtremal

variable {A B : Finset G} {a : G}

/-- An extremal point of `A` belongs to `A`. -/
theorem mem (h : IsExtremal A a) : a ∈ A :=
  h.1

/-- If `a` is extremal in `A` and both `g * a` and `g⁻¹ * a` lie in `A`, then `g = 1`. -/
theorem eq_one_of_mul_mem (h : IsExtremal A a) {g : G}
    (h₁ : g * a ∈ A) (h₂ : g⁻¹ * a ∈ A) : g = 1 := by
  by_contra hg
  exact (h.2 g hg).elim (fun hn ↦ hn h₁) (fun hn ↦ hn h₂)

/-- An extremal point of a larger set `B` that lies in `A ⊆ B` is extremal in `A`. -/
theorem mono (hAB : A ⊆ B) (ha : a ∈ A) (h : IsExtremal B a) : IsExtremal A a :=
  ⟨ha, fun g hg ↦ (h.2 g hg).imp (mt fun hm ↦ hAB hm) (mt fun hm ↦ hAB hm)⟩

end IsExtremal

/-- Equivalent characterization of `IsExtremal`: `a ∈ A` and any element `g` translating `a` into
`A` in both directions must be `1`. -/
theorem isExtremal_iff {A : Finset G} {a : G} :
    IsExtremal A a ↔ a ∈ A ∧ ∀ g : G, g * a ∈ A → g⁻¹ * a ∈ A → g = 1 := by
  refine ⟨fun h ↦ ⟨h.1, fun _ h₁ h₂ ↦ h.eq_one_of_mul_mem h₁ h₂⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, fun g hg ↦ ?_⟩⟩
  by_contra hboth
  push Not at hboth
  exact hg (h g hboth.1 hboth.2)

/-- No element is extremal in the empty finset. -/
@[simp]
theorem not_isExtremal_empty (a : G) : ¬ IsExtremal (∅ : Finset G) a :=
  fun h ↦ notMem_empty a h.1

/-- The unique extremal point of a singleton finset `{a}` is `a` itself. -/
@[simp]
theorem isExtremal_singleton {a b : G} : IsExtremal ({a} : Finset G) b ↔ b = a := by
  rw [isExtremal_iff]
  constructor
  · rintro ⟨hb, -⟩
    exact mem_singleton.mp hb
  · rintro rfl
    refine ⟨mem_singleton_self b, fun g h₁ _ ↦ ?_⟩
    have hga : g * b = b := mem_singleton.mp h₁
    exact mul_right_cancel (hga.trans (one_mul b).symm)

/-- Extremality is preserved and reflected by injective group homomorphisms. -/
theorem isExtremal_map_iff (f : H →* G) (hf : Function.Injective f) {A : Finset H} {a : H} :
    IsExtremal (A.map ⟨f, hf⟩) (f a) ↔ IsExtremal A a := by
  simp only [isExtremal_iff]
  have hmem (x : H) : f x ∈ A.map ⟨f, hf⟩ ↔ x ∈ A := mem_map' ⟨f, hf⟩
  constructor
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mp ha, fun x h₁ h₂ ↦ hf ?_⟩
    rw [map_one]
    apply hex (f x)
    · rw [← map_mul]; exact (hmem (x * a)).mpr h₁
    · rw [← map_inv, ← map_mul]; exact (hmem (x⁻¹ * a)).mpr h₂
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mpr ha, fun g h₁ h₂ ↦ ?_⟩
    obtain ⟨x, hx, hfx⟩ := mem_map.mp h₁
    change f x = g * f a at hfx
    have hg : g = f (x * a⁻¹) := by
      rw [map_mul, map_inv, hfx]
      exact (mul_inv_cancel_right g (f a)).symm
    have h₁' : x * a⁻¹ * a ∈ A := by
      simpa [mul_assoc] using hx
    have h₂' : (x * a⁻¹)⁻¹ * a ∈ A := by
      have : f ((x * a⁻¹)⁻¹ * a) ∈ A.map ⟨f, hf⟩ := by
        rw [map_mul, map_inv, ← hg]
        exact h₂
      exact (hmem _).mp this
    have hx1 : x * a⁻¹ = 1 := hex (x * a⁻¹) h₁' h₂'
    rw [hg, hx1, map_one]

/-- Extremality is invariant under right translation. -/
theorem isExtremal_map_mulRight {A : Finset G} {a : G} (c : G) :
    IsExtremal (A.map (Equiv.mulRight c).toEmbedding) (a * c) ↔ IsExtremal A a := by
  simp only [isExtremal_iff]
  have hmem (x : G) : x * c ∈ A.map (Equiv.mulRight c).toEmbedding ↔ x ∈ A :=
    mem_map' (Equiv.mulRight c).toEmbedding
  constructor
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mp ha, fun g h₁ h₂ ↦ hex g ?_ ?_⟩
    · rw [← mul_assoc]; exact (hmem (g * a)).mpr h₁
    · rw [← mul_assoc]; exact (hmem (g⁻¹ * a)).mpr h₂
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mpr ha, fun g h₁ h₂ ↦ hex g ?_ ?_⟩
    · rw [← mul_assoc] at h₁; exact (hmem (g * a)).mp h₁
    · rw [← mul_assoc] at h₂; exact (hmem (g⁻¹ * a)).mp h₂

/-- Extremality is invariant under left translation. -/
theorem isExtremal_map_mulLeft {A : Finset G} {a : G} (c : G) :
    IsExtremal (A.map (Equiv.mulLeft c).toEmbedding) (c * a) ↔ IsExtremal A a := by
  simp only [isExtremal_iff]
  have hmem (x : G) : c * x ∈ A.map (Equiv.mulLeft c).toEmbedding ↔ x ∈ A :=
    mem_map' (Equiv.mulLeft c).toEmbedding
  constructor
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mp ha, fun g h₁ h₂ ↦ ?_⟩
    have hconj : c * g * c⁻¹ = 1 := by
      apply hex (c * g * c⁻¹)
      · have : c * g * c⁻¹ * (c * a) = c * (g * a) := by
          rw [mul_assoc, inv_mul_cancel_left, mul_assoc]
        rw [this]
        exact (hmem (g * a)).mpr h₁
      · have : (c * g * c⁻¹)⁻¹ * (c * a) = c * (g⁻¹ * a) := by
          simp [mul_assoc]
        rw [this]
        exact (hmem (g⁻¹ * a)).mpr h₂
    have : c * g = c := mul_inv_eq_one.mp hconj
    exact mul_left_cancel (this.trans (mul_one c).symm)
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mpr ha, fun g h₁ h₂ ↦ ?_⟩
    have hconj : c⁻¹ * g * c = 1 := by
      apply hex (c⁻¹ * g * c)
      · have : c * (c⁻¹ * g * c * a) = g * (c * a) := by
          simp [mul_assoc]
        exact (hmem _).mp (this.symm ▸ h₁)
      · have : c * ((c⁻¹ * g * c)⁻¹ * a) = g⁻¹ * (c * a) := by
          simp [mul_assoc]
        exact (hmem _).mp (this.symm ▸ h₂)
    have : c⁻¹ * g = c⁻¹ := mul_eq_one_iff_eq_inv.mp hconj
    exact mul_left_cancel (this.trans (mul_one c⁻¹).symm)

/-- Extremality is invariant under inversion `x ↦ x⁻¹`. -/
theorem isExtremal_map_inv {A : Finset G} {a : G} :
    IsExtremal (A.map (Equiv.inv G).toEmbedding) a⁻¹ ↔ IsExtremal A a := by
  simp only [isExtremal_iff]
  have hmem (x : G) : x⁻¹ ∈ A.map (Equiv.inv G).toEmbedding ↔ x ∈ A :=
    mem_map' (Equiv.inv G).toEmbedding
  constructor
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mp ha, fun g h₁ h₂ ↦ ?_⟩
    have hconj : a⁻¹ * g * a = 1 := by
      apply hex (a⁻¹ * g * a)
      · have : a⁻¹ * g * a * a⁻¹ = (g⁻¹ * a)⁻¹ := by
          simp [mul_assoc]
        rw [this]
        exact (hmem _).mpr h₂
      · have : (a⁻¹ * g * a)⁻¹ * a⁻¹ = (g * a)⁻¹ := by
          simp [mul_assoc]
        rw [this]
        exact (hmem _).mpr h₁
    have : a⁻¹ * g = a⁻¹ := mul_eq_one_iff_eq_inv.mp hconj
    exact mul_left_cancel (this.trans (mul_one a⁻¹).symm)
  · rintro ⟨ha, hex⟩
    refine ⟨(hmem a).mpr ha, fun g h₁ h₂ ↦ ?_⟩
    have hconj : a * g * a⁻¹ = 1 := by
      apply hex (a * g * a⁻¹)
      · have : (a * g * a⁻¹ * a)⁻¹ = g⁻¹ * a⁻¹ := by
          simp [mul_assoc]
        exact (hmem _).mp (this.symm ▸ h₂)
      · have : ((a * g * a⁻¹)⁻¹ * a)⁻¹ = g * a⁻¹ := by
          simp [mul_assoc]
        exact (hmem _).mp (this.symm ▸ h₁)
    have : a * g = a := mul_inv_eq_one.mp hconj
    exact mul_left_cancel (this.trans (mul_one a).symm)

/-! ### Ravels -/

/-- A finite subset `A` of a group `G` is a *ravel* if it is nonempty and has no extremal point:
every `a ∈ A` admits some `g ≠ 1` with both `g * a ∈ A` and `g⁻¹ * a ∈ A`. -/
def IsRavel (A : Finset G) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, ∃ g : G, g ≠ 1 ∧ g * a ∈ A ∧ g⁻¹ * a ∈ A

namespace IsRavel

variable {A : Finset G}

/-- Every ravel is nonempty. -/
theorem nonempty (h : IsRavel A) : A.Nonempty :=
  h.1

/-- Every ravel has cardinality at least `2`. -/
theorem two_le_card (h : IsRavel A) : 2 ≤ A.card := by
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨g, hg, hga, -⟩ := h.2 a ha
  have hne : g * a ≠ a := fun heq ↦ hg (mul_right_cancel (heq.trans (one_mul a).symm))
  exact one_lt_card.mpr ⟨g * a, hga, a, ha, hne⟩

end IsRavel

/-- A finite subset is a ravel if and only if it is nonempty and has no extremal point. -/
theorem isRavel_iff_no_isExtremal {A : Finset G} :
    IsRavel A ↔ A.Nonempty ∧ ∀ a, ¬ IsExtremal A a := by
  constructor
  · rintro ⟨hne, hr⟩
    refine ⟨hne, fun a hex ↦ ?_⟩
    obtain ⟨g, hg, h₁, h₂⟩ := hr a hex.1
    exact hg (hex.eq_one_of_mul_mem h₁ h₂)
  · rintro ⟨hne, hno⟩
    refine ⟨hne, fun a ha ↦ ?_⟩
    have hna : ¬ IsExtremal A a := hno a
    rw [isExtremal_iff] at hna
    push Not at hna
    obtain ⟨g, h₁, h₂, hg⟩ := hna ha
    exact ⟨g, hg, h₁, h₂⟩

/-- The empty finset is not a ravel. -/
@[simp]
theorem not_isRavel_empty : ¬ IsRavel (∅ : Finset G) :=
  fun h ↦ not_nonempty_empty h.1

/-- No singleton finset is a ravel. -/
@[simp]
theorem not_isRavel_singleton (a : G) : ¬ IsRavel ({a} : Finset G) := by
  intro h
  have h2 := h.two_le_card
  simp at h2

/-- Ravels are preserved and reflected by injective group homomorphisms. -/
theorem isRavel_map_iff (f : H →* G) (hf : Function.Injective f) {A : Finset H} :
    IsRavel (A.map ⟨f, hf⟩) ↔ IsRavel A := by
  simp only [isRavel_iff_no_isExtremal, map_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ h (f a) ((isExtremal_map_iff f hf).mpr ha),
    fun h b hb ↦ ?_⟩
  obtain ⟨a, -, rfl⟩ := mem_map.mp hb.1
  exact h a ((isExtremal_map_iff f hf).mp hb)

/-! ### Diffuse groups -/

/-- A group `G` is *diffuse* (in the sense of Bowditch and Kionke–Raimbault) if every nonempty
finite subset of `G` contains an extremal point. -/
class Diffuse (G : Type*) [Group G] : Prop where
  /-- Every nonempty finite subset has an extremal point. -/
  exists_isExtremal : ∀ ⦃A : Finset G⦄, A.Nonempty → ∃ a, IsExtremal A a

/-- A group is diffuse if and only if it contains no ravel. -/
theorem diffuse_iff_forall_not_isRavel : Diffuse G ↔ ∀ A : Finset G, ¬ IsRavel A := by
  constructor
  · intro h A hr
    obtain ⟨a, ha⟩ := h.exists_isExtremal hr.1
    exact (isRavel_iff_no_isExtremal.mp hr).2 a ha
  · intro h
    refine ⟨fun A hA ↦ ?_⟩
    by_contra hno
    push Not at hno
    exact h A (isRavel_iff_no_isExtremal.mpr ⟨hA, hno⟩)

namespace Diffuse

/-- In a diffuse group, every finite subset of cardinality at least `2` has at least two distinct
extremal points (Bowditch's strong diffuseness, Linnell–Witte Morris). -/
theorem exists_two_isExtremal [Diffuse G] {A : Finset G} (hA : 2 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ IsExtremal A a ∧ IsExtremal A b := by
  classical
  have hAne : A.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hA)
  obtain ⟨a, ha⟩ := Diffuse.exists_isExtremal hAne
  by_contra hno
  push Not at hno
  have huniq : ∀ b ∈ A, IsExtremal A b → b = a := by
    intro b hb hbe
    by_contra hne
    exact hno a ha.1 b hb (Ne.symm hne) ha hbe
  -- Right-translate `A` so that `1` is its unique extremal point.
  let A' : Finset G := A.map (Equiv.mulRight a⁻¹).toEmbedding
  have h1A' : (1 : G) ∈ A' := by
    have ha' : a * a⁻¹ ∈ A' := (mem_map' (Equiv.mulRight a⁻¹).toEmbedding).mpr ha.1
    simpa [mul_inv_cancel] using ha'
  have hA'card : 2 ≤ A'.card := by simpa [A'] using hA
  have hA'uniq : ∀ x ∈ A', IsExtremal A' x → x = 1 := by
    intro x hx hxe
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
    change b * a⁻¹ = 1
    have hbe : IsExtremal A b := (isExtremal_map_mulRight a⁻¹).mp hxe
    rw [huniq b hb hbe, mul_inv_cancel]
  -- The symmetric union `S = A' ∪ A'⁻¹` has no extremal point, forming a ravel.
  let S : Finset G := A' ∪ A'.map (Equiv.inv G).toEmbedding
  have hSne : S.Nonempty := ⟨1, mem_union_left _ h1A'⟩
  obtain ⟨s, hs⟩ := Diffuse.exists_isExtremal hSne
  rcases mem_union.mp hs.1 with hsA' | hsInv
  · have hs1 : s = 1 := hA'uniq s hsA' (hs.mono subset_union_left hsA')
    subst hs1
    obtain ⟨x, hxA', hxne⟩ := exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hA'card) (1 : G)
    have h₁ : x * 1 ∈ S := by rw [mul_one]; exact mem_union_left _ hxA'
    have h₂ : x⁻¹ * 1 ∈ S := by
      rw [mul_one]
      exact mem_union_right _ ((mem_map' (Equiv.inv G).toEmbedding).mpr hxA')
    exact hxne (hs.eq_one_of_mul_mem h₁ h₂)
  · obtain ⟨x, hxA', rfl⟩ := mem_map.mp hsInv
    change IsExtremal S x⁻¹ at hs
    have hxext : IsExtremal A' x :=
      (isExtremal_map_inv).mp (hs.mono subset_union_right hsInv)
    have hx1 : x = 1 := hA'uniq x hxA' hxext
    subst hx1
    rw [inv_one] at hs
    obtain ⟨y, hyA', hyne⟩ := exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hA'card) (1 : G)
    have h₁ : y * 1 ∈ S := by rw [mul_one]; exact mem_union_left _ hyA'
    have h₂ : y⁻¹ * 1 ∈ S := by
      rw [mul_one]
      exact mem_union_right _ ((mem_map' (Equiv.inv G).toEmbedding).mpr hyA')
    exact hyne (hs.eq_one_of_mul_mem h₁ h₂)

/-- Diffuseness pulls back along injective group homomorphisms. -/
theorem of_injective (f : H →* G) (hf : Function.Injective f) [Diffuse G] : Diffuse H := by
  rw [diffuse_iff_forall_not_isRavel]
  intro A hr
  exact (diffuse_iff_forall_not_isRavel.mp inferInstance) (A.map ⟨f, hf⟩)
    ((isRavel_map_iff f hf).mpr hr)

/-- Every subgroup of a diffuse group is diffuse. -/
instance instSubgroup (K : Subgroup G) [Diffuse G] : Diffuse K :=
  of_injective K.subtype Subtype.val_injective

/-- Diffuseness is preserved by multiplicative equivalences. -/
theorem _root_.MulEquiv.diffuse_iff (e : G ≃* H) : Diffuse G ↔ Diffuse H :=
  ⟨fun _ ↦ of_injective e.symm.toMonoidHom e.symm.injective,
    fun _ ↦ of_injective e.toMonoidHom e.injective⟩

/-- If `Gᵐᵒᵖ` is diffuse, then `G` is diffuse. -/
theorem of_mulOpposite [Diffuse Gᵐᵒᵖ] : Diffuse G :=
  (MulEquiv.inv' G).diffuse_iff.mpr inferInstance

/-- The opposite group of a diffuse group is diffuse. -/
instance [Diffuse G] : Diffuse Gᵐᵒᵖ :=
  (MulEquiv.inv' G).diffuse_iff.mp inferInstance

/-- Every diffuse group is torsion-free. -/
instance (priority := 100) toIsMulTorsionFree [Diffuse G] : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    classical
    let g : G := a * b⁻¹
    have hgn : g ^ n = 1 := by
      have hcomm : Commute a b⁻¹ := hab.inv_right
      rw [hcomm.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hgpow_mod : ∀ m : ℕ, g ^ (m % n) = g ^ m := by
      intro m
      conv_rhs => rw [← Nat.div_add_mod m n]
      rw [pow_add, pow_mul, hgn, one_pow, one_mul]
    have hg1 : g = 1 := by
      by_contra hgne
      -- The finite cyclic orbit `{g ^ k | k < n}` is a ravel witnessed by `g`.
      let A : Finset G := (range n).image fun k ↦ g ^ k
      have hAne : A.Nonempty :=
        ⟨1, mem_image.mpr ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hn), pow_zero g⟩⟩
      have hravel : IsRavel A := by
        refine ⟨hAne, fun x hx ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        refine ⟨g, hgne, ?_, ?_⟩
        · have h1 : g * g ^ k = g ^ ((k + 1) % n) := by
            rw [hgpow_mod, pow_succ']
          rw [h1]
          exact mem_image.mpr ⟨(k + 1) % n, mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)),
            rfl⟩
        · have h2 : g⁻¹ * g ^ k = g ^ ((k + n - 1) % n) := by
            apply mul_left_cancel (a := g)
            rw [mul_inv_cancel_left, hgpow_mod, ← pow_succ']
            have hkn : k + n - 1 + 1 = k + n := by omega
            rw [hkn, pow_add, hgn, mul_one]
          rw [h2]
          exact mem_image.mpr ⟨(k + n - 1) % n,
            mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)), rfl⟩
      exact (diffuse_iff_forall_not_isRavel.mp inferInstance) A hravel
    exact mul_inv_eq_one.mp hg1

/-- Every left-ordered group is diffuse. -/
instance (priority := 100) of_mulLeftStrictMono [LinearOrder G] [MulLeftStrictMono G] :
    Diffuse G where
  exists_isExtremal {A} hA := by
    have hmul_le : ∀ x y z : G, y ≤ z → x * y ≤ x * z := fun x y z hyz ↦ by
      rcases eq_or_lt_of_le hyz with rfl | hlt
      · exact le_rfl
      · exact (mul_lt_mul_right hlt x).le
    obtain ⟨a, ha, hmin⟩ := exists_min_image A (fun x ↦ x⁻¹) hA
    refine ⟨a, isExtremal_iff.mpr ⟨ha, fun g h₁ h₂ ↦ ?_⟩⟩
    have hle₁ : a⁻¹ ≤ (g * a)⁻¹ := hmin (g * a) h₁
    have hle₂ : a⁻¹ ≤ (g⁻¹ * a)⁻¹ := hmin (g⁻¹ * a) h₂
    rw [mul_inv_rev] at hle₁ hle₂
    rw [inv_inv] at hle₂
    have hg₁ : (1 : G) ≤ g⁻¹ := by
      simpa [mul_assoc] using hmul_le a a⁻¹ (a⁻¹ * g⁻¹) hle₁
    have hg₂ : (1 : G) ≤ g := by
      simpa [mul_assoc] using hmul_le a a⁻¹ (a⁻¹ * g) hle₂
    by_contra hgne
    have hlt : (1 : G) < g := lt_of_le_of_ne hg₂ (Ne.symm hgne)
    have hlt' : g⁻¹ < (1 : G) := by
      simpa using mul_lt_mul_right hlt g⁻¹
    exact not_lt_of_ge hg₁ hlt'

/-- Every right-ordered group is diffuse. -/
instance (priority := 100) of_mulRightStrictMono [LinearOrder G] [MulRightStrictMono G] :
    Diffuse G where
  exists_isExtremal {A} hA := by
    obtain ⟨a, ha, hmax⟩ := exists_max_image A id hA
    refine ⟨a, isExtremal_iff.mpr ⟨ha, fun g h₁ h₂ ↦ ?_⟩⟩
    rcases lt_trichotomy g 1 with hlt | rfl | hgt
    · have h1lt : (1 : G) < g⁻¹ := by
        simpa using mul_lt_mul_left hlt g⁻¹
      have : a < g⁻¹ * a := by
        simpa using mul_lt_mul_left h1lt a
      exact (not_lt_of_ge (hmax (g⁻¹ * a) h₂) this).elim
    · rfl
    · have : a < g * a := by
        simpa using mul_lt_mul_left hgt a
      exact (not_lt_of_ge (hmax (g * a) h₁) this).elim

/-- Every diffuse group has the unique product property (`UniqueProds`). -/
instance (priority := 100) toUniqueProds [Diffuse G] : UniqueProds G where
  uniqueMul_of_nonempty {A B} hA hB := by
    classical
    let P : Finset G := (A ×ˢ B).image fun p ↦ p.1 * p.2
    have hPne : P.Nonempty := (hA.product hB).image _
    obtain ⟨p, hp⟩ := Diffuse.exists_isExtremal hPne
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hp.1
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    refine ⟨a, ha, b, hb, fun x y hx hy hxy ↦ ?_⟩
    have hmemP {u v : G} (hu : u ∈ A) (hv : v ∈ B) : u * v ∈ P :=
      mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
    have h₁ : (x * a⁻¹) * (a * b) ∈ P := by
      simpa [mul_assoc] using hmemP hx hb
    have h₂ : (x * a⁻¹)⁻¹ * (a * b) ∈ P := by
      have : (x * a⁻¹)⁻¹ * (a * b) = a * y := by
        rw [← hxy, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rw [this]
      exact hmemP ha hy
    have hxa : x = a := mul_inv_eq_one.mp (hp.eq_one_of_mul_mem h₁ h₂)
    subst hxa
    exact ⟨rfl, mul_left_cancel hxy⟩

end Diffuse

/-! ### Left-orderable groups -/

/-- A group `G` is *left-orderable* if it admits a linear order preserved by left multiplication. -/
def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, MulLeftStrictMono G

namespace IsLeftOrderable

/-- Any group equipped with a left-invariant linear order is left-orderable. -/
theorem of_mulLeftStrictMono [LinearOrder G] [MulLeftStrictMono G] : IsLeftOrderable G :=
  ⟨inferInstance, inferInstance⟩

/-- Left-orderability pulls back along injective group homomorphisms. -/
theorem of_injective (f : H →* G) (hf : Function.Injective f) (h : IsLeftOrderable G) :
    IsLeftOrderable H := by
  obtain ⟨instLO, instMono⟩ := h
  let _ : LinearOrder H := LinearOrder.lift' f hf
  refine ⟨inferInstance, ⟨fun a b c hbc ↦ ?_⟩⟩
  change f (a * b) < f (a * c)
  rw [map_mul, map_mul]
  exact mul_lt_mul_right (α := G) (show f b < f c from hbc) (f a)

/-- Every subgroup of a left-orderable group is left-orderable. -/
theorem subgroup (K : Subgroup G) (h : IsLeftOrderable G) : IsLeftOrderable K :=
  of_injective K.subtype Subtype.val_injective h

/-- Every left-orderable group is diffuse. -/
theorem diffuse (h : IsLeftOrderable G) : Diffuse G := by
  obtain ⟨_, _⟩ := h
  infer_instance

end IsLeftOrderable

end Collision
