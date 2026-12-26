module

public import Order.Hyperbolic3.Statement

import Mathlib.Data.Finset.Card

/-!
# Quotient reduction for size-minimal non-unique-product pairs

This module proves Theorem 6 (`minimal_nonUP_quotient`) of `Order.Hyperbolic3.Statement`: for any normal
subgroup `N ◁ G` and any pair `(A, B)` with no unique product minimizing `A.card + B.card`, the
projections `π '' A` and `π '' B` in `G ⧸ N` are either both singletons or form a non-unique-product
pair in `G ⧸ N`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Finset

/-- Key fiber lemma: if `(A, B)` is a size-minimal `NoUniqueProd` pair in `G` and the quotient pair
`(A.image π, B.image π)` admits a unique product `(π a₀, π b₀)`, then both `A.image π` and
`B.image π` are singletons. -/
private lemma minimal_nonUP_fiber_collapse {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)]
    {A B : Finset G} (hAB : NoUniqueProd A B)
    (hmin : ∀ A' B' : Finset G, NoUniqueProd A' B' → A.card + B.card ≤ A'.card + B'.card)
    {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B,
      QuotientGroup.mk' N a * QuotientGroup.mk' N b =
        QuotientGroup.mk' N a₀ * QuotientGroup.mk' N b₀ →
      QuotientGroup.mk' N a = QuotientGroup.mk' N a₀ ∧
        QuotientGroup.mk' N b = QuotientGroup.mk' N b₀) :
    (A.image (QuotientGroup.mk' N)).card = 1 ∧ (B.image (QuotientGroup.mk' N)).card = 1 := by
  let π := QuotientGroup.mk' N
  let A₀ : Finset G := A.filter (fun a => π a = π a₀)
  let B₀ : Finset G := B.filter (fun b => π b = π b₀)
  have hA₀_sub : A₀ ⊆ A := filter_subset _ A
  have hB₀_sub : B₀ ⊆ B := filter_subset _ B
  have hA₀B₀ : NoUniqueProd A₀ B₀ := by
    refine ⟨⟨a₀, mem_filter.mpr ⟨ha₀, rfl⟩⟩, ⟨b₀, mem_filter.mpr ⟨hb₀, rfl⟩⟩, ?_⟩
    intro a ha b hb
    obtain ⟨haA, haπ⟩ := mem_filter.mp ha
    obtain ⟨hbB, hbπ⟩ := mem_filter.mp hb
    obtain ⟨a', ha'A, b', hb'B, hmul, hne⟩ := hAB.2.2 a haA b hbB
    have hπmul : π a' * π b' = π a₀ * π b₀ := by
      rw [← map_mul, hmul, map_mul, haπ, hbπ]
    obtain ⟨ha'π, hb'π⟩ := huniq a' ha'A b' hb'B hπmul
    exact ⟨a', mem_filter.mpr ⟨ha'A, ha'π⟩, b', mem_filter.mpr ⟨hb'B, hb'π⟩, hmul, hne⟩
  have hle : A.card + B.card ≤ A₀.card + B₀.card := hmin A₀ B₀ hA₀B₀
  have hleA : A₀.card ≤ A.card := card_le_card hA₀_sub
  have hleB : B₀.card ≤ B.card := card_le_card hB₀_sub
  have heqA : A₀ = A := eq_of_subset_of_card_le hA₀_sub (by omega)
  have heqB : B₀ = B := eq_of_subset_of_card_le hB₀_sub (by omega)
  have himA : A.image π = {π a₀} := by
    ext x
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← heqA] at ha
      exact (mem_filter.mp ha).2
    · rintro rfl
      exact ⟨a₀, ha₀, rfl⟩
  have himB : B.image π = {π b₀} := by
    ext y
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [← heqB] at hb
      exact (mem_filter.mp hb).2
    · rintro rfl
      exact ⟨b₀, hb₀, rfl⟩
  rw [himA, himB, card_singleton, card_singleton]
  exact ⟨rfl, rfl⟩

/-- **Theorem 6 (Equal-scale and quotient non-UP reduction for minimal non-UP pairs).** -/
theorem minimal_nonUP_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)]
    (A B : Finset G) (hAB : NoUniqueProd A B)
    (hmin : ∀ A' B' : Finset G, NoUniqueProd A' B' → A.card + B.card ≤ A'.card + B'.card) :
    ((A.image (QuotientGroup.mk' N)).card = 1 ↔ (B.image (QuotientGroup.mk' N)).card = 1) ∧
    (1 < (A.image (QuotientGroup.mk' N)).card →
      NoUniqueProd (A.image (QuotientGroup.mk' N)) (B.image (QuotientGroup.mk' N))) := by
  let π := QuotientGroup.mk' N
  obtain ⟨a₀, ha₀⟩ := hAB.1
  obtain ⟨b₀, hb₀⟩ := hAB.2.1
  constructor
  · constructor
    · intro hcardA
      obtain ⟨x, hx⟩ := card_eq_one.mp hcardA
      have ha₀x : π a₀ = x := mem_singleton.mp (hx ▸ mem_image_of_mem π ha₀)
      refine (minimal_nonUP_fiber_collapse N hAB hmin ha₀ hb₀ ?_).2
      intro a ha b hb hmul
      have hax : π a = π a₀ := by
        have : π a = x := mem_singleton.mp (hx ▸ mem_image_of_mem π ha)
        exact this.trans ha₀x.symm
      rw [hax] at hmul
      exact ⟨hax, mul_left_cancel hmul⟩
    · intro hcardB
      obtain ⟨y, hy⟩ := card_eq_one.mp hcardB
      have hb₀y : π b₀ = y := mem_singleton.mp (hy ▸ mem_image_of_mem π hb₀)
      refine (minimal_nonUP_fiber_collapse N hAB hmin ha₀ hb₀ ?_).1
      intro a ha b hb hmul
      have hby : π b = π b₀ := by
        have : π b = y := mem_singleton.mp (hy ▸ mem_image_of_mem π hb)
        exact this.trans hb₀y.symm
      rw [hby] at hmul
      exact ⟨mul_right_cancel hmul, hby⟩
  · intro hgt
    refine ⟨⟨π a₀, mem_image_of_mem π ha₀⟩, ⟨π b₀, mem_image_of_mem π hb₀⟩, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    by_contra hno
    push Not at hno
    have huniq : ∀ a' ∈ A, ∀ b' ∈ B, π a' * π b' = π a * π b → π a' = π a ∧ π b' = π b := by
      intro a' ha' b' hb' hmul
      have heq := hno (π a') (mem_image_of_mem π ha') (π b') (mem_image_of_mem π hb') hmul
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    have h1 := (minimal_nonUP_fiber_collapse N hAB hmin ha hb huniq).1
    omega

end Collision.CraiLin.Proof
