/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement
public import Order.Depth.UPLaw.OrderAction

import Order.Depth.UPLaw.FreeProduct

import Order.SmallCancellation.SignLaw.CubeDeps
import Order.Depth.UPLaw.TreeDeps
import Order.Hyperbolic3.Q7.Proved
import Order.Depth.Inv.Proved
import Mathlib.GroupTheory.OrderOfElement
import Order.Hyperbolic3.PeakFree.Family
import Order.Linear.Z2FreeZ.DiffuseCoprod

/-!
# Diffuse actions, concentrated subgroups, tree actions, and virtually free collapse

This module proves **Theorem 2** (`UPLaw.TreeDiffuse.diffuseAction_and_tree_char_and_separation`)
and **Theorem 3** (`UPLaw.TreeDiffuse.virtuallyFree_tree_collapse`):

* Exact two-sided characterizations of `Collision.Diffuse` and `UniqueProds` for weakly diffuse
  actions, Bowditch concentrated subgroups (`UPLaw.IsConcentrated`), inversion-free tree actions
  with diffuse link actions, and free products `Monoid.Coprod A B` (with the non-diffuse UP witness
  `Monoid.Coprod Depth1.q7Group Depth1.q7Group`).
* Complete five-way collapse `UniqueProds G ↔ Collision.Diffuse G ↔ IsMulTorsionFree G ↔
  (∀ v, MulAction.stabilizer G v = ⊥) ↔ DepthInv.pairingDepth G = 0` for inversion-free simplicial
  tree actions with finite vertex stabilizers.
-/

@[expose] public section

universe u v

namespace UPLaw.TreeDiffuse

open Finset UPMech DepthInv CubeUP

/-- Every diffuse action (`IsDiffuseAction`) is weakly diffuse (`IsWeaklyDiffuseAction`). -/
lemma isWeaklyDiffuseAction_of_isDiffuseAction
    {G : Type u} {V : Type v} [Group G] [MulAction G V]
    (hd : CubeUP.IsDiffuseAction G V) :
    CubeUP.IsWeaklyDiffuseAction G V := by
  intro A hAne
  by_cases h2 : 2 ≤ A.card
  · obtain ⟨a₁, ha₁, _, _, _, hext₁, _⟩ := hd A h2
    exact ⟨a₁, ha₁, hext₁⟩
  · have h1 : A.card = 1 := by
      have hpos := hAne.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a, mem_singleton_self a, fun g hne ↦ Or.inl ?_⟩
    simpa [mem_singleton] using hne

/-- A weakly diffuse `G`-action on a nonempty set `V` with diffuse point stabilizers makes `G`
diffuse. -/
theorem diffuse_of_isWeaklyDiffuseAction
    {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V]
    (hwd : CubeUP.IsWeaklyDiffuseAction G V)
    (hstab : ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v)) :
    Collision.Diffuse G := by
  classical
  let v₀ : V := Classical.choice ‹Nonempty V›
  refine ⟨fun {A} hAne ↦ ?_⟩
  let S : Finset V := A.image fun a ↦ a • v₀
  have hSne : S.Nonempty := hAne.image _
  obtain ⟨w, hwS, hw_ext⟩ := hwd S hSne
  obtain ⟨a₀, ha₀A, ha₀w⟩ := mem_image.mp hwS
  let H := MulAction.stabilizer G w
  let B : Finset H :=
    (A.filter fun a ↦ a • v₀ = w).attach.image fun x ↦
      ⟨x.1 * a₀⁻¹, by
        change (x.1 * a₀⁻¹) • w = w
        calc (x.1 * a₀⁻¹) • w = x.1 • (a₀⁻¹ • (a₀ • v₀)) := by rw [mul_smul, ha₀w]
          _ = x.1 • v₀ := by rw [inv_smul_smul]
          _ = w := (mem_filter.mp x.2).2⟩
  have hBne : B.Nonempty := by
    have hf : a₀ ∈ A.filter fun a ↦ a • v₀ = w := mem_filter.mpr ⟨ha₀A, ha₀w⟩
    exact ⟨⟨a₀ * a₀⁻¹, by simp⟩, mem_image.mpr ⟨⟨a₀, hf⟩, mem_attach _ _, rfl⟩⟩
  obtain ⟨b, hb⟩ := (hstab w).exists_isExtremal hBne
  obtain ⟨⟨a₁, ha₁F⟩, _, hbeq⟩ := mem_image.mp hb.1
  obtain ⟨ha₁A, ha₁w⟩ := mem_filter.mp ha₁F
  refine ⟨a₁, Collision.isExtremal_iff.mpr ⟨ha₁A, fun g hga hgia ↦ ?_⟩⟩
  have hgwS : g • w ∈ S := by
    rw [← ha₁w, ← mul_smul]
    exact mem_image_of_mem _ hga
  have hgiwS : g⁻¹ • w ∈ S := by
    rw [← ha₁w, ← mul_smul]
    exact mem_image_of_mem _ hgia
  have hgH : g ∈ H := by
    by_contra hnot
    rcases hw_ext g hnot with h1 | h2
    · exact h1 hgwS
    · exact h2 hgiwS
  let gH : H := ⟨g, hgH⟩
  have h1B : gH * b ∈ B := by
    have hgw' : (g * a₁) • v₀ = w := by rw [mul_smul, ha₁w]; exact hgH
    have hf : g * a₁ ∈ A.filter fun a ↦ a • v₀ = w := mem_filter.mpr ⟨hga, hgw'⟩
    refine mem_image.mpr ⟨⟨g * a₁, hf⟩, mem_attach _ _, ?_⟩
    apply Subtype.ext
    rw [← hbeq]
    change (g * a₁) * a₀⁻¹ = g * (a₁ * a₀⁻¹)
    rw [mul_assoc]
  have h2B : gH⁻¹ * b ∈ B := by
    have hgiw' : (g⁻¹ * a₁) • v₀ = w := by rw [mul_smul, ha₁w]; exact H.inv_mem hgH
    have hf : g⁻¹ * a₁ ∈ A.filter fun a ↦ a • v₀ = w := mem_filter.mpr ⟨hgia, hgiw'⟩
    refine mem_image.mpr ⟨⟨g⁻¹ * a₁, hf⟩, mem_attach _ _, ?_⟩
    apply Subtype.ext
    rw [← hbeq]
    change (g⁻¹ * a₁) * a₀⁻¹ = g⁻¹ * (a₁ * a₀⁻¹)
    rw [mul_assoc]
  exact congrArg Subtype.val (hb.eq_one_of_mul_mem h1B h2B)

/-- For any subgroup `H ≤ G` and any coset `x H : G ⧸ H`, the stabilizer `MulAction.stabilizer G
(x H)` is isomorphic to `H` via conjugation by `x`. -/
private def stabilizerCosetEquiv {G : Type u} [Group G] (H : Subgroup G) (x : G) :
    H ≃* MulAction.stabilizer G ((x : G ⧸ H)) where
  toFun h :=
    ⟨x * h.1 * x⁻¹, by
      change ((x * h.1 * x⁻¹ * x : G) : G ⧸ H) = (x : G ⧸ H)
      rw [inv_mul_cancel_right]
      exact QuotientGroup.eq.mpr (by simp [mul_assoc, h.2])⟩
  invFun g :=
    ⟨x⁻¹ * g.1 * x, by
      have hq : ((g.1 * x : G) : G ⧸ H) = (x : G ⧸ H) := g.2
      have hmem := QuotientGroup.eq.mp hq.symm
      simp only [mul_assoc] at hmem ⊢
      exact hmem⟩
  left_inv h := by apply Subtype.ext; group
  right_inv g := by apply Subtype.ext; group
  map_mul' h₁ h₂ := by
    apply Subtype.ext
    change x * (h₁.1 * h₂.1) * x⁻¹ = (x * h₁.1 * x⁻¹) * (x * h₂.1 * x⁻¹)
    group

private lemma weaklyDiffuse_char {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V]
    (hwd : CubeUP.IsWeaklyDiffuseAction G V) :
    (Collision.Diffuse G ↔ ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v)) ∧
    (UniqueProds G ↔ ∀ v : V, UniqueProds (MulAction.stabilizer G v)) :=
  ⟨⟨fun _ v ↦ Collision.Diffuse.instSubgroup (MulAction.stabilizer G v),
      diffuse_of_isWeaklyDiffuseAction hwd⟩,
    ⟨fun hG v ↦ UPMech.Family.uniqueProds_of_injective
        (MulAction.stabilizer G v).subtype Subtype.val_injective hG,
      CubeUP.WeaklyDiffuse.uniqueProds_of_isWeaklyDiffuseAction hwd⟩⟩

/-- **Theorem 2 (Exact characterization and separation of `UniqueProds` and `Diffuse` for diffuse
actions, concentrated subgroups, diffuse-link tree actions, and free products)**. -/
theorem diffuseAction_and_tree_char_and_separation :
    (∀ {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V],
      CubeUP.IsWeaklyDiffuseAction G V →
      (Collision.Diffuse G ↔ ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v)) ∧
      (UniqueProds G ↔ ∀ v : V, UniqueProds (MulAction.stabilizer G v))) ∧
    (∀ {G : Type u} [Group G] (H : Subgroup G),
      IsConcentrated H →
      (Collision.Diffuse G ↔ Collision.Diffuse H) ∧
      (UniqueProds G ↔ UniqueProds H) ∧
      ((UniqueProds G ∧ ¬ Collision.Diffuse G) ↔ (UniqueProds H ∧ ¬ Collision.Diffuse H))) ∧
    (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
      Collision.Diffuse (G ⧸ N) → IsConcentrated N) ∧
    (∀ {G : Type u} {X : Type v} [Group G] [LinearOrder X] [MulAction G X]
      (_hmono : ∀ (g : G) {x y : X}, x ≤ y → g • x ≤ g • y) (x : X),
      IsConcentrated (MulAction.stabilizer G x)) ∧
    (∀ {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V]
      (T : SimpleGraph V) (_hT : T.IsTree) (hact : CubeUP.IsInversionFreeGraphAction (G := G) T),
      (∀ v : V, letI := CubeUP.linkAction hact.1 v
        CubeUP.IsDiffuseAction (MulAction.stabilizer G v) {w : V // T.Adj v w}) →
      (Collision.Diffuse G ↔ ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v)) ∧
      (UniqueProds G ↔ ∀ v : V, UniqueProds (MulAction.stabilizer G v)) ∧
      ((UniqueProds G ∧ ¬ Collision.Diffuse G) ↔
        (∀ v : V, UniqueProds (MulAction.stabilizer G v)) ∧
        (∃ v : V, ¬ Collision.Diffuse (MulAction.stabilizer G v)))) ∧
    (∀ {A B : Type u} [Group A] [Group B],
      (Collision.Diffuse (Monoid.Coprod A B) ↔ Collision.Diffuse A ∧ Collision.Diffuse B) ∧
      (UniqueProds (Monoid.Coprod A B) ↔ UniqueProds A ∧ UniqueProds B)) ∧
    (IsMulTorsionFree (Monoid.Coprod Depth1.q7Group Depth1.q7Group) ∧
      UniqueProds (Monoid.Coprod Depth1.q7Group Depth1.q7Group) ∧
      ¬ Collision.Diffuse (Monoid.Coprod Depth1.q7Group Depth1.q7Group)) := by
  refine ⟨fun hwd ↦ weaklyDiffuse_char hwd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 2: Concentrated subgroups `H ≤ G`
    intro G _ H hconc
    have _ : Nonempty (G ⧸ H) := ⟨(1 : G)⟩
    obtain ⟨hdiff, hup⟩ := weaklyDiffuse_char (G := G) (V := G ⧸ H) hconc
    have hdiff_iff : Collision.Diffuse G ↔ Collision.Diffuse H := by
      rw [hdiff]
      constructor
      · intro hall
        exact (stabilizerCosetEquiv H 1).diffuse_iff.mpr (hall (1 : G))
      · intro hH q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact (stabilizerCosetEquiv H x).diffuse_iff.mp hH
    have hup_iff : UniqueProds G ↔ UniqueProds H := by
      rw [hup]
      constructor
      · intro hall
        exact UPMech.Family.uniqueProds_of_injective
          (stabilizerCosetEquiv H 1).toMonoidHom (stabilizerCosetEquiv H 1).injective (hall (1 : G))
      · intro hH q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact UPMech.Family.uniqueProds_of_injective
          (stabilizerCosetEquiv H x).symm.toMonoidHom (stabilizerCosetEquiv H x).symm.injective hH
    exact ⟨hdiff_iff, hup_iff, and_congr hup_iff (not_congr hdiff_iff)⟩
  · -- Part 3: Normal subgroup with diffuse quotient is concentrated
    intro G _ N _ hdiffQ S hSne
    obtain ⟨q, hq⟩ := hdiffQ.exists_isExtremal hSne
    refine ⟨q, hq.1, fun g hne ↦ ?_⟩
    have hgq_ne : (g : G ⧸ N) ≠ 1 := by
      intro h1
      apply hne
      change (g : G ⧸ N) * q = q
      rw [h1, one_mul]
    rcases hq.2 (g : G ⧸ N) hgq_ne with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by
        change ((g⁻¹ : G) : G ⧸ N) * q ∉ S
        rwa [QuotientGroup.mk_inv])
  · -- Part 4: Point stabilizer of an order-preserving action is concentrated
    intro G X _ _ _ hmono x
    let φ : G ⧸ MulAction.stabilizer G x → X :=
      Quotient.lift (fun g : G ↦ g • x) fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ MulAction.stabilizer G x := QuotientGroup.leftRel_apply.mp hrel
        have hfix : (g₁⁻¹ * g₂) • x = x := hmem
        calc g₁ • x = g₁ • ((g₁⁻¹ * g₂) • x) := by rw [hfix]
          _ = g₂ • x := by rw [← mul_smul, mul_inv_cancel_left]
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hEq
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      change g₁ • x = g₂ • x at hEq
      apply QuotientGroup.eq.mpr
      change (g₁⁻¹ * g₂) • x = x
      rw [mul_smul, ← hEq, inv_smul_smul]
    let _ : LinearOrder (G ⧸ MulAction.stabilizer G x) := LinearOrder.lift' φ hφ_inj
    have hmonoQ : ∀ (g : G) {q₁ q₂ : G ⧸ MulAction.stabilizer G x}, q₁ ≤ q₂ → g • q₁ ≤ g • q₂ := by
      intro g q₁ q₂ hle
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      change (g * g₁) • x ≤ (g * g₂) • x
      rw [mul_smul, mul_smul]
      exact hmono g hle
    exact UPLaw.OrderAction.isWeaklyDiffuseAction_of_orderAction hmonoQ
  · -- Part 5: Inversion-free simplicial tree action with diffuse link actions
    intro G V _ _ _ T hT hact hlink
    have hda : CubeUP.IsDiffuseAction G V :=
      CubeUP.WeaklyDiffuse.isDiffuseAction_of_tree_link_diffuse T hT hact hlink
    obtain ⟨hdiff, hup⟩ := weaklyDiffuse_char (isWeaklyDiffuseAction_of_isDiffuseAction hda)
    refine ⟨hdiff, hup, ?_⟩
    rw [hup, hdiff, not_forall]
  · -- Part 6: Free products `Monoid.Coprod A B`
    intro A B _ _
    constructor
    · constructor
      · intro hAB
        exact ⟨@Collision.Diffuse.of_injective _ _ _ _ Monoid.Coprod.inl
            CubeUP.WeaklyDiffuse.inl_injective hAB,
          @Collision.Diffuse.of_injective _ _ _ _ Monoid.Coprod.inr
            CubeUP.WeaklyDiffuse.inr_injective hAB⟩
      · rintro ⟨hA, hB⟩
        exact Z2Z.DiffuseCoprod.diffuse_coprod
    · constructor
      · intro hAB
        exact ⟨UPMech.Family.uniqueProds_of_injective Monoid.Coprod.inl
            CubeUP.WeaklyDiffuse.inl_injective hAB,
          UPMech.Family.uniqueProds_of_injective Monoid.Coprod.inr
            CubeUP.WeaklyDiffuse.inr_injective hAB⟩
      · rintro ⟨hA, hB⟩
        exact CubeUP.WeaklyDiffuse.uniqueProds_coprod hA hB
  · -- Part 7: Non-diffuse UP free product `Depth1.q7Group * Depth1.q7Group`
    have hq7 := Depth1.Proved.q7Group_uniqueProds_not_diffuse
    refine ⟨CubeUP.WeaklyDiffuse.isMulTorsionFree_coprod hq7.1 hq7.1,
      CubeUP.WeaklyDiffuse.uniqueProds_coprod hq7.2.1 hq7.2.1, ?_⟩
    intro hdiff
    exact hq7.2.2.1 (@Collision.Diffuse.of_injective _ _ _ _ Monoid.Coprod.inl
      CubeUP.WeaklyDiffuse.inl_injective hdiff)

/-- **Theorem 3 (Zero-separation collapse for virtually free / finite-stabilizer tree actions)**. -/
theorem virtuallyFree_tree_collapse
    {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V]
    (T : SimpleGraph V) (hT : T.IsTree) (hact : CubeUP.IsInversionFreeGraphAction (G := G) T)
    (hfin : ∀ v : V, Finite (MulAction.stabilizer G v)) :
    (UniqueProds G ↔ Collision.Diffuse G) ∧
    (Collision.Diffuse G ↔ IsMulTorsionFree G) ∧
    (IsMulTorsionFree G ↔ ∀ v : V, MulAction.stabilizer G v = ⊥) ∧
    (UniqueProds G ↔ DepthInv.pairingDepth G = 0) := by
  have hup_tf : UniqueProds G → IsMulTorsionFree G :=
    CubeUP.PeakGame.isMulTorsionFree_of_uniqueProds
  have htf_triv : IsMulTorsionFree G → ∀ v : V, MulAction.stabilizer G v = ⊥ := by
    intro htf v
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have _ : Finite (MulAction.stabilizer G v) := hfin v
    have hord : IsOfFinOrder (⟨g, hg⟩ : MulAction.stabilizer G v) := isOfFinOrder_of_finite _
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
    have hpowG : g ^ n = 1 ^ n := by
      rw [one_pow]
      exact congrArg Subtype.val hpow
    exact htf.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right g) hpowG
  have htriv_diff : (∀ v : V, MulAction.stabilizer G v = ⊥) → Collision.Diffuse G := by
    intro htriv
    have hlink : ∀ v : V, letI := CubeUP.linkAction hact.1 v
        CubeUP.IsDiffuseAction (MulAction.stabilizer G v) {w : V // T.Adj v w} := by
      intro v A hA
      let _ := CubeUP.linkAction hact.1 v
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      refine ⟨a₁, ha₁, a₂, ha₂, hne, ?_, ?_⟩ <;>
      · intro g hmove
        exfalso
        have hg1 : g = 1 := Subtype.ext ((Subgroup.eq_bot_iff_forall _).mp (htriv v) g.1 g.2)
        subst hg1
        exact hmove (one_smul _ _)
    have hstab_diff : ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v) := by
      intro v
      refine ⟨fun {A} hAne ↦ ?_⟩
      obtain ⟨a, ha⟩ := hAne
      refine ⟨a, Collision.isExtremal_iff.mpr ⟨ha, fun g _ _ ↦ ?_⟩⟩
      exact Subtype.ext ((Subgroup.eq_bot_iff_forall _).mp (htriv v) g.1 g.2)
    exact (diffuseAction_and_tree_char_and_separation.2.2.2.2.1 T hT hact hlink).1.mpr hstab_diff
  have hdiff_up : Collision.Diffuse G → UniqueProds G := fun _ ↦ Collision.Diffuse.toUniqueProds
  have hdiff_tf : Collision.Diffuse G → IsMulTorsionFree G := fun _ ↦
    Collision.Diffuse.toIsMulTorsionFree
  have hup_iff_diff : UniqueProds G ↔ Collision.Diffuse G :=
    ⟨fun h ↦ htriv_diff (htf_triv (hup_tf h)), hdiff_up⟩
  refine ⟨hup_iff_diff,
    ⟨hdiff_tf, fun h ↦ htriv_diff (htf_triv h)⟩,
    ⟨htf_triv, fun h ↦ hdiff_tf (htriv_diff h)⟩,
    hup_iff_diff.trans (DepthInv.Proved.pairingDepth_eq_zero_iff_diffuse G).1.symm⟩

end UPLaw.TreeDiffuse
