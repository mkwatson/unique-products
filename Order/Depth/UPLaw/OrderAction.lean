/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement
public import Order.Depth.Strict.Proved

import Order.Depth.UPLaw.TreeDeps
import Order.Depth.Inv.Obstacles
import Order.Depth.Inv.Proved
import Order.Depth.Strict.Structural
import Mathlib.Data.Finset.Max
import Order.Hyperbolic3.PeakFree.Family

/-!
# Order-preserving actions: depth obstacles, diffuseness, unique products, and `pairingDepth`

This module proves **Theorem 1** (`UPLaw.OrderAction.orderAction_depthObstacle_and_pairingDepth`):
for any order-preserving action of a group `G` on a nonempty linearly ordered set `X`:

1. Every finite depth-`k` obstacle (`DepthInv.IsDepthObstacle k A`) projects into some point
   stabilizer `MulAction.stabilizer G x`.
2. `Collision.Diffuse G ↔ ∀ x : X, Collision.Diffuse (MulAction.stabilizer G x)`.
3. `UniqueProds G ↔ ∀ x : X, UniqueProds (MulAction.stabilizer G x)`.
4. When `G` is countable,
   `DepthInv.pairingDepth G = ⨆ x : X, DepthInv.pairingDepth (MulAction.stabilizer G x)`.
-/

@[expose] public section

universe u v

namespace UPLaw.OrderAction

open Finset UPMech DepthInv CubeUP

/-- Every order-preserving action on a linearly ordered set is weakly diffuse: the maximum of any
nonempty finite subset `S ⊆ X` is weakly extremal. -/
theorem isWeaklyDiffuseAction_of_orderAction
    {G : Type u} {X : Type v} [Group G] [LinearOrder X] [MulAction G X]
    (hmono : ∀ (g : G) {x y : X}, x ≤ y → g • x ≤ g • y) :
    CubeUP.IsWeaklyDiffuseAction G X := by
  intro S hSne
  refine ⟨S.max' hSne, S.max'_mem hSne, fun g hne ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  have h1 : g • S.max' hSne ≤ S.max' hSne := S.le_max' _ hboth.1
  have h2 : g⁻¹ • S.max' hSne ≤ S.max' hSne := S.le_max' _ hboth.2
  have h3 : S.max' hSne ≤ g • S.max' hSne := by
    have := hmono g h2
    rwa [smul_inv_smul] at this
  exact hne (le_antisymm h1 h3)

/-- Under an order-preserving action on a linearly ordered set, any depth-`k` mate tree rooted at an
element `a ∈ A` maximizing `s • x₀` projects inductively to a depth-`k` mate tree inside the point
stabilizer `MulAction.stabilizer G (a₀ • x₀)`. -/
private lemma hasMateTree_stabilizer_of_max
    {G : Type u} {X : Type v} [Group G] [DecidableEq G] [LinearOrder X] [MulAction G X]
    (hmono : ∀ (g : G) {x y : X}, x ≤ y → g • x ≤ g • y)
    {A : Finset G} {x₀ : X} {a₀ : G} (hmax : ∀ s ∈ A, s • x₀ ≤ a₀ • x₀) :
    let H := MulAction.stabilizer G (a₀ • x₀)
    let _ : DecidableEq H := Classical.decEq H
    let B : Finset H :=
      (A.filter fun s ↦ s • x₀ = a₀ • x₀).attach.image fun s ↦
        ⟨s.1 * a₀⁻¹, by
          change (s.1 * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
          rw [mul_smul, inv_smul_smul]
          exact (mem_filter.mp s.2).2⟩
    ∀ (k : ℕ) (a : G) (ha : a • x₀ = a₀ • x₀) (S T : Finset H),
      HasMateTree A a k (S.image Subtype.val) (T.image Subtype.val) →
      HasMateTree B ⟨a * a₀⁻¹, by
        change (a * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
        rw [mul_smul, inv_smul_smul, ha]⟩ k S T := by
  intro H _ B k
  have hmemB : ∀ (z : G) (hzA : z ∈ A) (hzx : z • x₀ = a₀ • x₀),
      (⟨z * a₀⁻¹, by
        change (z * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
        rw [mul_smul, inv_smul_smul, hzx]⟩ : H) ∈ B := by
    intro z hzA hzx
    exact mem_image.mpr ⟨⟨z, mem_filter.mpr ⟨hzA, hzx⟩⟩, mem_attach _ _, rfl⟩
  induction k with
  | zero =>
    intro a ha S T htree s hs t ht
    have hmemA : s.1⁻¹ * t.1 * a ∈ A :=
      htree s.1 (mem_image_of_mem Subtype.val hs) t.1 (mem_image_of_mem Subtype.val ht)
    have hzx : (s.1⁻¹ * t.1 * a) • x₀ = a₀ • x₀ := by
      have hs' : s.1⁻¹ • (a₀ • x₀) = a₀ • x₀ := (H.inv_mem s.2)
      have ht' : t.1 • (a₀ • x₀) = a₀ • x₀ := t.2
      rw [mul_smul, mul_smul, ha, ht', hs']
    have hEq : s⁻¹ * t * ⟨a * a₀⁻¹, by
        change (a * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
        rw [mul_smul, inv_smul_smul, ha]⟩ =
        ⟨(s.1⁻¹ * t.1 * a) * a₀⁻¹, by
          change ((s.1⁻¹ * t.1 * a) * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
          rw [mul_smul, inv_smul_smul, hzx]⟩ := by
      apply Subtype.ext
      change s.1⁻¹ * t.1 * (a * a₀⁻¹) = s.1⁻¹ * t.1 * a * a₀⁻¹
      simp [mul_assoc]
    rw [hEq]
    exact hmemB _ hmemA hzx
  | succ k ih =>
    intro a ha S T ⟨h0, hstep⟩
    refine ⟨?_, ?_⟩
    · intro s hs t ht
      have hmemA : s.1⁻¹ * t.1 * a ∈ A :=
        h0 s.1 (mem_image_of_mem Subtype.val hs) t.1 (mem_image_of_mem Subtype.val ht)
      have hzx : (s.1⁻¹ * t.1 * a) • x₀ = a₀ • x₀ := by
        have hs' : s.1⁻¹ • (a₀ • x₀) = a₀ • x₀ := (H.inv_mem s.2)
        have ht' : t.1 • (a₀ • x₀) = a₀ • x₀ := t.2
        rw [mul_smul, mul_smul, ha, ht', hs']
      have hEq : s⁻¹ * t * ⟨a * a₀⁻¹, by
          change (a * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
          rw [mul_smul, inv_smul_smul, ha]⟩ =
          ⟨(s.1⁻¹ * t.1 * a) * a₀⁻¹, by
            change ((s.1⁻¹ * t.1 * a) * a₀⁻¹) • (a₀ • x₀) = a₀ • x₀
            rw [mul_smul, inv_smul_smul, hzx]⟩ := by
        apply Subtype.ext
        change s.1⁻¹ * t.1 * (a * a₀⁻¹) = s.1⁻¹ * t.1 * a * a₀⁻¹
        simp [mul_assoc]
      rw [hEq]
      exact hmemB _ hmemA hzx
    · intro x hx y hy
      obtain ⟨h, hh, hsub⟩ :=
        hstep x.1 (mem_image_of_mem Subtype.val hx) y.1 (mem_image_of_mem Subtype.val hy)
      have hsub_mem := DepthStrict.Structural.hasMateTree_mem hsub
      have h1_mem : x.1⁻¹ * (h * y.1) * a ∈ A :=
        hsub_mem x.1 (mem_insert_of_mem (mem_image_of_mem Subtype.val hx))
          (h * y.1) (mem_insert_self _ _)
      have h2_mem : (h * x.1)⁻¹ * y.1 * a ∈ A :=
        hsub_mem (h * x.1) (mem_insert_self _ _)
          y.1 (mem_insert_of_mem (mem_image_of_mem Subtype.val hy))
      have hle1 : h • (a₀ • x₀) ≤ a₀ • x₀ := by
        have hm := hmax _ h1_mem
        rw [mul_smul, mul_smul, mul_smul, ha, y.2] at hm
        have hm' := hmono x.1 hm
        rwa [smul_inv_smul, x.2] at hm'
      have hle2 : a₀ • x₀ ≤ h • (a₀ • x₀) := by
        have hm := hmax _ h2_mem
        rw [mul_inv_rev, mul_smul, mul_smul, mul_smul, ha, y.2] at hm
        have hm' := hmono x.1 hm
        rw [smul_inv_smul, x.2] at hm'
        have hm'' := hmono h hm'
        rwa [smul_inv_smul] at hm''
      have hhH : h ∈ H := le_antisymm hle1 hle2
      let hH : H := ⟨h, hhH⟩
      have hhH_ne : hH ≠ 1 := fun heq ↦ hh (congrArg Subtype.val heq)
      refine ⟨hH, hhH_ne, ih a ha (insert (hH * x) S) (insert (hH * y) T) ?_⟩
      simpa [image_insert, hH] using hsub

/-- **Theorem 1 (Exact order-preserving action law for `IsDepthObstacle`, `Diffuse`, `UniqueProds`,
and `pairingDepth`)**. -/
theorem orderAction_depthObstacle_and_pairingDepth
    {G : Type u} {X : Type v} [Group G] [LinearOrder X] [Nonempty X] [MulAction G X]
    (hmono : ∀ (g : G) {x y : X}, x ≤ y → g • x ≤ g • y) :
    (∀ (k : ℕ) (A : Finset G), DepthInv.IsDepthObstacle k A →
      ∃ x : X, ∃ B : Finset (MulAction.stabilizer G x), DepthInv.IsDepthObstacle k B) ∧
    (Collision.Diffuse G ↔ ∀ x : X, Collision.Diffuse (MulAction.stabilizer G x)) ∧
    (UniqueProds G ↔ ∀ x : X, UniqueProds (MulAction.stabilizer G x)) ∧
    (Countable G →
      DepthInv.pairingDepth G = ⨆ x : X, DepthInv.pairingDepth (MulAction.stabilizer G x)) := by
  let _ : DecidableEq G := Classical.decEq G
  have hobs : ∀ (k : ℕ) (A : Finset G), DepthInv.IsDepthObstacle k A →
      ∃ x : X, ∃ B : Finset (MulAction.stabilizer G x), DepthInv.IsDepthObstacle k B := by
    intro k A ⟨hAne, hA⟩
    let x₀ : X := Classical.choice ‹Nonempty X›
    obtain ⟨a₀, ha₀A, hmax⟩ := Finset.exists_max_image A (fun s ↦ s • x₀) hAne
    let xStar : X := a₀ • x₀
    let H := MulAction.stabilizer G xStar
    let _ : DecidableEq H := Classical.decEq H
    let B : Finset H :=
      (A.filter fun s ↦ s • x₀ = xStar).attach.image fun s ↦
        ⟨s.1 * a₀⁻¹, by
          change (s.1 * a₀⁻¹) • xStar = xStar
          rw [mul_smul, inv_smul_smul]
          exact (mem_filter.mp s.2).2⟩
    have hBne : B.Nonempty := by
      have hf : a₀ ∈ A.filter fun s ↦ s • x₀ = xStar := mem_filter.mpr ⟨ha₀A, rfl⟩
      exact ⟨⟨a₀ * a₀⁻¹, by simp⟩, mem_image.mpr ⟨⟨a₀, hf⟩, mem_attach _ _, rfl⟩⟩
    refine ⟨xStar, B, hBne, fun b hb ↦ ?_⟩
    obtain ⟨⟨a, haF⟩, _, rfl⟩ := mem_image.mp hb
    obtain ⟨haA, hax⟩ := mem_filter.mp haF
    obtain ⟨g, hg, htree⟩ := hA a haA
    have hmem := DepthStrict.Structural.hasMateTree_mem htree
    have hga : g * a ∈ A := by simpa using hmem 1 (by simp) g (by simp)
    have hgia : g⁻¹ * a ∈ A := by simpa using hmem g (by simp) 1 (by simp)
    have hle1 : g • xStar ≤ xStar := by
      have hm := hmax _ hga
      rwa [mul_smul, hax] at hm
    have hle2 : xStar ≤ g • xStar := by
      have hm := hmax _ hgia
      rw [mul_smul, hax] at hm
      have hm' := hmono g hm
      rwa [smul_inv_smul] at hm'
    have hgH : g ∈ H := le_antisymm hle1 hle2
    let gH : H := ⟨g, hgH⟩
    have hgH_ne : gH ≠ 1 := fun heq ↦ hg (congrArg Subtype.val heq)
    refine ⟨gH, hgH_ne, hasMateTree_stabilizer_of_max hmono hmax k a hax {1, gH} {1, gH} ?_⟩
    have himg : ({1, gH} : Finset H).image Subtype.val = {1, g} := by simp [image_insert, gH]
    rwa [himg]
  have hdiff : Collision.Diffuse G ↔ ∀ x : X, Collision.Diffuse (MulAction.stabilizer G x) := by
    constructor
    · intro hG x
      exact Collision.Diffuse.instSubgroup (MulAction.stabilizer G x)
    · intro hstab
      rw [Collision.diffuse_iff_forall_not_isRavel]
      intro A hrav
      have h0 : DepthInv.IsDepthObstacle 0 A :=
        (DepthInv.Proved.pairingDepth_gt_of_isDepthObstacle.1 A).mpr hrav
      obtain ⟨x, B, hB0⟩ := hobs 0 A h0
      have hBrav : Collision.IsRavel B :=
        (DepthInv.Proved.pairingDepth_gt_of_isDepthObstacle.1 B).mp hB0
      exact (Collision.diffuse_iff_forall_not_isRavel.mp (hstab x)) B hBrav
  have hup : UniqueProds G ↔ ∀ x : X, UniqueProds (MulAction.stabilizer G x) := by
    constructor
    · intro hG x
      exact UPMech.Family.uniqueProds_of_injective
        (MulAction.stabilizer G x).subtype Subtype.val_injective hG
    · intro hstab
      exact CubeUP.WeaklyDiffuse.uniqueProds_of_isWeaklyDiffuseAction
        (isWeaklyDiffuseAction_of_orderAction hmono) hstab
  refine ⟨hobs, hdiff, hup, fun hcnt ↦ ?_⟩
  have _ := hcnt
  apply le_antisymm
  · cases hs : ⨆ x : X, DepthInv.pairingDepth (MulAction.stabilizer G x) with
    | top => exact le_top
    | coe k =>
      have hstab_le : ∀ x : X, DepthInv.pairingDepth (MulAction.stabilizer G x) ≤ (k : ℕ∞) := by
        intro x
        rw [← hs]
        exact le_iSup (fun y : X ↦ DepthInv.pairingDepth (MulAction.stabilizer G y)) x
      have h2G : NoOrderTwo G := by
        intro g hsq
        let x₀ : X := Classical.choice ‹Nonempty X›
        have hfix : g • x₀ = x₀ := by
          rcases le_total (g • x₀) x₀ with hle | hle
          · have hge : x₀ ≤ g • x₀ := by
              have := hmono g hle
              rwa [← mul_smul, hsq, one_smul] at this
            exact le_antisymm hle hge
          · have hge : g • x₀ ≤ x₀ := by
              have := hmono g hle
              rwa [← mul_smul, hsq, one_smul] at this
            exact le_antisymm hge hle
        have h2x : NoOrderTwo (MulAction.stabilizer G x₀) :=
          ((DepthStrict.Proved.pairingDepth_le_iff_no_isDepthObstacle
            (MulAction.stabilizer G x₀) k).2.mp (hstab_le x₀)).1
        have hgx : (⟨g, hfix⟩ : MulAction.stabilizer G x₀) = 1 :=
          h2x ⟨g, hfix⟩ (Subtype.ext hsq)
        exact congrArg Subtype.val hgx
      have hnoObs : ∀ A : Finset G, ¬ DepthInv.IsDepthObstacle k A := by
        intro A hA
        obtain ⟨x, B, hB⟩ := hobs k A hA
        exact ((DepthStrict.Proved.pairingDepth_le_iff_no_isDepthObstacle
          (MulAction.stabilizer G x) k).2.mp (hstab_le x)).2 B hB
      exact (DepthStrict.Proved.pairingDepth_le_iff_no_isDepthObstacle G k).2.mpr ⟨h2G, hnoObs⟩
  · refine iSup_le fun x ↦ ?_
    exact DepthInv.Proved.pairingDepth_le_of_injective
      (MulAction.stabilizer G x).subtype Subtype.val_injective

end UPLaw.OrderAction
