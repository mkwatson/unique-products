/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Strict.Statement

import Order.Depth.Strict.Duality
import Order.Depth.Inv.Basic
import Order.Depth.Inv.Obstacles
import Mathlib.Data.Finsupp.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural laws for obstacles, direct products, and extensions: Theorems 3 to 6

This file proves Part 2 of `DepthStrict`:

* Theorem 3 (`isDepthObstacle_prod`): superadditivity `IsDepthObstacle k A → IsDepthObstacle l B
  → IsDepthObstacle (k + l + 1) (A ×ˢ B)` for all groups, and
  `pairingDepth G + pairingDepth H ≤ pairingDepth (G × H)` for all countable groups.
* Theorem 4 (`isDepthObstacle_finFun_of_isRavel`): `UniqueProds` passes to finite direct powers
  `Fin n → G`, and any ravel `R` in `G` yields an explicit depth-`(n - 1)` obstacle `R^n` in
  `Fin n → G`, forcing `(n : ℕ∞) ≤ pairingDepth (Fin n → G)`.
* Theorem 5 (`pairingDepth_extension_diffuse`): for any homomorphism `π : E →* Q` into a diffuse
  group `Q`, `E` contains an `IsDepthObstacle k` if and only if `π.ker` does, and when `E` is
  countable, `pairingDepth E = pairingDepth π.ker`.
* Theorem 6 (`pairingDepth_prod_freeAbelian`): `pairingDepth (G × Multiplicative (ι →₀ ℤ)) =
  pairingDepth G` at arbitrary cardinality.
-/

@[expose] public section

universe u v

namespace DepthStrict.Structural

open Complex Finset UPMech DepthInv DepthInv.Basic DepthInv.Obstacles

/-! ### Reusable API for `IsDepthObstacle` and `UniqueProds` -/

/-- In `ℕ∞`, `(m : ℕ∞) < x` implies `((m + 1 : ℕ) : ℕ∞) ≤ x`. -/
lemma enat_succ_le_of_lt {m : ℕ} {x : ℕ∞} (h : (m : ℕ∞) < x) :
    ((m + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe n =>
    have hlt : m < n := by exact_mod_cast h
    exact_mod_cast Nat.succ_le_of_lt hlt

/-- Every depth-`n` mate tree guarantees `s⁻¹ * t * a ∈ A` for all `s ∈ S` and `t ∈ T`. -/
lemma hasMateTree_mem {G : Type*} [Group G] [DecidableEq G] {A : Finset G} {a : G} {n : ℕ}
    {S T : Finset G} (h : HasMateTree A a n S T) :
    ∀ s ∈ S, ∀ t ∈ T, s⁻¹ * t * a ∈ A := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

/-- Pushing a `HasMateTree` forward along an injective group homomorphism. -/
lemma hasMateTree_map {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    (f : H →* G) (hf : Function.Injective f) {A : Finset H} {a : H} :
    ∀ {k : ℕ} {S T : Finset H},
      HasMateTree A a k S T →
      HasMateTree (A.map ⟨f, hf⟩) (f a) k (S.image f) (T.image f)
  | 0, _, _, h => by
    intro s' hs' t' ht'
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (mem_map' ⟨f, hf⟩).mpr (h s hs t ht)
  | _ + 1, S, T, ⟨h0, hstep⟩ => by
    refine ⟨?_, ?_⟩
    · intro s' hs' t' ht'
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
      obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
      rw [← map_inv, ← map_mul, ← map_mul]
      exact (mem_map' ⟨f, hf⟩).mpr (h0 s hs t ht)
    · intro x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
      obtain ⟨h, hh, hsub⟩ := hstep x hx y hy
      have hfh : f h ≠ 1 := fun heq ↦ hh (hf (heq.trans (map_one f).symm))
      refine ⟨f h, hfh, ?_⟩
      have hrec := hasMateTree_map f hf hsub
      simpa [image_insert, map_mul] using hrec

/-- Pushing an `IsDepthObstacle` forward along an injective group homomorphism. -/
theorem isDepthObstacle_map {G H : Type*} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) {k : ℕ} {A : Finset H}
    (h : IsDepthObstacle k A) : IsDepthObstacle k (A.map ⟨f, hf⟩) := by
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq H := Classical.decEq H
  refine ⟨h.1.map, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
  obtain ⟨g, hg, htree⟩ := h.2 a ha
  have hfg : f g ≠ 1 := fun heq ↦ hg (hf (heq.trans (map_one f).symm))
  refine ⟨f g, hfg, ?_⟩
  have hmapped := hasMateTree_map f hf htree
  have himg : ({1, g} : Finset H).image f = {1, f g} := by simp [image_insert, map_one]
  rwa [himg] at hmapped

/-- `UniqueProds` passes to extensions of a `UniqueProds` kernel by a `UniqueProds` quotient. -/
theorem uniqueProds_of_hom {E Q : Type*} [Group E] [Group Q] (π : E →* Q)
    [UniqueProds π.ker] [UniqueProds Q] : UniqueProds E where
  uniqueMul_of_nonempty {A B} hA hB := by
    classical
    obtain ⟨qA, hqA, qB, hqB, hqUniq⟩ :=
      UniqueProds.uniqueMul_of_nonempty (hA.image π) (hB.image π)
    let A₀ : Finset E := A.filter fun a ↦ π a = qA
    let B₀ : Finset E := B.filter fun b ↦ π b = qB
    have hA₀ne : A₀.Nonempty := by
      obtain ⟨a, ha, hπa⟩ := mem_image.mp hqA
      exact ⟨a, mem_filter.mpr ⟨ha, hπa⟩⟩
    have hB₀ne : B₀.Nonempty := by
      obtain ⟨b, hb, hπb⟩ := mem_image.mp hqB
      exact ⟨b, mem_filter.mpr ⟨hb, hπb⟩⟩
    obtain ⟨a₀, ha₀⟩ := hA₀ne
    obtain ⟨b₀, hb₀⟩ := hB₀ne
    have hπa₀ : π a₀ = qA := (mem_filter.mp ha₀).2
    have hπb₀ : π b₀ = qB := (mem_filter.mp hb₀).2
    let toKerA : E → π.ker := fun a ↦
      if h : π a = qA then ⟨a * a₀⁻¹, by simp [MonoidHom.mem_ker, h, hπa₀]⟩ else 1
    let toKerB : E → π.ker := fun b ↦
      if h : π b = qB then ⟨a₀ * b * b₀⁻¹ * a₀⁻¹, by simp [MonoidHom.mem_ker, h, hπa₀, hπb₀]⟩ else 1
    let KA : Finset π.ker := A₀.image toKerA
    let KB : Finset π.ker := B₀.image toKerB
    have hKAne : KA.Nonempty := ⟨toKerA a₀, mem_image_of_mem _ ha₀⟩
    have hKBne : KB.Nonempty := ⟨toKerB b₀, mem_image_of_mem _ hb₀⟩
    obtain ⟨x, hx, y, hy, hkUniq⟩ :=
      UniqueProds.uniqueMul_of_nonempty hKAne hKBne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨haA, hπa⟩ := mem_filter.mp ha
    obtain ⟨hbB, hπb⟩ := mem_filter.mp hb
    refine ⟨a, haA, b, hbB, fun a' b' ha' hb' hmul ↦ ?_⟩
    have hπeq : π a' * π b' = qA * qB := by
      rw [← map_mul, hmul, map_mul, hπa, hπb]
    have hqeq := hqUniq (mem_image_of_mem π ha') (mem_image_of_mem π hb') hπeq
    have ha'₀ : a' ∈ A₀ := mem_filter.mpr ⟨ha', hqeq.1⟩
    have hb'₀ : b' ∈ B₀ := mem_filter.mpr ⟨hb', hqeq.2⟩
    have hkmul : toKerA a' * toKerB b' = toKerA a * toKerB b := by
      apply Subtype.ext
      change (toKerA a').1 * (toKerB b').1 = (toKerA a).1 * (toKerB b).1
      simp only [toKerA, toKerB, hqeq.1, hqeq.2, hπa, hπb, ↓reduceDIte]
      calc (a' * a₀⁻¹) * (a₀ * b' * b₀⁻¹ * a₀⁻¹)
          = a' * b' * b₀⁻¹ * a₀⁻¹ := by simp [mul_assoc]
        _ = a * b * b₀⁻¹ * a₀⁻¹ := by rw [hmul]
        _ = (a * a₀⁻¹) * (a₀ * b * b₀⁻¹ * a₀⁻¹) := by simp [mul_assoc]
    have hkeq := hkUniq (mem_image_of_mem toKerA ha'₀) (mem_image_of_mem toKerB hb'₀) hkmul
    have ha_eq : a' = a := by
      have h1 := congrArg Subtype.val hkeq.1
      simp only [toKerA, hqeq.1, hπa, ↓reduceDIte] at h1
      exact mul_right_cancel h1
    have hb_eq : b' = b := by
      have h2 := congrArg Subtype.val hkeq.2
      simp only [toKerB, hqeq.2, hπb, ↓reduceDIte] at h2
      have h2' := mul_right_cancel (mul_right_cancel h2)
      exact mul_left_cancel h2'
    exact ⟨ha_eq, hb_eq⟩

/-- `UniqueProds` is preserved by direct products. -/
theorem uniqueProds_prod {G H : Type*} [Group G] [Group H] [UniqueProds G] [UniqueProds H] :
    UniqueProds (G × H) := by
  let π : G × H →* H := MonoidHom.snd G H
  have heq : G ≃* π.ker :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨g, h⟩, hh⟩ ↦ by
        apply Subtype.ext
        exact Prod.ext rfl (Eq.symm hh)
      map_mul' := fun _ _ ↦ by apply Subtype.ext; simp }
  have _ : UniqueProds π.ker :=
    UPMech.Family.uniqueProds_of_injective heq.symm.toMonoidHom heq.symm.injective inferInstance
  exact uniqueProds_of_hom π

/-- `UniqueProds` passes to finite direct powers `Fin n → G`. -/
theorem uniqueProds_finFun {G : Type*} [Group G] [UniqueProds G] (n : ℕ) :
    UniqueProds (Fin n → G) := by
  induction n with
  | zero =>
    refine ⟨fun {A B} hA hB ↦ ?_⟩
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨a, ha, b, hb, fun a' b' _ _ _ ↦ ⟨Subsingleton.elim a' a, Subsingleton.elim b' b⟩⟩
  | succ n ih =>
    have _ := ih
    let e : (Fin (n + 1) → G) ≃* G × (Fin n → G) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨g, f⟩ ↦ by
          apply Prod.ext <;> simp
        map_mul' := fun f g ↦ by
          apply Prod.ext
          · rfl
          · rfl }
    have _ : UniqueProds (G × (Fin n → G)) := uniqueProds_prod
    exact UPMech.Family.uniqueProds_of_injective e.toMonoidHom e.injective inferInstance

/-- `UniqueProds` passes to the restricted direct product `finSuppSubgroup ι G`. -/
theorem uniqueProds_finSuppSubgroup {ι G : Type*} [Group G] [UniqueProds G] :
    UniqueProds (finSuppSubgroup ι G) := by
  classical
  refine ⟨fun {A B} hA hB ↦ ?_⟩
  let I : Finset ι := (A ∪ B).biUnion fun f ↦ f.2.toFinset
  let eI : I ≃ Fin I.card := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
  let proj : finSuppSubgroup ι G →* (Fin I.card → G) :=
    { toFun := fun f j ↦ f.1 (eI.symm j).1
      map_one' := by funext j; rfl
      map_mul' := fun f g ↦ by funext j; rfl }
  have hpinj : ∀ f ∈ A ∪ B, ∀ g ∈ A ∪ B, proj f = proj g → f = g := by
    intro f hf g hg heq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · have hval := congrFun heq (eI ⟨i, hi⟩)
      simpa [proj] using hval
    · have hf1 : f.1 i = 1 := by
        by_contra hne
        exact hi (mem_biUnion.mpr ⟨f, hf, f.2.mem_toFinset.mpr hne⟩)
      have hg1 : g.1 i = 1 := by
        by_contra hne
        exact hi (mem_biUnion.mpr ⟨g, hg, g.2.mem_toFinset.mpr hne⟩)
      rw [hf1, hg1]
  have _ : UniqueProds (Fin I.card → G) := uniqueProds_finFun I.card
  obtain ⟨u, hu, v, hv, huniq⟩ :=
    UniqueProds.uniqueMul_of_nonempty (hA.image proj) (hB.image proj)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  refine ⟨a, ha, b, hb, fun a' b' ha' hb' hmul ↦ ?_⟩
  have hpmul : proj a' * proj b' = proj a * proj b := by
    rw [← map_mul, ← map_mul, hmul]
  have hpeq := huniq (mem_image_of_mem proj ha') (mem_image_of_mem proj hb') hpmul
  exact ⟨hpinj a' (mem_union_left _ ha') a (mem_union_left _ ha) hpeq.1,
    hpinj b' (mem_union_right _ hb') b (mem_union_right _ hb) hpeq.2⟩

/-! ### Part 1: Theorem 3 (Superadditivity under direct products) -/

/-- Phase-2 product composition of mate trees: `HasMateTree A a k S_G T_G` and
`HasMateTree B b l S_H T_H` combine into `HasMateTree (A ×ˢ B) (a, b) (k + l) S T` for any
`S ⊆ S_G ×ˢ S_H` and `T ⊆ T_G ×ˢ T_H`. -/
private lemma hasMateTree_prod_add {G : Type u} {H : Type v} [Group G] [Group H]
    [DecidableEq G] [DecidableEq H] [DecidableEq (G × H)]
    {A : Finset G} {B : Finset H} {a : G} {b : H} :
    ∀ (m k l : ℕ), k + l = m →
      ∀ {SG TG : Finset G} {SH TH : Finset H} {S T : Finset (G × H)},
        HasMateTree A a k SG TG →
        HasMateTree B b l SH TH →
        S ⊆ SG ×ˢ SH → T ⊆ TG ×ˢ TH →
        HasMateTree (A ×ˢ B) (a, b) m S T := by
  intro m
  induction m with
  | zero =>
    intro k l hkl SG TG SH TH S T hG hH hS hT
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    intro s hs t ht
    obtain ⟨hs1, hs2⟩ := mem_product.mp (hS hs)
    obtain ⟨ht1, ht2⟩ := mem_product.mp (hT ht)
    exact mem_product.mpr ⟨hG s.1 hs1 t.1 ht1, hH s.2 hs2 t.2 ht2⟩
  | succ m ih =>
    intro k l hkl SG TG SH TH S T hG hH hS hT
    refine ⟨?_, ?_⟩
    · intro s hs t ht
      obtain ⟨hs1, hs2⟩ := mem_product.mp (hS hs)
      obtain ⟨ht1, ht2⟩ := mem_product.mp (hT ht)
      exact mem_product.mpr
        ⟨hasMateTree_mem hG s.1 hs1 t.1 ht1, hasMateTree_mem hH s.2 hs2 t.2 ht2⟩
    · intro x hx y hy
      obtain ⟨hx1, hx2⟩ := mem_product.mp (hS hx)
      obtain ⟨hy1, hy2⟩ := mem_product.mp (hT hy)
      cases k with
      | succ k' =>
        obtain ⟨h₁, hh₁, hsubG⟩ := hG.2 x.1 hx1 y.1 hy1
        refine ⟨(h₁, 1), fun h1 ↦ hh₁ (congrArg Prod.fst h1), ?_⟩
        refine ih k' l (by omega) hsubG hH ?_ ?_
        · refine insert_subset ?_
            (hS.trans (product_subset_product (subset_insert _ _) Subset.rfl))
          exact mem_product.mpr ⟨mem_insert_self _ _, by simpa using hx2⟩
        · refine insert_subset ?_
            (hT.trans (product_subset_product (subset_insert _ _) Subset.rfl))
          exact mem_product.mpr ⟨mem_insert_self _ _, by simpa using hy2⟩
      | zero =>
        cases l with
        | zero => omega
        | succ l' =>
          obtain ⟨h₂, hh₂, hsubH⟩ := hH.2 x.2 hx2 y.2 hy2
          refine ⟨(1, h₂), fun h1 ↦ hh₂ (congrArg Prod.snd h1), ?_⟩
          refine ih 0 l' (by omega) hG hsubH ?_ ?_
          · refine insert_subset ?_
              (hS.trans (product_subset_product Subset.rfl (subset_insert _ _)))
            exact mem_product.mpr ⟨by simpa using hx1, mem_insert_self _ _⟩
          · refine insert_subset ?_
              (hT.trans (product_subset_product Subset.rfl (subset_insert _ _)))
            exact mem_product.mpr ⟨by simpa using hy1, mem_insert_self _ _⟩

/-- **Theorem 3 (Superadditivity under direct products)**: a depth-`k` obstacle `A` in `G` and a
depth-`l` obstacle `B` in `H` combine into a depth-`(k + l + 1)` obstacle `A ×ˢ B` in `G × H`;
consequently `pairingDepth G + pairingDepth H ≤ pairingDepth (G × H)` for all countable groups. -/
theorem isDepthObstacle_prod :
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] {k l : ℕ}
      {A : Finset G} {B : Finset H},
      IsDepthObstacle k A → IsDepthObstacle l B →
      IsDepthObstacle (k + l + 1) (A ×ˢ B)) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] [Countable G] [Countable H],
      pairingDepth G + pairingDepth H ≤ pairingDepth (G × H)) := by
  have hobs : ∀ {G : Type u} {H : Type v} [Group G] [Group H] {k l : ℕ}
      {A : Finset G} {B : Finset H},
      IsDepthObstacle k A → IsDepthObstacle l B →
      IsDepthObstacle (k + l + 1) (A ×ˢ B) := by
    intro G H _ _ k l A B hA hB
    let _ : DecidableEq G := Classical.decEq G
    let _ : DecidableEq H := Classical.decEq H
    let _ : DecidableEq (G × H) := Classical.decEq (G × H)
    refine ⟨hA.1.product hB.1, ?_⟩
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨g₁, hg₁, htreeA⟩ := hA.2 a ha
    obtain ⟨g₂, hg₂, htreeB⟩ := hB.2 b hb
    refine ⟨(g₁, 1), fun h1 ↦ hg₁ (congrArg Prod.fst h1), ?_, ?_⟩
    · intro s hs t ht
      simp only [mem_insert, mem_singleton] at hs ht
      have hs1 : s.1 ∈ ({1, g₁} : Finset G) := by
        rcases hs with rfl | rfl <;> simp
      have ht1 : t.1 ∈ ({1, g₁} : Finset G) := by
        rcases ht with rfl | rfl <;> simp
      have hs2 : s.2 = 1 := by rcases hs with rfl | rfl <;> rfl
      have ht2 : t.2 = 1 := by rcases ht with rfl | rfl <;> rfl
      refine mem_product.mpr ⟨hasMateTree_mem htreeA s.1 hs1 t.1 ht1, ?_⟩
      change s.2⁻¹ * t.2 * b ∈ B
      simpa [hs2, ht2] using hb
    · intro x hx y hy
      refine ⟨(1, g₂), fun h1 ↦ hg₂ (congrArg Prod.snd h1), ?_⟩
      refine hasMateTree_prod_add (k + l) k l rfl htreeA htreeB ?_ ?_
      · intro s hs
        simp only [mem_insert, mem_singleton] at hx hs
        rcases hs with rfl | rfl | rfl
        · rcases hx with rfl | rfl
          · exact mem_product.mpr ⟨by simp, by simp⟩
          · exact mem_product.mpr ⟨by simp, by simp⟩
        · exact mem_product.mpr ⟨by simp, by simp⟩
        · exact mem_product.mpr ⟨by simp, by simp⟩
      · intro t ht
        simp only [mem_insert, mem_singleton] at hy ht
        rcases ht with rfl | rfl | rfl
        · rcases hy with rfl | rfl
          · exact mem_product.mpr ⟨by simp, by simp⟩
          · exact mem_product.mpr ⟨by simp, by simp⟩
        · exact mem_product.mpr ⟨by simp, by simp⟩
        · exact mem_product.mpr ⟨by simp, by simp⟩
  refine ⟨hobs, ?_⟩
  intro G H _ _ _ _
  by_cases htop : pairingDepth (G × H) = ⊤
  · rw [htop]; exact le_top
  have hlt_top : pairingDepth (G × H) < ⊤ := lt_top_iff_ne_top.mpr htop
  have hleG : pairingDepth G ≤ pairingDepth (G × H) :=
    DepthInv.Basic.pairingDepth_le_of_injective (MonoidHom.inl G H)
      (fun _ _ h ↦ congrArg Prod.fst h)
  have hleH : pairingDepth H ≤ pairingDepth (G × H) :=
    DepthInv.Basic.pairingDepth_le_of_injective (MonoidHom.inr G H)
      (fun _ _ h ↦ congrArg Prod.snd h)
  have hG_lt : pairingDepth G < ⊤ := lt_of_le_of_lt hleG hlt_top
  have hH_lt : pairingDepth H < ⊤ := lt_of_le_of_lt hleH hlt_top
  lift pairingDepth G to ℕ using hG_lt.ne with a ha
  lift pairingDepth H to ℕ using hH_lt.ne with b hb
  cases a with
  | zero =>
    simpa [← hb] using hleH
  | succ k =>
    cases b with
    | zero =>
      simpa [← ha] using hleG
    | succ l =>
      have h2G : NoOrderTwo G := ((pairingDepth_le_coe_iff (k + 1)).mp ha.symm.le).1
      have h2H : NoOrderTwo H := ((pairingDepth_le_coe_iff (l + 1)).mp hb.symm.le).1
      have hnotG : ¬ pairingDepth G ≤ (k : ℕ∞) := by
        rw [← ha]; exact_mod_cast Nat.not_succ_le_self k
      have hnotH : ¬ pairingDepth H ≤ (l : ℕ∞) := by
        rw [← hb]; exact_mod_cast Nat.not_succ_le_self l
      rw [(DepthStrict.Duality.pairingDepth_le_iff_no_isDepthObstacle G k).2] at hnotG
      rw [(DepthStrict.Duality.pairingDepth_le_iff_no_isDepthObstacle H l).2] at hnotH
      have hexA : ∃ A : Finset G, IsDepthObstacle k A := by
        by_contra hnone
        push Not at hnone
        exact hnotG ⟨h2G, hnone⟩
      have hexB : ∃ B : Finset H, IsDepthObstacle l B := by
        by_contra hnone
        push Not at hnone
        exact hnotH ⟨h2H, hnone⟩
      obtain ⟨A, hA⟩ := hexA
      obtain ⟨B, hB⟩ := hexB
      have hprod : IsDepthObstacle (k + l + 1) (A ×ˢ B) := hobs hA hB
      have hgt : ((k + l + 1 : ℕ) : ℕ∞) < pairingDepth (G × H) :=
        (DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle (G := G × H)).2.2.2
          (k + l + 1) (A ×ˢ B) hprod
      have hge : ((k + l + 2 : ℕ) : ℕ∞) ≤ pairingDepth (G × H) :=
        enat_succ_le_of_lt hgt
      have hsum : ((k + 1 : ℕ) : ℕ∞) + ((l + 1 : ℕ) : ℕ∞) = ((k + l + 2 : ℕ) : ℕ∞) := by
        norm_cast; omega
      rwa [hsum]

/-! ### Part 2: Theorem 4 (Arbitrary-depth obstacles in finite direct powers) -/

/-- **Theorem 4 (Arbitrary-depth obstacles in finite direct powers)**: `UniqueProds` passes to
finite direct powers `Fin n → G`, and any ravel `R` in `G` yields an explicit depth-`(n - 1)`
obstacle `R^n` in `Fin n → G`, forcing `(n : ℕ∞) ≤ pairingDepth (Fin n → G)`. -/
theorem isDepthObstacle_finFun_of_isRavel {G : Type u} [Group G] :
    (UniqueProds G → ∀ n : ℕ, UniqueProds (Fin n → G)) ∧
    (∀ (n : ℕ) (_ : 1 ≤ n) (R : Finset G), Collision.IsRavel R →
      IsDepthObstacle (n - 1) (Fintype.piFinset fun _ : Fin n ↦ R) ∧
      (n : ℕ∞) ≤ pairingDepth (Fin n → G)) := by
  refine ⟨fun hup n ↦ @uniqueProds_finFun G _ hup n, ?_⟩
  intro n hn R hR
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hobs0 : IsDepthObstacle 0 R :=
    ((DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle (G := G)).1 R).mpr hR
  have hstep : ∀ k : ℕ, IsDepthObstacle k (Fintype.piFinset fun _ : Fin (k + 1) ↦ R) := by
    intro k
    induction k with
    | zero =>
      let e : G ≃* (Fin 1 → G) :=
        { toFun := fun g _ ↦ g
          invFun := fun f ↦ f 0
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ by
            funext i
            have hi : i = 0 := Subsingleton.elim i 0
            rw [hi]
          map_mul' := fun _ _ ↦ rfl }
      have himg : R.map ⟨e.toMonoidHom, e.injective⟩ =
          Fintype.piFinset (fun _ : Fin 1 ↦ R) := by
        ext f
        simp only [mem_map, Fintype.mem_piFinset]
        constructor
        · rintro ⟨g, hg, rfl⟩ _
          exact hg
        · intro hf
          refine ⟨f 0, hf 0, ?_⟩
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi]
          rfl
      rw [← himg]
      exact isDepthObstacle_map e.toMonoidHom e.injective hobs0
    | succ k ih =>
      let e : G × (Fin (k + 1) → G) ≃* (Fin (k + 2) → G) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          left_inv := fun ⟨g, f⟩ ↦ by apply Prod.ext <;> simp
          right_inv := fun f ↦ by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          map_mul' := fun p q ↦ by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      have himg : (R ×ˢ Fintype.piFinset (fun _ : Fin (k + 1) ↦ R)).map
            ⟨e.toMonoidHom, e.injective⟩ =
          Fintype.piFinset (fun _ : Fin (k + 2) ↦ R) := by
        ext f
        simp only [mem_map, mem_product, Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨g, v⟩, ⟨hg, hv⟩, rfl⟩ i
          exact Fin.cases hg hv i
        · intro hf
          refine ⟨(f 0, fun i ↦ f i.succ), ⟨hf 0, fun i ↦ hf i.succ⟩, ?_⟩
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [e]
      have hprod : IsDepthObstacle (0 + k + 1)
          (R ×ˢ Fintype.piFinset (fun _ : Fin (k + 1) ↦ R)) :=
        isDepthObstacle_prod.1 hobs0 ih
      have heq : 0 + k + 1 = k + 1 := by omega
      rw [heq] at hprod
      rw [← himg]
      exact isDepthObstacle_map e.toMonoidHom e.injective hprod
  have hobs_m : IsDepthObstacle m (Fintype.piFinset fun _ : Fin (m + 1) ↦ R) := hstep m
  have hgt : (m : ℕ∞) < pairingDepth (Fin (m + 1) → G) :=
    (DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle (G := Fin (m + 1) → G)).2.2.2
      m _ hobs_m
  exact ⟨by simpa using hobs_m, enat_succ_le_of_lt hgt⟩

/-! ### Part 3: Theorem 5 (Extension invariance under diffuse quotients) -/

/-- Pulling a `HasMateTree` in `E` down to an extremal fiber `A₀ = {x ∈ A | π x = q₀}` and then
shifting into `π.ker`. -/
private lemma hasMateTree_ker_of_extremal {E : Type u} {Q : Type v} [Group E] [Group Q]
    [DecidableEq E] [DecidableEq Q]
    (π : E →* Q) [DecidableEq π.ker] {A : Finset E} {q₀ : Q}
    (hext : Collision.IsExtremal (A.image π) q₀)
    {e₀ : E} (he₀π : π e₀ = q₀) :
    let B : Finset π.ker := (A.filter fun x ↦ π x = q₀).image fun x ↦
      if h : π x = q₀ then ⟨x * e₀⁻¹, by simp [MonoidHom.mem_ker, h, he₀π]⟩ else 1
    ∀ (k : ℕ) (a : E) (haπ : π a = q₀) (S T : Finset π.ker),
      HasMateTree A a k (S.image Subtype.val) (T.image Subtype.val) →
      HasMateTree B ⟨a * e₀⁻¹, by simp [MonoidHom.mem_ker, haπ, he₀π]⟩ k S T := by
  intro B k
  have hmemB : ∀ (x : E) (hxA : x ∈ A) (hxπ : π x = q₀),
      (⟨x * e₀⁻¹, by simp [MonoidHom.mem_ker, hxπ, he₀π]⟩ : π.ker) ∈ B := by
    intro x hxA hxπ
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hxA, hxπ⟩, ?_⟩
    simp [hxπ]
  induction k with
  | zero =>
    intro a haπ S T htree s hs t ht
    have hmemA : s.1⁻¹ * t.1 * a ∈ A :=
      htree s.1 (mem_image_of_mem Subtype.val hs) t.1 (mem_image_of_mem Subtype.val ht)
    have hπ : π (s.1⁻¹ * t.1 * a) = q₀ := by
      have hs1 : π s.1 = 1 := s.2
      have ht1 : π t.1 = 1 := t.2
      simp [map_mul, map_inv, hs1, ht1, haπ]
    have hEq : s⁻¹ * t * ⟨a * e₀⁻¹, by simp [MonoidHom.mem_ker, haπ, he₀π]⟩ =
        ⟨s.1⁻¹ * t.1 * a * e₀⁻¹, by simp [MonoidHom.mem_ker, hπ, he₀π]⟩ := by
      apply Subtype.ext
      change s.1⁻¹ * t.1 * (a * e₀⁻¹) = s.1⁻¹ * t.1 * a * e₀⁻¹
      simp [mul_assoc]
    rw [hEq]
    exact hmemB _ hmemA hπ
  | succ k ih =>
    intro a haπ S T ⟨h0, hstep⟩
    refine ⟨?_, ?_⟩
    · intro s hs t ht
      have hmemA : s.1⁻¹ * t.1 * a ∈ A :=
        h0 s.1 (mem_image_of_mem Subtype.val hs) t.1 (mem_image_of_mem Subtype.val ht)
      have hπ : π (s.1⁻¹ * t.1 * a) = q₀ := by
        have hs1 : π s.1 = 1 := s.2
        have ht1 : π t.1 = 1 := t.2
        simp [map_mul, map_inv, hs1, ht1, haπ]
      have hEq : s⁻¹ * t * ⟨a * e₀⁻¹, by simp [MonoidHom.mem_ker, haπ, he₀π]⟩ =
          ⟨s.1⁻¹ * t.1 * a * e₀⁻¹, by simp [MonoidHom.mem_ker, hπ, he₀π]⟩ := by
        apply Subtype.ext
        change s.1⁻¹ * t.1 * (a * e₀⁻¹) = s.1⁻¹ * t.1 * a * e₀⁻¹
        simp [mul_assoc]
      rw [hEq]
      exact hmemB _ hmemA hπ
    · intro x hx y hy
      obtain ⟨h, hh, hsub⟩ :=
        hstep x.1 (mem_image_of_mem Subtype.val hx) y.1 (mem_image_of_mem Subtype.val hy)
      have hsub_mem := hasMateTree_mem hsub
      have hx1 : π x.1 = 1 := x.2
      have hy1 : π y.1 = 1 := y.2
      have h1 : π h * q₀ ∈ A.image π := by
        have hm := hsub_mem x.1 (mem_insert_of_mem (mem_image_of_mem Subtype.val hx))
          (h * y.1) (mem_insert_self _ _)
        refine mem_image.mpr ⟨x.1⁻¹ * (h * y.1) * a, hm, ?_⟩
        simp [map_mul, map_inv, hx1, hy1, haπ]
      have h2 : (π h)⁻¹ * q₀ ∈ A.image π := by
        have hm := hsub_mem (h * x.1) (mem_insert_self _ _)
          y.1 (mem_insert_of_mem (mem_image_of_mem Subtype.val hy))
        refine mem_image.mpr ⟨(h * x.1)⁻¹ * y.1 * a, hm, ?_⟩
        simp [map_mul, map_inv, hx1, hy1, haπ]
      have hπh : π h = 1 := hext.eq_one_of_mul_mem h1 h2
      let hK : π.ker := ⟨h, hπh⟩
      have hhK : hK ≠ 1 := fun heq ↦ hh (congrArg Subtype.val heq)
      refine ⟨hK, hhK, ih a haπ (insert (hK * x) S) (insert (hK * y) T) ?_⟩
      simpa [image_insert, hK] using hsub

/-- **Theorem 5 (Extension invariance under diffuse quotients)**: for any homomorphism `π : E →* Q`
into a diffuse group `Q`, `E` contains a depth-`k` obstacle if and only if `π.ker` does, and when
`E` is countable, `pairingDepth E = pairingDepth π.ker`. -/
theorem pairingDepth_extension_diffuse {E : Type u} {Q : Type v} [Group E] [Group Q]
    (π : E →* Q) [Collision.Diffuse Q] :
    (∀ k : ℕ, (∃ A : Finset E, IsDepthObstacle k A) ↔
      (∃ B : Finset π.ker, IsDepthObstacle k B)) ∧
    (Countable E → pairingDepth E = pairingDepth π.ker) := by
  let _ : DecidableEq E := Classical.decEq E
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableEq π.ker := Classical.decEq π.ker
  have hobs : ∀ k : ℕ, (∃ A : Finset E, IsDepthObstacle k A) ↔
      (∃ B : Finset π.ker, IsDepthObstacle k B) := by
    intro k
    constructor
    · rintro ⟨A, hAne, hA⟩
      obtain ⟨q₀, hq₀⟩ := Collision.Diffuse.exists_isExtremal (hAne.image π)
      obtain ⟨e₀, he₀A, he₀π⟩ := mem_image.mp hq₀.1
      let B : Finset π.ker := (A.filter fun x ↦ π x = q₀).image fun x ↦
        if h : π x = q₀ then ⟨x * e₀⁻¹, by simp [MonoidHom.mem_ker, h, he₀π]⟩ else 1
      have hBne : B.Nonempty := by
        refine ⟨⟨e₀ * e₀⁻¹, by simp⟩,
          mem_image.mpr ⟨e₀, mem_filter.mpr ⟨he₀A, he₀π⟩, by simp [he₀π]⟩⟩
      refine ⟨B, hBne, fun b hb ↦ ?_⟩
      obtain ⟨a, haF, hab⟩ := mem_image.mp hb
      obtain ⟨haA, haπ⟩ := mem_filter.mp haF
      have hba : b = ⟨a * e₀⁻¹, by simp [MonoidHom.mem_ker, haπ, he₀π]⟩ := by
        simpa [haπ] using hab.symm
      subst hba
      obtain ⟨g, hg, htree⟩ := hA a haA
      have hmem := hasMateTree_mem htree
      have hg1 : π g * q₀ ∈ A.image π := by
        have hm : g * a ∈ A := by simpa using hmem 1 (by simp) g (by simp)
        exact mem_image.mpr ⟨g * a, hm, by rw [map_mul, haπ]⟩
      have hg2 : (π g)⁻¹ * q₀ ∈ A.image π := by
        have hm : g⁻¹ * a ∈ A := by simpa using hmem g (by simp) 1 (by simp)
        exact mem_image.mpr ⟨g⁻¹ * a, hm, by rw [map_mul, map_inv, haπ]⟩
      have hπg : π g = 1 := hq₀.eq_one_of_mul_mem hg1 hg2
      let gK : π.ker := ⟨g, hπg⟩
      have hgK : gK ≠ 1 := fun heq ↦ hg (congrArg Subtype.val heq)
      refine ⟨gK, hgK, hasMateTree_ker_of_extremal π hq₀ he₀π k a haπ {1, gK} {1, gK} ?_⟩
      have himg : ({1, gK} : Finset π.ker).image Subtype.val = {1, g} := by
        simp [image_insert, gK]
      rwa [himg]
    · rintro ⟨B, hB⟩
      exact ⟨B.map ⟨π.ker.subtype, Subtype.val_injective⟩,
        isDepthObstacle_map π.ker.subtype Subtype.val_injective hB⟩
  refine ⟨hobs, fun hcnt ↦ ?_⟩
  have _ := hcnt
  have _ : Countable π.ker := inferInstance
  have h2iff : NoOrderTwo E ↔ NoOrderTwo π.ker := by
    constructor
    · exact noOrderTwo_of_injective π.ker.subtype Subtype.val_injective
    · intro h2K x hx
      have hπx : π x = 1 := by
        have h2Q : NoOrderTwo Q := noOrderTwo_of_isMulTorsionFree
        exact h2Q (π x) (by rw [← map_mul, hx, map_one])
      have hxK : (⟨x, hπx⟩ : π.ker) = 1 := h2K ⟨x, hπx⟩ (Subtype.ext hx)
      exact congrArg Subtype.val hxK
  have hle_iff : ∀ k : ℕ, pairingDepth E ≤ (k : ℕ∞) ↔ pairingDepth π.ker ≤ (k : ℕ∞) := by
    intro k
    rw [(DepthStrict.Duality.pairingDepth_le_iff_no_isDepthObstacle E k).2,
      (DepthStrict.Duality.pairingDepth_le_iff_no_isDepthObstacle π.ker k).2, h2iff]
    refine and_congr_right fun _ ↦ ?_
    have hnot := (hobs k).not
    push Not at hnot
    exact hnot
  apply le_antisymm
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
    exact (hle_iff k).mpr ((pairingDepth_le_coe_iff k).mpr hk)
  · exact DepthInv.Basic.pairingDepth_le_of_injective π.ker.subtype Subtype.val_injective

/-! ### Part 4: Theorem 6 (Arbitrary-rank free-abelian product stability) -/

section ProdFreeAbelian

/-- Radial compression mapping `ℂ` injectively into `{1 ≤ ‖w‖ < 2}` while preserving norm order. -/
private noncomputable def compressC (z : ℂ) : ℂ :=
  if z = 0 then 1
  else (((1 + ‖z‖ / (1 + ‖z‖)) / ‖z‖ : ℝ) : ℂ) * z

private lemma norm_compressC (z : ℂ) :
    ‖compressC z‖ = 1 + ‖z‖ / (1 + ‖z‖) := by
  by_cases hz : z = 0
  · simp [compressC, hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcoeff : 0 ≤ (1 + ‖z‖ / (1 + ‖z‖)) / ‖z‖ := by positivity
    dsimp only [compressC]
    rw [ite_eq_right fun h ↦ (hz h).elim, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff,
      div_mul_cancel₀ _ hpos.ne']

private lemma one_le_norm_compressC (z : ℂ) : 1 ≤ ‖compressC z‖ := by
  rw [norm_compressC]
  have : 0 ≤ ‖z‖ / (1 + ‖z‖) := by positivity
  linarith

private lemma norm_compressC_lt_two (z : ℂ) : ‖compressC z‖ < 2 := by
  rw [norm_compressC]
  have h1 : 0 < 1 + ‖z‖ := by positivity
  have h2 : ‖z‖ / (1 + ‖z‖) < 1 := (div_lt_one h1).mpr (by linarith)
  linarith

private lemma norm_compressC_le_iff (u v : ℂ) :
    ‖compressC u‖ ≤ ‖compressC v‖ ↔ ‖u‖ ≤ ‖v‖ := by
  rw [norm_compressC, norm_compressC]
  have hu : 0 < 1 + ‖u‖ := by positivity
  have hv : 0 < 1 + ‖v‖ := by positivity
  constructor
  · intro h
    have h1 : ‖u‖ / (1 + ‖u‖) ≤ ‖v‖ / (1 + ‖v‖) := by linarith
    rw [div_le_div_iff₀ hu hv] at h1
    nlinarith
  · intro h
    have h1 : ‖u‖ / (1 + ‖u‖) ≤ ‖v‖ / (1 + ‖v‖) := by
      rw [div_le_div_iff₀ hu hv]
      nlinarith
    linarith

private lemma norm_compressC_lt_iff (u v : ℂ) :
    ‖compressC u‖ < ‖compressC v‖ ↔ ‖u‖ < ‖v‖ := by
  rw [← not_le, ← not_le, norm_compressC_le_iff]

private lemma compressC_injective : Function.Injective compressC := by
  intro u v huv
  have hnorm_eq : ‖u‖ = ‖v‖ := le_antisymm
    ((norm_compressC_le_iff u v).mp (by rw [huv]))
    ((norm_compressC_le_iff v u).mp (by rw [huv]))
  by_cases hu : u = 0
  · subst hu
    rw [norm_zero] at hnorm_eq
    exact (norm_eq_zero.mp hnorm_eq.symm).symm
  · have hv : v ≠ 0 := fun hv0 ↦ hu (norm_eq_zero.mp (hnorm_eq.trans (by rw [hv0, norm_zero])))
    dsimp only [compressC] at huv
    rw [ite_eq_right (fun h ↦ (hu h).elim), ite_eq_right (fun h ↦ (hv h).elim), hnorm_eq] at huv
    have hcoeff_ne : (((1 + ‖v‖ / (1 + ‖v‖)) / ‖v‖ : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      positivity
    exact mul_left_cancel₀ hcoeff_ne huv

/-- Squared Euclidean norm `∑ i, (d i).natAbs ^ 2` on `ι →₀ ℤ`. -/
private def sqSum {ι : Type v} (d : ι →₀ ℤ) : ℕ :=
  d.sum fun _ c ↦ c.natAbs ^ 2

private lemma sqSum_eq_sum {ι : Type v} (d : ι →₀ ℤ) (I : Finset ι) (hI : d.support ⊆ I) :
    sqSum d = ∑ i ∈ I, (d i).natAbs ^ 2 := by
  dsimp only [sqSum]
  exact Finsupp.sum_of_support_subset d hI _ (fun _ _ ↦ by simp)

private lemma sqSum_neg {ι : Type v} (d : ι →₀ ℤ) : sqSum (-d) = sqSum d := by
  classical
  have h1 : (-d).support ⊆ d.support := by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (neg_ne_zero.mp (Finsupp.mem_support_iff.mp hi))
  rw [sqSum_eq_sum (-d) d.support h1, sqSum_eq_sum d d.support Subset.rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma sqSum_parallelogram {ι : Type v} (d c : ι →₀ ℤ) :
    sqSum (d + c) + sqSum (d - c) = 2 * sqSum d + 2 * sqSum c := by
  classical
  let I : Finset ι := d.support ∪ c.support
  have hd : d.support ⊆ I := subset_union_left
  have hc : c.support ⊆ I := subset_union_right
  have hdc : (d + c).support ⊆ I := Finsupp.support_add.trans Subset.rfl
  have hdmc : (d - c).support ⊆ I := by
    intro i hi
    have hne : d i - c i ≠ 0 := Finsupp.mem_support_iff.mp hi
    by_contra hnot
    simp only [I, mem_union, not_or, Finsupp.notMem_support_iff] at hnot
    exact hne (by rw [hnot.1, hnot.2, sub_zero])
  rw [sqSum_eq_sum (d + c) I hdc, sqSum_eq_sum (d - c) I hdmc,
    sqSum_eq_sum d I hd, sqSum_eq_sum c I hc, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
  zify
  rw [sq_abs, sq_abs, sq_abs, sq_abs]
  ring

private lemma sqSum_pos_of_ne_zero {ι : Type v} {c : ι →₀ ℤ} (hc : c ≠ 0) : 1 ≤ sqSum c := by
  classical
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
  obtain ⟨i, hi⟩ := hne
  have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have h1 : 1 ≤ (c i).natAbs ^ 2 := by
    have : 1 ≤ (c i).natAbs := Int.natAbs_pos.mpr hci
    nlinarith
  calc 1 ≤ (c i).natAbs ^ 2 := h1
    _ ≤ ∑ j ∈ c.support, (c j).natAbs ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (c j).natAbs ^ 2) (fun _ _ ↦ Nat.zero_le _) hi
    _ = sqSum c := (sqSum_eq_sum c c.support Subset.rfl).symm

/-- Exponential quadratic weight `2 ^ (sqSum d)` on `ι →₀ ℤ`. -/
private noncomputable def fWeight {ι : Type v} (d : ι →₀ ℤ) : ℝ :=
  (2 : ℝ) ^ (sqSum d)

private lemma fWeight_pos {ι : Type v} (d : ι →₀ ℤ) : 0 < fWeight d := by
  dsimp only [fWeight]; positivity

private lemma fWeight_step_contradiction {ι : Type v} {d c : ι →₀ ℤ} (hc : c ≠ 0) {u v w : ℂ}
    (h1 : fWeight (d + c) * ‖compressC u‖ ≤ fWeight d * ‖compressC w‖)
    (h2 : fWeight (d - c) * ‖compressC v‖ ≤ fWeight d * ‖compressC w‖) : False := by
  have hsum := sqSum_parallelogram d c
  have hc_pos : 1 ≤ sqSum c := sqSum_pos_of_ne_zero hc
  have hmax : sqSum d + 1 ≤ sqSum (d + c) ∨ sqSum d + 1 ≤ sqSum (d - c) := by omega
  have hw_lt : ‖compressC w‖ < 2 := norm_compressC_lt_two w
  rcases hmax with hge | hge
  · have hpow : 2 * fWeight d ≤ fWeight (d + c) := by
      dsimp only [fWeight]
      calc 2 * (2 : ℝ) ^ (sqSum d) = (2 : ℝ) ^ (sqSum d + 1) := (pow_succ' 2 _).symm
        _ ≤ (2 : ℝ) ^ (sqSum (d + c)) := pow_le_pow_right₀ (by norm_num) hge
    nlinarith [fWeight_pos d, one_le_norm_compressC u]
  · have hpow : 2 * fWeight d ≤ fWeight (d - c) := by
      dsimp only [fWeight]
      calc 2 * (2 : ℝ) ^ (sqSum d) = (2 : ℝ) ^ (sqSum d + 1) := (pow_succ' 2 _).symm
        _ ≤ (2 : ℝ) ^ (sqSum (d - c)) := pow_le_pow_right₀ (by norm_num) hge
    nlinarith [fWeight_pos d, one_le_norm_compressC v]

/-- Rapidly growing base weights used to separate any finite subset of `ι →₀ ℤ` by shifted
quadratic norms `sqSum (d + M)`. -/
private def growWeight (B : ℕ) : ℕ → ℕ
  | 0 => B
  | j + 1 => (j + 2) * (B + growWeight B j) ^ 2 + B

private lemma growWeight_ge (B j : ℕ) : B ≤ growWeight B j := by
  cases j <;> simp [growWeight]

private lemma growWeight_mono (B : ℕ) : Monotone (growWeight B) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  dsimp only [growWeight]
  have h1 : growWeight B j ≤ (B + growWeight B j) ^ 2 :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by norm_num) _)
  nlinarith

/-- Any finite subset `D ⊆ (ι →₀ ℤ)` admits a shift `M : ι →₀ ℤ` making `d ↦ sqSum (d + M)`
injective on `D`. -/
private lemma exists_shift_sqSum_injOn {ι : Type v} (D : Finset (ι →₀ ℤ)) :
    ∃ M : ι →₀ ℤ, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → sqSum (x + M) ≠ sqSum (y + M) := by
  classical
  let I : Finset ι := D.biUnion Finsupp.support
  let e : I ≃ Fin I.card := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
  let B : ℕ := D.sup (fun d ↦ I.sup fun i ↦ (d i).natAbs) + 1
  have hbound : ∀ d ∈ D, ∀ i : ι, (d i).natAbs < B := by
    intro d hd i
    by_cases hi : i ∈ I
    · have h1 : (d i).natAbs ≤ I.sup fun j ↦ (d j).natAbs :=
        le_sup (f := fun j ↦ (d j).natAbs) hi
      have h2 : (I.sup fun j ↦ (d j).natAbs) ≤ D.sup (fun d' ↦ I.sup fun j ↦ (d' j).natAbs) :=
        le_sup (f := fun d' : ι →₀ ℤ ↦ I.sup fun j ↦ (d' j).natAbs) hd
      dsimp only [B]; omega
    · have h0 : d i = 0 := Finsupp.notMem_support_iff.mp fun hsup ↦
        hi (mem_biUnion.mpr ⟨d, hd, hsup⟩)
      simp [h0, B]
  let M : ι →₀ ℤ :=
    { support := I
      toFun := fun i ↦ if h : i ∈ I then (growWeight B (e ⟨i, h⟩).1 : ℤ) else 0
      mem_support_toFun := fun i ↦ by
        by_cases h : i ∈ I
        · simp only [h, ↓reduceDIte, ne_eq, Int.natCast_eq_zero, true_iff]
          have hge : B ≤ growWeight B (e ⟨i, h⟩).1 := growWeight_ge B _
          have hpos : 0 < growWeight B (e ⟨i, h⟩).1 := lt_of_lt_of_le (Nat.succ_pos _) hge
          exact hpos.ne'
        · simp [h] }
  have hsum_I : ∀ d ∈ D, sqSum (d + M) =
      ∑ j : Fin I.card, (d (e.symm j).1 + (growWeight B j.1 : ℤ)).natAbs ^ 2 := by
    intro d hd
    have hsupp : (d + M).support ⊆ I := by
      refine Finsupp.support_add.trans (union_subset ?_ Subset.rfl)
      intro i hi
      exact mem_biUnion.mpr ⟨d, hd, hi⟩
    rw [sqSum_eq_sum (d + M) I hsupp, ← Finset.sum_coe_sort I]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp only [Finsupp.coe_add, Pi.add_apply, Equiv.symm_apply_apply]
    have hx : x.1 ∈ I := x.2
    simp [M, hx]
  -- Helper: if `x, y ∈ D` differ at some coordinate and `x (i_j) < y (i_j)` at the largest
  -- differing index `j`, then `sqSum (x + M) < sqSum (y + M)`.
  have hlt_of_max : ∀ x ∈ D, ∀ y ∈ D, ∀ j : Fin I.card,
      x (e.symm j).1 < y (e.symm j).1 →
      (∀ t : Fin I.card, j < t → x (e.symm t).1 = y (e.symm t).1) →
      sqSum (x + M) < sqSum (y + M) := by
    intro x hx y hy j hxy htop
    rw [hsum_I x hx, hsum_I y hy]
    let fX (t : Fin I.card) : ℕ := (x (e.symm t).1 + (growWeight B t.1 : ℤ)).natAbs ^ 2
    let fY (t : Fin I.card) : ℕ := (y (e.symm t).1 + (growWeight B t.1 : ℤ)).natAbs ^ 2
    have hsplit : ∀ f : Fin I.card → ℕ,
        ∑ t : Fin I.card, f t =
          (∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j), f t) + f j +
          (∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ j < t), f t) := by
      intro f
      have hdisj1 : Disjoint (Finset.univ.filter (fun t : Fin I.card ↦ t < j)) {j} := by
        simp
      have hdisj2 : Disjoint
          ((Finset.univ.filter (fun t : Fin I.card ↦ t < j)) ∪ {j})
          (Finset.univ.filter (fun t : Fin I.card ↦ j < t)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at ht1 ht2
        rcases ht1 with hlt | rfl
        · exact (lt_trans hlt ht2).false
        · exact lt_irrefl _ ht2
      have hunion :
          ((Finset.univ.filter (fun t : Fin I.card ↦ t < j)) ∪ {j}) ∪
          (Finset.univ.filter (fun t : Fin I.card ↦ j < t)) = Finset.univ := by
        ext t
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, iff_true]
        rcases lt_trichotomy t j with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    rw [hsplit fX, hsplit fY]
    have htail_eq :
        (∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ j < t), fX t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ j < t), fY t :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp only [fX, fY, htop t (mem_filter.mp ht).2]
    rw [htail_eq]
    have hxB : (x (e.symm j).1).natAbs < B := hbound x hx _
    have hyB : (y (e.symm j).1).natAbs < B := hbound y hy _
    have hj_ge : B ≤ growWeight B j.1 := growWeight_ge B j.1
    set aN : ℕ := (x (e.symm j).1 + (growWeight B j.1 : ℤ)).natAbs
    set bN : ℕ := (y (e.symm j).1 + (growWeight B j.1 : ℤ)).natAbs
    have ha_pos : growWeight B j.1 - B < aN := by
      have h1 : (growWeight B j.1 : ℤ) - (B : ℤ) < x (e.symm j).1 + (growWeight B j.1 : ℤ) := by
        omega
      omega
    have hab : aN + 1 ≤ bN := by omega
    have hdiff : 2 * aN + 1 ≤ fY j - fX j := by
      change 2 * aN + 1 ≤ bN ^ 2 - aN ^ 2
      have hsq : aN ^ 2 + (2 * aN + 1) ≤ bN ^ 2 := by nlinarith
      omega
    have hle_j : fX j ≤ fY j := by
      change aN ^ 2 ≤ bN ^ 2
      nlinarith
    have hhead : (∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j), fX t) < fY j - fX j := by
      cases hj0 : j.1 with
      | zero =>
        have hempty : Finset.univ.filter (fun t : Fin I.card ↦ t < j) = ∅ := by
          ext t
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
          exact Fin.le_iff_val_le_val.mpr (by omega)
        rw [hempty, Finset.sum_empty]
        omega
      | succ j' =>
        have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j),
            fX t ≤ (B + growWeight B j') ^ 2 := by
          intro t ht
          have hlt_t : t.1 ≤ j' := by
            have := Fin.lt_def.mp (mem_filter.mp ht).2
            omega
          have hmono_t : growWeight B t.1 ≤ growWeight B j' := growWeight_mono B hlt_t
          have hxtB : (x (e.symm t).1).natAbs < B := hbound x hx _
          have hle_abs : (x (e.symm t).1 + (growWeight B t.1 : ℤ)).natAbs ≤
              B + growWeight B j' := by omega
          exact Nat.pow_le_pow_left hle_abs 2
        have hcard_le : (Finset.univ.filter (fun t : Fin I.card ↦ t < j)).card ≤ j' + 1 := by
          have hinj : ∀ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j),
              t.1 ∈ Finset.range (j' + 1) := by
            intro t ht
            have := Fin.lt_def.mp (mem_filter.mp ht).2
            exact Finset.mem_range.mpr (by omega)
          calc (Finset.univ.filter (fun t : Fin I.card ↦ t < j)).card
              = ((Finset.univ.filter (fun t : Fin I.card ↦ t < j)).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range (j' + 1)).card :=
                Finset.card_le_card fun n hn ↦ by
                  obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
                  exact hinj t ht
            _ = j' + 1 := Finset.card_range _
        have hsum_le : (∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j), fX t) ≤
            (j' + 1) * (B + growWeight B j') ^ 2 := by
          calc (∑ t ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j), fX t)
              ≤ ∑ _ ∈ Finset.univ.filter (fun t : Fin I.card ↦ t < j),
                  (B + growWeight B j') ^ 2 := Finset.sum_le_sum hterm
            _ = (Finset.univ.filter (fun t : Fin I.card ↦ t < j)).card *
                  (B + growWeight B j') ^ 2 := Finset.sum_const _
            _ ≤ (j' + 1) * (B + growWeight B j') ^ 2 := Nat.mul_le_mul_right _ hcard_le
        have hgrow : growWeight B j.1 = (j' + 2) * (B + growWeight B j') ^ 2 + B := by
          rw [hj0]; rfl
        have hpos_sq : 1 ≤ (B + growWeight B j') ^ 2 :=
          Nat.one_le_pow 2 _ (by dsimp only [B]; omega)
        have hlt_mul : (j' + 1) * (B + growWeight B j') ^ 2 <
            (j' + 2) * (B + growWeight B j') ^ 2 := by nlinarith
        omega
    omega
  refine ⟨M, fun x hx y hy hne ↦ ?_⟩
  let diff : Finset (Fin I.card) := Finset.univ.filter fun t : Fin I.card ↦
    x (e.symm t).1 ≠ y (e.symm t).1
  have hdiff_ne : diff.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext i
    by_cases hi : i ∈ I
    · have hnot : e ⟨i, hi⟩ ∉ diff := by rw [hempty]; simp
      simp only [diff, mem_filter, mem_univ, true_and, not_not] at hnot
      simpa using hnot
    · have hx0 : x i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦
        hi (mem_biUnion.mpr ⟨x, hx, hs⟩)
      have hy0 : y i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦
        hi (mem_biUnion.mpr ⟨y, hy, hs⟩)
      rw [hx0, hy0]
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image diff id hdiff_ne
  have hjne : x (e.symm j).1 ≠ y (e.symm j).1 := (mem_filter.mp hj).2
  have htop : ∀ t : Fin I.card, j < t → x (e.symm t).1 = y (e.symm t).1 := by
    intro t hjt
    by_contra htne
    exact (hjmax t (mem_filter.mpr ⟨mem_univ _, htne⟩)).not_gt hjt
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · exact (hlt_of_max x hx y hy j hlt htop).ne
  · exact (hlt_of_max y hy x hx j hgt (fun t hjt ↦ (htop t hjt).symm)).ne'

private lemma hasPairingDepth_prod_freeAbelian {G : Type u} [Group G] (ι : Type v) {k : ℕ}
    (hk : HasPairingDepth G k) :
    HasPairingDepth (G × Multiplicative (ι →₀ ℤ)) k := by
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq (ι →₀ ℤ) := Classical.decEq (ι →₀ ℤ)
  let _ : DecidableEq (G × Multiplicative (ι →₀ ℤ)) :=
    Classical.decEq (G × Multiplicative (ι →₀ ℤ))
  obtain ⟨h2G, Z, P, hpf⟩ := hk
  have h2 : NoOrderTwo (G × Multiplicative (ι →₀ ℤ)) := by
    rintro ⟨g, a⟩ hsq
    have hg : g * g = 1 := congrArg Prod.fst hsq
    have ha : a.toAdd + a.toAdd = 0 := by
      have := congrArg (fun x : G × Multiplicative (ι →₀ ℤ) ↦ x.2.toAdd) hsq
      simpa using this
    refine Prod.ext (h2G g hg) (Multiplicative.toAdd.injective ?_)
    ext i
    have hi := congrArg (fun f : ι →₀ ℤ ↦ f i) ha
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hi
    change a.toAdd i = 0
    omega
  let P' : SeparatingPairing (G × Multiplicative (ι →₀ ℤ)) (Z × (ι →₀ ℤ)) :=
    { act := fun ga zn ↦ (P.act ga.1 zn.1, ga.2.toAdd + zn.2)
      act_one := fun ⟨z, d⟩ ↦ by simp [P.act_one]
      act_mul := fun ⟨g₁, a₁⟩ ⟨g₂, a₂⟩ ⟨z, d⟩ ↦ by simp [P.act_mul, add_assoc]
      ω := fun u v ↦ ((fWeight (u.2 - v.2) : ℝ) : ℂ) * compressC (P.ω u.1 v.1)
      ω_inv := fun ⟨g, a⟩ ⟨u, d⟩ ⟨v, e⟩ ↦ by
        simp only [P.ω_inv]
        have : a.toAdd + d - (a.toAdd + e) = d - e := by abel
        rw [this]
      separates := fun S ↦ by
        obtain ⟨pG, qG, hsepG⟩ := P.separates (S.image Prod.fst)
        obtain ⟨M, hMinj⟩ := exists_shift_sqSum_injOn (S.image fun x ↦ x.2.toAdd)
        refine ⟨(pG, 0), (qG, M), fun x hx y hy hne heq ↦ ?_⟩
        by_cases h2eq : x.2 = y.2
        · have h1ne : x.1 ≠ y.1 := fun h1 ↦ hne (Prod.ext h1 h2eq)
          dsimp only at heq
          rw [h2eq] at heq
          have hwne : ((fWeight (0 - (y.2.toAdd + M)) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (fWeight_pos _).ne'
          have hceq := compressC_injective (mul_left_cancel₀ hwne heq)
          exact hsepG x.1 (mem_image_of_mem _ hx) y.1 (mem_image_of_mem _ hy) h1ne hceq
        · have hadd_ne : x.2.toAdd ≠ y.2.toAdd := fun h ↦ h2eq (Multiplicative.toAdd.injective h)
          have hsq_ne : sqSum (x.2.toAdd + M) ≠ sqSum (y.2.toAdd + M) :=
            hMinj _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) hadd_ne
          have hnorm := congrArg norm heq
          dsimp only at hnorm
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (fWeight_pos _).le, Real.norm_of_nonneg (fWeight_pos _).le] at hnorm
          have hdx : sqSum (0 - (x.2.toAdd + M)) = sqSum (x.2.toAdd + M) := by
            rw [zero_sub, sqSum_neg]
          have hdy : sqSum (0 - (y.2.toAdd + M)) = sqSum (y.2.toAdd + M) := by
            rw [zero_sub, sqSum_neg]
          rcases lt_or_gt_of_ne hsq_ne with hlt | hgt
          · have hpow : 2 * fWeight (0 - (x.2.toAdd + M)) ≤ fWeight (0 - (y.2.toAdd + M)) := by
              dsimp only [fWeight]
              rw [hdx, hdy]
              calc 2 * (2 : ℝ) ^ (sqSum (x.2.toAdd + M))
                  = (2 : ℝ) ^ (sqSum (x.2.toAdd + M) + 1) := (pow_succ' 2 _).symm
                _ ≤ (2 : ℝ) ^ (sqSum (y.2.toAdd + M)) :=
                    pow_le_pow_right₀ (by norm_num) hlt
            nlinarith [fWeight_pos (0 - (x.2.toAdd + M)),
              norm_compressC_lt_two (P.ω pG (P.act x.1 qG)),
              one_le_norm_compressC (P.ω pG (P.act y.1 qG))]
          · have hpow : 2 * fWeight (0 - (y.2.toAdd + M)) ≤ fWeight (0 - (x.2.toAdd + M)) := by
              dsimp only [fWeight]
              rw [hdx, hdy]
              calc 2 * (2 : ℝ) ^ (sqSum (y.2.toAdd + M))
                  = (2 : ℝ) ^ (sqSum (y.2.toAdd + M) + 1) := (pow_succ' 2 _).symm
                _ ≤ (2 : ℝ) ^ (sqSum (x.2.toAdd + M)) :=
                    pow_le_pow_right₀ (by norm_num) hgt
            nlinarith [fWeight_pos (0 - (y.2.toAdd + M)),
              norm_compressC_lt_two (P.ω pG (P.act y.1 qG)),
              one_le_norm_compressC (P.ω pG (P.act x.1 qG))] }
  have hnorm_P' : ∀ (u v : Z) (d e : ι →₀ ℤ),
      ‖P'.ω (u, d) (v, e)‖ = fWeight (d - e) * ‖compressC (P.ω u v)‖ := fun u v d e ↦ by
    change ‖((fWeight (d - e) : ℝ) : ℂ) * compressC (P.ω u v)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fWeight_pos _).le]
  have hlift : ∀ {p q : Z} {d e : ι →₀ ℤ} {l : ℕ} {S T : Finset G},
      PeakClosedDepth P p q l S T →
      PeakClosedDepth P' (p, d) (q, e) l
        (S.image fun x ↦ (x, (1 : Multiplicative (ι →₀ ℤ))))
        (T.image fun y ↦ (y, (1 : Multiplicative (ι →₀ ℤ)))) := by
    intro p q d e l S T hclosed
    induction hclosed with
    | prune x y hx hy hgt =>
      refine PeakClosedDepth.prune (x, 1) (y, 1)
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ?_
      change ‖P'.ω (p, d) (q, e)‖ < ‖P'.ω (P.act x p, 0 + d) (P.act y q, 0 + e)‖
      rw [zero_add, zero_add, hnorm_P', hnorm_P']
      exact mul_lt_mul_of_pos_left ((norm_compressC_lt_iff _ _).mpr hgt) (fWeight_pos _)
    | @branch l' S' T' x y hx hy _ ih =>
      refine PeakClosedDepth.branch (x, 1) (y, 1)
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ?_
      rintro ⟨h, b⟩ hhb ht hs
      have hb0 : b.toAdd = 0 := by
        by_contra hbne
        have ht1 := ht (y, 1) (mem_image_of_mem _ hy)
        have hs1 := hs (x, 1) (mem_image_of_mem _ hx)
        change ‖P'.ω (P.act (h * x) p, (b * 1).toAdd + d) (P.act y q, 0 + e)‖ ≤
            ‖P'.ω (p, d) (q, e)‖ at ht1
        change ‖P'.ω (P.act x p, 0 + d) (P.act (h * y) q, (b * 1).toAdd + e)‖ ≤
            ‖P'.ω (p, d) (q, e)‖ at hs1
        rw [mul_one, zero_add, hnorm_P', hnorm_P'] at ht1 hs1
        have h1' : b.toAdd + d - e = (d - e) + b.toAdd := by abel
        have h2' : d - (b.toAdd + e) = (d - e) - b.toAdd := by abel
        rw [h1'] at ht1
        rw [h2'] at hs1
        exact fWeight_step_contradiction hbne ht1 hs1
      have hb1 : b = 1 := Multiplicative.toAdd.injective hb0
      subst hb1
      have hh : h ≠ 1 := fun h1 ↦ hhb (Prod.ext h1 rfl)
      have ht' : ∀ t ∈ T', ‖P.ω (P.act (h * x) p) (P.act t q)‖ ≤ ‖P.ω p q‖ := by
        intro t htm
        have h1 := ht (t, 1) (mem_image_of_mem _ htm)
        rw [Prod.mk_mul_mk, mul_one] at h1
        change ‖P'.ω (P.act (h * x) p, 0 + d) (P.act t q, 0 + e)‖ ≤ ‖P'.ω (p, d) (q, e)‖ at h1
        rw [zero_add, zero_add, hnorm_P', hnorm_P'] at h1
        exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left h1 (fWeight_pos _))
      have hs' : ∀ s ∈ S', ‖P.ω (P.act s p) (P.act (h * y) q)‖ ≤ ‖P.ω p q‖ := by
        intro s hsm
        have h1 := hs (s, 1) (mem_image_of_mem _ hsm)
        rw [Prod.mk_mul_mk, mul_one] at h1
        change ‖P'.ω (P.act s p, 0 + d) (P.act (h * y) q, 0 + e)‖ ≤ ‖P'.ω (p, d) (q, e)‖ at h1
        rw [zero_add, zero_add, hnorm_P', hnorm_P'] at h1
        exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left h1 (fWeight_pos _))
      have himgS : insert ((h, (1 : Multiplicative (ι →₀ ℤ))) * (x, 1))
          (S'.image fun u ↦ (u, (1 : Multiplicative (ι →₀ ℤ)))) =
          (insert (h * x) S').image fun u ↦ (u, (1 : Multiplicative (ι →₀ ℤ))) := by
        simp [image_insert]
      have himgT : insert ((h, (1 : Multiplicative (ι →₀ ℤ))) * (y, 1))
          (T'.image fun u ↦ (u, (1 : Multiplicative (ι →₀ ℤ)))) =
          (insert (h * y) T').image fun u ↦ (u, (1 : Multiplicative (ι →₀ ℤ))) := by
        simp [image_insert]
      rw [himgS, himgT]
      exact ih h hh ht' hs'
  have hpf' : IsDepthPeakFree P' k := by
    rintro ⟨g, a⟩ ⟨p, d⟩ ⟨q, e⟩ hbad
    obtain ⟨hga, _, hcross, hle1, hle2⟩ := hbad
    have ha0 : a.toAdd = 0 := by
      by_contra hane
      have h1 := hle1
      have h2' := hle2
      change ‖P'.ω (P.act g p, a.toAdd + d) (q, e)‖ ≤ ‖P'.ω (p, d) (q, e)‖ at h1
      change ‖P'.ω (p, d) (P.act g q, a.toAdd + e)‖ ≤ ‖P'.ω (p, d) (q, e)‖ at h2'
      rw [hnorm_P', hnorm_P'] at h1 h2'
      have e1 : a.toAdd + d - e = (d - e) + a.toAdd := by abel
      have e2 : d - (a.toAdd + e) = (d - e) - a.toAdd := by abel
      rw [e1] at h1
      rw [e2] at h2'
      exact fWeight_step_contradiction hane h1 h2'
    have ha1 : a = 1 := Multiplicative.toAdd.injective ha0
    subst ha1
    have hg : g ≠ 1 := fun h1 ↦ hga (Prod.ext h1 rfl)
    have hle1G : ‖P.ω (P.act g p) q‖ ≤ ‖P.ω p q‖ := by
      change ‖P'.ω (P.act g p, 0 + d) (q, e)‖ ≤ ‖P'.ω (p, d) (q, e)‖ at hle1
      rw [zero_add, hnorm_P', hnorm_P'] at hle1
      exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left hle1 (fWeight_pos _))
    have hle2G : ‖P.ω p (P.act g q)‖ ≤ ‖P.ω p q‖ := by
      change ‖P'.ω (p, d) (P.act g q, 0 + e)‖ ≤ ‖P'.ω (p, d) (q, e)‖ at hle2
      rw [zero_add, hnorm_P', hnorm_P'] at hle2
      exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left hle2 (fWeight_pos _))
    have hcrossG : P.ω (P.act g p) q ≠ P.ω p (P.act g q) := by
      intro heq
      apply hcross
      change ((fWeight (0 + d - e) : ℝ) : ℂ) * compressC (P.ω (P.act g p) q) =
        ((fWeight (d - (0 + e)) : ℝ) : ℂ) * compressC (P.ω p (P.act g q))
      rw [zero_add, zero_add, heq]
    have hnzG : P.ω p q ≠ 0 := by
      intro h0
      rw [h0, norm_zero, norm_le_zero_iff] at hle1G hle2G
      exact hcrossG (hle1G.trans hle2G.symm)
    have hbadG : IsBadTriple P g p q := ⟨hg, hnzG, hcrossG, hle1G, hle2G⟩
    have hclosed := hlift (d := d) (e := e) (hpf g p q hbadG)
    have himg : (({1, g} : Finset G).image fun x ↦ (x, (1 : Multiplicative (ι →₀ ℤ)))) =
        ({1, (g, (1 : Multiplicative (ι →₀ ℤ)))} : Finset (G × Multiplicative (ι →₀ ℤ))) := by
      ext ⟨u, v⟩
      simp [Prod.ext_iff]
    rwa [himg] at hclosed
  exact (DepthInv.Basic.hasPairingDepth_of_any_universe P' h2 hpf').1

end ProdFreeAbelian

/-- **Theorem 6 (Arbitrary-rank free-abelian product stability)**: direct product with
`Multiplicative (ι →₀ ℤ)` preserves `pairingDepth` for groups and index types of arbitrary
cardinality. -/
theorem pairingDepth_prod_freeAbelian (G : Type u) [Group G] (ι : Type v) :
    pairingDepth (G × Multiplicative (ι →₀ ℤ)) = pairingDepth G := by
  apply le_antisymm
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
    exact (pairingDepth_le_coe_iff k).mpr (hasPairingDepth_prod_freeAbelian ι hk)
  · exact DepthInv.Basic.pairingDepth_le_of_injective (MonoidHom.inl G (Multiplicative (ι →₀ ℤ)))
      (fun _ _ h ↦ congrArg Prod.fst h)

end DepthStrict.Structural
