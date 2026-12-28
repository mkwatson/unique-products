/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.OrbitList

/-!
# Planar Surgeries on Combinatorial Maps

This file implements the three local reduction surgeries on connected planar combinatorial maps:
1. `splitVertexMap`: splits a cut-vertex visited twice on a face cycle into two strictly smaller
   connected planar components.
2. `zipMap`: folds two consecutive darts `(x, M.φ x)` (`M.φ x ≠ x`, `M.φ x ≠ M.α x`) together
   into a single edge `{M.α x, M.α (M.φ x)}`, covering boundary folding, interior trivial-face
   folding, and 2-gon collapse uniformly.
3. `contractDeg2`: contracts a non-loop degree-2 vertex `{x, M.σ x}`, preserving planarity,
   connectivity, and the face count.
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv

/-! ### Section 1: Splitting a Cut-Vertex on a Face (`splitVertexMap`) -/

/-- Split a vertex visited twice on a face cycle (`d₁ ≠ d₂`, `M.φ.SameCycle d₁ d₂`,
`M.σ.SameCycle d₁ d₂`). -/
def splitVertexMap (M : CombMap) (d₁ d₂ : M.D) : CombMap where
  D := M.D
  α := M.α
  σ := M.σ * swap (M.σ.symm d₁) (M.σ.symm d₂)
  α_invol := M.α_invol
  α_ne := M.α_ne

lemma splitVertexMap_φ_eq (M : CombMap) (d₁ d₂ : M.D) :
    (splitVertexMap M d₁ d₂).φ = M.φ * swap (M.φ.symm d₁) (M.φ.symm d₂) := by
  have ha : M.α (M.φ.symm d₁) = M.σ.symm d₁ := by
    apply M.σ.injective; rw [M.σ.apply_symm_apply]; exact M.φ.apply_symm_apply d₁
  have hb : M.α (M.φ.symm d₂) = M.σ.symm d₂ := by
    apply M.σ.injective; rw [M.σ.apply_symm_apply]; exact M.φ.apply_symm_apply d₂
  have h := perm_mul_swap_mul_invol M.σ M.α M.α_invol (M.φ.symm d₁) (M.φ.symm d₂)
  rw [ha, hb] at h
  exact h

/-- Splitting a cut-vertex on a face cycle of a connected planar map yields a planar map with
exactly `2` connected components, separating `d₁` from `d₂`, while splitting that face's orbit
list into two non-empty sublists and leaving every other face unchanged. -/
theorem splitVertexMap_props (M : CombMap) (hP : M.IsPlanar) (hC : M.numComps = 1)
    {d₁ d₂ : M.D} (hne : d₁ ≠ d₂) (hφ : M.φ.SameCycle d₁ d₂) (hσ : M.σ.SameCycle d₁ d₂) :
    let S := splitVertexMap M d₁ d₂
    S.IsPlanar ∧ S.numComps = 2 ∧ ¬ S.SameComp d₁ d₂ ∧
      orbitList M.φ d₂ = orbitList S.φ d₂ ++ orbitList S.φ d₁ ∧
      (∀ z : M.D, ¬ M.φ.SameCycle d₁ z → orbitList S.φ z = orbitList M.φ z) := by
  classical
  set S := splitVertexMap M d₁ d₂
  set s₁ := M.σ.symm d₁
  set s₂ := M.σ.symm d₂
  set f₁ := M.φ.symm d₁
  set f₂ := M.φ.symm d₂
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (M.σ.symm.injective h)
  have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (M.φ.symm.injective h)
  have hs_sc : M.σ.SameCycle s₁ s₂ :=
    Perm.SameCycle.trans ⟨(1 : ℤ), by simp [s₁]⟩
      (hσ.trans ⟨(-1 : ℤ), by simp [s₂]⟩)
  have hf_sc : M.φ.SameCycle f₁ f₂ :=
    Perm.SameCycle.trans ⟨(1 : ℤ), by simp [f₁]⟩
      (hφ.trans ⟨(-1 : ℤ), by simp [f₂]⟩)
  have hV : S.numVerts = M.numVerts + 1 := numOrbits_mul_swap_sameCycle M.σ hs_ne hs_sc
  have hF : S.numFaces = M.numFaces + 1 := by
    unfold CombMap.numFaces; rw [splitVertexMap_φ_eq]
    exact numOrbits_mul_swap_sameCycle M.φ hf_ne hf_sc
  have hEul : S.eulerChar = 8 := by
    unfold CombMap.IsPlanar at hP
    unfold CombMap.eulerChar at hP ⊢
    change 2 * (S.numVerts : ℤ) - (Fintype.card M.D : ℤ) + 2 * (S.numFaces : ℤ) = 8
    omega
  have hC_ge2 : 2 ≤ S.numComps := by have := S.euler_ineq; omega
  obtain ⟨_, _, hsplit_σ, hother_σ⟩ := mul_swap_split_orbits M.σ hs_ne hs_sc
  have hreach : ∀ x : M.D, S.SameComp s₁ x ∨ S.SameComp s₂ x := by
    intro x
    obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp hC
    have hMx : M.SameComp s₁ x := Quotient.exact ((hq0 _).trans (hq0 _).symm)
    let P : M.D → Prop := fun a ↦ S.SameComp s₁ a ∨ S.SameComp s₂ a
    have hP_α : ∀ a, P a → P (M.α a) := by
      rintro a (h1 | h2)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 (S.sameComp_α a))
      · exact Or.inr (Relation.EqvGen.trans _ _ _ h2 (S.sameComp_α a))
    have hP_σ : ∀ a, P a → P (M.σ a) := by
      intro a ha
      by_cases hsu : M.σ.SameCycle s₁ a
      · rcases hsplit_σ (M.σ a)
            (hsu.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)) with h1 | h2
        · exact Or.inl (S.sameComp_of_sameCycle_σ h1)
        · exact Or.inr (S.sameComp_of_sameCycle_σ h2)
      · have hSsc : S.σ.SameCycle a (M.σ a) :=
          (hother_σ a (M.σ a) hsu).mpr (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
        rcases ha with h1 | h2
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 (S.sameComp_of_sameCycle_σ hSsc))
        · exact Or.inr (Relation.EqvGen.trans _ _ _ h2 (S.sameComp_of_sameCycle_σ hSsc))
    have hP_σ_inv : ∀ a, P (M.σ a) → P a := by
      intro a ha
      have hstep : ∀ k, P ((M.σ ^ k) (M.σ a)) := by
        intro k; induction k with
        | zero => simpa using ha
        | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hP_σ _ ih
      have h1 := hstep (orbitLen M.σ a - 1)
      rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orbitLen_pos M.σ a),
        pow_orbitLen_eq] at h1
      exact h1
    have hP_comp : ∀ a b, M.SameComp a b → (P a ↔ P b) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact ⟨hP_α u, fun h ↦ M.α_invol u ▸ hP_α (M.α u) h⟩
        · exact ⟨hP_σ u, hP_σ_inv u⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hP_comp s₁ x hMx).mp (Or.inl (Relation.EqvGen.refl _))
  have hC_le2 : S.numComps ≤ 2 := by
    unfold CombMap.numComps
    let qs1 : Quotient S.compSetoid := Quotient.mk S.compSetoid s₁
    let qs2 : Quotient S.compSetoid := Quotient.mk S.compSetoid s₂
    have hsub : (Finset.univ : Finset (Quotient S.compSetoid)) ⊆ {qs1, qs2} := by
      intro q _; refine Quotient.inductionOn q fun x ↦ ?_
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hreach x with h1 | h2
      · left; exact Quotient.sound h1.symm
      · right; exact Quotient.sound h2.symm
    calc Fintype.card (Quotient S.compSetoid)
        ≤ ({qs1, qs2} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hC_eq2 : S.numComps = 2 := by omega
  have hdis_s : ¬ S.SameComp s₁ s₂ := by
    intro h12
    have hle1 : S.numComps ≤ 1 := by
      unfold CombMap.numComps
      let qs1 : Quotient S.compSetoid := Quotient.mk S.compSetoid s₁
      have hsub : (Finset.univ : Finset (Quotient S.compSetoid)) ⊆ {qs1} := by
        intro q _; refine Quotient.inductionOn q fun x ↦ ?_
        rw [Finset.mem_singleton]
        rcases hreach x with h1 | h2
        · exact Quotient.sound h1.symm
        · exact Quotient.sound (Relation.EqvGen.trans _ _ _ h12 h2).symm
      calc Fintype.card (Quotient S.compSetoid)
          ≤ ({qs1} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    omega
  have hs1_d2 : S.σ s₁ = d₂ := by
    change M.σ (swap s₁ s₂ s₁) = d₂; rw [swap_apply_left]; exact M.σ.apply_symm_apply d₂
  have hs2_d1 : S.σ s₂ = d₁ := by
    change M.σ (swap s₁ s₂ s₂) = d₁; rw [swap_apply_right]; exact M.σ.apply_symm_apply d₁
  have hdis_d : ¬ S.SameComp d₁ d₂ := by
    intro h12; apply hdis_s
    have h1 : S.SameComp s₁ d₂ := hs1_d2 ▸ S.sameComp_σ s₁
    have h2 : S.SameComp s₂ d₁ := hs2_d1 ▸ S.sameComp_σ s₂
    exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h12) (Relation.EqvGen.symm _ _ h2))
  have horb_split : orbitList M.φ d₂ = orbitList S.φ d₂ ++ orbitList S.φ d₁ := by
    have h := orbitList_mul_swap_split M.φ hf_ne hf_sc
    have hf1 : M.φ f₁ = d₁ := M.φ.apply_symm_apply d₁
    have hf2 : M.φ f₂ = d₂ := M.φ.apply_symm_apply d₂
    rw [hf1, hf2] at h
    rw [splitVertexMap_φ_eq]
    exact h
  have horb_other : ∀ z : M.D, ¬ M.φ.SameCycle d₁ z → orbitList S.φ z = orbitList M.φ z := by
    intro z hz
    rw [splitVertexMap_φ_eq]
    have hnot1 : ¬ M.φ.SameCycle f₁ z := fun h ↦
      hz (Perm.SameCycle.trans ⟨(-1 : ℤ), by simp [f₁]⟩ h)
    have hnot2 : ¬ M.φ.SameCycle f₂ z := fun h ↦
      hz (hφ.trans (Perm.SameCycle.trans ⟨(-1 : ℤ), by simp [f₂]⟩ h))
    exact orbitList_mul_swap_other M.φ hnot1 hnot2
  have hS_planar : S.IsPlanar := by
    unfold CombMap.IsPlanar; rw [hEul, hC_eq2]; norm_num
  exact ⟨hS_planar, hC_eq2, hdis_d, horb_split, horb_other⟩

/-! ### Section 2: Folding Two Consecutive Darts (`zipMap`) -/

/-- Shared involution on `D \ {x, y}` that pairs `M.α x ↔ M.α y` and keeps `M.α` elsewhere. -/
def pairRemInv (M : CombMap) (x y : M.D) (hyx : y ≠ x) (hyα : y ≠ M.α x) :
    Perm { z : { t : M.D // t ≠ x } // z ≠ ⟨y, hyx⟩ } := by
  let D1 := { t : M.D // t ≠ x }
  let y' : D1 := ⟨y, hyx⟩
  let D2 := { z : D1 // z ≠ y' }
  have hαy_ne_x : M.α y ≠ x := fun h ↦ hyα (by
    have := congrArg M.α h; rw [M.α_invol] at this; exact this)
  let αx : D2 := ⟨⟨M.α x, M.α_ne x⟩, fun h ↦ hyα.symm (congrArg Subtype.val h)⟩
  let αy : D2 := ⟨⟨M.α y, hαy_ne_x⟩, fun h ↦ (M.α_ne y) (congrArg Subtype.val h)⟩
  have hαx_ne_αy : αx ≠ αy := fun h ↦ hyx (M.α.injective (congrArg (fun z : D2 ↦ z.1.1) h)).symm
  let f : D2 → D2 := fun z ↦
    if h1 : z = αx then αy
    else if h2 : z = αy then αx
    else
      ⟨⟨M.α z.1.1, fun h ↦ h1 (Subtype.ext (Subtype.ext (by
          have := congrArg M.α h; rw [M.α_invol] at this; exact this)))⟩,
       fun h ↦ h2 (Subtype.ext (Subtype.ext (by
          have h' : M.α z.1.1 = y := congrArg Subtype.val h
          have := congrArg M.α h'; rw [M.α_invol] at this; exact this)))⟩
  have hf_invol : ∀ z : D2, f (f z) = z := by
    intro z
    by_cases h1 : z = αx
    · subst h1; simp [f, hαx_ne_αy.symm]
    · by_cases h2 : z = αy
      · subst h2; simp [f, hαx_ne_αy.symm]
      · have hfz1 : f z ≠ αx := by
          intro h; have hv := congrArg (fun t : D2 ↦ t.1.1) h
          simp only [f, h1, h2, ↓reduceDIte] at hv
          exact z.1.2 (M.α.injective hv)
        have hfz2 : f z ≠ αy := by
          intro h; have hv := congrArg (fun t : D2 ↦ t.1.1) h
          simp only [f, h1, h2, ↓reduceDIte] at hv
          exact z.2 (Subtype.ext (M.α.injective hv))
        dsimp only [f] at hfz1 hfz2
        simp only [h1, h2, ↓reduceDIte] at hfz1 hfz2
        apply Subtype.ext; apply Subtype.ext
        simp only [f, h1, h2, hfz1, hfz2, ↓reduceDIte, M.α_invol]
  exact { toFun := f, invFun := f, left_inv := hf_invol, right_inv := hf_invol }

lemma pairRemInv_invol (M : CombMap) (x y : M.D) (hyx : y ≠ x) (hyα : y ≠ M.α x) (z) :
    pairRemInv M x y hyx hyα (pairRemInv M x y hyx hyα z) = z :=
  (pairRemInv M x y hyx hyα).left_inv z

lemma pairRemInv_ne (M : CombMap) (x y : M.D) (hyx : y ≠ x) (hyα : y ≠ M.α x) (z) :
    pairRemInv M x y hyx hyα z ≠ z := by
  dsimp only [pairRemInv, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · subst h1; intro h; exact hyx (M.α.injective (congrArg (fun t ↦ t.1.1) h))
  · subst h2; intro h; exact hyx (M.α.injective (congrArg (fun t ↦ t.1.1) h)).symm
  · intro h; exact M.α_ne z.1.1 (congrArg (fun t ↦ t.1.1) h)

lemma pairRemInv_val (M : CombMap) (x y : M.D) (hyx : y ≠ x) (hyα : y ≠ M.α x)
    (z : { z : { t : M.D // t ≠ x } // z ≠ ⟨y, hyx⟩ }) :
    (pairRemInv M x y hyx hyα z).1.1 =
      if z.1.1 = M.α x then M.α y
      else if z.1.1 = M.α y then M.α x
      else M.α z.1.1 := by
  rcases z with ⟨⟨d, hd1⟩, hd2⟩
  dsimp only [pairRemInv, Equiv.coe_fn_mk]
  simp only [Subtype.mk.injEq]
  split_ifs <;> rfl

/-- Fold two consecutive darts `x` and `y := M.φ x` (with `y ≠ x` and `y ≠ M.α x`) together into
a single edge `{M.α x, M.α y}`, deleting `x` and `y`. -/
def zipMap (M : CombMap) (x : M.D) (hyx : M.φ x ≠ x) (hyα : M.φ x ≠ M.α x) :
    CombMap where
  D := { z : { t : M.D // t ≠ x } // z ≠ ⟨M.φ x, hyx⟩ }
  α := pairRemInv M x (M.φ x) hyx hyα
  σ := deletePerm (deletePerm (M.σ * swap x (M.α (M.φ x))) x) ⟨M.φ x, hyx⟩
  α_invol := pairRemInv_invol M x (M.φ x) hyx hyα
  α_ne := pairRemInv_ne M x (M.φ x) hyx hyα

lemma zipMap_card (M : CombMap) (x : M.D) (hyx : M.φ x ≠ x) (hyα : M.φ x ≠ M.α x) :
    Fintype.card (zipMap M x hyx hyα).D + 2 = Fintype.card M.D := by
  classical
  change Fintype.card { z : { t : M.D // t ≠ x } // z ≠ ⟨M.φ x, hyx⟩ } + 2 = Fintype.card M.D
  have h1 : Fintype.card { z : { t : M.D // t ≠ x } // z ≠ ⟨M.φ x, hyx⟩ } =
      Fintype.card { t : M.D // t ≠ x } - 1 := by
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h2 : Fintype.card { t : M.D // t ≠ x } = Fintype.card M.D - 1 := by
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [h1, h2]
  have hge2 : 2 ≤ Fintype.card M.D := Fintype.one_lt_card_iff.mpr ⟨x, M.φ x, hyx.symm⟩
  omega

lemma zipMap_α_val (M : CombMap) (x : M.D) (hyx : M.φ x ≠ x) (hyα : M.φ x ≠ M.α x)
    (z : (zipMap M x hyx hyα).D) :
    ((zipMap M x hyx hyα).α z).1.1 =
      if z.1.1 = M.α x then M.α (M.φ x)
      else if z.1.1 = M.α (M.φ x) then M.α x
      else M.α z.1.1 :=
  pairRemInv_val M x (M.φ x) hyx hyα z

/-- Key algebraic identity for `zipMap`: its face permutation is obtained by deleting `x` and
`M.φ x` from `M.φ`. -/
lemma zipMap_φ_eq (M : CombMap) (x : M.D) (hyx : M.φ x ≠ x) (hyα : M.φ x ≠ M.α x) :
    (zipMap M x hyx hyα).φ = deletePerm (deletePerm M.φ x) ⟨M.φ x, hyx⟩ := by
  set y := M.φ x
  set τ : Perm M.D := M.σ * swap x (M.α y)
  have hαy_ne_x : M.α y ≠ x := fun h ↦ hyα (by
    have := congrArg M.α h; rw [M.α_invol] at this; exact this)
  have hτ_x : τ x = M.φ y := by
    change M.σ (swap x (M.α y) x) = M.σ (M.α y); rw [swap_apply_left]
  have hτ_y : τ y = M.φ (M.α y) := by
    change M.σ (swap x (M.α y) y) = M.σ (M.α (M.α y))
    rw [swap_apply_of_ne_of_ne hyx (M.α_ne y).symm, M.α_invol]
  have hτ_αx : τ (M.α x) = y := by
    have hαx_ne_αy : M.α x ≠ M.α y := fun h ↦ hyx (M.α.injective h).symm
    change M.σ (swap x (M.α y) (M.α x)) = M.σ (M.α x)
    rw [swap_apply_of_ne_of_ne (M.α_ne x) hαx_ne_αy]
  have hτ_αy : τ (M.α y) = M.φ (M.α x) := by
    change M.σ (swap x (M.α y) (M.α y)) = M.σ (M.α (M.α x))
    rw [swap_apply_right, M.α_invol]
  have hφy_ne_y : M.φ y ≠ y := fun h ↦ hyx (M.φ.injective h)
  have hφαx_ne_y : M.φ (M.α x) ≠ y := fun h ↦ (M.α_ne x) (M.φ.injective h)
  have hφαy_ne_y : M.φ (M.α y) ≠ y := fun h ↦ hαy_ne_x (M.φ.injective h)
  ext z
  apply Subtype.ext; apply Subtype.ext
  have hR := deletePerm2_val M.φ hyx z
  have hL := deletePerm2_val τ hyx ((zipMap M x hyx hyα).α z)
  change (deletePerm (deletePerm τ x) ⟨y, hyx⟩ ((zipMap M x hyx hyα).α z)).1.1 =
    (deletePerm (deletePerm M.φ x) ⟨y, hyx⟩ z).1.1
  rw [hL, hR, zipMap_α_val]
  by_cases hz1 : z.1.1 = M.α x
  · simp only [hz1, ↓reduceIte, hτ_αy, hτ_x, hφy_ne_y, hφαx_ne_y, y]
  · by_cases hz2 : z.1.1 = M.α y
    · have hz2' : z.1.1 = M.α (M.φ x) := hz2
      have hαy_ne_αx : M.α (M.φ x) ≠ M.α x := fun h ↦ hyx (M.α.injective h)
      simp only [hz2', ↓reduceIte, hαy_ne_αx, hτ_αx, hτ_y, hτ_x, hyx, hφαy_ne_y, y]
    · have hz2' : z.1.1 ≠ M.α (M.φ x) := hz2
      have hαz_ne_x : M.α z.1.1 ≠ x := fun h ↦ hz1 (by
        have := congrArg M.α h; rw [M.α_invol] at this; exact this)
      have hαz_ne_αy : M.α z.1.1 ≠ M.α y := fun h ↦ z.2 (Subtype.ext (M.α.injective h))
      have hτ_z : τ (M.α z.1.1) = M.φ z.1.1 := by
        change M.σ (swap x (M.α y) (M.α z.1.1)) = M.σ (M.α z.1.1)
        rw [swap_apply_of_ne_of_ne hαz_ne_x hαz_ne_αy]
      have hφz_ne_y : M.φ z.1.1 ≠ y := fun h ↦ z.1.2 (M.φ.injective h)
      simp only [hz1, hz2', ↓reduceIte, hτ_z, hτ_x, hφy_ne_y, hφz_ne_y, y]

/-- `zipMap` of a connected planar map is always planar; moreover, if `M.φ (M.φ x) = x` (2-gon
collapse), it stays connected with `numFaces` strictly decreased by `1`. -/
theorem zipMap_isPlanar (M : CombMap) (hP : M.IsPlanar) (hC : M.numComps = 1)
    (x : M.D) (hyx : M.φ x ≠ x) (hyα : M.φ x ≠ M.α x) :
    let Z := zipMap M x hyx hyα
    Z.IsPlanar ∧
      (M.φ (M.φ x) = x → Z.numComps = 1 ∧ Z.numFaces + 1 = M.numFaces) ∧
      (M.φ (M.φ x) ≠ x → Z.numFaces = M.numFaces) := by
  classical
  set y := M.φ x
  set Z := zipMap M x hyx hyα
  set τ : Perm M.D := M.σ * swap x (M.α y)
  set y' : { t : M.D // t ≠ x } := ⟨y, hyx⟩
  have hαy_ne_x : M.α y ≠ x := fun h ↦ hyα (by
    have := congrArg M.α h; rw [M.α_invol] at this; exact this)
  have hτ_x : τ x = M.φ y := by
    change M.σ (swap x (M.α y) x) = M.σ (M.α y); rw [swap_apply_left]
  have hτ_y : τ y = M.σ y := by
    change M.σ (swap x (M.α y) y) = M.σ y
    rw [swap_apply_of_ne_of_ne hyx (M.α_ne y).symm]
  have hτ_αx : τ (M.α x) = y := by
    have hαx_ne_αy : M.α x ≠ M.α y := fun h ↦ hyx (M.α.injective h).symm
    change M.σ (swap x (M.α y) (M.α x)) = M.σ (M.α x)
    rw [swap_apply_of_ne_of_ne (M.α_ne x) hαx_ne_αy]
  have hφy_ne_y : M.φ y ≠ y := fun h ↦ hyx (M.φ.injective h)
  have hσy_ne_y : M.σ y ≠ y := fun h ↦ hyα (M.σ.injective (h.trans (rfl : y = M.σ (M.α x))))
  have hτ1_y_ne : deletePerm τ x y' ≠ y' := by
    intro hfix
    have hv := congrArg Subtype.val hfix
    rw [deletePerm_val] at hv
    change (if τ y = x then τ x else τ y) = y at hv
    rw [hτ_y, hτ_x] at hv
    split_ifs at hv <;> [exact hφy_ne_y hv; exact hσy_ne_y hv]
  have hV_del : Z.numVerts = numOrbits (deletePerm τ x) := by
    change numOrbits (deletePerm (deletePerm τ x) y') = _
    exact numOrbits_deletePerm_not_fixed _ hτ1_y_ne
  have hcard : Fintype.card Z.D + 2 = Fintype.card M.D := zipMap_card M x hyx hyα
  have hF_2gon : M.φ y = x → Z.numFaces + 1 = M.numFaces := by
    intro h2
    have hφ1_fix : deletePerm M.φ x y' = y' := by
      apply Subtype.ext; rw [deletePerm_val]
      change (if M.φ y = x then M.φ x else M.φ y) = y
      simp only [h2, ↓reduceIte]; rfl
    have h1 := numOrbits_deletePerm_fixed (deletePerm M.φ x) hφ1_fix
    have h2' := numOrbits_deletePerm_not_fixed M.φ hyx
    have hZ_F : Z.numFaces = numOrbits (deletePerm (deletePerm M.φ x) y') := by
      unfold CombMap.numFaces; rw [zipMap_φ_eq]; rfl
    rw [hZ_F, h1, h2']; rfl
  have hF_gen : M.φ y ≠ x → Z.numFaces = M.numFaces := by
    intro hne
    have hφ1_ne : deletePerm M.φ x y' ≠ y' := by
      intro hfix
      have hv := congrArg Subtype.val hfix
      rw [deletePerm_val] at hv
      change (if M.φ y = x then M.φ x else M.φ y) = y at hv
      simp only [hne, ↓reduceIte] at hv
      exact hφy_ne_y hv
    have h1 := numOrbits_deletePerm_not_fixed (deletePerm M.φ x) hφ1_ne
    have h2' := numOrbits_deletePerm_not_fixed M.φ hyx
    have hZ_F : Z.numFaces = numOrbits (deletePerm (deletePerm M.φ x) y') := by
      unfold CombMap.numFaces; rw [zipMap_φ_eq]; rfl
    rw [hZ_F, h1, h2']; rfl
  let αx : Z.D := ⟨⟨M.α x, M.α_ne x⟩, fun h ↦ hyα.symm (congrArg Subtype.val h)⟩
  let αy : Z.D := ⟨⟨M.α y, hαy_ne_x⟩, fun h ↦ (M.α_ne y) (congrArg Subtype.val h)⟩
  have hZ_α_eq : ∀ z : Z.D, z ≠ αx → z ≠ αy → (Z.α z).1.1 = M.α z.1.1 := by
    intro z h1 h2
    have hz1 : z.1.1 ≠ M.α x := fun h ↦ h1 (Subtype.ext (Subtype.ext h))
    have hz2 : z.1.1 ≠ M.α (M.φ x) := fun h ↦ h2 (Subtype.ext (Subtype.ext h))
    rw [zipMap_α_val]; simp only [hz1, hz2, ↓reduceIte]
  have hZ_α_pair : Z.α αx = αy := by
    apply Subtype.ext; apply Subtype.ext; rw [zipMap_α_val]; simp [αx, αy, y]
  have hZ_σ_sc : ∀ a b : Z.D, Z.σ.SameCycle a b ↔ τ.SameCycle a.1.1 b.1.1 := fun a b ↦
    (sameCycle_deletePerm (deletePerm τ x) y' a b).trans (sameCycle_deletePerm τ x a.1 b.1)
  have hαx_αy_comp : Z.SameComp αx αy := hZ_α_pair ▸ Z.sameComp_α αx
  -- Common reachability propagation lemma for `zipMap`:
  have hprop : ∀ (Q : Z.D → Prop),
      Q αx → Q αy →
      (∀ u v : Z.D, Z.SameComp u v → (Q u ↔ Q v)) →
      (∀ wb : Z.D, M.σ.SameCycle x wb.1.1 ∨ M.σ.SameCycle (M.α y) wb.1.1 → Q wb) →
      ∀ z : Z.D, Q z := by
    intro Q hQαx hQαy hQcomp hQsplit z
    obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp hC
    have hMz : M.SameComp (M.α x) z.1.1 := Quotient.exact ((hq0 _).trans (hq0 _).symm)
    let P : M.D → Prop := fun a ↦ a = x ∨ a = y ∨ ∃ w : Z.D, w.1.1 = a ∧ Q w
    have hP_α : ∀ a, P a → P (M.α a) := by
      intro a ha
      rcases ha with rfl | rfl | ⟨w, rfl, hQw⟩
      · exact Or.inr (Or.inr ⟨αx, rfl, hQαx⟩)
      · exact Or.inr (Or.inr ⟨αy, rfl, hQαy⟩)
      · by_cases hw1 : w = αx
        · subst hw1; exact Or.inl (M.α_invol x)
        · by_cases hw2 : w = αy
          · subst hw2; exact Or.inr (Or.inl (M.α_invol y))
          · exact Or.inr (Or.inr ⟨Z.α w, hZ_α_eq w hw1 hw2,
              (hQcomp w (Z.α w) (Z.sameComp_α w)).mp hQw⟩)
    have hP_σ : ∀ a, P a → P (M.σ a) := by
      intro a ha
      by_cases h1 : M.σ a = x
      · exact Or.inl h1
      · by_cases h2' : M.σ a = y
        · exact Or.inr (Or.inl h2')
        · let wb : Z.D := ⟨⟨M.σ a, h1⟩, fun h ↦ h2' (congrArg Subtype.val h)⟩
          by_cases hsa : M.σ.SameCycle x (M.σ a) ∨ M.σ.SameCycle (M.α y) (M.σ a)
          · exact Or.inr (Or.inr ⟨wb, rfl, hQsplit wb hsa⟩)
          · push Not at hsa
            have hna1 : ¬ M.σ.SameCycle x a := fun h ↦
              hsa.1 (h.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
            have hna2 : ¬ M.σ.SameCycle (M.α y) a := fun h ↦
              hsa.2 (h.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
            have hne_ax : a ≠ x := fun h ↦ hna1 (h ▸ Perm.SameCycle.rfl)
            by_cases hay : a = y
            · subst hay
              have hτ_s1 : τ.SameCycle (M.α x) (τ (M.α x)) :=
                Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
              rw [hτ_αx] at hτ_s1
              have hτ_s2 : τ.SameCycle y (τ y) :=
                Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
              rw [hτ_y] at hτ_s2
              have hτ1 : τ.SameCycle (M.α x) wb.1.1 := hτ_s1.trans hτ_s2
              exact Or.inr (Or.inr ⟨wb, rfl,
                (hQcomp αx wb (Z.sameComp_of_sameCycle_σ ((hZ_σ_sc αx wb).mpr hτ1))).mp hQαx⟩)
            · rcases ha with rfl | rfl | ⟨wu, hwu, hQwu⟩
              · exact absurd rfl hne_ax
              · exact absurd rfl hay
              · have hτu : τ.SameCycle wu.1.1 wb.1.1 := by
                  rw [← mem_orbitList_iff_sameCycle, hwu]
                  change M.σ a ∈ orbitList (M.σ * swap x (M.α y)) a
                  rw [orbitList_mul_swap_other M.σ hna1 hna2, mem_orbitList_iff_sameCycle]
                  exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
                exact Or.inr (Or.inr ⟨wb, rfl,
                  (hQcomp wu wb (Z.sameComp_of_sameCycle_σ ((hZ_σ_sc wu wb).mpr hτu))).mp hQwu⟩)
    have hP_σ_inv : ∀ a, P (M.σ a) → P a := by
      intro a ha
      have hstep : ∀ k, P ((M.σ ^ k) (M.σ a)) := by
        intro k; induction k with
        | zero => simpa using ha
        | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hP_σ _ ih
      have h1 := hstep (orbitLen M.σ a - 1)
      rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orbitLen_pos M.σ a),
        pow_orbitLen_eq] at h1
      exact h1
    have hP_comp : ∀ a b, M.SameComp a b → (P a ↔ P b) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact ⟨hP_α u, fun h ↦ M.α_invol u ▸ hP_α (M.α u) h⟩
        · exact ⟨hP_σ u, hP_σ_inv u⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hPz := (hP_comp (M.α x) z.1.1 hMz).mp (Or.inr (Or.inr ⟨αx, rfl, hQαx⟩))
    rcases hPz with h1 | h2' | ⟨w, hw, hQw⟩
    · exact absurd h1 z.1.2
    · exact absurd (Subtype.ext h2') z.2
    · exact (Subtype.ext (Subtype.ext hw)) ▸ hQw
  by_cases hsc : M.σ.SameCycle x (M.α y)
  · have hnumτ : numOrbits τ = M.numVerts + 1 := numOrbits_mul_swap_sameCycle M.σ hαy_ne_x.symm hsc
    obtain ⟨_, _, hsplit_τ, _⟩ := mul_swap_split_orbits M.σ hαy_ne_x.symm hsc
    by_cases h2 : M.φ y = x
    · -- 2-gon collapse: `V' = V`, `F' = F - 1`, `C' = 1`.
      have hV : Z.numVerts = M.numVerts := by
        rw [hV_del]; have h1 := numOrbits_deletePerm_fixed τ (hτ_x.trans h2); omega
      have hF := hF_2gon h2
      have hreach : ∀ z : Z.D, Z.SameComp αx z :=
        hprop (Z.SameComp αx) (Relation.EqvGen.refl _) hαx_αy_comp
          (fun _ _ huv ↦ ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h huv,
            fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ huv)⟩)
          (fun wb hwb ↦ by
            have hsc_x : M.σ.SameCycle x wb.1.1 := hwb.elim id (hsc.trans ·)
            rcases hsplit_τ wb.1.1 hsc_x with hx_sc | hαy_sc
            · exact absurd (hx_sc.eq_of_left (hτ_x.trans h2)).symm wb.1.2
            · exact Relation.EqvGen.trans _ _ _ hαx_αy_comp
                (Z.sameComp_of_sameCycle_σ ((hZ_σ_sc αy wb).mpr hαy_sc)))
      have hC_eq1 : Z.numComps = 1 := by
        unfold CombMap.numComps
        exact Fintype.card_eq_one_iff.mpr
          ⟨Quotient.mk _ αx, fun q ↦ Quotient.inductionOn q fun z ↦ Quotient.sound (hreach z).symm⟩
      exact ⟨by unfold CombMap.IsPlanar CombMap.eulerChar at hP ⊢; omega,
        fun _ ↦ ⟨hC_eq1, hF⟩, fun h ↦ absurd h2 h⟩
    · -- Pinched fold: `V' = V + 1`, `F' = F`, `eulerChar = 8`, `C' = 2`.
      have hτx_ne : τ x ≠ x := by rw [hτ_x]; exact h2
      have hV : Z.numVerts = M.numVerts + 1 := by
        rw [hV_del, numOrbits_deletePerm_not_fixed τ hτx_ne, hnumτ]
      have hF := hF_gen h2
      have hEul : Z.eulerChar = 8 := by
        unfold CombMap.IsPlanar at hP
        unfold CombMap.eulerChar at hP ⊢
        omega
      have hC_ge2 : 2 ≤ Z.numComps := by have := Z.euler_ineq; omega
      let w₀ : Z.D := ⟨⟨M.φ y, h2⟩, fun h ↦ hφy_ne_y (congrArg Subtype.val h)⟩
      have hτ_x_w0 : τ.SameCycle x w₀.1.1 := by
        have h1 : τ.SameCycle x (τ x) := Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
        rw [hτ_x] at h1; exact h1
      have hreach2 : ∀ z : Z.D, Z.SameComp αx z ∨ Z.SameComp w₀ z :=
        hprop (fun z ↦ Z.SameComp αx z ∨ Z.SameComp w₀ z)
          (Or.inl (Relation.EqvGen.refl _)) (Or.inl hαx_αy_comp)
          (fun _ _ huv ↦ ⟨fun h ↦ h.imp (Relation.EqvGen.trans _ _ _ · huv)
              (Relation.EqvGen.trans _ _ _ · huv),
            fun h ↦ h.imp (Relation.EqvGen.trans _ _ _ · (Relation.EqvGen.symm _ _ huv))
              (Relation.EqvGen.trans _ _ _ · (Relation.EqvGen.symm _ _ huv))⟩)
          (fun wb hwb ↦ by
            have hsc_x : M.σ.SameCycle x wb.1.1 := hwb.elim id (hsc.trans ·)
            rcases hsplit_τ wb.1.1 hsc_x with hx_sc | hαy_sc
            · exact Or.inr (Z.sameComp_of_sameCycle_σ
                ((hZ_σ_sc w₀ wb).mpr (hτ_x_w0.symm.trans hx_sc)))
            · exact Or.inl (Relation.EqvGen.trans _ _ _ hαx_αy_comp
                (Z.sameComp_of_sameCycle_σ ((hZ_σ_sc αy wb).mpr hαy_sc))))
      have hC_le2 : Z.numComps ≤ 2 := by
        unfold CombMap.numComps
        have hsub : (Finset.univ : Finset (Quotient Z.compSetoid)) ⊆
            {Quotient.mk _ αx, Quotient.mk _ w₀} := by
          intro q _; refine Quotient.inductionOn q fun z ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hreach2 z with h1 | h2'
          · left; exact Quotient.sound h1.symm
          · right; exact Quotient.sound h2'.symm
        calc Fintype.card (Quotient Z.compSetoid)
            ≤ ({Quotient.mk Z.compSetoid αx, Quotient.mk Z.compSetoid w₀} : Finset _).card :=
              Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      exact ⟨by unfold CombMap.IsPlanar; omega, fun h ↦ absurd h h2, fun _ ↦ hF⟩
  · -- Non-pinched fold (`u ≠ w`): `V' = V - 1`, `F' = F`, `C' = 1`.
    have h2 : M.φ y ≠ x := by
      intro h
      have h1 : M.σ.SameCycle (M.α y) (M.σ (M.α y)) :=
        Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
      change M.σ (M.α y) = x at h
      rw [h] at h1
      exact hsc h1.symm
    have hnumτ : numOrbits τ + 1 = M.numVerts :=
      numOrbits_mul_swap_not_sameCycle M.σ hαy_ne_x.symm hsc
    have hτx_ne : τ x ≠ x := by rw [hτ_x]; exact h2
    have hV : Z.numVerts + 1 = M.numVerts := by
      rw [hV_del, numOrbits_deletePerm_not_fixed τ hτx_ne]; exact hnumτ
    have hF := hF_gen h2
    have hmerge := orbitList_mul_swap_merge M.σ hsc
    have hreach : ∀ z : Z.D, Z.SameComp αx z :=
      hprop (Z.SameComp αx) (Relation.EqvGen.refl _) hαx_αy_comp
        (fun _ _ huv ↦ ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h huv,
          fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ huv)⟩)
        (fun wb hwb ↦ by
          have hmem_αy : M.α y ∈ orbitList τ (M.σ x) := by
            change M.α y ∈ orbitList (M.σ * swap x (M.α y)) (M.σ x)
            rw [hmerge, List.mem_append]; right
            rw [mem_orbitList_iff_sameCycle]
            exact Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
          have hmem_wb : wb.1.1 ∈ orbitList τ (M.σ x) := by
            change wb.1.1 ∈ orbitList (M.σ * swap x (M.α y)) (M.σ x)
            rw [hmerge, List.mem_append]
            rcases hwb with hx' | hαy'
            · left; rw [mem_orbitList_iff_sameCycle]
              exact (Perm.SameCycle.symm
                (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).trans hx'
            · right; rw [mem_orbitList_iff_sameCycle]
              exact (Perm.SameCycle.symm
                (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).trans hαy'
          have hτ_sc : τ.SameCycle (M.α y) wb.1.1 :=
            ((mem_orbitList_iff_sameCycle τ _ _).mp hmem_αy).symm.trans
              ((mem_orbitList_iff_sameCycle τ _ _).mp hmem_wb)
          exact Relation.EqvGen.trans _ _ _ hαx_αy_comp
            (Z.sameComp_of_sameCycle_σ ((hZ_σ_sc αy wb).mpr hτ_sc)))
    have hC_eq1 : Z.numComps = 1 := by
      unfold CombMap.numComps
      exact Fintype.card_eq_one_iff.mpr
        ⟨Quotient.mk _ αx, fun q ↦ Quotient.inductionOn q fun z ↦ Quotient.sound (hreach z).symm⟩
    exact ⟨by unfold CombMap.IsPlanar CombMap.eulerChar at hP ⊢; omega,
      fun h ↦ absurd h h2, fun _ ↦ hF⟩

lemma zipMap_orbitList (M : CombMap) (x : M.D) (hyx : M.φ x ≠ x) (hyα : M.φ x ≠ M.α x)
    (z : (zipMap M x hyx hyα).D) :
    (orbitList (zipMap M x hyx hyα).φ z).map (fun t ↦ t.1.1) =
      (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ M.φ x) := by
  classical
  rw [zipMap_φ_eq]
  have h1 := orbitList_deletePerm_map_val (deletePerm M.φ x) ⟨M.φ x, hyx⟩ z
  have h2 := orbitList_deletePerm_map_val M.φ x z.1
  calc (orbitList (deletePerm (deletePerm M.φ x) ⟨M.φ x, hyx⟩) z).map (fun t ↦ t.1.1)
      = ((orbitList (deletePerm (deletePerm M.φ x) ⟨M.φ x, hyx⟩) z).map Subtype.val).map
          Subtype.val := by rw [List.map_map]; rfl
    _ = ((orbitList (deletePerm M.φ x) z.1).filter (· ≠ ⟨M.φ x, hyx⟩)).map Subtype.val := by
          rw [h1]
    _ = ((orbitList (deletePerm M.φ x) z.1).map Subtype.val).filter (· ≠ M.φ x) := by
          rw [List.filter_map]; congr 1
          exact List.filter_congr (fun a _ ↦ by
            simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff])
    _ = ((orbitList M.φ z.1.1).filter (· ≠ x)).filter (· ≠ M.φ x) := by rw [h2]
    _ = (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ M.φ x) := by
          rw [List.filter_filter]
          refine List.filter_congr fun d _ ↦ ?_
          by_cases hdx : d = x
          · simp [hdx]
          · by_cases hdy : d = M.φ x
            · simp [hdy]
            · simp only [ne_eq, hdx, hdy, not_false_eq_true, and_self, decide_true, Bool.and_self]

/-! ### Section 3: Contracting a Non-Loop Degree-2 Vertex (`contractDeg2`) -/

/-- Contract a non-loop degree-2 vertex `{x, M.σ x}` (`M.σ x ≠ x`, `M.σ (M.σ x) = x`,
`M.σ x ≠ M.α x`) by deleting `{x, M.σ x}` and pairing `M.α x` with `M.α (M.σ x)`. -/
def contractDeg2 (M : CombMap) (x : M.D)
    (h1 : M.σ x ≠ x) (_h2 : M.σ (M.σ x) = x) (h3 : M.σ x ≠ M.α x) : CombMap where
  D := { z : { t : M.D // t ≠ x } // z ≠ ⟨M.σ x, h1⟩ }
  α := pairRemInv M x (M.σ x) h1 h3
  σ := deletePerm (deletePerm M.σ x) ⟨M.σ x, h1⟩
  α_invol := pairRemInv_invol M x (M.σ x) h1 h3
  α_ne := pairRemInv_ne M x (M.σ x) h1 h3

lemma contractDeg2_card (M : CombMap) (x : M.D)
    (h1 : M.σ x ≠ x) (h2 : M.σ (M.σ x) = x) (h3 : M.σ x ≠ M.α x) :
    Fintype.card (contractDeg2 M x h1 h2 h3).D + 2 = Fintype.card M.D := by
  change Fintype.card { z : { t : M.D // t ≠ x } // z ≠ ⟨M.σ x, h1⟩ } + 2 = Fintype.card M.D
  have ha : Fintype.card { z : { t : M.D // t ≠ x } // z ≠ ⟨M.σ x, h1⟩ } =
      Fintype.card { t : M.D // t ≠ x } - 1 := by simp
  have hb : Fintype.card { t : M.D // t ≠ x } = Fintype.card M.D - 1 := by simp
  rw [ha, hb]
  have hge2 : 2 ≤ Fintype.card M.D := Fintype.one_lt_card_iff.mpr ⟨x, M.σ x, h1.symm⟩
  omega

lemma contractDeg2_α_val (M : CombMap) (x : M.D)
    (h1 : M.σ x ≠ x) (h2 : M.σ (M.σ x) = x) (h3 : M.σ x ≠ M.α x)
    (z : (contractDeg2 M x h1 h2 h3).D) :
    ((contractDeg2 M x h1 h2 h3).α z).1.1 =
      if z.1.1 = M.α x then M.α (M.σ x)
      else if z.1.1 = M.α (M.σ x) then M.α x
      else M.α z.1.1 :=
  pairRemInv_val M x (M.σ x) h1 h3 z

lemma contractDeg2_φ_eq (M : CombMap) (x : M.D)
    (h1 : M.σ x ≠ x) (h2 : M.σ (M.σ x) = x) (h3 : M.σ x ≠ M.α x) :
    (contractDeg2 M x h1 h2 h3).φ = deletePerm (deletePerm M.φ x) ⟨M.σ x, h1⟩ := by
  set y := M.σ x
  have hαy_ne_x : M.α y ≠ x := fun h ↦ h3 (by
    have := congrArg M.α h; rw [M.α_invol] at this; exact this)
  have hφ_αx : M.φ (M.α x) = y := by simp [CombMap.φ, M.α_invol, y]
  have hφ_αy : M.φ (M.α y) = x := by simp [CombMap.φ, M.α_invol, y, h2]
  have hφx_ne_x : M.φ x ≠ x := fun h ↦ hαy_ne_x (M.φ.injective (hφ_αy.trans h.symm))
  have hφx_ne_y : M.φ x ≠ y := fun h ↦ (M.α_ne x) (M.φ.injective (hφ_αx.trans h.symm))
  have hφy_ne_x : M.φ y ≠ x := fun h ↦ (M.α_ne y) (M.φ.injective (hφ_αy.trans h.symm))
  have hφy_ne_y : M.φ y ≠ y := fun h ↦ h3 (M.φ.injective (h.trans hφ_αx.symm))
  ext z
  apply Subtype.ext; apply Subtype.ext
  have hL := deletePerm2_val M.σ h1 ((contractDeg2 M x h1 h2 h3).α z)
  have hR := deletePerm2_val M.φ h1 z
  change (deletePerm (deletePerm M.σ x) ⟨y, h1⟩ ((contractDeg2 M x h1 h2 h3).α z)).1.1 =
    (deletePerm (deletePerm M.φ x) ⟨y, h1⟩ z).1.1
  rw [hL, hR, contractDeg2_α_val]
  by_cases hz1 : z.1.1 = M.α x
  · have hσ_αy : M.σ (M.α y) = M.φ y := rfl
    simp only [hz1, ↓reduceIte, hφ_αx, hσ_αy, h1, hφy_ne_x, hφy_ne_y, y]
  · by_cases hz2 : z.1.1 = M.α (M.σ x)
    · have hσ_αx : M.σ (M.α x) = M.φ x := rfl
      have hαy_ne_αx : M.α (M.σ x) ≠ M.α x := fun h ↦ h1 (M.α.injective h)
      simp only [hz2, ↓reduceIte, hαy_ne_αx, hφ_αy, hσ_αx, hφx_ne_x, hφx_ne_y, y]
    · have hφz_ne_x : M.φ z.1.1 ≠ x := fun h ↦ hz2 (M.φ.injective (h.trans hφ_αy.symm))
      have hφz_ne_y : M.φ z.1.1 ≠ y := fun h ↦ hz1 (M.φ.injective (h.trans hφ_αx.symm))
      have hσ_αz : M.σ (M.α z.1.1) = M.φ z.1.1 := rfl
      simp only [hz1, hz2, ↓reduceIte, hσ_αz, hφz_ne_x, hφz_ne_y, y]

theorem contractDeg2_props (M : CombMap) (hP : M.IsPlanar) (hC : M.numComps = 1)
    (x : M.D) (h1 : M.σ x ≠ x) (h2 : M.σ (M.σ x) = x) (h3 : M.σ x ≠ M.α x) :
    let K := contractDeg2 M x h1 h2 h3
    K.IsPlanar ∧ K.numComps = 1 ∧ K.numVerts + 1 = M.numVerts ∧ K.numFaces = M.numFaces ∧
      (∀ z : K.D, (orbitList K.φ z).map (fun t ↦ t.1.1) =
        (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ M.σ x)) ∧
      (∀ z : K.D, orbitLen K.σ z = orbitLen M.σ z.1.1) := by
  classical
  set y := M.σ x
  set K := contractDeg2 M x h1 h2 h3
  set y' : { t : M.D // t ≠ x } := ⟨y, h1⟩
  have hαy_ne_x : M.α y ≠ x := fun h ↦ h3 (by
    have := congrArg M.α h; rw [M.α_invol] at this; exact this)
  have hσ1_fix : deletePerm M.σ x y' = y' := by
    apply Subtype.ext; rw [deletePerm_val]
    change (if M.σ y = x then M.σ x else M.σ y) = y
    simp [y, h2]
  have hV : K.numVerts + 1 = M.numVerts := by
    change numOrbits (deletePerm (deletePerm M.σ x) y') + 1 = M.numVerts
    rw [numOrbits_deletePerm_fixed _ hσ1_fix, numOrbits_deletePerm_not_fixed M.σ h1]; rfl
  have hφ_αx : M.φ (M.α x) = y := by simp [CombMap.φ, M.α_invol, y]
  have hφ_αy : M.φ (M.α y) = x := by simp [CombMap.φ, M.α_invol, y, h2]
  have hφx_ne_x : M.φ x ≠ x := fun h ↦ hαy_ne_x (M.φ.injective (hφ_αy.trans h.symm))
  have hφx_ne_y : M.φ x ≠ y := fun h ↦ (M.α_ne x) (M.φ.injective (hφ_αx.trans h.symm))
  have hφy_ne_y : M.φ y ≠ y := fun h ↦ h3 (M.φ.injective (h.trans hφ_αx.symm))
  have hφ1_ne : deletePerm M.φ x y' ≠ y' := by
    intro hfix
    have hv := congrArg Subtype.val hfix
    rw [deletePerm_val] at hv
    change (if M.φ y = x then M.φ x else M.φ y) = y at hv
    split_ifs at hv <;> [exact hφx_ne_y hv; exact hφy_ne_y hv]
  have hF : K.numFaces = M.numFaces := by
    have hK_F : K.numFaces = numOrbits (deletePerm (deletePerm M.φ x) y') := by
      unfold CombMap.numFaces; rw [contractDeg2_φ_eq]; rfl
    rw [hK_F, numOrbits_deletePerm_not_fixed _ hφ1_ne,
      numOrbits_deletePerm_not_fixed M.φ hφx_ne_x]; rfl
  have hcard : Fintype.card K.D + 2 = Fintype.card M.D := contractDeg2_card M x h1 h2 h3
  let αx : K.D := ⟨⟨M.α x, M.α_ne x⟩, fun h ↦ h3.symm (congrArg Subtype.val h)⟩
  let αy : K.D := ⟨⟨M.α y, hαy_ne_x⟩, fun h ↦ (M.α_ne y) (congrArg Subtype.val h)⟩
  have hK_α_pair : K.α αx = αy := by
    apply Subtype.ext; apply Subtype.ext; rw [contractDeg2_α_val]; simp [αx, αy, y]
  have hK_α_eq : ∀ z : K.D, z ≠ αx → z ≠ αy → (K.α z).1.1 = M.α z.1.1 := by
    intro z ha hb
    have hz1 : z.1.1 ≠ M.α x := fun h ↦ ha (Subtype.ext (Subtype.ext h))
    have hz2 : z.1.1 ≠ M.α (M.σ x) := fun h ↦ hb (Subtype.ext (Subtype.ext h))
    rw [contractDeg2_α_val]; simp only [hz1, hz2, ↓reduceIte]
  have hK_σ_sc : ∀ a b : K.D, K.σ.SameCycle a b ↔ M.σ.SameCycle a.1.1 b.1.1 := fun a b ↦
    (sameCycle_deletePerm (deletePerm M.σ x) y' a b).trans (sameCycle_deletePerm M.σ x a.1 b.1)
  have hC_eq1 : K.numComps = 1 := by
    have hreach : ∀ z : K.D, K.SameComp αx z := by
      intro z
      obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp hC
      have hMz : M.SameComp (M.α x) z.1.1 := Quotient.exact ((hq0 _).trans (hq0 _).symm)
      let P : M.D → Prop := fun a ↦ a = x ∨ a = y ∨ ∃ w : K.D, w.1.1 = a ∧ K.SameComp αx w
      have hP_α : ∀ a, P a → P (M.α a) := by
        intro a ha
        rcases ha with rfl | rfl | ⟨w, rfl, hwx⟩
        · exact Or.inr (Or.inr ⟨αx, rfl, Relation.EqvGen.refl _⟩)
        · exact Or.inr (Or.inr ⟨αy, rfl, hK_α_pair ▸ K.sameComp_α αx⟩)
        · by_cases hw1 : w = αx
          · subst hw1; exact Or.inl (M.α_invol x)
          · by_cases hw2 : w = αy
            · subst hw2; exact Or.inr (Or.inl (M.α_invol y))
            · exact Or.inr (Or.inr ⟨K.α w, hK_α_eq w hw1 hw2,
                Relation.EqvGen.trans _ _ _ hwx (K.sameComp_α w)⟩)
      have hP_σ : ∀ a, P a → P (M.σ a) := by
        intro a ha
        rcases ha with rfl | rfl | ⟨w, rfl, hwx⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h2
        · have hne1 : M.σ w.1.1 ≠ x := fun h ↦ w.2 (Subtype.ext (M.σ.injective (h.trans h2.symm)))
          have hne2 : M.σ w.1.1 ≠ y := fun h ↦ w.1.2 (M.σ.injective h)
          let wb : K.D := ⟨⟨M.σ w.1.1, hne1⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩
          exact Or.inr (Or.inr ⟨wb, rfl, Relation.EqvGen.trans _ _ _ hwx
            (K.sameComp_of_sameCycle_σ
              ((hK_σ_sc w wb).mpr (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))⟩)
      have hP_σ_inv : ∀ a, P (M.σ a) → P a := by
        intro a ha
        have hstep : ∀ k, P ((M.σ ^ k) (M.σ a)) := by
          intro k; induction k with
          | zero => simpa using ha
          | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hP_σ _ ih
        have h1' := hstep (orbitLen M.σ a - 1)
        rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orbitLen_pos M.σ a),
          pow_orbitLen_eq] at h1'
        exact h1'
      have hP_comp : ∀ a b, M.SameComp a b → (P a ↔ P b) := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · exact ⟨hP_α u, fun h ↦ M.α_invol u ▸ hP_α (M.α u) h⟩
          · exact ⟨hP_σ u, hP_σ_inv u⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hPz := (hP_comp (M.α x) z.1.1 hMz).mp
        (Or.inr (Or.inr ⟨αx, rfl, Relation.EqvGen.refl _⟩))
      rcases hPz with h1' | h2' | ⟨w, hw, hwc⟩
      · exact absurd h1' z.1.2
      · exact absurd (Subtype.ext h2') z.2
      · exact (Subtype.ext (Subtype.ext hw)) ▸ hwc
    unfold CombMap.numComps
    exact Fintype.card_eq_one_iff.mpr
      ⟨Quotient.mk _ αx, fun q ↦ Quotient.inductionOn q fun z ↦ Quotient.sound (hreach z).symm⟩
  have horb_φ : ∀ z : K.D, (orbitList K.φ z).map (fun t ↦ t.1.1) =
      (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
    intro z
    rw [contractDeg2_φ_eq]
    have ha := orbitList_deletePerm_map_val (deletePerm M.φ x) y' z
    have hb := orbitList_deletePerm_map_val M.φ x z.1
    calc (orbitList (deletePerm (deletePerm M.φ x) y') z).map (fun t ↦ t.1.1)
        = ((orbitList (deletePerm (deletePerm M.φ x) y') z).map Subtype.val).map Subtype.val := by
            rw [List.map_map]; rfl
      _ = ((orbitList (deletePerm M.φ x) z.1).filter (· ≠ y')).map Subtype.val := by rw [ha]
      _ = ((orbitList (deletePerm M.φ x) z.1).map Subtype.val).filter (· ≠ y) := by
            rw [List.filter_map]; congr 1
            exact List.filter_congr (fun a _ ↦ by
              simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, y'])
      _ = ((orbitList M.φ z.1.1).filter (· ≠ x)).filter (· ≠ y) := by rw [hb]
      _ = (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
            rw [List.filter_filter]
            exact List.filter_congr (fun d _ ↦ by
              by_cases hdx : d = x <;> by_cases hdy : d = y <;> simp [hdx, hdy])
  have horb_σ : ∀ z : K.D, orbitLen K.σ z = orbitLen M.σ z.1.1 := by
    intro z
    have hnot_x : ¬ M.σ.SameCycle z.1.1 x := by
      intro hsc
      obtain ⟨k, hk⟩ := hsc.symm.exists_nat_pow_eq
      have hpow : ∀ n : ℕ, (M.σ ^ n) x = x ∨ (M.σ ^ n) x = y := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h | h
          · exact Or.inr (by rw [h])
          · exact Or.inl (by rw [h]; exact h2)
      rcases hpow k with h | h
      · exact z.1.2 (hk.symm.trans h)
      · exact z.2 (Subtype.ext (hk.symm.trans h))
    have hnot_y : ¬ M.σ.SameCycle z.1.1 y := fun h ↦
      hnot_x (h.trans (h2 ▸ Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
    have ha := orbitList_deletePerm_map_val (deletePerm M.σ x) y' z
    have hb := orbitList_deletePerm_map_val M.σ x z.1
    have hmap : (orbitList K.σ z).map (fun t ↦ t.1.1) = orbitList M.σ z.1.1 := by
      calc (orbitList K.σ z).map (fun t ↦ t.1.1)
          = ((orbitList (deletePerm (deletePerm M.σ x) y') z).map Subtype.val).map Subtype.val := by
              rw [List.map_map]; rfl
        _ = ((orbitList (deletePerm M.σ x) z.1).filter (· ≠ y')).map Subtype.val := by rw [ha]
        _ = ((orbitList (deletePerm M.σ x) z.1).map Subtype.val).filter (· ≠ y) := by
              rw [List.filter_map]; congr 1
              exact List.filter_congr (fun a _ ↦ by
                simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, y'])
        _ = ((orbitList M.σ z.1.1).filter (· ≠ x)).filter (· ≠ y) := by rw [hb]
        _ = orbitList M.σ z.1.1 := by
              have hx_f : (orbitList M.σ z.1.1).filter (· ≠ x) = orbitList M.σ z.1.1 :=
                List.filter_eq_self.mpr (fun a ha ↦ by
                  rw [decide_eq_true_iff]; intro hax; rw [hax] at ha
                  exact hnot_x ((mem_orbitList_iff_sameCycle M.σ z.1.1 x).mp ha))
              rw [hx_f]
              exact List.filter_eq_self.mpr (fun a ha ↦ by
                rw [decide_eq_true_iff]; intro hay; rw [hay] at ha
                exact hnot_y ((mem_orbitList_iff_sameCycle M.σ z.1.1 y).mp ha))
    have := congrArg List.length hmap
    simpa [orbitList_length] using this
  have hK_planar : K.IsPlanar := by
    unfold CombMap.IsPlanar CombMap.eulerChar at hP ⊢
    omega
  exact ⟨hK_planar, hC_eq1, hV, hF, horb_φ, horb_σ⟩

end Ivanov.Proof
