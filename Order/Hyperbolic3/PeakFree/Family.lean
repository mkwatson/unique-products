/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.Statement
public import Collision.Diffuse

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Families of non-diffuse unique-product groups

This file proves Theorems 16 and 17 of `UPMech`:

* `UPMech.Family.m036Cover3_nonDiffuse_of_up` (Theorem 16): the index-3 normal subgroup
  `m036Cover3` of `π₁(m036(-3, 2))` is normal of index `3`, is non-diffuse (certified by an
  explicit 17-element ravel), and inherits `UniqueProds` from `π₁(m036(-3, 2))`.
* `UPMech.Family.infinite_family_nonDiffuse_uniqueProds` (Theorem 17): for any non-diffuse
  `UniqueProds` group `G₀` with `Hom(G₀, ℤ) = 0`, the products `G₀ × (Fin n → Multiplicative ℤ)`
  form an infinite sequence of pairwise non-isomorphic non-diffuse groups with `UniqueProds`.
-/

@[expose] public section

namespace UPMech.Family

open Finset Proof Proof.L Witness.M44 UPMech

/-! ### Part 1: Theorem 16 (`m036Cover3` index-3 cover and 17-element ravel) -/

/-- The 17-element ravel certificate inside `m036Cover3 = ker(m036Mod3A)`. -/
private def cover3Data : List Proof.Item := [
  ⟨[], [A, A, B, A], [a, b, a, a], []⟩,
  ⟨[b], [], [b, b], []⟩,
  ⟨[B], [], [B, B], []⟩,
  ⟨[B, B], [a, b, a, a, b, a, a, a], [b, a, b, b, A], [(0, 0), (5, 65), (1, 197)]⟩,
  ⟨[b, b], [A, B, A, A, b], [b, a, a, b, a, b, b], []⟩,
  ⟨[a, b, a, a], [], [A, B, A, B, B, A, B], [(0, 5), (0, 134)]⟩,
  ⟨[A, A, B, A], [], [b, a, b, b, a, b, a], [(0, 73), (1, 202)]⟩,
  ⟨[b, a, b, A], [b], [b, a, b, b, A], []⟩,
  ⟨[a, B, A, B], [B], [A, B, A, A, b], [(0, 9)]⟩,
  ⟨[b, a, b, b, A], [B], [b, a, b, b, a, b, a], [(0, 70)]⟩,
  ⟨[A, B, A, A, b], [b], [A, B, A, B, B, A, B], [(0, 65)]⟩,
  ⟨[A, b, a, b, b], [b, b], [a, b, a, a], [(0, 69)]⟩,
  ⟨[A, B, A, B, B, A, B], [a, B, A, B], [A, b, a, b, b], [(0, 201)]⟩,
  ⟨[b, a, b, b, a, b, a], [A, A, B, A, A, b, a], [b, a, b, A], [(0, 141), (3, 0)]⟩,
  ⟨[A, A, B, A, A, b, a], [A, A, B, A], [B, B], [(0, 67)]⟩,
  ⟨[b, a, a, b, a, b, b], [A, b, a, b, b], [A, A, B, A], [(0, 131), (2, 0)]⟩,
  ⟨[a, b, a, a, b, a, a, a], [A, A, B, A, A, b, a], [a, b, a, a], [(1, 5), (0, 139), (3, 9)]⟩
]

/-- Full fingerprint separating all 17 words of `cover3Data` in `GroupOfFilling` via
`(M44.act, Five.χ, Nine.η)`. -/
private def cover3Key (w : Proof.Word) :
    (List (Fin 8)) × Five.Q × Nine.D :=
  ((List.finRange 8).map fun i ↦ Proof.ev Witness.M44.act w i,
    Proof.ev Five.degree w,
    Proof.ev Nine.deg w)

private lemma cover3_act_r : ∀ i : Fin 8, Proof.ev Witness.M44.act r i = i := by decide
private lemma cover3_act_s : ∀ i : Fin 8, Proof.ev Witness.M44.act s i = i := by decide
private lemma cover3_keys_nodup : ((Proof.words cover3Data).map cover3Key).Nodup := by decide
private lemma cover3_all_ok : cover3Data.all (Proof.ok r s cover3Data) = true := by decide
private lemma cover3_all_in_ker :
    (Proof.words cover3Data).all (fun w ↦ (Proof.ev Nine.deg w).toAdd.1 == (0 : ZMod 3)) = true := by
  decide

/-- Every element of `Proof.support r s cover3Data` belongs to `m036Cover3`. -/
private lemma cover3_mem_sub (w : Proof.Word) (hw : w ∈ Proof.words cover3Data) :
    Proof.val r s w ∈ m036Cover3 := by
  have h := List.all_eq_true.mp cover3_all_in_ker w hw
  simp only [beq_iff_eq] at h
  change m036Mod3A (Proof.val r s w) = 1
  simp only [m036Mod3A, MonoidHom.comp_apply, Nine.project]
  change Multiplicative.ofAdd (Proof.ev Nine.deg w).toAdd.1 = 1
  rw [h]; rfl

/-- `m036Cover3` is not diffuse, witnessed by the 17-element ravel `cover3Data`. -/
private lemma m036Cover3_not_diffuse : ¬ Collision.Diffuse m036Cover3 := by
  classical
  obtain ⟨ρAct, hρAct⟩ := Proof.action r s Witness.M44.act cover3_act_r cover3_act_s
  have hnd : ((Proof.words cover3Data).map (Proof.val r s)).Nodup := by
    apply List.Nodup.of_map (fun g : GroupOfFilling ↦
      ((List.finRange 8).map fun i ↦ ρAct g i, Five.χ g, Nine.η g))
    rw [List.map_map]
    have hfun : (fun g : GroupOfFilling ↦
        ((List.finRange 8).map fun i ↦ ρAct g i, Five.χ g, Nine.η g)) ∘ Proof.val r s =
        cover3Key := by
      funext w
      simp only [Function.comp_def, cover3Key, hρAct, Five.project, Nine.project]
    rw [hfun]
    exact cover3_keys_nodup
  -- Build the 17-element finset inside `m036Cover3`.
  let toSub (w : Proof.Word) : m036Cover3 :=
    if hw : w ∈ Proof.words cover3Data then ⟨Proof.val r s w, cover3_mem_sub w hw⟩ else 1
  let S : Finset m036Cover3 := ((Proof.words cover3Data).map toSub).toFinset
  have hmemS : ∀ (w : Proof.Word) (hw : w ∈ Proof.words cover3Data),
      (⟨Proof.val r s w, cover3_mem_sub w hw⟩ : m036Cover3) ∈ S := by
    intro w hw
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨w, hw, ?_⟩
    simp [toSub, hw]
  have hSne : S.Nonempty := by
    have h0 : ([] : Proof.Word) ∈ Proof.words cover3Data := by decide
    exact ⟨⟨Proof.val r s [], cover3_mem_sub [] h0⟩, hmemS [] h0⟩
  have hrav : Collision.IsRavel S := by
    refine ⟨hSne, fun x hx ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hto : toSub w = ⟨Proof.val r s w, cover3_mem_sub w hw⟩ := by simp [toSub, hw]
    rw [hto]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have hok := List.all_eq_true.mp cover3_all_ok t ht
    simp only [Proof.ok, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hy, hz⟩, hxy⟩, hcert⟩ := hok
    have hne : Proof.val r s t.y ≠ Proof.val r s t.x := fun heq ↦
      hxy (List.inj_on_of_nodup_map hnd (List.mem_map_of_mem ht) hy heq.symm)
    have hspec := Proof.cert_spec r s hcert
    simp only [Proof.val, Proof.ev_back, Proof.ev_cat] at hspec
    change (Proof.val r s t.x)⁻¹ * Proof.val r s t.y = (Proof.val r s t.z)⁻¹ * Proof.val r s t.x
      at hspec
    let ySub : m036Cover3 := ⟨Proof.val r s t.y, cover3_mem_sub t.y hy⟩
    let zSub : m036Cover3 := ⟨Proof.val r s t.z, cover3_mem_sub t.z hz⟩
    let xSub : m036Cover3 := ⟨Proof.val r s t.x, cover3_mem_sub t.x hw⟩
    refine ⟨ySub * xSub⁻¹, fun h1 ↦ hne (mul_inv_eq_one.mp (congrArg Subtype.val h1)), ?_, ?_⟩
    · have : ySub * xSub⁻¹ * xSub = ySub := inv_mul_cancel_right _ _
      rw [this]
      exact hmemS t.y hy
    · have : (ySub * xSub⁻¹)⁻¹ * xSub = zSub := by
        apply Subtype.ext
        change (Proof.val r s t.y * (Proof.val r s t.x)⁻¹)⁻¹ * Proof.val r s t.x =
          Proof.val r s t.z
        have hinv := congrArg Inv.inv hspec
        rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv] at hinv
        rw [mul_inv_rev, inv_inv, mul_assoc, hinv, mul_inv_cancel_left]
      rw [this]
      exact hmemS t.z hz
  intro hdiff
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff) S hrav

/-- `UniqueProds` pulls back along any injective group homomorphism. -/
lemma uniqueProds_of_injective {G H : Type*} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) (hup : UniqueProds G) : UniqueProds H := by
  classical
  constructor
  intro A B hA hB
  obtain ⟨fa, hfa, fb, hfb, huniq⟩ := hup.uniqueMul_of_nonempty (hA.image f) (hB.image f)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hfa
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hfb
  refine ⟨a, ha, b, hb, fun x y hx hy hxy ↦ ?_⟩
  have hfx : f x ∈ A.image f := mem_image_of_mem f hx
  have hfy : f y ∈ B.image f := mem_image_of_mem f hy
  have hfxy : f x * f y = f a * f b := by rw [← map_mul, ← map_mul, hxy]
  obtain ⟨h1, h2⟩ := huniq hfx hfy hfxy
  exact ⟨hf h1, hf h2⟩

/-- **Theorem 16 (Second closed hyperbolic 3-manifold)**: the index-3 normal subgroup `m036Cover3`
of `π₁(m036(-3, 2))` (volume `3 * 2 V_tet ≈ 6.0896`) is normal of index `3`, is not diffuse
(witnessed by an explicit 17-element ravel), and inherits `UniqueProds` from `π₁(m036(-3, 2))`. -/
theorem m036Cover3_nonDiffuse_of_up :
    m036Cover3.Normal ∧ m036Cover3.index = 3 ∧
      ¬ Collision.Diffuse m036Cover3 ∧
      (UniqueProds Witness.M44.GroupOfFilling → UniqueProds m036Cover3) := by
  have hnorm : m036Cover3.Normal := MonoidHom.normal_ker m036Mod3A
  have hsurj : Function.Surjective m036Mod3A := by
    intro q
    obtain ⟨g, hg⟩ := Nine.onto (Multiplicative.ofAdd (q.toAdd, (0 : ZMod 3)))
    refine ⟨g, ?_⟩
    simp only [m036Mod3A, MonoidHom.comp_apply, hg]
    rfl
  have hidx : m036Cover3.index = 3 := by
    change m036Mod3A.ker.index = 3
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
    have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 3))) =
        Nat.card (Multiplicative (ZMod 3)) := Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hcard, Nat.card_eq_fintype_card]
    have : Fintype.card (Multiplicative (ZMod 3)) = Fintype.card (ZMod 3) :=
      Fintype.card_congr Multiplicative.toAdd
    rw [this, ZMod.card]
  exact ⟨hnorm, hidx, m036Cover3_not_diffuse,
    fun hup ↦ uniqueProds_of_injective m036Cover3.subtype Subtype.val_injective hup⟩

/-! ### Part 2: Theorem 17 (Infinite non-isomorphic family `G₀ × ℤⁿ`) -/

/-- Direct product of two `UniqueProds` groups has `UniqueProds`. -/
private lemma uniqueProds_prod {G H : Type*} [Group G] [Group H]
    (hG : UniqueProds G) (hH : UniqueProds H) : UniqueProds (G × H) := by
  classical
  constructor
  intro A B hA hB
  obtain ⟨a₀, ha₀, b₀, hb₀, huniqG⟩ :=
    hG.uniqueMul_of_nonempty (hA.image Prod.fst) (hB.image Prod.fst)
  let A₀ : Finset H := (A.filter fun p ↦ p.1 = a₀).image Prod.snd
  let B₀ : Finset H := (B.filter fun p ↦ p.1 = b₀).image Prod.snd
  have hA₀ : A₀.Nonempty := by
    obtain ⟨p, hpA, rfl⟩ := mem_image.mp ha₀
    exact ⟨p.2, mem_image.mpr ⟨p, mem_filter.mpr ⟨hpA, rfl⟩, rfl⟩⟩
  have hB₀ : B₀.Nonempty := by
    obtain ⟨q, hqB, rfl⟩ := mem_image.mp hb₀
    exact ⟨q.2, mem_image.mpr ⟨q, mem_filter.mpr ⟨hqB, rfl⟩, rfl⟩⟩
  obtain ⟨x₀, hx₀, y₀, hy₀, huniqH⟩ := hH.uniqueMul_of_nonempty hA₀ hB₀
  obtain ⟨p₀, hp₀f, rfl⟩ := mem_image.mp hx₀
  obtain ⟨q₀, hq₀f, rfl⟩ := mem_image.mp hy₀
  obtain ⟨hp₀A, hp₀1⟩ := mem_filter.mp hp₀f
  obtain ⟨hq₀B, hq₀1⟩ := mem_filter.mp hq₀f
  refine ⟨p₀, hp₀A, q₀, hq₀B, fun p q hpA hqB hpq ↦ ?_⟩
  have hfst : p.1 * q.1 = a₀ * b₀ := by
    have := congrArg Prod.fst hpq
    rwa [Prod.fst_mul, Prod.fst_mul, hp₀1, hq₀1] at this
  obtain ⟨hp1, hq1⟩ := huniqG (mem_image_of_mem Prod.fst hpA) (mem_image_of_mem Prod.fst hqB) hfst
  have hsnd : p.2 * q.2 = p₀.2 * q₀.2 := congrArg Prod.snd hpq
  obtain ⟨hp2, hq2⟩ := huniqH
    (mem_image.mpr ⟨p, mem_filter.mpr ⟨hpA, hp1⟩, rfl⟩)
    (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqB, hq1⟩, rfl⟩) hsnd
  exact ⟨Prod.ext (hp1.trans hp₀1.symm) hp2, Prod.ext (hq1.trans hq₀1.symm) hq2⟩

/-- `Fin n → Multiplicative ℤ` is left-orderable (lexicographic order), hence diffuse and
`UniqueProds`. -/
private lemma leftOrderable_fin_mulInt (n : ℕ) :
    Collision.IsLeftOrderable (Fin n → Multiplicative ℤ) := by
  classical
  let pos (f : Fin n → Multiplicative ℤ) : Prop :=
    ∃ i : Fin n, (∀ j : Fin n, j < i → (f j).toAdd = 0) ∧ 0 < (f i).toAdd
  have hpos_not_one : ¬ pos 1 := by
    rintro ⟨i, -, hi⟩
    simp at hi
  have hpos_mul : ∀ f g, pos f → pos g → pos (f * g) := by
    rintro f g ⟨i, hfi, hpos_i⟩ ⟨k, hgk, hpos_k⟩
    rcases lt_trichotomy i k with hik | rfl | hki
    · refine ⟨i, fun j hj ↦ ?_, ?_⟩
      · simp [hfi j hj, hgk j (hj.trans hik)]
      · simp [hgk i hik, hpos_i]
    · refine ⟨i, fun j hj ↦ ?_, ?_⟩
      · simp [hfi j hj, hgk j hj]
      · simp; omega
    · refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · simp [hfi j (hj.trans hki), hgk j hj]
      · simp [hfi k hki, hpos_k]
  have hpos_tri : ∀ f : Fin n → Multiplicative ℤ, f = 1 ∨ pos f ∨ pos f⁻¹ := by
    intro f
    by_cases h1 : f = 1
    · exact Or.inl h1
    · right
      let S : Finset (Fin n) := univ.filter fun i ↦ (f i).toAdd ≠ 0
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply h1
        funext i
        have hi : i ∉ S := hemp ▸ notMem_empty i
        simp only [S, mem_filter, mem_univ, true_and, not_not] at hi
        exact Multiplicative.toAdd.injective (by simpa using hi)
      let i₀ : Fin n := S.min' hSne
      have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
      have hi₀_ne : (f i₀).toAdd ≠ 0 := (mem_filter.mp hi₀_mem).2
      have hbefore : ∀ j : Fin n, j < i₀ → (f j).toAdd = 0 := by
        intro j hj
        by_contra hnz
        have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ j, hnz⟩
        exact (Finset.min'_le S j hjS).not_gt hj
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos'
      · right
        refine ⟨i₀, fun j hj ↦ by simp [hbefore j hj], by simp; omega⟩
      · left
        exact ⟨i₀, hbefore, hpos'⟩
  let ltRel (a b : Fin n → Multiplicative ℤ) : Prop := pos (a⁻¹ * b)
  let leRel (a b : Fin n → Multiplicative ℤ) : Prop := a = b ∨ ltRel a b
  have hlt_irrefl : ∀ a, ¬ ltRel a a := fun a h ↦ hpos_not_one (by simpa [ltRel] using h)
  have hlt_trans : ∀ a b c, ltRel a b → ltRel b c → ltRel a c := fun a b c hab hbc ↦ by
    have : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
    dsimp only [ltRel]; rw [this]; exact hpos_mul _ _ hab hbc
  have hlt_asym : ∀ a b, ltRel a b → ¬ ltRel b a := fun a b hab hba ↦
    hlt_irrefl a (hlt_trans a b a hab hba)
  letI : DecidableRel leRel := Classical.decRel _
  let instLO : LinearOrder (Fin n → Multiplicative ℤ) :=
    { le := leRel
      lt := ltRel
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (hlt_trans a b c hab hbc)
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro hab
          refine ⟨Or.inr hab, ?_⟩
          rintro (hba | hba)
          · exact hlt_irrefl b (hba ▸ hab)
          · exact hlt_asym a b hab hba
        · rintro ⟨rfl | hab, hnba⟩
          · exact (hnba (Or.inl rfl)).elim
          · exact hab
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact (hlt_asym a b hab hba).elim
      le_total := fun a b ↦ by
        rcases hpos_tri (a⁻¹ * b) with h1 | hp | hi
        · left; left; exact inv_mul_eq_one.mp h1
        · left; right; exact hp
        · right; right
          have : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
          rwa [this] at hi
      toDecidableLE := inferInstance
      min := fun a b ↦ if leRel a b then a else b
      max := fun a b ↦ if leRel a b then b else a
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl }
  refine ⟨instLO, ⟨fun a b c hbc ↦ ?_⟩⟩
  change pos ((a * b)⁻¹ * (a * c))
  have : (a * b)⁻¹ * (a * c) = b⁻¹ * c := by group
  rw [this]
  exact hbc

/-- An additive equivalence `(Fin m → ℤ) ≃+ (Fin n → ℤ)` forces `m = n` via reduction modulo `2`. -/
private lemma eq_of_addEquiv_fin_int {m n : ℕ} (F : (Fin m → ℤ) ≃+ (Fin n → ℤ)) : m = n := by
  let mod2 (k : ℕ) (v : Fin k → ℤ) : Fin k → ZMod 2 := fun i ↦ (v i : ZMod 2)
  let lift2 (k : ℕ) (x : Fin k → ZMod 2) : Fin k → ℤ := fun i ↦ ((x i).val : ℤ)
  have hmod_congr : ∀ {k l : ℕ} (φ : (Fin k → ℤ) →+ (Fin l → ℤ)) (u v : Fin k → ℤ),
      mod2 k u = mod2 k v → mod2 l (φ u) = mod2 l (φ v) := by
    intro k l φ u v huv
    have heven : ∃ w : Fin k → ℤ, u - v = (2 : ℤ) • w := by
      have hex : ∀ i : Fin k, ∃ t : ℤ, u i - v i = 2 * t := by
        intro i
        have hi : ((u i - v i : ℤ) : ZMod 2) = 0 := by
          have := congrFun huv i
          dsimp only [mod2] at this
          rw [Int.cast_sub, this, sub_self]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
        exact hi
      choose w hw using hex
      exact ⟨w, funext fun i ↦ by simpa [Pi.sub_apply, zsmul_eq_mul] using hw i⟩
    obtain ⟨w, hw⟩ := heven
    funext j
    dsimp only [mod2]
    have hdiff : φ u - φ v = (2 : ℤ) • φ w := by
      rw [← map_sub, hw, map_zsmul]
    have hj : φ u j - φ v j = 2 * φ w j := by
      simpa [Pi.sub_apply, zsmul_eq_mul] using congrFun hdiff j
    have h0 : ((φ u j - φ v j : ℤ) : ZMod 2) = 0 := by
      rw [hj, Int.cast_mul, Int.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    rw [Int.cast_sub, sub_eq_zero] at h0
    exact h0
  have hmod_lift : ∀ (k : ℕ) (x : Fin k → ZMod 2), mod2 k (lift2 k x) = x := by
    intro k x; funext i; simp [mod2, lift2]
  let e2 : (Fin m → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := fun x ↦ mod2 n (F (lift2 m x))
      invFun := fun y ↦ mod2 m (F.symm (lift2 n y))
      left_inv := fun x ↦ by
        dsimp only
        have h1 := hmod_congr F.symm.toAddMonoidHom (lift2 n (mod2 n (F (lift2 m x))))
          (F (lift2 m x)) (hmod_lift n _)
        change mod2 m (F.symm.toAddMonoidHom (lift2 n (mod2 n (F (lift2 m x))))) = x
        rw [h1]
        change mod2 m (F.symm (F (lift2 m x))) = x
        rw [F.symm_apply_apply]
        exact hmod_lift m x
      right_inv := fun y ↦ by
        dsimp only
        have h1 := hmod_congr F.toAddMonoidHom (lift2 m (mod2 m (F.symm (lift2 n y))))
          (F.symm (lift2 n y)) (hmod_lift m _)
        change mod2 n (F.toAddMonoidHom (lift2 m (mod2 m (F.symm (lift2 n y))))) = y
        rw [h1]
        change mod2 n (F (F.symm (lift2 n y))) = y
        rw [F.apply_symm_apply]
        exact hmod_lift n y }
  have hcard := Fintype.card_congr e2
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard

/-- **Theorem 17 (Infinite non-isomorphic family of non-diffuse UP groups)**: for any non-diffuse
UP group `G₀` with no nontrivial homomorphism to `ℤ` (such as `π₁(m036(-3, 2))`), the products
`G₀ × (Fin n → Multiplicative ℤ)` form an infinite sequence of pairwise non-isomorphic non-diffuse
groups with unique products. -/
theorem infinite_family_nonDiffuse_uniqueProds (G₀ : Type*) [Group G₀]
    (hup : UniqueProds G₀) (hnd : ¬ Collision.Diffuse G₀)
    (htr : ∀ φ : G₀ →* Multiplicative ℤ, φ = 1) :
    (∀ n : ℕ, UniqueProds (G₀ × (Fin n → Multiplicative ℤ))) ∧
    (∀ n : ℕ, ¬ Collision.Diffuse (G₀ × (Fin n → Multiplicative ℤ))) ∧
    (∀ m n : ℕ,
      Nonempty (G₀ × (Fin m → Multiplicative ℤ) ≃* G₀ × (Fin n → Multiplicative ℤ)) →
      m = n) := by
  refine ⟨fun n ↦ ?_, fun n hdiff ↦ ?_, fun m n ⟨e⟩ ↦ ?_⟩
  · letI : Collision.Diffuse (Fin n → Multiplicative ℤ) := (leftOrderable_fin_mulInt n).diffuse
    exact uniqueProds_prod hup inferInstance
  · letI : Collision.Diffuse (G₀ × (Fin n → Multiplicative ℤ)) := hdiff
    have hinj : Function.Injective (MonoidHom.inl G₀ (Fin n → Multiplicative ℤ)) :=
      fun _ _ h ↦ congrArg Prod.fst h
    exact hnd (Collision.Diffuse.of_injective (MonoidHom.inl G₀ (Fin n → Multiplicative ℤ)) hinj)
  · -- Extract an additive equivalence `(Fin m → ℤ) ≃+ (Fin n → ℤ)` from `Hom(-, Multiplicative ℤ)`.
    let mkZ (k : ℕ) (v : Fin k → ℤ) :
        (G₀ × (Fin k → Multiplicative ℤ)) →* Multiplicative ℤ :=
      { toFun := fun p ↦ Multiplicative.ofAdd (∑ i : Fin k, v i * (p.2 i).toAdd)
        map_one' := by simp
        map_mul' := fun p q ↦ by
          apply Multiplicative.toAdd.injective
          simp [mul_add, Finset.sum_add_distrib] }
    let evalZ (k : ℕ) (φ : (G₀ × (Fin k → Multiplicative ℤ)) →* Multiplicative ℤ) :
        Fin k → ℤ :=
      fun i ↦ (φ (1, Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)))).toAdd
    have heval_mk : ∀ (k : ℕ) (v : Fin k → ℤ), evalZ k (mkZ k v) = v := by
      intro k v
      funext i
      dsimp only [evalZ, mkZ]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.mulSingle_eq_of_ne hji]
      · intro hi; exact (hi (mem_univ i)).elim
    have hmk_eval : ∀ (k : ℕ) (φ : (G₀ × (Fin k → Multiplicative ℤ)) →* Multiplicative ℤ),
        mkZ k (evalZ k φ) = φ := by
      intro k φ
      have hG0 : ∀ g : G₀, φ (g, 1) = 1 := fun g ↦ by
        have h1 : φ.comp (MonoidHom.inl G₀ (Fin k → Multiplicative ℤ)) = 1 := htr _
        exact congrArg (fun ψ : G₀ →* Multiplicative ℤ ↦ ψ g) h1
      have hsingle : ∀ (i : Fin k) (z : ℤ),
          φ (1, Pi.mulSingle i (Multiplicative.ofAdd z)) =
            Multiplicative.ofAdd (evalZ k φ i * z) := by
        intro i z
        have hz : (1, Pi.mulSingle i (Multiplicative.ofAdd z)) =
            ((1, Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))) :
              G₀ × (Fin k → Multiplicative ℤ)) ^ z := by
          apply Prod.ext
          · simp
          · funext j
            by_cases hji : j = i
            · subst hji; simp [Pi.mulSingle_eq_same, ← ofAdd_zsmul]
            · simp [Pi.mulSingle_eq_of_ne hji]
        rw [hz, map_zpow]
        apply Multiplicative.toAdd.injective
        simp [evalZ, mul_comm]
      apply MonoidHom.ext
      rintro ⟨g, f⟩
      have hsplit : (g, f) = (g, 1) * (1, f) := by ext <;> simp
      have hf_prod : f = ∏ i : Fin k, Pi.mulSingle i (f i) := by
        funext j
        rw [Finset.prod_apply, Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.mulSingle_eq_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (mem_univ j)).elim
      have hφ_right : φ (1, f) = Multiplicative.ofAdd (∑ i : Fin k, evalZ k φ i * (f i).toAdd) := by
        let ψ : (Fin k → Multiplicative ℤ) →* Multiplicative ℤ :=
          φ.comp (MonoidHom.inr G₀ (Fin k → Multiplicative ℤ))
        have hψ : φ (1, f) = ψ f := rfl
        rw [hψ, hf_prod, map_prod]
        have hterm : ∀ i : Fin k,
            ψ (Pi.mulSingle i (f i)) = Multiplicative.ofAdd (evalZ k φ i * (f i).toAdd) := fun i ↦ by
          simpa [ψ] using hsingle i (f i).toAdd
        simp_rw [hterm]
        apply Multiplicative.toAdd.injective
        simp
      have hφ_gf : φ (g, f) = Multiplicative.ofAdd (∑ i : Fin k, evalZ k φ i * (f i).toAdd) := by
        rw [hsplit, map_mul, hG0 g, one_mul, hφ_right]
      exact hφ_gf.symm
    have hmk_add : ∀ (k : ℕ) (u v : Fin k → ℤ) (p : G₀ × (Fin k → Multiplicative ℤ)),
        mkZ k (u + v) p = mkZ k u p * mkZ k v p := by
      intro k u v p
      apply Multiplicative.toAdd.injective
      simp [mkZ, add_mul, Finset.sum_add_distrib]
    let F : (Fin m → ℤ) ≃+ (Fin n → ℤ) :=
      { toFun := fun v ↦ evalZ n ((mkZ m v).comp e.symm.toMonoidHom)
        invFun := fun w ↦ evalZ m ((mkZ n w).comp e.toMonoidHom)
        left_inv := fun v ↦ by
          dsimp only
          have h1 := hmk_eval n ((mkZ m v).comp e.symm.toMonoidHom)
          have h2 : (mkZ n (evalZ n ((mkZ m v).comp e.symm.toMonoidHom))).comp e.toMonoidHom =
              mkZ m v := by
            rw [h1]; ext p; simp
          rw [h2, heval_mk]
        right_inv := fun w ↦ by
          dsimp only
          have h1 := hmk_eval m ((mkZ n w).comp e.toMonoidHom)
          have h2 : (mkZ m (evalZ m ((mkZ n w).comp e.toMonoidHom))).comp e.symm.toMonoidHom =
              mkZ n w := by
            rw [h1]; ext p; simp
          rw [h2, heval_mk]
        map_add' := fun u v ↦ by
          funext i
          dsimp only [evalZ]
          simp [MonoidHom.comp_apply, hmk_add] }
    exact eq_of_addEquiv_fin_int F

end UPMech.Family
end
