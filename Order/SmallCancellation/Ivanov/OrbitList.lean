/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.CombMap
public import Order.SmallCancellation.Ivanov.FreeWord

/-!
# Orbit Lists, Basic Planar Maps, and Wedges

This file provides:
1. `orbitLen` and `orbitList` for permutations on finite types, together with their behavior under
   `Equiv.permCongr`, `Equiv.sumCongr`, `deletePerm`, and `* swap x y`.
2. `segmentMap` and `cycleMap`: the 1-edge tree and `L`-gon cycle planar maps.
3. `wedgeMap`: gluing two connected planar maps at boundary vertices while concatenating their
   outer face cycles.
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv

/-! ### Section 1: Orbit Lengths and Orbit Lists -/

/-- The length of the cycle of `π` containing `d`. -/
noncomputable def orbitLen {D : Type*} [Finite D] (π : Perm D) (d : D) : ℕ :=
  @Nat.find (fun k : ℕ ↦ 0 < k ∧ (π ^ k) d = d) (Classical.decPred _)
    (exists_pos_pow_eq_self π d)

lemma orbitLen_pos {D : Type*} [Finite D] (π : Perm D) (d : D) : 0 < orbitLen π d :=
  (@Nat.find_spec (fun k : ℕ ↦ 0 < k ∧ (π ^ k) d = d) (Classical.decPred _)
    (exists_pos_pow_eq_self π d)).1

lemma pow_orbitLen_eq {D : Type*} [Finite D] (π : Perm D) (d : D) :
    (π ^ orbitLen π d) d = d :=
  (@Nat.find_spec (fun k : ℕ ↦ 0 < k ∧ (π ^ k) d = d) (Classical.decPred _)
    (exists_pos_pow_eq_self π d)).2

lemma pow_lt_orbitLen_ne {D : Type*} [Finite D] (π : Perm D) (d : D) {i : ℕ}
    (h1 : 0 < i) (h2 : i < orbitLen π d) : (π ^ i) d ≠ d := fun heq ↦
  @Nat.find_min (fun k : ℕ ↦ 0 < k ∧ (π ^ k) d = d) (Classical.decPred _)
    (exists_pos_pow_eq_self π d) i h2 ⟨h1, heq⟩

lemma orbitLen_le_of_pow_eq {D : Type*} [Finite D] (π : Perm D) (d : D) {k : ℕ}
    (hk : 0 < k) (heq : (π ^ k) d = d) : orbitLen π d ≤ k :=
  @Nat.find_min' (fun k : ℕ ↦ 0 < k ∧ (π ^ k) d = d) (Classical.decPred _)
    (exists_pos_pow_eq_self π d) k ⟨hk, heq⟩

lemma pow_mul_orbitLen_eq {D : Type*} [Finite D] (π : Perm D) (d : D) (q : ℕ) :
    (π ^ (orbitLen π d * q)) d = d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, Perm.mul_apply, pow_orbitLen_eq, ih]

lemma pow_mod_orbitLen {D : Type*} [Finite D] (π : Perm D) (d : D) (m : ℕ) :
    (π ^ (m % orbitLen π d)) d = (π ^ m) d := by
  have hsplit := Nat.div_add_mod m (orbitLen π d)
  calc (π ^ (m % orbitLen π d)) d
      = (π ^ (m % orbitLen π d)) ((π ^ (orbitLen π d * (m / orbitLen π d))) d) := by
          rw [pow_mul_orbitLen_eq]
    _ = (π ^ (m % orbitLen π d + orbitLen π d * (m / orbitLen π d))) d := by
          rw [pow_add, Perm.mul_apply]
    _ = (π ^ m) d := by rw [add_comm, hsplit]

lemma pow_inj_lt_orbitLen {D : Type*} [Finite D] (π : Perm D) (d : D) {i j : ℕ}
    (hi : i < orbitLen π d) (hj : j < orbitLen π d)
    (heq : (π ^ i) d = (π ^ j) d) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  by_contra hne
  have hsub : (π ^ (j - i)) d = d := by
    apply (π ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
    exact heq.symm
  exact pow_lt_orbitLen_ne π d (by omega) (by omega) hsub

lemma orbitLen_eq_of_sameCycle {D : Type*} [Finite D] (π : Perm D) {d₁ d₂ : D}
    (h : π.SameCycle d₁ d₂) : orbitLen π d₁ = orbitLen π d₂ := by
  suffices ∀ a b : D, π.SameCycle a b → orbitLen π b ≤ orbitLen π a from
    le_antisymm (this d₂ d₁ h.symm) (this d₁ d₂ h)
  intro a b hab
  obtain ⟨m, rfl⟩ := hab.exists_nat_pow_eq
  apply orbitLen_le_of_pow_eq _ _ (orbitLen_pos π a)
  rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, pow_orbitLen_eq]

lemma orbitLen_apply {D : Type*} [Finite D] (π : Perm D) (d : D) :
    orbitLen π (π d) = orbitLen π d :=
  (orbitLen_eq_of_sameCycle π (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).symm

lemma orbitLen_eq_one_iff {D : Type*} [Finite D] (π : Perm D) (d : D) :
    orbitLen π d = 1 ↔ π d = d := by
  constructor
  · intro h
    have h1 := pow_orbitLen_eq π d
    rw [h, pow_one] at h1
    exact h1
  · intro h
    have hle : orbitLen π d ≤ 1 := orbitLen_le_of_pow_eq π d Nat.one_pos (by simpa using h)
    have hpos := orbitLen_pos π d
    omega

lemma orbitLen_congr {D₁ D₂ : Type*} [Finite D₁] [Finite D₂] (e : D₁ ≃ D₂)
    (π : Perm D₁) (d : D₁) : orbitLen (e.permCongr π) (e d) = orbitLen π d := by
  have hpow : ∀ k : ℕ, ((e.permCongr π) ^ k) (e d) = e ((π ^ k) d) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Equiv.permCongr_apply, e.symm_apply_apply,
        pow_succ', Perm.mul_apply]
  apply le_antisymm
  · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos π d) (by rw [hpow, pow_orbitLen_eq])
  · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _)
      (e.injective (by rw [← hpow, pow_orbitLen_eq]))

/-- The cyclic list `[d, π d, ..., π^(L-1) d]` enumerating the orbit of `d` under `π`. -/
noncomputable def orbitList {D : Type*} [Finite D] (π : Perm D) (d : D) : List D :=
  (List.range (orbitLen π d)).map (fun i ↦ (π ^ i) d)

lemma orbitList_length {D : Type*} [Finite D] (π : Perm D) (d : D) :
    (orbitList π d).length = orbitLen π d := by
  simp [orbitList]

lemma orbitList_ne_nil {D : Type*} [Finite D] (π : Perm D) (d : D) :
    orbitList π d ≠ [] := by
  rw [← List.length_pos_iff, orbitList_length]
  exact orbitLen_pos π d

lemma orbitList_getElem {D : Type*} [Finite D] (π : Perm D) (d : D) (i : ℕ)
    (hi : i < (orbitList π d).length) :
    (orbitList π d)[i] = (π ^ i) d := by
  simp [orbitList]

lemma orbitList_nodup {D : Type*} [Finite D] (π : Perm D) (d : D) :
    (orbitList π d).Nodup := by
  unfold orbitList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact pow_inj_lt_orbitLen π d hi hj heq

lemma mem_orbitList_iff_sameCycle {D : Type*} [Finite D] (π : Perm D) (d x : D) :
    x ∈ orbitList π d ↔ π.SameCycle d x := by
  unfold orbitList
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨(i : ℤ), by rw [zpow_natCast]⟩
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    refine ⟨m % orbitLen π d, List.mem_range.mpr (Nat.mod_lt m (orbitLen_pos π d)),
      pow_mod_orbitLen π d m⟩

lemma orbitLen_eq_card_filter {D : Type*} [Fintype D] [DecidableEq D]
    (π : Perm D) (d : D) :
    orbitLen π d = (Finset.univ.filter fun x ↦ π.SameCycle d x).card := by
  classical
  have h1 : (orbitList π d).toFinset = Finset.univ.filter fun x ↦ π.SameCycle d x := by
    ext x
    simp [mem_orbitList_iff_sameCycle]
  rw [← h1, List.toFinset_card_of_nodup (orbitList_nodup π d), orbitList_length]

lemma sum_orbitLen_eq_card {D : Type*} [Fintype D] (π : Perm D)
    [Fintype (Quotient (Perm.SameCycle.setoid π))] :
    ∑ q : Quotient (Perm.SameCycle.setoid π), orbitLen π q.out = Fintype.card D := by
  classical
  let proj : D → Quotient (Perm.SameCycle.setoid π) := Quotient.mk _
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (t := (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid π))))
    (f := proj) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [orbitLen_eq_card_filter]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
  constructor
  · intro h
    have : Quotient.mk (Perm.SameCycle.setoid π) x = Quotient.mk _ q.out :=
      Quotient.sound h.symm
    rw [this, Quotient.out_eq]
  · intro h
    have : Quotient.mk (Perm.SameCycle.setoid π) q.out = Quotient.mk _ x := by
      rw [Quotient.out_eq, h]
    exact Quotient.exact this

lemma orbitList_pow_eq_rotateList {D : Type*} [Finite D] (π : Perm D) (d : D) (k : ℕ) :
    orbitList π ((π ^ k) d) = rotateList (orbitList π d) k := by
  have hlen : orbitLen π ((π ^ k) d) = orbitLen π d :=
    orbitLen_eq_of_sameCycle π (Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩)
  apply List.ext_getElem
  · rw [orbitList_length, rotateList_length, orbitList_length, hlen]
  · intro i h1 h2
    rw [orbitList_getElem, rotateList_getElem, orbitList_getElem, orbitList_length,
      ← Perm.mul_apply, ← pow_add, add_comm, ← pow_mod_orbitLen]

lemma orbitList_apply_eq_rotateList {D : Type*} [Finite D] (π : Perm D) (d : D) :
    orbitList π (π d) = rotateList (orbitList π d) 1 := by
  simpa using orbitList_pow_eq_rotateList π d 1

lemma orbitList_congr {D₁ D₂ : Type*} [Finite D₁] [Finite D₂] (e : D₁ ≃ D₂)
    (π : Perm D₁) (d : D₁) :
    orbitList (e.permCongr π) (e d) = (orbitList π d).map e := by
  have hpow : ∀ k : ℕ, ((e.permCongr π) ^ k) (e d) = e ((π ^ k) d) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Equiv.permCongr_apply, e.symm_apply_apply,
        pow_succ', Perm.mul_apply]
  apply List.ext_getElem
  · rw [orbitList_length, List.length_map, orbitList_length, orbitLen_congr]
  · intro i h1 h2
    rw [orbitList_getElem, List.getElem_map, orbitList_getElem, hpow]

/-! ### `Equiv.sumCongr` Orbit Helpers -/

lemma sumCongr_zpow {D₁ D₂ : Type*} (π₁ : Perm D₁) (π₂ : Perm D₂) (m : ℤ) :
    (Equiv.sumCongr π₁ π₂) ^ m = Equiv.sumCongr (π₁ ^ m) (π₂ ^ m) := by
  induction m using Int.induction_on with
  | zero => ext x; cases x <;> rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, zpow_add, zpow_one, zpow_add, zpow_one]
    ext x; cases x <;> rfl
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, zpow_add, zpow_neg_one, zpow_add,
      zpow_neg_one]
    ext x; cases x <;> rfl

lemma sumCongr_pow {D₁ D₂ : Type*} (π₁ : Perm D₁) (π₂ : Perm D₂) (k : ℕ) :
    (Equiv.sumCongr π₁ π₂) ^ k = Equiv.sumCongr (π₁ ^ k) (π₂ ^ k) := by
  simpa using sumCongr_zpow π₁ π₂ (k : ℤ)

lemma not_sameCycle_sumCongr_inl_inr {D₁ D₂ : Type*} (π₁ : Perm D₁) (π₂ : Perm D₂)
    (a : D₁) (b : D₂) :
    ¬ Perm.SameCycle (Equiv.sumCongr π₁ π₂) (Sum.inl a) (Sum.inr b) := by
  rintro ⟨m, hm⟩
  rw [sumCongr_zpow] at hm
  simp at hm

lemma sameCycle_sumCongr_inl {D₁ D₂ : Type*} (π₁ : Perm D₁) (π₂ : Perm D₂)
    (a₁ a₂ : D₁) :
    Perm.SameCycle (Equiv.sumCongr π₁ π₂) (Sum.inl a₁) (Sum.inl a₂) ↔
      π₁.SameCycle a₁ a₂ := by
  constructor
  · rintro ⟨m, hm⟩
    rw [sumCongr_zpow] at hm; simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [sumCongr_zpow]; simp [hm]⟩

lemma sameCycle_sumCongr_inr {D₁ D₂ : Type*} (π₁ : Perm D₁) (π₂ : Perm D₂)
    (b₁ b₂ : D₂) :
    Perm.SameCycle (Equiv.sumCongr π₁ π₂) (Sum.inr b₁) (Sum.inr b₂) ↔
      π₂.SameCycle b₁ b₂ := by
  constructor
  · rintro ⟨m, hm⟩
    rw [sumCongr_zpow] at hm; simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [sumCongr_zpow]; simp [hm]⟩

lemma orbitList_sumCongr_inl {D₁ D₂ : Type*} [Finite D₁] [Finite D₂]
    (π₁ : Perm D₁) (π₂ : Perm D₂) (a : D₁) :
    orbitList (Equiv.sumCongr π₁ π₂) (Sum.inl a) = (orbitList π₁ a).map Sum.inl := by
  have hlen : orbitLen (Equiv.sumCongr π₁ π₂) (Sum.inl a) = orbitLen π₁ a := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos π₁ a)
        (by rw [sumCongr_pow]; simp [pow_orbitLen_eq])
    · apply orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _)
      have h := pow_orbitLen_eq (Equiv.sumCongr π₁ π₂) (Sum.inl a)
      rw [sumCongr_pow] at h
      simpa using h
  apply List.ext_getElem
  · rw [orbitList_length, List.length_map, orbitList_length, hlen]
  · intro i _ _
    rw [orbitList_getElem, List.getElem_map, orbitList_getElem, sumCongr_pow]; rfl

lemma orbitList_sumCongr_inr {D₁ D₂ : Type*} [Finite D₁] [Finite D₂]
    (π₁ : Perm D₁) (π₂ : Perm D₂) (b : D₂) :
    orbitList (Equiv.sumCongr π₁ π₂) (Sum.inr b) = (orbitList π₂ b).map Sum.inr := by
  have hlen : orbitLen (Equiv.sumCongr π₁ π₂) (Sum.inr b) = orbitLen π₂ b := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos π₂ b)
        (by rw [sumCongr_pow]; simp [pow_orbitLen_eq])
    · apply orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _)
      have h := pow_orbitLen_eq (Equiv.sumCongr π₁ π₂) (Sum.inr b)
      rw [sumCongr_pow] at h
      simpa using h
  apply List.ext_getElem
  · rw [orbitList_length, List.length_map, orbitList_length, hlen]
  · intro i _ _
    rw [orbitList_getElem, List.getElem_map, orbitList_getElem, sumCongr_pow]; rfl

/-! ### Orbit Lists under `deletePerm` and `* swap` -/

/-- Deleting an element `a` from `π` simply filters `a` out of every other element's orbit list. -/
lemma orbitList_deletePerm_map_val {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) (a : D) (d : { x : D // x ≠ a }) :
    (orbitList (deletePerm π a) d).map Subtype.val = (orbitList π d.1).filter (· ≠ a) := by
  set L := orbitLen π d.1
  by_cases ha : π.SameCycle d.1 a
  · have hmem : a ∈ orbitList π d.1 := (mem_orbitList_iff_sameCycle π d.1 a).mpr ha
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    rw [orbitList_length] at hk_lt
    rw [orbitList_getElem] at hk_eq
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, Perm.coe_one, id_eq] at hk_eq
      exact d.2 hk_eq
    have hstep_lt : ∀ i, i < k → (((deletePerm π a) ^ i) d).1 = (π ^ i) d.1 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, deletePerm_val, ih (by omega)]
        have hne : π ((π ^ i) d.1) ≠ a := by
          intro h
          have heq : (π ^ (i + 1)) d.1 = (π ^ k) d.1 := by
            rw [pow_succ', Perm.mul_apply]; exact h.trans hk_eq.symm
          exact (by omega : i + 1 ≠ k) (pow_inj_lt_orbitLen π d.1 (by omega) hk_lt heq)
        simp only [hne, ↓reduceIte, pow_succ', Perm.mul_apply]
    have hstep_ge : ∀ i, k ≤ i → i ≤ L - 1 →
        (((deletePerm π a) ^ i) d).1 = (π ^ (i + 1)) d.1 := by
      intro i hki hiL
      induction i with
      | zero => omega
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, deletePerm_val]
        by_cases hik : i + 1 = k
        · rw [hstep_lt i (by omega)]
          have heq : π ((π ^ i) d.1) = a := by
            rw [← Perm.mul_apply, ← pow_succ', hik]; exact hk_eq
          simp only [heq, ↓reduceIte]
          calc π a = π ((π ^ k) d.1) := congrArg π hk_eq.symm
            _ = (π ^ (k + 1)) d.1 := by rw [pow_succ', Perm.mul_apply]
            _ = (π ^ (i + 1 + 1)) d.1 := by rw [hik]
        · rw [ih (by omega) (by omega)]
          have hne : π ((π ^ (i + 1)) d.1) ≠ a := by
            intro h
            have heq : (π ^ (i + 2)) d.1 = a := by
              rw [pow_succ', Perm.mul_apply]; exact h
            by_cases htop : i + 2 = L
            · rw [htop, pow_orbitLen_eq] at heq; exact d.2 heq
            · exact (by omega : i + 2 ≠ k)
                (pow_inj_lt_orbitLen π d.1 (by omega) hk_lt (heq.trans hk_eq.symm))
          simp only [hne, ↓reduceIte]
          rw [pow_succ' π (i + 1), Perm.mul_apply]
    have hL_ge2 : 2 ≤ L := by omega
    have hlen_del : orbitLen (deletePerm π a) d = L - 1 := by
      apply le_antisymm
      · apply orbitLen_le_of_pow_eq _ _ (by omega)
        apply Subtype.ext
        rw [hstep_ge (L - 1) (by omega) (le_refl _), Nat.sub_add_cancel (by omega),
          pow_orbitLen_eq]
      · by_contra hlt
        push Not at hlt
        set L' := orbitLen (deletePerm π a) d
        have hL'_pos : 0 < L' := orbitLen_pos _ _
        have hL'_eq : (((deletePerm π a) ^ L') d).1 = d.1 :=
          congrArg Subtype.val (pow_orbitLen_eq (deletePerm π a) d)
        by_cases h1 : L' < k
        · rw [hstep_lt L' h1] at hL'_eq
          exact pow_lt_orbitLen_ne π d.1 hL'_pos (by omega) hL'_eq
        · rw [hstep_ge L' (by omega) (by omega)] at hL'_eq
          exact pow_lt_orbitLen_ne π d.1 (by omega) (by omega) hL'_eq
    have hfilt : (orbitList π d.1).filter (· ≠ a) =
        ((List.range k).map fun i ↦ (π ^ i) d.1) ++
          ((List.range (L - 1 - k)).map fun j ↦ (π ^ (k + 1 + j)) d.1) := by
      have hsplit : orbitList π d.1 =
          ((List.range k).map fun i ↦ (π ^ i) d.1) ++
            (a :: ((List.range (L - 1 - k)).map fun j ↦ (π ^ (k + 1 + j)) d.1)) := by
        apply List.ext_getElem
        · simp [orbitList_length]; omega
        · intro i h1 h2
          rw [orbitList_getElem]
          by_cases hi1 : i < k
          · rw [List.getElem_append_left (by simp [hi1])]
            simp only [List.getElem_map, List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range]
            by_cases hi2 : i = k
            · subst hi2; simp [hk_eq]
            · have hpos : ∃ r, i - k = r + 1 := ⟨i - k - 1, by omega⟩
              rcases hpos with ⟨r, hr⟩
              simp only [hr, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
              rw [show k + 1 + r = i by omega]
      rw [hsplit, List.filter_append, List.filter_cons]
      have hf1 : (((List.range k).map fun i ↦ (π ^ i) d.1).filter (· ≠ a)) =
          ((List.range k).map fun i ↦ (π ^ i) d.1) := by
        rw [List.filter_eq_self]
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [List.mem_range] at hi
        rw [decide_eq_true_iff]
        intro h
        exact (by omega : i ≠ k) (pow_inj_lt_orbitLen π d.1 (by omega) hk_lt (h.trans hk_eq.symm))
      have hf3 : (((List.range (L - 1 - k)).map fun j ↦ (π ^ (k + 1 + j)) d.1).filter (· ≠ a)) =
          ((List.range (L - 1 - k)).map fun j ↦ (π ^ (k + 1 + j)) d.1) := by
        rw [List.filter_eq_self]
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.mem_range] at hj
        rw [decide_eq_true_iff]
        intro h
        exact (by omega : k + 1 + j ≠ k)
          (pow_inj_lt_orbitLen π d.1 (by omega) hk_lt (h.trans hk_eq.symm))
      rw [hf1, hf3]
      simp
    rw [hfilt]
    apply List.ext_getElem
    · simp [orbitList_length, hlen_del]; omega
    · intro i h1 h2
      rw [List.getElem_map, orbitList_getElem]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; omega), hstep_lt i hik]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        rw [List.length_map, orbitList_length, hlen_del] at h1
        rw [hstep_ge i (by omega) (by omega)]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        rw [show k + 1 + (i - k) = i + 1 by omega]
  · have hstep : ∀ i, (((deletePerm π a) ^ i) d).1 = (π ^ i) d.1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, deletePerm_val, ih]
        have hne : π ((π ^ i) d.1) ≠ a := fun h ↦
          ha ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact h⟩
        simp only [hne, ↓reduceIte, pow_succ', Perm.mul_apply]
    have hlen : orbitLen (deletePerm π a) d = L := by
      apply le_antisymm
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos π d.1)
          (Subtype.ext (by rw [hstep, pow_orbitLen_eq]))
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _)
          (by rw [← hstep, pow_orbitLen_eq])
    have hf : (orbitList π d.1).filter (· ≠ a) = orbitList π d.1 := by
      rw [List.filter_eq_self]
      intro x hx
      rw [decide_eq_true_iff]
      intro hxa
      rw [hxa] at hx
      exact ha ((mem_orbitList_iff_sameCycle π d.1 a).mp hx)
    rw [hf]
    apply List.ext_getElem
    · rw [List.length_map, orbitList_length, orbitList_length, hlen]
    · intro i _ _
      rw [List.getElem_map, orbitList_getElem, orbitList_getElem, hstep]

lemma orbitList_mul_swap_other {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) {x y d : D} (hx : ¬ π.SameCycle x d) (hy : ¬ π.SameCycle y d) :
    orbitList (π * swap x y) d = orbitList π d := by
  have hstep : ∀ i, ((π * swap x y) ^ i) d = (π ^ i) d := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, ih, Perm.mul_apply]
      have hnx : (π ^ i) d ≠ x := fun h ↦
        hx (Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]; exact h⟩)
      have hny : (π ^ i) d ≠ y := fun h ↦
        hy (Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]; exact h⟩)
      rw [swap_apply_of_ne_of_ne hnx hny, pow_succ', Perm.mul_apply]
  have hlen : orbitLen (π * swap x y) d = orbitLen π d := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos π d) (by rw [hstep, pow_orbitLen_eq])
    · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _) (by rw [← hstep, pow_orbitLen_eq])
  apply List.ext_getElem
  · rw [orbitList_length, orbitList_length, hlen]
  · intro i _ _
    rw [orbitList_getElem, orbitList_getElem, hstep]

/-- Multiplying `π` by `swap x y` when `x` and `y` lie in different cycles concatenates their
orbit lists starting at `π x` and `π y`. -/
lemma orbitList_mul_swap_merge {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) {x y : D} (hnot : ¬ π.SameCycle x y) :
    orbitList (π * swap x y) (π x) = orbitList π (π x) ++ orbitList π (π y) := by
  set τ := π * swap x y
  set Lx := orbitLen π x
  set Ly := orbitLen π y
  have hLx_pos : 0 < Lx := orbitLen_pos π x
  have hLy_pos : 0 < Ly := orbitLen_pos π y
  have hLx_eq : orbitLen π (π x) = Lx := orbitLen_apply π x
  have hLy_eq : orbitLen π (π y) = Ly := orbitLen_apply π y
  have hτ_part1 : ∀ i, i < Lx → (τ ^ i) (π x) = (π ^ i) (π x) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hnx : (π ^ i) (π x) ≠ x := by
        rw [← Perm.mul_apply, ← pow_succ]
        exact pow_lt_orbitLen_ne π x (by omega) hi
      have hny : (π ^ i) (π x) ≠ y := fun h ↦
        hnot ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ, Perm.mul_apply]; exact h⟩
      change π (swap x y ((π ^ i) (π x))) = (π ^ (i + 1)) (π x)
      rw [swap_apply_of_ne_of_ne hnx hny, pow_succ', Perm.mul_apply]
  have hτ_at_Lx : (τ ^ Lx) (π x) = π y := by
    have hprev := hτ_part1 (Lx - 1) (by omega)
    have hlast : (π ^ (Lx - 1)) (π x) = x := by
      rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hLx_pos, pow_orbitLen_eq]
    rw [← Nat.sub_add_cancel hLx_pos, pow_succ', Perm.mul_apply, hprev, hlast]
    change π (swap x y x) = π y
    rw [swap_apply_left]
  have hτ_part2 : ∀ j, j < Ly → (τ ^ (Lx + j)) (π x) = (π ^ j) (π y) := by
    intro j hj
    induction j with
    | zero => simpa using hτ_at_Lx
    | succ j ih =>
      rw [← add_assoc, pow_succ', Perm.mul_apply, ih (by omega)]
      have hny : (π ^ j) (π y) ≠ y := by
        rw [← Perm.mul_apply, ← pow_succ]
        exact pow_lt_orbitLen_ne π y (by omega) hj
      have hnx : (π ^ j) (π y) ≠ x := fun h ↦
        hnot (Perm.SameCycle.symm
          ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ, Perm.mul_apply]; exact h⟩)
      change π (swap x y ((π ^ j) (π y))) = (π ^ (j + 1)) (π y)
      rw [swap_apply_of_ne_of_ne hnx hny, pow_succ', Perm.mul_apply]
  have hτ_end : (τ ^ (Lx + Ly)) (π x) = π x := by
    have hprev := hτ_part2 (Ly - 1) (by omega)
    have hlast : (π ^ (Ly - 1)) (π y) = y := by
      rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hLy_pos, pow_orbitLen_eq]
    rw [show Lx + Ly = (Lx + (Ly - 1)) + 1 by omega, pow_succ', Perm.mul_apply, hprev, hlast]
    change π (swap x y y) = π x
    rw [swap_apply_right]
  have hlen : orbitLen τ (π x) = Lx + Ly := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq τ (π x) (by omega) hτ_end
    · by_contra hlt
      push Not at hlt
      set L := orbitLen τ (π x)
      have hL_pos : 0 < L := orbitLen_pos τ (π x)
      have hL_eq : (τ ^ L) (π x) = π x := pow_orbitLen_eq τ (π x)
      by_cases h1 : L < Lx
      · rw [hτ_part1 L h1] at hL_eq
        exact pow_lt_orbitLen_ne π (π x) hL_pos (by omega) hL_eq
      · rw [show L = Lx + (L - Lx) by omega, hτ_part2 (L - Lx) (by omega)] at hL_eq
        have hsc : π.SameCycle y x := by
          have hsc1 : π.SameCycle y ((π ^ (L - Lx)) (π y)) :=
            ⟨((L - Lx + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ, Perm.mul_apply]⟩
          rw [hL_eq] at hsc1
          exact hsc1.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).symm
        exact hnot hsc.symm
  apply List.ext_getElem
  · rw [orbitList_length, List.length_append, orbitList_length, orbitList_length,
      hlen, hLx_eq, hLy_eq]
  · intro i h1 h2
    rw [orbitList_getElem]
    by_cases hi : i < Lx
    · rw [List.getElem_append_left (by rw [orbitList_length, hLx_eq]; exact hi),
        orbitList_getElem, hτ_part1 i hi]
    · rw [List.getElem_append_right (by rw [orbitList_length, hLx_eq]; omega),
        orbitList_getElem, orbitList_length, hLx_eq]
      rw [orbitList_length, hlen] at h1
      have h2' := hτ_part2 (i - Lx) (by omega)
      rw [show Lx + (i - Lx) = i by omega] at h2'
      exact h2'

/-- Splitting a single cycle by `swap x y` splits its orbit list into two pieces. -/
lemma orbitList_mul_swap_split {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) {x y : D} (hxy : x ≠ y) (hsc : π.SameCycle x y) :
    orbitList π (π y) = orbitList (π * swap x y) (π y) ++ orbitList (π * swap x y) (π x) := by
  set τ := π * swap x y
  have hnot : ¬ τ.SameCycle x y := (mul_swap_split_orbits π hxy hsc).1
  have hmerge := orbitList_mul_swap_merge τ hnot
  have hτ_mul : τ * swap x y = π := by simp [τ]
  have hτx : τ x = π y := by simp [τ, Perm.mul_apply]
  have hτy : τ y = π x := by simp [τ, Perm.mul_apply]
  rw [hτ_mul, hτx, hτy] at hmerge
  exact hmerge

/-- Swapping `α a` and `α b` in `σ` is equivalent to swapping `a` and `b` in `φ = σ * α`. -/
lemma perm_mul_swap_mul_invol {D : Type*} [DecidableEq D] (σ α : Perm D)
    (_hα : ∀ x, α (α x) = x) (a b : D) :
    (σ * swap (α a) (α b)) * α = (σ * α) * swap a b := by
  ext z
  simp only [Perm.mul_apply]
  congr 1
  by_cases hza : z = a
  · subst hza; simp
  · by_cases hzb : z = b
    · subst hzb; simp
    · have h1 : α z ≠ α a := fun h ↦ hza (α.injective h)
      have h2 : α z ≠ α b := fun h ↦ hzb (α.injective h)
      rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne hza hzb]

/-! ### Section 2: Basic Planar Maps (`segmentMap` and `cycleMap`) -/

/-- A single edge with 2 darts (`false`, `true`), 2 degree-1 vertices, and 1 face. -/
def segmentMap : CombMap where
  D := Bool
  α := swap false true
  σ := 1
  α_invol := fun b ↦ by cases b <;> rfl
  α_ne := fun b ↦ by cases b <;> decide

/-- Typed constructor for darts of `segmentMap`. -/
def segDart (b : Bool) : segmentMap.D := b

lemma segmentMap_φ_true : segmentMap.φ (segDart true) = segDart false := by
  change (1 * swap false true) true = false; rw [one_mul, swap_apply_right]

lemma segmentMap_φ_false : segmentMap.φ (segDart false) = segDart true := by
  change (1 * swap false true) false = true; rw [one_mul, swap_apply_left]

lemma segmentMap_planar_connected :
    segmentMap.IsPlanar ∧ segmentMap.numComps = 1 := by
  classical
  have hC : segmentMap.numComps = 1 := by
    unfold CombMap.numComps
    refine Fintype.card_eq_one_iff.mpr
      ⟨Quotient.mk _ (segDart false), fun q ↦ Quotient.inductionOn q fun b ↦ ?_⟩
    cases b
    · rfl
    · exact Quotient.sound (Relation.EqvGen.symm _ _ (segmentMap.sameComp_α (segDart false)))
  have hV : segmentMap.numVerts = 2 := by
    unfold CombMap.numVerts numOrbits
    have hbij : Function.Bijective (fun b : Bool ↦
        Quotient.mk (Perm.SameCycle.setoid segmentMap.σ) (segDart b)) := by
      constructor
      · intro a b h
        obtain ⟨k, hk⟩ := Quotient.exact h
        change (((1 : Perm Bool) ^ k) a = b) at hk
        simp only [one_zpow, Perm.coe_one, id_eq] at hk
        exact hk
      · intro q; exact Quotient.inductionOn q fun b ↦ ⟨b, rfl⟩
    rw [← Fintype.card_of_bijective hbij]; decide
  have hF : segmentMap.numFaces = 1 := by
    unfold CombMap.numFaces numOrbits
    refine Fintype.card_eq_one_iff.mpr
      ⟨Quotient.mk _ (segDart false), fun q ↦ Quotient.inductionOn q fun b ↦ ?_⟩
    cases b
    · rfl
    · exact Quotient.sound ⟨(1 : ℤ), by rw [zpow_one]; exact segmentMap_φ_true⟩
  have hD : Fintype.card segmentMap.D = 2 := Fintype.card_bool
  refine ⟨?_, hC⟩
  unfold CombMap.IsPlanar CombMap.eulerChar
  omega

lemma segmentMap_orbitList :
    orbitList segmentMap.φ (segDart true) = [segDart true, segDart false] := by
  have hlen : orbitLen segmentMap.φ (segDart true) = 2 := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq _ _ (by decide)
        (by rw [pow_two, Perm.mul_apply, segmentMap_φ_true, segmentMap_φ_false])
    · by_contra hlt
      have h1' : orbitLen segmentMap.φ (segDart true) = 1 := by
        have := orbitLen_pos segmentMap.φ (segDart true); omega
      rw [orbitLen_eq_one_iff, segmentMap_φ_true] at h1'
      exact Bool.false_ne_true h1'
  simp only [orbitList, hlen, List.range_succ, List.range_zero, List.map_append, List.map_cons,
    List.map_nil, List.nil_append, pow_zero, Perm.coe_one, id_eq, pow_one, segmentMap_φ_true]
  rfl

/-- Cyclic successor on `Fin L` (`i ↦ (i + 1) mod L`). -/
def finSucc {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

/-- Cyclic predecessor on `Fin L` (`i ↦ (i + L - 1) mod L`). -/
def finPred {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩

lemma finSucc_finPred {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finSucc hL (finPred hL i) = i := by
  ext
  simp only [finSucc, finPred]
  by_cases hi : i.1 = 0
  · have h0 : i.1 + L - 1 = L - 1 := by omega
    have hlt : L - 1 < L := by omega
    rw [h0, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hL, Nat.mod_self, hi]
  · have h1 : i.1 + L - 1 = (i.1 - 1) + L := by omega
    have hlt : i.1 - 1 < L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt i.2]

lemma finPred_finSucc {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finPred hL (finSucc hL i) = i := by
  ext
  simp only [finSucc, finPred]
  by_cases hi : i.1 + 1 = L
  · have hlt : L - 1 < L := by omega
    have h0 : 0 + L - 1 = L - 1 := by omega
    rw [hi, Nat.mod_self, h0, Nat.mod_eq_of_lt hlt]; omega
  · have hlt : i.1 + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.1 + 1 + L - 1 = i.1 + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- An `L`-gon cycle map (`L > 0`) with `2L` darts `Fin L × Bool`:
- `(i, false)` runs `0 → 1 → ⋯ → L-1 → 0` (outer face),
- `(i, true)` runs `L-1 → L-2 → ⋯ → 0 → L-1` (inner face). -/
def cycleMap (L : ℕ) (hL : 0 < L) : CombMap :=
  let α : Perm (Fin L × Bool) :=
    { toFun := fun p ↦ (p.1, !p.2)
      invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  let σ : Perm (Fin L × Bool) :=
    { toFun := fun p ↦ if p.2 then (finSucc hL p.1, false) else (finPred hL p.1, true)
      invFun := fun p ↦ if p.2 then (finSucc hL p.1, false) else (finPred hL p.1, true)
      left_inv := fun ⟨i, b⟩ ↦ by cases b <;> simp [finSucc_finPred, finPred_finSucc]
      right_inv := fun ⟨i, b⟩ ↦ by cases b <;> simp [finSucc_finPred, finPred_finSucc] }
  { D := Fin L × Bool
    α := α
    σ := σ
    α_invol := fun ⟨_, b⟩ ↦ by cases b <;> rfl
    α_ne := fun ⟨_, b⟩ h ↦ by cases b <;> simp [α] at h }

/-- Typed constructor for darts of `cycleMap L hL`. -/
def cycleDart {L : ℕ} (hL : 0 < L) (i : Fin L) (b : Bool) : (cycleMap L hL).D := (i, b)

lemma cycleDart_eq_iff {L : ℕ} (hL : 0 < L) {i j : Fin L} {a b : Bool} :
    cycleDart hL i a = cycleDart hL j b ↔ i = j ∧ a = b :=
  Iff.of_eq (Prod.mk.injEq i a j b)

lemma cycleMap_φ_false (L : ℕ) (hL : 0 < L) (i : Fin L) :
    (cycleMap L hL).φ (cycleDart hL i false) = cycleDart hL (finSucc hL i) false := rfl

lemma cycleMap_φ_true (L : ℕ) (hL : 0 < L) (i : Fin L) :
    (cycleMap L hL).φ (cycleDart hL i true) = cycleDart hL (finPred hL i) true := rfl

lemma cycleMap_pow_false (L : ℕ) (hL : 0 < L) (k : ℕ) :
    ((cycleMap L hL).φ ^ k) (cycleDart hL ⟨0, hL⟩ false) =
      cycleDart hL ⟨k % L, Nat.mod_lt _ hL⟩ false := by
  induction k with
  | zero => exact congrArg (fun i ↦ cycleDart hL i false) (Fin.ext (by simp))
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, cycleMap_φ_false]
    exact congrArg (fun i ↦ cycleDart hL i false) (Fin.ext (by simp [finSucc, Nat.add_mod]))

lemma cycleMap_pow_true (L : ℕ) (hL : 0 < L) (k : ℕ) (hk : k < L) :
    ((cycleMap L hL).φ ^ k) (cycleDart hL ⟨L - 1, by omega⟩ true) =
      cycleDart hL ⟨L - 1 - k, by omega⟩ true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), cycleMap_φ_true]
    apply congrArg (fun i ↦ cycleDart hL i true)
    apply Fin.ext
    simp only [finPred]
    have h1 : L - 1 - k + L - 1 = (L - 1 - (k + 1)) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma cycleMap_planar_connected (L : ℕ) (hL : 0 < L) :
    (cycleMap L hL).IsPlanar ∧ (cycleMap L hL).numComps = 1 ∧
      (cycleMap L hL).numFaces = 2 := by
  classical
  set M := cycleMap L hL
  have hpow_true_snd : ∀ (k : ℕ) (i : Fin L),
      ∃ j : Fin L, ((cycleMap L hL).φ ^ k) (cycleDart hL i true) = cycleDart hL j true := by
    intro k i; induction k with
    | zero => exact ⟨i, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨finPred hL j, by rw [pow_succ', Perm.mul_apply, hj, cycleMap_φ_true]⟩
  have hC : M.numComps = 1 := by
    unfold CombMap.numComps
    refine Fintype.card_eq_one_iff.mpr
      ⟨Quotient.mk _ (cycleDart hL ⟨0, hL⟩ false), fun q ↦ Quotient.inductionOn q fun ⟨i, b⟩ ↦ ?_⟩
    apply Quotient.sound
    have h0i : M.SameComp (cycleDart hL ⟨0, hL⟩ false) (cycleDart hL i false) := by
      have hm : (M.φ ^ i.1) (cycleDart hL ⟨0, hL⟩ false) = cycleDart hL i false := by
        rw [cycleMap_pow_false]
        exact congrArg (fun j ↦ cycleDart hL j false) (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
      rw [← hm]
      clear hm
      induction i.1 with
      | zero => exact Relation.EqvGen.refl _
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        exact Relation.EqvGen.trans _ _ _ ih (M.sameComp_φ _)
    cases b
    · exact Relation.EqvGen.symm _ _ h0i
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.trans _ _ _ h0i (M.sameComp_α (cycleDart hL i false)))
  have hV : M.numVerts = L := by
    unfold CombMap.numVerts numOrbits
    have hσ_true : ∀ i : Fin L, M.σ (cycleDart hL i true) = cycleDart hL (finSucc hL i) false :=
      fun _ ↦ rfl
    have hσ_false : ∀ i : Fin L, M.σ (cycleDart hL i false) = cycleDart hL (finPred hL i) true :=
      fun _ ↦ rfl
    let f : Fin L → Quotient (Perm.SameCycle.setoid M.σ) :=
      fun i ↦ Quotient.mk _ (cycleDart hL i true)
    have hbij : Function.Bijective f := by
      constructor
      · intro i j h
        obtain ⟨k, hk⟩ := (Quotient.exact h).exists_nat_pow_eq
        have hpow_even : ∀ n : ℕ, (M.σ ^ n) (cycleDart hL i true) =
            if n % 2 = 0 then cycleDart hL i true else cycleDart hL (finSucc hL i) false := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, ih]
            by_cases h2 : n % 2 = 0
            · have h2' : (n + 1) % 2 ≠ 0 := by omega
              simp only [h2, ↓reduceIte, h2']; exact hσ_true i
            · have h2' : (n + 1) % 2 = 0 := by omega
              simp only [h2, ↓reduceIte, h2', hσ_false, finPred_finSucc]
        rw [hpow_even] at hk
        split_ifs at hk
        · exact ((cycleDart_eq_iff hL).mp hk).1
        · exact absurd ((cycleDart_eq_iff hL).mp hk).2 Bool.false_ne_true
      · intro q
        refine Quotient.inductionOn q fun ⟨i, b⟩ ↦ ?_
        cases b
        · refine ⟨finPred hL i, Quotient.sound ?_⟩
          have h1 : M.σ (cycleDart hL (finPred hL i) true) = cycleDart hL i false := by
            rw [hσ_true, finSucc_finPred]
          exact ⟨(1 : ℤ), by rw [zpow_one]; exact h1⟩
        · exact ⟨i, rfl⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hF : M.numFaces = 2 := by
    unfold CombMap.numFaces numOrbits
    let f : Bool → Quotient (Perm.SameCycle.setoid M.φ) :=
      fun b ↦ Quotient.mk _ (cycleDart hL (if b then ⟨L - 1, by omega⟩ else ⟨0, hL⟩) b)
    have hbij : Function.Bijective f := by
      constructor
      · intro b₁ b₂ h
        obtain ⟨k, hk⟩ := (Quotient.exact h).exists_nat_pow_eq
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk
          rw [cycleMap_pow_false] at hk
          exact absurd ((cycleDart_eq_iff hL).mp hk).2 Bool.false_ne_true
        · simp only [↓reduceIte, Bool.false_eq_true] at hk
          obtain ⟨j, hj⟩ := hpow_true_snd k ⟨L - 1, by omega⟩
          rw [hj] at hk
          exact absurd ((cycleDart_eq_iff hL).mp hk).2 Bool.false_ne_true.symm
        · rfl
      · intro q
        refine Quotient.inductionOn q fun ⟨i, b⟩ ↦ ?_
        cases b
        · refine ⟨false, Quotient.sound ⟨(i.1 : ℤ), ?_⟩⟩
          simp only [Bool.false_eq_true, ↓reduceIte, zpow_natCast]
          change ((cycleMap L hL).φ ^ i.1) (cycleDart hL ⟨0, hL⟩ false) = cycleDart hL i false
          rw [cycleMap_pow_false]
          exact congrArg (fun j ↦ cycleDart hL j false) (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
        · refine ⟨true, Quotient.sound ⟨((L - 1 - i.1 : ℕ) : ℤ), ?_⟩⟩
          simp only [↓reduceIte, zpow_natCast]
          change ((cycleMap L hL).φ ^ (L - 1 - i.1)) (cycleDart hL ⟨L - 1, by omega⟩ true) =
            cycleDart hL i true
          rw [cycleMap_pow_true L hL (L - 1 - i.1) (by omega)]
          exact congrArg (fun j ↦ cycleDart hL j true) (Fin.ext (by dsimp; omega))
    rw [← Fintype.card_of_bijective hbij, Fintype.card_bool]
  have hD : Fintype.card M.D = 2 * L := by
    change Fintype.card (Fin L × Bool) = 2 * L
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  refine ⟨?_, hC, hF⟩
  unfold CombMap.IsPlanar CombMap.eulerChar
  omega

lemma cycleMap_orbitList_false (L : ℕ) (hL : 0 < L) :
    orbitList (cycleMap L hL).φ (cycleDart hL ⟨0, hL⟩ false) =
      (List.finRange L).map (fun i ↦ cycleDart hL i false) := by
  set d₀ := cycleDart hL ⟨0, hL⟩ false
  have hlen : orbitLen (cycleMap L hL).φ d₀ = L := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq _ _ hL (by
        rw [cycleMap_pow_false]
        exact congrArg (fun i ↦ cycleDart hL i false) (Fin.ext (by simp)))
    · by_contra hlt
      push Not at hlt
      have h1 := pow_orbitLen_eq (cycleMap L hL).φ d₀
      rw [cycleMap_pow_false] at h1
      have h2 : orbitLen (cycleMap L hL).φ d₀ % L = 0 :=
        congrArg Fin.val ((cycleDart_eq_iff hL).mp h1).1
      have hpos := orbitLen_pos (cycleMap L hL).φ d₀
      rw [Nat.mod_eq_of_lt hlt] at h2
      omega
  apply List.ext_getElem
  · rw [orbitList_length, List.length_map, List.length_finRange, hlen]
  · intro i h1 _
    rw [orbitList_length, hlen] at h1
    rw [orbitList_getElem, List.getElem_map, List.getElem_finRange, cycleMap_pow_false]
    exact congrArg (fun j ↦ cycleDart hL j false) (Fin.ext (by simp [Nat.mod_eq_of_lt h1]))

lemma cycleMap_orbitList_true (L : ℕ) (hL : 0 < L) :
    orbitList (cycleMap L hL).φ (cycleDart hL ⟨L - 1, by omega⟩ true) =
      ((List.finRange L).reverse).map (fun i ↦ cycleDart hL i true) := by
  set d₀ := cycleDart hL ⟨L - 1, by omega⟩ true
  have hpowL : ((cycleMap L hL).φ ^ L) d₀ = d₀ := by
    have hL1 : L = (L - 1) + 1 := by omega
    calc ((cycleMap L hL).φ ^ L) d₀
        = ((cycleMap L hL).φ ^ ((L - 1) + 1)) d₀ := by rw [← hL1]
      _ = (cycleMap L hL).φ (((cycleMap L hL).φ ^ (L - 1)) d₀) := by
            rw [pow_succ', Perm.mul_apply]
      _ = (cycleMap L hL).φ (cycleDart hL ⟨L - 1 - (L - 1), by omega⟩ true) := by
            rw [cycleMap_pow_true L hL (L - 1) (by omega)]
      _ = d₀ := by
            rw [cycleMap_φ_true]
            apply congrArg (fun i ↦ cycleDart hL i true)
            apply Fin.ext
            simp only [finPred]
            have h0 : L - 1 - (L - 1) = 0 := by omega
            have h0' : 0 + L - 1 = L - 1 := by omega
            rw [h0, h0', Nat.mod_eq_of_lt (by omega)]
  have hlen : orbitLen (cycleMap L hL).φ d₀ = L := by
    apply le_antisymm
    · exact orbitLen_le_of_pow_eq _ _ hL hpowL
    · by_contra hlt
      push Not at hlt
      have h1 := pow_orbitLen_eq (cycleMap L hL).φ d₀
      rw [cycleMap_pow_true L hL _ hlt] at h1
      have h2 : L - 1 - orbitLen (cycleMap L hL).φ d₀ = L - 1 :=
        congrArg Fin.val ((cycleDart_eq_iff hL).mp h1).1
      have hpos := orbitLen_pos (cycleMap L hL).φ d₀
      omega
  apply List.ext_getElem
  · rw [orbitList_length, List.length_map, List.length_reverse, List.length_finRange, hlen]
  · intro i h1 _
    rw [orbitList_length, hlen] at h1
    rw [orbitList_getElem, cycleMap_pow_true L hL i h1, List.getElem_map, List.getElem_reverse]
    exact congrArg (fun j ↦ cycleDart hL j true) (Fin.ext (by simp [List.length_finRange]))

/-! ### Section 3: Wedge of Two Planar Maps (`wedgeMap`) -/

/-- Glue two combinatorial maps `M₁` and `M₂` by merging the tail vertices of `d₁` and `d₂`,
concatenating the face cycles of `d₁` and `d₂`. -/
def wedgeMap (M₁ M₂ : CombMap) (d₁ : M₁.D) (d₂ : M₂.D) : CombMap where
  D := M₁.D ⊕ M₂.D
  α := Equiv.sumCongr M₁.α M₂.α
  σ := (Equiv.sumCongr M₁.σ M₂.σ) * swap (Sum.inl (M₁.σ.symm d₁)) (Sum.inr (M₂.σ.symm d₂))
  α_invol := fun x ↦ by cases x <;> simp [M₁.α_invol, M₂.α_invol]
  α_ne := fun x ↦ by cases x <;> simp [M₁.α_ne, M₂.α_ne]

lemma wedgeMap_φ_eq (M₁ M₂ : CombMap) (d₁ : M₁.D) (d₂ : M₂.D) :
    (wedgeMap M₁ M₂ d₁ d₂).φ =
      (Equiv.sumCongr M₁.φ M₂.φ) *
        swap (Sum.inl (M₁.φ.symm d₁)) (Sum.inr (M₂.φ.symm d₂)) := by
  let α := Equiv.sumCongr M₁.α M₂.α
  have hα : ∀ x, α (α x) = x := fun x ↦ by cases x <;> simp [α, M₁.α_invol, M₂.α_invol]
  have ha : α (Sum.inl (M₁.φ.symm d₁)) = Sum.inl (M₁.σ.symm d₁) := by
    apply congrArg Sum.inl
    apply M₁.σ.injective
    rw [M₁.σ.apply_symm_apply]
    exact M₁.φ.apply_symm_apply d₁
  have hb : α (Sum.inr (M₂.φ.symm d₂)) = Sum.inr (M₂.σ.symm d₂) := by
    apply congrArg Sum.inr
    apply M₂.σ.injective
    rw [M₂.σ.apply_symm_apply]
    exact M₂.φ.apply_symm_apply d₂
  have h := perm_mul_swap_mul_invol (Equiv.sumCongr M₁.σ M₂.σ) α hα
    (Sum.inl (M₁.φ.symm d₁)) (Sum.inr (M₂.φ.symm d₂))
  rw [ha, hb] at h
  have hmul : (Equiv.sumCongr M₁.σ M₂.σ) * α = Equiv.sumCongr M₁.φ M₂.φ := by
    ext x; cases x <;> rfl
  rw [hmul] at h
  exact h

lemma wedgeMap_planar_connected (M₁ M₂ : CombMap) (d₁ : M₁.D) (d₂ : M₂.D)
    (hP1 : M₁.IsPlanar) (hC1 : M₁.numComps = 1)
    (hP2 : M₂.IsPlanar) (hC2 : M₂.numComps = 1) :
    (wedgeMap M₁ M₂ d₁ d₂).IsPlanar ∧ (wedgeMap M₁ M₂ d₁ d₂).numComps = 1 := by
  classical
  set W := wedgeMap M₁ M₂ d₁ d₂
  let σ₀ : Perm (M₁.D ⊕ M₂.D) := Equiv.sumCongr M₁.σ M₂.σ
  let φ₀ : Perm (M₁.D ⊕ M₂.D) := Equiv.sumCongr M₁.φ M₂.φ
  have hnot_σ : ¬ σ₀.SameCycle (Sum.inl (M₁.σ.symm d₁)) (Sum.inr (M₂.σ.symm d₂)) :=
    not_sameCycle_sumCongr_inl_inr M₁.σ M₂.σ (M₁.σ.symm d₁) (M₂.σ.symm d₂)
  have hnot_φ : ¬ φ₀.SameCycle (Sum.inl (M₁.φ.symm d₁)) (Sum.inr (M₂.φ.symm d₂)) :=
    not_sameCycle_sumCongr_inl_inr M₁.φ M₂.φ (M₁.φ.symm d₁) (M₂.φ.symm d₂)
  have hV : W.numVerts + 1 = M₁.numVerts + M₂.numVerts := by
    have h1 := numOrbits_mul_swap_not_sameCycle σ₀
      (by simp : (Sum.inl (M₁.σ.symm d₁) : M₁.D ⊕ M₂.D) ≠ Sum.inr (M₂.σ.symm d₂)) hnot_σ
    have h2 : numOrbits σ₀ = M₁.numVerts + M₂.numVerts := CombMap.numOrbits_sumCongr M₁.σ M₂.σ
    change numOrbits (σ₀ * swap (Sum.inl (M₁.σ.symm d₁)) (Sum.inr (M₂.σ.symm d₂))) + 1 = _
    omega
  have hF : W.numFaces + 1 = M₁.numFaces + M₂.numFaces := by
    have h1 := numOrbits_mul_swap_not_sameCycle φ₀
      (by simp : (Sum.inl (M₁.φ.symm d₁) : M₁.D ⊕ M₂.D) ≠ Sum.inr (M₂.φ.symm d₂)) hnot_φ
    have h2 : numOrbits φ₀ = M₁.numFaces + M₂.numFaces := CombMap.numOrbits_sumCongr M₁.φ M₂.φ
    unfold CombMap.numFaces
    rw [wedgeMap_φ_eq]
    change numOrbits (φ₀ * swap (Sum.inl (M₁.φ.symm d₁)) (Sum.inr (M₂.φ.symm d₂))) + 1 =
      M₁.numFaces + M₂.numFaces
    omega
  have hD : Fintype.card W.D = Fintype.card M₁.D + Fintype.card M₂.D := Fintype.card_sum
  have hC : W.numComps = 1 := by
    have hsc_bridge : W.σ.SameCycle (Sum.inl (M₁.σ.symm d₁)) (Sum.inr (M₂.σ.symm d₂)) :=
      sameCycle_mul_swap_of_not_sameCycle σ₀ hnot_σ
    have hmerge := orbitList_mul_swap_merge σ₀ hnot_σ
    have hσ0_1 : σ₀ (Sum.inl (M₁.σ.symm d₁)) = Sum.inl d₁ := by simp [σ₀]
    have hσ0_2 : σ₀ (Sum.inr (M₂.σ.symm d₂)) = Sum.inr d₂ := by simp [σ₀]
    rw [hσ0_1, hσ0_2, orbitList_sumCongr_inl, orbitList_sumCongr_inr] at hmerge
    have hW_σ1 : ∀ x y : M₁.D, M₁.σ.SameCycle x y → W.σ.SameCycle (Sum.inl x) (Sum.inl y) := by
      intro x y hxy
      let τ : Perm (M₁.D ⊕ M₂.D) := σ₀ * swap (Sum.inl (M₁.σ.symm d₁)) (Sum.inr (M₂.σ.symm d₂))
      by_cases hx : M₁.σ.SameCycle d₁ x
      · have hy : M₁.σ.SameCycle d₁ y := hx.trans hxy
        have hmem_x : Sum.inl x ∈ orbitList τ (Sum.inl d₁) := by
          rw [hmerge, List.mem_append]
          exact Or.inl (List.mem_map_of_mem ((mem_orbitList_iff_sameCycle M₁.σ d₁ x).mpr hx))
        have hmem_y : Sum.inl y ∈ orbitList τ (Sum.inl d₁) := by
          rw [hmerge, List.mem_append]
          exact Or.inl (List.mem_map_of_mem ((mem_orbitList_iff_sameCycle M₁.σ d₁ y).mpr hy))
        exact ((mem_orbitList_iff_sameCycle τ _ _).mp hmem_x).symm.trans
          ((mem_orbitList_iff_sameCycle τ _ _).mp hmem_y)
      · have hnot1 : ¬ σ₀.SameCycle (Sum.inl (M₁.σ.symm d₁)) (Sum.inl x) := by
          rw [sameCycle_sumCongr_inl]; intro h
          exact hx ((Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl).symm.trans
            (by simpa using h))
        have hnot2 : ¬ σ₀.SameCycle (Sum.inr (M₂.σ.symm d₂)) (Sum.inl x) := fun h ↦
          not_sameCycle_sumCongr_inl_inr M₁.σ M₂.σ x (M₂.σ.symm d₂) h.symm
        have hmem : Sum.inl y ∈ orbitList τ (Sum.inl x) := by
          rw [orbitList_mul_swap_other σ₀ hnot1 hnot2, mem_orbitList_iff_sameCycle,
            sameCycle_sumCongr_inl]
          exact hxy
        exact (mem_orbitList_iff_sameCycle τ _ _).mp hmem
    have hW_σ2 : ∀ x y : M₂.D, M₂.σ.SameCycle x y → W.σ.SameCycle (Sum.inr x) (Sum.inr y) := by
      intro x y hxy
      let τ : Perm (M₁.D ⊕ M₂.D) := σ₀ * swap (Sum.inl (M₁.σ.symm d₁)) (Sum.inr (M₂.σ.symm d₂))
      by_cases hx : M₂.σ.SameCycle d₂ x
      · have hy : M₂.σ.SameCycle d₂ y := hx.trans hxy
        have hmem_x : Sum.inr x ∈ orbitList τ (Sum.inl d₁) := by
          rw [hmerge, List.mem_append]
          exact Or.inr (List.mem_map_of_mem ((mem_orbitList_iff_sameCycle M₂.σ d₂ x).mpr hx))
        have hmem_y : Sum.inr y ∈ orbitList τ (Sum.inl d₁) := by
          rw [hmerge, List.mem_append]
          exact Or.inr (List.mem_map_of_mem ((mem_orbitList_iff_sameCycle M₂.σ d₂ y).mpr hy))
        exact ((mem_orbitList_iff_sameCycle τ _ _).mp hmem_x).symm.trans
          ((mem_orbitList_iff_sameCycle τ _ _).mp hmem_y)
      · have hnot1 : ¬ σ₀.SameCycle (Sum.inl (M₁.σ.symm d₁)) (Sum.inr x) :=
          not_sameCycle_sumCongr_inl_inr M₁.σ M₂.σ (M₁.σ.symm d₁) x
        have hnot2 : ¬ σ₀.SameCycle (Sum.inr (M₂.σ.symm d₂)) (Sum.inr x) := by
          rw [sameCycle_sumCongr_inr]; intro h
          exact hx ((Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl).symm.trans
            (by simpa using h))
        have hmem : Sum.inr y ∈ orbitList τ (Sum.inr x) := by
          rw [orbitList_mul_swap_other σ₀ hnot1 hnot2, mem_orbitList_iff_sameCycle,
            sameCycle_sumCongr_inr]
          exact hxy
        exact (mem_orbitList_iff_sameCycle τ _ _).mp hmem
    have hcomp1 : ∀ x y : M₁.D, M₁.SameComp x y → W.SameComp (Sum.inl x) (Sum.inl y) := by
      intro x y h; induction h with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact W.sameComp_α (Sum.inl a)
        · exact W.sameComp_of_sameCycle_σ
            (hW_σ1 a (M₁.σ a) (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hcomp2 : ∀ x y : M₂.D, M₂.SameComp x y → W.SameComp (Sum.inr x) (Sum.inr y) := by
      intro x y h; induction h with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact W.sameComp_α (Sum.inr a)
        · exact W.sameComp_of_sameCycle_σ
            (hW_σ2 a (M₂.σ a) (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hsc1 : ∀ x : M₁.D, M₁.SameComp (M₁.σ.symm d₁) x := by
      intro x; obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp hC1
      exact Quotient.exact ((hq0 _).trans (hq0 _).symm)
    have hsc2 : ∀ x : M₂.D, M₂.SameComp (M₂.σ.symm d₂) x := by
      intro x; obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp hC2
      exact Quotient.exact ((hq0 _).trans (hq0 _).symm)
    unfold CombMap.numComps
    refine Fintype.card_eq_one_iff.mpr
      ⟨Quotient.mk _ (Sum.inl (M₁.σ.symm d₁)), fun q ↦ Quotient.inductionOn q fun z ↦ ?_⟩
    apply Quotient.sound
    cases z with
    | inl x => exact Relation.EqvGen.symm _ _ (hcomp1 _ _ (hsc1 x))
    | inr y =>
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.trans _ _ _ (W.sameComp_of_sameCycle_σ hsc_bridge)
          (hcomp2 _ _ (hsc2 y)))
  refine ⟨?_, hC⟩
  unfold CombMap.IsPlanar CombMap.eulerChar at hP1 hP2 ⊢
  omega

lemma wedgeMap_orbitList_outer (M₁ M₂ : CombMap) (d₁ : M₁.D) (d₂ : M₂.D) :
    orbitList (wedgeMap M₁ M₂ d₁ d₂).φ (Sum.inl d₁) =
      (orbitList M₁.φ d₁).map Sum.inl ++ (orbitList M₂.φ d₂).map Sum.inr := by
  classical
  let φ₀ : Perm (M₁.D ⊕ M₂.D) := Equiv.sumCongr M₁.φ M₂.φ
  have hnot_φ : ¬ φ₀.SameCycle (Sum.inl (M₁.φ.symm d₁)) (Sum.inr (M₂.φ.symm d₂)) :=
    not_sameCycle_sumCongr_inl_inr M₁.φ M₂.φ (M₁.φ.symm d₁) (M₂.φ.symm d₂)
  have hmerge := orbitList_mul_swap_merge φ₀ hnot_φ
  have h1 : φ₀ (Sum.inl (M₁.φ.symm d₁)) = Sum.inl d₁ := by simp [φ₀]
  have h2 : φ₀ (Sum.inr (M₂.φ.symm d₂)) = Sum.inr d₂ := by simp [φ₀]
  rw [h1, h2, orbitList_sumCongr_inl, orbitList_sumCongr_inr] at hmerge
  rw [wedgeMap_φ_eq]
  exact hmerge

lemma wedgeMap_orbitList_other_inl (M₁ M₂ : CombMap) (d₁ : M₁.D) (d₂ : M₂.D)
    {x : M₁.D} (hx : ¬ M₁.φ.SameCycle d₁ x) :
    orbitList (wedgeMap M₁ M₂ d₁ d₂).φ (Sum.inl x) = (orbitList M₁.φ x).map Sum.inl := by
  classical
  let φ₀ : Perm (M₁.D ⊕ M₂.D) := Equiv.sumCongr M₁.φ M₂.φ
  have hnot1 : ¬ φ₀.SameCycle (Sum.inl (M₁.φ.symm d₁)) (Sum.inl x) := by
    rw [sameCycle_sumCongr_inl]; intro h
    exact hx (Perm.SameCycle.trans ⟨(-1 : ℤ), by simp⟩ h)
  have hnot2 : ¬ φ₀.SameCycle (Sum.inr (M₂.φ.symm d₂)) (Sum.inl x) := fun h ↦
    not_sameCycle_sumCongr_inl_inr M₁.φ M₂.φ x (M₂.φ.symm d₂) h.symm
  rw [wedgeMap_φ_eq]
  exact (orbitList_mul_swap_other φ₀ hnot1 hnot2).trans (orbitList_sumCongr_inl M₁.φ M₂.φ x)

lemma wedgeMap_orbitList_other_inr (M₁ M₂ : CombMap) (d₁ : M₁.D) (d₂ : M₂.D)
    {y : M₂.D} (hy : ¬ M₂.φ.SameCycle d₂ y) :
    orbitList (wedgeMap M₁ M₂ d₁ d₂).φ (Sum.inr y) = (orbitList M₂.φ y).map Sum.inr := by
  classical
  let φ₀ : Perm (M₁.D ⊕ M₂.D) := Equiv.sumCongr M₁.φ M₂.φ
  have hnot1 : ¬ φ₀.SameCycle (Sum.inl (M₁.φ.symm d₁)) (Sum.inr y) :=
    not_sameCycle_sumCongr_inl_inr M₁.φ M₂.φ (M₁.φ.symm d₁) y
  have hnot2 : ¬ φ₀.SameCycle (Sum.inr (M₂.φ.symm d₂)) (Sum.inr y) := by
    rw [sameCycle_sumCongr_inr]; intro h
    exact hy (Perm.SameCycle.trans ⟨(-1 : ℤ), by simp⟩ h)
  rw [wedgeMap_φ_eq]
  exact (orbitList_mul_swap_other φ₀ hnot1 hnot2).trans (orbitList_sumCongr_inr M₁.φ M₂.φ y)

end Ivanov.Proof
