/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.CommWord
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Free-Group Cyclic Reduction and Proper-Power Periodicity

This module proves `SignLaw.Proof.exists_proper_period_of_pow`: if a nonempty cyclically reduced
word `r : Word n` satisfies `FreeGroup.mk r = v ^ k` (`k ≥ 2`) in `FreeGroup (Fin n)`, then `r`
admits a nontrivial cyclic period `0 < d < r.length` with `rotateWord r d = r`.
-/

@[expose] public section

namespace SignLaw.Proof

open Classify Ivanov

/-- A word is freely reduced if no two adjacent letters are formal inverses. -/
def IsFreelyReduced {n : ℕ} (w : Word n) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length),
    isInvLetter (w[i]'(by omega)) (w[i + 1]'hi) = false

lemma isFreelyReduced_of_isCyclicallyReduced {n : ℕ} {w : Word n}
    (h : IsCyclicallyReduced w) : IsFreelyReduced w := by
  intro i hi
  have hlt : i < w.length := by omega
  have hc := h i hlt
  simpa [Nat.mod_eq_of_lt hi] using hc

lemma isFreelyReduced_cons_iff {n : ℕ} {a b : Fin n × Bool} {w : Word n} :
    IsFreelyReduced (a :: b :: w) ↔
      isInvLetter a b = false ∧ IsFreelyReduced (b :: w) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi ↦ ?_⟩
    exact h (i + 1) (by simp at hi ⊢; omega)
  · rintro ⟨hab, hrest⟩ i hi
    cases i with
    | zero => exact hab
    | succ i => exact hrest i (by simp at hi ⊢; omega)

lemma isFreelyReduced_tail {n : ℕ} {a : Fin n × Bool} {w : Word n}
    (h : IsFreelyReduced (a :: w)) : IsFreelyReduced w := by
  cases w with
  | nil => intro i hi; simp at hi
  | cons b rest => exact (isFreelyReduced_cons_iff.mp h).2

lemma isFreelyReduced_dropLast {n : ℕ} {w : Word n} {a : Fin n × Bool}
    (h : IsFreelyReduced (w ++ [a])) : IsFreelyReduced w := by
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem_append_left (show i < w.length by omega),
    List.getElem_append_left hi] using h1

lemma isFreelyReduced_append {n : ℕ} {u v : Word n}
    (hu : IsFreelyReduced u) (hv : IsFreelyReduced v)
    (hjunc : ∀ (a b : Fin n × Bool) (u' v' : Word n),
      u = u' ++ [a] → v = b :: v' → isInvLetter a b = false) :
    IsFreelyReduced (u ++ v) := by
  intro i hi
  by_cases h1 : i + 1 < u.length
  · have hlt : i < u.length := by omega
    simpa [List.getElem_append_left hlt, List.getElem_append_left h1] using hu i h1
  · by_cases h2 : u.length ≤ i
    · have hlt : i - u.length + 1 < v.length := by simp at hi; omega
      have hge1 : u.length ≤ i + 1 := by omega
      have hsub : i + 1 - u.length = i - u.length + 1 := by omega
      have hv' := hv (i - u.length) hlt
      simpa [List.getElem_append_right h2, List.getElem_append_right hge1, hsub] using hv'
    · have hi_eq : i + 1 = u.length := by omega
      have hu_ne : u ≠ [] := by intro h; simp [h] at hi_eq
      have hv_ne : v ≠ [] := by intro h; simp [h] at hi; omega
      let u' := u.dropLast
      let a := u.getLast hu_ne
      have hu_eq : u = u' ++ [a] := (List.dropLast_append_getLast hu_ne).symm
      obtain ⟨b, v', hv_eq⟩ := List.exists_cons_of_ne_nil hv_ne
      have hlt : i < u.length := by omega
      have ha : (u ++ v)[i]'(by omega) = a := by
        rw [List.getElem_append_left hlt]
        have hlen : u.length = u'.length + 1 := by simp [hu_eq]
        have hidx : i = u'.length := by omega
        simp [hu_eq, hidx]
      have hb : (u ++ v)[i + 1]'hi = b := by
        rw [List.getElem_append_right (by omega : u.length ≤ i + 1)]
        have h0 : i + 1 - u.length = 0 := by omega
        simp [hv_eq, h0]
      rw [ha, hb]
      exact hjunc a b u' v' hu_eq hv_eq

lemma isInvLetter_symm {n : ℕ} (x y : Fin n × Bool) :
    isInvLetter x y = isInvLetter y x := by
  rcases x with ⟨g₁, b₁⟩
  rcases y with ⟨g₂, b₂⟩
  unfold isInvLetter
  cases b₁ <;> cases b₂ <;> by_cases h : g₁ = g₂ <;> simp [h, ne_comm]

lemma isFreelyReduced_wordInv {n : ℕ} {w : Word n} (h : IsFreelyReduced w) :
    IsFreelyReduced (wordInv w) := by
  intro i hi
  rw [wordInv_getElem, wordInv_getElem]
  rw [wordInv_length] at hi
  have hj : w.length - 1 - (i + 1) + 1 < w.length := by omega
  have h1 := h (w.length - 1 - (i + 1)) hj
  have hsub : w.length - 1 - (i + 1) + 1 = w.length - 1 - i := by omega
  have h1' : isInvLetter (w[w.length - 1 - (i + 1)]'(by omega))
      (w[w.length - 1 - i]'(by omega)) = false := by
    simpa [hsub] using h1
  rw [isInvLetter_symm] at h1'
  rcases hx : w[w.length - 1 - i]'(by omega) with ⟨g₁, b₁⟩
  rcases hy : w[w.length - 1 - (i + 1)]'(by omega) with ⟨g₂, b₂⟩
  rw [hx, hy] at h1'
  unfold invLetter
  unfold isInvLetter at h1' ⊢
  cases b₁ <;> cases b₂ <;> simp_all

lemma freeGroup_reduce_eq_self_of_isFreelyReduced {n : ℕ} {w : Word n}
    (h : IsFreelyReduced w) : FreeGroup.reduce w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rcases isFreelyReduced_cons_iff.mp h with ⟨hab, hrest⟩
      rw [FreeGroup.reduce.cons, ih hrest]
      dsimp only
      split_ifs with hc
      · exfalso
        rcases a with ⟨g₁, b₁⟩
        rcases b with ⟨g₂, b₂⟩
        rcases hc with ⟨rfl, hb⟩
        unfold isInvLetter at hab
        cases b₁ <;> cases b₂ <;> simp_all
      · rfl

lemma isFreelyReduced_of_freeGroup_reduce_eq {n : ℕ} {w : Word n}
    (h : FreeGroup.reduce w = w) : IsFreelyReduced w := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => intro i hi; simp at hi
    | cons b tail =>
      have hstep := h
      rw [FreeGroup.reduce.cons] at hstep
      have hred_rest : FreeGroup.reduce (b :: tail) = b :: tail := by
        have hlen : (FreeGroup.reduce (b :: tail)).length ≤ (b :: tail).length := by
          have : ∀ u : Word n, (FreeGroup.reduce u).length ≤ u.length := by
            intro u
            induction u with
            | nil => simp
            | cons x xs ihx =>
              rw [FreeGroup.reduce.cons]
              cases hx : FreeGroup.reduce xs with
              | nil => simp
              | cons y ys =>
                rw [hx] at ihx
                dsimp only
                split_ifs <;> (simp at ihx ⊢; omega)
          exact this (b :: tail)
        cases hr : FreeGroup.reduce (b :: tail) with
        | nil => rw [hr] at hstep; simp at hstep
        | cons c cs =>
          rw [hr] at hstep hlen
          dsimp only at hstep
          split_ifs at hstep
          · have : cs.length = (a :: b :: tail).length := congrArg List.length hstep
            simp at hlen this; omega
          · exact (List.cons.inj hstep).2
      rw [hred_rest] at hstep
      dsimp only at hstep
      split_ifs at hstep with hc
      · have : tail.length = (a :: b :: tail).length := congrArg List.length hstep
        simp at this; omega
      · rw [isFreelyReduced_cons_iff]
        refine ⟨?_, ih hred_rest⟩
        rcases a with ⟨g₁, b₁⟩
        rcases b with ⟨g₂, b₂⟩
        unfold isInvLetter
        by_cases hg : g₁ = g₂
        · subst hg
          have hb : b₁ ≠ !b₂ := fun h' ↦ hc ⟨rfl, h'⟩
          cases b₁ <;> cases b₂ <;> simp_all
        · simp [hg]

lemma freeGroup_toWord_mk_of_isFreelyReduced {n : ℕ} {w : Word n}
    (h : IsFreelyReduced w) : FreeGroup.toWord (FreeGroup.mk w) = w := by
  rw [FreeGroup.toWord_mk, freeGroup_reduce_eq_self_of_isFreelyReduced h]

lemma isFreelyReduced_toWord {n : ℕ} (v : FreeGroup (Fin n)) :
    IsFreelyReduced (FreeGroup.toWord v) :=
  isFreelyReduced_of_freeGroup_reduce_eq (by
    rw [← FreeGroup.toWord_mk, FreeGroup.mk_toWord])

lemma isCyclicallyReduced_rotateWord {n : ℕ} {w : Word n}
    (hcr : IsCyclicallyReduced w) (k : ℕ) : IsCyclicallyReduced (rotateWord w k) := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil; intro i hi; simp [rotateWord] at hi
  · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw
    intro i hi
    have hpos' : 0 < (rotateWord w k).length := by rw [rotateWord_length]; exact hpos
    rw [rotateWord_getElem w hpos k i hi,
      rotateWord_getElem w hpos k ((i + 1) % (rotateWord w k).length) (Nat.mod_lt _ hpos')]
    unfold cycAt
    set idx := (k + i) % w.length
    have hidx : idx < w.length := Nat.mod_lt _ hpos
    have hnext : (k + (i + 1) % (rotateWord w k).length) % w.length = (idx + 1) % w.length := by
      rw [rotateWord_length, Nat.add_mod_mod]
      dsimp [idx]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    simpa [hnext] using hcr idx hidx

lemma isCyclicallyReduced_wordInv {n : ℕ} {w : Word n}
    (hcr : IsCyclicallyReduced w) : IsCyclicallyReduced (wordInv w) := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil; intro i hi; simp [wordInv] at hi
  · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw
    intro i hi
    have hiw : i < w.length := by rwa [wordInv_length] at hi
    by_cases hlt : i + 1 < w.length
    · have hmod : (i + 1) % (wordInv w).length = i + 1 := by
        rw [wordInv_length, Nat.mod_eq_of_lt hlt]
      have hfr := isFreelyReduced_wordInv (isFreelyReduced_of_isCyclicallyReduced hcr) i
        (by rw [wordInv_length]; exact hlt)
      simpa [hmod] using hfr
    · have hi_eq : i + 1 = w.length := by omega
      have hmod : (i + 1) % (wordInv w).length = 0 := by
        rw [wordInv_length, hi_eq, Nat.mod_self]
      have h0 : (wordInv w)[i]'hi = invLetter (w[0]'(by omega)) := by
        rw [wordInv_getElem]; congr 2; omega
      have h1 : (wordInv w)[(i + 1) % (wordInv w).length]'(Nat.mod_lt _ (by omega)) =
          invLetter (w[w.length - 1]'(by omega)) := by
        rw [wordInv_getElem]; congr 2; rw [hmod]; omega
      rw [h0, h1]
      have hc := hcr (w.length - 1) (by omega)
      have hwrap : (w.length - 1 + 1) % w.length = 0 := by
        rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
      have hc' : isInvLetter (w[0]'(by omega)) (w[w.length - 1]'(by omega)) = false := by
        rw [isInvLetter_symm]; simpa [hwrap] using hc
      rcases hx : w[0]'(by omega) with ⟨g₁, b₁⟩
      rcases hy : w[w.length - 1]'(by omega) with ⟨g₂, b₂⟩
      rw [hx, hy] at hc'
      unfold invLetter
      unfold isInvLetter at hc' ⊢
      cases b₁ <;> cases b₂ <;> simp_all

lemma isCyclicallyReduced_repeatWord {n : ℕ} {w : Word n}
    (hcr : IsCyclicallyReduced w) (k : ℕ) : IsCyclicallyReduced (repeatWord w k) := by
  by_cases hkw : k = 0 ∨ w.length = 0
  · rcases hkw with rfl | hw
    · intro i hi; simp [repeatWord] at hi
    · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hnil; intro i hi; simp [repeatWord_length] at hi
  · push Not at hkw
    have hw : 0 < w.length := Nat.pos_of_ne_zero hkw.2
    intro i hi
    have hpos : 0 < (repeatWord w k).length := by
      rw [repeatWord_length]; exact Nat.mul_pos (by omega) hw
    rw [repeatWord_getElem hw k i hi,
      repeatWord_getElem hw k ((i + 1) % (repeatWord w k).length) (Nat.mod_lt _ hpos)]
    have hmod : (i + 1) % (repeatWord w k).length % w.length =
        (i % w.length + 1) % w.length := by
      have hdvd : w.length ∣ (repeatWord w k).length :=
        ⟨k, by rw [repeatWord_length, mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
    simpa [hmod] using hcr (i % w.length) (Nat.mod_lt _ hw)

private lemma decompose_cyclicallyReduced {n : ℕ} :
    ∀ (N : ℕ) (u : Word n), u.length ≤ N → IsFreelyReduced u →
      ∃ c u₀ : Word n, IsCyclicallyReduced u₀ ∧
        FreeGroup.mk u = FreeGroup.mk c * FreeGroup.mk u₀ * (FreeGroup.mk c)⁻¹ := by
  intro N
  induction N with
  | zero =>
    intro u hlen _
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    exact ⟨[], [], fun i hi ↦ by simp at hi, by simp [freeGroup_mk_nil]⟩
  | succ N ih =>
    intro u hlen hfr
    by_cases hcr : IsCyclicallyReduced u
    · exact ⟨[], u, hcr, by simp [freeGroup_mk_nil]⟩
    · have hne : 2 ≤ u.length := by
        by_contra hlt
        apply hcr
        intro i hi
        have hlen1 : u.length = 1 := by omega
        have hi0 : i = 0 := by omega
        subst hi0
        have hmod : (0 + 1) % u.length = 0 := by rw [hlen1]
        have h1 : u[(0 + 1) % u.length]'(Nat.mod_lt _ (by omega)) = u[0]'hi := by simp [hmod]
        rw [h1]
        rcases u[0]'hi with ⟨g, b⟩
        cases b <;> simp [isInvLetter]
      obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by
        intro h; simp [h] at hne)
      have hrest_ne : rest ≠ [] := by intro h; simp [h] at hne
      let mid := rest.dropLast
      let b := rest.getLast hrest_ne
      have hrest_eq : rest = mid ++ [b] := (List.dropLast_append_getLast hrest_ne).symm
      have hab : isInvLetter b a = true := by
        by_contra hnb
        have hba : isInvLetter b a = false := by cases h : isInvLetter b a <;> simp_all
        apply hcr
        intro i hi
        by_cases hlt : i + 1 < (a :: rest).length
        · have hmod : (i + 1) % (a :: rest).length = i + 1 := Nat.mod_eq_of_lt hlt
          have h1 : (a :: rest)[(i + 1) % (a :: rest).length]'(Nat.mod_lt _ (by simp)) =
              (a :: rest)[i + 1]'hlt := by simp only [hmod]
          rw [h1]
          exact hfr i hlt
        · have hi_eq : i + 1 = (a :: rest).length := by omega
          have hmod : (i + 1) % (a :: rest).length = 0 := by rw [hi_eq, Nat.mod_self]
          have h1 : (a :: rest)[(i + 1) % (a :: rest).length]'(Nat.mod_lt _ (by simp)) = a := by
            simp only [hmod, List.getElem_cons_zero]
          have h2 : (a :: rest)[i]'hi = b := by
            have hidx : i = mid.length + 1 := by simp [hrest_eq] at hi_eq; omega
            simp [hrest_eq, hidx]
          rw [h1, h2]
          exact hba
      have hb_eq : b = invLetter a := by
        rw [isInvLetter_symm] at hab
        have hne_false : isInvLetter a b ≠ false := by rw [hab]; simp
        by_contra hne'
        exact hne_false (isInvLetter_eq_false_iff_invLetter_ne.mpr (Ne.symm hne'))
      have hmid_fr : IsFreelyReduced mid :=
        isFreelyReduced_dropLast (hrest_eq ▸ isFreelyReduced_tail hfr)
      have hmid_len : mid.length ≤ N := by simp [hrest_eq] at hlen; omega
      obtain ⟨c, u₀, hu₀, hconj⟩ := ih mid hmid_len hmid_fr
      refine ⟨a :: c, u₀, hu₀, ?_⟩
      have hu_eq : a :: rest = [a] ++ mid ++ [invLetter a] := by
        rw [hrest_eq, hb_eq]; rfl
      rw [hu_eq, freeGroup_mk_append, freeGroup_mk_append, hconj, freeGroup_mk_invLetter,
        freeGroup_mk_cons a c, mul_inv_rev]
      group

private lemma rotateWord_of_conj_cyclicallyReduced {n : ℕ} :
    ∀ (N : ℕ) (c r w : Word n), c.length ≤ N → IsFreelyReduced c →
      IsCyclicallyReduced r → IsCyclicallyReduced w →
      FreeGroup.mk r = FreeGroup.mk c * FreeGroup.mk w * (FreeGroup.mk c)⁻¹ →
      ∃ j : ℕ, r = rotateWord w j := by
  intro N
  induction N with
  | zero =>
    intro c r w hlen _ hcr_r hcr_w hconj
    have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc
    rw [freeGroup_mk_nil, one_mul, inv_one, mul_one] at hconj
    have heq : r = w := by
      have h1 := freeGroup_toWord_mk_of_isFreelyReduced
        (isFreelyReduced_of_isCyclicallyReduced hcr_r)
      have h2 := freeGroup_toWord_mk_of_isFreelyReduced
        (isFreelyReduced_of_isCyclicallyReduced hcr_w)
      rw [← h1, ← h2, hconj]
    exact ⟨0, by rw [rotateWord_zero, heq]⟩
  | succ N ih =>
    intro c r w hlen hfr_c hcr_r hcr_w hconj
    by_cases hc : c = []
    · subst hc
      rw [freeGroup_mk_nil, one_mul, inv_one, mul_one] at hconj
      have heq : r = w := by
        have h1 := freeGroup_toWord_mk_of_isFreelyReduced
          (isFreelyReduced_of_isCyclicallyReduced hcr_r)
        have h2 := freeGroup_toWord_mk_of_isFreelyReduced
          (isFreelyReduced_of_isCyclicallyReduced hcr_w)
        rw [← h1, ← h2, hconj]
      exact ⟨0, by rw [rotateWord_zero, heq]⟩
    · by_cases hw : w = []
      · subst hw
        rw [freeGroup_mk_nil, mul_one, mul_inv_cancel] at hconj
        have hr : r = [] := by
          have h1 := freeGroup_toWord_mk_of_isFreelyReduced
            (isFreelyReduced_of_isCyclicallyReduced hcr_r)
          rw [← h1, hconj, FreeGroup.toWord_one]
        exact ⟨0, by simp [hr, rotateWord]⟩
      · let d := c.dropLast
        let l := c.getLast hc
        have hc_eq : c = d ++ [l] := (List.dropLast_append_getLast hc).symm
        have hd_fr : IsFreelyReduced d := isFreelyReduced_dropLast (hc_eq ▸ hfr_c)
        have hd_len : d.length ≤ N := by simp [hc_eq] at hlen; omega
        obtain ⟨a, w₁, hw_head⟩ := List.exists_cons_of_ne_nil hw
        let w₂ := w.dropLast
        let b := w.getLast hw
        have hw_last : w = w₂ ++ [b] := (List.dropLast_append_getLast hw).symm
        by_cases h1 : isInvLetter l a = true
        · have hla : a = invLetter l := by
            by_contra hne
            have := isInvLetter_eq_false_iff_invLetter_ne.mpr (Ne.symm hne)
            rw [this] at h1; simp at h1
          have hrot1 : rotateWord w 1 = w₁ ++ [a] := by
            have hne : w.isEmpty = false := by simp [hw_head]
            unfold rotateWord
            rw [hne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hw1 : w₁ = []
            · subst hw1; simp [hw_head]
            · have hlen2 : 1 < w.length := by
                rw [hw_head]
                simp only [List.length_cons, lt_add_iff_pos_left]
                exact List.length_pos_iff.mpr hw1
              rw [Nat.mod_eq_of_lt hlen2, hw_head]
              simp
          have hconj' : FreeGroup.mk r =
              FreeGroup.mk d * FreeGroup.mk (rotateWord w 1) * (FreeGroup.mk d)⁻¹ := by
            rw [hrot1, freeGroup_mk_append, hla, freeGroup_mk_invLetter]
            rw [hc_eq, freeGroup_mk_append, mul_inv_rev, hw_head, freeGroup_mk_cons a w₁, hla,
              freeGroup_mk_invLetter] at hconj
            rw [hconj]; group
          obtain ⟨j, hj⟩ := ih d r (rotateWord w 1) hd_len hd_fr hcr_r
            (isCyclicallyReduced_rotateWord hcr_w 1) hconj'
          rw [rotateWord_rotateWord] at hj
          exact ⟨1 + j, hj⟩
        · by_cases h2 : isInvLetter b (invLetter l) = true
          · have hbl : b = l := by
              by_contra hne
              have hne' : invLetter b ≠ invLetter l := fun h ↦ hne (invLetter_inj h)
              have := isInvLetter_eq_false_iff_invLetter_ne.mpr hne'
              rw [this] at h2; simp at h2
            have hrot_last : rotateWord w (w.length - 1) = b :: w₂ := by
              have hne : w.isEmpty = false := by simp [hw_head]
              unfold rotateWord
              rw [hne]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hpos : 0 < w.length := List.length_pos_iff.mpr hw
              rw [Nat.mod_eq_of_lt (by omega)]
              have hlen_w : w.length - 1 = w₂.length := by simp [hw_last]
              rw [hlen_w, hw_last, List.drop_append_of_le_length le_rfl,
                List.drop_of_length_le le_rfl, List.nil_append,
                List.take_append_of_le_length le_rfl, List.take_length]
              rfl
            have hconj' : FreeGroup.mk r =
                FreeGroup.mk d * FreeGroup.mk (rotateWord w (w.length - 1)) *
                  (FreeGroup.mk d)⁻¹ := by
              rw [hrot_last, freeGroup_mk_cons b w₂, hbl]
              rw [hc_eq, freeGroup_mk_append, mul_inv_rev, hw_last, freeGroup_mk_append,
                hbl] at hconj
              rw [hconj]; group
            obtain ⟨j, hj⟩ := ih d r (rotateWord w (w.length - 1)) hd_len hd_fr hcr_r
              (isCyclicallyReduced_rotateWord hcr_w (w.length - 1)) hconj'
            rw [rotateWord_rotateWord] at hj
            exact ⟨w.length - 1 + j, hj⟩
          · exfalso
            have h1f : isInvLetter l a = false := by cases hx : isInvLetter l a <;> simp_all
            have h2f : isInvLetter b (invLetter l) = false := by
              cases hx : isInvLetter b (invLetter l) <;> simp_all
            have hcw_fr : IsFreelyReduced (c ++ w) :=
              isFreelyReduced_append hfr_c (isFreelyReduced_of_isCyclicallyReduced hcr_w)
                fun a' b' u' v' hu' hv' ↦ by
                  have ha' : a' = l :=
                    (List.cons.inj (List.append_inj_right' (hc_eq.symm.trans hu') rfl)).1.symm
                  have hb' : b' = a := (List.cons.inj (hw_head.symm.trans hv')).1.symm
                  rw [ha', hb']; exact h1f
            have hall_fr : IsFreelyReduced (c ++ w ++ wordInv c) :=
              isFreelyReduced_append hcw_fr (isFreelyReduced_wordInv hfr_c)
                fun a' b' u' v' hu' hv' ↦ by
                  have ha' : a' = b := by
                    have heq : (c ++ w₂) ++ [b] = u' ++ [a'] := by
                      rw [← hu', hw_last, List.append_assoc]
                    exact (List.cons.inj (List.append_inj_right' heq rfl)).1.symm
                  have hb' : b' = invLetter l := by
                    have hwi : wordInv c = invLetter l :: wordInv d := by
                      simp [hc_eq, wordInv, invLetter]
                    exact (List.cons.inj (hwi.symm.trans hv')).1.symm
                  rw [ha', hb']; exact h2f
            have hreq : r = c ++ w ++ wordInv c := by
              have hmk : FreeGroup.mk r = FreeGroup.mk (c ++ w ++ wordInv c) := by
                rw [freeGroup_mk_append, freeGroup_mk_append, freeGroup_mk_wordInv]; exact hconj
              have h1' := freeGroup_toWord_mk_of_isFreelyReduced
                (isFreelyReduced_of_isCyclicallyReduced hcr_r)
              have h2' := freeGroup_toWord_mk_of_isFreelyReduced hall_fr
              rw [← h1', ← h2', hmk]
            obtain ⟨c₀, c_rest, hc_head⟩ := List.exists_cons_of_ne_nil hc
            have hr_pos : 0 < r.length := by rw [hreq, hc_head]; simp
            have hfirst : r[0]'hr_pos = c₀ := by simp [hreq, hc_head]
            have hlast_idx : r.length - 1 < r.length := by omega
            have hwi : wordInv c = wordInv c_rest ++ [invLetter c₀] := by
              simp [hc_head, wordInv, invLetter]
            have hreq' : r = (c ++ w ++ wordInv c_rest) ++ [invLetter c₀] := by
              simp [hreq, hwi, List.append_assoc]
            have hlen_r : r.length - 1 = (c ++ w ++ wordInv c_rest).length := by
              rw [hreq']; simp; omega
            have hlast : r[r.length - 1]'hlast_idx = invLetter c₀ := by
              have haux : ∀ (xs : Word n) (x : Fin n × Bool) (k : ℕ)
                  (hk : k < (xs ++ [x]).length), k = xs.length → (xs ++ [x])[k]'hk = x := by
                intro xs x k hk heqk; subst heqk; simp
              have hstep := haux (c ++ w ++ wordInv c_rest) (invLetter c₀) (r.length - 1)
                (by rw [← hreq']; exact hlast_idx) hlen_r
              simpa [hreq'] using hstep
            have hwrap := hcr_r (r.length - 1) hlast_idx
            have hmod : (r.length - 1 + 1) % r.length = 0 := by
              rw [show r.length - 1 + 1 = r.length by omega, Nat.mod_self]
            have h0 : r[(r.length - 1 + 1) % r.length]'(Nat.mod_lt _ hr_pos) = c₀ := by
              simpa [hmod] using hfirst
            rw [hlast, h0] at hwrap
            rcases c₀ with ⟨g, b⟩
            cases b <;> simp [invLetter, isInvLetter] at hwrap

/-- If a nonempty cyclically reduced word represents a proper power `v ^ k` (`k ≥ 2`) in
`FreeGroup (Fin n)`, then it admits a nontrivial cyclic period `0 < d < r.length`. -/
lemma exists_proper_period_of_pow {n : ℕ} {r : Word n} (hne : r ≠ [])
    (hcr : IsCyclicallyReduced r) {v : FreeGroup (Fin n)} {k : ℕ} (hk : 2 ≤ k)
    (hpow : FreeGroup.mk r = v ^ k) :
    ∃ d : ℕ, 0 < d ∧ d < r.length ∧ rotateWord r d = r := by
  let u := FreeGroup.toWord v
  obtain ⟨c, u₀, hu₀_cr, hconj⟩ :=
    decompose_cyclicallyReduced u.length u le_rfl (isFreelyReduced_toWord v)
  have hv_eq : v = FreeGroup.mk c * FreeGroup.mk u₀ * (FreeGroup.mk c)⁻¹ := by
    rw [← FreeGroup.mk_toWord (x := v)]; exact hconj
  have hpow' : FreeGroup.mk r =
      FreeGroup.mk c * FreeGroup.mk (repeatWord u₀ k) * (FreeGroup.mk c)⁻¹ := by
    rw [hpow, hv_eq, freeGroup_mk_repeatWord]
    have hconj_pow : ∀ (x y : FreeGroup (Fin n)) (m : ℕ),
        (x * y * x⁻¹) ^ m = x * y ^ m * x⁻¹ := by
      intro x y m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, pow_succ]; group
    exact hconj_pow _ _ k
  let c' := FreeGroup.toWord (FreeGroup.mk c)
  have hmk_c' : FreeGroup.mk c' = FreeGroup.mk c := FreeGroup.mk_toWord
  have hconj'' : FreeGroup.mk r =
      FreeGroup.mk c' * FreeGroup.mk (repeatWord u₀ k) * (FreeGroup.mk c')⁻¹ := by
    rw [hmk_c']; exact hpow'
  obtain ⟨j, hj⟩ := rotateWord_of_conj_cyclicallyReduced c'.length c' r (repeatWord u₀ k)
    le_rfl (isFreelyReduced_toWord _) hcr (isCyclicallyReduced_repeatWord hu₀_cr k) hconj''
  have hu₀_pos : 0 < u₀.length := by
    by_contra h0
    have hlen : r.length = 0 := by
      rw [hj, rotateWord_length, repeatWord_length]
      have : u₀.length = 0 := by omega
      simp [this]
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hr_len : r.length = k * u₀.length := by
    rw [hj, rotateWord_length, repeatWord_length]
  refine ⟨u₀.length, hu₀_pos, by nlinarith, ?_⟩
  rw [hj, rotateWord_rotateWord]
  have hper : rotateWord (repeatWord u₀ k) u₀.length = repeatWord u₀ k := by
    have hpos : 0 < (repeatWord u₀ k).length := by rw [repeatWord_length]; nlinarith
    apply List.ext_getElem
    · simp only [rotateWord_length]
    · intro i hi1 hi2
      rw [rotateWord_getElem (repeatWord u₀ k) hpos u₀.length i hi1]
      unfold cycAt
      rw [repeatWord_getElem hu₀_pos k _ (Nat.mod_lt _ hpos),
        repeatWord_getElem hu₀_pos k i hi2]
      congr 1
      have hdvd : u₀.length ∣ (repeatWord u₀ k).length :=
        ⟨k, by rw [repeatWord_length, mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_left]
  rw [show j + u₀.length = u₀.length + j by omega, ← rotateWord_rotateWord, hper]

end SignLaw.Proof
end
