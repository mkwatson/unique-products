/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.CycleLinks
import Mathlib.Tactic

/-!
# Block Structure and Cyclic 3-Letter Windows of `commBarrierRels m`

This module analyzes the unified block template
`commWord v m = (v¹ s) (v² s) ⋯ (vᵐ s)` for `v ∈ {commU, wordInv commU}`, establishing:

* exact relator length `blk m = 2 * m * (m + 4)` and exact letter indexing by block;
* basic cyclic rotation and `wordInv` identities;
* the 9-case classification of every 3-letter cyclic window, yielding `IsCyclicallyReduced`,
  exact localization of the `[G0, G0, g1]` and `[g1, g0, g0]` markers, and absence of their
  formal inverses in `wordInv (commWord v m)`.
-/

@[expose] public section

namespace SignLaw.Proof

open Classify Ivanov

/-! ### Section 1: Unified template `commWord` and block coordinates -/

/-- Formal inverse of `commU = [g0, g1, G0, G1]`, namely `[g1, g0, G1, G0]`. -/
def commUInv : Word 2 :=
  wordInv commU

lemma commUInv_eq : commUInv = [g1, g0, G1, G0] := rfl

lemma commU_length : commU.length = 4 := rfl

lemma commUInv_length : commUInv.length = 4 := rfl

lemma commS_length : commS.length = 6 := rfl

/-- Unified block template `∏_{i=1}^m (vⁱ s)` on `Fin 2`. -/
def commWord (v : Word 2) (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ repeatWord v (i + 1) ++ commS

lemma posRelWord_comm_eq (m : ℕ) :
    posRelWord commU commS ((List.range m).map (· + 1)) = commWord commU m := by
  simp [posRelWord, commWord, List.flatMap_map]

lemma negRelWord_comm_eq (m : ℕ) :
    negRelWord commU commS ((List.range m).map (· + 1)) = commWord commUInv m := by
  simp [negRelWord, commWord, commUInv, List.flatMap_map]

lemma commBarrierRels_eq (m : ℕ) :
    commBarrierRels m = [commWord commU m, commWord commUInv m] := by
  simp [commBarrierRels, posRelWord_comm_eq, negRelWord_comm_eq]

/-- Cumulative length `2k(k + 4)` of the first `k` blocks of `commWord v m`. -/
def blk (k : ℕ) : ℕ :=
  2 * k * (k + 4)

lemma blk_zero : blk 0 = 0 := rfl

lemma blk_succ (k : ℕ) : blk (k + 1) = blk k + (4 * (k + 1) + 6) := by
  unfold blk; ring

lemma blk_strictMono : StrictMono blk :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [blk_succ]; omega

lemma blk_pos {k : ℕ} (hk : 1 ≤ k) : 10 ≤ blk k := by
  have h := blk_strictMono.monotone hk
  simpa [blk] using h

lemma commWord_succ (v : Word 2) (m : ℕ) :
    commWord v (m + 1) = commWord v m ++ (repeatWord v (m + 1) ++ commS) := by
  simp [commWord, List.range_succ]

lemma commWord_length {v : Word 2} (hv : v.length = 4) (m : ℕ) :
    (commWord v m).length = blk m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [commWord_succ, List.length_append, ih, List.length_append, repeatWord_length, hv,
      commS_length, blk_succ]
    ring

/-- Starting index of `commS` inside block `b`. -/
def sPos (b : ℕ) : ℕ :=
  blk b + 4 * (b + 1)

/-- Starting index of the `[G0, G0, g1]` marker inside block `b`. -/
def markerPos (b : ℕ) : ℕ :=
  sPos b + 1

/-- Exponent of the `v`-run immediately following block `b`'s `commS` (cyclically). -/
def nextRun (m b : ℕ) : ℕ :=
  if b + 1 < m then b + 2 else 1

/-- Cyclic spacing from `markerPos b` to `markerPos ((b + 1) % m)`. -/
def markerGap (m b : ℕ) : ℕ :=
  4 * nextRun m b + 6

lemma sPos_lt_blk_succ (b : ℕ) : sPos b + 6 = blk (b + 1) := by
  unfold sPos; rw [blk_succ]; omega

lemma markerPos_lt {m b : ℕ} (hb : b < m) : markerPos b < blk m := by
  have h1 : blk (b + 1) ≤ blk m := blk_strictMono.monotone hb
  have h2 := sPos_lt_blk_succ b
  unfold markerPos; omega

lemma nextRun_inj {m b₁ b₂ : ℕ} (h1 : b₁ < m) (h2 : b₂ < m)
    (heq : nextRun m b₁ = nextRun m b₂) : b₁ = b₂ := by
  unfold nextRun at heq
  split_ifs at heq <;> omega

lemma exists_blk_of_lt {m idx : ℕ} (h : idx < blk m) :
    ∃ b < m, blk b ≤ idx ∧ idx < blk (b + 1) := by
  induction m with
  | zero => simp [blk] at h
  | succ m ih =>
    by_cases hlt : idx < blk m
    · obtain ⟨b, hb, h1, h2⟩ := ih hlt
      exact ⟨b, by omega, h1, h2⟩
    · exact ⟨m, by omega, by omega, h⟩

lemma blk_unique {b₁ b₂ idx : ℕ}
    (h1l : blk b₁ ≤ idx) (h1r : idx < blk (b₁ + 1))
    (h2l : blk b₂ ≤ idx) (h2r : idx < blk (b₂ + 1)) : b₁ = b₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blk_strictMono.monotone (show b₁ + 1 ≤ b₂ by omega); omega
  · have := blk_strictMono.monotone (show b₂ + 1 ≤ b₁ by omega); omega

/-! ### Section 2: Indexing of `repeatWord` and `commWord` -/

lemma repeatWord_getElem {n : ℕ} {v : Word n} (hv : 0 < v.length) (k i : ℕ)
    (hi : i < (repeatWord v k).length) :
    (repeatWord v k)[i]'hi = v[i % v.length]'(Nat.mod_lt _ hv) := by
  induction k generalizing i with
  | zero => simp [repeatWord] at hi
  | succ k ih =>
    simp only [repeatWord] at hi ⊢
    by_cases hlt : i < v.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by omega : v.length ≤ i)]
      have hi' : i - v.length < (repeatWord v k).length := by
        rw [List.length_append] at hi; omega
      rw [ih (i - v.length) hi']
      congr 1
      have hsub : i = (i - v.length) + v.length := by omega
      conv_rhs => rw [hsub, Nat.add_mod_right]

lemma commWord_getElem_of_blk_v {v : Word 2} (hv : v.length = 4) {m b idx : ℕ}
    (hb : b < m) (hlo : blk b ≤ idx) (hhi : idx < sPos b) :
    (commWord v m)[idx]'(by
      rw [commWord_length hv]
      have := sPos_lt_blk_succ b
      have : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
      omega) =
      v[(idx - blk b) % 4]'(by rw [hv]; exact Nat.mod_lt _ (by decide)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hbm : b < m
    · have hlt : idx < (commWord v m).length := by
        rw [commWord_length hv]
        have := sPos_lt_blk_succ b
        have : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
        omega
      simp only [commWord_succ]
      rw [List.getElem_append_left hlt]
      exact ih hbm
    · have hbeq : b = m := by omega
      subst hbeq
      simp only [commWord_succ]
      have hge : (commWord v b).length ≤ idx := by rw [commWord_length hv]; exact hlo
      rw [List.getElem_append_right hge]
      simp only [commWord_length hv]
      have hlt_rep : idx - blk b < (repeatWord v (b + 1)).length := by
        rw [repeatWord_length, hv]; unfold sPos at hhi; omega
      rw [List.getElem_append_left hlt_rep, repeatWord_getElem (by omega : 0 < v.length)]
      congr 1
      rw [hv]

lemma commWord_getElem_of_blk_s {v : Word 2} (hv : v.length = 4) {m b idx : ℕ}
    (hb : b < m) (hlo : sPos b ≤ idx) (hhi : idx < blk (b + 1)) :
    (commWord v m)[idx]'(by
      rw [commWord_length hv]
      exact lt_of_lt_of_le hhi (blk_strictMono.monotone hb)) =
      commS[idx - sPos b]'(by rw [commS_length]; have := sPos_lt_blk_succ b; omega) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hbm : b < m
    · have hlt : idx < (commWord v m).length := by
        rw [commWord_length hv]
        exact lt_of_lt_of_le hhi (blk_strictMono.monotone hbm)
      simp only [commWord_succ]
      rw [List.getElem_append_left hlt]
      exact ih hbm
    · have hbeq : b = m := by omega
      subst hbeq
      simp only [commWord_succ]
      have hge : (commWord v b).length ≤ idx := by
        rw [commWord_length hv]; unfold sPos at hlo; omega
      rw [List.getElem_append_right hge]
      simp only [commWord_length hv]
      have hge_rep : (repeatWord v (b + 1)).length ≤ idx - blk b := by
        rw [repeatWord_length, hv]; unfold sPos at hlo; omega
      rw [List.getElem_append_right hge_rep]
      congr 1
      rw [repeatWord_length, hv]
      unfold sPos; omega

/-! ### Section 3: Cyclic indexing, `rotateWord`, and `wordInv` identities -/

/-- Cyclic indexing into a nonempty word. -/
def cycAt {n : ℕ} (w : Word n) (hw : 0 < w.length) (i : ℕ) : Fin n × Bool :=
  w[i % w.length]'(Nat.mod_lt _ hw)

lemma cycAt_mod {n : ℕ} (w : Word n) (hw : 0 < w.length) (i : ℕ) :
    cycAt w hw (i % w.length) = cycAt w hw i := by
  simp [cycAt]

lemma cycAt_add_length {n : ℕ} (w : Word n) (hw : 0 < w.length) (i : ℕ) :
    cycAt w hw (i + w.length) = cycAt w hw i := by
  simp [cycAt, Nat.add_mod_right]

lemma rotateWord_getElem {n : ℕ} (w : Word n) (hw : 0 < w.length) (k i : ℕ)
    (hi : i < (rotateWord w k).length) :
    (rotateWord w k)[i]'hi = cycAt w hw (k + i) := by
  have hne : w.isEmpty = false := by
    cases w with
    | nil => simp at hw
    | cons _ _ => rfl
  have hiw : i < w.length := by rwa [rotateWord_length] at hi
  simp only [rotateWord, hne, Bool.false_eq_true, ↓reduceIte]
  set k' := k % w.length
  have hk' : k' < w.length := Nat.mod_lt _ hw
  by_cases hlt : i < w.length - k'
  · have hlt_drop : i < (w.drop k').length := by simp; omega
    rw [List.getElem_append_left hlt_drop, List.getElem_drop]
    unfold cycAt
    congr 1
    have hmod : (k + i) % w.length = (k' + i) % w.length := by
      simp [k', Nat.add_mod]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  · have hge_drop : (w.drop k').length ≤ i := by simp; omega
    rw [List.getElem_append_right hge_drop, List.getElem_take]
    unfold cycAt
    congr 1
    have hdrop : (w.drop k').length = w.length - k' := List.length_drop
    have hmod : (k + i) % w.length = (k' + i) % w.length := by
      simp [k', Nat.add_mod]
    have hsub : k' + i = (i - (w.length - k')) + w.length := by omega
    rw [hdrop, hmod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma rotateWord_zero {n : ℕ} (w : Word n) : rotateWord w 0 = w := by
  unfold rotateWord
  split_ifs with h
  · exact (List.isEmpty_iff.mp h).symm
  · simp

lemma rotateWord_mod {n : ℕ} (w : Word n) (k : ℕ) :
    rotateWord w (k % w.length) = rotateWord w k := by
  unfold rotateWord
  split_ifs with h
  · rfl
  · simp

lemma rotateWord_rotateWord {n : ℕ} (w : Word n) (k₁ k₂ : ℕ) :
    rotateWord (rotateWord w k₁) k₂ = rotateWord w (k₁ + k₂) := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil; simp [rotateWord]
  · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw
    have hpos1 : 0 < (rotateWord w k₁).length := by rw [rotateWord_length]; exact hpos
    apply List.ext_getElem
    · simp [rotateWord_length]
    · intro i hi1 hi2
      rw [rotateWord_getElem (rotateWord w k₁) hpos1 k₂ i hi1,
        rotateWord_getElem w hpos (k₁ + k₂) i hi2]
      unfold cycAt
      rw [rotateWord_getElem w hpos k₁ ((k₂ + i) % (rotateWord w k₁).length)]
      unfold cycAt
      congr 1
      rw [rotateWord_length, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma rotateWord_inj_of_length_eq {n : ℕ} {w₁ w₂ : Word n} (hlen : w₁.length = w₂.length)
    (k : ℕ) (heq : rotateWord w₁ k = rotateWord w₂ k) : w₁ = w₂ := by
  by_cases hw : w₁.length = 0
  · have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero hw
    have h2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  · have hpos : 0 < w₁.length := Nat.pos_of_ne_zero hw
    let d := w₁.length - k % w₁.length
    have h1 : rotateWord (rotateWord w₁ k) d = w₁ := by
      rw [rotateWord_rotateWord, ← rotateWord_mod]
      have hadd : (k + d) % w₁.length = 0 := by
        rw [Nat.add_mod]
        have hk : k % w₁.length < w₁.length := Nat.mod_lt _ hpos
        by_cases hk0 : k % w₁.length = 0
        · simp [d, hk0]
        · have hd : d % w₁.length = w₁.length - k % w₁.length := Nat.mod_eq_of_lt (by omega)
          rw [hd, show k % w₁.length + (w₁.length - k % w₁.length) = w₁.length by omega,
            Nat.mod_self]
      rw [hadd, rotateWord_zero]
    have h2 : rotateWord (rotateWord w₂ k) d = w₂ := by
      rw [rotateWord_rotateWord, ← rotateWord_mod, ← hlen]
      have hadd : (k + d) % w₁.length = 0 := by
        rw [Nat.add_mod]
        have hk : k % w₁.length < w₁.length := Nat.mod_lt _ hpos
        by_cases hk0 : k % w₁.length = 0
        · simp [d, hk0]
        · have hd : d % w₁.length = w₁.length - k % w₁.length := Nat.mod_eq_of_lt (by omega)
          rw [hd, show k % w₁.length + (w₁.length - k % w₁.length) = w₁.length by omega,
            Nat.mod_self]
      rw [hadd, rotateWord_zero]
    rw [← h1, ← h2, heq]

lemma wordInv_length {n : ℕ} (w : Word n) : (wordInv w).length = w.length := by
  simp [wordInv]

lemma wordInv_append {n : ℕ} (u v : Word n) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  simp [wordInv]

lemma wordInv_involutive {n : ℕ} (w : Word n) : wordInv (wordInv w) = w := by
  simp [wordInv, List.map_reverse, List.map_map, Function.comp_def]

lemma wordInv_getElem {n : ℕ} (w : Word n) (i : ℕ) (hi : i < (wordInv w).length) :
    (wordInv w)[i]'hi =
      invLetter (w[w.length - 1 - i]'(by rw [wordInv_length] at hi; omega)) := by
  have hiw : i < w.length := by rwa [wordInv_length] at hi
  simp only [wordInv]
  rw [List.getElem_reverse, List.getElem_map]
  simp [invLetter]

lemma wordInv_rotateWord {n : ℕ} (w : Word n) (k : ℕ) :
    wordInv (rotateWord w k) = rotateWord (wordInv w) (w.length - k % w.length) := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil; simp [wordInv, rotateWord]
  · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw
    have hne : w.isEmpty = false := by
      cases w with
      | nil => simp at hpos
      | cons _ _ => rfl
    have hne_inv : (wordInv w).isEmpty = false := by
      cases h : wordInv w with
      | nil =>
        have : (wordInv w).length = 0 := by simp [h]
        rw [wordInv_length] at this; omega
      | cons _ _ => rfl
    set k' := k % w.length
    have hk' : k' < w.length := Nat.mod_lt _ hpos
    have hsplit : w = w.take k' ++ w.drop k' := (List.take_append_drop k' w).symm
    have hinv_split : wordInv w = wordInv (w.drop k') ++ wordInv (w.take k') := by
      conv_lhs => rw [hsplit]
      exact wordInv_append _ _
    have hrot_lhs : rotateWord w k = w.drop k' ++ w.take k' := by
      simp [rotateWord, hne, k']
    rw [hrot_lhs, wordInv_append]
    by_cases hk0 : k' = 0
    · simp only [hk0, List.drop_zero, List.take_zero, Nat.sub_zero]
      have hnil : wordInv ([] : Word n) = [] := rfl
      rw [hnil, List.nil_append, ← rotateWord_mod, wordInv_length, Nat.mod_self, rotateWord_zero]
    · have hd_lt : w.length - k' < (wordInv w).length := by rw [wordInv_length]; omega
      simp only [rotateWord, hne_inv, Bool.false_eq_true, ↓reduceIte, wordInv_length,
        Nat.mod_eq_of_lt (show w.length - k' < w.length by omega)]
      have hlen_drop : (wordInv (w.drop k')).length = w.length - k' := by
        rw [wordInv_length, List.length_drop]
      rw [hinv_split, List.drop_append_of_le_length (le_of_eq hlen_drop.symm),
        List.drop_of_length_le (le_of_eq hlen_drop), List.nil_append,
        List.take_append_of_le_length (le_of_eq hlen_drop.symm),
        List.take_of_length_le (le_of_eq hlen_drop)]

lemma prefix_wordInv_rotateWord {n : ℕ} {p r : Word n} (hp : p <+: r) :
    wordInv p <+: rotateWord (wordInv r) (r.length - p.length) := by
  rcases hp with ⟨q, rfl⟩
  have hlen : (p ++ q).length - p.length = q.length := by simp
  rw [hlen, wordInv_append]
  by_cases hq : q.length = 0
  · have hqnil : q = [] := List.eq_nil_of_length_eq_zero hq
    subst hqnil
    simp [wordInv, rotateWord_zero]
  · have hne : (wordInv q ++ wordInv p).isEmpty = false := by
      cases h : wordInv q with
      | nil =>
        have : (wordInv q).length = 0 := by simp [h]
        rw [wordInv_length] at this; omega
      | cons _ _ => simp
    have hlt : q.length < (wordInv q ++ wordInv p).length ∨ p = [] := by
      by_cases hp0 : p = []
      · exact Or.inr hp0
      · left
        rw [List.length_append, wordInv_length, wordInv_length]
        have : 0 < p.length := List.length_pos_iff.mpr hp0
        omega
    rcases hlt with hlt | rfl
    · simp only [rotateWord, hne, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      have hlen_q : (wordInv q).length = q.length := wordInv_length q
      rw [List.drop_append_of_le_length (le_of_eq hlen_q.symm),
        List.drop_of_length_le (le_of_eq hlen_q), List.nil_append]
      exact ⟨(wordInv q ++ wordInv p).take q.length, rfl⟩
    · simp [wordInv]

/-! ### Section 4: 9-case 3-letter cyclic window classification -/

private lemma commWord_cycAt_v {v : Word 2} (hv : v.length = 4) {m b off : ℕ}
    (hb : b < m) (hoff : off < 4 * (b + 1)) :
    cycAt (commWord v m) (by rw [commWord_length hv]; have := blk_pos (by omega : 1 ≤ m); omega)
      (blk b + off) = v[off % 4]'(by rw [hv]; exact Nat.mod_lt _ (by decide)) := by
  have hlt : blk b + off < blk m := by
    have h1 := sPos_lt_blk_succ b
    have h2 : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
    unfold sPos at h1; omega
  unfold cycAt
  simp only [commWord_length hv, Nat.mod_eq_of_lt hlt]
  have h := commWord_getElem_of_blk_v hv hb (idx := blk b + off) (by omega) (by unfold sPos; omega)
  simpa using h

private lemma commWord_cycAt_s {v : Word 2} (hv : v.length = 4) {m b j : ℕ}
    (hb : b < m) (hj : j < 6) :
    cycAt (commWord v m) (by rw [commWord_length hv]; have := blk_pos (by omega : 1 ≤ m); omega)
      (sPos b + j) = commS[j]'(by rw [commS_length]; exact hj) := by
  have hlt : sPos b + j < blk m := by
    have h1 := sPos_lt_blk_succ b
    have h2 : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
    omega
  unfold cycAt
  simp only [commWord_length hv, Nat.mod_eq_of_lt hlt]
  have h := commWord_getElem_of_blk_s hv hb (idx := sPos b + j) (by omega)
    (by have := sPos_lt_blk_succ b; omega)
  simpa using h

private lemma commWord_cycAt_next_v {v : Word 2} (hv : v.length = 4) {m b j : ℕ}
    (hb : b < m) (hj : j < 4) :
    cycAt (commWord v m) (by rw [commWord_length hv]; have := blk_pos (by omega : 1 ≤ m); omega)
      (blk (b + 1) + j) = v[j]'(by rw [hv]; exact hj) := by
  by_cases hbm : b + 1 < m
  · have h := commWord_cycAt_v hv hbm (show j < 4 * (b + 1 + 1) by omega)
    simpa [Nat.mod_eq_of_lt hj] using h
  · have hbeq : b + 1 = m := by omega
    have hlen : (commWord v m).length = blk m := commWord_length hv m
    have hmod : (blk (b + 1) + j) % (commWord v m).length = j := by
      rw [hlen, hbeq, Nat.add_mod_left]
      have hpos_m := blk_pos (by omega : 1 ≤ m)
      exact Nat.mod_eq_of_lt (by omega)
    have hW : 0 < (commWord v m).length := by
      rw [hlen]; have := blk_pos (by omega : 1 ≤ m); omega
    have h0 := commWord_cycAt_v hv (show 0 < m by omega) (show j < 4 * (0 + 1) by omega)
    have h0' : cycAt (commWord v m) hW (blk (b + 1) + j) = cycAt (commWord v m) hW (blk 0 + j) := by
      unfold cycAt
      congr 1
      rw [hmod, blk_zero, zero_add, hlen,
        Nat.mod_eq_of_lt (by have := blk_pos (by omega : 1 ≤ m); omega)]
    rw [h0', h0]
    simp [Nat.mod_eq_of_lt hj]

/-- 9-case classification of every 3-letter cyclic window in `commWord v m`. -/
lemma commWord_triple_cases {v : Word 2} (hv : v.length = 4) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    let W := commWord v m
    let hW : 0 < W.length := by rw [commWord_length hv]; have := blk_pos hm; omega
    let t := (cycAt W hW i, cycAt W hW (i + 1), cycAt W hW (i + 2))
    ∃ b < m, blk b ≤ i % blk m ∧ i % blk m < blk (b + 1) ∧
      ((∃ (r : ℕ) (hr : r < 4), i % blk m + 2 < sPos b ∧
          t = (v[r]'(by rw [hv]; exact hr),
               v[(r + 1) % 4]'(by rw [hv]; exact Nat.mod_lt _ (by decide)),
               v[(r + 2) % 4]'(by rw [hv]; exact Nat.mod_lt _ (by decide)))) ∨
       (i % blk m + 2 = sPos b ∧ t = (v[2]'(by omega), v[3]'(by omega), commS[0])) ∨
       (i % blk m + 1 = sPos b ∧ t = (v[3]'(by omega), commS[0], commS[1])) ∨
       (i % blk m = sPos b ∧ t = (commS[0], commS[1], commS[2])) ∨
       (i % blk m = markerPos b ∧ t = (commS[1], commS[2], commS[3])) ∨
       (i % blk m = sPos b + 2 ∧ t = (commS[2], commS[3], commS[4])) ∨
       (i % blk m = markerPos b + 2 ∧ t = (commS[3], commS[4], commS[5])) ∨
       (i % blk m = sPos b + 4 ∧ t = (commS[4], commS[5], v[0]'(by omega))) ∨
       (i % blk m = sPos b + 5 ∧ t = (commS[5], v[0]'(by omega), v[1]'(by omega)))) := by
  intro W hW t
  have hlen : W.length = blk m := commWord_length hv m
  set idx := i % blk m
  have hidx_lt : idx < blk m := Nat.mod_lt i (by have := blk_pos hm; omega)
  obtain ⟨b, hb, hlo, hhi⟩ := exists_blk_of_lt hidx_lt
  refine ⟨b, hb, hlo, hhi, ?_⟩
  have hshift : ∀ d : ℕ, cycAt W hW (i + d) = cycAt W hW (idx + d) := fun d ↦ by
    unfold cycAt
    congr 1
    rw [hlen]
    simp [idx, Nat.add_mod]
  have ht0 : cycAt W hW i = cycAt W hW idx := by simpa using hshift 0
  have ht1 : cycAt W hW (i + 1) = cycAt W hW (idx + 1) := hshift 1
  have ht2 : cycAt W hW (i + 2) = cycAt W hW (idx + 2) := hshift 2
  have hs_end := sPos_lt_blk_succ b
  set off := idx - blk b
  have hidx_eq : idx = blk b + off := by omega
  by_cases h1 : idx + 2 < sPos b
  · left
    refine ⟨off % 4, Nat.mod_lt _ (by decide), h1, ?_⟩
    have ho0 : off < 4 * (b + 1) := by unfold sPos at h1; omega
    have ho1 : off + 1 < 4 * (b + 1) := by unfold sPos at h1; omega
    have ho2 : off + 2 < 4 * (b + 1) := by unfold sPos at h1; omega
    have e0 := commWord_cycAt_v hv hb ho0
    have e1 := commWord_cycAt_v hv hb ho1
    have e2 := commWord_cycAt_v hv hb ho2
    dsimp [t]; rw [ht0, ht1, ht2, hidx_eq]
    have hm1 : (off + 1) % 4 = (off % 4 + 1) % 4 := by omega
    have hm2 : (off + 2) % 4 = (off % 4 + 2) % 4 := by omega
    simp only [Nat.add_assoc]
    rw [e0, e1, e2]
    simp only [hm1, hm2]
  · by_cases h2 : idx + 2 = sPos b
    · right; left; refine ⟨h2, ?_⟩
      have ho0 : off = 4 * (b + 1) - 2 := by unfold sPos at h2; omega
      have e0 := commWord_cycAt_v hv hb (show off < 4 * (b + 1) by omega)
      have e1 := commWord_cycAt_v hv hb (show off + 1 < 4 * (b + 1) by omega)
      have e2 := commWord_cycAt_s hv hb (show 0 < 6 by decide)
      dsimp [t]; rw [ht0, ht1, ht2]
      rw [show idx = blk b + off by omega, show blk b + off + 1 = blk b + (off + 1) by omega,
        show blk b + off + 2 = sPos b + 0 by omega, e0, e1, e2]
      have hm0 : off % 4 = 2 := by omega
      have hm1 : (off + 1) % 4 = 3 := by omega
      simp [hm0, hm1]
    · by_cases h3 : idx + 1 = sPos b
      · right; right; left; refine ⟨h3, ?_⟩
        have ho0 : off = 4 * (b + 1) - 1 := by unfold sPos at h3; omega
        have e0 := commWord_cycAt_v hv hb (show off < 4 * (b + 1) by omega)
        have e1 := commWord_cycAt_s hv hb (show 0 < 6 by decide)
        have e2 := commWord_cycAt_s hv hb (show 1 < 6 by decide)
        dsimp [t]; rw [ht0, ht1, ht2]
        rw [show idx = blk b + off by omega, show blk b + off + 1 = sPos b + 0 by omega,
          show blk b + off + 2 = sPos b + 1 by omega, e0, e1, e2]
        have hm0 : off % 4 = 3 := by omega
        simp [hm0]
      · by_cases h4 : idx = sPos b
        · right; right; right; left; refine ⟨h4, ?_⟩
          have e0 := commWord_cycAt_s hv hb (show 0 < 6 by decide)
          have e1 := commWord_cycAt_s hv hb (show 1 < 6 by decide)
          have e2 := commWord_cycAt_s hv hb (show 2 < 6 by decide)
          dsimp [t]; rw [ht0, ht1, ht2, h4]
          simpa using Prod.mk.injEq .. |>.mpr ⟨e0, Prod.mk.injEq .. |>.mpr ⟨e1, e2⟩⟩
        · by_cases h5 : idx = markerPos b
          · right; right; right; right; left; refine ⟨h5, ?_⟩
            have e0 := commWord_cycAt_s hv hb (show 1 < 6 by decide)
            have e1 := commWord_cycAt_s hv hb (show 2 < 6 by decide)
            have e2 := commWord_cycAt_s hv hb (show 3 < 6 by decide)
            dsimp [t]; rw [ht0, ht1, ht2, h5]
            unfold markerPos
            rw [show sPos b + 1 + 1 = sPos b + 2 by omega,
              show sPos b + 1 + 2 = sPos b + 3 by omega, e0, e1, e2]
          · by_cases h6 : idx = sPos b + 2
            · right; right; right; right; right; left; refine ⟨h6, ?_⟩
              have e0 := commWord_cycAt_s hv hb (show 2 < 6 by decide)
              have e1 := commWord_cycAt_s hv hb (show 3 < 6 by decide)
              have e2 := commWord_cycAt_s hv hb (show 4 < 6 by decide)
              dsimp [t]; rw [ht0, ht1, ht2, h6]
              rw [show sPos b + 2 + 1 = sPos b + 3 by omega,
                show sPos b + 2 + 2 = sPos b + 4 by omega, e0, e1, e2]
            · by_cases h7 : idx = markerPos b + 2
              · right; right; right; right; right; right; left; refine ⟨h7, ?_⟩
                have e0 := commWord_cycAt_s hv hb (show 3 < 6 by decide)
                have e1 := commWord_cycAt_s hv hb (show 4 < 6 by decide)
                have e2 := commWord_cycAt_s hv hb (show 5 < 6 by decide)
                dsimp [t]; rw [ht0, ht1, ht2, h7]
                unfold markerPos
                rw [show sPos b + 1 + 2 = sPos b + 3 by omega,
                  show sPos b + 3 + 1 = sPos b + 4 by omega,
                  show sPos b + 3 + 2 = sPos b + 5 by omega, e0, e1, e2]
              · by_cases h8 : idx = sPos b + 4
                · right; right; right; right; right; right; right; left; refine ⟨h8, ?_⟩
                  have e0 := commWord_cycAt_s hv hb (show 4 < 6 by decide)
                  have e1 := commWord_cycAt_s hv hb (show 5 < 6 by decide)
                  have e2 := commWord_cycAt_next_v hv hb (show 0 < 4 by decide)
                  dsimp [t]; rw [ht0, ht1, ht2, h8]
                  rw [show sPos b + 4 + 1 = sPos b + 5 by omega,
                    show sPos b + 4 + 2 = blk (b + 1) + 0 by omega, e0, e1, e2]
                · right; right; right; right; right; right; right; right
                  have h9 : idx = sPos b + 5 := by unfold markerPos at h5 h7; omega
                  refine ⟨h9, ?_⟩
                  have e0 := commWord_cycAt_s hv hb (show 5 < 6 by decide)
                  have e1 := commWord_cycAt_next_v hv hb (show 0 < 4 by decide)
                  have e2 := commWord_cycAt_next_v hv hb (show 1 < 4 by decide)
                  dsimp [t]; rw [ht0, ht1, ht2, h9]
                  rw [show sPos b + 5 + 1 = blk (b + 1) + 0 by omega,
                    show sPos b + 5 + 2 = blk (b + 1) + 1 by omega, e0, e1, e2]

/-! ### Section 5: Corollaries for `commU` and `commUInv` -/

/-- `commWord v m` is cyclically reduced for `v ∈ {commU, commUInv}` and all `m ≥ 1`. -/
lemma commWord_isCyclicallyReduced {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m : ℕ} (hm : 1 ≤ m) :
    IsCyclicallyReduced (commWord v m) := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  intro i hi
  have hW : 0 < (commWord v m).length := by rw [commWord_length hv4]; have := blk_pos hm; omega
  have heq0 : (commWord v m)[i]'hi = cycAt (commWord v m) hW i := by
    simp [cycAt, Nat.mod_eq_of_lt hi]
  have heq1 : (commWord v m)[(i + 1) % (commWord v m).length]'(Nat.mod_lt _ hW) =
      cycAt (commWord v m) hW (i + 1) := rfl
  rw [heq0, heq1]
  obtain ⟨b, -, -, -, hcases⟩ := commWord_triple_cases hv4 hm i
  rcases hv with rfl | rfl
  · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
      ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
    · have h0 := congrArg Prod.fst ht
      have h1 := congrArg (fun x ↦ x.2.1) ht
      dsimp only at h0 h1; rw [h0, h1]
      interval_cases r <;> simp [commU, isInvLetter, g0, g1, G0, G1]
    all_goals
      have h0 := congrArg Prod.fst ht
      have h1 := congrArg (fun x ↦ x.2.1) ht
      dsimp only at h0 h1; rw [h0, h1]
      simp [commU, commS, isInvLetter, g0, g1, G0, G1]
  · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
      ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
    · have h0 := congrArg Prod.fst ht
      have h1 := congrArg (fun x ↦ x.2.1) ht
      dsimp only at h0 h1; rw [h0, h1]
      interval_cases r <;> simp [commUInv, commU, wordInv, isInvLetter, g0, g1, G0, G1]
    all_goals
      have h0 := congrArg Prod.fst ht
      have h1 := congrArg (fun x ↦ x.2.1) ht
      dsimp only at h0 h1; rw [h0, h1]
      simp [commUInv, commU, commS, wordInv, isInvLetter, g0, g1, G0, G1]

/-- Exact localization of `[G0, G0, g1]` in `commWord v m` (`v ∈ {commU, commUInv}`,
`m ≥ 1`). -/
lemma commWord_isMarker_iff {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    let hW : 0 < (commWord v m).length := by
      rw [commWord_length (by rcases hv with rfl | rfl <;> rfl)]
      have := blk_pos hm; omega
    (cycAt (commWord v m) hW i = G0 ∧
     cycAt (commWord v m) hW (i + 1) = G0 ∧
     cycAt (commWord v m) hW (i + 2) = g1) ↔
      ∃ b < m, i % blk m = markerPos b := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  intro hW
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨b, hb, -, -, hcases⟩ := commWord_triple_cases hv4 hm i
    rcases hv with rfl | rfl
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨hpos, -⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commU, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · exact ⟨b, hb, hpos⟩
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨hpos, -⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commUInv, commU, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · exact ⟨b, hb, hpos⟩
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
  · rintro ⟨b, hb, hpos⟩
    have hshift : ∀ d : ℕ, cycAt (commWord v m) hW (i + d) =
        cycAt (commWord v m) hW (markerPos b + d) := fun d ↦ by
      unfold cycAt
      congr 1
      rw [commWord_length hv4]
      simp [Nat.add_mod, hpos]
    have e0 := commWord_cycAt_s hv4 hb (show 1 < 6 by decide)
    have e1 := commWord_cycAt_s hv4 hb (show 2 < 6 by decide)
    have e2 := commWord_cycAt_s hv4 hb (show 3 < 6 by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [show i = i + 0 by omega, hshift 0]; simpa [markerPos, commS] using e0
    · rw [hshift 1]; simpa [markerPos, Nat.add_assoc, commS] using e1
    · rw [hshift 2]; simpa [markerPos, Nat.add_assoc, commS] using e2

/-- Exact localization of `[g1, g0, g0]` in `commWord v m` (`v ∈ {commU, commUInv}`,
`m ≥ 1`). -/
lemma commWord_isBaa_iff {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    let hW : 0 < (commWord v m).length := by
      rw [commWord_length (by rcases hv with rfl | rfl <;> rfl)]
      have := blk_pos hm; omega
    (cycAt (commWord v m) hW i = g1 ∧
     cycAt (commWord v m) hW (i + 1) = g0 ∧
     cycAt (commWord v m) hW (i + 2) = g0) ↔
      ∃ b < m, i % blk m = markerPos b + 2 := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  intro hW
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨b, hb, -, -, hcases⟩ := commWord_triple_cases hv4 hm i
    rcases hv with rfl | rfl
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨hpos, -⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commU, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · exact ⟨b, hb, hpos⟩
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commU, commS, g0, g1, G0, G1] at ht
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨hpos, -⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commUInv, commU, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht; simp [commS, g0, g1, G0, G1] at ht
      · exact ⟨b, hb, hpos⟩
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
      · rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
  · rintro ⟨b, hb, hpos⟩
    have hmp2_lt : markerPos b + 2 < blk m := by
      have h1 := sPos_lt_blk_succ b
      have h2 : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
      unfold markerPos; omega
    have hshift : ∀ d : ℕ, cycAt (commWord v m) hW (i + d) =
        cycAt (commWord v m) hW (sPos b + (3 + d)) := fun d ↦ by
      unfold cycAt
      congr 1
      rw [commWord_length hv4]
      rw [Nat.add_mod, hpos, ← Nat.mod_eq_of_lt hmp2_lt, ← Nat.add_mod]
      congr 1; unfold markerPos; omega
    have e0 := commWord_cycAt_s hv4 hb (show 3 < 6 by decide)
    have e1 := commWord_cycAt_s hv4 hb (show 4 < 6 by decide)
    have e2 := commWord_cycAt_s hv4 hb (show 5 < 6 by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [show i = i + 0 by omega, hshift 0]; simpa [commS] using e0
    · rw [hshift 1]; simpa [commS] using e1
    · rw [hshift 2]; simpa [commS] using e2

/-- Neither `[G1, g0, g0]` nor `[G0, G0, G1]` occurs as a cyclic 3-letter window in
`commWord v m` (`v ∈ {commU, commUInv}`, `m ≥ 1`). -/
lemma commWord_no_inv_markers {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    let hW : 0 < (commWord v m).length := by
      rw [commWord_length (by rcases hv with rfl | rfl <;> rfl)]
      have := blk_pos hm; omega
    ¬ (cycAt (commWord v m) hW i = G1 ∧
       cycAt (commWord v m) hW (i + 1) = g0 ∧
       cycAt (commWord v m) hW (i + 2) = g0) ∧
    ¬ (cycAt (commWord v m) hW i = G0 ∧
       cycAt (commWord v m) hW (i + 1) = G0 ∧
       cycAt (commWord v m) hW (i + 2) = G1) := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  intro hW
  obtain ⟨b, -, -, -, hcases⟩ := commWord_triple_cases hv4 hm i
  constructor <;> rintro ⟨h0, h1, h2⟩
  · rcases hv with rfl | rfl
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commU, g0, g1, G0, G1] at ht
      all_goals
        rw [h0, h1, h2] at ht
        simp [commU, commS, g0, g1, G0, G1] at ht
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commUInv, commU, wordInv, g0, g1, G0, G1] at ht
      all_goals
        rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht
  · rcases hv with rfl | rfl
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commU, g0, g1, G0, G1] at ht
      all_goals
        rw [h0, h1, h2] at ht
        simp [commU, commS, g0, g1, G0, G1] at ht
    · rcases hcases with ⟨r, hr, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
      · rw [h0, h1, h2] at ht
        interval_cases r <;> simp [commUInv, commU, wordInv, g0, g1, G0, G1] at ht
      all_goals
        rw [h0, h1, h2] at ht
        simp [commUInv, commU, commS, wordInv, g0, g1, G0, G1] at ht

/-- Neither `[G0, G0, g1]` nor `[g1, g0, g0]` occurs as a cyclic 3-letter window in
`wordInv (commWord v m)` (`v ∈ {commU, commUInv}`, `m ≥ 1`). -/
lemma wordInv_commWord_no_markers {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    let W := commWord v m
    let hI : 0 < (wordInv W).length := by
      rw [wordInv_length, commWord_length (by rcases hv with rfl | rfl <;> rfl)]
      have := blk_pos hm; omega
    ¬ (cycAt (wordInv W) hI i = G0 ∧
       cycAt (wordInv W) hI (i + 1) = G0 ∧
       cycAt (wordInv W) hI (i + 2) = g1) ∧
    ¬ (cycAt (wordInv W) hI i = g1 ∧
       cycAt (wordInv W) hI (i + 1) = g0 ∧
       cycAt (wordInv W) hI (i + 2) = g0) := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  intro W hI
  have hW : 0 < W.length := by rw [← wordInv_length]; exact hI
  have hL : W.length = blk m := commWord_length hv4 m
  have hpos_m : 10 ≤ W.length := by rw [hL]; exact blk_pos hm
  have hrel : ∀ t : ℕ, cycAt (wordInv W) hI t =
      invLetter (cycAt W hW (W.length - 1 - t % W.length)) := fun t ↦ by
    unfold cycAt
    rw [wordInv_getElem]
    congr 2
    simp only [wordInv_length]
    exact (Nat.mod_eq_of_lt (by omega : W.length - 1 - t % W.length < W.length)).symm
  -- Map 3 consecutive positions i, i+1, i+2 in wordInv W to j+2, j+1, j in W
  set r := i % W.length
  have hr : r < W.length := Nat.mod_lt _ hW
  let j := (W.length + W.length - 3 - r) % W.length
  have hj0 : (W.length - 1 - i % W.length) % W.length = (j + 2) % W.length := by
    dsimp [j, r]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : W.length + W.length - 3 - i % W.length + 2 = W.length + (W.length - 1 - i % W.length) :=
      by omega
    rw [this, Nat.add_mod_left]
  have hj1 : (W.length - 1 - (i + 1) % W.length) % W.length = (j + 1) % W.length := by
    dsimp [j, r]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases hlt : i % W.length + 1 < W.length
    · have hmod1 : (i + 1) % W.length = i % W.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < W.length), Nat.mod_eq_of_lt hlt]
      rw [hmod1]
      have : W.length + W.length - 3 - i % W.length + 1 =
          W.length + (W.length - 1 - (i % W.length + 1)) := by omega
      rw [this, Nat.add_mod_left]
    · have heq : i % W.length + 1 = W.length := by omega
      have hmod1 : (i + 1) % W.length = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < W.length), heq, Nat.mod_self]
      rw [hmod1]
      have : W.length + W.length - 3 - i % W.length + 1 = W.length - 1 := by omega
      rw [this, Nat.sub_zero]
  have hj2 : (W.length - 1 - (i + 2) % W.length) % W.length = j % W.length := by
    dsimp [j, r]
    conv_rhs => rw [Nat.mod_mod]
    by_cases hlt : i % W.length + 2 < W.length
    · have hmod2 : (i + 2) % W.length = i % W.length + 2 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < W.length), Nat.mod_eq_of_lt hlt]
      rw [hmod2]
      have : W.length + W.length - 3 - i % W.length =
          W.length + (W.length - 1 - (i % W.length + 2)) := by omega
      rw [this, Nat.add_mod_left]
    · by_cases h1 : i % W.length + 1 = W.length
      · have hmod2 : (i + 2) % W.length = 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < W.length),
            show i % W.length + 2 = W.length + 1 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod2]
        have : W.length + W.length - 3 - i % W.length = W.length - 2 := by omega
        rw [this, show W.length - 1 - 1 = W.length - 2 by omega]
      · have h2 : i % W.length + 2 = W.length := by omega
        have hmod2 : (i + 2) % W.length = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < W.length), h2, Nat.mod_self]
        rw [hmod2]
        have : W.length + W.length - 3 - i % W.length = W.length - 1 := by omega
        rw [this, Nat.sub_zero]
  have hinv0 : cycAt (wordInv W) hI i = invLetter (cycAt W hW (j + 2)) := by
    rw [hrel i]; unfold cycAt; simp [hj0]
  have hinv1 : cycAt (wordInv W) hI (i + 1) = invLetter (cycAt W hW (j + 1)) := by
    rw [hrel (i + 1)]; unfold cycAt; simp [hj1]
  have hinv2 : cycAt (wordInv W) hI (i + 2) = invLetter (cycAt W hW j) := by
    rw [hrel (i + 2)]; unfold cycAt; simp [hj2]
  have hno := commWord_no_inv_markers hv hm j
  constructor
  · rintro ⟨a0, a1, a2⟩
    rw [hinv0] at a0; rw [hinv1] at a1; rw [hinv2] at a2
    exact hno.1 ⟨invLetter_eq_iff.mp a2, invLetter_eq_iff.mp a1, invLetter_eq_iff.mp a0⟩
  · rintro ⟨a0, a1, a2⟩
    rw [hinv0] at a0; rw [hinv1] at a1; rw [hinv2] at a2
    exact hno.2 ⟨invLetter_eq_iff.mp a2, invLetter_eq_iff.mp a1, invLetter_eq_iff.mp a0⟩

end SignLaw.Proof
end
