/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.T4UP.StarGraph
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Small Cancellation, Piece Bound, and `NoProperPower` for `posT4Rels m`

This module proves `posT4Rels_smallCancellation_and_t4` uniformly for all `m ≥ 3` (and positivity
and `T(4)` for all `m ≥ 1`), together with reusable cyclic-word and `NoProperPower` infrastructure
used again by `T4UP.CommFamily`.
-/

public section

namespace T4UP.Proof

open Classify Ivanov SignLaw

/-! ### Part 1: General cyclic rotation and `wordInv` helpers -/

lemma rotateWord_length {n : ℕ} (w : Word n) (k : ℕ) :
    (rotateWord w k).length = w.length := by
  unfold rotateWord
  split_ifs with h
  · rw [List.isEmpty_iff] at h
    simp [h]
  · simp only [List.length_append, List.length_drop, List.length_take]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil (by simpa [List.isEmpty_iff] using h)
    have hlt : k % w.length < w.length := Nat.mod_lt k hpos
    omega

lemma rotateWord_getElem {n : ℕ} (w : Word n) (k i : ℕ)
    (hi : i < (rotateWord w k).length) :
    (rotateWord w k)[i]'hi =
      w[(k + i) % w.length]'(Nat.mod_lt _ (by
        have := rotateWord_length w k; omega)) := by
  have hlen : (rotateWord w k).length = w.length := rotateWord_length w k
  have hpos : 0 < w.length := by omega
  have hne : w.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨w[0]'(by omega), List.getElem_mem _⟩
  have hmod_lt : k % w.length < w.length := Nat.mod_lt k hpos
  have hrot : rotateWord w k = w.drop (k % w.length) ++ w.take (k % w.length) := by
    simp [rotateWord, hne]
  have hdrop_len : (w.drop (k % w.length)).length = w.length - k % w.length := List.length_drop
  by_cases hlt : i < w.length - k % w.length
  · have h1 : (rotateWord w k)[i]'hi = (w.drop (k % w.length))[i]'(by omega) := by
      simp only [hrot]
      exact List.getElem_append_left (by omega)
    rw [h1, List.getElem_drop]
    congr 1
    have hsum : k % w.length + i < w.length := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : i < w.length), Nat.mod_eq_of_lt hsum]
  · have h1 : (rotateWord w k)[i]'hi =
        (w.take (k % w.length))[i - (w.length - k % w.length)]'(by
          rw [List.length_take]; omega) := by
      simp only [hrot]
      rw [List.getElem_append_right (by omega)]
      simp [hdrop_len]
    rw [h1, List.getElem_take]
    congr 1
    have hge : w.length ≤ k % w.length + i := by omega
    have hlt2 : k % w.length + i < 2 * w.length := by omega
    have hlt_sub : k % w.length + i - w.length < w.length := by omega
    have hmod_eq : (k % w.length + i) % w.length = k % w.length + i - w.length := by
      have hsub : k % w.length + i = (k % w.length + i - w.length) + w.length := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
    have hlt_i : i < w.length := by rw [← hlen]; exact hi
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt_i, hmod_eq]
    omega

lemma rotateWord_zero {n : ℕ} (w : Word n) : rotateWord w 0 = w := by
  apply List.ext_getElem (rotateWord_length w 0)
  intro i hi _
  rw [rotateWord_getElem]
  have hlen : i < w.length := by rw [← rotateWord_length w 0]; exact hi
  simp [Nat.mod_eq_of_lt hlen]

lemma rotateWord_rotateWord {n : ℕ} (w : Word n) (k₁ k₂ : ℕ) :
    rotateWord (rotateWord w k₁) k₂ = rotateWord w (k₁ + k₂) := by
  apply List.ext_getElem
  · simp [rotateWord_length]
  · intro i hi₁ hi₂
    rw [rotateWord_getElem, rotateWord_getElem, rotateWord_getElem]
    congr 1
    rw [rotateWord_length]
    have h1 : (k₁ + (k₂ + i) % w.length) % w.length = (k₁ + (k₂ + i)) % w.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, Nat.add_assoc]

lemma rotateWord_mod {n : ℕ} (w : Word n) (k : ℕ) :
    rotateWord w (k % w.length) = rotateWord w k := by
  unfold rotateWord
  split_ifs with h
  · rfl
  · simp

lemma rotateWord_length_self {n : ℕ} (w : Word n) :
    rotateWord w w.length = w := by
  rw [← rotateWord_mod, Nat.mod_self, rotateWord_zero]

lemma rotateWord_cancel_left {n : ℕ} {w₁ w₂ : Word n} (k : ℕ)
    (hlen : w₁.length = w₂.length)
    (h : rotateWord w₁ k = rotateWord w₂ k) : w₁ = w₂ := by
  by_cases h0 : w₁.length = 0
  · have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero h0
    have h2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  · have hpos : 0 < w₁.length := by omega
    let j := w₁.length - k % w₁.length
    have hrot := congrArg (fun u ↦ rotateWord u j) h
    rw [rotateWord_rotateWord, rotateWord_rotateWord] at hrot
    have hsum1 : (k + j) % w₁.length = 0 := by
      have h1 : k % w₁.length + j = w₁.length := Nat.add_sub_of_le (Nat.mod_lt k hpos).le
      have h2 : (k + j) % w₁.length = (k % w₁.length + j) % w₁.length := by
        rw [Nat.add_mod, ← Nat.mod_mod k w₁.length, ← Nat.add_mod, Nat.mod_mod]
      rw [h2, h1, Nat.mod_self]
    have h1 : rotateWord w₁ (k + j) = w₁ := by rw [← rotateWord_mod, hsum1, rotateWord_zero]
    have h2 : rotateWord w₂ (k + j) = w₂ := by
      rw [← rotateWord_mod, ← hlen, hsum1, rotateWord_zero]
    rw [h1, h2] at hrot; exact hrot

lemma rotateWord_map {n : ℕ} (f : Fin n × Bool → Fin n × Bool) (w : Word n) (k : ℕ) :
    rotateWord (w.map f) k = (rotateWord w k).map f := by
  by_cases hw : w = []
  · subst hw; simp [rotateWord]
  · simp [rotateWord, hw, List.map_append, List.map_drop, List.map_take]

lemma wordInv_length {n : ℕ} (w : Word n) : (wordInv w).length = w.length := by
  simp [wordInv]

lemma wordInv_append {n : ℕ} (u v : Word n) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  simp [wordInv, List.map_append, List.reverse_append]

lemma wordInv_involutive {n : ℕ} (w : Word n) : wordInv (wordInv w) = w := by
  simp [wordInv, List.map_reverse, List.map_map, Function.comp_def]

lemma rotateWord_append_length {n : ℕ} (u v : Word n) :
    rotateWord (u ++ v) u.length = v ++ u := by
  by_cases hu : u = []
  · subst hu; simp [rotateWord_zero]
  · by_cases hv : v = []
    · subst hv; simpa using rotateWord_length_self u
    · have hne : (u ++ v).isEmpty = false := by simp [hu]
      have hlt : u.length < (u ++ v).length := by
        simp [List.length_pos_of_ne_nil hv]
      have hmod : u.length % (u ++ v).length = u.length := Nat.mod_eq_of_lt hlt
      simp only [rotateWord, hne, Bool.false_eq_true, ↓reduceIte, hmod, List.drop_left,
        List.take_left]

lemma wordInv_rotateWord {n : ℕ} (w : Word n) (k : ℕ) :
    wordInv (rotateWord w k) = rotateWord (wordInv w) (w.length - k % w.length) := by
  by_cases hw : w = []
  · subst hw; simp [rotateWord, wordInv]
  · have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    have hlt : k % w.length < w.length := Nat.mod_lt k hpos
    have hne : w.isEmpty = false := by simp [hw]
    let u := w.take (k % w.length)
    let v := w.drop (k % w.length)
    have huv : u ++ v = w := List.take_append_drop (k % w.length) w
    have hrot : rotateWord w k = v ++ u := by simp [rotateWord, hne, u, v]
    have hvlen : (wordInv v).length = w.length - k % w.length := by
      simp [wordInv_length, v]
    rw [hrot, wordInv_append, ← hvlen, ← rotateWord_append_length, ← wordInv_append, huv]

lemma piece_wordInv_of_prefix_inv {n : ℕ} {r₁₀ r₂₀ p : Word n} {k₁ k₂ : ℕ}
    (hne : rotateWord (wordInv r₁₀) k₁ ≠ rotateWord (wordInv r₂₀) k₂)
    (hp₁ : p <+: rotateWord (wordInv r₁₀) k₁)
    (hp₂ : p <+: rotateWord (wordInv r₂₀) k₂) :
    ∃ k₁' k₂' : ℕ,
      rotateWord r₁₀ k₁' ≠ rotateWord r₂₀ k₂' ∧
      wordInv p <+: rotateWord r₁₀ k₁' ∧
      wordInv p <+: rotateWord r₂₀ k₂' := by
  rcases hp₁ with ⟨q₁, hq₁⟩
  rcases hp₂ with ⟨q₂, hq₂⟩
  have haux : ∀ (r₀ q : Word n) (k : ℕ), p ++ q = rotateWord (wordInv r₀) k →
      wordInv p ++ wordInv q =
        rotateWord r₀
          (((wordInv r₀).length - k % (wordInv r₀).length) + (wordInv q).length) := by
    intro r₀ q k hq
    calc wordInv p ++ wordInv q
      _ = rotateWord (wordInv q ++ wordInv p) (wordInv q).length :=
        (rotateWord_append_length _ _).symm
      _ = rotateWord (wordInv (p ++ q)) (wordInv q).length := by rw [wordInv_append]
      _ = rotateWord (wordInv (rotateWord (wordInv r₀) k)) (wordInv q).length := by rw [hq]
      _ = rotateWord r₀
            (((wordInv r₀).length - k % (wordInv r₀).length) + (wordInv q).length) := by
        rw [wordInv_rotateWord, wordInv_involutive, rotateWord_rotateWord]
  have h1 := haux r₁₀ q₁ k₁ hq₁
  have h2 := haux r₂₀ q₂ k₂ hq₂
  refine ⟨((wordInv r₁₀).length - k₁ % (wordInv r₁₀).length) + (wordInv q₁).length,
      ((wordInv r₂₀).length - k₂ % (wordInv r₂₀).length) + (wordInv q₂).length,
      ?_, ?_, ?_⟩
  · intro heq
    rw [← h1, ← h2] at heq
    have hqinv : wordInv q₁ = wordInv q₂ := List.append_cancel_left heq
    have hq : q₁ = q₂ := by
      have := congrArg wordInv hqinv
      simpa [wordInv_involutive] using this
    exact hne (hq₁.symm.trans (by rw [hq, hq₂]))
  · exact ⟨wordInv q₁, h1⟩
  · exact ⟨wordInv q₂, h2⟩

/-! ### Part 2: `NoProperPower` from absence of nontrivial self-rotations -/

/-- A word is freely reduced if no two adjacent letters are formal inverses. -/
def IsFreelyReduced {n : ℕ} (w : Word n) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), isInvLetter (w[i]'(by omega)) (w[i + 1]'hi) = false

lemma isInvLetter_eq_false_iff {n : ℕ} {x y : Fin n × Bool} :
    isInvLetter x y = false ↔ ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
  simp [isInvLetter]

lemma isInvLetter_symm {n : ℕ} (x y : Fin n × Bool) :
    isInvLetter x y = isInvLetter y x := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  by_cases h : x1 = y1
  · subst h; cases x2 <;> cases y2 <;> simp [isInvLetter]
  · simp [isInvLetter, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

lemma isFreelyReduced_of_isCyclicallyReduced {n : ℕ} {w : Word n} (h : IsCyclicallyReduced w) :
    IsFreelyReduced w := by
  intro i hi
  have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt hi
  simpa [hmod] using h i (by omega)

lemma isFreelyReduced_cons_iff {n : ℕ} {a b : Fin n × Bool} {w : Word n} :
    IsFreelyReduced (a :: b :: w) ↔ isInvLetter a b = false ∧ IsFreelyReduced (b :: w) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i hi ↦ h (i + 1) (by simpa using hi)⟩
  · rintro ⟨hab, hw⟩ i hi
    cases i with
    | zero => exact hab
    | succ j => exact hw j (by simpa using hi)

lemma freeGroup_reduce_eq_self_of_isFreelyReduced {n : ℕ} {w : Word n} (h : IsFreelyReduced w) :
    FreeGroup.reduce w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      obtain ⟨hab, hrest⟩ := isFreelyReduced_cons_iff.mp h
      rw [FreeGroup.reduce.cons, ih hrest]
      dsimp only
      split_ifs with hcond
      · exact absurd hcond (isInvLetter_eq_false_iff.mp hab)
      · rfl

lemma freeGroup_toWord_mk_of_isFreelyReduced {n : ℕ} {w : Word n} (h : IsFreelyReduced w) :
    FreeGroup.toWord (FreeGroup.mk w) = w := by
  rw [FreeGroup.toWord_mk, freeGroup_reduce_eq_self_of_isFreelyReduced h]

lemma freeGroup_mk_repeatWord {n : ℕ} (w : Word n) (k : ℕ) :
    FreeGroup.mk (repeatWord w k) = (FreeGroup.mk w) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatWord, show FreeGroup.mk (w ++ repeatWord w k) =
      FreeGroup.mk w * FreeGroup.mk (repeatWord w k) from rfl, ih, pow_succ']

lemma freeGroup_mk_wordInv {n : ℕ} (w : Word n) :
    FreeGroup.mk (wordInv w) = (FreeGroup.mk w)⁻¹ := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    have hinv : wordInv (l :: rest) = wordInv rest ++ [(l.1, !l.2)] := by simp [wordInv]
    rw [hinv, show FreeGroup.mk (wordInv rest ++ [(l.1, !l.2)]) =
      FreeGroup.mk (wordInv rest) * FreeGroup.mk [(l.1, !l.2)] from rfl]
    rw [show FreeGroup.mk (l :: rest) = FreeGroup.mk [l] * FreeGroup.mk rest from rfl]
    rw [mul_inv_rev, ih]
    rcases l with ⟨x, b⟩
    cases b <;> rfl

lemma isFreelyReduced_of_freeGroup_toWord {n : ℕ} (v : FreeGroup (Fin n)) :
    IsFreelyReduced (FreeGroup.toWord v) := by
  intro i hi
  rw [isInvLetter_eq_false_iff]
  rintro ⟨h1, h2⟩
  have hred : FreeGroup.reduce (FreeGroup.toWord v) = FreeGroup.toWord v :=
    FreeGroup.reduce_toWord v
  generalize FreeGroup.toWord v = w at hi h1 h2 hred
  have hsplit : w = w.take i ++ w[i]'(by omega) :: w[i + 1]'hi :: w.drop (i + 2) := by
    have h1' := (List.take_append_drop i w).symm
    have h2' : w.drop i = w[i]'(by omega) :: w.drop (i + 1) :=
      (List.cons_getElem_drop_succ (h := by omega)).symm
    have h3' : w.drop (i + 1) = w[i + 1]'hi :: w.drop (i + 2) :=
      (List.cons_getElem_drop_succ (h := hi)).symm
    rw [h2', h3'] at h1'
    exact h1'
  generalize hwi : w[i]'(by omega) = p at h1 h2 hsplit
  generalize hwi1 : w[i + 1]'hi = q at h1 h2 hsplit
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  dsimp at h1 h2
  subst h1
  have hc : c = !b := by cases b <;> cases c <;> simp at h2 ⊢
  subst hc
  exact FreeGroup.reduce.not (hred.trans hsplit)

private lemma isFreelyReduced_append {n : ℕ} {u v : Word n}
    (hu : IsFreelyReduced u) (hv : IsFreelyReduced v)
    (hbdry : ∀ (hu' : u ≠ []) (hv' : v ≠ []),
      isInvLetter (u.getLast hu') (v.head hv') = false) :
    IsFreelyReduced (u ++ v) := by
  intro i hi
  by_cases hlt : i + 1 < u.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hu i hlt
  · by_cases heq : i + 1 = u.length
    · have hu' : u ≠ [] := by intro h; subst h; simp at heq
      have hv' : v ≠ [] := by intro h; subst h; simp at hi; omega
      have h1 : (u ++ v)[i]'(by omega) = u.getLast hu' := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        congr 1; omega
      have h2 : (u ++ v)[i + 1]'hi = v.head hv' := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem]
        congr 1; omega
      rw [h1, h2]
      exact hbdry hu' hv'
    · have hgt : u.length ≤ i := by omega
      have hi' : (i - u.length) + 1 < v.length := by simp at hi; omega
      rw [List.getElem_append_right hgt, List.getElem_append_right (by omega)]
      have hsub : i + 1 - u.length = (i - u.length) + 1 := by omega
      simpa [hsub] using hv (i - u.length) hi'

private lemma isFreelyReduced_subword_left {n : ℕ} {u v : Word n}
    (h : IsFreelyReduced (u ++ v)) : IsFreelyReduced u := by
  intro i hi
  have h1 := h i (by simp; omega)
  rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at h1

private lemma isFreelyReduced_subword_right {n : ℕ} {u v : Word n}
    (h : IsFreelyReduced (u ++ v)) : IsFreelyReduced v := by
  intro i hi
  have h1 := h (u.length + i) (by simp; omega)
  have hsub1 : u.length + i - u.length = i := by omega
  have hsub2 : u.length + i + 1 - u.length = i + 1 := by omega
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h1
  simpa [hsub1, hsub2] using h1

private lemma isFreelyReduced_repeatWord {n : ℕ} {w : Word n}
    (hcr : IsCyclicallyReduced w) (k : ℕ) :
    IsFreelyReduced (repeatWord w k) := by
  induction k with
  | zero => intro i hi; simp [repeatWord] at hi
  | succ k ih =>
    rw [repeatWord]
    apply isFreelyReduced_append (isFreelyReduced_of_isCyclicallyReduced hcr) ih
    intro hw hrep
    have hk : 1 ≤ k := by
      cases k with
      | zero => simp [repeatWord] at hrep
      | succ _ => omega
    have hhead : (repeatWord w k).head hrep = w.head hw := by
      cases k with
      | zero => omega
      | succ k' => simp [repeatWord, List.head_append_of_ne_nil hw]
    rw [hhead, List.getLast_eq_getElem, List.head_eq_getElem]
    have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
    have hmod : (w.length - 1 + 1) % w.length = 0 := by
      rw [Nat.sub_add_cancel hlen, Nat.mod_self]
    simpa [hmod] using hcr (w.length - 1) (by omega)

private lemma repeatWord_length {n : ℕ} (w : Word n) (k : ℕ) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih]; ring

private lemma repeatWord_head {n : ℕ} {w : Word n} (hw : w ≠ []) {k : ℕ} (hk : 1 ≤ k)
    (hrep : repeatWord w k ≠ []) :
    (repeatWord w k).head hrep = w.head hw := by
  cases k with
  | zero => omega
  | succ k' => simp [repeatWord, List.head_append_of_ne_nil hw]

private lemma repeatWord_getLast {n : ℕ} {w : Word n} (hw : w ≠ []) {k : ℕ} (hk : 1 ≤ k)
    (hrep : repeatWord w k ≠ []) :
    (repeatWord w k).getLast hrep = w.getLast hw := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => simp [repeatWord]
    | succ k'' =>
      have hne' : repeatWord w (k'' + 1) ≠ [] := by simp [repeatWord, hw]
      have hlast : (w ++ repeatWord w (k'' + 1)).getLast (by simp [hne']) =
          (repeatWord w (k'' + 1)).getLast hne' :=
        List.getLast_append_of_ne_nil (by simp [hne']) hne'
      exact hlast.trans (ih (by omega) hne')

private lemma decompose_cyclicallyReduced {n : ℕ} :
    ∀ (m : ℕ) (u : Word n), u.length ≤ m → IsFreelyReduced u →
      ∃ c w : Word n, u = c ++ w ++ wordInv c ∧ IsCyclicallyReduced w := by
  intro m
  induction m with
  | zero =>
    intro u hlen _
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    exact ⟨[], [], by simp [wordInv], fun i hi ↦ by simp at hi⟩
  | succ m ih =>
    intro u hlen hfr
    by_cases hcr : IsCyclicallyReduced u
    · exact ⟨[], u, by simp [wordInv], hcr⟩
    · have hu_ne : u ≠ [] := by
        intro h; subst h; exact hcr (fun i hi ↦ by simp at hi)
      have hbad : isInvLetter (u.getLast hu_ne) (u.head hu_ne) = true := by
        by_contra hnb
        have hfalse : isInvLetter (u.getLast hu_ne) (u.head hu_ne) = false := by
          cases h : isInvLetter (u.getLast hu_ne) (u.head hu_ne)
          · rfl
          · exact (hnb h).elim
        apply hcr
        intro i hi
        by_cases hlt : i + 1 < u.length
        · simpa [Nat.mod_eq_of_lt hlt] using hfr i hlt
        · have heq : i = u.length - 1 := by omega
          subst heq
          have hmod : (u.length - 1 + 1) % u.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [List.getLast_eq_getElem, List.head_eq_getElem] at hfalse
          simpa only [hmod] using hfalse
      have hlen2 : 2 ≤ u.length := by
        by_contra hlt2
        have hlen_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
        have h1 : u.length = 1 := by omega
        cases u with
        | nil => contradiction
        | cons a t =>
          simp only [List.length_cons, Nat.add_eq_right] at h1
          have ht : t = [] := List.eq_nil_of_length_eq_zero h1
          subst ht
          simp [isInvLetter] at hbad
      cases u with
      | nil => contradiction
      | cons a rest =>
        have hrest_ne : rest ≠ [] := by
          intro h; subst h; simp at hlen2
        have hlast_eq : (a :: rest).getLast hu_ne = rest.getLast hrest_ne :=
          List.getLast_cons hrest_ne
        let mid := rest.dropLast
        have hrest_split : rest = mid ++ [rest.getLast hrest_ne] :=
          (List.dropLast_append_getLast hrest_ne).symm
        have hmid_len : mid.length ≤ m := by
          have : mid.length = rest.length - 1 := List.length_dropLast
          simp at hlen; omega
        have hmid_fr : IsFreelyReduced mid := by
          have h1 : IsFreelyReduced rest := by
            have := isFreelyReduced_subword_right (u := [a]) (v := rest) hfr
            exact this
          rw [hrest_split] at h1
          exact isFreelyReduced_subword_left h1
        obtain ⟨c, w, hmid_eq, hw_cr⟩ := ih mid hmid_len hmid_fr
        have hlast_inv : rest.getLast hrest_ne = invLetter a := by
          rw [hlast_eq, List.head_cons] at hbad
          exact isInvLetter_eq_true_iff.mp hbad
        refine ⟨a :: c, w, ?_, hw_cr⟩
        have hwinv : wordInv (a :: c) = wordInv c ++ [invLetter a] := by
          simp [wordInv, invLetter]
        rw [hwinv, hrest_split, hmid_eq, hlast_inv]
        simp [List.append_assoc]

lemma exists_nontrivial_rotate_of_eq_pow {n : ℕ} {r : Word n} (hne : r ≠ [])
    (hcr : IsCyclicallyReduced r) {v : FreeGroup (Fin n)} {k : ℕ} (hk : 2 ≤ k)
    (heq : FreeGroup.mk r = v ^ k) :
    ∃ d : ℕ, 0 < d ∧ d < r.length ∧ rotateWord r d = r := by
  let u := FreeGroup.toWord v
  have hu_fr : IsFreelyReduced u := isFreelyReduced_of_freeGroup_toWord v
  obtain ⟨c, w, hu_eq, hw_cr⟩ := decompose_cyclicallyReduced u.length u le_rfl hu_fr
  have hv_eq : v = FreeGroup.mk c * FreeGroup.mk w * (FreeGroup.mk c)⁻¹ := by
    calc
      v = FreeGroup.mk u := (FreeGroup.mk_toWord (x := v)).symm
      _ = FreeGroup.mk (c ++ w ++ wordInv c) := by rw [hu_eq]
      _ = FreeGroup.mk c * FreeGroup.mk w * FreeGroup.mk (wordInv c) := rfl
      _ = FreeGroup.mk c * FreeGroup.mk w * (FreeGroup.mk c)⁻¹ := by rw [freeGroup_mk_wordInv]
  have hvk : v ^ k = FreeGroup.mk (c ++ repeatWord w k ++ wordInv c) := by
    rw [hv_eq, conj_pow, ← freeGroup_mk_repeatWord, ← freeGroup_mk_wordInv]
    rfl
  by_cases hw : w = []
  · subst hw
    have hv1 : v = 1 := by
      rw [hv_eq, show FreeGroup.mk ([] : Word n) = 1 from rfl, mul_one, mul_inv_cancel]
    rw [hv1, one_pow] at heq
    have hto := congrArg FreeGroup.toWord heq
    rw [freeGroup_toWord_mk_of_isFreelyReduced (isFreelyReduced_of_isCyclicallyReduced hcr)] at hto
    have hnil : FreeGroup.toWord (1 : FreeGroup (Fin n)) = [] := by
      change FreeGroup.toWord (FreeGroup.mk ([] : Word n)) = []
      rw [FreeGroup.toWord_mk]; rfl
    rw [hnil] at hto
    exact (hne hto).elim
  · have hrep_ne : repeatWord w k ≠ [] := by
      cases k with
      | zero => omega
      | succ k' => simp [repeatWord, hw]
    have hc_fr : IsFreelyReduced c := by
      rw [hu_eq] at hu_fr
      exact isFreelyReduced_subword_left (isFreelyReduced_subword_left hu_fr)
    have hcw_fr : IsFreelyReduced (c ++ w) := by
      rw [hu_eq] at hu_fr
      exact isFreelyReduced_subword_left hu_fr
    have hwc_fr : IsFreelyReduced (w ++ wordInv c) := by
      rw [hu_eq, List.append_assoc] at hu_fr
      exact isFreelyReduced_subword_right hu_fr
    have hc_inv_fr : IsFreelyReduced (wordInv c) :=
      isFreelyReduced_subword_right hwc_fr
    have hcw_bdry : ∀ (hc' : c ≠ []) (hw' : w ≠ []),
        isInvLetter (c.getLast hc') (w.head hw') = false := by
      intro hc' hw'
      have hpos : 0 < c.length := List.length_pos_of_ne_nil hc'
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw'
      have h1 := hcw_fr (c.length - 1) (by simp; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simpa [Nat.sub_add_cancel hpos] using h1
    have hwc_bdry : ∀ (hw' : w ≠ []) (hc' : wordInv c ≠ []),
        isInvLetter (w.getLast hw') ((wordInv c).head hc') = false := by
      intro hw' hc'
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw'
      have hcpos : 0 < (wordInv c).length := List.length_pos_of_ne_nil hc'
      have h1 := hwc_fr (w.length - 1) (by simp; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simpa [Nat.sub_add_cancel hwpos] using h1
    have hfull_fr : IsFreelyReduced (c ++ repeatWord w k ++ wordInv c) := by
      apply isFreelyReduced_append
      · apply isFreelyReduced_append hc_fr (isFreelyReduced_repeatWord hw_cr k)
        intro hc' hrep'
        rw [repeatWord_head hw (by omega) hrep']
        exact hcw_bdry hc' hw
      · exact hc_inv_fr
      · intro hcr' hcinv'
        rw [List.getLast_append_of_ne_nil _ hrep_ne, repeatWord_getLast hw (by omega) hrep_ne]
        exact hwc_bdry hw hcinv'
    have hr_eq : r = c ++ repeatWord w k ++ wordInv c := by
      have h1 : FreeGroup.mk r = FreeGroup.mk (c ++ repeatWord w k ++ wordInv c) :=
        heq.trans hvk
      have h2 := congrArg FreeGroup.toWord h1
      rw [freeGroup_toWord_mk_of_isFreelyReduced (isFreelyReduced_of_isCyclicallyReduced hcr),
        freeGroup_toWord_mk_of_isFreelyReduced hfull_fr] at h2
      exact h2
    have hc_nil : c = [] := by
      cases c with
      | nil => rfl
      | cons a c' =>
        exfalso
        have hwinv : wordInv (a :: c') = wordInv c' ++ [invLetter a] := by
          simp [wordInv, invLetter]
        rw [hwinv] at hr_eq
        have hr_head : r.head hne = a := by
          simp [hr_eq]
        have hr_last : r.getLast hne = invLetter a := by
          have h1 : r = ((a :: c') ++ repeatWord w k ++ wordInv c') ++ [invLetter a] := by
            simpa [List.append_assoc] using hr_eq
          have hne' : ((a :: c') ++ repeatWord w k ++ wordInv c') ++ [invLetter a] ≠ [] := by
            simp
          rw [show r.getLast hne =
            (((a :: c') ++ repeatWord w k ++ wordInv c') ++ [invLetter a]).getLast hne' by
            congr 1]
          exact List.getLast_append_singleton _
        have hcr_last := hcr (r.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
        have hmod : (r.length - 1 + 1) % r.length = 0 := by
          rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), Nat.mod_self]
        have hcr_last' : isInvLetter (r.getLast hne) (r.head hne) = false := by
          rw [List.getLast_eq_getElem hne, List.head_eq_getElem hne]
          simpa [hmod] using hcr_last
        rw [hr_last, hr_head] at hcr_last'
        have htrue : isInvLetter (invLetter a) a = true := isInvLetter_eq_true_iff.mpr rfl
        rw [htrue] at hcr_last'
        exact Bool.noConfusion hcr_last'
    subst hc_nil
    simp only [List.nil_append, wordInv, List.map_nil, List.reverse_nil, List.append_nil] at hr_eq
    refine ⟨w.length, List.length_pos_of_ne_nil hw, ?_, ?_⟩
    · rw [hr_eq, repeatWord_length]
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
      nlinarith
    · cases k with
      | zero => omega
      | succ k' =>
        have h1 : repeatWord w (k' + 1) = w ++ repeatWord w k' := rfl
        have h2 : repeatWord w (k' + 1) = repeatWord w k' ++ w := by
          clear h1 hr_eq hcr hne hrep_ne hfull_fr heq hvk hk
          induction k' with
          | zero => simp [repeatWord]
          | succ j ih =>
            change w ++ repeatWord w (j + 1) = (w ++ repeatWord w j) ++ w
            rw [ih, List.append_assoc]
        rw [hr_eq]
        conv_lhs => rw [h1]
        rw [rotateWord_append_length, ← h2]

lemma noProperPower_of_no_nontrivial_rotate {n : ℕ} (R : List (Word n))
    (hcr : ∀ r ∈ R, r ≠ [] ∧ IsCyclicallyReduced r)
    (hrot : ∀ r ∈ R, ∀ d : ℕ, 0 < d → d < r.length → rotateWord r d ≠ r) :
    NoProperPower R := by
  intro r hr v k hk heq
  rcases hr with ⟨r₀, hr₀, s, rfl | rfl⟩
  · have ⟨hne₀, hcr₀⟩ := hcr r₀ hr₀
    have hne : rotateWord r₀ s ≠ [] := by
      intro h
      have hlen := rotateWord_length r₀ s
      rw [h] at hlen
      exact hne₀ (List.eq_nil_of_length_eq_zero hlen.symm)
    have hcr' : IsCyclicallyReduced (rotateWord r₀ s) := by
      intro i hi
      rw [rotateWord_getElem, rotateWord_getElem]
      have hpos : 0 < r₀.length := List.length_pos_of_ne_nil hne₀
      have hmod : (s + (i + 1) % (rotateWord r₀ s).length) % r₀.length =
          ((s + i) % r₀.length + 1) % r₀.length := by
        rw [rotateWord_length, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((s + i) % r₀.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [hmod] using hcr₀ ((s + i) % r₀.length) (Nat.mod_lt _ hpos)
    obtain ⟨d, hd0, hdlt, hfix⟩ := exists_nontrivial_rotate_of_eq_pow hne hcr' hk heq
    rw [rotateWord_length] at hdlt
    rw [rotateWord_rotateWord, Nat.add_comm, ← rotateWord_rotateWord] at hfix
    have hfix₀ : rotateWord r₀ d = r₀ :=
      rotateWord_cancel_left s (rotateWord_length r₀ d) hfix
    exact hrot r₀ hr₀ d hd0 hdlt hfix₀
  · have ⟨hne₀, hcr₀⟩ := hcr r₀ hr₀
    have hpos₀ : 0 < r₀.length := List.length_pos_of_ne_nil hne₀
    have hinv_eq : ∀ x y : Fin n × Bool,
        isInvLetter (invLetter x) (invLetter y) = isInvLetter x y := by
      rintro ⟨g1, b1⟩ ⟨g2, b2⟩; cases b1 <;> cases b2 <;> simp [invLetter, isInvLetter]
    have hcr_inv : IsCyclicallyReduced (wordInv r₀) := by
      intro i hi
      have hlen_inv : (wordInv r₀).length = r₀.length := wordInv_length r₀
      have hget : ∀ (j : ℕ) (hj : j < (wordInv r₀).length),
          (wordInv r₀)[j]'hj = invLetter (r₀[r₀.length - 1 - j]'(by omega)) := by
        intro j hj
        simp only [wordInv, invLetter, List.getElem_reverse, List.getElem_map, List.length_map]
      rw [hget, hget]
      by_cases hlt : i + 1 < r₀.length
      · have hmod : (i + 1) % (wordInv r₀).length = i + 1 := by
          rw [hlen_inv]; exact Nat.mod_eq_of_lt hlt
        simp only [hmod]
        have hidx : (r₀.length - 1 - (i + 1) + 1) % r₀.length = r₀.length - 1 - i := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : isInvLetter (r₀[r₀.length - 1 - (i + 1)]'(by omega))
            (r₀[r₀.length - 1 - i]'(by omega)) = false := by
          simpa [hidx] using hcr₀ (r₀.length - 1 - (i + 1)) (by omega)
        rw [isInvLetter_symm, hinv_eq]; exact h1
      · have hi_eq : i = r₀.length - 1 := by omega
        have hmod : (i + 1) % (wordInv r₀).length = 0 := by
          rw [hlen_inv, hi_eq, Nat.sub_add_cancel hpos₀, Nat.mod_self]
        simp only [hmod]
        have hmod0 : (r₀.length - 1 + 1) % r₀.length = 0 := by
          rw [Nat.sub_add_cancel hpos₀, Nat.mod_self]
        have h1 : isInvLetter (r₀[r₀.length - 1]'(by omega)) (r₀[0]'hpos₀) = false := by
          simpa [hmod0] using hcr₀ (r₀.length - 1) (by omega)
        have hsub0 : r₀.length - 1 - i = 0 := by omega
        have hsub1 : r₀.length - 1 - 0 = r₀.length - 1 := by omega
        simp only [hsub0, hsub1]
        rw [isInvLetter_symm, hinv_eq]; exact h1
    have hne : rotateWord (wordInv r₀) s ≠ [] := by
      intro h
      have hlen := rotateWord_length (wordInv r₀) s
      rw [h, wordInv_length] at hlen
      exact hne₀ (List.eq_nil_of_length_eq_zero hlen.symm)
    have hcr' : IsCyclicallyReduced (rotateWord (wordInv r₀) s) := by
      intro i hi
      rw [rotateWord_getElem, rotateWord_getElem]
      have hpos : 0 < (wordInv r₀).length := by rw [wordInv_length]; exact hpos₀
      have hmod : (s + (i + 1) % (rotateWord (wordInv r₀) s).length) % (wordInv r₀).length =
          ((s + i) % (wordInv r₀).length + 1) % (wordInv r₀).length := by
        rw [rotateWord_length, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((s + i) % (wordInv r₀).length),
          Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [hmod] using hcr_inv ((s + i) % (wordInv r₀).length) (Nat.mod_lt _ hpos)
    obtain ⟨d, hd0, hdlt, hfix⟩ := exists_nontrivial_rotate_of_eq_pow hne hcr' hk heq
    rw [rotateWord_length, wordInv_length] at hdlt
    rw [rotateWord_rotateWord, Nat.add_comm, ← rotateWord_rotateWord] at hfix
    have hfix_inv : rotateWord (wordInv r₀) d = wordInv r₀ :=
      rotateWord_cancel_left s (rotateWord_length (wordInv r₀) d) hfix
    have hwinv := congrArg wordInv hfix_inv
    rw [wordInv_rotateWord, wordInv_involutive, wordInv_length, Nat.mod_eq_of_lt hdlt] at hwinv
    exact hrot r₀ hr₀ (r₀.length - d) (by omega) (by omega) hwinv

/-! ### Part 3: Block and seam structure of `posT4Rel1 m` and `posT4Rel2 m` -/

/-- Swap generators `0` and `1` while preserving sign. -/
def swapAB (l : Fin 2 × Bool) : Fin 2 × Bool :=
  (if l.1 = 0 then 1 else 0, l.2)

lemma swapAB_involutive (l : Fin 2 × Bool) : swapAB (swapAB l) = l := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> rfl

lemma swapAB_injective : Function.Injective swapAB :=
  Function.LeftInverse.injective swapAB_involutive

/-- Single block `(a b)^{k+1} a` of length `2k + 3`. -/
def posBlock1 (k : ℕ) : Word 2 :=
  repeatWord [g0, g1] (k + 1) ++ [g0]

lemma posBlock1_length (k : ℕ) : (posBlock1 k).length = 2 * k + 3 := by
  simp [posBlock1, repeatWord_length]
  ring

lemma posBlock1_getElem (k j : ℕ) (hj : j < (posBlock1 k).length) :
    (posBlock1 k)[j]'hj = if j % 2 = 0 then g0 else g1 := by
  have hrep : ∀ t : ℕ, ∀ i : ℕ, (hi : i < (repeatWord [g0, g1] t).length) →
      (repeatWord [g0, g1] t)[i]'hi = if i % 2 = 0 then g0 else g1 := by
    intro t
    induction t with
    | zero => intro i hi; simp [repeatWord] at hi
    | succ t ih =>
      intro i hi
      cases i with
      | zero => simp [repeatWord]
      | succ i' =>
        cases i' with
        | zero => simp [repeatWord]
        | succ i'' =>
          have hi'' : i'' < (repeatWord [g0, g1] t).length := by
            simp [repeatWord] at hi; omega
          have h1 : (repeatWord [g0, g1] (t + 1))[i'' + 2]'hi =
              (repeatWord [g0, g1] t)[i'']'hi'' := rfl
          rw [h1, ih i'' hi'', show (i'' + 1 + 1) % 2 = i'' % 2 by omega]
  have hlen : (repeatWord [g0, g1] (k + 1)).length = 2 * k + 2 := by
    simp [repeatWord_length]; ring
  simp only [posBlock1]
  by_cases hlt : j < (repeatWord [g0, g1] (k + 1)).length
  · rw [List.getElem_append_left hlt]
    exact hrep (k + 1) j hlt
  · have hj_eq : j = 2 * k + 2 := by
      have := posBlock1_length k; omega
    rw [List.getElem_append_right (by omega)]
    simp [hj_eq]

lemma posT4Rel1_eq_flatMap (m : ℕ) :
    posT4Rel1 m = (List.range m).flatMap posBlock1 := by
  unfold posT4Rel1
  rfl

lemma posT4Rel1_length (m : ℕ) : (posT4Rel1 m).length = m * (m + 2) := by
  induction m with
  | zero => simp [posT4Rel1]
  | succ m ih =>
    have hstep : posT4Rel1 (m + 1) = posT4Rel1 m ++ posBlock1 m := by
      simp [posT4Rel1, posBlock1, List.range_succ]
    rw [hstep, List.length_append, ih, posBlock1_length]
    ring

lemma posBlock2_eq_map_swapAB (k : ℕ) :
    [g1] ++ repeatWord [g0, g1] (k + 1) = (posBlock1 k).map swapAB := by
  have hrep : ∀ t : ℕ,
      [g1] ++ repeatWord [g0, g1] t = (repeatWord [g0, g1] t ++ [g0]).map swapAB := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hstep : repeatWord [g0, g1] (t + 1) = [g0, g1] ++ repeatWord [g0, g1] t := rfl
      rw [hstep, List.append_assoc, List.map_append]
      rw [show [g0, g1].map swapAB = [g1, g0] from rfl, ← ih]
      simp
  exact hrep (k + 1)

lemma posT4Rel2_eq_map_swapAB (m : ℕ) :
    posT4Rel2 m = (posT4Rel1 m).map swapAB := by
  unfold posT4Rel2 posT4Rel1
  rw [List.map_flatMap]
  congr 1
  funext i
  exact posBlock2_eq_map_swapAB i

lemma posT4Rel2_length (m : ℕ) : (posT4Rel2 m).length = m * (m + 2) := by
  rw [posT4Rel2_eq_map_swapAB, List.length_map, posT4Rel1_length]

lemma posT4Rel1_positive (m : ℕ) : ∀ l ∈ posT4Rel1 m, l.2 = true := by
  intro l hl
  simp only [posT4Rel1, List.mem_flatMap, List.mem_range] at hl
  rcases hl with ⟨k, _, hlk⟩
  have hlk' : l ∈ posBlock1 k := hlk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hlk'
  rw [posBlock1_getElem k j hj]
  split_ifs <;> rfl

lemma posT4Rels_positive (m : ℕ) : IsPositiveRels (posT4Rels m) := by
  intro r hr l hl
  simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact posT4Rel1_positive m l hl
  · rw [posT4Rel2_eq_map_swapAB, List.mem_map] at hl
    rcases hl with ⟨l₀, hl₀, rfl⟩
    simpa [swapAB] using posT4Rel1_positive m l₀ hl₀

lemma isCyclicallyReduced_of_positive {n : ℕ} {w : Word n} (hpos : ∀ l ∈ w, l.2 = true) :
    IsCyclicallyReduced w := by
  intro i hi
  have h1 : (w[i]'hi).2 = true := hpos _ (List.getElem_mem hi)
  have h2 : (w[(i + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).2 = true :=
    hpos _ (List.getElem_mem _)
  simp [isInvLetter, h1, h2]

/-- Indexing into `posT4Rel1 m` at block `k < m`, offset `j < 2 * k + 3`. -/
lemma posT4Rel1_getElem_block (m k j : ℕ) (hk : k < m) (hj : j < 2 * k + 3) :
    (posT4Rel1 m)[k * (k + 2) + j]'(by rw [posT4Rel1_length]; nlinarith) =
      if j % 2 = 0 then g0 else g1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hstep : posT4Rel1 (m + 1) = posT4Rel1 m ++ posBlock1 m := by
      simp [posT4Rel1, posBlock1, List.range_succ]
    by_cases hkm : k < m
    · have hlt : k * (k + 2) + j < (posT4Rel1 m).length := by
        rw [posT4Rel1_length]; nlinarith
      simp only [hstep]
      rw [List.getElem_append_left hlt]
      exact ih hkm
    · have hkeq : k = m := by omega
      subst hkeq
      have hge : (posT4Rel1 k).length ≤ k * (k + 2) + j := by
        rw [posT4Rel1_length]; omega
      simp only [hstep]
      rw [List.getElem_append_right hge]
      have hsub : k * (k + 2) + j - (posT4Rel1 k).length = j := by
        rw [posT4Rel1_length]; omega
      simpa [hsub] using posBlock1_getElem k j (by rw [posBlock1_length]; exact hj)

/-- Every index `idx < m * (m + 2)` decomposes uniquely as `k * (k + 2) + j` with `k < m` and
`j < 2 * k + 3`. -/
lemma decompose_block_index (m idx : ℕ) (hidx : idx < m * (m + 2)) :
    ∃ k j : ℕ, k < m ∧ j < 2 * k + 3 ∧ idx = k * (k + 2) + j := by
  induction m with
  | zero => simp at hidx
  | succ m ih =>
    by_cases hlt : idx < m * (m + 2)
    · obtain ⟨k, j, hk, hj, heq⟩ := ih hlt
      exact ⟨k, j, by omega, hj, heq⟩
    · refine ⟨m, idx - m * (m + 2), by omega, ?_, by omega⟩
      have : (m + 1) * (m + 1 + 2) = m * (m + 2) + (2 * m + 3) := by ring
      omega

/-- Exact characterization of cyclic `g0, g0` seams in `posT4Rel1 m`. -/
lemma posT4Rel1_adj_eq_g0_iff (m : ℕ) (hm : 1 ≤ m) (k j : ℕ) (hk : k < m)
    (hj : j < 2 * k + 3) :
    ((posT4Rel1 m)[k * (k + 2) + j]'(by rw [posT4Rel1_length]; nlinarith) = g0 ∧
     (posT4Rel1 m)[(k * (k + 2) + j + 1) % (posT4Rel1 m).length]'(
       Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0) ↔
    j = 2 * k + 2 := by
  have h1 := posT4Rel1_getElem_block m k j hk hj
  by_cases hj_last : j = 2 * k + 2
  · subst hj_last
    have hcur : (posT4Rel1 m)[k * (k + 2) + (2 * k + 2)]'(
        by rw [posT4Rel1_length]; nlinarith) = g0 := by
      rw [h1]; simp
    have hnext_idx : k * (k + 2) + (2 * k + 2) + 1 = (k + 1) * (k + 3) := by ring
    have hnext : (posT4Rel1 m)[(k * (k + 2) + (2 * k + 2) + 1) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0 := by
      by_cases hkm : k + 1 < m
      · have hlt : (k + 1) * (k + 3) < (posT4Rel1 m).length := by
          rw [posT4Rel1_length]; nlinarith
        have hmod : (k * (k + 2) + (2 * k + 2) + 1) % (posT4Rel1 m).length =
            (k + 1) * ((k + 1) + 2) + 0 := by
          rw [hnext_idx, Nat.mod_eq_of_lt hlt]; ring
        simpa [hmod] using posT4Rel1_getElem_block m (k + 1) 0 hkm (by omega)
      · have hkeq : k + 1 = m := by omega
        have hmod : (k * (k + 2) + (2 * k + 2) + 1) % (posT4Rel1 m).length = 0 := by
          rw [hnext_idx, posT4Rel1_length, ← hkeq,
            show (k + 1) * (k + 1 + 2) = (k + 1) * (k + 3) by ring, Nat.mod_self]
        simpa [hmod] using posT4Rel1_getElem_block m 0 0 (by omega) (by omega)
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hcur, hnext⟩⟩
  · have hj_lt : j + 1 < 2 * k + 3 := by omega
    have hlt_len : k * (k + 2) + j + 1 < (posT4Rel1 m).length := by
      rw [posT4Rel1_length]; nlinarith
    have hmod : (k * (k + 2) + j + 1) % (posT4Rel1 m).length = k * (k + 2) + (j + 1) := by
      rw [Nat.mod_eq_of_lt hlt_len]; omega
    have h2 : (posT4Rel1 m)[(k * (k + 2) + j + 1) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) =
        if (j + 1) % 2 = 0 then g0 else g1 := by
      simpa [hmod] using posT4Rel1_getElem_block m k (j + 1) hk hj_lt
    constructor
    · rintro ⟨ha, hb⟩
      rw [h1] at ha
      rw [h2] at hb
      have hne01 : g1 ≠ g0 := by decide
      by_cases hp : j % 2 = 0
      · have hp1 : (j + 1) % 2 ≠ 0 := by omega
        simp [hp1, hne01] at hb
      · simp [hp, hne01] at ha
    · intro heq; exact (hj_last heq).elim

/-- `posT4Rel1 m` never contains two cyclically adjacent `g1` letters. -/
lemma posT4Rel1_no_adj_g1 (m : ℕ) (_hm : 1 ≤ m) (idx : ℕ)
    (hidx : idx < (posT4Rel1 m).length) :
    ¬ ((posT4Rel1 m)[idx]'hidx = g1 ∧
       (posT4Rel1 m)[(idx + 1) % (posT4Rel1 m).length]'(
         Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = g1) := by
  obtain ⟨k, j, hk, hj, rfl⟩ := decompose_block_index m idx (by rwa [posT4Rel1_length] at hidx)
  have h1 := posT4Rel1_getElem_block m k j hk hj
  have hne01 : g0 ≠ g1 := by decide
  by_cases hj_last : j = 2 * k + 2
  · subst hj_last
    rintro ⟨ha, _⟩
    rw [h1] at ha
    simp [hne01] at ha
  · have hj_lt : j + 1 < 2 * k + 3 := by omega
    have hlt_len : k * (k + 2) + j + 1 < (posT4Rel1 m).length := by
      rw [posT4Rel1_length]; nlinarith
    have hmod : (k * (k + 2) + j + 1) % (posT4Rel1 m).length = k * (k + 2) + (j + 1) := by
      rw [Nat.mod_eq_of_lt hlt_len]; omega
    have h2 : (posT4Rel1 m)[(k * (k + 2) + j + 1) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
        if (j + 1) % 2 = 0 then g0 else g1 := by
      simpa [hmod] using posT4Rel1_getElem_block m k (j + 1) hk hj_lt
    rintro ⟨ha, hb⟩
    rw [h1] at ha
    rw [h2] at hb
    by_cases hp : j % 2 = 0
    · simp [hp, hne01] at ha
    · have hp1 : (j + 1) % 2 = 0 := by omega
      simp [hp1, hne01] at hb

/-- `posT4Rel2 m` never contains two cyclically adjacent `g0` letters. -/
lemma posT4Rel2_no_adj_g0 (m : ℕ) (hm : 1 ≤ m) (idx : ℕ) (hidx : idx < (posT4Rel2 m).length) :
    ¬ ((posT4Rel2 m)[idx]'hidx = g0 ∧
       (posT4Rel2 m)[(idx + 1) % (posT4Rel2 m).length]'(
         Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = g0) := by
  have hidx1 : idx < (posT4Rel1 m).length := by
    rw [posT4Rel2_eq_map_swapAB, List.length_map] at hidx; exact hidx
  rintro ⟨ha, hb⟩
  apply posT4Rel1_no_adj_g1 m hm idx hidx1
  have hlen : (posT4Rel2 m).length = (posT4Rel1 m).length := by
    rw [posT4Rel2_eq_map_swapAB, List.length_map]
  simp only [posT4Rel2_eq_map_swapAB, List.getElem_map] at ha hb
  have hswap0 : swapAB g0 = g1 := rfl
  have h1 : (posT4Rel1 m)[idx]'hidx1 = g1 := by
    have := congrArg swapAB ha
    rwa [swapAB_involutive, hswap0] at this
  have h2 : (posT4Rel1 m)[(idx + 1) % (posT4Rel1 m).length]'(
      Nat.mod_lt _ (Nat.zero_lt_of_lt hidx1)) = g1 := by
    have := congrArg swapAB hb
    rw [swapAB_involutive, hswap0] at this
    simpa [hlen] using this
  exact ⟨h1, h2⟩

/-! ### Part 4: Piece bound (`≤ 4m - 4`) and `NoProperPower` for `posT4Rels m` (`m ≥ 3`) -/

/-- Exact seam predicate at index `t` inside `rotateWord (posT4Rel1 m) k` starting at block
`a < m`, offset `j < 2 * a + 3`:
1. The first seam is at `d = 2 * a + 2 - j` (and none before `d`).
2. The next seam after `d` is at `d + (2 * ((a + 1) % m) + 3)` (and none strictly between). -/
lemma posT4Rel1_seam_at_offset (m : ℕ) (hm : 1 ≤ m) (a j : ℕ)
    (ha : a < m) (hj : j < 2 * a + 3) :
    let s := a * (a + 2) + j
    let d := 2 * a + 2 - j
    let b := (a + 1) % m
    (∀ t < d, ¬ ((posT4Rel1 m)[(s + t) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0 ∧
      (posT4Rel1 m)[(s + t + 1) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0)) ∧
    ((posT4Rel1 m)[(s + d) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0 ∧
      (posT4Rel1 m)[(s + d + 1) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0) ∧
    (∀ r : ℕ, 1 ≤ r → r < 2 * b + 3 →
      ¬ ((posT4Rel1 m)[(s + d + r) % (posT4Rel1 m).length]'(
          Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0 ∧
        (posT4Rel1 m)[(s + d + r + 1) % (posT4Rel1 m).length]'(
          Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0)) ∧
    ((posT4Rel1 m)[(s + d + (2 * b + 3)) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0 ∧
      (posT4Rel1 m)[(s + d + (2 * b + 3) + 1) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by rw [posT4Rel1_length]; nlinarith)) = g0) := by
  intro s d b
  have hL : (posT4Rel1 m).length = m * (m + 2) := posT4Rel1_length m
  have hLpos : 0 < (posT4Rel1 m).length := by rw [hL]; nlinarith
  have hsd_eq : s + d = a * (a + 2) + (2 * a + 2) := by dsimp [s, d]; omega
  have hsd1_mod : (s + d + 1) % (posT4Rel1 m).length = b * (b + 2) := by
    have h1 : s + d + 1 = (a + 1) * (a + 3) := by rw [hsd_eq]; ring
    by_cases ham : a + 1 < m
    · have hb : b = a + 1 := Nat.mod_eq_of_lt ham
      rw [hb, h1, Nat.mod_eq_of_lt (by rw [hL]; nlinarith)]
    · have haeq : a + 1 = m := by omega
      have hb : b = 0 := by dsimp [b]; rw [haeq, Nat.mod_self]
      rw [hb, h1, hL, ← haeq,
        show (a + 1) * (a + 1 + 2) = (a + 1) * (a + 3) by ring, Nat.mod_self]
  have hb_lt : b < m := Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hjt : j + t < 2 * a + 2 := by dsimp [d] at ht; omega
    have hst : s + t = a * (a + 2) + (j + t) := by dsimp [s]; omega
    have hlt : a * (a + 2) + (j + t) < (posT4Rel1 m).length := by rw [hL]; nlinarith
    have hmod1 : (s + t) % (posT4Rel1 m).length = a * (a + 2) + (j + t) := by
      rw [hst, Nat.mod_eq_of_lt hlt]
    have hmod2 : (s + t + 1) % (posT4Rel1 m).length =
        (a * (a + 2) + (j + t) + 1) % (posT4Rel1 m).length := by rw [hst]
    simpa only [hmod1, hmod2, posT4Rel1_adj_eq_g0_iff m hm a (j + t) ha (by omega)] using
      (by omega : j + t ≠ 2 * a + 2)
  · have hlt : a * (a + 2) + (2 * a + 2) < (posT4Rel1 m).length := by rw [hL]; nlinarith
    have hmod1 : (s + d) % (posT4Rel1 m).length = a * (a + 2) + (2 * a + 2) := by
      rw [hsd_eq, Nat.mod_eq_of_lt hlt]
    have hmod2 : (s + d + 1) % (posT4Rel1 m).length =
        (a * (a + 2) + (2 * a + 2) + 1) % (posT4Rel1 m).length := by rw [hsd_eq]
    simpa only [hmod1, hmod2] using
      (posT4Rel1_adj_eq_g0_iff m hm a (2 * a + 2) ha (by omega)).mpr rfl
  · intro r hr1 hr2
    have hr_idx : s + d + r = (s + d + 1) + (r - 1) := by omega
    have hmod1 : (s + d + r) % (posT4Rel1 m).length = b * (b + 2) + (r - 1) := by
      rw [hr_idx, Nat.add_mod, hsd1_mod,
        Nat.mod_eq_of_lt (by rw [hL]; nlinarith : r - 1 < (posT4Rel1 m).length),
        Nat.mod_eq_of_lt (by rw [hL]; nlinarith)]
    have hmod2 : (s + d + r + 1) % (posT4Rel1 m).length =
        (b * (b + 2) + (r - 1) + 1) % (posT4Rel1 m).length := by
      have hlt : b * (b + 2) + (r - 1) < (posT4Rel1 m).length := by rw [hL]; nlinarith
      calc (s + d + r + 1) % (posT4Rel1 m).length
        _ = ((s + d + r) % (posT4Rel1 m).length + 1 % (posT4Rel1 m).length) %
            (posT4Rel1 m).length := Nat.add_mod _ _ _
        _ = ((b * (b + 2) + (r - 1)) % (posT4Rel1 m).length + 1 % (posT4Rel1 m).length) %
            (posT4Rel1 m).length := by rw [hmod1, Nat.mod_eq_of_lt hlt]
        _ = (b * (b + 2) + (r - 1) + 1) % (posT4Rel1 m).length := (Nat.add_mod _ _ _).symm
    simpa only [hmod1, hmod2, posT4Rel1_adj_eq_g0_iff m hm b (r - 1) hb_lt (by omega)] using
      (by omega : r - 1 ≠ 2 * b + 2)
  · have hr_idx : s + d + (2 * b + 3) = (s + d + 1) + (2 * b + 2) := by omega
    have hmod1 : (s + d + (2 * b + 3)) % (posT4Rel1 m).length = b * (b + 2) + (2 * b + 2) := by
      rw [hr_idx, Nat.add_mod, hsd1_mod,
        Nat.mod_eq_of_lt (by rw [hL]; nlinarith : 2 * b + 2 < (posT4Rel1 m).length),
        Nat.mod_eq_of_lt (by rw [hL]; nlinarith)]
    have hmod2 : (s + d + (2 * b + 3) + 1) % (posT4Rel1 m).length =
        (b * (b + 2) + (2 * b + 2) + 1) % (posT4Rel1 m).length := by
      have hlt : b * (b + 2) + (2 * b + 2) < (posT4Rel1 m).length := by rw [hL]; nlinarith
      calc (s + d + (2 * b + 3) + 1) % (posT4Rel1 m).length
        _ = ((s + d + (2 * b + 3)) % (posT4Rel1 m).length + 1 % (posT4Rel1 m).length) %
            (posT4Rel1 m).length := Nat.add_mod _ _ _
        _ = ((b * (b + 2) + (2 * b + 2)) % (posT4Rel1 m).length + 1 % (posT4Rel1 m).length) %
            (posT4Rel1 m).length := by rw [hmod1, Nat.mod_eq_of_lt hlt]
        _ = (b * (b + 2) + (2 * b + 2) + 1) % (posT4Rel1 m).length := (Nat.add_mod _ _ _).symm
    simpa only [hmod1, hmod2] using
      (posT4Rel1_adj_eq_g0_iff m hm b (2 * b + 2) hb_lt (by omega)).mpr rfl

/-- No nontrivial cyclic rotation fixes `posT4Rel1 m` (`m ≥ 2`). -/
lemma no_nontrivial_rotate_posT4Rel1 (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd0 : 0 < d)
    (hdlt : d < (posT4Rel1 m).length) :
    rotateWord (posT4Rel1 m) d ≠ posT4Rel1 m := by
  intro hfix
  have hL : (posT4Rel1 m).length = m * (m + 2) := posT4Rel1_length m
  obtain ⟨a, j, ha, hj, hd_eq⟩ := decompose_block_index m d (by rwa [hL] at hdlt)
  -- Compare the seam structure starting at 0 in `posT4Rel1 m` (`a=0, j=0`, first seam at `2`,
  -- second seam at `2 + 5 = 7`) vs starting at `d` in `rotateWord (posT4Rel1 m) d`.
  have hseam0 := posT4Rel1_seam_at_offset m (by omega) 0 0 (by omega) (by omega)
  have hseamd := posT4Rel1_seam_at_offset m (by omega) a j ha hj
  have hagree : ∀ t : ℕ,
      (posT4Rel1 m)[(d + t) % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by omega)) =
      (posT4Rel1 m)[t % (posT4Rel1 m).length]'(
        Nat.mod_lt _ (by omega)) := by
    intro t
    have hlt_t : t % (posT4Rel1 m).length < (rotateWord (posT4Rel1 m) d).length := by
      rw [rotateWord_length]; exact Nat.mod_lt _ (by omega)
    have h1 := congrArg (fun w ↦ w[t % (posT4Rel1 m).length]?) hfix
    rw [List.getElem?_eq_getElem hlt_t,
      List.getElem?_eq_getElem (by rw [rotateWord_length] at hlt_t; exact hlt_t)] at h1
    have h2 := Option.some.inj h1
    rw [rotateWord_getElem] at h2
    have hmod : (d + t % (posT4Rel1 m).length) % (posT4Rel1 m).length =
        (d + t) % (posT4Rel1 m).length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [hmod] using h2
  have hseam_iff : ∀ t : ℕ,
      ((posT4Rel1 m)[(d + t) % (posT4Rel1 m).length]'(Nat.mod_lt _ (by omega)) = g0 ∧
       (posT4Rel1 m)[(d + t + 1) % (posT4Rel1 m).length]'(Nat.mod_lt _ (by omega)) = g0) ↔
      ((posT4Rel1 m)[t % (posT4Rel1 m).length]'(Nat.mod_lt _ (by omega)) = g0 ∧
       (posT4Rel1 m)[(t + 1) % (posT4Rel1 m).length]'(Nat.mod_lt _ (by omega)) = g0) := by
    intro t
    have h1 := hagree t
    have h2 := hagree (t + 1)
    rw [show d + (t + 1) = d + t + 1 by omega] at h2
    rw [h1, h2]
  -- First seam from 0 is at 2; first seam from d is at `2*a + 2 - j`.
  have hd_first : 2 * a + 2 - j = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hseamd.2.1
      have h1' : (posT4Rel1 m)[(d + (2 * a + 2 - j)) % (posT4Rel1 m).length]'(
            Nat.mod_lt _ (by omega)) = g0 ∧
          (posT4Rel1 m)[(d + (2 * a + 2 - j) + 1) % (posT4Rel1 m).length]'(
            Nat.mod_lt _ (by omega)) = g0 := by
        simpa only [← hd_eq] using h1
      have h2 := (hseam_iff (2 * a + 2 - j)).mp h1'
      exact hseam0.1 (2 * a + 2 - j) hlt (by simpa using h2)
    · have h1 := (hseam_iff 2).mpr (by simpa using hseam0.2.1)
      exact hseamd.1 2 hgt (by simpa only [hd_eq] using h1)
  -- Second seam from 0 is at `2 + (2 * 1 + 3) = 7`; from d is at `2 + (2 * ((a + 1) % m) + 3)`.
  have hb0 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
  have hb_eq : (a + 1) % m = 1 := by
    by_contra hne
    have hlt_or : 2 * ((a + 1) % m) + 3 < 5 ∨ 5 < 2 * ((a + 1) % m) + 3 := by omega
    rcases hlt_or with hlt | hgt
    · have h1 := hseamd.2.2.2
      have h1' : (posT4Rel1 m)[(d + (2 + (2 * ((a + 1) % m) + 3))) % (posT4Rel1 m).length]'(
            Nat.mod_lt _ (by omega)) = g0 ∧
          (posT4Rel1 m)[(d + (2 + (2 * ((a + 1) % m) + 3)) + 1) % (posT4Rel1 m).length]'(
            Nat.mod_lt _ (by omega)) = g0 := by
        simpa only [← hd_eq, hd_first, Nat.add_assoc] using h1
      have h2 := (hseam_iff (2 + (2 * ((a + 1) % m) + 3))).mp h1'
      exact hseam0.2.2.1 (2 * ((a + 1) % m) + 3) (by omega) (by rw [hb0]; omega) (by simpa using h2)
    · have h1 := hseam0.2.2.2
      rw [hb0] at h1
      have h2 := (hseam_iff (2 + 5)).mpr (by simpa using h1)
      have hidx1 : (d + (2 + 5)) % (posT4Rel1 m).length =
          (a * (a + 2) + j + (2 * a + 2 - j) + 5) % (posT4Rel1 m).length := by
        have hsum : d + (2 + 5) = a * (a + 2) + j + (2 * a + 2 - j) + 5 := by omega
        rw [hsum]
      have hidx2 : (d + (2 + 5) + 1) % (posT4Rel1 m).length =
          (a * (a + 2) + j + (2 * a + 2 - j) + 5 + 1) % (posT4Rel1 m).length := by
        have hsum : d + (2 + 5) + 1 = a * (a + 2) + j + (2 * a + 2 - j) + 5 + 1 := by omega
        rw [hsum]
      exact hseamd.2.2.1 5 (by omega) hgt (by simpa only [hidx1, hidx2] using h2)
  have ha0 : a = 0 := by
    by_cases ham : a + 1 < m
    · rw [Nat.mod_eq_of_lt ham] at hb_eq; omega
    · have : a + 1 = m := by omega
      rw [this, Nat.mod_self] at hb_eq; omega
  have hj0 : j = 0 := by omega
  subst ha0; subst hj0
  simp at hd_eq
  omega

/-- No nontrivial cyclic rotation fixes `posT4Rel2 m` (`m ≥ 2`). -/
lemma no_nontrivial_rotate_posT4Rel2 (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd0 : 0 < d)
    (hdlt : d < (posT4Rel2 m).length) :
    rotateWord (posT4Rel2 m) d ≠ posT4Rel2 m := by
  intro hfix
  rw [posT4Rel2_eq_map_swapAB, rotateWord_map] at hfix
  have hfix1 : rotateWord (posT4Rel1 m) d = posT4Rel1 m :=
    List.map_injective_iff.mpr swapAB_injective hfix
  rw [posT4Rel2_length, ← posT4Rel1_length] at hdlt
  exact no_nontrivial_rotate_posT4Rel1 m hm d hd0 hdlt hfix1

/-- Case `(rel1, rel1)`: any common prefix of two distinct rotations of `posT4Rel1 m` (`m ≥ 3`)
has length at most `4 * m - 4`. -/
lemma piece_bound_rel1_rel1 (m : ℕ) (hm : 3 ≤ m) {k₁ k₂ : ℕ} {p : Word 2}
    (hne : rotateWord (posT4Rel1 m) k₁ ≠ rotateWord (posT4Rel1 m) k₂)
    (hp₁ : p <+: rotateWord (posT4Rel1 m) k₁)
    (hp₂ : p <+: rotateWord (posT4Rel1 m) k₂) :
    p.length ≤ 4 * m - 4 := by
  by_contra hgt
  have hplen : 4 * m - 3 ≤ p.length := by omega
  let L := (posT4Rel1 m).length
  have hL : L = m * (m + 2) := posT4Rel1_length m
  have hLpos : 0 < L := by rw [hL]; nlinarith
  have hk_ne : k₁ % L ≠ k₂ % L := by
    intro heq
    apply hne
    rw [← rotateWord_mod, ← rotateWord_mod (posT4Rel1 m) k₂, heq]
  obtain ⟨a₁, j₁, ha₁, hj₁, hs₁⟩ :=
    decompose_block_index m (k₁ % L) (by rw [← hL]; exact Nat.mod_lt k₁ hLpos)
  obtain ⟨a₂, j₂, ha₂, hj₂, hs₂⟩ :=
    decompose_block_index m (k₂ % L) (by rw [← hL]; exact Nat.mod_lt k₂ hLpos)
  have hseam₁ := posT4Rel1_seam_at_offset m (by omega) a₁ j₁ ha₁ hj₁
  have hseam₂ := posT4Rel1_seam_at_offset m (by omega) a₂ j₂ ha₂ hj₂
  have hpref_get : ∀ (k : ℕ) (hp : p <+: rotateWord (posT4Rel1 m) k) (t : ℕ)
      (ht : t < p.length),
      p[t]'ht = (posT4Rel1 m)[(k % L + t) % L]'(Nat.mod_lt _ hLpos) := by
    intro k hp t ht
    rw [List.IsPrefix.getElem hp ht, rotateWord_getElem]
    congr 1
    calc (k + t) % L
      _ = (k % L + t % L) % L := Nat.add_mod _ _ _
      _ = (k % L % L + t % L) % L := by rw [Nat.mod_mod]
      _ = (k % L + t) % L := (Nat.add_mod _ _ _).symm
  have hseam_p_iff : ∀ (t : ℕ), t + 1 < p.length →
      (((posT4Rel1 m)[(k₁ % L + t) % L]'(Nat.mod_lt _ hLpos) = g0 ∧
        (posT4Rel1 m)[(k₁ % L + t + 1) % L]'(Nat.mod_lt _ hLpos) = g0) ↔
       ((posT4Rel1 m)[(k₂ % L + t) % L]'(Nat.mod_lt _ hLpos) = g0 ∧
        (posT4Rel1 m)[(k₂ % L + t + 1) % L]'(Nat.mod_lt _ hLpos) = g0)) := by
    intro t ht
    have h1a := hpref_get k₁ hp₁ t (by omega)
    have h1b := hpref_get k₁ hp₁ (t + 1) ht
    have h2a := hpref_get k₂ hp₂ t (by omega)
    have h2b := hpref_get k₂ hp₂ (t + 1) ht
    rw [show k₁ % L + (t + 1) = k₁ % L + t + 1 by omega] at h1b
    rw [show k₂ % L + (t + 1) = k₂ % L + t + 1 by omega] at h2b
    rw [← h1a, ← h1b, ← h2a, ← h2b]
  let d₁ := 2 * a₁ + 2 - j₁
  let d₂ := 2 * a₂ + 2 - j₂
  have hd₁_lt : d₁ + 1 < p.length := by dsimp [d₁]; omega
  have hd₂_lt : d₂ + 1 < p.length := by dsimp [d₂]; omega
  have hd_eq : d₁ = d₂ := by
    by_contra hne_d
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · have h1 := hseam₁.2.1
      rw [← hs₁] at h1
      have h2 := (hseam_p_iff d₁ hd₁_lt).mp h1
      rw [hs₂] at h2
      exact hseam₂.1 d₁ hlt h2
    · have h2 := hseam₂.2.1
      rw [← hs₂] at h2
      have h1 := (hseam_p_iff d₂ hd₂_lt).mpr h2
      rw [hs₁] at h1
      exact hseam₁.1 d₂ hgt h1
  have ha_ne : a₁ ≠ a₂ := by
    intro haeq
    have hj_eq : j₁ = j₂ := by
      have : 2 * a₁ + 2 - j₁ = 2 * a₂ + 2 - j₂ := hd_eq
      omega
    exact hk_ne (by rw [hs₁, hs₂, haeq, hj_eq])
  let b₁ := (a₁ + 1) % m
  let b₂ := (a₂ + 1) % m
  have hb_ne : b₁ ≠ b₂ := by
    intro hbeq
    dsimp [b₁, b₂] at hbeq
    apply ha_ne
    by_cases h1 : a₁ + 1 < m <;> by_cases h2 : a₂ + 1 < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hbeq; omega
    · have : a₂ + 1 = m := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hbeq; omega
    · have : a₁ + 1 = m := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hbeq; omega
    · omega
  let L₁ := 2 * b₁ + 3
  let L₂ := 2 * b₂ + 3
  have hbound : d₁ + min L₁ L₂ + 1 < p.length := by
    have hd_le₁ : d₁ ≤ 2 * a₁ + 2 := by dsimp [d₁]; omega
    have hd_le₂ : d₁ ≤ 2 * a₂ + 2 := by rw [hd_eq]; dsimp [d₂]; omega
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · by_cases ha2_top : a₂ + 1 < m
      · have hb1_eq : b₁ = a₁ + 1 := Nat.mod_eq_of_lt (by omega)
        have hmin : min L₁ L₂ ≤ L₁ := min_le_left _ _
        dsimp [L₁] at hmin
        rw [hb1_eq] at hmin
        omega
      · have ha2_eq : a₂ + 1 = m := by omega
        have hb2_eq : b₂ = 0 := by dsimp [b₂]; rw [ha2_eq, Nat.mod_self]
        have hmin : min L₁ L₂ ≤ L₂ := min_le_right _ _
        dsimp [L₂] at hmin
        rw [hb2_eq] at hmin
        omega
    · by_cases ha1_top : a₁ + 1 < m
      · have hb2_eq : b₂ = a₂ + 1 := Nat.mod_eq_of_lt (by omega)
        have hmin : min L₁ L₂ ≤ L₂ := min_le_right _ _
        dsimp [L₂] at hmin
        rw [hb2_eq] at hmin
        omega
      · have ha1_eq : a₁ + 1 = m := by omega
        have hb1_eq : b₁ = 0 := by dsimp [b₁]; rw [ha1_eq, Nat.mod_self]
        have hmin : min L₁ L₂ ≤ L₁ := min_le_left _ _
        dsimp [L₁] at hmin
        rw [hb1_eq] at hmin
        omega
  rcases lt_or_gt_of_ne (show L₁ ≠ L₂ by dsimp [L₁, L₂]; omega) with hLlt | hLgt
  · have hmin_eq : min L₁ L₂ = L₁ := min_eq_left hLlt.le
    rw [hmin_eq] at hbound
    have h1 := hseam₁.2.2.2
    have h1' : (posT4Rel1 m)[(k₁ % L + (d₁ + L₁)) % L]'(Nat.mod_lt _ hLpos) = g0 ∧
        (posT4Rel1 m)[(k₁ % L + (d₁ + L₁) + 1) % L]'(Nat.mod_lt _ hLpos) = g0 := by
      have ha1 : k₁ % L + (d₁ + L₁) = a₁ * (a₁ + 2) + j₁ + d₁ + L₁ := by
        rw [hs₁]; omega
      have ha2 : k₁ % L + (d₁ + L₁) + 1 = a₁ * (a₁ + 2) + j₁ + d₁ + L₁ + 1 := by
        rw [hs₁]; omega
      simpa only [ha1, ha2] using h1
    have h2 := (hseam_p_iff (d₁ + L₁) hbound).mp h1'
    have hb1 : k₂ % L + (d₁ + L₁) = a₂ * (a₂ + 2) + j₂ + d₂ + L₁ := by
      rw [hs₂, hd_eq]; omega
    have hb2 : k₂ % L + (d₁ + L₁) + 1 = a₂ * (a₂ + 2) + j₂ + d₂ + L₁ + 1 := by
      rw [hs₂, hd_eq]; omega
    exact hseam₂.2.2.1 L₁ (by dsimp [L₁]; omega) hLlt (by simpa only [hb1, hb2] using h2)
  · have hmin_eq : min L₁ L₂ = L₂ := min_eq_right hLgt.le
    rw [hmin_eq] at hbound
    have h2 := hseam₂.2.2.2
    have h2' : (posT4Rel1 m)[(k₂ % L + (d₁ + L₂)) % L]'(Nat.mod_lt _ hLpos) = g0 ∧
        (posT4Rel1 m)[(k₂ % L + (d₁ + L₂) + 1) % L]'(Nat.mod_lt _ hLpos) = g0 := by
      have hb1 : k₂ % L + (d₁ + L₂) = a₂ * (a₂ + 2) + j₂ + d₂ + L₂ := by
        rw [hs₂, hd_eq]; omega
      have hb2 : k₂ % L + (d₁ + L₂) + 1 = a₂ * (a₂ + 2) + j₂ + d₂ + L₂ + 1 := by
        rw [hs₂, hd_eq]; omega
      simpa only [hb1, hb2] using h2
    have h1 := (hseam_p_iff (d₁ + L₂) hbound).mpr h2'
    have ha1 : k₁ % L + (d₁ + L₂) = a₁ * (a₁ + 2) + j₁ + d₁ + L₂ := by
      rw [hs₁]; omega
    have ha2 : k₁ % L + (d₁ + L₂) + 1 = a₁ * (a₁ + 2) + j₁ + d₁ + L₂ + 1 := by
      rw [hs₁]; omega
    exact hseam₁.2.2.1 L₂ (by dsimp [L₂]; omega) hLgt (by simpa only [ha1, ha2] using h1)

/-- Case `(rel1, rel2)`: any common prefix of a rotation of `posT4Rel1 m` and a rotation of
`posT4Rel2 m` (`m ≥ 3`) has length at most `2 * m + 1 ≤ 4 * m - 4`. -/
lemma piece_bound_rel1_rel2 (m : ℕ) (hm : 3 ≤ m) {k₁ k₂ : ℕ} {p : Word 2}
    (hp₁ : p <+: rotateWord (posT4Rel1 m) k₁)
    (hp₂ : p <+: rotateWord (posT4Rel2 m) k₂) :
    p.length ≤ 4 * m - 4 := by
  by_contra hgt
  have hplen : 2 * m + 2 ≤ p.length := by omega
  let L := (posT4Rel1 m).length
  have hL : L = m * (m + 2) := posT4Rel1_length m
  have hL2 : (posT4Rel2 m).length = L := by rw [posT4Rel2_length, hL]
  have hLpos : 0 < L := by rw [hL]; nlinarith
  obtain ⟨a, j, ha, hj, hs⟩ :=
    decompose_block_index m (k₁ % L) (by rw [← hL]; exact Nat.mod_lt k₁ hLpos)
  have hseam := (posT4Rel1_seam_at_offset m (by omega) a j ha hj).2.1
  let d := 2 * a + 2 - j
  have hd_lt : d + 1 < p.length := by dsimp [d]; omega
  have h1a : p[d]'(by omega) = (posT4Rel1 m)[(k₁ % L + d) % L]'(Nat.mod_lt _ hLpos) := by
    rw [List.IsPrefix.getElem hp₁ (by omega), rotateWord_getElem]
    congr 1
    calc (k₁ + d) % L
      _ = (k₁ % L + d % L) % L := Nat.add_mod _ _ _
      _ = (k₁ % L % L + d % L) % L := by rw [Nat.mod_mod]
      _ = (k₁ % L + d) % L := (Nat.add_mod _ _ _).symm
  have h1b : p[d + 1]'hd_lt = (posT4Rel1 m)[(k₁ % L + d + 1) % L]'(Nat.mod_lt _ hLpos) := by
    rw [List.IsPrefix.getElem hp₁ hd_lt, rotateWord_getElem]
    congr 1
    calc (k₁ + (d + 1)) % L
      _ = (k₁ % L + (d + 1) % L) % L := Nat.add_mod _ _ _
      _ = (k₁ % L % L + (d + 1) % L) % L := by rw [Nat.mod_mod]
      _ = (k₁ % L + (d + 1)) % L := (Nat.add_mod _ _ _).symm
      _ = (k₁ % L + d + 1) % L := by rw [Nat.add_assoc]
  have hp_g0 : p[d]'(by omega) = g0 ∧ p[d + 1]'hd_lt = g0 := by
    rw [h1a, h1b]
    simpa only [hs] using hseam
  have h2a : p[d]'(by omega) = (posT4Rel2 m)[(k₂ + d) % (posT4Rel2 m).length]'(
      Nat.mod_lt _ (by rw [hL2]; exact hLpos)) := by
    rw [List.IsPrefix.getElem hp₂ (by omega), rotateWord_getElem]
  have h2b : p[d + 1]'hd_lt = (posT4Rel2 m)[((k₂ + d) % (posT4Rel2 m).length + 1) %
      (posT4Rel2 m).length]'(Nat.mod_lt _ (by rw [hL2]; exact hLpos)) := by
    rw [List.IsPrefix.getElem hp₂ hd_lt, rotateWord_getElem]
    congr 1
    rw [Nat.add_mod ((k₂ + d) % _), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [h2a, h2b] at hp_g0
  exact posT4Rel2_no_adj_g0 m (by omega) ((k₂ + d) % (posT4Rel2 m).length)
    (Nat.mod_lt _ (by rw [hL2]; exact hLpos)) hp_g0

/-- Uniform piece-length bound for `posT4Rels m` (`m ≥ 3`): every piece has length at most
`4 * m - 4`. -/
theorem posT4Rels_piece_bound (m : ℕ) (hm : 3 ≤ m) (p : Word 2)
    (hp : IsPiece (posT4Rels m) p) :
    p.length ≤ 4 * m - 4 := by
  have hpos_piece : ∀ {r₁₀ r₂₀ : Word 2} {k₁ k₂ : ℕ} {q : Word 2},
      r₁₀ ∈ posT4Rels m → r₂₀ ∈ posT4Rels m →
      rotateWord r₁₀ k₁ ≠ rotateWord r₂₀ k₂ →
      q <+: rotateWord r₁₀ k₁ → q <+: rotateWord r₂₀ k₂ →
      q.length ≤ 4 * m - 4 := by
    intro r₁₀ r₂₀ k₁ k₂ q hr₁ hr₂ hne hq₁ hq₂
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact piece_bound_rel1_rel1 m hm hne hq₁ hq₂
    · exact piece_bound_rel1_rel2 m hm hq₁ hq₂
    · exact piece_bound_rel1_rel2 m hm hq₂ hq₁
    · -- `(rel2, rel2)` reduces to `(rel1, rel1)` via `swapAB`.
      simp only [posT4Rel2_eq_map_swapAB, rotateWord_map] at hne hq₁ hq₂
      have hne1 : rotateWord (posT4Rel1 m) k₁ ≠ rotateWord (posT4Rel1 m) k₂ :=
        fun heq ↦ hne (congrArg (List.map swapAB) heq)
      have hq₁' : q.map swapAB <+: rotateWord (posT4Rel1 m) k₁ := by
        rcases hq₁ with ⟨t, ht⟩
        refine ⟨t.map swapAB, ?_⟩
        have h := congrArg (List.map swapAB) ht
        simpa only [List.map_append, List.map_map, Function.comp_def, swapAB_involutive,
          List.map_id'] using h
      have hq₂' : q.map swapAB <+: rotateWord (posT4Rel1 m) k₂ := by
        rcases hq₂ with ⟨t, ht⟩
        refine ⟨t.map swapAB, ?_⟩
        have h := congrArg (List.map swapAB) ht
        simpa only [List.map_append, List.map_map, Function.comp_def, swapAB_involutive,
          List.map_id'] using h
      simpa using piece_bound_rel1_rel1 m hm hne1 hq₁' hq₂'
  have hopp : ∀ {r₁₀ r₂₀ : Word 2} {k₁ k₂ : ℕ},
      r₁₀ ∈ posT4Rels m → r₂₀ ∈ posT4Rels m →
      p <+: rotateWord r₁₀ k₁ → p <+: rotateWord (wordInv r₂₀) k₂ →
      p.length ≤ 4 * m - 4 := by
    intro r₁₀ r₂₀ k₁ k₂ hr₁₀ hr₂₀ hp₁ hp₂
    cases p with
    | nil => simp
    | cons a rest =>
      exfalso
      have h1 : a.2 = true :=
        posT4Rels_positive m r₁₀ hr₁₀ a (mem_of_mem_rotateWord (hp₁.subset (by simp)))
      have ha2 : a ∈ wordInv r₂₀ := mem_of_mem_rotateWord (hp₂.subset (by simp))
      unfold wordInv at ha2
      rw [List.mem_reverse, List.mem_map] at ha2
      rcases ha2 with ⟨l₀, hl₀, rfl⟩
      have h2 := posT4Rels_positive m r₂₀ hr₂₀ l₀ hl₀
      simp [h2] at h1
  rcases hp with ⟨r₁, ⟨r₁₀, hr₁₀, k₁, rfl | rfl⟩,
    r₂, ⟨r₂₀, hr₂₀, k₂, rfl | rfl⟩, hne, hp₁, hp₂⟩
  · exact hpos_piece hr₁₀ hr₂₀ hne hp₁ hp₂
  · exact hopp hr₁₀ hr₂₀ hp₁ hp₂
  · exact hopp hr₂₀ hr₁₀ hp₂ hp₁
  · obtain ⟨k₁', k₂', hne', hp₁', hp₂'⟩ := piece_wordInv_of_prefix_inv hne hp₁ hp₂
    simpa [wordInv_length] using hpos_piece hr₁₀ hr₂₀ hne' hp₁' hp₂'

/-- `NoProperPower (posT4Rels m)` for all `m ≥ 3`. -/
theorem posT4Rels_noProperPower (m : ℕ) (hm : 3 ≤ m) : NoProperPower (posT4Rels m) := by
  apply noProperPower_of_no_nontrivial_rotate (posT4Rels m)
  · intro r hr
    refine ⟨?_, isCyclicallyReduced_of_positive (posT4Rels_positive m r hr)⟩
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro h; have := posT4Rel1_length m; rw [h] at this; simp at this; nlinarith
    · intro h; have := posT4Rel2_length m; rw [h] at this; simp at this; nlinarith
  · intro r hr d hd0 hdlt
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact no_nontrivial_rotate_posT4Rel1 m (by omega) d hd0 hdlt
    · exact no_nontrivial_rotate_posT4Rel2 m (by omega) d hd0 hdlt

/-! ### Part 5: Headline theorem `posT4Rels_smallCancellation_and_t4` -/

private lemma symmetrized_posT4Rels_length (m : ℕ) {r : Word 2}
    (hr : r ∈ Symmetrized (posT4Rels m)) : r.length = m * (m + 2) := by
  have hlen : ∀ r₀ ∈ posT4Rels m, r₀.length = m * (m + 2) := by
    intro r₀ hr₀
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₀
    rcases hr₀ with rfl | rfl <;> [exact posT4Rel1_length m; exact posT4Rel2_length m]
  rcases hr with ⟨r₀, hr₀, k, rfl | rfl⟩
  · rw [rotateWord_length]; exact hlen r₀ hr₀
  · rw [rotateWord_length, wordInv_length]; exact hlen r₀ hr₀

private lemma flatten_length_le_of_forall_le {α : Type*} {ps : List (List α)} {B : ℕ}
    (h : ∀ u ∈ ps, u.length ≤ B) : ps.flatten.length ≤ ps.length * B := by
  induction ps with
  | nil => simp
  | cons u rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hu := h u (by simp)
    have hrest := ih (fun v hv ↦ h v (by simp [hv]))
    nlinarith

theorem posT4Rels_smallCancellation_and_t4_proved :
    (∀ m : ℕ, 1 ≤ m → IsPositiveRels (posT4Rels m) ∧ SatisfiesT (posT4Rels m) 4) ∧
    (∀ m : ℕ, 3 ≤ m →
      (posT4Rel1 m).length = m * (m + 2) ∧
      (posT4Rel2 m).length = m * (m + 2) ∧
      NoProperPower (posT4Rels m) ∧
      (∀ p : Word 2, IsPiece (posT4Rels m) p → p.length ≤ 4 * m - 4) ∧
      (∀ lam : ℚ, 4 * ((m : ℚ) - 1) < lam * ((m : ℚ) * ((m : ℚ) + 2)) →
        SatisfiesCPrime (posT4Rels m) lam) ∧
      (13 ≤ m → SatisfiesCPrime (posT4Rels m) (1 / 4)) ∧
      (21 ≤ m → SatisfiesCPrime (posT4Rels m) (1 / 6)) ∧
      (29 ≤ m → SatisfiesCPrime (posT4Rels m) (1 / 8)) ∧
      (∀ p : ℕ, 4 * (m - 1) * (p - 1) < m * (m + 2) → SatisfiesC (posT4Rels m) p)) := by
  refine ⟨fun m _ ↦ ⟨posT4Rels_positive m,
    satisfiesT4_of_positive _ (posT4Rels_positive m)⟩, ?_⟩
  intro m hm
  have hcr : ∀ r ∈ posT4Rels m, r ≠ [] ∧ IsCyclicallyReduced r := fun r hr ↦ by
    refine ⟨?_, isCyclicallyReduced_of_positive (posT4Rels_positive m r hr)⟩
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro h; have := posT4Rel1_length m; rw [h] at this; simp at this; nlinarith
    · intro h; have := posT4Rel2_length m; rw [h] at this; simp at this; nlinarith
  have hcprime : ∀ lam : ℚ, 4 * ((m : ℚ) - 1) < lam * ((m : ℚ) * ((m : ℚ) + 2)) →
      SatisfiesCPrime (posT4Rels m) lam := by
    intro lam hlam
    have hm_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hnum_pos : (0 : ℚ) < 4 * ((m : ℚ) - 1) := by linarith
    have hden_pos : (0 : ℚ) < (m : ℚ) * ((m : ℚ) + 2) := by nlinarith
    have hpos_lam : 0 < lam := by nlinarith
    refine ⟨hpos_lam, hcr, fun r hr p hp _ ↦ ?_⟩
    have hplen : p.length ≤ 4 * m - 4 := posT4Rels_piece_bound m hm p hp
    have hrlen : r.length = m * (m + 2) := symmetrized_posT4Rels_length m hr
    have hpq : (p.length : ℚ) ≤ 4 * ((m : ℚ) - 1) := by
      have h1 : (p.length : ℚ) ≤ ((4 * m - 4 : ℕ) : ℚ) := by exact_mod_cast hplen
      have h2 : ((4 * m - 4 : ℕ) : ℚ) = 4 * ((m : ℚ) - 1) := by
        have hle : 4 ≤ 4 * m := by omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      linarith
    have hrq : (r.length : ℚ) = (m : ℚ) * ((m : ℚ) + 2) := by
      rw [hrlen]; push_cast; ring
    rw [hrq]
    exact lt_of_le_of_lt hpq hlam
  refine ⟨posT4Rel1_length m, posT4Rel2_length m, posT4Rels_noProperPower m hm,
    posT4Rels_piece_bound m hm, hcprime, ?_, ?_, ?_, ?_⟩
  · intro hm13; apply hcprime; have : (13 : ℚ) ≤ m := (by exact_mod_cast hm13); nlinarith
  · intro hm21; apply hcprime; have : (21 : ℚ) ≤ m := (by exact_mod_cast hm21); nlinarith
  · intro hm29; apply hcprime; have : (29 : ℚ) ≤ m := (by exact_mod_cast hm29); nlinarith
  · intro p hp
    refine ⟨hcr, fun r hr ps hps hflat ↦ ?_⟩
    have hbound : m * (m + 2) ≤ ps.length * (4 * (m - 1)) := by
      rw [← symmetrized_posT4Rels_length m hr, ← hflat, show 4 * (m - 1) = 4 * m - 4 by omega]
      exact flatten_length_le_of_forall_le (fun u hu ↦ posT4Rels_piece_bound m hm u (hps u hu))
    by_contra hlt
    have hmul := Nat.mul_le_mul_right (4 * (m - 1)) (show ps.length ≤ p - 1 by omega)
    nlinarith

end T4UP.Proof
