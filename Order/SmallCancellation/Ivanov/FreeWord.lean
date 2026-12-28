/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.Statement
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# General Word, Rotation, and Free-Group Reduction Lemmas

Reusable lemmas on cyclic rotations (`rotateList` / `rotateWord`), free reduction
(`IsFreelyReduced`), cyclic reduction (`IsCyclicallyReduced`), and proper powers in
`FreeGroup (Fin n)`, shared across `Ivanov.PieceBound`, `Ivanov.Greendlinger`, and
`Ivanov.Torsion`.
-/

@[expose] public section

namespace Ivanov.Proof

open Classify

/-! ### Section 1: Polymorphic cyclic rotation `rotateList` -/

/-- Polymorphic cyclic left rotation of a list, agreeing definitionally with `rotateWord` on
`Word n`. -/
def rotateList {α : Type*} (w : List α) (k : ℕ) : List α :=
  if w.isEmpty then []
  else
    let k' := k % w.length
    w.drop k' ++ w.take k'

lemma rotateWord_eq_rotateList {n : ℕ} (w : Word n) (k : ℕ) :
    rotateWord w k = rotateList w k := rfl

lemma rotateList_length {α : Type*} (w : List α) (k : ℕ) :
    (rotateList w k).length = w.length := by
  unfold rotateList
  split_ifs with h
  · rw [List.isEmpty_iff.mp h]
  · have hpos : 0 < w.length := List.length_pos_iff.mpr (by intro hw; simp [hw] at h)
    have hlt : k % w.length < w.length := Nat.mod_lt k hpos
    simp only [List.length_append, List.length_drop, List.length_take]
    omega

lemma rotateList_getElem {α : Type*} (w : List α) (k i : ℕ) (hi : i < (rotateList w k).length) :
    (rotateList w k)[i]'hi =
      w[(k + i) % w.length]'(Nat.mod_lt _ (by
        rw [rotateList_length] at hi; exact Nat.zero_lt_of_lt hi)) := by
  have hw_len : 0 < w.length := by
    rw [rotateList_length] at hi; exact Nat.zero_lt_of_lt hi
  have hne : w.isEmpty = false := by
    cases w with
    | nil => simp at hw_len
    | cons _ _ => rfl
  have hi' : i < w.length := by rwa [rotateList_length] at hi
  have hrot : rotateList w k = w.drop (k % w.length) ++ w.take (k % w.length) := by
    simp [rotateList, hne]
  have hk' : k % w.length < w.length := Nat.mod_lt k hw_len
  have hmod_add : (k + i) % w.length = (k % w.length + i) % w.length := by
    rw [Nat.add_mod, Nat.add_mod (k % w.length) i, Nat.mod_eq_of_lt hk']
  rw [List.getElem_of_eq hrot _, List.getElem_append]
  split_ifs with h
  · simp only [List.length_drop] at h
    rw [List.getElem_drop]
    congr 1
    have h1 : (k % w.length + i) % w.length = k % w.length + i := Nat.mod_eq_of_lt (by omega)
    rw [hmod_add, h1]
  · simp only [List.length_drop] at h
    rw [List.getElem_take]
    congr 1
    have h1 : (k % w.length + i) % w.length = k % w.length + i - w.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_add, h1, List.length_drop]
    omega

lemma rotateList_map {α β : Type*} (f : α → β) (w : List α) (k : ℕ) :
    rotateList (w.map f) k = (rotateList w k).map f := by
  apply List.ext_getElem
  · simp [rotateList_length]
  · intro i h1 h2
    rw [rotateList_getElem, List.getElem_map, List.getElem_map, rotateList_getElem]
    simp

lemma rotateList_rotateList {α : Type*} (w : List α) (k₁ k₂ : ℕ) :
    rotateList (rotateList w k₁) k₂ = rotateList w (k₁ + k₂) := by
  apply List.ext_getElem
  · simp [rotateList_length]
  · intro i h1 h2
    rw [rotateList_getElem, rotateList_getElem, rotateList_getElem]
    simp only [rotateList_length]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma rotateList_mod {α : Type*} (w : List α) (k : ℕ) :
    rotateList w (k % w.length) = rotateList w k := by
  apply List.ext_getElem
  · simp [rotateList_length]
  · intro i h1 h2
    rw [rotateList_getElem, rotateList_getElem]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma rotateList_zero {α : Type*} (w : List α) : rotateList w 0 = w := by
  apply List.ext_getElem
  · simp [rotateList_length]
  · intro i h1 h2
    rw [rotateList_getElem]
    simp [Nat.mod_eq_of_lt h2]

lemma rotateList_length_self {α : Type*} (w : List α) : rotateList w w.length = w := by
  rw [← rotateList_mod, Nat.mod_self, rotateList_zero]

lemma rotateList_reverse {α : Type*} (w : List α) (k : ℕ) :
    rotateList w.reverse k = (rotateList w (w.length - k % w.length)).reverse := by
  apply List.ext_getElem
  · simp [rotateList_length]
  · intro i h1 h2
    have hlen : 0 < w.length := by
      rw [rotateList_length, List.length_reverse] at h1; exact Nat.zero_lt_of_lt h1
    have hi : i < w.length := by rwa [rotateList_length, List.length_reverse] at h1
    rw [rotateList_getElem, List.getElem_reverse, List.getElem_reverse, rotateList_getElem]
    simp only [List.length_reverse, rotateList_length]
    congr 1
    set k' := k % w.length
    have hk' : k' < w.length := Nat.mod_lt k hlen
    have hmod1 : (k + i) % w.length = (k' + i) % w.length := by
      rw [Nat.add_mod, Nat.add_mod k' i, Nat.mod_eq_of_lt hk']
    rw [hmod1]
    by_cases hlt : k' + i < w.length
    · rw [Nat.mod_eq_of_lt hlt]
      have hsum : w.length - k' + (w.length - 1 - i) = w.length + (w.length - 1 - (k' + i)) := by
        omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hge : w.length ≤ k' + i := by omega
      have hmod2 : (k' + i) % w.length = k' + i - w.length := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2]
      have hsum : w.length - k' + (w.length - 1 - i) = w.length - 1 - (k' + i - w.length) := by
        omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]

lemma rotateList_add_cancel {α : Type*} (w : List α) (s t : ℕ) :
    rotateList w (s + t + (w.length - s % w.length)) = rotateList w t := by
  by_cases hw : w = []
  · subst hw; simp [rotateList]
  · have hN_pos : 0 < w.length := List.length_pos_iff.mpr hw
    rw [← rotateList_mod, ← rotateList_mod w t]
    congr 1
    set N := w.length
    have hs : s % N < N := Nat.mod_lt s hN_pos
    have hdiv : (s + (N - s % N)) % N = 0 := by
      have h1 : s = N * (s / N) + s % N := (Nat.div_add_mod s N).symm
      have h2 : s + (N - s % N) = N * (s / N + 1) := by
        rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    have hrearr : s + t + (N - s % N) = (s + (N - s % N)) + t := by omega
    rw [hrearr, Nat.add_mod, hdiv, zero_add, Nat.mod_mod]

lemma prefix_rotateList_of_suffix {α : Type*} {p w : List α} (hsuf : p <:+ w) :
    p <+: rotateList w (w.length - p.length) := by
  obtain ⟨u, rfl⟩ := hsuf
  have hlen : (u ++ p).length - p.length = u.length := by simp
  rw [hlen]
  by_cases hne : u ++ p = []
  · have hp : p = [] := (List.append_eq_nil_iff.mp hne).2
    subst hp; simp
  · have hempty : (u ++ p).isEmpty = false := by
      cases h : u ++ p with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [rotateList, hempty, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : p = []
    · subst hp; simp
    · have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp
      have hmod : u.length % (u ++ p).length = u.length := by
        apply Nat.mod_eq_of_lt; simp; omega
      rw [hmod, List.drop_left, List.take_left]
      exact List.prefix_append p u

/-! ### Section 2: Free reduction, cyclic reduction, and proper powers in `FreeGroup (Fin n)` -/

/-- A word is freely reduced if no two adjacent letters are formal inverses. -/
def IsFreelyReduced {n : ℕ} (w : Word n) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length),
    isInvLetter (w[i]'(by omega)) (w[i + 1]'hi) = false

lemma isFreelyReduced_of_isCyclicallyReduced {n : ℕ} {w : Word n} (h : IsCyclicallyReduced w) :
    IsFreelyReduced w := by
  intro i hi
  have hi' : i < w.length := by omega
  have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt hi
  simpa [hmod] using h i hi'

lemma isInvLetter_eq_false_iff {n : ℕ} {x y : Fin n × Bool} :
    isInvLetter x y = false ↔ ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
  simp [isInvLetter]

lemma isInvLetter_symm {n : ℕ} (x y : Fin n × Bool) :
    isInvLetter x y = isInvLetter y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  by_cases h : x1 = y1
  · subst h; cases x2 <;> cases y2 <;> simp [isInvLetter]
  · have hne1 : (x1 == y1) = false := beq_false_of_ne h
    have hne2 : (y1 == x1) = false := beq_false_of_ne (Ne.symm h)
    simp [isInvLetter, hne1, hne2]

lemma isFreelyReduced_cons_iff {n : ℕ} {a b : Fin n × Bool} {w : Word n} :
    IsFreelyReduced (a :: b :: w) ↔ isInvLetter a b = false ∧ IsFreelyReduced (b :: w) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi ↦ ?_⟩
    exact h (i + 1) (by simpa using hi)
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
      have hih : FreeGroup.reduce (b :: tail) = b :: tail := ih hrest
      rw [FreeGroup.reduce.cons, hih]
      dsimp only
      split_ifs with hcond
      · rcases hcond with ⟨h1, h2⟩
        exact absurd ⟨h1, h2⟩ (isInvLetter_eq_false_iff.mp hab)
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

lemma isFreelyReduced_append {n : ℕ} {u v : Word n}
    (hu : IsFreelyReduced u) (hv : IsFreelyReduced v)
    (hjoin : ∀ (hu' : u ≠ []) (hv' : v ≠ []),
      isInvLetter (u.getLast hu') (v.head hv') = false) :
    IsFreelyReduced (u ++ v) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases h1 : i + 1 < u.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hu i h1
  · by_cases h2 : i < u.length
    · have hu' : u ≠ [] := by intro h; subst h; simp at h2
      have hv' : v ≠ [] := by intro h; subst h; simp at hi; omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hidx1 : u[i]'h2 = u.getLast hu' := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hidx2 : v[i + 1 - u.length]'(by omega) = v.head hv' := by
        rw [List.head_eq_getElem]; congr 1; omega
      rw [hidx1, hidx2]
      exact hjoin hu' hv'
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - u.length = (i - u.length) + 1 := by omega
      simp_rw [hidx]
      exact hv (i - u.length) (by omega)

lemma isFreelyReduced_repeatWord {n : ℕ} {w : Word n} (hcr : IsCyclicallyReduced w) (k : ℕ) :
    IsFreelyReduced (repeatWord w k) := by
  induction k with
  | zero => intro i hi; simp [repeatWord] at hi
  | succ k ih =>
    rw [repeatWord]
    apply isFreelyReduced_append (isFreelyReduced_of_isCyclicallyReduced hcr) ih
    intro hw hrk
    cases k with
    | zero => simp [repeatWord] at hrk
    | succ k' =>
      have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
      have hlast : w.getLast hw = w[w.length - 1]'(by omega) := List.getLast_eq_getElem hw
      have hhead : (repeatWord w (k' + 1)).head hrk = w[0]'hw_pos := by
        rw [List.head_eq_getElem]
        change (w ++ repeatWord w k')[0]'(by rw [List.length_append]; omega) = w[0]'hw_pos
        rw [List.getElem_append_left hw_pos]
      rw [hlast, hhead]
      have hmod : (w.length - 1 + 1) % w.length = 0 := by
        rw [Nat.sub_add_cancel hw_pos, Nat.mod_self]
      simpa [hmod] using hcr (w.length - 1) (by omega)

lemma decompose_cyclicallyReduced_of_isFreelyReduced {n : ℕ} (u : Word n) (hu : IsFreelyReduced u) :
    ∃ (c w : Word n), u = c ++ w ++ wordInv c ∧ IsCyclicallyReduced w := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | h len ih =>
    by_cases hcr : IsCyclicallyReduced u
    · exact ⟨[], u, by simp [wordInv], hcr⟩
    · have hne : u ≠ [] := by
        intro h; subst h; apply hcr; intro i hi; simp at hi
      have hlen_ge : 2 ≤ u.length := by
        by_contra hlt
        apply hcr
        intro i hi
        have hu1 : u.length = 1 := by
          have := List.length_pos_iff.mpr hne; omega
        have hi0 : i = 0 := by omega
        subst hi0
        simp [hu1, isInvLetter]
      have hlast_first : isInvLetter (u[u.length - 1]'(by omega)) (u[0]'(by omega)) = true := by
        by_contra hfalse
        have hfa : isInvLetter (u[u.length - 1]'(by omega)) (u[0]'(by omega)) = false := by
          cases h : isInvLetter (u[u.length - 1]'(by omega)) (u[0]'(by omega)) with
          | false => rfl
          | true => exact absurd h hfalse
        apply hcr
        intro i hi
        by_cases hlast : i + 1 < u.length
        · have hmod : (i + 1) % u.length = i + 1 := Nat.mod_eq_of_lt hlast
          simpa [hmod] using hu i hlast
        · have hi_eq : i = u.length - 1 := by omega
          subst hi_eq
          have hmod : (u.length - 1 + 1) % u.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simpa [hmod] using hfa
      set a := u[0]'(by omega)
      set b := u[u.length - 1]'(by omega)
      have hb_eq : b = (a.1, !a.2) := by
        rw [isInvLetter_symm] at hlast_first
        simp only [isInvLetter, Bool.and_eq_true, beq_iff_eq] at hlast_first
        rcases hlast_first with ⟨h1, h2⟩
        refine Prod.ext h1.symm ?_
        cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all
      set mid := (u.drop 1).dropLast
      have hu_eq : u = [a] ++ mid ++ [b] := by
        have hdrop : u = a :: u.drop 1 := by
          cases u with
          | nil => exact absurd rfl hne
          | cons x xs => rfl
        have hdrop_ne : u.drop 1 ≠ [] := by
          intro h
          have : (u.drop 1).length = 0 := by rw [h]; rfl
          simp at this; omega
        have hlast_drop : (u.drop 1).getLast hdrop_ne = b := by
          rw [List.getLast_eq_getElem]
          simp only [List.length_drop, List.getElem_drop, b]
          congr 1; omega
        have hdl : u.drop 1 = mid ++ [b] := by
          rw [← hlast_drop]
          exact (List.dropLast_append_getLast hdrop_ne).symm
        rw [hdrop, hdl]
        rfl
      have hmid_len : mid.length < len := by
        have := congrArg List.length hu_eq
        simp at this; omega
      have hmid_red : IsFreelyReduced mid := by
        intro i hi
        have h1 := hu (i + 1) (by
          have := congrArg List.length hu_eq; simp at this; omega)
        have hget : ∀ j (hj : j < mid.length),
            u[j + 1]'(by have := congrArg List.length hu_eq; simp at this; omega) = mid[j]'hj := by
          intro j hj
          have hget' : ([a] ++ mid ++ [b])[j + 1]'(by simp; omega) = mid[j]'hj := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
            simp
          exact (List.getElem_of_eq hu_eq _).trans hget'
        rw [hget i (by omega), hget (i + 1) hi] at h1
        exact h1
      obtain ⟨c, w, hmid_eq, hw_cr⟩ := ih mid.length hmid_len mid hmid_red rfl
      refine ⟨a :: c, w, ?_, hw_cr⟩
      have hwinv : wordInv (a :: c) = wordInv c ++ [b] := by
        simp [wordInv, hb_eq]
      rw [hwinv, hu_eq, hmid_eq]
      simp [List.append_assoc]

lemma repeatWord_length {n : ℕ} (w : Word n) (k : ℕ) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih, add_mul, add_comm]

lemma repeatWord_append_self {n : ℕ} (w : Word n) (k : ℕ) :
    repeatWord w k ++ w = w ++ repeatWord w k := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih =>
    simp only [repeatWord, List.append_assoc, ih]

lemma rotateList_repeatWord {n : ℕ} (w : Word n) {k : ℕ} (hk : 1 ≤ k) :
    rotateList (repeatWord w k) w.length = repeatWord w k := by
  cases k with
  | zero => omega
  | succ k' =>
    by_cases hw : w = []
    · subst hw; simp [rotateList, repeatWord]
    · have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
      by_cases hk' : k' = 0
      · subst hk'
        simpa [repeatWord] using rotateList_length_self w
      · have hne : (repeatWord w (k' + 1)).isEmpty = false := by
          cases w with
          | nil => exact absurd rfl hw
          | cons _ _ => rfl
        simp only [rotateList, hne, Bool.false_eq_true, ↓reduceIte]
        have hlt : w.length < (repeatWord w (k' + 1)).length := by
          rw [repeatWord_length]
          have : 2 ≤ k' + 1 := by omega
          nlinarith
        rw [Nat.mod_eq_of_lt hlt]
        simp only [repeatWord, List.drop_left, List.take_left]
        exact repeatWord_append_self w k'

lemma freeGroup_eq_pow_implies_repeatWord {n : ℕ} {r : Word n}
    (hne : r ≠ []) (hcr : IsCyclicallyReduced r)
    {v : FreeGroup (Fin n)} {k : ℕ} (hk : 2 ≤ k) (heq : FreeGroup.mk r = v ^ k) :
    ∃ w : Word n, w ≠ [] ∧ r = repeatWord w k := by
  let u := FreeGroup.toWord v
  have hu_red : IsFreelyReduced u := isFreelyReduced_of_freeGroup_toWord v
  obtain ⟨c, w, hu_eq, hw_cr⟩ := decompose_cyclicallyReduced_of_isFreelyReduced u hu_red
  have hv_eq : v = FreeGroup.mk c * FreeGroup.mk w * (FreeGroup.mk c)⁻¹ := by
    rw [← FreeGroup.mk_toWord (x := v), show FreeGroup.toWord v = u from rfl, hu_eq]
    rw [show FreeGroup.mk (c ++ w ++ wordInv c) =
      FreeGroup.mk c * FreeGroup.mk w * FreeGroup.mk (wordInv c) from rfl,
      freeGroup_mk_wordInv]
  have hvk : v ^ k = FreeGroup.mk (c ++ repeatWord w k ++ wordInv c) := by
    rw [hv_eq, conj_pow, ← freeGroup_mk_repeatWord, ← freeGroup_mk_wordInv]
    rfl
  by_cases hw : w = []
  · subst hw
    have hr1 : FreeGroup.mk r = 1 := by
      have hnil : FreeGroup.mk ([] : Word n) = 1 := rfl
      rw [heq, hv_eq, hnil, mul_one, mul_inv_cancel, one_pow]
    have htw := congrArg FreeGroup.toWord hr1
    rw [freeGroup_toWord_mk_of_isFreelyReduced (isFreelyReduced_of_isCyclicallyReduced hcr),
      FreeGroup.toWord_one] at htw
    exact absurd htw hne
  · have hc_red : IsFreelyReduced c := by
      intro i hi
      have h1 := hu_red i (by rw [hu_eq]; simp; omega)
      have hget : ∀ j (hj : j < c.length), u[j]'(by rw [hu_eq]; simp; omega) = c[j]'hj := by
        intro j hj
        simp only [hu_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
      rw [hget i (by omega), hget (i + 1) hi] at h1
      exact h1
    have hcinv_red : IsFreelyReduced (wordInv c) := by
      intro i hi
      have h1 := hu_red ((c ++ w).length + i) (by rw [hu_eq]; simp; omega)
      have hget : ∀ j (hj : j < (wordInv c).length),
          u[(c ++ w).length + j]'(by rw [hu_eq]; simp; omega) = (wordInv c)[j]'hj := by
        intro j hj
        simp only [hu_eq]
        rw [List.getElem_append_right (by omega)]
        simp
      have h1' : isInvLetter (u[(c ++ w).length + i]'(by rw [hu_eq]; simp; omega))
          (u[(c ++ w).length + (i + 1)]'(by rw [hu_eq]; simp; omega)) = false := by
        simpa [add_assoc] using h1
      rw [hget i (by omega), hget (i + 1) hi] at h1'
      exact h1'
    have hjoin_cw : ∀ (hc' : c ≠ []) (hw' : w ≠ []),
        isInvLetter (c.getLast hc') (w.head hw') = false := by
      intro hc' hw'
      have hc_pos : 0 < c.length := List.length_pos_iff.mpr hc'
      have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw'
      have h1 := hu_red (c.length - 1) (by rw [hu_eq]; simp; omega)
      have hg1 : u[c.length - 1]'(by rw [hu_eq]; simp; omega) = c.getLast hc' := by
        rw [List.getLast_eq_getElem]
        simp only [hu_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      have hg2 : u[c.length - 1 + 1]'(by rw [hu_eq]; simp; omega) = w.head hw' := by
        rw [List.head_eq_getElem]
        have hidx : c.length - 1 + 1 = c.length := by omega
        simp only [hu_eq, hidx]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right le_rfl]
        simp
      rw [hg1, hg2] at h1
      exact h1
    have hjoin_wc : ∀ (hw' : w ≠ []) (hci' : wordInv c ≠ []),
        isInvLetter (w.getLast hw') ((wordInv c).head hci') = false := by
      intro hw' hci'
      have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw'
      have hci_pos : 0 < (wordInv c).length := List.length_pos_iff.mpr hci'
      have h1 := hu_red (c.length + w.length - 1) (by rw [hu_eq]; simp; omega)
      have hg1 : u[c.length + w.length - 1]'(by rw [hu_eq]; simp; omega) = w.getLast hw' := by
        rw [List.getLast_eq_getElem]
        simp only [hu_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        congr 1; omega
      have hg2 : u[c.length + w.length - 1 + 1]'(by rw [hu_eq]; simp; omega) =
          (wordInv c).head hci' := by
        rw [List.head_eq_getElem]
        have hidx : c.length + w.length - 1 + 1 = (c ++ w).length := by simp; omega
        simp only [hu_eq, hidx]
        rw [List.getElem_append_right le_rfl]
        simp
      rw [hg1, hg2] at h1
      exact h1
    have hrep_ne : repeatWord w k ≠ [] := by
      cases k with
      | zero => omega
      | succ k' => simp [repeatWord, hw]
    have hrep_head : (repeatWord w k).head hrep_ne = w.head hw := by
      cases k with
      | zero => omega
      | succ k' =>
        simp only [repeatWord]
        rw [List.head_eq_getElem, List.head_eq_getElem,
          List.getElem_append_left (List.length_pos_iff.mpr hw)]
    have hrep_last : (repeatWord w k).getLast hrep_ne = w.getLast hw := by
      have hlast_eq : ∀ m (hm : 1 ≤ m),
          ∀ (h : repeatWord w m ≠ []), (repeatWord w m).getLast h = w.getLast hw := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ihm =>
          intro h
          cases m' with
          | zero => simp [repeatWord]
          | succ m'' =>
            have hne' : repeatWord w (m'' + 1) ≠ [] := by simp [repeatWord, hw]
            have heq_app : repeatWord w (m'' + 2) = w ++ repeatWord w (m'' + 1) := rfl
            have hgl : (repeatWord w (m'' + 2)).getLast h =
                (w ++ repeatWord w (m'' + 1)).getLast (heq_app ▸ h) := by
              cases heq_app; rfl
            rw [hgl, List.getLast_append_of_ne_nil _ hne']
            exact ihm (by omega) hne'
      exact hlast_eq k (by omega) hrep_ne
    have hfull_red : IsFreelyReduced (c ++ repeatWord w k ++ wordInv c) := by
      apply isFreelyReduced_append
      · apply isFreelyReduced_append hc_red (isFreelyReduced_repeatWord hw_cr k)
        intro hc' _
        rw [hrep_head]
        exact hjoin_cw hc' hw
      · exact hcinv_red
      · intro _ hci
        rw [List.getLast_append_of_ne_nil _ hrep_ne, hrep_last]
        exact hjoin_wc hw hci
    have hr_eq : r = c ++ repeatWord w k ++ wordInv c := by
      have htw := congrArg FreeGroup.toWord (heq.trans hvk)
      rw [freeGroup_toWord_mk_of_isFreelyReduced (isFreelyReduced_of_isCyclicallyReduced hcr),
        freeGroup_toWord_mk_of_isFreelyReduced hfull_red] at htw
      exact htw
    have hc_nil : c = [] := by
      by_contra hc_ne
      have hc_pos : 0 < c.length := List.length_pos_iff.mpr hc_ne
      have hr_pos : 0 < r.length := List.length_pos_iff.mpr hne
      have h0 : r[0]'hr_pos = c[0]'hc_pos := by
        simp only [hr_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hc_pos]
      have hlast : r[r.length - 1]'(by omega) = ((c[0]'hc_pos).1, !(c[0]'hc_pos).2) := by
        have hci_ne : wordInv c ≠ [] := by simp [wordInv, hc_ne]
        have h1 : r[r.length - 1]'(by omega) = (wordInv c).getLast hci_ne := by
          rw [← List.getLast_eq_getElem hne]
          simp only [hr_eq]
          exact List.getLast_append_of_ne_nil _ hci_ne
        rw [h1]
        cases c with
        | nil => exact absurd rfl hc_ne
        | cons x xs => simp [wordInv]
      have hcr_last := hcr (r.length - 1) (by omega)
      have hmod : (r.length - 1 + 1) % r.length = 0 := by
        rw [Nat.sub_add_cancel hr_pos, Nat.mod_self]
      simp only [hmod, hlast, h0] at hcr_last
      rcases c[0]'hc_pos with ⟨x1, x2⟩
      cases x2 <;> simp [isInvLetter] at hcr_last
    subst hc_nil
    refine ⟨w, hw, ?_⟩
    simpa [wordInv] using hr_eq

end Ivanov.Proof
