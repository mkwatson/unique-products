/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.CombMapSurgeries

/-!
# Combinatorial van Kampen Diagrams

This file constructs reduced planar van Kampen diagrams over a finite presentation `R` using only
combinatorial maps (`CombMap`), without any planar topology:

1. Word-theoretic lemmas: `self_adjacent_relator_ne` (no nonempty freely reduced word equals a
   rotation of its inverse) and `freeGroup_conj_cyclicallyReduced_iff_rotate`.
2. `VKDiagram R`: a connected planar `CombMap` with inverse-equivariant edge labels whose inner
   faces read words in `Symmetrized R`.
3. `exists_bouquet_vkDiagram`: any nontrivial word `w` with `evalWord R w = 1` bounds a bouquet
   diagram whose outer face word equals `FreeGroup.mk w` in `FreeGroup (Fin n)`.
4. `fold_boundary_to_cyclicallyReduced`: folding adjacent inverse pairs on the outer boundary
   produces a diagram whose outer word is a rotation of `w`.
5. `cancel_inner_faces`: cancelling two distinct inner faces across a shared edge with inverse
   labels strictly decreases `numFaces` while preserving the outer face word.
6. `exists_minimal_vkDiagram`: taking a `(numFaces, |D|)`-minimal diagram yields a reduced diagram
   where every vertex has degree `≥ 2` and every interior edge separates distinct symmetrized
   relators.
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv Classify Ivanov

/-! ### Section 1: Word and Free-Group Helpers -/

/-- Formal inverse of a signed letter `(i, b) ↦ (i, !b)`. -/
def invLetter {n : ℕ} (a : Fin n × Bool) : Fin n × Bool := (a.1, !a.2)

lemma invLetter_ne_self {n : ℕ} (a : Fin n × Bool) : invLetter a ≠ a := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [invLetter]

lemma invLetter_invol {n : ℕ} (a : Fin n × Bool) : invLetter (invLetter a) = a := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [invLetter]

lemma isInvLetter_iff {n : ℕ} (a b : Fin n × Bool) :
    isInvLetter a b = true ↔ b = invLetter a := by
  rcases a with ⟨i, ba⟩; rcases b with ⟨j, bb⟩
  by_cases hij : i = j
  · subst hij; cases ba <;> cases bb <;> simp [isInvLetter, invLetter]
  · cases ba <;> cases bb <;> simp [isInvLetter, invLetter, hij, Ne.symm hij]

lemma symmetrized_self {n : ℕ} {R : List (Word n)} {r : Word n} (hr : r ∈ R) :
    r ∈ Symmetrized R :=
  ⟨r, hr, 0, Or.inl (by rw [rotateWord_eq_rotateList, rotateList_zero])⟩

lemma symmetrized_rotate {n : ℕ} {R : List (Word n)} {r : Word n}
    (hr : r ∈ Symmetrized R) (k : ℕ) : rotateWord r k ∈ Symmetrized R := by
  obtain ⟨r₀, hr₀, j, rfl | rfl⟩ := hr
  · refine ⟨r₀, hr₀, j + k, Or.inl ?_⟩
    rw [rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateWord_eq_rotateList,
      rotateList_rotateList]
  · refine ⟨r₀, hr₀, j + k, Or.inr ?_⟩
    rw [rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateWord_eq_rotateList,
      rotateList_rotateList]

lemma wordInv_length {n : ℕ} (w : Word n) : (wordInv w).length = w.length := by
  simp [wordInv]

lemma wordInv_append {n : ℕ} (u v : Word n) : wordInv (u ++ v) = wordInv v ++ wordInv u := by
  simp [wordInv, List.reverse_append]

lemma wordInv_cons {n : ℕ} (a : Fin n × Bool) (w : Word n) :
    wordInv (a :: w) = wordInv w ++ [invLetter a] := by
  simp [wordInv, invLetter]

lemma isInvLetter_invLetter {n : ℕ} (a b : Fin n × Bool) :
    isInvLetter (invLetter a) (invLetter b) = isInvLetter b a := by
  rcases a with ⟨i, ba⟩; rcases b with ⟨j, bb⟩
  by_cases hij : i = j
  · subst hij; cases ba <;> cases bb <;> simp [isInvLetter, invLetter]
  · cases ba <;> cases bb <;> simp [isInvLetter, invLetter, hij, Ne.symm hij]

lemma list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

lemma wordInv_wordInv {n : ℕ} (w : Word n) : wordInv (wordInv w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordInv_cons, wordInv_append, ih]
    simp [wordInv, invLetter]

lemma wordInv_getElem {n : ℕ} (w : Word n) (i : ℕ) (hi : i < (wordInv w).length) :
    (wordInv w)[i] = invLetter (w[w.length - 1 - i]'(by rw [wordInv_length] at hi; omega)) := by
  simp [wordInv, invLetter, List.getElem_reverse]

lemma isFreelyReduced_wordInv {n : ℕ} {w : Word n} (h : IsFreelyReduced w) :
    IsFreelyReduced (wordInv w) := by
  intro i hi
  rw [wordInv_length] at hi
  rw [wordInv_getElem, wordInv_getElem, isInvLetter_invLetter]
  have h1 := h (w.length - 1 - (i + 1)) (by omega)
  rw [list_getElem_congr (by omega) (by omega)
    (by omega : w.length - 1 - (i + 1) + 1 = w.length - 1 - i)] at h1
  exact h1

lemma isCyclicallyReduced_rotateWord {n : ℕ} {w : Word n} (h : IsCyclicallyReduced w) (k : ℕ) :
    IsCyclicallyReduced (rotateWord w k) := by
  rw [rotateWord_eq_rotateList]
  intro i hi
  rw [rotateList_length] at hi
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
  rw [rotateList_getElem, rotateList_getElem]
  simp only [rotateList_length]
  have hidx : (k + (i + 1) % w.length) % w.length = ((k + i) % w.length + 1) % w.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc]
  have hbase := h ((k + i) % w.length) (Nat.mod_lt _ hpos)
  rw [list_getElem_congr (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hidx]
  exact hbase

lemma isCyclicallyReduced_wordInv {n : ℕ} {w : Word n} (h : IsCyclicallyReduced w) :
    IsCyclicallyReduced (wordInv w) := by
  intro i hi
  rw [wordInv_length] at hi
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
  rw [wordInv_getElem, wordInv_getElem, isInvLetter_invLetter]
  simp only [wordInv_length]
  set j := w.length - 1 - (i + 1) % w.length
  have hj : j < w.length := by omega
  have hj1 : (j + 1) % w.length = w.length - 1 - i := by
    by_cases hlast : i + 1 = w.length
    · have hmod : (i + 1) % w.length = 0 := by rw [hlast, Nat.mod_self]
      have hj_eq : j = w.length - 1 := by simp [j, hmod]
      rw [hj_eq, Nat.sub_add_cancel hpos, Nat.mod_self]; omega
    · have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hj_eq : j = w.length - 1 - (i + 1) := by simp [j, hmod]
      rw [hj_eq, show w.length - 1 - (i + 1) + 1 = w.length - 1 - i by omega,
        Nat.mod_eq_of_lt (by omega)]
  have h1 := h j hj
  rw [list_getElem_congr (Nat.mod_lt _ hpos) (by omega) hj1] at h1
  exact h1

lemma rotateWord_wordInv {n : ℕ} (w : Word n) (k : ℕ) :
    wordInv (rotateWord w k) = rotateWord (wordInv w) (w.length - k % w.length) := by
  by_cases hw : w = []
  · subst hw; simp [rotateWord, wordInv]
  · have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    rw [rotateWord_eq_rotateList, rotateWord_eq_rotateList]
    apply List.ext_getElem
    · simp [wordInv_length, rotateList_length]
    · intro i h1 h2
      rw [wordInv_length, rotateList_length] at h1
      rw [wordInv_getElem, rotateList_getElem, rotateList_getElem, wordInv_getElem]
      simp only [rotateList_length, wordInv_length]
      apply congrArg invLetter
      apply list_getElem_congr (Nat.mod_lt _ hpos) (by omega)
      have hkm : k % w.length < w.length := Nat.mod_lt k hpos
      have h1' : (k + (w.length - 1 - i)) % w.length =
          (w.length - 1 - ((w.length - k % w.length) + i) % w.length) := by
        have hsum : (k + (w.length - 1 - i)) % w.length +
            ((w.length - k % w.length) + i) % w.length = w.length - 1 := by
          have hmod : (k + (w.length - 1 - i) + ((w.length - k % w.length) + i)) % w.length =
              w.length - 1 := by
            have hk_split := Nat.div_add_mod k w.length
            have htot : k + (w.length - 1 - i) + ((w.length - k % w.length) + i) =
                (w.length - 1) + w.length * (k / w.length + 1) := by
              rw [Nat.mul_add_one]; omega
            rw [htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have ha := Nat.mod_lt (k + (w.length - 1 - i)) hpos
          have hb := Nat.mod_lt ((w.length - k % w.length) + i) hpos
          rw [Nat.add_mod] at hmod
          have hlt2 : (k + (w.length - 1 - i)) % w.length +
              ((w.length - k % w.length) + i) % w.length < 2 * w.length - 1 := by omega
          by_cases hlt1 : (k + (w.length - 1 - i)) % w.length +
              ((w.length - k % w.length) + i) % w.length < w.length
          · rwa [Nat.mod_eq_of_lt hlt1] at hmod
          · have hsub := Nat.mod_eq_sub_mod (by omega : w.length ≤
              (k + (w.length - 1 - i)) % w.length + ((w.length - k % w.length) + i) % w.length)
            rw [hsub, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
        omega
      exact h1'

lemma symmetrized_inv {n : ℕ} {R : List (Word n)} {r : Word n}
    (hr : r ∈ Symmetrized R) : wordInv r ∈ Symmetrized R := by
  obtain ⟨r₀, hr₀, k, rfl | rfl⟩ := hr
  · rw [rotateWord_wordInv]
    exact ⟨r₀, hr₀, r₀.length - k % r₀.length, Or.inr rfl⟩
  · rw [rotateWord_wordInv, wordInv_wordInv]
    exact ⟨r₀, hr₀, (wordInv r₀).length - k % (wordInv r₀).length, Or.inl rfl⟩

lemma isCyclicallyReduced_of_mem_symmetrized {n : ℕ} {R : List (Word n)}
    (hR : ∀ r ∈ R, IsCyclicallyReduced r) {u : Word n} (hu : u ∈ Symmetrized R) :
    IsCyclicallyReduced u := by
  obtain ⟨r, hr, k, rfl | rfl⟩ := hu
  · exact isCyclicallyReduced_rotateWord (hR r hr) k
  · exact isCyclicallyReduced_rotateWord (isCyclicallyReduced_wordInv (hR r hr)) k

/-- No nonempty freely reduced word can equal a rotation of its own formal inverse. -/
lemma self_adjacent_relator_ne {n : ℕ} {r : Word n} (hne : r ≠ [])
    (hfr : IsFreelyReduced r) (s : ℕ) : r ≠ rotateWord (wordInv r) s := by
  intro heq
  have hpos : 0 < r.length := List.length_pos_iff.mpr hne
  set L := r.length
  set u := (2 * L - 1 - s % L) % L
  have hu_lt : u < L := Nat.mod_lt _ hpos
  have hu_mod : (u + s) % L = L - 1 := by
    have hsm : s % L < L := Nat.mod_lt s hpos
    have h1 : (2 * L - 1 - s % L) + s % L = L - 1 + L := by omega
    calc (u + s) % L
        = (u % L + s % L) % L := Nat.add_mod u s L
      _ = ((2 * L - 1 - s % L) % L + s % L) % L := by rw [Nat.mod_eq_of_lt hu_lt]
      _ = ((2 * L - 1 - s % L) + s % L) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (L - 1 + L) % L := by rw [h1]
      _ = L - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  set j := u / 2
  have hj_lt : j < L := by omega
  have hget : r[j] = invLetter (r[L - 1 - (j + s) % L]'(by omega)) := by
    have h1 : r[j] = (rotateList (wordInv r) s)[j]'(by
        rw [rotateList_length, wordInv_length]; exact hj_lt) :=
      List.getElem_of_eq (heq.trans (rotateWord_eq_rotateList (wordInv r) s)) hj_lt
    have h2 : (rotateList (wordInv r) s)[j]'(by
        rw [rotateList_length, wordInv_length]; exact hj_lt) =
        invLetter (r[L - 1 - (j + s) % L]'(by omega)) := by
      rw [rotateList_getElem, wordInv_getElem]
      exact congrArg invLetter (list_getElem_congr (by omega) (by omega)
        (by rw [wordInv_length]; simp [L, add_comm]))
    exact h1.trans h2
  by_cases heven : u % 2 = 0
  · have h2j : 2 * j = u := by omega
    have hsum_mod : (j + (j + s) % L) % L = L - 1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (j + s) = u + s by omega, hu_mod]
    have hsum_lt : j + (j + s) % L < 2 * L - 1 := by
      have := Nat.mod_lt (j + s) hpos; omega
    have hsum_eq : j + (j + s) % L = L - 1 := by
      by_cases hlt : j + (j + s) % L < L
      · rwa [Nat.mod_eq_of_lt hlt] at hsum_mod
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_mod
        omega
    have hidx : L - 1 - (j + s) % L = j := by omega
    have hget' : r[j] = invLetter r[j] :=
      hget.trans (congrArg invLetter (list_getElem_congr (by omega) hj_lt hidx))
    exact invLetter_ne_self r[j] hget'.symm
  · have h2j1 : 2 * j + 1 = u := by omega
    have hj1_lt : j + 1 < L := by omega
    have hsum_mod : ((j + 1) + (j + s) % L) % L = L - 1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + 1 + (j + s) = u + s by omega, hu_mod]
    have hsum_lt : (j + 1) + (j + s) % L < 2 * L - 1 := by
      have := Nat.mod_lt (j + s) hpos; omega
    have hsum_eq : (j + 1) + (j + s) % L = L - 1 := by
      by_cases hlt : (j + 1) + (j + s) % L < L
      · rwa [Nat.mod_eq_of_lt hlt] at hsum_mod
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_mod
        omega
    have hidx : L - 1 - (j + s) % L = j + 1 := by omega
    have hget' : r[j] = invLetter r[j + 1] :=
      hget.trans (congrArg invLetter (list_getElem_congr (by omega) hj1_lt hidx))
    have hinv : isInvLetter r[j] r[j + 1] = true := by
      rw [isInvLetter_iff, hget', invLetter_invol]
    have hno := hfr j hj1_lt
    rw [hinv] at hno
    exact Bool.false_ne_true hno.symm

/-- Two cyclically reduced words represent conjugate elements of `FreeGroup (Fin n)` iff one is a
cyclic rotation of the other. -/
lemma freeGroup_conj_cyclicallyReduced_iff_rotate {n : ℕ} {u v : Word n}
    (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v)
    (hconj : ∃ g : FreeGroup (Fin n), FreeGroup.mk u = g * FreeGroup.mk v * g⁻¹) :
    ∃ k : ℕ, u = rotateWord v k := by
  obtain ⟨g, hg⟩ := hconj
  have hc_fr : IsFreelyReduced (FreeGroup.toWord g) := isFreelyReduced_of_freeGroup_toWord g
  have hgc : FreeGroup.mk (FreeGroup.toWord g) = g := FreeGroup.mk_toWord
  rw [← hgc] at hg
  suffices ∀ (m : ℕ) (c : Word n), c.length = m → IsFreelyReduced c →
      ∀ v : Word n, IsCyclicallyReduced v →
        FreeGroup.mk u = FreeGroup.mk c * FreeGroup.mk v * (FreeGroup.mk c)⁻¹ →
        ∃ k : ℕ, u = rotateWord v k from
    this (FreeGroup.toWord g).length (FreeGroup.toWord g) rfl hc_fr v hv hg
  intro m
  induction m with
  | zero =>
    intro c hlen _ v hv heq
    have hc : c = [] := List.eq_nil_of_length_eq_zero hlen
    subst hc
    rw [show FreeGroup.mk ([] : Word n) = (1 : FreeGroup (Fin n)) from rfl,
      one_mul, inv_one, mul_one] at heq
    have hu_eq : u = v := by
      have h1 := freeGroup_toWord_mk_of_isFreelyReduced (isFreelyReduced_of_isCyclicallyReduced hu)
      have h2 := freeGroup_toWord_mk_of_isFreelyReduced (isFreelyReduced_of_isCyclicallyReduced hv)
      rw [← h1, heq, h2]
    exact ⟨0, by rw [hu_eq, rotateWord_eq_rotateList, rotateList_zero]⟩
  | succ m ih =>
    intro c hlen hc_fr v hv heq
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    let c' := c.dropLast
    let a := c.getLast hc_ne
    have hc_eq : c = c' ++ [a] := (List.dropLast_append_getLast hc_ne).symm
    have hc'_len : c'.length = m := by
      have := congrArg List.length hc_eq; simp at this; omega
    have hc'_fr : IsFreelyReduced c' := by
      intro i hi
      have h1 := hc_fr i (by rw [hc_eq]; simp; omega)
      simpa [hc_eq, List.getElem_append_left hi,
        List.getElem_append_left (by omega : i < c'.length)] using h1
    by_cases hv_nil : v = []
    · subst hv_nil
      rw [show FreeGroup.mk ([] : Word n) = (1 : FreeGroup (Fin n)) from rfl,
        mul_one, mul_inv_cancel] at heq
      have hu_nil : u = [] := by
        have h1 := freeGroup_toWord_mk_of_isFreelyReduced
          (isFreelyReduced_of_isCyclicallyReduced hu)
        rw [← h1, heq]; simp
      exact ⟨0, by rw [hu_nil, rotateWord_eq_rotateList, rotateList_zero]⟩
    · have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv_nil
      by_cases hleft : isInvLetter a v[0] = true
      · rcases v with _ | ⟨b, v'⟩
        · exact absurd rfl hv_nil
        · simp only [List.getElem_cons_zero] at hleft
          have hb : b = invLetter a := (isInvLetter_iff a b).mp hleft
          subst hb
          have hrot : rotateWord (invLetter a :: v') 1 = v' ++ [invLetter a] := by
            rw [rotateWord_eq_rotateList]; unfold rotateList
            by_cases hv' : v' = []
            · subst hv'; simp
            · have hm1 : 1 % (v'.length + 1) = 1 :=
                Nat.mod_eq_of_lt (by have := List.length_pos_iff.mpr hv'; omega)
              simp [hm1]
          have heq' : FreeGroup.mk u =
              FreeGroup.mk c' * FreeGroup.mk (rotateWord (invLetter a :: v') 1) *
                (FreeGroup.mk c')⁻¹ := by
            rw [heq, hc_eq, hrot]
            have ha_inv' : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [invLetter a] := by
              rw [← freeGroup_mk_wordInv]; rfl
            have hcons : FreeGroup.mk (invLetter a :: v') =
                FreeGroup.mk [invLetter a] * FreeGroup.mk v' :=
              (FreeGroup.mul_mk (L₁ := [invLetter a]) (L₂ := v')).symm
            rw [← FreeGroup.mul_mk, mul_inv_rev, hcons, ← FreeGroup.mul_mk, ← ha_inv']
            group
          obtain ⟨k, hk⟩ := ih c' hc'_len hc'_fr _ (isCyclicallyReduced_rotateWord hv 1) heq'
          refine ⟨1 + k, ?_⟩
          rw [hk, rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateWord_eq_rotateList,
            rotateList_rotateList]
      · by_cases hright : isInvLetter v[v.length - 1] (invLetter a) = true
        · let v' := v.dropLast
          have hv_last : v.getLast hv_nil = a := by
            rw [List.getLast_eq_getElem]
            have h1 := (isInvLetter_iff _ _).mp hright
            have := congrArg invLetter h1
            rw [invLetter_invol, invLetter_invol] at this
            exact this.symm
          have hv_eq : v = v' ++ [a] := by
            rw [← hv_last]; exact (List.dropLast_append_getLast hv_nil).symm
          have hrot : rotateWord v (v.length - 1) = a :: v' := by
            rw [rotateWord_eq_rotateList, hv_eq]
            unfold rotateList
            have hne_v : (v' ++ [a]).isEmpty = false := by simp
            have hlen_v' : (v' ++ [a]).length - 1 = v'.length := by simp
            simp only [hne_v, Bool.false_eq_true, ↓reduceIte, hlen_v',
              Nat.mod_eq_of_lt (by simp : v'.length < (v' ++ [a]).length),
              List.drop_left, List.take_left]
            rfl
          have heq' : FreeGroup.mk u =
              FreeGroup.mk c' * FreeGroup.mk (rotateWord v (v.length - 1)) *
                (FreeGroup.mk c')⁻¹ := by
            rw [heq, hc_eq, hrot, hv_eq]
            have hcons : FreeGroup.mk (a :: v') = FreeGroup.mk [a] * FreeGroup.mk v' :=
              (FreeGroup.mul_mk (L₁ := [a]) (L₂ := v')).symm
            rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_inv_rev, hcons]
            group
          obtain ⟨k, hk⟩ :=
            ih c' hc'_len hc'_fr _ (isCyclicallyReduced_rotateWord hv (v.length - 1)) heq'
          refine ⟨v.length - 1 + k, ?_⟩
          rw [hk, rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateWord_eq_rotateList,
            rotateList_rotateList]
        · have hjoin1 : ∀ hc' hv', isInvLetter (c.getLast hc') (v.head hv') = false := by
            intro _ _
            rw [List.head_eq_getElem_zero]
            exact Bool.eq_false_iff.mpr hleft
          have hjoin2 : ∀ hv' hci',
              isInvLetter ((c ++ v).getLast hv') ((wordInv c).head hci') = false := by
            intro hv' hci'
            have h1 : (c ++ v).getLast hv' = v[v.length - 1] := by
              rw [List.getLast_append_of_ne_nil _ hv_nil, List.getLast_eq_getElem]
            have h2 : (wordInv c).head hci' = invLetter a := by
              have hwi : wordInv c = invLetter a :: wordInv c' := by
                rw [hc_eq, wordInv_append]; rfl
              simp [hwi]
            rw [h1, h2]
            exact Bool.eq_false_iff.mpr hright
          have hcv_fr : IsFreelyReduced (c ++ v) :=
            isFreelyReduced_append hc_fr (isFreelyReduced_of_isCyclicallyReduced hv) hjoin1
          have hfull_fr : IsFreelyReduced (c ++ v ++ wordInv c) :=
            isFreelyReduced_append hcv_fr (isFreelyReduced_wordInv hc_fr) hjoin2
          have hmk_eq : FreeGroup.mk u = FreeGroup.mk (c ++ v ++ wordInv c) := by
            rw [heq, ← freeGroup_mk_wordInv, FreeGroup.mul_mk, FreeGroup.mul_mk]
          have hu_eq : u = c ++ v ++ wordInv c := by
            have h1 := freeGroup_toWord_mk_of_isFreelyReduced
              (isFreelyReduced_of_isCyclicallyReduced hu)
            have h2 := freeGroup_toWord_mk_of_isFreelyReduced hfull_fr
            rw [← h1, hmk_eq, h2]
          exfalso
          rcases hc_cons : c with _ | ⟨c0, cs⟩
          · exact absurd hc_cons hc_ne
          · have hu_cr : IsCyclicallyReduced ((c0 :: cs) ++ v ++ wordInv (c0 :: cs)) := by
              rw [← hc_cons, ← hu_eq]; exact hu
            have hwi_eq : wordInv (c0 :: cs) = wordInv cs ++ [invLetter c0] := wordInv_cons c0 cs
            set w' := (c0 :: cs) ++ v ++ (wordInv cs ++ [invLetter c0])
            have hw_cr : IsCyclicallyReduced w' := by simpa [w', hwi_eq] using hu_cr
            have hne_w : w' ≠ [] := by simp [w']
            have hw_pos : 0 < w'.length := List.length_pos_iff.mpr hne_w
            have hwrap := hw_cr (w'.length - 1) (by omega)
            have hmod0 : (w'.length - 1 + 1) % w'.length = 0 := by
              rw [Nat.sub_add_cancel hw_pos, Nat.mod_self]
            simp only [hmod0] at hwrap
            have hhead : w'[0]'hw_pos = c0 := by simp [w']
            have hlast : w'[w'.length - 1]'(by omega) = invLetter c0 := by
              rw [← List.getLast_eq_getElem hne_w]
              have h1 : w' = ((c0 :: cs) ++ v ++ wordInv cs) ++ [invLetter c0] := by
                simp [w', List.append_assoc]
              simp [h1]
            rw [hhead, hlast, isInvLetter_symm] at hwrap
            have htr : isInvLetter c0 (invLetter c0) = true := (isInvLetter_iff _ _).mpr rfl
            rw [htr] at hwrap
            exact Bool.false_ne_true hwrap.symm

/-! ### Section 2: Combinatorial van Kampen Diagrams -/

/-- A combinatorial van Kampen diagram over a relator list `R`: a connected planar combinatorial
map with inverse-equivariant dart labels whose inner faces read symmetrized relators. -/
structure VKDiagram {n : ℕ} (R : List (Word n)) where
  /-- Underlying combinatorial map. -/
  M : CombMap
  hP : M.IsPlanar
  hC : M.numComps = 1
  /-- Distinguished dart on the outer face. -/
  d₀ : M.D
  /-- Signed generator label on each dart. -/
  lab : M.D → Fin n × Bool
  hlab_α : ∀ d : M.D, lab (M.α d) = invLetter (lab d)
  hinner : ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → (orbitList M.φ d).map lab ∈ Symmetrized R

namespace VKDiagram

/-- The cyclic word read around the face of dart `d`. -/
noncomputable def faceWord {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (d : Δ.M.D) : Word n :=
  (orbitList Δ.M.φ d).map Δ.lab

/-- The cyclic word read around the outer face `f_∞` starting at `Δ.d₀`. -/
noncomputable def outerWord {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) : Word n :=
  Δ.faceWord Δ.d₀

lemma faceWord_ne_nil {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (d : Δ.M.D) :
    Δ.faceWord d ≠ [] := by
  simp [faceWord, orbitList_ne_nil]

lemma faceWord_pow {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (d : Δ.M.D) (k : ℕ) :
    Δ.faceWord ((Δ.M.φ ^ k) d) = rotateWord (Δ.faceWord d) k := by
  unfold faceWord
  rw [orbitList_pow_eq_rotateList, rotateWord_eq_rotateList, rotateList_map]

lemma faceWord_sameCycle_rotate {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) {d₁ d₂ : Δ.M.D}
    (h : Δ.M.φ.SameCycle d₁ d₂) : ∃ k : ℕ, Δ.faceWord d₂ = rotateWord (Δ.faceWord d₁) k := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨k, Δ.faceWord_pow d₁ k⟩

/-- Reanchor the outer base dart of `Δ` at another dart `d₁` on the same outer face. -/
def reanchor {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (d₁ : Δ.M.D)
    (h : Δ.M.φ.SameCycle Δ.d₀ d₁) : VKDiagram R where
  M := Δ.M
  hP := Δ.hP
  hC := Δ.hC
  d₀ := d₁
  lab := Δ.lab
  hlab_α := Δ.hlab_α
  hinner := fun d hd ↦ Δ.hinner d (fun h0 ↦ hd (h.symm.trans h0))

/-- A single-relator `|r|`-gon van Kampen diagram with outer word `r`. -/
def ofRelator {n : ℕ} {R : List (Word n)} (r : Word n) (hr : r ∈ Symmetrized R) (hne : r ≠ []) :
    VKDiagram R :=
  let hL : 0 < r.length := List.length_pos_iff.mpr hne
  let M := cycleMap r.length hL
  let lab : M.D → Fin n × Bool := fun p ↦ if p.2 then invLetter r[p.1.1] else r[p.1.1]
  { M := M
    hP := (cycleMap_planar_connected r.length hL).1
    hC := (cycleMap_planar_connected r.length hL).2.1
    d₀ := cycleDart hL ⟨0, hL⟩ false
    lab := lab
    hlab_α := fun ⟨i, b⟩ ↦ by
      cases b
      · rfl
      · exact (invLetter_invol r[i.1]).symm
    hinner := by
      intro d hd
      rcases d with ⟨i, b⟩
      cases b
      · exfalso
        apply hd
        refine ⟨(i.1 : ℤ), ?_⟩
        rw [zpow_natCast]
        change (M.φ ^ i.1) (cycleDart hL ⟨0, hL⟩ false) = cycleDart hL i false
        rw [cycleMap_pow_false]
        exact congrArg (fun j ↦ cycleDart hL j false) (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
      · have hsc : M.φ.SameCycle (cycleDart hL ⟨r.length - 1, by omega⟩ true)
            (cycleDart hL i true) := by
          refine ⟨((r.length - 1 - i.1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, cycleMap_pow_true r.length hL (r.length - 1 - i.1) (by omega)]
          exact congrArg (fun j ↦ cycleDart hL j true) (Fin.ext (by dsimp; omega))
        obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
        have hword_base : (orbitList M.φ (cycleDart hL ⟨r.length - 1, by omega⟩ true)).map lab =
            wordInv r := by
          rw [cycleMap_orbitList_true, List.map_map, List.map_reverse]
          unfold wordInv
          apply congrArg List.reverse
          apply List.ext_getElem (by simp)
          intro j hj _
          simp only [List.length_map, List.length_finRange] at hj
          rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
          rfl
        have hword_d : (orbitList M.φ (cycleDart hL i true)).map lab =
            rotateWord (wordInv r) k := by
          rw [← hk, orbitList_pow_eq_rotateList, rotateWord_eq_rotateList, ← rotateList_map,
            hword_base]
        change (orbitList M.φ (cycleDart hL i true)).map lab ∈ Symmetrized R
        rw [hword_d]
        exact symmetrized_rotate (symmetrized_inv hr) k }

lemma ofRelator_outerWord {n : ℕ} {R : List (Word n)} (r : Word n) (hr : r ∈ Symmetrized R)
    (hne : r ≠ []) : (ofRelator r hr hne).outerWord = r := by
  unfold outerWord faceWord ofRelator
  dsimp only
  rw [cycleMap_orbitList_false, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map, List.length_finRange] at hi
    rw [List.getElem_map, List.getElem_finRange]
    rfl

/-- Wedge of two van Kampen diagrams concatenates their outer face words. -/
def wedge {n : ℕ} {R : List (Word n)} (Δ₁ Δ₂ : VKDiagram R) : VKDiagram R where
  M := wedgeMap Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀
  hP := (wedgeMap_planar_connected Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀ Δ₁.hP Δ₁.hC Δ₂.hP Δ₂.hC).1
  hC := (wedgeMap_planar_connected Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀ Δ₁.hP Δ₁.hC Δ₂.hP Δ₂.hC).2
  d₀ := Sum.inl Δ₁.d₀
  lab := Sum.elim Δ₁.lab Δ₂.lab
  hlab_α := fun z ↦ by
    cases z with
    | inl x => exact Δ₁.hlab_α x
    | inr y => exact Δ₂.hlab_α y
  hinner := by
    intro z hz
    cases z with
    | inl x =>
      have hx : ¬ Δ₁.M.φ.SameCycle Δ₁.d₀ x := by
        intro hsc
        apply hz
        have horb := wedgeMap_orbitList_outer Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀
        have hmem : (Sum.inl x : Δ₁.M.D ⊕ Δ₂.M.D) ∈
            orbitList (wedgeMap Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀).φ (Sum.inl Δ₁.d₀) := by
          rw [horb]
          change Sum.inl x ∈ ((orbitList Δ₁.M.φ Δ₁.d₀).map Sum.inl ++
            (orbitList Δ₂.M.φ Δ₂.d₀).map Sum.inr : List (Δ₁.M.D ⊕ Δ₂.M.D))
          rw [List.mem_append]
          exact Or.inl (List.mem_map_of_mem ((mem_orbitList_iff_sameCycle Δ₁.M.φ Δ₁.d₀ x).mpr hsc))
        exact (mem_orbitList_iff_sameCycle _ _ _).mp hmem
      have horb := wedgeMap_orbitList_other_inl Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀ hx
      change (orbitList (wedgeMap Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀).φ (Sum.inl x)).map
        (Sum.elim Δ₁.lab Δ₂.lab) ∈ Symmetrized R
      rw [horb, List.map_map]
      exact Δ₁.hinner x hx
    | inr y =>
      have hy : ¬ Δ₂.M.φ.SameCycle Δ₂.d₀ y := by
        intro hsc
        apply hz
        have horb := wedgeMap_orbitList_outer Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀
        have hmem : (Sum.inr y : Δ₁.M.D ⊕ Δ₂.M.D) ∈
            orbitList (wedgeMap Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀).φ (Sum.inl Δ₁.d₀) := by
          rw [horb]
          change Sum.inr y ∈ ((orbitList Δ₁.M.φ Δ₁.d₀).map Sum.inl ++
            (orbitList Δ₂.M.φ Δ₂.d₀).map Sum.inr : List (Δ₁.M.D ⊕ Δ₂.M.D))
          rw [List.mem_append]
          exact Or.inr (List.mem_map_of_mem ((mem_orbitList_iff_sameCycle Δ₂.M.φ Δ₂.d₀ y).mpr hsc))
        exact (mem_orbitList_iff_sameCycle _ _ _).mp hmem
      have horb := wedgeMap_orbitList_other_inr Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀ hy
      change (orbitList (wedgeMap Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀).φ (Sum.inr y)).map
        (Sum.elim Δ₁.lab Δ₂.lab) ∈ Symmetrized R
      rw [horb, List.map_map]
      exact Δ₂.hinner y hy

lemma wedge_outerWord {n : ℕ} {R : List (Word n)} (Δ₁ Δ₂ : VKDiagram R) :
    (wedge Δ₁ Δ₂).outerWord = Δ₁.outerWord ++ Δ₂.outerWord := by
  have horb := wedgeMap_orbitList_outer Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀
  change (orbitList (wedgeMap Δ₁.M Δ₂.M Δ₁.d₀ Δ₂.d₀).φ (Sum.inl Δ₁.d₀)).map
    (Sum.elim Δ₁.lab Δ₂.lab) = Δ₁.outerWord ++ Δ₂.outerWord
  rw [horb]
  change ((orbitList Δ₁.M.φ Δ₁.d₀).map Sum.inl ++ (orbitList Δ₂.M.φ Δ₂.d₀).map Sum.inr).map
    (Sum.elim Δ₁.lab Δ₂.lab) = Δ₁.outerWord ++ Δ₂.outerWord
  rw [List.map_append, List.map_map, List.map_map]
  rfl

/-- Conjugate a van Kampen diagram by a single letter `a` via wedging with `segmentMap`. -/
def conjLetter {n : ℕ} {R : List (Word n)} (a : Fin n × Bool) (Δ : VKDiagram R) : VKDiagram R :=
  let seg : VKDiagram R :=
    { M := segmentMap
      hP := segmentMap_planar_connected.1
      hC := segmentMap_planar_connected.2
      d₀ := segDart true
      lab := fun b : segmentMap.D ↦ match (b : Bool) with | true => invLetter a | false => a
      hlab_α := fun b ↦ by
        change (match (swap false true) (b : Bool) with | true => invLetter a | false => a) =
          invLetter (match (b : Bool) with | true => invLetter a | false => a)
        cases b
        · rw [swap_apply_left]
        · rw [swap_apply_right, invLetter_invol]
      hinner := fun b hb ↦ by
        exfalso
        cases b
        · exact hb ⟨(1 : ℤ), by rw [zpow_one]; exact segmentMap_φ_true⟩
        · exact hb Perm.SameCycle.rfl }
  let W := wedge seg Δ
  W.reanchor (Sum.inl (segDart false)) (by
    have horb := wedgeMap_orbitList_outer segmentMap Δ.M (segDart true) Δ.d₀
    rw [segmentMap_orbitList] at horb
    have hmem : (Sum.inl (segDart false) : segmentMap.D ⊕ Δ.M.D) ∈
        orbitList (wedgeMap segmentMap Δ.M (segDart true) Δ.d₀).φ (Sum.inl (segDart true)) := by
      rw [horb]
      change Sum.inl (segDart false) ∈
        ([Sum.inl (segDart true), Sum.inl (segDart false)] : List (segmentMap.D ⊕ Δ.M.D)) ++
          List.map Sum.inr (orbitList Δ.M.φ Δ.d₀)
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact (mem_orbitList_iff_sameCycle _ _ _).mp hmem)

lemma conjLetter_outerWord {n : ℕ} {R : List (Word n)} (a : Fin n × Bool) (Δ : VKDiagram R) :
    (conjLetter a Δ).outerWord = [a] ++ Δ.outerWord ++ [invLetter a] := by
  let segLab : segmentMap.D → Fin n × Bool :=
    fun b ↦ match (b : Bool) with | true => invLetter a | false => a
  set W := wedgeMap segmentMap Δ.M (segDart true) Δ.d₀
  let sT : W.D := Sum.inl (segDart true)
  let sF : W.D := Sum.inl (segDart false)
  have h1 : orbitList W.φ sT =
      sT :: sF :: List.map Sum.inr (orbitList Δ.M.φ Δ.d₀) := by
    have h := wedgeMap_orbitList_outer segmentMap Δ.M (segDart true) Δ.d₀
    rw [segmentMap_orbitList] at h
    exact h
  have hstep : W.φ sT = sF := by
    have hlen : 1 < (orbitList W.φ sT).length := by rw [h1]; simp
    have hg := orbitList_getElem W.φ sT 1 hlen
    rw [pow_one] at hg
    rw [← hg]
    simp [h1]
  change (orbitList W.φ sF).map (Sum.elim segLab Δ.lab) = [a] ++ Δ.outerWord ++ [invLetter a]
  rw [← hstep, orbitList_apply_eq_rotateList, h1]
  unfold rotateList
  have hm : 1 % (sT :: sF :: List.map Sum.inr (orbitList Δ.M.φ Δ.d₀)).length = 1 :=
    Nat.mod_eq_of_lt (by simp)
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hm, List.drop_succ_cons,
    List.drop_zero, List.take_succ_cons, List.take_zero]
  change ((Sum.inl (segDart false) : segmentMap.D ⊕ Δ.M.D) ::
      List.map Sum.inr (orbitList Δ.M.φ Δ.d₀) ++ [Sum.inl (segDart true)]).map
      (Sum.elim segLab Δ.lab) = [a] ++ Δ.outerWord ++ [invLetter a]
  rw [List.cons_append, List.map_cons, List.map_append, List.map_map, List.map_singleton]
  rfl

/-- Conjugate a van Kampen diagram by an arbitrary word `c`. -/
def conjWord {n : ℕ} {R : List (Word n)} : Word n → VKDiagram R → VKDiagram R
  | [], Δ => Δ
  | a :: c, Δ => conjLetter a (conjWord c Δ)

lemma conjWord_outerWord_mk {n : ℕ} {R : List (Word n)} (c : Word n) (Δ : VKDiagram R) :
    FreeGroup.mk (conjWord c Δ).outerWord =
      FreeGroup.mk c * FreeGroup.mk Δ.outerWord * (FreeGroup.mk c)⁻¹ := by
  induction c with
  | nil => simp [conjWord]
  | cons a c ih =>
    simp only [conjWord, conjLetter_outerWord]
    have ha_inv : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [invLetter a] := by
      rw [← freeGroup_mk_wordInv]; rfl
    have hcons : FreeGroup.mk (a :: c) = FreeGroup.mk [a] * FreeGroup.mk c :=
      (FreeGroup.mul_mk (L₁ := [a]) (L₂ := c)).symm
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ih, hcons, mul_inv_rev, ha_inv]
    group

/-! ### Section 3: Bouquet Construction from `evalWord R w = 1` -/

/-- Any nontrivial word `w` evaluating to `1` in `PresGroup R` (where every relator in `R` is
nonempty) is represented in `FreeGroup (Fin n)` by the outer boundary of a van Kampen diagram. -/
theorem exists_bouquet_vkDiagram {n : ℕ} {R : List (Word n)}
    (hneR : ∀ r ∈ R, r ≠ []) {w : Word n} (hw_ne : w ≠ []) (hw_cr : IsCyclicallyReduced w)
    (heval : evalWord R w = 1) :
    ∃ Δ : VKDiagram R, FreeGroup.mk Δ.outerWord = FreeGroup.mk w := by
  -- Every element of `Subgroup.normalClosure (relSet R)` is either `1` or the outer word of a
  -- `VKDiagram R`, proved by showing that products of conjugates of `Symmetrized R` form a normal
  -- subgroup containing `relSet R`.
  let S : Set (FreeGroup (Fin n)) :=
    { g | ∃ c : Word n, ∃ r ∈ Symmetrized R, r ≠ [] ∧
      g = FreeGroup.mk c * FreeGroup.mk r * (FreeGroup.mk c)⁻¹ }
  let M : Submonoid (FreeGroup (Fin n)) := Submonoid.closure S
  have hS_inv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro g ⟨c, r, hr, hne, rfl⟩
    refine ⟨c, wordInv r, symmetrized_inv hr, by simp [wordInv, hne], ?_⟩
    rw [freeGroup_mk_wordInv]; group
  have hM_inv : ∀ g ∈ M, g⁻¹ ∈ M := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact Submonoid.subset_closure (hS_inv x hx)
    | one => simp [M.one_mem]
    | mul x y _ _ ihx ihy => rw [mul_inv_rev]; exact M.mul_mem ihy ihx
  have hM_conj : ∀ g ∈ M, ∀ a : FreeGroup (Fin n), a * g * a⁻¹ ∈ M := by
    intro g hg a
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, r, hr, hne, rfl⟩
      apply Submonoid.subset_closure
      refine ⟨FreeGroup.toWord a ++ c, r, hr, hne, ?_⟩
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]; group
    | one => simp [M.one_mem]
    | mul x y _ _ ihx ihy =>
      have h : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
      rw [h]; exact M.mul_mem ihx ihy
  let H : Subgroup (FreeGroup (Fin n)) :=
    { toSubmonoid := M
      inv_mem' := fun {g} hg ↦ hM_inv g hg }
  have : H.Normal := ⟨fun g hg a ↦ hM_conj g hg a⟩
  have hrel_le : relSet R ⊆ (H : Set (FreeGroup (Fin n))) := by
    rintro g ⟨r, hr, rfl⟩
    exact Submonoid.subset_closure ⟨[], r, symmetrized_self hr, hneR r hr, by simp⟩
  have hnc_le : Subgroup.normalClosure (relSet R) ≤ H :=
    Subgroup.normalClosure_le_normal hrel_le
  have hw_mem : FreeGroup.mk w ∈ Subgroup.normalClosure (relSet R) := by
    change QuotientGroup.mk (FreeGroup.mk w) = (1 : PresGroup R) at heval
    exact (QuotientGroup.eq_one_iff _).mp heval
  have hw_M : FreeGroup.mk w ∈ M := hnc_le hw_mem
  have hM_vk : ∀ g ∈ M, g = 1 ∨ ∃ Δ : VKDiagram R, FreeGroup.mk Δ.outerWord = g := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, r, hr, hne, rfl⟩
      right
      refine ⟨conjWord c (ofRelator r hr hne), ?_⟩
      rw [conjWord_outerWord_mk, ofRelator_outerWord]
    | one => exact Or.inl rfl
    | mul x y _ _ ihx ihy =>
      rcases ihx with rfl | ⟨Δ₁, h1⟩
      · simpa using ihy
      · rcases ihy with rfl | ⟨Δ₂, h2⟩
        · exact Or.inr ⟨Δ₁, by simpa using h1⟩
        · exact Or.inr ⟨wedge Δ₁ Δ₂, by rw [wedge_outerWord, ← FreeGroup.mul_mk, h1, h2]⟩
  rcases hM_vk (FreeGroup.mk w) hw_M with h1 | hvk
  · exfalso
    have htw := freeGroup_toWord_mk_of_isFreelyReduced
      (isFreelyReduced_of_isCyclicallyReduced hw_cr)
    rw [h1, FreeGroup.toWord_one] at htw
    exact hw_ne htw.symm
  · exact hvk

/-! ### Section 4: Spur Deletion, Boundary Folding, and Inner-Face Cancellation -/

/-- Deleting a spur edge `{x, M.α x}` (where `M.φ x = M.α x` and `2 < |M.D|`) preserves
planarity, connectivity, and the face count, while omitting `{x, M.α x}` from `x`'s face and
leaving all other faces unchanged. -/
lemma deleteEdge_spur_props (M : CombMap) (hP : M.IsPlanar) (hC : M.numComps = 1)
    (x : M.D) (hspur : M.φ x = M.α x) (hgt2 : 2 < Fintype.card M.D) :
    let M' := M.deleteEdge x
    M'.IsPlanar ∧ M'.numComps = 1 ∧ M'.numFaces = M.numFaces ∧
      (∀ z : M'.D, (orbitList M'.φ z).map (fun t ↦ t.1.1) =
        (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ M.α x)) := by
  classical
  set M' := M.deleteEdge x
  have hσ_αx : M.σ (M.α x) = M.α x := hspur
  have hcard : Fintype.card M'.D + 2 = Fintype.card M.D := M.deleteEdge_card x
  have hne_M' : Nonempty M'.D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z₀⟩ := hne_M'
  -- Every dart of `M'` lies in the `M`-component of `x`; since `M.α x` is a leaf, `M.σ` must move
  -- `x` to some dart in `M'`.
  have hVd : ∃ u : M'.D, M.σ.SameCycle x u.1.1 := by
    have hMx : M.SameComp x z₀.1.1 := by
      obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp hC
      exact Quotient.exact ((hq0 _).trans (hq0 _).symm)
    obtain ⟨u, hu, _⟩ := M.mem_deleteEdge_sameComp_d_or x z₀ hMx
    rcases hu with h1 | h2
    · exact ⟨u, h1⟩
    · exact absurd (h2.eq_of_left hσ_αx).symm (fun h ↦ u.2 (Subtype.ext h))
  have hVad : ¬ ∃ v : M'.D, M.σ.SameCycle (M.α x) v.1.1 := by
    rintro ⟨v, hv⟩
    exact v.2 (Subtype.ext (hv.eq_of_left hσ_αx).symm)
  obtain ⟨u1, hu1⟩ := hVd
  have hσx_ne : M.σ x ≠ x := fun h ↦ u1.1.2 (hu1.eq_of_left h).symm
  set x' : { t : M.D // t ≠ x } := ⟨M.α x, M.α_ne x⟩
  have hσ1_fix : deletePerm M.σ x x' = x' := by
    apply Subtype.ext; rw [deletePerm_val]
    change (if M.σ (M.α x) = x then M.σ x else M.σ (M.α x)) = M.α x
    simp [hσ_αx, M.α_ne x]
  have hV : M'.numVerts + 1 = M.numVerts := by
    change numOrbits (deletePerm (deletePerm M.σ x) x') + 1 = M.numVerts
    rw [numOrbits_deletePerm_fixed _ hσ1_fix, numOrbits_deletePerm_not_fixed M.σ hσx_ne]; rfl
  set ψ : Perm M.D := M.φ * swap x (M.α x)
  have hψ_x : ψ x = M.σ x := by simp [ψ, CombMap.φ, Perm.mul_apply, swap_apply_left, M.α_invol]
  have hψ_αx : ψ (M.α x) = M.α x := by
    simp [ψ, CombMap.φ, Perm.mul_apply, swap_apply_right, hσ_αx]
  have hφ_sc : M.φ.SameCycle x (M.α x) := ⟨(1 : ℤ), by rw [zpow_one]; exact hspur⟩
  have hψ_orbits : numOrbits ψ = M.numFaces + 1 :=
    numOrbits_mul_swap_sameCycle M.φ (M.α_ne x).symm hφ_sc
  have hψx_ne : ψ x ≠ x := by rw [hψ_x]; exact hσx_ne
  have hψ1_fix : deletePerm ψ x x' = x' := by
    apply Subtype.ext; rw [deletePerm_val]
    change (if ψ (M.α x) = x then ψ x else ψ (M.α x)) = M.α x
    simp [hψ_αx, M.α_ne x]
  have hF : M'.numFaces = M.numFaces := by
    have hM'_F : M'.numFaces = numOrbits (deletePerm (deletePerm ψ x) x') := by
      unfold CombMap.numFaces; rw [M.deleteEdge_φ_eq x]; rfl
    have h1 := numOrbits_deletePerm_fixed (deletePerm ψ x) hψ1_fix
    rw [numOrbits_deletePerm_not_fixed ψ hψx_ne, hψ_orbits, ← hM'_F] at h1
    omega
  obtain ⟨_, hc_nonbridge, _⟩ := M.numComps_deleteEdge_cases x
  have hC' : M'.numComps = 1 :=
    (hc_nonbridge (Or.inl ⟨u1, hu1⟩) (fun _ v _ hv ↦ absurd ⟨v, hv⟩ hVad)).trans hC
  have hP' : M'.IsPlanar := by
    unfold CombMap.IsPlanar CombMap.eulerChar at hP ⊢
    have hV' : (M'.numVerts : ℤ) + 1 = M.numVerts := by exact_mod_cast hV
    have hD' : (Fintype.card M'.D : ℤ) + 2 = Fintype.card M.D := by exact_mod_cast hcard
    have hF' : (M'.numFaces : ℤ) = M.numFaces := by exact_mod_cast hF
    rw [hC']
    rw [hC] at hP
    linarith
  have horb : ∀ z : M'.D, (orbitList M'.φ z).map (fun t ↦ t.1.1) =
      (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ M.α x) := by
    intro z
    have hM'_φ : M'.φ = deletePerm (deletePerm ψ x) x' := M.deleteEdge_φ_eq x
    rw [hM'_φ]
    have ha := orbitList_deletePerm_map_val (deletePerm ψ x) x' z
    have hb := orbitList_deletePerm_map_val ψ x z.1
    have hψ_orb : orbitList ψ z.1.1 = (orbitList M.φ z.1.1).filter (· ≠ M.α x) := by
      by_cases hsc : M.φ.SameCycle x z.1.1
      · have hsplit := orbitList_mul_swap_split M.φ (M.α_ne x).symm hφ_sc
        have hψ_fix_orb : orbitList ψ (M.α x) = [M.α x] := by
          have hl : orbitLen ψ (M.α x) = 1 := (orbitLen_eq_one_iff ψ (M.α x)).mpr hψ_αx
          simp [orbitList, hl]
        have hφ_αx_eq : M.φ x = M.α x := hspur
        rw [hφ_αx_eq, show M.φ * swap x (M.α x) = ψ from rfl, hψ_fix_orb] at hsplit
        have hmem_z : z.1.1 ∈ orbitList ψ (M.φ (M.α x)) := by
          have h1 : z.1.1 ∈ orbitList M.φ (M.φ (M.α x)) := by
            rw [mem_orbitList_iff_sameCycle]
            exact (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).trans
              (hφ_sc.symm.trans hsc)
          rw [hsplit, List.mem_append, List.mem_singleton] at h1
          exact h1.resolve_right (fun h ↦ z.2 (Subtype.ext h))
        obtain ⟨k, hk⟩ := ((mem_orbitList_iff_sameCycle ψ _ _).mp hmem_z).exists_nat_pow_eq
        have hstep_ψ : ∀ i, i < orbitLen ψ (M.φ (M.α x)) →
            (ψ ^ i) (M.φ (M.α x)) = (M.φ ^ i) (M.φ (M.α x)) := by
          intro i hi
          have hlen_M : orbitLen M.φ (M.φ (M.α x)) = orbitLen ψ (M.φ (M.α x)) + 1 := by
            have := congrArg List.length hsplit
            rw [orbitList_length, List.length_append, orbitList_length,
              List.length_singleton] at this
            exact this
          have h1 : (orbitList M.φ (M.φ (M.α x)))[i]'(by rw [orbitList_length]; omega) =
              (orbitList ψ (M.φ (M.α x)) ++ [M.α x])[i]'(by
                rw [List.length_append, orbitList_length, List.length_singleton]; omega) := by
            congr 1
          rw [orbitList_getElem, List.getElem_append_left (by rw [orbitList_length]; exact hi),
            orbitList_getElem] at h1
          exact h1.symm
        set r := k % orbitLen ψ (M.φ (M.α x))
        have hr_lt : r < orbitLen ψ (M.φ (M.α x)) :=
          Nat.mod_lt k (orbitLen_pos ψ (M.φ (M.α x)))
        have hz_eq_ψ : (ψ ^ r) (M.φ (M.α x)) = z.1.1 := by rw [pow_mod_orbitLen, hk]
        have hz_eq_φ : (M.φ ^ r) (M.φ (M.α x)) = z.1.1 := by rw [← hstep_ψ r hr_lt, hz_eq_ψ]
        have hL_eq : orbitList ψ z.1.1 = rotateList (orbitList ψ (M.φ (M.α x))) r := by
          rw [← hz_eq_ψ, orbitList_pow_eq_rotateList]
        have hR_eq : orbitList M.φ z.1.1 = rotateList (orbitList M.φ (M.φ (M.α x))) r := by
          rw [← hz_eq_φ, orbitList_pow_eq_rotateList]
        rw [hL_eq, hR_eq, hsplit]
        have hlen_ψ : (orbitList ψ (M.φ (M.α x))).length = orbitLen ψ (M.φ (M.α x)) :=
          orbitList_length _ _
        have hne1 : (orbitList ψ (M.φ (M.α x))).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (orbitList_ne_nil _ _)
        have hne2 : (orbitList ψ (M.φ (M.α x)) ++ [M.α x]).isEmpty = false := by simp
        unfold rotateList
        have hm1 : r % (orbitList ψ (M.φ (M.α x))).length = r :=
          Nat.mod_eq_of_lt (by rw [hlen_ψ]; exact hr_lt)
        have hm2 : r % (orbitList ψ (M.φ (M.α x)) ++ [M.α x]).length = r :=
          Nat.mod_eq_of_lt (by rw [List.length_append, hlen_ψ, List.length_singleton]; omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, hm1, hm2]
        change (orbitList ψ (M.φ (M.α x))).drop r ++ (orbitList ψ (M.φ (M.α x))).take r =
          ((orbitList ψ (M.φ (M.α x)) ++ [M.α x]).drop r ++
            (orbitList ψ (M.φ (M.α x)) ++ [M.α x]).take r).filter (· ≠ M.α x)
        rw [List.drop_append_of_le_length (by rw [hlen_ψ]; omega),
          List.take_append_of_le_length (by rw [hlen_ψ]; omega)]
        rw [List.filter_append, List.filter_append]
        have hf_all : (orbitList ψ (M.φ (M.α x))).filter (· ≠ M.α x) =
            orbitList ψ (M.φ (M.α x)) := by
          rw [List.filter_eq_self]
          intro a ha; rw [decide_eq_true_iff]; intro hax
          rw [hax] at ha
          have hnd := orbitList_nodup M.φ (M.φ (M.α x))
          rw [hsplit, List.nodup_append] at hnd
          exact hnd.2.2 (M.α x) ha (M.α x) (by simp) rfl
        have hfd : ((orbitList ψ (M.φ (M.α x))).drop r).filter (· ≠ M.α x) =
            (orbitList ψ (M.φ (M.α x))).drop r :=
          List.filter_eq_self.mpr fun a ha ↦
            (List.filter_eq_self.mp hf_all) a (List.mem_of_mem_drop ha)
        have hft : ((orbitList ψ (M.φ (M.α x))).take r).filter (· ≠ M.α x) =
            (orbitList ψ (M.φ (M.α x))).take r :=
          List.filter_eq_self.mpr fun a ha ↦
            (List.filter_eq_self.mp hf_all) a (List.mem_of_mem_take ha)
        rw [hfd, hft]; simp
      · have hnot1 : ¬ M.φ.SameCycle x z.1.1 := hsc
        have hnot2 : ¬ M.φ.SameCycle (M.α x) z.1.1 := fun h ↦ hsc (hφ_sc.trans h)
        rw [orbitList_mul_swap_other M.φ hnot1 hnot2]
        symm
        exact List.filter_eq_self.mpr fun a ha ↦ by
          rw [decide_eq_true_iff]; intro hax; rw [hax] at ha
          exact hnot2 ((mem_orbitList_iff_sameCycle M.φ z.1.1 (M.α x)).mp ha).symm
    calc (orbitList (deletePerm (deletePerm ψ x) x') z).map (fun t ↦ t.1.1)
        = ((orbitList (deletePerm (deletePerm ψ x) x') z).map Subtype.val).map Subtype.val := by
            rw [List.map_map]; rfl
      _ = ((orbitList (deletePerm ψ x) z.1).filter (· ≠ x')).map Subtype.val := by rw [ha]
      _ = ((orbitList (deletePerm ψ x) z.1).map Subtype.val).filter (· ≠ M.α x) := by
            rw [List.filter_map]; congr 1
            exact List.filter_congr (fun a _ ↦ by
              simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, x'])
      _ = ((orbitList ψ z.1.1).filter (· ≠ x)).filter (· ≠ M.α x) := by rw [hb]
      _ = (((orbitList M.φ z.1.1).filter (· ≠ M.α x)).filter (· ≠ x)).filter (· ≠ M.α x) := by
            rw [hψ_orb]
      _ = (orbitList M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ M.α x) := by
            rw [List.filter_filter, List.filter_filter]
            refine List.filter_congr fun d _ ↦ ?_
            by_cases hdx : d = x
            · simp [hdx]
            · by_cases hdα : d = M.α x
              · simp [hdα]
              · simp only [ne_eq, hdx, hdα, not_false_eq_true, and_self, decide_true, Bool.and_self]
  exact ⟨hP', hC', hF, horb⟩

/-- Deleting two consecutive inverse-labeled darts `x` and `y = M.φ x` from a cyclic orbit list
leaves `FreeGroup.mk` of the mapped word conjugate to the original word! -/
lemma freeGroup_conj_filter_pair {n : ℕ} {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) (lab : D → Fin n × Bool) (x z : D)
    (hxy : π x ≠ x) (hinv : lab (π x) = invLetter (lab x))
    (hz_sc : π.SameCycle x z) (hz1 : z ≠ x) (hz2 : z ≠ π x) :
    ∃ g : FreeGroup (Fin n),
      FreeGroup.mk (((orbitList π z).filter (fun d ↦ d ≠ x ∧ d ≠ π x)).map lab) =
        g * FreeGroup.mk ((orbitList π z).map lab) * g⁻¹ := by
  -- Rotate `orbitList π z` to start at `x`: `[x, π x] ++ rest`.
  have hmem_x : x ∈ orbitList π z := (mem_orbitList_iff_sameCycle π z x).mpr hz_sc.symm
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem_x
  rw [orbitList_length] at hk_lt
  rw [orbitList_getElem] at hk_eq
  have hL_ge3 : 3 ≤ orbitLen π z := by
    have hnd := orbitList_nodup π z
    have hmem_z : z ∈ orbitList π z := (mem_orbitList_iff_sameCycle π z z).mpr Perm.SameCycle.rfl
    have hmem_y : π x ∈ orbitList π z :=
      (mem_orbitList_iff_sameCycle π z (π x)).mpr
        (hz_sc.symm.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
    have hsub : ({z, x, π x} : Finset D) ⊆ (orbitList π z).toFinset := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [List.mem_toFinset]
      rcases ha with rfl | rfl | rfl <;> assumption
    have hcard3 : ({z, x, π x} : Finset D).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy.symm]
      simp [hz1, hz2]
    have hle := Finset.card_le_card hsub
    rw [hcard3, List.toFinset_card_of_nodup hnd, orbitList_length] at hle
    exact hle
  -- `orbitList π z` splits at `k` into `A ++ B` where `B ++ A = orbitList π x = x :: π x :: R`.
  have hrot : orbitList π x = rotateList (orbitList π z) k := by
    rw [← hk_eq, orbitList_pow_eq_rotateList]
  have hlen_x : orbitLen π x = orbitLen π z := orbitLen_eq_of_sameCycle π hz_sc
  have horb_x : ∃ rest : List D, orbitList π x = x :: π x :: rest ∧
      x ∉ rest ∧ π x ∉ rest := by
    have hlen3 : 2 ≤ (orbitList π x).length := by rw [orbitList_length, hlen_x]; omega
    rcases hox : orbitList π x with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hox] at hlen3
    · simp [hox] at hlen3
    · have ha : a = x := by
        have h0 := orbitList_getElem π x 0 (by rw [hox]; simp)
        simpa [hox] using h0
      have hb : b = π x := by
        have h1 := orbitList_getElem π x 1 (by rw [hox]; simp)
        simpa [hox] using h1
      subst a; subst b
      have hnd := orbitList_nodup π x
      rw [hox, List.nodup_cons, List.nodup_cons] at hnd
      exact ⟨rest, rfl, fun h ↦ hnd.1 (List.mem_cons_of_mem _ h), hnd.2.1⟩
  obtain ⟨rest, hox, hx_nr, hy_nr⟩ := horb_x
  set r := (orbitLen π z - k) % orbitLen π z
  have hrot_back : orbitList π z = rotateList (orbitList π x) r := by
    rw [hrot, rotateList_rotateList]
    have hdiv : (k + r) % orbitLen π z = 0 := by
      have hk_pos : 0 < k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, Perm.coe_one, id_eq] at hk_eq; exact hz1 hk_eq
      have hr_eq : r = orbitLen π z - k := Nat.mod_eq_of_lt (by omega)
      rw [hr_eq, Nat.add_sub_of_le (by omega), Nat.mod_self]
    rw [← rotateList_mod, orbitList_length, hdiv, rotateList_zero]
  have hr_ge2 : 2 ≤ r := by
    have hr_lt : r < orbitLen π z := Nat.mod_lt _ (by omega)
    by_contra hlt
    have hget0 : (orbitList π z)[0]'(by rw [orbitList_length]; omega) = z := by
      rw [orbitList_getElem]; rfl
    have hget0' : (orbitList π z)[0]'(by rw [orbitList_length]; omega) =
        (orbitList π x)[r]'(by rw [orbitList_length, hlen_x]; exact hr_lt) := by
      calc (orbitList π z)[0]'(by rw [orbitList_length]; omega)
          = (rotateList (orbitList π x) r)[0]'(by
              rw [rotateList_length, orbitList_length, hlen_x]; omega) := by congr 1
        _ = (orbitList π x)[(r + 0) % (orbitList π x).length]'(by
              exact Nat.mod_lt _ (by rw [orbitList_length, hlen_x]; omega)) := by
              rw [rotateList_getElem]
        _ = (orbitList π x)[r]'(by rw [orbitList_length, hlen_x]; exact hr_lt) := by
              congr 1; rw [orbitList_length, hlen_x, add_zero, Nat.mod_eq_of_lt hr_lt]
    rw [hget0, orbitList_getElem] at hget0'
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with hr0 | hr1
    · rw [hr0, pow_zero, Perm.coe_one, id_eq] at hget0'; exact hz1 hget0'
    · rw [hr1, pow_one] at hget0'; exact hz2 hget0'
  have hr_lt : r < (x :: π x :: rest).length := by
    rw [← hox, orbitList_length, hlen_x]; exact Nat.mod_lt _ (by omega)
  have hsplit_z : orbitList π z = rest.drop (r - 2) ++ [x, π x] ++ rest.take (r - 2) := by
    rw [hrot_back, hox]; unfold rotateList
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hr_lt]
    have hdrop : (x :: π x :: rest).drop r = rest.drop (r - 2) := by
      rcases hr2 : r with _ | _ | r'
      · omega
      · omega
      · simp
    have htake : (x :: π x :: rest).take r = [x, π x] ++ rest.take (r - 2) := by
      rcases hr2 : r with _ | _ | r'
      · omega
      · omega
      · simp
    change (x :: π x :: rest).drop r ++ (x :: π x :: rest).take r = _
    rw [hdrop, htake, ← List.append_assoc]
  have hfilt : (orbitList π z).filter (fun d ↦ d ≠ x ∧ d ≠ π x) =
      rest.drop (r - 2) ++ rest.take (r - 2) := by
    rw [hsplit_z, List.filter_append, List.filter_append]
    have hf1 : (rest.drop (r - 2)).filter (fun d ↦ d ≠ x ∧ d ≠ π x) = rest.drop (r - 2) :=
      List.filter_eq_self.mpr fun a ha ↦ by
        have hm := List.mem_of_mem_drop ha
        rw [decide_eq_true_iff]
        exact ⟨fun h ↦ hx_nr (h ▸ hm), fun h ↦ hy_nr (h ▸ hm)⟩
    have hf2 : ([x, π x]).filter (fun d ↦ d ≠ x ∧ d ≠ π x) = [] := by simp
    have hf3 : (rest.take (r - 2)).filter (fun d ↦ d ≠ x ∧ d ≠ π x) = rest.take (r - 2) :=
      List.filter_eq_self.mpr fun a ha ↦ by
        have hm := List.mem_of_mem_take ha
        rw [decide_eq_true_iff]
        exact ⟨fun h ↦ hx_nr (h ▸ hm), fun h ↦ hy_nr (h ▸ hm)⟩
    rw [hf1, hf2, hf3, List.append_nil]
  refine ⟨1, ?_⟩
  rw [one_mul, inv_one, mul_one, hfilt, hsplit_z]
  simp only [List.map_append, List.map_cons, List.map_nil, hinv]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have hpair : FreeGroup.mk [lab x, invLetter (lab x)] = 1 := by
    have h1 := freeGroup_mk_wordInv [lab x]
    have h2 : FreeGroup.mk [lab x, invLetter (lab x)] =
        FreeGroup.mk [lab x] * FreeGroup.mk [invLetter (lab x)] :=
      (FreeGroup.mul_mk (L₁ := [lab x]) (L₂ := [invLetter (lab x)])).symm
    rw [h2, show [invLetter (lab x)] = wordInv [lab x] from rfl, h1, mul_inv_cancel]
  rw [hpair, mul_one]

/-- Folding adjacent inverse pairs along the outer boundary of a `VKDiagram R` produces a diagram
with `numFaces ≤ Δ.M.numFaces`, `|D'| ≤ |D|`, whose outer word is a rotation of `w`. -/
theorem fold_boundary_to_cyclicallyReduced {n : ℕ} {R : List (Word n)}
    {w : Word n} (hw_ne : w ≠ []) (hw_cr : IsCyclicallyReduced w) :
    ∀ (m : ℕ) (Δ : VKDiagram R), Fintype.card Δ.M.D = m →
      (∃ g : FreeGroup (Fin n), FreeGroup.mk Δ.outerWord = g * FreeGroup.mk w * g⁻¹) →
      ∃ Δ' : VKDiagram R,
        Δ'.M.numFaces ≤ Δ.M.numFaces ∧ Fintype.card Δ'.M.D ≤ Fintype.card Δ.M.D ∧
        ∃ k : ℕ, Δ'.outerWord = rotateWord w k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Δ hm hconj
    by_cases hcr : IsCyclicallyReduced Δ.outerWord
    · exact ⟨Δ, le_refl _, le_refl _, freeGroup_conj_cyclicallyReduced_iff_rotate hcr hw_cr hconj⟩
    · -- Since `Δ.outerWord` is not cyclically reduced, find `x` on `f_∞` with
      -- `Δ.lab (Δ.M.φ x) = invLetter (Δ.lab x)`.
      have hex_pair : ∃ x : Δ.M.D, Δ.M.φ.SameCycle Δ.d₀ x ∧
          Δ.lab (Δ.M.φ x) = invLetter (Δ.lab x) := by
        unfold IsCyclicallyReduced at hcr
        push Not at hcr
        obtain ⟨i, hi, hinv⟩ := hcr
        have hi' : (i + 1) % Δ.outerWord.length < Δ.outerWord.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
        have htrue : isInvLetter (Δ.outerWord[i]'hi)
            (Δ.outerWord[(i + 1) % Δ.outerWord.length]'hi') = true := by
          cases h : isInvLetter (Δ.outerWord[i]'hi)
              (Δ.outerWord[(i + 1) % Δ.outerWord.length]'hi')
          · exact absurd h hinv
          · rfl
        refine ⟨(Δ.M.φ ^ i) Δ.d₀, ⟨(i : ℤ), by rw [zpow_natCast]⟩, ?_⟩
        have h1 : (Δ.outerWord[i]'hi) = Δ.lab ((Δ.M.φ ^ i) Δ.d₀) := by
          simp [outerWord, faceWord, orbitList_getElem]
        have h2 : (Δ.outerWord[(i + 1) % Δ.outerWord.length]'hi') =
            Δ.lab (Δ.M.φ ((Δ.M.φ ^ i) Δ.d₀)) := by
          simp [outerWord, faceWord, orbitList_getElem, orbitList_length,
            pow_mod_orbitLen, pow_succ', Perm.mul_apply]
        rw [h1, h2, isInvLetter_iff] at htrue
        exact htrue
      obtain ⟨x, hx_sc, hlab_inv⟩ := hex_pair
      set y := Δ.M.φ x
      have hyx : y ≠ x := fun h ↦ invLetter_ne_self (Δ.lab x) (by rw [← hlab_inv, h])
      have hlen_ge3 : 3 ≤ orbitLen Δ.M.φ x := by
        have hne1 : FreeGroup.mk Δ.outerWord ≠ 1 := by
          obtain ⟨g, hg⟩ := hconj
          intro h1
          rw [h1] at hg
          have hgw : FreeGroup.mk w = 1 := by
            calc FreeGroup.mk w
                = g⁻¹ * (g * FreeGroup.mk w * g⁻¹) * g := by group
              _ = g⁻¹ * 1 * g := by rw [← hg]
              _ = 1 := by group
          have htw := freeGroup_toWord_mk_of_isFreelyReduced
            (isFreelyReduced_of_isCyclicallyReduced hw_cr)
          rw [hgw, FreeGroup.toWord_one] at htw
          exact hw_ne htw.symm
        by_contra hlt
        have hpos := orbitLen_pos Δ.M.φ x
        have hne1_len : orbitLen Δ.M.φ x ≠ 1 := fun h1 ↦ hyx ((orbitLen_eq_one_iff _ _).mp h1)
        have hlen2 : orbitLen Δ.M.φ x = 2 := by omega
        have hox : orbitList Δ.M.φ x = [x, y] := by
          simp only [orbitList, hlen2, List.range_succ, List.range_zero, List.map_append,
            List.map_cons, List.map_nil, List.nil_append, pow_zero, Perm.coe_one, id_eq, pow_one]
          rfl
        obtain ⟨k, hk⟩ := Δ.faceWord_sameCycle_rotate hx_sc.symm
        have hmk_rot : FreeGroup.mk Δ.outerWord = 1 := by
          change FreeGroup.mk (Δ.faceWord Δ.d₀) = 1
          rw [hk, show Δ.faceWord x = [Δ.lab x, invLetter (Δ.lab x)] by
            unfold faceWord; rw [hox]; simp [hlab_inv]]
          rw [rotateWord_eq_rotateList]; unfold rotateList
          have hm2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hm2 with h0 | h1'
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil, Nat.reduceAdd, h0, List.drop_zero,
              List.take_zero, List.append_nil]
            have h1 := freeGroup_mk_wordInv [Δ.lab x]
            have h2 : FreeGroup.mk [Δ.lab x, invLetter (Δ.lab x)] =
                FreeGroup.mk [Δ.lab x] * FreeGroup.mk [invLetter (Δ.lab x)] :=
              (FreeGroup.mul_mk (L₁ := [Δ.lab x]) (L₂ := [invLetter (Δ.lab x)])).symm
            rw [h2, show [invLetter (Δ.lab x)] = wordInv [Δ.lab x] from rfl, h1, mul_inv_cancel]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil, Nat.reduceAdd, h1', List.drop_succ_cons,
              List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append,
              List.nil_append]
            have h1 := freeGroup_mk_wordInv [invLetter (Δ.lab x)]
            have h2 : FreeGroup.mk [invLetter (Δ.lab x), Δ.lab x] =
                FreeGroup.mk [invLetter (Δ.lab x)] * FreeGroup.mk [Δ.lab x] :=
              (FreeGroup.mul_mk (L₁ := [invLetter (Δ.lab x)]) (L₂ := [Δ.lab x])).symm
            rw [h2, show [Δ.lab x] = wordInv [invLetter (Δ.lab x)] by
              simp [wordInv, invLetter], h1, mul_inv_cancel]
        exact hne1 hmk_rot
      set d_keep := Δ.M.φ y
      have hdk_ne_x : d_keep ≠ x := by
        intro h
        have h2 : (Δ.M.φ ^ 2) x = x := by rw [pow_two, Perm.mul_apply]; exact h
        have hle := orbitLen_le_of_pow_eq Δ.M.φ x (by decide) h2
        omega
      have hdk_ne_y : d_keep ≠ y := fun h ↦ hyx (Δ.M.φ.injective h)
      have hdk_sc : Δ.M.φ.SameCycle x d_keep :=
        ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩
      have hconj_dk : ∃ g : FreeGroup (Fin n),
          FreeGroup.mk (Δ.faceWord d_keep) = g * FreeGroup.mk w * g⁻¹ := by
        obtain ⟨k, hk⟩ := Δ.faceWord_sameCycle_rotate (hx_sc.trans hdk_sc)
        obtain ⟨g, hg⟩ := hconj
        rw [hk, rotateWord_eq_rotateList]; unfold rotateList
        have hne_o : (Δ.faceWord Δ.d₀).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (Δ.faceWord_ne_nil Δ.d₀)
        simp only [hne_o, Bool.false_eq_true, ↓reduceIte]
        set t := k % Δ.outerWord.length
        refine ⟨(FreeGroup.mk (Δ.outerWord.take t))⁻¹ * g, ?_⟩
        change FreeGroup.mk (Δ.outerWord.drop t ++ Δ.outerWord.take t) = _
        have hsp : FreeGroup.mk Δ.outerWord =
            FreeGroup.mk (Δ.outerWord.take t) * FreeGroup.mk (Δ.outerWord.drop t) := by
          rw [FreeGroup.mul_mk, List.take_append_drop]
        rw [← FreeGroup.mul_mk, mul_inv_rev, inv_inv,
          show (FreeGroup.mk (Δ.outerWord.take t))⁻¹ * g * FreeGroup.mk w *
            (g⁻¹ * FreeGroup.mk (Δ.outerWord.take t)) =
            (FreeGroup.mk (Δ.outerWord.take t))⁻¹ * (g * FreeGroup.mk w * g⁻¹) *
            FreeGroup.mk (Δ.outerWord.take t) by group,
          ← hg, hsp]
        group
      by_cases hyα : y = Δ.M.α x
      · have hgt2 : 2 < Fintype.card Δ.M.D := by
          have hle : (orbitList Δ.M.φ x).length ≤ Fintype.card Δ.M.D := by
            rw [← List.toFinset_card_of_nodup (orbitList_nodup Δ.M.φ x)]
            exact Finset.card_le_univ _
          rw [orbitList_length] at hle; omega
        obtain ⟨hP', hC', hF', horb'⟩ := deleteEdge_spur_props Δ.M Δ.hP Δ.hC x hyα hgt2
        let d_keep' : (Δ.M.deleteEdge x).D :=
          ⟨⟨d_keep, hdk_ne_x⟩, fun h ↦ hdk_ne_y (by rw [hyα]; exact congrArg Subtype.val h)⟩
        let Δ₁ : VKDiagram R :=
          { M := Δ.M.deleteEdge x
            hP := hP'
            hC := hC'
            d₀ := d_keep'
            lab := fun t ↦ Δ.lab t.1.1
            hlab_α := fun t ↦ Δ.hlab_α t.1.1
            hinner := by
              intro z hz
              have hnot_x : ¬ Δ.M.φ.SameCycle x z.1.1 := by
                intro hsc
                apply hz
                have hmem : z.1.1 ∈ (orbitList Δ.M.φ d_keep).filter
                    (fun d ↦ d ≠ x ∧ d ≠ Δ.M.α x) := by
                  rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                  exact ⟨hdk_sc.symm.trans hsc, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
                rw [← horb' d_keep', List.mem_map] at hmem
                obtain ⟨w', hw', hweq⟩ := hmem
                have : w' = z := Subtype.ext (Subtype.ext hweq)
                subst this
                exact (mem_orbitList_iff_sameCycle _ _ _).mp hw'
              have hnot_d0 : ¬ Δ.M.φ.SameCycle Δ.d₀ z.1.1 := fun h ↦ hnot_x (hx_sc.symm.trans h)
              have hfilt_eq : (orbitList Δ.M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.α x) =
                  orbitList Δ.M.φ z.1.1 :=
                List.filter_eq_self.mpr fun a ha ↦ by
                  rw [decide_eq_true_iff]
                  refine ⟨fun hax ↦ hnot_x ((mem_orbitList_iff_sameCycle _ _ _).mp (hax ▸ ha)).symm,
                    fun haα ↦ hnot_x (by
                      have hsc_a :=
                        (mem_orbitList_iff_sameCycle Δ.M.φ z.1.1 (Δ.M.α x)).mp (haα ▸ ha)
                      exact Perm.SameCycle.trans ⟨(1 : ℤ), by rw [zpow_one]; exact hyα⟩ hsc_a.symm)⟩
              have hmap : (orbitList (Δ.M.deleteEdge x).φ z).map (fun t ↦ Δ.lab t.1.1) =
                  (orbitList Δ.M.φ z.1.1).map Δ.lab := by
                calc (orbitList (Δ.M.deleteEdge x).φ z).map (fun t ↦ Δ.lab t.1.1)
                    = ((orbitList (Δ.M.deleteEdge x).φ z).map (fun t ↦ t.1.1)).map Δ.lab := by
                        rw [List.map_map]; rfl
                  _ = ((orbitList Δ.M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.α x)).map Δ.lab := by
                        rw [horb' z]
                  _ = (orbitList Δ.M.φ z.1.1).map Δ.lab := by rw [hfilt_eq]
              rw [hmap]
              exact Δ.hinner z.1.1 hnot_d0 }
        have hcard1 : Fintype.card Δ₁.M.D < m := by
          change Fintype.card (Δ.M.deleteEdge x).D < m
          have := Δ.M.deleteEdge_card x; omega
        have hconj1 : ∃ g : FreeGroup (Fin n),
            FreeGroup.mk Δ₁.outerWord = g * FreeGroup.mk w * g⁻¹ := by
          have h1 : Δ₁.outerWord =
              ((orbitList Δ.M.φ d_keep).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.φ x)).map Δ.lab := by
            calc Δ₁.outerWord
                = ((orbitList (Δ.M.deleteEdge x).φ d_keep').map (fun t ↦ t.1.1)).map Δ.lab := by
                    rw [List.map_map]; rfl
              _ = ((orbitList Δ.M.φ d_keep).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.α x)).map Δ.lab := by
                    rw [horb' d_keep']
              _ = ((orbitList Δ.M.φ d_keep).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.φ x)).map Δ.lab := by
                    rw [← hyα]
          rw [h1]
          obtain ⟨g₁, hg₁⟩ := freeGroup_conj_filter_pair Δ.M.φ Δ.lab x d_keep hyx hlab_inv
            hdk_sc hdk_ne_x hdk_ne_y
          obtain ⟨g₂, hg₂⟩ := hconj_dk
          refine ⟨g₁ * g₂, ?_⟩
          rw [hg₁, (show (orbitList Δ.M.φ d_keep).map Δ.lab = Δ.faceWord d_keep from rfl), hg₂,
            mul_inv_rev]
          group
        obtain ⟨Δ', hF'', hD'', hrot'⟩ := ih (Fintype.card Δ₁.M.D) hcard1 Δ₁ rfl hconj1
        have hF1 : Δ₁.M.numFaces = Δ.M.numFaces := hF'
        exact ⟨Δ', by omega, by omega, hrot'⟩
      · -- General zip case: apply `zipMap` and restrict to `d_keep`'s component!
        set Z := zipMap Δ.M x hyx hyα
        obtain ⟨hZP, _, hZF⟩ := zipMap_isPlanar Δ.M Δ.hP Δ.hC x hyx hyα
        let d_keep_Z : Z.D := ⟨⟨d_keep, hdk_ne_x⟩, fun h ↦ hdk_ne_y (congrArg Subtype.val h)⟩
        set M' := Z.restrictComp d_keep_Z
        obtain ⟨hP', hC'⟩ := Z.isPlanar_restrictComp hZP d_keep_Z
        have hcardZ : Fintype.card Z.D + 2 = Fintype.card Δ.M.D := zipMap_card Δ.M x hyx hyα
        have hcardM' : Fintype.card M'.D ≤ Fintype.card Z.D :=
          Fintype.card_le_of_injective (fun t : M'.D ↦ t.1) Subtype.val_injective
        have hcard_lt : Fintype.card M'.D < m := by omega
        -- Face orbits in `M'` embed identically into `Z`!
        have horb_M' : ∀ z : M'.D, (orbitList M'.φ z).map (fun t : M'.D ↦ t.1) =
            orbitList Z.φ z.1 := by
          intro z
          have hpow : ∀ k : ℕ, ((M'.φ ^ k) z).1 = (Z.φ ^ k) z.1 := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
          have hlen : orbitLen M'.φ z = orbitLen Z.φ z.1 := by
            apply le_antisymm
            · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos Z.φ z.1)
                (Subtype.ext (by rw [hpow, pow_orbitLen_eq]))
            · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _)
                (by rw [← hpow, pow_orbitLen_eq])
          apply List.ext_getElem
          · rw [List.length_map, orbitList_length, orbitList_length, hlen]
          · intro i _ _; rw [List.getElem_map, orbitList_getElem, orbitList_getElem, hpow]
        have hF_le : M'.numFaces ≤ Δ.M.numFaces := by
          have hF_Z : Z.numFaces = Δ.M.numFaces := hZF hdk_ne_x
          -- Injection from `M'`-faces into `Z`-faces:
          have hle_Z : M'.numFaces ≤ Z.numFaces := by
            classical
            unfold CombMap.numFaces numOrbits
            let f : Quotient (Perm.SameCycle.setoid M'.φ) → Quotient (Perm.SameCycle.setoid Z.φ) :=
              Quotient.lift (fun z : M'.D ↦ Quotient.mk _ z.1) (fun a b h ↦ by
                apply Quotient.sound
                obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
                have hpow : ∀ k : ℕ, ((M'.φ ^ k) a).1 = (Z.φ ^ k) a.1 := by
                  intro k; induction k with
                  | zero => rfl
                  | succ k ih =>
                    rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
                exact ⟨(k : ℤ), by rw [zpow_natCast, ← hpow, hk]⟩)
            have hf_inj : Function.Injective f := by
              intro q₁ q₂ h
              refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) h
              have hscZ : Z.φ.SameCycle a.1 b.1 := Quotient.exact hab
              have hmem : b.1 ∈ orbitList Z.φ a.1 :=
                (mem_orbitList_iff_sameCycle Z.φ a.1 b.1).mpr hscZ
              rw [← horb_M' a, List.mem_map] at hmem
              obtain ⟨w', hw', hweq⟩ := hmem
              have : w' = b := Subtype.ext hweq
              subst this
              exact Quotient.sound ((mem_orbitList_iff_sameCycle M'.φ a w').mp hw')
            exact Fintype.card_le_of_injective f hf_inj
          omega
        let d₀' : M'.D := ⟨d_keep_Z, Relation.EqvGen.refl _⟩
        let Δ₁ : VKDiagram R :=
          { M := M'
            hP := hP'
            hC := hC'
            d₀ := d₀'
            lab := fun t ↦ Δ.lab t.1.1.1
            hlab_α := fun t ↦ by
              change Δ.lab (Z.α t.1).1.1 = invLetter (Δ.lab t.1.1.1)
              rw [zipMap_α_val]
              split_ifs with h1 h2
              · rw [h1, Δ.hlab_α y, Δ.hlab_α x, hlab_inv, invLetter_invol]
              · rw [h2, Δ.hlab_α x, Δ.hlab_α y, hlab_inv, invLetter_invol]
              · exact Δ.hlab_α t.1.1.1
            hinner := by
              intro z hz
              have hnot_x : ¬ Δ.M.φ.SameCycle x z.1.1.1 := by
                intro hsc
                apply hz
                have hmem : z.1.1.1 ∈ (orbitList Δ.M.φ d_keep).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
                  rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                  exact ⟨hdk_sc.symm.trans hsc, z.1.1.2, fun h ↦ z.1.2 (Subtype.ext h)⟩
                rw [← zipMap_orbitList Δ.M x hyx hyα d_keep_Z, List.mem_map] at hmem
                obtain ⟨wZ, hwZ, hwZeq⟩ := hmem
                have hweqZ : wZ = z.1 := Subtype.ext (Subtype.ext hwZeq)
                subst hweqZ
                rw [← horb_M' d₀', List.mem_map] at hwZ
                obtain ⟨wM, hwM, hwMeq⟩ := hwZ
                have : wM = z := Subtype.ext hwMeq
                subst this
                exact (mem_orbitList_iff_sameCycle M'.φ d₀' wM).mp hwM
              have hnot_d0 : ¬ Δ.M.φ.SameCycle Δ.d₀ z.1.1.1 := fun h ↦ hnot_x (hx_sc.symm.trans h)
              have hfilt_eq : (orbitList Δ.M.φ z.1.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ y) =
                  orbitList Δ.M.φ z.1.1.1 :=
                List.filter_eq_self.mpr fun a ha ↦ by
                  rw [decide_eq_true_iff]
                  refine ⟨fun hax ↦ hnot_x ((mem_orbitList_iff_sameCycle _ _ _).mp (hax ▸ ha)).symm,
                    fun hay ↦ hnot_x ((Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans
                      ((mem_orbitList_iff_sameCycle Δ.M.φ z.1.1.1 y).mp (hay ▸ ha)).symm)⟩
              have hmap : (orbitList M'.φ z).map (fun t ↦ Δ.lab t.1.1.1) =
                  (orbitList Δ.M.φ z.1.1.1).map Δ.lab := by
                calc (orbitList M'.φ z).map (fun t ↦ Δ.lab t.1.1.1)
                    = ((orbitList M'.φ z).map (fun t : M'.D ↦ t.1)).map (fun t ↦ Δ.lab t.1.1) := by
                        rw [List.map_map]; rfl
                  _ = (orbitList Z.φ z.1).map (fun t ↦ Δ.lab t.1.1) := by rw [horb_M' z]
                  _ = ((orbitList Z.φ z.1).map (fun t ↦ t.1.1)).map Δ.lab := by
                        rw [List.map_map]; rfl
                  _ = ((orbitList Δ.M.φ z.1.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ y)).map Δ.lab := by
                        rw [zipMap_orbitList]
                  _ = (orbitList Δ.M.φ z.1.1.1).map Δ.lab := by rw [hfilt_eq]
              rw [hmap]
              exact Δ.hinner z.1.1.1 hnot_d0 }
        have hconj1 : ∃ g : FreeGroup (Fin n),
            FreeGroup.mk Δ₁.outerWord = g * FreeGroup.mk w * g⁻¹ := by
          have h1 : Δ₁.outerWord =
              ((orbitList Δ.M.φ d_keep).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.φ x)).map Δ.lab := by
            change (orbitList M'.φ d₀').map (fun t : M'.D ↦ Δ.lab t.1.1.1) = _
            calc (orbitList M'.φ d₀').map (fun t : M'.D ↦ Δ.lab t.1.1.1)
                = ((orbitList M'.φ d₀').map (fun t : M'.D ↦ t.1)).map (fun t ↦ Δ.lab t.1.1) := by
                    rw [List.map_map]; rfl
              _ = (orbitList Z.φ d_keep_Z).map (fun t ↦ Δ.lab t.1.1) := by rw [horb_M' d₀']
              _ = ((orbitList Z.φ d_keep_Z).map (fun t ↦ t.1.1)).map Δ.lab := by
                    rw [List.map_map]; rfl
              _ = ((orbitList Δ.M.φ d_keep).filter (fun d ↦ d ≠ x ∧ d ≠ Δ.M.φ x)).map Δ.lab := by
                    rw [zipMap_orbitList]
          rw [h1]
          obtain ⟨g₁, hg₁⟩ := freeGroup_conj_filter_pair Δ.M.φ Δ.lab x d_keep hyx hlab_inv
            hdk_sc hdk_ne_x hdk_ne_y
          obtain ⟨g₂, hg₂⟩ := hconj_dk
          exact ⟨g₁ * g₂, by
            rw [hg₁, show (orbitList Δ.M.φ d_keep).map Δ.lab = Δ.faceWord d_keep from rfl, hg₂,
              mul_inv_rev]
            group⟩
        obtain ⟨Δ', hF'', hD'', hrot'⟩ := ih (Fintype.card Δ₁.M.D) hcard_lt Δ₁ rfl hconj1
        have hF1 : Δ₁.M.numFaces = M'.numFaces := rfl
        have hD1 : Fintype.card Δ₁.M.D = Fintype.card M'.D := rfl
        exact ⟨Δ', by omega, by omega, hrot'⟩


end VKDiagram

end Ivanov.Proof
