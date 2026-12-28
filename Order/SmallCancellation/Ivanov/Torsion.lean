/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.FreeWord
public import Order.SmallCancellation.Ivanov.NonUP
public import Order.SmallCancellation.Ivanov.PieceBound
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# The `C'(1/8)` Torsion Theorem and Disproof of Kourovka 11.40

This module proves the classical `C'(1/8)` torsion theorem (Lyndon–Schupp Ch. V, Thm. 10.1 for
`λ ≤ 1/8`) and generator nontriviality from Greendlinger's lemma via a direct two-case periodicity
argument on a minimal-length cyclically reduced nontrivial torsion word, and deduces the negative
answer to Kourovka Notebook Problem 11.40 (`kourovka_11_40_disproved`).
-/

@[expose] public section

namespace Ivanov.Proof

open Classify

private lemma evalWord_nil_eq {n : ℕ} (R : List (Word n)) : evalWord R [] = 1 := by
  rw [evalWord, show FreeGroup.mk ([] : Word n) = 1 from rfl, map_one]

private lemma evalWord_append_eq {n : ℕ} (R : List (Word n)) (u v : Word n) :
    evalWord R (u ++ v) = evalWord R u * evalWord R v := by
  rw [evalWord, evalWord, evalWord,
    show FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v from rfl, map_mul]

private lemma evalWord_wordInv_eq {n : ℕ} (R : List (Word n)) (u : Word n) :
    evalWord R (wordInv u) = (evalWord R u)⁻¹ := by
  rw [evalWord, evalWord, freeGroup_mk_wordInv, map_inv]

private lemma freeGroup_reduce_length_le {n : ℕ} (w : Word n) :
    (FreeGroup.reduce w).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    rw [FreeGroup.reduce.cons]
    cases h : FreeGroup.reduce rest with
    | nil => simp
    | cons b tail =>
      rw [h] at ih
      dsimp only
      split_ifs
      · simp at ih ⊢; omega
      · simp at ih ⊢; omega

private lemma symmetrized_rotate {n : ℕ} {R : List (Word n)} {r : Word n}
    (hr : r ∈ Symmetrized R) (k : ℕ) :
    rotateWord r k ∈ Symmetrized R := by
  rcases hr with ⟨r₀, hr₀, j, rfl | rfl⟩
  · refine ⟨r₀, hr₀, j + k, Or.inl ?_⟩
    rw [rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateWord_eq_rotateList,
      rotateList_rotateList]
  · refine ⟨r₀, hr₀, j + k, Or.inr ?_⟩
    rw [rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateWord_eq_rotateList,
      rotateList_rotateList]

private lemma symmetrized_length_mem {n : ℕ} {R : List (Word n)} {r : Word n}
    (hr : r ∈ Symmetrized R) :
    ∃ r₀ ∈ R, r.length = r₀.length := by
  rcases hr with ⟨r₀, hr₀, k, rfl | rfl⟩
  · exact ⟨r₀, hr₀, by rw [rotateWord_eq_rotateList, rotateList_length]⟩
  · exact ⟨r₀, hr₀, by simp [rotateWord_eq_rotateList, rotateList_length, wordInv]⟩

private lemma evalWord_mem_symmetrized {n : ℕ} {R : List (Word n)} {r : Word n}
    (hr : r ∈ Symmetrized R) :
    evalWord R r = 1 := by
  have eval_rot : ∀ (u : Word n) (k : ℕ), evalWord R u = 1 → evalWord R (rotateWord u k) = 1 := by
    intro u k hu
    unfold rotateWord
    split_ifs with h
    · exact evalWord_nil_eq R
    · set k' := k % u.length
      have hsplit : u = u.take k' ++ u.drop k' := (List.take_append_drop k' u).symm
      have hmul : evalWord R (u.take k') * evalWord R (u.drop k') = 1 := by
        rw [← evalWord_append_eq, ← hsplit]
        exact hu
      rw [evalWord_append_eq]
      have hinv : evalWord R (u.drop k') = (evalWord R (u.take k'))⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv, inv_mul_cancel]
  rcases hr with ⟨r₀, hr₀, k, rfl | rfl⟩
  · apply eval_rot
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨r₀, hr₀, rfl⟩)
  · apply eval_rot
    rw [evalWord_wordInv_eq]
    have h1 : evalWord R r₀ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨r₀, hr₀, rfl⟩)
    rw [h1, inv_one]

private lemma isCyclicallyReduced_repeatWord {n : ℕ} {w : Word n}
    (hcr : IsCyclicallyReduced w) {m : ℕ} (hm : 1 ≤ m) :
    IsCyclicallyReduced (repeatWord w m) := by
  intro i hi
  by_cases hlast : i + 1 < (repeatWord w m).length
  · have hmod : (i + 1) % (repeatWord w m).length = i + 1 := Nat.mod_eq_of_lt hlast
    simpa [hmod] using isFreelyReduced_repeatWord hcr m i hlast
  · have hw_ne : w ≠ [] := by
      intro h; subst h; simp [repeatWord_length] at hi
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw_ne
    have hrep_ne : repeatWord w m ≠ [] := by
      intro h; rw [h] at hi; simp at hi
    have hi_eq : i = (repeatWord w m).length - 1 := by omega
    have hmod : (i + 1) % (repeatWord w m).length = 0 := by
      rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hlast_eq : (repeatWord w m)[i]'hi = w[w.length - 1]'(by omega) := by
      rw [← List.getLast_eq_getElem hw_ne]
      have hgl : (repeatWord w m)[i]'hi = (repeatWord w m).getLast hrep_ne := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hgl]
      clear hgl hi_eq hmod hlast hi i
      induction m with
      | zero => omega
      | succ m' ihm =>
        cases m' with
        | zero => simp [repeatWord]
        | succ m'' =>
          have hne' : repeatWord w (m'' + 1) ≠ [] := by simp [repeatWord, hw_ne]
          have heq_app : repeatWord w (m'' + 2) = w ++ repeatWord w (m'' + 1) := rfl
          have hgl' : (repeatWord w (m'' + 2)).getLast hrep_ne =
              (w ++ repeatWord w (m'' + 1)).getLast (heq_app ▸ hrep_ne) := by
            cases heq_app; rfl
          rw [hgl', List.getLast_append_of_ne_nil _ hne']
          exact ihm (by omega) hne'
    have hfirst_eq : (repeatWord w m)[(i + 1) % (repeatWord w m).length]'(Nat.mod_lt _ (by omega)) =
        w[0]'hw_pos := by
      simp_rw [hmod]
      cases m with
      | zero => omega
      | succ m' =>
        change (w ++ repeatWord w m')[0]'(by rw [List.length_append]; omega) = w[0]'hw_pos
        rw [List.getElem_append_left hw_pos]
    rw [hlast_eq, hfirst_eq]
    have hmodw : (w.length - 1 + 1) % w.length = 0 := by
      rw [Nat.sub_add_cancel hw_pos, Nat.mod_self]
    simpa [hmodw] using hcr (w.length - 1) (by omega)

private lemma repeatWord_getElem {n : ℕ} (w : Word n) (m i : ℕ)
    (hi : i < (repeatWord w m).length) :
    (repeatWord w m)[i]'hi = w[i % w.length]'(Nat.mod_lt _ (by
      by_contra h0
      have hw0 : w.length = 0 := by omega
      rw [repeatWord_length, hw0, mul_zero] at hi; omega)) := by
  induction m generalizing i with
  | zero => simp [repeatWord] at hi
  | succ m ih =>
    have hw_pos : 0 < w.length := by
      by_contra h0
      have hw0 : w.length = 0 := by omega
      rw [repeatWord_length, hw0, mul_zero] at hi; omega
    have hhi : i < (w ++ repeatWord w m).length := by
      simpa [repeatWord] using hi
    change (w ++ repeatWord w m)[i]'hhi = _
    rw [List.getElem_append]
    split_ifs with hlt
    · congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · have hi' : i - w.length < (repeatWord w m).length := by
        rw [List.length_append] at hhi; omega
      rw [ih (i - w.length) hi']
      congr 1
      exact (Nat.mod_eq_sub_mod (by omega)).symm

private lemma rotateWord_repeatWord_eq {n : ℕ} (w : Word n) (m k : ℕ) :
    rotateWord (repeatWord w m) k = repeatWord (rotateWord w k) m := by
  apply List.ext_getElem
  · simp [rotateWord_eq_rotateList, rotateList_length, repeatWord_length]
  · intro i h1 h2
    have hw_pos : 0 < w.length := by
      by_contra h0
      have hw0 : w.length = 0 := by omega
      simp [rotateWord_eq_rotateList, rotateList_length, repeatWord_length, hw0] at h1
    have h1' : i < (rotateList (repeatWord w m) k).length := h1
    have h2' : i < (repeatWord (rotateList w k) m).length := h2
    change (rotateList (repeatWord w m) k)[i]'h1' = (repeatWord (rotateList w k) m)[i]'h2'
    rw [rotateList_getElem, repeatWord_getElem, repeatWord_getElem, rotateList_getElem]
    simp only [rotateList_length, repeatWord_length]
    congr 1
    have hdvd : w.length ∣ m * w.length := dvd_mul_left w.length m
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.add_mod k (i % w.length), Nat.mod_mod]

private lemma rotateWord_gcd_fixed {n : ℕ} (r : Word n) {a b : ℕ}
    (ha : rotateWord r a = r) (hb : rotateWord r b = r) :
    rotateWord r (Nat.gcd a b) = r := by
  induction a, b using Nat.gcd.induction with
  | H0 y => simpa using hb
  | H1 x y hx ih =>
    have hrem : rotateWord r (y % x) = r := by
      have hmul : ∀ q, rotateWord r (q * x) = r := by
        intro q
        induction q with
        | zero => rw [zero_mul, rotateWord_eq_rotateList, rotateList_zero]
        | succ q ihq =>
          rw [Nat.succ_mul, rotateWord_eq_rotateList, ← rotateList_rotateList]
          change rotateWord (rotateWord r (q * x)) x = r
          rw [ihq, ha]
      have hdiv := Nat.div_add_mod y x
      have h1 : rotateWord r (y / x * x + y % x) = r := by
        rw [mul_comm (y / x) x, hdiv]; exact hb
      rw [rotateWord_eq_rotateList, ← rotateList_rotateList] at h1
      change rotateWord (rotateWord r (y / x * x)) (y % x) = r at h1
      rw [hmul (y / x)] at h1
      exact h1
    rw [Nat.gcd_rec]
    exact ih hrem ha

private lemma repeatWord_take_of_rotate_fixed {n : ℕ} (r : Word n) {d : ℕ}
    (hd0 : 0 < d) (hdvd : d ∣ r.length) (hfix : rotateWord r d = r) :
    r = repeatWord (r.take d) (r.length / d) := by
  by_cases hr : r = []
  · subst hr; simp [repeatWord]
  have hr_pos : 0 < r.length := List.length_pos_iff.mpr hr
  have hd_le : d ≤ r.length := Nat.le_of_dvd hr_pos hdvd
  have htake_len : (r.take d).length = d := List.length_take_of_le hd_le
  apply List.ext_getElem
  · rw [repeatWord_length, htake_len, Nat.div_mul_cancel hdvd]
  · intro i hi1 hi2
    rw [repeatWord_getElem, List.getElem_take]
    simp only [htake_len]
    have hpow : ∀ q, rotateWord r (q * d) = r := by
      intro q
      induction q with
      | zero => rw [zero_mul, rotateWord_eq_rotateList, rotateList_zero]
      | succ q ihq =>
        rw [Nat.succ_mul, rotateWord_eq_rotateList, ← rotateList_rotateList]
        change rotateWord (rotateWord r (q * d)) d = r
        rw [ihq, hfix]
    have hq : rotateList r (i / d * d) = r := hpow (i / d)
    have him : i % d < r.length := lt_of_lt_of_le (Nat.mod_lt i hd0) hd_le
    have hget : (rotateList r (i / d * d))[i % d]'(by rw [rotateList_length]; exact him) =
        r[i % d]'him := List.getElem_of_eq hq _
    rw [rotateList_getElem] at hget
    have hidx : (i / d * d + i % d) % r.length = i := by
      rw [mul_comm (i / d) d, Nat.div_add_mod, Nat.mod_eq_of_lt hi1]
    have hget' : r[i]'hi1 = r[i % d]'him := by
      simpa [hidx] using hget
    exact hget'

private lemma evalWord_conjugate_cyclicallyReduced {n : ℕ} (R : List (Word n)) (w : Word n) :
    ∃ (w₀ : Word n) (c : PresGroup R),
      IsCyclicallyReduced w₀ ∧ w₀.length ≤ w.length ∧
      evalWord R w = c * evalWord R w₀ * c⁻¹ := by
  let u := FreeGroup.toWord (FreeGroup.mk w)
  have hu_red : IsFreelyReduced u := isFreelyReduced_of_freeGroup_toWord _
  have hu_le : u.length ≤ w.length := by
    have : FreeGroup.reduce w = u := by simp [u, FreeGroup.toWord_mk]
    rw [← this]
    exact freeGroup_reduce_length_le w
  obtain ⟨c, w₀, hu_eq, hw₀_cr⟩ := decompose_cyclicallyReduced_of_isFreelyReduced u hu_red
  refine ⟨w₀, evalWord R c, hw₀_cr, ?_, ?_⟩
  · have hlen := congrArg List.length hu_eq
    simp only [List.length_append] at hlen
    omega
  · have hmk : FreeGroup.mk w = FreeGroup.mk c * FreeGroup.mk w₀ * (FreeGroup.mk c)⁻¹ := by
      have h1 : FreeGroup.mk w = FreeGroup.mk u := (FreeGroup.mk_toWord (x := FreeGroup.mk w)).symm
      rw [h1, hu_eq, show FreeGroup.mk (c ++ w₀ ++ wordInv c) =
        FreeGroup.mk c * FreeGroup.mk w₀ * FreeGroup.mk (wordInv c) from rfl,
        freeGroup_mk_wordInv]
    simp only [evalWord]
    rw [hmk, map_mul, map_mul, map_inv]

private lemma evalWord_rotateWord_conj {n : ℕ} (R : List (Word n)) (w : Word n) (k : ℕ) :
    ∃ c : PresGroup R, evalWord R (rotateWord w k) = c * evalWord R w * c⁻¹ := by
  unfold rotateWord
  split_ifs with h
  · have hw : w = [] := List.isEmpty_iff.mp h
    subst hw; exact ⟨1, by simp [evalWord_nil_eq]⟩
  · set k' := k % w.length
    have hsplit : w = w.take k' ++ w.drop k' := (List.take_append_drop k' w).symm
    refine ⟨(evalWord R (w.take k'))⁻¹, ?_⟩
    have hw_eval : evalWord R w = evalWord R (w.take k') * evalWord R (w.drop k') := by
      conv_lhs => rw [hsplit]
      exact evalWord_append_eq R _ _
    rw [evalWord_append_eq, hw_eval, inv_inv]
    group

/-- Deduction of Headline 2 (`cPrime_oneEighth_torsionFree_and_gens_nontrivial`) from Greendlinger's
lemma (`greendlinger_lemma`). -/
theorem cPrime_oneEighth_torsionFree_and_gens_nontrivial_of_greendlinger
    {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (hlam : lam ≤ 1 / 8) (hcp : SatisfiesCPrime R lam) (hnpp : NoProperPower R)
    (hgreen : ∀ (w : Word n), w ≠ [] → IsCyclicallyReduced w → evalWord R w = 1 →
      ∃ r ∈ Symmetrized R, ∃ k : ℕ, ∃ α : Word n,
        α <+: rotateWord w k ∧ α <+: r ∧ (1 - 3 * lam) * (r.length : ℚ) < (α.length : ℚ)) :
    IsMulTorsionFree (PresGroup R) ∧
    ((∀ r ∈ R, 2 ≤ r.length) →
      ∀ i : Fin n, PresentedGroup.of (rels := relSet R) i ≠ 1) := by
  constructor
  · refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg_ne hfin ↦ ?_
    obtain ⟨m0, hm0_pos, hm0_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective g
    have hvg : PresentedGroup.mk (relSet R) v = g := hv
    obtain ⟨w_init, c_init, hw_cr, -, hw_conj⟩ :=
      evalWord_conjugate_cyclicallyReduced R (FreeGroup.toWord v)
    have hv_eq : evalWord R (FreeGroup.toWord v) = g := by
      rw [evalWord, FreeGroup.mk_toWord, hvg]
    rw [hv_eq] at hw_conj
    have hex_len : ∃ len : ℕ, ∃ w : Word n, w.length = len ∧ w ≠ [] ∧ IsCyclicallyReduced w ∧
        evalWord R w ≠ 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ (evalWord R w) ^ m = 1 := by
      have hw_ne1 : evalWord R w_init ≠ 1 := by
        intro h1; apply hg_ne; rw [hw_conj, h1, mul_one, mul_inv_cancel]
      have hw_ne_nil : w_init ≠ [] := by
        intro h; subst h; exact hw_ne1 (evalWord_nil_eq R)
      have hm0_ge2 : 2 ≤ m0 := by
        by_contra hlt
        have hm1 : m0 = 1 := by omega
        rw [hm1, pow_one] at hm0_pow
        exact hg_ne hm0_pow
      have hw_pow : (evalWord R w_init) ^ m0 = 1 := by
        have h1 : c_init * (evalWord R w_init) ^ m0 * c_init⁻¹ = 1 := by
          rw [← conj_pow, ← hw_conj]; exact hm0_pow
        have h2 : c_init * (evalWord R w_init) ^ m0 = c_init := mul_inv_eq_one.mp h1
        exact mul_left_cancel (h2.trans (mul_one c_init).symm)
      exact ⟨w_init.length, w_init, rfl, hw_ne_nil, hw_cr, hw_ne1, m0, hm0_ge2, hw_pow⟩
    classical
    obtain ⟨w, hw_len, hw_ne, hw_cr, hw_ne1, m, hm2, hw_pow⟩ := Nat.find_spec hex_len
    have hmin : ∀ w' : Word n, w'.length < w.length →
        IsCyclicallyReduced w' → evalWord R w' ≠ 1 →
        (∃ m' : ℕ, 2 ≤ m' ∧ (evalWord R w') ^ m' = 1) → False := by
      intro w' hlt hcr' hne1' hm'
      have hne' : w' ≠ [] := by intro h; subst h; exact hne1' (evalWord_nil_eq R)
      exact Nat.find_min hex_len (hw_len ▸ hlt) ⟨w', rfl, hne', hcr', hne1', hm'⟩
    let W := repeatWord w m
    have hW_ne : W ≠ [] := by
      cases m with
      | zero => omega
      | succ m' => simp [W, repeatWord, hw_ne]
    have hW_cr : IsCyclicallyReduced W := isCyclicallyReduced_repeatWord hw_cr (by omega)
    have hW_triv : evalWord R W = 1 := by
      rw [evalWord, freeGroup_mk_repeatWord, map_pow]
      exact hw_pow
    obtain ⟨r, hr_mem, k, α, hα_W, hα_r, hα_len⟩ := hgreen W hW_ne hW_cr hW_triv
    let w' := rotateWord w k
    have hw'_len : w'.length = w.length := by
      change (rotateList w k).length = w.length
      exact rotateList_length w k
    have hw'_pos : 0 < w'.length := by rw [hw'_len]; exact List.length_pos_iff.mpr hw_ne
    have hα_rep : α <+: repeatWord w' m := by
      simpa [W, w', rotateWord_repeatWord_eq] using hα_W
    obtain ⟨c_rot, hrot_conj⟩ := evalWord_rotateWord_conj R w k
    have hw'_ne1 : evalWord R w' ≠ 1 := by
      intro h1; apply hw_ne1
      have h2 : c_rot * evalWord R w = c_rot := mul_inv_eq_one.mp (hrot_conj.symm.trans h1)
      exact mul_left_cancel (h2.trans (mul_one c_rot).symm)
    have hw'_pow : (evalWord R w') ^ m = 1 := by
      rw [hrot_conj, conj_pow, hw_pow, mul_one, mul_inv_cancel]
    have hshort_contra : ∀ u : Word n, u.length < w'.length →
        evalWord R u = evalWord R w' → False := by
      intro u hu_lt hu_eq
      obtain ⟨w₀, c₀, hw₀_cr, hw₀_le, hw₀_conj⟩ := evalWord_conjugate_cyclicallyReduced R u
      have hw₀_ne1 : evalWord R w₀ ≠ 1 := by
        intro h1; apply hw'_ne1; rw [← hu_eq, hw₀_conj, h1, mul_one, mul_inv_cancel]
      have hw₀_pow : (evalWord R w₀) ^ m = 1 := by
        have h1 : c₀ * (evalWord R w₀) ^ m * c₀⁻¹ = 1 := by
          rw [← conj_pow, ← hw₀_conj, hu_eq]; exact hw'_pow
        exact mul_left_cancel ((mul_inv_eq_one.mp h1).trans (mul_one c₀).symm)
      exact hmin w₀ (by omega) hw₀_cr hw₀_ne1 ⟨m, hm2, hw₀_pow⟩
    have hr_eval : evalWord R r = 1 := evalWord_mem_symmetrized hr_mem
    by_cases hle : α.length ≤ w'.length
    · -- Case 1: `α <+: w'`.
      have hα_w' : α <+: w' := by
        cases m with
        | zero => omega
        | succ m' =>
          have h1 : α <+: w' ++ repeatWord w' m' := hα_rep
          obtain ⟨t, ht⟩ := h1
          have htake : (w' ++ repeatWord w' m').take α.length = α := by
            rw [← ht, List.take_left]
          rw [List.take_append_of_le_length hle] at htake
          rw [← htake]; exact List.take_prefix _ _
      obtain ⟨β, hβ⟩ := hα_w'
      obtain ⟨γ, hγ⟩ := hα_r
      have hu_eval : evalWord R (wordInv γ ++ β) = evalWord R w' := by
        have hr_eq : evalWord R α * evalWord R γ = 1 := by
          rw [← evalWord_append_eq, hγ]; exact hr_eval
        have hα_inv : evalWord R (wordInv γ) = evalWord R α := by
          rw [evalWord_wordInv_eq]
          exact (eq_inv_of_mul_eq_one_left hr_eq).symm
        have hw'_eval : evalWord R w' = evalWord R α * evalWord R β := by
          rw [← hβ, evalWord_append_eq]
        rw [evalWord_append_eq, hα_inv, hw'_eval]
      have hu_lt : (wordInv γ ++ β).length < w'.length := by
        have hlen_w' : α.length + β.length = w'.length := by
          have := congrArg List.length hβ; simpa using this
        have hlen_r : α.length + γ.length = r.length := by
          have := congrArg List.length hγ; simpa using this
        have hlen_u : (wordInv γ ++ β).length = γ.length + β.length := by simp [wordInv]
        have hr_pos : 0 < (r.length : ℚ) := by
          obtain ⟨r₀, hr₀, hlen0⟩ := symmetrized_length_mem hr_mem
          have hpos0 : 0 < r₀.length := List.length_pos_iff.mpr (hcp.2.1 r₀ hr₀).1
          rw [hlen0]; exact_mod_cast hpos0
        have h2α : (r.length : ℚ) < 2 * (α.length : ℚ) := by nlinarith
        have h2α_nat : r.length < 2 * α.length := by exact_mod_cast h2α
        omega
      exact hshort_contra (wordInv γ ++ β) hu_lt hu_eval
    · -- Case 2: `w'.length < α.length`.
      push Not at hle
      have hw'_α : w' <+: α := by
        cases m with
        | zero => omega
        | succ m' =>
          have h1 : α <+: w' ++ repeatWord w' m' := hα_rep
          obtain ⟨t, ht⟩ := h1
          have htake : (w' ++ repeatWord w' m').take w'.length = w' := by
            rw [List.take_left]
          have htake2 : (α ++ t).take w'.length = α.take w'.length :=
            List.take_append_of_le_length (le_of_lt hle)
          rw [ht] at htake2
          rw [← htake, htake2]
          exact List.take_prefix _ _
      have hw'_r : w' <+: r := hw'_α.trans hα_r
      have hα_le_r : α.length ≤ r.length := hα_r.length_le
      let p := α.drop w'.length
      have hp_len : p.length = α.length - w'.length := List.length_drop
      have hp_α : p <+: α := by
        have hpre_take : α.take p.length <+: α := List.take_prefix _ _
        have hpeq : p = α.take p.length := by
          apply List.ext_getElem
          · simp [hp_len]
          · intro i hi1 hi2
            simp only [p, List.getElem_drop, List.getElem_take]
            have h1 := List.IsPrefix.getElem hα_rep (i := w'.length + i) (by
              simp only [p, List.length_drop] at hi1; omega)
            have h2 := List.IsPrefix.getElem hα_rep (i := i) (by
              simp only [p, List.length_drop] at hi1; omega)
            rw [h1, h2, repeatWord_getElem, repeatWord_getElem]
            congr 1
            rw [Nat.add_mod_left]
        rw [hpeq]; exact hpre_take
      have hp_r : p <+: r := hp_α.trans hα_r
      have hw'_lt_r : w'.length < r.length := lt_of_lt_of_le hle hα_le_r
      have hp_rot : p <+: rotateWord r w'.length := by
        obtain ⟨δ, hδ⟩ := hα_r
        have hα_split : α = w' ++ p := by
          have h1 := (List.take_append_drop w'.length α).symm
          have h2 : α.take w'.length = w' := by
            obtain ⟨t, ht⟩ := hw'_α; rw [← ht, List.take_left]
          rw [h2] at h1; exact h1
        have hr_split : r = w' ++ (p ++ δ) := by
          rw [← hδ, hα_split, List.append_assoc]
        have hr_ne : r.isEmpty = false := by
          cases hr_eq : r with
          | nil => rw [hr_eq] at hw'_lt_r; simp at hw'_lt_r
          | cons _ _ => rfl
        have hrot_eq : rotateWord r w'.length = p ++ δ ++ w' := by
          simp only [rotateWord, hr_ne, Bool.false_eq_true, ↓reduceIte,
            Nat.mod_eq_of_lt hw'_lt_r]
          conv_lhs => rw [hr_split]
          rw [List.drop_left, List.take_left]
        rw [hrot_eq, List.append_assoc]
        exact List.prefix_append p (δ ++ w')
      by_cases hrot_eq : rotateWord r w'.length = r
      · -- Subcase 2a: `rotateWord r w'.length = r` contradicts `NoProperPower R`.
        let d := Nat.gcd w'.length r.length
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r.length hw'_pos
        have hd_dvd : d ∣ r.length := Nat.gcd_dvd_right w'.length r.length
        have hd_le_w' : d ≤ w'.length := Nat.le_of_dvd hw'_pos (Nat.gcd_dvd_left _ _)
        have hd_lt_r : d < r.length := lt_of_le_of_lt hd_le_w' hw'_lt_r
        have hfix_r : rotateWord r r.length = r := by
          rw [rotateWord_eq_rotateList, rotateList_length_self]
        have hfix_d : rotateWord r d = r := rotateWord_gcd_fixed r hrot_eq hfix_r
        have hr_rep : r = repeatWord (r.take d) (r.length / d) :=
          repeatWord_take_of_rotate_fixed r hd_pos hd_dvd hfix_d
        have hq_ge2 : 2 ≤ r.length / d := by
          obtain ⟨q, hq⟩ := hd_dvd
          have hq_eq : r.length / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd_pos]
          rw [hq_eq]
          by_contra hlt
          have hq_le1 : q ≤ 1 := by omega
          have : r.length ≤ d := by nlinarith
          omega
        exact hnpp r hr_mem (FreeGroup.mk (r.take d)) (r.length / d) hq_ge2
          (by rw [← freeGroup_mk_repeatWord, ← hr_rep])
      · -- Subcase 2b: `p` is a piece, so `|p| < lam * |r|`, hence `|w'| > (1/2) |r|`.
        have hp_piece : IsPiece R p :=
          ⟨r, hr_mem, rotateWord r w'.length, symmetrized_rotate hr_mem w'.length,
            Ne.symm hrot_eq, hp_r, hp_rot⟩
        have hp_lt : (p.length : ℚ) < lam * (r.length : ℚ) := hcp.2.2 r hr_mem p hp_piece hp_r
        have hp_q : (p.length : ℚ) = (α.length : ℚ) - (w'.length : ℚ) := by
          rw [hp_len]
          have hsub : α.length - w'.length + w'.length = α.length :=
            Nat.sub_add_cancel (le_of_lt hle)
          have hq : ((α.length - w'.length : ℕ) : ℚ) + (w'.length : ℚ) = (α.length : ℚ) := by
            exact_mod_cast hsub
          linarith
        have hr_pos : 0 < (r.length : ℚ) := by
          obtain ⟨r₀, hr₀, hlen0⟩ := symmetrized_length_mem hr_mem
          have hpos0 : 0 < r₀.length := List.length_pos_iff.mpr (hcp.2.1 r₀ hr₀).1
          rw [hlen0]; exact_mod_cast hpos0
        have hw'_gt_half : (r.length : ℚ) < 2 * (w'.length : ℚ) := by nlinarith
        have hw'_gt_half_nat : r.length < 2 * w'.length := by exact_mod_cast hw'_gt_half
        obtain ⟨γ, hγ⟩ := hw'_r
        have hγ_eval : evalWord R (wordInv γ) = evalWord R w' := by
          have hr_eq : evalWord R w' * evalWord R γ = 1 := by
            rw [← evalWord_append_eq, hγ]; exact hr_eval
          rw [evalWord_wordInv_eq]
          exact (eq_inv_of_mul_eq_one_left hr_eq).symm
        have hγ_lt : (wordInv γ).length < w'.length := by
          have hlen_r : w'.length + γ.length = r.length := by
            have := congrArg List.length hγ; simpa using this
          have hlen_inv : (wordInv γ).length = γ.length := by simp [wordInv]
          omega
        exact hshort_contra (wordInv γ) hγ_lt hγ_eval
  · intro hlen2 i htriv
    let w : Word n := [(i, true)]
    have hw_ne : w ≠ [] := by simp [w]
    have hw_cr : IsCyclicallyReduced w := by
      intro idx hidx
      have h0 : idx = 0 := by simp [w] at hidx; omega
      subst h0
      simp [w, isInvLetter]
    have hw_eval : evalWord R w = 1 := by
      change PresentedGroup.of (rels := relSet R) i = 1
      exact htriv
    obtain ⟨r, hr_mem, k, α, hα_w, -, hα_len⟩ := hgreen w hw_ne hw_cr hw_eval
    obtain ⟨r₀, hr₀, hr_len⟩ := symmetrized_length_mem hr_mem
    have hr_ge2 : (2 : ℚ) ≤ (r.length : ℚ) := by
      rw [hr_len]; exact_mod_cast hlen2 r₀ hr₀
    have hα_le1 : (α.length : ℚ) ≤ 1 := by
      have h1 : α.length ≤ (rotateWord w k).length := hα_w.length_le
      rw [rotateWord_eq_rotateList, rotateList_length] at h1
      have h2 : α.length ≤ 1 := by simpa [w] using h1
      exact_mod_cast h2
    nlinarith

/-- Deduction of Headline 5 (`kourovka_11_40_disproved`) from Headline 2
(`cPrime_oneEighth_torsionFree_and_gens_nontrivial`). -/
theorem kourovka_11_40_disproved_of_torsionFree
    (htors : ∀ {n : ℕ} (R : List (Word n)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (IvanovGroup m) ∧ ¬ UniqueProds (IvanovGroup m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, SatisfiesCPrime (ivanovRels m) lam ∧ NoProperPower (ivanovRels m) ∧
        IsMulTorsionFree (IvanovGroup m) ∧ ¬ UniqueProds (IvanovGroup m)) := by
  have h28 : ∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (IvanovGroup m) ∧ ¬ UniqueProds (IvanovGroup m) := by
    intro m hm
    have hcp := ivanovRels_cPrime_and_noProperPower m (by omega)
    exact ⟨htors (ivanovRels m) (1 / 8) le_rfl (hcp.2.2.2.2.2.2 hm) hcp.2.2.1,
      ivanovGroup_not_uniqueProds m (by omega)⟩
  refine ⟨h28, fun lam hlam ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / lam)
  let m : ℕ := max 28 N
  have hm28 : 28 ≤ m := le_max_left 28 N
  have hmN : (N : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_max_right 28 N
  have h4lt : 4 < lam * (m : ℚ) := by
    have h1 : 4 / lam < (m : ℚ) := lt_of_lt_of_le hN hmN
    have h2 : 4 < (m : ℚ) * lam := (div_lt_iff₀ hlam).mp h1
    linarith
  have hcp_all := ivanovRels_cPrime_and_noProperPower m (by omega)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by
    have : (28 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm28
    linarith
  refine ⟨m, hcp_all.2.2.2.2.1 lam (by nlinarith), hcp_all.2.2.1, (h28 m hm28).1, (h28 m hm28).2⟩

end Ivanov.Proof
