/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.C0Units.WeightedGirth
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Exact Piece Bound, No Proper Powers, and Classical `C'(λ)` for `gmRels m`

This module proves the piece length bound `≤ 2m - 2`, the `s`-weight piece bound `≤ 1`, and the
weighted and classical `C'_ω(λ)` conditions for `gmRels m` (`m ≥ 3`) by analyzing the cyclic block
structure of the underlying boolean template `baseWord m = T¹ F T² F ⋯ Tᵐ F`.
-/

@[expose] public section

namespace C0Units2.VK

open Classify Ivanov Ivanov.Proof C0Units2

/-! ### Section 1: Cyclic block structure of `baseWord m` -/

/-- The boolean template `T¹ F T² F ⋯ Tᵐ F` underlying all four signed/inverted forms of the
Ivanov relators. -/
def baseWord (m : ℕ) : List Bool :=
  (List.range m).flatMap fun i ↦ List.replicate (i + 1) true ++ [false]

/-- Cumulative length `k(k + 3)/2` of the first `k` blocks `T¹ F ⋯ Tᵏ F`. -/
def tri (k : ℕ) : ℕ :=
  k * (k + 3) / 2

lemma tri_zero : tri 0 = 0 := rfl

lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 2) := by
  unfold tri
  have h1 : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [tri_succ]; omega

lemma tri_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 2 ≤ tri k := by
  have : tri 1 ≤ tri k := tri_strictMono.monotone hk
  simpa [tri] using this

lemma baseWord_succ (m : ℕ) :
    baseWord (m + 1) = baseWord m ++ (List.replicate (m + 1) true ++ [false]) := by
  simp [baseWord, List.range_succ]

lemma baseWord_length (m : ℕ) : (baseWord m).length = tri m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [baseWord_succ, List.length_append, ih, tri_succ]
    simp

lemma baseWord_getElem_of_block {m b idx : ℕ} (hb : b < m)
    (hlo : tri b ≤ idx) (hhi : idx < tri (b + 1)) :
    (baseWord m)[idx]'(by
      rw [baseWord_length]; exact lt_of_lt_of_le hhi (tri_strictMono.monotone hb)) =
      decide (idx < tri (b + 1) - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hbm : b < m
    · have hlt : idx < (baseWord m).length := by
        rw [baseWord_length]
        exact lt_of_lt_of_le hhi (tri_strictMono.monotone hbm)
      simp only [baseWord_succ]
      rw [List.getElem_append_left hlt]
      exact ih hbm
    · have hbeq : b = m := by omega
      have hlo' : tri m ≤ idx := hbeq ▸ hlo
      have hhi' : idx < tri (m + 1) := hbeq ▸ hhi
      have hdec : decide (idx < tri (b + 1) - 1) = decide (idx < tri (m + 1) - 1) := by rw [hbeq]
      rw [hdec]
      simp only [baseWord_succ]
      have hge : (baseWord m).length ≤ idx := by rw [baseWord_length]; exact hlo'
      rw [List.getElem_append_right hge]
      simp only [baseWord_length]
      have hts := tri_succ m
      by_cases hlt : idx - tri m < m + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have : idx < tri (m + 1) - 1 := by omega
        simp [this]
      · rw [List.getElem_append_right (by simp; omega)]
        have h0 : idx - tri m - (List.replicate (m + 1) true).length = 0 := by simp; omega
        simp only [h0, List.getElem_cons_zero]
        have : ¬ (idx < tri (m + 1) - 1) := by omega
        simp [this]

lemma exists_block_of_lt_tri {m idx : ℕ} (h : idx < tri m) :
    ∃ b < m, tri b ≤ idx ∧ idx < tri (b + 1) := by
  induction m with
  | zero => simp [tri] at h
  | succ m ih =>
    by_cases hlt : idx < tri m
    · obtain ⟨b, hb, h1, h2⟩ := ih hlt
      exact ⟨b, by omega, h1, h2⟩
    · exact ⟨m, by omega, by omega, h⟩

/-- Position of the `b`-th `false` in `baseWord m` (`0 ≤ b < m`). -/
def falsePos (b : ℕ) : ℕ := tri (b + 1) - 1

lemma falsePos_lt {m b : ℕ} (hb : b < m) : falsePos b < tri m := by
  have h1 : tri (b + 1) ≤ tri m := tri_strictMono.monotone hb
  have h2 : 0 < tri (b + 1) := by rw [tri_succ]; omega
  unfold falsePos; omega

lemma baseWord_getElem_false_iff {m idx : ℕ} (h : idx < (baseWord m).length) :
    (baseWord m)[idx]'h = false ↔ ∃ b < m, idx = falsePos b := by
  have htri : idx < tri m := by rwa [baseWord_length] at h
  obtain ⟨b, hb, hlo, hhi⟩ := exists_block_of_lt_tri htri
  rw [baseWord_getElem_of_block hb hlo hhi]
  constructor
  · intro hf
    have heq : idx = falsePos b := by
      simp only [decide_eq_false_iff_not, not_lt] at hf
      unfold falsePos; omega
    exact ⟨b, hb, heq⟩
  · rintro ⟨b', hb', rfl⟩
    have hbb : b' = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : tri (b' + 1) ≤ tri b := tri_strictMono.monotone (by omega)
        have h2 : 0 < tri (b' + 1) := by rw [tri_succ]; omega
        unfold falsePos at hlo; omega
      · have h1 : tri (b + 1) ≤ tri b' := tri_strictMono.monotone (by omega)
        have h2 : tri b' < tri (b' + 1) := tri_strictMono (by omega)
        unfold falsePos at hhi; omega
    subst hbb
    simp [falsePos]

/-- Length of the `true`-run immediately preceding `falsePos b` in `baseWord m`. -/
def prevRun (b : ℕ) : ℕ := b + 1

/-- Length of the `true`-run immediately following `falsePos b` (cyclically) in `baseWord m`. -/
def nextRun (m b : ℕ) : ℕ := if b + 1 < m then b + 2 else 1

lemma nextRun_inj {m b₁ b₂ : ℕ} (h1 : b₁ < m) (h2 : b₂ < m)
    (heq : nextRun m b₁ = nextRun m b₂) : b₁ = b₂ := by
  unfold nextRun at heq
  split_ifs at heq <;> omega

lemma baseWord_after_falsePos_true {m b t : ℕ} (hb : b < m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ nextRun m b) :
    (baseWord m)[(falsePos b + t) % (baseWord m).length]'(Nat.mod_lt _ (by
      rw [baseWord_length]; exact lt_of_le_of_lt (Nat.zero_le _) (falsePos_lt hb))) = true := by
  have hlen : (baseWord m).length = tri m := baseWord_length m
  unfold nextRun at ht2
  split_ifs at ht2 with hbm
  · have h2 : tri (b + 2) = tri (b + 1) + (b + 3) := tri_succ (b + 1)
    have h3 : tri (b + 1) = tri b + (b + 2) := tri_succ b
    have hsum_lt : falsePos b + t < tri m := by
      have h1 : tri (b + 2) ≤ tri m := tri_strictMono.monotone (by omega)
      unfold falsePos; omega
    have hmod : (falsePos b + t) % (baseWord m).length = falsePos b + t := by
      rw [hlen]; exact Nat.mod_eq_of_lt hsum_lt
    simp_rw [hmod]
    have hlo : tri (b + 1) ≤ falsePos b + t := by
      unfold falsePos; omega
    have hhi : falsePos b + t < tri (b + 2) := by
      unfold falsePos; omega
    rw [baseWord_getElem_of_block hbm hlo hhi]
    have : falsePos b + t < tri (b + 2) - 1 := by
      unfold falsePos; omega
    simp [this]
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    have hfp_eq : falsePos b + 1 = tri m := by
      unfold falsePos
      have h1 : b + 1 = m := by omega
      rw [h1]
      have hpos : 2 ≤ tri m := tri_pos_of_pos (by omega)
      omega
    have hmod : (falsePos b + 1) % (baseWord m).length = 0 := by
      rw [hlen, hfp_eq, Nat.mod_self]
    simp_rw [hmod]
    have h0m : 0 < m := by omega
    rw [baseWord_getElem_of_block h0m (by simp [tri]) (by simp [tri])]
    simp [tri]

lemma baseWord_after_falsePos_next_false {m b : ℕ} (hb : b < m) :
    (baseWord m)[(falsePos b + (nextRun m b + 1)) % (baseWord m).length]'(Nat.mod_lt _ (by
      rw [baseWord_length]; exact lt_of_le_of_lt (Nat.zero_le _) (falsePos_lt hb))) = false := by
  rw [baseWord_getElem_false_iff]
  have hlen : (baseWord m).length = tri m := baseWord_length m
  unfold nextRun
  split_ifs with hbm
  · refine ⟨b + 1, hbm, ?_⟩
    have hsum : falsePos b + (b + 2 + 1) = falsePos (b + 1) := by
      unfold falsePos
      have h2 := tri_succ (b + 1)
      have h3 := tri_succ b
      omega
    rw [hlen, hsum, Nat.mod_eq_of_lt (falsePos_lt hbm)]
  · refine ⟨0, by omega, ?_⟩
    have h1 : b + 1 = m := by omega
    have hpos : 2 ≤ tri m := tri_pos_of_pos (by omega)
    have hsum : falsePos b + (1 + 1) = tri m + 1 := by
      unfold falsePos; rw [h1]; omega
    rw [hlen, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rfl

lemma baseWord_before_falsePos_prev_false {m b : ℕ} (hm : 2 ≤ m) (hb : b < m) :
    (baseWord m)[(falsePos b + (baseWord m).length - (prevRun b + 1)) % (baseWord m).length]'(
      Nat.mod_lt _ (by
        rw [baseWord_length]; exact lt_of_le_of_lt (Nat.zero_le _) (falsePos_lt hb))) =
      false := by
  rw [baseWord_getElem_false_iff]
  have hlen : (baseWord m).length = tri m := baseWord_length m
  rw [hlen]
  unfold prevRun
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨m - 1, by omega, ?_⟩
    have hfp0 : falsePos 0 = 1 := rfl
    have hfp_last : falsePos (m - 1) = tri m - 1 := by
      unfold falsePos; congr 2; omega
    have hpos : 2 ≤ tri m := tri_pos_of_pos (by omega)
    have hval : 1 + tri m - (0 + 1 + 1) = tri m - 1 := by omega
    rw [hfp0, hval, hfp_last, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨b - 1, by omega, ?_⟩
    have hts : tri (b + 1) = tri b + (b + 2) := tri_succ b
    have hpos_b : 2 ≤ tri b := tri_pos_of_pos (by omega)
    have hfp_prev : falsePos (b - 1) = tri b - 1 := by
      unfold falsePos; congr 2; omega
    have hval : falsePos b + tri m - (b + 1 + 1) = tri m + falsePos (b - 1) := by
      unfold falsePos at *
      rw [hfp_prev]
      omega
    rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt (falsePos_lt (by omega))]

lemma baseWord_no_false_prefix_le {m k : ℕ} {p : List Bool}
    (hm : 1 ≤ m) (hp : p <+: rotateList (baseWord m) k)
    (htrue : ∀ (i : ℕ) (hi : i < p.length), p[i]'hi = true) :
    p.length ≤ m := by
  by_contra hgt
  push Not at hgt
  have hN_pos : 0 < (baseWord m).length := by
    rw [baseWord_length]; have := tri_pos_of_pos hm; omega
  set k₀ := k % (baseWord m).length
  have hk₀_lt : k₀ < tri m := by
    rw [← baseWord_length]; exact Nat.mod_lt k hN_pos
  obtain ⟨b, hb, hlo, hhi⟩ := exists_block_of_lt_tri hk₀_lt
  set j := falsePos b - k₀
  have hts : tri (b + 1) = tri b + (b + 2) := tri_succ b
  have hj_le : j ≤ m := by
    change tri (b + 1) - 1 - k₀ ≤ m; omega
  have hj_lt : j < p.length := by omega
  have hget_p : p[j]'hj_lt = (rotateList (baseWord m) k)[j]'(
      lt_of_lt_of_le hj_lt hp.length_le) :=
    List.IsPrefix.getElem hp hj_lt
  rw [rotateList_getElem] at hget_p
  have hmod : (k + j) % (baseWord m).length = falsePos b := by
    have h1 : k₀ + j = falsePos b := by
      change k₀ + (tri (b + 1) - 1 - k₀) = tri (b + 1) - 1; omega
    have hkj : (k + j) % (baseWord m).length = (k₀ + j) % (baseWord m).length := by
      rw [Nat.add_mod, Nat.add_mod k₀ j, Nat.mod_eq_of_lt (Nat.mod_lt k hN_pos)]
    rw [hkj, h1, Nat.mod_eq_of_lt (by rw [baseWord_length]; exact falsePos_lt hb)]
  have hf : (baseWord m)[(k + j) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = false := by
    simp_rw [hmod]
    rw [baseWord_getElem_false_iff]
    exact ⟨b, hb, rfl⟩
  rw [htrue j hj_lt, hf] at hget_p
  exact Bool.noConfusion hget_p

lemma baseWord_all_false_prefix_le {m k : ℕ} {p : List Bool}
    (hm : 1 ≤ m) (hp : p <+: rotateList (baseWord m) k)
    (hfalse : ∀ (i : ℕ) (hi : i < p.length), p[i]'hi = false) :
    p.length ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h0 : p[(0 : ℕ)]'(by omega) = false := hfalse 0 (by omega)
  have h1 : p[(1 : ℕ)]'(by omega) = false := hfalse 1 (by omega)
  have hg0 : (rotateList (baseWord m) k)[(0 : ℕ)]'(lt_of_lt_of_le (by omega) hp.length_le) =
      false := by
    rw [← List.IsPrefix.getElem hp (by omega)]; exact h0
  have hg1 : (rotateList (baseWord m) k)[(1 : ℕ)]'(lt_of_lt_of_le (by omega) hp.length_le) =
      false := by
    rw [← List.IsPrefix.getElem hp (by omega)]; exact h1
  rw [rotateList_getElem] at hg0 hg1
  obtain ⟨b, hb, hpos⟩ := (baseWord_getElem_false_iff _).mp hg0
  have hN_pos : 0 < (baseWord m).length := by
    rw [baseWord_length]; have := tri_pos_of_pos hm; omega
  have hfp_lt : falsePos b < (baseWord m).length := by
    rw [baseWord_length]; exact falsePos_lt hb
  have hmod1 : (k + 1) % (baseWord m).length = (falsePos b + 1) % (baseWord m).length := by
    rw [Nat.add_mod, show k % (baseWord m).length = falsePos b by simpa using hpos,
      Nat.add_mod (falsePos b) 1, Nat.mod_eq_of_lt hfp_lt]
  have htrue1 : (baseWord m)[(falsePos b + 1) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = true :=
    baseWord_after_falsePos_true hb le_rfl (by unfold nextRun; split_ifs <;> omega)
  simp_rw [hmod1] at hg1
  rw [htrue1] at hg1
  exact Bool.noConfusion hg1

/-- Core theorem: any common prefix of two distinct rotations of `baseWord m` (`m ≥ 3`) has
length at most `2m - 2`. -/
lemma baseWord_common_prefix_le {m k₁ k₂ : ℕ} {p : List Bool}
    (hm : 3 ≤ m)
    (hne : rotateList (baseWord m) k₁ ≠ rotateList (baseWord m) k₂)
    (hp₁ : p <+: rotateList (baseWord m) k₁)
    (hp₂ : p <+: rotateList (baseWord m) k₂) :
    p.length ≤ 2 * m - 2 := by
  have hN_pos : 0 < (baseWord m).length := by
    rw [baseWord_length]; have := tri_pos_of_pos (by omega : 1 ≤ m); omega
  by_cases hex : ∃ i, ∃ hi : i < p.length, p[i]'hi = false
  · classical
    let a := Nat.find hex
    obtain ⟨ha_lt, ha_false⟩ := Nat.find_spec hex
    have ha_min : ∀ j < a, ∀ hj : j < p.length, p[j]'hj = true := by
      intro j hj hj_lt
      cases h : p[j]'hj_lt with
      | true => rfl
      | false => exact absurd ⟨hj_lt, h⟩ (Nat.find_min hex hj)
    have hget₁ : ∀ i (hi : i < p.length),
        (baseWord m)[(k₁ + i) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[i]'hi := by
      intro i hi
      have h1 := List.IsPrefix.getElem hp₁ hi
      rw [rotateList_getElem] at h1
      exact h1.symm
    have hget₂ : ∀ i (hi : i < p.length),
        (baseWord m)[(k₂ + i) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[i]'hi := by
      intro i hi
      have h2 := List.IsPrefix.getElem hp₂ hi
      rw [rotateList_getElem] at h2
      exact h2.symm
    obtain ⟨b₁, hb₁, hpos₁⟩ := (baseWord_getElem_false_iff _).mp ((hget₁ a ha_lt).trans ha_false)
    obtain ⟨b₂, hb₂, hpos₂⟩ := (baseWord_getElem_false_iff _).mp ((hget₂ a ha_lt).trans ha_false)
    have hb_ne : b₁ ≠ b₂ := by
      intro heq
      subst heq
      have hmod_eq : (k₁ + a) % (baseWord m).length = (k₂ + a) % (baseWord m).length :=
        hpos₁.trans hpos₂.symm
      have hk_mod : k₁ % (baseWord m).length = k₂ % (baseWord m).length :=
        Nat.ModEq.add_right_cancel' a hmod_eq
      apply hne
      rw [← rotateList_mod (baseWord m) k₁, ← rotateList_mod (baseWord m) k₂, hk_mod]
    have hno_second : ∀ j, a < j → ∀ hj : j < p.length, p[j]'hj = true := by
      intro j hja hj
      by_contra hnot
      have hfalse_after : ∃ d, ∃ hd : a + d + 1 < p.length, p[a + d + 1]'hd = false := by
        refine ⟨j - a - 1, by omega, ?_⟩
        have hidx : a + (j - a - 1) + 1 = j := by omega
        cases hpj : p[j]'hj with
        | true => exact absurd hpj hnot
        | false => simpa [hidx] using hpj
      let d := Nat.find hfalse_after
      obtain ⟨hd_lt, hd_false⟩ := Nat.find_spec hfalse_after
      have hd_min : ∀ t < d, ∀ ht : a + t + 1 < p.length, p[a + t + 1]'ht = true := by
        intro t ht ht_lt
        cases h : p[a + t + 1]'ht_lt with
        | true => rfl
        | false => exact absurd ⟨ht_lt, h⟩ (Nat.find_min hfalse_after ht)
      have hd_eq : ∀ b k, b < m → (k + a) % (baseWord m).length = falsePos b →
          (∀ i (hi : i < p.length),
            (baseWord m)[(k + i) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[i]'hi) →
          d = nextRun m b := by
        intro b k hb hpos hget
        have hfp_lt : falsePos b < (baseWord m).length := by
          rw [baseWord_length]; exact falsePos_lt hb
        have hmod_shift : ∀ s, (k + (a + s)) % (baseWord m).length =
            (falsePos b + s) % (baseWord m).length := by
          intro s
          rw [← add_assoc, Nat.add_mod, hpos, Nat.add_mod (falsePos b) s, Nat.mod_eq_of_lt hfp_lt]
        by_contra hne_d
        rcases lt_or_gt_of_ne hne_d with hlt | hgt
        · have h1 := hget (a + d + 1) hd_lt
          rw [hd_false] at h1
          have hmod1 : (k + (a + d + 1)) % (baseWord m).length =
              (falsePos b + (d + 1)) % (baseWord m).length := by
            rw [show a + d + 1 = a + (d + 1) by omega]; exact hmod_shift (d + 1)
          have h2 := baseWord_after_falsePos_true hb (t := d + 1) (by omega) (by omega)
          have h1' : (baseWord m)[(falsePos b + (d + 1)) % (baseWord m).length]'(
              Nat.mod_lt _ hN_pos) = false := by
            simpa [hmod1] using h1
          rw [h2] at h1'; exact Bool.noConfusion h1'
        · have hlt_len : a + nextRun m b + 1 < p.length := by omega
          have h1 := hget (a + nextRun m b + 1) hlt_len
          rw [hd_min (nextRun m b) hgt hlt_len] at h1
          have hmod1 : (k + (a + nextRun m b + 1)) % (baseWord m).length =
              (falsePos b + (nextRun m b + 1)) % (baseWord m).length := by
            rw [show a + nextRun m b + 1 = a + (nextRun m b + 1) by omega]
            exact hmod_shift (nextRun m b + 1)
          have h2 := baseWord_after_falsePos_next_false hb
          have h1' : (baseWord m)[(falsePos b + (nextRun m b + 1)) % (baseWord m).length]'(
              Nat.mod_lt _ hN_pos) = true := by
            simpa [hmod1] using h1
          rw [h2] at h1'; exact Bool.noConfusion h1'
      have h1 := hd_eq b₁ k₁ hb₁ hpos₁ hget₁
      have h2 := hd_eq b₂ k₂ hb₂ hpos₂ hget₂
      exact hb_ne (nextRun_inj hb₁ hb₂ (h1.symm.trans h2))
    have ha_le : ∀ b k, b < m → (k + a) % (baseWord m).length = falsePos b →
        (∀ i (hi : i < p.length),
          (baseWord m)[(k + i) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[i]'hi) →
        a ≤ prevRun b := by
      intro b k hb hpos hget
      by_contra hgt
      push Not at hgt
      set j := a - (prevRun b + 1)
      have hj_lt_a : j < a := by omega
      have hj_lt : j < p.length := by omega
      have h1 := hget j hj_lt
      rw [ha_min j hj_lt_a hj_lt] at h1
      have hprev_lt : prevRun b + 1 < (baseWord m).length := by
        rw [baseWord_length]
        unfold prevRun
        have htri_le : tri (b + 1) ≤ tri m := tri_strictMono.monotone hb
        have hts : tri (b + 1) = tri b + (b + 2) := tri_succ b
        by_cases hb0 : b = 0
        · subst hb0
          have htri2 : tri 2 ≤ tri m := tri_strictMono.monotone (by omega)
          have h5 : tri 2 = 5 := rfl
          omega
        · have : 2 ≤ tri b := tri_pos_of_pos (by omega)
          omega
      have hfp_lt_len : falsePos b < (baseWord m).length := by
        rw [baseWord_length]; exact falsePos_lt hb
      have hmod_eq : (k + j) % (baseWord m).length =
          (falsePos b + (baseWord m).length - (prevRun b + 1)) % (baseWord m).length := by
        set N := (baseWord m).length
        have hka : k + a = (k + j) + (prevRun b + 1) := by omega
        have hsum : ((k + j) % N + (prevRun b + 1)) % N = falsePos b := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hka, hpos]
        have hr : (k + j) % N < N := Nat.mod_lt _ hN_pos
        by_cases hlt : (k + j) % N + (prevRun b + 1) < N
        · rw [Nat.mod_eq_of_lt hlt] at hsum
          have : falsePos b + N - (prevRun b + 1) = N + (k + j) % N := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
          have : falsePos b + N - (prevRun b + 1) = (k + j) % N := by omega
          rw [this, Nat.mod_eq_of_lt hr]
      have h1' : (baseWord m)[(falsePos b + (baseWord m).length - (prevRun b + 1)) %
          (baseWord m).length]'(Nat.mod_lt _ hN_pos) = true := by
        simpa [hmod_eq] using h1
      rw [baseWord_before_falsePos_prev_false (by omega) hb] at h1'
      exact Bool.noConfusion h1'
    have htail_le : ∀ b k, b < m → (k + a) % (baseWord m).length = falsePos b →
        (∀ i (hi : i < p.length),
          (baseWord m)[(k + i) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[i]'hi) →
        p.length - 1 - a ≤ nextRun m b := by
      intro b k hb hpos hget
      by_contra hgt
      push Not at hgt
      set j := a + (nextRun m b + 1)
      have hj_lt : j < p.length := by omega
      have h1 := hget j hj_lt
      rw [hno_second j (by omega) hj_lt] at h1
      have hfp_lt : falsePos b < (baseWord m).length := by
        rw [baseWord_length]; exact falsePos_lt hb
      have hmod_eq : (k + j) % (baseWord m).length =
          (falsePos b + (nextRun m b + 1)) % (baseWord m).length := by
        change (k + (a + (nextRun m b + 1))) % (baseWord m).length = _
        rw [← add_assoc, Nat.add_mod, hpos, Nat.add_mod (falsePos b) (nextRun m b + 1),
          Nat.mod_eq_of_lt hfp_lt]
      have h1' : (baseWord m)[(falsePos b + (nextRun m b + 1)) % (baseWord m).length]'(
          Nat.mod_lt _ hN_pos) = true := by
        simpa [hmod_eq] using h1
      rw [baseWord_after_falsePos_next_false hb] at h1'
      exact Bool.noConfusion h1'
    have ha1 := ha_le b₁ k₁ hb₁ hpos₁ hget₁
    have ha2 := ha_le b₂ k₂ hb₂ hpos₂ hget₂
    have ht1 := htail_le b₁ k₁ hb₁ hpos₁ hget₁
    have ht2 := htail_le b₂ k₂ hb₂ hpos₂ hget₂
    unfold prevRun at ha1 ha2
    unfold nextRun at ht1 ht2
    split_ifs at ht1 ht2 <;> omega
  · push Not at hex
    have htrue : ∀ (i : ℕ) (hi : i < p.length), p[i]'hi = true := by
      intro i hi
      cases h : p[i]'hi with
      | true => rfl
      | false => exact absurd h (hex i hi)
    have hle := baseWord_no_false_prefix_le (by omega) hp₁ htrue
    omega

/-- Any nontrivial rotation of `baseWord m` (`m ≥ 3`) differs from `baseWord m`. -/
lemma baseWord_rotate_ne_self {m d : ℕ} (hm : 3 ≤ m)
    (hd0 : 0 < d) (hd : d < (baseWord m).length) :
    rotateList (baseWord m) d ≠ baseWord m := by
  intro heq
  have hN_pos : 0 < (baseWord m).length := by
    rw [baseWord_length]; have := tri_pos_of_pos (by omega : 1 ≤ m); omega
  have hfp0_lt : falsePos 0 < (baseWord m).length := by
    rw [baseWord_length]; exact falsePos_lt (by omega)
  have hlen : (baseWord m).length = tri m := baseWord_length m
  have hf0 : (rotateList (baseWord m) d)[falsePos 0]'(by rw [rotateList_length]; exact hfp0_lt) =
      false := by
    simp only [heq]
    rw [baseWord_getElem_false_iff]
    exact ⟨0, by omega, rfl⟩
  rw [rotateList_getElem] at hf0
  obtain ⟨b, hb, hpos⟩ := (baseWord_getElem_false_iff _).mp hf0
  have hnr0 : nextRun m 0 = 2 := by unfold nextRun; simp [show 1 < m by omega]
  have hfp_lt : falsePos b < (baseWord m).length := by
    rw [baseWord_length]; exact falsePos_lt hb
  have hmod_shift : ∀ s, (d + (falsePos 0 + s)) % (baseWord m).length =
      (falsePos b + s) % (baseWord m).length := by
    intro s
    rw [← add_assoc, Nat.add_mod, hpos, Nat.add_mod (falsePos b) s, Nat.mod_eq_of_lt hfp_lt]
  have hb0 : b = 0 := by
    apply nextRun_inj hb (by omega)
    rw [hnr0]
    by_contra hne_nr
    rcases lt_or_gt_of_ne hne_nr with hlt | hgt
    · have hnr_eq : nextRun m b = 1 := by unfold nextRun at hlt ⊢; split_ifs at hlt ⊢ <;> omega
      have hidx_lt : falsePos 0 + 2 < (baseWord m).length := by
        rw [hlen]
        have : tri 2 ≤ tri m := tri_strictMono.monotone (by omega)
        simp [falsePos, tri] at this ⊢; omega
      have h1' : (rotateList (baseWord m) d)[falsePos 0 + 2]'(by
          rw [rotateList_length]; exact hidx_lt) =
          (baseWord m)[falsePos 0 + 2]'hidx_lt := by simp [heq]
      rw [rotateList_getElem] at h1'
      have h1'' : (baseWord m)[(falsePos b + 2) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) =
          (baseWord m)[falsePos 0 + 2]'hidx_lt := by
        simpa [hmod_shift 2] using h1'
      have hf_lhs : (baseWord m)[(falsePos b + 2) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) =
          false := by
        have := baseWord_after_falsePos_next_false hb
        simpa [hnr_eq] using this
      have ht_rhs : (baseWord m)[falsePos 0 + 2]'hidx_lt = true := by
        have := baseWord_after_falsePos_true (m := m) (b := 0) (t := 2) (by omega)
          (by omega) (by rw [hnr0])
        simpa [Nat.mod_eq_of_lt hidx_lt] using this
      rw [hf_lhs, ht_rhs] at h1''
      exact Bool.noConfusion h1''
    · have hidx_lt : falsePos 0 + 3 < (baseWord m).length := by
        rw [hlen]
        have : tri 2 ≤ tri m := tri_strictMono.monotone (by omega)
        simp [falsePos, tri] at this ⊢; omega
      have h1' : (rotateList (baseWord m) d)[falsePos 0 + 3]'(by
          rw [rotateList_length]; exact hidx_lt) =
          (baseWord m)[falsePos 0 + 3]'hidx_lt := by simp [heq]
      rw [rotateList_getElem] at h1'
      have h1'' : (baseWord m)[(falsePos b + 3) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) =
          (baseWord m)[falsePos 0 + 3]'hidx_lt := by
        simpa [hmod_shift 3] using h1'
      have ht_lhs : (baseWord m)[(falsePos b + 3) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) =
          true :=
        baseWord_after_falsePos_true hb (by omega) (by omega)
      have hf_rhs : (baseWord m)[falsePos 0 + 3]'hidx_lt = false := by
        have := baseWord_after_falsePos_next_false (m := m) (b := 0) (by omega)
        simpa [hnr0, Nat.mod_eq_of_lt hidx_lt] using this
      rw [ht_lhs, hf_rhs] at h1''
      exact Bool.noConfusion h1''
  subst hb0
  have hfp0 : falsePos 0 = 1 := rfl
  rw [hfp0] at hpos
  set N := (baseWord m).length
  have hN_ge : 2 ≤ N := by
    rw [show N = tri m from hlen]; exact tri_pos_of_pos (by omega)
  by_cases hlt : d + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hpos; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hpos; omega

/-! ### Section 2: Relating `gmRels m` to `baseWord m` -/

private def fPos : Bool → Fin 2 × Bool := fun b ↦ if b then g0 else g1
private def fNeg : Bool → Fin 2 × Bool := fun b ↦ if b then G0 else g1
private def fPosInv : Bool → Fin 2 × Bool := fun b ↦ if b then G0 else G1
private def fNegInv : Bool → Fin 2 × Bool := fun b ↦ if b then g0 else G1

private lemma fPos_inj : Function.Injective fPos := by
  intro a b h; cases a <;> cases b <;> simp [fPos] at h ⊢
private lemma fNeg_inj : Function.Injective fNeg := by
  intro a b h; cases a <;> cases b <;> simp [fNeg] at h ⊢
private lemma fPosInv_inj : Function.Injective fPosInv := by
  intro a b h; cases a <;> cases b <;> simp [fPosInv] at h ⊢
private lemma fNegInv_inj : Function.Injective fNegInv := by
  intro a b h; cases a <;> cases b <;> simp [fNegInv] at h ⊢

private lemma repeatWord_singleton (a : Fin 2 × Bool) (k : ℕ) :
    repeatWord [a] k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatWord, List.replicate_succ, ih]

/-- Positive two-monoid relator `u¹ s u² s ⋯ u^m s` on `Fin 2`. -/
def gmPosRel (m : ℕ) : Word 2 :=
  posRelWord [g0] [g1] ((List.range m).map (· + 1))

/-- Negative two-monoid relator `u⁻¹ s u⁻² s ⋯ u⁻ᵐ s` on `Fin 2`. -/
def gmNegRel (m : ℕ) : Word 2 :=
  negRelWord [g0] [g1] ((List.range m).map (· + 1))

lemma gmRels_eq (m : ℕ) : gmRels m = [gmPosRel m, gmNegRel m] := rfl

private lemma gmPosRel_eq_map (m : ℕ) :
    gmPosRel m = (baseWord m).map fPos := by
  unfold gmPosRel posRelWord baseWord
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext i
  simp [repeatWord_singleton, fPos]

private lemma gmNegRel_eq_map (m : ℕ) :
    gmNegRel m = (baseWord m).map fNeg := by
  unfold gmNegRel negRelWord baseWord
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext i
  have hinv : wordInv [g0] = [G0] := rfl
  simp [hinv, repeatWord_singleton, fNeg]

private lemma wordInv_gmPosRel_eq (m : ℕ) :
    wordInv (gmPosRel m) = ((baseWord m).map fPosInv).reverse := by
  rw [gmPosRel_eq_map, wordInv, List.map_map]
  congr 2
  funext b; cases b <;> rfl

private lemma wordInv_gmNegRel_eq (m : ℕ) :
    wordInv (gmNegRel m) = ((baseWord m).map fNegInv).reverse := by
  rw [gmNegRel_eq_map, wordInv, List.map_map]
  congr 2
  funext b; cases b <;> rfl

lemma gmPosRel_length (m : ℕ) : (gmPosRel m).length = m * (m + 3) / 2 := by
  rw [gmPosRel_eq_map, List.length_map, baseWord_length, tri]

lemma gmNegRel_length (m : ℕ) : (gmNegRel m).length = m * (m + 3) / 2 := by
  rw [gmNegRel_eq_map, List.length_map, baseWord_length, tri]

lemma gmPosRel_isCyclicallyReduced (m : ℕ) : IsCyclicallyReduced (gmPosRel m) := by
  intro i hi
  have hmem : ∀ j (hj : j < (gmPosRel m).length),
      ((gmPosRel m)[j]'hj).2 = true := by
    intro j hj
    have h1 : (gmPosRel m)[j]'hj ∈ (baseWord m).map fPos :=
      gmPosRel_eq_map m ▸ List.getElem_mem hj
    rw [List.mem_map] at h1
    obtain ⟨b, -, hb⟩ := h1
    rw [← hb]; cases b <;> rfl
  simp [isInvLetter, hmem i hi, hmem _ _]

lemma gmNegRel_isCyclicallyReduced (m : ℕ) : IsCyclicallyReduced (gmNegRel m) := by
  intro i hi
  have hmem : ∀ j (hj : j < (gmNegRel m).length),
      (gmNegRel m)[j]'hj = G0 ∨ (gmNegRel m)[j]'hj = g1 := by
    intro j hj
    have h1 : (gmNegRel m)[j]'hj ∈ (baseWord m).map fNeg :=
      gmNegRel_eq_map m ▸ List.getElem_mem hj
    rw [List.mem_map] at h1
    obtain ⟨b, -, hb⟩ := h1
    rw [← hb]; cases b <;> simp [fNeg]
  rcases hmem i hi with h1 | h1 <;> rcases hmem _ _ with h2 | h2 <;>
    rw [h1, h2] <;> decide

private lemma mem_symmetrized_gmRels {m : ℕ} {r : Word 2}
    (hr : r ∈ Symmetrized (gmRels m)) :
    (∃ k, r = (rotateList (baseWord m) k).map fPos) ∨
    (∃ k, r = ((rotateList (baseWord m) k).map fPosInv).reverse) ∨
    (∃ k, r = (rotateList (baseWord m) k).map fNeg) ∨
    (∃ k, r = ((rotateList (baseWord m) k).map fNegInv).reverse) := by
  rcases hr with ⟨w, hw, k, hrot | hrot⟩
  · simp only [gmRels_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · left; refine ⟨k, ?_⟩
      rw [hrot, rotateWord_eq_rotateList, gmPosRel_eq_map, rotateList_map]
    · right; right; left; refine ⟨k, ?_⟩
      rw [hrot, rotateWord_eq_rotateList, gmNegRel_eq_map, rotateList_map]
  · simp only [gmRels_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · right; left; refine ⟨(baseWord m).length - k % (baseWord m).length, ?_⟩
      rw [hrot, rotateWord_eq_rotateList, wordInv_gmPosRel_eq, rotateList_reverse,
        List.length_map, rotateList_map]
    · right; right; right; refine ⟨(baseWord m).length - k % (baseWord m).length, ?_⟩
      rw [hrot, rotateWord_eq_rotateList, wordInv_gmNegRel_eq, rotateList_reverse,
        List.length_map, rotateList_map]

private lemma symmetrized_gmRels_length {m : ℕ} {r : Word 2}
    (hr : r ∈ Symmetrized (gmRels m)) :
    r.length = m * (m + 3) / 2 := by
  rcases mem_symmetrized_gmRels hr with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [rotateList_length, baseWord_length, tri]

private lemma symmetrized_gmRels_isCyclicallyReduced {m : ℕ} {r : Word 2}
    (hr : r ∈ Symmetrized (gmRels m)) :
    IsCyclicallyReduced r := by
  intro i hi
  rcases mem_symmetrized_gmRels hr with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmem : ∀ x ∈ (rotateList (baseWord m) k).map fPos, x = g0 ∨ x = g1 := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨b, -, rfl⟩ := hx; cases b <;> simp [fPos]
    rcases hmem _ (List.getElem_mem hi) with h1 | h1 <;>
      rcases hmem _ (List.getElem_mem _) with h2 | h2 <;> rw [h1, h2] <;> decide
  · have hmem : ∀ x ∈ ((rotateList (baseWord m) k).map fPosInv).reverse, x = G0 ∨ x = G1 := by
      intro x hx; rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨b, -, rfl⟩ := hx; cases b <;> simp [fPosInv]
    rcases hmem _ (List.getElem_mem hi) with h1 | h1 <;>
      rcases hmem _ (List.getElem_mem _) with h2 | h2 <;> rw [h1, h2] <;> decide
  · have hmem : ∀ x ∈ (rotateList (baseWord m) k).map fNeg, x = G0 ∨ x = g1 := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨b, -, rfl⟩ := hx; cases b <;> simp [fNeg]
    rcases hmem _ (List.getElem_mem hi) with h1 | h1 <;>
      rcases hmem _ (List.getElem_mem _) with h2 | h2 <;> rw [h1, h2] <;> decide
  · have hmem : ∀ x ∈ ((rotateList (baseWord m) k).map fNegInv).reverse, x = g0 ∨ x = G1 := by
      intro x hx; rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨b, -, rfl⟩ := hx; cases b <;> simp [fNegInv]
    rcases hmem _ (List.getElem_mem hi) with h1 | h1 <;>
      rcases hmem _ (List.getElem_mem _) with h2 | h2 <;> rw [h1, h2] <;> decide

private lemma prefix_map_lift {α β : Type*} {f : α → β}
    {p : List β} {w : List α} (h : p <+: w.map f) :
    ∃ q : List α, p = q.map f ∧ q <+: w := by
  refine ⟨w.take p.length, ?_, List.take_prefix _ _⟩
  rw [List.map_take]
  obtain ⟨t, ht⟩ := h
  have h1 : (w.map f).take p.length = p := by
    rw [← ht, List.take_left]
  exact h1.symm

private lemma common_prefix_same_map {m k₁ k₂ : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (hm : 3 ≤ m)
    {p : Word 2}
    (hne : (rotateList (baseWord m) k₁).map f ≠ (rotateList (baseWord m) k₂).map f)
    (hp₁ : p <+: (rotateList (baseWord m) k₁).map f)
    (hp₂ : p <+: (rotateList (baseWord m) k₂).map f) :
    p.length ≤ 2 * m - 2 := by
  obtain ⟨q₁, hq₁_eq, hq₁⟩ := prefix_map_lift hp₁
  obtain ⟨q₂, hq₂_eq, hq₂⟩ := prefix_map_lift hp₂
  have hq_eq : q₁ = q₂ := List.map_injective_iff.mpr hf (hq₁_eq.symm.trans hq₂_eq)
  subst hq_eq
  have hrot_ne : rotateList (baseWord m) k₁ ≠ rotateList (baseWord m) k₂ := by
    intro h; exact hne (congrArg (List.map f) h)
  have hle := baseWord_common_prefix_le hm hrot_ne hq₁ hq₂
  rw [hq₁_eq, List.length_map]
  exact hle

private lemma common_prefix_same_map_rev {m k₁ k₂ : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (hm : 3 ≤ m)
    {p : Word 2}
    (hne : ((rotateList (baseWord m) k₁).map f).reverse ≠
      ((rotateList (baseWord m) k₂).map f).reverse)
    (hp₁ : p <+: ((rotateList (baseWord m) k₁).map f).reverse)
    (hp₂ : p <+: ((rotateList (baseWord m) k₂).map f).reverse) :
    p.length ≤ 2 * m - 2 := by
  have hsuf₁ : p.reverse <:+ (rotateList (baseWord m) k₁).map f := by
    obtain ⟨t, ht⟩ := hp₁
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa using this
  have hsuf₂ : p.reverse <:+ (rotateList (baseWord m) k₂).map f := by
    obtain ⟨t, ht⟩ := hp₂
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa using this
  set shift := (baseWord m).length - p.length
  have hpre₁ : p.reverse <+: (rotateList (baseWord m) (k₁ + shift)).map f := by
    have h1 := prefix_rotateList_of_suffix hsuf₁
    simpa [List.length_map, rotateList_length, List.length_reverse, rotateList_map,
      rotateList_rotateList] using h1
  have hpre₂ : p.reverse <+: (rotateList (baseWord m) (k₂ + shift)).map f := by
    have h2 := prefix_rotateList_of_suffix hsuf₂
    simpa [List.length_map, rotateList_length, List.length_reverse, rotateList_map,
      rotateList_rotateList] using h2
  have hne' : (rotateList (baseWord m) (k₁ + shift)).map f ≠
      (rotateList (baseWord m) (k₂ + shift)).map f := by
    intro heq
    apply hne
    have h1 : rotateList (baseWord m) (k₁ + shift) = rotateList (baseWord m) (k₂ + shift) :=
      List.map_injective_iff.mpr hf heq
    have hback := congrArg (fun w ↦
      rotateList w ((baseWord m).length - shift % (baseWord m).length)) h1
    simp only [rotateList_rotateList] at hback
    have hcancel : ∀ k, rotateList (baseWord m)
        (k + shift + ((baseWord m).length - shift % (baseWord m).length)) =
        rotateList (baseWord m) k := fun k ↦ by
      rw [show k + shift + ((baseWord m).length - shift % (baseWord m).length) =
        shift + k + ((baseWord m).length - shift % (baseWord m).length) by omega]
      exact rotateList_add_cancel (baseWord m) shift k
    rw [hcancel k₁, hcancel k₂] at hback
    rw [hback]
  have hle := common_prefix_same_map hf hm hne' hpre₁ hpre₂
  simpa using hle

private lemma prefix_const_le_of_map {m k : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (hm : 3 ≤ m) {p : Word 2}
    (hp : p <+: (rotateList (baseWord m) k).map f)
    {b₀ : Bool} (hconst : ∀ x ∈ p, x = f b₀) :
    p.length ≤ m := by
  obtain ⟨q, rfl, hq⟩ := prefix_map_lift hp
  rw [List.length_map]
  have hqb : ∀ (i : ℕ) (hi : i < q.length), q[i]'hi = b₀ := fun i hi ↦
    hf (hconst (f (q[i]'hi)) (List.mem_map_of_mem (List.getElem_mem hi)))
  cases b₀
  · exact le_trans (baseWord_all_false_prefix_le (by omega) hq hqb) (by omega)
  · exact baseWord_no_false_prefix_le (by omega) hq hqb

private lemma prefix_const_le_of_map_rev {m k : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (hm : 3 ≤ m) {p : Word 2}
    (hp : p <+: ((rotateList (baseWord m) k).map f).reverse)
    {b₀ : Bool} (hconst : ∀ x ∈ p, x = f b₀) :
    p.length ≤ m := by
  have hsuf : p.reverse <:+ (rotateList (baseWord m) k).map f := by
    obtain ⟨t, ht⟩ := hp
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa using this
  set shift := (baseWord m).length - p.length
  have hpre : p.reverse <+: (rotateList (baseWord m) (k + shift)).map f := by
    have h1 := prefix_rotateList_of_suffix hsuf
    simpa [List.length_map, rotateList_length, List.length_reverse, rotateList_map,
      rotateList_rotateList] using h1
  have hconst' : ∀ x ∈ p.reverse, x = f b₀ := fun x hx ↦
    hconst x (List.mem_reverse.mp hx)
  simpa using prefix_const_le_of_map hf hm hpre hconst'

/-- Exact piece length bound `|p| ≤ 2m - 2` for `gmRels m` (`m ≥ 3`). -/
theorem gmRels_piece_le (m : ℕ) (hm : 3 ≤ m) (p : Word 2)
    (hp : IsPiece (gmRels m) p) : p.length ≤ 2 * m - 2 := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, hp₁, hp₂⟩ := hp
  have mem_from : ∀ {w : Word 2} {x : Fin 2 × Bool}, p <+: w → x ∈ p → x ∈ w :=
    fun h hx ↦ h.subset hx
  have mem_f : ∀ {f : Bool → Fin 2 × Bool} {k x},
      x ∈ (rotateList (baseWord m) k).map f → x = f true ∨ x = f false := by
    intro f k x hx
    rw [List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    cases b <;> simp
  have mem_fr : ∀ {f : Bool → Fin 2 × Bool} {k x},
      x ∈ ((rotateList (baseWord m) k).map f).reverse → x = f true ∨ x = f false := by
    intro f k x hx
    exact mem_f (List.mem_reverse.mp hx)
  rcases mem_symmetrized_gmRels hr₁ with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases mem_symmetrized_gmRels hr₂ with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
  · exact common_prefix_same_map fPos_inj hm hne hp₁ hp₂
  · cases p with
    | nil => simp
    | cons x _ =>
      have h1 := mem_f (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_fr (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · have hc : ∀ x ∈ p, x = fPos false := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact le_trans (prefix_const_le_of_map fPos_inj hm hp₁ hc) (by omega)
  · have hc : ∀ x ∈ p, x = fPos true := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact le_trans (prefix_const_le_of_map fPos_inj hm hp₁ hc) (by omega)
  · cases p with
    | nil => simp
    | cons x _ =>
      have h1 := mem_fr (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_f (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · exact common_prefix_same_map_rev fPosInv_inj hm hne hp₁ hp₂
  · have hc : ∀ x ∈ p, x = fPosInv true := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact le_trans (prefix_const_le_of_map_rev fPosInv_inj hm hp₁ hc) (by omega)
  · have hc : ∀ x ∈ p, x = fPosInv false := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact le_trans (prefix_const_le_of_map_rev fPosInv_inj hm hp₁ hc) (by omega)
  · have hc : ∀ x ∈ p, x = fNeg false := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact le_trans (prefix_const_le_of_map fNeg_inj hm hp₁ hc) (by omega)
  · have hc : ∀ x ∈ p, x = fNeg true := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact le_trans (prefix_const_le_of_map fNeg_inj hm hp₁ hc) (by omega)
  · exact common_prefix_same_map fNeg_inj hm hne hp₁ hp₂
  · cases p with
    | nil => simp
    | cons x _ =>
      have h1 := mem_f (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_fr (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · have hc : ∀ x ∈ p, x = fNegInv true := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact le_trans (prefix_const_le_of_map_rev fNegInv_inj hm hp₁ hc) (by omega)
  · have hc : ∀ x ∈ p, x = fNegInv false := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact le_trans (prefix_const_le_of_map_rev fNegInv_inj hm hp₁ hc) (by omega)
  · cases p with
    | nil => simp
    | cons x _ =>
      have h1 := mem_fr (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_f (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · exact common_prefix_same_map_rev fNegInv_inj hm hne hp₁ hp₂

/-! ### Section 3: Weighted `s`-count piece bound (`≤ 1`) and `C'_ω(λ)` for `gmRels m` -/

private lemma list_count_false_le_one {l : List Bool}
    (huniq : ∀ i j (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = false → l[j]'hj = false → i = j) :
    l.count false ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a
    · have ht_true : ∀ x ∈ t, x = true := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        cases h : t[j]'hj with
        | true => rfl
        | false =>
          have h0 : (false :: t)[0]'(by simp) = false := rfl
          have h1 : (false :: t)[j + 1]'(by simp; omega) = false := h
          have heq := huniq 0 (j + 1) (by simp) (by simp; omega) h0 h1
          omega
      have ht0 : t.count false = 0 := List.count_eq_zero.mpr (fun hm ↦ by
        have := ht_true false hm; exact Bool.noConfusion this)
      simp [ht0]
    · have huniq' : ∀ i j (hi : i < t.length) (hj : j < t.length),
          t[i]'hi = false → t[j]'hj = false → i = j := by
        intro i j hi hj h1 h2
        have := huniq (i + 1) (j + 1) (by simp; omega) (by simp; omega) h1 h2
        omega
      simpa [List.count_cons] using ih huniq'

/-- Any common prefix of two distinct rotations of `baseWord m` (`m ≥ 3`) contains at most one
`false`. -/
lemma baseWord_common_prefix_count_false_le {m k₁ k₂ : ℕ} {p : List Bool}
    (hm : 3 ≤ m)
    (hne : rotateList (baseWord m) k₁ ≠ rotateList (baseWord m) k₂)
    (hp₁ : p <+: rotateList (baseWord m) k₁)
    (hp₂ : p <+: rotateList (baseWord m) k₂) :
    p.count false ≤ 1 := by
  have hN_pos : 0 < (baseWord m).length := by
    rw [baseWord_length]; have := tri_pos_of_pos (by omega : 1 ≤ m); omega
  refine list_count_false_le_one fun i j hi hj hfi hfj ↦ ?_
  by_contra hne_ij
  -- WLOG `i < j`.
  suffices hlt_contra : ∀ a b (ha : a < p.length) (hb : b < p.length),
      a < b → p[a]'ha = false → p[b]'hb = false → False by
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hlt_contra i j hi hj hlt hfi hfj
    · exact hlt_contra j i hj hi hgt hfj hfi
  intro a b ha hb hab hfa hfb
  have hget₁ : ∀ t (ht : t < p.length),
      (baseWord m)[(k₁ + t) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[t]'ht := by
    intro t ht
    have h1 := List.IsPrefix.getElem hp₁ ht
    rw [rotateList_getElem] at h1; exact h1.symm
  have hget₂ : ∀ t (ht : t < p.length),
      (baseWord m)[(k₂ + t) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[t]'ht := by
    intro t ht
    have h2 := List.IsPrefix.getElem hp₂ ht
    rw [rotateList_getElem] at h2; exact h2.symm
  obtain ⟨b₁, hb₁, hpos₁⟩ := (baseWord_getElem_false_iff _).mp ((hget₁ a ha).trans hfa)
  obtain ⟨b₂, hb₂, hpos₂⟩ := (baseWord_getElem_false_iff _).mp ((hget₂ a ha).trans hfa)
  have hb_ne : b₁ ≠ b₂ := by
    intro heq; subst heq
    have hmod_eq : (k₁ + a) % (baseWord m).length = (k₂ + a) % (baseWord m).length :=
      hpos₁.trans hpos₂.symm
    have hk_mod : k₁ % (baseWord m).length = k₂ % (baseWord m).length :=
      Nat.ModEq.add_right_cancel' a hmod_eq
    apply hne
    rw [← rotateList_mod (baseWord m) k₁, ← rotateList_mod (baseWord m) k₂, hk_mod]
  classical
  have hfalse_after : ∃ d, ∃ hd : a + d + 1 < p.length, p[a + d + 1]'hd = false :=
    ⟨b - a - 1, by omega, by simpa [show a + (b - a - 1) + 1 = b by omega] using hfb⟩
  let d := Nat.find hfalse_after
  obtain ⟨hd_lt, hd_false⟩ := Nat.find_spec hfalse_after
  have hd_min : ∀ t < d, ∀ ht : a + t + 1 < p.length, p[a + t + 1]'ht = true := by
    intro t ht ht_lt
    cases h : p[a + t + 1]'ht_lt with
    | true => rfl
    | false => exact absurd ⟨ht_lt, h⟩ (Nat.find_min hfalse_after ht)
  have hd_eq : ∀ blk k, blk < m → (k + a) % (baseWord m).length = falsePos blk →
      (∀ t (ht : t < p.length),
        (baseWord m)[(k + t) % (baseWord m).length]'(Nat.mod_lt _ hN_pos) = p[t]'ht) →
      d = nextRun m blk := by
    intro blk k hblk hpos hget
    have hfp_lt : falsePos blk < (baseWord m).length := by
      rw [baseWord_length]; exact falsePos_lt hblk
    have hmod_shift : ∀ s, (k + (a + s)) % (baseWord m).length =
        (falsePos blk + s) % (baseWord m).length := by
      intro s
      rw [← add_assoc, Nat.add_mod, hpos, Nat.add_mod (falsePos blk) s, Nat.mod_eq_of_lt hfp_lt]
    by_contra hne_d
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · have h1 := hget (a + d + 1) hd_lt
      rw [hd_false] at h1
      have hmod1 : (k + (a + d + 1)) % (baseWord m).length =
          (falsePos blk + (d + 1)) % (baseWord m).length := by
        rw [show a + d + 1 = a + (d + 1) by omega]; exact hmod_shift (d + 1)
      have h2 := baseWord_after_falsePos_true hblk (t := d + 1) (by omega) (by omega)
      have h1' : (baseWord m)[(falsePos blk + (d + 1)) % (baseWord m).length]'(
          Nat.mod_lt _ hN_pos) = false := by simpa [hmod1] using h1
      rw [h2] at h1'; exact Bool.noConfusion h1'
    · have hlt_len : a + nextRun m blk + 1 < p.length := by omega
      have h1 := hget (a + nextRun m blk + 1) hlt_len
      rw [hd_min (nextRun m blk) hgt hlt_len] at h1
      have hmod1 : (k + (a + nextRun m blk + 1)) % (baseWord m).length =
          (falsePos blk + (nextRun m blk + 1)) % (baseWord m).length := by
        rw [show a + nextRun m blk + 1 = a + (nextRun m blk + 1) by omega]
        exact hmod_shift (nextRun m blk + 1)
      have h2 := baseWord_after_falsePos_next_false hblk
      have h1' : (baseWord m)[(falsePos blk + (nextRun m blk + 1)) % (baseWord m).length]'(
          Nat.mod_lt _ hN_pos) = true := by simpa [hmod1] using h1
      rw [h2] at h1'; exact Bool.noConfusion h1'
  have h1 := hd_eq b₁ k₁ hb₁ hpos₁ hget₁
  have h2 := hd_eq b₂ k₂ hb₂ hpos₂ hget₂
  exact hb_ne (nextRun_inj hb₁ hb₂ (h1.symm.trans h2))

private lemma wordWeight_sWeight_map {f : Bool → Fin 2 × Bool}
    (htrue : sWeight (f true).1 = 0) (hfalse : sWeight (f false).1 = 1) (q : List Bool) :
    wordWeight sWeight (q.map f) = q.count false := by
  induction q with
  | nil => simp [WeightedMap.wordWeight_nil]
  | cons b t ih =>
    cases b
    · simp [WeightedMap.wordWeight_cons, hfalse, ih]; omega
    · simp [WeightedMap.wordWeight_cons, htrue, ih]

private lemma baseWord_count_false (m : ℕ) : (baseWord m).count false = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [baseWord_succ, List.count_append, List.count_append, ih]
    simp [List.count_replicate]

lemma gmPosRel_sWeight (m : ℕ) : wordWeight sWeight (gmPosRel m) = m := by
  rw [gmPosRel_eq_map, wordWeight_sWeight_map (by decide) (by decide), baseWord_count_false]

lemma gmNegRel_sWeight (m : ℕ) : wordWeight sWeight (gmNegRel m) = m := by
  rw [gmNegRel_eq_map, wordWeight_sWeight_map (by decide) (by decide), baseWord_count_false]

private lemma common_prefix_same_map_sWeight {m k₁ k₂ : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (htrue : sWeight (f true).1 = 0) (hfalse : sWeight (f false).1 = 1)
    (hm : 3 ≤ m) {p : Word 2}
    (hne : (rotateList (baseWord m) k₁).map f ≠ (rotateList (baseWord m) k₂).map f)
    (hp₁ : p <+: (rotateList (baseWord m) k₁).map f)
    (hp₂ : p <+: (rotateList (baseWord m) k₂).map f) :
    wordWeight sWeight p ≤ 1 := by
  obtain ⟨q, rfl, hq₁⟩ := prefix_map_lift hp₁
  obtain ⟨q', hqq', hq₂⟩ := prefix_map_lift hp₂
  have hqq : q = q' := List.map_injective_iff.mpr hf hqq'
  subst hqq
  have hne' : rotateList (baseWord m) k₁ ≠ rotateList (baseWord m) k₂ :=
    fun h ↦ hne (congrArg (List.map f) h)
  rw [wordWeight_sWeight_map htrue hfalse]
  exact baseWord_common_prefix_count_false_le hm hne' hq₁ hq₂

private lemma common_prefix_same_map_rev_sWeight {m k₁ k₂ : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (htrue : sWeight (f true).1 = 0) (hfalse : sWeight (f false).1 = 1)
    (hm : 3 ≤ m) {p : Word 2}
    (hne : ((rotateList (baseWord m) k₁).map f).reverse ≠
      ((rotateList (baseWord m) k₂).map f).reverse)
    (hp₁ : p <+: ((rotateList (baseWord m) k₁).map f).reverse)
    (hp₂ : p <+: ((rotateList (baseWord m) k₂).map f).reverse) :
    wordWeight sWeight p ≤ 1 := by
  have hsuf : ∀ k, p <+: ((rotateList (baseWord m) k).map f).reverse →
      p.reverse <:+ (rotateList (baseWord m) k).map f := by
    intro k ⟨t, ht⟩
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa using this
  have hs₁ := hsuf k₁ hp₁
  have hs₂ := hsuf k₂ hp₂
  set shift := (baseWord m).length - p.length
  have hpre₁ : p.reverse <+: (rotateList (baseWord m) (k₁ + shift)).map f := by
    have h1 := prefix_rotateList_of_suffix hs₁
    simpa [List.length_map, rotateList_length, List.length_reverse, rotateList_map,
      rotateList_rotateList] using h1
  have hpre₂ : p.reverse <+: (rotateList (baseWord m) (k₂ + shift)).map f := by
    have h2 := prefix_rotateList_of_suffix hs₂
    simpa [List.length_map, rotateList_length, List.length_reverse, rotateList_map,
      rotateList_rotateList] using h2
  have hne' : (rotateList (baseWord m) (k₁ + shift)).map f ≠
      (rotateList (baseWord m) (k₂ + shift)).map f := by
    intro heq
    apply hne
    congr 1
    have hrot : rotateList (baseWord m) (k₁ + shift) = rotateList (baseWord m) (k₂ + shift) :=
      List.map_injective_iff.mpr hf heq
    have hback := congrArg (fun u ↦
      rotateList u ((baseWord m).length - shift % (baseWord m).length)) hrot
    simp only [rotateList_rotateList] at hback
    have hcancel : ∀ k, rotateList (baseWord m)
        (k + shift + ((baseWord m).length - shift % (baseWord m).length)) =
        rotateList (baseWord m) k := by
      intro k
      rw [show k + shift + ((baseWord m).length - shift % (baseWord m).length) =
        shift + k + ((baseWord m).length - shift % (baseWord m).length) by omega]
      exact rotateList_add_cancel (baseWord m) shift k
    rw [hcancel k₁, hcancel k₂] at hback
    rw [hback]
  have hrev_wt : wordWeight sWeight p.reverse = wordWeight sWeight p := by
    unfold wordWeight; rw [List.map_reverse, List.sum_reverse]
  rw [← hrev_wt]
  exact common_prefix_same_map_sWeight hf htrue hfalse hm hne' hpre₁ hpre₂

private lemma prefix_const_sWeight_le_of_map {m k : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (htrue : sWeight (f true).1 = 0) (hfalse : sWeight (f false).1 = 1)
    (hm : 3 ≤ m) {p : Word 2}
    (hp : p <+: (rotateList (baseWord m) k).map f)
    {b₀ : Bool} (hconst : ∀ x ∈ p, x = f b₀) :
    wordWeight sWeight p ≤ 1 := by
  obtain ⟨q, rfl, hq⟩ := prefix_map_lift hp
  rw [wordWeight_sWeight_map htrue hfalse]
  have hqb : ∀ (i : ℕ) (hi : i < q.length), q[i]'hi = b₀ := fun i hi ↦
    hf (hconst (f (q[i]'hi)) (List.mem_map_of_mem (List.getElem_mem hi)))
  cases b₀
  · have hlen := baseWord_all_false_prefix_le (by omega) hq hqb
    exact le_trans List.count_le_length hlen
  · have h0 : q.count false = 0 := List.count_eq_zero.mpr (fun hm' ↦ by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm'
      have := hqb i hi
      rw [heq] at this; exact Bool.noConfusion this)
    omega

private lemma prefix_const_sWeight_le_of_map_rev {m k : ℕ} {f : Bool → Fin 2 × Bool}
    (hf : Function.Injective f) (htrue : sWeight (f true).1 = 0) (hfalse : sWeight (f false).1 = 1)
    (hm : 3 ≤ m) {p : Word 2}
    (hp : p <+: ((rotateList (baseWord m) k).map f).reverse)
    {b₀ : Bool} (hconst : ∀ x ∈ p, x = f b₀) :
    wordWeight sWeight p ≤ 1 := by
  have hsuf : p.reverse <:+ (rotateList (baseWord m) k).map f := by
    obtain ⟨t, ht⟩ := hp
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa using this
  set shift := (baseWord m).length - p.length
  have hpre : p.reverse <+: (rotateList (baseWord m) (k + shift)).map f := by
    have h1 := prefix_rotateList_of_suffix hsuf
    simpa [List.length_map, rotateList_length, List.length_reverse, rotateList_map,
      rotateList_rotateList] using h1
  have hconst' : ∀ x ∈ p.reverse, x = f b₀ := fun x hx ↦
    hconst x (List.mem_reverse.mp hx)
  have hrev_wt : wordWeight sWeight p.reverse = wordWeight sWeight p := by
    unfold wordWeight; rw [List.map_reverse, List.sum_reverse]
  rw [← hrev_wt]
  exact prefix_const_sWeight_le_of_map hf htrue hfalse hm hpre hconst'

/-- Exact `s`-weight piece bound `wordWeight sWeight p ≤ 1` for `gmRels m` (`m ≥ 3`). -/
theorem gmRels_piece_sWeight_le (m : ℕ) (hm : 3 ≤ m) (p : Word 2)
    (hp : IsPiece (gmRels m) p) : wordWeight sWeight p ≤ 1 := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, hp₁, hp₂⟩ := hp
  have mem_from : ∀ {w : Word 2} {x : Fin 2 × Bool}, p <+: w → x ∈ p → x ∈ w :=
    fun h hx ↦ h.subset hx
  have mem_f : ∀ {f : Bool → Fin 2 × Bool} {k x},
      x ∈ (rotateList (baseWord m) k).map f → x = f true ∨ x = f false := by
    intro f k x hx
    rw [List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    cases b <;> simp
  have mem_fr : ∀ {f : Bool → Fin 2 × Bool} {k x},
      x ∈ ((rotateList (baseWord m) k).map f).reverse → x = f true ∨ x = f false := by
    intro f k x hx
    exact mem_f (List.mem_reverse.mp hx)
  rcases mem_symmetrized_gmRels hr₁ with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases mem_symmetrized_gmRels hr₂ with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
  · exact common_prefix_same_map_sWeight fPos_inj (by decide) (by decide) hm hne hp₁ hp₂
  · cases p with
    | nil => simp [WeightedMap.wordWeight_nil]
    | cons x _ =>
      have h1 := mem_f (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_fr (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · have hc : ∀ x ∈ p, x = fPos false := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact prefix_const_sWeight_le_of_map fPos_inj (by decide) (by decide) hm hp₁ hc
  · have hc : ∀ x ∈ p, x = fPos true := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact prefix_const_sWeight_le_of_map fPos_inj (by decide) (by decide) hm hp₁ hc
  · cases p with
    | nil => simp [WeightedMap.wordWeight_nil]
    | cons x _ =>
      have h1 := mem_fr (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_f (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · exact common_prefix_same_map_rev_sWeight fPosInv_inj (by decide) (by decide) hm hne hp₁ hp₂
  · have hc : ∀ x ∈ p, x = fPosInv true := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact prefix_const_sWeight_le_of_map_rev fPosInv_inj (by decide) (by decide) hm hp₁ hc
  · have hc : ∀ x ∈ p, x = fPosInv false := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact prefix_const_sWeight_le_of_map_rev fPosInv_inj (by decide) (by decide) hm hp₁ hc
  · have hc : ∀ x ∈ p, x = fNeg false := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact prefix_const_sWeight_le_of_map fNeg_inj (by decide) (by decide) hm hp₁ hc
  · have hc : ∀ x ∈ p, x = fNeg true := fun x hx ↦ by
      rcases mem_f (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact prefix_const_sWeight_le_of_map fNeg_inj (by decide) (by decide) hm hp₁ hc
  · exact common_prefix_same_map_sWeight fNeg_inj (by decide) (by decide) hm hne hp₁ hp₂
  · cases p with
    | nil => simp [WeightedMap.wordWeight_nil]
    | cons x _ =>
      have h1 := mem_f (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_fr (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · have hc : ∀ x ∈ p, x = fNegInv true := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_f (mem_from hp₂ hx) with h2 | h2
      · exact h1
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
    exact prefix_const_sWeight_le_of_map_rev fNegInv_inj (by decide) (by decide) hm hp₁ hc
  · have hc : ∀ x ∈ p, x = fNegInv false := fun x hx ↦ by
      rcases mem_fr (mem_from hp₁ hx) with h1 | h1 <;>
        rcases mem_fr (mem_from hp₂ hx) with h2 | h2
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact h1
    exact prefix_const_sWeight_le_of_map_rev fNegInv_inj (by decide) (by decide) hm hp₁ hc
  · cases p with
    | nil => simp [WeightedMap.wordWeight_nil]
    | cons x _ =>
      have h1 := mem_fr (mem_from hp₁ (List.mem_cons_self ..))
      have h2 := mem_f (mem_from hp₂ (List.mem_cons_self ..))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h1] at h2 <;> exact absurd h2 (by decide)
  · exact common_prefix_same_map_rev_sWeight fNegInv_inj (by decide) (by decide) hm hne hp₁ hp₂

/-- For all `m ≥ 7`, `gmRels m` satisfies weighted `C'_{sWeight}(1/6)` with weighted girth `m`. -/
theorem gmRels_weightedCPrime_sWeight (m : ℕ) (hm : 7 ≤ m) :
    SatisfiesWeightedCPrime sWeight (gmRels m) (1 / 6) ∧
    ∀ r ∈ gmRels m, wordWeight sWeight r = m := by
  have hwt : ∀ r ∈ gmRels m, wordWeight sWeight r = m := by
    intro r hr
    simp only [gmRels_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact gmPosRel_sWeight m
    · exact gmNegRel_sWeight m
  refine ⟨⟨by norm_num, ?_, ?_⟩, hwt⟩
  · intro r hr
    simp only [gmRels_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨?_, gmPosRel_isCyclicallyReduced m, by rw [gmPosRel_sWeight]; omega⟩
      intro h; have := gmPosRel_sWeight m; rw [h, WeightedMap.wordWeight_nil] at this; omega
    · refine ⟨?_, gmNegRel_isCyclicallyReduced m, by rw [gmNegRel_sWeight]; omega⟩
      intro h; have := gmNegRel_sWeight m; rw [h, WeightedMap.wordWeight_nil] at this; omega
  · intro r hr p hp _
    have hp_le : wordWeight sWeight p ≤ 1 := gmRels_piece_sWeight_le m (by omega) p hp
    have hr_wt : wordWeight sWeight r = m := by
      obtain ⟨r₀, hr₀, k, rfl | rfl⟩ := hr
      · rw [WeightedMap.wordWeight_rotateWord, hwt r₀ hr₀]
      · rw [WeightedMap.wordWeight_rotateWord, WeightedMap.wordWeight_wordInv, hwt r₀ hr₀]
    rw [hr_wt]
    have h1 : (wordWeight sWeight p : ℚ) ≤ 1 := by exact_mod_cast hp_le
    have h7 : (7 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith

/-- For all `m ≥ 3` and `λ > 0` with `4(m - 1) < λ m(m + 3)`, `gmRels m` satisfies classical
`C'(λ)` with girth `m(m + 3) / 2`. -/
theorem gmRels_cPrime_of_bound (m : ℕ) (hm : 3 ≤ m) (lam : ℚ)
    (hlam : 4 * ((m : ℚ) - 1) < lam * ((m : ℚ) * ((m : ℚ) + 3))) :
    SatisfiesWeightedCPrime (fun _ => 1) (gmRels m) lam ∧
    ∀ r ∈ gmRels m, wordWeight (fun _ => 1) r = m * (m + 3) / 2 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have h4_pos : (0 : ℚ) < 4 * ((m : ℚ) - 1) := by
    have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hlam_pos : 0 < lam := by
    have hprod_pos : (0 : ℚ) < (m : ℚ) * ((m : ℚ) + 3) := by positivity
    nlinarith
  have hwt : ∀ r ∈ gmRels m, wordWeight (fun _ => 1) r = m * (m + 3) / 2 := by
    intro r hr
    rw [WeightedMap.wordWeight_one]
    simp only [gmRels_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact gmPosRel_length m
    · exact gmNegRel_length m
  refine ⟨⟨hlam_pos, ?_, ?_⟩, hwt⟩
  · intro r hr
    have hlen_pos : 0 < m * (m + 3) / 2 := by
      have : 2 ≤ m * (m + 3) := by nlinarith
      omega
    simp only [gmRels_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨?_, gmPosRel_isCyclicallyReduced m,
        by rw [WeightedMap.wordWeight_one, gmPosRel_length]; exact hlen_pos⟩
      intro h; have := gmPosRel_length m; rw [h, List.length_nil] at this; omega
    · refine ⟨?_, gmNegRel_isCyclicallyReduced m,
        by rw [WeightedMap.wordWeight_one, gmNegRel_length]; exact hlen_pos⟩
      intro h; have := gmNegRel_length m; rw [h, List.length_nil] at this; omega
  · intro r hr p hp _
    rw [WeightedMap.wordWeight_one, WeightedMap.wordWeight_one]
    have hp_le : p.length ≤ 2 * m - 2 := gmRels_piece_le m hm p hp
    have hr_len : r.length = m * (m + 3) / 2 := symmetrized_gmRels_length hr
    have heven : 2 ∣ m * (m + 3) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 3), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
    have hr_rat : (r.length : ℚ) = ((m : ℚ) * ((m : ℚ) + 3)) / 2 := by
      rw [hr_len]
      obtain ⟨t, ht⟩ := heven
      have htq : ((m : ℚ) * ((m : ℚ) + 3)) = 2 * (t : ℚ) := by exact_mod_cast ht
      have hdiv : m * (m + 3) / 2 = t := by omega
      rw [hdiv, htq]; ring
    have hp_rat : (p.length : ℚ) ≤ 2 * (m : ℚ) - 2 := by
      have h1 : p.length + 2 ≤ 2 * m := by omega
      have h2 : (p.length : ℚ) + 2 ≤ 2 * (m : ℚ) := by exact_mod_cast h1
      linarith
    rw [hr_rat]
    linarith

end C0Units2.VK
