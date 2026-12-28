/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.FreePeriod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# No Proper Powers, Exact Piece Bound `8m - 6`, and Classical `C'(λ)` for `commBarrierRels m`

This module proves Clause 1 of `commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds` for all
`m ≥ 3` by a uniform structural argument over `commWord v m` (`v ∈ {commU, commUInv}`):

* `commBarrierRels_noProperPower`: `NoProperPower (commBarrierRels m)` for all `m ≥ 2`;
* `commBarrierRels_piece_le`: every piece `p` of `commBarrierRels m` has length at most `8m - 6`
  for all `m ≥ 3`;
* `commBarrierRels_clause1`: `SatisfiesCPrime (commBarrierRels m) lam` whenever
  `(8m - 6 : ℚ) < lam * (2m(m + 4))`, in particular `C'(1/6)` for `m ≥ 20` and `C'(1/8)` for
  `m ≥ 28`.
-/

@[expose] public section

namespace SignLaw.Proof

open Classify Ivanov

/-! ### Section 1: Small arithmetic and prefix helpers -/

private lemma blk_succ_le_of_lt {b m : ℕ} (hb : b < m) : blk (b + 1) ≤ blk m :=
  blk_strictMono.monotone (show b + 1 ≤ m by omega)

private lemma sPos_zero_eq : sPos 0 = 4 := rfl

private lemma markerPos_zero_eq : markerPos 0 = 5 := rfl

private lemma mod_cancel_add {M a b c : ℕ} (hM : 0 < M)
    (heq : (a + c) % M = (b + c) % M) : a % M = b % M := by
  have h1 : (a % M + c % M) % M = (b % M + c % M) % M := by
    rw [← Nat.add_mod, heq, Nat.add_mod]
  set x := a % M
  set y := b % M
  set z := c % M
  have hx : x < M := Nat.mod_lt _ hM
  have hy : y < M := Nat.mod_lt _ hM
  have hz : z < M := Nat.mod_lt _ hM
  by_cases h1x : x + z < M <;> by_cases h1y : y + z < M
  · rw [Nat.mod_eq_of_lt h1x, Nat.mod_eq_of_lt h1y] at h1; omega
  · rw [Nat.mod_eq_of_lt h1x, show y + z = M + (y + z - M) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt h1y, show x + z = M + (x + z - M) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [show x + z = M + (x + z - M) by omega, show y + z = M + (y + z - M) by omega,
      Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1; omega

lemma prefix_rotateWord_getElem {n : ℕ} {w p : Word n} (hw : 0 < w.length) {k j : ℕ}
    (hp : p <+: rotateWord w k) (hj : j < p.length) :
    p[j]'hj = cycAt w hw (k + j) := by
  rcases hp with ⟨q, hq⟩
  have h1 : p[j]'hj = (p ++ q)[j]'(by simp; omega) := (List.getElem_append_left hj).symm
  have hjr : j < (rotateWord w k).length := by rw [← hq]; simp; omega
  have h2 : (p ++ q)[j]'(by simp; omega) = (rotateWord w k)[j]'hjr := by simp [hq]
  exact h1.trans (h2.trans (rotateWord_getElem w hw k j hjr))

/-! ### Section 2: Marker spacing, no two markers, and `NoProperPower` -/

/-- Next cyclic block index modulo `m`. -/
def nextBlock (m b : ℕ) : ℕ :=
  if b + 1 < m then b + 1 else 0

lemma nextBlock_lt {m b : ℕ} (hm : 1 ≤ m) : nextBlock m b < m := by
  unfold nextBlock; split_ifs <;> omega

lemma markerPos_nextBlock {m b : ℕ} (hb : b < m) :
    (markerPos b + markerGap m b) % blk m = markerPos (nextBlock m b) := by
  unfold nextBlock markerGap nextRun
  split_ifs with hbm
  · have h1 := blk_succ b
    have h2 : markerPos b + (4 * (b + 2) + 6) = markerPos (b + 1) := by
      unfold markerPos sPos; omega
    rw [h2, Nat.mod_eq_of_lt (markerPos_lt hbm)]
  · have hbeq : b + 1 = m := by omega
    have h1 := blk_succ b
    have h2 : markerPos b + (4 * 1 + 6) = blk m + markerPos 0 := by
      rw [markerPos_zero_eq, ← hbeq]; unfold markerPos sPos; omega
    have hpos_m : 10 ≤ blk m := blk_pos (by omega)
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [markerPos_zero_eq]; omega)]

lemma no_marker_strictly_between {m b d : ℕ} (hb : b < m)
    (hd1 : 0 < d) (hd2 : d < markerGap m b) :
    ∀ b' < m, (markerPos b + d) % blk m ≠ markerPos b' := by
  intro b' hb' heq
  have hmono : StrictMono markerPos :=
    strictMono_nat_of_lt_succ fun k ↦ by
      unfold markerPos sPos; rw [blk_succ]; omega
  unfold markerGap nextRun at hd2
  split_ifs at hd2 with hbm
  · have h1 := blk_succ b
    have hlt : markerPos b + d < markerPos (b + 1) := by
      unfold markerPos sPos; omega
    have hltm : markerPos b + d < blk m := lt_trans hlt (markerPos_lt hbm)
    rw [Nat.mod_eq_of_lt hltm] at heq
    by_cases hbb : b' ≤ b
    · have := hmono.monotone hbb; omega
    · have := hmono.monotone (show b + 1 ≤ b' by omega); omega
  · have hbeq : b + 1 = m := by omega
    have h1 := blk_succ b
    have hmp_b : markerPos b + 5 = blk m := by
      unfold markerPos sPos; rw [← hbeq]; omega
    have hpos_m : 10 ≤ blk m := blk_pos (by omega)
    by_cases hlt : markerPos b + d < blk m
    · rw [Nat.mod_eq_of_lt hlt] at heq
      have : markerPos b' ≤ markerPos b := hmono.monotone (by omega)
      omega
    · have hsub : markerPos b + d = blk m + (markerPos b + d - blk m) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq
      have h0 : 5 ≤ markerPos b' := by
        have := hmono.monotone (Nat.zero_le b')
        rwa [markerPos_zero_eq] at this
      omega

/-- Helper predicate: `p` has the 3-letter marker `[G0, G0, g1]` at index `t`. -/
def hasMarkerAt (p : Word 2) (t : ℕ) : Prop :=
  ∃ ht : t + 2 < p.length,
    p[t]'(by omega) = G0 ∧ p[t + 1]'(by omega) = G0 ∧ p[t + 2]'ht = g1

lemma hasMarkerAt_iff_prefix_commWord {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m k t : ℕ} (hm : 1 ≤ m) {p : Word 2} (hp : p <+: rotateWord (commWord v m) k)
    (ht : t + 2 < p.length) :
    hasMarkerAt p t ↔ ∃ b < m, (k + t) % blk m = markerPos b := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  have hW : 0 < (commWord v m).length := by rw [commWord_length hv4]; have := blk_pos hm; omega
  have hiff := commWord_isMarker_iff hv hm (k + t)
  simp only [hasMarkerAt]
  constructor
  · rintro ⟨_, h0, h1, h2⟩
    rw [prefix_rotateWord_getElem hW hp (by omega)] at h0
    rw [prefix_rotateWord_getElem hW hp (by omega), ← Nat.add_assoc] at h1
    rw [prefix_rotateWord_getElem hW hp ht, ← Nat.add_assoc] at h2
    exact hiff.mp ⟨h0, h1, h2⟩
  · intro hb
    obtain ⟨h0, h1, h2⟩ := hiff.mpr hb
    refine ⟨ht, ?_, ?_, ?_⟩
    · rw [prefix_rotateWord_getElem hW hp (by omega)]; exact h0
    · rw [prefix_rotateWord_getElem hW hp (by omega), ← Nat.add_assoc]; exact h1
    · rw [prefix_rotateWord_getElem hW hp ht, ← Nat.add_assoc]; exact h2

lemma commWord_no_two_markers_of_distinct_rot {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hne : k₁ % blk m ≠ k₂ % blk m)
    {p : Word 2} (hp₁ : p <+: rotateWord (commWord v m) k₁)
    (hp₂ : p <+: rotateWord (commWord v m) k₂)
    {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (hm₁ : hasMarkerAt p t₁) (hm₂ : hasMarkerAt p t₂) :
    False := by
  classical
  have hne_set : ∃ d : ℕ, 0 < d ∧ hasMarkerAt p (t₁ + d) :=
    ⟨t₂ - t₁, by omega, by simpa [show t₁ + (t₂ - t₁) = t₂ by omega] using hm₂⟩
  let d := Nat.find hne_set
  have hd_spec : 0 < d ∧ hasMarkerAt p (t₁ + d) := Nat.find_spec hne_set
  have hd_min : ∀ d' < d, 0 < d' → ¬ hasMarkerAt p (t₁ + d') :=
    fun d' hlt' hpos' hmark ↦ Nat.find_min hne_set hlt' ⟨hpos', hmark⟩
  have ht₁_lt : t₁ + 2 < p.length := hm₁.1
  have ht₂_lt : t₁ + d + 2 < p.length := hd_spec.2.1
  obtain ⟨b₁, hb₁, hk₁⟩ := (hasMarkerAt_iff_prefix_commWord hv hm hp₁ ht₁_lt).mp hm₁
  obtain ⟨b₂, hb₂, hk₂⟩ := (hasMarkerAt_iff_prefix_commWord hv hm hp₂ ht₁_lt).mp hm₁
  obtain ⟨b₁', hb₁', hk₁'⟩ :=
    (hasMarkerAt_iff_prefix_commWord hv hm hp₁ ht₂_lt).mp hd_spec.2
  obtain ⟨b₂', hb₂', hk₂'⟩ :=
    (hasMarkerAt_iff_prefix_commWord hv hm hp₂ ht₂_lt).mp hd_spec.2
  have hd_eq : ∀ (k b b' : ℕ), b < m → b' < m →
      (k + t₁) % blk m = markerPos b → (k + (t₁ + d)) % blk m = markerPos b' →
      p <+: rotateWord (commWord v m) k → d = markerGap m b := by
    intro k b b' hb hb' hpos1 hpos2 hp
    have hmod_step : ∀ x : ℕ,
        (k + (t₁ + x)) % blk m = (markerPos b + x) % blk m := fun x ↦ by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod (k + t₁) (blk m) x, hpos1]
    have hge : markerGap m b ≤ d := by
      by_contra hlt_g
      push Not at hlt_g
      have h1 := hmod_step d
      rw [hpos2] at h1
      exact no_marker_strictly_between hb hd_spec.1 hlt_g b' hb' h1.symm
    have hle : d ≤ markerGap m b := by
      by_contra hgt_g
      push Not at hgt_g
      have hgap_pos : 0 < markerGap m b := by unfold markerGap; omega
      have hlt_len : t₁ + markerGap m b + 2 < p.length := by omega
      have hmark : hasMarkerAt p (t₁ + markerGap m b) := by
        rw [hasMarkerAt_iff_prefix_commWord hv hm hp hlt_len]
        refine ⟨nextBlock m b, nextBlock_lt hm, ?_⟩
        rw [hmod_step, markerPos_nextBlock hb]
      exact hd_min (markerGap m b) hgt_g hgap_pos hmark
    omega
  have hg₁ := hd_eq k₁ b₁ b₁' hb₁ hb₁' hk₁ hk₁' hp₁
  have hg₂ := hd_eq k₂ b₂ b₂' hb₂ hb₂' hk₂ hk₂' hp₂
  have hnr : nextRun m b₁ = nextRun m b₂ := by
    have : markerGap m b₁ = markerGap m b₂ := hg₁.symm.trans hg₂
    unfold markerGap at this; omega
  have hb_eq : b₁ = b₂ := nextRun_inj hb₁ hb₂ hnr
  subst hb_eq
  have hpos_m : 0 < blk m := by have := blk_pos hm; omega
  exact hne (mod_cancel_add hpos_m (hk₁.trans hk₂.symm))

private lemma commWord_not_proper_period {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m d : ℕ} (hm : 2 ≤ m) (hd1 : 0 < d) (hd2 : d < blk m)
    (hper : rotateWord (commWord v m) d = commWord v m) : False := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  have hlen : (commWord v m).length = blk m := commWord_length hv4 m
  have hne_rot : 0 % blk m ≠ d % blk m := by rw [Nat.zero_mod, Nat.mod_eq_of_lt hd2]; omega
  have h2m : blk 2 ≤ blk m := blk_strictMono.monotone hm
  have hblk2 : blk 2 = 24 := rfl
  have hmp0 : markerPos 0 = 5 := rfl
  have hmp1 : markerPos 1 = 19 := rfl
  have hp0 : commWord v m <+: rotateWord (commWord v m) 0 := by rw [rotateWord_zero]
  have hpd : commWord v m <+: rotateWord (commWord v m) d := by rw [hper]
  refine commWord_no_two_markers_of_distinct_rot hv (by omega) hne_rot hp0 hpd
    (t₁ := markerPos 0) (t₂ := markerPos 1) (by omega) ?_ ?_
  · rw [hasMarkerAt_iff_prefix_commWord hv (by omega) hp0 (by rw [hlen]; omega)]
    exact ⟨0, by omega, by rw [zero_add, Nat.mod_eq_of_lt (markerPos_lt (by omega))]⟩
  · rw [hasMarkerAt_iff_prefix_commWord hv (by omega) hp0 (by rw [hlen]; omega)]
    exact ⟨1, by omega, by rw [zero_add, Nat.mod_eq_of_lt (markerPos_lt (by omega))]⟩

/-- `NoProperPower (commBarrierRels m)` for all `m ≥ 2`. -/
lemma commBarrierRels_noProperPower {m : ℕ} (hm : 2 ≤ m) :
    NoProperPower (commBarrierRels m) := by
  intro r hr v k hk hpow
  rw [commBarrierRels_eq] at hr
  rcases hr with ⟨r₀, hr₀, s, rfl | rfl⟩
  · have hv : ∃ w, (w = commU ∨ w = commUInv) ∧ r₀ = commWord w m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₀
      rcases hr₀ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hv
    have hw4 : w.length = 4 := by rcases hw with rfl | rfl <;> rfl
    have hcr := commWord_isCyclicallyReduced hw (by omega : 1 ≤ m)
    have hlen : (commWord w m).length = blk m := commWord_length hw4 m
    have hr_ne : rotateWord (commWord w m) s ≠ [] := by
      intro h; have := congrArg List.length h
      rw [rotateWord_length, hlen, List.length_nil] at this
      have := blk_pos (by omega : 1 ≤ m); omega
    obtain ⟨d, hd1, hd2, hper⟩ :=
      exists_proper_period_of_pow hr_ne (isCyclicallyReduced_rotateWord hcr s) hk hpow
    rw [rotateWord_length, hlen] at hd2
    have hper0 : rotateWord (commWord w m) d = commWord w m := by
      have h1 : rotateWord (rotateWord (commWord w m) d) s = rotateWord (commWord w m) s := by
        rw [rotateWord_rotateWord, Nat.add_comm d s, ← rotateWord_rotateWord]; exact hper
      exact rotateWord_inj_of_length_eq (by rw [rotateWord_length]) s h1
    exact commWord_not_proper_period hw hm hd1 hd2 hper0
  · have hv : ∃ w, (w = commU ∨ w = commUInv) ∧ r₀ = commWord w m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₀
      rcases hr₀ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hv
    have hw4 : w.length = 4 := by rcases hw with rfl | rfl <;> rfl
    have hcr := commWord_isCyclicallyReduced hw (by omega : 1 ≤ m)
    have hlen : (commWord w m).length = blk m := commWord_length hw4 m
    have hr_ne : rotateWord (wordInv (commWord w m)) s ≠ [] := by
      intro h; have := congrArg List.length h
      rw [rotateWord_length, wordInv_length, hlen, List.length_nil] at this
      have := blk_pos (by omega : 1 ≤ m); omega
    obtain ⟨d, hd1, hd2, hper⟩ :=
      exists_proper_period_of_pow hr_ne
        (isCyclicallyReduced_rotateWord (isCyclicallyReduced_wordInv hcr) s) hk hpow
    rw [rotateWord_length, wordInv_length, hlen] at hd2
    have hper_inv : rotateWord (wordInv (commWord w m)) d = wordInv (commWord w m) := by
      have h1 : rotateWord (rotateWord (wordInv (commWord w m)) d) s =
          rotateWord (wordInv (commWord w m)) s := by
        rw [rotateWord_rotateWord, Nat.add_comm d s, ← rotateWord_rotateWord]; exact hper
      exact rotateWord_inj_of_length_eq (by rw [rotateWord_length]) s h1
    have hper0 : rotateWord (commWord w m) (blk m - d) = commWord w m := by
      have h1 := congrArg wordInv hper_inv
      rw [wordInv_involutive, wordInv_rotateWord, wordInv_involutive, wordInv_length, hlen,
        Nat.mod_eq_of_lt hd2] at h1
      exact h1
    exact commWord_not_proper_period hw hm (by omega) (by omega) hper0

/-! ### Section 3: Letters before and after a marker, and the exact piece bound `8m - 6` -/

private lemma commWord_before_marker {v : Word 2} (hv : v.length = 4) {m b : ℕ}
    (hm : 1 ≤ m) (hb : b < m) :
    let W := commWord v m
    let hW : 0 < W.length := by rw [commWord_length hv]; have := blk_pos hm; omega
    (cycAt W hW (markerPos b + blk m - (4 * (b + 1) + 2)) = g0) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ 4 * (b + 1) + 1 →
      cycAt W hW (markerPos b + blk m - d) =
        v[(4 * (b + 1) + 1 - d) % 4]'(by rw [hv]; exact Nat.mod_lt _ (by decide))) := by
  intro W hW
  have hlen : W.length = blk m := commWord_length hv m
  have hpos_m : 10 ≤ blk m := blk_pos hm
  constructor
  · by_cases hb0 : b = 0
    · subst hb0
      have hidx : (markerPos 0 + blk m - (4 * (0 + 1) + 2)) % blk m = sPos (m - 1) + 5 := by
        have h1 : blk m = blk (m - 1 + 1) := by congr 1; omega
        have h2 := sPos_lt_blk_succ (m - 1)
        have hmp0 : markerPos 0 = 5 := rfl
        have heq : markerPos 0 + blk m - (4 * (0 + 1) + 2) = sPos (m - 1) + 5 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hlast := commWord_getElem_of_blk_s hv (show m - 1 < m by omega)
        (idx := sPos (m - 1) + 5) (by omega) (by have := sPos_lt_blk_succ (m - 1); omega)
      unfold cycAt
      simp only [hlen, hidx]
      simpa [commS] using hlast
    · have hprev : markerPos b + blk m - (4 * (b + 1) + 2) = blk m + (sPos (b - 1) + 5) := by
        have h1 : blk b = blk (b - 1 + 1) := by congr 1; omega
        have h2 := sPos_lt_blk_succ (b - 1)
        have h3 : markerPos b = blk b + 4 * (b + 1) + 1 := rfl
        rw [h3, h1, ← h2]; omega
      have hlt : sPos (b - 1) + 5 < blk m := by
        have h1 := sPos_lt_blk_succ (b - 1)
        have h2 : blk (b - 1 + 1) ≤ blk m :=
          blk_strictMono.monotone (show b - 1 + 1 ≤ m by omega)
        omega
      have hidx : (markerPos b + blk m - (4 * (b + 1) + 2)) % blk m = sPos (b - 1) + 5 := by
        rw [hprev, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      have hlast := commWord_getElem_of_blk_s hv (show b - 1 < m by omega)
        (idx := sPos (b - 1) + 5) (by omega) (by have := sPos_lt_blk_succ (b - 1); omega)
      unfold cycAt
      simp only [hlen, hidx]
      simpa [commS] using hlast
  · intro d hd1 hd2
    have hval : markerPos b + blk m - d = blk m + (blk b + (4 * (b + 1) + 1 - d)) := by
      unfold markerPos sPos; omega
    have hlt : blk b + (4 * (b + 1) + 1 - d) < blk m := by
      have h1 := sPos_lt_blk_succ b
      have h2 := blk_succ_le_of_lt hb
      unfold sPos at h1; omega
    have hidx : (markerPos b + blk m - d) % blk m = blk b + (4 * (b + 1) + 1 - d) := by
      rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    have hv_at := commWord_getElem_of_blk_v hv hb (idx := blk b + (4 * (b + 1) + 1 - d))
      (by omega) (by unfold sPos; omega)
    unfold cycAt
    simp only [hlen, hidx]
    simpa using hv_at

private lemma commWord_after_marker {v : Word 2} (hv : v.length = 4) {m b : ℕ}
    (hm : 1 ≤ m) (hb : b < m) :
    let W := commWord v m
    let hW : 0 < W.length := by rw [commWord_length hv]; have := blk_pos hm; omega
    (cycAt W hW (markerPos b + (5 + 4 * nextRun m b)) = G1) ∧
    (∀ d : ℕ, 5 ≤ d → d < 5 + 4 * nextRun m b →
      cycAt W hW (markerPos b + d) =
        v[(d - 5) % 4]'(by rw [hv]; exact Nat.mod_lt _ (by decide))) := by
  intro W hW
  have hlen : W.length = blk m := commWord_length hv m
  have hmp5 : markerPos b + 5 = blk (b + 1) := by
    unfold markerPos; have := sPos_lt_blk_succ b; omega
  unfold nextRun
  split_ifs with hbm
  · constructor
    · have hidx : markerPos b + (5 + 4 * (b + 2)) = sPos (b + 1) := by
        unfold sPos; omega
      have hlt : sPos (b + 1) < blk m := by
        have h1 := sPos_lt_blk_succ (b + 1)
        have h2 := blk_succ_le_of_lt hbm; omega
      have hs := commWord_getElem_of_blk_s hv hbm (idx := sPos (b + 1))
        le_rfl (by have := sPos_lt_blk_succ (b + 1); omega)
      unfold cycAt
      simp only [hlen, hidx, Nat.mod_eq_of_lt hlt]
      simpa [commS] using hs
    · intro d hd1 hd2
      have hidx : markerPos b + d = blk (b + 1) + (d - 5) := by omega
      have hlt : blk (b + 1) + (d - 5) < blk m := by
        have h1 := sPos_lt_blk_succ (b + 1)
        have h2 := blk_succ_le_of_lt hbm
        unfold sPos at h1; omega
      have hv_at := commWord_getElem_of_blk_v hv hbm (idx := blk (b + 1) + (d - 5))
        (by omega) (by unfold sPos; omega)
      unfold cycAt
      simp only [hlen, hidx, Nat.mod_eq_of_lt hlt]
      simpa using hv_at
  · have hbeq : b + 1 = m := by omega
    have hpos_m : 10 ≤ blk m := blk_pos hm
    have hs0 : sPos 0 = 4 := rfl
    constructor
    · have hidx : markerPos b + (5 + 4 * 1) = blk m + sPos 0 := by
        rw [← hbeq, hs0]; omega
      have hlt : sPos 0 < blk m := by omega
      have hs := commWord_getElem_of_blk_s hv (show 0 < m by omega) (idx := sPos 0)
        le_rfl (by have := sPos_lt_blk_succ 0; omega)
      unfold cycAt
      simp only [hlen, hidx, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      simpa [commS] using hs
    · intro d hd1 hd2
      have hidx : markerPos b + d = blk m + (blk 0 + (d - 5)) := by
        rw [← hbeq, blk_zero]; omega
      have hlt : blk 0 + (d - 5) < blk m := by rw [blk_zero]; omega
      have hv_at := commWord_getElem_of_blk_v hv (show 0 < m by omega)
        (idx := blk 0 + (d - 5)) (by omega) (by rw [blk_zero, hs0]; omega)
      unfold cycAt
      simp only [hlen, hidx, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      simpa using hv_at

/-- For any cyclic starting position `k` and prefix `p` of `rotateWord (commWord v m) k` with no
`[G0, G0, g1]` marker, `p` sits inside a single inter-marker interval. -/
private lemma no_marker_gap_bound {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m k : ℕ} (hm : 1 ≤ m) {p : Word 2} (hp : p <+: rotateWord (commWord v m) k)
    (hnomark : ∀ t, ¬ hasMarkerAt p t) :
    ∃ b < m, p.length ≤ markerGap m b + 1 ∧
      (p.length = markerGap m b + 1 → k % blk m = (markerPos b + 1) % blk m) ∧
      (markerGap m b ≤ p.length →
        k % blk m = (markerPos b + 1) % blk m ∨ k % blk m = (markerPos b + 2) % blk m) ∧
      (∀ t : ℕ, 4 ≤ t → t + 3 < p.length →
        ∃ c < m, blk c ≤ (k + t) % blk m ∧ (k + t) % blk m < sPos c) := by
  have hpos_m : 10 ≤ blk m := blk_pos hm
  have hs0 : sPos 0 = 4 := rfl
  have hmp0 : markerPos 0 = 5 := rfl
  set k₀ := k % blk m
  have hk₀_lt : k₀ < blk m := Nat.mod_lt _ (by omega)
  obtain ⟨c, hc, hlo, hhi⟩ := exists_blk_of_lt hk₀_lt
  let b : ℕ := if k₀ < markerPos c then (if c = 0 then m - 1 else c - 1) else c
  have hb : b < m := by dsimp [b]; split_ifs <;> omega
  let dist : ℕ :=
    if k₀ < markerPos c then markerPos c - k₀
    else if c + 1 < m then markerPos (c + 1) - k₀
    else blk m + markerPos 0 - k₀
  have hhit : (k + dist) % blk m = markerPos (nextBlock m b) := by
    have hmod : (k + dist) % blk m = (k₀ + dist) % blk m := (Nat.mod_add_mod k (blk m) dist).symm
    rw [hmod]
    dsimp [dist, b, nextBlock]
    by_cases hlt : k₀ < markerPos c
    · simp only [hlt, ↓reduceIte]
      by_cases hc0 : c = 0
      · subst hc0
        have h1 : ¬ (m - 1 + 1 < m) := by omega
        simp only [↓reduceIte, h1]
        rw [show k₀ + (markerPos 0 - k₀) = markerPos 0 by omega,
          Nat.mod_eq_of_lt (markerPos_lt (by omega))]
      · simp only [hc0, ↓reduceIte, show c - 1 + 1 = c by omega, hc]
        rw [show k₀ + (markerPos c - k₀) = markerPos c by omega,
          Nat.mod_eq_of_lt (markerPos_lt hc)]
    · simp only [hlt, ↓reduceIte]
      split_ifs with hcm
      · have hlt_c1 : k₀ < markerPos (c + 1) := by
          have := blk_succ c; unfold markerPos sPos; omega
        rw [show k₀ + (markerPos (c + 1) - k₀) = markerPos (c + 1) by omega,
          Nat.mod_eq_of_lt (markerPos_lt hcm)]
      · have h1 : k₀ + (blk m + markerPos 0 - k₀) = blk m + markerPos 0 := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (markerPos_lt (by omega))]
  have hlen_le_dist : p.length ≤ dist + 2 := by
    by_contra hgt
    push Not at hgt
    have hm_at : hasMarkerAt p dist := by
      rw [hasMarkerAt_iff_prefix_commWord hv hm hp (by omega)]
      exact ⟨nextBlock m b, nextBlock_lt hm, hhit⟩
    exact hnomark dist hm_at
  have hk₀_ne_mp : p.length ≥ 3 → k₀ ≠ markerPos b := by
    intro h3 heq
    have hm0 : hasMarkerAt p 0 := by
      rw [hasMarkerAt_iff_prefix_commWord hv hm hp (by omega)]
      exact ⟨b, hb, by simpa [k₀] using heq⟩
    exact hnomark 0 hm0
  have hdist_strict : k₀ ≠ markerPos b → dist ≤ markerGap m b - 1 := by
    intro hne
    dsimp [dist, b] at hne ⊢
    by_cases hlt : k₀ < markerPos c
    · simp only [hlt, ↓reduceIte] at hne ⊢
      split_ifs at hne ⊢ with hc0
      · subst hc0
        unfold markerGap nextRun
        have : ¬ (m - 1 + 1 < m) := by omega
        simp only [this, ↓reduceIte]; omega
      · unfold markerGap nextRun
        have hcm : c - 1 + 1 < m := by omega
        simp only [hcm, ↓reduceIte]
        have h1 : blk c = blk (c - 1 + 1) := by congr 1; omega
        have h2 := blk_succ (c - 1)
        have h3 : markerPos c - markerPos (c - 1) = 4 * (c - 1 + 2) + 6 := by
          unfold markerPos sPos; rw [h1, h2]; omega
        have h4 : markerPos (c - 1) < blk c := by
          rw [h1]; exact lt_of_lt_of_le (by unfold markerPos sPos; rw [h2]; omega) le_rfl
        omega
    · simp only [hlt, ↓reduceIte] at hne ⊢
      split_ifs with hcm
      · unfold markerGap nextRun
        simp only [hcm, ↓reduceIte]
        have h2 := blk_succ c
        have h3 : markerPos (c + 1) - markerPos c = 4 * (c + 2) + 6 := by
          unfold markerPos sPos; omega
        omega
      · unfold markerGap nextRun
        simp only [hcm, ↓reduceIte]
        have hceq : c + 1 = m := by omega
        have h2 := blk_succ c
        have h3 : blk m = markerPos c + 5 := by
          rw [← hceq]; unfold markerPos sPos; omega
        omega
  refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
  · by_cases h3 : 3 ≤ p.length
    · have := hdist_strict (hk₀_ne_mp h3); omega
    · unfold markerGap; omega
  · intro heq_len
    have hmg : 6 ≤ markerGap m b := by unfold markerGap; omega
    have h3 : 3 ≤ p.length := by omega
    have hne := hk₀_ne_mp h3
    have hd_le := hdist_strict hne
    have hd_eq : dist = markerGap m b - 1 := by omega
    have hback : (k₀ + dist) % blk m = (markerPos b + markerGap m b) % blk m := by
      rw [markerPos_nextBlock hb, ← hhit]; exact Nat.mod_add_mod k (blk m) dist
    have hadd1 : (k₀ + (markerGap m b - 1)) % blk m =
        (markerPos b + 1 + (markerGap m b - 1)) % blk m := by
      rw [← hd_eq, hback]; congr 1; omega
    have h1 := mod_cancel_add (by omega : 0 < blk m) hadd1
    simpa [k₀, Nat.mod_mod] using h1
  · intro hge_len
    have hmg : 6 ≤ markerGap m b := by unfold markerGap; omega
    have h3 : 3 ≤ p.length := by omega
    have hne := hk₀_ne_mp h3
    have hd_le := hdist_strict hne
    have hback : (k₀ + dist) % blk m = (markerPos b + markerGap m b) % blk m := by
      rw [markerPos_nextBlock hb, ← hhit]; exact Nat.mod_add_mod k (blk m) dist
    by_cases hd1 : dist = markerGap m b - 1
    · left
      have hadd1 : (k₀ + (markerGap m b - 1)) % blk m =
          (markerPos b + 1 + (markerGap m b - 1)) % blk m := by
        rw [← hd1, hback]; congr 1; omega
      simpa [k₀, Nat.mod_mod] using mod_cancel_add (by omega : 0 < blk m) hadd1
    · right
      have hd2 : dist = markerGap m b - 2 := by omega
      have hadd2 : (k₀ + (markerGap m b - 2)) % blk m =
          (markerPos b + 2 + (markerGap m b - 2)) % blk m := by
        rw [← hd2, hback]; congr 1; omega
      simpa [k₀, Nat.mod_mod] using mod_cancel_add (by omega : 0 < blk m) hadd2
  · intro t ht4 ht3
    have h3 : 3 ≤ p.length := by omega
    have hne := hk₀_ne_mp h3
    have hd_le := hdist_strict hne
    have ht_lt_dist : t + 1 < dist := by omega
    refine ⟨nextBlock m b, nextBlock_lt hm, ?_⟩
    have hmod_kt : (k + t) % blk m = (k₀ + t) % blk m := (Nat.mod_add_mod k (blk m) t).symm
    rw [hmod_kt]
    dsimp [dist, b, nextBlock] at hne hd_le ht_lt_dist ⊢
    by_cases hlt : k₀ < markerPos c
    · simp only [hlt, ↓reduceIte] at hne hd_le ht_lt_dist ⊢
      by_cases hc0 : c = 0
      · subst hc0
        have h1 : ¬ (m - 1 + 1 < m) := by omega
        simp only [↓reduceIte, h1] at hne hd_le ht_lt_dist ⊢
        rw [Nat.mod_eq_of_lt (by omega), blk_zero, hs0]; omega
      · simp only [hc0, ↓reduceIte, show c - 1 + 1 = c by omega, hc] at hne hd_le ht_lt_dist ⊢
        have hlt_m : k₀ + t < blk m := by have := markerPos_lt hc; omega
        rw [Nat.mod_eq_of_lt hlt_m]
        unfold markerPos at hlt ht_lt_dist; omega
    · simp only [hlt, ↓reduceIte] at hne hd_le ht_lt_dist ⊢
      split_ifs at hd_le ht_lt_dist ⊢ with hcm
      · have hlt_m : k₀ + t < blk m := by have := markerPos_lt hcm; omega
        rw [Nat.mod_eq_of_lt hlt_m]
        have h2 := blk_succ c
        have h3 : markerPos c + 5 = blk (c + 1) := by unfold markerPos sPos; omega
        have h4 : markerPos (c + 1) = sPos (c + 1) + 1 := rfl
        omega
      · have hceq : c + 1 = m := by omega
        have h2 := blk_succ c
        have h3 : markerPos c + 5 = blk m := by rw [← hceq]; unfold markerPos sPos; omega
        have hge : blk m ≤ k₀ + t := by omega
        have hsub : k₀ + t = blk m + (k₀ + t - blk m) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), blk_zero, hs0]; omega

/-- Same-word piece bound: any common prefix of two distinct rotations of `commWord v m`
(`v ∈ {commU, commUInv}`, `m ≥ 3`) has length at most `8 * m - 6`. -/
lemma commWord_same_piece_le {v : Word 2} (hv : v = commU ∨ v = commUInv)
    {m k₁ k₂ : ℕ} (hm : 3 ≤ m) (hne : k₁ % blk m ≠ k₂ % blk m)
    {p : Word 2} (hp₁ : p <+: rotateWord (commWord v m) k₁)
    (hp₂ : p <+: rotateWord (commWord v m) k₂) :
    p.length ≤ 8 * m - 6 := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  have hpos_m : 10 ≤ blk m := blk_pos (by omega)
  have hW : 0 < (commWord v m).length := by rw [commWord_length hv4]; omega
  by_cases hex : ∃ t : ℕ, hasMarkerAt p t
  · obtain ⟨t, ht⟩ := hex
    have ht_lt : t + 2 < p.length := ht.1
    obtain ⟨b₁, hb₁, hk₁⟩ :=
      (hasMarkerAt_iff_prefix_commWord hv (by omega) hp₁ ht_lt).mp ht
    obtain ⟨b₂, hb₂, hk₂⟩ :=
      (hasMarkerAt_iff_prefix_commWord hv (by omega) hp₂ ht_lt).mp ht
    have hb_ne : b₁ ≠ b₂ := by
      intro hbeq; subst hbeq
      exact hne (mod_cancel_add (by omega) (hk₁.trans hk₂.symm))
    have hback_idx : ∀ (k b d : ℕ), b < m → d ≤ t → d ≤ blk m →
        (k + t) % blk m = markerPos b →
        cycAt (commWord v m) hW (k + (t - d)) =
          cycAt (commWord v m) hW (markerPos b + blk m - d) := by
      intro k b d hb hdt hdm hk
      unfold cycAt
      congr 1
      rw [commWord_length hv4]
      apply mod_cancel_add (c := d) (by omega)
      rw [show k + (t - d) + d = k + t by omega, hk,
        show markerPos b + blk m - d + d = markerPos b + blk m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (markerPos_lt hb)]
    have hfwd_idx : ∀ (k b d : ℕ),
        (k + t) % blk m = markerPos b →
        cycAt (commWord v m) hW (k + (t + d)) =
          cycAt (commWord v m) hW (markerPos b + d) := by
      intro k b d hk
      unfold cycAt
      congr 1
      rw [commWord_length hv4, ← Nat.add_assoc, ← Nat.mod_add_mod (k + t) (blk m) d, hk]
    have hv3_ne_g0 : v[3]'(by omega) ≠ g0 := by
      rcases hv with rfl | rfl <;> simp [commU, commUInv, wordInv, g0, g1, G0, G1]
    have hv0_ne_G1 : v[0]'(by omega) ≠ G1 := by
      rcases hv with rfl | rfl <;> simp [commU, commUInv, wordInv, g0, g1, G0, G1]
    have hleft : t ≤ 4 * (min b₁ b₂ + 1) + 1 := by
      by_contra hgt
      push Not at hgt
      set d := 4 * (min b₁ b₂ + 1) + 2
      have hdm : d ≤ blk m := by
        have h1 : blk (min b₁ b₂ + 1) ≤ blk m := blk_succ_le_of_lt (by omega)
        have h2 := blk_succ (min b₁ b₂)
        dsimp [d]; omega
      have hp_eq : cycAt (commWord v m) hW (k₁ + (t - d)) =
          cycAt (commWord v m) hW (k₂ + (t - d)) := by
        rw [← prefix_rotateWord_getElem hW hp₁ (by omega),
          ← prefix_rotateWord_getElem hW hp₂ (by omega)]
      rw [hback_idx k₁ b₁ d hb₁ (by omega) hdm hk₁,
        hback_idx k₂ b₂ d hb₂ (by omega) hdm hk₂] at hp_eq
      rcases lt_or_gt_of_ne hb_ne with hlt | hgt'
      · have hmin : min b₁ b₂ = b₁ := Nat.min_eq_left (le_of_lt hlt)
        have h1 := (commWord_before_marker hv4 (by omega) hb₁).1
        have h2 := (commWord_before_marker hv4 (by omega) hb₂).2 d (by dsimp [d]; omega)
          (by dsimp [d]; omega)
        have hmod3 : (4 * (b₂ + 1) + 1 - d) % 4 = 3 := by dsimp [d]; omega
        rw [show d = 4 * (b₁ + 1) + 2 by dsimp [d]; rw [hmin]] at hp_eq
        rw [h1] at hp_eq
        rw [show 4 * (b₁ + 1) + 2 = d by dsimp [d]; rw [hmin], h2] at hp_eq
        simp only [hmod3] at hp_eq
        exact hv3_ne_g0 hp_eq.symm
      · have hmin : min b₁ b₂ = b₂ := Nat.min_eq_right (le_of_lt hgt')
        have h1 := (commWord_before_marker hv4 (by omega) hb₂).1
        have h2 := (commWord_before_marker hv4 (by omega) hb₁).2 d (by dsimp [d]; omega)
          (by dsimp [d]; omega)
        have hmod3 : (4 * (b₁ + 1) + 1 - d) % 4 = 3 := by dsimp [d]; omega
        rw [show d = 4 * (b₂ + 1) + 2 by dsimp [d]; rw [hmin]] at hp_eq
        rw [h1] at hp_eq
        rw [show 4 * (b₂ + 1) + 2 = d by dsimp [d]; rw [hmin], h2] at hp_eq
        simp only [hmod3] at hp_eq
        exact hv3_ne_g0 hp_eq
    have hright : p.length - t ≤ 5 + 4 * min (nextRun m b₁) (nextRun m b₂) := by
      by_contra hgt
      push Not at hgt
      set r₁ := nextRun m b₁
      set r₂ := nextRun m b₂
      have hr_ne : r₁ ≠ r₂ := fun h ↦ hb_ne (nextRun_inj hb₁ hb₂ h)
      set d := 5 + 4 * min r₁ r₂
      have hp_eq : cycAt (commWord v m) hW (k₁ + (t + d)) =
          cycAt (commWord v m) hW (k₂ + (t + d)) := by
        rw [← prefix_rotateWord_getElem hW hp₁ (by omega),
          ← prefix_rotateWord_getElem hW hp₂ (by omega)]
      rw [hfwd_idx k₁ b₁ d hk₁, hfwd_idx k₂ b₂ d hk₂] at hp_eq
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt'
      · have hmin : min r₁ r₂ = r₁ := Nat.min_eq_left (le_of_lt hlt)
        have h1 := (commWord_after_marker hv4 (by omega) hb₁).1
        have h2 := (commWord_after_marker hv4 (by omega) hb₂).2 d (by dsimp [d]; omega)
          (by dsimp [d]; omega)
        have hmod0 : (d - 5) % 4 = 0 := by dsimp [d]; omega
        rw [show d = 5 + 4 * r₁ by dsimp [d]; rw [hmin]] at hp_eq
        rw [h1] at hp_eq
        rw [show 5 + 4 * r₁ = d by dsimp [d]; rw [hmin], h2] at hp_eq
        simp only [hmod0] at hp_eq
        exact hv0_ne_G1 hp_eq.symm
      · have hmin : min r₁ r₂ = r₂ := Nat.min_eq_right (le_of_lt hgt')
        have h1 := (commWord_after_marker hv4 (by omega) hb₂).1
        have h2 := (commWord_after_marker hv4 (by omega) hb₁).2 d (by dsimp [d]; omega)
          (by dsimp [d]; omega)
        have hmod0 : (d - 5) % 4 = 0 := by dsimp [d]; omega
        rw [show d = 5 + 4 * r₂ by dsimp [d]; rw [hmin]] at hp_eq
        rw [h1] at hp_eq
        rw [show 5 + 4 * r₂ = d by dsimp [d]; rw [hmin], h2] at hp_eq
        simp only [hmod0] at hp_eq
        exact hv0_ne_G1 hp_eq
    have hsum_le : (min b₁ b₂ + 1) + min (nextRun m b₁) (nextRun m b₂) ≤ 2 * m - 3 := by
      unfold nextRun
      rcases lt_or_gt_of_ne hb_ne with hlt | hgt'
      · split_ifs <;> omega
      · split_ifs <;> omega
    omega
  · push Not at hex
    obtain ⟨b₁, hb₁, hlen₁, heq₁, -, -⟩ := no_marker_gap_bound hv (by omega) hp₁ hex
    obtain ⟨b₂, hb₂, hlen₂, heq₂, -, -⟩ := no_marker_gap_bound hv (by omega) hp₂ hex
    have hgap_le : ∀ b < m, markerGap m b ≤ 4 * m + 6 := fun b _ ↦ by
      unfold markerGap nextRun; split_ifs <;> omega
    by_cases hm4 : 4 ≤ m
    · have := hgap_le b₁ hb₁; omega
    · have hm3 : m = 3 := by omega
      subst hm3
      by_contra hgt
      push Not at hgt
      have hlen19 : 19 ≤ p.length := by omega
      have hb1_eq : b₁ = 1 := by
        have h1 : 18 ≤ markerGap 3 b₁ := by omega
        unfold markerGap nextRun at h1
        interval_cases b₁ <;> simp at h1 ⊢
      have hb2_eq : b₂ = 1 := by
        have h2 : 18 ≤ markerGap 3 b₂ := by omega
        unfold markerGap nextRun at h2
        interval_cases b₂ <;> simp at h2 ⊢
      subst hb1_eq; subst hb2_eq
      have hg18 : markerGap 3 1 = 18 := rfl
      have hplen : p.length = 19 := by omega
      exact hne ((heq₁ hplen).trans (heq₂ hplen).symm)

/-- Cross-word (`commU` vs `commUInv`) piece bound: length at most `8`. -/
lemma commWord_cross_pos_piece_le {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    {p : Word 2} (hp₁ : p <+: rotateWord (commWord commU m) k₁)
    (hp₂ : p <+: rotateWord (commWord commUInv m) k₂) :
    p.length ≤ 8 := by
  have hpos_m : 10 ≤ blk m := blk_pos hm
  have hW₁ : 0 < (commWord commU m).length := by rw [commWord_length commU_length]; omega
  have hW₂ : 0 < (commWord commUInv m).length := by rw [commWord_length commUInv_length]; omega
  by_cases hex : ∃ t : ℕ, hasMarkerAt p t
  · obtain ⟨t, ht⟩ := hex
    have ht_lt : t + 2 < p.length := ht.1
    obtain ⟨b₁, hb₁, hk₁⟩ :=
      (hasMarkerAt_iff_prefix_commWord (Or.inl rfl) hm hp₁ ht_lt).mp ht
    obtain ⟨b₂, hb₂, hk₂⟩ :=
      (hasMarkerAt_iff_prefix_commWord (Or.inr rfl) hm hp₂ ht_lt).mp ht
    have ht_le1 : t ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : cycAt (commWord commU m) hW₁ (k₁ + (t - 2)) =
          cycAt (commWord commU m) hW₁ (markerPos b₁ + blk m - 2) := by
        unfold cycAt; congr 1; rw [commWord_length commU_length]
        apply mod_cancel_add (c := 2) (by omega)
        rw [show k₁ + (t - 2) + 2 = k₁ + t by omega, hk₁,
          show markerPos b₁ + blk m - 2 + 2 = markerPos b₁ + blk m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (markerPos_lt hb₁)]
      have h2 : cycAt (commWord commUInv m) hW₂ (k₂ + (t - 2)) =
          cycAt (commWord commUInv m) hW₂ (markerPos b₂ + blk m - 2) := by
        unfold cycAt; congr 1; rw [commWord_length commUInv_length]
        apply mod_cancel_add (c := 2) (by omega)
        rw [show k₂ + (t - 2) + 2 = k₂ + t by omega, hk₂,
          show markerPos b₂ + blk m - 2 + 2 = markerPos b₂ + blk m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (markerPos_lt hb₂)]
      have heq := (prefix_rotateWord_getElem hW₁ hp₁ (by omega : t - 2 < p.length)).symm.trans
        (prefix_rotateWord_getElem hW₂ hp₂ (by omega))
      rw [h1, h2] at heq
      have c1 := (commWord_before_marker commU_length hm hb₁).2 2 le_rfl (by omega)
      have c2 := (commWord_before_marker commUInv_length hm hb₂).2 2 le_rfl (by omega)
      have hm1 : (4 * (b₁ + 1) + 1 - 2) % 4 = 3 := by omega
      have hm2 : (4 * (b₂ + 1) + 1 - 2) % 4 = 3 := by omega
      rw [c1, c2] at heq
      simp only [hm1, hm2] at heq
      simp [commU, commUInv, wordInv, g0, g1, G0, G1] at heq
    have hrem_le5 : p.length - t ≤ 5 := by
      by_contra hgt
      push Not at hgt
      have h1 : cycAt (commWord commU m) hW₁ (k₁ + (t + 5)) =
          cycAt (commWord commU m) hW₁ (markerPos b₁ + 5) := by
        unfold cycAt; congr 1
        rw [commWord_length commU_length, ← Nat.add_assoc,
          ← Nat.mod_add_mod (k₁ + t) (blk m) 5, hk₁]
      have h2 : cycAt (commWord commUInv m) hW₂ (k₂ + (t + 5)) =
          cycAt (commWord commUInv m) hW₂ (markerPos b₂ + 5) := by
        unfold cycAt; congr 1
        rw [commWord_length commUInv_length, ← Nat.add_assoc,
          ← Nat.mod_add_mod (k₂ + t) (blk m) 5, hk₂]
      have heq := (prefix_rotateWord_getElem hW₁ hp₁ (by omega : t + 5 < p.length)).symm.trans
        (prefix_rotateWord_getElem hW₂ hp₂ (by omega))
      rw [h1, h2] at heq
      have hnr1 : 1 ≤ nextRun m b₁ := by unfold nextRun; split_ifs <;> omega
      have hnr2 : 1 ≤ nextRun m b₂ := by unfold nextRun; split_ifs <;> omega
      have c1 := (commWord_after_marker commU_length hm hb₁).2 5 le_rfl (by omega)
      have c2 := (commWord_after_marker commUInv_length hm hb₂).2 5 le_rfl (by omega)
      rw [c1, c2] at heq
      simp [commU, commUInv, wordInv, g0, g1, G0, G1] at heq
    omega
  · push Not at hex
    by_contra hgt
    push Not at hgt
    obtain ⟨-, -, -, -, -, hrun₁⟩ := no_marker_gap_bound (Or.inl rfl) hm hp₁ hex
    obtain ⟨-, -, -, -, -, hrun₂⟩ := no_marker_gap_bound (Or.inr rfl) hm hp₂ hex
    obtain ⟨c₁, hc₁, h1l4, h1r4⟩ := hrun₁ 4 le_rfl (by omega)
    obtain ⟨c₁', hc₁', h1l5, h1r5⟩ := hrun₁ 5 (by omega) (by omega)
    obtain ⟨c₂, hc₂, h2l4, h2r4⟩ := hrun₂ 4 le_rfl (by omega)
    obtain ⟨c₂', hc₂', h2l5, h2r5⟩ := hrun₂ 5 (by omega) (by omega)
    have hpair₁ : ∃ (r : ℕ) (hr : r < 4),
        p[4]'(by omega) = commU[r]'(by rw [commU_length]; exact hr) ∧
        p[5]'(by omega) = commU[(r + 1) % 4]'(by
          rw [commU_length]; exact Nat.mod_lt _ (by decide)) := by
      have hstep : (k₁ + 5) % blk m = (k₁ + 4) % blk m + 1 := by
        have hlt : (k₁ + 4) % blk m + 1 < blk m := by
          have := sPos_lt_blk_succ c₁
          have := blk_succ_le_of_lt hc₁; omega
        rw [show k₁ + 5 = (k₁ + 4) + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < blk m), Nat.mod_eq_of_lt hlt]
      have hc_eq : c₁' = c₁ := blk_unique h1l5
        (lt_trans h1r5 (by have := sPos_lt_blk_succ c₁'; omega))
        (by omega) (by have := sPos_lt_blk_succ c₁; omega)
      subst c₁'
      set off := (k₁ + 4) % blk m - blk c₁
      refine ⟨off % 4, Nat.mod_lt _ (by decide), ?_, ?_⟩
      · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega)]
        unfold cycAt; simp only [commWord_length commU_length]
        exact commWord_getElem_of_blk_v commU_length hc₁ h1l4 h1r4
      · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega)]
        unfold cycAt; simp only [commWord_length commU_length]
        have h := commWord_getElem_of_blk_v commU_length hc₁ h1l5 h1r5
        have hm' : ((k₁ + 5) % blk m - blk c₁) % 4 = (off % 4 + 1) % 4 := by
          dsimp [off]; rw [hstep]; omega
        simpa [hm'] using h
    have hpair₂ : ∃ (r : ℕ) (hr : r < 4),
        p[4]'(by omega) = commUInv[r]'(by rw [commUInv_length]; exact hr) ∧
        p[5]'(by omega) = commUInv[(r + 1) % 4]'(by
          rw [commUInv_length]; exact Nat.mod_lt _ (by decide)) := by
      have hstep : (k₂ + 5) % blk m = (k₂ + 4) % blk m + 1 := by
        have hlt : (k₂ + 4) % blk m + 1 < blk m := by
          have := sPos_lt_blk_succ c₂
          have := blk_succ_le_of_lt hc₂; omega
        rw [show k₂ + 5 = (k₂ + 4) + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < blk m), Nat.mod_eq_of_lt hlt]
      have hc_eq : c₂' = c₂ := blk_unique h2l5
        (lt_trans h2r5 (by have := sPos_lt_blk_succ c₂'; omega))
        (by omega) (by have := sPos_lt_blk_succ c₂; omega)
      subst c₂'
      set off := (k₂ + 4) % blk m - blk c₂
      refine ⟨off % 4, Nat.mod_lt _ (by decide), ?_, ?_⟩
      · rw [prefix_rotateWord_getElem hW₂ hp₂ (by omega)]
        unfold cycAt; simp only [commWord_length commUInv_length]
        exact commWord_getElem_of_blk_v commUInv_length hc₂ h2l4 h2r4
      · rw [prefix_rotateWord_getElem hW₂ hp₂ (by omega)]
        unfold cycAt; simp only [commWord_length commUInv_length]
        have h := commWord_getElem_of_blk_v commUInv_length hc₂ h2l5 h2r5
        have hm' : ((k₂ + 5) % blk m - blk c₂) % 4 = (off % 4 + 1) % 4 := by
          dsimp [off]; rw [hstep]; omega
        simpa [hm'] using h
    obtain ⟨r₁, hr₁, e10, e11⟩ := hpair₁
    obtain ⟨r₂, hr₂, e20, e21⟩ := hpair₂
    have h0 := e10.symm.trans e20
    have h1 := e11.symm.trans e21
    interval_cases r₁ <;> interval_cases r₂ <;>
      simp [commU, commUInv, wordInv, g0, g1, G0, G1] at h0 h1

/-- Cross-sign (`+` vs `-`) piece bound: any common prefix of a rotation of `commWord v₁ m`
and a rotation of `wordInv (commWord v₂ m)` has length at most `4 * m + 5`. -/
lemma commWord_cross_sign_piece_le {v₁ v₂ : Word 2}
    (hv₁ : v₁ = commU ∨ v₁ = commUInv) (hv₂ : v₂ = commU ∨ v₂ = commUInv)
    {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    {p : Word 2} (hp₁ : p <+: rotateWord (commWord v₁ m) k₁)
    (hp₂ : p <+: rotateWord (wordInv (commWord v₂ m)) k₂) :
    p.length ≤ 4 * m + 5 := by
  have hv14 : v₁.length = 4 := by rcases hv₁ with rfl | rfl <;> rfl
  have hv24 : v₂.length = 4 := by rcases hv₂ with rfl | rfl <;> rfl
  have hpos_m : 10 ≤ blk m := blk_pos hm
  have hW₁ : 0 < (commWord v₁ m).length := by rw [commWord_length hv14]; omega
  have hI₂ : 0 < (wordInv (commWord v₂ m)).length := by
    rw [wordInv_length, commWord_length hv24]; omega
  have hnomark : ∀ t, ¬ hasMarkerAt p t := by
    intro t ⟨ht, h0, h1, h2⟩
    rw [prefix_rotateWord_getElem hI₂ hp₂ (by omega)] at h0
    rw [prefix_rotateWord_getElem hI₂ hp₂ (by omega), ← Nat.add_assoc] at h1
    rw [prefix_rotateWord_getElem hI₂ hp₂ ht, ← Nat.add_assoc] at h2
    exact (wordInv_commWord_no_markers hv₂ hm (k₂ + t)).1 ⟨h0, h1, h2⟩
  have hnobaa : ∀ t (ht : t + 2 < p.length),
      ¬ (p[t]'(by omega) = g1 ∧ p[t + 1]'(by omega) = g0 ∧ p[t + 2]'ht = g0) := by
    intro t ht ⟨h0, h1, h2⟩
    rw [prefix_rotateWord_getElem hI₂ hp₂ (by omega)] at h0
    rw [prefix_rotateWord_getElem hI₂ hp₂ (by omega), ← Nat.add_assoc] at h1
    rw [prefix_rotateWord_getElem hI₂ hp₂ ht, ← Nat.add_assoc] at h2
    exact (wordInv_commWord_no_markers hv₂ hm (k₂ + t)).2 ⟨h0, h1, h2⟩
  obtain ⟨b, hb, -, -, hge_pos, -⟩ := no_marker_gap_bound hv₁ hm hp₁ hnomark
  have hgap_le : markerGap m b ≤ 4 * m + 6 := by
    unfold markerGap nextRun; split_ifs <;> omega
  by_contra hgt
  push Not at hgt
  have hge_gap : markerGap m b ≤ p.length := by omega
  have hmp2_lt : markerPos b + 2 < blk m := by
    have h1 := sPos_lt_blk_succ b
    have h2 := blk_succ_le_of_lt hb
    unfold markerPos; omega
  rcases hge_pos hge_gap with hk1 | hk2
  · have hmod : (k₁ + 1) % blk m = markerPos b + 2 := by
      rw [Nat.add_mod, hk1, Nat.mod_eq_of_lt (by omega : 1 < blk m),
        Nat.mod_eq_of_lt (by omega : markerPos b + 1 < blk m),
        show markerPos b + 1 + 1 = markerPos b + 2 by omega, Nat.mod_eq_of_lt hmp2_lt]
    have hbaa := (commWord_isBaa_iff hv₁ hm (k₁ + 1)).mpr ⟨b, hb, hmod⟩
    refine hnobaa 1 (by omega) ⟨?_, ?_, ?_⟩
    · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega)]; exact hbaa.1
    · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega),
        show k₁ + 2 = (k₁ + 1) + 1 by omega]; exact hbaa.2.1
    · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega),
        show k₁ + 3 = (k₁ + 1) + 2 by omega]; exact hbaa.2.2
  · have hmod : (k₁ + 0) % blk m = markerPos b + 2 := by
      rw [add_zero, hk2, Nat.mod_eq_of_lt hmp2_lt]
    have hbaa := (commWord_isBaa_iff hv₁ hm (k₁ + 0)).mpr ⟨b, hb, hmod⟩
    refine hnobaa 0 (by omega) ⟨?_, ?_, ?_⟩
    · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega)]; exact hbaa.1
    · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega)]; exact hbaa.2.1
    · rw [prefix_rotateWord_getElem hW₁ hp₁ (by omega)]; exact hbaa.2.2

/-! ### Section 4: Full piece bound `8m - 6` and `SatisfiesCPrime` for `commBarrierRels m` -/

private lemma piece_pos_pos_le {v₁ v₂ : Word 2}
    (hv₁ : v₁ = commU ∨ v₁ = commUInv) (hv₂ : v₂ = commU ∨ v₂ = commUInv)
    {m k₁ k₂ : ℕ} (hm : 3 ≤ m)
    (hne : rotateWord (commWord v₁ m) k₁ ≠ rotateWord (commWord v₂ m) k₂)
    {p : Word 2} (hp₁ : p <+: rotateWord (commWord v₁ m) k₁)
    (hp₂ : p <+: rotateWord (commWord v₂ m) k₂) :
    p.length ≤ 8 * m - 6 := by
  rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
  · have hk_ne : k₁ % blk m ≠ k₂ % blk m := by
      intro heq
      apply hne
      rw [← rotateWord_mod, ← rotateWord_mod (commWord commU m) k₂,
        commWord_length commU_length, heq]
    exact commWord_same_piece_le (Or.inl rfl) hm hk_ne hp₁ hp₂
  · have := commWord_cross_pos_piece_le (by omega) hp₁ hp₂; omega
  · have := commWord_cross_pos_piece_le (by omega) hp₂ hp₁; omega
  · have hk_ne : k₁ % blk m ≠ k₂ % blk m := by
      intro heq
      apply hne
      rw [← rotateWord_mod, ← rotateWord_mod (commWord commUInv m) k₂,
        commWord_length commUInv_length, heq]
    exact commWord_same_piece_le (Or.inr rfl) hm hk_ne hp₁ hp₂

/-- Every piece of `commBarrierRels m` (`m ≥ 3`) has length at most `8 * m - 6`. -/
theorem commBarrierRels_piece_le {m : ℕ} (hm : 3 ≤ m) (p : Word 2)
    (hp : IsPiece (commBarrierRels m) p) :
    p.length ≤ 8 * m - 6 := by
  rcases hp with ⟨r₁, hr₁, r₂, hr₂, hne, hp₁, hp₂⟩
  rw [commBarrierRels_eq] at hr₁ hr₂
  rcases hr₁ with ⟨w₁, hw₁, k₁, rfl | rfl⟩ <;>
    rcases hr₂ with ⟨w₂, hw₂, k₂, rfl | rfl⟩
  · have hv₁ : ∃ v₁, (v₁ = commU ∨ v₁ = commUInv) ∧ w₁ = commWord v₁ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rcases hw₁ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    have hv₂ : ∃ v₂, (v₂ = commU ∨ v₂ = commUInv) ∧ w₂ = commWord v₂ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₂
      rcases hw₂ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨v₁, hv₁, rfl⟩ := hv₁
    obtain ⟨v₂, hv₂, rfl⟩ := hv₂
    exact piece_pos_pos_le hv₁ hv₂ hm hne hp₁ hp₂
  · have hv₁ : ∃ v₁, (v₁ = commU ∨ v₁ = commUInv) ∧ w₁ = commWord v₁ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rcases hw₁ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    have hv₂ : ∃ v₂, (v₂ = commU ∨ v₂ = commUInv) ∧ w₂ = commWord v₂ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₂
      rcases hw₂ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨v₁, hv₁, rfl⟩ := hv₁
    obtain ⟨v₂, hv₂, rfl⟩ := hv₂
    have := commWord_cross_sign_piece_le hv₁ hv₂ (by omega) hp₁ hp₂
    omega
  · have hv₁ : ∃ v₁, (v₁ = commU ∨ v₁ = commUInv) ∧ w₁ = commWord v₁ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rcases hw₁ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    have hv₂ : ∃ v₂, (v₂ = commU ∨ v₂ = commUInv) ∧ w₂ = commWord v₂ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₂
      rcases hw₂ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨v₁, hv₁, rfl⟩ := hv₁
    obtain ⟨v₂, hv₂, rfl⟩ := hv₂
    have := commWord_cross_sign_piece_le hv₂ hv₁ (by omega) hp₂ hp₁
    omega
  · have hv₁ : ∃ v₁, (v₁ = commU ∨ v₁ = commUInv) ∧ w₁ = commWord v₁ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rcases hw₁ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    have hv₂ : ∃ v₂, (v₂ = commU ∨ v₂ = commUInv) ∧ w₂ = commWord v₂ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₂
      rcases hw₂ with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨v₁, hv₁, rfl⟩ := hv₁
    obtain ⟨v₂, hv₂, rfl⟩ := hv₂
    have hlen₁ : (rotateWord (wordInv (commWord v₁ m)) k₁).length = blk m := by
      rw [rotateWord_length, wordInv_length,
        commWord_length (by rcases hv₁ with rfl | rfl <;> rfl)]
    have hlen₂ : (rotateWord (wordInv (commWord v₂ m)) k₂).length = blk m := by
      rw [rotateWord_length, wordInv_length,
        commWord_length (by rcases hv₂ with rfl | rfl <;> rfl)]
    let d := blk m - p.length
    have hp₁' : wordInv p <+:
        rotateWord (wordInv (rotateWord (wordInv (commWord v₁ m)) k₁)) d := by
      simpa [d, hlen₁] using prefix_wordInv_rotateWord hp₁
    have hp₂' : wordInv p <+:
        rotateWord (wordInv (rotateWord (wordInv (commWord v₂ m)) k₂)) d := by
      simpa [d, hlen₂] using prefix_wordInv_rotateWord hp₂
    have hrot₁ : rotateWord (wordInv (rotateWord (wordInv (commWord v₁ m)) k₁)) d =
        rotateWord (commWord v₁ m)
          ((wordInv (commWord v₁ m)).length - k₁ % (wordInv (commWord v₁ m)).length + d) := by
      rw [wordInv_rotateWord, wordInv_involutive, rotateWord_rotateWord]
    have hrot₂ : rotateWord (wordInv (rotateWord (wordInv (commWord v₂ m)) k₂)) d =
        rotateWord (commWord v₂ m)
          ((wordInv (commWord v₂ m)).length - k₂ % (wordInv (commWord v₂ m)).length + d) := by
      rw [wordInv_rotateWord, wordInv_involutive, rotateWord_rotateWord]
    have hne' : rotateWord (wordInv (rotateWord (wordInv (commWord v₁ m)) k₁)) d ≠
        rotateWord (wordInv (rotateWord (wordInv (commWord v₂ m)) k₂)) d := by
      intro heq
      have h1 := rotateWord_inj_of_length_eq
        (by rw [wordInv_length, wordInv_length, hlen₁, hlen₂]) d heq
      have h2 := congrArg wordInv h1
      rw [wordInv_involutive, wordInv_involutive] at h2
      exact hne h2
    rw [hrot₁] at hp₁' hne'
    rw [hrot₂] at hp₂' hne'
    have hbound := piece_pos_pos_le hv₁ hv₂ hm hne' hp₁' hp₂'
    rwa [wordInv_length] at hbound

/-- Complete Clause 1 of `commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds`. -/
theorem commBarrierRels_clause1 (m : ℕ) (hm : 3 ≤ m) :
    (∀ r ∈ commBarrierRels m, r.length = 2 * m * (m + 4)) ∧
    NoProperPower (commBarrierRels m) ∧
    (∀ p : Word 2, IsPiece (commBarrierRels m) p → p.length ≤ 8 * m - 6) ∧
    (∀ lam : ℚ, ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) →
      SatisfiesCPrime (commBarrierRels m) lam) ∧
    (20 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 6)) ∧
    (28 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 8)) := by
  have hlen : ∀ r ∈ commBarrierRels m, r.length = 2 * m * (m + 4) := by
    intro r hr
    rw [commBarrierRels_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact commWord_length commU_length m
    · exact commWord_length commUInv_length m
  have hnpp : NoProperPower (commBarrierRels m) := commBarrierRels_noProperPower (by omega)
  have hpiece : ∀ p : Word 2,
      IsPiece (commBarrierRels m) p → p.length ≤ 8 * m - 6 :=
    commBarrierRels_piece_le hm
  have hcprime : ∀ lam : ℚ,
      ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) →
      SatisfiesCPrime (commBarrierRels m) lam := by
    intro lam hlam_lt
    have hlam_pos : 0 < lam := by
      have hnum : (0 : ℚ) < ((8 * m - 6 : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < 8 * m - 6 by omega)
      have hden : (0 : ℚ) < ((2 * m * (m + 4) : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < 2 * m * (m + 4) by nlinarith)
      nlinarith
    refine ⟨hlam_pos, ?_, ?_⟩
    · intro r hr
      rw [commBarrierRels_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨?_, commWord_isCyclicallyReduced (Or.inl rfl) (by omega)⟩
        intro hnil
        have := congrArg List.length hnil
        rw [commWord_length commU_length, List.length_nil] at this
        have := blk_pos (by omega : 1 ≤ m); omega
      · refine ⟨?_, commWord_isCyclicallyReduced (Or.inr rfl) (by omega)⟩
        intro hnil
        have := congrArg List.length hnil
        rw [commWord_length commUInv_length, List.length_nil] at this
        have := blk_pos (by omega : 1 ≤ m); omega
    · intro r hr p hp _
      obtain ⟨r₀, hr₀, hr_len⟩ := symmetrized_length_mem hr
      have hr_eq : r.length = 2 * m * (m + 4) := hr_len.trans (hlen r₀ hr₀)
      have hp_le : (p.length : ℚ) ≤ ((8 * m - 6 : ℕ) : ℚ) := by exact_mod_cast hpiece p hp
      rw [hr_eq]
      linarith
  refine ⟨hlen, hnpp, hpiece, hcprime, ?_, ?_⟩
  · intro hm20
    apply hcprime
    have hsub : 6 * (8 * m - 6) + 36 = 48 * m := by omega
    have hnat : 6 * (8 * m - 6) < 2 * m * (m + 4) := by nlinarith
    have hq : (6 : ℚ) * ((8 * m - 6 : ℕ) : ℚ) < ((2 * m * (m + 4) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith
  · intro hm28
    apply hcprime
    have hsub : 8 * (8 * m - 6) + 48 = 64 * m := by omega
    have hnat : 8 * (8 * m - 6) < 2 * m * (m + 4) := by nlinarith
    have hq : (8 : ℚ) * ((8 * m - 6 : ℕ) : ℚ) < ((2 * m * (m + 4) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith

end SignLaw.Proof
end
