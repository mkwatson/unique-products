module
public import Order.HigherRank.Criterion
public import Mathlib.Tactic.Ring

/-!
# Dyadic midpoint ladder

Constructs for every `k ≥ 2` an explicit symmetric subset `dyadicLadder k ⊂ [-k, k] ∩ ℤ`
of size at most `4 * Nat.log 2 k + 3` (`dyadicLadder_card_le`) containing `{-2, -1, 0, 1, 2, -k, k}`
(`dyadicLadder_contains_core`) in which every interior point `t ≠ ±k` is the midpoint of two other
elements `t ± d` (`dyadicLadder_midpoint`). The positive half consists of `0`, `k`, the powers
`2^0, ..., 2^r` (`r = ⌊log₂ k⌋`), and the binary-search midpoints narrowing down to `2^(r+1) - k`,
so every interior point is bisected by either a power of `2` or the reflection of `2^r` across `k`.
-/

@[expose] public section
namespace HigherRank.Proof

/-- Positive dyadic midpoint ladder for `k : ℕ`: `{0, k}`, powers `2^0, ..., 2^r`, and (when
`2^r < k`) the single odd dyadic midpoint `(2 * (x / 2^(j+1)) + 1) * 2^j` at each level
`0 ≤ j ≤ r - 2` for `x = 2^(r+1) - k`. -/
def dyadicLadderPos (k : ℕ) : Finset ℕ :=
  let r := Nat.log 2 k
  let x := 2 ^ (r + 1) - k
  {0, k} ∪ (Finset.range (r + 1)).image (2 ^ ·) ∪
    if 2 ^ r = k then ∅
    else (Finset.range (r - 1)).image (fun j => (2 * (x / 2 ^ (j + 1)) + 1) * 2 ^ j)

/-- Symmetric dyadic midpoint ladder `D(k) = D₊(k) ∪ (-D₊(k)) ⊂ ℤ`. -/
def dyadicLadder (k : ℕ) : Finset ℤ :=
  (dyadicLadderPos k).image (fun n : ℕ => (n : ℤ)) ∪
    (dyadicLadderPos k).image (fun n : ℕ => -(n : ℤ))

private lemma natCast_mem_dyadicLadder {k n : ℕ} (hn : n ∈ dyadicLadderPos k) :
    (n : ℤ) ∈ dyadicLadder k :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)

private lemma neg_natCast_mem_dyadicLadder {k n : ℕ} (hn : n ∈ dyadicLadderPos k) :
    -(n : ℤ) ∈ dyadicLadder k :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)

private lemma two_pow_mem_dyadicLadderPos {k j : ℕ} (hj : j ≤ Nat.log 2 k) :
    2 ^ j ∈ dyadicLadderPos k :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))

private lemma dyadic_mid_mem_pos {k j : ℕ} (hlt : 2 ^ Nat.log 2 k < k) (hj : j < Nat.log 2 k) :
    (2 * ((2 ^ (Nat.log 2 k + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j ∈ dyadicLadderPos k := by
  by_cases htop : j = Nat.log 2 k - 1
  · subst htop
    have hlt_next : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hxlt : 2 ^ (Nat.log 2 k + 1) - k < 2 ^ Nat.log 2 k := by
      have : 2 ^ (Nat.log 2 k + 1) = 2 ^ Nat.log 2 k + 2 ^ Nat.log 2 k := by rw [pow_succ]; omega
      omega
    rw [show Nat.log 2 k - 1 + 1 = Nat.log 2 k by omega, Nat.div_eq_of_lt hxlt]
    simpa using two_pow_mem_dyadicLadderPos (k := k) (j := Nat.log 2 k - 1) (by omega)
  · refine Finset.mem_union_right _ ?_
    simp only [Nat.ne_of_lt hlt, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

private lemma dyadic_endpoints_mem_pos {k : ℕ} (hlt : 2 ^ Nat.log 2 k < k) :
    let r := Nat.log 2 k
    let x := 2 ^ (r + 1) - k
    ∀ d ≤ r, ((x / 2 ^ (r - d)) * 2 ^ (r - d)) ∈ dyadicLadderPos k ∧
      ((x / 2 ^ (r - d) + 1) * 2 ^ (r - d)) ∈ dyadicLadderPos k := by
  intro r x d hd
  have hlt' : 2 ^ r < k := hlt
  have hxlt : x < 2 ^ r := by
    have hlt_next : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
    change 2 ^ (r + 1) - k < 2 ^ r; omega
  induction d with
  | zero =>
    simp only [Nat.sub_zero, Nat.div_eq_of_lt hxlt, zero_mul, zero_add, one_mul]
    exact ⟨by simp [dyadicLadderPos], two_pow_mem_dyadicLadderPos le_rfl⟩
  | succ d ih =>
    obtain ⟨ihL, ihR⟩ := ih (by omega)
    set j := r - (d + 1)
    have hdiv : x / 2 ^ (r - d) = (x / 2 ^ j) / 2 := by
      rw [show r - d = j + 1 by omega, pow_succ, Nat.div_div_eq_div_mul]
    have hL : (x / 2 ^ (r - d)) * 2 ^ (r - d) = (2 * ((x / 2 ^ j) / 2)) * 2 ^ j := by
      rw [hdiv, show r - d = j + 1 by omega, pow_succ]; ring
    have hR : (x / 2 ^ (r - d) + 1) * 2 ^ (r - d) = (2 * ((x / 2 ^ j) / 2) + 2) * 2 ^ j := by
      rw [hdiv, show r - d = j + 1 by omega, pow_succ]; ring
    have hmid : (2 * ((x / 2 ^ j) / 2) + 1) * 2 ^ j ∈ dyadicLadderPos k := by
      rw [← hdiv, show r - d = j + 1 by omega]
      exact dyadic_mid_mem_pos hlt (by omega)
    have hmod := Nat.div_add_mod (x / 2 ^ j) 2
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with heven | hodd
    · have hq : x / 2 ^ j = 2 * ((x / 2 ^ j) / 2) := by omega
      exact ⟨by rwa [hq, ← hL], by rwa [hq]⟩
    · have hq : x / 2 ^ j = 2 * ((x / 2 ^ j) / 2) + 1 := by omega
      refine ⟨by rwa [hq], ?_⟩
      rw [hq, show 2 * ((x / 2 ^ j) / 2) + 1 + 1 = 2 * ((x / 2 ^ j) / 2) + 2 by omega, ← hR]
      exact ihR

/-- Cardinality bound for the dyadic ladder: `|D(k)| ≤ 4 * Nat.log 2 k + 3`. -/
lemma dyadicLadder_card_le {k : ℕ} (hk : 2 ≤ k) :
    (dyadicLadder k).card ≤ 4 * Nat.log 2 k + 3 := by
  set r := Nat.log 2 k
  have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
  have hpos_card : (dyadicLadderPos k).card ≤ 2 * r + 2 := by
    have h1 : ({0, k} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have h2 : ((Finset.range (r + 1)).image (2 ^ ·)).card ≤ r + 1 :=
      Finset.card_image_le.trans (by simp)
    have h3 : (if 2 ^ r = k then (∅ : Finset ℕ) else (Finset.range (r - 1)).image
        (fun j => (2 * ((2 ^ (r + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j)).card ≤ r - 1 := by
      split_ifs
      · simp
      · exact Finset.card_image_le.trans (by simp)
    calc (dyadicLadderPos k).card
        ≤ ({0, k} ∪ (Finset.range (r + 1)).image (2 ^ ·)).card +
            (if 2 ^ r = k then (∅ : Finset ℕ) else (Finset.range (r - 1)).image
              (fun j => (2 * ((2 ^ (r + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j)).card :=
          Finset.card_union_le _ _
      _ ≤ ({0, k} : Finset ℕ).card + ((Finset.range (r + 1)).image (2 ^ ·)).card + (r - 1) :=
          Nat.add_le_add (Finset.card_union_le _ _) h3
      _ ≤ 2 * r + 2 := by omega
  set P := (dyadicLadderPos k).image (fun n : ℕ => (n : ℤ))
  set N := (dyadicLadderPos k).image (fun n : ℕ => -(n : ℤ))
  have h0 : 0 ∈ dyadicLadderPos k := by simp [dyadicLadderPos]
  have hinter : 1 ≤ (P ∩ N).card := Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨0, h0, rfl⟩, Finset.mem_image.mpr ⟨0, h0, by simp⟩⟩⟩
  have hcu := Finset.card_union_add_card_inter P N
  have hP : P.card ≤ (dyadicLadderPos k).card := Finset.card_image_le
  have hN : N.card ≤ (dyadicLadderPos k).card := Finset.card_image_le
  show (P ∪ N).card ≤ 4 * r + 3
  omega

/-- `D(k)` contains `{-2, -1, 0, 1, 2, -k, k}` for every `k ≥ 2`. -/
lemma dyadicLadder_contains_core {k : ℕ} (hk : 2 ≤ k) :
    (-2 : ℤ) ∈ dyadicLadder k ∧ (-1 : ℤ) ∈ dyadicLadder k ∧ (0 : ℤ) ∈ dyadicLadder k ∧
      (1 : ℤ) ∈ dyadicLadder k ∧ (2 : ℤ) ∈ dyadicLadder k ∧
      (-(k : ℤ)) ∈ dyadicLadder k ∧ (k : ℤ) ∈ dyadicLadder k := by
  have hr1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
  have h0 : 0 ∈ dyadicLadderPos k := by simp [dyadicLadderPos]
  have h1 : 1 ∈ dyadicLadderPos k := by simpa using two_pow_mem_dyadicLadderPos (k := k) (j := 0) (by omega)
  have h2 : 2 ∈ dyadicLadderPos k := by simpa using two_pow_mem_dyadicLadderPos (k := k) (j := 1) hr1
  have hk' : k ∈ dyadicLadderPos k := by simp [dyadicLadderPos]
  exact ⟨by simpa using neg_natCast_mem_dyadicLadder h2,
    by simpa using neg_natCast_mem_dyadicLadder h1,
    by simpa using natCast_mem_dyadicLadder h0,
    by simpa using natCast_mem_dyadicLadder h1,
    by simpa using natCast_mem_dyadicLadder h2,
    neg_natCast_mem_dyadicLadder hk', natCast_mem_dyadicLadder hk'⟩

private lemma dyadicLadder_neg_mem {k : ℕ} {t : ℤ} (ht : t ∈ dyadicLadder k) :
    -t ∈ dyadicLadder k := by
  rcases Finset.mem_union.mp ht with h | h <;> rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
  · exact neg_natCast_mem_dyadicLadder hn
  · simpa using natCast_mem_dyadicLadder hn

/-- **Dyadic Midpoint Ladder.** Every element `t ∈ D(k) \ {-k, k}` has a nonzero step
`d : ℤ` with both `t + d ∈ D(k)` and `t - d ∈ D(k)`. -/
theorem dyadicLadder_midpoint {k : ℕ} (hk : 2 ≤ k) {t : ℤ}
    (ht : t ∈ dyadicLadder k) (hneq_pos : t ≠ (k : ℤ)) (hneq_neg : t ≠ -(k : ℤ)) :
    ∃ d : ℤ, d ≠ 0 ∧ t + d ∈ dyadicLadder k ∧ t - d ∈ dyadicLadder k := by
  set r := Nat.log 2 k
  set x := 2 ^ (r + 1) - k
  have hpow_le : 2 ^ r ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hlt_next : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hcore := dyadicLadder_contains_core hk
  have hpos_step : ∀ n ∈ dyadicLadderPos k, n ≠ k →
      ∃ d : ℤ, d ≠ 0 ∧ (n : ℤ) + d ∈ dyadicLadder k ∧ (n : ℤ) - d ∈ dyadicLadder k := by
    intro n hn hnk
    unfold dyadicLadderPos at hn
    rcases Finset.mem_union.mp hn with hleft | hmid
    · rcases Finset.mem_union.mp hleft with h0k | hpows
      · rcases Finset.mem_insert.mp h0k with rfl | hkmem
        · exact ⟨1, one_ne_zero, by simpa using hcore.2.2.2.1, by simpa using hcore.2.1⟩
        · exact absurd (Finset.mem_singleton.mp hkmem) hnk
      · rcases Finset.mem_image.mp hpows with ⟨j, hj, rfl⟩
        have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjlt : j < r
        · refine ⟨(2 ^ j : ℤ), by positivity, ?_, ?_⟩
          · convert natCast_mem_dyadicLadder (two_pow_mem_dyadicLadderPos (k := k) (j := j + 1)
              (by omega)) using 1; push_cast [pow_succ]; ring
          · convert hcore.2.2.1 using 1; push_cast; ring
        · have hjr : j = r := by omega
          subst hjr
          have hpow_lt : 2 ^ r < k := by omega
          have hxmem : x ∈ dyadicLadderPos k := by
            simpa [r, x] using (dyadic_endpoints_mem_pos hpow_lt r le_rfl).1
          refine ⟨(k : ℤ) - (2 ^ r : ℤ), ?_, ?_, ?_⟩
          · have : (2 ^ r : ℤ) < k := by exact_mod_cast hpow_lt
            omega
          · convert hcore.2.2.2.2.2.2 using 1; push_cast; ring
          · convert natCast_mem_dyadicLadder hxmem using 1
            have hx_cast : (x : ℤ) = (2 ^ (r + 1) : ℤ) - k := by
              change ((2 ^ (r + 1) - k : ℕ) : ℤ) = _
              rw [Nat.cast_sub (by omega)]; push_cast; rfl
            rw [hx_cast]; push_cast [pow_succ]; ring
    · split_ifs at hmid with hpow_eq
      · exact absurd hmid (Finset.notMem_empty _)
      · rcases Finset.mem_image.mp hmid with ⟨j, hj, rfl⟩
        have hjlt : j < r - 1 := Finset.mem_range.mp hj
        have hend := dyadic_endpoints_mem_pos (lt_of_le_of_ne hpow_le hpow_eq) (r - (j + 1)) (by omega)
        rw [show r - (r - (j + 1)) = j + 1 by omega] at hend
        refine ⟨(2 ^ j : ℤ), by positivity, ?_, ?_⟩
        · convert natCast_mem_dyadicLadder hend.2 using 1; push_cast [pow_succ]; ring
        · convert natCast_mem_dyadicLadder hend.1 using 1; push_cast [pow_succ]; ring
  rcases Finset.mem_union.mp ht with h | h <;> rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
  · exact hpos_step n hn (fun heq => hneq_pos (by exact_mod_cast heq))
  · rcases hpos_step n hn (fun heq => hneq_neg (by rw [heq])) with ⟨d, hd, hadd, hsub⟩
    exact ⟨d, hd, by convert dyadicLadder_neg_mem hsub using 1; ring,
      by convert dyadicLadder_neg_mem hadd using 1; ring⟩

end HigherRank.Proof
end