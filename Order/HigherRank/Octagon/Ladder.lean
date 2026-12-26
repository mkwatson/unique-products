module

public import Order.HigherRank.Octagon.Generalization
public import Mathlib.Tactic.Ring

/-!
# Extended dyadic midpoint ladder `D₃(k)`

For every integer `k ≥ 3`, constructs an explicit symmetric subset `dyadicLadder3 k ⊂ [-k, k] ∩ ℤ`
of cardinality at most `4 * Nat.log 2 k + 5` containing `{-3, -2, -1, 0, 1, 2, 3, -k, k}` such that
every interior element `t ∈ dyadicLadder3 k \ {-k, k}` is the midpoint of two elements `t ± d` of
`dyadicLadder3 k` for some nonzero integer `d`.
-/

@[expose] public section

namespace Collision.HexGen.Proof

/-- Positive dyadic midpoint ladder for `k : ℕ`: `{0, k}`, powers `2^0, ..., 2^r`, and (when
`2^r < k`) the single odd dyadic midpoint `(2 * (x / 2^(j+1)) + 1) * 2^j` at each level
`0 ≤ j ≤ r - 2` for `x = 2^(r+1) - k`. -/
def dyadicLadderPos (k : ℕ) : Finset ℕ :=
  let r := Nat.log 2 k
  let x := 2 ^ (r + 1) - k
  {0, k} ∪ (Finset.range (r + 1)).image (fun j => 2 ^ j) ∪
    if 2 ^ r = k then ∅
    else (Finset.range (r - 1)).image (fun j => (2 * (x / 2 ^ (j + 1)) + 1) * 2 ^ j)

/-- Symmetric dyadic midpoint ladder `D(k) = D₊(k) ∪ (-D₊(k)) ⊂ ℤ`. -/
def dyadicLadder (k : ℕ) : Finset ℤ :=
  (dyadicLadderPos k).image (fun n : ℕ => (n : ℤ)) ∪
    (dyadicLadderPos k).image (fun n : ℕ => -(n : ℤ))

/-- Extended symmetric dyadic midpoint ladder `D₃(k) = D(k) ∪ {-3, 3} ⊂ ℤ` for `k ≥ 3`. -/
def dyadicLadder3 (k : ℕ) : Finset ℤ :=
  dyadicLadder k ∪ {-3, 3}

private lemma zero_mem_dyadicLadderPos (k : ℕ) : 0 ∈ dyadicLadderPos k := by
  simp [dyadicLadderPos]

private lemma self_mem_dyadicLadderPos (k : ℕ) : k ∈ dyadicLadderPos k := by
  simp [dyadicLadderPos]

private lemma two_pow_mem_dyadicLadderPos {k j : ℕ} (hj : j ≤ Nat.log 2 k) :
    2 ^ j ∈ dyadicLadderPos k := by
  unfold dyadicLadderPos
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

private lemma dyadic_mid_mem_pos {k j : ℕ} (hlt : 2 ^ Nat.log 2 k < k) (hj : j < Nat.log 2 k) :
    (2 * ((2 ^ (Nat.log 2 k + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j ∈ dyadicLadderPos k := by
  by_cases htop : j = Nat.log 2 k - 1
  · subst htop
    have hlt_next : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hxlt : 2 ^ (Nat.log 2 k + 1) - k < 2 ^ Nat.log 2 k := by
      have : 2 ^ (Nat.log 2 k + 1) = 2 ^ Nat.log 2 k + 2 ^ Nat.log 2 k := by
        rw [pow_succ]; omega
      omega
    have hdiv : (2 ^ (Nat.log 2 k + 1) - k) / 2 ^ (Nat.log 2 k - 1 + 1) = 0 := by
      rw [show Nat.log 2 k - 1 + 1 = Nat.log 2 k by omega]
      exact Nat.div_eq_of_lt hxlt
    rw [hdiv]
    simpa using two_pow_mem_dyadicLadderPos (k := k) (j := Nat.log 2 k - 1) (by omega)
  · unfold dyadicLadderPos
    refine Finset.mem_union_right _ ?_
    have hne : 2 ^ Nat.log 2 k ≠ k := Nat.ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

private lemma dyadic_endpoints_mem_pos {k : ℕ} (hlt : 2 ^ Nat.log 2 k < k) :
    let r := Nat.log 2 k
    let x := 2 ^ (r + 1) - k
    ∀ d ≤ r, ((x / 2 ^ (r - d)) * 2 ^ (r - d)) ∈ dyadicLadderPos k ∧
      ((x / 2 ^ (r - d) + 1) * 2 ^ (r - d)) ∈ dyadicLadderPos k := by
  intro r x d hd
  have hlt' : 2 ^ r < k := hlt
  have hlt_next : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hxlt : x < 2 ^ r := by
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
    change 2 ^ (r + 1) - k < 2 ^ r
    omega
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    have hdiv : x / 2 ^ r = 0 := Nat.div_eq_of_lt hxlt
    rw [hdiv]
    refine ⟨?_, ?_⟩
    · simpa using zero_mem_dyadicLadderPos k
    · simpa using two_pow_mem_dyadicLadderPos (k := k) (j := r) le_rfl
  | succ d ih =>
    obtain ⟨ihL, ihR⟩ := ih (by omega)
    set j := r - (d + 1)
    have hj_succ : j + 1 = r - d := by omega
    have hjlt : j < r := by omega
    have hdiv_step : x / 2 ^ (j + 1) = (x / 2 ^ j) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hL_eq : (x / 2 ^ (r - d)) * 2 ^ (r - d) = (2 * ((x / 2 ^ j) / 2)) * 2 ^ j := by
      rw [← hj_succ, hdiv_step, pow_succ]; ring
    have hR_eq : (x / 2 ^ (r - d) + 1) * 2 ^ (r - d) = (2 * ((x / 2 ^ j) / 2) + 2) * 2 ^ j := by
      rw [← hj_succ, hdiv_step, pow_succ]; ring
    have hmid : (2 * ((x / 2 ^ j) / 2) + 1) * 2 ^ j ∈ dyadicLadderPos k := by
      rw [← hdiv_step]
      exact dyadic_mid_mem_pos hlt hjlt
    have hmod := Nat.div_add_mod (x / 2 ^ j) 2
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with heven | hodd
    · have hq : x / 2 ^ j = 2 * ((x / 2 ^ j) / 2) := by omega
      constructor
      · rw [hq, ← hL_eq]; exact ihL
      · rw [hq]; exact hmid
    · have hq : x / 2 ^ j = 2 * ((x / 2 ^ j) / 2) + 1 := by omega
      constructor
      · rw [hq]; exact hmid
      · rw [hq, show 2 * ((x / 2 ^ j) / 2) + 1 + 1 = 2 * ((x / 2 ^ j) / 2) + 2 by omega, ← hR_eq]
        exact ihR

/-- Cardinality bound for the dyadic ladder: `|D(k)| ≤ 4 * Nat.log 2 k + 3`. -/
lemma dyadicLadder_card_le {k : ℕ} (hk : 2 ≤ k) :
    (dyadicLadder k).card ≤ 4 * Nat.log 2 k + 3 := by
  set r := Nat.log 2 k
  have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
  have hpos_card : (dyadicLadderPos k).card ≤ 2 * r + 2 := by
    change ({0, k} ∪ (Finset.range (r + 1)).image (fun j => 2 ^ j) ∪
      if 2 ^ r = k then (∅ : Finset ℕ) else (Finset.range (r - 1)).image
        (fun j => (2 * ((2 ^ (r + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j)).card ≤ 2 * r + 2
    have h1 : ({0, k} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have h2 : ((Finset.range (r + 1)).image (fun j => 2 ^ j)).card ≤ r + 1 :=
      Finset.card_image_le.trans (by simp)
    have h3 : (if 2 ^ r = k then (∅ : Finset ℕ) else (Finset.range (r - 1)).image
        (fun j => (2 * ((2 ^ (r + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j)).card ≤ r - 1 := by
      split_ifs
      · simp
      · exact Finset.card_image_le.trans (by simp)
    have hu1 := Finset.card_union_le
      ({0, k} ∪ (Finset.range (r + 1)).image (fun j => 2 ^ j))
      (if 2 ^ r = k then (∅ : Finset ℕ) else (Finset.range (r - 1)).image
        (fun j => (2 * ((2 ^ (r + 1) - k) / 2 ^ (j + 1)) + 1) * 2 ^ j))
    have hu2 := Finset.card_union_le ({0, k} : Finset ℕ)
      ((Finset.range (r + 1)).image (fun j => 2 ^ j))
    omega
  set P := (dyadicLadderPos k).image (fun n : ℕ => (n : ℤ))
  set N := (dyadicLadderPos k).image (fun n : ℕ => -(n : ℤ))
  have h0P : (0 : ℤ) ∈ P := Finset.mem_image.mpr ⟨0, zero_mem_dyadicLadderPos k, rfl⟩
  have h0N : (0 : ℤ) ∈ N := Finset.mem_image.mpr ⟨0, zero_mem_dyadicLadderPos k, by simp⟩
  have hinter : 1 ≤ (P ∩ N).card := Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h0P, h0N⟩⟩
  have hcu := Finset.card_union_add_card_inter P N
  have hP : P.card ≤ (dyadicLadderPos k).card := Finset.card_image_le
  have hN : N.card ≤ (dyadicLadderPos k).card := Finset.card_image_le
  change (P ∪ N).card ≤ 4 * r + 3
  omega

/-- Cardinality bound for the extended dyadic ladder: `|D₃(k)| ≤ 4 * Nat.log 2 k + 5`. -/
lemma dyadicLadder3_card_le {k : ℕ} (hk : 3 ≤ k) :
    (dyadicLadder3 k).card ≤ 4 * Nat.log 2 k + 5 := by
  have h1 := dyadicLadder_card_le (by omega : 2 ≤ k)
  have h2 : ({-3, 3} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have hu := Finset.card_union_le (dyadicLadder k) ({-3, 3} : Finset ℤ)
  change (dyadicLadder k ∪ {-3, 3}).card ≤ 4 * Nat.log 2 k + 5
  omega

/-- `D(k)` contains `{-2, -1, 0, 1, 2, -k, k}` for every `k ≥ 2`. -/
lemma dyadicLadder_contains_core {k : ℕ} (hk : 2 ≤ k) :
    (-2 : ℤ) ∈ dyadicLadder k ∧ (-1 : ℤ) ∈ dyadicLadder k ∧ (0 : ℤ) ∈ dyadicLadder k ∧
      (1 : ℤ) ∈ dyadicLadder k ∧ (2 : ℤ) ∈ dyadicLadder k ∧
      (-(k : ℤ)) ∈ dyadicLadder k ∧ (k : ℤ) ∈ dyadicLadder k := by
  have hr1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
  have h0 : 0 ∈ dyadicLadderPos k := zero_mem_dyadicLadderPos k
  have h1 : 1 ∈ dyadicLadderPos k := by
    simpa using two_pow_mem_dyadicLadderPos (k := k) (j := 0) (by omega)
  have h2 : 2 ∈ dyadicLadderPos k := by
    simpa using two_pow_mem_dyadicLadderPos (k := k) (j := 1) hr1
  have hk' : k ∈ dyadicLadderPos k := self_mem_dyadicLadderPos k
  have mem_pos : ∀ n ∈ dyadicLadderPos k, (n : ℤ) ∈ dyadicLadder k := fun n hn =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
  have mem_neg : ∀ n ∈ dyadicLadderPos k, -(n : ℤ) ∈ dyadicLadder k := fun n hn =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, mem_neg k hk', mem_pos k hk'⟩
  · simpa using mem_neg 2 h2
  · simpa using mem_neg 1 h1
  · simpa using mem_pos 0 h0
  · simpa using mem_pos 1 h1
  · simpa using mem_pos 2 h2

private lemma dyadicLadder_neg_mem {k : ℕ} {t : ℤ} (ht : t ∈ dyadicLadder k) :
    -t ∈ dyadicLadder k := by
  rcases Finset.mem_union.mp ht with h | h
  · rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
  · rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
    rw [neg_neg]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)

/-- Every element `t ∈ D(k) \ {-k, k}` has a nonzero step `d : ℤ` with both `t + d ∈ D(k)` and
`t - d ∈ D(k)`. -/
theorem dyadicLadder_midpoint {k : ℕ} (hk : 2 ≤ k) {t : ℤ}
    (ht : t ∈ dyadicLadder k) (hneq_pos : t ≠ (k : ℤ)) (hneq_neg : t ≠ -(k : ℤ)) :
    ∃ d : ℤ, d ≠ 0 ∧ t + d ∈ dyadicLadder k ∧ t - d ∈ dyadicLadder k := by
  set r := Nat.log 2 k
  set x := 2 ^ (r + 1) - k
  have hpow_le : 2 ^ r ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hlt_next : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have mem_pos : ∀ n ∈ dyadicLadderPos k, (n : ℤ) ∈ dyadicLadder k := fun n hn =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
  have hpos_step : ∀ n ∈ dyadicLadderPos k, n ≠ k →
      ∃ d : ℤ, d ≠ 0 ∧ (n : ℤ) + d ∈ dyadicLadder k ∧ (n : ℤ) - d ∈ dyadicLadder k := by
    intro n hn hnk
    unfold dyadicLadderPos at hn
    rcases Finset.mem_union.mp hn with hleft | hmid
    · rcases Finset.mem_union.mp hleft with h0k | hpows
      · rcases Finset.mem_insert.mp h0k with rfl | hkmem
        · refine ⟨1, by norm_num, ?_, ?_⟩
          · simpa using (dyadicLadder_contains_core hk).2.2.2.1
          · simpa using (dyadicLadder_contains_core hk).2.1
        · exact absurd (Finset.mem_singleton.mp hkmem) hnk
      · rcases Finset.mem_image.mp hpows with ⟨j, hj, rfl⟩
        have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjlt : j < r
        · refine ⟨(2 ^ j : ℤ), by positivity, ?_, ?_⟩
          · have hmem := mem_pos (2 ^ (j + 1)) (two_pow_mem_dyadicLadderPos (k := k) (by omega))
            have heq : ((2 ^ j : ℕ) : ℤ) + (2 ^ j : ℤ) = ((2 ^ (j + 1) : ℕ) : ℤ) := by
              push_cast [pow_succ]; ring
            rw [heq]
            exact hmem
          · have heq : ((2 ^ j : ℕ) : ℤ) - (2 ^ j : ℤ) = (0 : ℤ) := by push_cast; ring
            rw [heq]
            exact (dyadicLadder_contains_core hk).2.2.1
        · have hjr : j = r := by omega
          subst hjr
          have hpow_lt : 2 ^ r < k := by omega
          have hxmem : x ∈ dyadicLadderPos k := by
            have hend := (dyadic_endpoints_mem_pos hpow_lt r le_rfl).1
            simpa [r, x] using hend
          refine ⟨(k : ℤ) - (2 ^ r : ℤ), ?_, ?_, ?_⟩
          · have : ((2 ^ r : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast hpow_lt
            push_cast at this
            omega
          · have heq : ((2 ^ r : ℕ) : ℤ) + ((k : ℤ) - (2 ^ r : ℤ)) = (k : ℤ) := by
              push_cast; ring
            rw [heq]
            exact (dyadicLadder_contains_core hk).2.2.2.2.2.2
          · have heq : ((2 ^ r : ℕ) : ℤ) - ((k : ℤ) - (2 ^ r : ℤ)) = (x : ℤ) := by
              have hsub : k ≤ 2 ^ (r + 1) := by omega
              have hx_cast : (x : ℤ) = (2 ^ (r + 1) : ℤ) - (k : ℤ) := by
                change ((2 ^ (r + 1) - k : ℕ) : ℤ) = _
                rw [Nat.cast_sub hsub]
                push_cast
                rfl
              rw [hx_cast]
              push_cast [pow_succ]
              ring
            rw [heq]
            exact mem_pos x hxmem
    · split_ifs at hmid with hpow_eq
      · exact absurd hmid (Finset.notMem_empty _)
      · rcases Finset.mem_image.mp hmid with ⟨j, hj, rfl⟩
        have hjlt : j < r - 1 := Finset.mem_range.mp hj
        have hpow_lt : 2 ^ r < k := lt_of_le_of_ne hpow_le hpow_eq
        have hd_le : r - (j + 1) ≤ r := by omega
        have hend := dyadic_endpoints_mem_pos hpow_lt (r - (j + 1)) hd_le
        have hsub : r - (r - (j + 1)) = j + 1 := by omega
        rw [hsub] at hend
        refine ⟨(2 ^ j : ℤ), by positivity, ?_, ?_⟩
        · have heq : (((2 * (x / 2 ^ (j + 1)) + 1) * 2 ^ j : ℕ) : ℤ) + (2 ^ j : ℤ) =
              (((x / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) : ℕ) : ℤ) := by
            push_cast [pow_succ]; ring
          rw [heq]
          exact mem_pos _ hend.2
        · have heq : (((2 * (x / 2 ^ (j + 1)) + 1) * 2 ^ j : ℕ) : ℤ) - (2 ^ j : ℤ) =
              (((x / 2 ^ (j + 1)) * 2 ^ (j + 1) : ℕ) : ℤ) := by
            push_cast [pow_succ]; ring
          rw [heq]
          exact mem_pos _ hend.1
  rcases Finset.mem_union.mp ht with h | h
  · rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
    have hnk : n ≠ k := fun heq => hneq_pos (by exact_mod_cast heq)
    exact hpos_step n hn hnk
  · rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
    have hnk : n ≠ k := fun heq => hneq_neg (by rw [heq])
    rcases hpos_step n hn hnk with ⟨d, hd, hadd, hsub⟩
    refine ⟨d, hd, ?_, ?_⟩
    · have : -(n : ℤ) + d = -((n : ℤ) - d) := by ring
      rw [this]
      exact dyadicLadder_neg_mem hsub
    · have : -(n : ℤ) - d = -((n : ℤ) + d) := by ring
      rw [this]
      exact dyadicLadder_neg_mem hadd

/-- Every element `t ∈ D₃(k) \ {-k, k}` (for `k ≥ 3`) has a nonzero step `d : ℤ` with both
`t + d ∈ D₃(k)` and `t - d ∈ D₃(k)`. -/
theorem dyadicLadder3_midpoint {k : ℕ} (hk : 3 ≤ k) {t : ℤ}
    (ht : t ∈ dyadicLadder3 k) (hneq_pos : t ≠ (k : ℤ)) (hneq_neg : t ≠ -(k : ℤ)) :
    ∃ d : ℤ, d ≠ 0 ∧ t + d ∈ dyadicLadder3 k ∧ t - d ∈ dyadicLadder3 k := by
  rcases Finset.mem_union.mp ht with hD | h3
  · rcases dyadicLadder_midpoint (by omega : 2 ≤ k) hD hneq_pos hneq_neg with ⟨d, hd, hp, hm⟩
    exact ⟨d, hd, Finset.mem_union_left _ hp, Finset.mem_union_left _ hm⟩
  · have h3' : t = -3 ∨ t = 3 := by simpa using h3
    have hk4 : 4 ≤ k := by
      rcases h3' with rfl | rfl <;> omega
    have hr2 : 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk4)
    have h4pos : (4 : ℤ) ∈ dyadicLadder k := by
      have h4 := two_pow_mem_dyadicLadderPos (k := k) (j := 2) hr2
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨4, by simpa using h4, rfl⟩)
    have h4neg : (-4 : ℤ) ∈ dyadicLadder k := dyadicLadder_neg_mem h4pos
    have hcore := dyadicLadder_contains_core (by omega : 2 ≤ k)
    rcases h3' with rfl | rfl
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · exact Finset.mem_union_left _ (by simpa using hcore.1)
      · exact Finset.mem_union_left _ (by simpa using h4neg)
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · exact Finset.mem_union_left _ (by simpa using h4pos)
      · exact Finset.mem_union_left _ (by simpa using hcore.2.2.2.2.1)

/-- `D₃(k)` contains every integer in `[-3, 3]` for `k ≥ 3`. -/
lemma mem_dyadicLadder3_of_abs_le_three {k : ℕ} (hk : 3 ≤ k) {t : ℤ}
    (ht : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) :
    t ∈ dyadicLadder3 k := by
  have hc := dyadicLadder_contains_core (by omega : 2 ≤ k)
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_union_right _ (by simp)
  · exact Finset.mem_union_left _ hc.1
  · exact Finset.mem_union_left _ hc.2.1
  · exact Finset.mem_union_left _ hc.2.2.1
  · exact Finset.mem_union_left _ hc.2.2.2.1
  · exact Finset.mem_union_left _ hc.2.2.2.2.1
  · exact Finset.mem_union_right _ (by simp)

end Collision.HexGen.Proof
