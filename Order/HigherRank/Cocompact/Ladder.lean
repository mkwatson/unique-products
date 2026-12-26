module

public import Order.HigherRank.Ladder
public import Mathlib.Data.Nat.Log

/-!
# Dyadic midpoint ladders for positive lengths

Extends the symmetric dyadic midpoint ladder `HigherRank.Proof.dyadicLadder k ⊂ ℤ` from `k ≥ 2` to
every `k ≥ 1`, proving that it contains `{-1, 0, 1, -k, k}`, has at most `4 * Nat.log 2 k + 2`
nonzero elements, and covers every interior point `t ≠ ±k` as a symmetric midpoint `t ± d`. The
case `k = 1` reduces to the three-element ladder `{-1, 0, 1}`, and every `k ≥ 2` delegates directly
to `Order.HigherRank.Ladder`.
-/

@[expose] public section

open HigherRank.Proof (dyadicLadder)

namespace Collision.Cocompact.Proof

private lemma dyadicLadder_one : dyadicLadder 1 = {-1, 0, 1} := by decide

/-- Cardinality bound for the symmetric dyadic ladder:
`|dyadicLadder k| ≤ 4 * Nat.log 2 k + 3` for every `k ≥ 1`. -/
lemma card_dyadicLadder_le {k : ℕ} (hk : 1 ≤ k) :
    (dyadicLadder k).card ≤ 4 * Nat.log 2 k + 3 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [dyadicLadder_one]; decide
  · exact HigherRank.Proof.dyadicLadder_card_le hgt

/-- `dyadicLadder k` contains `{-1, 0, 1, -k, k}` for every `k ≥ 1`. -/
lemma core_mem_dyadicLadder {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ∈ dyadicLadder k ∧ (0 : ℤ) ∈ dyadicLadder k ∧ (1 : ℤ) ∈ dyadicLadder k ∧
      (-(k : ℤ)) ∈ dyadicLadder k ∧ (k : ℤ) ∈ dyadicLadder k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [dyadicLadder_one]; decide
  · obtain ⟨_, hm1, h0, h1, _, hmk, hk'⟩ := HigherRank.Proof.dyadicLadder_contains_core hgt
    exact ⟨hm1, h0, h1, hmk, hk'⟩

/-- Deleting `0` from `dyadicLadder k` leaves at most `4 * Nat.log 2 k + 2` elements for `k ≥ 1`. -/
lemma card_erase_zero_dyadicLadder_le {k : ℕ} (hk : 1 ≤ k) :
    ((dyadicLadder k).erase 0).card ≤ 4 * Nat.log 2 k + 2 := by
  have h0 : (0 : ℤ) ∈ dyadicLadder k := (core_mem_dyadicLadder hk).2.1
  have hcard := card_dyadicLadder_le hk
  rw [Finset.card_erase_of_mem h0]
  omega

/-- Every interior element `t ∈ dyadicLadder k \ {-k, k}` (`k ≥ 1`) is the midpoint of two elements
`t ± d` of `dyadicLadder k` for some `d ≠ 0`. -/
theorem exists_midpoint_dyadicLadder {k : ℕ} (hk : 1 ≤ k) {t : ℤ}
    (ht : t ∈ dyadicLadder k) (hpos : t ≠ (k : ℤ)) (hneg : t ≠ -(k : ℤ)) :
    ∃ d : ℤ, d ≠ 0 ∧ t + d ∈ dyadicLadder k ∧ t - d ∈ dyadicLadder k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [dyadicLadder_one] at ht ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact absurd rfl hneg
    · exact ⟨1, one_ne_zero, by decide, by decide⟩
    · exact absurd rfl hpos
  · exact HigherRank.Proof.dyadicLadder_midpoint hgt ht hpos hneg

end Collision.Cocompact.Proof
