module

public import Order.HigherRank.Ladder
public import Order.HigherRank.Octagon.Generalization

/-!
# Extended dyadic midpoint ladder `D₃(k)`

Extends `HigherRank.Proof.dyadicLadder k` (`Order.HigherRank.Ladder`) by adjoining `{-3, 3}` to
obtain `dyadicLadder3 k ⊂ [-k, k] ∩ ℤ` for every `k ≥ 3`. Proves that `dyadicLadder3 k` has
cardinality at most `4 * Nat.log 2 k + 5` (`dyadicLadder3_card_le`), contains `[-3, 3] ∩ ℤ`
(`mem_dyadicLadder3_of_abs_le_three`), and covers every interior point `t ≠ ±k` as a symmetric
midpoint `t ± d` (`dyadicLadder3_midpoint`), using `±3 = (±2 + ±4) / 2` when `k ≥ 4`.
-/

@[expose] public section

namespace Collision.HexGen.Proof

open HigherRank.Proof (dyadicLadder dyadicLadderPos)

/-- Extended symmetric dyadic midpoint ladder `D₃(k) = D(k) ∪ {-3, 3} ⊂ ℤ` for `k ≥ 3`. -/
def dyadicLadder3 (k : ℕ) : Finset ℤ :=
  dyadicLadder k ∪ {-3, 3}

/-- Cardinality bound for the extended dyadic ladder: `|D₃(k)| ≤ 4 * Nat.log 2 k + 5`. -/
lemma dyadicLadder3_card_le {k : ℕ} (hk : 3 ≤ k) :
    (dyadicLadder3 k).card ≤ 4 * Nat.log 2 k + 5 := by
  have h1 := HigherRank.Proof.dyadicLadder_card_le (by omega : 2 ≤ k)
  have h2 : ({-3, 3} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have hu := Finset.card_union_le (dyadicLadder k) ({-3, 3} : Finset ℤ)
  change (dyadicLadder k ∪ {-3, 3}).card ≤ 4 * Nat.log 2 k + 5
  omega

/-- Every element `t ∈ D₃(k) \ {-k, k}` (for `k ≥ 3`) has a nonzero step `d : ℤ` with both
`t + d ∈ D₃(k)` and `t - d ∈ D₃(k)`. -/
theorem dyadicLadder3_midpoint {k : ℕ} (hk : 3 ≤ k) {t : ℤ}
    (ht : t ∈ dyadicLadder3 k) (hneq_pos : t ≠ (k : ℤ)) (hneq_neg : t ≠ -(k : ℤ)) :
    ∃ d : ℤ, d ≠ 0 ∧ t + d ∈ dyadicLadder3 k ∧ t - d ∈ dyadicLadder3 k := by
  rcases Finset.mem_union.mp ht with hD | h3
  · rcases HigherRank.Proof.dyadicLadder_midpoint (by omega : 2 ≤ k) hD hneq_pos hneq_neg with
      ⟨d, hd, hp, hm⟩
    exact ⟨d, hd, Finset.mem_union_left _ hp, Finset.mem_union_left _ hm⟩
  · have h3' : t = -3 ∨ t = 3 := by simpa using h3
    have hk4 : 4 ≤ k := by rcases h3' with rfl | rfl <;> omega
    have hr2 : 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk4)
    have h4mem : 4 ∈ dyadicLadderPos k :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by omega), by norm_num⟩))
    have h4pos : (4 : ℤ) ∈ dyadicLadder k := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h4mem)
    have h4neg : (-4 : ℤ) ∈ dyadicLadder k := Finset.mem_union_right _ (Finset.mem_image_of_mem _ h4mem)
    have hcore := HigherRank.Proof.dyadicLadder_contains_core (by omega : 2 ≤ k)
    rcases h3' with rfl | rfl
    · exact ⟨1, one_ne_zero, Finset.mem_union_left _ (by simpa using hcore.1),
        Finset.mem_union_left _ (by simpa using h4neg)⟩
    · exact ⟨1, one_ne_zero, Finset.mem_union_left _ (by simpa using h4pos),
        Finset.mem_union_left _ (by simpa using hcore.2.2.2.2.1)⟩

/-- `D₃(k)` contains every integer in `[-3, 3]` for `k ≥ 3`. -/
lemma mem_dyadicLadder3_of_abs_le_three {k : ℕ} (hk : 3 ≤ k) {t : ℤ}
    (ht : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) :
    t ∈ dyadicLadder3 k := by
  obtain ⟨hm2, hm1, h0, h1, h2, -, -⟩ := HigherRank.Proof.dyadicLadder_contains_core (by omega : 2 ≤ k)
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_union_right _ (by simp)
  · exact Finset.mem_union_left _ hm2
  · exact Finset.mem_union_left _ hm1
  · exact Finset.mem_union_left _ h0
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_left _ h2
  · exact Finset.mem_union_right _ (by simp)

end Collision.HexGen.Proof