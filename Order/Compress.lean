module

public import Order.Combine

@[expose] public section

namespace Fibres
open Finset Odd
noncomputable section

variable {G H P U : Type} [Group G] [Group H] [Fintype H] [Fintype P] [Nonempty P]

/-- Extract a basis of the displacements. The price for using absolute
values here will be paid by varying the row of the deleted minor. -/
theorem compress [Fintype U] [Nonempty U] (f : U → Vec P)
    (full : ∀ p, ∃ u, size p ≤ dot p (f u)) :
    ∃ (T : Type) (_ : Fintype T) (a : T → U) (K : ℕ),
      Fintype.card T ≤ Fintype.card P ∧
      ∀ p : Vec P, p ≠ 0 → ∃ t, size p < K * |dot p (f (a t))| := by
  let cast (v : Vec P) : P → ℚ := fun i => v i
  let g := cast ∘ f
  obtain ⟨T, a, inj, span, ind⟩ := exists_linearIndependent' ℚ g
  let _ := Fintype.ofInjective a inj
  have small := ind.fintype_card_le_finrank
  rw [Module.finrank_pi] at small
  have ex (u) : ∃ c : T → ℚ, ∑ t, c t • g (a t) = g u := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ (v := g ∘ a)).mp
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c rep using ex
  obtain ⟨w, _, hi⟩ := exists_max_image univ (fun u => ∑ t, |c u t|) univ_nonempty
  obtain ⟨K, gt⟩ := exists_nat_gt (∑ t, |c w t|)
  refine ⟨T, inferInstance, a, K, small, ?_⟩
  intro p np
  obtain ⟨u, hu⟩ := full p
  have pos : (0 : ℚ) < size p := by exact_mod_cast size_pos np
  have kg : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) gt
  have eval (j) : (dot p (f j) : ℚ) = dotProduct (cast p) (g j) := by
    simp [dot, cast, g, dotProduct]
  have re : (dot p (f u) : ℚ) = ∑ t, c u t * (dot p (f (a t)) : ℚ) := by
    simp_rw [eval]
    rw [← rep u, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
  by_contra! low
  have h : (size p : ℚ) ≤ |(dot p (f u) : ℚ)| :=
    le_trans (by exact_mod_cast hu : (size p : ℚ) ≤ (dot p (f u) : ℚ)) (le_abs_self _)
  rw [re] at h
  have bad : (K : ℚ) * size p < (K : ℚ) * size p := calc
    _ ≤ (K : ℚ) * ∑ t, |c u t * (dot p (f (a t)) : ℚ)| :=
      mul_le_mul_of_nonneg_left (h.trans (abs_sum_le_sum_abs _ _)) kg.le
    _ ≤ (∑ t, |c u t|) * (size p : ℚ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply sum_le_sum
      intro t _
      rw [abs_mul, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact_mod_cast low t
    _ < _ := mul_lt_mul_of_pos_right ((hi u (mem_univ u)).trans_lt gt) pos
  exact bad.false

theorem oscillation (f : H → ℤ) (zero : ∑ h, f h = 0) :
    ∃ h, |f 1| ≤ Fintype.card H * f h := by
  obtain ⟨t, _, hi⟩ := exists_max_image univ f univ_nonempty
  have pos : 0 ≤ f t := by
    by_contra! h
    have e := sum_neg (s := univ) (fun a ha => (hi a ha).trans_lt h) univ_nonempty
    omega
  have single : f t - f 1 ≤ ∑ a, (f t - f a) :=
    single_le_sum (f := fun a => f t - f a) (fun a ha => sub_nonneg.mpr (hi a ha)) (mem_univ 1)
  rw [sum_sub_distrib, zero, sub_zero, sum_const, card_univ, nsmul_eq_mul] at single
  have h := hi 1 (mem_univ 1)
  have le : f t ≤ (Fintype.card H : ℤ) * f t :=
    le_mul_of_one_le_left pos (by exact_mod_cast (Fintype.card_pos (α := H)))
  exact ⟨t, abs_le.mpr ⟨by omega, by omega⟩⟩

namespace Chart
variable (C : Chart G H (Vec P))

/-- At most one walk per dimension, even for nonabelian holonomy. -/
theorem rank_bound (zero : ∀ v, ∑ s, C.turn s v = 0)
    (n : ℕ) (pos : 0 < n) (kill : ∀ h : H, h ^ n = 1) :
    ∃ X Y : Finset G, X.Nonempty ∧ Y.Nonempty ∧
      X.card ≤ Fintype.card H * n ^ Fintype.card P ∧
      ∀ a ∈ X, ∀ b ∈ Y, ¬UniqueMul X Y a b := by
  obtain ⟨T, fi, a, K, small, peak⟩ := compress C.focus (C.peak zero)
  let d (t : T) := (a t).2.2
  let v (t : T) := axis (a t).1 (a t).2.1
  let N := K * Fintype.card H
  have nt : (fun _ : P => (1 : ℤ)) ≠ 0 :=
    fun e => one_ne_zero (congrFun e (Classical.arbitrary P))
  obtain ⟨t₀, _⟩ := peak _ nt
  let _ : Nonempty T := ⟨t₀⟩
  have good (p : Vec P) : ∃ u, size p ≤ dot p (C.ray d (fun t => N • v t) u) := by
    by_cases e : p = 0
    · exact ⟨(t₀, 1), by simp [e, dot, size]⟩
    obtain ⟨t, ht⟩ := peak p e
    let f (h : H) := dot p (C.ray d v (t, h))
    have tot : ∑ h, f h = 0 := by
      simp only [f, ray, ← map_sum, sum_sub_distrib]
      have perm : ∑ h, C.turn (d t * h) (v t) = ∑ h, C.turn h (v t) :=
        Equiv.sum_comp (Equiv.mulLeft (d t)) (fun h => C.turn h (v t))
      rw [perm, sub_self, map_zero]
    obtain ⟨h, hh⟩ := oscillation f tot
    have val : f 1 = dot p (C.focus (a t)) := by simp [f, ray, focus, d, v, C.turn_one]
    rw [val] at hh
    refine ⟨(t, h), ht.le.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg K)).trans ?_)⟩
    rw [← mul_assoc, ← Nat.cast_mul]
    change (N : ℤ) * dot p (C.turn h (v t) - C.turn (d t * h) (v t)) ≤
      dot p (C.turn h (N • v t) - C.turn (d t * h) (N • v t))
    rw [C.turn_nat, C.turn_nat, ← smul_sub, map_nsmul, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨X, Y, x, y, b, u⟩ := C.witness d _ m (fun _ => kill _) good
  exact ⟨X, Y, x, y, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos small)), u⟩

end Chart
end

end Fibres
