/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Barriers.LatticeUtil
public import Order.Linear.Z2FreeZ.Barriers.Statement

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full flag variety `ℱ(ℝ³)` Bruhat-wall and Schubert-circle barrier (Theorem 6)

Proves **Theorem 6 (`sl3_int_flag_bruhat_wall_and_schubert_barrier`)**:
1. Every open neighborhood of any generic homogeneous flag `f₀ = (u, α)` (all coordinates of
   `P⁻¹ *ᵥ u` and `Pᵀ *ᵥ α` nonzero) has `(Δ⁺ \ {1}) · (U ∩ FlagHomog)` intersecting both the line
   Bruhat wall `{α ⬝ᵥ w = 0}` and the plane Bruhat wall `{η ⬝ᵥ u = 0}`.
2. For any loxodromic `B ∈ SL₃(ℝ)` with generic eigenframe `Q` relative to `P`, any disjoint open
   `(ℝˣ × ℝˣ)`-invariant ping-pong pair `(U_Δ, U_B)` meeting `FlagHomog` has `closure U_B`
   containing the entire Schubert circles of both `P_B⁺` and `P_B⁻`.

Note: this geometric barrier is closely related to Dey–Hurtado's minimality of Zariski-dense
subgroups containing `ℤ²` on the Furstenberg boundary (IMRN 2025, `arXiv:2405.10209`, Thm 1.4 / 5.1).
-/

@[expose] public section

namespace Z2Z2.FlagBarrier

open Matrix Z2Z Z2Z2 Z2Z2.LatticeUtil

/-! ### Core Bruhat-wall hit lemma in diagonalized coordinates -/

/-- If `V ⊆ ℝ³ × ℝ³` is open and contains `(x₀, c₀)` with `c₀ ⬝ᵥ x₀ = 0`, `x₀` all nonzero,
and `ℓ : Fin 3 → ℝ` satisfies `ℓ i * x₀ i > 0` and `ℓ j * x₀ j < 0` for some `i ≠ j`, then there
exist `δ ∈ Δ⁺ \ {1}` and `(y, ξ) ∈ V` with `y ≠ 0`, `ξ ≠ 0`, `ξ ⬝ᵥ y = 0`, and
`ℓ ⬝ᵥ (diag(d(δ)) *ᵥ y) = 0`. -/
private lemma exists_flag_wall_hit_diag
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {V : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))} (hV_open : IsOpen V)
    {x₀ c₀ ℓ : Fin 3 → ℝ} (hmem : (x₀, c₀) ∈ V)
    (hdot : dotProduct c₀ x₀ = 0) (hc₀_ne : c₀ ≠ 0)
    (hx₀_ne : ∀ m : Fin 3, x₀ m ≠ 0)
    {i j : Fin 3} (hij : i ≠ j)
    (hpos : 0 < ℓ i * x₀ i) (hneg : ℓ j * x₀ j < 0) :
    ∃ δ ∈ squaresOf Δ, δ ≠ 1 ∧ ∃ y ξ : Fin 3 → ℝ,
      (y, ξ) ∈ V ∧ y ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ y = 0 ∧
      dotProduct ℓ ((Matrix.diagonal (diagVal P δ)).mulVec y) = 0 := by
  have hℓi_ne : ℓ i ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; linarith
  -- Third index `k` distinct from `i` and `j`.
  obtain ⟨k, hki, hkj, hsum3⟩ :
      ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ f : Fin 3 → ℝ, ∑ m : Fin 3, f m = f i + f j + f k := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    · exact (hij rfl).elim
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact (hij rfl).elim
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact (hij rfl).elim
  -- Extract open product neighborhood `ball x₀ r ×ˢ ball c₀ r ⊆ V`.
  rw [isOpen_prod_iff] at hV_open
  obtain ⟨Vx, Vc, hVx_open, hVc_open, hx₀Vx, hc₀Vc, hprod_sub⟩ := hV_open x₀ c₀ hmem
  obtain ⟨rx, hrx_pos, hballx⟩ := Metric.isOpen_iff.mp hVx_open x₀ hx₀Vx
  obtain ⟨rc, hrc_pos, hballc⟩ := Metric.isOpen_iff.mp hVc_open c₀ hc₀Vc
  -- Choose `r > 0` small enough that `|y_i - x₀ i| < r` implies:
  -- (1) `y ∈ ball x₀ rx`, (2) `|y_i| ≥ |x₀ i| / 2 > 0`, and
  -- (3) `|c₀ i * x₀ i / y_i - c₀ i| < rc` (so `ξ ∈ ball c₀ rc`).
  set r : ℝ := min rx (min (|x₀ i| / 2) ((rc * |x₀ i|) / (2 * (|c₀ i| + 1))))
  have hr_pos : 0 < r :=
    lt_min hrx_pos (lt_min (by positivity [abs_pos.mpr (hx₀_ne i)])
      (div_pos (mul_pos hrc_pos (abs_pos.mpr (hx₀_ne i))) (by positivity)))
  set R : ℝ := -(ℓ j * x₀ j) / (ℓ i * x₀ i)
  have hR_pos : 0 < R := div_pos (by linarith) hpos
  set ε_R : ℝ := min (R / 2) ((R * r) / (4 * |x₀ i|))
  have hεR_pos : 0 < ε_R := lt_min (by positivity)
    (div_pos (by positivity) (by positivity [abs_pos.mpr (hx₀_ne i)]))
  set M_k : ℝ := |ℓ k * x₀ k| + 1
  have hMk_pos : 0 < M_k := by positivity
  set η_k : ℝ := (r * |ℓ i| * (R / 2)) / (2 * M_k)
  have hηk_pos : 0 < η_k := div_pos (by positivity [abs_pos.mpr hℓi_ne]) (by positivity)
  obtain ⟨δ, hδ_sq, hδ1, hratio_ij, hratio_kj⟩ :=
    exists_sq_ratio_near_and_small Δ hΔ hnotunip P hdiag hij hki.symm hkj.symm hR_pos hεR_pos hηk_pos
  rcases hδ_sq with ⟨γ, hγΔ, rfl⟩
  have hd_pos : ∀ m : Fin 3, 0 < diagVal P (γ ^ 2) m := fun m => diagVal_sq_pos P hdiag hγΔ m
  set ρij : ℝ := diagVal P (γ ^ 2) i / diagVal P (γ ^ 2) j
  set ρkj : ℝ := diagVal P (γ ^ 2) k / diagVal P (γ ^ 2) j
  have hρij_ge : R / 2 < ρij := by
    have h1 : |ρij - R| < R / 2 := lt_of_lt_of_le hratio_ij (min_le_left _ _)
    have := (abs_lt.mp h1).1; linarith
  have hρij_pos : 0 < ρij := by linarith
  have hρkj_pos : 0 < ρkj := div_pos (hd_pos k) (hd_pos j)
  set y_i : ℝ := (-(ℓ j * x₀ j) - (ℓ k * x₀ k) * ρkj) / (ℓ i * ρij)
  have hyi_dist : |y_i - x₀ i| < r := by
    have hnum_id : y_i - x₀ i =
        ((-(ℓ j * x₀ j) - (ℓ i * x₀ i) * ρij) - (ℓ k * x₀ k) * ρkj) / (ℓ i * ρij) := by
      dsimp only [y_i]; field_simp [hℓi_ne, hρij_pos.ne']; ring
    have hR_mul : -(ℓ j * x₀ j) = (ℓ i * x₀ i) * R := by
      dsimp only [R]; field_simp [hℓi_ne, hx₀_ne i]
    have hsplit : y_i - x₀ i = (x₀ i * (R - ρij)) / ρij - ((ℓ k * x₀ k) * ρkj) / (ℓ i * ρij) := by
      rw [hnum_id, hR_mul]; field_simp [hℓi_ne, hρij_pos.ne']
    rw [hsplit]
    have hterm1 : |(x₀ i * (R - ρij)) / ρij| < r / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hρij_pos, abs_sub_comm]
      have h1 : |ρij - R| < (R * r) / (4 * |x₀ i|) := lt_of_lt_of_le hratio_ij (min_le_right _ _)
      have hnum : |x₀ i| * |ρij - R| < (R * r) / 4 := by
        have := mul_lt_mul_of_pos_left h1 (abs_pos.mpr (hx₀_ne i))
        have hcalc : |x₀ i| * ((R * r) / (4 * |x₀ i|)) = (R * r) / 4 := by
          field_simp [abs_ne_zero.mpr (hx₀_ne i)]
        linarith
      rw [div_lt_iff₀ hρij_pos]; nlinarith
    have hterm2 : |((ℓ k * x₀ k) * ρkj) / (ℓ i * ρij)| < r / 2 := by
      rw [abs_div, abs_mul (ℓ k * x₀ k) ρkj, abs_mul (ℓ i) ρij,
        abs_of_pos hρkj_pos, abs_of_pos hρij_pos]
      have h1 : |ℓ k * x₀ k| * ρkj < M_k * η_k := by
        calc |ℓ k * x₀ k| * ρkj ≤ M_k * ρkj := by
              apply mul_le_mul_of_nonneg_right _ hρkj_pos.le; dsimp only [M_k]; linarith
          _ < M_k * η_k := mul_lt_mul_of_pos_left hratio_kj hMk_pos
      have hcalc : M_k * η_k = (r / 2) * (|ℓ i| * (R / 2)) := by
        dsimp only [η_k]; field_simp [hMk_pos.ne']
      have hden : |ℓ i| * (R / 2) < |ℓ i| * ρij :=
        mul_lt_mul_of_pos_left hρij_ge (abs_pos.mpr hℓi_ne)
      rw [div_lt_iff₀ (mul_pos (abs_pos.mpr hℓi_ne) hρij_pos)]; nlinarith
    calc |(x₀ i * (R - ρij)) / ρij - ((ℓ k * x₀ k) * ρkj) / (ℓ i * ρij)|
        ≤ |(x₀ i * (R - ρij)) / ρij| + |((ℓ k * x₀ k) * ρkj) / (ℓ i * ρij)| := abs_sub _ _
      _ < r / 2 + r / 2 := add_lt_add hterm1 hterm2
      _ = r := by ring
  have hyi_abs_ge : |x₀ i| / 2 < |y_i| := by
    have h1 : |y_i - x₀ i| < |x₀ i| / 2 :=
      lt_of_lt_of_le hyi_dist ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |x₀ i| - |y_i| ≤ |x₀ i - y_i| := abs_sub_abs_le_abs_sub (x₀ i) y_i
    rw [abs_sub_comm] at h2; linarith
  have hyi_ne : y_i ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hyi_abs_ge; linarith [abs_pos.mpr (hx₀_ne i)]
  let y : Fin 3 → ℝ := Function.update x₀ i y_i
  let ξ_i : ℝ := c₀ i * x₀ i / y_i
  let ξ : Fin 3 → ℝ := Function.update c₀ i ξ_i
  have hyVx : y ∈ Vx := by
    apply hballx
    rw [Metric.mem_ball, dist_pi_lt_iff hrx_pos]
    intro m
    by_cases hm : m = i
    · subst hm
      simpa [y, Real.dist_eq] using lt_of_lt_of_le hyi_dist (min_le_left _ _)
    · simp [y, hm, hrx_pos]
  have hξVc : ξ ∈ Vc := by
    apply hballc
    rw [Metric.mem_ball, dist_pi_lt_iff hrc_pos]
    intro m
    by_cases hm : m = i
    · rw [hm]
      simp only [ξ, Function.update_self, Real.dist_eq]
      have hdiff : ξ_i - c₀ i = c₀ i * (x₀ i - y_i) / y_i := by
        dsimp only [ξ_i]; field_simp [hyi_ne]
      rw [hdiff, abs_div, abs_mul, abs_sub_comm]
      have h1 : |y_i - x₀ i| < (rc * |x₀ i|) / (2 * (|c₀ i| + 1)) :=
        lt_of_lt_of_le hyi_dist ((min_le_right _ _).trans (min_le_right _ _))
      have hnum : |c₀ i| * |y_i - x₀ i| < rc * (|x₀ i| / 2) := by
        have h2 : |c₀ i| * |y_i - x₀ i| < (|c₀ i| + 1) * ((rc * |x₀ i|) / (2 * (|c₀ i| + 1))) := by
          calc |c₀ i| * |y_i - x₀ i|
              ≤ (|c₀ i| + 1) * |y_i - x₀ i| := by
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); linarith
            _ < (|c₀ i| + 1) * ((rc * |x₀ i|) / (2 * (|c₀ i| + 1))) :=
                mul_lt_mul_of_pos_left h1 (by positivity)
        have hcalc : (|c₀ i| + 1) * ((rc * |x₀ i|) / (2 * (|c₀ i| + 1))) = rc * (|x₀ i| / 2) := by
          field_simp [show |c₀ i| + 1 ≠ 0 by positivity]
        linarith
      rw [div_lt_iff₀ (abs_pos.mpr hyi_ne)]
      nlinarith
    · simp [ξ, hm, hrc_pos]
  refine ⟨γ ^ 2, ⟨γ, hγΔ, rfl⟩, hδ1, y, ξ, hprod_sub ⟨hyVx, hξVc⟩, ?_, ?_, ?_, ?_⟩
  · intro hy0
    have := congrFun hy0 j
    simp only [y, Function.update_of_ne hij.symm, Pi.zero_apply] at this
    exact hx₀_ne j this
  · intro hξ0
    apply hc₀_ne
    ext m
    have hm := congrFun hξ0 m
    by_cases hmi : m = i
    · rw [hmi] at hm ⊢
      simp only [ξ, Function.update_self, Pi.zero_apply, ξ_i, div_eq_zero_iff] at hm
      exact (mul_eq_zero.mp (hm.resolve_right hyi_ne)).resolve_right (hx₀_ne i)
    · simpa [ξ, hmi] using hm
  · rw [dotProduct, hsum3]
    simp only [y, ξ, Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne hki]
    have hmul : ξ_i * y_i = c₀ i * x₀ i := by dsimp only [ξ_i]; field_simp [hyi_ne]
    rw [hmul]
    simpa [dotProduct, hsum3] using hdot
  · rw [dotProduct, hsum3]
    simp only [Matrix.mulVec_diagonal, y, Function.update_self, Function.update_of_ne hij.symm,
      Function.update_of_ne hki]
    have hdj_ne : diagVal P (γ ^ 2) j ≠ 0 := (hd_pos j).ne'
    have hdi_eq : diagVal P (γ ^ 2) i = ρij * diagVal P (γ ^ 2) j := by
      dsimp only [ρij]; field_simp [hdj_ne]
    have hdk_eq : diagVal P (γ ^ 2) k = ρkj * diagVal P (γ ^ 2) j := by
      dsimp only [ρkj]; field_simp [hdj_ne]
    rw [hdi_eq, hdk_eq]
    dsimp only [y_i]
    field_simp [hℓi_ne, hρij_pos.ne']
    ring

/-- If three nonzero reals sum to zero, two of them have opposite signs. -/
private lemma exists_opposite_signs_of_sum_zero {a : Fin 3 → ℝ}
    (hsum : a 0 + a 1 + a 2 = 0) (hne : ∀ m : Fin 3, a m ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ 0 < a i ∧ a j < 0 := by
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · exact ⟨2, 0, by decide, by linarith, h0⟩
    · exact ⟨1, 0, by decide, h1, h0⟩
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨0, 2, by decide, h0, by linarith⟩

/-! ### Part 2 helper: Schubert circle accumulation for the attracting plane `(Q⁻¹)ᵀ e₂` -/

/-- Perturb any `(a, b)` with `a ≠ 0`, `b ≠ 0`, `b ⬝ᵥ a = 0` inside an open product neighborhood
so that all three coordinates of `a` and `b` are nonzero while keeping `b ⬝ᵥ a = 0`. -/
private lemma perturb_flag_all_nonzero {Va Vb : Set (Fin 3 → ℝ)}
    (hVa : IsOpen Va) (hVb : IsOpen Vb)
    {a b : Fin 3 → ℝ} (ha : a ∈ Va) (hb : b ∈ Vb)
    (hb0 : b ≠ 0) (hdot : dotProduct b a = 0) :
    ∃ a' b' : Fin 3 → ℝ, a' ∈ Va ∧ b' ∈ Vb ∧
      (∀ m : Fin 3, a' m ≠ 0) ∧ (∀ m : Fin 3, b' m ≠ 0) ∧ dotProduct b' a' = 0 := by
  obtain ⟨ra, hra_pos, hballa⟩ := Metric.isOpen_iff.mp hVa a ha
  obtain ⟨rb, hrb_pos, hballb⟩ := Metric.isOpen_iff.mp hVb b hb
  -- Step 1: Perturb `b` by tiny `ε` to `b'` with all 3 coordinates nonzero.
  have hbb_pos : 0 < dotProduct b b := by
    have hnn : 0 ≤ dotProduct b b := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    refine lt_of_le_of_ne hnn fun h0 => hb0 ?_
    simp only [dotProduct, Fin.sum_univ_three] at h0
    ext m
    fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
      nlinarith [mul_self_nonneg (b 0), mul_self_nonneg (b 1), mul_self_nonneg (b 2)]
  -- Choose `ε > 0` small enough that `b'` is in `ball b rb`, `b' ⬝ᵥ b' ≥ (b ⬝ᵥ b) / 2`,
  -- and the orthogonal projection `a₁ := a - ((b' ⬝ᵥ a) / (b' ⬝ᵥ b')) • b'` is in `ball a (ra / 2)`.
  let bf : ℝ → Fin 3 → ℝ := fun t m => if b m = 0 then t else b m
  have hcont_b : Continuous bf :=
    continuous_pi fun m => by
      dsimp only [bf]
      by_cases h : b m = 0
      · simp only [h, ↓reduceIte]; exact continuous_id
      · simp only [h, ↓reduceIte]; exact continuous_const
  let af : ℝ → Fin 3 → ℝ := fun t => a - ((dotProduct (bf t) a) / (dotProduct (bf t) (bf t))) • bf t
  have hbf0 : bf 0 = b := by ext m; dsimp only [bf]; split_ifs with h <;> simp [h]
  have haf0 : af 0 = a := by simp [af, hbf0, hdot]
  have hcont_dot_ab : Continuous (fun t => dotProduct (bf t) a) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun m _ =>
      ((continuous_apply m).comp hcont_b).mul continuous_const
  have hcont_dot_bb : Continuous (fun t => dotProduct (bf t) (bf t)) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun m _ =>
      ((continuous_apply m).comp hcont_b).mul ((continuous_apply m).comp hcont_b)
  have hcont_af : ContinuousAt af 0 := by
    have hdiv : ContinuousAt (fun t => dotProduct (bf t) a / dotProduct (bf t) (bf t)) 0 :=
      hcont_dot_ab.continuousAt.div hcont_dot_bb.continuousAt (by rw [hbf0]; exact hbb_pos.ne')
    exact continuousAt_const.sub (hdiv.smul hcont_b.continuousAt)
  have hnhds : {t : ℝ | bf t ∈ Metric.ball b rb ∧ af t ∈ Metric.ball a (ra / 2) ∧
      0 < dotProduct (bf t) (bf t)} ∈ nhds (0 : ℝ) := by
    refine Filter.inter_mem (hcont_b.continuousAt (Metric.isOpen_ball.mem_nhds
      (by rw [hbf0]; exact Metric.mem_ball_self hrb_pos))) ?_
    refine Filter.inter_mem (hcont_af (Metric.isOpen_ball.mem_nhds
      (by rw [haf0]; exact Metric.mem_ball_self (by linarith)))) ?_
    exact hcont_dot_bb.continuousAt (isOpen_Ioi.mem_nhds (by rw [hbf0]; exact hbb_pos))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have ht₀_lt : t₀ < δ := half_lt_self hδ_pos
  have ht₀_mem := hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact ht₀_lt)
  set b' : Fin 3 → ℝ := bf t₀
  set a₁ : Fin 3 → ℝ := af t₀
  have hb'_ne : ∀ m : Fin 3, b' m ≠ 0 := by
    intro m; dsimp only [b', bf]; split_ifs with h
    · exact ht₀_pos.ne'
    · exact h
  have hdot1 : dotProduct b' a₁ = 0 := by
    have hbb' : dotProduct b' b' ≠ 0 := ht₀_mem.2.2.ne'
    dsimp only [a₁, af]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hbb', sub_self]
  -- Step 2: Nudge `a₁` inside `ker b'` using the basis `u = ![b' 1, -b' 0, 0]`, `v = ![0, b' 2, -b' 1]`!
  let u : Fin 3 → ℝ := ![b' 1, -b' 0, 0]
  let v : Fin 3 → ℝ := ![0, b' 2, -b' 1]
  have hbu : dotProduct b' u = 0 := by simp [u, dotProduct, Fin.sum_univ_three]; ring
  have hbv : dotProduct b' v = 0 := by simp [v, dotProduct, Fin.sum_univ_three]; ring
  set Mu : ℝ := max |b' 1| |b' 0| + 1
  set Mv : ℝ := max |b' 2| |b' 1| + 1
  -- Pick tiny `t` so `a₁ 2 - t * b' 1 ≠ 0` (making coord 2 nonzero), then tiny `s` so both
  -- coord 0 (`a₁ 0 + s * b' 1 ≠ 0`) and coord 1 (`a₁ 1 - s * b' 0 + t * b' 2 ≠ 0`) are nonzero!
  let t : ℝ := if a₁ 2 = 0 then ra / (8 * Mv) else 0
  have ht_bd : |t| ≤ ra / (8 * Mv) := by
    dsimp only [t]; split_ifs
    · rw [abs_of_pos (div_pos hra_pos (by positivity))]
    · rw [abs_zero]; positivity
  set c0 : ℝ := a₁ 0
  set c1 : ℝ := a₁ 1 + t * b' 2
  set c2 : ℝ := a₁ 2 - t * b' 1
  have hc2_ne : c2 ≠ 0 := by
    dsimp only [c2, t]; split_ifs with h
    · rw [h, zero_sub, neg_ne_zero]
      exact mul_ne_zero (div_pos hra_pos (by positivity)).ne' (hb'_ne 1)
    · simpa using h
  -- Among `{ra / (16 * Mu), ra / (12 * Mu), ra / (8 * Mu)}`, at least one `s` avoids the two
  -- forbidden values `s = -c0 / b' 1` and `s = c1 / b' 0`!
  let s1 : ℝ := ra / (16 * Mu)
  let s2 : ℝ := ra / (12 * Mu)
  let s3 : ℝ := ra / (8 * Mu)
  have hMu_pos : 0 < Mu := by positivity
  have hs_ne12 : s1 ≠ s2 := by
    dsimp only [s1, s2]; intro h
    have h1 : ra * (12 * Mu) = ra * (16 * Mu) := by
      field_simp [hMu_pos.ne'] at h; linarith
    nlinarith
  have hs_ne13 : s1 ≠ s3 := by
    dsimp only [s1, s3]; intro h
    have h1 : ra * (8 * Mu) = ra * (16 * Mu) := by
      field_simp [hMu_pos.ne'] at h; linarith
    nlinarith
  have hs_ne23 : s2 ≠ s3 := by
    dsimp only [s2, s3]; intro h
    have h1 : ra * (8 * Mu) = ra * (12 * Mu) := by
      field_simp [hMu_pos.ne'] at h; linarith
    nlinarith
  have hs_ex : ∃ s : ℝ, |s| ≤ ra / (8 * Mu) ∧ c0 + s * b' 1 ≠ 0 ∧ c1 - s * b' 0 ≠ 0 := by
    have hbad_eq : ∀ s s' : ℝ, c0 + s * b' 1 = 0 → c0 + s' * b' 1 = 0 → s = s' := fun s s' h h' =>
      mul_right_cancel₀ (hb'_ne 1) (by linarith)
    have hbad_eq2 : ∀ s s' : ℝ, c1 - s * b' 0 = 0 → c1 - s' * b' 0 = 0 → s = s' := fun s s' h h' =>
      mul_right_cancel₀ (hb'_ne 0) (by linarith)
    have hb1 : |s1| ≤ ra / (8 * Mu) := by
      rw [abs_of_pos (div_pos hra_pos (by positivity))]
      exact div_le_div_of_nonneg_left hra_pos.le (by positivity) (by linarith)
    have hb2 : |s2| ≤ ra / (8 * Mu) := by
      rw [abs_of_pos (div_pos hra_pos (by positivity))]
      exact div_le_div_of_nonneg_left hra_pos.le (by positivity) (by linarith)
    have hb3 : |s3| ≤ ra / (8 * Mu) := by
      rw [abs_of_pos (div_pos hra_pos (by positivity))]
    by_cases h1a : c0 + s1 * b' 1 = 0
    · have h2a : c0 + s2 * b' 1 ≠ 0 := fun h => hs_ne12 (hbad_eq s1 s2 h1a h)
      have h3a : c0 + s3 * b' 1 ≠ 0 := fun h => hs_ne13 (hbad_eq s1 s3 h1a h)
      by_cases h2b : c1 - s2 * b' 0 = 0
      · exact ⟨s3, hb3, h3a, fun h => hs_ne23 (hbad_eq2 s2 s3 h2b h)⟩
      · exact ⟨s2, hb2, h2a, h2b⟩
    · by_cases h1b : c1 - s1 * b' 0 = 0
      · have h2b : c1 - s2 * b' 0 ≠ 0 := fun h => hs_ne12 (hbad_eq2 s1 s2 h1b h)
        have h3b : c1 - s3 * b' 0 ≠ 0 := fun h => hs_ne13 (hbad_eq2 s1 s3 h1b h)
        by_cases h2a : c0 + s2 * b' 1 = 0
        · exact ⟨s3, hb3, fun h => hs_ne23 (hbad_eq s2 s3 h2a h), h3b⟩
        · exact ⟨s2, hb2, h2a, h2b⟩
      · exact ⟨s1, hb1, h1a, h1b⟩
  obtain ⟨s, hs_bd, hc0_ne, hc1_ne⟩ := hs_ex
  let a' : Fin 3 → ℝ := a₁ + s • u + t • v
  have ha'_dist : dist a' a₁ < ra / 2 := by
    rw [dist_pi_lt_iff (by linarith)]
    intro m
    rw [Real.dist_eq]
    have hsub : a' m - a₁ m = s * u m + t * v m := by simp only [a', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub]
    have hum : |u m| ≤ Mu := by
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · change |b' 1| ≤ max |b' 1| |b' 0| + 1; linarith [le_max_left |b' 1| |b' 0|]
      · change |-b' 0| ≤ max |b' 1| |b' 0| + 1
        rw [abs_neg]; linarith [le_max_right |b' 1| |b' 0|]
      · change |(0 : ℝ)| ≤ max |b' 1| |b' 0| + 1; rw [abs_zero]; positivity
    have hvm : |v m| ≤ Mv := by
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · change |(0 : ℝ)| ≤ max |b' 2| |b' 1| + 1; rw [abs_zero]; positivity
      · change |b' 2| ≤ max |b' 2| |b' 1| + 1; linarith [le_max_left |b' 2| |b' 1|]
      · change |-b' 1| ≤ max |b' 2| |b' 1| + 1
        rw [abs_neg]; linarith [le_max_right |b' 2| |b' 1|]
    have h1 : |s * u m| ≤ ra / 8 := by
      rw [abs_mul]
      calc |s| * |u m| ≤ (ra / (8 * Mu)) * Mu := mul_le_mul hs_bd hum (abs_nonneg _) (by positivity)
        _ = ra / 8 := by field_simp [hMu_pos.ne']
    have h2 : |t * v m| ≤ ra / 8 := by
      rw [abs_mul]
      have hMv_pos : 0 < Mv := by positivity
      calc |t| * |v m| ≤ (ra / (8 * Mv)) * Mv := mul_le_mul ht_bd hvm (abs_nonneg _) (by positivity)
        _ = ra / 8 := by field_simp [hMv_pos.ne']
    calc |s * u m + t * v m| ≤ |s * u m| + |t * v m| := abs_add_le _ _
      _ ≤ ra / 8 + ra / 8 := add_le_add h1 h2
      _ < ra / 2 := by linarith
  have ha'Va : a' ∈ Va := hballa (by
    rw [Metric.mem_ball]
    calc dist a' a ≤ dist a' a₁ + dist a₁ a := dist_triangle _ _ _
      _ < ra / 2 + ra / 2 := add_lt_add ha'_dist (Metric.mem_ball.mp ht₀_mem.2.1)
      _ = ra := by ring)
  refine ⟨a', b', ha'Va, hballb ht₀_mem.1, ?_, hb'_ne, ?_⟩
  · intro m
    fin_cases m
    · change a₁ 0 + s * b' 1 + t * 0 ≠ 0
      simpa [c0] using hc0_ne
    · change a₁ 1 + s * (-b' 0) + t * b' 2 ≠ 0
      have heq : a₁ 1 + s * (-b' 0) + t * b' 2 = c1 - s * b' 0 := by dsimp only [c1]; ring
      rw [heq]; exact hc1_ne
    · change a₁ 2 + s * 0 + t * (-b' 1) ≠ 0
      have heq : a₁ 2 + s * 0 + t * (-b' 1) = c2 := by dsimp only [c2]; ring
      rw [heq]; exact hc2_ne
  · dsimp only [a']
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hdot1, hbu, hbv]
    simp

/-- Step 4 of `attracting_schubert_circle_in_closure`: given a flag `(a₂, b₂)` in an open product
`Vah × Vbh ⊆ toQ⁻¹(U_Δ)` on the Bruhat wall `a₂ 0 = 0` with `a₂ 1 ≠ 0`, `b₂ 2 ≠ 0`, plus the
attracting flag `(s • e₀, e₂) ∈ closure U_B`, every flag `(v, (Q⁻¹)ᵀ e₂) ∈ FlagHomog` lies in
`closure U_B`. -/
private lemma sweep_schubert_circle
    (B : Matrix.SpecialLinearGroup (Fin 3) ℝ) (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (d : Fin 3 → ℝ)
    (hd21 : |d 2| < |d 1|) (hd10 : |d 1| < |d 0|) (hd_ne : ∀ m : Fin 3, d m ≠ 0)
    (hQQinv : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1)
    (hQinvQ : (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1)
    (U_Δ U_B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hUB_scale : ∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∀ f ∈ U_B, (s • f.1, t • f.2) ∈ U_B)
    (hB_pp : ∀ n : ℤ, n ≠ 0 → ∀ f ∈ U_Δ ∩ FlagHomog, flagAct (B ^ n) f ∈ U_B)
    (hflagAct_Bpow : ∀ (n : ℤ) (a b : Fin 3 → ℝ),
      flagAct (B ^ n) ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec a,
        ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec b) =
        ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun m => (d m) ^ n * a m),
         ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec (fun m => (d m) ^ (-n) * b m)))
    (Vah Vbh : Set (Fin 3 → ℝ)) (hVah : IsOpen Vah) (hVbh : IsOpen Vbh)
    (hprodh : ∀ a b : Fin 3 → ℝ, a ∈ Vah → b ∈ Vbh →
      ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec a,
        ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec b) ∈ U_Δ)
    (a₂ b₂ : Fin 3 → ℝ) (ha₂_mem : a₂ ∈ Vah) (hb₂_mem : b₂ ∈ Vbh)
    (ha₂0 : a₂ 0 = 0) (ha₂1 : a₂ 1 ≠ 0) (hb₂2 : b₂ 2 ≠ 0) (hab₂_dot : dotProduct b₂ a₂ = 0)
    (hfBplus_cl : ∀ s : ℝ, s ≠ 0 →
      ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec (s • Pi.single 0 1),
        ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec (Pi.single 2 1)) ∈ closure U_B) :
    ∀ v : Fin 3 → ℝ,
      (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ FlagHomog →
      (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ closure U_B := by
  let toQ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    fun f => ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1,
      ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec f.2)
  have hcont_toQ : Continuous toQ :=
    Continuous.prodMk
      (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_fst))
      (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd))
  have htoQ_flag : ∀ a b : Fin 3 → ℝ, a ≠ 0 → b ≠ 0 → dotProduct b a = 0 →
      toQ (a, b) ∈ FlagHomog := by
    intro a b ha hb hdot
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply ha
      have := congrArg (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
      rw [Matrix.mulVec_mulVec, hQinvQ, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · intro h0; apply hb
      have := congrArg (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQinvQ, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · dsimp only [toQ]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQinvQ,
        Matrix.one_mulVec]
      exact hdot
  intro v hv_flag
  let w : Fin 3 → ℝ := (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec v
  have hv_eq : (v, fun r => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) r 2) = toQ (w, Pi.single 2 1) := by
    ext r
    · change v r = ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec
        ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec v)) r
      rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
    · simp [toQ, Matrix.mulVec_single]
  have hw2 : w 2 = 0 := by
    have hdot := hv_flag.2.2
    rw [hv_eq] at hdot
    dsimp only [toQ] at hdot
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQinvQ,
      Matrix.one_mulVec] at hdot
    simpa [dotProduct, Fin.sum_univ_three] using hdot
  have hw_ne : w ≠ 0 := by
    intro h0; apply hv_flag.1
    have := congrArg Prod.fst hv_eq; rw [this]; simp [toQ, h0]
  rw [hv_eq]
  by_cases hw1 : w 1 = 0
  · have hw0 : w 0 ≠ 0 := by
      intro h0; apply hw_ne; ext m; fin_cases m <;> assumption
    have hw_eq : w = w 0 • Pi.single 0 1 := by
      ext m; fin_cases m <;> simp [hw1, hw2]
    rw [hw_eq]
    exact hfBplus_cl (w 0) hw0
  · have hr10 : |d 1 / d 0| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 0))]; exact hd10
    have hr20 : |d 2 / d 0| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 0))]; linarith
    have hr21 : |d 2 / d 1| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 1))]; exact hd21
    let αn : ℕ → ℝ := fun n => (d 1 / d 0) ^ (n + 1) * (w 0 / w 1) * a₂ 1
    let an : ℕ → Fin 3 → ℝ := fun n => ![αn n, a₂ 1, a₂ 2]
    let bn : ℕ → Fin 3 → ℝ := fun n => ![b₂ 0, b₂ 1 - b₂ 0 * αn n / a₂ 1, b₂ 2]
    have hα_zero : Filter.Tendsto αn Filter.atTop (nhds 0) := by
      have h10 : Filter.Tendsto (fun n : ℕ => (d 1 / d 0) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr10).comp (Filter.tendsto_add_atTop_nat 1)
      have hmul1 : Filter.Tendsto (fun n : ℕ => (d 1 / d 0) ^ (n + 1) * (w 0 / w 1))
          Filter.atTop (nhds (0 * (w 0 / w 1))) :=
        h10.mul tendsto_const_nhds
      have hmul2 : Filter.Tendsto αn Filter.atTop (nhds ((0 * (w 0 / w 1)) * a₂ 1)) :=
        hmul1.mul tendsto_const_nhds
      simpa [zero_mul] using hmul2
    have han_lim : Filter.Tendsto an Filter.atTop (nhds a₂) := by
      rw [tendsto_pi_nhds]; intro m; fin_cases m
      · simpa [an, ha₂0] using hα_zero
      · simp [an]
      · simp [an]
    have hbn_lim : Filter.Tendsto bn Filter.atTop (nhds b₂) := by
      rw [tendsto_pi_nhds]; intro m; fin_cases m
      · simp [bn]
      · have hm0 : Filter.Tendsto (fun n => b₂ 0 * αn n / a₂ 1) Filter.atTop
            (nhds (b₂ 0 * 0 / a₂ 1)) :=
          ((tendsto_const_nhds (x := b₂ 0)).mul hα_zero).div_const (a₂ 1)
        have hsub : Filter.Tendsto (fun n => b₂ 1 - b₂ 0 * αn n / a₂ 1) Filter.atTop
            (nhds (b₂ 1 - b₂ 0 * 0 / a₂ 1)) :=
          (tendsto_const_nhds (x := b₂ 1)).sub hm0
        simpa [bn, mul_zero, zero_div, sub_zero] using hsub
      · simp [bn]
    have hev_mem : ∀ᶠ n in Filter.atTop, toQ (an n, bn n) ∈ U_Δ ∩ FlagHomog := by
      have h1 : ∀ᶠ n in Filter.atTop, an n ∈ Vah := han_lim.eventually (hVah.mem_nhds ha₂_mem)
      have h2 : ∀ᶠ n in Filter.atTop, bn n ∈ Vbh := hbn_lim.eventually (hVbh.mem_nhds hb₂_mem)
      filter_upwards [h1, h2] with n hn1 hn2
      refine ⟨hprodh (an n) (bn n) hn1 hn2, htoQ_flag (an n) (bn n) ?_ ?_ ?_⟩
      · intro h0; exact ha₂1 (by simpa [an] using congrFun h0 1)
      · intro h0; exact hb₂2 (by simpa [bn] using congrFun h0 2)
      · have hdot2 : b₂ 1 * a₂ 1 + b₂ 2 * a₂ 2 = 0 := by
          have := hab₂_dot
          simp only [dotProduct, Fin.sum_univ_three, ha₂0, mul_zero, zero_add] at this
          exact this
        simp only [an, bn, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [ha₂1]; linarith
    let seq : ℕ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun n =>
      let sn : ℝ := (w 1 / a₂ 1) * ((d 1) ^ (n + 1))⁻¹
      let tn : ℝ := (b₂ 2 * (d 2) ^ (-(n + 1 : ℤ)))⁻¹
      (sn • (flagAct (B ^ (n + 1 : ℤ)) (toQ (an n, bn n))).1,
       tn • (flagAct (B ^ (n + 1 : ℤ)) (toQ (an n, bn n))).2)
    have hseq_mem : ∀ᶠ n in Filter.atTop, seq n ∈ U_B := by
      filter_upwards [hev_mem] with n hn
      have hsn : (w 1 / a₂ 1) * ((d 1) ^ (n + 1))⁻¹ ≠ 0 :=
        mul_ne_zero (div_ne_zero hw1 ha₂1) (inv_ne_zero (pow_ne_zero _ (hd_ne 1)))
      have htn : (b₂ 2 * (d 2) ^ (-(n + 1 : ℤ)))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero hb₂2 (zpow_ne_zero _ (hd_ne 2)))
      exact hUB_scale _ _ hsn htn _ (hB_pp (n + 1 : ℤ) (by omega) _ hn)
    have hseq_eq : ∀ n : ℕ, seq n = toQ (
        ![w 0, w 1, (w 1 / a₂ 1) * a₂ 2 * (d 2 / d 1) ^ (n + 1)],
        ![(b₂ 0 / b₂ 2) * (d 2 / d 0) ^ (n + 1),
          ((b₂ 1 - b₂ 0 * αn n / a₂ 1) / b₂ 2) * (d 2 / d 1) ^ (n + 1), 1]) := by
      intro n
      dsimp only [seq]
      rw [hflagAct_Bpow (n + 1 : ℤ) (an n) (bn n)]
      simp only [toQ, ← Matrix.mulVec_smul, Prod.mk.injEq]
      constructor
      · congr 1; ext m
        have hd0 := pow_ne_zero (n + 1) (hd_ne 0); have hd1 := pow_ne_zero (n + 1) (hd_ne 1)
        have hcast : ∀ r : ℝ, r ^ (n + 1 : ℤ) = r ^ (n + 1) := fun r => by
          exact_mod_cast (zpow_natCast r (n + 1))
        fin_cases m
        · change ((w 1 / a₂ 1) * (d 1 ^ (n + 1))⁻¹) * (d 0 ^ (n + 1 : ℤ) * αn n) = w 0
          dsimp only [αn]; rw [hcast, div_pow]; field_simp [ha₂1, hw1, hd0, hd1]
        · change ((w 1 / a₂ 1) * (d 1 ^ (n + 1))⁻¹) * (d 1 ^ (n + 1 : ℤ) * a₂ 1) = w 1
          rw [hcast]; field_simp [ha₂1, hd1]
        · change ((w 1 / a₂ 1) * (d 1 ^ (n + 1))⁻¹) * (d 2 ^ (n + 1 : ℤ) * a₂ 2) =
            (w 1 / a₂ 1) * a₂ 2 * (d 2 / d 1) ^ (n + 1)
          rw [hcast, div_pow]; field_simp [ha₂1, hd1]
      · congr 1; ext m
        have hd0 := pow_ne_zero (n + 1) (hd_ne 0); have hd1 := pow_ne_zero (n + 1) (hd_ne 1)
        have hd2 := pow_ne_zero (n + 1) (hd_ne 2)
        have hncast : ∀ r : ℝ, r ^ (-(n + 1 : ℤ)) = (r ^ (n + 1))⁻¹ := fun r => by
          rw [_root_.zpow_neg]; exact_mod_cast congrArg Inv.inv (zpow_natCast r (n + 1))
        fin_cases m
        · change (b₂ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 0 ^ (-(n + 1 : ℤ)) * b₂ 0) =
            (b₂ 0 / b₂ 2) * (d 2 / d 0) ^ (n + 1)
          rw [hncast, hncast, div_pow]; field_simp [hb₂2, hd0, hd2]
        · change (b₂ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ *
            (d 1 ^ (-(n + 1 : ℤ)) * (b₂ 1 - b₂ 0 * αn n / a₂ 1)) =
            ((b₂ 1 - b₂ 0 * αn n / a₂ 1) / b₂ 2) * (d 2 / d 1) ^ (n + 1)
          rw [hncast, hncast, div_pow]; field_simp [hb₂2, hd1, hd2]
        · change (b₂ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 2 ^ (-(n + 1 : ℤ)) * b₂ 2) = 1
          rw [hncast]; field_simp [hb₂2, hd2]
    have htend : Filter.Tendsto seq Filter.atTop (nhds (toQ (w, Pi.single 2 1))) := by
      have h20 : Filter.Tendsto (fun n : ℕ => (d 2 / d 0) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr20).comp (Filter.tendsto_add_atTop_nat 1)
      have h21 : Filter.Tendsto (fun n : ℕ => (d 2 / d 1) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr21).comp (Filter.tendsto_add_atTop_nat 1)
      have hlim_a : Filter.Tendsto (fun n : ℕ =>
          ![w 0, w 1, (w 1 / a₂ 1) * a₂ 2 * (d 2 / d 1) ^ (n + 1)])
          Filter.atTop (nhds w) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa using tendsto_const_nhds
        · simpa using tendsto_const_nhds
        · simpa [hw2] using (tendsto_const_nhds.mul h21)
      have hlim_b : Filter.Tendsto (fun n : ℕ =>
          ![(b₂ 0 / b₂ 2) * (d 2 / d 0) ^ (n + 1),
            ((b₂ 1 - b₂ 0 * αn n / a₂ 1) / b₂ 2) * (d 2 / d 1) ^ (n + 1), 1])
          Filter.atTop (nhds (Pi.single 2 1)) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa using (tendsto_const_nhds.mul h20)
        · have hm0 : Filter.Tendsto (fun n => b₂ 0 * αn n / a₂ 1) Filter.atTop
              (nhds (b₂ 0 * 0 / a₂ 1)) :=
            ((tendsto_const_nhds (x := b₂ 0)).mul hα_zero).div_const (a₂ 1)
          have hmid : Filter.Tendsto (fun n => (b₂ 1 - b₂ 0 * αn n / a₂ 1) / b₂ 2)
              Filter.atTop (nhds ((b₂ 1 - b₂ 0 * 0 / a₂ 1) / b₂ 2)) :=
            ((tendsto_const_nhds (x := b₂ 1)).sub hm0).div_const (b₂ 2)
          simpa using (hmid.mul h21)
        · simpa using tendsto_const_nhds
      have hlim := hcont_toQ.continuousAt.tendsto.comp (hlim_a.prodMk_nhds hlim_b)
      exact hlim.congr (fun n => (hseq_eq n).symm)
    exact mem_closure_of_tendsto htend hseq_mem

/-- Core Schubert-circle accumulation theorem for the attracting plane `(Q⁻¹)ᵀ e₂` of a loxodromic
matrix `B` with `Q⁻¹ B Q = diag(d)` and `|d 2| < |d 1| < |d 0|`. -/
private lemma attracting_schubert_circle_in_closure
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℝ) (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (d : Fin 3 → ℝ)
    (hBdiag : (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) *
      (Q : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (hd21 : |d 2| < |d 1|) (hd10 : |d 1| < |d 0|)
    (hPQ : ∀ i j : Fin 3,
      ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)) i j ≠ 0)
    (hPQinv : ∀ i j : Fin 3,
      ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) i j ≠ 0)
    (U_Δ U_B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hUΔ_open : IsOpen U_Δ) (hUB_open : IsOpen U_B)
    (hUΔ_ne : (U_Δ ∩ FlagHomog).Nonempty)
    (hUB_scale : ∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∀ f ∈ U_B, (s • f.1, t • f.2) ∈ U_B)
    (hΔ_pp : ∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ f ∈ U_B ∩ FlagHomog,
      flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f ∈ U_Δ)
    (hB_pp : ∀ n : ℤ, n ≠ 0 → ∀ f ∈ U_Δ ∩ FlagHomog, flagAct (B ^ n) f ∈ U_B) :
    ∀ v : Fin 3 → ℝ,
      (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ FlagHomog →
      (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ closure U_B := by
  have hQdet : IsUnit (Q : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
  have hQQinv : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hQdet
  have hQinvQ : (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hQdet
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hPdet
  have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hPdet
  -- All eigenvalues `d m` are nonzero (product is `det B = 1`).
  have hd_prod : d 0 * d 1 * d 2 = 1 := by
    have hdet1 : (Matrix.diagonal d).det = 1 := by
      rw [← hBdiag, Matrix.det_mul, Matrix.det_mul, B.2, mul_one, mul_comm, ← Matrix.det_mul,
        hQQinv, Matrix.det_one]
    rw [Matrix.det_diagonal] at hdet1
    simpa [Fin.prod_univ_three] using hdet1
  have hd_ne : ∀ m : Fin 3, d m ≠ 0 := by
    intro m h0
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;> simp [h0] at hd_prod
  -- Power action of `B` in `Q`-coordinates:
  let toQ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    fun f => ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1,
      ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec f.2)
  have hcont_toQ : Continuous toQ :=
    Continuous.prodMk
      (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_fst))
      (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd))
  have htoQ_flag : ∀ a b : Fin 3 → ℝ, a ≠ 0 → b ≠ 0 → dotProduct b a = 0 →
      toQ (a, b) ∈ FlagHomog := by
    intro a b ha hb hdot
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply ha
      have := congrArg (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
      rw [Matrix.mulVec_mulVec, hQinvQ, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · intro h0; apply hb
      have := congrArg (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQinvQ, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · dsimp only [toQ]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQinvQ,
        Matrix.one_mulVec]
      exact hdot
  have hBpow_diag : ∀ n : ℤ,
      (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * ((B ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun m => (d m) ^ n) := by
    let Qm : Matrix (Fin 3) (Fin 3) ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ)
    let Qmi : Matrix (Fin 3) (Fin 3) ℝ := (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
    have hnat : ∀ k : ℕ,
        Qmi * ((B ^ k : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * Qm =
        Matrix.diagonal (fun m => (d m) ^ k) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        dsimp only [Qmi, Qm]; rw [hQinvQ]
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul]
        let Bk : Matrix (Fin 3) (Fin 3) ℝ :=
          ((B ^ k : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
        let Bm : Matrix (Fin 3) (Fin 3) ℝ := (B : Matrix (Fin 3) (Fin 3) ℝ)
        calc Qmi * (Bk * Bm) * Qm
            = (Qmi * Bk * Qm) * (Qmi * Bm * Qm) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Qm Qmi, hQQinv, Matrix.one_mul]
          _ = Matrix.diagonal (fun m => (d m) ^ k) * Matrix.diagonal d := by rw [ih, hBdiag]
          _ = Matrix.diagonal (fun m => (d m) ^ (k + 1)) := by
              rw [Matrix.diagonal_mul_diagonal]
              ext i j; by_cases hij : i = j
              · subst hij; simp [pow_succ]
              · simp [hij]
    intro n
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      let Bn : Matrix (Fin 3) (Fin 3) ℝ :=
        ((B ^ Int.negSucc k : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      let Bp : Matrix (Fin 3) (Fin 3) ℝ :=
        ((B ^ (k + 1) : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      have hinv : Bn * Bp = 1 := by
        dsimp only [Bn, Bp]
        rw [← Matrix.SpecialLinearGroup.coe_mul, zpow_negSucc, inv_mul_cancel]; rfl
      have hmul : (Qmi * Bn * Qm) * Matrix.diagonal (fun m => (d m) ^ (k + 1)) = 1 := by
        rw [← hnat (k + 1)]
        calc Qmi * Bn * Qm * (Qmi * Bp * Qm)
            = Qmi * (Bn * Bp) * Qm := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Qm Qmi, hQQinv, Matrix.one_mul]
          _ = 1 := by rw [hinv, Matrix.mul_one, hQinvQ]
      have hdiag_inv : Matrix.diagonal (fun m => (d m) ^ (k + 1)) *
          Matrix.diagonal (fun m => (d m) ^ Int.negSucc k) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero (k + 1) (hd_ne i))]
        · simp [hij]
      calc Qmi * Bn * Qm
          = (Qmi * Bn * Qm) * (Matrix.diagonal (fun m => (d m) ^ (k + 1)) *
              Matrix.diagonal (fun m => (d m) ^ Int.negSucc k)) := by
            rw [hdiag_inv, Matrix.mul_one]
        _ = ((Qmi * Bn * Qm) * Matrix.diagonal (fun m => (d m) ^ (k + 1))) *
            Matrix.diagonal (fun m => (d m) ^ Int.negSucc k) := by rw [← Matrix.mul_assoc]
        _ = Matrix.diagonal (fun m => (d m) ^ Int.negSucc k) := by rw [hmul, Matrix.one_mul]
  have hflagAct_Bpow : ∀ (n : ℤ) (a b : Fin 3 → ℝ),
      flagAct (B ^ n) (toQ (a, b)) =
        toQ (fun m => (d m) ^ n * a m, fun m => (d m) ^ (-n) * b m) := by
    intro n a b
    have h1 : ((B ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (Q : Matrix (Fin 3) (Fin 3) ℝ) =
        (Q : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (fun m => (d m) ^ n) := by
      rw [← hBpow_diag n]; simp only [← Matrix.mul_assoc, hQQinv, Matrix.one_mul]
    have h2 : (((B ^ n)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
        (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Matrix.diagonal (fun m => (d m) ^ (-n)) := by
      have hinv : (B ^ n)⁻¹ = B ^ (-n) := (zpow_neg B n).symm
      rw [hinv, ← Matrix.transpose_mul]
      have hQinvB : (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
          ((B ^ (-n) : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
          Matrix.diagonal (fun m => (d m) ^ (-n)) * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [← hBpow_diag (-n), Matrix.mul_assoc, hQQinv, Matrix.mul_one]
      rw [hQinvB, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [flagAct, toQ, Prod.mk.injEq]
    constructor
    · rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]; congr 1
      ext m; simp [Matrix.mulVec_diagonal]
    · rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec]; congr 1
      ext m; simp [Matrix.mulVec_diagonal]
  -- Step 1: Show both `f_B⁺ = toQ (e₀, e₂)` and `f_B⁻ = toQ (e₂, e₀)` lie in `closure U_B`
  -- (and `f_B⁻ ∈ closure (U_B ∩ FlagHomog)`).
  obtain ⟨f₀, hf₀Δ, hf₀_flag⟩ := hUΔ_ne
  let W_Δ : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := toQ ⁻¹' U_Δ
  have hWΔ_open : IsOpen W_Δ := hUΔ_open.preimage hcont_toQ
  let a₀ : Fin 3 → ℝ := (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f₀.1
  let b₀ : Fin 3 → ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f₀.2
  have htoQ_ab0 : toQ (a₀, b₀) = f₀ := by
    ext i
    · change ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f₀.1)) i = f₀.1 i
      rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
    · change (((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f₀.2)) i = f₀.2 i
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQQinv, Matrix.transpose_one, Matrix.one_mulVec]
  have hab0_WΔ : (a₀, b₀) ∈ W_Δ := by change toQ (a₀, b₀) ∈ U_Δ; rw [htoQ_ab0]; exact hf₀Δ
  rw [isOpen_prod_iff] at hWΔ_open
  obtain ⟨Va₀, Vb₀, hVa₀, hVb₀, ha₀_mem, hb₀_mem, hprod0⟩ := hWΔ_open a₀ b₀ hab0_WΔ
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; apply hf₀_flag.1
    have := congrArg Prod.fst htoQ_ab0; rw [← this]; simp [toQ, h0]
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0; apply hf₀_flag.2.1
    have := congrArg Prod.snd htoQ_ab0; rw [← this]; simp [toQ, h0]
  have hab0_dot : dotProduct b₀ a₀ = 0 := by
    dsimp only [a₀, b₀]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQQinv,
      Matrix.one_mulVec]
    exact hf₀_flag.2.2
  obtain ⟨a₁, b₁, ha₁_mem, hb₁_mem, ha₁_ne, hb₁_ne, hab₁_dot⟩ :=
    perturb_flag_all_nonzero hVa₀ hVb₀ ha₀_mem hb₀_mem hb₀_ne hab0_dot
  have hf₁_mem : toQ (a₁, b₁) ∈ U_Δ ∩ FlagHomog :=
    ⟨hprod0 ⟨ha₁_mem, hb₁_mem⟩, htoQ_flag a₁ b₁ (fun h => ha₁_ne 0 (congrFun h 0))
      (fun h => hb₁_ne 0 (congrFun h 0)) hab₁_dot⟩
  -- `toQ (e₀, e₂) ∈ closure U_B`:
  have hfBplus_cl : ∀ s : ℝ, s ≠ 0 → toQ (s • Pi.single 0 1, Pi.single 2 1) ∈ closure U_B := by
    intro s hs
    have hr10 : |d 1 / d 0| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 0))]; exact hd10
    have hr20 : |d 2 / d 0| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 0))]; linarith
    have hr21 : |d 2 / d 1| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 1))]; exact hd21
    let seq : ℕ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun n =>
      let sn : ℝ := s * (a₁ 0 * (d 0) ^ (n + 1))⁻¹
      let tn : ℝ := (b₁ 2 * (d 2) ^ (-(n + 1 : ℤ)))⁻¹
      (sn • (flagAct (B ^ (n + 1 : ℤ)) (toQ (a₁, b₁))).1,
       tn • (flagAct (B ^ (n + 1 : ℤ)) (toQ (a₁, b₁))).2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ U_B := by
      intro n
      have hsn : s * (a₁ 0 * (d 0) ^ (n + 1))⁻¹ ≠ 0 :=
        mul_ne_zero hs (inv_ne_zero (mul_ne_zero (ha₁_ne 0) (pow_ne_zero _ (hd_ne 0))))
      have htn : (b₁ 2 * (d 2) ^ (-(n + 1 : ℤ)))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero (hb₁_ne 2) (zpow_ne_zero _ (hd_ne 2)))
      exact hUB_scale _ _ hsn htn _ (hB_pp (n + 1 : ℤ) (by omega) _ hf₁_mem)
    have hseq_eq : ∀ n : ℕ, seq n = toQ (
        ![s, s * (a₁ 1 / a₁ 0) * (d 1 / d 0) ^ (n + 1), s * (a₁ 2 / a₁ 0) * (d 2 / d 0) ^ (n + 1)],
        ![(b₁ 0 / b₁ 2) * (d 2 / d 0) ^ (n + 1), (b₁ 1 / b₁ 2) * (d 2 / d 1) ^ (n + 1), 1]) := by
      intro n
      dsimp only [seq]
      rw [hflagAct_Bpow (n + 1 : ℤ) a₁ b₁]
      simp only [toQ, ← Matrix.mulVec_smul, Prod.mk.injEq]
      constructor
      · congr 1; ext m
        have ha0 := ha₁_ne 0; have hd0 := pow_ne_zero (n + 1) (hd_ne 0)
        have hcast : ∀ r : ℝ, r ^ (n + 1 : ℤ) = r ^ (n + 1) := fun r => by
          exact_mod_cast (zpow_natCast r (n + 1))
        fin_cases m
        · change (s * (a₁ 0 * d 0 ^ (n + 1))⁻¹) * (d 0 ^ (n + 1 : ℤ) * a₁ 0) = s
          rw [hcast]; field_simp [ha0, hd0]
        · change (s * (a₁ 0 * d 0 ^ (n + 1))⁻¹) * (d 1 ^ (n + 1 : ℤ) * a₁ 1) =
            s * (a₁ 1 / a₁ 0) * (d 1 / d 0) ^ (n + 1)
          rw [hcast, div_pow]; field_simp [ha0, hd0]
        · change (s * (a₁ 0 * d 0 ^ (n + 1))⁻¹) * (d 2 ^ (n + 1 : ℤ) * a₁ 2) =
            s * (a₁ 2 / a₁ 0) * (d 2 / d 0) ^ (n + 1)
          rw [hcast, div_pow]; field_simp [ha0, hd0]
      · congr 1; ext m
        have hb2 := hb₁_ne 2; have hd0 := pow_ne_zero (n + 1) (hd_ne 0)
        have hd1 := pow_ne_zero (n + 1) (hd_ne 1); have hd2 := pow_ne_zero (n + 1) (hd_ne 2)
        have hncast : ∀ r : ℝ, r ^ (-(n + 1 : ℤ)) = (r ^ (n + 1))⁻¹ := fun r => by
          rw [_root_.zpow_neg]; exact_mod_cast congrArg Inv.inv (zpow_natCast r (n + 1))
        fin_cases m
        · change (b₁ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 0 ^ (-(n + 1 : ℤ)) * b₁ 0) =
            (b₁ 0 / b₁ 2) * (d 2 / d 0) ^ (n + 1)
          rw [hncast, hncast, div_pow]; field_simp [hb2, hd0, hd2]
        · change (b₁ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 1 ^ (-(n + 1 : ℤ)) * b₁ 1) =
            (b₁ 1 / b₁ 2) * (d 2 / d 1) ^ (n + 1)
          rw [hncast, hncast, div_pow]; field_simp [hb2, hd1, hd2]
        · change (b₁ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 2 ^ (-(n + 1 : ℤ)) * b₁ 2) = 1
          rw [hncast]; field_simp [hb2, hd2]
    have htend : Filter.Tendsto seq Filter.atTop (nhds (toQ (s • Pi.single 0 1, Pi.single 2 1))) := by
      have h10 : Filter.Tendsto (fun n : ℕ => (d 1 / d 0) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr10).comp (Filter.tendsto_add_atTop_nat 1)
      have h20 : Filter.Tendsto (fun n : ℕ => (d 2 / d 0) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr20).comp (Filter.tendsto_add_atTop_nat 1)
      have h21 : Filter.Tendsto (fun n : ℕ => (d 2 / d 1) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr21).comp (Filter.tendsto_add_atTop_nat 1)
      have hlim_a : Filter.Tendsto (fun n : ℕ =>
          ![s, s * (a₁ 1 / a₁ 0) * (d 1 / d 0) ^ (n + 1), s * (a₁ 2 / a₁ 0) * (d 2 / d 0) ^ (n + 1)])
          Filter.atTop (nhds (s • Pi.single 0 1)) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa using tendsto_const_nhds
        · simpa using (tendsto_const_nhds.mul h10)
        · simpa using (tendsto_const_nhds.mul h20)
      have hlim_b : Filter.Tendsto (fun n : ℕ =>
          ![(b₁ 0 / b₁ 2) * (d 2 / d 0) ^ (n + 1), (b₁ 1 / b₁ 2) * (d 2 / d 1) ^ (n + 1), 1])
          Filter.atTop (nhds (Pi.single 2 1)) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa using (tendsto_const_nhds.mul h20)
        · simpa using (tendsto_const_nhds.mul h21)
        · simpa using tendsto_const_nhds
      have hlim := hcont_toQ.continuousAt.tendsto.comp (hlim_a.prodMk_nhds hlim_b)
      exact hlim.congr (fun n => (hseq_eq n).symm)
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
  -- `toQ (e₂, e₀) ∈ closure (U_B ∩ FlagHomog)`:
  have hfBminus_cl : toQ (Pi.single 2 1, Pi.single 0 1) ∈ closure (U_B ∩ FlagHomog) := by
    have hr10 : |d 1 / d 0| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 0))]; exact hd10
    have hr20 : |d 2 / d 0| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 0))]; linarith
    have hr21 : |d 2 / d 1| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr (hd_ne 1))]; exact hd21
    let seq : ℕ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun n =>
      let sn : ℝ := (a₁ 2 * (d 2) ^ (-(n + 1 : ℤ)))⁻¹
      let tn : ℝ := (b₁ 0 * (d 0) ^ (n + 1))⁻¹
      (sn • (flagAct (B ^ (-(n + 1 : ℤ))) (toQ (a₁, b₁))).1,
       tn • (flagAct (B ^ (-(n + 1 : ℤ))) (toQ (a₁, b₁))).2)
    have hseq_eq : ∀ n : ℕ, seq n = toQ (
        ![(a₁ 0 / a₁ 2) * (d 2 / d 0) ^ (n + 1), (a₁ 1 / a₁ 2) * (d 2 / d 1) ^ (n + 1), 1],
        ![1, (b₁ 1 / b₁ 0) * (d 1 / d 0) ^ (n + 1), (b₁ 2 / b₁ 0) * (d 2 / d 0) ^ (n + 1)]) := by
      intro n
      dsimp only [seq]
      rw [hflagAct_Bpow (-(n + 1 : ℤ)) a₁ b₁]
      simp only [toQ, ← Matrix.mulVec_smul, neg_neg, Prod.mk.injEq]
      constructor
      · congr 1; ext m
        have ha2 := ha₁_ne 2; have hd0 := pow_ne_zero (n + 1) (hd_ne 0)
        have hd1 := pow_ne_zero (n + 1) (hd_ne 1); have hd2 := pow_ne_zero (n + 1) (hd_ne 2)
        have hncast : ∀ r : ℝ, r ^ (-(n + 1 : ℤ)) = (r ^ (n + 1))⁻¹ := fun r => by
          rw [_root_.zpow_neg]; exact_mod_cast congrArg Inv.inv (zpow_natCast r (n + 1))
        fin_cases m
        · change (a₁ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 0 ^ (-(n + 1 : ℤ)) * a₁ 0) =
            (a₁ 0 / a₁ 2) * (d 2 / d 0) ^ (n + 1)
          rw [hncast, hncast, div_pow]; field_simp [ha2, hd0, hd2]
        · change (a₁ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 1 ^ (-(n + 1 : ℤ)) * a₁ 1) =
            (a₁ 1 / a₁ 2) * (d 2 / d 1) ^ (n + 1)
          rw [hncast, hncast, div_pow]; field_simp [ha2, hd1, hd2]
        · change (a₁ 2 * d 2 ^ (-(n + 1 : ℤ)))⁻¹ * (d 2 ^ (-(n + 1 : ℤ)) * a₁ 2) = 1
          rw [hncast]; field_simp [ha2, hd2]
      · congr 1; ext m
        have hb0 := hb₁_ne 0; have hd0 := pow_ne_zero (n + 1) (hd_ne 0)
        have hcast : ∀ r : ℝ, r ^ (n + 1 : ℤ) = r ^ (n + 1) := fun r => by
          exact_mod_cast (zpow_natCast r (n + 1))
        fin_cases m
        · change (b₁ 0 * d 0 ^ (n + 1))⁻¹ * (d 0 ^ (n + 1 : ℤ) * b₁ 0) = 1
          rw [hcast]; field_simp [hb0, hd0]
        · change (b₁ 0 * d 0 ^ (n + 1))⁻¹ * (d 1 ^ (n + 1 : ℤ) * b₁ 1) =
            (b₁ 1 / b₁ 0) * (d 1 / d 0) ^ (n + 1)
          rw [hcast, div_pow]; field_simp [hb0, hd0]
        · change (b₁ 0 * d 0 ^ (n + 1))⁻¹ * (d 2 ^ (n + 1 : ℤ) * b₁ 2) =
            (b₁ 2 / b₁ 0) * (d 2 / d 0) ^ (n + 1)
          rw [hcast, div_pow]; field_simp [hb0, hd0]
    have hseq_mem : ∀ n : ℕ, seq n ∈ U_B ∩ FlagHomog := by
      intro n
      have hsn : (a₁ 2 * (d 2) ^ (-(n + 1 : ℤ)))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero (ha₁_ne 2) (zpow_ne_zero _ (hd_ne 2)))
      have htn : (b₁ 0 * (d 0) ^ (n + 1))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero (hb₁_ne 0) (pow_ne_zero _ (hd_ne 0)))
      refine ⟨hUB_scale _ _ hsn htn _ (hB_pp (-(n + 1 : ℤ)) (by omega) _ hf₁_mem), ?_⟩
      rw [hseq_eq n]
      apply htoQ_flag
      · intro h0; have := congrFun h0 2; simp at this
      · intro h0; have := congrFun h0 0; simp at this
      · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
        have ha2 := ha₁_ne 2; have hb0 := hb₁_ne 0
        have hd0 := pow_ne_zero (n + 1) (hd_ne 0); have hd1 := pow_ne_zero (n + 1) (hd_ne 1)
        have hdot' : b₁ 0 * a₁ 0 + b₁ 1 * a₁ 1 + b₁ 2 * a₁ 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hab₁_dot
        rw [div_pow, div_pow, div_pow]
        field_simp [ha2, hb0, hd0, hd1]
        linear_combination (d 2) ^ (n + 1) * hdot'
    have htend : Filter.Tendsto seq Filter.atTop (nhds (toQ (Pi.single 2 1, Pi.single 0 1))) := by
      have h10 : Filter.Tendsto (fun n : ℕ => (d 1 / d 0) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr10).comp (Filter.tendsto_add_atTop_nat 1)
      have h20 : Filter.Tendsto (fun n : ℕ => (d 2 / d 0) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr20).comp (Filter.tendsto_add_atTop_nat 1)
      have h21 : Filter.Tendsto (fun n : ℕ => (d 2 / d 1) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr21).comp (Filter.tendsto_add_atTop_nat 1)
      have hlim_a : Filter.Tendsto (fun n : ℕ =>
          ![(a₁ 0 / a₁ 2) * (d 2 / d 0) ^ (n + 1), (a₁ 1 / a₁ 2) * (d 2 / d 1) ^ (n + 1), 1])
          Filter.atTop (nhds (Pi.single 2 1)) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa using (tendsto_const_nhds.mul h20)
        · simpa using (tendsto_const_nhds.mul h21)
        · simpa using tendsto_const_nhds
      have hlim_b : Filter.Tendsto (fun n : ℕ =>
          ![1, (b₁ 1 / b₁ 0) * (d 1 / d 0) ^ (n + 1), (b₁ 2 / b₁ 0) * (d 2 / d 0) ^ (n + 1)])
          Filter.atTop (nhds (Pi.single 0 1)) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa using tendsto_const_nhds
        · simpa using (tendsto_const_nhds.mul h10)
        · simpa using (tendsto_const_nhds.mul h20)
      have hlim := hcont_toQ.continuousAt.tendsto.comp (hlim_a.prodMk_nhds hlim_b)
      exact hlim.congr (fun n => (hseq_eq n).symm)
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
  -- Step 2: Use `f_B⁻ ∈ closure (U_B ∩ FlagHomog)` and `exists_flag_wall_hit_diag` to produce
  -- a flag `toQ (a₂, b₂) ∈ U_Δ ∩ FlagHomog` with `a₂ 0 = 0`, `a₂ 1 ≠ 0`, `b₂ 2 ≠ 0`!
  let uStar : Fin 3 → ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec (Pi.single 2 1)
  let ℓStar : Fin 3 → ℝ := ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec (Pi.single 0 1)
  let xStar : Fin 3 → ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec uStar
  let cStar : Fin 3 → ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec ℓStar
  have hxStar_ne : ∀ m : Fin 3, xStar m ≠ 0 := by
    intro m
    have heq : xStar m = ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)) m 2 := by
      dsimp only [xStar, uStar]
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec_single]
    rw [heq]; exact hPQ m 2
  have hcStar_ne : ∀ m : Fin 3, cStar m ≠ 0 := by
    intro m
    have heq : cStar m = ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) m 0 := by
      dsimp only [cStar, ℓStar]
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec_single]
    rw [heq]; exact hPQinv m 0
  have hdotStar : dotProduct cStar xStar = 0 := by
    dsimp only [cStar, xStar, uStar, ℓStar]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPPinv,
      Matrix.one_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hQinvQ, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_three]
  obtain ⟨i, j, hij, hpos_star, hneg_star⟩ := exists_opposite_signs_of_sum_zero
    (a := fun m => cStar m * xStar m)
    (by simpa [dotProduct, Fin.sum_univ_three] using hdotStar)
    (fun m => mul_ne_zero (hcStar_ne m) (hxStar_ne m))
  -- Open neighborhood of `f_B⁻ = (uStar, ℓStar)` preserving all 3 signs/nonzeros of `P⁻¹ *ᵥ u`.
  let U_near : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {f | (∀ m : Fin 3, ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) m ≠ 0) ∧
         0 < cStar i * ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) i ∧
         cStar j * ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) j < 0}
  have hcont_Pinv1 : Continuous (fun f : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) :=
    continuous_pi fun m => continuous_finsetSum Finset.univ fun n _ =>
      continuous_const.mul ((continuous_apply n).comp continuous_fst)
  have hUnear_open : IsOpen U_near := by
    have h1 : IsOpen {f : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        ∀ m : Fin 3, ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) m ≠ 0} := by
      have : {f : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
          ∀ m : Fin 3, ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) m ≠ 0} =
          ⋂ m : Fin 3, {f | ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) m ≠ 0} := by
        ext f; simp
      rw [this]
      exact isOpen_iInter_of_finite fun m =>
        isOpen_ne.preimage ((continuous_apply m).comp hcont_Pinv1)
    have h2 : IsOpen {f : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        0 < cStar i * ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) i} :=
      isOpen_lt continuous_const (continuous_const.mul ((continuous_apply i).comp hcont_Pinv1))
    have h3 : IsOpen {f : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        cStar j * ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1) j < 0} :=
      isOpen_lt (continuous_const.mul ((continuous_apply j).comp hcont_Pinv1)) continuous_const
    exact h1.inter (h2.inter h3)
  have hfBminus_near : toQ (Pi.single 2 1, Pi.single 0 1) ∈ U_near :=
    ⟨hxStar_ne, hpos_star, hneg_star⟩
  obtain ⟨f_near, hf_near_ok, hf_near_UB, hf_near_flag⟩ :=
    mem_closure_iff.mp hfBminus_cl U_near hUnear_open hfBminus_near
  -- Pull `U_B` to `P`-coordinates and apply `exists_flag_wall_hit_diag`!
  let toP : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    fun f => ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1,
      ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec f.2)
  have hcont_toP : Continuous toP :=
    Continuous.prodMk
      (continuous_pi fun r => continuous_finsetSum Finset.univ fun c _ =>
        continuous_const.mul ((continuous_apply c).comp continuous_fst))
      (continuous_pi fun r => continuous_finsetSum Finset.univ fun c _ =>
        continuous_const.mul ((continuous_apply c).comp continuous_snd))
  let V_B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := toP ⁻¹' U_B
  have hVB_open : IsOpen V_B := hUB_open.preimage hcont_toP
  let x_near : Fin 3 → ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f_near.1
  let c_near : Fin 3 → ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f_near.2
  have htoP_near : toP (x_near, c_near) = f_near := by
    ext m
    · change ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f_near.1)) m = f_near.1 m
      rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    · change (((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f_near.2)) m = f_near.2 m
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPinv, Matrix.transpose_one, Matrix.one_mulVec]
  have hnear_VB : (x_near, c_near) ∈ V_B := by change toP (x_near, c_near) ∈ U_B; rw [htoP_near]; exact hf_near_UB
  have hdot_near : dotProduct c_near x_near = 0 := by
    dsimp only [c_near, x_near]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    exact hf_near_flag.2.2
  have hcnear_ne : c_near ≠ 0 := by
    intro h0; apply hf_near_flag.2.1
    have := congrArg Prod.snd htoP_near; rw [← this]; simp [toP, h0]
  obtain ⟨δ, hδ_sq, hδ1, y, ξ, hyξ_VB, hy_ne, hξ_ne, hξy_dot, hwall⟩ :=
    exists_flag_wall_hit_diag Δ hΔ hnotunip P hdiag hVB_open hnear_VB hdot_near hcnear_ne
      hf_near_ok.1 hij hf_near_ok.2.1 hf_near_ok.2.2
  rcases hδ_sq with ⟨γ, hγΔ, rfl⟩
  have htoP_flag : toP (y, ξ) ∈ FlagHomog := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply hy_ne
      have := congrArg (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
      rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · intro h0; apply hξ_ne
      have := congrArg (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPinvP, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · dsimp only [toP]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPinvP,
        Matrix.one_mulVec]
      exact hξy_dot
  let f_hit := flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ ^ 2)) (toP (y, ξ))
  have hf_hit_UΔ : f_hit ∈ U_Δ := hΔ_pp (γ ^ 2) ⟨γ, hγΔ, rfl⟩ hδ1 (toP (y, ξ)) ⟨hyξ_VB, htoP_flag⟩
  -- Pull `f_hit` to `Q`-coordinates `(a_h, b_h)` and verify `a_h 0 = 0`!
  let a_h : Fin 3 → ℝ := (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f_hit.1
  let b_h : Fin 3 → ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f_hit.2
  have htoQ_ah : toQ (a_h, b_h) = f_hit := by
    ext m
    · change ((Q : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec f_hit.1)) m = f_hit.1 m
      rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
    · change (((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f_hit.2)) m = f_hit.2 m
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQQinv, Matrix.transpose_one, Matrix.one_mulVec]
  have hah0 : a_h 0 = 0 := by
    have hPγ : sl3MapMatrix ℝ (γ ^ 2) * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal P (γ ^ 2)) := by
      rw [← diagVal_eq P (hdiag (γ ^ 2) (Δ.pow_mem hγΔ 2))]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
    have h1 : a_h 0 = dotProduct ℓStar f_hit.1 := by
      dsimp only [a_h, ℓStar]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simp [dotProduct, Fin.sum_univ_three]
    rw [h1]
    have h2 : f_hit.1 = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec
        ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y) := by
      change (sl3MapMatrix ℝ (γ ^ 2)).mulVec ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec y) = _
      rw [Matrix.mulVec_mulVec, hPγ, ← Matrix.mulVec_mulVec]
    rw [h2]
    have h3 : dotProduct ℓStar ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec
        ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y)) =
        dotProduct cStar ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y) := by
      dsimp only [cStar]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rw [h3]; exact hwall
  have hf_hit_flag : f_hit ∈ FlagHomog := by
    let gR : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ ^ 2)
    have hγinv : ((gR⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (gR : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel gR)
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply htoP_flag.1
      dsimp only [f_hit, flagAct] at h0
      have := congrArg ((gR⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
      rw [Matrix.mulVec_mulVec, hγinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · intro h0; apply htoP_flag.2.1
      dsimp only [f_hit, flagAct] at h0
      have := congrArg (gR : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hγinv, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    · change dotProduct (((gR⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (toP (y, ξ)).2)
        ((gR : Matrix (Fin 3) (Fin 3) ℝ).mulVec (toP (y, ξ)).1) = 0
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hγinv,
        Matrix.one_mulVec]
      exact htoP_flag.2.2
  have hah_ne : a_h ≠ 0 := by
    intro h0; apply hf_hit_flag.1
    have := congrArg Prod.fst htoQ_ah; rw [← this]; simp [toQ, h0]
  have hbh_ne : b_h ≠ 0 := by
    intro h0; apply hf_hit_flag.2.1
    have := congrArg Prod.snd htoQ_ah; rw [← this]; simp [toQ, h0]
  have habh_dot : dotProduct b_h a_h = 0 := by
    dsimp only [a_h, b_h]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQQinv,
      Matrix.one_mulVec]
    exact hf_hit_flag.2.2
  -- Step 3: Perturb `(a_h, b_h)` inside `W_Δ ∩ {a 0 = 0, b ⬝ᵥ a = 0}` to get `a₂ 0 = 0`, `a₂ 1 ≠ 0`, `b₂ 2 ≠ 0`!
  have habh_WΔ : (a_h, b_h) ∈ W_Δ := by change toQ (a_h, b_h) ∈ U_Δ; rw [htoQ_ah]; exact hf_hit_UΔ
  obtain ⟨Vah, Vbh, hVah, hVbh, hah_mem, hbh_mem, hprodh⟩ := hWΔ_open a_h b_h habh_WΔ
  obtain ⟨rah, hrah_pos, hballah⟩ := Metric.isOpen_iff.mp hVah a_h hah_mem
  obtain ⟨rbh, hrbh_pos, hballbh⟩ := Metric.isOpen_iff.mp hVbh b_h hbh_mem
  -- First ensure `a₂ 1 ≠ 0`:
  have hex_a1 : ∃ a₂ b₂ : Fin 3 → ℝ, a₂ ∈ Vah ∧ b₂ ∈ Vbh ∧
      a₂ 0 = 0 ∧ a₂ 1 ≠ 0 ∧ b₂ 2 ≠ 0 ∧ dotProduct b₂ a₂ = 0 := by
    -- Stage 3a: Get `(a', b')` with `a' 0 = 0`, `a' 1 ≠ 0`, `b' ⬝ᵥ a' = 0` inside `ball a_h (rah/2) × ball b_h (rbh/2)`.
    have hex_step1 : ∃ a' b' : Fin 3 → ℝ,
        a' ∈ Metric.ball a_h (rah / 2) ∧ b' ∈ Metric.ball b_h (rbh / 2) ∧
        a' 0 = 0 ∧ a' 1 ≠ 0 ∧ dotProduct b' a' = 0 := by
      by_cases ha1 : a_h 1 ≠ 0
      · exact ⟨a_h, b_h, Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith),
          hah0, ha1, habh_dot⟩
      · push Not at ha1
        have ha2 : a_h 2 ≠ 0 := by
          intro h2; apply hah_ne; ext m; fin_cases m <;> assumption
        set ε : ℝ := min (rah / 4) ((rbh * |a_h 2|) / (4 * (|b_h 1| + 1)))
        have hε_pos : 0 < ε := lt_min (by linarith)
          (div_pos (mul_pos hrbh_pos (abs_pos.mpr ha2)) (by positivity))
        let a' : Fin 3 → ℝ := ![0, ε, a_h 2]
        let b' : Fin 3 → ℝ := ![b_h 0, b_h 1, b_h 2 - (b_h 1 * ε) / a_h 2]
        refine ⟨a', b', ?_, ?_, rfl, hε_pos.ne', ?_⟩
        · rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
          intro m; fin_cases m
          · simp [a', hah0]; linarith
          · simp [a', ha1, Real.dist_eq, abs_of_pos hε_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          · simp [a']; linarith
        · rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
          intro m; fin_cases m
          · simp [b']; linarith
          · simp [b']; linarith
          · change dist (b_h 2 - (b_h 1 * ε) / a_h 2) (b_h 2) < rbh / 2
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_div, abs_mul, abs_of_pos hε_pos]
            have h1 : ε ≤ (rbh * |a_h 2|) / (4 * (|b_h 1| + 1)) := min_le_right _ _
            rw [div_lt_iff₀ (abs_pos.mpr ha2)]
            have h2 : |b_h 1| * ε ≤ (|b_h 1| + 1) * ((rbh * |a_h 2|) / (4 * (|b_h 1| + 1))) :=
              mul_le_mul (by linarith) h1 hε_pos.le (by positivity)
            have hcalc : (|b_h 1| + 1) * ((rbh * |a_h 2|) / (4 * (|b_h 1| + 1))) =
                (rbh / 4) * |a_h 2| := by field_simp [show |b_h 1| + 1 ≠ 0 by positivity]
            linarith [mul_pos hrbh_pos (abs_pos.mpr ha2)]
        · have hdot_h : b_h 1 * a_h 1 + b_h 2 * a_h 2 = 0 := by
            have := habh_dot; simp only [dotProduct, Fin.sum_univ_three, hah0, mul_zero, zero_add] at this
            exact this
          rw [ha1, mul_zero, zero_add] at hdot_h
          simp only [a', b', dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add]
          field_simp [ha2]; linarith
    obtain ⟨a', b', ha'm, hb'm, ha'0, ha'1, hdot'⟩ := hex_step1
    -- Stage 3b: Ensure `b₂ 2 ≠ 0` by nudging `b' 2` and compensating `b' 1`!
    by_cases hb2 : b' 2 ≠ 0
    · refine ⟨a', b', hballah (Metric.ball_subset_ball (by linarith) ha'm),
        hballbh (Metric.ball_subset_ball (by linarith) hb'm), ha'0, ha'1, hb2, hdot'⟩
    · push Not at hb2
      set η : ℝ := min (rbh / 4) ((rbh * |a' 1|) / (4 * (|a' 2| + 1)))
      have hη_pos : 0 < η := lt_min (by linarith)
        (div_pos (mul_pos hrbh_pos (abs_pos.mpr ha'1)) (by positivity))
      let b₂ : Fin 3 → ℝ := ![b' 0, b' 1 - (η * a' 2) / a' 1, η]
      have hb₂_dist : dist b₂ b' < rbh / 2 := by
        rw [dist_pi_lt_iff (by linarith)]
        intro m; fin_cases m
        · simp [b₂]; linarith
        · change dist (b' 1 - (η * a' 2) / a' 1) (b' 1) < rbh / 2
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_div, abs_mul, abs_of_pos hη_pos]
          have h1 : η ≤ (rbh * |a' 1|) / (4 * (|a' 2| + 1)) := min_le_right _ _
          rw [div_lt_iff₀ (abs_pos.mpr ha'1)]
          have h2 : η * |a' 2| ≤ ((rbh * |a' 1|) / (4 * (|a' 2| + 1))) * (|a' 2| + 1) :=
            mul_le_mul h1 (by linarith) (abs_nonneg _) (by positivity)
          have hcalc : ((rbh * |a' 1|) / (4 * (|a' 2| + 1))) * (|a' 2| + 1) =
              (rbh / 4) * |a' 1| := by field_simp [show |a' 2| + 1 ≠ 0 by positivity]
          linarith [mul_pos hrbh_pos (abs_pos.mpr ha'1)]
        · change dist η (b' 2) < rbh / 2
          rw [hb2, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨a', b₂, hballah (Metric.ball_subset_ball (by linarith) ha'm), hballbh (by
        rw [Metric.mem_ball]
        calc dist b₂ b_h ≤ dist b₂ b' + dist b' b_h := dist_triangle _ _ _
          _ < rbh / 2 + rbh / 2 := add_lt_add hb₂_dist (Metric.mem_ball.mp hb'm)
          _ = rbh := by ring), ha'0, ha'1, hη_pos.ne', ?_⟩
      have hdot'' : b' 1 * a' 1 = 0 := by
        have := hdot'; simp only [dotProduct, Fin.sum_univ_three, ha'0, hb2, mul_zero, zero_mul,
          zero_add, add_zero] at this; exact this
      simp only [b₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha'0, mul_zero, zero_add]
      field_simp [ha'1]; linarith
  obtain ⟨a₂, b₂, ha₂_mem, hb₂_mem, ha₂0, ha₂1, hb₂2, hab₂_dot⟩ := hex_a1
  exact sweep_schubert_circle B Q d hd21 hd10 hd_ne hQQinv hQinvQ U_Δ U_B hUB_scale hB_pp
    hflagAct_Bpow Vah Vbh hVah hVbh (fun a b ha hb => hprodh (Set.mk_mem_prod ha hb))
    a₂ b₂ ha₂_mem hb₂_mem ha₂0 ha₂1 hb₂2 hab₂_dot hfBplus_cl

/-! ### Theorem 6: Full flag variety `ℱ(ℝ³)` Bruhat-wall and Schubert-circle barrier -/

/-- **Theorem 6 (Full flag variety `ℱ(ℝ³)` Bruhat-wall hit and Schubert-circle barrier)**. -/
theorem sl3_int_flag_bruhat_wall_and_schubert_barrier
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d) :
    (∀ u α : Fin 3 → ℝ, (u, α) ∈ FlagHomog →
      (∀ i : Fin 3, (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec u i ≠ 0) →
      (∀ i : Fin 3, (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec α i ≠ 0) →
      ∀ U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)), IsOpen U → (u, α) ∈ U →
        (∀ s t : ℝ, 0 < s → 0 < t → ∀ f ∈ U, (s • f.1, t • f.2) ∈ U) →
        (∃ δ ∈ squaresOf Δ, δ ≠ 1 ∧ ∃ f ∈ U ∩ FlagHomog,
          dotProduct α (flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f).1 = 0) ∧
        (∃ δ ∈ squaresOf Δ, δ ≠ 1 ∧ ∃ f ∈ U ∩ FlagHomog,
          dotProduct (flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f).2 u = 0)) ∧
    (∀ (B : Matrix.SpecialLinearGroup (Fin 3) ℝ) (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ)
      (d : Fin 3 → ℝ),
      (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) *
        (Q : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d →
      |d 2| < |d 1| → |d 1| < |d 0| →
      (∀ i j : Fin 3,
        ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)) i j ≠ 0) →
      (∀ i j : Fin 3,
        ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) i j ≠ 0) →
      ∀ U_Δ U_B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
        IsOpen U_Δ → IsOpen U_B →
        (U_Δ ∩ FlagHomog).Nonempty → (U_B ∩ FlagHomog).Nonempty →
        Disjoint (U_Δ ∩ FlagHomog) (U_B ∩ FlagHomog) →
        (∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∀ f ∈ U_Δ, (s • f.1, t • f.2) ∈ U_Δ) →
        (∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∀ f ∈ U_B, (s • f.1, t • f.2) ∈ U_B) →
        (∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ f ∈ U_B ∩ FlagHomog,
          flagAct (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) f ∈ U_Δ) →
        (∀ n : ℤ, n ≠ 0 → ∀ f ∈ U_Δ ∩ FlagHomog, flagAct (B ^ n) f ∈ U_B) →
        (∀ v : Fin 3 → ℝ,
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ FlagHomog →
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) ∈ closure U_B) ∧
        (∀ v : Fin 3 → ℝ,
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0) ∈ FlagHomog →
          (v, fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0) ∈ closure U_B)) := by
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hPdet
  have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hPdet
  constructor
  · -- Part (1): Line and plane Bruhat wall hits.
    intro u α hflag huP hαP U hU_open huαU _
    let x₀ : Fin 3 → ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec u
    let c₀ : Fin 3 → ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec α
    have hcx₀ : dotProduct c₀ x₀ = 0 := by
      dsimp only [c₀, x₀]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPPinv,
        Matrix.one_mulVec]
      exact hflag.2.2
    obtain ⟨i, j, hij, hpos, hneg⟩ := exists_opposite_signs_of_sum_zero
      (a := fun m => c₀ m * x₀ m)
      (by simpa [dotProduct, Fin.sum_univ_three] using hcx₀)
      (fun m => mul_ne_zero (hαP m) (huP m))
    let toP : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      fun f => ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1,
        ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec f.2)
    have hcont_toP : Continuous toP :=
      Continuous.prodMk
        (continuous_pi fun r => continuous_finsetSum Finset.univ fun c _ =>
          continuous_const.mul ((continuous_apply c).comp continuous_fst))
        (continuous_pi fun r => continuous_finsetSum Finset.univ fun c _ =>
          continuous_const.mul ((continuous_apply c).comp continuous_snd))
    have htoP_0 : toP (x₀, c₀) = (u, α) := by
      ext m
      · change ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec u)) m = u m
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      · change (((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec α)) m = α m
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPinv, Matrix.transpose_one, Matrix.one_mulVec]
    have htoP_flag : ∀ y ξ : Fin 3 → ℝ, y ≠ 0 → ξ ≠ 0 → dotProduct ξ y = 0 →
        toP (y, ξ) ∈ FlagHomog := by
      intro y ξ hy hξ hdot
      refine ⟨?_, ?_, ?_⟩
      · intro h0; apply hy
        have := congrArg (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
        rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
      · intro h0; apply hξ
        have := congrArg (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPinvP, Matrix.transpose_one,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
      · dsimp only [toP]
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPinvP,
          Matrix.one_mulVec]
        exact hdot
    constructor
    · -- Line Bruhat wall:
      let V : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := toP ⁻¹' U
      have hV_open : IsOpen V := hU_open.preimage hcont_toP
      have hx₀c₀ : (x₀, c₀) ∈ V := by change toP (x₀, c₀) ∈ U; rw [htoP_0]; exact huαU
      obtain ⟨δ, ⟨γ, hγΔ, rfl⟩, hδ1, y, ξ, hyξV, hy_ne, hξ_ne, hdot_yξ, hwall⟩ :=
        exists_flag_wall_hit_diag Δ hΔ hnotunip P hdiag hV_open hx₀c₀ hcx₀
          (fun h0 => hαP 0 (congrFun h0 0)) huP hij hpos hneg
      refine ⟨γ ^ 2, ⟨γ, hγΔ, rfl⟩, hδ1, toP (y, ξ), ⟨hyξV, htoP_flag y ξ hy_ne hξ_ne hdot_yξ⟩, ?_⟩
      have hPγ : sl3MapMatrix ℝ (γ ^ 2) * (P : Matrix (Fin 3) (Fin 3) ℝ) =
          (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal P (γ ^ 2)) := by
        rw [← diagVal_eq P (hdiag (γ ^ 2) (Δ.pow_mem hγΔ 2))]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
      change dotProduct α ((sl3MapMatrix ℝ (γ ^ 2)).mulVec ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec y)) = 0
      rw [Matrix.mulVec_mulVec, hPγ, ← Matrix.mulVec_mulVec]
      have hdot_eq : dotProduct α ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec
          ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y)) =
          dotProduct c₀ ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y) := by
        dsimp only [c₀]; rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rw [hdot_eq]; exact hwall
    · -- Plane Bruhat wall: dualize `(y, ξ) ↦ (ξ, y)` and replace `δ` by `δ⁻¹`!
      let V_swap : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := (fun p => toP (p.2, p.1)) ⁻¹' U
      have hVswap_open : IsOpen V_swap :=
        hU_open.preimage (hcont_toP.comp (continuous_snd.prodMk continuous_fst))
      have hc₀x₀ : (c₀, x₀) ∈ V_swap := by change toP (x₀, c₀) ∈ U; rw [htoP_0]; exact huαU
      have hx₀c₀_dot : dotProduct x₀ c₀ = 0 := by rw [dotProduct_comm]; exact hcx₀
      obtain ⟨δ, ⟨γ, hγΔ, rfl⟩, hδ1, ξ, y, hξyV, hξ_ne, hy_ne, hdot_ξy, hwall⟩ :=
        exists_flag_wall_hit_diag Δ hΔ hnotunip P hdiag hVswap_open hc₀x₀ hx₀c₀_dot
          (fun h0 => huP 0 (congrFun h0 0)) hαP hij (by linarith [mul_comm (x₀ i) (c₀ i)])
          (by linarith [mul_comm (x₀ j) (c₀ j)])
      have hγinv_sq : (γ⁻¹) ^ 2 ∈ squaresOf Δ := ⟨γ⁻¹, Δ.inv_mem hγΔ, rfl⟩
      have hγinv_ne1 : (γ⁻¹) ^ 2 ≠ 1 := by
        intro h1; apply hδ1
        rw [inv_pow] at h1; exact inv_eq_one.mp h1
      refine ⟨(γ⁻¹) ^ 2, hγinv_sq, hγinv_ne1, toP (y, ξ),
        ⟨hξyV, htoP_flag y ξ hy_ne hξ_ne (by rw [dotProduct_comm]; exact hdot_ξy)⟩, ?_⟩
      have hinv_eq : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((γ⁻¹) ^ 2))⁻¹ :
          Matrix.SpecialLinearGroup (Fin 3) ℝ) =
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ ^ 2) := by
        rw [← map_inv, inv_pow, inv_inv]
      have hPγT : (sl3MapMatrix ℝ (γ ^ 2))ᵀ * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
          (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Matrix.diagonal (diagVal P (γ ^ 2)) := by
        rw [← Matrix.transpose_mul]
        have h1 : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ (γ ^ 2) =
            Matrix.diagonal (diagVal P (γ ^ 2)) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
          rw [← diagVal_eq P (hdiag (γ ^ 2) (Δ.pow_mem hγΔ 2)), Matrix.mul_assoc, hPPinv, Matrix.mul_one]
        rw [h1, Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [flagAct, hinv_eq]
      change dotProduct ((sl3MapMatrix ℝ (γ ^ 2))ᵀ.mulVec (((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec ξ)) u = 0
      rw [Matrix.mulVec_mulVec, hPγT, ← Matrix.mulVec_mulVec]
      have hdot_eq : dotProduct (((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec
          ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec ξ)) u =
          dotProduct x₀ ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec ξ) := by
        dsimp only [x₀]
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [hdot_eq]; exact hwall
  · -- Part (2): Both Schubert circles lie in `closure U_B`!
    intro B Q d hBdiag hd21 hd10 hPQ hPQinv U_Δ U_B hUΔ_open hUB_open hUΔ_ne _ _ _ hUB_scale
      hΔ_pp hB_pp
    refine ⟨attracting_schubert_circle_in_closure Δ hΔ hnotunip P hdiag B Q d hBdiag hd21 hd10
      hPQ hPQinv U_Δ U_B hUΔ_open hUB_open hUΔ_ne hUB_scale hΔ_pp hB_pp, ?_⟩
    -- For the repelling plane `(Q⁻¹)ᵀ e₀`, conjugate by the `(0 ↔ 2)` swap matrix `S` and replace `B` by `B⁻¹`!
    let Smat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
    have hS_sq : Smat * Smat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_three]
    have hS_det : Smat.det ≠ 0 := by
      have : Smat.det = -1 := by rw [Matrix.det_fin_three]; simp [Smat]
      rw [this]; norm_num
    let S : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero Smat hS_det
    have hS_inv : (S⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = Smat := by
      have h1 : (S : Matrix (Fin 3) (Fin 3) ℝ) * Smat = 1 := hS_sq
      have h2 := Matrix.inv_eq_right_inv h1
      exact h2
    have hS_T : Smatᵀ = Smat := by ext i j; fin_cases i <;> fin_cases j <;> simp [Smat]
    let Q' : Matrix.GeneralLinearGroup (Fin 3) ℝ := Q * S
    let d' : Fin 3 → ℝ := ![(d 2)⁻¹, (d 1)⁻¹, (d 0)⁻¹]
    have hd_prod : d 0 * d 1 * d 2 = 1 := by
      have hQdet : IsUnit (Q : Matrix (Fin 3) (Fin 3) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
      have hQQinv : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.mul_nonsing_inv _ hQdet
      have hdet1 : (Matrix.diagonal d).det = 1 := by
        rw [← hBdiag, Matrix.det_mul, Matrix.det_mul, B.2, mul_one, mul_comm, ← Matrix.det_mul,
          hQQinv, Matrix.det_one]
      rw [Matrix.det_diagonal] at hdet1; simpa [Fin.prod_univ_three] using hdet1
    have hd_ne : ∀ m : Fin 3, d m ≠ 0 := by
      intro m h0; fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;>
        simp [h0] at hd_prod
    have hQ'val : (Q' : Matrix (Fin 3) (Fin 3) ℝ) = (Q : Matrix (Fin 3) (Fin 3) ℝ) * Smat := by
      change ((Q * S : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = _
      rw [Units.val_mul]; rfl
    have hQ'inv : (Q'⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = Smat * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
      have hQdet : IsUnit (Q : Matrix (Fin 3) (Fin 3) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
      have hQinvQ : (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.nonsing_inv_mul _ hQdet
      have hmul : (Smat * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) * (Q' : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
        rw [hQ'val]
        calc Smat * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * ((Q : Matrix (Fin 3) (Fin 3) ℝ) * Smat)
            = Smat * ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)) * Smat := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQinvQ, Matrix.mul_one, hS_sq]
      exact Matrix.inv_eq_left_inv hmul
    have hBinv_diag : (Q'⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
        ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (Q' : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d' := by
      have hQdet : IsUnit (Q : Matrix (Fin 3) (Fin 3) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
      have hQQinv : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.mul_nonsing_inv _ hQdet
      have hQinvQ : (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.nonsing_inv_mul _ hQdet
      let Qm : Matrix (Fin 3) (Fin 3) ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ)
      let Qmi : Matrix (Fin 3) (Fin 3) ℝ := (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
      let Bm : Matrix (Fin 3) (Fin 3) ℝ := (B : Matrix (Fin 3) (Fin 3) ℝ)
      let Bmi : Matrix (Fin 3) (Fin 3) ℝ :=
        ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      have hBinv_Q : Qmi * Bmi * Qm = Matrix.diagonal (fun m => (d m)⁻¹) := by
        have hBB : Bmi * Bm = 1 := congrArg Subtype.val (inv_mul_cancel B)
        have hmul : (Qmi * Bmi * Qm) * Matrix.diagonal d = 1 := by
          rw [← hBdiag]
          calc Qmi * Bmi * Qm * (Qmi * Bm * Qm)
              = Qmi * Bmi * (Qm * Qmi) * Bm * Qm := by simp only [Matrix.mul_assoc]
            _ = Qmi * (Bmi * Bm) * Qm := by rw [hQQinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hBB, Matrix.mul_one, hQinvQ]
        have hdi : Matrix.diagonal d * Matrix.diagonal (fun m => (d m)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hd_ne i)]
          · simp [hij]
        calc Qmi * Bmi * Qm
            = (Qmi * Bmi * Qm) * (Matrix.diagonal d * Matrix.diagonal (fun m => (d m)⁻¹)) := by
              rw [hdi, Matrix.mul_one]
          _ = ((Qmi * Bmi * Qm) * Matrix.diagonal d) * Matrix.diagonal (fun m => (d m)⁻¹) := by
              rw [← Matrix.mul_assoc]
          _ = Matrix.diagonal (fun m => (d m)⁻¹) := by rw [hmul, Matrix.one_mul]
      rw [hQ'inv, hQ'val]
      calc Smat * Qmi * Bmi * (Qm * Smat)
          = Smat * (Qmi * Bmi * Qm) * Smat := by simp only [Matrix.mul_assoc]
        _ = Smat * Matrix.diagonal (fun m => (d m)⁻¹) * Smat := by rw [hBinv_Q]
        _ = Matrix.diagonal d' := by
            ext i j; fin_cases i <;> fin_cases j <;>
              (dsimp only [Smat, d']; simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three])
    have hd'21 : |d' 2| < |d' 1| := by
      have h2 : d' 2 = (d 0)⁻¹ := rfl
      have h1 : d' 1 = (d 1)⁻¹ := rfl
      rw [h2, h1, abs_inv, abs_inv]
      exact inv_strictAnti₀ (abs_pos.mpr (hd_ne 1)) hd10
    have hd'10 : |d' 1| < |d' 0| := by
      have h1 : d' 1 = (d 1)⁻¹ := rfl
      have h0 : d' 0 = (d 2)⁻¹ := rfl
      rw [h1, h0, abs_inv, abs_inv]
      exact inv_strictAnti₀ (abs_pos.mpr (hd_ne 2)) hd21
    have hPQ' : ∀ i j : Fin 3,
        ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (Q' : Matrix (Fin 3) (Fin 3) ℝ)) i j ≠ 0 := by
      intro i j
      rw [hQ'val, ← Matrix.mul_assoc]
      fin_cases j
      · simpa [Smat, Matrix.mul_apply, Fin.sum_univ_three] using hPQ i 2
      · simpa [Smat, Matrix.mul_apply, Fin.sum_univ_three] using hPQ i 1
      · simpa [Smat, Matrix.mul_apply, Fin.sum_univ_three] using hPQ i 0
    have hPQ'inv : ∀ i j : Fin 3,
        ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ((Q'⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) i j ≠ 0 := by
      intro i j
      rw [hQ'inv, Matrix.transpose_mul, hS_T, ← Matrix.mul_assoc]
      fin_cases j
      · simpa [Smat, Matrix.mul_apply, Fin.sum_univ_three] using hPQinv i 2
      · simpa [Smat, Matrix.mul_apply, Fin.sum_univ_three] using hPQinv i 1
      · simpa [Smat, Matrix.mul_apply, Fin.sum_univ_three] using hPQinv i 0
    have hBinv_pp : ∀ n : ℤ, n ≠ 0 → ∀ f ∈ U_Δ ∩ FlagHomog, flagAct ((B⁻¹) ^ n) f ∈ U_B := by
      intro n hn f hf
      rw [_root_.inv_zpow']
      exact hB_pp (-n) (neg_ne_zero.mpr hn) f hf
    have hcol : (fun i => ((Q'⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 2) =
        (fun i => ((Q⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0) := by
      ext i
      rw [hQ'inv, Matrix.transpose_mul, hS_T]
      simp [Smat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [← hcol]
    exact attracting_schubert_circle_in_closure Δ hΔ hnotunip P hdiag B⁻¹ Q' d' hBinv_diag
      hd'21 hd'10 hPQ' hPQ'inv U_Δ U_B hUΔ_open hUB_open hUΔ_ne hUB_scale hΔ_pp hBinv_pp

end Z2Z2.FlagBarrier
