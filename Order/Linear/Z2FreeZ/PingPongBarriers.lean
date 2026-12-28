/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Dichotomy
public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Statement

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonarchimedean and Archimedean projective ping-pong barriers in `SL₃(ℤ)` (Theorems 8 & 9)

Proves:
* **Theorem 8 (`sl3_int_nonarchimedean_pingpong_barrier`)**: every `Δ ≅ ℤ² ≤ SL₃(ℤ)` enters every
  congruence neighborhood `I + p^k M₃(ℤ)` and admits no nonempty `p`-adic wandering open set in
  `ℚ_p³`.
* **Theorem 9 (`sl3_int_real_projective_pingpong_barrier`)**: for every non-unipotent
  `Δ ≅ ℤ² ≤ SL₃(ℤ)` diagonalized over `ℝ` by `P : GL₃(ℝ)`, every root-ratio logarithm map has dense
  range in `ℝ`, and `(Δ \ {1}) · U` intersects every non-coordinate projective line through a
  generic point `v₀ ∈ U`.
-/

@[expose] public section

namespace Z2Z.PingPongBarriers

open Matrix Z2Z.RankOne Z2Z.Dichotomy

/-! ### Theorem 8: Nonarchimedean integrality and `p`-adic compactness barrier -/

/-- **Theorem 8 (Nonarchimedean integrality and `p`-adic compactness barrier)**. -/
theorem sl3_int_nonarchimedean_pingpong_barrier
    (p : ℕ) [Fact p.Prime]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ))) :
    (∀ k : ℕ, ∃ γ ∈ Δ, γ ≠ 1 ∧
      ∀ i j : Fin 3, ((p : ℤ) ^ k) ∣ ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) i j) ∧
    (∀ U : Set (Fin 3 → ℚ_[p]), IsOpen U → U.Nonempty →
      ∃ γ ∈ Δ, γ ≠ 1 ∧ ∃ x ∈ U, (sl3MapMatrix ℚ_[p] γ).mulVec x ∈ U) := by
  obtain ⟨eΔ⟩ := hΔ
  have hcong : ∀ k : ℕ, ∃ γ ∈ Δ, γ ≠ 1 ∧
      ∀ i j : Fin 3, ((p : ℤ) ^ k) ∣ ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) i j := by
    intro k
    have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    have : Infinite Δ := Infinite.of_injective
      (fun n : ℤ => eΔ.symm (Multiplicative.ofAdd (n, 0)))
      (fun a b h => congrArg Prod.fst (congrArg Multiplicative.toAdd (eΔ.symm.injective h)))
    let red : Δ → Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) :=
      fun γ i j => (γ.1.1 i j : ZMod (p ^ k))
    obtain ⟨γ₁, γ₂, hne, hred⟩ := Finite.exists_ne_map_eq_of_infinite red
    refine ⟨γ₁.1 * γ₂.1⁻¹, Δ.mul_mem γ₁.2 (Δ.inv_mem γ₂.2), ?_, ?_⟩
    · intro h1
      apply hne
      apply Subtype.ext
      exact mul_inv_eq_one.mp h1
    · intro i j
      have hsub : ((γ₁.1 * γ₂.1⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) - 1 = (γ₁.1.1 - γ₂.1.1) * (γ₂.1⁻¹).1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.sub_mul]
        have hmul : γ₂.1.1 * (γ₂.1⁻¹).1 = 1 := by
          have h := congrArg Subtype.val (mul_inv_cancel γ₂.1)
          rw [Matrix.SpecialLinearGroup.coe_mul] at h
          exact h
        rw [hmul]
      rw [hsub, Matrix.mul_apply]
      apply Finset.dvd_sum
      intro m _
      apply dvd_mul_of_dvd_left
      have hm : (γ₁.1.1 i m : ZMod (p ^ k)) = (γ₂.1.1 i m : ZMod (p ^ k)) :=
        congrFun (congrFun hred i) m
      have h0 : (((γ₁.1.1 i m - γ₂.1.1 i m : ℤ) : ZMod (p ^ k))) = 0 := by
        push_cast; rw [hm, sub_self]
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ₁.1.1 i m - γ₂.1.1 i m) (p ^ k)).mp h0
      simpa using hdvd
  refine ⟨hcong, fun U hU ⟨x, hxU⟩ => ?_⟩
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε_pos, hball⟩ := hU x hxU
  set M : ℝ := max (‖x 0‖) (max (‖x 1‖) (‖x 2‖)) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max (‖x 0‖) (max (‖x 1‖) (‖x 2‖)) := le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  have hM_ge : ∀ j : Fin 3, ‖x j‖ ≤ M := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (le_max_left _ _).trans (by linarith)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos (show 0 < 3 * M by linarith))
    (inv_lt_one_of_one_lt₀ hp_gt1)
  obtain ⟨γ, hγΔ, hγ1, hdvd⟩ := hcong k
  refine ⟨γ, hγΔ, hγ1, x, hxU, hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
  intro i
  rw [dist_eq_norm]
  have hdiff_i : ((sl3MapMatrix ℚ_[p] γ).mulVec x - x) i =
      ∑ j : Fin 3, (((γ.1 - 1) i j : ℤ) : ℚ_[p]) * x j := by
    have h1 : (sl3MapMatrix ℚ_[p] γ).mulVec x - x =
        (sl3MapMatrix ℚ_[p] γ - 1).mulVec x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1]
    simp only [sl3MapMatrix, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.map_apply,
      Int.coe_castRingHom, Matrix.one_apply]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [Int.cast_sub]
  change ‖((sl3MapMatrix ℚ_[p] γ).mulVec x - x) i‖ < ε
  rw [hdiff_i]
  have hterm : ∀ j : Fin 3, ‖((((γ.1 - 1) i j : ℤ) : ℚ_[p]) * x j)‖ ≤ ((p : ℝ)⁻¹) ^ k * M := by
    intro j
    obtain ⟨q, hq⟩ := hdvd i j
    rw [norm_mul, hq]
    have hq_norm : ‖((q : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one q
    have hp_norm : ‖(((p : ℤ) ^ k : ℤ) : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ k := by
      push_cast
      rw [norm_pow, Padic.norm_p]
    have hprod_norm : ‖((((p : ℤ) ^ k * q : ℤ) : ℚ_[p]))‖ ≤ ((p : ℝ)⁻¹) ^ k := by
      rw [Int.cast_mul, norm_mul, hp_norm]
      exact (mul_le_mul_of_nonneg_left hq_norm (by positivity)).trans (mul_one _).le
    exact mul_le_mul hprod_norm (hM_ge j) (norm_nonneg _) (by positivity)
  have hsum_le : ‖∑ j : Fin 3, (((γ.1 - 1) i j : ℤ) : ℚ_[p]) * x j‖ ≤
      3 * (((p : ℝ)⁻¹) ^ k * M) := by
    rw [Fin.sum_univ_three]
    have h1 := norm_add_le
      ((((γ.1 - 1) i 0 : ℤ) : ℚ_[p]) * x 0 + (((γ.1 - 1) i 1 : ℤ) : ℚ_[p]) * x 1)
      ((((γ.1 - 1) i 2 : ℤ) : ℚ_[p]) * x 2)
    have h2 := norm_add_le
      ((((γ.1 - 1) i 0 : ℤ) : ℚ_[p]) * x 0)
      ((((γ.1 - 1) i 1 : ℤ) : ℚ_[p]) * x 1)
    linarith [hterm 0, hterm 1, hterm 2]
  have hlt : 3 * (((p : ℝ)⁻¹) ^ k * M) < ε := by
    have := mul_lt_mul_of_pos_right hk (show 0 < 3 * M by linarith)
    have hcalc : (ε / (3 * M)) * (3 * M) = ε := div_mul_cancel₀ ε (by linarith)
    linarith
  exact lt_of_le_of_lt hsum_le hlt

/-! ### Theorem 9: Archimedean root-ratio density and projective ping-pong barrier -/

/-- Any injective additive homomorphism `f : ℤ × ℤ →+ ℝ` has dense range in `ℝ`. -/
private lemma dense_range_of_injective_int_prod_int (f : ℤ × ℤ →+ ℝ)
    (hf : Function.Injective f) : Dense (Set.range f) := by
  let S : Set ℝ := {x : ℝ | 0 < x ∧ x ∈ Set.range f}
  have hS_ne : S.Nonempty := by
    have h10 : f (1, 0) ≠ 0 := fun h =>
      (by decide : ((1 : ℤ), (0 : ℤ)) ≠ 0) (hf (by rw [h, map_zero]))
    rcases lt_or_gt_of_ne h10 with hneg | hpos
    · refine ⟨f (-1, 0), ?_, ⟨(-1, 0), rfl⟩⟩
      have : f (-1, 0) = -f (1, 0) := by
        rw [show ((-1 : ℤ), (0 : ℤ)) = -((1 : ℤ), (0 : ℤ)) by ext <;> simp, map_neg]
      linarith
    · exact ⟨f (1, 0), hpos, ⟨(1, 0), rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.le⟩
  set d := sInf S
  have hd_nn : 0 ≤ d := le_csInf hS_ne (fun x hx => hx.1.le)
  by_cases hd0 : d = 0
  · rw [Metric.dense_iff]
    intro x r hr
    have hlt : d < r := by linarith
    obtain ⟨s, ⟨hs_pos, ⟨p, rfl⟩⟩, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    let k : ℤ := ⌊x / f p⌋
    refine ⟨f (k • p), ?_, ⟨k • p, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, map_zsmul, zsmul_eq_mul]
    have hlo : (k : ℝ) ≤ x / f p := Int.floor_le (x / f p)
    have hhi : x / f p < (k : ℝ) + 1 := Int.lt_floor_add_one (x / f p)
    have h1 : (k : ℝ) * f p ≤ x := (le_div_iff₀ hs_pos).mp hlo
    have h2 : x < ((k : ℝ) + 1) * f p := (div_lt_iff₀ hs_pos).mp hhi
    rw [abs_lt]
    constructor <;> linarith
  · exfalso
    have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    by_cases hd_mem : d ∈ S
    · obtain ⟨_, ⟨p₀, hp₀⟩⟩ := hd_mem
      have hmul : ∀ p : ℤ × ℤ, ∃ k : ℤ, f p = (k : ℝ) * d := by
        intro p
        let k : ℤ := ⌊f p / d⌋
        refine ⟨k, ?_⟩
        have hlo : (k : ℝ) * d ≤ f p := (le_div_iff₀ hd_pos).mp (Int.floor_le (f p / d))
        have hhi : f p < ((k : ℝ) + 1) * d :=
          (div_lt_iff₀ hd_pos).mp (Int.lt_floor_add_one (f p / d))
        by_contra hne
        have hr_pos : 0 < f p - (k : ℝ) * d :=
          lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hne).symm
        have hr_mem : f p - (k : ℝ) * d ∈ S := by
          refine ⟨hr_pos, ⟨p - k • p₀, ?_⟩⟩
          rw [map_sub, map_zsmul, zsmul_eq_mul, hp₀]
        have hd_le : d ≤ f p - (k : ℝ) * d := csInf_le hS_bdd hr_mem
        linarith
      obtain ⟨k₁, hk₁⟩ := hmul (1, 0)
      obtain ⟨k₂, hk₂⟩ := hmul (0, 1)
      have h0 : f (k₂, -k₁) = f 0 := by
        have hdecomp : (k₂, -k₁) = k₂ • ((1 : ℤ), (0 : ℤ)) + (-k₁) • ((0 : ℤ), (1 : ℤ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_zsmul, map_zsmul, hk₁, hk₂, map_zero, zsmul_eq_mul, zsmul_eq_mul]
        push_cast; ring
      have hk2_0 : k₂ = 0 := congrArg Prod.fst (hf h0)
      have hf01 : f (0, 1) = f 0 := by rw [hk₂, hk2_0, Int.cast_zero, zero_mul, map_zero]
      exact (by decide : ((0 : ℤ), (1 : ℤ)) ≠ 0) (hf hf01)
    · obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (show d < 2 * d by linarith)
      have hd_lt_s1 : d < s₁ :=
        lt_of_le_of_ne (csInf_le hS_bdd hs₁_mem) (fun h => hd_mem (h ▸ hs₁_mem))
      obtain ⟨s₂, hs₂_mem, hs₂_lt⟩ := exists_lt_of_csInf_lt hS_ne hd_lt_s1
      have hd_le_s2 : d ≤ s₂ := csInf_le hS_bdd hs₂_mem
      obtain ⟨_, ⟨p₁, rfl⟩⟩ := hs₁_mem
      obtain ⟨_, ⟨p₂, rfl⟩⟩ := hs₂_mem
      have hdiff_mem : f p₁ - f p₂ ∈ S :=
        ⟨by linarith, ⟨p₁ - p₂, map_sub f p₁ p₂⟩⟩
      have := csInf_le hS_bdd hdiff_mem
      linarith

/-- Vieta's formulas for a monic real cubic polynomial `X³ - t X² + s X - 1`. -/
private lemma cubic_vieta_real (t s α₁ α₂ α₃ : ℝ)
    (h : (Polynomial.X ^ 3 - Polynomial.C t * Polynomial.X ^ 2 +
          Polynomial.C s * Polynomial.X - 1 : Polynomial ℝ) =
         (Polynomial.X - Polynomial.C α₁) * (Polynomial.X - Polynomial.C α₂) *
         (Polynomial.X - Polynomial.C α₃)) :
    α₁ + α₂ + α₃ = t ∧ α₁ * α₂ + α₁ * α₃ + α₂ * α₃ = s := by
  have hexp : (Polynomial.X - Polynomial.C α₁) * (Polynomial.X - Polynomial.C α₂) *
      (Polynomial.X - Polynomial.C α₃) =
      Polynomial.X ^ 3 - Polynomial.C (α₁ + α₂ + α₃) * Polynomial.X ^ 2 +
      Polynomial.C (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) * Polynomial.X -
      Polynomial.C (α₁ * α₂ * α₃) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at h
  constructor
  · have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h2
    norm_num at h2
    linarith
  · have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h1
    norm_num at h1
    linarith

/-- In a rank-2 lattice `L = {(a u₁ + b u₂, a v₁ + b v₂) | a, b ∈ ℤ}` with `u₁ v₂ - u₂ v₁ ≠ 0`
and dense first-coordinate projection, for any target `u* ∈ ℝ`, `δ > 0`, and `M > 0`, there exists
`(n₁, n₂) ∈ ℤ × ℤ` with `|u(n₁, n₂) - u*| < δ` and `v(n₁, n₂) < -M`. -/
private lemma exists_lattice_near_and_very_neg {u₁ u₂ v₁ v₂ : ℝ}
    (hdet : u₁ * v₂ - u₂ * v₁ ≠ 0)
    (hdense : Dense (Set.range (fun p : ℤ × ℤ => (p.1 : ℝ) * u₁ + (p.2 : ℝ) * u₂)))
    (uStar δ M : ℝ) (hδ : 0 < δ) :
    ∃ n₁ n₂ : ℤ,
      |((n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂) - uStar| < δ ∧
      (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ < -M := by
  have hu1_ne : u₁ ≠ 0 := by
    intro h0
    by_cases hu2 : u₂ = 0
    · obtain ⟨_, hmem, ⟨p, rfl⟩⟩ :=
        hdense.inter_open_nonempty (Set.Ioo (1 : ℝ) 2) isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
      simp [h0, hu2] at hmem
      linarith
    · obtain ⟨_, hmem, ⟨p, rfl⟩⟩ := hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) |u₂|) isOpen_Ioo
        ⟨|u₂| / 2, by positivity [abs_pos.mpr hu2], by linarith [abs_pos.mpr hu2]⟩
      simp only [h0, mul_zero, zero_add] at hmem
      have hp2_ne : p.2 ≠ 0 := by
        intro hp0; rw [hp0, Int.cast_zero, zero_mul] at hmem; linarith [hmem.1]
      have hp2_ge : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hp2_ne
      have habs : |(p.2 : ℝ) * u₂| = |(p.2 : ℝ)| * |u₂| := abs_mul _ _
      rw [abs_of_pos hmem.1] at habs
      nlinarith [abs_pos.mpr hu2, hmem.2]
  -- Step 1: Pick `(a₀, b₀)` with `|u(a₀, b₀) - uStar| < δ / 2`.
  have hball0 : (Metric.ball uStar (δ / 2)).Nonempty :=
    ⟨uStar, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨_, hmem0, ⟨⟨a₀, b₀⟩, rfl⟩⟩ :=
    hdense.inter_open_nonempty (Metric.ball uStar (δ / 2)) Metric.isOpen_ball hball0
  have hu0 : |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| < δ / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hmem0
  -- Step 2: Fix `m : ℕ` (`m ≥ 1`) large enough so `m * |D / u₁|` beats everything!
  set D := u₁ * v₂ - u₂ * v₁
  have hDu_pos : 0 < |D / u₁| := abs_pos.mpr (div_ne_zero hdet hu1_ne)
  set rhs : ℝ := |M| + |v₁ / u₁| * (|uStar| + δ) + |D / u₁| * |(b₀ : ℝ)| + 1
  set m : ℕ := Nat.ceil (rhs / |D / u₁|) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : rhs < (m : ℝ) * |D / u₁| := by
    have h1 : rhs / |D / u₁| < (m : ℝ) := by
      have hceil := Nat.le_ceil (rhs / |D / u₁|)
      have h2 : (Nat.ceil (rhs / |D / u₁|) : ℝ) < (m : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (rhs / |D / u₁|) < m)
      linarith
    exact (div_lt_iff₀ hDu_pos).mp h1
  -- Step 3: Pick `(a, b) ∈ ℤ × ℤ` with `0 < a * u₁ + b * u₂ < min (δ / (2 * m)) |u₁|`!
  set ε : ℝ := min (δ / (2 * (m : ℝ))) |u₁|
  have hε_pos : 0 < ε := lt_min (div_pos hδ (by positivity)) (abs_pos.mpr hu1_ne)
  have hopenIoo : IsOpen (Set.Ioo (0 : ℝ) ε) := isOpen_Ioo
  have hneIoo : (Set.Ioo (0 : ℝ) ε).Nonempty := ⟨ε / 2, by constructor <;> linarith⟩
  obtain ⟨_, hmemIoo, ⟨⟨a, b⟩, rfl⟩⟩ := hdense.inter_open_nonempty _ hopenIoo hneIoo
  have huab_pos : 0 < (a : ℝ) * u₁ + (b : ℝ) * u₂ := hmemIoo.1
  have huab_lt_δ : (a : ℝ) * u₁ + (b : ℝ) * u₂ < δ / (2 * (m : ℝ)) :=
    lt_of_lt_of_le hmemIoo.2 (min_le_left _ _)
  have huab_lt_u1 : (a : ℝ) * u₁ + (b : ℝ) * u₂ < |u₁| :=
    lt_of_lt_of_le hmemIoo.2 (min_le_right _ _)
  -- Deduce `b ≠ 0` (else `0 < |a| * |u₁| < |u₁|`, impossible for `a ∈ ℤ`)!
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, Int.cast_zero, zero_mul, add_zero] at huab_pos huab_lt_u1
    have ha_ne : a ≠ 0 := by
      intro ha0; rw [ha0, Int.cast_zero, zero_mul] at huab_pos; linarith
    have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha_ne
    have hmul_abs : |(a : ℝ) * u₁| = |(a : ℝ)| * |u₁| := abs_mul _ _
    have h1 : |u₁| ≤ |(a : ℝ) * u₁| := by
      rw [hmul_abs]; nlinarith [abs_nonneg u₁]
    rw [abs_of_pos huab_pos] at h1
    linarith
  -- Choose sign `s ∈ {1, -1}` so `s * (D / u₁) * b ≤ -|D / u₁|`.
  set s : ℤ := if (D / u₁) * (b : ℝ) < 0 then 1 else -1
  have hs_abs : |(s : ℝ)| = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hsb_neg : (s : ℝ) * ((D / u₁) * (b : ℝ)) ≤ -|D / u₁| := by
    have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb_ne
    have hprod_abs : |D / u₁| ≤ |(D / u₁) * (b : ℝ)| := by
      rw [abs_mul]; nlinarith [abs_nonneg (D / u₁)]
    dsimp only [s]
    split_ifs with hlt
    · rw [abs_of_neg hlt] at hprod_abs; push_cast; linarith
    · push Not at hlt; rw [abs_of_nonneg hlt] at hprod_abs; push_cast; linarith
  -- Set `(n₁, n₂) = (a₀ + m * s * a, b₀ + m * s * b)`!
  refine ⟨a₀ + (m : ℤ) * s * a, b₀ + (m : ℤ) * s * b, ?_, ?_⟩
  · set u_val := ((a₀ + (m : ℤ) * s * a : ℤ) : ℝ) * u₁ + ((b₀ + (m : ℤ) * s * b : ℤ) : ℝ) * u₂
    have hu_split : u_val - uStar =
        (((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
        ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
      dsimp only [u_val]; push_cast; ring
    rw [hu_split]
    calc |(((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
            ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂)|
        ≤ |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| +
            |((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂)| := abs_add_le _ _
      _ = |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| +
            (m : ℝ) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
          rw [abs_mul, abs_mul, abs_of_pos hm_pos, hs_abs, mul_one, abs_of_pos huab_pos]
      _ < δ / 2 + (m : ℝ) * (δ / (2 * (m : ℝ))) := by
          gcongr
      _ = δ := by field_simp; ring
  · set u_val := ((a₀ + (m : ℤ) * s * a : ℤ) : ℝ) * u₁ + ((b₀ + (m : ℤ) * s * b : ℤ) : ℝ) * u₂
    set v_val := ((a₀ + (m : ℤ) * s * a : ℤ) : ℝ) * v₁ + ((b₀ + (m : ℤ) * s * b : ℤ) : ℝ) * v₂
    have hu_close : |u_val - uStar| < δ := by
      have hu_split : u_val - uStar =
          (((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
          ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
        dsimp only [u_val]; push_cast; ring
      rw [hu_split]
      calc |(((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
              ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂)|
          ≤ |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| +
              (m : ℝ) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
            have h1 := abs_add_le (((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar)
              (((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂))
            rw [abs_mul, abs_mul, abs_of_pos hm_pos, hs_abs, mul_one, abs_of_pos huab_pos] at h1
            exact h1
        _ < δ / 2 + (m : ℝ) * (δ / (2 * (m : ℝ))) := by gcongr
        _ = δ := by field_simp; ring
    have hu_abs : |u_val| ≤ |uStar| + δ := by
      have h1 : |u_val| - |uStar| ≤ |u_val - uStar| := abs_sub_abs_le_abs_sub u_val uStar
      linarith
    -- Exact identity: `v_val = (v₁ / u₁) * u_val + (D / u₁) * (b₀ + m * s * b)`!
    have hv_id : v_val = (v₁ / u₁) * u_val + (D / u₁) * (b₀ : ℝ) +
        (m : ℝ) * ((s : ℝ) * ((D / u₁) * (b : ℝ))) := by
      dsimp only [v_val, u_val, D]
      push_cast
      field_simp [hu1_ne]
      ring
    have hterm1 : (v₁ / u₁) * u_val ≤ |v₁ / u₁| * (|uStar| + δ) := by
      calc (v₁ / u₁) * u_val ≤ |(v₁ / u₁) * u_val| := le_abs_self _
        _ = |v₁ / u₁| * |u_val| := abs_mul _ _
        _ ≤ |v₁ / u₁| * (|uStar| + δ) := by gcongr
    have hterm2 : (D / u₁) * (b₀ : ℝ) ≤ |D / u₁| * |(b₀ : ℝ)| := by
      calc (D / u₁) * (b₀ : ℝ) ≤ |(D / u₁) * (b₀ : ℝ)| := le_abs_self _
        _ = |D / u₁| * |(b₀ : ℝ)| := abs_mul _ _
    have hterm3 : (m : ℝ) * ((s : ℝ) * ((D / u₁) * (b : ℝ))) ≤ -((m : ℝ) * |D / u₁|) := by
      have := mul_le_mul_of_nonneg_left hsb_neg hm_pos.le
      linarith
    have hM_le : -|M| ≤ -M := by linarith [le_abs_self M]
    rw [hv_id]
    dsimp only [rhs] at hm_ge
    linarith

/-- **Theorem 9 (Archimedean root-ratio density and projective ping-pong barrier)**. -/
theorem sl3_int_real_projective_pingpong_barrier
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d) :
    (∀ i j : Fin 3, i ≠ j →
      Dense {t : ℝ | ∃ γ ∈ Δ,
        t = Real.log |((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
          (P : Matrix (Fin 3) (Fin 3) ℝ)) i i /
          ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ *
          (P : Matrix (Fin 3) (Fin 3) ℝ)) j j|}) ∧
    (∀ ℓ v₀ : Fin 3 → ℝ,
      (∃ i j : Fin 3, i ≠ j ∧
        (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec ℓ i ≠ 0 ∧
        (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec ℓ j ≠ 0) →
      dotProduct ℓ v₀ = 0 →
      (∀ i : Fin 3, (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec v₀ i ≠ 0) →
      ∀ U : Set (Fin 3 → ℝ), IsOpen U → v₀ ∈ U →
        (∀ t : ℝ, 0 < t → ∀ x ∈ U, t • x ∈ U) →
        ∃ γ ∈ Δ, γ ≠ 1 ∧ ∃ w : Fin 3 → ℝ,
          w ≠ 0 ∧ dotProduct ℓ w = 0 ∧ (sl3MapMatrix ℝ γ).mulVec w ∈ U) := by
  obtain ⟨eΔ⟩ := hΔ
  have hdich : ∀ γ ∈ Δ, γ ≠ 1 →
      Irreducible (sl3MapMatrix ℚ γ).charpoly ∧
      0 < cubicDisc γ ∧
      ∀ μ₁ μ₂ : ℝ,
        Polynomial.aeval μ₁ (sl3MapMatrix ℝ γ).charpoly = 0 →
        Polynomial.aeval μ₂ (sl3MapMatrix ℝ γ).charpoly = 0 →
        |μ₁| = |μ₂| → μ₁ = μ₂ :=
    (Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ ⟨eΔ⟩).resolve_left hnotunip
  -- Diagonal entry function `diagVal γ i = (P⁻¹ * γ * P) i i`.
  let diagVal (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ) (i : Fin 3) : ℝ :=
    ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ)) i i
  have hdiag_eq : ∀ γ ∈ Δ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal (diagVal γ) := by
    intro γ hγ
    obtain ⟨d, hd⟩ := hdiag γ hγ
    have hd_eq : diagVal γ = d := by
      ext i; simp [diagVal, hd]
    rw [hd_eq, hd]
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det (P : Matrix (Fin 3) (Fin 3) ℝ)).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv (P : Matrix (Fin 3) (Fin 3) ℝ) hPdet
  have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul (P : Matrix (Fin 3) (Fin 3) ℝ) hPdet
  have hdiag_mul : ∀ γ₁ ∈ Δ, ∀ γ₂ ∈ Δ, ∀ i : Fin 3,
      diagVal (γ₁ * γ₂) i = diagVal γ₁ i * diagVal γ₂ i := by
    intro γ₁ h₁ γ₂ h₂ i
    have hmul : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ (γ₁ * γ₂) * P =
        ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ₁ * P) *
        ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ₂ * P) := by
      have hmap : sl3MapMatrix ℝ (γ₁ * γ₂) = sl3MapMatrix ℝ γ₁ * sl3MapMatrix ℝ γ₂ :=
        sl3MapMatrix_mul ℝ γ₁ γ₂
      rw [hmap]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
    rw [hdiag_eq γ₁ h₁, hdiag_eq γ₂ h₂, Matrix.diagonal_mul_diagonal] at hmul
    simpa [diagVal] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hmul
  have hdiag_one : ∀ i : Fin 3, diagVal 1 i = 1 := by
    intro i
    have h1 : sl3MapMatrix ℝ 1 = 1 := sl3MapMatrix_one ℝ
    simp [diagVal, h1, hPinvP]
  have hdiag_prod : ∀ γ ∈ Δ, diagVal γ 0 * diagVal γ 1 * diagVal γ 2 = 1 := by
    intro γ hγ
    have hdet1 : (Matrix.diagonal (diagVal γ)).det = 1 := by
      rw [← hdiag_eq γ hγ, Matrix.det_mul, Matrix.det_mul]
      have hdet_γ : (sl3MapMatrix ℝ γ).det = 1 := sl3MapMatrix_det ℝ γ
      rw [hdet_γ, mul_one, mul_comm, ← Matrix.det_mul, hPPinv, Matrix.det_one]
    rw [Matrix.det_diagonal] at hdet1
    simpa [Fin.prod_univ_three] using hdet1
  have hdiag_ne0 : ∀ γ ∈ Δ, ∀ i : Fin 3, diagVal γ i ≠ 0 := by
    intro γ hγ i h0
    have hp := hdiag_prod γ hγ
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;> simp [h0] at hp
  -- Each `diagVal γ i` is a root of `(sl3MapMatrix ℝ γ).charpoly` and all 3 are distinct for `γ ≠ 1`!
  have hdiag_charpoly : ∀ γ ∈ Δ,
      (sl3MapMatrix ℝ γ).charpoly =
        (Polynomial.X - Polynomial.C (diagVal γ 0)) *
        (Polynomial.X - Polynomial.C (diagVal γ 1)) *
        (Polynomial.X - Polynomial.C (diagVal γ 2)) := by
    intro γ hγ
    have hchar : (sl3MapMatrix ℝ γ).charpoly = (Matrix.diagonal (diagVal γ)).charpoly := by
      rw [← hdiag_eq γ hγ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    rw [hchar, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.diagonal_apply,
      Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, map_zero, neg_zero,
      mul_zero, zero_mul, sub_zero, add_zero]
  have hdiag_root : ∀ γ ∈ Δ, ∀ i : Fin 3,
      Polynomial.aeval (diagVal γ i) (sl3MapMatrix ℝ γ).charpoly = 0 := by
    intro γ hγ i
    rw [hdiag_charpoly γ hγ]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  have hdiag_abs_ne : ∀ γ ∈ Δ, γ ≠ 1 → ∀ i j : Fin 3, i ≠ j →
      |diagVal γ i| ≠ |diagVal γ j| := by
    intro γ hγ hγ1 i j hij habs
    have h2 := hdich γ hγ hγ1
    have heq : diagVal γ i = diagVal γ j :=
      h2.2.2 _ _ (hdiag_root γ hγ i) (hdiag_root γ hγ j) habs
    -- But `cubicDisc γ = ((d 0 - d 1)(d 0 - d 2)(d 1 - d 2))^2 > 0`!
    have hchar := hdiag_charpoly γ hγ
    have hexp := sl3MapMatrix_charpoly ℝ γ
    obtain ⟨hsum, hpair⟩ := cubic_vieta_real (γ.1.trace : ℝ) (principalMinors γ : ℝ)
      (diagVal γ 0) (diagVal γ 1) (diagVal γ 2) (hexp.symm.trans hchar)
    have hdisc := cubicDisc_eq_sq_prod γ hsum hpair (hdiag_prod γ hγ)
    have hdisc0 : (cubicDisc γ : ℝ) = 0 := by
      rw [hdisc]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij heq <;>
        first | exact (hij rfl).elim | (rw [heq]; ring)
    have hdisc_pos : (0 : ℝ) < (cubicDisc γ : ℝ) := by exact_mod_cast h2.2.1
    linarith
  -- Part (1): For every `i ≠ j`, the log-ratio homomorphism `ℤ × ℤ →+ ℝ` is injective, hence dense!
  have hlogRatio_hom : ∀ i j : Fin 3,
      ∃ f : ℤ × ℤ →+ ℝ,
        (∀ p, f p = Real.log |diagVal (eΔ.symm (Multiplicative.ofAdd p)).1 i /
          diagVal (eΔ.symm (Multiplicative.ofAdd p)).1 j|) ∧
        (i ≠ j → Function.Injective f) := by
    intro i j
    let f : ℤ × ℤ →+ ℝ :=
      { toFun := fun p => Real.log |diagVal (eΔ.symm (Multiplicative.ofAdd p)).1 i /
          diagVal (eΔ.symm (Multiplicative.ofAdd p)).1 j|
        map_zero' := by
          have : (eΔ.symm (Multiplicative.ofAdd (0 : ℤ × ℤ))).1 = 1 := by simp
          rw [this, hdiag_one, hdiag_one]; simp
        map_add' := fun p q => by
          rw [ofAdd_add, map_mul, Subgroup.coe_mul,
            hdiag_mul _ (eΔ.symm _).2 _ (eΔ.symm _).2 i,
            hdiag_mul _ (eΔ.symm _).2 _ (eΔ.symm _).2 j,
            mul_div_mul_comm, abs_mul,
            Real.log_mul (abs_ne_zero.mpr (div_ne_zero (hdiag_ne0 _ (eΔ.symm _).2 i)
                (hdiag_ne0 _ (eΔ.symm _).2 j)))
              (abs_ne_zero.mpr (div_ne_zero (hdiag_ne0 _ (eΔ.symm _).2 i)
                (hdiag_ne0 _ (eΔ.symm _).2 j)))] }
    refine ⟨f, fun _ => rfl, fun hij => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    set γ := (eΔ.symm (Multiplicative.ofAdd p)).1
    have hγΔ : γ ∈ Δ := (eΔ.symm _).2
    have hγ1 : γ ≠ 1 := by
      intro h1; apply hp0
      have h1' : eΔ.symm (Multiplicative.ofAdd p) = eΔ.symm 1 := by
        rw [map_one]; exact Subtype.ext h1
      exact congrArg Multiplicative.toAdd (eΔ.symm.injective h1')
    have hpos : 0 < |diagVal γ i / diagVal γ j| :=
      abs_pos.mpr (div_ne_zero (hdiag_ne0 γ hγΔ i) (hdiag_ne0 γ hγΔ j))
    have hratio1 : |diagVal γ i / diagVal γ j| = 1 := by
      have hlog0 : Real.log |diagVal γ i / diagVal γ j| = 0 := hp
      rw [← Real.exp_log hpos, hlog0, Real.exp_zero]
    rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ j))] at hratio1
    exact hdiag_abs_ne γ hγΔ hγ1 i j hij hratio1
  have hpart1 : ∀ i j : Fin 3, i ≠ j →
      Dense {t : ℝ | ∃ γ ∈ Δ, t = Real.log |diagVal γ i / diagVal γ j|} := by
    intro i j hij
    obtain ⟨f, hf_eq, hf_inj⟩ := hlogRatio_hom i j
    have hset : Set.range f = {t : ℝ | ∃ γ ∈ Δ, t = Real.log |diagVal γ i / diagVal γ j|} := by
      ext t; constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(eΔ.symm (Multiplicative.ofAdd p)).1, (eΔ.symm _).2, hf_eq p⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨Multiplicative.toAdd (eΔ ⟨γ, hγ⟩), ?_⟩
        rw [hf_eq]; simp
    rw [← hset]
    exact dense_range_of_injective_int_prod_int f (hf_inj hij)
  refine ⟨hpart1, ?_⟩
  -- Part (2): Projective ping-pong barrier over `ℝ`!
  intro ℓ v₀ ⟨i, j, hij, hci_ne, hcj_ne⟩ hℓv₀ hx₀_ne U hU hv₀U hUcone
  -- Work in the eigenbasis `x₀ = P⁻¹ *ᵥ v₀`, `c = Pᵀ *ᵥ ℓ`, `V = {x | P *ᵥ x ∈ U}`.
  set x₀ : Fin 3 → ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec v₀
  set c : Fin 3 → ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec ℓ
  have hcx₀ : dotProduct c x₀ = 0 := by
    have : dotProduct c x₀ = dotProduct ℓ v₀ := by
      dsimp only [c, x₀]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    rw [this, hℓv₀]
  let V : Set (Fin 3 → ℝ) := {x | (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec x ∈ U}
  have hV_open : IsOpen V := by
    have hcont : Continuous (fun x : Fin 3 → ℝ => (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec x) :=
      continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j)
    exact hU.preimage hcont
  have hx₀V : x₀ ∈ V := by
    change (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec v₀) ∈ U
    rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]; exact hv₀U
  rw [Metric.isOpen_iff] at hV_open
  obtain ⟨ε, hε_pos, hballV⟩ := hV_open x₀ hx₀V
  -- Pick the third index `k : Fin 3` distinct from `i` and `j`.
  obtain ⟨k, hki, hkj, hsum3⟩ :
      ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ f : Fin 3 → ℝ, ∑ m : Fin 3, f m = f i + f j + f k := by
    fin_cases i <;> fin_cases j <;>
      (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢)
    · exact (hij rfl).elim
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact (hij rfl).elim
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; ring⟩
    · exact (hij rfl).elim
  -- Helper: given `γ ∈ Δ \ {1}` with `diagVal γ m > 0` for all `m` and a vector `z ∈ V`
  -- with `z ≠ 0` and `∑ m, c m * (z m / diagVal γ m) = 0`, we immediately finish!
  have hfinish : ∀ (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ), γ ∈ Δ → γ ≠ 1 →
      (∀ m : Fin 3, 0 < diagVal γ m) →
      ∀ z : Fin 3 → ℝ, z ∈ V → z ≠ 0 →
      (c i * z i) + (c j * z j) * (diagVal γ i / diagVal γ j) +
        (c k * z k) * (diagVal γ i / diagVal γ k) = 0 →
      ∃ γ' ∈ Δ, γ' ≠ 1 ∧ ∃ w : Fin 3 → ℝ,
        w ≠ 0 ∧ dotProduct ℓ w = 0 ∧ (sl3MapMatrix ℝ γ').mulVec w ∈ U := by
    intro γ hγΔ hγ1 hpos z hzV hz0 heq
    let y : Fin 3 → ℝ := fun m => z m / diagVal γ m
    let w : Fin 3 → ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec y
    refine ⟨γ, hγΔ, hγ1, w, ?_, ?_, ?_⟩
    · intro hw0; apply hz0
      have hy0 : y = 0 := by
        have := congrArg (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec hw0
        rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      ext m
      have := congrFun hy0 m
      exact (div_eq_zero_iff.mp this).resolve_right (hpos m).ne'
    · have hdot : dotProduct ℓ w = dotProduct c y := by
        dsimp only [w, c]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hdot, dotProduct, hsum3]
      have hdi : diagVal γ i ≠ 0 := (hpos i).ne'
      have hdj : diagVal γ j ≠ 0 := (hpos j).ne'
      have hdk : diagVal γ k ≠ 0 := (hpos k).ne'
      have hscale : diagVal γ i * (c i * y i + c j * y j + c k * y k) = 0 := by
        dsimp only [y]
        have : diagVal γ i * (c i * (z i / diagVal γ i) + c j * (z j / diagVal γ j) +
            c k * (z k / diagVal γ k)) =
            (c i * z i) + (c j * z j) * (diagVal γ i / diagVal γ j) +
            (c k * z k) * (diagVal γ i / diagVal γ k) := by
          field_simp
        rw [this, heq]
      exact (mul_eq_zero.mp hscale).resolve_left hdi
    · have hact : (sl3MapMatrix ℝ γ).mulVec w = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec z := by
        have hPγ : sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
            (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal γ) := by
          rw [← hdiag_eq γ hγΔ]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
        calc (sl3MapMatrix ℝ γ).mulVec ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec y)
            = (sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ)).mulVec y := by
              rw [Matrix.mulVec_mulVec]
          _ = ((P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal γ)).mulVec y := by
              rw [hPγ]
          _ = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((Matrix.diagonal (diagVal γ)).mulVec y) := by
              rw [← Matrix.mulVec_mulVec]
          _ = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec z := by
              congr 1; ext m
              simp [y, Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hpos m).ne']
      rw [hact]; exact hzV
  -- Use squared elements `γ = η^2` (all eigenvalues strictly positive!).
  have hsq_pos : ∀ η ∈ Δ, ∀ m : Fin 3, 0 < diagVal (η ^ 2) m := by
    intro η hη m
    rw [sq, hdiag_mul η hη η hη m]
    exact mul_self_pos.mpr (hdiag_ne0 η hη m)
  have hsq_ratio : ∀ η ∈ Δ, ∀ a b : Fin 3,
      diagVal (η ^ 2) a / diagVal (η ^ 2) b =
        Real.exp (2 * Real.log |diagVal η a / diagVal η b|) := by
    intro η hη a b
    rw [sq, hdiag_mul η hη η hη a, hdiag_mul η hη η hη b, mul_div_mul_comm]
    have hpos : 0 < |diagVal η a / diagVal η b| :=
      abs_pos.mpr (div_ne_zero (hdiag_ne0 η hη a) (hdiag_ne0 η hη b))
    rw [mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hpos]
    have : (|diagVal η a / diagVal η b|) ^ (2 : ℝ) = (diagVal η a / diagVal η b) ^ 2 := by
      rw [Real.rpow_two, sq_abs]
    rw [this, sq]
  -- Case split on whether `c k = 0` or `c k ≠ 0`!
  by_cases hck0 : c k = 0
  · -- Case 1: `c k = 0`, so `c i * x₀ i + c j * x₀ j = 0`.
    have hcij : c i * x₀ i + c j * x₀ j = 0 := by
      have h1 : c i * x₀ i + c j * x₀ j + c k * x₀ k = 0 := by
        simpa [dotProduct, hsum3] using hcx₀
      rw [hck0, zero_mul, add_zero] at h1; exact h1
    -- Pick `η ∈ Δ \ {1}` with `2 * log |d_i(η)/d_j(η)|` close enough to `0` that
    -- `|x₀ i * (d_i(η²)/d_j(η²) - 1)| < ε`!
    set δ := Real.log (1 + ε / (2 * |x₀ i|))
    have hδ_pos : 0 < δ := Real.log_pos (by
      have : 0 < ε / (2 * |x₀ i|) := div_pos hε_pos (by positivity [abs_pos.mpr (hx₀_ne i)])
      linarith)
    have hdense := hpart1 i j hij
    obtain ⟨t, ht_mem, ⟨η, hηΔ, rfl⟩⟩ :=
      hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) (δ / 2)) isOpen_Ioo ⟨δ / 4, by linarith, by linarith⟩
    have hη1 : η ≠ 1 := by
      intro h1; rw [h1, hdiag_one, hdiag_one, div_one, abs_one, Real.log_one] at ht_mem
      linarith [ht_mem.1]
    have hηsq1 : η ^ 2 ≠ 1 := by
      intro h1
      have h2 := congrArg (fun g => diagVal g i / diagVal g j) h1
      rw [hsq_ratio η hηΔ i j, hdiag_one, hdiag_one, div_one] at h2
      have hlog0 : 2 * Real.log |diagVal η i / diagVal η j| = 0 :=
        Real.exp_injective (by rw [h2, Real.exp_zero])
      linarith [ht_mem.1]
    set R := diagVal (η ^ 2) i / diagVal (η ^ 2) j
    have hR_gt1 : 1 < R := by
      dsimp only [R]; rw [hsq_ratio η hηΔ i j]; exact Real.one_lt_exp_iff.mpr (by linarith [ht_mem.1])
    have hR_lt : R < 1 + ε / (2 * |x₀ i|) := by
      dsimp only [R]; rw [hsq_ratio η hηΔ i j]
      have h1 : 2 * Real.log |diagVal η i / diagVal η j| < δ := by linarith [ht_mem.2]
      calc Real.exp (2 * Real.log |diagVal η i / diagVal η j|) < Real.exp δ :=
            Real.exp_lt_exp.mpr h1
        _ = 1 + ε / (2 * |x₀ i|) := Real.exp_log (by
            have : 0 < ε / (2 * |x₀ i|) := div_pos hε_pos (by positivity [abs_pos.mpr (hx₀_ne i)])
            linarith)
    -- Perturb `x₀` only at coordinate `i` to `z i = x₀ i * R`!
    let z : Fin 3 → ℝ := Function.update x₀ i (x₀ i * R)
    have hzV : z ∈ V := by
      apply hballV
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro m
      by_cases hm : m = i
      · rw [hm]
        simp only [z, Function.update_self, Real.dist_eq]
        have hsub : x₀ i * R - x₀ i = x₀ i * (R - 1) := by ring
        rw [hsub, abs_mul, abs_of_pos (show 0 < R - 1 by linarith)]
        have hlt := mul_lt_mul_of_pos_left (show R - 1 < ε / (2 * |x₀ i|) by linarith)
          (abs_pos.mpr (hx₀_ne i))
        have hcalc : |x₀ i| * (ε / (2 * |x₀ i|)) = ε / 2 := by
          have := (abs_pos.mpr (hx₀_ne i)).ne'; field_simp
        linarith
      · simp [z, Function.update_of_ne hm, hε_pos]
    have hz0 : z ≠ 0 := by
      intro h0
      have := congrFun h0 j
      simp [z, Function.update_of_ne hij.symm] at this
      exact hx₀_ne j this
    have heq : c i * z i + c j * z j * R + c k * z k * (diagVal (η ^ 2) i / diagVal (η ^ 2) k) = 0 := by
      simp only [z, Function.update_self, Function.update_of_ne hij.symm, hck0, zero_mul, add_zero]
      linear_combination R * hcij
    exact hfinish (η ^ 2) (Δ.pow_mem hηΔ 2) hηsq1 (hsq_pos η hηΔ) z hzV hz0 heq
  · -- Case 2: `c k ≠ 0` (all three `c i, c j, c k` are nonzero!).
    -- Swap `j` and `k` if needed so `A = -(c j * x₀ j) / c i` has the SAME sign as `x₀ i`!
    have hsum_AB : (-(c j * x₀ j) / c i) + (-(c k * x₀ k) / c i) = x₀ i := by
      have h1 : c i * x₀ i + c j * x₀ j + c k * x₀ k = 0 := by
        simpa [dotProduct, hsum3] using hcx₀
      field_simp [hci_ne]; linarith
    -- Prove the helper for ANY choice `(j', k')` with `{i, j', k'} = {0, 1, 2}`, `c j' ≠ 0`, `c k' ≠ 0`,
    -- and `0 < x₀ i / (-(c j' * x₀ j') / c i)`!
    have hsolve : ∀ (j' k' : Fin 3), j' ≠ i → k' ≠ i → j' ≠ k' →
        (∀ f : Fin 3 → ℝ, ∑ m : Fin 3, f m = f i + f j' + f k') →
        c j' ≠ 0 → c k' ≠ 0 →
        0 < x₀ i / (-(c j' * x₀ j') / c i) →
        ∃ γ' ∈ Δ, γ' ≠ 1 ∧ ∃ w : Fin 3 → ℝ,
          w ≠ 0 ∧ dotProduct ℓ w = 0 ∧ (sl3MapMatrix ℝ γ').mulVec w ∈ U := by
      intro j' k' hj'i hk'i hj'k' hsum3' hcj' hck' hratio_pos
      set A := -(c j' * x₀ j') / c i
      set B := -(c k' * x₀ k') / c i
      have hA_ne : A ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hcj' (hx₀_ne j'))) hci_ne
      have hB_ne : B ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hck' (hx₀_ne k'))) hci_ne
      -- Build the rank-2 log-ratio lattice `(u(p), v(p))` for `Δ²`:
      obtain ⟨fu, hfu_eq, hfu_inj⟩ := hlogRatio_hom i j'
      obtain ⟨fv, hfv_eq, _⟩ := hlogRatio_hom i k'
      set u₁ : ℝ := 2 * fu (1, 0)
      set u₂ : ℝ := 2 * fu (0, 1)
      set v₁ : ℝ := 2 * fv (1, 0)
      set v₂ : ℝ := 2 * fv (0, 1)
      have hfu_lin : ∀ n₁ n₂ : ℤ, 2 * fu (n₁, n₂) = (n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂ := by
        intro n₁ n₂
        have hdec : (n₁, n₂) = n₁ • ((1 : ℤ), (0 : ℤ)) + n₂ • ((0 : ℤ), (1 : ℤ)) := by
          ext <;> simp
        rw [hdec, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        dsimp only [u₁, u₂]; ring
      have hfv_lin : ∀ n₁ n₂ : ℤ, 2 * fv (n₁, n₂) = (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ := by
        intro n₁ n₂
        have hdec : (n₁, n₂) = n₁ • ((1 : ℤ), (0 : ℤ)) + n₂ • ((0 : ℤ), (1 : ℤ)) := by
          ext <;> simp
        rw [hdec, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        dsimp only [v₁, v₂]; ring
      -- Prove `u₁ * v₂ - u₂ * v₁ ≠ 0` using `not_finite_preimage_unit_ball`!
      have hdet_ne : u₁ * v₂ - u₂ * v₁ ≠ 0 := by
        intro hdet0
        -- Then `u` and `v` are linearly dependent: `∀ p, 2*fv p` is bounded whenever `|2*fu p| ≤ 1`,
        -- so `|log |d_m||` is bounded for ALL `m : Fin 3`, forcing bounded trace & principalMinors!
        have hu1_ne : u₁ ≠ 0 := by
          intro h0
          have : fu (1, 0) = 0 := by linarith
          exact (by decide : ((1 : ℤ), (0 : ℤ)) ≠ 0) (hfu_inj hj'i.symm (by rw [this, map_zero]))
        -- `2 * fv p = (v₁ / u₁) * (2 * fu p)` for all `p`!
        have hdep : ∀ p : ℤ × ℤ, 2 * fv p = (v₁ / u₁) * (2 * fu p) := by
          have hlin : ∀ a b c d x y : ℝ, a ≠ 0 → a * d - b * c = 0 →
              x * c + y * d = (c / a) * (x * a + y * b) := by
            intro a b c d x y ha h0; field_simp [ha]; linear_combination y * h0
          intro p
          rw [hfu_lin p.1 p.2, hfv_lin p.1 p.2]
          exact hlin u₁ u₂ v₁ v₂ p.1 p.2 hu1_ne hdet0
        -- Apply `not_finite_preimage_unit_ball` to `fu`!
        apply not_finite_preimage_unit_ball fu
        -- Show `{p | |fu p| ≤ 1}` has bounded `|log |diagVal γ m||` for all `m`, hence bounded `trace` & `principalMinors`!
        set C := 2 * (1 + |v₁ / u₁|)
        have hC_nn : 0 ≤ C := by positivity
        have hbound_d : ∀ p : ℤ × ℤ, |fu p| ≤ 1 →
            ∀ m : Fin 3, |diagVal (eΔ.symm (Multiplicative.ofAdd p)).1 m| ≤ Real.exp C := by
          intro p hp m
          set γ := (eΔ.symm (Multiplicative.ofAdd p)).1
          have hγΔ : γ ∈ Δ := (eΔ.symm _).2
          have hfu_p : |Real.log (|diagVal γ i / diagVal γ j'|)| ≤ 1 := by
            simpa [hfu_eq p] using hp
          have hfv_p : |Real.log (|diagVal γ i / diagVal γ k'|)| ≤ |v₁ / u₁| := by
            have h1 := hdep p
            have h2 : fv p = (v₁ / u₁) * fu p := by linarith
            rw [← hfv_eq p, h2, abs_mul]
            nlinarith [abs_nonneg (v₁ / u₁)]
          -- Let `L_m = Real.log |diagVal γ m|`. We know `L_i + L_{j'} + L_{k'} = 0`!
          set Li := Real.log |diagVal γ i|
          set Lj := Real.log |diagVal γ j'|
          set Lk := Real.log |diagVal γ k'|
          have hsumL : Li + Lj + Lk = 0 := by
            have hp1 : |diagVal γ i| * |diagVal γ j'| * |diagVal γ k'| = 1 := by
              have hpr := hdiag_prod γ hγΔ
              have hperm : diagVal γ i * diagVal γ j' * diagVal γ k' =
                  diagVal γ 0 * diagVal γ 1 * diagVal γ 2 := by
                fin_cases i <;> fin_cases j' <;> fin_cases k' <;>
                  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj'i hk'i hj'k' ⊢ <;>
                  first | exact (hj'i rfl).elim | exact (hk'i rfl).elim | exact (hj'k' rfl).elim | ring
              rw [← abs_mul, ← abs_mul, hperm, hpr, abs_one]
            have hlog1 := congrArg Real.log hp1
            rw [Real.log_mul (mul_ne_zero (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ i))
                (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ j'))) (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ k')),
              Real.log_mul (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ i))
                (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ j')), Real.log_one] at hlog1
            exact hlog1
          have hLiLj : |Li - Lj| ≤ 1 := by
            have : Li - Lj = Real.log |diagVal γ i / diagVal γ j'| := by
              rw [abs_div, Real.log_div (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ i))
                (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ j'))]
            rw [this]; exact hfu_p
          have hLiLk : |Li - Lk| ≤ |v₁ / u₁| := by
            have : Li - Lk = Real.log |diagVal γ i / diagVal γ k'| := by
              rw [abs_div, Real.log_div (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ i))
                (abs_ne_zero.mpr (hdiag_ne0 γ hγΔ k'))]
            rw [this]; exact hfv_p
          have hLi_le : |Li| ≤ 1 + |v₁ / u₁| := by
            have h1 := abs_le.mp hLiLj
            have h2 := abs_le.mp hLiLk
            rw [abs_le]; constructor <;> linarith
          have hLj_le : |Lj| ≤ C := by
            have h1 := abs_le.mp hLiLj
            have h2 := abs_le.mp hLi_le
            dsimp only [C]
            rw [abs_le]; constructor <;> linarith [abs_nonneg (v₁ / u₁)]
          have hLk_le : |Lk| ≤ C := by
            have h1 := abs_le.mp hLiLk
            have h2 := abs_le.mp hLi_le
            dsimp only [C]
            rw [abs_le]; constructor <;> linarith [abs_nonneg (v₁ / u₁)]
          have hLm_le : Real.log |diagVal γ m| ≤ C := by
            have hcases : m = i ∨ m = j' ∨ m = k' := by
              fin_cases i <;> fin_cases j' <;> fin_cases k' <;> fin_cases m <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj'i hk'i hj'k' ⊢ <;>
                first | exact (hj'i rfl).elim | exact (hk'i rfl).elim | exact (hj'k' rfl).elim | simp
            rcases hcases with rfl | rfl | rfl
            · have := (abs_le.mp hLi_le).2; dsimp only [C]; linarith [abs_nonneg (v₁ / u₁)]
            · exact (abs_le.mp hLj_le).2
            · exact (abs_le.mp hLk_le).2
          rw [← Real.exp_log (abs_pos.mpr (hdiag_ne0 γ hγΔ m))]
          exact Real.exp_le_exp.mpr hLm_le
        -- Bounded eigenvalues => bounded integer `(trace, principalMinors)` => finite fiber!
        set Bnd : ℤ := Nat.ceil (3 * Real.exp (2 * C)) + 1
        let box : Finset (ℤ × ℤ) := Finset.Icc (-Bnd) Bnd ×ˢ Finset.Icc (-Bnd) Bnd
        have hsub : {p : ℤ × ℤ | |fu p| ≤ 1} ⊆
            ⋃ ts ∈ (box : Set (ℤ × ℤ)),
              {p : ℤ × ℤ |
                let γ := (eΔ.symm (Multiplicative.ofAdd p)).1
                γ.1.trace = ts.1 ∧ principalMinors γ = ts.2} := by
          intro p hp
          set γ := (eΔ.symm (Multiplicative.ofAdd p)).1
          have hγΔ : γ ∈ Δ := (eΔ.symm _).2
          have h0 := hbound_d p hp 0
          have h1 := hbound_d p hp 1
          have h2 := hbound_d p hp 2
          have hchar := hdiag_charpoly γ hγΔ
          have hexp := sl3MapMatrix_charpoly ℝ γ
          obtain ⟨htr_eq', hpm_eq'⟩ := cubic_vieta_real (γ.1.trace : ℝ) (principalMinors γ : ℝ)
            (diagVal γ 0) (diagVal γ 1) (diagVal γ 2) (hexp.symm.trans hchar)
          have htr_eq : (γ.1.trace : ℝ) = diagVal γ 0 + diagVal γ 1 + diagVal γ 2 := htr_eq'.symm
          have hpm_eq : (principalMinors γ : ℝ) =
              diagVal γ 0 * diagVal γ 1 + diagVal γ 0 * diagVal γ 2 + diagVal γ 1 * diagVal γ 2 :=
            hpm_eq'.symm
          have hexp_le : Real.exp C ≤ Real.exp (2 * C) := Real.exp_le_exp.mpr (by linarith)
          have hBnd_ge : 3 * Real.exp (2 * C) ≤ (Bnd : ℝ) := by
            have h1' := Nat.le_ceil (3 * Real.exp (2 * C))
            dsimp only [Bnd]; push_cast; linarith
          have htr_le : |(γ.1.trace : ℝ)| ≤ (Bnd : ℝ) := by
            rw [htr_eq]
            calc |diagVal γ 0 + diagVal γ 1 + diagVal γ 2|
                ≤ |diagVal γ 0 + diagVal γ 1| + |diagVal γ 2| := abs_add_le _ _
              _ ≤ |diagVal γ 0| + |diagVal γ 1| + |diagVal γ 2| := by linarith [abs_add_le (diagVal γ 0) (diagVal γ 1)]
              _ ≤ Real.exp C + Real.exp C + Real.exp C := by linarith
              _ ≤ (Bnd : ℝ) := by linarith
          have hpm_le : |(principalMinors γ : ℝ)| ≤ (Bnd : ℝ) := by
            rw [hpm_eq]
            have hsq_exp : Real.exp C * Real.exp C = Real.exp (2 * C) := by
              rw [← Real.exp_add]; ring_nf
            have h01 : |diagVal γ 0 * diagVal γ 1| ≤ Real.exp (2 * C) := by
              rw [abs_mul, ← hsq_exp]; exact mul_le_mul h0 h1 (abs_nonneg _) (Real.exp_pos C).le
            have h02 : |diagVal γ 0 * diagVal γ 2| ≤ Real.exp (2 * C) := by
              rw [abs_mul, ← hsq_exp]; exact mul_le_mul h0 h2 (abs_nonneg _) (Real.exp_pos C).le
            have h12 : |diagVal γ 1 * diagVal γ 2| ≤ Real.exp (2 * C) := by
              rw [abs_mul, ← hsq_exp]; exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos C).le
            calc |diagVal γ 0 * diagVal γ 1 + diagVal γ 0 * diagVal γ 2 + diagVal γ 1 * diagVal γ 2|
                ≤ |diagVal γ 0 * diagVal γ 1 + diagVal γ 0 * diagVal γ 2| + |diagVal γ 1 * diagVal γ 2| := abs_add_le _ _
              _ ≤ |diagVal γ 0 * diagVal γ 1| + |diagVal γ 0 * diagVal γ 2| + |diagVal γ 1 * diagVal γ 2| := by
                  linarith [abs_add_le (diagVal γ 0 * diagVal γ 1) (diagVal γ 0 * diagVal γ 2)]
              _ ≤ (Bnd : ℝ) := by linarith
          have htr_Z : |γ.1.trace| ≤ Bnd := by exact_mod_cast htr_le
          have hpm_Z : |principalMinors γ| ≤ Bnd := by exact_mod_cast hpm_le
          refine Set.mem_iUnion₂.mpr ⟨(γ.1.trace, principalMinors γ), ?_, rfl, rfl⟩
          simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
          exact ⟨abs_le.mp htr_Z, abs_le.mp hpm_Z⟩
        refine Set.Finite.subset ?_ hsub
        refine (box.finite_toSet).biUnion fun ts _ => ?_
        -- Each `(t, s)` fiber injects via `p ↦ diagVal γ 0` into the root set of `X³ - t X² + s X - 1`!
        let poly : Polynomial ℝ :=
          Polynomial.X ^ 3 - Polynomial.C (ts.1 : ℝ) * Polynomial.X ^ 2 +
            Polynomial.C (ts.2 : ℝ) * Polynomial.X - 1
        have hpoly_ne : poly ≠ 0 := by
          intro h0
          have h3 := congrArg (fun P => P.coeff 3) h0
          simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
            Polynomial.coeff_zero] at h3
          norm_num at h3
        let mapR : ℤ × ℤ → ℝ := fun p => diagVal (eΔ.symm (Multiplicative.ofAdd p)).1 0
        have hmapR_inj : Function.Injective mapR := by
          intro p q hpq
          by_contra hne
          set γ := (eΔ.symm (Multiplicative.ofAdd (p - q))).1
          have hγΔ : γ ∈ Δ := (eΔ.symm _).2
          have hγ1 : γ ≠ 1 := by
            intro h1; apply hne
            have h1' : eΔ.symm (Multiplicative.ofAdd (p - q)) = eΔ.symm 1 := by
              rw [map_one]; exact Subtype.ext h1
            exact sub_eq_zero.mp (congrArg Multiplicative.toAdd (eΔ.symm.injective h1'))
          have hd0_1 : diagVal γ 0 = 1 := by
            have hmul : (eΔ.symm (Multiplicative.ofAdd (p - q))).1 *
                (eΔ.symm (Multiplicative.ofAdd q)).1 =
                (eΔ.symm (Multiplicative.ofAdd p)).1 := by
              rw [← Subgroup.coe_mul, ← map_mul, ← ofAdd_add, sub_add_cancel]
            have hdm := hdiag_mul γ hγΔ (eΔ.symm (Multiplicative.ofAdd q)).1
              (eΔ.symm (Multiplicative.ofAdd q)).2 0
            rw [hmul] at hdm
            exact mul_right_cancel₀ (hdiag_ne0 _ (eΔ.symm (Multiplicative.ofAdd q)).2 0)
              (by rw [one_mul]; exact hdm.symm.trans hpq)
          -- `1` is a root of `(sl3MapMatrix ℝ γ).charpoly`, hence of `(sl3MapMatrix ℚ γ).charpoly`!
          have hrootR := hdiag_root γ hγΔ 0
          rw [hd0_1] at hrootR
          have hrootQ : (sl3MapMatrix ℚ γ).charpoly.eval 1 = 0 := by
            have h1 : (((sl3MapMatrix ℚ γ).charpoly.eval 1 : ℚ) : ℝ) = 0 := by
              rw [sl3MapMatrix_charpoly ℝ γ] at hrootR
              rw [sl3MapMatrix_charpoly ℚ γ]
              simpa using hrootR
            exact_mod_cast h1
          have hirr := (hdich γ hγΔ hγ1).1
          obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hrootQ
          rcases hirr.isUnit_or_isUnit hq' with hu1 | hu2
          · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
            rw [Polynomial.natDegree_X_sub_C] at this; omega
          · have hdeg3 : (sl3MapMatrix ℚ γ).charpoly.natDegree = 3 := by
              rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
            have h1 := congrArg Polynomial.natDegree hq'
            rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hu2.ne_zero,
              Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1
            omega
        refine Set.Finite.of_finite_image ?_ hmapR_inj.injOn
        refine (poly.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨p, ⟨ht, hs⟩, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
          Polynomial.IsRoot.def]
        have hr := hdiag_root _ (eΔ.symm (Multiplicative.ofAdd p)).2 0
        rw [sl3MapMatrix_charpoly ℝ _, ht, hs] at hr
        simpa [poly, mapR] using hr
      -- Now apply `exists_lattice_near_and_very_neg`!
      have hdense_u : Dense (Set.range (fun p : ℤ × ℤ => (p.1 : ℝ) * u₁ + (p.2 : ℝ) * u₂)) := by
        have hdense_fu := dense_range_of_injective_int_prod_int fu (hfu_inj hj'i.symm)
        rw [Metric.dense_iff] at hdense_fu ⊢
        intro x r hr
        obtain ⟨y, hy_ball, ⟨⟨a, b⟩, rfl⟩⟩ := hdense_fu (x / 2) (r / 2) (by linarith)
        refine ⟨(a : ℝ) * u₁ + (b : ℝ) * u₂, ?_, ⟨(a, b), rfl⟩⟩
        rw [Metric.mem_ball, Real.dist_eq] at hy_ball ⊢
        rw [← hfu_lin a b]
        have : |2 * fu (a, b) - x| = 2 * |fu (a, b) - x / 2| := by
          rw [show 2 * fu (a, b) - x = 2 * (fu (a, b) - x / 2) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      set uStar : ℝ := Real.log (x₀ i / A)
      set δu : ℝ := Real.log (1 + ε / (4 * |x₀ i|))
      have hδu_pos : 0 < δu := Real.log_pos (by
        have : 0 < ε / (4 * |x₀ i|) := div_pos hε_pos (by positivity [abs_pos.mpr (hx₀_ne i)])
        linarith)
      set Mv : ℝ := max 1 (-Real.log (ε / (4 * |B|)))
      obtain ⟨n₁, n₂, hu_near, hv_neg⟩ :=
        exists_lattice_near_and_very_neg hdet_ne hdense_u uStar δu Mv hδu_pos
      set η := (eΔ.symm (Multiplicative.ofAdd (n₁, n₂))).1
      have hηΔ : η ∈ Δ := (eΔ.symm _).2
      set γ := η ^ 2
      have hγΔ : γ ∈ Δ := Δ.pow_mem hηΔ 2
      -- Check `γ ≠ 1` (because `v_val < -Mv ≤ -1 < 0`, so `d_i(γ)/d_{k'}(γ) < 1`)!
      have hγ1 : γ ≠ 1 := by
        intro h1
        have hrat := hsq_ratio η hηΔ i k'
        dsimp only [γ] at h1
        rw [h1, hdiag_one, hdiag_one, div_one] at hrat
        have hv_eq : 2 * Real.log |diagVal η i / diagVal η k'| = (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ := by
          rw [← hfv_eq (n₁, n₂), hfv_lin n₁ n₂]
        rw [hv_eq] at hrat
        have h0 : (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ = 0 :=
          Real.exp_injective (by rw [← hrat, Real.exp_zero])
        have hMv1 : 1 ≤ Mv := le_max_left _ _
        linarith
      -- Compute `z i = A * (d_i(γ)/d_{j'}(γ)) + B * (d_i(γ)/d_{k'}(γ))` and show `|z i - x₀ i| < ε`!
      set Rj := diagVal γ i / diagVal γ j'
      set Rk := diagVal γ i / diagVal γ k'
      have hRj_eq : Rj = Real.exp ((n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂) := by
        dsimp only [Rj, γ]
        rw [hsq_ratio η hηΔ i j', ← hfu_eq (n₁, n₂), hfu_lin n₁ n₂]
      have hRk_eq : Rk = Real.exp ((n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂) := by
        dsimp only [Rk, γ]
        rw [hsq_ratio η hηΔ i k', ← hfv_eq (n₁, n₂), hfv_lin n₁ n₂]
      have htermA : |A * Rj - x₀ i| < ε / 2 := by
        have h1 : A * Rj - x₀ i =
            x₀ i * (Real.exp (((n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂) - uStar) - 1) := by
          rw [hRj_eq, Real.exp_sub]
          dsimp only [uStar]
          rw [Real.exp_log hratio_pos]
          field_simp [hA_ne, hx₀_ne i]
        rw [h1, abs_mul]
        set d := ((n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂) - uStar
        have hd_lt : |d| < δu := hu_near
        have hexp_bound : |Real.exp d - 1| < ε / (2 * |x₀ i|) := by
          have hpos_r : 0 < ε / (4 * |x₀ i|) :=
            div_pos hε_pos (by positivity [abs_pos.mpr (hx₀_ne i)])
          have hhi : Real.exp d < 1 + ε / (4 * |x₀ i|) := by
            calc Real.exp d < Real.exp δu := Real.exp_lt_exp.mpr (abs_lt.mp hd_lt).2
              _ = 1 + ε / (4 * |x₀ i|) := Real.exp_log (by linarith)
          have hlo : (1 + ε / (4 * |x₀ i|))⁻¹ < Real.exp d := by
            have h1' : -δu < d := (abs_lt.mp hd_lt).1
            calc (1 + ε / (4 * |x₀ i|))⁻¹ = (Real.exp δu)⁻¹ := by
                  rw [Real.exp_log (by linarith)]
              _ = Real.exp (-δu) := (Real.exp_neg δu).symm
              _ < Real.exp d := Real.exp_lt_exp.mpr h1'
          have hinv_ge : 1 - ε / (4 * |x₀ i|) < (1 + ε / (4 * |x₀ i|))⁻¹ := by
            have hdenom : 0 < 1 + ε / (4 * |x₀ i|) := by linarith
            rw [← one_div, lt_div_iff₀ hdenom]
            nlinarith
          have hhalf : ε / (4 * |x₀ i|) = (ε / (2 * |x₀ i|)) / 2 := by ring
          rw [abs_lt]
          constructor <;> linarith
        have hlt := mul_lt_mul_of_pos_left hexp_bound (abs_pos.mpr (hx₀_ne i))
        have hcalc : |x₀ i| * (ε / (2 * |x₀ i|)) = ε / 2 := by
          have := (abs_pos.mpr (hx₀_ne i)).ne'; field_simp
        linarith
      have htermB : |B * Rk| < ε / 4 := by
        rw [hRk_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hlog_lt : (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ < Real.log (ε / (4 * |B|)) := by
          have h1 : -Real.log (ε / (4 * |B|)) ≤ Mv := le_max_right _ _
          linarith
        have hexp_lt : Real.exp ((n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂) < ε / (4 * |B|) := by
          calc Real.exp ((n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂) < Real.exp (Real.log (ε / (4 * |B|))) :=
                Real.exp_lt_exp.mpr hlog_lt
            _ = ε / (4 * |B|) := Real.exp_log (div_pos hε_pos (by positivity [abs_pos.mpr hB_ne]))
        have hlt := mul_lt_mul_of_pos_left hexp_lt (abs_pos.mpr hB_ne)
        have hcalc : |B| * (ε / (4 * |B|)) = ε / 4 := by
          have := (abs_pos.mpr hB_ne).ne'; field_simp
        linarith
      let z : Fin 3 → ℝ := Function.update x₀ i (A * Rj + B * Rk)
      have hzV : z ∈ V := by
        apply hballV
        rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
        intro m
        by_cases hm : m = i
        · subst hm
          simp only [z, Function.update_self, Real.dist_eq]
          have htri : |(A * Rj + B * Rk) - x₀ m| ≤ |A * Rj - x₀ m| + |B * Rk| := by
            have : (A * Rj + B * Rk) - x₀ m = (A * Rj - x₀ m) + B * Rk := by ring
            rw [this]; exact abs_add_le _ _
          linarith
        · simp [z, Function.update_of_ne hm, hε_pos]
      have hz0 : z ≠ 0 := by
        intro h0
        have := congrFun h0 j'
        simp [z, Function.update_of_ne hj'i] at this
        exact hx₀_ne j' this
      -- Now use `hfinish` (Wait: `hfinish` used `j, k`, so inline the 10-line finish for `j', k'`)!
      let y : Fin 3 → ℝ := fun m => z m / diagVal γ m
      let w : Fin 3 → ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec y
      have hpos := hsq_pos η hηΔ
      refine ⟨γ, hγΔ, hγ1, w, ?_, ?_, ?_⟩
      · intro hw0; apply hz0
        have hy0 : y = 0 := by
          have := congrArg (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec hw0
          rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        ext m; exact (div_eq_zero_iff.mp (congrFun hy0 m)).resolve_right (hpos m).ne'
      · have hdot : dotProduct ℓ w = dotProduct c y := by
          dsimp only [w, c]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [hdot, dotProduct, hsum3']
        have hdi : diagVal γ i ≠ 0 := (hpos i).ne'
        have hdj' : diagVal γ j' ≠ 0 := (hpos j').ne'
        have hdk' : diagVal γ k' ≠ 0 := (hpos k').ne'
        have hscale : diagVal γ i * (c i * y i + c j' * y j' + c k' * y k') = 0 := by
          dsimp only [y, z]
          rw [Function.update_self, Function.update_of_ne hj'i, Function.update_of_ne hk'i]
          dsimp only [A, B, Rj, Rk]
          field_simp [hci_ne, hdi, hdj', hdk']; ring
        exact (mul_eq_zero.mp hscale).resolve_left hdi
      · have hact : (sl3MapMatrix ℝ γ).mulVec w = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec z := by
          have hPγ : sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
              (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal γ) := by
            rw [← hdiag_eq γ hγΔ]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
          calc (sl3MapMatrix ℝ γ).mulVec ((P : Matrix (Fin 3) (Fin 3) ℝ).mulVec y)
              = (sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ)).mulVec y := by
                rw [Matrix.mulVec_mulVec]
            _ = ((P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal γ)).mulVec y := by
                rw [hPγ]
            _ = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((Matrix.diagonal (diagVal γ)).mulVec y) := by
                rw [← Matrix.mulVec_mulVec]
            _ = (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec z := by
                congr 1; ext m
                dsimp only [y, γ]
                rw [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hpos m).ne']
        rw [hact]; exact hzV
    -- Since `A + B = x₀ i ≠ 0`, either `x₀ i / A > 0` or `x₀ i / B > 0`!
    set A := -(c j * x₀ j) / c i
    set B := -(c k * x₀ k) / c i
    have hA_ne : A ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hcj_ne (hx₀_ne j))) hci_ne
    have hB_ne : B ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hck0 (hx₀_ne k))) hci_ne
    by_cases hposA : 0 < x₀ i / A
    · exact hsolve j k hij.symm hki hkj.symm hsum3 hcj_ne hck0 hposA
    · have hposB : 0 < x₀ i / B := by
        have hleA : x₀ i / A ≤ 0 := not_lt.mp hposA
        have hmulA : x₀ i * A ≤ 0 := by
          have : x₀ i * A = (x₀ i / A) * A ^ 2 := by field_simp [hA_ne]
          rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hleA (sq_nonneg A)
        have hmulB : 0 < x₀ i * B := by
          have hsq : 0 < (x₀ i) ^ 2 := sq_pos_of_ne_zero (hx₀_ne i)
          have : x₀ i * A + x₀ i * B = (x₀ i) ^ 2 := by
            rw [← mul_add, hsum_AB, sq]
          linarith
        have : x₀ i / B = (x₀ i * B) / B ^ 2 := by field_simp [hB_ne]
        rw [this]
        exact div_pos hmulB (sq_pos_of_ne_zero hB_ne)
      exact hsolve k j hki hij.symm hkj (fun f => by rw [hsum3]; ring) hck0 hcj_ne hposB

end Z2Z.PingPongBarriers
