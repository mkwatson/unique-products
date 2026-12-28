/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Barriers.Adelic
public import Order.Linear.Z2FreeZ.Barriers.LatticeUtil
public import Order.Linear.Z2FreeZ.Barriers.Statement

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete impossibility of open-set Klein ping-pong on `ℝℙ²` and `ℝℙ² × X_fin` (Theorems 3 & 5)

Proves:
* **Theorem 3 (`sl3_int_rp2_open_pingpong_impossible`)**: for every non-unipotent
  `Δ ≅ ℤ² ≤ SL₃(ℤ)` and every `B ∈ SL₃(ℝ)` whose sixth power does not commute with `Δ`, no
  disjoint nonempty open `ℝˣ`-cone-invariant sets `U_Δ, U_B ⊆ ℝ³ \ {0}` satisfy
  `(Δ⁺ \ {1}) · U_B ⊆ U_Δ` and `B^±¹ · U_Δ ⊆ U_B`.
* **Theorem 5 (`adelic_rp2_open_pingpong_impossible`)**: combining Theorems 3 and 4 eliminates
  open-set Klein ping-pong on `(ℝ³ \ {0}) × X_fin` across any family of finite places.
-/

@[expose] public section

namespace Z2Z2.RP2Barrier

open Matrix Z2Z Z2Z.Dichotomy Z2Z.RankOne Z2Z2 Z2Z2.LatticeUtil Z2Z2.Adelic

/-! ### Nonnegative inverse matrices are monomial, and their 6th powers are diagonal -/

/-- If `A, M ∈ M₃(ℝ)` both have nonnegative entries and `A * M = 1`, `M * A = 1`, then `M` is a
monomial matrix: there is a permutation `π : Equiv.Perm (Fin 3)` such that `M i j = 0` for all
`j ≠ π i`. -/
private lemma nonneg_mul_inv_monomial {A M : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hM : ∀ i j, 0 ≤ M i j)
    (hAM : A * M = 1) (hMA : M * A = 1) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i j : Fin 3, j ≠ π i → M i j = 0 := by
  have hterm_MA : ∀ i i' k : Fin 3, i ≠ i' → M i k * A k i' = 0 := by
    intro i i' k hii'
    have h0 : ∑ c : Fin 3, M i c * A c i' = 0 := by
      have := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i i') hMA
      simpa [Matrix.mul_apply, Matrix.one_apply, hii'] using this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hM i c) (hA c i')).mp h0 k
      (Finset.mem_univ k)
  have hterm_AM : ∀ j j' i : Fin 3, j ≠ j' → A j i * M i j' = 0 := by
    intro j j' i hjj'
    have h0 : ∑ c : Fin 3, A j c * M c j' = 0 := by
      have := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X j j') hAM
      simpa [Matrix.mul_apply, Matrix.one_apply, hjj'] using this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hA j c) (hM c j')).mp h0 i
      (Finset.mem_univ i)
  have hex : ∀ i : Fin 3, ∃ k : Fin 3, 0 < M i k ∧ 0 < A k i := by
    intro i
    by_contra hall
    push Not at hall
    have hsum0 : ∑ k : Fin 3, M i k * A k i = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hMk : M i k = 0
      · simp [hMk]
      · have hpos : 0 < M i k := lt_of_le_of_ne (hM i k) (Ne.symm hMk)
        have hAk0 : A k i = 0 := le_antisymm (hall k hpos) (hA k i)
        simp [hAk0]
    have hsum1 : ∑ k : Fin 3, M i k * A k i = 1 := by
      have := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i i) hMA
      simpa [Matrix.mul_apply] using this
    linarith
  choose f hfM hfA using hex
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hfeq
    by_contra hne
    have h0 := hterm_MA i₁ i₂ (f i₁) hne
    have hpos : 0 < M i₁ (f i₁) * A (f i₁) i₂ := mul_pos (hfM i₁) (hfeq ▸ hfA i₂)
    linarith
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨π, fun i j hij => ?_⟩
  have h0 := hterm_AM (f i) j i (Ne.symm hij)
  exact (mul_eq_zero.mp h0).resolve_left (hfA i).ne'

/-- If `M ∈ M₃(ℝ)` has support contained in the graph of `π : Equiv.Perm (Fin 3)`, then `M ^ 6`
is diagonal. -/
private lemma monomial_pow_six_diagonal {M : Matrix (Fin 3) (Fin 3) ℝ}
    {π : Equiv.Perm (Fin 3)} (hM : ∀ i j : Fin 3, j ≠ π i → M i j = 0) :
    ∀ i j : Fin 3, i ≠ j → (M ^ 6) i j = 0 := by
  have hpow : ∀ n : ℕ, ∀ i j : Fin 3, j ≠ (π ^ n) i → (M ^ n) i j = 0 := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hij ⊢
      exact Matrix.one_apply_ne (Ne.symm hij)
    | succ n ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = (π ^ n) i
      · subst hk
        have hj : j ≠ π ((π ^ n) i) := by
          simpa [pow_succ', Equiv.Perm.coe_mul] using hij
        rw [hM ((π ^ n) i) j hj, mul_zero]
      · rw [ih i k hk, zero_mul]
  have hπ6 : π ^ 6 = 1 := by
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [← hcard]; exact pow_card_eq_one
  intro i j hij
  apply hpow 6 i j
  rw [hπ6]; exact Ne.symm hij

/-! ### Sign-consistency lemma for open octants avoiding a hyperplane under `Δ⁺ \ {1}` -/

/-- If `W` is open and contains `x` with all coordinates nonzero (`ε m * x m > 0`), and
`ℓ · (diag(d(δ)) *ᵥ z) ≠ 0` for all `δ ∈ Δ⁺ \ {1}` and `z ∈ W`, then `m ↦ ℓ m * ε m` is
sign-consistent (either all `≥ 0` or all `≤ 0`). -/
private lemma sign_consistent_of_avoid_hyperplane
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {W : Set (Fin 3 → ℝ)} (hW_open : IsOpen W)
    {x ε : Fin 3 → ℝ} (hxW : x ∈ W) (hεx : ∀ m : Fin 3, 0 < ε m * x m)
    {ℓ : Fin 3 → ℝ}
    (havoid : ∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ z ∈ W,
      dotProduct ℓ ((Matrix.diagonal (diagVal P δ)).mulVec z) ≠ 0) :
    (∀ m : Fin 3, 0 ≤ ℓ m * ε m) ∨ (∀ m : Fin 3, ℓ m * ε m ≤ 0) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨j, hj_neg⟩, ⟨i, hi_pos⟩⟩ := hnot
  have hij : i ≠ j := by intro h; subst h; linarith
  have hε_ne : ∀ m, ε m ≠ 0 := fun m h0 => by have := hεx m; rw [h0, zero_mul] at this; linarith
  have hx_ne : ∀ m, x m ≠ 0 := fun m h0 => by have := hεx m; rw [h0, mul_zero] at this; linarith
  -- Since `ε m * x m > 0`, `ℓ m * x m` has the SAME sign as `ℓ m * ε m`!
  have hℓxi_pos : 0 < ℓ i * x i := by
    have h1 : 0 < (ℓ i * ε i) * (ε i * x i) := mul_pos hi_pos (hεx i)
    have h2 : (ℓ i * ε i) * (ε i * x i) = (ε i ^ 2) * (ℓ i * x i) := by ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg (ε i))
  have hℓxj_neg : ℓ j * x j < 0 := by
    have h1 : (ℓ j * ε j) * (ε j * x j) < 0 := mul_neg_of_neg_of_pos hj_neg (hεx j)
    have h2 : (ℓ j * ε j) * (ε j * x j) = (ε j ^ 2) * (ℓ j * x j) := by ring
    rw [h2] at h1
    exact neg_of_mul_neg_right h1 (sq_nonneg (ε j))
  have hℓi_ne : ℓ i ≠ 0 := fun h0 => by rw [h0, zero_mul] at hℓxi_pos; linarith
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
  -- Open ball around `x` inside `W`.
  rw [Metric.isOpen_iff] at hW_open
  obtain ⟨r, hr_pos, hball⟩ := hW_open x hxW
  set R : ℝ := -(ℓ j * x j) / (ℓ i * x i)
  have hR_pos : 0 < R := div_pos (by linarith) hℓxi_pos
  -- Choose tolerances `ε_R` and `η_k` so the perturbed `z_i` stays in `(x i - r, x i + r)`.
  set ε_R : ℝ := min (R / 2) ((R * r) / (4 * |x i|))
  have hεR_pos : 0 < ε_R := lt_min (by positivity) (div_pos (by positivity) (by positivity [abs_pos.mpr (hx_ne i)]))
  set M_k : ℝ := |ℓ k * x k| + 1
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
  -- Perturbed coordinate `z_i`:
  set z_i : ℝ := (-(ℓ j * x j) - (ℓ k * x k) * ρkj) / (ℓ i * ρij)
  have hzi_dist : |z_i - x i| < r := by
    have hnum_id : z_i - x i =
        ((-(ℓ j * x j) - (ℓ i * x i) * ρij) - (ℓ k * x k) * ρkj) / (ℓ i * ρij) := by
      dsimp only [z_i]; field_simp [hℓi_ne, hρij_pos.ne']; ring
    have hR_mul : -(ℓ j * x j) = (ℓ i * x i) * R := by
      dsimp only [R]; field_simp [hℓi_ne, hx_ne i]
    have hsplit : z_i - x i = (x i * (R - ρij)) / ρij - ((ℓ k * x k) * ρkj) / (ℓ i * ρij) := by
      rw [hnum_id, hR_mul]; field_simp [hℓi_ne, hρij_pos.ne']
    rw [hsplit]
    have hterm1 : |(x i * (R - ρij)) / ρij| < r / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hρij_pos, abs_sub_comm]
      have h1 : |ρij - R| < (R * r) / (4 * |x i|) := lt_of_lt_of_le hratio_ij (min_le_right _ _)
      have hnum : |x i| * |ρij - R| < (R * r) / 4 := by
        have := mul_lt_mul_of_pos_left h1 (abs_pos.mpr (hx_ne i))
        have hcalc : |x i| * ((R * r) / (4 * |x i|)) = (R * r) / 4 := by
          field_simp [abs_ne_zero.mpr (hx_ne i)]
        linarith
      rw [div_lt_iff₀ hρij_pos]
      nlinarith
    have hterm2 : |((ℓ k * x k) * ρkj) / (ℓ i * ρij)| < r / 2 := by
      rw [abs_div, abs_mul (ℓ k * x k) ρkj, abs_mul (ℓ i) ρij,
        abs_of_pos hρkj_pos, abs_of_pos hρij_pos]
      have h1 : |ℓ k * x k| * ρkj < M_k * η_k := by
        calc |ℓ k * x k| * ρkj ≤ M_k * ρkj := by
              apply mul_le_mul_of_nonneg_right _ hρkj_pos.le; dsimp only [M_k]; linarith
          _ < M_k * η_k := mul_lt_mul_of_pos_left hratio_kj hMk_pos
      have hcalc : M_k * η_k = (r / 2) * (|ℓ i| * (R / 2)) := by
        dsimp only [η_k]; field_simp [hMk_pos.ne']
      have hden : |ℓ i| * (R / 2) < |ℓ i| * ρij :=
        mul_lt_mul_of_pos_left hρij_ge (abs_pos.mpr hℓi_ne)
      rw [div_lt_iff₀ (mul_pos (abs_pos.mpr hℓi_ne) hρij_pos)]
      nlinarith
    calc |(x i * (R - ρij)) / ρij - ((ℓ k * x k) * ρkj) / (ℓ i * ρij)|
        ≤ |(x i * (R - ρij)) / ρij| + |((ℓ k * x k) * ρkj) / (ℓ i * ρij)| := abs_sub _ _
      _ < r / 2 + r / 2 := add_lt_add hterm1 hterm2
      _ = r := by ring
  let z : Fin 3 → ℝ := Function.update x i z_i
  have hzW : z ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro m
    by_cases hm : m = i
    · subst hm; simpa [z, Real.dist_eq] using hzi_dist
    · simp [z, hm, hr_pos]
  apply havoid (γ ^ 2) ⟨γ, hγΔ, rfl⟩ hδ1 z hzW
  rw [dotProduct, hsum3]
  simp only [Matrix.mulVec_diagonal, z, Function.update_self, Function.update_of_ne hij.symm,
    Function.update_of_ne hki]
  have hdj_ne : diagVal P (γ ^ 2) j ≠ 0 := (hd_pos j).ne'
  have hdi_eq : diagVal P (γ ^ 2) i = ρij * diagVal P (γ ^ 2) j := by
    dsimp only [ρij]; field_simp [hdj_ne]
  have hdk_eq : diagVal P (γ ^ 2) k = ρkj * diagVal P (γ ^ 2) j := by
    dsimp only [ρkj]; field_simp [hdj_ne]
  rw [hdi_eq, hdk_eq]
  dsimp only [z_i]
  field_simp [hℓi_ne, hρij_pos.ne']
  ring

/-! ### Theorem 3: Complete impossibility of open-set Klein ping-pong on `ℝℙ²` -/

/-- **Theorem 3 (Complete impossibility of open-set Klein ping-pong on `ℝℙ²`)**. -/
theorem sl3_int_rp2_open_pingpong_impossible
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hBnc : ∃ γ ∈ Δ,
      (B ^ 6 : Matrix.SpecialLinearGroup (Fin 3) ℝ) *
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ≠
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * (B ^ 6)) :
    ¬ ∃ U_Δ U_B : Set (Fin 3 → ℝ),
      IsOpen U_Δ ∧ IsOpen U_B ∧
      U_Δ.Nonempty ∧ U_B.Nonempty ∧
      Disjoint U_Δ U_B ∧
      (∀ x ∈ U_Δ, x ≠ 0) ∧ (∀ x ∈ U_B, x ≠ 0) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ x ∈ U_Δ, c • x ∈ U_Δ) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ x ∈ U_B, c • x ∈ U_B) ∧
      (∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ x ∈ U_B, (sl3MapMatrix ℝ δ).mulVec x ∈ U_Δ) ∧
      (∀ x ∈ U_Δ, (B : Matrix (Fin 3) (Fin 3) ℝ).mulVec x ∈ U_B) ∧
      (∀ x ∈ U_Δ, ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec x ∈ U_B) := by
  rintro ⟨U_Δ, U_B, hUΔ_open, hUB_open, _, hUB_ne, hdisj, _, hUB_nz,
    hUΔ_cone, hUB_cone, hΔ_pp, hB_pp, hBinv_pp⟩
  obtain ⟨P, hdiag⟩ := exists_simultaneous_diag_real Δ hΔ hnotunip
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hPdet
  have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hPdet
  -- Pull back `U_Δ, U_B` and `B` to the `P`-eigenbasis!
  let V_Δ : Set (Fin 3 → ℝ) := {v | (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec v ∈ U_Δ}
  let V_B : Set (Fin 3 → ℝ) := {v | (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec v ∈ U_B}
  let Btilde : Matrix (Fin 3) (Fin 3) ℝ :=
    (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ)
  let BtildeInv : Matrix (Fin 3) (Fin 3) ℝ :=
    (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
      ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      (P : Matrix (Fin 3) (Fin 3) ℝ)
  have hBtilde_mul_inv : Btilde * BtildeInv = 1 := by
    have hBB : (B : Matrix (Fin 3) (Fin 3) ℝ) *
        ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel B)
    let Pm : Matrix (Fin 3) (Fin 3) ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)
    let Pmi : Matrix (Fin 3) (Fin 3) ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
    let Bm : Matrix (Fin 3) (Fin 3) ℝ := (B : Matrix (Fin 3) (Fin 3) ℝ)
    let Bmi : Matrix (Fin 3) (Fin 3) ℝ :=
      ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
    change (Pmi * Bm * Pm) * (Pmi * Bmi * Pm) = 1
    calc Pmi * Bm * Pm * (Pmi * Bmi * Pm)
        = Pmi * Bm * (Pm * Pmi) * Bmi * Pm := by simp only [Matrix.mul_assoc]
      _ = Pmi * (Bm * Bmi) * Pm := by rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBB, Matrix.mul_one, hPinvP]
  have hBtildeInv_mul : BtildeInv * Btilde = 1 := by
    have hBB : ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (B : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel B)
    let Pm : Matrix (Fin 3) (Fin 3) ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)
    let Pmi : Matrix (Fin 3) (Fin 3) ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
    let Bm : Matrix (Fin 3) (Fin 3) ℝ := (B : Matrix (Fin 3) (Fin 3) ℝ)
    let Bmi : Matrix (Fin 3) (Fin 3) ℝ :=
      ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
    change (Pmi * Bmi * Pm) * (Pmi * Bm * Pm) = 1
    calc Pmi * Bmi * Pm * (Pmi * Bm * Pm)
        = Pmi * Bmi * (Pm * Pmi) * Bm * Pm := by simp only [Matrix.mul_assoc]
      _ = Pmi * (Bmi * Bm) * Pm := by rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBB, Matrix.mul_one, hPinvP]
  have hcontP : Continuous (fun v : Fin 3 → ℝ => (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (continuous_apply j)
  have hVΔ_open : IsOpen V_Δ := hUΔ_open.preimage hcontP
  have hVB_open : IsOpen V_B := hUB_open.preimage hcontP
  have hdisjV : Disjoint V_Δ V_B := by
    rw [Set.disjoint_left]
    intro v hvΔ hvB
    exact Set.disjoint_left.mp hdisj hvΔ hvB
  have hVB_cone : ∀ c : ℝ, c ≠ 0 → ∀ v ∈ V_B, c • v ∈ V_B := by
    intro c hc v hv
    change (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec (c • v) ∈ U_B
    rw [Matrix.mulVec_smul]; exact hUB_cone c hc _ hv
  have hVB_nz : ∀ v ∈ V_B, v ≠ 0 := by
    intro v hv h0
    have := hUB_nz _ hv
    rw [h0, Matrix.mulVec_zero] at this
    exact this rfl
  have hΔV_pp : ∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ v ∈ V_B,
      (Matrix.diagonal (diagVal P δ)).mulVec v ∈ V_Δ := by
    intro δ hδ hδ1 v hv
    rcases hδ with ⟨γ, hγΔ, rfl⟩
    have hPγ : (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (diagVal P (γ ^ 2)) =
        sl3MapMatrix ℝ (γ ^ 2) * (P : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [← diagVal_eq P (hdiag (γ ^ 2) (Δ.pow_mem hγΔ 2))]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
    change (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((Matrix.diagonal (diagVal P (γ ^ 2))).mulVec v) ∈ U_Δ
    rw [Matrix.mulVec_mulVec, hPγ, ← Matrix.mulVec_mulVec]
    exact hΔ_pp (γ ^ 2) ⟨γ, hγΔ, rfl⟩ hδ1 _ hv
  have hBV_pp : ∀ v ∈ V_Δ, Btilde.mulVec v ∈ V_B := by
    intro v hv
    change (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec (Btilde.mulVec v) ∈ U_B
    have hPB : (P : Matrix (Fin 3) (Fin 3) ℝ) * Btilde =
        (B : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) := by
      dsimp only [Btilde]
      simp only [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hPB, ← Matrix.mulVec_mulVec]
    exact hB_pp _ hv
  have hBinvV_pp : ∀ v ∈ V_Δ, BtildeInv.mulVec v ∈ V_B := by
    intro v hv
    change (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec (BtildeInv.mulVec v) ∈ U_B
    have hPB : (P : Matrix (Fin 3) (Fin 3) ℝ) * BtildeInv =
        ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (P : Matrix (Fin 3) (Fin 3) ℝ) := by
      dsimp only [BtildeInv]
      simp only [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hPB, ← Matrix.mulVec_mulVec]
    exact hBinv_pp _ hv
  -- Step 1: Every `y ∈ V_B` has ALL THREE coordinates nonzero!
  have hVB_all_ne0 : ∀ y ∈ V_B, ∀ m : Fin 3, y m ≠ 0 := by
    intro y hy m hym0
    -- Case 1a: `y` has two zero coordinates (so `y = y i • e_i`).
    by_cases htwo : ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → y j = 0
    · obtain ⟨i, hi⟩ := htwo
      obtain ⟨δ, hδ_sq, hδ1, _, _⟩ :=
        exists_sq_ratio_near_and_small Δ hΔ hnotunip P hdiag (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide) (R := 1) (ε := 1) (η := 1)
          (by norm_num) (by norm_num) (by norm_num)
      rcases hδ_sq with ⟨γ, hγΔ, rfl⟩
      have hd_pos : 0 < diagVal P (γ ^ 2) i := diagVal_sq_pos P hdiag hγΔ i
      have hact : (Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y = diagVal P (γ ^ 2) i • y := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Matrix.mulVec_diagonal]
        · simp [Matrix.mulVec_diagonal, hi j hj]
      have hmemΔ : diagVal P (γ ^ 2) i • y ∈ V_Δ := hact ▸ hΔV_pp (γ ^ 2) ⟨γ, hγΔ, rfl⟩ hδ1 y hy
      have hmemB : diagVal P (γ ^ 2) i • y ∈ V_B := hVB_cone _ hd_pos.ne' y hy
      exact Set.disjoint_left.mp hdisjV hmemΔ hmemB
    · -- Case 1b: `y m = 0`, and the other two coordinates `y i, y j` are BOTH nonzero!
      obtain ⟨i, j, hij, him, hjm, hsum3⟩ :
          ∃ i j : Fin 3, i ≠ j ∧ i ≠ m ∧ j ≠ m ∧
            ∀ a : Fin 3, a = i ∨ a = j ∨ a = m := by
        fin_cases m
        · exact ⟨1, 2, by decide, by decide, by decide, fun a => by fin_cases a <;> tauto⟩
        · exact ⟨0, 2, by decide, by decide, by decide, fun a => by fin_cases a <;> tauto⟩
        · exact ⟨0, 1, by decide, by decide, by decide, fun a => by fin_cases a <;> tauto⟩
      have hyi : y i ≠ 0 := by
        intro h0; apply htwo; refine ⟨j, fun a ha => ?_⟩
        rcases hsum3 a with rfl | rfl | rfl
        · exact h0
        · exact (ha rfl).elim
        · exact hym0
      have hball_y := Metric.isOpen_iff.mp hVB_open y hy
      obtain ⟨r, hr_pos, hball⟩ := hball_y
      set ε : ℝ := r / (2 * |y i|)
      have hε_pos : 0 < ε := div_pos hr_pos (by positivity [abs_pos.mpr hyi])
      obtain ⟨δ, hδ_sq, hδ1, hratio_ij, _⟩ :=
        exists_sq_ratio_near_and_small Δ hΔ hnotunip P hdiag hij him hjm
          (R := 1) (ε := ε) (η := 1) (by norm_num) hε_pos (by norm_num)
      rcases hδ_sq with ⟨γ, hγΔ, rfl⟩
      have hdj_pos : 0 < diagVal P (γ ^ 2) j := diagVal_sq_pos P hdiag hγΔ j
      let w : Fin 3 → ℝ := (diagVal P (γ ^ 2) j)⁻¹ • (Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y
      have hwB : w ∈ V_B := by
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
        intro a
        rw [Real.dist_eq]
        rcases hsum3 a with ha | ha | ha
        · rw [ha]
          have hwi : w i = (diagVal P (γ ^ 2) i / diagVal P (γ ^ 2) j) * y i := by
            simp only [w, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]; ring
          rw [hwi]
          have hfac : (diagVal P (γ ^ 2) i / diagVal P (γ ^ 2) j) * y i - y i =
              (diagVal P (γ ^ 2) i / diagVal P (γ ^ 2) j - 1) * y i := by ring
          rw [hfac, abs_mul]
          calc |diagVal P (γ ^ 2) i / diagVal P (γ ^ 2) j - 1| * |y i|
              < ε * |y i| := mul_lt_mul_of_pos_right hratio_ij (abs_pos.mpr hyi)
            _ = r / 2 := by dsimp only [ε]; field_simp [abs_ne_zero.mpr hyi]
            _ < r := by linarith
        · rw [ha]
          have hwj : w j = y j := by
            simp only [w, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
            field_simp [hdj_pos.ne']
          rw [hwj, sub_self, abs_zero]; exact hr_pos
        · rw [ha]
          have hwm : w m = 0 := by simp [w, Matrix.mulVec_diagonal, hym0]
          rw [hwm, hym0, sub_self, abs_zero]; exact hr_pos
      have hmemB : (Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y ∈ V_B := by
        have := hVB_cone (diagVal P (γ ^ 2) j) hdj_pos.ne' w hwB
        simpa [w, smul_smul, mul_inv_cancel₀ hdj_pos.ne'] using this
      have hmemΔ : (Matrix.diagonal (diagVal P (γ ^ 2))).mulVec y ∈ V_Δ :=
        hΔV_pp (γ ^ 2) ⟨γ, hγΔ, rfl⟩ hδ1 y hy
      exact Set.disjoint_left.mp hdisjV hmemΔ hmemB
  -- Step 2: Pick `x ∈ V_B` and sign vector `ε m ∈ {1, -1}` matching `x`.
  obtain ⟨u₀, hu₀⟩ := hUB_ne
  let x : Fin 3 → ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec u₀
  have hxVB : x ∈ V_B := by
    change (P : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec u₀) ∈ U_B
    rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]; exact hu₀
  have hx_ne : ∀ m, x m ≠ 0 := hVB_all_ne0 x hxVB
  let ε : Fin 3 → ℝ := fun m => if 0 < x m then 1 else -1
  have hεx : ∀ m, 0 < ε m * x m := by
    intro m; dsimp only [ε]; split_ifs with h
    · linarith
    · have hlt : x m < 0 := lt_of_le_of_ne (not_lt.mp h) (hx_ne m)
      linarith
  have hε_sq : ∀ m, ε m * ε m = 1 := fun m => by dsimp only [ε]; split_ifs <;> norm_num
  -- Step 3: Every row `k` of `Btilde * diag(ε)` is sign-consistent; record row sign `σ k ∈ {1, -1}`!
  have hBtilde_row_sign : ∀ k : Fin 3, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin 3, 0 ≤ s * Btilde k j * ε j := by
    intro k
    have havoid : ∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ z ∈ V_B,
        dotProduct (fun j => Btilde k j) ((Matrix.diagonal (diagVal P δ)).mulVec z) ≠ 0 := by
      intro δ hδ hδ1 z hz
      have hmemB : Btilde.mulVec ((Matrix.diagonal (diagVal P δ)).mulVec z) ∈ V_B :=
        hBV_pp _ (hΔV_pp δ hδ hδ1 z hz)
      exact hVB_all_ne0 _ hmemB k
    rcases sign_consistent_of_avoid_hyperplane Δ hΔ hnotunip P hdiag hVB_open hxVB hεx havoid with
      hpos | hneg
    · exact ⟨1, Or.inl rfl, fun j => by simpa [mul_assoc] using hpos j⟩
    · exact ⟨-1, Or.inr rfl, fun j => by
        have := hneg j; linarith⟩
  choose σ hσ_pm hM'_nn using hBtilde_row_sign
  have hσ_sq : ∀ k, σ k * σ k = 1 := fun k => by rcases hσ_pm k with h | h <;> rw [h] <;> norm_num
  -- Pick any `δ₀ ∈ Δ⁺ \ {1}`; then `y := Btilde *ᵥ (diag(d(δ₀)) *ᵥ x) ∈ V_B` has sign vector `σ`!
  obtain ⟨δ₀, hδ₀_sq, hδ₀1, _, _⟩ :=
    exists_sq_ratio_near_and_small Δ hΔ hnotunip P hdiag (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (R := 1) (ε := 1) (η := 1)
      (by norm_num) (by norm_num) (by norm_num)
  rcases hδ₀_sq with ⟨γ₀, hγ₀Δ, rfl⟩
  let y : Fin 3 → ℝ := Btilde.mulVec ((Matrix.diagonal (diagVal P (γ₀ ^ 2))).mulVec x)
  have hyVB : y ∈ V_B := hBV_pp _ (hΔV_pp (γ₀ ^ 2) ⟨γ₀, hγ₀Δ, rfl⟩ hδ₀1 x hxVB)
  have hσy : ∀ k : Fin 3, 0 < σ k * y k := by
    intro k
    have hyk_ne : y k ≠ 0 := hVB_all_ne0 y hyVB k
    have hσk_ne : σ k ≠ 0 := by rcases hσ_pm k with h | h <;> rw [h] <;> norm_num
    have hnonneg : 0 ≤ σ k * y k := by
      have hsum : σ k * y k = ∑ j : Fin 3,
          (σ k * Btilde k j * ε j) * (diagVal P (γ₀ ^ 2) j * (ε j * x j)) := by
        dsimp only [y]
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mulVec_diagonal]
        have he := hε_sq j
        calc σ k * (Btilde k j * (diagVal P (γ₀ ^ 2) j * x j))
            = (σ k * Btilde k j) * (ε j * ε j) * (diagVal P (γ₀ ^ 2) j * x j) := by rw [he]; ring
          _ = (σ k * Btilde k j * ε j) * (diagVal P (γ₀ ^ 2) j * (ε j * x j)) := by ring
      rw [hsum]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hM'_nn k j)
        (mul_nonneg (diagVal_sq_pos P hdiag hγ₀Δ j).le (hεx j).le)
    exact lt_of_le_of_ne hnonneg (Ne.symm (mul_ne_zero hσk_ne hyk_ne))
  -- Step 4: Every row `i` of `BtildeInv * diag(σ)` is sign-consistent; record sign `τ i ∈ {1, -1}`!
  have hBtildeInv_row_sign : ∀ i : Fin 3, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      ∀ k : Fin 3, 0 ≤ t * BtildeInv i k * σ k := by
    intro i
    have havoid : ∀ δ ∈ squaresOf Δ, δ ≠ 1 → ∀ z ∈ V_B,
        dotProduct (fun k => BtildeInv i k) ((Matrix.diagonal (diagVal P δ)).mulVec z) ≠ 0 := by
      intro δ hδ hδ1 z hz
      have hmemB : BtildeInv.mulVec ((Matrix.diagonal (diagVal P δ)).mulVec z) ∈ V_B :=
        hBinvV_pp _ (hΔV_pp δ hδ hδ1 z hz)
      exact hVB_all_ne0 _ hmemB i
    rcases sign_consistent_of_avoid_hyperplane Δ hΔ hnotunip P hdiag hVB_open hyVB hσy havoid with
      hpos | hneg
    · exact ⟨1, Or.inl rfl, fun k => by simpa [mul_assoc] using hpos k⟩
    · exact ⟨-1, Or.inr rfl, fun k => by have := hneg k; linarith⟩
  choose τ hτ_pm hA'_nn using hBtildeInv_row_sign
  -- Step 5: `M' = diag(σ) * Btilde * diag(ε) ≥ 0` and `A' = diag(τ) * BtildeInv * diag(σ) ≥ 0`
  -- satisfy `A' * M' = diag(τ * ε)`, forcing `τ = ε`, hence `A' = M'⁻¹` and `M'` is monomial!
  let M' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => σ k * Btilde k j * ε j
  let A' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => τ i * BtildeInv i k * σ k
  have hA'M' : ∀ i j : Fin 3, (A' * M') i j = τ i * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * ε j := by
    intro i j
    have hsum : (A' * M') i j = τ i * ((BtildeInv * Btilde) i j) * ε j := by
      simp only [Matrix.mul_apply, A', M', Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hs := hσ_sq k
      calc (τ i * BtildeInv i k * σ k) * (σ k * Btilde k j * ε j)
          = τ i * (BtildeInv i k * Btilde k j) * (σ k * σ k) * ε j := by ring
        _ = τ i * (BtildeInv i k * Btilde k j) * ε j := by rw [hs]; ring
    rw [hsum, hBtildeInv_mul]
  have hτε : ∀ i : Fin 3, τ i = ε i := by
    intro i
    have hnn : 0 ≤ (A' * M') i i := by
      simp only [Matrix.mul_apply, A', M', Matrix.of_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hA'_nn i k) (hM'_nn k i)
    rw [hA'M' i i, Matrix.one_apply_eq, mul_one] at hnn
    rcases hτ_pm i with ht | ht <;> (dsimp only [ε] at hnn ⊢; split_ifs at hnn ⊢) <;> linarith
  have hA'M'_one : A' * M' = 1 := by
    ext i j
    rw [hA'M' i j, hτε i]
    by_cases hij : i = j
    · subst hij; simp [hε_sq i]
    · simp [Matrix.one_apply_ne hij]
  have hM'A'_one : M' * A' = 1 := by
    ext k l
    have hsum : (M' * A') k l = σ k * ((Btilde * BtildeInv) k l) * σ l := by
      simp only [Matrix.mul_apply, M', A', Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hτε j]
      have he := hε_sq j
      calc (σ k * Btilde k j * ε j) * (ε j * BtildeInv j l * σ l)
          = σ k * (Btilde k j * BtildeInv j l) * (ε j * ε j) * σ l := by ring
        _ = σ k * (Btilde k j * BtildeInv j l) * σ l := by rw [he]; ring
    rw [hsum, hBtilde_mul_inv]
    by_cases hkl : k = l
    · subst hkl; simp [hσ_sq k]
    · simp [Matrix.one_apply_ne hkl]
  obtain ⟨π, hM'_mon⟩ := nonneg_mul_inv_monomial hA'_nn hM'_nn hA'M'_one hM'A'_one
  have hBtilde_mon : ∀ k j : Fin 3, j ≠ π k → Btilde k j = 0 := by
    intro k j hkj
    have h0 := hM'_mon k j hkj
    change σ k * Btilde k j * ε j = 0 at h0
    have hσk_ne : σ k ≠ 0 := by rcases hσ_pm k with h | h <;> rw [h] <;> norm_num
    have hεj_ne : ε j ≠ 0 := by dsimp only [ε]; split_ifs <;> norm_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hεj_ne)).resolve_left hσk_ne
  -- Step 6: `Btilde ^ 6` is diagonal, so `B ^ 6` commutes with `Δ`, contradicting `hBnc`!
  have hBtilde6_diag : ∀ i j : Fin 3, i ≠ j → (Btilde ^ 6) i j = 0 :=
    monomial_pow_six_diagonal hBtilde_mon
  have hBtilde6_eq : Btilde ^ 6 =
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * ((B ^ 6 : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hpow_conj : ∀ n : ℕ, Btilde ^ n =
        (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * ((B ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) := by
      let Pm : Matrix (Fin 3) (Fin 3) ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)
      let Pmi : Matrix (Fin 3) (Fin 3) ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
      intro n
      induction n with
      | zero => simp [hPinvP]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, Matrix.SpecialLinearGroup.coe_mul]
        let Bn : Matrix (Fin 3) (Fin 3) ℝ :=
          ((B ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
        let Bm : Matrix (Fin 3) (Fin 3) ℝ := (B : Matrix (Fin 3) (Fin 3) ℝ)
        change (Pmi * Bn * Pm) * (Pmi * Bm * Pm) = Pmi * (Bn * Bm) * Pm
        calc Pmi * Bn * Pm * (Pmi * Bm * Pm)
            = Pmi * Bn * (Pm * Pmi) * Bm * Pm := by simp only [Matrix.mul_assoc]
          _ = Pmi * (Bn * Bm) * Pm := by rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact hpow_conj 6
  obtain ⟨γ, hγΔ, hγnc⟩ := hBnc
  apply hγnc
  apply Subtype.ext
  have hD_comm : Btilde ^ 6 * Matrix.diagonal (diagVal P γ) =
      Matrix.diagonal (diagVal P γ) * Btilde ^ 6 := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij; ring
    · rw [hBtilde6_diag i j hij, zero_mul, mul_zero]
  rw [hBtilde6_eq, ← diagVal_eq P (hdiag γ hγΔ)] at hD_comm
  let Pm : Matrix (Fin 3) (Fin 3) ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)
  let Pmi : Matrix (Fin 3) (Fin 3) ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
  let B6 : Matrix (Fin 3) (Fin 3) ℝ :=
    ((B ^ 6 : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  let G : Matrix (Fin 3) (Fin 3) ℝ := sl3MapMatrix ℝ γ
  have hconj : Pm * ((Pmi * B6 * Pm) * (Pmi * G * Pm)) * Pmi =
      Pm * ((Pmi * G * Pm) * (Pmi * B6 * Pm)) * Pmi :=
    congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => Pm * X * Pmi) hD_comm
  have h1 : Pm * ((Pmi * B6 * Pm) * (Pmi * G * Pm)) * Pmi = B6 * G := by
    calc Pm * ((Pmi * B6 * Pm) * (Pmi * G * Pm)) * Pmi
        = (Pm * Pmi) * B6 * (Pm * Pmi) * G * (Pm * Pmi) := by simp only [Matrix.mul_assoc]
      _ = B6 * G := by rw [hPPinv]; simp
  have h2 : Pm * ((Pmi * G * Pm) * (Pmi * B6 * Pm)) * Pmi = G * B6 := by
    calc Pm * ((Pmi * G * Pm) * (Pmi * B6 * Pm)) * Pmi
        = (Pm * Pmi) * G * (Pm * Pmi) * B6 * (Pm * Pmi) := by simp only [Matrix.mul_assoc]
      _ = G * B6 := by rw [hPPinv]; simp
  rw [h1, h2] at hconj
  exact hconj

/-! ### Theorem 5: Impossibility of adelic `ℝℙ² × X_fin` open-set ping-pong -/

/-- **Theorem 5 (Impossibility of adelic `ℝℙ² × X_fin` open-set ping-pong)**. -/
theorem adelic_rp2_open_pingpong_impossible
    {X_fin : Type*} [TopologicalSpace X_fin]
    {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    [MulAction (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    [ContinuousSMul (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hBnc : ∀ m : ℕ, 0 < m → ∃ γ ∈ Δ, B ^ m * γ ≠ γ * B ^ m) :
    ¬ ∃ U_Δ U_B : Set ((Fin 3 → ℝ) × X_fin),
      IsOpen U_Δ ∧ IsOpen U_B ∧
      U_B.Nonempty ∧ Disjoint U_Δ U_B ∧
      (∀ z ∈ U_Δ, z.1 ≠ 0) ∧ (∀ z ∈ U_B, z.1 ≠ 0) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ z ∈ U_Δ, (c • z.1, z.2) ∈ U_Δ) ∧
      (∀ c : ℝ, c ≠ 0 → ∀ z ∈ U_B, (c • z.1, z.2) ∈ U_B) ∧
      (∀ γ ∈ Δ, γ ≠ 1 → ∀ z ∈ U_B,
        ((sl3MapMatrix ℝ γ).mulVec z.1, sl3IntToProdPadicInt p γ • z.2) ∈ U_Δ) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ z ∈ U_Δ,
        ((sl3MapMatrix ℝ (B ^ n)).mulVec z.1, sl3IntToProdPadicInt p (B ^ n) • z.2) ∈ U_B) := by
  rintro ⟨U_Δ, U_B, hUΔ_open, hUB_open, hUB_ne, hdisj, hUΔ_nz, hUB_nz,
    hUΔ_cone, hUB_cone, hΔ_pp, hB_pp⟩
  -- Equip `Fin 3 → ℝ` with the `SL₃(ℤ)`-action `γ • v = (sl3MapMatrix ℝ γ).mulVec v`.
  let _ : MulAction (Matrix.SpecialLinearGroup (Fin 3) ℤ) (Fin 3 → ℝ) :=
    { smul := fun γ v => (sl3MapMatrix ℝ γ).mulVec v
      one_smul := fun v => by
        change (sl3MapMatrix ℝ 1).mulVec v = v
        rw [sl3MapMatrix_one, Matrix.one_mulVec]
      mul_smul := fun γ₁ γ₂ v => by
        change (sl3MapMatrix ℝ (γ₁ * γ₂)).mulVec v =
          (sl3MapMatrix ℝ γ₁).mulVec ((sl3MapMatrix ℝ γ₂).mulVec v)
        rw [sl3MapMatrix_mul, Matrix.mulVec_mulVec] }
  -- Collapse via Theorem 4 (`adelic_pingpong_collapse_slices`)!
  obtain ⟨N, m, K, hN_pos, hm_pos, _, ⟨y₀, hy₀K⟩, hA_open, hC_open, hA_ne, hC_ne, hdisjAC,
    hΔN_pp, hBm_pp⟩ :=
    adelic_pingpong_collapse_slices p Δ hΔ B U_Δ U_B hUΔ_open hUB_open hUB_ne hdisj hΔ_pp hB_pp
  let A : Set (Fin 3 → ℝ) := {x | ({x} : Set (Fin 3 → ℝ)) ×ˢ K ⊆ U_B}
  let C : Set (Fin 3 → ℝ) := {x | ({x} : Set (Fin 3 → ℝ)) ×ˢ K ⊆ U_Δ}
  let Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) := Δ ⊓ principalCongruence N
  -- `Δ'` has finite index in `Δ`, hence `Δ' ≅ ℤ²`.
  have hΔ'_fi : (Δ'.subgroupOf Δ).FiniteIndex := by
    have : (principalCongruence N).FiniteIndex := principalCongruence_finiteIndex N hN_pos
    have hsub : (principalCongruence N).subgroupOf Δ = Δ'.subgroupOf Δ := by
      ext ⟨γ, hγ⟩; simp [Δ']
    rw [← hsub]
    infer_instance
  have hΔ'_iso : Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)) :=
    finiteIndex_subgroup_iso_z2 hΔ inf_le_left hΔ'_fi
  obtain ⟨eΔ'⟩ := hΔ'_iso
  -- Pick a nontrivial `γ₁ ∈ Δ'`.
  let γ₁ : Matrix.SpecialLinearGroup (Fin 3) ℤ := (eΔ'.symm (Multiplicative.ofAdd (1, 0))).1
  have hγ₁_mem : γ₁ ∈ Δ' := (eΔ'.symm _).2
  have hγ₁_Δ : γ₁ ∈ Δ := hγ₁_mem.1
  have hγ₁_ne : γ₁ ≠ 1 := by
    intro h1
    have h1' : eΔ'.symm (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) = eΔ'.symm 1 := by
      rw [map_one]; exact Subtype.ext h1
    exact (by decide : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ≠ 1) (eΔ'.symm.injective h1')
  -- `Δ'` is non-unipotent (since `Δ` is non-unipotent and `γ₁ ∈ Δ \ {1}` has irreducible charpoly).
  have hdich := (Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ hΔ).resolve_left hnotunip
  have hΔ'_notunip : ¬ ∀ γ ∈ Δ', ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0 := by
    intro hall
    have h1 := hall γ₁ hγ₁_mem
    have hirr := (hdich γ₁ hγ₁_Δ hγ₁_ne).1
    have hroot1 : (sl3MapMatrix ℚ γ₁).charpoly.eval 1 = 0 := by
      -- `(γ₁ - 1) ^ 3 = 0` over `ℚ` implies `det (1 - γ₁) = 0`, hence `charpoly.eval 1 = 0`.
      have hQ : (sl3MapMatrix ℚ γ₁ - 1) ^ 3 = 0 := by
        have hmap : (Int.castRingHom ℚ).mapMatrix ((γ₁.1 - 1) ^ 3) = (sl3MapMatrix ℚ γ₁ - 1) ^ 3 := by
          rw [map_pow, map_sub, map_one]; rfl
        rw [← hmap, h1]; ext i j; simp
      have hdet0 : (1 - sl3MapMatrix ℚ γ₁).det = 0 := by
        have hcube : ((1 - sl3MapMatrix ℚ γ₁).det) ^ 3 = 0 := by
          rw [← Matrix.det_pow]
          have hneg : (1 - sl3MapMatrix ℚ γ₁) ^ 3 = -((sl3MapMatrix ℚ γ₁ - 1) ^ 3) := by
            rw [← neg_sub (sl3MapMatrix ℚ γ₁) 1, Odd.neg_pow (by decide : Odd 3)]
          rw [hneg, hQ, neg_zero, Matrix.det_zero]
        exact eq_zero_of_pow_eq_zero hcube
      rw [Matrix.eval_charpoly]
      have hsc : Matrix.scalar (Fin 3) (1 : ℚ) = 1 := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc]; exact hdet0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
    rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [Polynomial.natDegree_X_sub_C] at this; omega
    · have hdeg3 : (sl3MapMatrix ℚ γ₁).charpoly.natDegree = 3 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have h1' := congrArg Polynomial.natDegree hq
      rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hu2.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1'
      omega
  -- `(B^m)^6 = B^(6*m)` does not commute with `γ₁ ∈ Δ'` (otherwise in the eigenbasis of `Δ`,
  -- `B^(6*m)` would be diagonal since `γ₁` has 3 distinct eigenvalues, contradicting `hBnc (6 * m)`).
  let B_real : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (B ^ m)
  have hB_real_nc : ∃ γ ∈ Δ',
      (B_real ^ 6 : Matrix.SpecialLinearGroup (Fin 3) ℝ) *
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ≠
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * (B_real ^ 6) := by
    refine ⟨γ₁, hγ₁_mem, fun hcomm => ?_⟩
    obtain ⟨P, hdiag⟩ := exists_simultaneous_diag_real Δ hΔ hnotunip
    have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      Matrix.mul_nonsing_inv _ hPdet
    -- Distinct diagonal entries of `γ₁` (from `cubicDisc γ₁ > 0`).
    have hdisc := (hdich γ₁ hγ₁_Δ hγ₁_ne).2.1
    have hdiag_inj : Function.Injective (diagVal P γ₁) := by
      intro i j hij
      by_contra hne
      have hchar : (sl3MapMatrix ℝ γ₁).charpoly =
          (Polynomial.X - Polynomial.C (diagVal P γ₁ 0)) *
          (Polynomial.X - Polynomial.C (diagVal P γ₁ 1)) *
          (Polynomial.X - Polynomial.C (diagVal P γ₁ 2)) := by
        have h1 : (sl3MapMatrix ℝ γ₁).charpoly = (Matrix.diagonal (diagVal P γ₁)).charpoly := by
          rw [← diagVal_eq P (hdiag γ₁ hγ₁_Δ), Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
            hPPinv, Matrix.one_mul]
        rw [h1, Matrix.charpoly, Matrix.det_fin_three]
        simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.diagonal_apply,
          Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, map_zero, neg_zero,
          mul_zero, zero_mul, sub_zero, add_zero]
      have hexp := sl3MapMatrix_charpoly ℝ γ₁
      have heq_p := hexp.symm.trans hchar
      have hRHS_exp : (Polynomial.X - Polynomial.C (diagVal P γ₁ 0)) *
          (Polynomial.X - Polynomial.C (diagVal P γ₁ 1)) *
          (Polynomial.X - Polynomial.C (diagVal P γ₁ 2)) =
          Polynomial.X ^ 3 - Polynomial.C (diagVal P γ₁ 0 + diagVal P γ₁ 1 + diagVal P γ₁ 2) *
            Polynomial.X ^ 2 +
          Polynomial.C (diagVal P γ₁ 0 * diagVal P γ₁ 1 + diagVal P γ₁ 0 * diagVal P γ₁ 2 +
            diagVal P γ₁ 1 * diagVal P γ₁ 2) * Polynomial.X -
          Polynomial.C (diagVal P γ₁ 0 * diagVal P γ₁ 1 * diagVal P γ₁ 2) := by
        simp only [map_add, map_mul]; ring
      rw [hRHS_exp] at heq_p
      have hsum : diagVal P γ₁ 0 + diagVal P γ₁ 1 + diagVal P γ₁ 2 = (γ₁.1.trace : ℝ) := by
        have h2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) heq_p
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h2
        norm_num at h2; linarith
      have hpair : diagVal P γ₁ 0 * diagVal P γ₁ 1 + diagVal P γ₁ 0 * diagVal P γ₁ 2 +
          diagVal P γ₁ 1 * diagVal P γ₁ 2 = (principalMinors γ₁ : ℝ) := by
        have h1 := congrArg (fun q : Polynomial ℝ => q.coeff 1) heq_p
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h1
        norm_num at h1; linarith
      have hd_eq := cubicDisc_eq_sq_prod γ₁ hsum hpair (diagVal_prod P hdiag hγ₁_Δ)
      have h0 : (cubicDisc γ₁ : ℝ) = 0 := by
        rw [hd_eq]
        have hfac0 : (diagVal P γ₁ 0 - diagVal P γ₁ 1) * (diagVal P γ₁ 0 - diagVal P γ₁ 2) *
            (diagVal P γ₁ 1 - diagVal P γ₁ 2) = 0 := by
          fin_cases i <;> fin_cases j <;> simp_all
        rw [hfac0, zero_pow (by decide)]
      have hpos : (0 : ℝ) < (cubicDisc γ₁ : ℝ) := by exact_mod_cast hdisc
      linarith
    -- Conjugate `hcomm` by `P`: `M := P⁻¹ * (B_real ^ 6) * P` commutes with `diag(diagVal P γ₁)`, hence is diagonal!
    let Pm : Matrix (Fin 3) (Fin 3) ℝ := (P : Matrix (Fin 3) (Fin 3) ℝ)
    let Pmi : Matrix (Fin 3) (Fin 3) ℝ := (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
    let B6 : Matrix (Fin 3) (Fin 3) ℝ :=
      ((B_real ^ 6 : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
    let M : Matrix (Fin 3) (Fin 3) ℝ := Pmi * B6 * Pm
    have hM_comm1 : M * Matrix.diagonal (diagVal P γ₁) = Matrix.diagonal (diagVal P γ₁) * M := by
      have hmat : B6 * sl3MapMatrix ℝ γ₁ = sl3MapMatrix ℝ γ₁ * B6 :=
        congrArg Subtype.val hcomm
      rw [← diagVal_eq P (hdiag γ₁ hγ₁_Δ)]
      change (Pmi * B6 * Pm) * (Pmi * sl3MapMatrix ℝ γ₁ * Pm) =
        (Pmi * sl3MapMatrix ℝ γ₁ * Pm) * (Pmi * B6 * Pm)
      calc Pmi * B6 * Pm * (Pmi * sl3MapMatrix ℝ γ₁ * Pm)
          = Pmi * B6 * (Pm * Pmi) * sl3MapMatrix ℝ γ₁ * Pm := by simp only [Matrix.mul_assoc]
        _ = Pmi * (B6 * sl3MapMatrix ℝ γ₁) * Pm := by
            rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pmi * (sl3MapMatrix ℝ γ₁ * B6) * Pm := by rw [hmat]
        _ = Pmi * sl3MapMatrix ℝ γ₁ * (Pm * Pmi) * B6 * Pm := by
            rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pmi * sl3MapMatrix ℝ γ₁ * Pm * (Pmi * B6 * Pm) := by simp only [Matrix.mul_assoc]
    have hM_diag : ∀ i j : Fin 3, i ≠ j → M i j = 0 := by
      intro i j hij
      have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i j) hM_comm1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hdiff : M i j * (diagVal P γ₁ j - diagVal P γ₁ i) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (fun heq => hij (hdiag_inj heq).symm))
    -- Therefore `B_real ^ 6` commutes with EVERY `γ ∈ Δ`, contradicting `hBnc (m * 6)`!
    obtain ⟨γ₀, hγ₀Δ, hγ₀nc⟩ := hBnc (m * 6) (by positivity)
    apply hγ₀nc
    have hM_comm0 : M * Matrix.diagonal (diagVal P γ₀) = Matrix.diagonal (diagVal P γ₀) * M := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij; ring
      · rw [hM_diag i j hij, zero_mul, mul_zero]
    rw [← diagVal_eq P (hdiag γ₀ hγ₀Δ)] at hM_comm0
    let G₀ : Matrix (Fin 3) (Fin 3) ℝ := sl3MapMatrix ℝ γ₀
    have hconj : Pm * ((Pmi * B6 * Pm) * (Pmi * G₀ * Pm)) * Pmi =
        Pm * ((Pmi * G₀ * Pm) * (Pmi * B6 * Pm)) * Pmi :=
      congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => Pm * X * Pmi) hM_comm0
    have hBpow : B6 = sl3MapMatrix ℝ (B ^ (m * 6)) := by
      dsimp only [B6, B_real]
      rw [← map_pow, ← pow_mul]; rfl
    have hreal_comm : sl3MapMatrix ℝ (B ^ (m * 6)) * G₀ = G₀ * sl3MapMatrix ℝ (B ^ (m * 6)) := by
      rw [← hBpow]
      have hL : Pm * ((Pmi * B6 * Pm) * (Pmi * G₀ * Pm)) * Pmi = B6 * G₀ := by
        calc Pm * ((Pmi * B6 * Pm) * (Pmi * G₀ * Pm)) * Pmi
            = (Pm * Pmi) * B6 * (Pm * Pmi) * G₀ * (Pm * Pmi) := by simp only [Matrix.mul_assoc]
          _ = B6 * G₀ := by rw [hPPinv]; simp
      have hR : Pm * ((Pmi * G₀ * Pm) * (Pmi * B6 * Pm)) * Pmi = G₀ * B6 := by
        calc Pm * ((Pmi * G₀ * Pm) * (Pmi * B6 * Pm)) * Pmi
            = (Pm * Pmi) * G₀ * (Pm * Pmi) * B6 * (Pm * Pmi) := by simp only [Matrix.mul_assoc]
          _ = G₀ * B6 := by rw [hPPinv]; simp
      rw [hL, hR] at hconj
      exact hconj
    rw [← sl3MapMatrix_mul, ← sl3MapMatrix_mul] at hreal_comm
    apply Subtype.ext; ext i j
    have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i j) hreal_comm
    change (((B ^ (m * 6) * γ₀ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 i j : ℤ) : ℝ) =
      (((γ₀ * B ^ (m * 6) : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 i j : ℤ) : ℝ) at hij
    exact_mod_cast hij
  -- Apply Theorem 3 to `(Δ', B_real)` with `U_Δ := C`, `U_B := A`!
  refine sl3_int_rp2_open_pingpong_impossible Δ' ⟨eΔ'⟩ hΔ'_notunip B_real hB_real_nc
    ⟨C, A, hC_open, hA_open, hC_ne, hA_ne, hdisjAC.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxC; exact hUΔ_nz (x, y₀) (hxC ⟨rfl, hy₀K⟩)
  · intro x hxA; exact hUB_nz (x, y₀) (hxA ⟨rfl, hy₀K⟩)
  · intro c hc x hxC
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hUΔ_cone c hc (x, y) (hxC ⟨rfl, hy⟩)
  · intro c hc x hxA
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hUB_cone c hc (x, y) (hxA ⟨rfl, hy⟩)
  · intro δ ⟨γ, hγΔ', hδeq⟩ hδ1 x hxA
    have hδ_mem : δ ∈ Δ' := hδeq ▸ Δ'.pow_mem hγΔ' 2
    exact hΔN_pp δ hδ_mem hδ1 x hxA
  · intro x hxC
    have h1 := hBm_pp 1 (by decide) x hxC
    rw [zpow_one] at h1
    exact h1
  · intro x hxC
    have h1 := hBm_pp (-1) (by decide) x hxC
    have hinv_eq : ((B_real⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        sl3MapMatrix ℝ ((B ^ m) ^ (-1 : ℤ)) := by
      rw [_root_.zpow_neg_one]
      have : B_real⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((B ^ m)⁻¹) :=
        (map_inv (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (B ^ m)).symm
      rw [this]; rfl
    rw [hinv_eq]
    exact h1

end Z2Z2.RP2Barrier
