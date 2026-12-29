/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement

import Order.Hyperbolic3.Q7.Proved
import Order.Hyperbolic3.M036.Faithfulness
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Order.Hyperbolic3.M036.NotDiffuse
import Order.Hyperbolic3.PeakFree.SL2

/-!
# Multi-step ravel trace exclusion and the universal imaginary quadratic law

This module proves **Theorem 6** (`UPLaw.TraceRavel.sl2C_no_stepRavel_of_pow_trace_ge_two`) and
**Theorem 7** (`UPLaw.TraceRavel.quadInt_no_twoStepRavel_all_negDisc`):

* For any `m ≥ 1` and torsion-free `Γ ≤ SL(2, ℂ)` or `Γ ≤ PSL(2, ℂ)`, if every nontrivial element
  admits some power `1 ≤ j ≤ m` with `2 ≤ ‖tr(g ^ j)‖`, then `Γ` contains no `m`-step ravel.
* Across every negative quadratic discriminant `D < 0` (`KRDiffuse.IsQuadDisc D`, zero exceptions) and
  every `z ∈ 𝒪_D \ {0, 1, -1}`, either `2 ≤ ‖z‖` or `√7 ≤ ‖z ^ 2 - 2‖` (with exact sharp floor
  `√7` attained at `D = -3`). Consequently every torsion-free `Γ ≤ SL(2, ℂ)` or `PSL(2, ℂ)` with
  traces in `𝒪_D` contains no 2-step ravel, instantiated on both `UPMech.m036Subgroup` (`D = -3`)
  and `Depth1.q7Group` (`D = -7`).
-/

@[expose] public section

namespace UPLaw.TraceRavel

open Complex Matrix Finset UPMech UPMech.SL2 DepthInv KRDiffuse UPLaw

/-! ### Part 1: `SL(2, ℂ)` Cayley–Hamilton, center, and Frobenius parallelogram law -/

/-- Cayley–Hamilton identity `M + M⁻¹ = tr(M) • I` in `SL(2, ℂ)`. -/
lemma sl2_add_inv (M : SL2C) :
    M.1 + M⁻¹.1 = Matrix.trace M.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sl2_inv_coe, sl2_trace]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Squared Cayley–Hamilton identity `M ^ 2 = tr(M) • M - I` in `SL(2, ℂ)`. -/
lemma sl2_sq_eq (M : SL2C) :
    (M ^ 2).1 = Matrix.trace M.1 • M.1 - 1 := by
  have h1 := congrArg (fun X ↦ M.1 * X) (sl2_add_inv M)
  have hmul : M.1 * M⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.mul_add, hmul, Matrix.mul_smul, Matrix.mul_one] at h1
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, ← h1]
  abel

/-- Trace-square formula `tr(M ^ 2) = tr(M) ^ 2 - 2` in `SL(2, ℂ)`. -/
lemma sl2_trace_sq (M : SL2C) :
    Matrix.trace (M ^ 2).1 = Matrix.trace M.1 ^ 2 - 2 := by
  rw [sl2_sq_eq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, sq]

/-- Exact characterization of the center of `SL(2, ℂ)`: `M ∈ Z(SL(2, ℂ)) ↔ M = I ∨ M = -I`. -/
lemma mem_center_sl2C_iff (M : SL2C) :
    M ∈ Subgroup.center SL2C ↔ M.1 = 1 ∨ M.1 = -1 := by
  constructor
  · intro hM
    rw [Subgroup.mem_center_iff] at hM
    let U₁ : SL2C := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let U₂ : SL2C := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hc1 : U₁.1 * M.1 = M.1 * U₁.1 := by
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Subtype.val (hM U₁)
    have hc2 : U₂.1 * M.1 = M.1 * U₂.1 := by
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Subtype.val (hM U₂)
    have h10 : M.1 1 0 = 0 := by
      have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) hc1
      simp only [U₁, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
      linear_combination h00
    have hdiag : M.1 0 0 = M.1 1 1 := by
      have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) hc1
      simp only [U₁, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
      linear_combination -h01
    have h01 : M.1 0 1 = 0 := by
      have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) hc2
      simp only [U₂, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
      linear_combination -h00
    have hdet := sl2_det M
    rw [h01, h10, ← hdiag] at hdet
    have hsq : (M.1 0 0 - 1) * (M.1 0 0 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · left
      have h00 : M.1 0 0 = 1 := sub_eq_zero.mp h1
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, ← hdiag]
    · right
      have h00 : M.1 0 0 = -1 := by linear_combination hm1
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, ← hdiag]
  · intro h
    rw [Subgroup.mem_center_iff]
    intro N
    apply Subtype.ext
    rcases h with h1 | hm1
    · simp [h1]
    · simp [hm1]

private lemma sl2FrobSq_neg (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2FrobSq (-X) = sl2FrobSq X := by
  simp [sl2FrobSq]

private lemma sl2FrobSq_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2FrobSq (c • X) = ‖c‖ ^ 2 * sl2FrobSq X := by
  simp only [sl2FrobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma sl2FrobSq_parallelogram (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2FrobSq (X + Y) + sl2FrobSq (X - Y) = 2 * sl2FrobSq X + 2 * sl2FrobSq Y := by
  have hentry : ∀ u v : ℂ, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    intro u v
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  simp only [sl2FrobSq, Matrix.add_apply, Matrix.sub_apply]
  have h00 := hentry (X 0 0) (Y 0 0)
  have h01 := hentry (X 0 1) (Y 0 1)
  have h10 := hentry (X 1 0) (Y 1 0)
  have h11 := hentry (X 1 1) (Y 1 1)
  linarith

private lemma sl2FrobSq_pos_of_ne_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < sl2FrobSq X := by
  have hnn00 : 0 ≤ ‖X 0 0‖ ^ 2 := sq_nonneg _
  have hnn01 : 0 ≤ ‖X 0 1‖ ^ 2 := sq_nonneg _
  have hnn10 : 0 ≤ ‖X 1 0‖ ^ 2 := sq_nonneg _
  have hnn11 : 0 ≤ ‖X 1 1‖ ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  unfold sl2FrobSq at hle
  have h00 : X 0 0 = 0 := norm_eq_zero.mp (by nlinarith)
  have h01 : X 0 1 = 0 := norm_eq_zero.mp (by nlinarith)
  have h10 : X 1 0 = 0 := norm_eq_zero.mp (by nlinarith)
  have h11 : X 1 1 = 0 := norm_eq_zero.mp (by nlinarith)
  apply hX
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma sl2_trace_lt_two_of_frobSq_le {M A : SL2C} (hM : M ≠ M⁻¹)
    (h1 : sl2FrobSq (M * A).1 ≤ sl2FrobSq A.1)
    (h2 : sl2FrobSq (M⁻¹ * A).1 ≤ sl2FrobSq A.1) :
    ‖Matrix.trace M.1‖ < 2 := by
  have hsum : (M * A).1 + (M⁻¹ * A).1 = Matrix.trace M.1 • A.1 := by
    change M.1 * A.1 + M⁻¹.1 * A.1 = Matrix.trace M.1 • A.1
    rw [← Matrix.add_mul, sl2_add_inv, Matrix.smul_mul, Matrix.one_mul]
  have hpar := sl2FrobSq_parallelogram (M * A).1 (M⁻¹ * A).1
  rw [hsum, sl2FrobSq_smul] at hpar
  have hdiff_ne : (M * A).1 - (M⁻¹ * A).1 ≠ 0 := by
    intro h0
    have heq : M.1 * A.1 = M⁻¹.1 * A.1 := sub_eq_zero.mp h0
    have hM1 : M.1 = M⁻¹.1 := by
      have hmul := congrArg (fun X ↦ X * A⁻¹.1) heq
      have hAinv : A.1 * A⁻¹.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [Matrix.mul_assoc, hAinv, Matrix.mul_one, Matrix.mul_assoc, hAinv, Matrix.mul_one] at hmul
      exact hmul
    exact hM (Subtype.ext hM1)
  have hdiff_pos : 0 < sl2FrobSq ((M * A).1 - (M⁻¹ * A).1) := sl2FrobSq_pos_of_ne_zero hdiff_ne
  have hA_ne : A.1 ≠ 0 := by
    intro h0
    have hd := Matrix.SpecialLinearGroup.det_coe A
    rw [h0, Matrix.det_zero] at hd
    exact zero_ne_one hd
  have hA_pos : 0 < sl2FrobSq A.1 := sl2FrobSq_pos_of_ne_zero hA_ne
  have hlt_sq : ‖Matrix.trace M.1‖ ^ 2 < 4 := by nlinarith
  nlinarith [norm_nonneg (Matrix.trace M.1)]

/-- Squared Frobenius norm descended to `PSL2C = SL(2, ℂ) / {±I}`. -/
private noncomputable def psl2FrobSq : PSL2C → ℝ :=
  Quotient.lift (fun M : SL2C ↦ sl2FrobSq M.1) fun M₁ M₂ hrel ↦ by
    have hmem : M₁⁻¹ * M₂ ∈ Subgroup.center SL2C := QuotientGroup.leftRel_apply.mp hrel
    rcases (mem_center_sl2C_iff _).mp hmem with h1 | hm1
    · have heq : M₁ = M₂ := inv_mul_eq_one.mp (Subtype.ext h1)
      rw [heq]
    · have heq : M₂.1 = -M₁.1 := by
        have hmul := congrArg (fun X ↦ M₁.1 * X) hm1
        have hinv : M₁.1 * M₁⁻¹.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        change M₁.1 * (M₁⁻¹.1 * M₂.1) = M₁.1 * (-1) at hmul
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at hmul
        exact hmul
      rw [heq, sl2FrobSq_neg]

/-- **Theorem 6 (Multi-step ravel trace exclusion in torsion-free `SL(2, ℂ)` and `PSL(2, ℂ)`)**. -/
theorem sl2C_no_stepRavel_of_pow_trace_ge_two (m : ℕ) (hm : 1 ≤ m) :
    (∀ (Γ : Subgroup UPMech.SL2C), IsMulTorsionFree Γ →
      (∀ g : Γ, g ≠ 1 → ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (2 : ℝ) ≤ ‖Matrix.trace (g ^ j).1.1‖) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel m A) ∧
    (∀ (Γ : Subgroup PSL2C), IsMulTorsionFree Γ →
      (∀ g : UPMech.SL2C, (QuotientGroup.mk g : PSL2C) ∈ Γ →
        (QuotientGroup.mk g : PSL2C) ≠ 1 →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (2 : ℝ) ≤ ‖Matrix.trace (g ^ j).1‖) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel m A) := by
  have _ := hm
  refine ⟨?_, ?_⟩
  · -- Part 1: `SL(2, ℂ)`
    intro Γ htf htr A ⟨hAne, hstep⟩
    obtain ⟨a, haA, hmax⟩ := Finset.exists_max_image A (fun x : Γ ↦ sl2FrobSq x.1.1) hAne
    obtain ⟨g, hgne, hpow⟩ := hstep a haA
    obtain ⟨j, hj1, hjm, hjtr⟩ := htr g hgne
    have hgj_mem : g ^ j * a ∈ A := by
      have h := hpow (j : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast hjm)
      rwa [zpow_natCast] at h
    have hgj_inv_mem : (g ^ j)⁻¹ * a ∈ A := by
      have h := hpow (-(j : ℤ))
        (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast hjm)
      rwa [zpow_neg, zpow_natCast] at h
    have hM_ne : (g ^ j).1 ≠ ((g ^ j).1)⁻¹ := by
      intro heq
      have hsq : g ^ (2 * j) = 1 ^ (2 * j) := by
        rw [one_pow, mul_comm, pow_mul, pow_two]
        apply Subtype.ext
        calc (g ^ j).1 * (g ^ j).1 = ((g ^ j).1)⁻¹ * (g ^ j).1 := by rw [← heq]
          _ = 1 := inv_mul_cancel _
      exact hgne (htf.eq_of_pow_eq_pow_of_commute (by omega) (Commute.one_right g) hsq)
    have hlt := sl2_trace_lt_two_of_frobSq_le (M := (g ^ j).1) (A := a.1) hM_ne
      (hmax (g ^ j * a) hgj_mem) (hmax ((g ^ j)⁻¹ * a) hgj_inv_mem)
    linarith
  · -- Part 2: `PSL(2, ℂ)`
    intro Γ htf htr A ⟨hAne, hstep⟩
    obtain ⟨a, haA, hmax⟩ := Finset.exists_max_image A (fun x : Γ ↦ psl2FrobSq x.1) hAne
    obtain ⟨g, hgne, hpow⟩ := hstep a haA
    obtain ⟨G₀, hG₀⟩ := QuotientGroup.mk_surjective g.1
    obtain ⟨A₀, hA₀⟩ := QuotientGroup.mk_surjective a.1
    have hG₀_mem : (QuotientGroup.mk G₀ : PSL2C) ∈ Γ := hG₀.symm ▸ g.2
    have hG₀_ne : (QuotientGroup.mk G₀ : PSL2C) ≠ 1 := fun h1 ↦
      hgne (Subtype.ext (hG₀.symm.trans h1))
    obtain ⟨j, hj1, hjm, hjtr⟩ := htr G₀ hG₀_mem hG₀_ne
    have hgj_mem : g ^ j * a ∈ A := by
      have h := hpow (j : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast hjm)
      rwa [zpow_natCast] at h
    have hgj_inv_mem : (g ^ j)⁻¹ * a ∈ A := by
      have h := hpow (-(j : ℤ))
        (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast hjm)
      rwa [zpow_neg, zpow_natCast] at h
    have hM_ne : G₀ ^ j ≠ (G₀ ^ j)⁻¹ := by
      intro heq
      have hsqG : (G₀ ^ j) * (G₀ ^ j) = 1 := by
        calc (G₀ ^ j) * (G₀ ^ j) = (G₀ ^ j)⁻¹ * (G₀ ^ j) := by rw [← heq]
          _ = 1 := inv_mul_cancel _
      have hsq : g ^ (2 * j) = 1 ^ (2 * j) := by
        rw [one_pow, mul_comm, pow_mul, pow_two]
        apply Subtype.ext
        change g.1 ^ j * g.1 ^ j = 1
        rw [← hG₀, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, hsqG]
        rfl
      exact hgne (htf.eq_of_pow_eq_pow_of_commute (by omega) (Commute.one_right g) hsq)
    have hle1 : sl2FrobSq (G₀ ^ j * A₀).1 ≤ sl2FrobSq A₀.1 := by
      have hm := hmax (g ^ j * a) hgj_mem
      have h1 : (g ^ j * a).1 = QuotientGroup.mk (G₀ ^ j * A₀) := by
        change g.1 ^ j * a.1 = _
        rw [← hG₀, ← hA₀, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]
      rw [h1, ← hA₀] at hm
      exact hm
    have hle2 : sl2FrobSq ((G₀ ^ j)⁻¹ * A₀).1 ≤ sl2FrobSq A₀.1 := by
      have hm := hmax ((g ^ j)⁻¹ * a) hgj_inv_mem
      have h1 : ((g ^ j)⁻¹ * a).1 = QuotientGroup.mk ((G₀ ^ j)⁻¹ * A₀) := by
        change (g.1 ^ j)⁻¹ * a.1 = _
        rw [← hG₀, ← hA₀, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      rw [h1, ← hA₀] at hm
      exact hm
    have hlt := sl2_trace_lt_two_of_frobSq_le hM_ne hle1 hle2
    linarith

/-! ### Part 2: Universal imaginary quadratic floor `√7` across all `D < 0` -/

/-- Finite arithmetic check for the remaining small imaginary quadratic integers `a² - D b² < 16`
with `b ≠ 0` and `-15 ≤ D ≤ -1`: all satisfy `16 * ‖z² - 2‖² ≥ 112 = 16 * 7`. -/
private lemma quadInt_small_poly_ge_112 :
    ∀ D ∈ Finset.Icc (-15 : ℤ) (-1),
    ∀ a ∈ Finset.Icc (-3 : ℤ) 3,
    ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
      (4 ∣ D ∨ 4 ∣ (D - 1)) → 2 ∣ (a - b * D) → b ≠ 0 → a ^ 2 - D * b ^ 2 < 16 →
      112 ≤ (a ^ 2 + D * b ^ 2 - 8) ^ 2 - 4 * D * a ^ 2 * b ^ 2 := by
  decide

/-- Algebraic floor across ALL negative quadratic discriminants `D < 0` (zero exceptions). -/
lemma quadInt_norm_or_sq_sub_two_ge_sqrt7 (D : ℤ) (hD : IsQuadDisc D) (z : ℂ)
    (hz : IsQuadInt D z) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    (2 : ℝ) ≤ ‖z‖ ∨ Real.sqrt 7 ≤ ‖z ^ 2 - 2‖ := by
  obtain ⟨hDneg, hDmod⟩ := hD
  obtain ⟨a, b, hpar, rfl⟩ := hz
  dsimp only [KRDiffuse.quadInt] at hz0 hz1 hzm1 ⊢
  have hDpos : (0 : ℝ) ≤ -(D : ℝ) := by
    have : D ≤ 0 := le_of_lt hDneg
    have : (D : ℝ) ≤ 0 := by exact_mod_cast this
    linarith
  have hsqrt : Real.sqrt (-(D : ℝ)) ^ 2 = -(D : ℝ) := Real.sq_sqrt hDpos
  have hnz_sq : 4 * ‖(⟨(a : ℝ) / 2, (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2⟩ : ℂ)‖ ^ 2 =
      ((a ^ 2 - D * b ^ 2 : ℤ) : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul]
    nlinarith [hsqrt]
  by_cases h16 : (16 : ℤ) ≤ a ^ 2 - D * b ^ 2
  · left
    have h16R : (16 : ℝ) ≤ ((a ^ 2 - D * b ^ 2 : ℤ) : ℝ) := by exact_mod_cast h16
    have h4 : (4 : ℝ) ≤ ‖(⟨(a : ℝ) / 2, (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2⟩ : ℂ)‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (⟨(a : ℝ) / 2, (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2⟩ : ℂ)]
  · push Not at h16
    by_cases hb0 : b = 0
    · exfalso
      subst hb0
      rw [zero_mul, sub_zero] at hpar
      obtain ⟨k, rfl⟩ := hpar
      have hk_sq : (2 * k) ^ 2 < 16 := by simpa using h16
      have hk_bd : -1 ≤ k ∧ k ≤ 1 := by
        have hk4 : k ^ 2 < 4 := by nlinarith
        constructor <;> nlinarith
      have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · apply hzm1; apply Complex.ext <;> simp
      · apply hz0; apply Complex.ext <;> simp
      · apply hz1; apply Complex.ext <;> simp
    · right
      have hb1 : (1 : ℤ) ≤ b ^ 2 := by
        rcases lt_or_gt_of_ne hb0 with h | h <;> nlinarith
      have hD_le : -15 ≤ D := by nlinarith [sq_nonneg a]
      have ha_bd : -3 ≤ a ∧ a ≤ 3 := by
        have : a ^ 2 ≤ 15 := by nlinarith
        constructor <;> nlinarith
      have hD_le3 : D ≤ -3 := by
        rcases hDmod with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
      have hb_bd : -2 ≤ b ∧ b ≤ 2 := by
        have : 3 * b ^ 2 ≤ 15 := by nlinarith [sq_nonneg a]
        constructor <;> nlinarith
      have h112 : (112 : ℤ) ≤ (a ^ 2 + D * b ^ 2 - 8) ^ 2 - 4 * D * a ^ 2 * b ^ 2 :=
        quadInt_small_poly_ge_112 D (Finset.mem_Icc.mpr ⟨hD_le, by omega⟩)
          a (Finset.mem_Icc.mpr ha_bd) b (Finset.mem_Icc.mpr hb_bd) hDmod hpar hb0 h16
      have h112R : (112 : ℝ) ≤ (((a ^ 2 + D * b ^ 2 - 8) ^ 2 - 4 * D * a ^ 2 * b ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast h112
      set z : ℂ := ⟨(a : ℝ) / 2, (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2⟩
      have hz2_re : (z ^ 2 - 2).re = ((a : ℝ) ^ 2 + (D : ℝ) * (b : ℝ) ^ 2 - 8) / 4 := by
        simp only [z, sq, Complex.sub_re, Complex.mul_re, Complex.re_ofNat]
        nlinarith [hsqrt]
      have hz2_im : (z ^ 2 - 2).im = (2 * (a : ℝ) * (b : ℝ) * Real.sqrt (-(D : ℝ))) / 4 := by
        simp only [z, sq, Complex.sub_im, Complex.mul_im, Complex.im_ofNat]
        ring
      have h16_norm : 16 * ‖z ^ 2 - 2‖ ^ 2 =
          (((a ^ 2 + D * b ^ 2 - 8) ^ 2 - 4 * D * a ^ 2 * b ^ 2 : ℤ) : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz2_re, hz2_im]
        push_cast
        linear_combination 4 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * hsqrt
      have h7_le : (7 : ℝ) ≤ ‖z ^ 2 - 2‖ ^ 2 := by linarith
      have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith [norm_nonneg (z ^ 2 - 2), Real.sqrt_nonneg 7]

/-- In `SL(2, ℂ)`, trace `0`, `1`, or `-1` forces `M ^ 4 = 1`, `M ^ 6 = 1`, or `M ^ 3 = 1`
(and in `PSL2C`, `(mk M) ^ 2 = 1` or `(mk M) ^ 3 = 1`). -/
private lemma sl2_finOrder_of_trace_zero_one_neg_one (M : SL2C) :
    (Matrix.trace M.1 = 0 → M ^ 4 = 1 ∧ (QuotientGroup.mk M : PSL2C) ^ 2 = 1) ∧
    (Matrix.trace M.1 = 1 → M ^ 6 = 1 ∧ (QuotientGroup.mk M : PSL2C) ^ 3 = 1) ∧
    (Matrix.trace M.1 = -1 → M ^ 3 = 1 ∧ (QuotientGroup.mk M : PSL2C) ^ 3 = 1) := by
  have hsq := sl2_sq_eq M
  have hneg_center : ∀ X : SL2C, X.1 = -1 → (QuotientGroup.mk X : PSL2C) = 1 := fun X hX ↦ by
    change (QuotientGroup.mk X : PSL2C) = QuotientGroup.mk 1
    exact QuotientGroup.eq.mpr (by simpa using (mem_center_sl2C_iff X).mpr (Or.inr hX))
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [h0, zero_smul, zero_sub] at hsq
    have h4 : M ^ 4 = 1 := by
      apply Subtype.ext
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Matrix.SpecialLinearGroup.coe_mul, hsq]
      simp
    exact ⟨h4, by rw [← QuotientGroup.mk_pow]; exact hneg_center (M ^ 2) hsq⟩
  · intro h1
    rw [h1, one_smul] at hsq
    have h3m1 : (M ^ 3).1 = -1 := by
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, hsq, Matrix.sub_mul, Matrix.one_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, ← pow_two, hsq]
      abel
    have h6 : M ^ 6 = 1 := by
      apply Subtype.ext
      rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, Matrix.SpecialLinearGroup.coe_mul, h3m1]
      simp
    exact ⟨h6, by rw [← QuotientGroup.mk_pow]; exact hneg_center (M ^ 3) h3m1⟩
  · intro hm1
    rw [hm1, neg_smul, one_smul] at hsq
    have h3 : M ^ 3 = 1 := by
      apply Subtype.ext
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, hsq, Matrix.sub_mul, Matrix.neg_mul,
        Matrix.one_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← pow_two, hsq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.SpecialLinearGroup.coe_one]
      ring
    exact ⟨h3, by rw [← QuotientGroup.mk_pow, h3]; rfl⟩

/-! ### Part 3: Torsion-freeness, `𝒪_{-3}` traces, and non-diffuseness of `UPMech.m036Subgroup` -/

/-- Any nontrivial finite-order element of `SL(2, ℂ)` has real trace in `[-2, 2)` (never `2`). -/
private lemma sl2_finOrder_trace_real_le_two {M : SL2C} {n : ℕ} (hn : n ≠ 0)
    (hpow : M ^ n = 1) (hM : M ≠ 1) :
    (Matrix.trace M.1).im = 0 ∧ ‖Matrix.trace M.1‖ ≤ 2 ∧ Matrix.trace M.1 ≠ 2 := by
  by_cases h2 : Matrix.trace M.1 = 2
  · exfalso
    let A : Matrix (Fin 2) (Fin 2) ℂ := M.1
    let N : Matrix (Fin 2) (Fin 2) ℂ := A - 1
    have hsqA : A * A = (2 : ℂ) • A - 1 := by
      have hsq := sl2_sq_eq M
      rw [h2, pow_two, Matrix.SpecialLinearGroup.coe_mul] at hsq
      exact hsq
    have hN2 : N * N = 0 := by
      dsimp only [N]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsqA]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hij : i = j <;> simp [hij] <;> ring
    have hA_eq : A = 1 + N := by
      ext i j
      simp only [N, Matrix.add_apply, Matrix.sub_apply]
      ring
    have hpow_unip : ∀ k : ℕ, (M ^ k).1 = 1 + (k : ℂ) • N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
        change (1 + (k : ℂ) • N) * A = 1 + ((k + 1 : ℕ) : ℂ) • N
        rw [hA_eq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, hN2, smul_zero, add_zero]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    have hn1 := hpow_unip n
    rw [hpow, Matrix.SpecialLinearGroup.coe_one] at hn1
    have h0 : (n : ℂ) • N = 0 := by
      have := congrArg (fun X ↦ X - 1) hn1.symm
      simpa using this
    have hne0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hN0 : N = 0 := (smul_eq_zero.mp h0).resolve_left hne0
    exact hM (Subtype.ext (sub_eq_zero.mp hN0))
  · by_cases hm2 : Matrix.trace M.1 = -2
    · rw [hm2]
      exact ⟨by simp, by norm_num, by norm_num⟩
    · set t : ℂ := Matrix.trace M.1
      obtain ⟨s, hs⟩ := exists_csqrt (t ^ 2 - 4)
      have hsne : s ≠ 0 := by
        intro hs0
        rw [hs0, zero_pow (by norm_num)] at hs
        have hfac : (t - 2) * (t + 2) = 0 := by linear_combination -hs
        rcases mul_eq_zero.mp hfac with h | h
        · exact h2 (sub_eq_zero.mp h)
        · exact hm2 (by linear_combination h)
      let lam : ℂ := (t + s) / 2
      have hroot : lam ^ 2 - t * lam + 1 = 0 := by
        dsimp only [lam]; linear_combination hs / 4
      have hlam : lam ≠ 0 := by
        intro h0; rw [h0] at hroot; norm_num at hroot
      have hne : lam ≠ lam⁻¹ := by
        intro heq
        have hsq : lam ^ 2 = 1 := by
          calc lam ^ 2 = lam * lam := sq lam
            _ = lam * lam⁻¹ := by rw [← heq]
            _ = 1 := mul_inv_cancel₀ hlam
        have hmul : lam * (t - 2 * lam) = 0 := by linear_combination -hroot - hsq
        have h2l : t = 2 * lam := by
          rcases mul_eq_zero.mp hmul with h | h
          · exact (hlam h).elim
          · linear_combination h
        have hs0 : s = 0 := by dsimp only [lam] at h2l; linear_combination -h2l
        exact hsne hs0
      obtain ⟨P, hP⟩ := sl2_diagonalize M lam hlam hne hroot
      have hpow_diag : ∀ k : ℕ, ((P * M * P⁻¹) ^ k).1 = !![lam ^ k, 0; 0, (lam⁻¹) ^ k] := by
        intro k
        induction k with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ k ih =>
          rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hP]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      have hconj_pow : (P * M * P⁻¹) ^ n = 1 := by
        rw [conj_pow, hpow, mul_one, mul_inv_cancel]
      have hdiag_n := hpow_diag n
      rw [hconj_pow] at hdiag_n
      have hlam_n : lam ^ n = 1 := by
        have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) hdiag_n
        simpa using h00.symm
      have hnorm_n : ‖lam‖ ^ n = 1 := by
        rw [← norm_pow, hlam_n, norm_one]
      have hnorm1 : ‖lam‖ = 1 := by
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have : ‖lam‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg lam) hlt hn
          linarith
        · have : 1 < ‖lam‖ ^ n := one_lt_pow₀ hgt hn
          linarith
      have hinv_conj : lam⁻¹ = starRingEnd ℂ lam := by
        have hmc : lam * starRingEnd ℂ lam = 1 := by
          rw [Complex.mul_conj, ← Complex.sq_norm, hnorm1]; simp
        exact inv_eq_of_mul_eq_one_right hmc
      have ht_eq : t = lam + lam⁻¹ := by
        apply mul_left_cancel₀ hlam
        linear_combination -hroot - mul_inv_cancel₀ hlam
      have ht_real : t = ((2 * lam.re : ℝ) : ℂ) := by
        rw [ht_eq, hinv_conj]
        apply Complex.ext <;> simp [two_mul]
      refine ⟨?_, ?_, h2⟩
      · rw [ht_real]; simp
      · rw [ht_real, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        have habs : |lam.re| ≤ ‖lam‖ := Complex.abs_re_le_norm lam
        linarith

private lemma m036Subgroup_trace_quadInt (g : UPMech.m036Subgroup) :
    IsQuadInt (-3) (Matrix.trace g.1.1) := by
  obtain ⟨x, hx⟩ := g.2
  obtain ⟨w, rfl⟩ := Five.represented x
  have htr_mat : Matrix.trace g.1.1 =
      Boundary.tr (M036.Rep.ρ (Proof.val Witness.M44.r Witness.M44.s w)) := by
    rw [← hx]
    simp [m036SL2, UPMech.matToSL2, Boundary.tr, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rfl
  rw [htr_mat, M036.Rep.ρ_trace w]
  rcases Five.tr (Five.coeff w) with ⟨u, v⟩
  refine ⟨2 * u + v, v, ⟨u + 2 * v, by ring⟩, ?_⟩
  apply Complex.ext
  · simp only [KRDiffuse.quadInt, Five.eval, M036.Rep.t, Complex.add_re, Complex.intCast_re,
      Complex.mul_re, Complex.intCast_im, zero_mul, sub_zero, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]
    ring
  · simp only [KRDiffuse.quadInt, Five.eval, M036.Rep.t, Complex.add_im, Complex.intCast_im,
      Complex.mul_im, Complex.intCast_re, zero_add, Int.cast_neg, Int.cast_ofNat, neg_neg]
    ring

private lemma m036Subgroup_isMulTorsionFree : IsMulTorsionFree UPMech.m036Subgroup where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : UPMech.m036Subgroup := a * b⁻¹
    have hgn : g ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hg1 : g = 1 := by
      by_contra hgne
      have hMne : g.1 ≠ 1 := fun h1 ↦ hgne (Subtype.ext h1)
      have hMpow : g.1 ^ n = 1 := congrArg Subtype.val hgn
      obtain ⟨him, hle2, hne2⟩ := sl2_finOrder_trace_real_le_two hn hMpow hMne
      obtain ⟨x, hx⟩ := g.2
      obtain ⟨w, rfl⟩ := Five.represented x
      have htr_eq : Matrix.trace g.1.1 =
          Boundary.tr (M036.Rep.ρ (Proof.val Witness.M44.r Witness.M44.s w)) := by
        rw [← hx]
        simp [m036SL2, UPMech.matToSL2, Boundary.tr, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        rfl
      by_cases hlt2 : ‖Matrix.trace g.1.1‖ < 2
      · have hnsq : Complex.normSq
            (Boundary.tr
              (M036.Faithful.model.ρ (Proof.val Witness.M44.r Witness.M44.s w))) < 4 := by
          change Complex.normSq (Boundary.tr (M036.Rep.ρ _)) < 4
          rw [← htr_eq, ← Complex.sq_norm]
          nlinarith [norm_nonneg (Matrix.trace g.1.1)]
        have hshort := Boundary.short M036.Faithful.model _ hnsq
        change Boundary.tr (M036.Rep.ρ _) = M036.Rep.t ∨
          Boundary.tr (M036.Rep.ρ _) = 1 - M036.Rep.t at hshort
        rw [← htr_eq] at hshort
        have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        rcases hshort with ht | ht
        · have := congrArg Complex.im ht
          simp [M036.Rep.t, him] at this
          linarith
        · have := congrArg Complex.im ht
          simp [M036.Rep.t, him] at this
      · have heq2 : ‖Matrix.trace g.1.1‖ = 2 := le_antisymm hle2 (le_of_not_gt hlt2)
        have hre_sq : (Matrix.trace g.1.1).re ^ 2 = 4 := by
          have h1 : ‖Matrix.trace g.1.1‖ ^ 2 = 4 := by rw [heq2]; norm_num
          rw [Complex.sq_norm, Complex.normSq_apply, him] at h1
          linarith
        have hre_cases : (Matrix.trace g.1.1).re = 2 ∨ (Matrix.trace g.1.1).re = -2 := by
          have hfac : ((Matrix.trace g.1.1).re - 2) * ((Matrix.trace g.1.1).re + 2) = 0 := by
            linarith
          rcases mul_eq_zero.mp hfac with h | h
          · left; linarith
          · right; linarith
        rcases hre_cases with hre2 | hrem2
        · apply hne2
          apply Complex.ext <;> simp [hre2, him]
        · have hm2 : Matrix.trace g.1.1 = -2 := by
            apply Complex.ext <;> simp [hrem2, him]
          have htw := M036.Rep.ρ_trace w
          rw [← htr_eq, hm2] at htw
          have hinv := congrArg Prod.fst (Nine.invariant w)
          dsimp [Nine.data, Nine.need] at hinv
          rcases htrw : Five.tr (Five.coeff w) with ⟨u, v⟩
          rw [htrw] at htw hinv
          have hev : Five.eval M036.Rep.t (u, v) = Five.eval M036.Rep.t (-2, 0) := by
            rw [← htw]; simp [Five.eval]
          obtain ⟨rfl, rfl⟩ := M036.Rep.eval_t_inj hev
          exact (by decide +kernel : ((-2 : Nine.F) - (0 : Nine.F)) ≠ (-1 : Nine.F)) hinv
    exact mul_inv_eq_one.mp hg1

private lemma m036Subgroup_not_diffuse : ¬ Collision.Diffuse UPMech.m036Subgroup := by
  intro hdiff
  have hinj : Function.Injective m036SL2.rangeRestrict := by
    intro g₁ g₂ heq
    have hval : m036SL2 g₁ = m036SL2 g₂ := congrArg Subtype.val heq
    have hmat : M036.Rep.ρ g₁ = M036.Rep.ρ g₂ := by
      have h00 : (M036.Rep.ρ g₁).a = (M036.Rep.ρ g₂).a :=
        congrArg (fun X : SL2C ↦ X.1 0 0) hval
      have h01 : (M036.Rep.ρ g₁).b = (M036.Rep.ρ g₂).b :=
        congrArg (fun X : SL2C ↦ X.1 0 1) hval
      have h10 : (M036.Rep.ρ g₁).c = (M036.Rep.ρ g₂).c :=
        congrArg (fun X : SL2C ↦ X.1 1 0) hval
      have h11 : (M036.Rep.ρ g₁).d = (M036.Rep.ρ g₂).d :=
        congrArg (fun X : SL2C ↦ X.1 1 1) hval
      exact Character.same h00 h01 h10 h11
    exact M036.Faithful.ρ_inj hmat
  have hdiffM44 : Collision.Diffuse Witness.M44.GroupOfFilling :=
    @Collision.Diffuse.of_injective _ _ _ _ m036SL2.rangeRestrict hinj hdiff
  have hdiffG : Collision.Diffuse M036.G :=
    M036.Proved.equivM44.diffuse_iff.mpr hdiffM44
  apply M036.Proved.not_diffuse
  intro A hAne
  obtain ⟨a, ha⟩ := hdiffG.exists_isExtremal hAne
  exact ⟨a, ha.1, ha.2⟩

private lemma q7Group_trace_quadInt (g : Depth1.q7Group) :
    IsQuadInt (-7) (Matrix.trace g.1.1) := by
  obtain ⟨X, _, _, hX⟩ := g.2
  rw [← hX, Depth1.r0ToMat_trace]
  rcases Depth1.r0Tr X with ⟨u, v⟩
  refine ⟨2 * u + v, v, ⟨u + 4 * v, by ring⟩, ?_⟩
  apply Complex.ext
  · simp only [KRDiffuse.quadInt, Depth1.zwToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Depth1.wC, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, zero_mul,
      sub_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [KRDiffuse.quadInt, Depth1.zwToC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Depth1.wC, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_add,
      Int.cast_neg, Int.cast_ofNat, neg_neg]
    ring

/-! ### Part 4: Theorem 7 assembly -/

/-- **Theorem 7 (Universal imaginary quadratic no-2-step-ravel law across all negative
discriminants `D < 0` with zero exceptions and sharp floor `√7`)**. -/
theorem quadInt_no_twoStepRavel_all_negDisc :
    (∀ D : ℤ, IsQuadDisc D → ∀ z : ℂ, IsQuadInt D z →
      z ≠ 0 → z ≠ 1 → z ≠ -1 →
      (2 : ℝ) ≤ ‖z‖ ∨ Real.sqrt 7 ≤ ‖z ^ 2 - 2‖) ∧
    (IsQuadDisc (-3) ∧ ∃ z : ℂ, IsQuadInt (-3) z ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧
      ‖z‖ = 1 ∧ ‖z ^ 2 - 2‖ = Real.sqrt 7) ∧
    (∀ D : ℤ, IsQuadDisc D → ∀ (Γ : Subgroup UPMech.SL2C), IsMulTorsionFree Γ →
      (∀ g : Γ, IsQuadInt D (Matrix.trace g.1.1)) →
      (∀ g : Γ, g ≠ 1 →
        (2 : ℝ) ≤ ‖Matrix.trace g.1.1‖ ∨ Real.sqrt 7 ≤ ‖Matrix.trace (g ^ 2).1.1‖) ∧
      (∀ A : Finset Γ, ¬ DepthInv.IsStepRavel 2 A)) ∧
    (∀ D : ℤ, IsQuadDisc D → ∀ (Γ : Subgroup PSL2C), IsMulTorsionFree Γ →
      (∀ g : UPMech.SL2C, (QuotientGroup.mk g : PSL2C) ∈ Γ → IsQuadInt D (Matrix.trace g.1)) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel 2 A) ∧
    (IsMulTorsionFree UPMech.m036Subgroup ∧
      (∀ g : UPMech.m036Subgroup, IsQuadInt (-3) (Matrix.trace g.1.1)) ∧
      ¬ Collision.Diffuse UPMech.m036Subgroup ∧
      (∀ A : Finset UPMech.m036Subgroup, ¬ DepthInv.IsStepRavel 2 A)) ∧
    (IsMulTorsionFree Depth1.q7Group ∧
      (∀ g : Depth1.q7Group, IsQuadInt (-7) (Matrix.trace g.1.1)) ∧
      ¬ Collision.Diffuse Depth1.q7Group ∧
      UniqueProds Depth1.q7Group ∧
      (∀ A : Finset Depth1.q7Group, ¬ DepthInv.IsStepRavel 2 A)) := by
  have h2_le_sqrt7 : (2 : ℝ) ≤ Real.sqrt 7 := by
    have hsq : (2 : ℝ) ^ 2 ≤ Real.sqrt 7 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have hSL2_law : ∀ D : ℤ, IsQuadDisc D → ∀ (Γ : Subgroup UPMech.SL2C), IsMulTorsionFree Γ →
      (∀ g : Γ, IsQuadInt D (Matrix.trace g.1.1)) →
      (∀ g : Γ, g ≠ 1 →
        (2 : ℝ) ≤ ‖Matrix.trace g.1.1‖ ∨ Real.sqrt 7 ≤ ‖Matrix.trace (g ^ 2).1.1‖) ∧
      (∀ A : Finset Γ, ¬ DepthInv.IsStepRavel 2 A) := by
    intro D hD Γ htf htr
    have hfloor : ∀ g : Γ, g ≠ 1 →
        (2 : ℝ) ≤ ‖Matrix.trace g.1.1‖ ∨ Real.sqrt 7 ≤ ‖Matrix.trace (g ^ 2).1.1‖ := by
      intro g hgne
      have hfo := sl2_finOrder_of_trace_zero_one_neg_one g.1
      have hne0 : Matrix.trace g.1.1 ≠ 0 := fun h0 ↦ hgne (by
        have h4 : g ^ 4 = 1 ^ 4 := by rw [one_pow]; exact Subtype.ext (hfo.1 h0).1
        exact htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right g) h4)
      have hne1 : Matrix.trace g.1.1 ≠ 1 := fun h1 ↦ hgne (by
        have h6 : g ^ 6 = 1 ^ 6 := by rw [one_pow]; exact Subtype.ext (hfo.2.1 h1).1
        exact htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right g) h6)
      have hnem1 : Matrix.trace g.1.1 ≠ -1 := fun hm1 ↦ hgne (by
        have h3 : g ^ 3 = 1 ^ 3 := by rw [one_pow]; exact Subtype.ext (hfo.2.2 hm1).1
        exact htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right g) h3)
      have hstep := quadInt_norm_or_sq_sub_two_ge_sqrt7 D hD _ (htr g) hne0 hne1 hnem1
      rwa [← sl2_trace_sq g.1] at hstep
    refine ⟨hfloor, (sl2C_no_stepRavel_of_pow_trace_ge_two 2 (by decide)).1 Γ htf ?_⟩
    intro g hgne
    rcases hfloor g hgne with h1 | h2
    · exact ⟨1, by decide, by decide, by simpa using h1⟩
    · exact ⟨2, by decide, by decide, h2_le_sqrt7.trans h2⟩
  have hPSL2_law : ∀ D : ℤ, IsQuadDisc D → ∀ (Γ : Subgroup PSL2C), IsMulTorsionFree Γ →
      (∀ g : UPMech.SL2C, (QuotientGroup.mk g : PSL2C) ∈ Γ → IsQuadInt D (Matrix.trace g.1)) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel 2 A := by
    intro D hD Γ htf htr
    refine (sl2C_no_stepRavel_of_pow_trace_ge_two 2 (by decide)).2 Γ htf ?_
    intro g hg_mem hg_ne
    let gΓ : Γ := ⟨QuotientGroup.mk g, hg_mem⟩
    have hgΓ_ne : gΓ ≠ 1 := fun h1 ↦ hg_ne (congrArg Subtype.val h1)
    have hfo := sl2_finOrder_of_trace_zero_one_neg_one g
    have hne0 : Matrix.trace g.1 ≠ 0 := fun h0 ↦ hgΓ_ne (by
      have h2 : gΓ ^ 2 = 1 ^ 2 := by rw [one_pow]; exact Subtype.ext (hfo.1 h0).2
      exact htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right gΓ) h2)
    have hne1 : Matrix.trace g.1 ≠ 1 := fun h1 ↦ hgΓ_ne (by
      have h3 : gΓ ^ 3 = 1 ^ 3 := by rw [one_pow]; exact Subtype.ext (hfo.2.1 h1).2
      exact htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right gΓ) h3)
    have hnem1 : Matrix.trace g.1 ≠ -1 := fun hm1 ↦ hgΓ_ne (by
      have h3 : gΓ ^ 3 = 1 ^ 3 := by rw [one_pow]; exact Subtype.ext (hfo.2.2 hm1).2
      exact htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right gΓ) h3)
    have hstep := quadInt_norm_or_sq_sub_two_ge_sqrt7 D hD _ (htr g hg_mem) hne0 hne1 hnem1
    rw [← sl2_trace_sq g] at hstep
    rcases hstep with h1 | h2
    · exact ⟨1, by decide, by decide, by simpa using h1⟩
    · exact ⟨2, by decide, by decide, h2_le_sqrt7.trans h2⟩
  have hD3 : IsQuadDisc (-3) := ⟨by decide, Or.inr (by decide)⟩
  have hD7 : IsQuadDisc (-7) := ⟨by decide, Or.inr (by decide)⟩
  refine ⟨quadInt_norm_or_sq_sub_two_ge_sqrt7, ?_, hSL2_law, hPSL2_law, ?_, ?_⟩
  · -- Sharpness at `D = -3` with `z = (1 + i √3) / 2`
    refine ⟨hD3, ⟨1 / 2, Real.sqrt 3 / 2⟩, ⟨1, 1, by decide, by simp [KRDiffuse.quadInt]⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have := congrArg Complex.re h0
      norm_num at this
    · intro h1
      have := congrArg Complex.re h1
      norm_num at this
    · intro hm1
      have := congrArg Complex.re hm1
      norm_num at this
    · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ‖(⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      nlinarith [norm_nonneg (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ)]
    · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have hsq : ‖(⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 - 2‖ ^ 2 = 7 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat]
        nlinarith
      nlinarith [norm_nonneg ((⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 - 2), Real.sqrt_nonneg 7]
  · -- Instantiation on `UPMech.m036Subgroup`
    refine ⟨m036Subgroup_isMulTorsionFree, m036Subgroup_trace_quadInt, m036Subgroup_not_diffuse,
      (hSL2_law (-3) hD3 UPMech.m036Subgroup m036Subgroup_isMulTorsionFree
        m036Subgroup_trace_quadInt).2⟩
  · -- Instantiation on `Depth1.q7Group`
    have hq7 := Depth1.Proved.q7Group_uniqueProds_not_diffuse
    refine ⟨hq7.1, q7Group_trace_quadInt, hq7.2.2.1, hq7.2.1,
      (hSL2_law (-7) hD7 Depth1.q7Group hq7.1 q7Group_trace_quadInt).2⟩

end UPLaw.TraceRavel
