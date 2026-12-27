/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.SL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-discrete barrier in `SL(2, ℂ)` (Theorem 15)

This file proves Theorem 15 of `UPMech`:

* `UPMech.Barriers.not_depthOne_of_dense_sl2C`: no dense subgroup `Γ ≤ SL(2, ℂ)` containing a
  nontrivial element with `‖tr(g)‖ < 2` can satisfy depth-1 peak-freeness.
-/

@[expose] public section

namespace UPMech.Barriers

open Complex Matrix Finset UPMech UPMech.Game UPMech.SL2

section DenseBarrier

noncomputable section

/-- Upper-triangular unipotent element `![[1, z; 0, 1]]` in `SL(2, ℂ)`. -/
private def unipSL2 (z : ℂ) : SL2C :=
  ⟨!![1, z; 0, 1], by rw [Matrix.det_fin_two]; simp⟩

private lemma sl2Act_unipSL2 (z : ℂ) (v : ℂ × ℂ) :
    sl2Act (unipSL2 z) v = (v.1 + z * v.2, v.2) := by
  apply Prod.ext <;> simp [sl2Act, unipSL2]

/-- Conjugating `sl2Act` preserves `sl2Wedge`. -/
private lemma sl2Wedge_conj_act (P X Y : SL2C) (u v : ℂ × ℂ) :
    sl2Wedge (sl2Act X (sl2Act P⁻¹ u)) (sl2Act Y (sl2Act P⁻¹ v)) =
      sl2Wedge (sl2Act (P * X * P⁻¹) u) (sl2Act (P * Y * P⁻¹) v) := by
  rw [← sl2Wedge_inv P (sl2Act X (sl2Act P⁻¹ u)) (sl2Act Y (sl2Act P⁻¹ v)),
    ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_assoc, mul_assoc]

/-- Each entry of a `2 × 2` complex matrix has norm at most `√(sl2FrobSq M)`. -/
private lemma norm_entry_le_sqrt_sl2FrobSq (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖M i j‖ ≤ Real.sqrt (sl2FrobSq M) := by
  apply Real.le_sqrt_of_sq_le
  fin_cases i <;> fin_cases j
  · change ‖M 0 0‖ ^ 2 ≤ sl2FrobSq M
    unfold sl2FrobSq; nlinarith [sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]
  · change ‖M 0 1‖ ^ 2 ≤ sl2FrobSq M
    unfold sl2FrobSq; nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]
  · change ‖M 1 0‖ ^ 2 ≤ sl2FrobSq M
    unfold sl2FrobSq; nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 1‖]
  · change ‖M 1 1‖ ^ 2 ≤ sl2FrobSq M
    unfold sl2FrobSq; nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖]

/-- Lipschitz bound on `sl2Wedge (sl2Act X u) v` in Frobenius norm. -/
private lemma sl2Wedge_act_left_lipschitz (X Y : SL2C) (u v : ℂ × ℂ) :
    ‖sl2Wedge (sl2Act X u) v - sl2Wedge (sl2Act Y u) v‖ ≤
      Real.sqrt (sl2FrobSq (X.1 - Y.1)) * ((‖u.1‖ + ‖u.2‖) * (‖v.1‖ + ‖v.2‖)) := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := X.1 - Y.1
  set r : ℝ := Real.sqrt (sl2FrobSq D)
  have h00 : ‖D 0 0‖ ≤ r := norm_entry_le_sqrt_sl2FrobSq D 0 0
  have h01 : ‖D 0 1‖ ≤ r := norm_entry_le_sqrt_sl2FrobSq D 0 1
  have h10 : ‖D 1 0‖ ≤ r := norm_entry_le_sqrt_sl2FrobSq D 1 0
  have h11 : ‖D 1 1‖ ≤ r := norm_entry_le_sqrt_sl2FrobSq D 1 1
  have hdiff : sl2Wedge (sl2Act X u) v - sl2Wedge (sl2Act Y u) v =
      (D 0 0 * u.1 * v.2 + D 0 1 * u.2 * v.2) -
        (D 1 0 * u.1 * v.1 + D 1 1 * u.2 * v.1) := by
    simp only [D, sl2Wedge, sl2Act, Matrix.sub_apply]; ring
  rw [hdiff]
  have h1 : ‖(D 0 0 * u.1 * v.2 + D 0 1 * u.2 * v.2) -
      (D 1 0 * u.1 * v.1 + D 1 1 * u.2 * v.1)‖ ≤
      (‖D 0 0‖ * ‖u.1‖ * ‖v.2‖ + ‖D 0 1‖ * ‖u.2‖ * ‖v.2‖) +
        (‖D 1 0‖ * ‖u.1‖ * ‖v.1‖ + ‖D 1 1‖ * ‖u.2‖ * ‖v.1‖) := by
    calc
      ‖(D 0 0 * u.1 * v.2 + D 0 1 * u.2 * v.2) -
          (D 1 0 * u.1 * v.1 + D 1 1 * u.2 * v.1)‖
        ≤ ‖D 0 0 * u.1 * v.2 + D 0 1 * u.2 * v.2‖ +
            ‖D 1 0 * u.1 * v.1 + D 1 1 * u.2 * v.1‖ := norm_sub_le _ _
      _ ≤ (‖D 0 0 * u.1 * v.2‖ + ‖D 0 1 * u.2 * v.2‖) +
            (‖D 1 0 * u.1 * v.1‖ + ‖D 1 1 * u.2 * v.1‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖D 0 0‖ * ‖u.1‖ * ‖v.2‖ + ‖D 0 1‖ * ‖u.2‖ * ‖v.2‖) +
            (‖D 1 0‖ * ‖u.1‖ * ‖v.1‖ + ‖D 1 1‖ * ‖u.2‖ * ‖v.1‖) := by
          simp only [norm_mul]
  have hu1 : 0 ≤ ‖u.1‖ := norm_nonneg _
  have hu2 : 0 ≤ ‖u.2‖ := norm_nonneg _
  have hv1 : 0 ≤ ‖v.1‖ := norm_nonneg _
  have hv2 : 0 ≤ ‖v.2‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h00 (mul_nonneg hu1 hv2),
    mul_le_mul_of_nonneg_right h01 (mul_nonneg hu2 hv2),
    mul_le_mul_of_nonneg_right h10 (mul_nonneg hu1 hv1),
    mul_le_mul_of_nonneg_right h11 (mul_nonneg hu2 hv1)]

/-- Lipschitz bound on `sl2Wedge u (sl2Act X v)` in Frobenius norm. -/
private lemma sl2Wedge_act_right_lipschitz (X Y : SL2C) (u v : ℂ × ℂ) :
    ‖sl2Wedge u (sl2Act X v) - sl2Wedge u (sl2Act Y v)‖ ≤
      Real.sqrt (sl2FrobSq (X.1 - Y.1)) * ((‖v.1‖ + ‖v.2‖) * (‖u.1‖ + ‖u.2‖)) := by
  have h := sl2Wedge_act_left_lipschitz X Y v u
  have heq : sl2Wedge u (sl2Act X v) - sl2Wedge u (sl2Act Y v) =
      -(sl2Wedge (sl2Act X v) u - sl2Wedge (sl2Act Y v) u) := by
    rw [sl2Wedge_swap u (sl2Act X v), sl2Wedge_swap u (sl2Act Y v)]; ring
  rw [heq, norm_neg]
  exact h

/-- Any nontrivial `M : SL2C` satisfying 4 strict wedge bounds can be approximated in a dense
subgroup `Γ` by a nontrivial `h : Γ` satisfying all 4 weak bounds. -/
private lemma dense_approx_cell (Γ : Subgroup SL2C)
    (hdense : ∀ M : SL2C, ∀ ε : ℝ, 0 < ε → ∃ h ∈ Γ, sl2FrobSq (h.1 - M.1) < ε)
    (M : SL2C) (hM_ne : M ≠ 1) (u v₁ v₂ w₁ w₂ z : ℂ × ℂ) (R : ℝ)
    (h1 : ‖sl2Wedge (sl2Act M u) v₁‖ < R) (h2 : ‖sl2Wedge (sl2Act M u) v₂‖ < R)
    (h3 : ‖sl2Wedge w₁ (sl2Act M z)‖ < R) (h4 : ‖sl2Wedge w₂ (sl2Act M z)‖ < R) :
    ∃ h : Γ, h ≠ 1 ∧
      ‖sl2Wedge (sl2Act h.1 u) v₁‖ ≤ R ∧ ‖sl2Wedge (sl2Act h.1 u) v₂‖ ≤ R ∧
      ‖sl2Wedge w₁ (sl2Act h.1 z)‖ ≤ R ∧ ‖sl2Wedge w₂ (sl2Act h.1 z)‖ ≤ R := by
  have hM_frob : 0 < sl2FrobSq (M.1 - 1) := by
    by_contra hle
    push Not at hle
    unfold sl2FrobSq at hle
    apply hM_ne
    apply Subtype.ext
    have h00 : ‖(M.1 - 1) 0 0‖ = 0 := by
      nlinarith [sq_nonneg ‖(M.1 - 1) 0 0‖, sq_nonneg ‖(M.1 - 1) 0 1‖,
        sq_nonneg ‖(M.1 - 1) 1 0‖, sq_nonneg ‖(M.1 - 1) 1 1‖, norm_nonneg ((M.1 - 1) 0 0)]
    have h01 : ‖(M.1 - 1) 0 1‖ = 0 := by
      nlinarith [sq_nonneg ‖(M.1 - 1) 0 0‖, sq_nonneg ‖(M.1 - 1) 0 1‖,
        sq_nonneg ‖(M.1 - 1) 1 0‖, sq_nonneg ‖(M.1 - 1) 1 1‖, norm_nonneg ((M.1 - 1) 0 1)]
    have h10 : ‖(M.1 - 1) 1 0‖ = 0 := by
      nlinarith [sq_nonneg ‖(M.1 - 1) 0 0‖, sq_nonneg ‖(M.1 - 1) 0 1‖,
        sq_nonneg ‖(M.1 - 1) 1 0‖, sq_nonneg ‖(M.1 - 1) 1 1‖, norm_nonneg ((M.1 - 1) 1 0)]
    have h11 : ‖(M.1 - 1) 1 1‖ = 0 := by
      nlinarith [sq_nonneg ‖(M.1 - 1) 0 0‖, sq_nonneg ‖(M.1 - 1) 0 1‖,
        sq_nonneg ‖(M.1 - 1) 1 0‖, sq_nonneg ‖(M.1 - 1) 1 1‖, norm_nonneg ((M.1 - 1) 1 1)]
    ext i j
    fin_cases i <;> fin_cases j
    · exact sub_eq_zero.mp (norm_eq_zero.mp h00)
    · exact sub_eq_zero.mp (norm_eq_zero.mp h01)
    · exact sub_eq_zero.mp (norm_eq_zero.mp h10)
    · exact sub_eq_zero.mp (norm_eq_zero.mp h11)
  set δ : ℝ := min (min (R - ‖sl2Wedge (sl2Act M u) v₁‖) (R - ‖sl2Wedge (sl2Act M u) v₂‖))
    (min (R - ‖sl2Wedge w₁ (sl2Act M z)‖) (R - ‖sl2Wedge w₂ (sl2Act M z)‖))
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
    (lt_min (sub_pos.mpr h3) (sub_pos.mpr h4))
  set C : ℝ := 1 + (‖u.1‖ + ‖u.2‖) * (‖v₁.1‖ + ‖v₁.2‖ + ‖v₂.1‖ + ‖v₂.2‖) +
    (‖z.1‖ + ‖z.2‖) * (‖w₁.1‖ + ‖w₁.2‖ + ‖w₂.1‖ + ‖w₂.2‖)
  have hC : 1 ≤ C := by
    dsimp only [C]
    have hA : 0 ≤ (‖u.1‖ + ‖u.2‖) * (‖v₁.1‖ + ‖v₁.2‖ + ‖v₂.1‖ + ‖v₂.2‖) :=
      mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (by linarith [norm_nonneg v₁.1, norm_nonneg v₁.2, norm_nonneg v₂.1, norm_nonneg v₂.2])
    have hB : 0 ≤ (‖z.1‖ + ‖z.2‖) * (‖w₁.1‖ + ‖w₁.2‖ + ‖w₂.1‖ + ‖w₂.2‖) :=
      mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (by linarith [norm_nonneg w₁.1, norm_nonneg w₁.2, norm_nonneg w₂.1, norm_nonneg w₂.2])
    linarith
  have hC_pos : 0 < C := by linarith
  set ε : ℝ := min (sl2FrobSq (M.1 - 1)) ((δ / C) ^ 2)
  have hε : 0 < ε := lt_min hM_frob (pow_pos (div_pos hδ hC_pos) 2)
  obtain ⟨h, hhΓ, hh_close⟩ := hdense M ε hε
  have hh_ne : (⟨h, hhΓ⟩ : Γ) ≠ 1 := by
    intro h1
    have hval : h = 1 := congrArg Subtype.val h1
    have hf1 : sl2FrobSq (h.1 - M.1) = sl2FrobSq (M.1 - 1) := by
      rw [hval]
      change sl2FrobSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - M.1) = sl2FrobSq (M.1 - 1)
      simp only [sl2FrobSq, Matrix.sub_apply]
      have hn : ∀ a b : ℂ, ‖a - b‖ = ‖b - a‖ := norm_sub_rev
      rw [hn _ (M.1 0 0), hn _ (M.1 0 1), hn _ (M.1 1 0), hn _ (M.1 1 1)]
    have hlt : sl2FrobSq (h.1 - M.1) < sl2FrobSq (M.1 - 1) :=
      lt_of_lt_of_le hh_close (min_le_left _ _)
    linarith
  have hsqrt : Real.sqrt (sl2FrobSq (h.1 - M.1)) ≤ δ / C := by
    have hle : sl2FrobSq (h.1 - M.1) ≤ (δ / C) ^ 2 :=
      le_of_lt (lt_of_lt_of_le hh_close (min_le_right _ _))
    exact (Real.sqrt_le_iff).mpr ⟨(div_pos hδ hC_pos).le, hle⟩
  have hsr_nn : 0 ≤ Real.sqrt (sl2FrobSq (h.1 - M.1)) := Real.sqrt_nonneg _
  have hδ1 : δ ≤ R - ‖sl2Wedge (sl2Act M u) v₁‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ R - ‖sl2Wedge (sl2Act M u) v₂‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ R - ‖sl2Wedge w₁ (sl2Act M z)‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ R - ‖sl2Wedge w₂ (sl2Act M z)‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ C → b ≤ R - δ →
      Real.sqrt (sl2FrobSq (h.1 - M.1)) * a + b ≤ R := fun a b ha haC hb ↦ by
    have hmul : Real.sqrt (sl2FrobSq (h.1 - M.1)) * a ≤ δ := by
      calc
        Real.sqrt (sl2FrobSq (h.1 - M.1)) * a ≤ (δ / C) * a :=
          mul_le_mul_of_nonneg_right hsqrt ha
        _ ≤ (δ / C) * C := mul_le_mul_of_nonneg_left haC (div_pos hδ hC_pos).le
        _ = δ := div_mul_cancel₀ δ hC_pos.ne'
    linarith
  refine ⟨⟨h, hhΓ⟩, hh_ne, ?_, ?_, ?_, ?_⟩
  · have hl := sl2Wedge_act_left_lipschitz h M u v₁
    have htri : ‖sl2Wedge (sl2Act h u) v₁‖ ≤
        ‖sl2Wedge (sl2Act h u) v₁ - sl2Wedge (sl2Act M u) v₁‖ + ‖sl2Wedge (sl2Act M u) v₁‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (sl2Wedge (sl2Act h u) v₁ - sl2Wedge (sl2Act M u) v₁) (sl2Wedge (sl2Act M u) v₁)
    have ha_le : (‖u.1‖ + ‖u.2‖) * (‖v₁.1‖ + ‖v₁.2‖) ≤ C := by
      dsimp only [C]
      have hB : 0 ≤ (‖z.1‖ + ‖z.2‖) * (‖w₁.1‖ + ‖w₁.2‖ + ‖w₂.1‖ + ‖w₂.2‖) :=
        mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [norm_nonneg w₁.1, norm_nonneg w₁.2, norm_nonneg w₂.1, norm_nonneg w₂.2])
      nlinarith [norm_nonneg u.1, norm_nonneg u.2, norm_nonneg v₂.1, norm_nonneg v₂.2]
    exact htri.trans ((add_le_add hl le_rfl).trans
      (hbound _ _ (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) ha_le (by linarith)))
  · have hl := sl2Wedge_act_left_lipschitz h M u v₂
    have htri : ‖sl2Wedge (sl2Act h u) v₂‖ ≤
        ‖sl2Wedge (sl2Act h u) v₂ - sl2Wedge (sl2Act M u) v₂‖ + ‖sl2Wedge (sl2Act M u) v₂‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (sl2Wedge (sl2Act h u) v₂ - sl2Wedge (sl2Act M u) v₂) (sl2Wedge (sl2Act M u) v₂)
    have ha_le : (‖u.1‖ + ‖u.2‖) * (‖v₂.1‖ + ‖v₂.2‖) ≤ C := by
      dsimp only [C]
      have hB : 0 ≤ (‖z.1‖ + ‖z.2‖) * (‖w₁.1‖ + ‖w₁.2‖ + ‖w₂.1‖ + ‖w₂.2‖) :=
        mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [norm_nonneg w₁.1, norm_nonneg w₁.2, norm_nonneg w₂.1, norm_nonneg w₂.2])
      nlinarith [norm_nonneg u.1, norm_nonneg u.2, norm_nonneg v₁.1, norm_nonneg v₁.2]
    exact htri.trans ((add_le_add hl le_rfl).trans
      (hbound _ _ (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) ha_le (by linarith)))
  · have hl := sl2Wedge_act_right_lipschitz h M w₁ z
    have htri : ‖sl2Wedge w₁ (sl2Act h z)‖ ≤
        ‖sl2Wedge w₁ (sl2Act h z) - sl2Wedge w₁ (sl2Act M z)‖ + ‖sl2Wedge w₁ (sl2Act M z)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (sl2Wedge w₁ (sl2Act h z) - sl2Wedge w₁ (sl2Act M z)) (sl2Wedge w₁ (sl2Act M z))
    have ha_le : (‖z.1‖ + ‖z.2‖) * (‖w₁.1‖ + ‖w₁.2‖) ≤ C := by
      dsimp only [C]
      have hA : 0 ≤ (‖u.1‖ + ‖u.2‖) * (‖v₁.1‖ + ‖v₁.2‖ + ‖v₂.1‖ + ‖v₂.2‖) :=
        mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [norm_nonneg v₁.1, norm_nonneg v₁.2, norm_nonneg v₂.1, norm_nonneg v₂.2])
      nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg w₂.1, norm_nonneg w₂.2]
    exact htri.trans ((add_le_add hl le_rfl).trans
      (hbound _ _ (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) ha_le (by linarith)))
  · have hl := sl2Wedge_act_right_lipschitz h M w₂ z
    have htri : ‖sl2Wedge w₂ (sl2Act h z)‖ ≤
        ‖sl2Wedge w₂ (sl2Act h z) - sl2Wedge w₂ (sl2Act M z)‖ + ‖sl2Wedge w₂ (sl2Act M z)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (sl2Wedge w₂ (sl2Act h z) - sl2Wedge w₂ (sl2Act M z)) (sl2Wedge w₂ (sl2Act M z))
    have ha_le : (‖z.1‖ + ‖z.2‖) * (‖w₂.1‖ + ‖w₂.2‖) ≤ C := by
      dsimp only [C]
      have hA : 0 ≤ (‖u.1‖ + ‖u.2‖) * (‖v₁.1‖ + ‖v₁.2‖ + ‖v₂.1‖ + ‖v₂.2‖) :=
        mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [norm_nonneg v₁.1, norm_nonneg v₁.2, norm_nonneg v₂.1, norm_nonneg v₂.2])
      nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg w₁.1, norm_nonneg w₁.2]
    exact htri.trans ((add_le_add hl le_rfl).trans
      (hbound _ _ (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) ha_le (by linarith)))

/-- Valid cross-cell mates for a bad triple `(g, p, q)` refute depth-1 peak-freeness. -/
private lemma not_depthOne_of_cross_mates (Γ : Subgroup SL2C) (g : Γ) (p q : ℂ × ℂ)
    (hbad : IsBadTriple (sl2Pairing Γ) g p q)
    (h₁ : Γ) (hh₁_ne : h₁ ≠ 1)
    (h₁a : ‖sl2Wedge (sl2Act h₁.1 (sl2Act g.1 p)) q‖ ≤ ‖sl2Wedge p q‖)
    (h₁b : ‖sl2Wedge (sl2Act h₁.1 (sl2Act g.1 p)) (sl2Act g.1 q)‖ ≤ ‖sl2Wedge p q‖)
    (h₁c : ‖sl2Wedge p (sl2Act h₁.1 q)‖ ≤ ‖sl2Wedge p q‖)
    (h₁d : ‖sl2Wedge (sl2Act g.1 p) (sl2Act h₁.1 q)‖ ≤ ‖sl2Wedge p q‖)
    (h₂ : Γ) (hh₂_ne : h₂ ≠ 1)
    (h₂a : ‖sl2Wedge (sl2Act h₂.1 p) q‖ ≤ ‖sl2Wedge p q‖)
    (h₂b : ‖sl2Wedge (sl2Act h₂.1 p) (sl2Act g.1 q)‖ ≤ ‖sl2Wedge p q‖)
    (h₂c : ‖sl2Wedge p (sl2Act h₂.1 (sl2Act g.1 q))‖ ≤ ‖sl2Wedge p q‖)
    (h₂d : ‖sl2Wedge (sl2Act g.1 p) (sl2Act h₂.1 (sl2Act g.1 q))‖ ≤ ‖sl2Wedge p q‖) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 := by
  letI : DecidableEq Γ := Classical.decEq Γ
  intro hpf1
  have hclosed := hpf1 g p q hbad
  cases hclosed with
  | prune x y hx hy hgt =>
    exact not_peakClosedDepth_zero_of_isBadTriple (sl2Pairing Γ) hbad
      (PeakClosedDepth.prune x y hx hy hgt)
  | branch x y hx hy hsteps =>
    have hno0 : ∀ h : Γ,
        (∀ t ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act (h * x).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖) →
        (∀ s ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act s.1 p) (sl2Act (h * y).1 q)‖ ≤ ‖sl2Wedge p q‖) →
        ¬ PeakClosedDepth (sl2Pairing Γ) p q 0 (insert (h * x) {1, g}) (insert (h * y) {1, g}) := by
      intro h ht hs h0
      cases h0 with
      | prune a b ha hb hgt =>
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | ha'
        · rcases hb with rfl | hb'
          · change ‖sl2Wedge p q‖ < ‖sl2Wedge (sl2Act (h * x).1 p) (sl2Act (h * y).1 q)‖ at hgt
            rw [Subgroup.coe_mul, Subgroup.coe_mul, sl2Act_mul, sl2Act_mul, sl2Wedge_inv] at hgt
            exact not_peakClosedDepth_zero_of_isBadTriple (sl2Pairing Γ) hbad
              (PeakClosedDepth.prune x y hx hy hgt)
          · exact hgt.not_ge (ht b (by simpa using hb'))
        · rcases hb with rfl | hb'
          · exact hgt.not_ge (hs a (by simpa using ha'))
          · exact not_peakClosedDepth_zero_of_isBadTriple (sl2Pairing Γ) hbad
              (PeakClosedDepth.prune a b (by simpa using ha') (by simpa using hb') hgt)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx1 | hxg <;> rcases hy with hy1 | hyg
    · subst hx1; subst hy1
      have ht : ∀ t ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act (g * 1).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro t ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · simp only [mul_one, OneMemClass.coe_one, sl2Act_one]; exact hbad.2.2.2.1
        · rw [mul_one, sl2Wedge_inv]
      have hs : ∀ s ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act s.1 p) (sl2Act (g * 1).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro s hs'; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl
        · simp only [mul_one, OneMemClass.coe_one, sl2Act_one]; exact hbad.2.2.2.2
        · rw [mul_one, sl2Wedge_inv]
      exact hno0 g ht hs (hsteps g hbad.1 ht hs)
    · rw [hx1, hyg] at hsteps hno0
      have ht : ∀ t ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act (h₂ * 1).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro t ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · simpa using h₂a
        · simpa using h₂b
      have hs : ∀ s ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act s.1 p) (sl2Act (h₂ * g).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro s hs'; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl
        · simpa [Subgroup.coe_mul, sl2Act_mul] using h₂c
        · simpa [Subgroup.coe_mul, sl2Act_mul] using h₂d
      exact hno0 h₂ ht hs (hsteps h₂ hh₂_ne ht hs)
    · rw [hxg, hy1] at hsteps hno0
      have ht : ∀ t ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act (h₁ * g).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro t ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · simpa [Subgroup.coe_mul, sl2Act_mul] using h₁a
        · simpa [Subgroup.coe_mul, sl2Act_mul] using h₁b
      have hs : ∀ s ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act s.1 p) (sl2Act (h₁ * 1).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro s hs'; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl
        · simpa using h₁c
        · simpa using h₁d
      exact hno0 h₁ ht hs (hsteps h₁ hh₁_ne ht hs)
    · rw [hxg, hyg] at hsteps hno0
      have ht : ∀ t ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act (g⁻¹ * g).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro t ht'; simp only [inv_mul_cancel, mem_insert, mem_singleton] at ht' ⊢
        rcases ht' with rfl | rfl
        · simp
        · simp only [OneMemClass.coe_one, sl2Act_one]; exact hbad.2.2.2.2
      have hs : ∀ s ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act s.1 p) (sl2Act (g⁻¹ * g).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
        intro s hs'; simp only [inv_mul_cancel, mem_insert, mem_singleton] at hs' ⊢
        rcases hs' with rfl | rfl
        · simp
        · simp only [OneMemClass.coe_one, sl2Act_one]; exact hbad.2.2.2.1
      exact hno0 g⁻¹ ht hs (hsteps g⁻¹ (fun h1 ↦ hbad.1 (inv_eq_one.mp h1)) ht hs)

/-- **Theorem 15 (Non-discrete barrier)**: no dense subgroup `Γ ≤ SL(2, ℂ)` containing a
nontrivial element with `‖tr(g)‖ < 2` can satisfy depth-1 peak-freeness. -/
theorem not_depthOne_of_dense_sl2C (Γ : Subgroup SL2C)
    (hdense : ∀ M : SL2C, ∀ ε : ℝ, 0 < ε → ∃ h ∈ Γ, sl2FrobSq (h.1 - M.1) < ε)
    (hshort : ∃ g ∈ Γ, g ≠ 1 ∧ ‖Matrix.trace g.1‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 := by
  obtain ⟨g0, hg0Γ, hg0_ne, htr⟩ := hshort
  obtain ⟨lam, P, hlam, hne_inv, hroot, hdiag⟩ := sl2_exists_diag_of_trace_lt_two g0 htr
  set μ : ℂ := lam⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero hlam
  have hlm : lam * μ = 1 := mul_inv_cancel₀ hlam
  set t : ℂ := Matrix.trace g0.1
  have ht_eq : lam + μ = t := by
    apply mul_left_cancel₀ hlam
    linear_combination hroot + hlm
  -- Pick `a₁, a₂` with `a₁ + a₂ = t`, `a₁ ≠ a₂`, `‖a₁‖ < 1`, `‖a₂‖ < 1`, `a₁ ≠ lam`, `a₁ ≠ μ`.
  set r0 : ℝ := (1 - ‖t‖ / 2) / 2
  have hr0 : 0 < r0 := by dsimp only [r0]; linarith
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r0 ∧
      t / 2 + (δ : ℂ) ≠ lam ∧ t / 2 + (δ : ℂ) ≠ μ := by
    by_cases h1 : t / 2 + (r0 : ℂ) ≠ lam ∧ t / 2 + (r0 : ℂ) ≠ μ
    · exact ⟨r0, hr0, le_rfl, h1.1, h1.2⟩
    · by_cases h2 : t / 2 + ((r0 / 2 : ℝ) : ℂ) ≠ lam ∧ t / 2 + ((r0 / 2 : ℝ) : ℂ) ≠ μ
      · exact ⟨r0 / 2, by linarith, by linarith, h2.1, h2.2⟩
      · refine ⟨r0 / 3, by linarith, by linarith, ?_, ?_⟩
        · intro heq
          push Not at h1 h2
          rcases Classical.em (t / 2 + (r0 : ℂ) = lam) with ha | ha
          · have hre := congrArg Complex.re (ha.trans heq.symm)
            simp only [add_re, ofReal_re] at hre; linarith
          · have hb := h1 ha
            rcases Classical.em (t / 2 + ((r0 / 2 : ℝ) : ℂ) = lam) with hc | hc
            · have hre := congrArg Complex.re (hc.trans heq.symm)
              simp only [add_re, ofReal_re] at hre; linarith
            · have hd := h2 hc
              have hre := congrArg Complex.re (hb.trans hd.symm)
              simp only [add_re, ofReal_re] at hre; linarith
        · intro heq
          push Not at h1 h2
          rcases Classical.em (t / 2 + (r0 : ℂ) = μ) with ha | ha
          · have hre := congrArg Complex.re (ha.trans heq.symm)
            simp only [add_re, ofReal_re] at hre; linarith
          · have hb : t / 2 + (r0 : ℂ) = lam := by
              by_contra hne'; exact ha (h1 hne')
            rcases Classical.em (t / 2 + ((r0 / 2 : ℝ) : ℂ) = μ) with hc | hc
            · have hre := congrArg Complex.re (hc.trans heq.symm)
              simp only [add_re, ofReal_re] at hre; linarith
            · have hd : t / 2 + ((r0 / 2 : ℝ) : ℂ) = lam := by
                by_contra hne'; exact hc (h2 hne')
              have hre := congrArg Complex.re (hb.trans hd.symm)
              simp only [add_re, ofReal_re] at hre; linarith
  obtain ⟨δ, hδ_pos, hδ_le, ha1_ne_lam, ha1_ne_μ⟩ := hδ_ex
  set a₁ : ℂ := t / 2 + (δ : ℂ)
  set a₂ : ℂ := t / 2 - (δ : ℂ)
  have ha12_sum : a₁ + a₂ = t := by dsimp only [a₁, a₂]; ring
  have ha12_ne : a₁ ≠ a₂ := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [a₁, a₂, add_re, sub_re, ofReal_re] at hre; linarith
  have ha1_lt : ‖a₁‖ < 1 := by
    have h1 := norm_add_le (t / 2) (δ : ℂ)
    rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at h1
    dsimp only [r0] at hδ_le; linarith
  have ha2_lt : ‖a₂‖ < 1 := by
    have h1 := norm_sub_le (t / 2) (δ : ℂ)
    rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at h1
    dsimp only [r0] at hδ_le; linarith
  -- Construct `p₀ = (1, 1)`, `q₀ = (u, 1)` in diagonal coordinates.
  set u : ℂ := (a₁ - lam) / (a₁ - μ)
  have hden_ne : a₁ - μ ≠ 0 := sub_ne_zero.mpr ha1_ne_μ
  have h1u : 1 - u = (lam - μ) / (a₁ - μ) := by
    dsimp only [u]; field_simp [hden_ne]; ring
  have h1u_ne : 1 - u ≠ 0 := by
    rw [h1u]; exact div_ne_zero (sub_ne_zero.mpr hne_inv) hden_ne
  have hR_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr h1u_ne
  have hcross1 : lam - μ * u = a₁ * (1 - u) := by
    dsimp only [u]; field_simp [hden_ne]; ring
  have hcross2 : μ - lam * u = a₂ * (1 - u) := by
    have : (lam - μ * u) + (μ - lam * u) = (lam + μ) * (1 - u) := by ring
    linear_combination this - hcross1 + (1 - u) * (ht_eq - ha12_sum)
  set Dg : SL2C := P * g0 * P⁻¹
  have hDg_act : ∀ v : ℂ × ℂ, sl2Act Dg v = (lam * v.1, μ * v.2) := fun v ↦ by
    apply Prod.ext <;> simp [sl2Act, Dg, hdiag, μ]
  set p₀ : ℂ × ℂ := (1, 1)
  set q₀ : ℂ × ℂ := (u, 1)
  set p : ℂ × ℂ := sl2Act P⁻¹ p₀
  set q : ℂ × ℂ := sl2Act P⁻¹ q₀
  have hW_pq : sl2Wedge p q = 1 - u := by
    have := sl2Wedge_conj_act P 1 1 p₀ q₀
    simpa [p, q, p₀, q₀, sl2Wedge] using this
  have hW_gp_q : sl2Wedge (sl2Act g0 p) q = a₁ * (1 - u) := by
    have := sl2Wedge_conj_act P g0 1 p₀ q₀
    simp only [sl2Act_one, mul_one, mul_inv_cancel] at this
    rw [this]; change sl2Wedge (sl2Act Dg p₀) q₀ = _
    rw [hDg_act]; simp [p₀, q₀, sl2Wedge, hcross1]
  have hW_p_gq : sl2Wedge p (sl2Act g0 q) = a₂ * (1 - u) := by
    have := sl2Wedge_conj_act P 1 g0 p₀ q₀
    simp only [sl2Act_one, mul_one, mul_inv_cancel] at this
    rw [this]; change sl2Wedge p₀ (sl2Act Dg q₀) = _
    rw [hDg_act]; simp [p₀, q₀, sl2Wedge, hcross2]
  have hbad : IsBadTriple (sl2Pairing Γ) ⟨g0, hg0Γ⟩ p q := by
    refine ⟨fun h1 ↦ hg0_ne (congrArg Subtype.val h1), ?_, ?_, ?_, ?_⟩
    · change sl2Wedge p q ≠ 0; rw [hW_pq]; exact h1u_ne
    · change sl2Wedge (sl2Act g0 p) q ≠ sl2Wedge p (sl2Act g0 q)
      rw [hW_gp_q, hW_p_gq]; exact fun h ↦ ha12_ne (mul_right_cancel₀ h1u_ne h)
    · change ‖sl2Wedge (sl2Act g0 p) q‖ ≤ ‖sl2Wedge p q‖
      rw [hW_gp_q, hW_pq, norm_mul]
      exact (mul_le_mul_of_nonneg_right ha1_lt.le hR_pos.le).trans (by simp)
    · change ‖sl2Wedge p (sl2Act g0 q)‖ ≤ ‖sl2Wedge p q‖
      rw [hW_p_gq, hW_pq, norm_mul]
      exact (mul_le_mul_of_nonneg_right ha2_lt.le hR_pos.le).trans (by simp)
  -- Pick `w : ℂ` with `w.re > 0` and `(μ ^ 2 * w).re < 0`.
  have hw_ex : ∃ w : ℂ, 0 < w.re ∧ (μ ^ 2 * w).re < 0 := by
    by_cases hre : (μ ^ 2).re < 0
    · exact ⟨1, by simp, by simpa using hre⟩
    · push Not at hre
      have him : (μ ^ 2).im ≠ 0 := by
        intro him0
        have him2 : (μ ^ 2).im = 2 * μ.re * μ.im := by simp [_root_.sq, mul_im]; ring
        have hre2 : (μ ^ 2).re = μ.re ^ 2 - μ.im ^ 2 := by simp [_root_.sq, mul_re]
        rw [him2] at him0
        rcases mul_eq_zero.mp him0 with h2r | hμi
        · have hμr : μ.re = 0 := by linarith
          rw [hμr, zero_pow (by norm_num), zero_sub] at hre2
          have hμi0 : μ.im = 0 := by nlinarith [sq_nonneg μ.im]
          exact hμ (Complex.ext hμr hμi0)
        · set r : ℝ := μ.re
          have hμ_real : μ = (r : ℂ) := Complex.ext rfl (by simpa using hμi)
          have hμr_ne : r ≠ 0 := fun h0 ↦ hμ (by rw [hμ_real, h0, ofReal_zero])
          have hlam_real : lam = ((r⁻¹ : ℝ) : ℂ) := by
            apply mul_right_cancel₀ hμ
            rw [hlm, hμ_real, ← ofReal_mul, inv_mul_cancel₀ hμr_ne, ofReal_one]
          have ht_real : t = ((r⁻¹ + r : ℝ) : ℂ) := by
            rw [← ht_eq, hlam_real, hμ_real, ofReal_add]
          have hnt : ‖t‖ = |r⁻¹ + r| := by rw [ht_real, Complex.norm_real]; rfl
          have hsq : (r⁻¹ + r) ^ 2 ≥ 4 := by
            have hinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hμr_ne
            nlinarith [sq_nonneg (r⁻¹ - r)]
          have habs : 2 ≤ |r⁻¹ + r| := by
            nlinarith [sq_abs (r⁻¹ + r), abs_nonneg (r⁻¹ + r)]
          linarith
      refine ⟨⟨1, ((μ ^ 2).re + 1) / (μ ^ 2).im⟩, by simp, ?_⟩
      simp only [mul_re]
      rw [mul_one, mul_div_cancel₀ _ him]
      linarith
  obtain ⟨w, hw_re, hμw_re⟩ := hw_ex
  -- Choose tiny `s > 0` so `‖1 - s * w‖ < 1`, `‖1 + s * μ^2 * w‖ < 1`, and the 4 strict cells stay `< R`.
  set margin : ℝ := min (1 - ‖a₁‖) (1 - ‖a₂‖) * ‖1 - u‖
  have hmargin : 0 < margin := mul_pos (lt_min (sub_pos.mpr ha1_lt) (sub_pos.mpr ha2_lt)) hR_pos
  set s : ℝ := min (min (w.re / (‖w‖ ^ 2 + 1)) (-(μ ^ 2 * w).re / (‖μ ^ 2 * w‖ ^ 2 + 1)))
    (margin / (2 * (‖w * (1 - u) * μ‖ + 1)))
  have hs_pos : 0 < s := lt_min
    (lt_min (div_pos hw_re (by positivity)) (div_pos (neg_pos.mpr hμw_re) (by positivity)))
    (div_pos hmargin (by positivity))
  have hs_w : s * ‖w‖ ^ 2 < 2 * w.re := by
    have hle : s ≤ w.re / (‖w‖ ^ 2 + 1) := (min_le_left _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    nlinarith [sq_nonneg ‖w‖]
  have hs_μw : s * ‖μ ^ 2 * w‖ ^ 2 < 2 * (-(μ ^ 2 * w).re) := by
    have hle : s ≤ -(μ ^ 2 * w).re / (‖μ ^ 2 * w‖ ^ 2 + 1) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ‖μ ^ 2 * w‖ ^ 2 + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    nlinarith [sq_nonneg ‖μ ^ 2 * w‖]
  have hs_m : s * ‖w * (1 - u) * μ‖ < margin := by
    have hle : s ≤ margin / (2 * (‖w * (1 - u) * μ‖ + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * (‖w * (1 - u) * μ‖ + 1))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    nlinarith [norm_nonneg (w * (1 - u) * μ)]
  have hshrink1 : ‖(1 : ℂ) - (s : ℂ) * w‖ < 1 := by
    have hsq : ‖(1 : ℂ) - (s : ℂ) * w‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hwn : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero]
      have hs2 : s * (s * ‖w‖ ^ 2) < s * (2 * w.re) := mul_lt_mul_of_pos_left hs_w hs_pos
      have hexp : (1 - s * w.re) * (1 - s * w.re) + (0 - s * w.im) * (0 - s * w.im) =
          1 - s * (2 * w.re) + s * (s * (w.re * w.re + w.im * w.im)) := by ring
      rw [hexp, hwn]
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * w)]
  have hshrink2 : ‖(1 : ℂ) + (s : ℂ) * (μ ^ 2 * w)‖ < 1 := by
    set v : ℂ := μ ^ 2 * w
    have hsq : ‖(1 : ℂ) + (s : ℂ) * v‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hvn : v.re * v.re + v.im * v.im = ‖v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero]
      have hs2 : s * (s * ‖v‖ ^ 2) < s * (2 * -v.re) := mul_lt_mul_of_pos_left hs_μw hs_pos
      have hexp : (1 + s * v.re) * (1 + s * v.re) + (0 + s * v.im) * (0 + s * v.im) =
          1 - s * (2 * -v.re) + s * (s * (v.re * v.re + v.im * v.im)) := by ring
      rw [hexp, hvn]
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) + (s : ℂ) * v)]
  set z : ℂ := (s : ℂ) * w * (1 - u)
  have hz_ne : z ≠ 0 := by
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw_re; linarith
    exact mul_ne_zero (mul_ne_zero hs_ne hw_ne) h1u_ne
  have hzμ_lt1 : ‖z * μ‖ < (1 - ‖a₁‖) * ‖1 - u‖ := by
    have h1 : ‖z * μ‖ = s * ‖w * (1 - u) * μ‖ := by
      dsimp only [z]
      rw [show (s : ℂ) * w * (1 - u) * μ = (s : ℂ) * (w * (1 - u) * μ) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have h2 : margin ≤ (1 - ‖a₁‖) * ‖1 - u‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hR_pos.le
    linarith
  have hzμ_lt2 : ‖z * μ‖ < (1 - ‖a₂‖) * ‖1 - u‖ := by
    have h1 : ‖z * μ‖ = s * ‖w * (1 - u) * μ‖ := by
      dsimp only [z]
      rw [show (s : ℂ) * w * (1 - u) * μ = (s : ℂ) * (w * (1 - u) * μ) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have h2 : margin ≤ (1 - ‖a₂‖) * ‖1 - u‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
    linarith
  -- Construct `M₁ = P⁻¹ * U(z) * P` for cell `(g, 1)` and `M₂ = P⁻¹ * U(-z) * P` for cell `(1, g)`.
  set M₁ : SL2C := P⁻¹ * unipSL2 z * P
  set M₂ : SL2C := P⁻¹ * unipSL2 (-z) * P
  have hM₁_ne : M₁ ≠ 1 := fun h1 ↦ hz_ne (by
    have hu : unipSL2 z = 1 := by
      have : P * M₁ * P⁻¹ = unipSL2 z := by dsimp only [M₁]; group
      rw [← this, h1]; group
    have h01 := congrArg (fun X : SL2C ↦ X.1 0 1) hu
    simpa [unipSL2] using h01)
  have hM₂_ne : M₂ ≠ 1 := fun h1 ↦ (neg_ne_zero.mpr hz_ne) (by
    have hu : unipSL2 (-z) = 1 := by
      have : P * M₂ * P⁻¹ = unipSL2 (-z) := by dsimp only [M₂]; group
      rw [← this, h1]; group
    have h01 := congrArg (fun X : SL2C ↦ X.1 0 1) hu
    simpa [unipSL2] using h01)
  have hPM₁ : P * M₁ * P⁻¹ = unipSL2 z := by dsimp only [M₁]; group
  have hPM₂ : P * M₂ * P⁻¹ = unipSL2 (-z) := by dsimp only [M₂]; group
  have hPM₁g : P * (M₁ * g0) * P⁻¹ = unipSL2 z * Dg := by dsimp only [M₁, Dg]; group
  have hPM₂g : P * (M₂ * g0) * P⁻¹ = unipSL2 (-z) * Dg := by dsimp only [M₂, Dg]; group
  -- Verify all 4 strict bounds for `M₁`.
  have hM₁_1 : ‖sl2Wedge (sl2Act M₁ (sl2Act g0 p)) q‖ < ‖sl2Wedge p q‖ := by
    rw [← sl2Act_mul, show sl2Wedge (sl2Act (M₁ * g0) p) q =
        sl2Wedge (sl2Act (P * (M₁ * g0) * P⁻¹) p₀) q₀ by
      simpa [p, q] using sl2Wedge_conj_act P (M₁ * g0) 1 p₀ q₀,
      hPM₁g, sl2Act_mul, hDg_act, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge (lam * p₀.1 + z * (μ * p₀.2), μ * p₀.2) q₀ = a₁ * (1 - u) + z * μ := by
      simp only [p₀, q₀, sl2Wedge]; linear_combination hcross1
    rw [heq]
    calc
      ‖a₁ * (1 - u) + z * μ‖ ≤ ‖a₁ * (1 - u)‖ + ‖z * μ‖ := norm_add_le _ _
      _ = ‖a₁‖ * ‖1 - u‖ + ‖z * μ‖ := by rw [norm_mul]
      _ < ‖1 - u‖ := by linarith
  have hM₁_2 : ‖sl2Wedge (sl2Act M₁ (sl2Act g0 p)) (sl2Act g0 q)‖ < ‖sl2Wedge p q‖ := by
    rw [← sl2Act_mul, show sl2Wedge (sl2Act (M₁ * g0) p) (sl2Act g0 q) =
        sl2Wedge (sl2Act (P * (M₁ * g0) * P⁻¹) p₀) (sl2Act Dg q₀) by
      simpa [p, q, Dg] using sl2Wedge_conj_act P (M₁ * g0) g0 p₀ q₀,
      hPM₁g, sl2Act_mul, hDg_act, hDg_act, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge (lam * p₀.1 + z * (μ * p₀.2), μ * p₀.2) (lam * q₀.1, μ * q₀.2) =
        ((1 : ℂ) + (s : ℂ) * (μ ^ 2 * w)) * (1 - u) := by
      simp only [p₀, q₀, sl2Wedge, z]; linear_combination (1 - u) * hlm
    rw [heq, norm_mul]
    simpa using mul_lt_mul_of_pos_right hshrink2 hR_pos
  have hM₁_3 : ‖sl2Wedge p (sl2Act M₁ q)‖ < ‖sl2Wedge p q‖ := by
    rw [show sl2Wedge p (sl2Act M₁ q) = sl2Wedge p₀ (sl2Act (P * M₁ * P⁻¹) q₀) by
      simpa [p, q] using sl2Wedge_conj_act P 1 M₁ p₀ q₀, hPM₁, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge p₀ (q₀.1 + z * q₀.2, q₀.2) = ((1 : ℂ) - (s : ℂ) * w) * (1 - u) := by
      simp only [p₀, q₀, sl2Wedge, z]; ring
    rw [heq, norm_mul]
    simpa using mul_lt_mul_of_pos_right hshrink1 hR_pos
  have hM₁_4 : ‖sl2Wedge (sl2Act g0 p) (sl2Act M₁ q)‖ < ‖sl2Wedge p q‖ := by
    rw [show sl2Wedge (sl2Act g0 p) (sl2Act M₁ q) =
        sl2Wedge (sl2Act Dg p₀) (sl2Act (P * M₁ * P⁻¹) q₀) by
      simpa [p, q, Dg] using sl2Wedge_conj_act P g0 M₁ p₀ q₀,
      hPM₁, hDg_act, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge (lam * p₀.1, μ * p₀.2) (q₀.1 + z * q₀.2, q₀.2) = a₁ * (1 - u) - z * μ := by
      simp only [p₀, q₀, sl2Wedge]; linear_combination hcross1
    rw [heq]
    calc
      ‖a₁ * (1 - u) - z * μ‖ ≤ ‖a₁ * (1 - u)‖ + ‖z * μ‖ := norm_sub_le _ _
      _ = ‖a₁‖ * ‖1 - u‖ + ‖z * μ‖ := by rw [norm_mul]
      _ < ‖1 - u‖ := by linarith
  -- Verify all 4 strict bounds for `M₂`.
  have hM₂_1 : ‖sl2Wedge (sl2Act M₂ p) q‖ < ‖sl2Wedge p q‖ := by
    rw [show sl2Wedge (sl2Act M₂ p) q = sl2Wedge (sl2Act (P * M₂ * P⁻¹) p₀) q₀ by
      simpa [p, q] using sl2Wedge_conj_act P M₂ 1 p₀ q₀, hPM₂, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge (p₀.1 + -z * p₀.2, p₀.2) q₀ = ((1 : ℂ) - (s : ℂ) * w) * (1 - u) := by
      simp only [p₀, q₀, sl2Wedge, z]; ring
    rw [heq, norm_mul]
    simpa using mul_lt_mul_of_pos_right hshrink1 hR_pos
  have hM₂_2 : ‖sl2Wedge (sl2Act M₂ p) (sl2Act g0 q)‖ < ‖sl2Wedge p q‖ := by
    rw [show sl2Wedge (sl2Act M₂ p) (sl2Act g0 q) =
        sl2Wedge (sl2Act (P * M₂ * P⁻¹) p₀) (sl2Act Dg q₀) by
      simpa [p, q, Dg] using sl2Wedge_conj_act P M₂ g0 p₀ q₀,
      hPM₂, hDg_act, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge (p₀.1 + -z * p₀.2, p₀.2) (lam * q₀.1, μ * q₀.2) =
        a₂ * (1 - u) - z * μ := by
      simp only [p₀, q₀, sl2Wedge]; linear_combination hcross2
    rw [heq]
    calc
      ‖a₂ * (1 - u) - z * μ‖ ≤ ‖a₂ * (1 - u)‖ + ‖z * μ‖ := norm_sub_le _ _
      _ = ‖a₂‖ * ‖1 - u‖ + ‖z * μ‖ := by rw [norm_mul]
      _ < ‖1 - u‖ := by linarith
  have hM₂_3 : ‖sl2Wedge p (sl2Act M₂ (sl2Act g0 q))‖ < ‖sl2Wedge p q‖ := by
    rw [← sl2Act_mul, show sl2Wedge p (sl2Act (M₂ * g0) q) =
        sl2Wedge p₀ (sl2Act (P * (M₂ * g0) * P⁻¹) q₀) by
      simpa [p, q] using sl2Wedge_conj_act P 1 (M₂ * g0) p₀ q₀,
      hPM₂g, sl2Act_mul, hDg_act, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge p₀ (lam * q₀.1 + -z * (μ * q₀.2), μ * q₀.2) = a₂ * (1 - u) + z * μ := by
      simp only [p₀, q₀, sl2Wedge]; linear_combination hcross2
    rw [heq]
    calc
      ‖a₂ * (1 - u) + z * μ‖ ≤ ‖a₂ * (1 - u)‖ + ‖z * μ‖ := norm_add_le _ _
      _ = ‖a₂‖ * ‖1 - u‖ + ‖z * μ‖ := by rw [norm_mul]
      _ < ‖1 - u‖ := by linarith
  have hM₂_4 : ‖sl2Wedge (sl2Act g0 p) (sl2Act M₂ (sl2Act g0 q))‖ < ‖sl2Wedge p q‖ := by
    rw [← sl2Act_mul M₂ g0 q, show sl2Wedge (sl2Act g0 p) (sl2Act (M₂ * g0) q) =
        sl2Wedge (sl2Act Dg p₀) (sl2Act (P * (M₂ * g0) * P⁻¹) q₀) by
      simpa [p, q, Dg] using sl2Wedge_conj_act P g0 (M₂ * g0) p₀ q₀,
      hPM₂g, sl2Act_mul (unipSL2 (-z)) Dg q₀, hDg_act, hDg_act, sl2Act_unipSL2, hW_pq]
    have heq : sl2Wedge (lam * p₀.1, μ * p₀.2) (lam * q₀.1 + -z * (μ * q₀.2), μ * q₀.2) =
        ((1 : ℂ) + (s : ℂ) * (μ ^ 2 * w)) * (1 - u) := by
      simp only [p₀, q₀, sl2Wedge, z]; linear_combination (1 - u) * hlm
    rw [heq, norm_mul]
    simpa using mul_lt_mul_of_pos_right hshrink2 hR_pos
  -- Approximate `M₁` and `M₂` in `Γ` and refute depth-1 peak-freeness.
  obtain ⟨h₁, hh₁_ne, h₁a, h₁b, h₁c, h₁d⟩ :=
    dense_approx_cell Γ hdense M₁ hM₁_ne (sl2Act g0 p) q (sl2Act g0 q) p (sl2Act g0 p) q
      ‖sl2Wedge p q‖ hM₁_1 hM₁_2 hM₁_3 hM₁_4
  obtain ⟨h₂, hh₂_ne, h₂a, h₂b, h₂c, h₂d⟩ :=
    dense_approx_cell Γ hdense M₂ hM₂_ne p q (sl2Act g0 q) p (sl2Act g0 p) (sl2Act g0 q)
      ‖sl2Wedge p q‖ hM₂_1 hM₂_2 hM₂_3 hM₂_4
  exact not_depthOne_of_cross_mates Γ ⟨g0, hg0Γ⟩ p q hbad
    h₁ hh₁_ne h₁a h₁b h₁c h₁d h₂ hh₂_ne h₂a h₂b h₂c h₂d

end

end DenseBarrier

end UPMech.Barriers

end
