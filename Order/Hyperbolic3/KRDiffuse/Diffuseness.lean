/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.KRDiffuse.NormBound
public import Order.Hyperbolic3.PeakFree.SL2

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diffuseness in `SL(2, ℂ)` and `PSL(2, ℂ)` from imaginary quadratic integer traces

This module proves the diffuseness and unique-product theorems for torsion-free subgroups of
`SL(2, ℂ)` and `PSL(2, ℂ)` with traces in `IsQuadInt D` for `D ≤ -15`, together with the
Cayley-Hamilton classification of finite-order traces in `SL(2, ℂ)` (`sl2C_torsion_trace_mem`).
-/

@[expose] public section

namespace KRDiffuse.Diffuseness

open Complex Matrix UPMech KRDiffuse KRDiffuse.NormBound

/-! ### Cayley-Hamilton and small integer traces in `SL(2, ℂ)` -/

/-- Entrywise Cayley-Hamilton identity `g ^ 2 = tr(g) • g - 1` in `SL(2, ℂ)`. -/
lemma sl2C_sq_eq_trace_smul_sub_one (g : SL2C) :
    g.1 * g.1 = Matrix.trace g.1 • g.1 - (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet := UPMech.SL2.sl2_det g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

/-- If `tr(g) = 0` in `SL(2, ℂ)`, then `g ^ 2 = -1` and `g ^ 4 = 1`. -/
lemma sl2C_pow_of_trace_zero {g : SL2C} (htr : Matrix.trace g.1 = 0) :
    g ^ 2 = -1 ∧ g ^ 4 = 1 := by
  have hsq : g ^ 2 = -1 := by
    apply Subtype.ext
    have hch := sl2C_sq_eq_trace_smul_sub_one g
    rw [htr, zero_smul, zero_sub] at hch
    simpa [pow_two] using hch
  refine ⟨hsq, ?_⟩
  calc
    g ^ 4 = (g ^ 2) * (g ^ 2) := by rw [← pow_add]
    _ = (-1) * (-1) := by rw [hsq]
    _ = 1 := by simp

/-- If `tr(g) = -1` in `SL(2, ℂ)`, then `g ^ 3 = 1`. -/
lemma sl2C_pow_of_trace_neg_one {g : SL2C} (htr : Matrix.trace g.1 = -1) :
    g ^ 3 = 1 := by
  apply Subtype.ext
  have hch := sl2C_sq_eq_trace_smul_sub_one g
  rw [htr, neg_one_smul] at hch
  have hcube : g.1 * g.1 * g.1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      g.1 * g.1 * g.1 = (-g.1 - 1) * g.1 := by rw [hch]
      _ = -(g.1 * g.1) - g.1 := by noncomm_ring
      _ = -(-g.1 - 1) - g.1 := by rw [hch]
      _ = 1 := by noncomm_ring
  simpa [pow_succ, pow_zero] using hcube

/-- If `tr(g) = 1` in `SL(2, ℂ)`, then `g ^ 3 = -1` and `g ^ 6 = 1`. -/
lemma sl2C_pow_of_trace_one {g : SL2C} (htr : Matrix.trace g.1 = 1) :
    g ^ 3 = -1 ∧ g ^ 6 = 1 := by
  have hcube : g ^ 3 = -1 := by
    apply Subtype.ext
    have hch := sl2C_sq_eq_trace_smul_sub_one g
    rw [htr, one_smul] at hch
    have h3 : g.1 * g.1 * g.1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc
        g.1 * g.1 * g.1 = (g.1 - 1) * g.1 := by rw [hch]
        _ = g.1 * g.1 - g.1 := by noncomm_ring
        _ = (g.1 - 1) - g.1 := by rw [hch]
        _ = -1 := by noncomm_ring
    simpa [pow_succ, pow_zero] using h3
  refine ⟨hcube, ?_⟩
  calc
    g ^ 6 = (g ^ 3) * (g ^ 3) := by rw [← pow_add]
    _ = (-1) * (-1) := by rw [hcube]
    _ = 1 := by simp

/-- Construct `IsMulTorsionFree G` from absence of nontrivial finite-order elements. -/
lemma isMulTorsionFree_of_pow_ne_one {G : Type*} [Group G]
    (h : ∀ g : G, g ≠ 1 → ∀ n : ℕ, n ≠ 0 → g ^ n ≠ 1) : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    have hgn : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    by_contra hne
    exact h (a * b⁻¹) (fun h1 ↦ hne (mul_inv_eq_one.mp h1)) n hn hgn

/-- Extract `g = 1` from `g ^ n = 1` (`n ≠ 0`) under `IsMulTorsionFree G`. -/
lemma eq_one_of_pow_eq_one {G : Type*} [Group G] (htf : IsMulTorsionFree G)
    {g : G} {n : ℕ} (hn : n ≠ 0) (hpow : g ^ n = 1) : g = 1 :=
  htf.eq_of_pow_eq_pow_of_commute hn (Commute.one_right g) (by simpa using hpow)

/-- Every nontrivial finite-order element `g ∈ SL(2, ℂ)` has real trace with `‖tr g‖ ≤ 2`
and `tr g ≠ 2`. -/
lemma sl2C_torsion_trace_real_bounds {g : SL2C} {n : ℕ} (hn : n ≠ 0) (hg : g ≠ 1)
    (hpow : g ^ n = 1) :
    (Matrix.trace g.1).im = 0 ∧ ‖Matrix.trace g.1‖ ≤ 2 ∧ Matrix.trace g.1 ≠ 2 := by
  set t : ℂ := Matrix.trace g.1
  -- Find an eigenvalue `lam` solving `lam ^ 2 - t * lam + 1 = 0`.
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) (by norm_num : 0 < 2)
  set lam : ℂ := (t + δ) / 2
  have hroot : lam ^ 2 - t * lam + 1 = 0 := by
    dsimp only [lam]
    linear_combination hδ / 4
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0] at hroot; norm_num at hroot
  have hsum : lam + lam⁻¹ = t := by
    field_simp [hlam0]
    linear_combination hroot
  have hfac : (g.1 - lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    have hch := sl2C_sq_eq_trace_smul_sub_one g
    have h1 : (g.1 - lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        = g.1 * g.1 - (lam + lam⁻¹) • g.1 +
            (lam⁻¹ * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul, add_smul,
        Matrix.one_mul, mul_comm lam lam⁻¹]
      abel
    rw [h1, hch, hsum, inv_mul_cancel₀ hlam0, one_smul]
    abel
  -- Show `lam ^ n = 1`.
  have hlam_pow : lam ^ n = 1 := by
    by_cases hsc : g.1 = lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    · have hpow_mat : (g.1) ^ n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa using congrArg Subtype.val hpow
      rw [hsc, smul_pow, one_pow] at hpow_mat
      have htopLeft := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hpow_mat
      simpa using htopLeft
    · have hne : g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := sub_ne_zero.mpr hsc
      obtain ⟨i, j, hij⟩ :
          ∃ i j : Fin 2, (g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (by ext i j; exact hall i j)
      let v : Fin 2 → ℂ := fun k ↦ (g.1 - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) k j
      have hv : v ≠ 0 := fun h0 ↦ hij (congrFun h0 i)
      have heig : g.1 *ᵥ v = lam⁻¹ • v := by
        have hmul0 : (g.1 - lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
          ext k
          have hk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M k j) hfac
          simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v] using hk
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul0
        exact hmul0
      have hpow_eig : ∀ m : ℕ, (g.1 ^ m) *ᵥ v = (lam⁻¹) ^ m • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
            Matrix.mulVec_smul, heig, smul_smul, pow_succ', mul_comm]
      have h1v : (lam⁻¹) ^ n • v = v := by
        have h := hpow_eig n
        have hpow_mat : (g.1) ^ n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          simpa using congrArg Subtype.val hpow
        rw [hpow_mat, Matrix.one_mulVec] at h
        exact h.symm
      have hinv_pow : (lam⁻¹) ^ n = 1 := by
        have hi := congrFun h1v i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        exact mul_right_cancel₀ hij (by simpa [v] using hi)
      rw [inv_pow, inv_eq_one] at hinv_pow
      exact hinv_pow
  -- From `lam ^ n = 1`, deduce `‖lam‖ = 1` and `lam⁻¹ = star lam`, so `t ∈ [-2, 2]`.
  have hnorm_lam : ‖lam‖ = 1 := by
    have hpn : ‖lam‖ ^ n = 1 := by
      rw [← norm_pow, hlam_pow, norm_one]
    have hnonneg : 0 ≤ ‖lam‖ := norm_nonneg lam
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖lam‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnonneg hn
      simp at this; linarith
    · have : 1 ^ n < ‖lam‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn
      simp at this; linarith
  have hinv_eq_conj : lam⁻¹ = starRingEnd ℂ lam := by
    have hmul : lam * starRingEnd ℂ lam = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hnorm_lam]; simp
    exact inv_eq_of_mul_eq_one_right hmul
  have him : t.im = 0 := by
    rw [← hsum, hinv_eq_conj]
    simp
  have hle2 : ‖t‖ ≤ 2 := by
    rw [← hsum]
    calc
      ‖lam + lam⁻¹‖ ≤ ‖lam‖ + ‖lam⁻¹‖ := norm_add_le _ _
      _ = 1 + 1 := by rw [norm_inv, hnorm_lam]; norm_num
      _ = 2 := by norm_num
  have hne2 : t ≠ 2 := by
    intro ht2
    have hlam1 : lam = 1 := by
      have hsq : (lam - 1) ^ 2 = 0 := by linear_combination hroot + lam * ht2
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    -- Then `N = g.1 - 1` satisfies `N ^ 2 = 0`, so `g.1 ^ n = 1 + n • N = 1`, forcing `g = 1`.
    set N : Matrix (Fin 2) (Fin 2) ℂ := g.1 - 1
    have hN2 : N * N = 0 := by
      simpa [N, hlam1] using hfac
    have hbinom : ∀ m : ℕ, g.1 ^ m = 1 + (m : ℂ) • N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hg1 : g.1 = 1 + N := by simp [N]
        calc
          g.1 ^ (m + 1) = g.1 ^ m * g.1 := pow_succ g.1 m
          _ = (1 + (m : ℂ) • N) * (1 + N) := by rw [ih, hg1]
          _ = 1 + N + (m : ℂ) • N + (m : ℂ) • (N * N) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul]
            abel
          _ = 1 + ((m + 1 : ℕ) : ℂ) • N := by
            rw [hN2, smul_zero, add_zero]
            push_cast
            rw [add_smul, one_smul]
            abel
    have hpow_mat : (g.1) ^ n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa using congrArg Subtype.val hpow
    rw [hbinom n] at hpow_mat
    have hnN : (n : ℂ) • N = 0 := by
      have := congrArg (fun M ↦ M - 1) hpow_mat
      simpa using this
    have hN0 : N = 0 := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      exact (smul_eq_zero.mp hnN).resolve_left hnC
    exact hg (Subtype.ext (sub_eq_zero.mp hN0))
  exact ⟨him, hle2, hne2⟩

/-- If a nontrivial finite-order element `g ∈ SL(2, ℂ)` has trace in `IsQuadInt D` (`D < 0`),
then `tr(g) ∈ {-2, -1, 0, 1}`. -/
lemma sl2C_torsion_trace_mem {D : ℤ} (hD : D < 0) {g : SL2C} {n : ℕ}
    (hn : n ≠ 0) (hg : g ≠ 1) (hpow : g ^ n = 1) (htr : IsQuadInt D (Matrix.trace g.1)) :
    Matrix.trace g.1 = -2 ∨ Matrix.trace g.1 = -1 ∨
      Matrix.trace g.1 = 0 ∨ Matrix.trace g.1 = 1 := by
  have ⟨him, hle2, hne2⟩ := sl2C_torsion_trace_real_bounds hn hg hpow
  rcases htr with ⟨a, b, h2, heq⟩
  have hb0 : b = 0 := by
    by_contra hb
    exact (quadInt_im_ne_zero_iff hD a b).mpr hb (heq ▸ him)
  subst hb0
  obtain ⟨k, hk⟩ := quadInt_zero_im_eq_int h2
  rw [hk] at heq
  have hk_abs : |k| ≤ 2 := by
    have hnorm : ‖(k : ℂ)‖ ≤ 2 := heq ▸ hle2
    rw [Complex.norm_intCast] at hnorm
    exact_mod_cast hnorm
  have hk_ne2 : k ≠ 2 := by
    intro h2k; subst h2k; exact hne2 (by simpa using heq)
  have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by
    have ⟨hlo, hhi⟩ := abs_le.mp hk_abs
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · left; simpa using heq
  · right; left; simpa using heq
  · right; right; left; simpa using heq
  · right; right; right; simpa using heq

/-! ### Diffuseness in `SL(2, ℂ)` for `D ≤ -15` -/

/-- If `IsQuadDisc D`, `D ≤ -15`, and `Γ ≤ SL(2, ℂ)` is torsion-free with
`IsQuadInt D (Matrix.trace g.1)` for all `g ∈ Γ`, then every nontrivial `g ∈ Γ` satisfies
`2 ≤ ‖Matrix.trace g.1‖`, `UPMech.sl2Pairing Γ` is depth-`0` peak-free, `Γ` is diffuse, and
`Γ` has unique products. -/
theorem sl2C_diffuse_of_torsionFree_quadInt_trace (D : ℤ) (hD : IsQuadDisc D) (hle : D ≤ -15)
    (Γ : Subgroup UPMech.SL2C) (htf : IsMulTorsionFree Γ)
    (htr : ∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) :
    (∀ g ∈ Γ, g ≠ 1 → (2 : ℝ) ≤ ‖Matrix.trace g.1‖) ∧
      UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 ∧
      Collision.Diffuse Γ ∧
      UniqueProds Γ := by
  have hno2 : NoOrderTwo Γ := fun g hsq ↦
    eq_one_of_pow_eq_one htf (by norm_num : (2 : ℕ) ≠ 0) (by simpa [pow_two] using hsq)
  have hbound : ∀ g ∈ Γ, g ≠ 1 → (2 : ℝ) ≤ ‖Matrix.trace g.1‖ := by
    intro g hg hne
    rcases htr g hg with ⟨a, b, h2, heq⟩
    by_cases hb : b = 0
    · subst hb
      obtain ⟨k, hk⟩ := quadInt_zero_im_eq_int h2
      rw [hk] at heq
      by_cases hk2 : 2 ≤ |k|
      · rw [heq, Complex.norm_intCast]
        exact_mod_cast hk2
      · have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by
          have := lt_of_not_ge hk2
          have ⟨hlo, hhi⟩ := abs_lt.mp this
          omega
        exfalso
        have hg_ne : (⟨g, hg⟩ : Γ) ≠ 1 := fun h ↦ hne (congrArg Subtype.val h)
        rcases hcases with rfl | rfl | rfl
        · have h3 := sl2C_pow_of_trace_neg_one (by simpa using heq)
          exact hg_ne (eq_one_of_pow_eq_one htf (by norm_num : (3 : ℕ) ≠ 0) (Subtype.ext h3))
        · have h4 := (sl2C_pow_of_trace_zero (by simpa using heq)).2
          exact hg_ne (eq_one_of_pow_eq_one htf (by norm_num : (4 : ℕ) ≠ 0) (Subtype.ext h4))
        · have h6 := (sl2C_pow_of_trace_one (by simpa using heq)).2
          exact hg_ne (eq_one_of_pow_eq_one htf (by norm_num : (6 : ℕ) ≠ 0) (Subtype.ext h6))
    · rw [heq]
      exact (quadInt_norm_ge_two_part1 D hD hle a b h2 hb).2.2
  have hdepth0 : UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 :=
    (UPMech.SL2.sl2C_depthZero_iff_trace_ge_two Γ hno2).mpr hbound
  have hdiff : Collision.Diffuse Γ :=
    UPMech.Game.diffuse_of_depthZero_peakFree (UPMech.sl2Pairing Γ) hno2 hdepth0
  exact ⟨hbound, hdepth0, hdiff, Collision.Diffuse.toUniqueProds⟩

/-! ### Center of `SL(2, ℂ)` and direct `PSL(2, ℂ)` Frobenius-norm diffuseness -/

/-- The center of `SL(2, ℂ)` consists of `1` and `-1`. -/
lemma mem_center_sl2C_iff (g : SL2C) :
    g ∈ Subgroup.center SL2C ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hmem
    have hcomm := Subgroup.mem_center_iff.mp hmem
    let u1 : SL2C := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let u2 : SL2C := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hc1 : u1.1 * g.1 = g.1 * u1.1 := congrArg Subtype.val (hcomm u1)
    have hc2 : u2.1 * g.1 = g.1 * u2.1 := congrArg Subtype.val (hcomm u2)
    have hbotLeft : g.1 1 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc1
      simp [u1, Matrix.mul_apply, Fin.sum_univ_two] at h
      exact h
    have htopRight : g.1 0 1 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc2
      simp [u2, Matrix.mul_apply, Fin.sum_univ_two] at h
      exact h
    have hdiag : g.1 0 0 = g.1 1 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hc1
      simp [u1, Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination -h
    have hdet := UPMech.SL2.sl2_det g
    rw [htopRight, hbotLeft, hdiag] at hdet
    have hfac : (g.1 1 1 - 1) * (g.1 1 1 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · left
      have hd1 : g.1 1 1 = 1 := sub_eq_zero.mp h1
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag, htopRight, hbotLeft, hd1]
    · right
      have hdm1 : g.1 1 1 = -1 := eq_neg_of_add_eq_zero_left hm1
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag, htopRight, hbotLeft, hdm1]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro h
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp

private lemma sl2FrobSq_neg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2FrobSq (-M) = sl2FrobSq M := by
  simp [sl2FrobSq]

/-- Well-defined squared Frobenius norm on `PSL(2, ℂ)`. -/
noncomputable def pslFrobSq : PSL2C → ℝ :=
  Quotient.lift (fun g : SL2C ↦ sl2FrobSq g.1) (by
    intro a b hab
    have hrel : a⁻¹ * b ∈ Subgroup.center SL2C :=
      (QuotientGroup.leftRel_apply).mp hab
    rcases (mem_center_sl2C_iff (a⁻¹ * b)).mp hrel with h1 | hm1
    · have heq : b = a := by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * 1 := by rw [h1]
          _ = a := mul_one a
      rw [heq]
    · have heq : b = -a := by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * (-1) := by rw [hm1]
          _ = -a := by simp
      rw [heq]
      exact (sl2FrobSq_neg a.1).symm)

private lemma pslFrobSq_mk (g : SL2C) : pslFrobSq (QuotientGroup.mk g) = sl2FrobSq g.1 := rfl

private lemma complex_parallelogram (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma sl2FrobSq_parallelogram (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2FrobSq (A + B) + sl2FrobSq (A - B) = 2 * (sl2FrobSq A + sl2FrobSq B) := by
  simp only [sl2FrobSq, Matrix.add_apply, Matrix.sub_apply]
  linarith [complex_parallelogram (A 0 0) (B 0 0), complex_parallelogram (A 0 1) (B 0 1),
    complex_parallelogram (A 1 0) (B 1 0), complex_parallelogram (A 1 1) (B 1 1)]

private lemma sl2FrobSq_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2FrobSq (c • M) = ‖c‖ ^ 2 * sl2FrobSq M := by
  simp only [sl2FrobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma sl2FrobSq_pos_of_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    0 < sl2FrobSq M := by
  have ha00 : 0 ≤ ‖M 0 0‖ ^ 2 := sq_nonneg _
  have ha01 : 0 ≤ ‖M 0 1‖ ^ 2 := sq_nonneg _
  have ha10 : 0 ≤ ‖M 1 0‖ ^ 2 := sq_nonneg _
  have ha11 : 0 ≤ ‖M 1 1‖ ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  simp only [sl2FrobSq] at hle
  have e00 : M 0 0 = 0 := norm_eq_zero.mp (by nlinarith)
  have e01 : M 0 1 = 0 := norm_eq_zero.mp (by nlinarith)
  have e10 : M 1 0 = 0 := norm_eq_zero.mp (by nlinarith)
  have e11 : M 1 1 = 0 := norm_eq_zero.mp (by nlinarith)
  apply hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]

private lemma sl2C_add_inv (g : SL2C) :
    g.1 + g⁻¹.1 = Matrix.trace g.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hinv := UPMech.SL2.sl2_inv_coe g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hinv, Matrix.trace, Matrix.diag]
  ring

private lemma sl2C_eq_one_or_neg_one_of_eq_inv {g : SL2C} (hginv : g = g⁻¹) :
    g = 1 ∨ g = -1 := by
  have hmat : g.1 + g.1 = Matrix.trace g.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := sl2C_add_inv g
    rwa [← hginv] at h
  have htopRight : g.1 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
    simpa using h
  have hbotLeft : g.1 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hmat
    simpa using h
  have hdiag : g.1 0 0 = g.1 1 1 := by
    have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
    have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hmat
    simp at ha hd
    linear_combination (ha - hd) / 2
  have hdet := UPMech.SL2.sl2_det g
  rw [htopRight, hbotLeft, hdiag] at hdet
  have hfac : (g.1 1 1 - 1) * (g.1 1 1 + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · left
    have hd1 : g.1 1 1 = 1 := sub_eq_zero.mp h1
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, htopRight, hbotLeft, hd1]
  · right
    have hdm1 : g.1 1 1 = -1 := eq_neg_of_add_eq_zero_left hm1
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, htopRight, hbotLeft, hdm1]

/-- Frobenius parallelogram escape in `SL(2, ℂ)`: for `g ∉ Z(SL(2, ℂ))` with
`2 ≤ ‖tr(g)‖`, `2 * sl2FrobSq m.1 < sl2FrobSq (g * m).1 + sl2FrobSq (g⁻¹ * m).1`. -/
lemma sl2FrobSq_escape {g m : SL2C} (hg : g ∉ Subgroup.center SL2C)
    (htr : (2 : ℝ) ≤ ‖Matrix.trace g.1‖) :
    2 * sl2FrobSq m.1 < sl2FrobSq (g * m).1 + sl2FrobSq (g⁻¹ * m).1 := by
  have hsum : (g * m).1 + (g⁻¹ * m).1 = Matrix.trace g.1 • m.1 := by
    calc
      (g * m).1 + (g⁻¹ * m).1 = (g.1 + g⁻¹.1) * m.1 := by
        simp [Matrix.add_mul]
      _ = (Matrix.trace g.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * m.1 := by
        rw [sl2C_add_inv g]
      _ = Matrix.trace g.1 • m.1 := by simp
  have hdiff_ne : (g * m).1 - (g⁻¹ * m).1 ≠ 0 := by
    intro h0
    have heq : g.1 * m.1 = g⁻¹.1 * m.1 := sub_eq_zero.mp h0
    have hgm : g * m = g⁻¹ * m := Subtype.ext heq
    have hginv : g = g⁻¹ := mul_right_cancel hgm
    exact hg ((mem_center_sl2C_iff g).mpr (sl2C_eq_one_or_neg_one_of_eq_inv hginv))
  have hpar := sl2FrobSq_parallelogram (g * m).1 (g⁻¹ * m).1
  rw [hsum, sl2FrobSq_smul] at hpar
  have hpos : 0 < sl2FrobSq ((g * m).1 - (g⁻¹ * m).1) := sl2FrobSq_pos_of_ne_zero hdiff_ne
  have hm_nonneg : 0 ≤ sl2FrobSq m.1 := by
    simp only [sl2FrobSq]; positivity
  have htr_sq : (4 : ℝ) ≤ ‖Matrix.trace g.1‖ ^ 2 := by nlinarith
  nlinarith

/-- If `IsFundamentalNegDisc D`, `D ∉ exceptionalDiscs`, and `Γ ≤ PSL(2, ℂ)` is torsion-free
with `IsQuadInt D (Matrix.trace g.1)` for every `g ∈ SL(2, ℂ)` mapping into `Γ`, then `Γ` is
diffuse and has unique products. -/
theorem psl2C_diffuse_of_torsionFree_fundamentalNegDisc (D : ℤ) (hD : IsFundamentalNegDisc D)
    (hnot : D ∉ exceptionalDiscs) (Γ : Subgroup PSL2C) (htf : IsMulTorsionFree Γ)
    (htr : ∀ g : UPMech.SL2C, QuotientGroup.mk g ∈ Γ → IsQuadInt D (Matrix.trace g.1)) :
    Collision.Diffuse Γ ∧ UniqueProds Γ := by
  have ⟨hquad, hle_iff⟩ := fundamentalNegDisc_le_neg15_iff D hD
  have hle : D ≤ -15 := hle_iff.mpr hnot
  have htrace_ge2 : ∀ g : SL2C, QuotientGroup.mk g ∈ Γ →
      g ∉ Subgroup.center SL2C → (2 : ℝ) ≤ ‖Matrix.trace g.1‖ := by
    intro g hg hnc
    rcases htr g hg with ⟨a, b, h2, heq⟩
    by_cases hb : b = 0
    · subst hb
      obtain ⟨k, hk⟩ := quadInt_zero_im_eq_int h2
      rw [hk] at heq
      by_cases hk2 : 2 ≤ |k|
      · rw [heq, Complex.norm_intCast]
        exact_mod_cast hk2
      · have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by
          have := lt_of_not_ge hk2
          have ⟨hlo, hhi⟩ := abs_lt.mp this
          omega
        exfalso
        let x : Γ := ⟨QuotientGroup.mk g, hg⟩
        have hx_ne : x ≠ 1 := by
          intro h1
          have hq : (QuotientGroup.mk g : PSL2C) = 1 := congrArg Subtype.val h1
          exact hnc ((QuotientGroup.eq_one_iff g).mp hq)
        rcases hcases with rfl | rfl | rfl
        · have h3 : g ^ 3 = 1 := sl2C_pow_of_trace_neg_one (by simpa using heq)
          have hx3 : x ^ 3 = 1 := Subtype.ext (by
            change (QuotientGroup.mk g : PSL2C) ^ 3 = 1
            rw [← QuotientGroup.mk_pow, h3, QuotientGroup.mk_one])
          exact hx_ne (eq_one_of_pow_eq_one htf (by norm_num : (3 : ℕ) ≠ 0) hx3)
        · have h2g : g ^ 2 = -1 := (sl2C_pow_of_trace_zero (by simpa using heq)).1
          have hx2 : x ^ 2 = 1 := Subtype.ext (by
            change (QuotientGroup.mk g : PSL2C) ^ 2 = 1
            rw [← QuotientGroup.mk_pow, h2g, QuotientGroup.eq_one_iff]
            exact (mem_center_sl2C_iff (-1)).mpr (Or.inr rfl))
          exact hx_ne (eq_one_of_pow_eq_one htf (by norm_num : (2 : ℕ) ≠ 0) hx2)
        · have h3 : g ^ 3 = -1 := (sl2C_pow_of_trace_one (by simpa using heq)).1
          have hx3 : x ^ 3 = 1 := Subtype.ext (by
            change (QuotientGroup.mk g : PSL2C) ^ 3 = 1
            rw [← QuotientGroup.mk_pow, h3, QuotientGroup.eq_one_iff]
            exact (mem_center_sl2C_iff (-1)).mpr (Or.inr rfl))
          exact hx_ne (eq_one_of_pow_eq_one htf (by norm_num : (3 : ℕ) ≠ 0) hx3)
    · rw [heq]
      exact (quadInt_norm_ge_two_part1 D hquad hle a b h2 hb).2.2
  have hdiff : Collision.Diffuse Γ := by
    constructor
    intro S hS
    obtain ⟨x, hxS, hxmax⟩ := S.exists_max_image (fun y : Γ ↦ pslFrobSq y.1) hS
    refine ⟨x, hxS, ?_⟩
    intro h hh
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hpos, hneg⟩
    obtain ⟨g, hgq⟩ := QuotientGroup.mk_surjective h.1
    obtain ⟨m, hmq⟩ := QuotientGroup.mk_surjective x.1
    have hg_mem : QuotientGroup.mk g ∈ Γ := hgq ▸ h.2
    have hg_nc : g ∉ Subgroup.center SL2C := by
      intro hmem
      apply hh
      apply Subtype.ext
      change h.1 = 1
      rw [← hgq, QuotientGroup.eq_one_iff]
      exact hmem
    have hgt := sl2FrobSq_escape (m := m) hg_nc (htrace_ge2 g hg_mem hg_nc)
    have hle_pos : sl2FrobSq (g * m).1 ≤ sl2FrobSq m.1 := by
      have h1 := hxmax (h * x) hpos
      have hm1 : (h * x).1 = QuotientGroup.mk (g * m) := by
        change h.1 * x.1 = QuotientGroup.mk (g * m)
        rw [← hgq, ← hmq, QuotientGroup.mk_mul]
      rw [hm1, pslFrobSq_mk, ← hmq, pslFrobSq_mk] at h1
      exact h1
    have hle_neg : sl2FrobSq (g⁻¹ * m).1 ≤ sl2FrobSq m.1 := by
      have h1 := hxmax (h⁻¹ * x) hneg
      have hm1 : (h⁻¹ * x).1 = QuotientGroup.mk (g⁻¹ * m) := by
        change h.1⁻¹ * x.1 = QuotientGroup.mk (g⁻¹ * m)
        rw [← hgq, ← hmq, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      rw [hm1, pslFrobSq_mk, ← hmq, pslFrobSq_mk] at h1
      exact h1
    linarith
  exact ⟨hdiff, Collision.Diffuse.toUniqueProds⟩

end KRDiffuse.Diffuseness
