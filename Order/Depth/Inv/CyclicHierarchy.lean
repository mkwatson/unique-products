/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.TraceObstructions
public import Order.Depth.Inv.Counterexamples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strictness across every depth `k : ℕ`: Theorem 15

This file proves Theorem 15 (`cycGroup_exact_sl2PairingDepth`): for every `k : ℕ`, the explicit
discrete torsion-free cyclic subgroup `cycGroup k = Subgroup.closure {cycGen k} ≤ SL(2, ℂ)` is
isomorphic to `Multiplicative ℤ`, realizes exact `sl2PairingDepth (cycGroup k) = k`, and has
`pairingDepth (cycGroup k) = 0` and `sl2Depth (cycGroup k) = 0`, while
`UPMech.Extras.ellipticSubgroup ≃* Multiplicative ℤ` has `sl2PairingDepth = ⊤`.
-/

@[expose] public section

noncomputable section

namespace DepthInv.CyclicHierarchy

open Complex Matrix Finset UPMech UPMech.Game UPMech.Hierarchy UPMech.SL2 DepthInv DepthInv.Basic
  DepthInv.TraceObstructions DepthInv.Counterexamples

/-! ### Analytic inequality `cosh(2 log(1 + √2) x) + cos(π x) ≤ 2` on `[0, 1]` -/

/-- For any `c > 0` with `cosh c = 3`, the function `f(x) = cosh(c x) + cos(π x)` satisfies
`f(x) ≤ 2` on `[0, 1]`. Proof by repeated mean value theorem using strict positivity of `f'''`. -/
private lemma cosh_add_cos_le_two {c : ℝ} (hc : 0 < c) (hcosh1 : Real.cosh c = 3) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.cosh (c * x) + Real.cos (Real.pi * x) ≤ 2 := by
  let f (x : ℝ) : ℝ := Real.cosh (c * x) + Real.cos (Real.pi * x)
  let f1 (x : ℝ) : ℝ := c * Real.sinh (c * x) - Real.pi * Real.sin (Real.pi * x)
  let f2 (x : ℝ) : ℝ := c ^ 2 * Real.cosh (c * x) - Real.pi ^ 2 * Real.cos (Real.pi * x)
  let f3 (x : ℝ) : ℝ := c ^ 3 * Real.sinh (c * x) + Real.pi ^ 3 * Real.sin (Real.pi * x)
  have hf1 : ∀ x, HasDerivAt f (f1 x) x := by
    intro x
    have hcx : HasDerivAt (fun t ↦ c * t) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    have hpx : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
    have h1 : HasDerivAt (fun t ↦ Real.cosh (c * t)) (Real.sinh (c * x) * c) x :=
      (Real.hasDerivAt_cosh (c * x)).comp x hcx
    have h2 : HasDerivAt (fun t ↦ Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x hpx
    convert h1.add h2 using 1
    dsimp only [f1]; ring
  have hf2 : ∀ x, HasDerivAt f1 (f2 x) x := by
    intro x
    have hcx : HasDerivAt (fun t ↦ c * t) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    have hpx : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
    have h1 : HasDerivAt (fun t ↦ c * Real.sinh (c * t)) (c * (Real.cosh (c * x) * c)) x :=
      ((Real.hasDerivAt_sinh (c * x)).comp x hcx).const_mul c
    have h2 : HasDerivAt (fun t ↦ Real.pi * Real.sin (Real.pi * t))
        (Real.pi * (Real.cos (Real.pi * x) * Real.pi)) x :=
      ((Real.hasDerivAt_sin (Real.pi * x)).comp x hpx).const_mul Real.pi
    convert h1.sub h2 using 1
    dsimp only [f2]; ring
  have hf3 : ∀ x, HasDerivAt f2 (f3 x) x := by
    intro x
    have hcx : HasDerivAt (fun t ↦ c * t) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    have hpx : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
    have h1 : HasDerivAt (fun t ↦ c ^ 2 * Real.cosh (c * t))
        (c ^ 2 * (Real.sinh (c * x) * c)) x :=
      ((Real.hasDerivAt_cosh (c * x)).comp x hcx).const_mul (c ^ 2)
    have h2 : HasDerivAt (fun t ↦ Real.pi ^ 2 * Real.cos (Real.pi * t))
        (Real.pi ^ 2 * (-Real.sin (Real.pi * x) * Real.pi)) x :=
      ((Real.hasDerivAt_cos (Real.pi * x)).comp x hpx).const_mul (Real.pi ^ 2)
    convert h1.sub h2 using 1
    dsimp only [f3]; ring
  have hf3_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < f3 x := by
    rintro x ⟨hx0, hx1⟩
    have hsh : 0 < Real.sinh (c * x) := Real.sinh_pos_iff.mpr (mul_pos hc hx0)
    have hsn : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
    dsimp only [f3]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hf2_strictMono : StrictMonoOn f2 (Set.Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun x ↦ (hf3 x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hf3 x).deriv]
      exact hf3_pos x hx
  have hf0 : f 0 = 2 := by
    dsimp only [f]
    rw [mul_zero, mul_zero, Real.cosh_zero, Real.cos_zero]
    norm_num
  have hf1_val : f 1 = 2 := by
    dsimp only [f]
    rw [mul_one, mul_one, hcosh1, Real.cos_pi]
    norm_num
  have hfp0 : f1 0 = 0 := by simp [f1]
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf1 t).continuousAt
  have hf1_cont : Continuous f1 := continuous_iff_continuousAt.mpr fun t ↦ (hf2 t).continuousAt
  intro x hx0 hx1
  by_contra hgt
  push Not at hgt
  have hx0' : 0 < x := lt_of_le_of_ne hx0 (fun h ↦ by subst h; linarith)
  have hx1' : x < 1 := lt_of_le_of_ne hx1 (fun h ↦ by subst h; linarith)
  -- MVT on `[0, x]` gives `a ∈ (0, x)` with `f1 a > 0`.
  obtain ⟨a, ⟨ha0, hax⟩, ha_eq⟩ :=
    exists_hasDerivAt_eq_slope f f1 hx0' hf_cont.continuousOn (fun t _ ↦ hf1 t)
  have hfa_pos : 0 < f1 a := by
    rw [ha_eq, hf0, sub_zero]
    exact div_pos (by linarith) hx0'
  -- MVT on `[x, 1]` gives `b ∈ (x, 1)` with `f1 b < 0`.
  obtain ⟨b, ⟨hxb, hb1⟩, hb_eq⟩ :=
    exists_hasDerivAt_eq_slope f f1 hx1' hf_cont.continuousOn (fun t _ ↦ hf1 t)
  have hfb_neg : f1 b < 0 := by
    rw [hb_eq, hf1_val]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  -- MVT on `[0, a]` gives `u ∈ (0, a)` with `f2 u > 0`.
  obtain ⟨u, ⟨hu0, hua⟩, hu_eq⟩ :=
    exists_hasDerivAt_eq_slope f1 f2 ha0 hf1_cont.continuousOn (fun t _ ↦ hf2 t)
  have hfu_pos : 0 < f2 u := by
    rw [hu_eq, hfp0, sub_zero, sub_zero]
    exact div_pos hfa_pos ha0
  -- MVT on `[a, b]` gives `v ∈ (a, b)` with `f2 v < 0`.
  have hab : a < b := hax.trans hxb
  obtain ⟨v, ⟨hav, hvb⟩, hv_eq⟩ :=
    exists_hasDerivAt_eq_slope f1 f2 hab hf1_cont.continuousOn (fun t _ ↦ hf2 t)
  have hfv_neg : f2 v < 0 := by
    rw [hv_eq]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have huv : u < v := hua.trans hav
  have hmono_uv : f2 u < f2 v :=
    hf2_strictMono ⟨hu0.le, by linarith⟩ ⟨by linarith, by linarith⟩ huv
  linarith

/-! ### Eigenvalue norms and trace bounds for `cycGen k` -/

private lemma cycLam_norm_pos_gt_one (k : ℕ) : 1 < ‖cycLam k‖ := by
  cases k with
  | zero =>
    simp [cycLam]
  | succ k =>
    dsimp only [cycLam]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hexp_norm :
        ‖Complex.exp (Complex.I * ((Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
    have hbase : (1 : ℝ) < 1 + Real.sqrt 2 := by
      have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hexp_pos : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) := by positivity
    exact Real.one_lt_rpow hbase hexp_pos

private lemma cycLam_succ_norm (k : ℕ) :
    ‖cycLam (k + 1)‖ = (1 + Real.sqrt 2) ^ (1 / (((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) : ℝ) := by
  dsimp only [cycLam]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hexp_norm :
      ‖Complex.exp (Complex.I * ((Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp_norm, mul_one]

/-- For `k ≥ 1`, `‖cycLam k‖^(k+1) - ‖cycLam k‖^(-(k+1)) > 2`. -/
private lemma cycLam_pow_gap_gt_two (k : ℕ) :
    2 < ‖cycLam (k + 1)‖ ^ (k + 2) - (‖cycLam (k + 1)‖ ^ (k + 2))⁻¹ := by
  set r : ℝ := ‖cycLam (k + 1)‖
  have hr_eq : r = (1 + Real.sqrt 2) ^ (1 / (((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) : ℝ) :=
    cycLam_succ_norm k
  have hr1 : 1 < r := cycLam_norm_pos_gt_one (k + 1)
  have hbase_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have hbase_gt1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hpow_gt : 1 + Real.sqrt 2 < r ^ (k + 2) := by
    rw [hr_eq, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    have hexp_gt1 : (1 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) * ((k + 2 : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) := by positivity
      rw [one_div_mul_eq_div, one_lt_div hden]
      push_cast
      linarith
    calc 1 + Real.sqrt 2 = (1 + Real.sqrt 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (1 + Real.sqrt 2) ^ (1 / (((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) * ((k + 2 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 hexp_gt1
  have hinv_eq : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    apply inv_eq_of_mul_eq_one_right
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hinv_lt : (r ^ (k + 2))⁻¹ < (1 + Real.sqrt 2)⁻¹ :=
    inv_strictAnti₀ hbase_pos hpow_gt
  linarith

/-- For `k ≥ 1` and `1 ≤ j ≤ k + 1`, `‖tr((cycGen (k + 1)) ^ j)‖ < 2`. -/
private lemma cycGen_trace_pow_lt_two (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) :
    ‖Matrix.trace ((cycGen (k + 1)) ^ j).1‖ < 2 := by
  set m : ℕ := k + 1
  set r : ℝ := ‖cycLam m‖
  set θ : ℝ := Real.pi / (2 * (m : ℝ))
  have hr_pos : 0 < r := lt_trans zero_lt_one (cycLam_norm_pos_gt_one m)
  have hlam_eq : cycLam m = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [r, θ, m]
    rw [cycLam_succ_norm k]
    rfl
  have hdiag : ((1 : SL2C) * cycGen m * (1 : SL2C)⁻¹).1 = !![cycLam m, 0; 0, (cycLam m)⁻¹] := by
    rw [one_mul, inv_one, mul_one]; rfl
  have htr : Matrix.trace ((cycGen m) ^ j).1 = (cycLam m) ^ j + (cycLam m) ^ (- (j : ℤ)) := by
    have h := sl2_trace_zpow_of_diag hdiag (j : ℤ)
    simpa [zpow_natCast] using h
  -- Compute `‖(cycLam m)^j + (cycLam m)^(-j)‖^2 = r^(2j) + r^(-2j) + 2 cos(2 j θ)`.
  have hlam_j : (cycLam m) ^ j =
      ((r ^ j : ℝ) : ℂ) * Complex.exp (Complex.I * ((j * θ : ℝ) : ℂ)) := by
    rw [hlam_eq, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  have hlam_nj : (cycLam m) ^ (-(j : ℤ)) =
      ((r ^ j)⁻¹ : ℝ) * Complex.exp (Complex.I * ((-(j * θ) : ℝ) : ℂ)) := by
    rw [zpow_neg, zpow_natCast, hlam_j, mul_inv, ← Complex.exp_neg]
    push_cast
    congr 2
    ring
  have hsq_norm : ‖Matrix.trace ((cycGen m) ^ j).1‖ ^ 2 =
      2 * (Real.cosh (2 * (j : ℝ) * Real.log r) + Real.cos (Real.pi * ((j : ℝ) / (m : ℝ)))) := by
    rw [htr, hlam_j, hlam_nj, Complex.sq_norm, Complex.normSq_apply]
    have hre1 : (((r ^ j : ℝ) : ℂ) * Complex.exp (Complex.I * ((j * θ : ℝ) : ℂ))).re =
        r ^ j * Real.cos (j * θ) := by
      rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
    have him1 : (((r ^ j : ℝ) : ℂ) * Complex.exp (Complex.I * ((j * θ : ℝ) : ℂ))).im =
        r ^ j * Real.sin (j * θ) := by
      rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.exp_ofReal_mul_I_im]
    have hre2 : ((((r ^ j)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(j * θ) : ℝ) : ℂ))).re =
        (r ^ j)⁻¹ * Real.cos (j * θ) := by
      rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him2 : ((((r ^ j)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(j * θ) : ℝ) : ℂ))).im =
        -((r ^ j)⁻¹ * Real.sin (j * θ)) := by
      rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
    rw [Complex.add_re, Complex.add_im, hre1, hre2, him1, him2]
    have hrj_pos : 0 < r ^ j := pow_pos hr_pos j
    have hrj_mul : r ^ j * (r ^ j)⁻¹ = 1 := mul_inv_cancel₀ hrj_pos.ne'
    have hcosh_eq : Real.cosh (2 * (j : ℝ) * Real.log r) = ((r ^ j) ^ 2 + ((r ^ j)⁻¹) ^ 2) / 2 := by
      rw [Real.cosh_eq]
      have he1 : Real.exp (2 * (j : ℝ) * Real.log r) = (r ^ j) ^ 2 := by
        rw [show 2 * (j : ℝ) * Real.log r = ((j * 2 : ℕ) : ℝ) * Real.log r by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log hr_pos, pow_mul]
      have he2 : Real.exp (-(2 * (j : ℝ) * Real.log r)) = ((r ^ j)⁻¹) ^ 2 := by
        rw [Real.exp_neg, he1, inv_pow]
      rw [he1, he2]
    have hcos_eq : Real.cos (Real.pi * ((j : ℝ) / (m : ℝ))) =
        Real.cos (j * θ) ^ 2 - Real.sin (j * θ) ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hang : Real.pi * ((j : ℝ) / (m : ℝ)) = 2 * (j * θ) := by
        dsimp only [θ]; field_simp [hm_ne]
      rw [hang, Real.cos_two_mul']
    have hsc : Real.cos (j * θ) ^ 2 + Real.sin (j * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [hcosh_eq, hcos_eq]
    linear_combination ((r ^ j) ^ 2 + ((r ^ j)⁻¹) ^ 2) * hsc +
      2 * (Real.cos (j * θ) ^ 2 - Real.sin (j * θ) ^ 2) * hrj_mul
  -- Compare `2 * j * log r` with `c * (j / m)` where `c = 2 * log (1 + √2)`.
  set c : ℝ := 2 * Real.log (1 + Real.sqrt 2)
  have hbase_gt1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hc_pos : 0 < c := by
    have : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos hbase_gt1
    dsimp only [c]; linarith
  have hcosh_c : Real.cosh c = 3 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp c = (1 + Real.sqrt 2) ^ 2 := by
      dsimp only [c]
      rw [show 2 * Real.log (1 + Real.sqrt 2) =
            ((2 : ℕ) : ℝ) * Real.log (1 + Real.sqrt 2) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    have he2 : Real.exp (-c) = (Real.sqrt 2 - 1) ^ 2 := by
      rw [Real.exp_neg, he1, ← inv_pow]
      have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
        apply inv_eq_of_mul_eq_one_right
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [hinv]
    rw [he1, he2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  set x : ℝ := (j : ℝ) / (m : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hjk)
  have hlogr : Real.log r = Real.log (1 + Real.sqrt 2) / ((m : ℝ) + (1 / 2 : ℝ)) := by
    dsimp only [r]
    rw [cycLam_succ_norm k, Real.log_rpow (by linarith)]
    ring
  have harg_lt : 2 * (j : ℝ) * Real.log r < c * x := by
    rw [hlogr]
    dsimp only [c, x]
    have hlog_pos : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos hbase_gt1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hden_lt : (m : ℝ) < (m : ℝ) + (1 / 2 : ℝ) := by linarith
    have hfrac : 1 / ((m : ℝ) + (1 / 2 : ℝ)) < 1 / (m : ℝ) :=
      one_div_lt_one_div_of_lt hm_pos hden_lt
    have hmul := mul_lt_mul_of_pos_left hfrac (show 0 < 2 * (j : ℝ) * Real.log (1 + Real.sqrt 2) by
      positivity)
    convert hmul using 1 <;> ring
  have harg_nn : 0 ≤ 2 * (j : ℝ) * Real.log r := by
    have : 0 < Real.log r := Real.log_pos (cycLam_norm_pos_gt_one m)
    positivity
  have hcx_nn : 0 ≤ c * x := by linarith
  have hcosh_lt : Real.cosh (2 * (j : ℝ) * Real.log r) < Real.cosh (c * x) :=
    Real.cosh_strictMonoOn harg_nn hcx_nn harg_lt
  have hsum_le : Real.cosh (c * x) + Real.cos (Real.pi * x) ≤ 2 :=
    cosh_add_cos_le_two hc_pos hcosh_c x hx0 hx1
  have hsq_lt : ‖Matrix.trace ((cycGen m) ^ j).1‖ ^ 2 < 4 := by
    rw [hsq_norm]; linarith
  nlinarith [norm_nonneg (Matrix.trace ((cycGen m) ^ j).1)]

/-! ### Isomorphism `Multiplicative ℤ ≃* cycGroup k`, discreteness, and exact depth `k` -/

private lemma cycGen_zpow_coe (k : ℕ) (n : ℤ) :
    ((cycGen k) ^ n).1 = !![(cycLam k) ^ n, 0; 0, (cycLam k) ^ (-n)] :=
  diag_zpow_coe (D := cycGen k) (by rfl) n

private lemma cycGen_zpow_eq_one {k : ℕ} {n : ℤ} (h : (cycGen k) ^ n = 1) : n = 0 := by
  have h00 : ((cycGen k) ^ n).1 0 0 = (1 : SL2C).1 0 0 := congrArg (fun M : SL2C ↦ M.1 0 0) h
  rw [cycGen_zpow_coe] at h00
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply_eq] at h00
  have hnorm := congrArg norm h00
  rw [norm_zpow, norm_one] at hnorm
  have hr1 : 1 < ‖cycLam k‖ := cycLam_norm_pos_gt_one k
  by_contra hne
  cases n with
  | ofNat m =>
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hne (by rw [h0]; rfl)
    have hgt : 1 < ‖cycLam k‖ ^ m := one_lt_pow₀ hr1 hm.ne'
    change ‖cycLam k‖ ^ m = 1 at hnorm
    linarith
  | negSucc m =>
    have hgt : 1 < ‖cycLam k‖ ^ (m + 1) := one_lt_pow₀ hr1 (Nat.succ_ne_zero m)
    have hlt : (‖cycLam k‖ ^ (m + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    simp only [zpow_negSucc] at hnorm
    linarith

private def cycGroupEquivInt (k : ℕ) : Multiplicative ℤ ≃* cycGroup k := by
  let φ : Multiplicative ℤ →* cycGroup k :=
    { toFun := fun n ↦
        ⟨(cycGen k) ^ n.toAdd,
          Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _⟩
      map_one' := Subtype.ext (zpow_zero _)
      map_mul' := fun a b ↦ Subtype.ext (zpow_add _ _ _) }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h1 : (cycGen k) ^ (a.toAdd - b.toAdd) = 1 := by
      rw [zpow_sub]
      have hv : (cycGen k) ^ a.toAdd = (cycGen k) ^ b.toAdd := congrArg Subtype.val hab
      rw [hv, mul_inv_cancel]
    have h0 := cycGen_zpow_eq_one h1
    exact Multiplicative.toAdd.injective (by omega)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
    exact ⟨Multiplicative.ofAdd n, Subtype.ext rfl⟩
  exact MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Half-line pruning induction for `cycGroup (k + 1)`: if `‖W(n)‖ > ‖W(0)‖` for all `n ≥ k + 2`
(upper half-line), then any configuration `(S, T)` with `max_T - min_S ≥ k + 2 - d` closes in
depth `d`. -/
private lemma peakClosedDepth_cyc_pos_halfline {k : ℕ} [DecidableEq (cycGroup (k + 1))]
    {p q : ℂ × ℂ}
    (hhl : ∀ n : ℤ, (k + 2 : ℤ) ≤ n →
      ‖sl2Wedge p q‖ < ‖sl2Wedge p (sl2Act ((cycGen (k + 1)) ^ n) q)‖) :
    ∀ (d : ℕ) {S T : Finset (cycGroup (k + 1))},
      ∀ (x₀ : cycGroup (k + 1)) (_ : x₀ ∈ S) (y₀ : cycGroup (k + 1)) (_ : y₀ ∈ T),
      (k + 2 - (d : ℤ) ≤ ((cycGroupEquivInt (k + 1)).symm y₀).toAdd -
        ((cycGroupEquivInt (k + 1)).symm x₀).toAdd) →
      PeakClosedDepth (sl2Pairing (cycGroup (k + 1))) p q d S T := by
  let e := cycGroupEquivInt (k + 1)
  have he_val : ∀ z : cycGroup (k + 1), z.1 = (cycGen (k + 1)) ^ (e.symm z).toAdd := by
    intro z
    have h := e.apply_symm_apply z
    exact (congrArg Subtype.val h).symm
  intro d
  induction d with
  | zero =>
    intro S T x₀ hx₀ y₀ hy₀ hdiff
    refine PeakClosedDepth.prune x₀ y₀ hx₀ hy₀ ?_
    change ‖sl2Wedge p q‖ < ‖sl2Wedge (sl2Act x₀.1 p) (sl2Act y₀.1 q)‖
    have hshift := ω_shift (sl2Pairing (cycGroup (k + 1))) x₀ y₀ p q
    change sl2Wedge (sl2Act x₀.1 p) (sl2Act y₀.1 q) =
      sl2Wedge p (sl2Act (x₀⁻¹ * y₀).1 q) at hshift
    rw [hshift, he_val (x₀⁻¹ * y₀)]
    have hexp : ((cycGroupEquivInt (k + 1)).symm (x₀⁻¹ * y₀)).toAdd =
        ((cycGroupEquivInt (k + 1)).symm y₀).toAdd -
          ((cycGroupEquivInt (k + 1)).symm x₀).toAdd := by
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv]; omega
    rw [show (e.symm (x₀⁻¹ * y₀)).toAdd = _ from hexp]
    exact hhl _ (by omega)
  | succ d ih =>
    intro S T x₀ hx₀ y₀ hy₀ hdiff
    refine PeakClosedDepth.branch x₀ y₀ hx₀ hy₀ fun h hh _ _ ↦ ?_
    set c : ℤ := ((cycGroupEquivInt (k + 1)).symm h).toAdd
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hh
      have : (cycGroupEquivInt (k + 1)).symm h = 1 := Multiplicative.toAdd.injective hc0
      simpa using congrArg (cycGroupEquivInt (k + 1)) this
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · -- `c ≤ -1`: use `(h * x₀, y₀)` whose exponent difference increases by `-c ≥ 1`.
      refine ih (h * x₀) (mem_insert_self _ _) y₀ (mem_insert_of_mem hy₀) ?_
      have hexp : ((cycGroupEquivInt (k + 1)).symm (h * x₀)).toAdd =
          c + ((cycGroupEquivInt (k + 1)).symm x₀).toAdd := by
        rw [map_mul, toAdd_mul]
      rw [hexp]
      omega
    · -- `c ≥ 1`: use `(x₀, h * y₀)` whose exponent difference increases by `c ≥ 1`.
      refine ih x₀ (mem_insert_of_mem hx₀) (h * y₀) (mem_insert_self _ _) ?_
      have hexp : ((cycGroupEquivInt (k + 1)).symm (h * y₀)).toAdd =
          c + ((cycGroupEquivInt (k + 1)).symm y₀).toAdd := by
        rw [map_mul, toAdd_mul]
      rw [hexp]
      omega

/-- Symmetric negative half-line pruning induction for `cycGroup (k + 1)`. -/
private lemma peakClosedDepth_cyc_neg_halfline {k : ℕ} [DecidableEq (cycGroup (k + 1))]
    {p q : ℂ × ℂ}
    (hhl : ∀ n : ℤ, n ≤ -(k + 2 : ℤ) →
      ‖sl2Wedge p q‖ < ‖sl2Wedge p (sl2Act ((cycGen (k + 1)) ^ n) q)‖) :
    ∀ (d : ℕ) {S T : Finset (cycGroup (k + 1))},
      ∀ (x₀ : cycGroup (k + 1)) (_ : x₀ ∈ S) (y₀ : cycGroup (k + 1)) (_ : y₀ ∈ T),
      (k + 2 - (d : ℤ) ≤ ((cycGroupEquivInt (k + 1)).symm x₀).toAdd -
        ((cycGroupEquivInt (k + 1)).symm y₀).toAdd) →
      PeakClosedDepth (sl2Pairing (cycGroup (k + 1))) p q d S T := by
  let e := cycGroupEquivInt (k + 1)
  have he_val : ∀ z : cycGroup (k + 1), z.1 = (cycGen (k + 1)) ^ (e.symm z).toAdd := by
    intro z
    have h := e.apply_symm_apply z
    exact (congrArg Subtype.val h).symm
  intro d
  induction d with
  | zero =>
    intro S T x₀ hx₀ y₀ hy₀ hdiff
    refine PeakClosedDepth.prune x₀ y₀ hx₀ hy₀ ?_
    change ‖sl2Wedge p q‖ < ‖sl2Wedge (sl2Act x₀.1 p) (sl2Act y₀.1 q)‖
    have hshift := ω_shift (sl2Pairing (cycGroup (k + 1))) x₀ y₀ p q
    change sl2Wedge (sl2Act x₀.1 p) (sl2Act y₀.1 q) =
      sl2Wedge p (sl2Act (x₀⁻¹ * y₀).1 q) at hshift
    rw [hshift, he_val (x₀⁻¹ * y₀)]
    have hexp : ((cycGroupEquivInt (k + 1)).symm (x₀⁻¹ * y₀)).toAdd =
        ((cycGroupEquivInt (k + 1)).symm y₀).toAdd -
          ((cycGroupEquivInt (k + 1)).symm x₀).toAdd := by
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv]; omega
    rw [show (e.symm (x₀⁻¹ * y₀)).toAdd = _ from hexp]
    exact hhl _ (by omega)
  | succ d ih =>
    intro S T x₀ hx₀ y₀ hy₀ hdiff
    refine PeakClosedDepth.branch x₀ y₀ hx₀ hy₀ fun h hh _ _ ↦ ?_
    set c : ℤ := ((cycGroupEquivInt (k + 1)).symm h).toAdd
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hh
      have : (cycGroupEquivInt (k + 1)).symm h = 1 := Multiplicative.toAdd.injective hc0
      simpa using congrArg (cycGroupEquivInt (k + 1)) this
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · refine ih x₀ (mem_insert_of_mem hx₀) (h * y₀) (mem_insert_self _ _) ?_
      have hexp : ((cycGroupEquivInt (k + 1)).symm (h * y₀)).toAdd =
          c + ((cycGroupEquivInt (k + 1)).symm y₀).toAdd := by
        rw [map_mul, toAdd_mul]
      rw [hexp]
      omega
    · refine ih (h * x₀) (mem_insert_self _ _) y₀ (mem_insert_of_mem hy₀) ?_
      have hexp : ((cycGroupEquivInt (k + 1)).symm (h * x₀)).toAdd =
          c + ((cycGroupEquivInt (k + 1)).symm x₀).toAdd := by
        rw [map_mul, toAdd_mul]
      rw [hexp]
      omega

/-- Exact upper bound `IsDepthPeakFree (sl2Pairing (cycGroup k)) k` for every `k : ℕ`. -/
private lemma cycGroup_depthPeakFree (k : ℕ) :
    IsDepthPeakFree (sl2Pairing (cycGroup k)) k := by
  cases k with
  | zero =>
    have hno2 : NoOrderTwo (cycGroup 0) := by
      have _ : Collision.Diffuse (cycGroup 0) :=
        Collision.Diffuse.of_injective (cycGroupEquivInt 0).symm.toMonoidHom
          (cycGroupEquivInt 0).symm.injective
      exact noOrderTwo_of_isMulTorsionFree
    rw [UPMech.SL2.sl2C_depthZero_iff_trace_ge_two (cycGroup 0) hno2]
    intro g hg hne
    obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
    have hn0 : n ≠ 0 := fun h0 ↦ hne (by rw [h0, zpow_zero])
    have htr : Matrix.trace ((cycGen 0) ^ n).1 = (2 : ℂ) ^ n + (2 : ℂ) ^ (-n) := by
      rw [sl2_trace, cycGen_zpow_coe]
      simp [cycLam]
    rw [htr]
    have hreal : (2 : ℂ) ^ n + (2 : ℂ) ^ (-n) = (((2 : ℝ) ^ n + (2 : ℝ) ^ (-n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.norm_real]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n + (2 : ℝ) ^ (-n) := by positivity
    rw [Real.norm_of_nonneg hpos.le]
    have hge1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn0
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n.natAbs := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ n.natAbs := pow_le_pow_right₀ (by norm_num) hge1
    cases n with
    | ofNat m =>
      have hm1 : 1 ≤ m := by simpa using hge1
      have hpm : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_neg, zpow_natCast]
      have : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
      linarith
    | negSucc m =>
      have h1 : (2 : ℝ) ^ Int.negSucc m = ((2 : ℝ) ^ (m + 1))⁻¹ := zpow_negSucc _ _
      have h2 : (2 : ℝ) ^ (-Int.negSucc m) = (2 : ℝ) ^ (m + 1) := by
        rw [Int.neg_negSucc, zpow_natCast]
      rw [h1, h2]
      have hpm : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m)
      have : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by positivity
      linarith
  | succ k =>
    let _ : DecidableEq (cycGroup (k + 1)) := Classical.decEq _
    let e := cycGroupEquivInt (k + 1)
    intro g₀ p q hbad
    set m : ℤ := (e.symm g₀).toAdd
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply hbad.1
      have : e.symm g₀ = 1 := Multiplicative.toAdd.injective hm0
      simpa using congrArg e this
    set A : ℂ := p.1 * q.2
    set B : ℂ := -(p.2 * q.1)
    have hW : ∀ n : ℤ, sl2Wedge p (sl2Act ((cycGen (k + 1)) ^ n) q) =
        A * (cycLam (k + 1)) ^ (-n) + B * (cycLam (k + 1)) ^ n := by
      intro n
      simp only [sl2Act, sl2Wedge, cycGen_zpow_coe, A, B, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hW0 : sl2Wedge p q = A + B := by
      have h := hW 0
      simpa using h
    have hM_pos : 0 < ‖sl2Wedge p q‖ := norm_pos_iff.mpr hbad.2.1
    have htri : ‖sl2Wedge p q‖ ≤ ‖A‖ + ‖B‖ := by
      rw [hW0]; exact norm_add_le A B
    have hgap := cycLam_pow_gap_gt_two k
    have hr1 : 1 < ‖cycLam (k + 1)‖ := cycLam_norm_pos_gt_one (k + 1)
    rcases le_total ‖A‖ ‖B‖ with hAB | hBA
    · -- Positive half-line `n ≥ k + 2` exceeds `‖sl2Wedge p q‖`.
      have hB_ge : ‖sl2Wedge p q‖ / 2 ≤ ‖B‖ := by linarith
      have hhl : ∀ n : ℤ, (k + 2 : ℤ) ≤ n →
          ‖sl2Wedge p q‖ < ‖sl2Wedge p (sl2Act ((cycGen (k + 1)) ^ n) q)‖ := by
        intro n hn
        rw [hW n]
        have hn_nn : 0 ≤ n := by omega
        lift n to ℕ using hn_nn with N
        have hNk : k + 2 ≤ N := by exact_mod_cast hn
        have hrN : ‖cycLam (k + 1)‖ ^ (k + 2) ≤ ‖cycLam (k + 1)‖ ^ N :=
          pow_le_pow_right₀ hr1.le hNk
        have hrN_inv : (‖cycLam (k + 1)‖ ^ N)⁻¹ ≤ (‖cycLam (k + 1)‖ ^ (k + 2))⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) _) hrN
        have hsub : ‖B * (cycLam (k + 1)) ^ (N : ℤ)‖ - ‖A * (cycLam (k + 1)) ^ (-(N : ℤ))‖ ≤
            ‖A * (cycLam (k + 1)) ^ (-(N : ℤ)) + B * (cycLam (k + 1)) ^ (N : ℤ)‖ := by
          have h := norm_sub_norm_le (B * (cycLam (k + 1)) ^ (N : ℤ))
            (-(A * (cycLam (k + 1)) ^ (-(N : ℤ))))
          simpa [sub_neg_eq_add, add_comm] using h
        rw [norm_mul A, norm_mul B, norm_zpow, norm_zpow, zpow_natCast, zpow_neg,
          zpow_natCast] at hsub
        have hgapN : 2 < ‖cycLam (k + 1)‖ ^ N - (‖cycLam (k + 1)‖ ^ N)⁻¹ := by linarith
        nlinarith [inv_nonneg.mpr (pow_nonneg (norm_nonneg (cycLam (k + 1))) N)]
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · refine peakClosedDepth_cyc_pos_halfline hhl (k + 1) g₀ (by simp) 1 (by simp) ?_
        have h1 : (e.symm (1 : cycGroup (k + 1))).toAdd = 0 := by simp
        rw [h1]; change (k + 2 : ℤ) - (k + 1 : ℕ) ≤ 0 - m; omega
      · refine peakClosedDepth_cyc_pos_halfline hhl (k + 1) 1 (by simp) g₀ (by simp) ?_
        have h1 : (e.symm (1 : cycGroup (k + 1))).toAdd = 0 := by simp
        rw [h1]; change (k + 2 : ℤ) - (k + 1 : ℕ) ≤ m - 0; omega
    · -- Negative half-line `n ≤ -(k + 2)` exceeds `‖sl2Wedge p q‖`.
      have hA_ge : ‖sl2Wedge p q‖ / 2 ≤ ‖A‖ := by linarith
      have hhl : ∀ n : ℤ, n ≤ -(k + 2 : ℤ) →
          ‖sl2Wedge p q‖ < ‖sl2Wedge p (sl2Act ((cycGen (k + 1)) ^ n) q)‖ := by
        intro n hn
        rw [hW n]
        have hnn : 0 ≤ -n := by omega
        lift -n to ℕ using hnn with N hN_eq
        have hn_eq : n = -(N : ℤ) := by omega
        subst hn_eq
        have hNk : k + 2 ≤ N := by exact_mod_cast (show (k + 2 : ℤ) ≤ N by omega)
        have hrN : ‖cycLam (k + 1)‖ ^ (k + 2) ≤ ‖cycLam (k + 1)‖ ^ N :=
          pow_le_pow_right₀ hr1.le hNk
        have hrN_inv : (‖cycLam (k + 1)‖ ^ N)⁻¹ ≤ (‖cycLam (k + 1)‖ ^ (k + 2))⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) _) hrN
        have hsub : ‖A * (cycLam (k + 1)) ^ (N : ℤ)‖ - ‖B * (cycLam (k + 1)) ^ (-(N : ℤ))‖ ≤
            ‖A * (cycLam (k + 1)) ^ (-(-(N : ℤ))) + B * (cycLam (k + 1)) ^ (-(N : ℤ))‖ := by
          rw [neg_neg]
          have h := norm_sub_norm_le (A * (cycLam (k + 1)) ^ (N : ℤ))
            (-(B * (cycLam (k + 1)) ^ (-(N : ℤ))))
          simpa [sub_neg_eq_add] using h
        rw [neg_neg] at hsub
        rw [norm_mul A, norm_mul B, norm_zpow, norm_zpow, zpow_natCast, zpow_neg,
          zpow_natCast] at hsub
        have hgapN : 2 < ‖cycLam (k + 1)‖ ^ N - (‖cycLam (k + 1)‖ ^ N)⁻¹ := by linarith
        nlinarith [inv_nonneg.mpr (pow_nonneg (norm_nonneg (cycLam (k + 1))) N)]
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · refine peakClosedDepth_cyc_neg_halfline hhl (k + 1) 1 (by simp) g₀ (by simp) ?_
        have h1 : (e.symm (1 : cycGroup (k + 1))).toAdd = 0 := by simp
        rw [h1]; change (k + 2 : ℤ) - (k + 1 : ℕ) ≤ 0 - m; omega
      · refine peakClosedDepth_cyc_neg_halfline hhl (k + 1) g₀ (by simp) 1 (by simp) ?_
        have h1 : (e.symm (1 : cycGroup (k + 1))).toAdd = 0 := by simp
        rw [h1]; change (k + 2 : ℤ) - (k + 1 : ℕ) ≤ m - 0; omega

/-- **Theorem 15 (Infinite strictness hierarchy at exact depth `k` for every `k : ℕ`)**: for every
`k : ℕ`, `cycGroup k ≤ SL(2, ℂ)` is discrete, torsion-free, isomorphic to `Multiplicative ℤ`, has
exact `sl2PairingDepth (cycGroup k) = k`, and has `pairingDepth (cycGroup k) = 0` and
`sl2Depth (cycGroup k) = 0`; moreover `UPMech.Extras.ellipticSubgroup ≃* Multiplicative ℤ` has
`sl2PairingDepth = ⊤`. -/
theorem cycGroup_exact_sl2PairingDepth :
    (∀ k : ℕ,
      IsDiscreteSL2 (cycGroup k) ∧
      IsMulTorsionFree (cycGroup k) ∧
      Nonempty (Multiplicative ℤ ≃* cycGroup k) ∧
      IsDepthPeakFree (sl2Pairing (cycGroup k)) k ∧
      (1 ≤ k → ¬ IsDepthPeakFree (sl2Pairing (cycGroup k)) (k - 1)) ∧
      sl2PairingDepth (cycGroup k) = (k : ℕ∞) ∧
      pairingDepth (cycGroup k) = 0 ∧
      sl2Depth (cycGroup k) = 0) ∧
    Nonempty (Multiplicative ℤ ≃* UPMech.Extras.ellipticSubgroup) ∧
    sl2PairingDepth UPMech.Extras.ellipticSubgroup = ⊤ := by
  have hloZ : Collision.IsLeftOrderable (Multiplicative ℤ) :=
    ⟨inferInstance, ⟨fun a b c hbc ↦ by
      change a.toAdd + b.toAdd < a.toAdd + c.toAdd
      have hlt : b.toAdd < c.toAdd := hbc
      omega⟩⟩
  have hdiffZ : Collision.Diffuse (Multiplicative ℤ) := hloZ.diffuse
  have h0_dpf : IsDepthPeakFree (sl2Pairing (cycGroup 0)) 0 := cycGroup_depthPeakFree 0
  have h0_no2 : NoOrderTwo (cycGroup 0) := by
    have _ : Collision.Diffuse (cycGroup 0) :=
      Collision.Diffuse.of_injective (cycGroupEquivInt 0).symm.toMonoidHom
        (cycGroupEquivInt 0).symm.injective
    exact noOrderTwo_of_isMulTorsionFree
  have hsl2_0 : sl2Depth (cycGroup 0) = 0 := by
    rw [← le_zero_iff, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, sl2Depth_le_coe_iff]
    refine ⟨h0_no2, (cycGroup 0).subtype, Subtype.val_injective, ?_⟩
    exact isDepthPeakFree_of_equivariant (sl2RepPairing (cycGroup 0).subtype Subtype.val_injective)
      (sl2Pairing (cycGroup 0)) id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h0_dpf
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · have he := cycGroupEquivInt k
    have hdiff : Collision.Diffuse (cycGroup k) :=
      Collision.Diffuse.of_injective he.symm.toMonoidHom he.symm.injective
    have _ : Collision.Diffuse (cycGroup k) := hdiff
    have htf : IsMulTorsionFree (cycGroup k) := Collision.Diffuse.toIsMulTorsionFree
    have hno2 : NoOrderTwo (cycGroup k) := noOrderTwo_of_isMulTorsionFree
    have hdisc : IsDiscreteSL2 (cycGroup k) := by
      have hr1 : 1 < ‖cycLam k‖ := cycLam_norm_pos_gt_one k
      refine ⟨(‖cycLam k‖ - 1) ^ 2, by positivity, fun g hg hne ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
      have hn0 : n ≠ 0 := fun h0 ↦ hne (by rw [h0, zpow_zero])
      have hge1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn0
      have hpow_ge : ‖cycLam k‖ ≤ ‖cycLam k‖ ^ n.natAbs := by
        calc ‖cycLam k‖ = ‖cycLam k‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖cycLam k‖ ^ n.natAbs := pow_le_pow_right₀ hr1.le hge1
      have h00_sub : ((cycGen k) ^ n).1 0 0 - 1 = (cycLam k) ^ n - 1 := by
        rw [cycGen_zpow_coe]; simp
      have h11_sub : ((cycGen k) ^ n).1 1 1 - 1 = (cycLam k) ^ (-n) - 1 := by
        rw [cycGen_zpow_coe]; simp
      have hge_frob : ‖(cycLam k) ^ n - 1‖ ^ 2 + ‖(cycLam k) ^ (-n) - 1‖ ^ 2 ≤
          sl2FrobSq (((cycGen k) ^ n).1 - 1) := by
        unfold sl2FrobSq
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, h00_sub, h11_sub]
        have h01 : 0 ≤ ‖(((cycGen k) ^ n).1 - 1) 0 1‖ ^ 2 := sq_nonneg _
        have h10 : 0 ≤ ‖(((cycGen k) ^ n).1 - 1) 1 0‖ ^ 2 := sq_nonneg _
        simp only [Matrix.sub_apply] at h01 h10
        linarith
      cases n with
      | ofNat m =>
        have hpm : ‖cycLam k‖ ≤ ‖cycLam k‖ ^ m := by simpa using hpow_ge
        have htri : ‖cycLam k‖ ^ m - 1 ≤ ‖(cycLam k) ^ (m : ℤ) - 1‖ := by
          have := norm_sub_norm_le ((cycLam k) ^ (m : ℤ)) 1
          simpa [norm_zpow, zpow_natCast] using this
        have h1 : ‖cycLam k‖ - 1 ≤ ‖(cycLam k) ^ (m : ℤ) - 1‖ := by linarith
        have hsq : (‖cycLam k‖ - 1) ^ 2 ≤ ‖(cycLam k) ^ (m : ℤ) - 1‖ ^ 2 := by
          nlinarith [norm_nonneg ((cycLam k) ^ (m : ℤ) - 1)]
        have hcast : ((m : ℕ) : ℤ) = Int.ofNat m := rfl
        rw [hcast] at hsq
        nlinarith [sq_nonneg ‖(cycLam k) ^ (-Int.ofNat m) - 1‖]
      | negSucc m =>
        have hpm : ‖cycLam k‖ ≤ ‖cycLam k‖ ^ (m + 1) := by simpa using hpow_ge
        have htri : ‖cycLam k‖ ^ (m + 1) - 1 ≤ ‖(cycLam k) ^ (-Int.negSucc m) - 1‖ := by
          have := norm_sub_norm_le ((cycLam k) ^ (-Int.negSucc m)) 1
          rw [Int.neg_negSucc, zpow_natCast, norm_pow, norm_one] at this
          rwa [Int.neg_negSucc, zpow_natCast]
        have h1 : ‖cycLam k‖ - 1 ≤ ‖(cycLam k) ^ (-Int.negSucc m) - 1‖ := by linarith
        have hsq : (‖cycLam k‖ - 1) ^ 2 ≤ ‖(cycLam k) ^ (-Int.negSucc m) - 1‖ ^ 2 := by
          nlinarith [norm_nonneg ((cycLam k) ^ (-Int.negSucc m) - 1)]
        nlinarith [sq_nonneg ‖(cycLam k) ^ Int.negSucc m - 1‖]
    have hdpf : IsDepthPeakFree (sl2Pairing (cycGroup k)) k := cycGroup_depthPeakFree k
    have hnot_prev : 1 ≤ k → ¬ IsDepthPeakFree (sl2Pairing (cycGroup k)) (k - 1) := by
      intro hk1
      cases k with
      | zero => omega
      | succ m =>
        have hmem : cycGen (m + 1) ∈ cycGroup (m + 1) :=
          Subgroup.subset_closure (Set.mem_singleton _)
        have hne : cycGen (m + 1) ≠ 1 := fun h1 ↦ by
          have := cycGen_zpow_eq_one (k := m + 1) (n := 1) (by simpa using h1)
          omega
        exact (DepthInv.TraceObstructions.not_depthPeakFree_of_pow_trace_lt_two
          (cycGroup (m + 1)) m hmem hne
          (fun j hj1 hjm ↦ cycGen_trace_pow_lt_two m j hj1 hjm)).1
    have hdepth : sl2PairingDepth (cycGroup k) = (k : ℕ∞) := by
      apply le_antisymm
      · exact (sl2PairingDepth_le_coe_iff (cycGroup k) k).mpr ⟨hno2, hdpf⟩
      · cases k with
        | zero => exact bot_le
        | succ m =>
          have hnot := hnot_prev (Nat.succ_pos m)
          change ¬ IsDepthPeakFree (sl2Pairing (cycGroup (m + 1))) m at hnot
          have hgt : (m : ℕ∞) < sl2PairingDepth (cycGroup (m + 1)) := by
            rw [lt_iff_not_ge, sl2PairingDepth_le_coe_iff]
            exact fun ⟨_, h⟩ ↦ hnot h
          exact Order.add_one_le_of_lt hgt
    have hpd0 : pairingDepth (cycGroup k) = 0 :=
      (DepthInv.Basic.pairingDepth_eq_zero_iff_diffuse (cycGroup k)).1.mpr hdiff
    have hsl2_k : sl2Depth (cycGroup k) = 0 := by
      have he0 : cycGroup k ≃* cycGroup 0 := he.symm.trans (cycGroupEquivInt 0)
      rw [DepthInv.Counterexamples.sl2Depth_and_symmetry.2.2.1 he0, hsl2_0]
    exact ⟨hdisc, htf, ⟨he⟩, hdpf, hnot_prev, hdepth, hpd0, hsl2_k⟩
  · -- `Multiplicative ℤ ≃* UPMech.Extras.ellipticSubgroup`
    let φ : Multiplicative ℤ →* UPMech.Extras.ellipticSubgroup :=
      { toFun := fun n ↦
          ⟨UPMech.Extras.ellipticGen ^ n.toAdd,
            Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _⟩
        map_one' := Subtype.ext (zpow_zero _)
        map_mul' := fun a b ↦ Subtype.ext (zpow_add _ _ _) }
    have hzpow_coe : ∀ n : ℤ,
        (UPMech.Extras.ellipticGen ^ n).1 =
          !![UPMech.Extras.pythZeta ^ n, 0; 0, UPMech.Extras.pythZeta ^ (-n)] :=
      diag_zpow_coe (D := UPMech.Extras.ellipticGen) (by rfl)
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : UPMech.Extras.ellipticGen ^ (a.toAdd - b.toAdd) = 1 := by
        rw [zpow_sub]
        have hv : UPMech.Extras.ellipticGen ^ a.toAdd = UPMech.Extras.ellipticGen ^ b.toAdd :=
          congrArg Subtype.val hab
        rw [hv, mul_inv_cancel]
      have h00 : (UPMech.Extras.ellipticGen ^ (a.toAdd - b.toAdd)).1 0 0 = (1 : SL2C).1 0 0 :=
        congrArg (fun M : SL2C ↦ M.1 0 0) h1
      rw [hzpow_coe] at h00
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_apply_eq] at h00
      have h0 : a.toAdd - b.toAdd = 0 := by
        generalize a.toAdd - b.toAdd = d at h00
        cases d with
        | ofNat m =>
          by_contra hm0
          have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [h0]; rfl)
          exact UPMech.Extras.pythZeta_pow_ne_one hm (by simpa using h00)
        | negSucc m =>
          have hinv : UPMech.Extras.pythZeta ^ (m + 1) = 1 := by
            simpa [zpow_negSucc] using congrArg Inv.inv h00
          exact (UPMech.Extras.pythZeta_pow_ne_one (Nat.succ_pos m) hinv).elim
      exact Multiplicative.toAdd.injective (by omega)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨g, hg⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
      exact ⟨Multiplicative.ofAdd n, Subtype.ext rfl⟩
    exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩
  · -- `sl2PairingDepth UPMech.Extras.ellipticSubgroup = ⊤`
    rw [sl2PairingDepth_eq_top_iff]
    intro k ⟨_, hk⟩
    exact UPMech.Extras.converse_sl2Pairing_false.2.2.2.2
      (UPMech.Hierarchy.peakFree_of_depthPeakFree _ k hk)

end DepthInv.CyclicHierarchy
end
