/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverPool
public import Order.Hyperbolic3.Q7.Orbit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure-integer point-plus-radius arithmetic and `SL(2, ℂ)` mate bounds

This module provides the kernel-reducible integer arithmetic at scale `S = 10^6` used by the
depth-2 cover verifier (`Depth1.CoverCheck`), together with exact soundness proofs:

* Floor/ceiling integer division (`divFloor`, `divCeil`, `divFloorBy`, `divCeilBy`) and
  kernel-reducible integer square roots (`isqrtFloor`, `isqrtCeil`).
* Zero-`isqrt` octagonal complex norm upper bound `cAbsOct` (`≤ 3%` slack over Euclidean norm).
* Point-plus-radius complex and `2×2` matrix operations (`cMulApprox`, `mInvE`, `mScaleE`, `mMulE`).
* Pairing-functional lower bounds (`phiKills`, `phiLo`) and balanced vector norm / inner product
  upper bounds (`normMpHi`, `normMqHi`, `dotMpNqHi`).
* Exact Cramer-rule Frobenius and trace bounds for mates of a bad triple in balanced coordinates.
-/

@[expose] public section

namespace Depth1.CoverArith

open Complex Matrix UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Approx Depth1.Enum
  Depth1.Orbit Depth1.CoverPool

/-! ### Exact integer floor/ceiling division and square roots -/

/-- Floor division `⌊a / S⌋` at scale `S = 10^6`. -/
def divFloor (a : ℤ) : ℤ := a.ediv S

/-- Ceiling division `⌈a / S⌉` at scale `S = 10^6`. -/
def divCeil (a : ℤ) : ℤ := -((-a).ediv S)

/-- Floor division `⌊a / b⌋` for `b > 0`. -/
def divFloorBy (a b : ℤ) : ℤ := a.ediv b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def divCeilBy (a b : ℤ) : ℤ := -((-a).ediv b)

lemma sPos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

lemma divFloorBy_le {a b : ℤ} (hb : 0 < b) :
    (divFloorBy a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  have h1 : b * a.ediv b ≤ a := by
    have h : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
    have hmod : 0 ≤ a.emod b := Int.emod_nonneg a (by omega)
    linarith
  have h1r : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  unfold divFloorBy; linarith

lemma lt_divFloorBy_add_one {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) < ((divFloorBy a b : ℝ) + 1) * (b : ℝ) := by
  have h1 : a < b * (a.ediv b + 1) := by
    have h : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
    have hmod : a.emod b < b := Int.emod_lt_of_pos a hb
    linarith
  have h1r : (a : ℝ) < (b : ℝ) * ((a.ediv b : ℝ) + 1) := by exact_mod_cast h1
  unfold divFloorBy; linarith

lemma le_divCeilBy {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ (divCeilBy a b : ℝ) * (b : ℝ) := by
  have h1 := divFloorBy_le (a := -a) hb
  unfold divCeilBy divFloorBy at *
  push_cast at h1 ⊢
  linarith

lemma divFloor_le (a : ℤ) : (divFloor a : ℝ) ≤ (a : ℝ) / (S : ℝ) := by
  rw [le_div_iff₀ sPos]
  exact divFloorBy_le (b := S) (by unfold S; omega)

lemma lt_divFloor_add_one (a : ℤ) : (a : ℝ) / (S : ℝ) < (divFloor a : ℝ) + 1 := by
  rw [div_lt_iff₀ sPos]
  exact lt_divFloorBy_add_one (b := S) (by unfold S; omega)

lemma le_divCeil (a : ℤ) : (a : ℝ) / (S : ℝ) ≤ (divCeil a : ℝ) := by
  rw [div_le_iff₀ sPos]
  exact le_divCeilBy (b := S) (by unfold S; omega)

/-- Kernel-reducible integer square root floor `⌊√max(0, a)⌋`. -/
def isqrtFloor (a : ℤ) : ℤ :=
  if a ≤ 0 then 0 else (isqrtNat a.toNat : ℤ)

/-- Kernel-reducible integer square root ceiling `⌈√max(0, a)⌉`. -/
def isqrtCeil (a : ℤ) : ℤ :=
  if a ≤ 0 then 0
  else
    let n := a.toNat
    let r := isqrtNat n
    if r * r = n then (r : ℤ) else (r + 1 : ℤ)

lemma isqrtFloor_nonneg (a : ℤ) : 0 ≤ isqrtFloor a := by
  unfold isqrtFloor
  split_ifs <;> omega

lemma isqrtFloor_sq_le {a : ℤ} (ha : 0 ≤ a) : (isqrtFloor a : ℝ) ^ 2 ≤ (a : ℝ) := by
  unfold isqrtFloor
  split_ifs with h0
  · have : a = 0 := by omega
    simp [this]
  · have hnat : isqrtNat a.toNat * isqrtNat a.toNat ≤ a.toNat := (isqrtNat_spec a.toNat).1
    have hint : (isqrtNat a.toNat : ℤ) ^ 2 ≤ a := by
      have : (isqrtNat a.toNat : ℤ) * (isqrtNat a.toNat : ℤ) ≤ (a.toNat : ℤ) := by
        exact_mod_cast hnat
      have hto : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
      rw [sq, ← hto]; exact this
    exact_mod_cast hint

lemma isqrtCeil_nonneg (a : ℤ) : 0 ≤ isqrtCeil a := by
  unfold isqrtCeil
  dsimp only
  split_ifs <;> omega

lemma le_isqrtCeil_sq (a : ℤ) : (a : ℝ) ≤ (isqrtCeil a : ℝ) ^ 2 := by
  unfold isqrtCeil
  dsimp only
  split_ifs with h0 heq
  · have ha : (a : ℝ) ≤ 0 := by exact_mod_cast h0
    nlinarith
  · have ha : 0 ≤ a := by omega
    have hto : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    have hint : a ≤ (isqrtNat a.toNat : ℤ) ^ 2 := by
      rw [← hto, sq]; exact_mod_cast heq.symm.le
    exact_mod_cast hint
  · have ha : 0 ≤ a := by omega
    have hto : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    have hlt := (isqrtNat_spec a.toNat).2
    have hint : a ≤ ((isqrtNat a.toNat : ℤ) + 1) ^ 2 := by
      have h1 : (a.toNat : ℤ) ≤ ((isqrtNat a.toNat : ℤ) + 1) * ((isqrtNat a.toNat : ℤ) + 1) := by
        exact_mod_cast hlt.le
      rw [← hto, sq]; exact h1
    exact_mod_cast hint

/-! ### Point complex arithmetic and zero-`isqrt` octagonal norm bound -/

/-- Complex value `(p.re / S, p.im / S)` represented by `p : CPt`. -/
noncomputable def _root_.Depth1.CoverPool.CPt.toC (p : CPt) : ℂ :=
  ⟨(p.re : ℝ) / (S : ℝ), (p.im : ℝ) / (S : ℝ)⟩

lemma cpt_mem_iff {p : CPt} {e : ℤ} {z : ℂ} :
    p.Mem e z ↔ ‖z - p.toC‖ ≤ (e : ℝ) / (S : ℝ) := Iff.rfl

/-- Lower bound `⌊‖p.toC‖ * S⌋`. -/
def cAbsFloor (z : CPt) : ℤ := isqrtFloor (z.re * z.re + z.im * z.im)

/-- Upper bound `⌈‖p.toC‖ * S⌉`. -/
def cAbsCeil (z : CPt) : ℤ := isqrtCeil (z.re * z.re + z.im * z.im)

/-- Zero-`isqrt` octagonal upper bound on `‖p.toC‖ * S` (`≤ 3%` slack over Euclidean norm). -/
def cAbsOct (z : CPt) : ℤ :=
  let a := max z.re.natAbs z.im.natAbs
  let b := min z.re.natAbs z.im.natAbs
  (max ((4 * a + b + 3) / 4) ((10 * a + 7 * b + 11) / 12) : ℤ)

lemma cAbsFloor_nonneg (z : CPt) : 0 ≤ cAbsFloor z := isqrtFloor_nonneg _

lemma cAbsFloor_le (z : CPt) : (cAbsFloor z : ℝ) / (S : ℝ) ≤ ‖z.toC‖ := by
  have hsq : ((cAbsFloor z : ℝ) / (S : ℝ)) ^ 2 ≤ ‖z.toC‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [CPt.toC]
    have h1 := isqrtFloor_sq_le (a := z.re * z.re + z.im * z.im) (by nlinarith)
    rw [div_pow]
    have h2 : ((z.re : ℝ) / (S : ℝ)) * ((z.re : ℝ) / (S : ℝ)) +
        ((z.im : ℝ) / (S : ℝ)) * ((z.im : ℝ) / (S : ℝ)) =
        ((z.re * z.re + z.im * z.im : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
      push_cast; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hnn : (0 : ℝ) ≤ (cAbsFloor z : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast cAbsFloor_nonneg z) sPos.le
  nlinarith [norm_nonneg z.toC]

lemma cAbsCeil_nonneg (z : CPt) : 0 ≤ cAbsCeil z := isqrtCeil_nonneg _

lemma le_cAbsCeil (z : CPt) : ‖z.toC‖ ≤ (cAbsCeil z : ℝ) / (S : ℝ) := by
  have hsq : ‖z.toC‖ ^ 2 ≤ ((cAbsCeil z : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [CPt.toC]
    have h1 := le_isqrtCeil_sq (z.re * z.re + z.im * z.im)
    rw [div_pow]
    have h2 : ((z.re : ℝ) / (S : ℝ)) * ((z.re : ℝ) / (S : ℝ)) +
        ((z.im : ℝ) / (S : ℝ)) * ((z.im : ℝ) / (S : ℝ)) =
        ((z.re * z.re + z.im * z.im : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
      push_cast; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hnn : (0 : ℝ) ≤ (cAbsCeil z : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast cAbsCeil_nonneg z) sPos.le
  nlinarith [norm_nonneg z.toC]

lemma cAbsOct_nonneg (z : CPt) : 0 ≤ cAbsOct z := by
  unfold cAbsOct; positivity

lemma le_cAbsOct (z : CPt) : ‖z.toC‖ ≤ (cAbsOct z : ℝ) / (S : ℝ) := by
  have hsq_nat : z.re.natAbs ^ 2 + z.im.natAbs ^ 2 ≤
      (max ((4 * max z.re.natAbs z.im.natAbs + min z.re.natAbs z.im.natAbs + 3) / 4)
        ((10 * max z.re.natAbs z.im.natAbs +
          7 * min z.re.natAbs z.im.natAbs + 11) / 12)) ^ 2 := by
    set a := max z.re.natAbs z.im.natAbs
    set b := min z.re.natAbs z.im.natAbs
    set m := max ((4 * a + b + 3) / 4) ((10 * a + 7 * b + 11) / 12)
    have hab : b ≤ a := min_le_max
    have hsum : z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = a ^ 2 + b ^ 2 := by
      dsimp only [a, b]
      rcases le_total z.re.natAbs z.im.natAbs with h | h
      · rw [max_eq_right h, min_eq_left h]; ring
      · rw [max_eq_left h, min_eq_right h]
    rw [hsum]
    have hm1 : 4 * a + b ≤ 4 * m := by
      have : (4 * a + b + 3) / 4 ≤ m := le_max_left _ _
      omega
    have hm2 : 10 * a + 7 * b ≤ 12 * m := by
      have : (10 * a + 7 * b + 11) / 12 ≤ m := le_max_right _ _
      omega
    have hm1i : (4 : ℤ) * a + b ≤ 4 * m := by exact_mod_cast hm1
    have hm2i : (10 : ℤ) * a + 7 * b ≤ 12 * m := by exact_mod_cast hm2
    have habi : (b : ℤ) ≤ a := by exact_mod_cast hab
    have hbi : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    have hgoal : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by
      by_cases hcase : (15 : ℤ) * b ≤ 8 * a
      · nlinarith
      · push Not at hcase
        have hpos : (0 : ℤ) ≤ (15 * (b : ℤ) - 8 * a) * (6 * a - 6 * b) +
            (4 * a ^ 2 + 2 * a * b - 5 * b ^ 2) := by
          have h1 : (0 : ℤ) ≤ (15 * (b : ℤ) - 8 * a) * (6 * a - 6 * b) := by nlinarith
          have h2 : (0 : ℤ) ≤ 4 * (a : ℤ) ^ 2 + 2 * a * b - 5 * b ^ 2 := by nlinarith
          linarith
        nlinarith
    exact_mod_cast hgoal
  have hsq_int : z.re * z.re + z.im * z.im ≤ (cAbsOct z) ^ 2 := by
    have hr : z.re * z.re = (z.re.natAbs : ℤ) ^ 2 := by rw [← sq, Int.natAbs_sq]
    have hi : z.im * z.im = (z.im.natAbs : ℤ) ^ 2 := by rw [← sq, Int.natAbs_sq]
    rw [hr, hi]
    unfold cAbsOct; dsimp only
    exact_mod_cast hsq_nat
  have hsq : ‖z.toC‖ ^ 2 ≤ ((cAbsOct z : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [CPt.toC]
    rw [div_pow]
    have h2 : ((z.re : ℝ) / (S : ℝ)) * ((z.re : ℝ) / (S : ℝ)) +
        ((z.im : ℝ) / (S : ℝ)) * ((z.im : ℝ) / (S : ℝ)) =
        ((z.re * z.re + z.im * z.im : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
      push_cast; ring
    rw [h2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsq_int) (sq_nonneg _)
  have hnn : (0 : ℝ) ≤ (cAbsOct z : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast cAbsOct_nonneg z) sPos.le
  nlinarith [norm_nonneg z.toC]

/-- Complex addition at scale `S`. -/
def cAdd (a b : CPt) : CPt := ⟨a.re + b.re, a.im + b.im⟩
/-- Complex subtraction at scale `S`. -/
def cSub (a b : CPt) : CPt := ⟨a.re - b.re, a.im - b.im⟩
/-- Complex negation at scale `S`. -/
def cNeg (a : CPt) : CPt := ⟨-a.re, -a.im⟩
/-- Complex conjugation at scale `S`. -/
def cConj (a : CPt) : CPt := ⟨a.re, -a.im⟩

/-- Rounded complex product at scale `S`, with complex rounding error `≤ √2 / S < 2 / S`. -/
def cMulApprox (a b : CPt) : CPt :=
  ⟨divFloor (a.re * b.re - a.im * b.im), divFloor (a.re * b.im + a.im * b.re)⟩

lemma cAdd_toC (a b : CPt) : (cAdd a b).toC = a.toC + b.toC := by
  apply Complex.ext <;> simp [cAdd, CPt.toC, add_div]

lemma cSub_toC (a b : CPt) : (cSub a b).toC = a.toC - b.toC := by
  apply Complex.ext <;> simp [cSub, CPt.toC, sub_div]

lemma cNeg_toC (a : CPt) : (cNeg a).toC = -a.toC := by
  apply Complex.ext <;> simp [cNeg, CPt.toC, neg_div]

lemma cConj_toC (a : CPt) : (cConj a).toC = starRingEnd ℂ a.toC := by
  apply Complex.ext <;> simp [cConj, CPt.toC, neg_div]

/-- Exact rounding error of `cMulApprox`: `‖a.toC * b.toC - (cMulApprox a b).toC‖ ^ 2 ≤ 2 / S²`. -/
lemma cMulApprox_err_sq (a b : CPt) :
    ‖a.toC * b.toC - (cMulApprox a b).toC‖ ^ 2 ≤ 2 / (S : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (a.toC * b.toC - (cMulApprox a b).toC).re =
      (((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (S : ℝ) -
        (divFloor (a.re * b.re - a.im * b.im) : ℝ)) / (S : ℝ) := by
    simp only [Complex.sub_re, Complex.mul_re, CPt.toC, cMulApprox]
    push_cast; field_simp [sPos.ne']
  have him : (a.toC * b.toC - (cMulApprox a b).toC).im =
      (((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (S : ℝ) -
        (divFloor (a.re * b.im + a.im * b.re) : ℝ)) / (S : ℝ) := by
    simp only [Complex.sub_im, Complex.mul_im, CPt.toC, cMulApprox]
    push_cast; field_simp [sPos.ne']
  have h1 : 0 ≤ ((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (S : ℝ) -
      (divFloor (a.re * b.re - a.im * b.im) : ℝ) := by
    linarith [divFloor_le (a.re * b.re - a.im * b.im)]
  have h2 : ((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (S : ℝ) -
      (divFloor (a.re * b.re - a.im * b.im) : ℝ) ≤ 1 := by
    linarith [lt_divFloor_add_one (a.re * b.re - a.im * b.im)]
  have h3 : 0 ≤ ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (S : ℝ) -
      (divFloor (a.re * b.im + a.im * b.re) : ℝ) := by
    linarith [divFloor_le (a.re * b.im + a.im * b.re)]
  have h4 : ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (S : ℝ) -
      (divFloor (a.re * b.im + a.im * b.re) : ℝ) ≤ 1 := by
    linarith [lt_divFloor_add_one (a.re * b.im + a.im * b.re)]
  rw [hre, him, ← sq, ← sq]
  have hr2 : ((((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (S : ℝ) -
      (divFloor (a.re * b.re - a.im * b.im) : ℝ)) / (S : ℝ)) ^ 2 ≤ 1 / (S : ℝ) ^ 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hi2 : ((((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (S : ℝ) -
      (divFloor (a.re * b.im + a.im * b.re) : ℝ)) / (S : ℝ)) ^ 2 ≤ 1 / (S : ℝ) ^ 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith [hr2, hi2, show (1 : ℝ) / (S : ℝ) ^ 2 + 1 / (S : ℝ) ^ 2 = 2 / (S : ℝ) ^ 2 by ring]

lemma cMulApprox_err (a b : CPt) :
    ‖a.toC * b.toC - (cMulApprox a b).toC‖ ≤ (3 / 2 : ℝ) / (S : ℝ) := by
  have hsq := cMulApprox_err_sq a b
  have h2 : (2 : ℝ) / (S : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) / (S : ℝ) := div_nonneg (by norm_num) sPos.le
  nlinarith [norm_nonneg (a.toC * b.toC - (cMulApprox a b).toC)]

/-! ### Certified constants for `gC = diag(lamC, muC)` -/

/-- Scaled point approximation of `lamC`. -/
def ptLam : CPt := ⟨390025, -1842373⟩
/-- Error radius for `ptLam` at scale `S`. -/
def errLam : ℤ := 6
/-- Scaled point approximation of `muC`. -/
def ptMu : CPt := ⟨109976, 519497⟩
/-- Error radius for `ptMu` at scale `S`. -/
def errMu : ℤ := 6
/-- Lower bound on `S · ‖lamC‖`. -/
def lLo : ℤ := 1883200
/-- Upper bound on `S · ‖lamC‖`. -/
def lHi : ℤ := 1883210
/-- Lower bound on `S · ‖lamC‖²`. -/
def l2Lo : ℤ := 3546440
/-- Upper bound on `S · ‖lamC‖²`. -/
def l2Hi : ℤ := 3546480
/-- Upper bound on `S · ‖muC‖`. -/
def invLHi : ℤ := 531015
/-- Upper bound on `S · ‖muC‖²`. -/
def invL2Hi : ℤ := 281975
/-- Lower bound on `S · ‖lamC - muC‖²`. -/
def deltaSqLo : ℤ := 5656850
/-- Upper bound on `S · ‖wbC‖`. -/
def wbHi : ℤ := 1414215

lemma mem_ptLam : ptLam.Mem errLam lamC :=
  cpt_mem_of_cval mem_cvLam (by decide) (by decide)

lemma mem_ptMu : ptMu.Mem errMu muC :=
  cpt_mem_of_cval mem_cvMu (by decide) (by decide)

lemma lamC_norm_sq_bounds :
    (l2Lo : ℝ) / (S : ℝ) ≤ ‖lamC‖ ^ 2 ∧ ‖lamC‖ ^ 2 ≤ (l2Hi : ℝ) / (S : ℝ) := by
  have h := Cval.mem_normSq mem_cvLam
  have hlo : l2Lo ≤ cvLam.normSq.lo := by decide
  have hhi : cvLam.normSq.hi ≤ l2Hi := by decide
  have hlor : (l2Lo : ℝ) ≤ (cvLam.normSq.lo : ℝ) := by exact_mod_cast hlo
  have hhir : (cvLam.normSq.hi : ℝ) ≤ (l2Hi : ℝ) := by exact_mod_cast hhi
  constructor
  · exact (div_le_iff₀' sPos).mpr (le_trans hlor h.1)
  · exact (le_div_iff₀' sPos).mpr (le_trans h.2 hhir)

lemma lamC_norm_bounds :
    (lLo : ℝ) / (S : ℝ) ≤ ‖lamC‖ ∧ ‖lamC‖ ≤ (lHi : ℝ) / (S : ℝ) := by
  have h := Cval.mem_normSq mem_cvLam
  have hlo : 3546443 ≤ cvLam.normSq.lo := by decide
  have hhi : cvLam.normSq.hi ≤ 3546479 := by decide
  have hlor : (3546443 : ℝ) ≤ (cvLam.normSq.lo : ℝ) := by exact_mod_cast hlo
  have hhir : (cvLam.normSq.hi : ℝ) ≤ (3546479 : ℝ) := by exact_mod_cast hhi
  have h2l : (3546443 : ℝ) / (S : ℝ) ≤ ‖lamC‖ ^ 2 := (div_le_iff₀' sPos).mpr (le_trans hlor h.1)
  have h2h : ‖lamC‖ ^ 2 ≤ (3546479 : ℝ) / (S : ℝ) := (le_div_iff₀' sPos).mpr (le_trans h.2 hhir)
  unfold S at h2l h2h
  unfold lLo lHi S
  norm_num at h2l h2h ⊢
  constructor <;> nlinarith [norm_nonneg lamC]

lemma muC_norm_sq_le : ‖muC‖ ^ 2 ≤ (invL2Hi : ℝ) / (S : ℝ) := by
  have h := Cval.mem_normSq mem_cvMu
  have hhi : cvMu.normSq.hi ≤ invL2Hi := by decide
  have hhir : (cvMu.normSq.hi : ℝ) ≤ (invL2Hi : ℝ) := by exact_mod_cast hhi
  exact (le_div_iff₀' sPos).mpr (le_trans h.2 hhir)

lemma muC_norm_le : ‖muC‖ ≤ (invLHi : ℝ) / (S : ℝ) := by
  have h2 := muC_norm_sq_le
  unfold invL2Hi S at h2
  unfold invLHi S
  norm_num at h2 ⊢
  nlinarith [norm_nonneg muC]

lemma lamC_sub_muC_norm_sq_ge : (deltaSqLo : ℝ) / (S : ℝ) ≤ ‖lamC - muC‖ ^ 2 := by
  rw [lamC_sub_muC]
  have hw4 : (‖w0‖ ^ 2) ^ 2 = 32 := by
    have hsq : w0 ^ 2 = zwToC ⟨-5, -1⟩ := by
      have hzw : ZW.omegaBar * ZW.omegaBar - ⟨4, 0⟩ = ⟨-5, -1⟩ := by decide
      have h1 := congrArg zwToC hzw
      rw [map_sub, map_mul, zwToC_omegaBar] at h1
      have h4 : zwToC ⟨4, 0⟩ = 4 := by simp [zwToC]
      rw [h4] at h1
      rw [w0_sq, sq, h1]
    have h1 : ‖w0 ^ 2‖ ^ 2 = 32 := by
      rw [hsq, Complex.sq_norm, ← zw_normInt_eq_normSq]
      have : (⟨-5, -1⟩ : ZW).normInt = 32 := by decide
      rw [this]; norm_num
    simpa [norm_pow] using h1
  unfold deltaSqLo S
  norm_num
  nlinarith [sq_nonneg ‖w0‖]

lemma lamC_add_muC_norm_le : ‖lamC + muC‖ ≤ (wbHi : ℝ) / (S : ℝ) := by
  rw [lamC_add_muC]
  have h2 : ‖wbC‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, ← zwToC_omegaBar, ← zw_normInt_eq_normSq]
    have : ZW.omegaBar.normInt = 2 := by decide
    rw [this]; norm_num
  unfold wbHi S; norm_num
  nlinarith [norm_nonneg wbC]

/-! ### Balanced matrices and point-plus-radius `2×2` matrix arithmetic -/

/-- Balanced matrix `balMat A r = diag(1, r⁻¹) * A * diag(1, r) = !![A₀₀, r A₀₁; r⁻¹ A₁₀, A₁₁]`. -/
noncomputable def balMat (A : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A 0 0, (r : ℂ) * A 0 1; (r⁻¹ : ℂ) * A 1 0, A 1 1]

lemma balMat_one (r : ℝ) : balMat (1 : Matrix (Fin 2) (Fin 2) ℂ) r = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [balMat]

lemma balMat_matC (r : ℝ) : balMat matC r = matC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [balMat, matC]

lemma balMat_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) {r : ℝ} (hr : r ≠ 0) :
    balMat (A * B) r = balMat A r * balMat B r := by
  have hrr : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [balMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -A 0 1 * B 1 0 * hrr
  · ring
  · ring
  · linear_combination -A 1 0 * B 0 1 * hrr

lemma balMat_inv (A : SL2C) (r : ℝ) :
    balMat A⁻¹.1 r = !![(balMat A.1 r) 1 1, -(balMat A.1 r) 0 1;
      -(balMat A.1 r) 1 0, (balMat A.1 r) 0 0] := by
  rw [sl2_inv_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [balMat]

lemma balMat_det (A : SL2C) {r : ℝ} (hr : r ≠ 0) : (balMat A.1 r).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hrr : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one]
  have hdet := sl2_det A
  linear_combination hdet - A.1 0 1 * A.1 1 0 * hrr

/-- Point-plus-radius `2×2` matrix enclosure `(M, e)`. -/
abbrev MPtE := MPt × ℤ

/-- Membership of `A` in `Me : MPtE` (requiring `0 ≤ Me.2`). -/
def MPtE.Mem (Me : MPtE) (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  0 ≤ Me.2 ∧ Me.1.Mem Me.2 A

/-- Exact enclosure of the `2×2` identity matrix. -/
def mOneE : MPtE := (⟨⟨S, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨S, 0⟩⟩, 0)
/-- Enclosure of the diagonal matrix `matC`. -/
def mCE : MPtE := (⟨ptLam, ⟨0, 0⟩, ⟨0, 0⟩, ptMu⟩, errLam)
/-- Enclosure of `matC⁻¹`. -/
def mCiE : MPtE := (⟨ptMu, ⟨0, 0⟩, ⟨0, 0⟩, ptLam⟩, errLam)

lemma mem_mOneE : mOneE.Mem (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : (⟨1, 0⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  refine ⟨le_refl 0, ?_, ?_, ?_, ?_⟩ <;>
    simp [mOneE, CPt.Mem, S, h1, h0]

lemma mem_mCE : mCE.Mem matC := by
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  refine ⟨by decide, mem_ptLam, ?_, ?_, mem_ptMu⟩
  · simp [mCE, matC, CPt.Mem, errLam, S, h0]; norm_num
  · simp [mCE, matC, CPt.Mem, errLam, S, h0]; norm_num

lemma mem_mCiE : mCiE.Mem (gC⁻¹.1.1) := by
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  have hinv : gC⁻¹.1.1 = !![muC, 0; 0, lamC] := by
    have hc : gC.1.1 = matC := by simp [gC, q7ElemOfR0, r0ToSL2, r0ToMat, r0C]
    change (gC.1)⁻¹.1 = !![muC, 0; 0, lamC]
    rw [sl2_inv_coe, hc]; ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
  rw [hinv]
  refine ⟨by decide, mem_ptMu, ?_, ?_, mem_ptLam⟩
  · simp [mCiE, CPt.Mem, errLam, S, h0]; norm_num
  · simp [mCiE, CPt.Mem, errLam, S, h0]; norm_num

/-- Exact enclosure of `SL(2, ℂ)` inverse `A⁻¹` (and of `balMat A⁻¹ r`). -/
def mInvE (Me : MPtE) : MPtE :=
  (⟨Me.1.m11, cNeg Me.1.m01, cNeg Me.1.m10, Me.1.m00⟩, Me.2)

lemma mInvE_sound {Me : MPtE} {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Me.Mem A) :
    (mInvE Me).Mem !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  refine ⟨hA.1, hA.2.2.2.2, ?_, ?_, hA.2.1⟩
  · rw [cpt_mem_iff]; simp only [mInvE, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, cNeg_toC]
    rw [show -A 0 1 - -Me.1.m01.toC = -(A 0 1 - Me.1.m01.toC) by ring, norm_neg]
    exact hA.2.2.1
  · rw [cpt_mem_iff]; simp only [mInvE, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, cNeg_toC]
    rw [show -A 1 0 - -Me.1.m10.toC = -(A 1 0 - Me.1.m10.toC) by ring, norm_neg]
    exact hA.2.2.2.1

/-- Balanced scaling `mScaleE Me rMid irMid` enclosing `balMat A (rMid / S)` using `cAbsOct`. -/
def mScaleE (Me : MPtE) (rMid irMid : ℤ) : MPtE :=
  let M := Me.1; let e := Me.2
  let m01 : CPt := ⟨divFloor (M.m01.re * rMid), divFloor (M.m01.im * rMid)⟩
  let m10 : CPt := ⟨divFloor (M.m10.re * irMid), divFloor (M.m10.im * irMid)⟩
  let e01 := divCeil (e * rMid) + 2
  let e10 := divCeil (e * (irMid + 1)) + divCeil (cAbsOct M.m10) + 2
  (⟨M.m00, m01, m10, M.m11⟩, max e (max e01 e10))

lemma scale_cpt_err (p : CPt) (k : ℤ) :
    ‖(((k : ℝ) / (S : ℝ) : ℝ) : ℂ) * p.toC -
      (⟨divFloor (p.re * k), divFloor (p.im * k)⟩ : CPt).toC‖ ≤ (2 : ℝ) / (S : ℝ) := by
  have hre : ((((k : ℝ) / (S : ℝ) : ℝ) : ℂ) * p.toC -
      (⟨divFloor (p.re * k), divFloor (p.im * k)⟩ : CPt).toC).re =
      (((p.re * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.re * k) : ℝ)) / (S : ℝ) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, CPt.toC]
    push_cast; field_simp [sPos.ne']
  have him : ((((k : ℝ) / (S : ℝ) : ℝ) : ℂ) * p.toC -
      (⟨divFloor (p.re * k), divFloor (p.im * k)⟩ : CPt).toC).im =
      (((p.im * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.im * k) : ℝ)) / (S : ℝ) := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, CPt.toC]
    push_cast; field_simp [sPos.ne']
  have h1 : 0 ≤ ((p.re * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.re * k) : ℝ) := by
    linarith [divFloor_le (p.re * k)]
  have h2 : ((p.re * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.re * k) : ℝ) ≤ 1 := by
    linarith [lt_divFloor_add_one (p.re * k)]
  have h3 : 0 ≤ ((p.im * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.im * k) : ℝ) := by
    linarith [divFloor_le (p.im * k)]
  have h4 : ((p.im * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.im * k) : ℝ) ≤ 1 := by
    linarith [lt_divFloor_add_one (p.im * k)]
  have hsq : ‖(((k : ℝ) / (S : ℝ) : ℝ) : ℂ) * p.toC -
      (⟨divFloor (p.re * k), divFloor (p.im * k)⟩ : CPt).toC‖ ^ 2 ≤ ((2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, div_pow]
    have hr2 : ((((p.re * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.re * k) : ℝ)) / (S : ℝ)) ^ 2 ≤
        1 / (S : ℝ) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hi2 : ((((p.im * k : ℤ) : ℝ) / (S : ℝ) - (divFloor (p.im * k) : ℝ)) / (S : ℝ)) ^ 2 ≤
        1 / (S : ℝ) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h4s : (1 : ℝ) / (S : ℝ) ^ 2 + 1 / (S : ℝ) ^ 2 ≤ 2 ^ 2 / (S : ℝ) ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    nlinarith
  have hnn : (0 : ℝ) ≤ (2 : ℝ) / (S : ℝ) := div_nonneg (by norm_num) sPos.le
  nlinarith [norm_nonneg ((((k : ℝ) / (S : ℝ) : ℝ) : ℂ) * p.toC -
    (⟨divFloor (p.re * k), divFloor (p.im * k)⟩ : CPt).toC)]

lemma mScaleE_sound {Me : MPtE} {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Me.Mem A)
    {rMid irMid : ℤ} (hr : 0 < rMid) (hir : irMid = divFloorBy (S * S) rMid) :
    (mScaleE Me rMid irMid).Mem (balMat A ((rMid : ℝ) / (S : ℝ))) := by
  set M := Me.1; set e := Me.2
  set e01 := divCeil (e * rMid) + 2
  set e10 := divCeil (e * (irMid + 1)) + divCeil (cAbsOct M.m10) + 2
  set ef := max e (max e01 e10)
  have he_le : e ≤ ef := le_max_left _ _
  have he01_le : e01 ≤ ef := le_trans (le_max_left _ _) (le_max_right _ _)
  have he10_le : e10 ≤ ef := le_trans (le_max_right _ _) (le_max_right _ _)
  have hrm_pos : (0 : ℝ) < (rMid : ℝ) := by exact_mod_cast hr
  set rR : ℝ := (rMid : ℝ) / (S : ℝ)
  set irR : ℝ := (irMid : ℝ) / (S : ℝ)
  have hrR_pos : 0 < rR := div_pos hrm_pos sPos
  refine ⟨le_trans hA.1 he_le, ?_, ?_, ?_, ?_⟩
  · exact le_trans hA.2.1 (div_le_div_of_nonneg_right (by exact_mod_cast he_le) sPos.le)
  · rw [cpt_mem_iff]
    simp only [mScaleE, balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    set q01 : CPt := ⟨divFloor (M.m01.re * rMid), divFloor (M.m01.im * rMid)⟩
    have htri : ‖(rR : ℂ) * A 0 1 - q01.toC‖ ≤
        ‖(rR : ℂ) * (A 0 1 - M.m01.toC)‖ + ‖(rR : ℂ) * M.m01.toC - q01.toC‖ := by
      have : (rR : ℂ) * A 0 1 - q01.toC =
          (rR : ℂ) * (A 0 1 - M.m01.toC) + ((rR : ℂ) * M.m01.toC - q01.toC) := by ring
      rw [this]; exact norm_add_le _ _
    have h1 : ‖(rR : ℂ) * (A 0 1 - M.m01.toC)‖ ≤ (divCeil (e * rMid) : ℝ) / (S : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrR_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hA.2.2.1 hrR_pos.le
      have hceil := le_divCeil (e * rMid)
      have hrew : rR * ((e : ℝ) / (S : ℝ)) =
          (((e * rMid : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by dsimp only [rR]; push_cast; ring
      rw [hrew] at hmul
      exact le_trans hmul (div_le_div_of_nonneg_right hceil sPos.le)
    have h2 : ‖(rR : ℂ) * M.m01.toC - q01.toC‖ ≤ (2 : ℝ) / (S : ℝ) :=
      scale_cpt_err M.m01 rMid
    have h3 : (divCeil (e * rMid) : ℝ) / (S : ℝ) + (2 : ℝ) / (S : ℝ) = (e01 : ℝ) / (S : ℝ) := by
      dsimp only [e01]; push_cast; ring
    have h4 : (e01 : ℝ) / (S : ℝ) ≤ (ef : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast he01_le) sPos.le
    change ‖(rR : ℂ) * A 0 1 - q01.toC‖ ≤ (ef : ℝ) / (S : ℝ)
    linarith
  · rw [cpt_mem_iff]
    simp only [mScaleE, balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    set q10 : CPt := ⟨divFloor (M.m10.re * irMid), divFloor (M.m10.im * irMid)⟩
    have hinv_lo : irR ≤ rR⁻¹ := by
      dsimp only [rR, irR]; rw [hir, inv_div]
      have h1 := divFloorBy_le (a := S * S) hr
      have : (divFloorBy (S * S) rMid : ℝ) * (rMid : ℝ) ≤ (S : ℝ) * (S : ℝ) := by
        simpa [Int.cast_mul] using h1
      rw [div_le_div_iff₀ sPos hrm_pos]; linarith
    have hinv_hi : rR⁻¹ ≤ ((irMid : ℝ) + 1) / (S : ℝ) := by
      dsimp only [rR]; rw [hir, inv_div]
      have h1 := lt_divFloorBy_add_one (a := S * S) hr
      have : (S : ℝ) * (S : ℝ) < ((divFloorBy (S * S) rMid : ℝ) + 1) * (rMid : ℝ) := by
        simpa [Int.cast_mul] using h1
      rw [div_le_div_iff₀ hrm_pos sPos]; linarith
    have hdiff_le : |rR⁻¹ - irR| ≤ 1 / (S : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [show ((irMid : ℝ) + 1) / (S : ℝ) = irR + 1 / (S : ℝ) by
        dsimp only [irR]; ring]
    have htri : ‖((rR⁻¹ : ℝ) : ℂ) * A 1 0 - q10.toC‖ ≤
        ‖((rR⁻¹ : ℝ) : ℂ) * (A 1 0 - M.m10.toC)‖ +
        ‖((rR⁻¹ - irR : ℝ) : ℂ) * M.m10.toC‖ +
        ‖(irR : ℂ) * M.m10.toC - q10.toC‖ := by
      have hsplit : ((rR⁻¹ : ℝ) : ℂ) * A 1 0 - q10.toC =
          ((rR⁻¹ : ℝ) : ℂ) * (A 1 0 - M.m10.toC) +
          (((rR⁻¹ - irR : ℝ) : ℂ) * M.m10.toC + ((irR : ℂ) * M.m10.toC - q10.toC)) := by
        push_cast; ring
      rw [hsplit]
      have t1 := norm_add_le (((rR⁻¹ : ℝ) : ℂ) * (A 1 0 - M.m10.toC))
        (((rR⁻¹ - irR : ℝ) : ℂ) * M.m10.toC + ((irR : ℂ) * M.m10.toC - q10.toC))
      have t2 := norm_add_le (((rR⁻¹ - irR : ℝ) : ℂ) * M.m10.toC)
        ((irR : ℂ) * M.m10.toC - q10.toC)
      linarith
    have h1 : ‖((rR⁻¹ : ℝ) : ℂ) * (A 1 0 - M.m10.toC)‖ ≤
        (divCeil (e * (irMid + 1)) : ℝ) / (S : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrR_pos.le)]
      have hmul1 := mul_le_mul_of_nonneg_left hA.2.2.2.1 (inv_nonneg.mpr hrR_pos.le)
      have he_nn : (0 : ℝ) ≤ (e : ℝ) / (S : ℝ) :=
        div_nonneg (by exact_mod_cast hA.1) sPos.le
      have hmul2 := mul_le_mul_of_nonneg_right hinv_hi he_nn
      have hrew : ((irMid : ℝ) + 1) / (S : ℝ) * ((e : ℝ) / (S : ℝ)) =
          (((e * (irMid + 1) : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      rw [hrew] at hmul2
      exact le_trans hmul1 (le_trans hmul2 (div_le_div_of_nonneg_right
        (le_divCeil (e * (irMid + 1))) sPos.le))
    have h2 : ‖((rR⁻¹ - irR : ℝ) : ℂ) * M.m10.toC‖ ≤
        (divCeil (cAbsOct M.m10) : ℝ) / (S : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hmul := mul_le_mul hdiff_le (le_cAbsOct M.m10) (norm_nonneg _)
        (div_nonneg (by norm_num) sPos.le)
      have hrew : 1 / (S : ℝ) * ((cAbsOct M.m10 : ℝ) / (S : ℝ)) =
          ((cAbsOct M.m10 : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      rw [hrew] at hmul
      exact le_trans hmul (div_le_div_of_nonneg_right (le_divCeil (cAbsOct M.m10)) sPos.le)
    have h3 : ‖(irR : ℂ) * M.m10.toC - q10.toC‖ ≤ (2 : ℝ) / (S : ℝ) :=
      scale_cpt_err M.m10 irMid
    have h4 : (divCeil (e * (irMid + 1)) : ℝ) / (S : ℝ) +
        (divCeil (cAbsOct M.m10) : ℝ) / (S : ℝ) + (2 : ℝ) / (S : ℝ) = (e10 : ℝ) / (S : ℝ) := by
      dsimp only [e10]; push_cast; ring
    have h5 : (e10 : ℝ) / (S : ℝ) ≤ (ef : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast he10_le) sPos.le
    change ‖((rR : ℂ)⁻¹) * A 1 0 - q10.toC‖ ≤ (ef : ℝ) / (S : ℝ)
    rw [← Complex.ofReal_inv]
    linarith
  · exact le_trans hA.2.2.2.2 (div_le_div_of_nonneg_right (by exact_mod_cast he_le) sPos.le)

/-- Zero-`isqrt` matrix product `mMulE Ae Be` enclosing `A * B`. -/
def mMulE (Ae Be : MPtE) : MPtE :=
  let A := Ae.1; let eA := Ae.2; let B := Be.1; let eB := Be.2
  let c00 := cAdd (cMulApprox A.m00 B.m00) (cMulApprox A.m01 B.m10)
  let c01 := cAdd (cMulApprox A.m00 B.m01) (cMulApprox A.m01 B.m11)
  let c10 := cAdd (cMulApprox A.m10 B.m00) (cMulApprox A.m11 B.m10)
  let c11 := cAdd (cMulApprox A.m10 B.m01) (cMulApprox A.m11 B.m11)
  let rA := max (cAbsOct A.m00 + cAbsOct A.m01) (cAbsOct A.m10 + cAbsOct A.m11)
  let cB := max (cAbsOct B.m00 + cAbsOct B.m10) (cAbsOct B.m01 + cAbsOct B.m11)
  let eC := divCeil (rA * eB + cB * eA + 2 * eA * eB) + 4
  (⟨c00, c01, c10, c11⟩, eC)

private lemma mul_entry_err {a1 a2 b1 b2 : ℂ} {p1 p2 q1 q2 : CPt} {eA eB rA cB : ℤ}
    (heA : 0 ≤ eA) (heB : 0 ≤ eB)
    (ha1 : p1.Mem eA a1) (ha2 : p2.Mem eA a2) (hb1 : q1.Mem eB b1) (hb2 : q2.Mem eB b2)
    (hrA : cAbsOct p1 + cAbsOct p2 ≤ rA) (hcB : cAbsOct q1 + cAbsOct q2 ≤ cB) :
    (cAdd (cMulApprox p1 q1) (cMulApprox p2 q2)).Mem
      (divCeil (rA * eB + cB * eA + 2 * eA * eB) + 4) (a1 * b1 + a2 * b2) := by
  rw [cpt_mem_iff, cAdd_toC]
  have hterm : ∀ {a b : ℂ} {p q : CPt}, p.Mem eA a → q.Mem eB b →
      ‖a * b - (cMulApprox p q).toC‖ ≤
        ((cAbsOct p : ℝ) * (eB : ℝ) + (cAbsOct q : ℝ) * (eA : ℝ) + (eA : ℝ) * (eB : ℝ)) /
          (S : ℝ) ^ 2 + (3 / 2 : ℝ) / (S : ℝ) := by
    intro a b p q ha hb
    rw [cpt_mem_iff] at ha hb
    have hsp : a * b - (cMulApprox p q).toC =
        (p.toC * (b - q.toC) + (a - p.toC) * q.toC) +
        ((a - p.toC) * (b - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC)) := by ring
    rw [hsp]
    have htri : ‖(p.toC * (b - q.toC) + (a - p.toC) * q.toC) +
        ((a - p.toC) * (b - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC))‖ ≤
        ‖p.toC * (b - q.toC)‖ + ‖(a - p.toC) * q.toC‖ +
        ‖(a - p.toC) * (b - q.toC)‖ + ‖p.toC * q.toC - (cMulApprox p q).toC‖ := by
      have t1 := norm_add_le (p.toC * (b - q.toC) + (a - p.toC) * q.toC)
        ((a - p.toC) * (b - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC))
      have t2 := norm_add_le (p.toC * (b - q.toC)) ((a - p.toC) * q.toC)
      have t3 := norm_add_le ((a - p.toC) * (b - q.toC)) (p.toC * q.toC - (cMulApprox p q).toC)
      linarith
    have h1 : ‖p.toC * (b - q.toC)‖ ≤ (cAbsOct p : ℝ) * (eB : ℝ) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      have := mul_le_mul (le_cAbsOct p) hb (norm_nonneg _)
        (div_nonneg (by exact_mod_cast cAbsOct_nonneg p) sPos.le)
      linarith [show (cAbsOct p : ℝ) / (S : ℝ) * ((eB : ℝ) / (S : ℝ)) =
        (cAbsOct p : ℝ) * (eB : ℝ) / (S : ℝ) ^ 2 by ring]
    have h2 : ‖(a - p.toC) * q.toC‖ ≤ (cAbsOct q : ℝ) * (eA : ℝ) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      have := mul_le_mul ha (le_cAbsOct q) (norm_nonneg _)
        (div_nonneg (by exact_mod_cast heA) sPos.le)
      linarith [show (eA : ℝ) / (S : ℝ) * ((cAbsOct q : ℝ) / (S : ℝ)) =
        (cAbsOct q : ℝ) * (eA : ℝ) / (S : ℝ) ^ 2 by ring]
    have h3 : ‖(a - p.toC) * (b - q.toC)‖ ≤ (eA : ℝ) * (eB : ℝ) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      have := mul_le_mul ha hb (norm_nonneg _)
        (div_nonneg (by exact_mod_cast heA) sPos.le)
      linarith [show (eA : ℝ) / (S : ℝ) * ((eB : ℝ) / (S : ℝ)) =
        (eA : ℝ) * (eB : ℝ) / (S : ℝ) ^ 2 by ring]
    have h4 := cMulApprox_err p q
    have hadd : (cAbsOct p : ℝ) * (eB : ℝ) / (S : ℝ) ^ 2 +
        (cAbsOct q : ℝ) * (eA : ℝ) / (S : ℝ) ^ 2 +
        (eA : ℝ) * (eB : ℝ) / (S : ℝ) ^ 2 =
        ((cAbsOct p : ℝ) * (eB : ℝ) + (cAbsOct q : ℝ) * (eA : ℝ) + (eA : ℝ) * (eB : ℝ)) /
          (S : ℝ) ^ 2 := by ring
    linarith
  have ht1 := hterm ha1 hb1
  have ht2 := hterm ha2 hb2
  have hsp : (a1 * b1 + a2 * b2) - ((cMulApprox p1 q1).toC + (cMulApprox p2 q2).toC) =
      (a1 * b1 - (cMulApprox p1 q1).toC) + (a2 * b2 - (cMulApprox p2 q2).toC) := by ring
  rw [hsp]
  have hsum := le_trans (norm_add_le _ _) (add_le_add ht1 ht2)
  have hrAr : (cAbsOct p1 : ℝ) + (cAbsOct p2 : ℝ) ≤ (rA : ℝ) := by exact_mod_cast hrA
  have hcBr : (cAbsOct q1 : ℝ) + (cAbsOct q2 : ℝ) ≤ (cB : ℝ) := by exact_mod_cast hcB
  have heAr : (0 : ℝ) ≤ (eA : ℝ) := by exact_mod_cast heA
  have heBr : (0 : ℝ) ≤ (eB : ℝ) := by exact_mod_cast heB
  have hnum : ((cAbsOct p1 : ℝ) * (eB : ℝ) + (cAbsOct q1 : ℝ) * (eA : ℝ) + (eA : ℝ) * (eB : ℝ)) +
      ((cAbsOct p2 : ℝ) * (eB : ℝ) + (cAbsOct q2 : ℝ) * (eA : ℝ) + (eA : ℝ) * (eB : ℝ)) ≤
      ((rA * eB + cB * eA + 2 * eA * eB : ℤ) : ℝ) := by
    push_cast; nlinarith
  have hdiv : (((cAbsOct p1 : ℝ) * (eB : ℝ) + (cAbsOct q1 : ℝ) * (eA : ℝ) + (eA : ℝ) * (eB : ℝ)) /
      (S : ℝ) ^ 2 +
      ((cAbsOct p2 : ℝ) * (eB : ℝ) + (cAbsOct q2 : ℝ) * (eA : ℝ) + (eA : ℝ) * (eB : ℝ)) /
      (S : ℝ) ^ 2) ≤ (divCeil (rA * eB + cB * eA + 2 * eA * eB) : ℝ) / (S : ℝ) := by
    rw [← add_div]
    have h1 := div_le_div_of_nonneg_right hnum (sq_nonneg (S : ℝ))
    have h2 : ((rA * eB + cB * eA + 2 * eA * eB : ℤ) : ℝ) / (S : ℝ) ^ 2 =
        (((rA * eB + cB * eA + 2 * eA * eB : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
    rw [h2] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
  have h4 : (3 / 2 : ℝ) / (S : ℝ) + (3 / 2 : ℝ) / (S : ℝ) ≤ (4 : ℝ) / (S : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) sPos.le
  have hcast : ((divCeil (rA * eB + cB * eA + 2 * eA * eB) + 4 : ℤ) : ℝ) / (S : ℝ) =
      (divCeil (rA * eB + cB * eA + 2 * eA * eB) : ℝ) / (S : ℝ) + (4 : ℝ) / (S : ℝ) := by
    push_cast; ring
  linarith

lemma mMulE_sound {Ae Be : MPtE} {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Ae.Mem A) (hB : Be.Mem B) :
    (mMulE Ae Be).Mem (A * B) := by
  have heC_nn : 0 ≤ (mMulE Ae Be).2 := by
    dsimp only [mMulE]
    set rA := max (cAbsOct Ae.1.m00 + cAbsOct Ae.1.m01) (cAbsOct Ae.1.m10 + cAbsOct Ae.1.m11)
    set cB := max (cAbsOct Be.1.m00 + cAbsOct Be.1.m10) (cAbsOct Be.1.m01 + cAbsOct Be.1.m11)
    have h1 : 0 ≤ rA :=
      le_trans (add_nonneg (cAbsOct_nonneg _) (cAbsOct_nonneg _)) (le_max_left _ _)
    have h2 : 0 ≤ cB :=
      le_trans (add_nonneg (cAbsOct_nonneg _) (cAbsOct_nonneg _)) (le_max_left _ _)
    have h3 : 0 ≤ rA * Be.2 + cB * Ae.2 + 2 * Ae.2 * Be.2 := by nlinarith [hA.1, hB.1]
    have h4 := le_divCeil (rA * Be.2 + cB * Ae.2 + 2 * Ae.2 * Be.2)
    have h3r : (0 : ℝ) ≤ ((rA * Be.2 + cB * Ae.2 + 2 * Ae.2 * Be.2 : ℤ) : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast h3) sPos.le
    have h5 : (0 : ℝ) ≤ (divCeil (rA * Be.2 + cB * Ae.2 + 2 * Ae.2 * Be.2) : ℝ) :=
      le_trans h3r h4
    have h6 : (0 : ℤ) ≤ divCeil (rA * Be.2 + cB * Ae.2 + 2 * Ae.2 * Be.2) := by exact_mod_cast h5
    omega
  refine ⟨heC_nn, ?_, ?_, ?_, ?_⟩
  · simpa [mMulE, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_entry_err hA.1 hB.1 hA.2.1 hA.2.2.1 hB.2.1 hB.2.2.2.1
        (le_max_left _ _) (le_max_left _ _)
  · simpa [mMulE, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_entry_err hA.1 hB.1 hA.2.1 hA.2.2.1 hB.2.2.1 hB.2.2.2.2
        (le_max_left _ _) (le_max_right _ _)
  · simpa [mMulE, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_entry_err hA.1 hB.1 hA.2.2.2.1 hA.2.2.2.2 hB.2.1 hB.2.2.2.1
        (le_max_right _ _) (le_max_left _ _)
  · simpa [mMulE, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_entry_err hA.1 hB.1 hA.2.2.2.1 hA.2.2.2.2 hB.2.2.1 hB.2.2.2.2
        (le_max_right _ _) (le_max_right _ _)

/-! ### Pairing functional `Φ_K(w, t_b, u_b)` and zero-`isqrt` `phiKills` / `phiLo` -/

/-- Exact pairing functional `Φ_K(w, t_b, u_b) = K₀₀ - K₁₁ w + K₀₁ t_b - K₁₀ u_b`. -/
noncomputable def phiExact (K : Matrix (Fin 2) (Fin 2) ℂ) (w tb ub : ℂ) : ℂ :=
  K 0 0 - K 1 1 * w + K 0 1 * tb - K 1 0 * ub

lemma sl2Wedge_bal_eq_phiExact (K : Matrix (Fin 2) (Fin 2) ℂ) {r : ℝ} (hr : r ≠ 0)
    (w t : ℂ) (ht : t ≠ 0) :
    sl2Wedge (K 0 0 * 1 + K 0 1 * t, K 1 0 * 1 + K 1 1 * t) (w / t, 1) =
      phiExact (balMat K r) w (t / (r : ℂ)) ((r : ℂ) * (w / t)) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [sl2Wedge, phiExact, balMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [ht, hrc]; ring

/-- Point approximation of `phiExact`. -/
def phiVal (K : MPt) (w0 t0 u0 : CPt) : CPt :=
  cSub (cAdd (cSub K.m00 (cMulApprox K.m11 w0)) (cMulApprox K.m01 t0)) (cMulApprox K.m10 u0)

/-- Zero-`isqrt` certified error bound for `phiVal` over a box. -/
def phiErr (Ke : MPtE) (radW radT radU w0Hi t0Hi u0Hi : ℤ) : ℤ :=
  6 + divCeil (Ke.2 * (S + w0Hi + t0Hi + u0Hi + radW + radT + radU)) +
  divCeil (cAbsOct Ke.1.m11 * radW + cAbsOct Ke.1.m01 * radT + cAbsOct Ke.1.m10 * radU)

/-- Zero-`isqrt` certified check that `‖phiExact K w tb ub‖ > dHi / S`. -/
def phiKills (Ke : MPtE) (w0 t0 u0 : CPt) (radW radT radU w0Hi t0Hi u0Hi dHi : ℤ) : Bool :=
  let v := phiVal Ke.1 w0 t0 u0
  let rhs := dHi + phiErr Ke radW radT radU w0Hi t0Hi u0Hi
  decide (0 ≤ rhs ∧ v.re * v.re + v.im * v.im > rhs * rhs)

/-- Certified lower bound on `‖phiExact K w tb ub‖ * S`. -/
def phiLo (Ke : MPtE) (w0 t0 u0 : CPt) (radW radT radU w0Hi t0Hi u0Hi : ℤ) : ℤ :=
  cAbsFloor (phiVal Ke.1 w0 t0 u0) - phiErr Ke radW radT radU w0Hi t0Hi u0Hi

lemma phiExact_sub_phiVal_le {Ke : MPtE} {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Ke.Mem K)
    {w0 t0 u0 : CPt} {w tb ub : ℂ} {radW radT radU w0Hi t0Hi u0Hi : ℤ}
    (hw : w0.Mem radW w) (ht : t0.Mem radT tb) (hu : u0.Mem radU ub)
    (hrw : 0 ≤ radW) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ))
    (ht0 : ‖t0.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ))
    (hu0 : ‖u0.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ)) :
    ‖phiExact K w tb ub - (phiVal Ke.1 w0 t0 u0).toC‖ ≤
      (phiErr Ke radW radT radU w0Hi t0Hi u0Hi : ℝ) / (S : ℝ) := by
  have hterm : ∀ {a x : ℂ} {p q : CPt} {rad qHi : ℤ},
      p.Mem Ke.2 a → q.Mem rad x → 0 ≤ rad → ‖q.toC‖ ≤ (qHi : ℝ) / (S : ℝ) →
      ‖a * x - (cMulApprox p q).toC‖ ≤
        ((Ke.2 : ℝ) * ((qHi : ℝ) + (rad : ℝ)) + (cAbsOct p : ℝ) * (rad : ℝ)) / (S : ℝ) ^ 2 +
          (3 / 2 : ℝ) / (S : ℝ) := by
    intro a x p q rad qHi ha hx hrad hqHi
    rw [cpt_mem_iff] at ha hx
    have hx_le : ‖x‖ ≤ ((qHi : ℝ) + (rad : ℝ)) / (S : ℝ) := by
      have h1 : ‖x‖ ≤ ‖q.toC‖ + ‖x - q.toC‖ := by
        simpa [add_sub_cancel] using norm_add_le q.toC (x - q.toC)
      linarith [show ((qHi : ℝ) + (rad : ℝ)) / (S : ℝ) =
        (qHi : ℝ) / (S : ℝ) + (rad : ℝ) / (S : ℝ) by ring]
    have hsp : a * x - (cMulApprox p q).toC =
        (a - p.toC) * x + (p.toC * (x - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC)) := by
      ring
    rw [hsp]
    have htri : ‖(a - p.toC) * x +
        (p.toC * (x - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC))‖ ≤
        ‖(a - p.toC) * x‖ + ‖p.toC * (x - q.toC)‖ + ‖p.toC * q.toC - (cMulApprox p q).toC‖ := by
      have t1 := norm_add_le ((a - p.toC) * x)
        (p.toC * (x - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC))
      have t2 := norm_add_le (p.toC * (x - q.toC)) (p.toC * q.toC - (cMulApprox p q).toC)
      linarith
    have h1 : ‖(a - p.toC) * x‖ ≤ (Ke.2 : ℝ) * ((qHi : ℝ) + (rad : ℝ)) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      have := mul_le_mul ha hx_le (norm_nonneg _)
        (div_nonneg (by exact_mod_cast hK.1) sPos.le)
      linarith [show (Ke.2 : ℝ) / (S : ℝ) * (((qHi : ℝ) + (rad : ℝ)) / (S : ℝ)) =
        (Ke.2 : ℝ) * ((qHi : ℝ) + (rad : ℝ)) / (S : ℝ) ^ 2 by ring]
    have h2 : ‖p.toC * (x - q.toC)‖ ≤ (cAbsOct p : ℝ) * (rad : ℝ) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      have := mul_le_mul (le_cAbsOct p) hx (norm_nonneg _)
        (div_nonneg (by exact_mod_cast cAbsOct_nonneg p) sPos.le)
      linarith [show (cAbsOct p : ℝ) / (S : ℝ) * ((rad : ℝ) / (S : ℝ)) =
        (cAbsOct p : ℝ) * (rad : ℝ) / (S : ℝ) ^ 2 by ring]
    have h3 := cMulApprox_err p q
    have hadd : (Ke.2 : ℝ) * ((qHi : ℝ) + (rad : ℝ)) / (S : ℝ) ^ 2 +
        (cAbsOct p : ℝ) * (rad : ℝ) / (S : ℝ) ^ 2 =
        ((Ke.2 : ℝ) * ((qHi : ℝ) + (rad : ℝ)) + (cAbsOct p : ℝ) * (rad : ℝ)) / (S : ℝ) ^ 2 := by
      ring
    linarith
  have h11 := hterm hK.2.2.2.2 hw hrw hw0
  have h01 := hterm hK.2.2.1 ht hrt ht0
  have h10 := hterm hK.2.2.2.1 hu hru hu0
  have h00 : ‖K 0 0 - Ke.1.m00.toC‖ ≤ (Ke.2 : ℝ) * (S : ℝ) / (S : ℝ) ^ 2 := by
    have hrew : (Ke.2 : ℝ) * (S : ℝ) / (S : ℝ) ^ 2 = (Ke.2 : ℝ) / (S : ℝ) := by
      field_simp [sPos.ne']
    rw [hrew]; exact hK.2.1
  have hsp : phiExact K w tb ub - (phiVal Ke.1 w0 t0 u0).toC =
      ((K 0 0 - Ke.1.m00.toC) - (K 1 1 * w - (cMulApprox Ke.1.m11 w0).toC)) +
      ((K 0 1 * tb - (cMulApprox Ke.1.m01 t0).toC) -
        (K 1 0 * ub - (cMulApprox Ke.1.m10 u0).toC)) := by
    simp only [phiExact, phiVal, cSub_toC, cAdd_toC]; ring
  rw [hsp]
  have htri : ‖((K 0 0 - Ke.1.m00.toC) - (K 1 1 * w - (cMulApprox Ke.1.m11 w0).toC)) +
      ((K 0 1 * tb - (cMulApprox Ke.1.m01 t0).toC) -
        (K 1 0 * ub - (cMulApprox Ke.1.m10 u0).toC))‖ ≤
      ‖K 0 0 - Ke.1.m00.toC‖ + ‖K 1 1 * w - (cMulApprox Ke.1.m11 w0).toC‖ +
      ‖K 0 1 * tb - (cMulApprox Ke.1.m01 t0).toC‖ +
      ‖K 1 0 * ub - (cMulApprox Ke.1.m10 u0).toC‖ := by
    have t1 := norm_add_le
      ((K 0 0 - Ke.1.m00.toC) - (K 1 1 * w - (cMulApprox Ke.1.m11 w0).toC))
      ((K 0 1 * tb - (cMulApprox Ke.1.m01 t0).toC) - (K 1 0 * ub - (cMulApprox Ke.1.m10 u0).toC))
    have t2 := norm_sub_le (K 0 0 - Ke.1.m00.toC) (K 1 1 * w - (cMulApprox Ke.1.m11 w0).toC)
    have t3 := norm_sub_le (K 0 1 * tb - (cMulApprox Ke.1.m01 t0).toC)
      (K 1 0 * ub - (cMulApprox Ke.1.m10 u0).toC)
    linarith
  have hc1 := div_le_div_of_nonneg_right
    (le_divCeil (Ke.2 * (S + w0Hi + t0Hi + u0Hi + radW + radT + radU))) sPos.le
  have hc2 := div_le_div_of_nonneg_right
    (le_divCeil (cAbsOct Ke.1.m11 * radW + cAbsOct Ke.1.m01 * radT + cAbsOct Ke.1.m10 * radU))
    sPos.le
  have hrew1 : ((Ke.2 * (S + w0Hi + t0Hi + u0Hi + radW + radT + radU) : ℤ) : ℝ) / (S : ℝ) /
      (S : ℝ) = ((Ke.2 : ℝ) * (S : ℝ) + (Ke.2 : ℝ) * ((w0Hi : ℝ) + (radW : ℝ)) +
        (Ke.2 : ℝ) * ((t0Hi : ℝ) + (radT : ℝ)) + (Ke.2 : ℝ) * ((u0Hi : ℝ) + (radU : ℝ))) /
        (S : ℝ) ^ 2 := by push_cast; ring
  have hrew2 : ((cAbsOct Ke.1.m11 * radW + cAbsOct Ke.1.m01 * radT +
      cAbsOct Ke.1.m10 * radU : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
      ((cAbsOct Ke.1.m11 : ℝ) * (radW : ℝ) + (cAbsOct Ke.1.m01 : ℝ) * (radT : ℝ) +
        (cAbsOct Ke.1.m10 : ℝ) * (radU : ℝ)) / (S : ℝ) ^ 2 := by push_cast; ring
  have h6 : (3 / 2 : ℝ) / (S : ℝ) + (3 / 2 : ℝ) / (S : ℝ) + (3 / 2 : ℝ) / (S : ℝ) ≤
      (6 : ℝ) / (S : ℝ) := by
    have : (3 / 2 : ℝ) / (S : ℝ) + (3 / 2 : ℝ) / (S : ℝ) + (3 / 2 : ℝ) / (S : ℝ) =
        (9 / 2 : ℝ) / (S : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) sPos.le
  have hsum_cast : (phiErr Ke radW radT radU w0Hi t0Hi u0Hi : ℝ) / (S : ℝ) =
      (6 : ℝ) / (S : ℝ) +
      (divCeil (Ke.2 * (S + w0Hi + t0Hi + u0Hi + radW + radT + radU)) : ℝ) / (S : ℝ) +
      (divCeil (cAbsOct Ke.1.m11 * radW + cAbsOct Ke.1.m01 * radT +
        cAbsOct Ke.1.m10 * radU) : ℝ) / (S : ℝ) := by
    unfold phiErr; push_cast; ring
  rw [hsum_cast]
  have halg : (Ke.2 : ℝ) * (S : ℝ) / (S : ℝ) ^ 2 +
      ((Ke.2 : ℝ) * ((w0Hi : ℝ) + (radW : ℝ)) + (cAbsOct Ke.1.m11 : ℝ) * (radW : ℝ)) /
        (S : ℝ) ^ 2 +
      ((Ke.2 : ℝ) * ((t0Hi : ℝ) + (radT : ℝ)) + (cAbsOct Ke.1.m01 : ℝ) * (radT : ℝ)) /
        (S : ℝ) ^ 2 +
      ((Ke.2 : ℝ) * ((u0Hi : ℝ) + (radU : ℝ)) + (cAbsOct Ke.1.m10 : ℝ) * (radU : ℝ)) /
        (S : ℝ) ^ 2 =
      ((Ke.2 : ℝ) * (S : ℝ) + (Ke.2 : ℝ) * ((w0Hi : ℝ) + (radW : ℝ)) +
        (Ke.2 : ℝ) * ((t0Hi : ℝ) + (radT : ℝ)) + (Ke.2 : ℝ) * ((u0Hi : ℝ) + (radU : ℝ))) /
        (S : ℝ) ^ 2 +
      ((cAbsOct Ke.1.m11 : ℝ) * (radW : ℝ) + (cAbsOct Ke.1.m01 : ℝ) * (radT : ℝ) +
        (cAbsOct Ke.1.m10 : ℝ) * (radU : ℝ)) / (S : ℝ) ^ 2 := by ring
  linarith

lemma phiLo_sound {Ke : MPtE} {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Ke.Mem K)
    {w0 t0 u0 : CPt} {w tb ub : ℂ} {radW radT radU w0Hi t0Hi u0Hi : ℤ}
    (hw : w0.Mem radW w) (ht : t0.Mem radT tb) (hu : u0.Mem radU ub)
    (hrw : 0 ≤ radW) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ))
    (ht0 : ‖t0.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ))
    (hu0 : ‖u0.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ)) :
    (phiLo Ke w0 t0 u0 radW radT radU w0Hi t0Hi u0Hi : ℝ) / (S : ℝ) ≤
      ‖phiExact K w tb ub‖ := by
  have herr := phiExact_sub_phiVal_le hK hw ht hu hrw hrt hru hw0 ht0 hu0
  have hrev : ‖(phiVal Ke.1 w0 t0 u0).toC‖ - ‖phiExact K w tb ub - (phiVal Ke.1 w0 t0 u0).toC‖ ≤
      ‖phiExact K w tb ub‖ := by
    have h1 := norm_add_le (phiExact K w tb ub) ((phiVal Ke.1 w0 t0 u0).toC - phiExact K w tb ub)
    have h2 : phiExact K w tb ub + ((phiVal Ke.1 w0 t0 u0).toC - phiExact K w tb ub) =
        (phiVal Ke.1 w0 t0 u0).toC := by ring
    rw [h2, norm_sub_rev] at h1; linarith
  have hfl := cAbsFloor_le (phiVal Ke.1 w0 t0 u0)
  unfold phiLo; push_cast; rw [sub_div]; linarith

lemma phiKills_sound {Ke : MPtE} {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Ke.Mem K)
    {w0 t0 u0 : CPt} {w tb ub : ℂ} {radW radT radU w0Hi t0Hi u0Hi dHi : ℤ}
    (hw : w0.Mem radW w) (ht : t0.Mem radT tb) (hu : u0.Mem radU ub)
    (hrw : 0 ≤ radW) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ))
    (ht0 : ‖t0.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ))
    (hu0 : ‖u0.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ))
    (hkill : phiKills Ke w0 t0 u0 radW radT radU w0Hi t0Hi u0Hi dHi = true) :
    (dHi : ℝ) / (S : ℝ) < ‖phiExact K w tb ub‖ := by
  unfold phiKills at hkill
  simp only [decide_eq_true_eq] at hkill
  rcases hkill with ⟨hrhs_nn, hgt⟩
  set v := phiVal Ke.1 w0 t0 u0
  set err := phiErr Ke radW radT radU w0Hi t0Hi u0Hi
  have hgt_r : ((dHi + err : ℤ) : ℝ) ^ 2 < ((v.re * v.re + v.im * v.im : ℤ) : ℝ) := by
    have : (dHi + err) * (dHi + err) < v.re * v.re + v.im * v.im := hgt
    rw [sq]; exact_mod_cast this
  have hv_sq : ‖v.toC‖ ^ 2 = ((v.re * v.re + v.im * v.im : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [CPt.toC]; push_cast; ring
  have hv_gt : ((dHi + err : ℤ) : ℝ) / (S : ℝ) < ‖v.toC‖ := by
    have hsq : (((dHi + err : ℤ) : ℝ) / (S : ℝ)) ^ 2 < ‖v.toC‖ ^ 2 := by
      rw [hv_sq, div_pow]
      exact div_lt_div_of_pos_right hgt_r (sq_pos_of_pos sPos)
    have hnn : (0 : ℝ) ≤ ((dHi + err : ℤ) : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hrhs_nn) sPos.le
    nlinarith [norm_nonneg v.toC]
  have herr := phiExact_sub_phiVal_le hK hw ht hu hrw hrt hru hw0 ht0 hu0
  have hrev : ‖v.toC‖ - ‖phiExact K w tb ub - v.toC‖ ≤ ‖phiExact K w tb ub‖ := by
    have h1 := norm_add_le (phiExact K w tb ub) (v.toC - phiExact K w tb ub)
    have h2 : phiExact K w tb ub + (v.toC - phiExact K w tb ub) = v.toC := by ring
    rw [h2, norm_sub_rev] at h1; linarith
  have hcast : ((dHi + err : ℤ) : ℝ) / (S : ℝ) = (dHi : ℝ) / (S : ℝ) + (err : ℝ) / (S : ℝ) := by
    push_cast; ring
  linarith

/-! ### Balanced vector norm and Hermitian inner product upper bounds -/

/-- Squared Euclidean norm `‖v₁‖² + ‖v₂‖²` on `ℂ × ℂ`. -/
noncomputable def vNormSq (v : ℂ × ℂ) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

/-- Euclidean norm `√(‖v₁‖² + ‖v₂‖²)` on `ℂ × ℂ`. -/
noncomputable def vNorm (v : ℂ × ℂ) : ℝ := Real.sqrt (vNormSq v)

/-- Hermitian inner product `u₁ conj(v₁) + u₂ conj(v₂)` on `ℂ × ℂ`. -/
noncomputable def vDot (u v : ℂ × ℂ) : ℂ :=
  u.1 * starRingEnd ℂ v.1 + u.2 * starRingEnd ℂ v.2

/-- Matrix-vector action `A * v` for any `2×2` complex matrix. -/
noncomputable def matAct (A : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

lemma vNorm_nonneg (v : ℂ × ℂ) : 0 ≤ vNorm v := Real.sqrt_nonneg _

lemma vNorm_sq (v : ℂ × ℂ) : vNorm v ^ 2 = vNormSq v :=
  Real.sq_sqrt (by unfold vNormSq; positivity)

lemma vNorm_add_le (u v : ℂ × ℂ) : vNorm (u.1 + v.1, u.2 + v.2) ≤ vNorm u + vNorm v := by
  have h1 : vNormSq (u.1 + v.1, u.2 + v.2) ≤ (vNorm u + vNorm v) ^ 2 := by
    unfold vNormSq
    have htri1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.1 v.1) 2
    have htri2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.2 v.2) 2
    have hcs : (‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖) ^ 2 ≤ vNormSq u * vNormSq v := by
      unfold vNormSq
      nlinarith [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]
    have hcs' : ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ ≤ vNorm u * vNorm v := by
      have hsq : (vNorm u * vNorm v) ^ 2 = vNormSq u * vNormSq v := by
        rw [mul_pow, vNorm_sq, vNorm_sq]
      nlinarith [mul_nonneg (vNorm_nonneg u) (vNorm_nonneg v),
        norm_nonneg u.1, norm_nonneg u.2, norm_nonneg v.1, norm_nonneg v.2]
    have hsq_u := vNorm_sq u; have hsq_v := vNorm_sq v
    unfold vNormSq at hsq_u hsq_v
    nlinarith
  have hnn : 0 ≤ vNorm u + vNorm v := add_nonneg (vNorm_nonneg u) (vNorm_nonneg v)
  nlinarith [vNorm_sq (u.1 + v.1, u.2 + v.2), vNorm_nonneg (u.1 + v.1, u.2 + v.2)]

lemma vDot_abs_le (u v : ℂ × ℂ) : ‖vDot u v‖ ≤ vNorm u * vNorm v := by
  have htri : ‖vDot u v‖ ≤ ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ := by
    unfold vDot
    have h1 := norm_add_le (u.1 * starRingEnd ℂ v.1) (u.2 * starRingEnd ℂ v.2)
    simpa [norm_mul, Complex.norm_conj] using h1
  have hcs : (‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖) ^ 2 ≤ (vNorm u * vNorm v) ^ 2 := by
    rw [mul_pow, vNorm_sq, vNorm_sq]; unfold vNormSq
    nlinarith [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]
  nlinarith [mul_nonneg (vNorm_nonneg u) (vNorm_nonneg v),
    norm_nonneg u.1, norm_nonneg u.2, norm_nonneg v.1, norm_nonneg v.2]

/-- Upper bound on `vNorm (matAct M (1, tb)) * S`. -/
def normMpHi (Me : MPtE) (t0 : CPt) (radT t0Hi : ℤ) : ℤ :=
  let M := Me.1; let e := Me.2
  let v0 := cAdd M.m00 (cMulApprox M.m01 t0)
  let v1 := cAdd M.m10 (cMulApprox M.m11 t0)
  let n0 := isqrtCeil (v0.re * v0.re + v0.im * v0.im + v1.re * v1.re + v1.im * v1.im)
  let c2 := isqrtCeil (M.m01.re * M.m01.re + M.m01.im * M.m01.im +
    M.m11.re * M.m11.re + M.m11.im * M.m11.im)
  let errM := divCeil (2 * e * (S + t0Hi + radT)) + 4
  n0 + divCeil (c2 * radT) + errM

/-- Upper bound on `vNorm (matAct M (ub, 1)) * S`. -/
def normMqHi (Me : MPtE) (u0 : CPt) (radU u0Hi : ℤ) : ℤ :=
  let M := Me.1; let e := Me.2
  let v0 := cAdd (cMulApprox M.m00 u0) M.m01
  let v1 := cAdd (cMulApprox M.m10 u0) M.m11
  let n0 := isqrtCeil (v0.re * v0.re + v0.im * v0.im + v1.re * v1.re + v1.im * v1.im)
  let c1 := isqrtCeil (M.m00.re * M.m00.re + M.m00.im * M.m00.im +
    M.m10.re * M.m10.re + M.m10.im * M.m10.im)
  let errM := divCeil (2 * e * (S + u0Hi + radU)) + 4
  n0 + divCeil (c1 * radU) + errM

/-- Upper bound on `‖vDot (matAct M (1, tb)) (matAct N (ub, 1))‖ * S`. -/
def dotMpNqHi (Me Ne : MPtE) (t0 u0 : CPt) (radT radU t0Hi u0Hi : ℤ) : ℤ :=
  let M := Me.1; let eM := Me.2; let N := Ne.1; let eN := Ne.2
  let v0 := cAdd M.m00 (cMulApprox M.m01 t0)
  let v1 := cAdd M.m10 (cMulApprox M.m11 t0)
  let w0 := cAdd (cMulApprox N.m00 u0) N.m01
  let w1 := cAdd (cMulApprox N.m10 u0) N.m11
  let d0 := cAdd (cMulApprox v0 (cConj w0)) (cMulApprox v1 (cConj w1))
  let dAbs := cAbsCeil d0 + 6
  let nv := isqrtCeil (v0.re * v0.re + v0.im * v0.im + v1.re * v1.re + v1.im * v1.im)
  let nw := isqrtCeil (w0.re * w0.re + w0.im * w0.im + w1.re * w1.re + w1.im * w1.im)
  let c2M := isqrtCeil (M.m01.re * M.m01.re + M.m01.im * M.m01.im +
    M.m11.re * M.m11.re + M.m11.im * M.m11.im)
  let c1N := isqrtCeil (N.m00.re * N.m00.re + N.m00.im * N.m00.im +
    N.m10.re * N.m10.re + N.m10.im * N.m10.im)
  let eV := divCeil (2 * eM * (S + t0Hi + radT)) + 4 + divCeil (c2M * radT)
  let eW := divCeil (2 * eN * (S + u0Hi + radU)) + 4 + divCeil (c1N * radU)
  dAbs + divCeil (nv * eW + nw * eV + eV * eW)

private lemma pair_vNorm_le_isqrtCeil (a b : CPt) :
    vNorm (a.toC, b.toC) ≤
      (isqrtCeil (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im) : ℝ) / (S : ℝ) := by
  have hsq : vNormSq (a.toC, b.toC) ≤
      ((isqrtCeil (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im) : ℝ) / (S : ℝ)) ^ 2 := by
    unfold vNormSq
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, div_pow]
    simp only [CPt.toC]
    have hrew : ((a.re : ℝ) / (S : ℝ)) * ((a.re : ℝ) / (S : ℝ)) +
        ((a.im : ℝ) / (S : ℝ)) * ((a.im : ℝ) / (S : ℝ)) +
        (((b.re : ℝ) / (S : ℝ)) * ((b.re : ℝ) / (S : ℝ)) +
        ((b.im : ℝ) / (S : ℝ)) * ((b.im : ℝ) / (S : ℝ))) =
        ((a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
      push_cast; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (le_isqrtCeil_sq _) (sq_nonneg _)
  have hnn : (0 : ℝ) ≤
      (isqrtCeil (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im) : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast isqrtCeil_nonneg _) sPos.le
  nlinarith [vNorm_sq (a.toC, b.toC), vNorm_nonneg (a.toC, b.toC)]

private lemma matAct_p_err {Me : MPtE} {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Me.Mem M)
    {t0 : CPt} {tb : ℂ} {radT t0Hi : ℤ}
    (ht : t0.Mem radT tb) (_hrt : 0 ≤ radT) (ht0 : ‖t0.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ)) :
    let v0 := cAdd Me.1.m00 (cMulApprox Me.1.m01 t0)
    let v1 := cAdd Me.1.m10 (cMulApprox Me.1.m11 t0)
    let c2 := isqrtCeil (Me.1.m01.re * Me.1.m01.re + Me.1.m01.im * Me.1.m01.im +
      Me.1.m11.re * Me.1.m11.re + Me.1.m11.im * Me.1.m11.im)
    vNorm ((matAct M (1, tb)).1 - v0.toC, (matAct M (1, tb)).2 - v1.toC) ≤
      ((divCeil (2 * Me.2 * (S + t0Hi + radT)) + 4 + divCeil (c2 * radT) : ℤ) : ℝ) / (S : ℝ) := by
  intro v0 v1 c2
  rw [cpt_mem_iff] at ht
  have htb : ‖tb‖ ≤ ((t0Hi : ℝ) + (radT : ℝ)) / (S : ℝ) := by
    have h1 : ‖tb‖ ≤ ‖t0.toC‖ + ‖tb - t0.toC‖ := by
      simpa [add_sub_cancel] using norm_add_le t0.toC (tb - t0.toC)
    linarith [show ((t0Hi : ℝ) + (radT : ℝ)) / (S : ℝ) =
      (t0Hi : ℝ) / (S : ℝ) + (radT : ℝ) / (S : ℝ) by ring]
  -- Split `(M (1, tb)) - (v0, v1)` into three vectors: matrix error, rounding error, and `tb - t0`.
  set dA : ℂ × ℂ := ((M 0 0 - Me.1.m00.toC) + (M 0 1 - Me.1.m01.toC) * tb,
    (M 1 0 - Me.1.m10.toC) + (M 1 1 - Me.1.m11.toC) * tb)
  set dR : ℂ × ℂ := (Me.1.m01.toC * t0.toC - (cMulApprox Me.1.m01 t0).toC,
    Me.1.m11.toC * t0.toC - (cMulApprox Me.1.m11 t0).toC)
  set dT : ℂ × ℂ := (Me.1.m01.toC * (tb - t0.toC), Me.1.m11.toC * (tb - t0.toC))
  have hsplit : ((matAct M (1, tb)).1 - v0.toC, (matAct M (1, tb)).2 - v1.toC) =
      ((dA.1 + dR.1) + dT.1, (dA.2 + dR.2) + dT.2) := by
    apply Prod.ext <;> simp [matAct, v0, v1, cAdd_toC, dA, dR, dT] <;> ring
  rw [hsplit]
  have htri : vNorm ((dA.1 + dR.1) + dT.1, (dA.2 + dR.2) + dT.2) ≤
      vNorm dA + vNorm dR + vNorm dT :=
    le_trans (vNorm_add_le (dA.1 + dR.1, dA.2 + dR.2) dT)
      (add_le_add_left (vNorm_add_le dA dR) (vNorm dT) |> fun h ↦ by linarith)
  -- Bound `vNorm dA ≤ ‖dA.1‖ + ‖dA.2‖ ≤ 2 * e * (1 + ‖tb‖)`.
  have hdA : vNorm dA ≤ (divCeil (2 * Me.2 * (S + t0Hi + radT)) : ℝ) / (S : ℝ) := by
    have hcomp : ∀ {a b : ℂ} {pa pb : CPt}, pa.Mem Me.2 a → pb.Mem Me.2 b →
        ‖(a - pa.toC) + (b - pb.toC) * tb‖ ≤
          (Me.2 : ℝ) * ((S : ℝ) + (t0Hi : ℝ) + (radT : ℝ)) / (S : ℝ) ^ 2 := by
      intro a b pa pb ha hb
      rw [cpt_mem_iff] at ha hb
      have h1 := norm_add_le (a - pa.toC) ((b - pb.toC) * tb)
      rw [norm_mul] at h1
      have h2 := mul_le_mul hb htb (norm_nonneg _) (div_nonneg (by exact_mod_cast hM.1) sPos.le)
      have hrew : (Me.2 : ℝ) / (S : ℝ) + (Me.2 : ℝ) / (S : ℝ) *
          (((t0Hi : ℝ) + (radT : ℝ)) / (S : ℝ)) =
          (Me.2 : ℝ) * ((S : ℝ) + (t0Hi : ℝ) + (radT : ℝ)) / (S : ℝ) ^ 2 := by
        field_simp [sPos.ne']; ring
      linarith
    have h1 := hcomp hM.2.1 hM.2.2.1
    have h2 := hcomp hM.2.2.2.1 hM.2.2.2.2
    have hvn : vNorm dA ≤ ‖dA.1‖ + ‖dA.2‖ := by
      have : vNormSq dA ≤ (‖dA.1‖ + ‖dA.2‖) ^ 2 := by
        unfold vNormSq; nlinarith [mul_nonneg (norm_nonneg dA.1) (norm_nonneg dA.2)]
      nlinarith [vNorm_sq dA, vNorm_nonneg dA, norm_nonneg dA.1, norm_nonneg dA.2]
    have hceil := div_le_div_of_nonneg_right
      (le_divCeil (2 * Me.2 * (S + t0Hi + radT))) sPos.le
    have hrew : ((2 * Me.2 * (S + t0Hi + radT) : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        2 * ((Me.2 : ℝ) * ((S : ℝ) + (t0Hi : ℝ) + (radT : ℝ)) / (S : ℝ) ^ 2) := by
      push_cast; ring
    linarith
  -- Bound `vNorm dR ≤ 4 / S`.
  have hdR : vNorm dR ≤ (4 : ℝ) / (S : ℝ) := by
    have hsq : vNormSq dR ≤ ((4 : ℝ) / (S : ℝ)) ^ 2 := by
      unfold vNormSq dR
      have h1 := cMulApprox_err_sq Me.1.m01 t0
      have h2 := cMulApprox_err_sq Me.1.m11 t0
      rw [div_pow]
      have : (2 : ℝ) / (S : ℝ) ^ 2 + 2 / (S : ℝ) ^ 2 ≤ 4 ^ 2 / (S : ℝ) ^ 2 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    nlinarith [vNorm_sq dR, vNorm_nonneg dR, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) sPos.le]
  -- Bound `vNorm dT ≤ (divCeil (c2 * radT)) / S`.
  have hdT : vNorm dT ≤ (divCeil (c2 * radT) : ℝ) / (S : ℝ) := by
    have hvn : vNorm dT = vNorm (Me.1.m01.toC, Me.1.m11.toC) * ‖tb - t0.toC‖ := by
      have hsq : vNormSq dT = (vNorm (Me.1.m01.toC, Me.1.m11.toC) * ‖tb - t0.toC‖) ^ 2 := by
        rw [mul_pow, vNorm_sq]; unfold vNormSq dT
        simp only [norm_mul, mul_pow]; ring
      nlinarith [vNorm_sq dT, vNorm_nonneg dT,
        mul_nonneg (vNorm_nonneg (Me.1.m01.toC, Me.1.m11.toC)) (norm_nonneg (tb - t0.toC))]
    rw [hvn]
    have h1 := pair_vNorm_le_isqrtCeil Me.1.m01 Me.1.m11
    have hmul := mul_le_mul h1 ht (norm_nonneg _)
      (div_nonneg (by exact_mod_cast isqrtCeil_nonneg _) sPos.le)
    have hrew : (c2 : ℝ) / (S : ℝ) * ((radT : ℝ) / (S : ℝ)) =
        (((c2 * radT : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
    rw [hrew] at hmul
    exact le_trans hmul (div_le_div_of_nonneg_right (le_divCeil (c2 * radT)) sPos.le)
  have hcast : ((divCeil (2 * Me.2 * (S + t0Hi + radT)) + 4 + divCeil (c2 * radT) : ℤ) : ℝ) /
      (S : ℝ) = (divCeil (2 * Me.2 * (S + t0Hi + radT)) : ℝ) / (S : ℝ) + (4 : ℝ) / (S : ℝ) +
      (divCeil (c2 * radT) : ℝ) / (S : ℝ) := by push_cast; ring
  linarith

private lemma matAct_q_err {Me : MPtE} {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Me.Mem M)
    {u0 : CPt} {ub : ℂ} {radU u0Hi : ℤ}
    (hu : u0.Mem radU ub) (hru : 0 ≤ radU) (hu0 : ‖u0.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ)) :
    let w0 := cAdd (cMulApprox Me.1.m00 u0) Me.1.m01
    let w1 := cAdd (cMulApprox Me.1.m10 u0) Me.1.m11
    let c1 := isqrtCeil (Me.1.m00.re * Me.1.m00.re + Me.1.m00.im * Me.1.m00.im +
      Me.1.m10.re * Me.1.m10.re + Me.1.m10.im * Me.1.m10.im)
    vNorm ((matAct M (ub, 1)).1 - w0.toC, (matAct M (ub, 1)).2 - w1.toC) ≤
      ((divCeil (2 * Me.2 * (S + u0Hi + radU)) + 4 + divCeil (c1 * radU) : ℤ) : ℝ) / (S : ℝ) := by
  intro w0 w1 c1
  let M' : Matrix (Fin 2) (Fin 2) ℂ := !![M 0 1, M 0 0; M 1 1, M 1 0]
  let Me' : MPtE := (⟨Me.1.m01, Me.1.m00, Me.1.m11, Me.1.m10⟩, Me.2)
  have hM' : Me'.Mem M' := ⟨hM.1, hM.2.2.1, hM.2.1, hM.2.2.2.2, hM.2.2.2.1⟩
  have h := matAct_p_err hM' hu hru hu0
  have heq : ((matAct M (ub, 1)).1 - w0.toC, (matAct M (ub, 1)).2 - w1.toC) =
      ((matAct M' (1, ub)).1 - (cAdd Me'.1.m00 (cMulApprox Me'.1.m01 u0)).toC,
      (matAct M' (1, ub)).2 - (cAdd Me'.1.m10 (cMulApprox Me'.1.m11 u0)).toC) := by
    apply Prod.ext <;> simp [w0, w1, matAct, M', Me', cAdd_toC] <;> ring
  rw [heq]; exact h

lemma normMpHi_sound {Me : MPtE} {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Me.Mem M)
    {t0 : CPt} {tb : ℂ} {radT t0Hi : ℤ}
    (ht : t0.Mem radT tb) (hrt : 0 ≤ radT) (ht0 : ‖t0.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ)) :
    vNorm (matAct M (1, tb)) ≤ (normMpHi Me t0 radT t0Hi : ℝ) / (S : ℝ) := by
  set v0 := cAdd Me.1.m00 (cMulApprox Me.1.m01 t0)
  set v1 := cAdd Me.1.m10 (cMulApprox Me.1.m11 t0)
  have htri : vNorm (matAct M (1, tb)) ≤
      vNorm (v0.toC, v1.toC) +
      vNorm ((matAct M (1, tb)).1 - v0.toC, (matAct M (1, tb)).2 - v1.toC) := by
    simpa [add_sub_cancel] using
      vNorm_add_le (v0.toC, v1.toC)
        ((matAct M (1, tb)).1 - v0.toC, (matAct M (1, tb)).2 - v1.toC)
  have h1 := pair_vNorm_le_isqrtCeil v0 v1
  have h2 := matAct_p_err hM ht hrt ht0
  have hcast : (normMpHi Me t0 radT t0Hi : ℝ) / (S : ℝ) =
      (isqrtCeil (v0.re * v0.re + v0.im * v0.im + v1.re * v1.re + v1.im * v1.im) : ℝ) / (S : ℝ) +
      ((divCeil (2 * Me.2 * (S + t0Hi + radT)) + 4 +
        divCeil (isqrtCeil (Me.1.m01.re * Me.1.m01.re + Me.1.m01.im * Me.1.m01.im +
          Me.1.m11.re * Me.1.m11.re + Me.1.m11.im * Me.1.m11.im) * radT) : ℤ) : ℝ) / (S : ℝ) := by
    unfold normMpHi; push_cast; ring
  linarith

lemma normMqHi_sound {Me : MPtE} {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Me.Mem M)
    {u0 : CPt} {ub : ℂ} {radU u0Hi : ℤ}
    (hu : u0.Mem radU ub) (hru : 0 ≤ radU) (hu0 : ‖u0.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ)) :
    vNorm (matAct M (ub, 1)) ≤ (normMqHi Me u0 radU u0Hi : ℝ) / (S : ℝ) := by
  set w0 := cAdd (cMulApprox Me.1.m00 u0) Me.1.m01
  set w1 := cAdd (cMulApprox Me.1.m10 u0) Me.1.m11
  have htri : vNorm (matAct M (ub, 1)) ≤
      vNorm (w0.toC, w1.toC) +
      vNorm ((matAct M (ub, 1)).1 - w0.toC, (matAct M (ub, 1)).2 - w1.toC) := by
    simpa [add_sub_cancel] using
      vNorm_add_le (w0.toC, w1.toC)
        ((matAct M (ub, 1)).1 - w0.toC, (matAct M (ub, 1)).2 - w1.toC)
  have h1 := pair_vNorm_le_isqrtCeil w0 w1
  have h2 := matAct_q_err hM hu hru hu0
  have hcast : (normMqHi Me u0 radU u0Hi : ℝ) / (S : ℝ) =
      (isqrtCeil (w0.re * w0.re + w0.im * w0.im + w1.re * w1.re + w1.im * w1.im) : ℝ) / (S : ℝ) +
      ((divCeil (2 * Me.2 * (S + u0Hi + radU)) + 4 +
        divCeil (isqrtCeil (Me.1.m00.re * Me.1.m00.re + Me.1.m00.im * Me.1.m00.im +
          Me.1.m10.re * Me.1.m10.re + Me.1.m10.im * Me.1.m10.im) * radU) : ℤ) : ℝ) / (S : ℝ) := by
    unfold normMqHi; push_cast; ring
  linarith

lemma dotMpNqHi_sound {Me Ne : MPtE} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Me.Mem M) (hN : Ne.Mem N)
    {t0 u0 : CPt} {tb ub : ℂ} {radT radU t0Hi u0Hi : ℤ}
    (ht : t0.Mem radT tb) (hu : u0.Mem radU ub) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (ht0 : ‖t0.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ)) (hu0 : ‖u0.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ)) :
    ‖vDot (matAct M (1, tb)) (matAct N (ub, 1))‖ ≤
      (dotMpNqHi Me Ne t0 u0 radT radU t0Hi u0Hi : ℝ) / (S : ℝ) := by
  set v0 := cAdd Me.1.m00 (cMulApprox Me.1.m01 t0)
  set v1 := cAdd Me.1.m10 (cMulApprox Me.1.m11 t0)
  set w0 := cAdd (cMulApprox Ne.1.m00 u0) Ne.1.m01
  set w1 := cAdd (cMulApprox Ne.1.m10 u0) Ne.1.m11
  set V : ℂ × ℂ := matAct M (1, tb); set V0 : ℂ × ℂ := (v0.toC, v1.toC)
  set W : ℂ × ℂ := matAct N (ub, 1); set W0 : ℂ × ℂ := (w0.toC, w1.toC)
  set dV : ℂ × ℂ := (V.1 - V0.1, V.2 - V0.2)
  set dW : ℂ × ℂ := (W.1 - W0.1, W.2 - W0.2)
  have hsp : vDot V W = vDot V0 W0 + (vDot V0 dW + (vDot dV W0 + vDot dV dW)) := by
    unfold vDot dV dW; simp only [map_sub]; ring
  rw [hsp]
  have htri : ‖vDot V0 W0 + (vDot V0 dW + (vDot dV W0 + vDot dV dW))‖ ≤
      ‖vDot V0 W0‖ + ‖vDot V0 dW‖ + ‖vDot dV W0‖ + ‖vDot dV dW‖ := by
    have t1 := norm_add_le (vDot V0 W0) (vDot V0 dW + (vDot dV W0 + vDot dV dW))
    have t2 := norm_add_le (vDot V0 dW) (vDot dV W0 + vDot dV dW)
    have t3 := norm_add_le (vDot dV W0) (vDot dV dW)
    linarith
  -- Bound `‖vDot V0 W0‖ ≤ (cAbsCeil d0 + 6) / S`.
  set d0 := cAdd (cMulApprox v0 (cConj w0)) (cMulApprox v1 (cConj w1))
  have hd0 : ‖vDot V0 W0‖ ≤ ((cAbsCeil d0 + 6 : ℤ) : ℝ) / (S : ℝ) := by
    have hsp0 : vDot V0 W0 = d0.toC + ((v0.toC * (cConj w0).toC - (cMulApprox v0 (cConj w0)).toC) +
        (v1.toC * (cConj w1).toC - (cMulApprox v1 (cConj w1)).toC)) := by
      have hd0_eq : d0.toC = (cMulApprox v0 (cConj w0)).toC + (cMulApprox v1 (cConj w1)).toC :=
        cAdd_toC _ _
      dsimp only [vDot, V0, W0]; rw [hd0_eq, cConj_toC, cConj_toC]; ring
    rw [hsp0]
    have h1 : ‖d0.toC + ((v0.toC * (cConj w0).toC - (cMulApprox v0 (cConj w0)).toC) +
        (v1.toC * (cConj w1).toC - (cMulApprox v1 (cConj w1)).toC))‖ ≤
        ‖d0.toC‖ + ‖v0.toC * (cConj w0).toC - (cMulApprox v0 (cConj w0)).toC‖ +
        ‖v1.toC * (cConj w1).toC - (cMulApprox v1 (cConj w1)).toC‖ := by
      have t1 := norm_add_le d0.toC
        ((v0.toC * (cConj w0).toC - (cMulApprox v0 (cConj w0)).toC) +
        (v1.toC * (cConj w1).toC - (cMulApprox v1 (cConj w1)).toC))
      have t2 := norm_add_le (v0.toC * (cConj w0).toC - (cMulApprox v0 (cConj w0)).toC)
        (v1.toC * (cConj w1).toC - (cMulApprox v1 (cConj w1)).toC)
      linarith
    have h2 := le_cAbsCeil d0
    have h3 := cMulApprox_err v0 (cConj w0)
    have h4 := cMulApprox_err v1 (cConj w1)
    have hcast : ((cAbsCeil d0 + 6 : ℤ) : ℝ) / (S : ℝ) =
        (cAbsCeil d0 : ℝ) / (S : ℝ) + (6 : ℝ) / (S : ℝ) := by push_cast; ring
    have h6 : (3 / 2 : ℝ) / (S : ℝ) + (3 / 2 : ℝ) / (S : ℝ) ≤ (6 : ℝ) / (S : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) sPos.le
    linarith
  set nv := isqrtCeil (v0.re * v0.re + v0.im * v0.im + v1.re * v1.re + v1.im * v1.im)
  set nw := isqrtCeil (w0.re * w0.re + w0.im * w0.im + w1.re * w1.re + w1.im * w1.im)
  set c2M := isqrtCeil (Me.1.m01.re * Me.1.m01.re + Me.1.m01.im * Me.1.m01.im +
    Me.1.m11.re * Me.1.m11.re + Me.1.m11.im * Me.1.m11.im)
  set c1N := isqrtCeil (Ne.1.m00.re * Ne.1.m00.re + Ne.1.m00.im * Ne.1.m00.im +
    Ne.1.m10.re * Ne.1.m10.re + Ne.1.m10.im * Ne.1.m10.im)
  set eV := divCeil (2 * Me.2 * (S + t0Hi + radT)) + 4 + divCeil (c2M * radT)
  set eW := divCeil (2 * Ne.2 * (S + u0Hi + radU)) + 4 + divCeil (c1N * radU)
  have hnv : vNorm V0 ≤ (nv : ℝ) / (S : ℝ) := pair_vNorm_le_isqrtCeil v0 v1
  have hnw : vNorm W0 ≤ (nw : ℝ) / (S : ℝ) := pair_vNorm_le_isqrtCeil w0 w1
  have heV : vNorm dV ≤ (eV : ℝ) / (S : ℝ) := matAct_p_err hM ht hrt ht0
  have heW : vNorm dW ≤ (eW : ℝ) / (S : ℝ) := matAct_q_err hN hu hru hu0
  have heV_nn : (0 : ℝ) ≤ (eV : ℝ) / (S : ℝ) := le_trans (vNorm_nonneg dV) heV
  have heW_nn : (0 : ℝ) ≤ (eW : ℝ) / (S : ℝ) := le_trans (vNorm_nonneg dW) heW
  have hnv_nn : (0 : ℝ) ≤ (nv : ℝ) / (S : ℝ) := le_trans (vNorm_nonneg V0) hnv
  have hnw_nn : (0 : ℝ) ≤ (nw : ℝ) / (S : ℝ) := le_trans (vNorm_nonneg W0) hnw
  have hb1 : ‖vDot V0 dW‖ ≤ (nv : ℝ) * (eW : ℝ) / (S : ℝ) ^ 2 := by
    have := le_trans (vDot_abs_le V0 dW) (mul_le_mul hnv heW (vNorm_nonneg dW) hnv_nn)
    linarith [show (nv : ℝ) / (S : ℝ) * ((eW : ℝ) / (S : ℝ)) =
      (nv : ℝ) * (eW : ℝ) / (S : ℝ) ^ 2 by ring]
  have hb2 : ‖vDot dV W0‖ ≤ (nw : ℝ) * (eV : ℝ) / (S : ℝ) ^ 2 := by
    have := le_trans (vDot_abs_le dV W0) (mul_le_mul heV hnw (vNorm_nonneg W0) heV_nn)
    linarith [show (eV : ℝ) / (S : ℝ) * ((nw : ℝ) / (S : ℝ)) =
      (nw : ℝ) * (eV : ℝ) / (S : ℝ) ^ 2 by ring]
  have hb3 : ‖vDot dV dW‖ ≤ (eV : ℝ) * (eW : ℝ) / (S : ℝ) ^ 2 := by
    have := le_trans (vDot_abs_le dV dW) (mul_le_mul heV heW (vNorm_nonneg dW) heV_nn)
    linarith [show (eV : ℝ) / (S : ℝ) * ((eW : ℝ) / (S : ℝ)) =
      (eV : ℝ) * (eW : ℝ) / (S : ℝ) ^ 2 by ring]
  have hceil := div_le_div_of_nonneg_right (le_divCeil (nv * eW + nw * eV + eV * eW)) sPos.le
  have hrew : ((nv * eW + nw * eV + eV * eW : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
      (nv : ℝ) * (eW : ℝ) / (S : ℝ) ^ 2 + (nw : ℝ) * (eV : ℝ) / (S : ℝ) ^ 2 +
      (eV : ℝ) * (eW : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
  have hcast : (dotMpNqHi Me Ne t0 u0 radT radU t0Hi u0Hi : ℝ) / (S : ℝ) =
      ((cAbsCeil d0 + 6 : ℤ) : ℝ) / (S : ℝ) +
      (divCeil (nv * eW + nw * eV + eV * eW) : ℝ) / (S : ℝ) := by
    unfold dotMpNqHi; push_cast; ring
  linarith

/-! ### Exact Cramer-rule Frobenius and trace bounds for mates -/

/-- Cramer's rule in `ℂ²`: `ω(a, b) • v = ω(v, b) • a - ω(v, a) • b`. -/
lemma cramer_vec_id (v a b : ℂ × ℂ) :
    (sl2Wedge a b * v.1, sl2Wedge a b * v.2) =
      (sl2Wedge v b * a.1 - sl2Wedge v a * b.1, sl2Wedge v b * a.2 - sl2Wedge v a * b.2) := by
  apply Prod.ext <;> simp only [sl2Wedge] <;> ring

/-- Exact Hermitian Cramer norm bound: if `‖ω(v, a)‖ ≤ D` and `‖ω(v, b)‖ ≤ D`, then
`‖ω(a, b)‖² * ‖v‖² ≤ D² * (‖a‖² + ‖b‖² + 2 ‖⟨a, b⟩‖)`. -/
lemma cramer_vec_bound {v a b : ℂ × ℂ} {D : ℝ} (hD : 0 ≤ D)
    (ha : ‖sl2Wedge v a‖ ≤ D) (hb : ‖sl2Wedge v b‖ ≤ D) :
    ‖sl2Wedge a b‖ ^ 2 * vNormSq v ≤
      D ^ 2 * (vNormSq a + vNormSq b + 2 * ‖vDot a b‖) := by
  set α := sl2Wedge v b
  set β := sl2Wedge v a
  have hnorm_eq : ‖sl2Wedge a b‖ ^ 2 * vNormSq v =
      ‖α * a.1 - β * b.1‖ ^ 2 + ‖α * a.2 - β * b.2‖ ^ 2 := by
    have hcr := cramer_vec_id v a b
    have h1 := congrArg Prod.fst hcr
    have h2 := congrArg Prod.snd hcr
    dsimp only at h1 h2
    rw [← h1, ← h2, norm_mul, norm_mul, mul_pow, mul_pow]
    unfold vNormSq; ring
  have hexpand : ‖α * a.1 - β * b.1‖ ^ 2 + ‖α * a.2 - β * b.2‖ ^ 2 =
      ‖α‖ ^ 2 * vNormSq a + ‖β‖ ^ 2 * vNormSq b -
      2 * (α * starRingEnd ℂ β * vDot a b).re := by
    unfold vNormSq vDot
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hre_le : -(α * starRingEnd ℂ β * vDot a b).re ≤ ‖α‖ * ‖β‖ * ‖vDot a b‖ := by
    have h1 := neg_le_abs (α * starRingEnd ℂ β * vDot a b).re
    have h2 := Complex.abs_re_le_norm (α * starRingEnd ℂ β * vDot a b)
    simpa [norm_mul, Complex.norm_conj] using le_trans h1 h2
  have ha2 : ‖β‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 : ‖α‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hab : ‖α‖ * ‖β‖ ≤ D ^ 2 := by
    rw [sq]; exact mul_le_mul hb ha (norm_nonneg _) hD
  have hva : 0 ≤ vNormSq a := by unfold vNormSq; positivity
  have hvb : 0 ≤ vNormSq b := by unfold vNormSq; positivity
  have hdot : 0 ≤ ‖vDot a b‖ := norm_nonneg _
  rw [hnorm_eq, hexpand]
  nlinarith

/-- Exact Hermitian Cramer Frobenius bound for any `2×2` matrix `M` evaluated on `x, y ∈ ℂ²`:
`‖ω(x, y)‖² * sl2FrobSq M ≤ ‖M x‖² * ‖y‖² + ‖M y‖² * ‖x‖² + 2 ‖M x‖ ‖M y‖ ‖⟨x, y⟩‖`. -/
lemma cramer_frob_bound (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ × ℂ) :
    ‖sl2Wedge x y‖ ^ 2 * sl2FrobSq M ≤
      vNormSq (matAct M x) * vNormSq y + vNormSq (matAct M y) * vNormSq x +
        2 * vNorm (matAct M x) * vNorm (matAct M y) * ‖vDot x y‖ := by
  set Mx := matAct M x; set My := matAct M y
  have h00 : sl2Wedge x y * M 0 0 = y.2 * Mx.1 - x.2 * My.1 := by
    simp only [sl2Wedge, Mx, My, matAct]; ring
  have h10 : sl2Wedge x y * M 1 0 = y.2 * Mx.2 - x.2 * My.2 := by
    simp only [sl2Wedge, Mx, My, matAct]; ring
  have h01 : sl2Wedge x y * M 0 1 = -y.1 * Mx.1 + x.1 * My.1 := by
    simp only [sl2Wedge, Mx, My, matAct]; ring
  have h11 : sl2Wedge x y * M 1 1 = -y.1 * Mx.2 + x.1 * My.2 := by
    simp only [sl2Wedge, Mx, My, matAct]; ring
  have hlhs : ‖sl2Wedge x y‖ ^ 2 * sl2FrobSq M =
      ‖y.2 * Mx.1 - x.2 * My.1‖ ^ 2 + ‖y.2 * Mx.2 - x.2 * My.2‖ ^ 2 +
      ‖-y.1 * Mx.1 + x.1 * My.1‖ ^ 2 + ‖-y.1 * Mx.2 + x.1 * My.2‖ ^ 2 := by
    rw [← h00, ← h10, ← h01, ← h11]
    simp only [norm_mul, mul_pow, sl2FrobSq]; ring
  have hexpand :
      ‖y.2 * Mx.1 - x.2 * My.1‖ ^ 2 + ‖y.2 * Mx.2 - x.2 * My.2‖ ^ 2 +
      ‖-y.1 * Mx.1 + x.1 * My.1‖ ^ 2 + ‖-y.1 * Mx.2 + x.1 * My.2‖ ^ 2 =
      vNormSq Mx * vNormSq y + vNormSq My * vNormSq x -
        2 * (vDot y x * vDot Mx My).re := by
    unfold vNormSq vDot
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  have hdot_sym : ‖vDot y x‖ = ‖vDot x y‖ := by
    have : vDot y x = starRingEnd ℂ (vDot x y) := by
      unfold vDot; simp [mul_comm]
    rw [this, Complex.norm_conj]
  have hre_le : -(vDot y x * vDot Mx My).re ≤ vNorm Mx * vNorm My * ‖vDot x y‖ := by
    have h1 := le_trans (neg_le_abs _) (Complex.abs_re_le_norm (vDot y x * vDot Mx My))
    rw [norm_mul, hdot_sym] at h1
    have h2 := mul_le_mul_of_nonneg_left (vDot_abs_le Mx My) (norm_nonneg (vDot x y))
    linarith
  rw [hlhs, hexpand]
  linarith

/-- Balanced Frobenius bound to original Frobenius bound:
`sl2FrobSq M ≤ max(r², r⁻²) * sl2FrobSq (balMat M r)`. -/
lemma sl2FrobSq_le_balMat (M : Matrix (Fin 2) (Fin 2) ℂ) {r : ℝ} (hr : 0 < r) :
    sl2FrobSq M ≤ max (r ^ 2) (r⁻¹ ^ 2) * sl2FrobSq (balMat M r) := by
  have h1 : 1 ≤ max (r ^ 2) (r⁻¹ ^ 2) := by
    by_cases h : 1 ≤ r
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · push Not at h
      have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr h.le
      exact le_trans (by nlinarith) (le_max_right _ _)
  have h01 : ‖M 0 1‖ ^ 2 = r⁻¹ ^ 2 * ‖(balMat M r) 0 1‖ ^ 2 := by
    simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
    field_simp [hr.ne']
  have h10 : ‖M 1 0‖ ^ 2 = r ^ 2 * ‖(balMat M r) 1 0‖ ^ 2 := by
    simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_pow, inv_pow]
    field_simp [hr.ne']
  unfold sl2FrobSq
  simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01 h10 ⊢
  rw [h01, h10]
  have hmax1 : r⁻¹ ^ 2 ≤ max (r ^ 2) (r⁻¹ ^ 2) := le_max_right _ _
  have hmax2 : r ^ 2 ≤ max (r ^ 2) (r⁻¹ ^ 2) := le_max_left _ _
  nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 1 1‖,
    sq_nonneg ‖(r : ℂ) * M 0 1‖, sq_nonneg ‖(r⁻¹ : ℂ) * M 1 0‖]

end Depth1.CoverArith
end
