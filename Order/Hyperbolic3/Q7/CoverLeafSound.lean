/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of `mkLeafCtx` (geometric enclosures and universal Cramer bounds)

This module proves `Depth1.CoverSound.checkTree_sound` by decomposing `checkLeaf` into three
independent lemmas:
1. `mkLeafCtx_sound`: geometric enclosures and universal Cramer bounds on a valid `Box4`.
2. `checkDepth1_sound`: any depth-1 mate of a reduced bad triple must belong to `survXs`.
3. `checkDepth2One_sound`: every survivor `e1` closes at depth `2` via its hint cell `(ii, jj)`.
-/

@[expose] public section

namespace Depth1.CoverSound

open Complex Matrix Finset UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Enum
  Depth1.Orbit Depth1.CoverPool Depth1.CoverArith Depth1.CoverCheck
open Depth1.Approx (S)

/-! ### `LeafCtx.Sound`: geometric enclosures and universal Cramer bounds -/

/-- All geometric enclosures and universal Cramer bounds packaged by a valid `LeafCtx`. -/
structure LeafCtx.Sound (ctx : LeafCtx) (w : ℂ) (r s : ℝ) : Prop where
  hrMid_pos : 0 < ctx.rMid
  hirMid_eq : ctx.irMid = divFloorBy (S * S) ctx.rMid
  hr2Lo : (ctx.r2Lo : ℝ) / (S : ℝ) ≤ ((ctx.rMid : ℝ) / (S : ℝ)) ^ 2
  hir2Lo : (ctx.ir2Lo : ℝ) / (S : ℝ) ≤ (((ctx.rMid : ℝ) / (S : ℝ))⁻¹) ^ 2
  hscale : max (((ctx.rMid : ℝ) / (S : ℝ)) ^ 2) ((((ctx.rMid : ℝ) / (S : ℝ))⁻¹) ^ 2) ≤
    (ctx.scaleFac : ℝ) / (S : ℝ)
  hw_mem : ctx.w0.Mem ctx.radW w
  ht_mem : ctx.t0B.Mem ctx.radT (((r : ℂ) * weierU s) / (((ctx.rMid : ℝ) / (S : ℝ)) : ℂ))
  hu_mem : ctx.u0B.Mem ctx.radU ((((ctx.rMid : ℝ) / (S : ℝ)) : ℂ) * (w / ((r : ℂ) * weierU s)))
  hrw_nn : 0 ≤ ctx.radW
  hrt_nn : 0 ≤ ctx.radT
  hru_nn : 0 ≤ ctx.radU
  hw0_hi : ‖ctx.w0.toC‖ ≤ (ctx.w0Hi : ℝ) / (S : ℝ)
  ht0_hi : ‖ctx.t0B.toC‖ ≤ (ctx.t0Hi : ℝ) / (S : ℝ)
  hu0_hi : ‖ctx.u0B.toC‖ ≤ (ctx.u0Hi : ℝ) / (S : ℝ)
  hd_hi : ‖1 - w‖ ≤ (ctx.dHi : ℝ) / (S : ℝ)
  hl_lo : (ctx.lLoBox : ℝ) / (S : ℝ) ≤ ‖lamC - muC * w‖
  hr_lo : (ctx.rLoBox : ℝ) / (S : ℝ) ≤ ‖muC - lamC * w‖
  hkHi_sq : (ctx.k2Hi : ℝ) * (S : ℝ) ≤ (ctx.kHi : ℝ) ^ 2
  hkHi_nn : 0 ≤ ctx.kHi
  hlHi_sq : (ctx.l2HiCap : ℝ) * (S : ℝ) ≤ (ctx.lHiCap : ℝ) ^ 2
  hlHi_nn : 0 ≤ ctx.lHiCap
  hK_univ : ∀ v : ℂ × ℂ,
    ‖sl2Wedge v ((((ctx.rMid : ℝ) / (S : ℝ)) : ℂ) * (w / ((r : ℂ) * weierU s)), 1)‖ ≤ ‖1 - w‖ →
    ‖sl2Wedge v (matAct matC
      ((((ctx.rMid : ℝ) / (S : ℝ)) : ℂ) * (w / ((r : ℂ) * weierU s)), 1))‖ ≤ ‖1 - w‖ →
    vNormSq v ≤ (ctx.k2Hi : ℝ) / (S : ℝ)
  hL_univ : ∀ v : ℂ × ℂ,
    ‖sl2Wedge (1, ((r : ℂ) * weierU s) / (((ctx.rMid : ℝ) / (S : ℝ)) : ℂ)) v‖ ≤ ‖1 - w‖ →
    ‖sl2Wedge (matAct matC
      (1, ((r : ℂ) * weierU s) / (((ctx.rMid : ℝ) / (S : ℝ)) : ℂ))) v‖ ≤ ‖1 - w‖ →
    vNormSq v ≤ (ctx.l2HiCap : ℝ) / (S : ℝ)

/-! ### Step 1: Soundness of `mkLeafCtx` -/

/-- Helper: `‖weierU s - weierU (s0 / S)‖ ≤ uErr / S`. -/
private lemma weier_diff_bound {sl sh : ℤ} {s : ℝ}
    (hslh : sl ≤ sh) (hslo : (sl : ℝ) ≤ (S : ℝ) * s) (hshi : (S : ℝ) * s ≤ (sh : ℝ))
    {s0 ds sMinSq s0Sq denLo uErr : ℤ}
    (hs0 : s0 = divFloorBy (sl + sh) 2)
    (hds : ds = max (s0 - sl) (sh - s0))
    (hsMin : sMinSq = if sl ≤ 0 ∧ 0 ≤ sh then 0
      else min (divFloor (sl * sl)) (divFloor (sh * sh)))
    (hs0Sq : s0Sq = divFloor (s0 * s0))
    (hdenLo : denLo = isqrtFloor ((S + sMinSq) * (S + s0Sq)))
    (hden : 0 < denLo)
    (huErr : uErr = divCeilBy (2 * ds * S) denLo) :
    0 ≤ uErr ∧ ‖weierU s - weierU ((s0 : ℝ) / (S : ℝ))‖ ≤ (uErr : ℝ) / (S : ℝ) := by
  have hds_nn : 0 ≤ ds := by
    have h1 := divFloorBy_le (a := sl + sh) (b := 2) (by omega)
    have h2 := lt_divFloorBy_add_one (a := sl + sh) (b := 2) (by omega)
    have h1i : s0 * 2 ≤ sl + sh := by rw [hs0]; exact_mod_cast h1
    have h2i : sl + sh < (s0 + 1) * 2 := by rw [hs0]; exact_mod_cast h2
    omega
  have huErr_nn : 0 ≤ uErr := by
    have h1 := le_divCeilBy (a := 2 * ds * S) hden
    rw [← huErr] at h1
    have hpos : (0 : ℝ) < (denLo : ℝ) := by exact_mod_cast hden
    have hnn : (0 : ℝ) ≤ ((2 * ds * S : ℤ) : ℝ) := by
      have : 0 ≤ 2 * ds * S := by unfold S; nlinarith
      exact_mod_cast this
    have : (0 : ℝ) ≤ (uErr : ℝ) := nonneg_of_mul_nonneg_left (le_trans hnn h1) hpos
    exact_mod_cast this
  refine ⟨huErr_nn, ?_⟩
  have hs_diff : |s - (s0 : ℝ) / (S : ℝ)| ≤ (ds : ℝ) / (S : ℝ) := by
    have hlo : (sl : ℝ) / (S : ℝ) ≤ s := (div_le_iff₀' sPos).mpr hslo
    have hhi : s ≤ (sh : ℝ) / (S : ℝ) := (le_div_iff₀' sPos).mpr hshi
    have ha : (s0 : ℝ) - (sl : ℝ) ≤ (ds : ℝ) := by rw [hds]; exact_mod_cast le_max_left _ _
    have hb : (sh : ℝ) - (s0 : ℝ) ≤ (ds : ℝ) := by rw [hds]; exact_mod_cast le_max_right _ _
    rw [abs_le]; constructor
    · have : -(ds : ℝ) / (S : ℝ) ≤ (sl : ℝ) / (S : ℝ) - (s0 : ℝ) / (S : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
      rw [neg_div] at this; linarith
    · have : (sh : ℝ) / (S : ℝ) - (s0 : ℝ) / (S : ℝ) ≤ (ds : ℝ) / (S : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
      linarith
  have hs_sq_ge : (sMinSq : ℝ) / (S : ℝ) ≤ s ^ 2 := by
    rw [hsMin]
    split_ifs with hzero
    · simp [sq_nonneg]
    · have h1 : ((min (divFloor (sl * sl)) (divFloor (sh * sh)) : ℤ) : ℝ) / (S : ℝ) ≤
          min (((sl : ℝ) / (S : ℝ)) ^ 2) (((sh : ℝ) / (S : ℝ)) ^ 2) := by
        apply le_min
        · have h := div_le_div_of_nonneg_right (divFloor_le (sl * sl)) sPos.le
          have hrew : ((sl * sl : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((sl : ℝ) / (S : ℝ)) ^ 2 := by
            push_cast; ring
          have hm : ((min (divFloor (sl * sl)) (divFloor (sh * sh)) : ℤ) : ℝ) ≤
              (divFloor (sl * sl) : ℝ) := by exact_mod_cast min_le_left _ _
          have := div_le_div_of_nonneg_right hm sPos.le; linarith
        · have h := div_le_div_of_nonneg_right (divFloor_le (sh * sh)) sPos.le
          have hrew : ((sh * sh : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((sh : ℝ) / (S : ℝ)) ^ 2 := by
            push_cast; ring
          have hm : ((min (divFloor (sl * sl)) (divFloor (sh * sh)) : ℤ) : ℝ) ≤
              (divFloor (sh * sh) : ℝ) := by exact_mod_cast min_le_right _ _
          have := div_le_div_of_nonneg_right hm sPos.le; linarith
      have hlo : (sl : ℝ) / (S : ℝ) ≤ s := (div_le_iff₀' sPos).mpr hslo
      have hhi : s ≤ (sh : ℝ) / (S : ℝ) := (le_div_iff₀' sPos).mpr hshi
      have hsign : (0 < sl) ∨ (sh < 0) := by omega
      rcases hsign with hpos | hneg
      · have : ((sl : ℝ) / (S : ℝ)) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hpos.le) sPos.le) hlo 2
        exact le_trans h1 (le_trans (min_le_left _ _) this)
      · have : ((sh : ℝ) / (S : ℝ)) ^ 2 ≤ s ^ 2 := by
          have h1' : -((sh : ℝ) / (S : ℝ)) ≤ -s := by linarith
          have h2' := pow_le_pow_left₀ (by
            have : (sh : ℝ) / (S : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg.le) sPos.le
            linarith) h1' 2
          linarith
        exact le_trans h1 (le_trans (min_le_right _ _) this)
  have hs0_sq_ge : (s0Sq : ℝ) / (S : ℝ) ≤ ((s0 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [hs0Sq]
    have h := div_le_div_of_nonneg_right (divFloor_le (s0 * s0)) sPos.le
    have hrew : ((s0 * s0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((s0 : ℝ) / (S : ℝ)) ^ 2 := by
      push_cast; ring
    linarith
  have hden_sq : ((denLo : ℝ) / (S : ℝ)) ^ 2 ≤
      (1 + s ^ 2) * (1 + ((s0 : ℝ) / (S : ℝ)) ^ 2) := by
    have h1 : 0 ≤ sMinSq := by
      rw [hsMin]; split_ifs
      · exact le_refl 0
      · exact le_min (Int.ediv_nonneg (mul_self_nonneg _) (by unfold S; omega))
          (Int.ediv_nonneg (mul_self_nonneg _) (by unfold S; omega))
    have h2 : 0 ≤ s0Sq := by
      rw [hs0Sq]; exact Int.ediv_nonneg (mul_self_nonneg _) (by unfold S; omega)
    have hprod_nn : 0 ≤ (S + sMinSq) * (S + s0Sq) := by unfold S; nlinarith
    have hsq : (denLo : ℝ) ^ 2 ≤ ((S + sMinSq) * (S + s0Sq) : ℤ) := by
      rw [hdenLo]; exact isqrtFloor_sq_le hprod_nn
    have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (S : ℝ))
    have hrew : (((S + sMinSq) * (S + s0Sq) : ℤ) : ℝ) / (S : ℝ) ^ 2 =
        (1 + (sMinSq : ℝ) / (S : ℝ)) * (1 + (s0Sq : ℝ) / (S : ℝ)) := by
      push_cast; field_simp [sPos.ne']
    rw [← div_pow, hrew] at hdiv
    have h2r : (0 : ℝ) ≤ 1 + (s0Sq : ℝ) / (S : ℝ) :=
      add_nonneg zero_le_one (div_nonneg (by exact_mod_cast h2) sPos.le)
    have hmul := mul_le_mul (by linarith : 1 + (sMinSq : ℝ) / (S : ℝ) ≤ 1 + s ^ 2)
      (by linarith : 1 + (s0Sq : ℝ) / (S : ℝ) ≤ 1 + ((s0 : ℝ) / (S : ℝ)) ^ 2)
      h2r (one_add_sq_pos s).le
    linarith
  have hsq_goal : ‖weierU s - weierU ((s0 : ℝ) / (S : ℝ))‖ ^ 2 ≤ ((uErr : ℝ) / (S : ℝ)) ^ 2 := by
    rw [weierU_sub_norm_sq]
    have hnum : 4 * (s - (s0 : ℝ) / (S : ℝ)) ^ 2 ≤ (2 * ((ds : ℝ) / (S : ℝ))) ^ 2 := by
      have h1 : (s - (s0 : ℝ) / (S : ℝ)) ^ 2 ≤ ((ds : ℝ) / (S : ℝ)) ^ 2 := by
        rw [← sq_abs (s - (s0 : ℝ) / (S : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hs_diff 2
      nlinarith
    have hden_pos : (0 : ℝ) < ((denLo : ℝ) / (S : ℝ)) ^ 2 :=
      sq_pos_of_pos (div_pos (by exact_mod_cast hden) sPos)
    have h1 : 4 * (s - (s0 : ℝ) / (S : ℝ)) ^ 2 /
        ((1 + s ^ 2) * (1 + ((s0 : ℝ) / (S : ℝ)) ^ 2)) ≤
        (2 * ((ds : ℝ) / (S : ℝ))) ^ 2 / ((denLo : ℝ) / (S : ℝ)) ^ 2 :=
      div_le_div₀ (sq_nonneg _) hnum hden_pos hden_sq
    have h2 : 2 * ((ds : ℝ) / (S : ℝ)) / ((denLo : ℝ) / (S : ℝ)) ≤ (uErr : ℝ) / (S : ℝ) := by
      have hc := le_divCeilBy (a := 2 * ds * S) hden
      rw [← huErr] at hc
      have hcr' : 2 * (ds : ℝ) * (S : ℝ) ≤ (uErr : ℝ) * (denLo : ℝ) := by
        simpa [Int.cast_mul] using hc
      have hlhs : 2 * ((ds : ℝ) / (S : ℝ)) / ((denLo : ℝ) / (S : ℝ)) =
          (2 * (ds : ℝ)) / (denLo : ℝ) := by field_simp [sPos.ne']
      rw [hlhs, div_le_div_iff₀ (by exact_mod_cast hden) sPos]; linarith
    have h3 := pow_le_pow_left₀
      (div_nonneg (mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast hds_nn) sPos.le))
        (div_pos (by exact_mod_cast hden) sPos).le) h2 2
    rw [← div_pow] at h1; linarith
  have huErr_r : (0 : ℝ) ≤ (uErr : ℝ) := by exact_mod_cast huErr_nn
  nlinarith [norm_nonneg (weierU s - weierU ((s0 : ℝ) / (S : ℝ))), div_nonneg huErr_r sPos.le]

/-- Helper: rounding error of the Weierstrass midpoint `t0B` is `≤ 2 / S`. -/
private lemma weier_mid_err (s0 : ℤ) :
    let denEx := S * S + s0 * s0
    let t0B : CPt := ⟨divFloorBy ((S * S - s0 * s0) * S) denEx,
      divFloorBy (2 * s0 * S * S) denEx⟩
    ‖weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC‖ ≤ (2 : ℝ) / (S : ℝ) := by
  intro denEx t0B
  have hdenEx_pos : 0 < denEx := by dsimp only [denEx]; unfold S; nlinarith
  have hd_ne : (S : ℝ) * (S : ℝ) + (s0 : ℝ) * (s0 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (denEx : ℝ) := by exact_mod_cast hdenEx_pos
    simpa [denEx] using this.ne'
  have hre_eq : (weierU ((s0 : ℝ) / (S : ℝ))).re =
      (((S * S - s0 * s0) * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) := by
    simp only [weierU, denEx]; push_cast; field_simp [sPos.ne', hd_ne]
  have him_eq : (weierU ((s0 : ℝ) / (S : ℝ))).im =
      ((2 * s0 * S * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) := by
    simp only [weierU, denEx]; push_cast; field_simp [sPos.ne', hd_ne]
  have hfl_re : (t0B.re : ℝ) ≤ (((S * S - s0 * s0) * S : ℤ) : ℝ) / (denEx : ℝ) ∧
      (((S * S - s0 * s0) * S : ℤ) : ℝ) / (denEx : ℝ) < (t0B.re : ℝ) + 1 := by
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast hdenEx_pos)]; exact divFloorBy_le hdenEx_pos
    · rw [div_lt_iff₀ (by exact_mod_cast hdenEx_pos)]; exact lt_divFloorBy_add_one hdenEx_pos
  have hfl_im : (t0B.im : ℝ) ≤ ((2 * s0 * S * S : ℤ) : ℝ) / (denEx : ℝ) ∧
      ((2 * s0 * S * S : ℤ) : ℝ) / (denEx : ℝ) < (t0B.im : ℝ) + 1 := by
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast hdenEx_pos)]; exact divFloorBy_le hdenEx_pos
    · rw [div_lt_iff₀ (by exact_mod_cast hdenEx_pos)]; exact lt_divFloorBy_add_one hdenEx_pos
  have hsq : ‖weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC‖ ^ 2 ≤ ((2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
    simp only [Complex.sub_re, Complex.sub_im, CPt.toC, hre_eq, him_eq]
    have hr1 : 0 ≤ (((S * S - s0 * s0) * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) -
        (t0B.re : ℝ) / (S : ℝ) ∧
        (((S * S - s0 * s0) * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) -
        (t0B.re : ℝ) / (S : ℝ) ≤ 1 / (S : ℝ) := by
      rw [← sub_div]
      exact ⟨div_nonneg (by linarith) sPos.le, div_le_div_of_nonneg_right (by linarith) sPos.le⟩
    have hi1 : 0 ≤ ((2 * s0 * S * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) -
        (t0B.im : ℝ) / (S : ℝ) ∧
        ((2 * s0 * S * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) -
        (t0B.im : ℝ) / (S : ℝ) ≤ 1 / (S : ℝ) := by
      rw [← sub_div]
      exact ⟨div_nonneg (by linarith) sPos.le, div_le_div_of_nonneg_right (by linarith) sPos.le⟩
    have hr2 : ((((S * S - s0 * s0) * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) -
        (t0B.re : ℝ) / (S : ℝ)) ^ 2 ≤ 1 / (S : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hr1.1 hr1.2 2; rwa [div_pow, one_pow] at this
    have hi2 : (((2 * s0 * S * S : ℤ) : ℝ) / (denEx : ℝ) / (S : ℝ) -
        (t0B.im : ℝ) / (S : ℝ)) ^ 2 ≤ 1 / (S : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hi1.1 hi1.2 2; rwa [div_pow, one_pow] at this
    have h4s : (1 : ℝ) / (S : ℝ) ^ 2 + 1 / (S : ℝ) ^ 2 ≤ 2 ^ 2 / (S : ℝ) ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    rw [sq] at hr2 hi2
    exact le_trans (add_le_add hr2 hi2) h4s
  nlinarith [norm_nonneg (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC),
    div_nonneg (by norm_num : (0 : ℝ) ≤ 2) sPos.le]

/-- Universal Cramer bound on `vNormSq v` from
`‖sl2Wedge v (ub, 1)‖, ‖sl2Wedge v (C (ub, 1))‖ ≤ D`. -/
private lemma cramer_K_bound {w ub : ℂ} {rho : ℝ} (_hrho : 0 < rho) (hub_norm : ‖ub‖ = ‖w‖ * rho⁻¹)
    {dHi wNsqLo wNsqHi irhoLo2 irhoHi2 wqCqLo : ℤ}
    (hd_hi : ‖1 - w‖ ≤ (dHi : ℝ) / (S : ℝ))
    (hwNsqLo : (wNsqLo : ℝ) / (S : ℝ) ≤ ‖w‖ ^ 2) (hwNsqLo_nn : 0 ≤ wNsqLo)
    (hwNsqHi : ‖w‖ ^ 2 ≤ (wNsqHi : ℝ) / (S : ℝ))
    (hirhoLo2 : (irhoLo2 : ℝ) / (S : ℝ) ≤ rho⁻¹ ^ 2) (hirhoLo2_nn : 0 ≤ irhoLo2)
    (hirhoHi2 : rho⁻¹ ^ 2 ≤ (irhoHi2 : ℝ) / (S : ℝ))
    (hwq_eq : wqCqLo = divFloor (divFloor (wNsqLo * deltaSqLo) * irhoLo2))
    (hwq_pos : 0 < wqCqLo) :
    let u2Lo := divFloor (wNsqLo * irhoLo2)
    let u2Hi := divCeil (wNsqHi * irhoHi2)
    let u2Mid := divFloorBy (u2Lo + u2Hi) 2
    let u2Rad := max (u2Mid - u2Lo) (u2Hi - u2Mid)
    let sqQHi := S + u2Hi
    let sqCqHi := divCeil (l2Hi * u2Hi) + invL2Hi
    let luMu := cAdd ⟨divFloor (ptLam.re * u2Mid), divFloor (ptLam.im * u2Mid)⟩ ptMu
    let dotQCqHi := cAbsCeil luMu + divCeil (errLam * u2Hi) + errMu + 4 + divCeil (lHi * u2Rad)
    let dHi2 := divCeil (dHi * dHi)
    let k2Hi := divCeilBy (dHi2 * (sqQHi + sqCqHi + 2 * dotQCqHi)) wqCqLo
    ∀ v : ℂ × ℂ, ‖sl2Wedge v (ub, 1)‖ ≤ ‖1 - w‖ →
      ‖sl2Wedge v (matAct matC (ub, 1))‖ ≤ ‖1 - w‖ →
      vNormSq v ≤ (k2Hi : ℝ) / (S : ℝ) := by
  intro u2Lo u2Hi u2Mid u2Rad sqQHi sqCqHi luMu dotQCqHi dHi2 k2Hi v hv1 hv2
  have hcr := cramer_vec_bound (norm_nonneg (1 - w)) hv1 hv2
  have hwed_q : ‖sl2Wedge (ub, 1) (matAct matC (ub, 1))‖ ^ 2 = ‖ub‖ ^ 2 * ‖lamC - muC‖ ^ 2 := by
    have : sl2Wedge (ub, 1) (matAct matC (ub, 1)) = -(ub * (lamC - muC)) := by
      simp [sl2Wedge, matAct, matC]; ring
    rw [this, norm_neg, norm_mul, mul_pow]
  have hwq_le : (wqCqLo : ℝ) / (S : ℝ) ≤ ‖sl2Wedge (ub, 1) (matAct matC (ub, 1))‖ ^ 2 := by
    rw [hwed_q, hub_norm, mul_pow, hwq_eq]
    have h1 : (divFloor (wNsqLo * deltaSqLo) : ℝ) / (S : ℝ) ≤ ‖w‖ ^ 2 * ‖lamC - muC‖ ^ 2 := by
      have hf := div_le_div_of_nonneg_right (divFloor_le (wNsqLo * deltaSqLo)) sPos.le
      have hrew : ((wNsqLo * deltaSqLo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
          ((wNsqLo : ℝ) / (S : ℝ)) * ((deltaSqLo : ℝ) / (S : ℝ)) := by push_cast; ring
      have hm := mul_le_mul hwNsqLo lamC_sub_muC_norm_sq_ge
        (div_nonneg (by unfold deltaSqLo; norm_num) sPos.le) (sq_nonneg _)
      linarith
    have h2 := div_le_div_of_nonneg_right
      (divFloor_le (divFloor (wNsqLo * deltaSqLo) * irhoLo2)) sPos.le
    have hrew : ((divFloor (wNsqLo * deltaSqLo) * irhoLo2 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((divFloor (wNsqLo * deltaSqLo) : ℝ) / (S : ℝ)) * ((irhoLo2 : ℝ) / (S : ℝ)) := by
      push_cast; ring
    have hm := mul_le_mul h1 hirhoLo2
      (div_nonneg (by exact_mod_cast hirhoLo2_nn) sPos.le) (by positivity)
    nlinarith
  have hu2_lo : (u2Lo : ℝ) / (S : ℝ) ≤ ‖ub‖ ^ 2 := by
    rw [hub_norm, mul_pow]
    have h1 := div_le_div_of_nonneg_right (divFloor_le (wNsqLo * irhoLo2)) sPos.le
    have hrew : ((wNsqLo * irhoLo2 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((wNsqLo : ℝ) / (S : ℝ)) * ((irhoLo2 : ℝ) / (S : ℝ)) := by push_cast; ring
    have hm := mul_le_mul hwNsqLo hirhoLo2
      (div_nonneg (by exact_mod_cast hirhoLo2_nn) sPos.le) (sq_nonneg _)
    linarith
  have hu2_hi : ‖ub‖ ^ 2 ≤ (u2Hi : ℝ) / (S : ℝ) := by
    rw [hub_norm, mul_pow]
    have h1 := div_le_div_of_nonneg_right (le_divCeil (wNsqHi * irhoHi2)) sPos.le
    have hrew : ((wNsqHi * irhoHi2 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((wNsqHi : ℝ) / (S : ℝ)) * ((irhoHi2 : ℝ) / (S : ℝ)) := by push_cast; ring
    have hm := mul_le_mul hwNsqHi hirhoHi2 (sq_nonneg _) (le_trans (sq_nonneg _) hwNsqHi)
    linarith
  have hsqQ : vNormSq (ub, 1) ≤ (sqQHi : ℝ) / (S : ℝ) := by
    unfold vNormSq; simp only [norm_one, one_pow]
    dsimp only [sqQHi]; push_cast; rw [add_div, div_self sPos.ne']; linarith
  have hsqCq : vNormSq (matAct matC (ub, 1)) ≤ (sqCqHi : ℝ) / (S : ℝ) := by
    unfold vNormSq matAct
    simp only [matC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, mul_one, norm_mul, mul_pow]
    have h1 := mul_le_mul lamC_norm_sq_bounds.2 hu2_hi (sq_nonneg _)
      (le_trans (sq_nonneg _) lamC_norm_sq_bounds.2)
    have h2 := div_le_div_of_nonneg_right (le_divCeil (l2Hi * u2Hi)) sPos.le
    have hrew : ((l2Hi * u2Hi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((l2Hi : ℝ) / (S : ℝ)) * ((u2Hi : ℝ) / (S : ℝ)) := by push_cast; ring
    dsimp only [sqCqHi]; push_cast; rw [add_div]
    linarith [muC_norm_sq_le]
  have hdotQ : ‖vDot (ub, 1) (matAct matC (ub, 1))‖ ≤ (dotQCqHi : ℝ) / (S : ℝ) := by
    have heq : vDot (ub, 1) (matAct matC (ub, 1)) =
        starRingEnd ℂ (lamC * ((‖ub‖ ^ 2 : ℝ) : ℂ) + muC) := by
      unfold vDot matAct
      simp only [matC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, mul_one, one_mul,
        map_add, map_mul, Complex.conj_ofReal]
      rw [Complex.sq_norm, ← Complex.mul_conj ub]; ring
    rw [heq, Complex.norm_conj]
    set qLam : CPt := ⟨divFloor (ptLam.re * u2Mid), divFloor (ptLam.im * u2Mid)⟩
    have hlu : luMu.toC = qLam.toC + ptMu.toC := cAdd_toC qLam ptMu
    have hsp : lamC * ((‖ub‖ ^ 2 : ℝ) : ℂ) + muC =
        luMu.toC + (((((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) * ptLam.toC - qLam.toC) +
        ((lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) +
        ((muC - ptMu.toC) + lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ))))) := by
      rw [hlu]; push_cast; ring
    rw [hsp]
    have htri : ‖luMu.toC + (((((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) * ptLam.toC - qLam.toC) +
        ((lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) +
        ((muC - ptMu.toC) + lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ)))))‖ ≤
        ‖luMu.toC‖ + ‖(((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) * ptLam.toC - qLam.toC‖ +
        ‖(lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ)‖ +
        ‖muC - ptMu.toC‖ + ‖lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ))‖ := by
      have t1 := norm_add_le luMu.toC
        (((((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) * ptLam.toC - qLam.toC) +
        ((lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) +
        ((muC - ptMu.toC) + lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ)))))
      have t2 := norm_add_le ((((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) * ptLam.toC - qLam.toC)
        ((lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ) +
        ((muC - ptMu.toC) + lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ))))
      have t3 := norm_add_le ((lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ))
        ((muC - ptMu.toC) + lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ)))
      have t4 := norm_add_le (muC - ptMu.toC)
        (lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ)))
      linarith
    have h1 := le_cAbsCeil luMu
    have h2 := scale_cpt_err ptLam u2Mid
    have h3 : ‖(lamC - ptLam.toC) * (((u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ)‖ ≤
        (divCeil (errLam * u2Hi) : ℝ) / (S : ℝ) := by
      have hu2Lo_nn : 0 ≤ u2Lo :=
        Int.ediv_nonneg (mul_nonneg hwNsqLo_nn hirhoLo2_nn) (by unfold S; omega)
      have hu2Lo_le_hi : u2Lo ≤ u2Hi := by
        have h : (u2Lo : ℝ) / (S : ℝ) ≤ (u2Hi : ℝ) / (S : ℝ) := le_trans hu2_lo hu2_hi
        exact_mod_cast (div_le_div_iff_of_pos_right sPos).mp h
      have hu2Mid_nn : 0 ≤ u2Mid := Int.ediv_nonneg (by omega) (by omega)
      have hu2Mid_le : u2Mid ≤ u2Hi := by
        have h := divFloorBy_le (a := u2Lo + u2Hi) (b := 2) (by omega)
        have hi : u2Mid * 2 ≤ u2Lo + u2Hi := by exact_mod_cast h
        omega
      have hu2Mid_r : (u2Mid : ℝ) ≤ (u2Hi : ℝ) := by exact_mod_cast hu2Mid_le
      have hu2Mid_nn_r : (0 : ℝ) ≤ (u2Mid : ℝ) := by exact_mod_cast hu2Mid_nn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hu2Mid_nn_r sPos.le)]
      have hm := mul_le_mul mem_ptLam (div_le_div_of_nonneg_right hu2Mid_r sPos.le)
        (div_nonneg hu2Mid_nn_r sPos.le) (div_nonneg (by unfold errLam; norm_num) sPos.le)
      have hrew : (errLam : ℝ) / (S : ℝ) * ((u2Hi : ℝ) / (S : ℝ)) =
          (((errLam * u2Hi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
    have h4 : ‖muC - ptMu.toC‖ ≤ (errMu : ℝ) / (S : ℝ) := mem_ptMu
    have h5 : ‖lamC * (((‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ) : ℝ) : ℂ))‖ ≤
        (divCeil (lHi * u2Rad) : ℝ) / (S : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |‖ub‖ ^ 2 - (u2Mid : ℝ) / (S : ℝ)| ≤ (u2Rad : ℝ) / (S : ℝ) := by
        have ha : (u2Mid : ℝ) - (u2Lo : ℝ) ≤ (u2Rad : ℝ) := by exact_mod_cast le_max_left _ _
        have hb : (u2Hi : ℝ) - (u2Mid : ℝ) ≤ (u2Rad : ℝ) := by exact_mod_cast le_max_right _ _
        rw [abs_le]; constructor
        · have : -(u2Rad : ℝ) / (S : ℝ) ≤ (u2Lo : ℝ) / (S : ℝ) - (u2Mid : ℝ) / (S : ℝ) := by
            rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
          rw [neg_div] at this; linarith
        · have : (u2Hi : ℝ) / (S : ℝ) - (u2Mid : ℝ) / (S : ℝ) ≤ (u2Rad : ℝ) / (S : ℝ) := by
            rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
          linarith
      have hm := mul_le_mul lamC_norm_bounds.2 habs (abs_nonneg _)
        (div_nonneg (by unfold lHi; norm_num) sPos.le)
      have hrew : (lHi : ℝ) / (S : ℝ) * ((u2Rad : ℝ) / (S : ℝ)) =
          (((lHi * u2Rad : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
    have h24 : (2 : ℝ) / (S : ℝ) ≤ (4 : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) sPos.le
    have hcast : (dotQCqHi : ℝ) / (S : ℝ) = (cAbsCeil luMu : ℝ) / (S : ℝ) +
        (divCeil (errLam * u2Hi) : ℝ) / (S : ℝ) + (errMu : ℝ) / (S : ℝ) +
        (4 : ℝ) / (S : ℝ) + (divCeil (lHi * u2Rad) : ℝ) / (S : ℝ) := by
      dsimp only [dotQCqHi]; push_cast; ring
    linarith
  have hd2 : ‖1 - w‖ ^ 2 ≤ (dHi2 : ℝ) / (S : ℝ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hd_hi 2
    have h2 := div_le_div_of_nonneg_right (le_divCeil (dHi * dHi)) sPos.le
    have hrew : ((dHi * dHi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((dHi : ℝ) / (S : ℝ)) ^ 2 := by
      push_cast; ring
    linarith
  have hsum_bd : vNormSq (ub, 1) + vNormSq (matAct matC (ub, 1)) +
      2 * ‖vDot (ub, 1) (matAct matC (ub, 1))‖ ≤
      ((sqQHi + sqCqHi + 2 * dotQCqHi : ℤ) : ℝ) / (S : ℝ) := by
    push_cast
    have : ((sqQHi : ℝ) + (sqCqHi : ℝ) + 2 * (dotQCqHi : ℝ)) / (S : ℝ) =
        (sqQHi : ℝ) / (S : ℝ) + (sqCqHi : ℝ) / (S : ℝ) + 2 * ((dotQCqHi : ℝ) / (S : ℝ)) := by ring
    linarith
  have hnum := mul_le_mul hd2 hsum_bd (by unfold vNormSq; positivity) (le_trans (sq_nonneg _) hd2)
  have h1 : ((wqCqLo : ℝ) / (S : ℝ)) * vNormSq v ≤
      ((dHi2 * (sqQHi + sqCqHi + 2 * dotQCqHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
    have hvn_nn : 0 ≤ vNormSq v := by unfold vNormSq; positivity
    have hmul := mul_le_mul_of_nonneg_right hwq_le hvn_nn
    have hrew : (dHi2 : ℝ) / (S : ℝ) * (((sqQHi + sqCqHi + 2 * dotQCqHi : ℤ) : ℝ) / (S : ℝ)) =
        ((dHi2 * (sqQHi + sqCqHi + 2 * dotQCqHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
    linarith
  have h2 : ((dHi2 * (sqQHi + sqCqHi + 2 * dotQCqHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 ≤
      ((wqCqLo : ℝ) / (S : ℝ)) * ((k2Hi : ℝ) / (S : ℝ)) := by
    have hc := le_divCeilBy (a := dHi2 * (sqQHi + sqCqHi + 2 * dotQCqHi)) hwq_pos
    have hd := div_le_div_of_nonneg_right hc (sq_nonneg (S : ℝ))
    have hrew : (k2Hi : ℝ) * (wqCqLo : ℝ) / (S : ℝ) ^ 2 =
        ((wqCqLo : ℝ) / (S : ℝ)) * ((k2Hi : ℝ) / (S : ℝ)) := by ring
    linarith
  exact le_of_mul_le_mul_left (le_trans h1 h2) (div_pos (by exact_mod_cast hwq_pos) sPos)

/-- Universal Cramer bound on `vNormSq v` from
`‖sl2Wedge (1, tb) v‖, ‖sl2Wedge (C (1, tb)) v‖ ≤ D`. -/
private lemma cramer_L_bound {w tb : ℂ} {rho : ℝ} (htb_norm : ‖tb‖ = rho)
    {dHi rhoLo2 rhoHi2 wpCpLo : ℤ}
    (hd_hi : ‖1 - w‖ ≤ (dHi : ℝ) / (S : ℝ))
    (hrhoLo2 : (rhoLo2 : ℝ) / (S : ℝ) ≤ rho ^ 2)
    (hrhoHi2 : rho ^ 2 ≤ (rhoHi2 : ℝ) / (S : ℝ))
    (hwp_eq : wpCpLo = divFloor (rhoLo2 * deltaSqLo))
    (hwp_pos : 0 < wpCpLo) :
    let sqPHi := S + rhoHi2
    let sqCpHi := l2Hi + divCeil (rhoHi2 * invL2Hi)
    let dotPCpHi := wbHi + divCeil (max (rhoHi2 - S) (S - rhoLo2) * invLHi)
    let dHi2 := divCeil (dHi * dHi)
    let l2HiCap := divCeilBy (dHi2 * (sqPHi + sqCpHi + 2 * dotPCpHi)) wpCpLo
    ∀ v : ℂ × ℂ, ‖sl2Wedge (1, tb) v‖ ≤ ‖1 - w‖ →
      ‖sl2Wedge (matAct matC (1, tb)) v‖ ≤ ‖1 - w‖ →
      vNormSq v ≤ (l2HiCap : ℝ) / (S : ℝ) := by
  intro sqPHi sqCpHi dotPCpHi dHi2 l2HiCap v hv1 hv2
  have hv1' : ‖sl2Wedge v (1, tb)‖ ≤ ‖1 - w‖ := by rw [sl2Wedge_swap, norm_neg]; exact hv1
  have hv2' : ‖sl2Wedge v (matAct matC (1, tb))‖ ≤ ‖1 - w‖ := by
    rw [sl2Wedge_swap, norm_neg]; exact hv2
  have hcr := cramer_vec_bound (norm_nonneg (1 - w)) hv1' hv2'
  have hwed_p : ‖sl2Wedge (1, tb) (matAct matC (1, tb))‖ ^ 2 = rho ^ 2 * ‖lamC - muC‖ ^ 2 := by
    have : sl2Wedge (1, tb) (matAct matC (1, tb)) = -(tb * (lamC - muC)) := by
      simp [sl2Wedge, matAct, matC]; ring
    rw [this, norm_neg, norm_mul, htb_norm, mul_pow]
  have hwp_le : (wpCpLo : ℝ) / (S : ℝ) ≤ ‖sl2Wedge (1, tb) (matAct matC (1, tb))‖ ^ 2 := by
    rw [hwed_p, hwp_eq]
    have hf := div_le_div_of_nonneg_right (divFloor_le (rhoLo2 * deltaSqLo)) sPos.le
    have hrew : ((rhoLo2 * deltaSqLo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((rhoLo2 : ℝ) / (S : ℝ)) * ((deltaSqLo : ℝ) / (S : ℝ)) := by push_cast; ring
    have hm := mul_le_mul hrhoLo2 lamC_sub_muC_norm_sq_ge
      (div_nonneg (by unfold deltaSqLo; norm_num) sPos.le) (sq_nonneg _)
    linarith
  have hsqP : vNormSq (1, tb) ≤ (sqPHi : ℝ) / (S : ℝ) := by
    unfold vNormSq; simp only [norm_one, one_pow, htb_norm]
    dsimp only [sqPHi]; push_cast; rw [add_div, div_self sPos.ne']; linarith
  have hsqCp : vNormSq (matAct matC (1, tb)) ≤ (sqCpHi : ℝ) / (S : ℝ) := by
    unfold vNormSq matAct
    simp only [matC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, mul_one, norm_mul, mul_pow, htb_norm]
    have h1 := mul_le_mul hrhoHi2 muC_norm_sq_le (sq_nonneg _) (le_trans (sq_nonneg _) hrhoHi2)
    have h2 := div_le_div_of_nonneg_right (le_divCeil (rhoHi2 * invL2Hi)) sPos.le
    have hrew : ((rhoHi2 * invL2Hi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((rhoHi2 : ℝ) / (S : ℝ)) * ((invL2Hi : ℝ) / (S : ℝ)) := by push_cast; ring
    dsimp only [sqCpHi]; push_cast; rw [add_div]
    linarith [lamC_norm_sq_bounds.2]
  have hdotP : ‖vDot (1, tb) (matAct matC (1, tb))‖ ≤ (dotPCpHi : ℝ) / (S : ℝ) := by
    have heq : vDot (1, tb) (matAct matC (1, tb)) =
        starRingEnd ℂ ((lamC + muC) + ((rho ^ 2 - 1 : ℝ) : ℂ) * muC) := by
      unfold vDot matAct
      simp only [matC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, mul_one, one_mul,
        map_add, map_mul, Complex.conj_ofReal]
      have hmul : tb * (starRingEnd ℂ muC * starRingEnd ℂ tb) =
          ((Complex.normSq tb : ℝ) : ℂ) * starRingEnd ℂ muC := by
        rw [← Complex.mul_conj tb]; ring
      rw [← htb_norm, Complex.sq_norm, hmul]; push_cast; ring
    rw [heq, Complex.norm_conj]
    have htri := norm_add_le (lamC + muC) (((rho ^ 2 - 1 : ℝ) : ℂ) * muC)
    have habs : |rho ^ 2 - 1| ≤ (max (rhoHi2 - S) (S - rhoLo2) : ℝ) / (S : ℝ) := by
      have ha : (rhoHi2 : ℝ) - (S : ℝ) ≤ (max (rhoHi2 - S) (S - rhoLo2) : ℝ) := by
        exact_mod_cast le_max_left (rhoHi2 - S) (S - rhoLo2)
      have hb : (S : ℝ) - (rhoLo2 : ℝ) ≤ (max (rhoHi2 - S) (S - rhoLo2) : ℝ) := by
        exact_mod_cast le_max_right (rhoHi2 - S) (S - rhoLo2)
      rw [abs_le]; constructor
      · have : -(max (rhoHi2 - S) (S - rhoLo2) : ℝ) / (S : ℝ) ≤ (rhoLo2 : ℝ) / (S : ℝ) - 1 := by
          rw [← div_self sPos.ne', ← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) sPos.le
        rw [neg_div] at this; linarith
      · have : (rhoHi2 : ℝ) / (S : ℝ) - 1 ≤ (max (rhoHi2 - S) (S - rhoLo2) : ℝ) / (S : ℝ) := by
          rw [← div_self sPos.ne', ← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) sPos.le
        linarith
    have h2 : ‖(((rho ^ 2 - 1 : ℝ) : ℂ) * muC)‖ ≤
        (divCeil (max (rhoHi2 - S) (S - rhoLo2) * invLHi) : ℝ) / (S : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul habs muC_norm_le (norm_nonneg _) (le_trans (abs_nonneg _) habs)
      have hrew : (max (rhoHi2 - S) (S - rhoLo2) : ℝ) / (S : ℝ) * ((invLHi : ℝ) / (S : ℝ)) =
          (((max (rhoHi2 - S) (S - rhoLo2) * invLHi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
        push_cast; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
    have hcast : (dotPCpHi : ℝ) / (S : ℝ) = (wbHi : ℝ) / (S : ℝ) +
        (divCeil (max (rhoHi2 - S) (S - rhoLo2) * invLHi) : ℝ) / (S : ℝ) := by
      dsimp only [dotPCpHi]; push_cast; ring
    linarith [lamC_add_muC_norm_le]
  have hd2 : ‖1 - w‖ ^ 2 ≤ (dHi2 : ℝ) / (S : ℝ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hd_hi 2
    have h2 := div_le_div_of_nonneg_right (le_divCeil (dHi * dHi)) sPos.le
    have hrew : ((dHi * dHi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((dHi : ℝ) / (S : ℝ)) ^ 2 := by
      push_cast; ring
    linarith
  have hsum_bd : vNormSq (1, tb) + vNormSq (matAct matC (1, tb)) +
      2 * ‖vDot (1, tb) (matAct matC (1, tb))‖ ≤
      ((sqPHi + sqCpHi + 2 * dotPCpHi : ℤ) : ℝ) / (S : ℝ) := by
    push_cast
    have : ((sqPHi : ℝ) + (sqCpHi : ℝ) + 2 * (dotPCpHi : ℝ)) / (S : ℝ) =
        (sqPHi : ℝ) / (S : ℝ) + (sqCpHi : ℝ) / (S : ℝ) + 2 * ((dotPCpHi : ℝ) / (S : ℝ)) := by ring
    linarith
  have hnum := mul_le_mul hd2 hsum_bd (by unfold vNormSq; positivity) (le_trans (sq_nonneg _) hd2)
  have h1 : ((wpCpLo : ℝ) / (S : ℝ)) * vNormSq v ≤
      ((dHi2 * (sqPHi + sqCpHi + 2 * dotPCpHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
    have hvn_nn : 0 ≤ vNormSq v := by unfold vNormSq; positivity
    have hmul := mul_le_mul_of_nonneg_right hwp_le hvn_nn
    have hrew : (dHi2 : ℝ) / (S : ℝ) * (((sqPHi + sqCpHi + 2 * dotPCpHi : ℤ) : ℝ) / (S : ℝ)) =
        ((dHi2 * (sqPHi + sqCpHi + 2 * dotPCpHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
    linarith
  have h2 : ((dHi2 * (sqPHi + sqCpHi + 2 * dotPCpHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 ≤
      ((wpCpLo : ℝ) / (S : ℝ)) * ((l2HiCap : ℝ) / (S : ℝ)) := by
    have hc := le_divCeilBy (a := dHi2 * (sqPHi + sqCpHi + 2 * dotPCpHi)) hwp_pos
    have hd := div_le_div_of_nonneg_right hc (sq_nonneg (S : ℝ))
    have hrew : (l2HiCap : ℝ) * (wpCpLo : ℝ) / (S : ℝ) ^ 2 =
        ((wpCpLo : ℝ) / (S : ℝ)) * ((l2HiCap : ℝ) / (S : ℝ)) := by ring
    linarith
  exact le_of_mul_le_mul_left (le_trans h1 h2) (div_pos (by exact_mod_cast hwp_pos) sPos)

/-- Soundness of `mkLeafCtx`: if `mkLeafCtx b = some ctx`, then `ctx.Sound w r s` holds for every
reduced bad triple `(w, r, s)` in `b`. -/
lemma mkLeafCtx_sound {b : Box4} {ctx : LeafCtx} (hmk : mkLeafCtx b = some ctx)
    {w : ℂ} {r s : ℝ} (hmem : b.Mem w r s) (hred : ReducedBad w r s) :
    LeafCtx.Sound ctx w r s := by
  unfold mkLeafCtx at hmk
  by_cases hbox : b.wrl ≤ b.wrh ∧ b.wil ≤ b.wih ∧ 0 < b.rl ∧ b.rl ≤ b.rh ∧ b.sl ≤ b.sh
  · have hfalse : ¬ ((!decide (b.wrl ≤ b.wrh ∧ b.wil ≤ b.wih ∧ 0 < b.rl ∧
        b.rl ≤ b.rh ∧ b.sl ≤ b.sh)) = true) := by simp [hbox]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)] at hmk
    set w0 : CPt := ⟨divFloorBy (b.wrl + b.wrh) 2, divFloorBy (b.wil + b.wih) 2⟩
    set dwR := max (w0.re - b.wrl) (b.wrh - w0.re); set dwI := max (w0.im - b.wil) (b.wih - w0.im)
    set radW := isqrtCeil (dwR * dwR + dwI * dwI); set w0Lo := cAbsFloor w0
    set w0Hi := cAbsCeil w0; set wAbsLo := max 0 (w0Lo - radW); set wAbsHi := w0Hi + radW
    set omw := cSub ⟨S, 0⟩ w0; set dHi := cAbsCeil omw + radW
    set l0 := cSub ptLam (cMulApprox ptMu w0)
    set lLoBox := cAbsFloor l0 - (errLam + 4 + divCeil (errMu * (w0Hi + radW) + invLHi * radW))
    set r0 := cSub ptMu (cMulApprox ptLam w0)
    set rLoBox := cAbsFloor r0 - (errMu + 4 + divCeil (errLam * (w0Hi + radW) + lHi * radW))
    set rMid := divFloorBy (b.rl + b.rh) 2; set irMid := divFloorBy (S * S) rMid
    set r2Lo := divFloor (rMid * rMid); set r2Hi := divCeil (rMid * rMid)
    set ir2Lo := divFloor (irMid * irMid); set ir2Hi := divCeil ((irMid + 1) * (irMid + 1))
    set scaleFac := max r2Hi ir2Hi; set rhoLo := divFloorBy (b.rl * S) rMid
    set rhoHi := divCeilBy (b.rh * S) rMid; set irhoLo := divFloorBy (rMid * S) b.rh
    set irhoHi := divCeilBy (rMid * S) b.rl; set s0 := divFloorBy (b.sl + b.sh) 2
    set ds := max (s0 - b.sl) (b.sh - s0)
    set sMinSq := if b.sl ≤ 0 ∧ 0 ≤ b.sh then 0
      else min (divFloor (b.sl * b.sl)) (divFloor (b.sh * b.sh))
    set s0Sq := divFloor (s0 * s0); set denLo := isqrtFloor ((S + sMinSq) * (S + s0Sq))
    by_cases hden : denLo ≤ 0
    · rw [ite_eq_left hden] at hmk; simp at hmk
    · rw [ite_eq_right hden] at hmk; push Not at hden
      set uErr := divCeilBy (2 * ds * S) denLo; set s0SqEx := s0 * s0; set denEx := S * S + s0SqEx
      set t0B : CPt := ⟨divFloorBy ((S * S - s0SqEx) * S) denEx,
        divFloorBy (2 * s0 * S * S) denEx⟩
      set radT := max (rhoHi - S) (S - rhoLo) + uErr + 2
      set t0Hi := cAbsCeil t0B; set u0B := cMulApprox w0 (cConj t0B)
      set radU := divCeil (radW * irhoHi +
        w0Hi * (max (irhoHi - S) (S - irhoLo) + uErr + 2)) + 3
      set u0Hi := cAbsCeil u0B
      set wNsqLo := divFloor (wAbsLo * wAbsLo); set wNsqHi := min S (divCeil (wAbsHi * wAbsHi))
      set irhoLo2 := divFloor (irhoLo * irhoLo); set irhoHi2 := divCeil (irhoHi * irhoHi)
      set rhoLo2 := divFloor (rhoLo * rhoLo); set rhoHi2 := divCeil (rhoHi * rhoHi)
      set wqCqLo := divFloor (divFloor (wNsqLo * deltaSqLo) * irhoLo2)
      set wpCpLo := divFloor (rhoLo2 * deltaSqLo)
      by_cases hwq : wqCqLo ≤ 0 ∨ wpCpLo ≤ 0
      · rw [ite_eq_left hwq] at hmk; simp at hmk
      · rw [ite_eq_right hwq] at hmk; push Not at hwq
        have hctx := Option.some.inj hmk
        subst hctx
        have hrMid_pos : 0 < rMid := by
          have h2 := lt_divFloorBy_add_one (a := b.rl + b.rh) (b := 2) (by omega)
          have h2i : b.rl + b.rh < (rMid + 1) * 2 := by exact_mod_cast h2
          omega
        set rM : ℝ := (rMid : ℝ) / (S : ℝ)
        have hrM_pos : 0 < rM := div_pos (by exact_mod_cast hrMid_pos) sPos
        set t : ℂ := (r : ℂ) * weierU s
        set tb : ℂ := t / (rM : ℂ); set ub : ℂ := (rM : ℂ) * (w / t)
        set rho : ℝ := r / rM
        have hrho_pos : 0 < rho := div_pos hred.2.1 hrM_pos
        have htb_eq : tb = (rho : ℂ) * weierU s := by dsimp only [tb, t, rho]; push_cast; ring
        have hub_eq : ub = w * ((rho⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (weierU s) := by
          have hrc : (rM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrM_pos.ne'
          have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hred.2.1.ne'
          dsimp only [ub, t, rho]; rw [div_mul_eq_div_div, div_eq_mul_inv, weierU_inv]
          push_cast; field_simp [hrc, hr0]
        have htb_norm : ‖tb‖ = rho := by
          rw [htb_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrho_pos.le,
            weierU_norm, mul_one]
        have hub_norm : ‖ub‖ = ‖w‖ * rho⁻¹ := by
          rw [hub_eq, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hrho_pos.le), Complex.norm_conj,
            weierU_norm, mul_one]
        have hr2Lo : (r2Lo : ℝ) / (S : ℝ) ≤ rM ^ 2 := by
          have h1 := div_le_div_of_nonneg_right (divFloor_le (rMid * rMid)) sPos.le
          have hrew : ((rMid * rMid : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = rM ^ 2 := by
            dsimp only [rM]; push_cast; ring
          linarith
        have hr2Hi : rM ^ 2 ≤ (r2Hi : ℝ) / (S : ℝ) := by
          have h1 := div_le_div_of_nonneg_right (le_divCeil (rMid * rMid)) sPos.le
          have hrew : ((rMid * rMid : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = rM ^ 2 := by
            dsimp only [rM]; push_cast; ring
          linarith
        have hir_lo : (irMid : ℝ) / (S : ℝ) ≤ rM⁻¹ := by
          dsimp only [rM]; rw [inv_div]
          have h1 := divFloorBy_le (a := S * S) hrMid_pos
          have h1' : (irMid : ℝ) * (rMid : ℝ) ≤ (S : ℝ) * (S : ℝ) := by
            simpa [irMid, Int.cast_mul] using h1
          rw [div_le_div_iff₀ sPos (by exact_mod_cast hrMid_pos)]; linarith
        have hir_hi : rM⁻¹ ≤ ((irMid : ℝ) + 1) / (S : ℝ) := by
          dsimp only [rM]; rw [inv_div]
          have h1 := lt_divFloorBy_add_one (a := S * S) hrMid_pos
          have h1' : (S : ℝ) * (S : ℝ) < ((irMid : ℝ) + 1) * (rMid : ℝ) := by
            simpa [irMid, Int.cast_mul] using h1
          rw [div_le_div_iff₀ (by exact_mod_cast hrMid_pos) sPos]; linarith
        have hirMid_nn : 0 ≤ irMid := Int.ediv_nonneg (by unfold S; omega) hrMid_pos.le
        have hir2Lo : (ir2Lo : ℝ) / (S : ℝ) ≤ rM⁻¹ ^ 2 := by
          have h1 := div_le_div_of_nonneg_right (divFloor_le (irMid * irMid)) sPos.le
          have hrew : ((irMid * irMid : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              ((irMid : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
          have h2 := pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hirMid_nn) sPos.le) hir_lo 2
          linarith
        have hir2Hi : rM⁻¹ ^ 2 ≤ (ir2Hi : ℝ) / (S : ℝ) := by
          have h1 := div_le_div_of_nonneg_right (le_divCeil ((irMid + 1) * (irMid + 1))) sPos.le
          have hrew : (((irMid + 1) * (irMid + 1) : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              (((irMid : ℝ) + 1) / (S : ℝ)) ^ 2 := by push_cast; ring
          have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hrM_pos.le) hir_hi 2
          linarith
        have hscale : max (rM ^ 2) (rM⁻¹ ^ 2) ≤ (scaleFac : ℝ) / (S : ℝ) :=
          max_le (le_trans hr2Hi (div_le_div_of_nonneg_right
              (by exact_mod_cast le_max_left r2Hi ir2Hi) sPos.le))
            (le_trans hir2Hi (div_le_div_of_nonneg_right
              (by exact_mod_cast le_max_right r2Hi ir2Hi) sPos.le))
        have hrl_pos : 0 < b.rl := hbox.2.2.1
        have hrh_pos : 0 < b.rh := by omega
        have hrho_lo : (rhoLo : ℝ) / (S : ℝ) ≤ rho := by
          have h1 : (b.rl : ℝ) / (rMid : ℝ) ≤ rho := by
            dsimp only [rho, rM]; rw [div_div_eq_mul_div,
              div_le_div_iff₀ (by exact_mod_cast hrMid_pos) (by exact_mod_cast hrMid_pos)]
            have := hmem.2.2.2.2.1
            nlinarith [show (0 : ℝ) < (rMid : ℝ) by exact_mod_cast hrMid_pos]
          have h2 := divFloorBy_le (a := b.rl * S) hrMid_pos
          have h3 : (rhoLo : ℝ) / (S : ℝ) ≤ (b.rl : ℝ) / (rMid : ℝ) := by
            rw [div_le_div_iff₀ sPos (by exact_mod_cast hrMid_pos)]
            simpa [rhoLo, Int.cast_mul] using h2
          linarith
        have hrho_hi : rho ≤ (rhoHi : ℝ) / (S : ℝ) := by
          have h1 : rho ≤ (b.rh : ℝ) / (rMid : ℝ) := by
            dsimp only [rho, rM]; rw [div_div_eq_mul_div,
              div_le_div_iff₀ (by exact_mod_cast hrMid_pos) (by exact_mod_cast hrMid_pos)]
            have := hmem.2.2.2.2.2.1
            nlinarith [show (0 : ℝ) < (rMid : ℝ) by exact_mod_cast hrMid_pos]
          have h2 := le_divCeilBy (a := b.rh * S) hrMid_pos
          have h3 : (b.rh : ℝ) / (rMid : ℝ) ≤ (rhoHi : ℝ) / (S : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast hrMid_pos) sPos]
            simpa [rhoHi, Int.cast_mul] using h2
          linarith
        have hirho_lo : (irhoLo : ℝ) / (S : ℝ) ≤ rho⁻¹ := by
          have h1 : (rMid : ℝ) / (b.rh : ℝ) ≤ rho⁻¹ := by
            dsimp only [rho, rM]; rw [inv_div, div_div,
              div_le_div_iff₀ (by exact_mod_cast hrh_pos) (mul_pos sPos hred.2.1)]
            have := hmem.2.2.2.2.2.1
            nlinarith [show (0 : ℝ) < (rMid : ℝ) by exact_mod_cast hrMid_pos]
          have h2 := divFloorBy_le (a := rMid * S) hrh_pos
          have h3 : (irhoLo : ℝ) / (S : ℝ) ≤ (rMid : ℝ) / (b.rh : ℝ) := by
            rw [div_le_div_iff₀ sPos (by exact_mod_cast hrh_pos)]
            simpa [irhoLo, Int.cast_mul] using h2
          linarith
        have hirho_hi : rho⁻¹ ≤ (irhoHi : ℝ) / (S : ℝ) := by
          have h1 : rho⁻¹ ≤ (rMid : ℝ) / (b.rl : ℝ) := by
            dsimp only [rho, rM]; rw [inv_div, div_div,
              div_le_div_iff₀ (mul_pos sPos hred.2.1) (by exact_mod_cast hrl_pos)]
            have := hmem.2.2.2.2.1
            nlinarith [show (0 : ℝ) < (rMid : ℝ) by exact_mod_cast hrMid_pos]
          have h2 := le_divCeilBy (a := rMid * S) hrl_pos
          have h3 : (rMid : ℝ) / (b.rl : ℝ) ≤ (irhoHi : ℝ) / (S : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast hrl_pos) sPos]
            simpa [irhoHi, Int.cast_mul] using h2
          linarith
        have hw_mem : w0.Mem radW w := box_w_mem hmem
        have hrw_nn : 0 ≤ radW := isqrtCeil_nonneg _
        obtain ⟨huErr_nn, hweier_diff⟩ := weier_diff_bound hbox.2.2.2.2
          hmem.2.2.2.2.2.2.1 hmem.2.2.2.2.2.2.2 rfl rfl rfl rfl rfl hden rfl
        have ht0B_err : ‖weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC‖ ≤ (2 : ℝ) / (S : ℝ) :=
          weier_mid_err s0
        have ht_mem : t0B.Mem radT tb := by
          rw [cpt_mem_iff, htb_eq]
          have hsp : (rho : ℂ) * weierU s - t0B.toC =
              (((rho - 1 : ℝ) : ℂ) * weierU s) +
              ((weierU s - weierU ((s0 : ℝ) / (S : ℝ))) +
                (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC)) := by push_cast; ring
          rw [hsp]
          have t1 := norm_add_le (((rho - 1 : ℝ) : ℂ) * weierU s)
            ((weierU s - weierU ((s0 : ℝ) / (S : ℝ))) + (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC))
          have t2 := norm_add_le (weierU s - weierU ((s0 : ℝ) / (S : ℝ)))
            (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC)
          have hrho1 : ‖(((rho - 1 : ℝ) : ℂ) * weierU s)‖ ≤
              (max (rhoHi - S) (S - rhoLo) : ℝ) / (S : ℝ) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, weierU_norm, mul_one, abs_le]
            have hm1 : (rhoHi : ℝ) - (S : ℝ) ≤ (max (rhoHi - S) (S - rhoLo) : ℝ) := by
              exact_mod_cast le_max_left (rhoHi - S) (S - rhoLo)
            have hm2 : (S : ℝ) - (rhoLo : ℝ) ≤ (max (rhoHi - S) (S - rhoLo) : ℝ) := by
              exact_mod_cast le_max_right (rhoHi - S) (S - rhoLo)
            constructor
            · have : -(max (rhoHi - S) (S - rhoLo) : ℝ) / (S : ℝ) ≤ (rhoLo : ℝ) / (S : ℝ) - 1 := by
                rw [← div_self sPos.ne', ← sub_div]
                exact div_le_div_of_nonneg_right (by linarith) sPos.le
              rw [neg_div] at this; linarith
            · have : (rhoHi : ℝ) / (S : ℝ) - 1 ≤ (max (rhoHi - S) (S - rhoLo) : ℝ) / (S : ℝ) := by
                rw [← div_self sPos.ne', ← sub_div]
                exact div_le_div_of_nonneg_right (by linarith) sPos.le
              linarith
          have hcast : (radT : ℝ) / (S : ℝ) = (max (rhoHi - S) (S - rhoLo) : ℝ) / (S : ℝ) +
              (uErr : ℝ) / (S : ℝ) + (2 : ℝ) / (S : ℝ) := by dsimp only [radT]; push_cast; ring
          linarith
        have hrt_nn : 0 ≤ radT := by
          have : (0 : ℝ) ≤ (radT : ℝ) / (S : ℝ) := le_trans (norm_nonneg _) ht_mem
          have h2 : (0 : ℝ) ≤ (radT : ℝ) := by
            have := mul_nonneg this sPos.le; rwa [div_mul_cancel₀ _ sPos.ne'] at this
          exact_mod_cast h2
        have hu_mem : u0B.Mem radU ub := by
          rw [cpt_mem_iff, hub_eq]
          set z1 : ℂ := ((rho⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (weierU s)
          have hz1_norm : ‖z1‖ ≤ (irhoHi : ℝ) / (S : ℝ) := by
            dsimp only [z1]; rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hrho_pos.le), Complex.norm_conj,
              weierU_norm, mul_one]; exact hirho_hi
          have hz1_diff : ‖z1 - (cConj t0B).toC‖ ≤
              ((max (irhoHi - S) (S - irhoLo) + uErr + 2 : ℤ) : ℝ) / (S : ℝ) := by
            rw [cConj_toC]
            have hsp : z1 - starRingEnd ℂ t0B.toC =
                (((rho⁻¹ - 1 : ℝ) : ℂ) * starRingEnd ℂ (weierU s)) +
                (starRingEnd ℂ (weierU s - weierU ((s0 : ℝ) / (S : ℝ))) +
                  starRingEnd ℂ (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC)) := by
              dsimp only [z1]; simp only [map_sub]; push_cast; ring
            rw [hsp]
            have t1 := norm_add_le (((rho⁻¹ - 1 : ℝ) : ℂ) * starRingEnd ℂ (weierU s))
              (starRingEnd ℂ (weierU s - weierU ((s0 : ℝ) / (S : ℝ))) +
                starRingEnd ℂ (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC))
            have t2 := norm_add_le (starRingEnd ℂ (weierU s - weierU ((s0 : ℝ) / (S : ℝ))))
              (starRingEnd ℂ (weierU ((s0 : ℝ) / (S : ℝ)) - t0B.toC))
            simp only [Complex.norm_conj] at t2
            have hirho1 : ‖(((rho⁻¹ - 1 : ℝ) : ℂ) * starRingEnd ℂ (weierU s))‖ ≤
                (max (irhoHi - S) (S - irhoLo) : ℝ) / (S : ℝ) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
                weierU_norm, mul_one, abs_le]
              have hm1 : (irhoHi : ℝ) - (S : ℝ) ≤ (max (irhoHi - S) (S - irhoLo) : ℝ) := by
                exact_mod_cast le_max_left (irhoHi - S) (S - irhoLo)
              have hm2 : (S : ℝ) - (irhoLo : ℝ) ≤ (max (irhoHi - S) (S - irhoLo) : ℝ) := by
                exact_mod_cast le_max_right (irhoHi - S) (S - irhoLo)
              constructor
              · have : -(max (irhoHi - S) (S - irhoLo) : ℝ) / (S : ℝ) ≤
                    (irhoLo : ℝ) / (S : ℝ) - 1 := by
                  rw [← div_self sPos.ne', ← sub_div]
                  exact div_le_div_of_nonneg_right (by linarith) sPos.le
                rw [neg_div] at this; linarith
              · have : (irhoHi : ℝ) / (S : ℝ) - 1 ≤
                    (max (irhoHi - S) (S - irhoLo) : ℝ) / (S : ℝ) := by
                  rw [← div_self sPos.ne', ← sub_div]
                  exact div_le_div_of_nonneg_right (by linarith) sPos.le
                linarith
            have hcast : ((max (irhoHi - S) (S - irhoLo) + uErr + 2 : ℤ) : ℝ) / (S : ℝ) =
                (max (irhoHi - S) (S - irhoLo) : ℝ) / (S : ℝ) +
                (uErr : ℝ) / (S : ℝ) + (2 : ℝ) / (S : ℝ) := by push_cast; ring
            linarith
          have hsp : w * ((rho⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (weierU s) - u0B.toC =
              (w - w0.toC) * z1 + (w0.toC * (z1 - (cConj t0B).toC) +
                (w0.toC * (cConj t0B).toC - u0B.toC)) := by dsimp only [z1]; ring
          rw [hsp]
          have t1 := norm_add_le ((w - w0.toC) * z1)
            (w0.toC * (z1 - (cConj t0B).toC) + (w0.toC * (cConj t0B).toC - u0B.toC))
          have t2 := norm_add_le (w0.toC * (z1 - (cConj t0B).toC))
            (w0.toC * (cConj t0B).toC - u0B.toC)
          have h1 : ‖(w - w0.toC) * z1‖ ≤ (radW : ℝ) * (irhoHi : ℝ) / (S : ℝ) ^ 2 := by
            rw [norm_mul]
            have hw_d : ‖w - w0.toC‖ ≤ (radW : ℝ) / (S : ℝ) := hw_mem
            have := mul_le_mul hw_d hz1_norm (norm_nonneg z1)
              (div_nonneg (by exact_mod_cast hrw_nn) sPos.le)
            linarith [show (radW : ℝ) / (S : ℝ) * ((irhoHi : ℝ) / (S : ℝ)) =
              (radW : ℝ) * (irhoHi : ℝ) / (S : ℝ) ^ 2 by ring]
          have h2 : ‖w0.toC * (z1 - (cConj t0B).toC)‖ ≤
              (w0Hi : ℝ) * ((max (irhoHi - S) (S - irhoLo) + uErr + 2 : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
            rw [norm_mul]
            have := mul_le_mul (le_cAbsCeil w0) hz1_diff (norm_nonneg _)
              (div_nonneg (by exact_mod_cast cAbsCeil_nonneg w0) sPos.le)
            linarith [show (w0Hi : ℝ) / (S : ℝ) *
              (((max (irhoHi - S) (S - irhoLo) + uErr + 2 : ℤ) : ℝ) / (S : ℝ)) =
              (w0Hi : ℝ) * ((max (irhoHi - S) (S - irhoLo) + uErr + 2 : ℤ) : ℝ) / (S : ℝ) ^ 2 by
              ring]
          have h3 := cMulApprox_err w0 (cConj t0B)
          have h3' : (3 / 2 : ℝ) / (S : ℝ) ≤ (3 : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) sPos.le
          have hceil := div_le_div_of_nonneg_right
            (le_divCeil (radW * irhoHi +
              w0Hi * (max (irhoHi - S) (S - irhoLo) + uErr + 2))) sPos.le
          have hrew : ((radW * irhoHi +
              w0Hi * (max (irhoHi - S) (S - irhoLo) + uErr + 2) : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              (radW : ℝ) * (irhoHi : ℝ) / (S : ℝ) ^ 2 +
              (w0Hi : ℝ) * ((max (irhoHi - S) (S - irhoLo) + uErr + 2 : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
            push_cast; ring
          have hcast : (radU : ℝ) / (S : ℝ) =
              (divCeil (radW * irhoHi +
                w0Hi * (max (irhoHi - S) (S - irhoLo) + uErr + 2)) : ℝ) / (S : ℝ) +
              (3 : ℝ) / (S : ℝ) := by dsimp only [radU]; push_cast; ring
          linarith
        have hru_nn : 0 ≤ radU := by
          have : (0 : ℝ) ≤ (radU : ℝ) / (S : ℝ) := le_trans (norm_nonneg _) hu_mem
          have h2 : (0 : ℝ) ≤ (radU : ℝ) := by
            have := mul_nonneg this sPos.le; rwa [div_mul_cancel₀ _ sPos.ne'] at this
          exact_mod_cast h2
        have hw_d : ‖w - w0.toC‖ ≤ (radW : ℝ) / (S : ℝ) := hw_mem
        have hd_hi : ‖1 - w‖ ≤ (dHi : ℝ) / (S : ℝ) := by
          have hsp : 1 - w = omw.toC - (w - w0.toC) := by
            simp only [omw, cSub_toC]
            have h1 : (⟨S, 0⟩ : CPt).toC = 1 := by apply Complex.ext <;> simp [CPt.toC, sPos.ne']
            rw [h1]; ring
          rw [hsp]
          have htri := norm_sub_le omw.toC (w - w0.toC)
          have hcl := le_cAbsCeil omw
          dsimp only [dHi]; push_cast; rw [add_div]; linarith
        have hw_lo : (wAbsLo : ℝ) / (S : ℝ) ≤ ‖w‖ := by
          by_cases h0 : w0Lo - radW ≤ 0
          · rw [show wAbsLo = 0 from max_eq_left h0]; simp [norm_nonneg]
          · push Not at h0
            rw [show wAbsLo = w0Lo - radW from max_eq_right h0.le]
            have hrev : ‖w0.toC‖ - ‖w - w0.toC‖ ≤ ‖w‖ := by
              have h1 := norm_add_le w (w0.toC - w)
              rw [add_sub_cancel, norm_sub_rev] at h1; linarith
            have hfl := cAbsFloor_le w0; push_cast; rw [sub_div]; linarith
        have hw_hi : ‖w‖ ≤ (wAbsHi : ℝ) / (S : ℝ) := by
          have htri : ‖w‖ ≤ ‖w0.toC‖ + ‖w - w0.toC‖ := by
            simpa [add_sub_cancel] using norm_add_le w0.toC (w - w0.toC)
          have hcl := le_cAbsCeil w0; dsimp only [wAbsHi]; push_cast; rw [add_div]; linarith
        have hrhoLo_nn : 0 ≤ rhoLo :=
          Int.ediv_nonneg (by unfold S; nlinarith [hrl_pos]) hrMid_pos.le
        have hirhoLo_nn : 0 ≤ irhoLo :=
          Int.ediv_nonneg (by unfold S; nlinarith [hrMid_pos]) hrh_pos.le
        have hrhoLo2 : (rhoLo2 : ℝ) / (S : ℝ) ≤ rho ^ 2 := by
          have h1 := div_le_div_of_nonneg_right (divFloor_le (rhoLo * rhoLo)) sPos.le
          have hrew : ((rhoLo * rhoLo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              ((rhoLo : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
          have h2 := pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hrhoLo_nn) sPos.le) hrho_lo 2
          linarith
        have hrhoHi2 : rho ^ 2 ≤ (rhoHi2 : ℝ) / (S : ℝ) := by
          have h1 := div_le_div_of_nonneg_right (le_divCeil (rhoHi * rhoHi)) sPos.le
          have hrew : ((rhoHi * rhoHi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              ((rhoHi : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
          have h2 := pow_le_pow_left₀ hrho_pos.le hrho_hi 2
          linarith
        have hirhoLo2 : (irhoLo2 : ℝ) / (S : ℝ) ≤ rho⁻¹ ^ 2 := by
          have h1 := div_le_div_of_nonneg_right (divFloor_le (irhoLo * irhoLo)) sPos.le
          have hrew : ((irhoLo * irhoLo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              ((irhoLo : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
          have h2 := pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hirhoLo_nn) sPos.le) hirho_lo 2
          linarith
        have hirhoHi2 : rho⁻¹ ^ 2 ≤ (irhoHi2 : ℝ) / (S : ℝ) := by
          have h1 := div_le_div_of_nonneg_right (le_divCeil (irhoHi * irhoHi)) sPos.le
          have hrew : ((irhoHi * irhoHi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              ((irhoHi : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
          have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hrho_pos.le) hirho_hi 2
          linarith
        have hwNsqLo : (wNsqLo : ℝ) / (S : ℝ) ≤ ‖w‖ ^ 2 := by
          have h1 := div_le_div_of_nonneg_right (divFloor_le (wAbsLo * wAbsLo)) sPos.le
          have hrew : ((wAbsLo * wAbsLo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
              ((wAbsLo : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
          have hnn : 0 ≤ wAbsLo := le_max_left _ _
          have h2 := pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hnn) sPos.le) hw_lo 2
          linarith
        have hwNsqHi : ‖w‖ ^ 2 ≤ (wNsqHi : ℝ) / (S : ℝ) := by
          have hle1 : ‖w‖ ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (norm_nonneg w) hred.1 2; simpa using this
          have hle2 : ‖w‖ ^ 2 ≤ (divCeil (wAbsHi * wAbsHi) : ℝ) / (S : ℝ) := by
            have h1 := div_le_div_of_nonneg_right (le_divCeil (wAbsHi * wAbsHi)) sPos.le
            have hrew : ((wAbsHi * wAbsHi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                ((wAbsHi : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
            have h2 := pow_le_pow_left₀ (norm_nonneg w) hw_hi 2
            linarith
          dsimp only [wNsqHi]
          by_cases hm : S ≤ divCeil (wAbsHi * wAbsHi)
          · rw [min_eq_left hm, div_self sPos.ne']; exact hle1
          · rw [min_eq_right (le_of_not_ge hm)]; exact hle2
        exact
          { hrMid_pos := hrMid_pos
            hirMid_eq := rfl
            hr2Lo := hr2Lo
            hir2Lo := hir2Lo
            hscale := hscale
            hw_mem := hw_mem
            ht_mem := by dsimp only; rwa [← Complex.ofReal_div]
            hu_mem := by dsimp only; rwa [← Complex.ofReal_div]
            hrw_nn := hrw_nn
            hrt_nn := hrt_nn
            hru_nn := hru_nn
            hw0_hi := le_cAbsCeil w0
            ht0_hi := le_cAbsCeil t0B
            hu0_hi := le_cAbsCeil u0B
            hd_hi := hd_hi
            hl_lo := linear_lo_bound mem_ptLam mem_ptMu hw_mem muC_norm_le (le_cAbsCeil w0)
              (by decide) hrw_nn
            hr_lo := linear_lo_bound mem_ptMu mem_ptLam hw_mem lamC_norm_bounds.2 (le_cAbsCeil w0)
              (by decide) hrw_nn
            hkHi_sq := by simpa [Int.cast_mul] using le_isqrtCeil_sq (_ * S)
            hkHi_nn := isqrtCeil_nonneg _
            hlHi_sq := by simpa [Int.cast_mul] using le_isqrtCeil_sq (_ * S)
            hlHi_nn := isqrtCeil_nonneg _
            hK_univ := by
              intro v h1 h2
              dsimp only at h1 h2 ⊢
              rw [← Complex.ofReal_div] at h1 h2
              exact cramer_K_bound hrho_pos hub_norm hd_hi hwNsqLo
                (Int.ediv_nonneg (mul_self_nonneg _) (by unfold S; omega)) hwNsqHi hirhoLo2
                (Int.ediv_nonneg (mul_self_nonneg _) (by unfold S; omega)) hirhoHi2 rfl hwq.1 v
                h1 h2
            hL_univ := by
              intro v h1 h2
              dsimp only at h1 h2 ⊢
              rw [← Complex.ofReal_div] at h1 h2
              exact cramer_L_bound htb_norm hd_hi hrhoLo2 hrhoHi2 rfl hwq.2 v h1 h2 }
  · have htrue : (!decide (b.wrl ≤ b.wrh ∧ b.wil ≤ b.wih ∧ 0 < b.rl ∧
        b.rl ≤ b.rh ∧ b.sl ≤ b.sh)) = true := by simp [hbox]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd htrue h)] at hmk
    exact absurd hmk (by simp)


end Depth1.CoverSound
end
