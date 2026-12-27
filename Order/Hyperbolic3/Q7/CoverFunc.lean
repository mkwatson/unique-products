/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverArith

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Precomputed bilinear functionals (`PhiFunc`) for fast kernel pool filtering

For fixed balanced cell matrices `L, R` and a parameter box around `(w, t_b, u_b)`, the pairing
functional `M ↦ phiExact (L * balMat(M, rM) * R) w tb ub` (or with `balMat(M⁻¹, rM)`) is linear
in the four entries of `M`. Precomputing its four complex coefficients `f00, f01, f10, f11` and
error weights once per cell replaces per-entry matrix scaling and multiplication with a single
16-multiply integer dot product (`funcKills`) inside the kernel verifier.
-/

@[expose] public section

namespace Depth1.CoverFunc

open Complex Matrix Depth1 Depth1.CoverPool Depth1.CoverArith
open Depth1.Approx (S)

/-- Precomputed linear functional `M ↦ ∑ M_ij F_ij` at scale `S`, with certified error weights. -/
structure PhiFunc where
  /-- Functional coefficient on the `(0, 0)` entry of `M`. -/
  f00 : CPt
  /-- Functional coefficient on the `(0, 1)` entry of `M`. -/
  f01 : CPt
  /-- Functional coefficient on the `(1, 0)` entry of `M`. -/
  f10 : CPt
  /-- Functional coefficient on the `(1, 1)` entry of `M`. -/
  f11 : CPt
  /-- Certified error weight on the `(0, 0)` entry. -/
  ef00 : ℤ
  /-- Certified error weight on the `(0, 1)` entry. -/
  ef01 : ℤ
  /-- Certified error weight on the `(1, 0)` entry. -/
  ef10 : ℤ
  /-- Certified error weight on the `(1, 1)` entry. -/
  ef11 : ℤ
  /-- Threshold `dHi · S` for the fast short-circuit check. -/
  dHiS : ℤ
  /-- First-order radius coefficient on `e.err`. -/
  c1 : ℤ
  deriving DecidableEq

/-- Rank-1 matrix enclosure for `(a, b) ↦ L(a, i) * R(j, b)`. -/
def mkRank1 (Le Re : MPtE) (i j : Fin 2) : MPtE :=
  let L := Le.1; let eL := Le.2; let R := Re.1; let eR := Re.2
  let l0 := if i = 0 then L.m00 else L.m01
  let l1 := if i = 0 then L.m10 else L.m11
  let r0 := if j = 0 then R.m00 else R.m10
  let r1 := if j = 0 then R.m01 else R.m11
  let k00 := cMulApprox l0 r0; let k01 := cMulApprox l0 r1
  let k10 := cMulApprox l1 r0; let k11 := cMulApprox l1 r1
  let maxL := max (cAbsOct l0) (cAbsOct l1)
  let maxR := max (cAbsOct r0) (cAbsOct r1)
  let eK := divCeil (maxL * eR + maxR * eL + eL * eR) + 2
  (⟨k00, k01, k10, k11⟩, eK)

private lemma rank1_entry_mem {a b : ℂ} {p q : CPt} {eL eR maxL maxR : ℤ}
    (heL : 0 ≤ eL) (_heR : 0 ≤ eR) (ha : p.Mem eL a) (hb : q.Mem eR b)
    (hL : cAbsOct p ≤ maxL) (hR : cAbsOct q ≤ maxR) :
    (cMulApprox p q).Mem (divCeil (maxL * eR + maxR * eL + eL * eR) + 2) (a * b) := by
  rw [cpt_mem_iff] at ha hb ⊢
  have hsp : a * b - (cMulApprox p q).toC =
      (p.toC * (b - q.toC) + (a - p.toC) * q.toC) +
      ((a - p.toC) * (b - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC)) := by ring
  rw [hsp]
  have t1 := norm_add_le (p.toC * (b - q.toC) + (a - p.toC) * q.toC)
    ((a - p.toC) * (b - q.toC) + (p.toC * q.toC - (cMulApprox p q).toC))
  have t2 := norm_add_le (p.toC * (b - q.toC)) ((a - p.toC) * q.toC)
  have t3 := norm_add_le ((a - p.toC) * (b - q.toC)) (p.toC * q.toC - (cMulApprox p q).toC)
  have h1 : ‖p.toC * (b - q.toC)‖ ≤ (maxL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    have hp : ‖p.toC‖ ≤ (maxL : ℝ) / (S : ℝ) :=
      le_trans (le_cAbsOct p) (div_le_div_of_nonneg_right (by exact_mod_cast hL) sPos.le)
    have hnn : (0 : ℝ) ≤ (maxL : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast le_trans (cAbsOct_nonneg p) hL) sPos.le
    have := mul_le_mul hp hb (norm_nonneg _) hnn
    linarith [show (maxL : ℝ) / (S : ℝ) * ((eR : ℝ) / (S : ℝ)) =
      (maxL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 by ring]
  have h2 : ‖(a - p.toC) * q.toC‖ ≤ (maxR : ℝ) * (eL : ℝ) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    have hq : ‖q.toC‖ ≤ (maxR : ℝ) / (S : ℝ) :=
      le_trans (le_cAbsOct q) (div_le_div_of_nonneg_right (by exact_mod_cast hR) sPos.le)
    have := mul_le_mul ha hq (norm_nonneg _) (div_nonneg (by exact_mod_cast heL) sPos.le)
    linarith [show (eL : ℝ) / (S : ℝ) * ((maxR : ℝ) / (S : ℝ)) =
      (maxR : ℝ) * (eL : ℝ) / (S : ℝ) ^ 2 by ring]
  have h3 : ‖(a - p.toC) * (b - q.toC)‖ ≤ (eL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    have := mul_le_mul ha hb (norm_nonneg _) (div_nonneg (by exact_mod_cast heL) sPos.le)
    linarith [show (eL : ℝ) / (S : ℝ) * ((eR : ℝ) / (S : ℝ)) =
      (eL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 by ring]
  have h4 := cMulApprox_err p q
  have hdiv : (maxL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 + (maxR : ℝ) * (eL : ℝ) / (S : ℝ) ^ 2 +
      (eL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 ≤
      (divCeil (maxL * eR + maxR * eL + eL * eR) : ℝ) / (S : ℝ) := by
    have hrew : (maxL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 + (maxR : ℝ) * (eL : ℝ) / (S : ℝ) ^ 2 +
        (eL : ℝ) * (eR : ℝ) / (S : ℝ) ^ 2 =
        (((maxL * eR + maxR * eL + eL * eR : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
    rw [hrew]; exact div_le_div_of_nonneg_right (le_divCeil _) sPos.le
  have h5 : (3 / 2 : ℝ) / (S : ℝ) ≤ (2 : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) sPos.le
  have hcast : ((divCeil (maxL * eR + maxR * eL + eL * eR) + 2 : ℤ) : ℝ) / (S : ℝ) =
      (divCeil (maxL * eR + maxR * eL + eL * eR) : ℝ) / (S : ℝ) + (2 : ℝ) / (S : ℝ) := by
    push_cast; ring
  linarith

lemma mkRank1_sound {Le Re : MPtE} {L R : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : Le.Mem L) (hR : Re.Mem R) (i j : Fin 2) :
    (mkRank1 Le Re i j).Mem (Matrix.of fun a b ↦ L a i * R j b) := by
  dsimp only [mkRank1]
  set l0 := if i = 0 then Le.1.m00 else Le.1.m01
  set l1 := if i = 0 then Le.1.m10 else Le.1.m11
  set r0 := if j = 0 then Re.1.m00 else Re.1.m10
  set r1 := if j = 0 then Re.1.m01 else Re.1.m11
  have hl0 : l0.Mem Le.2 (L 0 i) := by fin_cases i <;> simp [l0, hL.2.1, hL.2.2.1]
  have hl1 : l1.Mem Le.2 (L 1 i) := by fin_cases i <;> simp [l1, hL.2.2.2.1, hL.2.2.2.2]
  have hr0 : r0.Mem Re.2 (R j 0) := by fin_cases j <;> simp [r0, hR.2.1, hR.2.2.2.1]
  have hr1 : r1.Mem Re.2 (R j 1) := by fin_cases j <;> simp [r1, hR.2.2.1, hR.2.2.2.2]
  have heK_nn : 0 ≤ divCeil (max (cAbsOct l0) (cAbsOct l1) * Re.2 +
      max (cAbsOct r0) (cAbsOct r1) * Le.2 + Le.2 * Re.2) + 2 := by
    have h1 : 0 ≤ max (cAbsOct l0) (cAbsOct l1) :=
      le_trans (cAbsOct_nonneg _) (le_max_left _ _)
    have h2 : 0 ≤ max (cAbsOct r0) (cAbsOct r1) :=
      le_trans (cAbsOct_nonneg _) (le_max_left _ _)
    have h3 : 0 ≤ max (cAbsOct l0) (cAbsOct l1) * Re.2 +
        max (cAbsOct r0) (cAbsOct r1) * Le.2 + Le.2 * Re.2 := by nlinarith [hL.1, hR.1]
    have h4 := le_divCeil (max (cAbsOct l0) (cAbsOct l1) * Re.2 +
      max (cAbsOct r0) (cAbsOct r1) * Le.2 + Le.2 * Re.2)
    have h5 : (0 : ℝ) ≤ (divCeil (max (cAbsOct l0) (cAbsOct l1) * Re.2 +
        max (cAbsOct r0) (cAbsOct r1) * Le.2 + Le.2 * Re.2) : ℝ) :=
      le_trans (div_nonneg (by exact_mod_cast h3) sPos.le) h4
    have h6 : (0 : ℤ) ≤ divCeil (max (cAbsOct l0) (cAbsOct l1) * Re.2 +
        max (cAbsOct r0) (cAbsOct r1) * Le.2 + Le.2 * Re.2) := by exact_mod_cast h5
    omega
  refine ⟨heK_nn, ?_, ?_, ?_, ?_⟩
  · simpa using rank1_entry_mem hL.1 hR.1 hl0 hr0 (le_max_left _ _) (le_max_left _ _)
  · simpa using rank1_entry_mem hL.1 hR.1 hl0 hr1 (le_max_left _ _) (le_max_right _ _)
  · simpa using rank1_entry_mem hL.1 hR.1 hl1 hr0 (le_max_right _ _) (le_max_left _ _)
  · simpa using rank1_entry_mem hL.1 hR.1 hl1 hr1 (le_max_right _ _) (le_max_right _ _)

/-- Precompute the linear functional `PhiFunc` for `M ↦ phiExact (L * B * R) w tb ub`, where
`B = balMat M rM` when `isInv = false` and `B = balMat M⁻¹ rM` when `isInv = true`. -/
def mkPhiFunc (Le Re : MPtE) (isInv : Bool) (rMid irMid : ℤ)
    (w0 t0B u0B : CPt) (radW radT radU w0Hi t0Hi u0Hi dHi : ℤ) : PhiFunc :=
  let k00 := mkRank1 Le Re 0 0; let k01 := mkRank1 Le Re 0 1
  let k10 := mkRank1 Le Re 1 0; let k11 := mkRank1 Le Re 1 1
  let v00 := phiVal k00.1 w0 t0B u0B; let e00 := phiErr k00 radW radT radU w0Hi t0Hi u0Hi
  let v01 := phiVal k01.1 w0 t0B u0B; let e01 := phiErr k01 radW radT radU w0Hi t0Hi u0Hi
  let v10 := phiVal k10.1 w0 t0B u0B; let e10 := phiErr k10 radW radT radU w0Hi t0Hi u0Hi
  let v11 := phiVal k11.1 w0 t0B u0B; let e11 := phiErr k11 radW radT radU w0Hi t0Hi u0Hi
  let g00 := if isInv then v11 else v00; let eg00 := if isInv then e11 else e00
  let g01 := if isInv then cNeg v01 else v01; let eg01 := e01
  let g10 := if isInv then cNeg v10 else v10; let eg10 := e10
  let g11 := if isInv then v00 else v11; let eg11 := if isInv then e00 else e11
  let f00 := g00; let ef00 := eg00
  let f01 : CPt := ⟨divFloor (g01.re * rMid), divFloor (g01.im * rMid)⟩
  let ef01 := divCeil (eg01 * rMid) + 2
  let f10 : CPt := ⟨divFloor (g10.re * irMid), divFloor (g10.im * irMid)⟩
  let ef10 := divCeil (eg10 * (irMid + 1)) + divCeil (cAbsOct g10) + 2
  let f11 := g11; let ef11 := eg11
  let c1 := (cAbsOct f00 + ef00) + (cAbsOct f01 + ef01) +
    (cAbsOct f10 + ef10) + (cAbsOct f11 + ef11)
  ⟨f00, f01, f10, f11, ef00, ef01, ef10, ef11, S * dHi, c1⟩

/-- Zero-division fast filter: checks `‖∑ M_ij F_ij‖ > dHi / S` using only integer products. -/
def funcKills (F : PhiFunc) (e : PoolEntry) : Bool :=
  let m := e.m
  let a00 : ℤ := (m.m00.re.natAbs + m.m00.im.natAbs : ℕ)
  let a01 : ℤ := (m.m01.re.natAbs + m.m01.im.natAbs : ℕ)
  let a10 : ℤ := (m.m10.re.natAbs + m.m10.im.natAbs : ℕ)
  let a11 : ℤ := (m.m11.re.natAbs + m.m11.im.natAbs : ℕ)
  let rhs := F.dHiS + a00 * F.ef00 + a01 * F.ef01 + a10 * F.ef10 + a11 * F.ef11 + e.err * F.c1
  if rhs < 0 then false
  else
    let re := m.m00.re * F.f00.re - m.m00.im * F.f00.im +
              m.m01.re * F.f01.re - m.m01.im * F.f01.im +
              m.m10.re * F.f10.re - m.m10.im * F.f10.im +
              m.m11.re * F.f11.re - m.m11.im * F.f11.im
    let rn := rhs.toNat
    if re.natAbs > rn then true
    else
      let im := m.m00.re * F.f00.im + m.m00.im * F.f00.re +
                m.m01.re * F.f01.im + m.m01.im * F.f01.re +
                m.m10.re * F.f10.im + m.m10.im * F.f10.re +
                m.m11.re * F.f11.im + m.m11.im * F.f11.re
      if im.natAbs > rn then true
      else decide (re * re + im * im > rhs * rhs)

private lemma phiExact_bilinear (L B R : Matrix (Fin 2) (Fin 2) ℂ) (w tb ub : ℂ) :
    phiExact (L * B * R) w tb ub =
      B 0 0 * phiExact (Matrix.of fun a b ↦ L a 0 * R 0 b) w tb ub +
      B 0 1 * phiExact (Matrix.of fun a b ↦ L a 0 * R 1 b) w tb ub +
      B 1 0 * phiExact (Matrix.of fun a b ↦ L a 1 * R 0 b) w tb ub +
      B 1 1 * phiExact (Matrix.of fun a b ↦ L a 1 * R 1 b) w tb ub := by
  simp only [phiExact, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  ring

private lemma cpt_norm_le_l1 (p : CPt) :
    ‖p.toC‖ ≤ (((p.re.natAbs + p.im.natAbs : ℕ) : ℤ) : ℝ) / (S : ℝ) := by
  have h1 : ‖p.toC‖ ≤ |p.toC.re| + |p.toC.im| := Complex.norm_le_abs_re_add_abs_im p.toC
  have hre : |p.toC.re| = (p.re.natAbs : ℝ) / (S : ℝ) := by
    simp only [CPt.toC, abs_div, abs_of_pos sPos]
    congr 1; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have him : |p.toC.im| = (p.im.natAbs : ℝ) / (S : ℝ) := by
    simp only [CPt.toC, abs_div, abs_of_pos sPos]
    congr 1; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hre, him, ← add_div] at h1
  simpa [Nat.cast_add] using h1

private lemma term_err_le {mF Fval : ℂ} {mp fp : CPt} {eM eF : ℤ}
    (hM : mp.Mem eM mF) (hF : fp.Mem eF Fval) (_heF : 0 ≤ eF) (heM : 0 ≤ eM) :
    ‖mF * Fval - mp.toC * fp.toC‖ ≤
      ((((mp.re.natAbs + mp.im.natAbs : ℕ) : ℤ) : ℝ) * (eF : ℝ) +
        (eM : ℝ) * ((cAbsOct fp : ℝ) + (eF : ℝ))) / (S : ℝ) ^ 2 := by
  rw [cpt_mem_iff] at hM hF
  have hsp : mF * Fval - mp.toC * fp.toC =
      mp.toC * (Fval - fp.toC) + (mF - mp.toC) * Fval := by ring
  rw [hsp]
  have htri := norm_add_le (mp.toC * (Fval - fp.toC)) ((mF - mp.toC) * Fval)
  have hF_le : ‖Fval‖ ≤ ((cAbsOct fp : ℝ) + (eF : ℝ)) / (S : ℝ) := by
    have h1 : ‖Fval‖ ≤ ‖fp.toC‖ + ‖Fval - fp.toC‖ := by
      simpa [add_sub_cancel] using norm_add_le fp.toC (Fval - fp.toC)
    have h2 := le_cAbsOct fp
    rw [add_div]; linarith
  have h1 : ‖mp.toC * (Fval - fp.toC)‖ ≤
      ((((mp.re.natAbs + mp.im.natAbs : ℕ) : ℤ) : ℝ) * (eF : ℝ)) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    have hnn : (0 : ℝ) ≤ ((((mp.re.natAbs + mp.im.natAbs : ℕ) : ℤ) : ℝ)) / (S : ℝ) :=
      div_nonneg (by positivity) sPos.le
    have hm := mul_le_mul (cpt_norm_le_l1 mp) hF (norm_nonneg _) hnn
    linarith [show ((((mp.re.natAbs + mp.im.natAbs : ℕ) : ℤ) : ℝ)) / (S : ℝ) *
      ((eF : ℝ) / (S : ℝ)) =
      ((((mp.re.natAbs + mp.im.natAbs : ℕ) : ℤ) : ℝ) * (eF : ℝ)) / (S : ℝ) ^ 2 by ring]
  have h2 : ‖(mF - mp.toC) * Fval‖ ≤
      (eM : ℝ) * ((cAbsOct fp : ℝ) + (eF : ℝ)) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    have hm := mul_le_mul hM hF_le (norm_nonneg _) (div_nonneg (by exact_mod_cast heM) sPos.le)
    linarith [show (eM : ℝ) / (S : ℝ) * (((cAbsOct fp : ℝ) + (eF : ℝ)) / (S : ℝ)) =
      (eM : ℝ) * ((cAbsOct fp : ℝ) + (eF : ℝ)) / (S : ℝ) ^ 2 by ring]
  rw [add_div]; linarith

private lemma scale_rMid_mem {g : ℂ} {gp : CPt} {eg rMid : ℤ}
    (hg : gp.Mem eg g) (hr : 0 < rMid) :
    (⟨divFloor (gp.re * rMid), divFloor (gp.im * rMid)⟩ : CPt).Mem
      (divCeil (eg * rMid) + 2) ((((rMid : ℝ) / (S : ℝ) : ℝ) : ℂ) * g) := by
  rw [cpt_mem_iff] at hg ⊢
  set rR : ℝ := (rMid : ℝ) / (S : ℝ)
  have hrR_pos : 0 < rR := div_pos (by exact_mod_cast hr) sPos
  set q : CPt := ⟨divFloor (gp.re * rMid), divFloor (gp.im * rMid)⟩
  have hsp : (rR : ℂ) * g - q.toC = (rR : ℂ) * (g - gp.toC) + ((rR : ℂ) * gp.toC - q.toC) := by
    ring
  rw [hsp]
  have htri := norm_add_le ((rR : ℂ) * (g - gp.toC)) ((rR : ℂ) * gp.toC - q.toC)
  have h1 : ‖(rR : ℂ) * (g - gp.toC)‖ ≤ (divCeil (eg * rMid) : ℝ) / (S : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrR_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hg hrR_pos.le
    have hrew : rR * ((eg : ℝ) / (S : ℝ)) =
        (((eg * rMid : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by dsimp only [rR]; push_cast; ring
    rw [hrew] at hmul
    exact le_trans hmul (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
  have h2 := scale_cpt_err gp rMid
  have hcast : ((divCeil (eg * rMid) + 2 : ℤ) : ℝ) / (S : ℝ) =
      (divCeil (eg * rMid) : ℝ) / (S : ℝ) + (2 : ℝ) / (S : ℝ) := by push_cast; ring
  linarith

private lemma scale_irMid_mem {g : ℂ} {gp : CPt} {eg rMid irMid : ℤ}
    (hg : gp.Mem eg g) (heg : 0 ≤ eg) (hr : 0 < rMid) (hir : irMid = divFloorBy (S * S) rMid) :
    (⟨divFloor (gp.re * irMid), divFloor (gp.im * irMid)⟩ : CPt).Mem
      (divCeil (eg * (irMid + 1)) + divCeil (cAbsOct gp) + 2)
      (((((rMid : ℝ) / (S : ℝ))⁻¹ : ℝ) : ℂ) * g) := by
  rw [cpt_mem_iff] at hg ⊢
  set rR : ℝ := (rMid : ℝ) / (S : ℝ)
  set irR : ℝ := (irMid : ℝ) / (S : ℝ)
  have hrm_pos : (0 : ℝ) < (rMid : ℝ) := by exact_mod_cast hr
  have hrR_pos : 0 < rR := div_pos hrm_pos sPos
  set q : CPt := ⟨divFloor (gp.re * irMid), divFloor (gp.im * irMid)⟩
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
  have hsp : ((rR⁻¹ : ℝ) : ℂ) * g - q.toC = ((rR⁻¹ : ℝ) : ℂ) * (g - gp.toC) +
      (((rR⁻¹ - irR : ℝ) : ℂ) * gp.toC + ((irR : ℂ) * gp.toC - q.toC)) := by push_cast; ring
  rw [hsp]
  have t1 := norm_add_le (((rR⁻¹ : ℝ) : ℂ) * (g - gp.toC))
    (((rR⁻¹ - irR : ℝ) : ℂ) * gp.toC + ((irR : ℂ) * gp.toC - q.toC))
  have t2 := norm_add_le (((rR⁻¹ - irR : ℝ) : ℂ) * gp.toC) ((irR : ℂ) * gp.toC - q.toC)
  have h1 : ‖((rR⁻¹ : ℝ) : ℂ) * (g - gp.toC)‖ ≤ (divCeil (eg * (irMid + 1)) : ℝ) / (S : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrR_pos.le)]
    have hm1 := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hrR_pos.le)
    have hm2 := mul_le_mul_of_nonneg_right hinv_hi
      (div_nonneg (by exact_mod_cast heg : (0 : ℝ) ≤ (eg : ℝ)) sPos.le)
    have hrew : ((irMid : ℝ) + 1) / (S : ℝ) * ((eg : ℝ) / (S : ℝ)) =
        (((eg * (irMid + 1) : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
    rw [hrew] at hm2
    exact le_trans hm1 (le_trans hm2 (div_le_div_of_nonneg_right (le_divCeil _) sPos.le))
  have h2 : ‖((rR⁻¹ - irR : ℝ) : ℂ) * gp.toC‖ ≤ (divCeil (cAbsOct gp) : ℝ) / (S : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm := mul_le_mul hdiff_le (le_cAbsOct gp) (norm_nonneg _)
      (div_nonneg (by norm_num) sPos.le)
    have hrew : 1 / (S : ℝ) * ((cAbsOct gp : ℝ) / (S : ℝ)) =
        ((cAbsOct gp : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
    rw [hrew] at hm
    exact le_trans hm (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
  have h3 := scale_cpt_err gp irMid
  have hcast : ((divCeil (eg * (irMid + 1)) + divCeil (cAbsOct gp) + 2 : ℤ) : ℝ) / (S : ℝ) =
      (divCeil (eg * (irMid + 1)) : ℝ) / (S : ℝ) + (divCeil (cAbsOct gp) : ℝ) / (S : ℝ) +
      (2 : ℝ) / (S : ℝ) := by push_cast; ring
  linarith

private lemma funcKills_arith {rhs re im : ℤ}
    (hk : (if rhs < 0 then false else
      let rn := rhs.toNat
      if re.natAbs > rn then true else if im.natAbs > rn then true
      else decide (re * re + im * im > rhs * rhs)) = true) :
    0 ≤ rhs ∧ rhs * rhs < re * re + im * im := by
  by_cases hneg : rhs < 0
  · rw [ite_eq_left hneg] at hk; exact absurd hk Bool.false_ne_true
  · rw [ite_eq_right hneg] at hk; push Not at hneg
    refine ⟨hneg, ?_⟩
    have hrn : (rhs.toNat : ℤ) = rhs := Int.toNat_of_nonneg hneg
    by_cases hre : re.natAbs > rhs.toNat
    · have h1 : rhs < (re.natAbs : ℤ) := by omega
      have h2 : rhs * rhs < (re.natAbs : ℤ) * (re.natAbs : ℤ) := by nlinarith
      have h3 : (re.natAbs : ℤ) * (re.natAbs : ℤ) = re * re := by rw [← sq, Int.natAbs_sq, sq]
      nlinarith
    · rw [ite_eq_right hre] at hk
      by_cases him : im.natAbs > rhs.toNat
      · have h1 : rhs < (im.natAbs : ℤ) := by omega
        have h2 : rhs * rhs < (im.natAbs : ℤ) * (im.natAbs : ℤ) := by nlinarith
        have h3 : (im.natAbs : ℤ) * (im.natAbs : ℤ) = im * im := by rw [← sq, Int.natAbs_sq, sq]
        nlinarith
      · rw [ite_eq_right him] at hk
        simp only [decide_eq_true_eq] at hk; omega

private lemma cpt_mul_re (a b : CPt) :
    (a.toC * b.toC).re = ((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
  simp only [Complex.mul_re, CPt.toC]; push_cast; ring

private lemma cpt_mul_im (a b : CPt) :
    (a.toC * b.toC).im = ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
  simp only [Complex.mul_im, CPt.toC]; push_cast; ring

private lemma funcKills_core {F : PhiFunc} {e : PoolEntry} {M : Matrix (Fin 2) (Fin 2) ℂ}
    {F00 F01 F10 F11 : ℂ} {dHi : ℤ}
    (hM : MPtE.Mem (e.m, e.err) M)
    (hF00 : F.f00.Mem F.ef00 F00) (hF01 : F.f01.Mem F.ef01 F01)
    (hF10 : F.f10.Mem F.ef10 F10) (hF11 : F.f11.Mem F.ef11 F11)
    (hdHiS : F.dHiS = S * dHi)
    (hc1_eq : F.c1 = (cAbsOct F.f00 + F.ef00) + (cAbsOct F.f01 + F.ef01) +
      (cAbsOct F.f10 + F.ef10) + (cAbsOct F.f11 + F.ef11))
    (hk : funcKills F e = true) :
    (dHi : ℝ) / (S : ℝ) < ‖M 0 0 * F00 + M 0 1 * F01 + M 1 0 * F10 + M 1 1 * F11‖ := by
  have he_nn : ∀ {p : CPt} {err : ℤ} {z : ℂ}, p.Mem err z → 0 ≤ err := by
    intro p err z h
    have h1 : (0 : ℝ) ≤ (err : ℝ) / (S : ℝ) := le_trans (norm_nonneg _) h
    have h2 : (0 : ℝ) ≤ (err : ℝ) := by
      have := mul_nonneg h1 sPos.le; rwa [div_mul_cancel₀ _ sPos.ne'] at this
    exact_mod_cast h2
  set re : ℤ := e.m.m00.re * F.f00.re - e.m.m00.im * F.f00.im +
    e.m.m01.re * F.f01.re - e.m.m01.im * F.f01.im +
    e.m.m10.re * F.f10.re - e.m.m10.im * F.f10.im +
    e.m.m11.re * F.f11.re - e.m.m11.im * F.f11.im
  set im : ℤ := e.m.m00.re * F.f00.im + e.m.m00.im * F.f00.re +
    e.m.m01.re * F.f01.im + e.m.m01.im * F.f01.re +
    e.m.m10.re * F.f10.im + e.m.m10.im * F.f10.re +
    e.m.m11.re * F.f11.im + e.m.m11.im * F.f11.re
  set a00 : ℤ := ↑(e.m.m00.re.natAbs + e.m.m00.im.natAbs)
  set a01 : ℤ := ↑(e.m.m01.re.natAbs + e.m.m01.im.natAbs)
  set a10 : ℤ := ↑(e.m.m10.re.natAbs + e.m.m10.im.natAbs)
  set a11 : ℤ := ↑(e.m.m11.re.natAbs + e.m.m11.im.natAbs)
  set rhs : ℤ := F.dHiS + a00 * F.ef00 + a01 * F.ef01 + a10 * F.ef10 + a11 * F.ef11 + e.err * F.c1
  have hrhs_nn_and_gt : 0 ≤ rhs ∧ rhs * rhs < re * re + im * im :=
    funcKills_arith (by unfold funcKills at hk; exact hk)
  set approx : ℂ := e.m.m00.toC * F.f00.toC + e.m.m01.toC * F.f01.toC +
    e.m.m10.toC * F.f10.toC + e.m.m11.toC * F.f11.toC
  have happrox_re : approx.re = (re : ℝ) / (S : ℝ) ^ 2 := by
    simp only [approx, Complex.add_re, cpt_mul_re, ← add_div]
    congr 1; dsimp only [re]; push_cast; ring
  have happrox_im : approx.im = (im : ℝ) / (S : ℝ) ^ 2 := by
    simp only [approx, Complex.add_im, cpt_mul_im, ← add_div]
    congr 1; dsimp only [im]; push_cast; ring
  have happrox_gt : (rhs : ℝ) / (S : ℝ) ^ 2 < ‖approx‖ := by
    have hsq : ((rhs : ℝ) / (S : ℝ) ^ 2) ^ 2 < ‖approx‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, happrox_re, happrox_im]
      have hgt : ((rhs * rhs : ℤ) : ℝ) < ((re * re + im * im : ℤ) : ℝ) := by
        exact_mod_cast hrhs_nn_and_gt.2
      have hrew1 : ((rhs : ℝ) / (S : ℝ) ^ 2) ^ 2 =
          ((rhs * rhs : ℤ) : ℝ) / ((S : ℝ) ^ 2) ^ 2 := by push_cast; ring
      have hrew2 : (re : ℝ) / (S : ℝ) ^ 2 * ((re : ℝ) / (S : ℝ) ^ 2) +
          (im : ℝ) / (S : ℝ) ^ 2 * ((im : ℝ) / (S : ℝ) ^ 2) =
          ((re * re + im * im : ℤ) : ℝ) / ((S : ℝ) ^ 2) ^ 2 := by push_cast; ring
      rw [hrew1, hrew2]
      exact div_lt_div_of_pos_right hgt (sq_pos_of_pos (sq_pos_of_pos sPos))
    have hnn : (0 : ℝ) ≤ (rhs : ℝ) / (S : ℝ) ^ 2 :=
      div_nonneg (by exact_mod_cast hrhs_nn_and_gt.1) (sq_nonneg _)
    nlinarith [norm_nonneg approx]
  set exactVal : ℂ := M 0 0 * F00 + M 0 1 * F01 + M 1 0 * F10 + M 1 1 * F11
  have herr_le : ‖exactVal - approx‖ ≤
      ((a00 * F.ef00 + a01 * F.ef01 + a10 * F.ef10 + a11 * F.ef11 + e.err * F.c1 : ℤ) : ℝ) /
        (S : ℝ) ^ 2 := by
    have hsp : exactVal - approx =
        ((M 0 0 * F00 - e.m.m00.toC * F.f00.toC) + (M 0 1 * F01 - e.m.m01.toC * F.f01.toC)) +
        ((M 1 0 * F10 - e.m.m10.toC * F.f10.toC) + (M 1 1 * F11 - e.m.m11.toC * F.f11.toC)) := by
      dsimp only [exactVal, approx]; ring
    rw [hsp]
    have t1 := norm_add_le
      ((M 0 0 * F00 - e.m.m00.toC * F.f00.toC) + (M 0 1 * F01 - e.m.m01.toC * F.f01.toC))
      ((M 1 0 * F10 - e.m.m10.toC * F.f10.toC) + (M 1 1 * F11 - e.m.m11.toC * F.f11.toC))
    have t2 := norm_add_le
      (M 0 0 * F00 - e.m.m00.toC * F.f00.toC) (M 0 1 * F01 - e.m.m01.toC * F.f01.toC)
    have t3 := norm_add_le
      (M 1 0 * F10 - e.m.m10.toC * F.f10.toC) (M 1 1 * F11 - e.m.m11.toC * F.f11.toC)
    have h0 := term_err_le hM.2.1 hF00 (he_nn hF00) hM.1
    have h1 := term_err_le hM.2.2.1 hF01 (he_nn hF01) hM.1
    have h2 := term_err_le hM.2.2.2.1 hF10 (he_nn hF10) hM.1
    have h3 := term_err_le hM.2.2.2.2 hF11 (he_nn hF11) hM.1
    have hc1 : (F.c1 : ℝ) = ((cAbsOct F.f00 : ℝ) + (F.ef00 : ℝ)) +
        ((cAbsOct F.f01 : ℝ) + (F.ef01 : ℝ)) +
        ((cAbsOct F.f10 : ℝ) + (F.ef10 : ℝ)) +
        ((cAbsOct F.f11 : ℝ) + (F.ef11 : ℝ)) := by rw [hc1_eq]; push_cast; ring
    have hsum : ((a00 : ℝ) * (F.ef00 : ℝ) + (e.err : ℝ) * ((cAbsOct F.f00 : ℝ) + (F.ef00 : ℝ))) /
        (S : ℝ) ^ 2 +
        ((a01 : ℝ) * (F.ef01 : ℝ) + (e.err : ℝ) * ((cAbsOct F.f01 : ℝ) + (F.ef01 : ℝ))) /
        (S : ℝ) ^ 2 +
        ((a10 : ℝ) * (F.ef10 : ℝ) + (e.err : ℝ) * ((cAbsOct F.f10 : ℝ) + (F.ef10 : ℝ))) /
        (S : ℝ) ^ 2 +
        ((a11 : ℝ) * (F.ef11 : ℝ) + (e.err : ℝ) * ((cAbsOct F.f11 : ℝ) + (F.ef11 : ℝ))) /
        (S : ℝ) ^ 2 =
        ((a00 * F.ef00 + a01 * F.ef01 + a10 * F.ef10 + a11 * F.ef11 + e.err * F.c1 : ℤ) : ℝ) /
        (S : ℝ) ^ 2 := by push_cast; rw [hc1]; ring
    linarith
  have hrev : ‖approx‖ - ‖exactVal - approx‖ ≤ ‖exactVal‖ := by
    have h1 := norm_add_le exactVal (approx - exactVal)
    rw [add_sub_cancel, norm_sub_rev approx] at h1; linarith
  have hrhs_split : (rhs : ℝ) / (S : ℝ) ^ 2 = (dHi : ℝ) / (S : ℝ) +
      ((a00 * F.ef00 + a01 * F.ef01 + a10 * F.ef10 + a11 * F.ef11 + e.err * F.c1 : ℤ) : ℝ) /
        (S : ℝ) ^ 2 := by
    have hF_dHiS : (F.dHiS : ℝ) = (S : ℝ) * (dHi : ℝ) := by rw [hdHiS]; push_cast; ring
    dsimp only [rhs]; push_cast; rw [hF_dHiS]; field_simp [sPos.ne']; ring
  linarith

/-- Soundness of `funcKills`: if `funcKills (mkPhiFunc ...) e = true`, then
`‖phiExact (L * B * R) w tb ub‖ > dHi / S` where `B = balMat M rM` (`isInv = false`) or
`B = balMat M⁻¹ rM` (`isInv = true`). -/
lemma funcKills_sound {Le Re : MPtE} {L R : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : Le.Mem L) (hR : Re.Mem R) {isInv : Bool} {rMid irMid : ℤ}
    (hrMid : 0 < rMid) (hirMid : irMid = divFloorBy (S * S) rMid)
    {w0 t0B u0B : CPt} {w tb ub : ℂ} {radW radT radU w0Hi t0Hi u0Hi dHi : ℤ}
    (hw : w0.Mem radW w) (ht : t0B.Mem radT tb) (hu : u0B.Mem radU ub)
    (hrw : 0 ≤ radW) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ)) (ht0 : ‖t0B.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ))
    (hu0 : ‖u0B.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ))
    {e : PoolEntry} {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : MPtE.Mem (e.m, e.err) M)
    (hk : funcKills (mkPhiFunc Le Re isInv rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi) e = true) :
    let rM : ℝ := (rMid : ℝ) / (S : ℝ)
    let B := if isInv then !![(balMat M rM) 1 1, -(balMat M rM) 0 1;
        -(balMat M rM) 1 0, (balMat M rM) 0 0]
      else balMat M rM
    (dHi : ℝ) / (S : ℝ) < ‖phiExact (L * B * R) w tb ub‖ := by
  intro rM B
  set F := mkPhiFunc Le Re isInv rMid irMid w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi
  set G00 := phiExact (Matrix.of fun a b ↦ L a 0 * R 0 b) w tb ub
  set G01 := phiExact (Matrix.of fun a b ↦ L a 0 * R 1 b) w tb ub
  set G10 := phiExact (Matrix.of fun a b ↦ L a 1 * R 0 b) w tb ub
  set G11 := phiExact (Matrix.of fun a b ↦ L a 1 * R 1 b) w tb ub
  have hG00 := phiExact_sub_phiVal_le (mkRank1_sound hL hR 0 0) hw ht hu hrw hrt hru hw0 ht0 hu0
  have hG01 := phiExact_sub_phiVal_le (mkRank1_sound hL hR 0 1) hw ht hu hrw hrt hru hw0 ht0 hu0
  have hG10 := phiExact_sub_phiVal_le (mkRank1_sound hL hR 1 0) hw ht hu hrw hrt hru hw0 ht0 hu0
  have hG11 := phiExact_sub_phiVal_le (mkRank1_sound hL hR 1 1) hw ht hu hrw hrt hru hw0 ht0 hu0
  have he_nn : ∀ {p : CPt} {err : ℤ} {z : ℂ}, p.Mem err z → 0 ≤ err := by
    intro p err z h
    have h1 : (0 : ℝ) ≤ (err : ℝ) / (S : ℝ) := le_trans (norm_nonneg _) h
    have h2 : (0 : ℝ) ≤ (err : ℝ) := by
      have := mul_nonneg h1 sPos.le; rwa [div_mul_cancel₀ _ sPos.ne'] at this
    exact_mod_cast h2
  set F00 : ℂ := if isInv then G11 else G00
  set F01 : ℂ := (rM : ℂ) * (if isInv then -G01 else G01)
  set F10 : ℂ := ((rM⁻¹ : ℝ) : ℂ) * (if isInv then -G10 else G10)
  set F11 : ℂ := if isInv then G00 else G11
  have hphi_eq : phiExact (L * B * R) w tb ub =
      M 0 0 * F00 + M 0 1 * F01 + M 1 0 * F10 + M 1 1 * F11 := by
    rw [phiExact_bilinear L B R w tb ub]
    cases isInv <;> simp only [B, F00, F01, F10, F11, Bool.false_eq_true, ↓reduceIte,
      balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_inv] <;> ring
  have hF00 : F.f00.Mem F.ef00 F00 := by
    cases isInv
    · simpa [F, mkPhiFunc, F00, cpt_mem_iff] using hG00
    · simpa [F, mkPhiFunc, F00, cpt_mem_iff] using hG11
  have hF11 : F.f11.Mem F.ef11 F11 := by
    cases isInv
    · simpa [F, mkPhiFunc, F11, cpt_mem_iff] using hG11
    · simpa [F, mkPhiFunc, F11, cpt_mem_iff] using hG00
  have hg01 : (if isInv then cNeg (phiVal (mkRank1 Le Re 0 1).1 w0 t0B u0B)
      else phiVal (mkRank1 Le Re 0 1).1 w0 t0B u0B).Mem
      (phiErr (mkRank1 Le Re 0 1) radW radT radU w0Hi t0Hi u0Hi)
      (if isInv then -G01 else G01) := by
    cases isInv
    · simpa [cpt_mem_iff] using hG01
    · rw [cpt_mem_iff]; simp only [↓reduceIte, cNeg_toC]
      rw [show -G01 - -(phiVal (mkRank1 Le Re 0 1).1 w0 t0B u0B).toC =
        -(G01 - (phiVal (mkRank1 Le Re 0 1).1 w0 t0B u0B).toC) by ring, norm_neg]
      exact hG01
  have hg10 : (if isInv then cNeg (phiVal (mkRank1 Le Re 1 0).1 w0 t0B u0B)
      else phiVal (mkRank1 Le Re 1 0).1 w0 t0B u0B).Mem
      (phiErr (mkRank1 Le Re 1 0) radW radT radU w0Hi t0Hi u0Hi)
      (if isInv then -G10 else G10) := by
    cases isInv
    · simpa [cpt_mem_iff] using hG10
    · rw [cpt_mem_iff]; simp only [↓reduceIte, cNeg_toC]
      rw [show -G10 - -(phiVal (mkRank1 Le Re 1 0).1 w0 t0B u0B).toC =
        -(G10 - (phiVal (mkRank1 Le Re 1 0).1 w0 t0B u0B).toC) by ring, norm_neg]
      exact hG10
  have hF01 : F.f01.Mem F.ef01 F01 := scale_rMid_mem hg01 hrMid
  have hF10 : F.f10.Mem F.ef10 F10 := scale_irMid_mem hg10 (he_nn hg10) hrMid hirMid
  rw [hphi_eq]
  exact funcKills_core hM hF00 hF01 hF10 hF11 rfl rfl hk

end Depth1.CoverFunc
end
