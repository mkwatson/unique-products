/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverLeafSound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of the depth-2 cover verifier (`checkTree_sound`)

Proves `checkDepth1_sound`, `checkDepth2One_sound`, `checkLeaf_sound`, and `checkTree_sound`
on top of `Depth1.CoverLeafSound.mkLeafCtx_sound`.
-/

@[expose] public section

namespace Depth1.CoverSound

open Complex Matrix Finset UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Enum
  Depth1.Orbit Depth1.CoverPool Depth1.CoverArith Depth1.CoverFunc Depth1.CoverCheck
open Depth1.Approx (S)

/-! ### Step 2: Soundness of `checkDepth1` -/

lemma checkDepth1_sound [DecidableEq q7Group] {ctx : LeafCtx} {w : ℂ} {r s : ℝ}
    (hs : LeafCtx.Sound ctx w r s) (hred : ReducedBad w r s)
    {cell1 : Bool} {survXs : List R0}
    (h1 : checkDepth1 ctx cell1 survXs = true)
    {M : q7Group} {X : R0} (hXn : r0Norm X = 1) (hXc : chi4 X = 1) (hXm : r0ToMat X = M.1.1)
    (hM_ne : M ≠ 1)
    (hMt : let s1 : q7Group := if cell1 then 1 else gC
      ∀ t' ∈ ({1, gC} : Finset q7Group),
        ‖sl2Wedge (sl2Act (M * s1).1 (1, (r : ℂ) * weierU s))
          (sl2Act t'.1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖)
    (hMs : let t1 : q7Group := if cell1 then gC else 1
      ∀ s' ∈ ({1, gC} : Finset q7Group),
        ‖sl2Wedge (sl2Act s'.1 (1, (r : ℂ) * weierU s))
          (sl2Act (M * t1).1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖) :
    X ∈ survXs := by
  unfold checkDepth1 at h1
  set s1Me := if cell1 then mOneE else mCE
  set t1Me := if cell1 then mCE else mOneE
  set ti1Me := if cell1 then mCiE else mOneE
  set wxyLo1 := if cell1 then ctx.rLoBox else ctx.lLoBox
  by_cases hwxy1 : wxyLo1 ≤ 0
  · rw [ite_eq_left hwxy1] at h1; exact absurd h1 Bool.false_ne_true
  · rw [ite_eq_right hwxy1] at h1; push Not at hwxy1
    set trLim1 := divFloorBy (4 * ctx.dHi * ctx.dHi) (wxyLo1 * wxyLo1)
    set wxyLo1Sq := divFloor (wxyLo1 * wxyLo1)
    by_cases htr1 : trLim1 ≥ 18 ∨ wxyLo1Sq ≤ 0
    · rw [ite_eq_left htr1] at h1; exact absurd h1 Bool.false_ne_true
    · rw [ite_eq_right htr1] at h1; push Not at htr1
      set nxHi := normMpHi s1Me ctx.t0B ctx.radT ctx.t0Hi
      set nyHi := normMqHi t1Me ctx.u0B ctx.radU ctx.u0Hi
      set dxyHi := dotMpNqHi s1Me t1Me ctx.t0B ctx.u0B ctx.radT ctx.radU ctx.t0Hi ctx.u0Hi
      set numFb := divCeil (ctx.k2Hi * divCeil (nyHi * nyHi) +
        ctx.l2HiCap * divCeil (nxHi * nxHi) + 2 * divCeil (ctx.kHi * ctx.lHiCap) * dxyHi)
      set fBal1 := divCeilBy (numFb * S) wxyLo1Sq
      set fOrig1 := divCeil (fBal1 * ctx.scaleFac)
      by_cases hfo1 : fOrig1 > 95 * S
      · rw [ite_eq_left hfo1] at h1; exact absurd h1 Bool.false_ne_true
      · rw [ite_eq_right hfo1] at h1; push Not at hfo1
        set rM : ℝ := (ctx.rMid : ℝ) / (S : ℝ)
        have hrM_pos : 0 < rM := div_pos (by exact_mod_cast hs.hrMid_pos) sPos
        set t : ℂ := (r : ℂ) * weierU s
        have ht_ne : t ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hred.2.1.ne') (weierU_ne_zero s)
        set tb : ℂ := t / (rM : ℂ); set ub : ℂ := (rM : ℂ) * (w / t)
        set s1Elem : q7Group := if cell1 then 1 else gC
        set t1Elem : q7Group := if cell1 then gC else 1
        have hs1_enc : s1Me.Mem (balMat s1Elem.1.1 rM) := by
          dsimp only [s1Me, s1Elem]; split_ifs
          · rw [show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE
          · rw [gC_mat_eq, balMat_matC]; exact mem_mCE
        have ht1_enc : t1Me.Mem (balMat t1Elem.1.1 rM) := by
          dsimp only [t1Me, t1Elem]; split_ifs
          · rw [gC_mat_eq, balMat_matC]; exact mem_mCE
          · rw [show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE
        have hti1_enc : ti1Me.Mem (balMat t1Elem⁻¹.1.1 rM) := by
          dsimp only [ti1Me, t1Elem]; split_ifs
          · have hinv : gC⁻¹.1.1 = !![muC, 0; 0, lamC] := by
              change (gC.1)⁻¹.1 = _; rw [sl2_inv_coe, gC_mat_eq]
              ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
            have hbi : balMat gC⁻¹.1.1 rM = gC⁻¹.1.1 := by
              rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [balMat]
            rw [hbi]; exact mem_mCiE
          · rw [inv_one, show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE
        have hwxy1_lo : (wxyLo1 : ℝ) / (S : ℝ) ≤
            ‖sl2Wedge (sl2Act s1Elem.1 (1, t)) (sl2Act t1Elem.1 (w / t, 1))‖ := by
          have hwed := reducedBad_wedges hred
          dsimp only [wxyLo1, s1Elem, t1Elem]; split_ifs
          · rw [show (1 : q7Group).1 = 1 from rfl, sl2Act_one, hwed.2.2]; exact hs.hr_lo
          · rw [show (1 : q7Group).1 = 1 from rfl, sl2Act_one, hwed.2.1]; exact hs.hl_lo
        have hMt_1 : ‖sl2Wedge (sl2Act (M * s1Elem).1 (1, t)) (w / t, 1)‖ ≤ ‖1 - w‖ := by
          have := hMt 1 (by simp); rwa [show (1 : q7Group).1 = 1 from rfl, sl2Act_one] at this
        have hMt_C : ‖sl2Wedge (sl2Act (M * s1Elem).1 (1, t)) (sl2Act gC.1 (w / t, 1))‖ ≤
            ‖1 - w‖ := hMt gC (by simp)
        have hMs_1 : ‖sl2Wedge (1, t) (sl2Act (M * t1Elem).1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hMs 1 (by simp); rwa [show (1 : q7Group).1 = 1 from rfl, sl2Act_one] at this
        have hMs_C : ‖sl2Wedge (sl2Act gC.1 (1, t)) (sl2Act (M * t1Elem).1 (w / t, 1))‖ ≤
            ‖1 - w‖ := hMs gC (by simp)
        have ht_mem : ctx.t0B.Mem ctx.radT tb := by
          dsimp only [tb, t, rM]; rw [Complex.ofReal_div]; exact hs.ht_mem
        have hu_mem : ctx.u0B.Mem ctx.radU ub := by
          dsimp only [ub, t, rM]; rw [Complex.ofReal_div]; exact hs.hu_mem
        have hk2_M : vNormSq (matAct (balMat (M * s1Elem).1.1 rM) (1, tb)) ≤
            (ctx.k2Hi : ℝ) / (S : ℝ) := by
          apply hs.hK_univ
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq (M * s1Elem).1 1 hrM_pos.ne' w t ht_ne
            rw [show (1 : SL2C).1 = 1 from rfl, balMat_one, sl2Act_one] at h
            rw [show matAct (1 : Matrix (Fin 2) (Fin 2) ℂ) (ub, 1) = (ub, 1) by
              apply Prod.ext <;> simp [matAct]] at h; rwa [h]
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq (M * s1Elem).1 gC.1 hrM_pos.ne' w t ht_ne
            rw [gC_mat_eq, balMat_matC] at h; rwa [h]
        have hl2_M : vNormSq (matAct (balMat (M * t1Elem).1.1 rM) (ub, 1)) ≤
            (ctx.l2HiCap : ℝ) / (S : ℝ) := by
          apply hs.hL_univ
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq 1 (M * t1Elem).1 hrM_pos.ne' w t ht_ne
            rw [show (1 : SL2C).1 = 1 from rfl, balMat_one, sl2Act_one] at h
            have hm1 : matAct (1 : Matrix (Fin 2) (Fin 2) ℂ) (1, tb) = (1, tb) := by
              apply Prod.ext <;> simp [matAct]
            rw [hm1] at h; rw [h]; exact hMs_1
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq gC.1 (M * t1Elem).1 hrM_pos.ne' w t ht_ne
            rw [gC_mat_eq, balMat_matC] at h; rw [h]; exact hMs_C
        have hMt_t1 : ‖sl2Wedge (sl2Act (M * s1Elem).1 (1, t))
            (sl2Act t1Elem.1 (w / t, 1))‖ ≤ ‖1 - w‖ :=
          hMt t1Elem (by dsimp only [t1Elem]; split_ifs <;> simp)
        have hMs_s1 : ‖sl2Wedge (sl2Act s1Elem.1 (1, t))
            (sl2Act (M * t1Elem).1 (w / t, 1))‖ ≤ ‖1 - w‖ :=
          hMs s1Elem (by dsimp only [s1Elem]; split_ifs <;> simp)
        have hbd1 := mate_cell_bounds hrM_pos ht_ne hXm hs.hd_hi hk2_M hl2_M
          hs.hkHi_sq hs.hkHi_nn hs.hlHi_sq hs.hlHi_nn hwxy1 htr1.2 hwxy1_lo
          (by have h := div_le_div_of_nonneg_right (divFloor_le (wxyLo1 * wxyLo1)) sPos.le
              have hrew : ((wxyLo1 * wxyLo1 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                  ((wxyLo1 : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
              linarith)
          (normMpHi_sound hs1_enc ht_mem hs.hrt_nn hs.ht0_hi)
          (normMqHi_sound ht1_enc hu_mem hs.hru_nn hs.hu0_hi)
          (dotMpNqHi_sound hs1_enc ht1_enc ht_mem hu_mem hs.hrt_nn hs.hru_nn
            hs.ht0_hi hs.hu0_hi)
          hs.hscale hMt_t1 hMs_s1
        have hX_ne : X ≠ r0One := fun hX1 ↦ hM_ne (Subtype.ext (Subtype.ext (by
          rw [← hXm, hX1, r0ToMat_one]; rfl)))
        have hX_tr17 : (r0Tr X).normInt ≤ 17 := by omega
        have hX_f95 : sl2FrobSq (r0ToMat X) ≤ 95 := by
          have h1' : (fOrig1 : ℝ) / (S : ℝ) ≤ 95 := by
            rw [div_le_iff₀ sPos]
            have : (fOrig1 : ℝ) ≤ ((95 * S : ℤ) : ℝ) := by exact_mod_cast hfo1
            simpa [Int.cast_mul] using this
          linarith [hbd1.2.2]
        obtain ⟨e1, he1_bkt, he1_x⟩ := mem_poolBucket_of_bounds hXn hXc hX_ne hX_tr17 hX_f95
        have htr_cases := smallTraces_normInt (mem_smallTraces hXn hXc hX_ne hX_tr17)
        simp only [Bool.and_eq_true] at h1
        have hphi1 : ‖phiExact (balMat (r0ToMat e1.x) rM * balMat s1Elem.1.1 rM) w tb ub‖ ≤
            (ctx.dHi : ℝ) / (S : ℝ) := by
          rw [he1_x, hXm, ← balMat_mul _ _ hrM_pos.ne']
          have h1' := sl2Wedge_matAct_bal (M * s1Elem).1 1 hrM_pos.ne' w t ht_ne
          rw [inv_one, one_mul] at h1'
          have : (M * s1Elem).1.1 = M.1.1 * s1Elem.1.1 := rfl
          rw [← this, ← h1', sl2Act_one]; linarith [hs.hd_hi]
        have hphi2 : ‖phiExact (gC⁻¹.1.1 * (balMat (r0ToMat e1.x) rM *
            balMat s1Elem.1.1 rM)) w tb ub‖ ≤ (ctx.dHi : ℝ) / (S : ℝ) := by
          have hbi : gC⁻¹.1.1 = balMat gC⁻¹.1.1 rM := by
            have hinv : gC⁻¹.1.1 = !![muC, 0; 0, lamC] := by
              change (gC.1)⁻¹.1 = _; rw [sl2_inv_coe, gC_mat_eq]
              ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
            rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [balMat]
          rw [he1_x, hXm, hbi, ← balMat_mul _ _ hrM_pos.ne', ← balMat_mul _ _ hrM_pos.ne']
          have h1' := sl2Wedge_matAct_bal (M * s1Elem).1 gC.1 hrM_pos.ne' w t ht_ne
          have : (gC.1⁻¹ * (M * s1Elem).1).1 = gC⁻¹.1.1 * (M.1.1 * s1Elem.1.1) := rfl
          rw [← this, ← h1']; linarith [hs.hd_hi]
        have hphi3 : ‖phiExact (balMat t1Elem⁻¹.1.1 rM *
            !![(balMat (r0ToMat e1.x) rM) 1 1, -(balMat (r0ToMat e1.x) rM) 0 1;
              -(balMat (r0ToMat e1.x) rM) 1 0, (balMat (r0ToMat e1.x) rM) 0 0]) w tb ub‖ ≤
            (ctx.dHi : ℝ) / (S : ℝ) := by
          rw [he1_x, hXm, ← balMat_inv M.1 rM, ← balMat_mul _ _ hrM_pos.ne']
          have h1' := sl2Wedge_matAct_bal 1 (M * t1Elem).1 hrM_pos.ne' w t ht_ne
          have : ((M * t1Elem).1⁻¹ * 1).1 = t1Elem⁻¹.1.1 * M.1⁻¹.1 := by
            have hi : (M * t1Elem).1⁻¹ = t1Elem.1⁻¹ * M.1⁻¹ := mul_inv_rev M.1 t1Elem.1
            rw [mul_one, hi]; rfl
          rw [← this, ← h1', sl2Act_one]; linarith [hs.hd_hi]
        have hphi4 : ‖phiExact ((balMat t1Elem⁻¹.1.1 rM *
            !![(balMat (r0ToMat e1.x) rM) 1 1, -(balMat (r0ToMat e1.x) rM) 0 1;
              -(balMat (r0ToMat e1.x) rM) 1 0, (balMat (r0ToMat e1.x) rM) 0 0]) * matC) w tb ub‖ ≤
            (ctx.dHi : ℝ) / (S : ℝ) := by
          rw [he1_x, hXm, ← balMat_inv M.1 rM, ← balMat_matC rM,
            ← balMat_mul _ _ hrM_pos.ne', ← balMat_mul _ _ hrM_pos.ne']
          have h1' := sl2Wedge_matAct_bal gC.1 (M * t1Elem).1 hrM_pos.ne' w t ht_ne
          have : ((M * t1Elem).1⁻¹ * gC.1).1 = t1Elem⁻¹.1.1 * M.1⁻¹.1 * matC := by
            have hi : (M * t1Elem).1⁻¹ = t1Elem.1⁻¹ * M.1⁻¹ := mul_inv_rev M.1 t1Elem.1
            rw [hi, ← gC_mat_eq]; rfl
          rw [← this, ← h1']; linarith [hs.hd_hi]
        have hfb_e1 : sl2FrobSq (balMat (r0ToMat e1.x) rM) ≤ (fBal1 : ℝ) / (S : ℝ) := by
          rw [he1_x]; exact hbd1.2.1
        have hfO_e1 : ∀ {tn : ℤ}, e1.Sound tn → e1.fLo ≤ fOrig1 := by
          intro tn hse
          have h1' : (e1.fLo : ℝ) / (S : ℝ) ≤ (fOrig1 : ℝ) / (S : ℝ) := by
            have := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [he1_x] at this; exact le_trans this hbd1.2.2
          exact_mod_cast (div_le_div_iff_of_pos_right sPos).mp h1'
        set f1 := mkPhiFunc mOneE s1Me false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        set f2 := mkPhiFunc mCiE s1Me false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        set f3 := mkPhiFunc ti1Me mOneE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        set f4 := mkPhiFunc ti1Me mCE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        have hmem1 : ∀ {bkt : List PoolEntry} {tn : ℤ},
            (∀ e ∈ bkt, e.Sound tn) → bkt.Pairwise (fun a b ↦ a.fLo ≤ b.fLo) →
            checkBucket1 bkt fOrig1 fBal1 ctx.rMid ctx.irMid ctx.r2Lo ctx.ir2Lo s1Me ti1Me
              f1 f2 f3 f4 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi
              ctx.u0Hi ctx.dHi survXs = true → e1 ∈ bkt → e1.x ∈ survXs := fun hsd hst hc hb ↦
          checkBucket1_sound hsd hst rfl rfl rfl rfl hc hb (hfO_e1 (hsd e1 hb)) hs.hrMid_pos
            hs.hirMid_eq hs.hr2Lo hs.hir2Lo hfb_e1 hs1_enc hti1_enc hs.hw_mem ht_mem hu_mem
            hs.hrw_nn hs.hrt_nn hs.hru_nn hs.hw0_hi hs.ht0_hi hs.hu0_hi hphi1 hphi2 hphi3 hphi4
        rw [← he1_x]
        rcases htr_cases with ht2 | ht8 | ht14 | ht16
        · simp only [ht2, ↓reduceIte] at he1_bkt
          have hc := h1.1.1.1; rw [ite_eq_left (by linarith [hbd1.1])] at hc
          exact hmem1 poolT2_sound poolT2_sorted hc he1_bkt
        · simp only [ht8, show (8 : ℤ) ≠ 2 by decide, ↓reduceIte] at he1_bkt
          have hc := h1.1.1.2; rw [ite_eq_left (by linarith [hbd1.1])] at hc
          exact hmem1 poolT8_sound poolT8_sorted hc he1_bkt
        · simp only [ht14, show (14 : ℤ) ≠ 2 by decide, show (14 : ℤ) ≠ 8 by decide,
            ↓reduceIte] at he1_bkt
          have hc := h1.1.2; rw [ite_eq_left (by linarith [hbd1.1])] at hc
          exact hmem1 poolT14_sound poolT14_sorted hc he1_bkt
        · simp only [ht16, show (16 : ℤ) ≠ 2 by decide, show (16 : ℤ) ≠ 8 by decide,
            show (16 : ℤ) ≠ 14 by decide, ↓reduceIte] at he1_bkt
          have hc := h1.2; rw [ite_eq_left (by linarith [hbd1.1])] at hc
          exact hmem1 poolT16_sound poolT16_sorted hc he1_bkt

/-! ### Step 3: Soundness of `checkDepth2One` -/

private lemma match_pick3_some {o1 o2 o3 : Option MPtE} {f : MPtE → MPtE → MPtE → Bool}
    (h : (match o1, o2, o3 with | some a, some b, some c => f a b c | _, _, _ => false) = true) :
    ∃ a b c, o1 = some a ∧ o2 = some b ∧ o3 = some c ∧ f a b c = true := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp_all

/-- Bucket-discharging core of `checkDepth2One_sound`, abstracted over opaque `fOrig2/fBal2/f1..f6`
so Lean never zeta-expands them across the four trace buckets. -/
private lemma checkDepth2One_buckets {ctx : LeafCtx} {w : ℂ} {r s : ℝ}
    (hs : LeafCtx.Sound ctx w r s) (hred : ReducedBad w r s)
    {M s1Elem t1Elem sElem2 tElem2 M2 : q7Group} {X2 : R0}
    (hX2n : r0Norm X2 = 1) (hX2c : chi4 X2 = 1) (hX2m : r0ToMat X2 = M2.1.1) (hX2_ne : X2 ≠ r0One)
    {trLim2 fOrig2 fBal2 : ℤ} {sm tim s2Me ti2Me : MPtE}
    {f1 f2 f3 f4 f5 f6 : PhiFunc}
    (hf1 : f1 = mkPhiFunc mOneE sm false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
      ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi)
    (hf2 : f2 = mkPhiFunc mCiE sm false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
      ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi)
    (hf3 : f3 = mkPhiFunc ti2Me sm false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
      ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi)
    (hf4 : f4 = mkPhiFunc tim mOneE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
      ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi)
    (hf5 : f5 = mkPhiFunc tim mCE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
      ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi)
    (hf6 : f6 = mkPhiFunc tim s2Me true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
      ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi)
    (hsm_enc : sm.Mem (balMat sElem2.1.1 ((ctx.rMid : ℝ) / (S : ℝ))))
    (htim_enc : tim.Mem (balMat tElem2⁻¹.1.1 ((ctx.rMid : ℝ) / (S : ℝ))))
    (hs2_enc : s2Me.Mem (balMat (M * s1Elem).1.1 ((ctx.rMid : ℝ) / (S : ℝ))))
    (hti2_enc : ti2Me.Mem (balMat (M * t1Elem)⁻¹.1.1 ((ctx.rMid : ℝ) / (S : ℝ))))
    (htr_le : (r0Tr X2).normInt ≤ trLim2) (htr_lt : trLim2 < 18)
    (hfb_le : sl2FrobSq (balMat (r0ToMat X2) ((ctx.rMid : ℝ) / (S : ℝ))) ≤ (fBal2 : ℝ) / (S : ℝ))
    (hfo_le : sl2FrobSq (r0ToMat X2) ≤ (fOrig2 : ℝ) / (S : ℝ)) (hfo_cap : fOrig2 ≤ 95 * S)
    (hM2t_1 : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, (r : ℂ) * weierU s))
      (w / ((r : ℂ) * weierU s), 1)‖ ≤ ‖1 - w‖)
    (hM2t_C : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, (r : ℂ) * weierU s))
      (sl2Act gC.1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖)
    (hM2t_2 : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, (r : ℂ) * weierU s))
      (sl2Act (M * t1Elem).1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖)
    (hM2s_1 : ‖sl2Wedge (1, (r : ℂ) * weierU s)
      (sl2Act (M2 * tElem2).1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖)
    (hM2s_C : ‖sl2Wedge (sl2Act gC.1 (1, (r : ℂ) * weierU s))
      (sl2Act (M2 * tElem2).1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖)
    (hM2s_2 : ‖sl2Wedge (sl2Act (M * s1Elem).1 (1, (r : ℂ) * weierU s))
      (sl2Act (M2 * tElem2).1 (w / ((r : ℂ) * weierU s), 1))‖ ≤ ‖1 - w‖)
    (h2 : ((if 2 ≤ trLim2 then checkBucket2 poolT2 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
        ctx.ir2Lo sm tim s2Me ti2Me f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
        ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true) &&
      (if 8 ≤ trLim2 then checkBucket2 poolT8 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
        ctx.ir2Lo sm tim s2Me ti2Me f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
        ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true) &&
      (if 14 ≤ trLim2 then checkBucket2 poolT14 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
        ctx.ir2Lo sm tim s2Me ti2Me f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
        ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true) &&
      (if 16 ≤ trLim2 then checkBucket2 poolT16 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
        ctx.ir2Lo sm tim s2Me ti2Me f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
        ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true)) = true) : False := by
  set rM : ℝ := (ctx.rMid : ℝ) / (S : ℝ)
  have hrM_pos : 0 < rM := div_pos (by exact_mod_cast hs.hrMid_pos) sPos
  set t : ℂ := (r : ℂ) * weierU s
  have ht_ne : t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hred.2.1.ne') (weierU_ne_zero s)
  set tb : ℂ := t / (rM : ℂ); set ub : ℂ := (rM : ℂ) * (w / t)
  have ht_mem : ctx.t0B.Mem ctx.radT tb := by
    dsimp only [tb, t, rM]; rw [Complex.ofReal_div]; exact hs.ht_mem
  have hu_mem : ctx.u0B.Mem ctx.radU ub := by
    dsimp only [ub, t, rM]; rw [Complex.ofReal_div]; exact hs.hu_mem
  have hX2_tr17 : (r0Tr X2).normInt ≤ 17 := by omega
  have hX2_f95 : sl2FrobSq (r0ToMat X2) ≤ 95 := by
    have h1' : (fOrig2 : ℝ) / (S : ℝ) ≤ 95 := by
      rw [div_le_iff₀ sPos]
      have : (fOrig2 : ℝ) ≤ ((95 * S : ℤ) : ℝ) := by exact_mod_cast hfo_cap
      simpa [Int.cast_mul] using this
    linarith
  obtain ⟨e2, he2_bkt, he2_x⟩ :=
    mem_poolBucket_of_bounds hX2n hX2c hX2_ne hX2_tr17 hX2_f95
  have htr2_cases := smallTraces_normInt (mem_smallTraces hX2n hX2c hX2_ne hX2_tr17)
  simp only [Bool.and_eq_true] at h2
  have hp1 : ‖phiExact (balMat (r0ToMat e2.x) rM * balMat sElem2.1.1 rM) w tb ub‖ ≤
      (ctx.dHi : ℝ) / (S : ℝ) := by
    rw [he2_x, hX2m, ← balMat_mul _ _ hrM_pos.ne']
    have h1' := sl2Wedge_matAct_bal (M2 * sElem2).1 1 hrM_pos.ne' w t ht_ne
    rw [inv_one, one_mul] at h1'
    have : (M2 * sElem2).1.1 = M2.1.1 * sElem2.1.1 := rfl
    rw [← this, ← h1', sl2Act_one]; linarith [hs.hd_hi]
  have hp2 : ‖phiExact (gC⁻¹.1.1 * (balMat (r0ToMat e2.x) rM *
      balMat sElem2.1.1 rM)) w tb ub‖ ≤ (ctx.dHi : ℝ) / (S : ℝ) := by
    have hbi : gC⁻¹.1.1 = balMat gC⁻¹.1.1 rM := by
      have hinv : gC⁻¹.1.1 = !![muC, 0; 0, lamC] := by
        change (gC.1)⁻¹.1 = _; rw [sl2_inv_coe, gC_mat_eq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
      rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [balMat]
    rw [he2_x, hX2m, hbi, ← balMat_mul _ _ hrM_pos.ne', ← balMat_mul _ _ hrM_pos.ne']
    have h1' := sl2Wedge_matAct_bal (M2 * sElem2).1 gC.1 hrM_pos.ne' w t ht_ne
    have : (gC.1⁻¹ * (M2 * sElem2).1).1 = gC⁻¹.1.1 * (M2.1.1 * sElem2.1.1) := rfl
    rw [← this, ← h1']; linarith [hs.hd_hi]
  have hp3 : ‖phiExact (balMat (M * t1Elem)⁻¹.1.1 rM *
      (balMat (r0ToMat e2.x) rM * balMat sElem2.1.1 rM)) w tb ub‖ ≤
      (ctx.dHi : ℝ) / (S : ℝ) := by
    rw [he2_x, hX2m, ← balMat_mul _ _ hrM_pos.ne', ← balMat_mul _ _ hrM_pos.ne']
    have h1' := sl2Wedge_matAct_bal (M2 * sElem2).1 (M * t1Elem).1 hrM_pos.ne' w t ht_ne
    have : ((M * t1Elem).1⁻¹ * (M2 * sElem2).1).1 =
        (M * t1Elem)⁻¹.1.1 * (M2.1.1 * sElem2.1.1) := rfl
    rw [← this, ← h1']; linarith [hs.hd_hi]
  have hp4 : ‖phiExact (balMat tElem2⁻¹.1.1 rM *
      !![(balMat (r0ToMat e2.x) rM) 1 1, -(balMat (r0ToMat e2.x) rM) 0 1;
        -(balMat (r0ToMat e2.x) rM) 1 0, (balMat (r0ToMat e2.x) rM) 0 0]) w tb ub‖ ≤
      (ctx.dHi : ℝ) / (S : ℝ) := by
    rw [he2_x, hX2m, ← balMat_inv M2.1 rM, ← balMat_mul _ _ hrM_pos.ne']
    have h1' := sl2Wedge_matAct_bal 1 (M2 * tElem2).1 hrM_pos.ne' w t ht_ne
    have : ((M2 * tElem2).1⁻¹ * 1).1 = tElem2⁻¹.1.1 * M2.1⁻¹.1 := by
      have hi : (M2 * tElem2).1⁻¹ = tElem2.1⁻¹ * M2.1⁻¹ := mul_inv_rev M2.1 tElem2.1
      rw [mul_one, hi]; rfl
    rw [← this, ← h1', sl2Act_one]; linarith [hs.hd_hi]
  have hp5 : ‖phiExact ((balMat tElem2⁻¹.1.1 rM *
      !![(balMat (r0ToMat e2.x) rM) 1 1, -(balMat (r0ToMat e2.x) rM) 0 1;
        -(balMat (r0ToMat e2.x) rM) 1 0, (balMat (r0ToMat e2.x) rM) 0 0]) * matC)
      w tb ub‖ ≤ (ctx.dHi : ℝ) / (S : ℝ) := by
    rw [he2_x, hX2m, ← balMat_inv M2.1 rM, ← balMat_matC rM,
      ← balMat_mul _ _ hrM_pos.ne', ← balMat_mul _ _ hrM_pos.ne']
    have h1' := sl2Wedge_matAct_bal gC.1 (M2 * tElem2).1 hrM_pos.ne' w t ht_ne
    have : ((M2 * tElem2).1⁻¹ * gC.1).1 = tElem2⁻¹.1.1 * M2.1⁻¹.1 * matC := by
      have hi : (M2 * tElem2).1⁻¹ = tElem2.1⁻¹ * M2.1⁻¹ := mul_inv_rev M2.1 tElem2.1
      rw [hi, ← gC_mat_eq]; rfl
    rw [← this, ← h1']; linarith [hs.hd_hi]
  have hp6 : ‖phiExact ((balMat tElem2⁻¹.1.1 rM *
      !![(balMat (r0ToMat e2.x) rM) 1 1, -(balMat (r0ToMat e2.x) rM) 0 1;
        -(balMat (r0ToMat e2.x) rM) 1 0, (balMat (r0ToMat e2.x) rM) 0 0]) *
      balMat (M * s1Elem).1.1 rM) w tb ub‖ ≤ (ctx.dHi : ℝ) / (S : ℝ) := by
    rw [he2_x, hX2m, ← balMat_inv M2.1 rM,
      ← balMat_mul _ _ hrM_pos.ne', ← balMat_mul _ _ hrM_pos.ne']
    have h1' := sl2Wedge_matAct_bal (M * s1Elem).1 (M2 * tElem2).1 hrM_pos.ne' w t ht_ne
    have : ((M2 * tElem2).1⁻¹ * (M * s1Elem).1).1 =
        tElem2⁻¹.1.1 * M2.1⁻¹.1 * (M * s1Elem).1.1 := by
      have hi : (M2 * tElem2).1⁻¹ = tElem2.1⁻¹ * M2.1⁻¹ := mul_inv_rev M2.1 tElem2.1
      rw [hi]; rfl
    rw [← this, ← h1']; linarith [hs.hd_hi]
  have hfb_e2 : sl2FrobSq (balMat (r0ToMat e2.x) rM) ≤ (fBal2 : ℝ) / (S : ℝ) := by
    rw [he2_x]; exact hfb_le
  have hfO_e2 : ∀ {tn : ℤ}, e2.Sound tn → e2.fLo ≤ fOrig2 := by
    intro tn hse
    have h1' : (e2.fLo : ℝ) / (S : ℝ) ≤ (fOrig2 : ℝ) / (S : ℝ) := by
      have := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [he2_x] at this; exact le_trans this hfo_le
    exact_mod_cast (div_le_div_iff_of_pos_right sPos).mp h1'
  have hkill : ∀ {bkt : List PoolEntry} {tn : ℤ},
      (∀ e ∈ bkt, e.Sound tn) → bkt.Pairwise (fun a b ↦ a.fLo ≤ b.fLo) →
      checkBucket2 bkt fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo ctx.ir2Lo sm tim s2Me
        ti2Me f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU
        ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi = true → e2 ∈ bkt → False :=
    fun hsd hst hc hb ↦
    checkBucket2_sound hsd hst hf1 hf2 hf3 hf4 hf5 hf6 hc hb (hfO_e2 (hsd e2 hb))
      hs.hrMid_pos hs.hirMid_eq hs.hr2Lo hs.hir2Lo hfb_e2 hsm_enc htim_enc hs2_enc
      hti2_enc hs.hw_mem ht_mem hu_mem hs.hrw_nn hs.hrt_nn hs.hru_nn hs.hw0_hi
      hs.ht0_hi hs.hu0_hi hp1 hp2 hp3 hp4 hp5 hp6
  rcases htr2_cases with ht2 | ht8 | ht14 | ht16
  · simp only [ht2, ↓reduceIte] at he2_bkt
    have hc := h2.1.1.1; rw [ite_eq_left (by linarith)] at hc
    exact hkill poolT2_sound poolT2_sorted hc he2_bkt
  · simp only [ht8, show (8 : ℤ) ≠ 2 by decide, ↓reduceIte] at he2_bkt
    have hc := h2.1.1.2; rw [ite_eq_left (by linarith)] at hc
    exact hkill poolT8_sound poolT8_sorted hc he2_bkt
  · simp only [ht14, show (14 : ℤ) ≠ 2 by decide, show (14 : ℤ) ≠ 8 by decide,
      ↓reduceIte] at he2_bkt
    have hc := h2.1.2; rw [ite_eq_left (by linarith)] at hc
    exact hkill poolT14_sound poolT14_sorted hc he2_bkt
  · simp only [ht16, show (16 : ℤ) ≠ 2 by decide, show (16 : ℤ) ≠ 8 by decide,
      show (16 : ℤ) ≠ 14 by decide, ↓reduceIte] at he2_bkt
    have hc := h2.2; rw [ite_eq_left (by linarith)] at hc
    exact hkill poolT16_sound poolT16_sorted hc he2_bkt

lemma checkDepth2One_sound [DecidableEq q7Group] {ctx : LeafCtx} {w : ℂ} {r s : ℝ}
    (hs : LeafCtx.Sound ctx w r s) (hred : ReducedBad w r s)
    {cell1 : Bool} {e1 : PoolEntry} {tn1 : ℤ} (he1 : e1.Sound tn1) {ii jj : Nat}
    (h2 : checkDepth2One ctx cell1 e1 ii jj = true)
    {M : q7Group} (hM_eq : r0ToMat e1.x = M.1.1) :
    let s1 : q7Group := if cell1 then 1 else gC
    let t1 : q7Group := if cell1 then gC else 1
    PeakClosedDepth (sl2Pairing q7Group)
      (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1) 1
      (insert (M * s1) {1, gC}) (insert (M * t1) {1, gC}) := by
  intro s1Elem t1Elem
  unfold checkDepth2One at h2
  set rM : ℝ := (ctx.rMid : ℝ) / (S : ℝ)
  have hrM_pos : 0 < rM := div_pos (by exact_mod_cast hs.hrMid_pos) sPos
  set t : ℂ := (r : ℂ) * weierU s
  have ht_ne : t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hred.2.1.ne') (weierU_ne_zero s)
  set tb : ℂ := t / (rM : ℂ); set ub : ℂ := (rM : ℂ) * (w / t)
  set s1Me := if cell1 then mOneE else mCE
  set t1Me := if cell1 then mCE else mOneE
  have hs1_enc : s1Me.Mem (balMat s1Elem.1.1 rM) := by
    dsimp only [s1Me, s1Elem]; split_ifs
    · rw [show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE
    · rw [gC_mat_eq, balMat_matC]; exact mem_mCE
  have ht1_enc : t1Me.Mem (balMat t1Elem.1.1 rM) := by
    dsimp only [t1Me, t1Elem]; split_ifs
    · rw [gC_mat_eq, balMat_matC]; exact mem_mCE
    · rw [show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE
  have hmb1 : (mScaleE (e1.m, e1.err) ctx.rMid ctx.irMid).Mem (balMat M.1.1 rM) := by
    rw [← hM_eq]
    exact mScaleE_sound ⟨he1.2.2.2.2.1, he1.2.2.2.2.2.1⟩ hs.hrMid_pos hs.hirMid_eq
  set s2Me := mMulE (mScaleE (e1.m, e1.err) ctx.rMid ctx.irMid) s1Me
  set t2Me := mMulE (mScaleE (e1.m, e1.err) ctx.rMid ctx.irMid) t1Me
  set ti2Me := mInvE t2Me
  have hs2_enc : s2Me.Mem (balMat (M * s1Elem).1.1 rM) := by
    have : balMat (M * s1Elem).1.1 rM = balMat M.1.1 rM * balMat s1Elem.1.1 rM :=
      balMat_mul M.1.1 s1Elem.1.1 hrM_pos.ne'
    rw [this]; exact mMulE_sound hmb1 hs1_enc
  have ht2_enc : t2Me.Mem (balMat (M * t1Elem).1.1 rM) := by
    have : balMat (M * t1Elem).1.1 rM = balMat M.1.1 rM * balMat t1Elem.1.1 rM :=
      balMat_mul M.1.1 t1Elem.1.1 hrM_pos.ne'
    rw [this]; exact mMulE_sound hmb1 ht1_enc
  have hti2_enc : ti2Me.Mem (balMat (M * t1Elem)⁻¹.1.1 rM) := by
    change ti2Me.Mem (balMat ((M * t1Elem).1)⁻¹.1 rM)
    rw [balMat_inv (M * t1Elem).1 rM]; exact mInvE_sound ht2_enc
  obtain ⟨sm, tm, tim, hpS, hpT, hpTi, h2⟩ := match_pick3_some h2
  have ht_mem : ctx.t0B.Mem ctx.radT tb := by
    dsimp only [tb, t, rM]; rw [Complex.ofReal_div]; exact hs.ht_mem
  have hu_mem : ctx.u0B.Mem ctx.radU ub := by
    dsimp only [ub, t, rM]; rw [Complex.ofReal_div]; exact hs.hu_mem
  have hpickS : ∃ sElem2 : q7Group,
      sElem2 ∈ insert (M * s1Elem) ({1, gC} : Finset q7Group) ∧
      sm.Mem (balMat sElem2.1.1 rM) := by
    match ii with
    | 0 =>
      simp only [pick3, Option.some.injEq] at hpS; subst hpS
      exact ⟨1, by simp, by
        rw [show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE⟩
    | 1 =>
      simp only [pick3, Option.some.injEq] at hpS; subst hpS
      exact ⟨gC, by simp, by rw [gC_mat_eq, balMat_matC]; exact mem_mCE⟩
    | 2 =>
      simp only [pick3, Option.some.injEq] at hpS; subst hpS
      exact ⟨M * s1Elem, by simp, hs2_enc⟩
    | _ + 3 => simp [pick3] at hpS
  have hpickT : ∃ tElem2 : q7Group,
      tElem2 ∈ insert (M * t1Elem) ({1, gC} : Finset q7Group) ∧
      tm.Mem (balMat tElem2.1.1 rM) ∧ tim.Mem (balMat tElem2⁻¹.1.1 rM) := by
    match jj with
    | 0 =>
      simp only [pick3, Option.some.injEq] at hpT hpTi; subst hpT; subst hpTi
      exact ⟨1, by simp,
        by rw [show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE,
        by rw [inv_one, show (1 : q7Group).1.1 = 1 from rfl, balMat_one]; exact mem_mOneE⟩
    | 1 =>
      simp only [pick3, Option.some.injEq] at hpT hpTi; subst hpT; subst hpTi
      refine ⟨gC, by simp, by rw [gC_mat_eq, balMat_matC]; exact mem_mCE, ?_⟩
      have hbi : balMat gC⁻¹.1.1 rM = gC⁻¹.1.1 := by
        have hinv : gC⁻¹.1.1 = !![muC, 0; 0, lamC] := by
          change (gC.1)⁻¹.1 = _; rw [sl2_inv_coe, gC_mat_eq]
          ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
        rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [balMat]
      rw [hbi]; exact mem_mCiE
    | 2 =>
      simp only [pick3, Option.some.injEq] at hpT hpTi; subst hpT; subst hpTi
      exact ⟨M * t1Elem, by simp, ht2_enc, hti2_enc⟩
    | _ + 3 => simp [pick3] at hpT
  obtain ⟨sElem2, hsElem2, hsm_enc⟩ := hpickS
  obtain ⟨tElem2, htElem2, htm_enc, htim_enc⟩ := hpickT
  set wxyLo2 := phiLo (mMulE tim sm) ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU
    ctx.w0Hi ctx.t0Hi ctx.u0Hi
  set wxyLo2Sq := divFloor (wxyLo2 * wxyLo2)
  by_cases hw2 : wxyLo2 ≤ 0 ∨ wxyLo2Sq ≤ 0
  · rw [ite_eq_left hw2] at h2; exact absurd h2 Bool.false_ne_true
  · rw [ite_eq_right hw2] at h2; push Not at hw2
    set trLim2 := divFloorBy (4 * ctx.dHi * ctx.dHi) (wxyLo2 * wxyLo2)
    by_cases htr2 : trLim2 ≥ 18
    · rw [ite_eq_left htr2] at h2; exact absurd h2 Bool.false_ne_true
    · rw [ite_eq_right htr2] at h2; push Not at htr2
      set nx2 := normMpHi sm ctx.t0B ctx.radT ctx.t0Hi
      set ny2 := normMqHi tm ctx.u0B ctx.radU ctx.u0Hi
      set dxy2 := dotMpNqHi sm tm ctx.t0B ctx.u0B ctx.radT ctx.radU ctx.t0Hi ctx.u0Hi
      set numFb2 := divCeil (ctx.k2Hi * divCeil (ny2 * ny2) +
        ctx.l2HiCap * divCeil (nx2 * nx2) + 2 * divCeil (ctx.kHi * ctx.lHiCap) * dxy2)
      set fBal2 := divCeilBy (numFb2 * S) wxyLo2Sq
      set fOrig2 := divCeil (fBal2 * ctx.scaleFac)
      by_cases hfo2 : fOrig2 > 95 * S
      · rw [ite_eq_left hfo2] at h2; exact absurd h2 Bool.false_ne_true
      · rw [ite_eq_right hfo2] at h2; push Not at hfo2
        refine PeakClosedDepth.branch sElem2 tElem2 hsElem2 htElem2
          fun M2 hM2_ne hM2t hM2s ↦ ?_
        exfalso
        rcases M2.2 with ⟨X2, hX2n, hX2c, hX2m⟩
        have hX2_ne : X2 ≠ r0One := fun h1 ↦ hM2_ne (Subtype.ext (Subtype.ext (by
          rw [← hX2m, h1, r0ToMat_one]; rfl)))
        have hwed := reducedBad_wedges hred
        have hwxy2_lo : (wxyLo2 : ℝ) / (S : ℝ) ≤
            ‖sl2Wedge (sl2Act sElem2.1 (1, t)) (sl2Act tElem2.1 (w / t, 1))‖ := by
          rw [sl2Wedge_matAct_bal sElem2.1 tElem2.1 hrM_pos.ne' w t ht_ne]
          have hmul : balMat (tElem2⁻¹ * sElem2).1.1 rM =
              balMat tElem2⁻¹.1.1 rM * balMat sElem2.1.1 rM :=
            balMat_mul tElem2⁻¹.1.1 sElem2.1.1 hrM_pos.ne'
          rw [show (tElem2.1⁻¹ * sElem2.1).1 = (tElem2⁻¹ * sElem2).1.1 from rfl, hmul]
          exact phiLo_sound (mMulE_sound htim_enc hsm_enc) hs.hw_mem ht_mem hu_mem
            hs.hrw_nn hs.hrt_nn hs.hru_nn hs.hw0_hi hs.ht0_hi hs.hu0_hi
        have hM2t_1 : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, t)) (w / t, 1)‖ ≤ ‖1 - w‖ := by
          have := hM2t 1 (by simp); dsimp only [sl2Pairing] at this
          rwa [hwed.1, show (1 : q7Group).1 = 1 from rfl, sl2Act_one] at this
        have hM2t_C : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, t))
            (sl2Act gC.1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2t gC (by simp); dsimp only [sl2Pairing] at this; rwa [hwed.1] at this
        have hM2t_2 : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, t))
            (sl2Act (M * t1Elem).1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2t (M * t1Elem) (by simp); dsimp only [sl2Pairing] at this
          rwa [hwed.1] at this
        have hM2s_1 : ‖sl2Wedge (1, t) (sl2Act (M2 * tElem2).1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2s 1 (by simp); dsimp only [sl2Pairing] at this
          rwa [hwed.1, show (1 : q7Group).1 = 1 from rfl, sl2Act_one] at this
        have hM2s_C : ‖sl2Wedge (sl2Act gC.1 (1, t))
            (sl2Act (M2 * tElem2).1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2s gC (by simp); dsimp only [sl2Pairing] at this; rwa [hwed.1] at this
        have hM2s_2 : ‖sl2Wedge (sl2Act (M * s1Elem).1 (1, t))
            (sl2Act (M2 * tElem2).1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2s (M * s1Elem) (by simp); dsimp only [sl2Pairing] at this
          rwa [hwed.1] at this
        have hk2_M2 : vNormSq (matAct (balMat (M2 * sElem2).1.1 rM) (1, tb)) ≤
            (ctx.k2Hi : ℝ) / (S : ℝ) := by
          apply hs.hK_univ
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq (M2 * sElem2).1 1 hrM_pos.ne' w t ht_ne
            rw [show (1 : SL2C).1 = 1 from rfl, balMat_one, sl2Act_one] at h
            have hm1 : matAct (1 : Matrix (Fin 2) (Fin 2) ℂ) (ub, 1) = (ub, 1) := by
              apply Prod.ext <;> simp [matAct]
            rw [hm1] at h; rw [h]; exact hM2t_1
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq (M2 * sElem2).1 gC.1 hrM_pos.ne' w t ht_ne
            rw [gC_mat_eq, balMat_matC] at h; rw [h]; exact hM2t_C
        have hl2_M2 : vNormSq (matAct (balMat (M2 * tElem2).1.1 rM) (ub, 1)) ≤
            (ctx.l2HiCap : ℝ) / (S : ℝ) := by
          apply hs.hL_univ
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq 1 (M2 * tElem2).1 hrM_pos.ne' w t ht_ne
            rw [show (1 : SL2C).1 = 1 from rfl, balMat_one, sl2Act_one] at h
            have hm1 : matAct (1 : Matrix (Fin 2) (Fin 2) ℂ) (1, tb) = (1, tb) := by
              apply Prod.ext <;> simp [matAct]
            rw [hm1] at h; rw [h]; exact hM2s_1
          · rw [← Complex.ofReal_div]
            have h := sl2Wedge_matAct_bal_eq gC.1 (M2 * tElem2).1 hrM_pos.ne' w t ht_ne
            rw [gC_mat_eq, balMat_matC] at h; rw [h]; exact hM2s_C
        have hM2t_t2 : ‖sl2Wedge (sl2Act (M2 * sElem2).1 (1, t))
            (sl2Act tElem2.1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2t tElem2 htElem2; dsimp only [sl2Pairing] at this; rwa [hwed.1] at this
        have hM2s_s2 : ‖sl2Wedge (sl2Act sElem2.1 (1, t))
            (sl2Act (M2 * tElem2).1 (w / t, 1))‖ ≤ ‖1 - w‖ := by
          have := hM2s sElem2 hsElem2; dsimp only [sl2Pairing] at this; rwa [hwed.1] at this
        have hbd2 := mate_cell_bounds hrM_pos ht_ne hX2m hs.hd_hi hk2_M2 hl2_M2
          hs.hkHi_sq hs.hkHi_nn hs.hlHi_sq hs.hlHi_nn hw2.1 hw2.2 hwxy2_lo
          (by have h := div_le_div_of_nonneg_right (divFloor_le (wxyLo2 * wxyLo2)) sPos.le
              have hrew : ((wxyLo2 * wxyLo2 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                  ((wxyLo2 : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
              linarith)
          (normMpHi_sound hsm_enc ht_mem hs.hrt_nn hs.ht0_hi)
          (normMqHi_sound htm_enc hu_mem hs.hru_nn hs.hu0_hi)
          (dotMpNqHi_sound hsm_enc htm_enc ht_mem hu_mem hs.hrt_nn hs.hru_nn
            hs.ht0_hi hs.hu0_hi)
          hs.hscale hM2t_t2 hM2s_s2
        exact checkDepth2One_buckets hs hred hX2n hX2c hX2m hX2_ne rfl rfl rfl rfl rfl rfl
          hsm_enc htim_enc hs2_enc hti2_enc hbd2.1 htr2 hbd2.2.1 hbd2.2.2 hfo2
          hM2t_1 hM2t_C hM2t_2 hM2s_1 hM2s_C hM2s_2 h2

/-! ### Step 4: Soundness of `checkLeaf` and `checkTree` -/

lemma checkLeaf_sound {b : Box4} {cell1 : Bool} {surv : List (Nat × Nat × Nat)}
    (hchk : checkLeaf b cell1 surv = true)
    {w : ℂ} {r s : ℝ} (hmem : b.Mem w r s) (hred : ReducedBad w r s) :
    letI := Classical.decEq q7Group
    PeakClosedDepth (sl2Pairing q7Group)
      (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1) 2 {1, gC} {1, gC} := by
  let _ := Classical.decEq q7Group
  unfold checkLeaf at hchk
  cases hmk : mkLeafCtx b with
  | none => rw [hmk] at hchk; exact absurd hchk Bool.false_ne_true
  | some ctx =>
    rw [hmk] at hchk
    dsimp only at hchk
    set survEntries := surv.filterMap fun x ↦
      match poolAll[x.1]? with | some e => some (e, x.2.1, x.2.2) | none => none
    change (if survEntries.length ≠ surv.length then false
      else checkDepth1 ctx cell1 (survEntries.map fun p ↦ p.1.x) &&
        survEntries.all fun x ↦ checkDepth2One ctx cell1 x.1 x.2.1 x.2.2) = true at hchk
    by_cases hlen : survEntries.length ≠ surv.length
    · rw [ite_eq_left hlen] at hchk; exact absurd hchk Bool.false_ne_true
    · rw [ite_eq_right hlen] at hchk
      simp only [Bool.and_eq_true] at hchk
      have hs := mkLeafCtx_sound hmk hmem hred
      set s1Elem : q7Group := if cell1 then 1 else gC
      set t1Elem : q7Group := if cell1 then gC else 1
      have hs1_mem : s1Elem ∈ ({1, gC} : Finset q7Group) := by
        dsimp only [s1Elem]; split_ifs <;> simp
      have ht1_mem : t1Elem ∈ ({1, gC} : Finset q7Group) := by
        dsimp only [t1Elem]; split_ifs <;> simp
      refine PeakClosedDepth.branch s1Elem t1Elem hs1_mem ht1_mem fun M hM_ne hMt hMs ↦ ?_
      rcases M.2 with ⟨X, hXn, hXc, hXm⟩
      have hwed := reducedBad_wedges hred
      have hX_in : X ∈ survEntries.map fun p ↦ p.1.x :=
        checkDepth1_sound hs hred hchk.1 hXn hXc hXm hM_ne
          (fun t' ht' ↦ by
            have := hMt t' ht'; dsimp only [sl2Pairing] at this; rwa [hwed.1] at this)
          (fun s' hs' ↦ by
            have := hMs s' hs'; dsimp only [sl2Pairing] at this; rwa [hwed.1] at this)
      obtain ⟨⟨e1, ii, jj⟩, hmem_surv, hx_eq⟩ := List.mem_map.mp hX_in
      dsimp only at hx_eq
      have he1_sound : ∃ tn, e1.Sound tn := by
        obtain ⟨x, _, hsome⟩ := List.mem_filterMap.mp hmem_surv
        cases hget : poolAll[x.1]? with
        | none => rw [hget] at hsome; simp at hsome
        | some ep =>
          rw [hget] at hsome
          have hep : ep = e1 := by simpa using congrArg Prod.fst (Option.some.inj hsome)
          subst hep
          have hmem_all : ep ∈ poolAll := List.mem_of_getElem? hget
          simp only [poolAll, List.mem_append] at hmem_all
          rcases hmem_all with ((h | h) | h) | h
          · exact ⟨2, poolT2_sound ep h⟩
          · exact ⟨8, poolT8_sound ep h⟩
          · exact ⟨14, poolT14_sound ep h⟩
          · exact ⟨16, poolT16_sound ep h⟩
      obtain ⟨tn1, htn1⟩ := he1_sound
      exact checkDepth2One_sound hs hred htn1
        (List.all_eq_true.mp hchk.2 (e1, ii, jj) hmem_surv) (by rw [hx_eq, hXm])

/-- **Main soundness theorem of the depth-2 cover verifier**: if `checkTree b tree = true`, then
every reduced bad triple `(w, r, s)` inside `b` closes at depth `2` from `{1, gC}` in `q7Group`. -/
theorem checkTree_sound {b : Box4} {tree : CoverTree} (hchk : checkTree b tree = true)
    {w : ℂ} {r s : ℝ} (hmem : b.Mem w r s) (hred : ReducedBad w r s) :
    letI := Classical.decEq q7Group
    PeakClosedDepth (sl2Pairing q7Group)
      (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1) 2 {1, gC} {1, gC} := by
  induction tree generalizing b with
  | prune kind =>
    exact False.elim (checkPrune_sound hchk hmem hred)
  | split ax mid tl tr ihl ihr =>
    unfold checkTree at hchk
    simp only [Bool.and_eq_true] at hchk
    fin_cases ax <;> dsimp only [splitBox] at hchk
    · by_cases h : (S : ℝ) * w.re ≤ (mid : ℝ)
      · exact ihl hchk.1 ⟨hmem.1, h, hmem.2.2⟩
      · exact ihr hchk.2 ⟨le_of_not_ge h, hmem.2.1, hmem.2.2⟩
    · by_cases h : (S : ℝ) * w.im ≤ (mid : ℝ)
      · exact ihl hchk.1 ⟨hmem.1, hmem.2.1, hmem.2.2.1, h, hmem.2.2.2.2⟩
      · exact ihr hchk.2 ⟨hmem.1, hmem.2.1, le_of_not_ge h, hmem.2.2.2.1, hmem.2.2.2.2⟩
    · by_cases h : (S : ℝ) * r ≤ (mid : ℝ)
      · exact ihl hchk.1 ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
          hmem.2.2.2.2.1, h, hmem.2.2.2.2.2.2⟩
      · exact ihr hchk.2 ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
          le_of_not_ge h, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2⟩
    · by_cases h : (S : ℝ) * s ≤ (mid : ℝ)
      · exact ihl hchk.1 ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
          hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, h⟩
      · exact ihr hchk.2 ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
          hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, le_of_not_ge h, hmem.2.2.2.2.2.2.2⟩
  | leaf cell1 surv =>
    exact checkLeaf_sound hchk hmem hred

end Depth1.CoverSound
end
