/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverFunc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified pure-integer depth-2 cover checker at `g = C`

This module defines the 4D parameter box `Box4`, the hint-guided depth-2 certificate tree
`CoverTree`, the kernel-reducible verifier `checkTree : Box4 → CoverTree → Bool`, and proves its
soundness theorem `checkTree_sound`: if `checkTree box tree = true`, then every reduced bad triple
`(w, r, s)` inside `box` closes at depth `2` from `{1, gC}` in `q7Group`.
-/

@[expose] public section

namespace Depth1.CoverCheck

open Complex Matrix Finset UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Enum
  Depth1.Orbit Depth1.CoverPool Depth1.CoverArith Depth1.CoverFunc
open Depth1.Approx (S)

/-! ### Weierstrass parameterization and reduced bad triples at `g = gC` -/

/-- Weierstrass rational parameterization of the right semicircle (`Re ≥ 0`). -/
noncomputable def weierU (s : ℝ) : ℂ :=
  ⟨(1 - s ^ 2) / (1 + s ^ 2), (2 * s) / (1 + s ^ 2)⟩

lemma one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

lemma weierU_norm_sq (s : ℝ) : ‖weierU s‖ ^ 2 = 1 := by
  have hd : 1 + s ^ 2 ≠ 0 := (one_add_sq_pos s).ne'
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [weierU]
  field_simp [hd]; ring

lemma weierU_norm (s : ℝ) : ‖weierU s‖ = 1 := by
  nlinarith [weierU_norm_sq s, norm_nonneg (weierU s)]

lemma weierU_ne_zero (s : ℝ) : weierU s ≠ 0 := by
  intro h; have := weierU_norm s; rw [h, norm_zero] at this; norm_num at this

lemma weierU_inv (s : ℝ) : (weierU s)⁻¹ = starRingEnd ℂ (weierU s) := by
  have h : weierU s * starRingEnd ℂ (weierU s) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, weierU_norm_sq]; simp
  exact inv_eq_of_mul_eq_one_right h

lemma weierU_sub_norm_sq (s s0 : ℝ) :
    ‖weierU s - weierU s0‖ ^ 2 = 4 * (s - s0) ^ 2 / ((1 + s ^ 2) * (1 + s0 ^ 2)) := by
  have hd1 : 1 + s ^ 2 ≠ 0 := (one_add_sq_pos s).ne'
  have hd2 : 1 + s0 ^ 2 ≠ 0 := (one_add_sq_pos s0).ne'
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, weierU]
  field_simp [hd1, hd2]; ring

/-- Symmetry-reduced bad triple parameters `(w, r, s)` at `g = gC`. -/
def ReducedBad (w : ℂ) (r s : ℝ) : Prop :=
  ‖w‖ ≤ 1 ∧ 0 < r ∧ ‖w‖ ≤ r ^ 2 ∧ r ^ 2 ≤ ‖w‖ * ‖lamC‖ ∧ -1 ≤ s ∧ s ≤ 1 ∧
  IsBadTriple (sl2Pairing q7Group) gC
    (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1)

/-- 4D scaled-integer box `[wrl, wrh] × [wil, wih] × [rl, rh] × [sl, sh]` at scale `S = 10^6`. -/
structure Box4 where
  /-- Lower bound on `S · w.re`. -/
  wrl : ℤ
  /-- Upper bound on `S · w.re`. -/
  wrh : ℤ
  /-- Lower bound on `S · w.im`. -/
  wil : ℤ
  /-- Upper bound on `S · w.im`. -/
  wih : ℤ
  /-- Lower bound on `S · r`. -/
  rl : ℤ
  /-- Upper bound on `S · r`. -/
  rh : ℤ
  /-- Lower bound on `S · s`. -/
  sl : ℤ
  /-- Upper bound on `S · s`. -/
  sh : ℤ
  deriving DecidableEq, Repr

/-- Membership of `(w, r, s)` in `b : Box4`. -/
def Box4.Mem (b : Box4) (w : ℂ) (r s : ℝ) : Prop :=
  (b.wrl : ℝ) ≤ (S : ℝ) * w.re ∧ (S : ℝ) * w.re ≤ (b.wrh : ℝ) ∧
  (b.wil : ℝ) ≤ (S : ℝ) * w.im ∧ (S : ℝ) * w.im ≤ (b.wih : ℝ) ∧
  (b.rl : ℝ) ≤ (S : ℝ) * r ∧ (S : ℝ) * r ≤ (b.rh : ℝ) ∧
  (b.sl : ℝ) ≤ (S : ℝ) * s ∧ (S : ℝ) * s ≤ (b.sh : ℝ)

/-- Hint-guided depth-2 certificate tree. -/
inductive CoverTree where
  | prune (kind : Fin 5)
  | split (ax : Fin 4) (mid : ℤ) (left right : CoverTree)
  | leaf (cell1 : Bool) (surv : List (Nat × Nat × Nat))
  deriving DecidableEq, Repr

/-! ### Executable pure-integer verifier -/

/-- Split a `Box4` along axis `ax` at `mid`. -/
def splitBox (b : Box4) (ax : Fin 4) (mid : ℤ) : Box4 × Box4 :=
  match ax with
  | ⟨0, _⟩ => ({ b with wrh := mid }, { b with wrl := mid })
  | ⟨1, _⟩ => ({ b with wih := mid }, { b with wil := mid })
  | ⟨2, _⟩ => ({ b with rh := mid }, { b with rl := mid })
  | ⟨3, _⟩ => ({ b with sh := mid }, { b with sl := mid })

/-- Check that `b : Box4` is disjoint from the reduced bad-triple region. -/
def checkPrune (b : Box4) (kind : Fin 5) : Bool :=
  let w0 : CPt := ⟨divFloorBy (b.wrl + b.wrh) 2, divFloorBy (b.wil + b.wih) 2⟩
  let dwR := max (w0.re - b.wrl) (b.wrh - w0.re)
  let dwI := max (w0.im - b.wil) (b.wih - w0.im)
  let radW := isqrtCeil (dwR * dwR + dwI * dwI)
  let w0Lo := cAbsFloor w0
  let w0Hi := cAbsCeil w0
  let wAbsLo := max 0 (w0Lo - radW)
  let wAbsHi := w0Hi + radW
  let omw := cSub ⟨S, 0⟩ w0
  let dHi := cAbsCeil omw + radW
  match kind with
  | ⟨0, _⟩ => decide (wAbsLo > S)
  | ⟨1, _⟩ => decide (0 ≤ b.rh ∧ b.rh * b.rh < wAbsLo * S)
  | ⟨2, _⟩ => decide (0 ≤ b.rl ∧ b.rl * b.rl > wAbsHi * lHi)
  | ⟨3, _⟩ =>
    let l0 := cSub ptLam (cMulApprox ptMu w0)
    let lLoBox := cAbsFloor l0 - (errLam + 4 + divCeil (errMu * (w0Hi + radW) + invLHi * radW))
    decide (lLoBox > dHi)
  | ⟨4, _⟩ =>
    let r0 := cSub ptMu (cMulApprox ptLam w0)
    let rLoBox := cAbsFloor r0 - (errMu + 4 + divCeil (errLam * (w0Hi + radW) + lHi * radW))
    decide (rLoBox > dHi)

/-- Scan a sorted pool bucket at depth 1: every entry with `fLo ≤ fOrig` and `fbLo ≤ fBal`
must either be killed by one of the 4 depth-1 `phiKills` checks or appear in `survXs`. -/
def checkBucket1 (bkt : List PoolEntry) (fOrig fBal rMid irMid r2Lo ir2Lo : ℤ)
    (sMe tiMe : MPtE) (f1 f2 f3 f4 : PhiFunc)
    (w0 t0B u0B : CPt) (radW radT radU w0Hi t0Hi u0Hi dHi : ℤ)
    (survXs : List R0) : Bool :=
  match bkt with
  | [] => true
  | e :: rest =>
    if e.fLo > fOrig then true
    else
      let fbLo := e.n00 + e.n11 + divFloor (e.n01 * r2Lo) + divFloor (e.n10 * ir2Lo)
      let okEntry :=
        if fbLo > fBal then true
        else if funcKills f1 e || funcKills f2 e || funcKills f3 e || funcKills f4 e then true
        else
          let mb := mScaleE (e.m, e.err) rMid irMid
          let k1 := mMulE mb sMe
          if phiKills k1 w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
          else if phiKills (mMulE mCiE k1) w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
          else
            let k3 := mMulE tiMe (mInvE mb)
            if phiKills k3 w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
            else if phiKills (mMulE k3 mCE) w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
            else survXs.elem e.x
      okEntry && checkBucket1 rest fOrig fBal rMid irMid r2Lo ir2Lo sMe tiMe f1 f2 f3 f4
        w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi survXs

/-- Scan a sorted pool bucket at depth 2: every entry with `fLo ≤ fOrig` and `fbLo ≤ fBal`
must be killed by one of the 6 depth-2 `funcKills` fast checks or `phiKills` fallbacks. -/
def checkBucket2 (bkt : List PoolEntry) (fOrig fBal rMid irMid r2Lo ir2Lo : ℤ)
    (sm tim s2 ti2 : MPtE) (f1 f2 f3 f4 f5 f6 : PhiFunc)
    (w0 t0B u0B : CPt) (radW radT radU w0Hi t0Hi u0Hi dHi : ℤ) : Bool :=
  match bkt with
  | [] => true
  | e :: rest =>
    if e.fLo > fOrig then true
    else
      let fbLo := e.n00 + e.n11 + divFloor (e.n01 * r2Lo) + divFloor (e.n10 * ir2Lo)
      let okEntry :=
        if fbLo > fBal then true
        else if funcKills f1 e || funcKills f2 e || funcKills f3 e ||
          funcKills f4 e || funcKills f5 e || funcKills f6 e then true
        else
          let mb := mScaleE (e.m, e.err) rMid irMid
          let am := mMulE mb sm
          if phiKills am w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
          else if phiKills (mMulE mCiE am) w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
          else if phiKills (mMulE ti2 am) w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
          else
            let bim := mMulE tim (mInvE mb)
            if phiKills bim w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
            else if phiKills (mMulE bim mCE) w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi then true
            else phiKills (mMulE bim s2) w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi
      okEntry && checkBucket2 rest fOrig fBal rMid irMid r2Lo ir2Lo sm tim s2 ti2
        f1 f2 f3 f4 f5 f6 w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi

/-- Select the `i`-th entry of a 3-element tuple `(a, b, c)`. -/
def pick3 {α : Type} (a b c : α) : Nat → Option α
  | 0 => some a
  | 1 => some b
  | 2 => some c
  | _ => none


/-- Precomputed box parameters and universal Cramer bounds for a leaf of `CoverTree`. -/
structure LeafCtx where
  /-- Midpoint of the `w`-box at scale `S`. -/
  w0 : CPt
  /-- Radius of the `w`-box at scale `S`. -/
  radW : ℤ
  /-- Upper bound on `S · ‖w0‖`. -/
  w0Hi : ℤ
  /-- Upper bound on `S · ‖1 - w‖`. -/
  dHi : ℤ
  /-- Lower bound on `S · ‖lamC - muC · w‖`. -/
  lLoBox : ℤ
  /-- Lower bound on `S · ‖muC - lamC · w‖`. -/
  rLoBox : ℤ
  /-- Midpoint of the `r`-interval at scale `S`. -/
  rMid : ℤ
  /-- Floor approximation `⌊S² / rMid⌋` of `S / rM`. -/
  irMid : ℤ
  /-- Lower bound on `S · rM²`. -/
  r2Lo : ℤ
  /-- Lower bound on `S · rM⁻²`. -/
  ir2Lo : ℤ
  /-- Upper bound on `S · max(rM², rM⁻²)`. -/
  scaleFac : ℤ
  /-- Midpoint of the balanced `tb`-box at scale `S`. -/
  t0B : CPt
  /-- Radius of the balanced `tb`-box at scale `S`. -/
  radT : ℤ
  /-- Upper bound on `S · ‖t0B‖`. -/
  t0Hi : ℤ
  /-- Midpoint of the balanced `ub`-box at scale `S`. -/
  u0B : CPt
  /-- Radius of the balanced `ub`-box at scale `S`. -/
  radU : ℤ
  /-- Upper bound on `S · ‖u0B‖`. -/
  u0Hi : ℤ
  /-- Universal Cramer upper bound on `S · vNormSq(M s · (1, tb))`. -/
  k2Hi : ℤ
  /-- Universal Cramer upper bound on `S · vNormSq(M t · (ub, 1))`. -/
  l2HiCap : ℤ
  /-- Square-root bound `⌈√(k2Hi · S)⌉`. -/
  kHi : ℤ
  /-- Square-root bound `⌈√(l2HiCap · S)⌉`. -/
  lHiCap : ℤ
  deriving DecidableEq

/-- Precompute `LeafCtx` for a valid nondegenerate `Box4`. -/
def mkLeafCtx (b : Box4) : Option LeafCtx :=
  if !(decide (b.wrl ≤ b.wrh ∧ b.wil ≤ b.wih ∧ 0 < b.rl ∧ b.rl ≤ b.rh ∧ b.sl ≤ b.sh)) then none
  else
    let w0 : CPt := ⟨divFloorBy (b.wrl + b.wrh) 2, divFloorBy (b.wil + b.wih) 2⟩
    let dwR := max (w0.re - b.wrl) (b.wrh - w0.re)
    let dwI := max (w0.im - b.wil) (b.wih - w0.im)
    let radW := isqrtCeil (dwR * dwR + dwI * dwI)
    let w0Lo := cAbsFloor w0
    let w0Hi := cAbsCeil w0
    let wAbsLo := max 0 (w0Lo - radW)
    let wAbsHi := w0Hi + radW
    let omw := cSub ⟨S, 0⟩ w0
    let dHi := cAbsCeil omw + radW
    let l0 := cSub ptLam (cMulApprox ptMu w0)
    let lLoBox := cAbsFloor l0 - (errLam + 4 + divCeil (errMu * (w0Hi + radW) + invLHi * radW))
    let r0 := cSub ptMu (cMulApprox ptLam w0)
    let rLoBox := cAbsFloor r0 - (errMu + 4 + divCeil (errLam * (w0Hi + radW) + lHi * radW))
    let rMid := divFloorBy (b.rl + b.rh) 2
    let irMid := divFloorBy (S * S) rMid
    let r2Lo := divFloor (rMid * rMid)
    let r2Hi := divCeil (rMid * rMid)
    let ir2Lo := divFloor (irMid * irMid)
    let ir2Hi := divCeil ((irMid + 1) * (irMid + 1))
    let scaleFac := max r2Hi ir2Hi
    let rhoLo := divFloorBy (b.rl * S) rMid
    let rhoHi := divCeilBy (b.rh * S) rMid
    let irhoLo := divFloorBy (rMid * S) b.rh
    let irhoHi := divCeilBy (rMid * S) b.rl
    let s0 := divFloorBy (b.sl + b.sh) 2
    let ds := max (s0 - b.sl) (b.sh - s0)
    let sMinSq := if b.sl ≤ 0 ∧ 0 ≤ b.sh then 0
      else min (divFloor (b.sl * b.sl)) (divFloor (b.sh * b.sh))
    let s0Sq := divFloor (s0 * s0)
    let denLo := isqrtFloor ((S + sMinSq) * (S + s0Sq))
    if denLo ≤ 0 then none
    else
      let uErr := divCeilBy (2 * ds * S) denLo
      let s0SqEx := s0 * s0
      let denEx := S * S + s0SqEx
      let t0B : CPt := ⟨divFloorBy ((S * S - s0SqEx) * S) denEx,
        divFloorBy (2 * s0 * S * S) denEx⟩
      let radT := max (rhoHi - S) (S - rhoLo) + uErr + 2
      let t0Hi := cAbsCeil t0B
      let u0B := cMulApprox w0 (cConj t0B)
      let radU := divCeil (radW * irhoHi +
        w0Hi * (max (irhoHi - S) (S - irhoLo) + uErr + 2)) + 3
      let u0Hi := cAbsCeil u0B
      let wNsqLo := divFloor (wAbsLo * wAbsLo)
      let wNsqHi := min S (divCeil (wAbsHi * wAbsHi))
      let irhoLo2 := divFloor (irhoLo * irhoLo)
      let irhoHi2 := divCeil (irhoHi * irhoHi)
      let rhoLo2 := divFloor (rhoLo * rhoLo)
      let rhoHi2 := divCeil (rhoHi * rhoHi)
      let wqCqLo := divFloor (divFloor (wNsqLo * deltaSqLo) * irhoLo2)
      let wpCpLo := divFloor (rhoLo2 * deltaSqLo)
      if wqCqLo ≤ 0 ∨ wpCpLo ≤ 0 then none
      else
        let sqPHi := S + rhoHi2
        let sqCpHi := l2Hi + divCeil (rhoHi2 * invL2Hi)
        let dotPCpHi := wbHi + divCeil (max (rhoHi2 - S) (S - rhoLo2) * invLHi)
        let u2Lo := divFloor (wNsqLo * irhoLo2)
        let u2Hi := divCeil (wNsqHi * irhoHi2)
        let u2Mid := divFloorBy (u2Lo + u2Hi) 2
        let u2Rad := max (u2Mid - u2Lo) (u2Hi - u2Mid)
        let sqQHi := S + u2Hi
        let sqCqHi := divCeil (l2Hi * u2Hi) + invL2Hi
        let luMu := cAdd ⟨divFloor (ptLam.re * u2Mid), divFloor (ptLam.im * u2Mid)⟩ ptMu
        let dotQCqHi := cAbsCeil luMu + divCeil (errLam * u2Hi) + errMu + 4 +
          divCeil (lHi * u2Rad)
        let dHi2 := divCeil (dHi * dHi)
        let k2Hi := divCeilBy (dHi2 * (sqQHi + sqCqHi + 2 * dotQCqHi)) wqCqLo
        let l2HiCap := divCeilBy (dHi2 * (sqPHi + sqCpHi + 2 * dotPCpHi)) wpCpLo
        let kHi := isqrtCeil (k2Hi * S)
        let lHiCap := isqrtCeil (l2HiCap * S)
        some ⟨w0, radW, w0Hi, dHi, lLoBox, rLoBox, rMid, irMid, r2Lo, ir2Lo, scaleFac,
          t0B, radT, t0Hi, u0B, radU, u0Hi, k2Hi, l2HiCap, kHi, lHiCap⟩

/-- Depth-1 bucket verification on a precomputed `LeafCtx`. -/
def checkDepth1 (ctx : LeafCtx) (cell1 : Bool) (survXs : List R0) : Bool :=
  let s1Me := if cell1 then mOneE else mCE
  let t1Me := if cell1 then mCE else mOneE
  let ti1Me := if cell1 then mCiE else mOneE
  let wxyLo1 := if cell1 then ctx.rLoBox else ctx.lLoBox
  if wxyLo1 ≤ 0 then false
  else
    let trLim1 := divFloorBy (4 * ctx.dHi * ctx.dHi) (wxyLo1 * wxyLo1)
    let wxyLo1Sq := divFloor (wxyLo1 * wxyLo1)
    if trLim1 ≥ 18 ∨ wxyLo1Sq ≤ 0 then false
    else
      let nxHi := normMpHi s1Me ctx.t0B ctx.radT ctx.t0Hi
      let nyHi := normMqHi t1Me ctx.u0B ctx.radU ctx.u0Hi
      let dxyHi := dotMpNqHi s1Me t1Me ctx.t0B ctx.u0B ctx.radT ctx.radU ctx.t0Hi ctx.u0Hi
      let numFb := divCeil (ctx.k2Hi * divCeil (nyHi * nyHi) +
        ctx.l2HiCap * divCeil (nxHi * nxHi) + 2 * divCeil (ctx.kHi * ctx.lHiCap) * dxyHi)
      let fBal1 := divCeilBy (numFb * S) wxyLo1Sq
      let fOrig1 := divCeil (fBal1 * ctx.scaleFac)
      if fOrig1 > 95 * S then false
      else
        let f1 := mkPhiFunc mOneE s1Me false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        let f2 := mkPhiFunc mCiE s1Me false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        let f3 := mkPhiFunc ti1Me mOneE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        let f4 := mkPhiFunc ti1Me mCE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
          ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
        (if 2 ≤ trLim1 then checkBucket1 poolT2 fOrig1 fBal1 ctx.rMid ctx.irMid ctx.r2Lo ctx.ir2Lo
          s1Me ti1Me f1 f2 f3 f4 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU ctx.w0Hi
          ctx.t0Hi ctx.u0Hi ctx.dHi survXs else true) &&
        (if 8 ≤ trLim1 then checkBucket1 poolT8 fOrig1 fBal1 ctx.rMid ctx.irMid ctx.r2Lo ctx.ir2Lo
          s1Me ti1Me f1 f2 f3 f4 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU ctx.w0Hi
          ctx.t0Hi ctx.u0Hi ctx.dHi survXs else true) &&
        (if 14 ≤ trLim1 then checkBucket1 poolT14 fOrig1 fBal1 ctx.rMid ctx.irMid ctx.r2Lo ctx.ir2Lo
          s1Me ti1Me f1 f2 f3 f4 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU ctx.w0Hi
          ctx.t0Hi ctx.u0Hi ctx.dHi survXs else true) &&
        (if 16 ≤ trLim1 then checkBucket1 poolT16 fOrig1 fBal1 ctx.rMid ctx.irMid ctx.r2Lo ctx.ir2Lo
          s1Me ti1Me f1 f2 f3 f4 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU ctx.w0Hi
          ctx.t0Hi ctx.u0Hi ctx.dHi survXs else true)

/-- Depth-2 verification for a single survivor `e1` and hint cell `(ii, jj)`. -/
def checkDepth2One (ctx : LeafCtx) (cell1 : Bool) (e1 : PoolEntry) (ii jj : Nat) : Bool :=
  let s1Me := if cell1 then mOneE else mCE
  let t1Me := if cell1 then mCE else mOneE
  let mb1 := mScaleE (e1.m, e1.err) ctx.rMid ctx.irMid
  let s2 := mMulE mb1 s1Me
  let t2 := mMulE mb1 t1Me
  let ti2 := mInvE t2
  match pick3 mOneE mCE s2 ii, pick3 mOneE mCE t2 jj, pick3 mOneE mCiE ti2 jj with
  | some sm, some tm, some tim =>
    let wxyLo2 := phiLo (mMulE tim sm) ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT ctx.radU
      ctx.w0Hi ctx.t0Hi ctx.u0Hi
    let wxyLo2Sq := divFloor (wxyLo2 * wxyLo2)
    if wxyLo2 ≤ 0 ∨ wxyLo2Sq ≤ 0 then false
    else
      let trLim2 := divFloorBy (4 * ctx.dHi * ctx.dHi) (wxyLo2 * wxyLo2)
      if trLim2 ≥ 18 then false
      else
        let nx2 := normMpHi sm ctx.t0B ctx.radT ctx.t0Hi
        let ny2 := normMqHi tm ctx.u0B ctx.radU ctx.u0Hi
        let dxy2 := dotMpNqHi sm tm ctx.t0B ctx.u0B ctx.radT ctx.radU ctx.t0Hi ctx.u0Hi
        let numFb2 := divCeil (ctx.k2Hi * divCeil (ny2 * ny2) +
          ctx.l2HiCap * divCeil (nx2 * nx2) + 2 * divCeil (ctx.kHi * ctx.lHiCap) * dxy2)
        let fBal2 := divCeilBy (numFb2 * S) wxyLo2Sq
        let fOrig2 := divCeil (fBal2 * ctx.scaleFac)
        if fOrig2 > 95 * S then false
        else
          let f1 := mkPhiFunc mOneE sm false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
            ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
          let f2 := mkPhiFunc mCiE sm false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
            ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
          let f3 := mkPhiFunc ti2 sm false ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
            ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
          let f4 := mkPhiFunc tim mOneE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
            ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
          let f5 := mkPhiFunc tim mCE true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
            ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
          let f6 := mkPhiFunc tim s2 true ctx.rMid ctx.irMid ctx.w0 ctx.t0B ctx.u0B
            ctx.radW ctx.radT ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi
          (if 2 ≤ trLim2 then checkBucket2 poolT2 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
            ctx.ir2Lo sm tim s2 ti2 f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
            ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true) &&
          (if 8 ≤ trLim2 then checkBucket2 poolT8 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
            ctx.ir2Lo sm tim s2 ti2 f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
            ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true) &&
          (if 14 ≤ trLim2 then checkBucket2 poolT14 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
            ctx.ir2Lo sm tim s2 ti2 f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
            ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true) &&
          (if 16 ≤ trLim2 then checkBucket2 poolT16 fOrig2 fBal2 ctx.rMid ctx.irMid ctx.r2Lo
            ctx.ir2Lo sm tim s2 ti2 f1 f2 f3 f4 f5 f6 ctx.w0 ctx.t0B ctx.u0B ctx.radW ctx.radT
            ctx.radU ctx.w0Hi ctx.t0Hi ctx.u0Hi ctx.dHi else true)
  | _, _, _ => false

/-- Check a depth-1 or depth-2 leaf on `b : Box4`. -/
def checkLeaf (b : Box4) (cell1 : Bool) (surv : List (Nat × Nat × Nat)) : Bool :=
  match mkLeafCtx b with
  | none => false
  | some ctx =>
    let survEntries := surv.filterMap fun (idx, ii, jj) ↦
      match poolAll[idx]? with
      | some e => some (e, ii, jj)
      | none => none
    if survEntries.length ≠ surv.length then false
    else
      checkDepth1 ctx cell1 (survEntries.map fun p ↦ p.1.x) &&
      survEntries.all fun (e1, ii, jj) ↦ checkDepth2One ctx cell1 e1 ii jj

/-- Recursive certificate verifier on `Box4`. -/
def checkTree (b : Box4) : CoverTree → Bool
  | .prune kind => checkPrune b kind
  | .split ax mid l r =>
    let (bl, br) := splitBox b ax mid
    checkTree bl l && checkTree br r
  | .leaf cell1 surv => checkLeaf b cell1 surv


/-! ### Soundness proofs -/

lemma box_w_mem {b : Box4} {w : ℂ} {r s : ℝ} (hmem : b.Mem w r s) :
    let w0 : CPt := ⟨divFloorBy (b.wrl + b.wrh) 2, divFloorBy (b.wil + b.wih) 2⟩
    let dwR := max (w0.re - b.wrl) (b.wrh - w0.re)
    let dwI := max (w0.im - b.wil) (b.wih - w0.im)
    let radW := isqrtCeil (dwR * dwR + dwI * dwI)
    w0.Mem radW w := by
  intro w0 dwR dwI radW
  have h1 : |w.re - (w0.re : ℝ) / (S : ℝ)| ≤ (dwR : ℝ) / (S : ℝ) := by
    have hlo : (b.wrl : ℝ) / (S : ℝ) ≤ w.re := (div_le_iff₀' sPos).mpr hmem.1
    have hhi : w.re ≤ (b.wrh : ℝ) / (S : ℝ) := (le_div_iff₀' sPos).mpr hmem.2.1
    have ha : (w0.re : ℝ) - (b.wrl : ℝ) ≤ (dwR : ℝ) := by exact_mod_cast le_max_left _ _
    have hb : (b.wrh : ℝ) - (w0.re : ℝ) ≤ (dwR : ℝ) := by exact_mod_cast le_max_right _ _
    rw [abs_le]
    constructor
    · have : -((dwR : ℝ) / (S : ℝ)) ≤ (b.wrl : ℝ) / (S : ℝ) - (w0.re : ℝ) / (S : ℝ) := by
        rw [← neg_div, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
      linarith
    · have : (b.wrh : ℝ) / (S : ℝ) - (w0.re : ℝ) / (S : ℝ) ≤ (dwR : ℝ) / (S : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
      linarith
  have h2 : |w.im - (w0.im : ℝ) / (S : ℝ)| ≤ (dwI : ℝ) / (S : ℝ) := by
    have hlo : (b.wil : ℝ) / (S : ℝ) ≤ w.im := (div_le_iff₀' sPos).mpr hmem.2.2.1
    have hhi : w.im ≤ (b.wih : ℝ) / (S : ℝ) := (le_div_iff₀' sPos).mpr hmem.2.2.2.1
    have ha : (w0.im : ℝ) - (b.wil : ℝ) ≤ (dwI : ℝ) := by exact_mod_cast le_max_left _ _
    have hb : (b.wih : ℝ) - (w0.im : ℝ) ≤ (dwI : ℝ) := by exact_mod_cast le_max_right _ _
    rw [abs_le]
    constructor
    · have : -((dwI : ℝ) / (S : ℝ)) ≤ (b.wil : ℝ) / (S : ℝ) - (w0.im : ℝ) / (S : ℝ) := by
        rw [← neg_div, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
      linarith
    · have : (b.wih : ℝ) / (S : ℝ) - (w0.im : ℝ) / (S : ℝ) ≤ (dwI : ℝ) / (S : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) sPos.le
      linarith
  rw [cpt_mem_iff]
  have hsq : ‖w - w0.toC‖ ^ 2 ≤ ((radW : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
    simp only [Complex.sub_re, Complex.sub_im, CPt.toC]
    have hr2 : (w.re - (w0.re : ℝ) / (S : ℝ)) ^ 2 ≤ ((dwR : ℝ) / (S : ℝ)) ^ 2 := by
      rw [← sq_abs (w.re - (w0.re : ℝ) / (S : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hi2 : (w.im - (w0.im : ℝ) / (S : ℝ)) ^ 2 ≤ ((dwI : ℝ) / (S : ℝ)) ^ 2 := by
      rw [← sq_abs (w.im - (w0.im : ℝ) / (S : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hrad := le_isqrtCeil_sq (dwR * dwR + dwI * dwI)
    have hrew : ((dwR : ℝ) / (S : ℝ)) ^ 2 + ((dwI : ℝ) / (S : ℝ)) ^ 2 =
        ((dwR * dwR + dwI * dwI : ℤ) : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
    have hdiv := div_le_div_of_nonneg_right hrad (sq_nonneg (S : ℝ))
    linarith
  have hnn : (0 : ℝ) ≤ (radW : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast isqrtCeil_nonneg _) sPos.le
  nlinarith [norm_nonneg (w - w0.toC)]

lemma linear_lo_bound {a b w : ℂ} {pA pB w0 : CPt} {eA eB bHi radW w0Hi : ℤ}
    (ha : pA.Mem eA a) (hb : pB.Mem eB b) (hw : w0.Mem radW w)
    (hb_norm : ‖b‖ ≤ (bHi : ℝ) / (S : ℝ)) (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ))
    (heB : 0 ≤ eB) (hrw : 0 ≤ radW) :
    ((cAbsFloor (cSub pA (cMulApprox pB w0)) -
      (eA + 4 + divCeil (eB * (w0Hi + radW) + bHi * radW)) : ℤ) : ℝ) / (S : ℝ) ≤ ‖a - b * w‖ := by
  have hw_le : ‖w‖ ≤ ((w0Hi : ℝ) + (radW : ℝ)) / (S : ℝ) := by
    have h1 : ‖w‖ ≤ ‖w0.toC‖ + ‖w - w0.toC‖ := by
      simpa [add_sub_cancel] using norm_add_le w0.toC (w - w0.toC)
    have hwd : ‖w - w0.toC‖ ≤ (radW : ℝ) / (S : ℝ) := hw
    rw [add_div]; linarith
  have hdiff : ‖(a - b * w) - (cSub pA (cMulApprox pB w0)).toC‖ ≤
      ((eA + 4 + divCeil (eB * (w0Hi + radW) + bHi * radW) : ℤ) : ℝ) / (S : ℝ) := by
    have hsp2 : (a - b * w) - (cSub pA (cMulApprox pB w0)).toC =
        (a - pA.toC) + (-(b - pB.toC) * w0.toC +
        (-b * (w - w0.toC) - (pB.toC * w0.toC - (cMulApprox pB w0).toC))) := by
      rw [cSub_toC]; ring
    rw [hsp2]
    have htri1 := norm_add_le (a - pA.toC) (-(b - pB.toC) * w0.toC +
      (-b * (w - w0.toC) - (pB.toC * w0.toC - (cMulApprox pB w0).toC)))
    have htri2 := norm_add_le (-(b - pB.toC) * w0.toC)
      (-b * (w - w0.toC) - (pB.toC * w0.toC - (cMulApprox pB w0).toC))
    have htri3 := norm_sub_le (-b * (w - w0.toC)) (pB.toC * w0.toC - (cMulApprox pB w0).toC)
    have ha' : ‖a - pA.toC‖ ≤ (eA : ℝ) / (S : ℝ) := ha
    have hb' : ‖b - pB.toC‖ ≤ (eB : ℝ) / (S : ℝ) := hb
    have hw' : ‖w - w0.toC‖ ≤ (radW : ℝ) / (S : ℝ) := hw
    have h1 : ‖-(b - pB.toC) * w0.toC‖ ≤ (eB : ℝ) * (w0Hi : ℝ) / (S : ℝ) ^ 2 := by
      rw [norm_mul, norm_neg]
      have := mul_le_mul hb' hw0 (norm_nonneg _) (div_nonneg (by exact_mod_cast heB) sPos.le)
      linarith [show (eB : ℝ) / (S : ℝ) * ((w0Hi : ℝ) / (S : ℝ)) =
        (eB : ℝ) * (w0Hi : ℝ) / (S : ℝ) ^ 2 by ring]
    have h2 : ‖-b * (w - w0.toC)‖ ≤ (bHi : ℝ) * (radW : ℝ) / (S : ℝ) ^ 2 := by
      rw [norm_mul, norm_neg]
      have := mul_le_mul hb_norm hw' (norm_nonneg _) (le_trans (norm_nonneg b) hb_norm)
      linarith [show (bHi : ℝ) / (S : ℝ) * ((radW : ℝ) / (S : ℝ)) =
        (bHi : ℝ) * (radW : ℝ) / (S : ℝ) ^ 2 by ring]
    have h3 : ‖pB.toC * w0.toC - (cMulApprox pB w0).toC‖ ≤ (3 / 2 : ℝ) / (S : ℝ) :=
      cMulApprox_err pB w0
    have h4 : (eB : ℝ) * (w0Hi : ℝ) / (S : ℝ) ^ 2 + (bHi : ℝ) * (radW : ℝ) / (S : ℝ) ^ 2 ≤
        (divCeil (eB * (w0Hi + radW) + bHi * radW) : ℝ) / (S : ℝ) := by
      have hebrw : (0 : ℝ) ≤ (eB : ℝ) * (radW : ℝ) :=
        mul_nonneg (by exact_mod_cast heB) (by exact_mod_cast hrw)
      have hnum : (eB : ℝ) * (w0Hi : ℝ) + (bHi : ℝ) * (radW : ℝ) ≤
          ((eB * (w0Hi + radW) + bHi * radW : ℤ) : ℝ) := by push_cast; linarith
      have hd := div_le_div_of_nonneg_right hnum (sq_nonneg (S : ℝ))
      have hrew : ((eB * (w0Hi + radW) + bHi * radW : ℤ) : ℝ) / (S : ℝ) ^ 2 =
          (((eB * (w0Hi + radW) + bHi * radW : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      rw [← add_div]; rw [hrew] at hd
      exact le_trans hd (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
    have h5 : (3 / 2 : ℝ) / (S : ℝ) ≤ (4 : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) sPos.le
    have hcast : ((eA + 4 + divCeil (eB * (w0Hi + radW) + bHi * radW) : ℤ) : ℝ) / (S : ℝ) =
        (eA : ℝ) / (S : ℝ) + (4 : ℝ) / (S : ℝ) +
        (divCeil (eB * (w0Hi + radW) + bHi * radW) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith
  have hrev : ‖(cSub pA (cMulApprox pB w0)).toC‖ -
      ‖(a - b * w) - (cSub pA (cMulApprox pB w0)).toC‖ ≤ ‖a - b * w‖ := by
    have h1 := norm_add_le (a - b * w) ((cSub pA (cMulApprox pB w0)).toC - (a - b * w))
    have h2 : (a - b * w) + ((cSub pA (cMulApprox pB w0)).toC - (a - b * w)) =
        (cSub pA (cMulApprox pB w0)).toC := by ring
    rw [h2, norm_sub_rev (cSub pA (cMulApprox pB w0)).toC] at h1; linarith
  have hfl := cAbsFloor_le (cSub pA (cMulApprox pB w0))
  have hsub : ((cAbsFloor (cSub pA (cMulApprox pB w0)) -
      (eA + 4 + divCeil (eB * (w0Hi + radW) + bHi * radW)) : ℤ) : ℝ) / (S : ℝ) =
      (cAbsFloor (cSub pA (cMulApprox pB w0)) : ℝ) / (S : ℝ) -
      ((eA + 4 + divCeil (eB * (w0Hi + radW) + bHi * radW) : ℤ) : ℝ) / (S : ℝ) := by
    push_cast; ring
  linarith

lemma gC_mat_eq : gC.1.1 = matC := by
  simp [gC, q7ElemOfR0, r0ToSL2, r0ToMat, r0C]

lemma reducedBad_wedges {w : ℂ} {r s : ℝ} (hred : ReducedBad w r s) :
    let t := (r : ℂ) * weierU s
    sl2Wedge ((1 : ℂ), t) (w / t, (1 : ℂ)) = 1 - w ∧
    sl2Wedge (sl2Act gC.1 ((1 : ℂ), t)) (w / t, (1 : ℂ)) = lamC - muC * w ∧
    sl2Wedge ((1 : ℂ), t) (sl2Act gC.1 (w / t, (1 : ℂ))) = muC - lamC * w := by
  intro t
  have ht : t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hred.2.1.ne') (weierU_ne_zero s)
  refine ⟨?_, ?_, ?_⟩
  · simp only [sl2Wedge]; field_simp [ht]
  · simp only [sl2Wedge, sl2Act, gC_mat_eq, matC, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ht]; ring
  · simp only [sl2Wedge, sl2Act, gC_mat_eq, matC, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ht]; ring

/-- Soundness of `checkPrune`: no reduced bad triple lies in a pruned box. -/
lemma checkPrune_sound {b : Box4} {kind : Fin 5} (hchk : checkPrune b kind = true)
    {w : ℂ} {r s : ℝ} (hmem : b.Mem w r s) (hred : ReducedBad w r s) : False := by
  set w0 : CPt := ⟨divFloorBy (b.wrl + b.wrh) 2, divFloorBy (b.wil + b.wih) 2⟩
  set dwR := max (w0.re - b.wrl) (b.wrh - w0.re)
  set dwI := max (w0.im - b.wil) (b.wih - w0.im)
  set radW := isqrtCeil (dwR * dwR + dwI * dwI)
  set w0Lo := cAbsFloor w0
  set w0Hi := cAbsCeil w0
  set wAbsLo := max 0 (w0Lo - radW)
  set wAbsHi := w0Hi + radW
  set omw := cSub ⟨S, 0⟩ w0
  set dHi := cAbsCeil omw + radW
  have hw_mem : w0.Mem radW w := box_w_mem hmem
  have hw_d : ‖w - w0.toC‖ ≤ (radW : ℝ) / (S : ℝ) := hw_mem
  have hrw_nn : 0 ≤ radW := isqrtCeil_nonneg _
  have hw_lo : (wAbsLo : ℝ) / (S : ℝ) ≤ ‖w‖ := by
    by_cases h0 : w0Lo - radW ≤ 0
    · have : wAbsLo = 0 := max_eq_left h0
      rw [this]; simp [norm_nonneg]
    · push Not at h0
      have : wAbsLo = w0Lo - radW := max_eq_right h0.le
      rw [this]
      have hrev : ‖w0.toC‖ - ‖w - w0.toC‖ ≤ ‖w‖ := by
        have h1 := norm_add_le w (w0.toC - w)
        rw [add_sub_cancel, norm_sub_rev] at h1; linarith
      have hfl := cAbsFloor_le w0
      push_cast; rw [sub_div]; linarith
  have hw_hi : ‖w‖ ≤ (wAbsHi : ℝ) / (S : ℝ) := by
    have htri : ‖w‖ ≤ ‖w0.toC‖ + ‖w - w0.toC‖ := by
      simpa [add_sub_cancel] using norm_add_le w0.toC (w - w0.toC)
    have hcl := le_cAbsCeil w0
    dsimp only [wAbsHi]; push_cast; rw [add_div]; linarith
  have hd_hi : ‖1 - w‖ ≤ (dHi : ℝ) / (S : ℝ) := by
    have hsp : 1 - w = omw.toC - (w - w0.toC) := by
      simp only [omw, cSub_toC]
      have h1 : (⟨S, 0⟩ : CPt).toC = 1 := by
        apply Complex.ext <;> simp [CPt.toC, sPos.ne']
      rw [h1]; ring
    rw [hsp]
    have htri := norm_sub_le omw.toC (w - w0.toC)
    have hcl := le_cAbsCeil omw
    dsimp only [dHi]; push_cast; rw [add_div]; linarith
  have hwed := reducedBad_wedges hred
  have hbad := hred.2.2.2.2.2.2
  have hlam_le : ‖lamC - muC * w‖ ≤ ‖1 - w‖ := by
    have h1 := hbad.2.2.2.1
    dsimp only [sl2Pairing] at h1
    rw [hwed.1, hwed.2.1] at h1; exact h1
  have hmu_le : ‖muC - lamC * w‖ ≤ ‖1 - w‖ := by
    have h1 := hbad.2.2.2.2
    dsimp only [sl2Pairing] at h1
    rw [hwed.1, hwed.2.2] at h1; exact h1
  fin_cases kind
  · simp only [checkPrune, decide_eq_true_eq] at hchk
    have hgt : (1 : ℝ) < (wAbsLo : ℝ) / (S : ℝ) := by
      rw [lt_div_iff₀ sPos, one_mul]; exact_mod_cast hchk
    linarith [hred.1]
  · simp only [checkPrune, decide_eq_true_eq] at hchk
    have hrh : r ≤ (b.rh : ℝ) / (S : ℝ) := (le_div_iff₀' sPos).mpr hmem.2.2.2.2.2.1
    have hr2 : r ^ 2 ≤ ((b.rh : ℝ) / (S : ℝ)) ^ 2 := pow_le_pow_left₀ hred.2.1.le hrh 2
    have hlt : ((b.rh : ℝ) / (S : ℝ)) ^ 2 < (wAbsLo : ℝ) / (S : ℝ) := by
      rw [div_pow]
      have h1 : ((b.rh * b.rh : ℤ) : ℝ) < ((wAbsLo * S : ℤ) : ℝ) := by exact_mod_cast hchk.2
      have h2 : ((b.rh * b.rh : ℤ) : ℝ) / (S : ℝ) ^ 2 <
          ((wAbsLo * S : ℤ) : ℝ) / (S : ℝ) ^ 2 :=
        div_lt_div_of_pos_right h1 (sq_pos_of_pos sPos)
      have hrew1 : ((b.rh * b.rh : ℤ) : ℝ) / (S : ℝ) ^ 2 = (b.rh : ℝ) ^ 2 / (S : ℝ) ^ 2 := by
        push_cast; ring
      have hrew2 : ((wAbsLo * S : ℤ) : ℝ) / (S : ℝ) ^ 2 = (wAbsLo : ℝ) / (S : ℝ) := by
        push_cast; field_simp [sPos.ne']
      linarith
    linarith [hred.2.2.1]
  · simp only [checkPrune, decide_eq_true_eq] at hchk
    have hrl : (b.rl : ℝ) / (S : ℝ) ≤ r := (div_le_iff₀' sPos).mpr hmem.2.2.2.2.1
    have hr2 : ((b.rl : ℝ) / (S : ℝ)) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hchk.1) sPos.le) hrl 2
    have hmul : ‖w‖ * ‖lamC‖ ≤ ((wAbsHi : ℝ) / (S : ℝ)) * ((lHi : ℝ) / (S : ℝ)) :=
      mul_le_mul hw_hi lamC_norm_bounds.2 (norm_nonneg _)
        (le_trans (norm_nonneg w) hw_hi)
    have hgt : ((wAbsHi : ℝ) / (S : ℝ)) * ((lHi : ℝ) / (S : ℝ)) < ((b.rl : ℝ) / (S : ℝ)) ^ 2 := by
      have h1 : ((wAbsHi * lHi : ℤ) : ℝ) < ((b.rl * b.rl : ℤ) : ℝ) := by exact_mod_cast hchk.2
      have h2 := div_lt_div_of_pos_right h1 (sq_pos_of_pos sPos)
      have hrew1 : ((wAbsHi * lHi : ℤ) : ℝ) / (S : ℝ) ^ 2 =
          ((wAbsHi : ℝ) / (S : ℝ)) * ((lHi : ℝ) / (S : ℝ)) := by push_cast; ring
      have hrew2 : ((b.rl * b.rl : ℤ) : ℝ) / (S : ℝ) ^ 2 = ((b.rl : ℝ) / (S : ℝ)) ^ 2 := by
        push_cast; ring
      linarith
    linarith [hred.2.2.2.1]
  · simp only [checkPrune, decide_eq_true_eq] at hchk
    have hlo := linear_lo_bound mem_ptLam mem_ptMu hw_mem muC_norm_le (le_cAbsCeil w0)
      (by decide) hrw_nn
    have hgt : (dHi : ℝ) / (S : ℝ) <
        ((cAbsFloor (cSub ptLam (cMulApprox ptMu w0)) -
          (errLam + 4 + divCeil (errMu * (w0Hi + radW) + invLHi * radW)) : ℤ) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hchk) sPos
    linarith
  · simp only [checkPrune, decide_eq_true_eq] at hchk
    have hlo := linear_lo_bound mem_ptMu mem_ptLam hw_mem lamC_norm_bounds.2 (le_cAbsCeil w0)
      (by decide) hrw_nn
    have hgt : (dHi : ℝ) / (S : ℝ) <
        ((cAbsFloor (cSub ptMu (cMulApprox ptLam w0)) -
          (errMu + 4 + divCeil (errLam * (w0Hi + radW) + lHi * radW)) : ℤ) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hchk) sPos
    linarith

/-! ### Bucket scanning soundness lemmas -/

lemma checkBucket1_sound {bkt : List PoolEntry} {tn : ℤ}
    (hsound : ∀ e ∈ bkt, e.Sound tn) (hsort : bkt.Pairwise (fun a b ↦ a.fLo ≤ b.fLo))
    {fOrig fBal rMid irMid r2Lo ir2Lo : ℤ}
    {sMe tiMe : MPtE} {sMat tiMat : Matrix (Fin 2) (Fin 2) ℂ}
    {f1 f2 f3 f4 : PhiFunc}
    {w0 t0B u0B : CPt} {w tb ub : ℂ} {radW radT radU w0Hi t0Hi u0Hi dHi : ℤ}
    {survXs : List R0}
    (hf1 : f1 = mkPhiFunc mOneE sMe false rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf2 : f2 = mkPhiFunc mCiE sMe false rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf3 : f3 = mkPhiFunc tiMe mOneE true rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf4 : f4 = mkPhiFunc tiMe mCE true rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hchk : checkBucket1 bkt fOrig fBal rMid irMid r2Lo ir2Lo sMe tiMe f1 f2 f3 f4
      w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi survXs = true)
    {e : PoolEntry} (he : e ∈ bkt) (hfOrig : e.fLo ≤ fOrig)
    (hrMid : 0 < rMid) (hirMid : irMid = divFloorBy (S * S) rMid)
    (hr2Lo : (r2Lo : ℝ) / (S : ℝ) ≤ ((rMid : ℝ) / (S : ℝ)) ^ 2)
    (hir2Lo : (ir2Lo : ℝ) / (S : ℝ) ≤ (((rMid : ℝ) / (S : ℝ))⁻¹) ^ 2)
    (hfb : sl2FrobSq (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) ≤ (fBal : ℝ) / (S : ℝ))
    (hsMe : sMe.Mem sMat) (htiMe : tiMe.Mem tiMat)
    (hw : w0.Mem radW w) (ht : t0B.Mem radT tb) (hu : u0B.Mem radU ub)
    (hrw : 0 ≤ radW) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ)) (ht0 : ‖t0B.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ))
    (hu0 : ‖u0B.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ))
    (h1 : ‖phiExact (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ)) * sMat) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ))
    (h2 : ‖phiExact (gC⁻¹.1.1 * (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ)) * sMat)) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ))
    (h3 : ‖phiExact (tiMat * !![(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 1,
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 1;
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 0,
        (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 0]) w tb ub‖ ≤ (dHi : ℝ) / (S : ℝ))
    (h4 : ‖phiExact ((tiMat * !![(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 1,
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 1;
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 0,
        (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 0]) * matC) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ)) :
    e.x ∈ survXs := by
  induction bkt with
  | nil => simp at he
  | cons a rest ih =>
    unfold checkBucket1 at hchk
    by_cases ha_gt : a.fLo > fOrig
    · exfalso
      rcases List.mem_cons.mp he with rfl | hrest
      · omega
      · have hle := (List.pairwise_cons.mp hsort).1 e hrest
        omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_gt)] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp he with rfl | hrest
      · have hes := hsound e (List.mem_cons_self ..)
        set rM : ℝ := (rMid : ℝ) / (S : ℝ)
        have hrM_pos : 0 < rM := div_pos (by exact_mod_cast hrMid) sPos
        -- `fbLo ≤ fBal` because `fbLo / S ≤ sl2FrobSq (balMat (r0ToMat e.x) rM) ≤ fBal / S`.
        have hfb_not_gt : ¬ (e.n00 + e.n11 + divFloor (e.n01 * r2Lo) +
            divFloor (e.n10 * ir2Lo) > fBal) := by
          intro hgt
          have h01 : (divFloor (e.n01 * r2Lo) : ℝ) / (S : ℝ) ≤
              ‖(balMat (r0ToMat e.x) rM) 0 1‖ ^ 2 := by
            simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrM_pos.le,
              mul_pow]
            have h1 := div_le_div_of_nonneg_right (divFloor_le (e.n01 * r2Lo)) sPos.le
            have hrew : ((e.n01 * r2Lo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                ((r2Lo : ℝ) / (S : ℝ)) * ((e.n01 : ℝ) / (S : ℝ)) := by push_cast; ring
            rw [hrew] at h1
            have hmul := mul_le_mul hr2Lo hes.2.2.2.2.2.2.2.2.2.1
              (div_nonneg (by exact_mod_cast hes.2.2.2.2.2.2.2.2.1) sPos.le) (sq_nonneg rM)
            linarith
          have h10 : (divFloor (e.n10 * ir2Lo) : ℝ) / (S : ℝ) ≤
              ‖(balMat (r0ToMat e.x) rM) 1 0‖ ^ 2 := by
            simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hrM_pos.le, mul_pow]
            have h1 := div_le_div_of_nonneg_right (divFloor_le (e.n10 * ir2Lo)) sPos.le
            have hrew : ((e.n10 * ir2Lo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                ((ir2Lo : ℝ) / (S : ℝ)) * ((e.n10 : ℝ) / (S : ℝ)) := by push_cast; ring
            rw [hrew] at h1
            have hmul := mul_le_mul hir2Lo hes.2.2.2.2.2.2.2.2.2.2.2.1
              (div_nonneg (by exact_mod_cast hes.2.2.2.2.2.2.2.2.2.2.1) sPos.le) (sq_nonneg rM⁻¹)
            linarith
          have h00 : (e.n00 : ℝ) / (S : ℝ) ≤ ‖(balMat (r0ToMat e.x) rM) 0 0‖ ^ 2 := by
            simpa [balMat] using hes.2.2.2.2.2.2.2.1
          have h11 : (e.n11 : ℝ) / (S : ℝ) ≤ ‖(balMat (r0ToMat e.x) rM) 1 1‖ ^ 2 := by
            simpa [balMat] using hes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsum : ((e.n00 + e.n11 + divFloor (e.n01 * r2Lo) +
              divFloor (e.n10 * ir2Lo) : ℤ) : ℝ) / (S : ℝ) ≤
              sl2FrobSq (balMat (r0ToMat e.x) rM) := by
            unfold sl2FrobSq; push_cast
            have : ((e.n00 : ℝ) + (e.n11 : ℝ) + (divFloor (e.n01 * r2Lo) : ℝ) +
                (divFloor (e.n10 * ir2Lo) : ℝ)) / (S : ℝ) =
                (e.n00 : ℝ) / (S : ℝ) + (e.n11 : ℝ) / (S : ℝ) +
                (divFloor (e.n01 * r2Lo) : ℝ) / (S : ℝ) +
                (divFloor (e.n10 * ir2Lo) : ℝ) / (S : ℝ) := by ring
            linarith
          have hgt_r : (fBal : ℝ) / (S : ℝ) <
              ((e.n00 + e.n11 + divFloor (e.n01 * r2Lo) +
                divFloor (e.n10 * ir2Lo) : ℤ) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hgt) sPos
          linarith
        have hok := hchk.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfb_not_gt)] at hok
        have heM : MPtE.Mem (e.m, e.err) (r0ToMat e.x) := ⟨hes.2.2.2.2.1, hes.2.2.2.2.2.1⟩
        have hnf1 : funcKills f1 e = false := by
          cases h : funcKills f1 e
          · rfl
          · rw [hf1] at h
            have hlt := funcKills_sound mem_mOneE hsMe hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul] at hlt; linarith
        have hnf2 : funcKills f2 e = false := by
          cases h : funcKills f2 e
          · rfl
          · rw [hf2] at h
            have hlt := funcKills_sound mem_mCiE hsMe hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc] at hlt; linarith
        have hnf3 : funcKills f3 e = false := by
          cases h : funcKills f3 e
          · rfl
          · rw [hf3] at h
            have hlt := funcKills_sound htiMe mem_mOneE hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [↓reduceIte, Matrix.mul_one] at hlt; linarith
        have hnf4 : funcKills f4 e = false := by
          cases h : funcKills f4 e
          · rfl
          · rw [hf4] at h
            have hlt := funcKills_sound htiMe mem_mCE hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [↓reduceIte] at hlt; linarith
        rw [hnf1, hnf2, hnf3, hnf4] at hok
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
        have hmb : (mScaleE (e.m, e.err) rMid irMid).Mem (balMat (r0ToMat e.x) rM) :=
          mScaleE_sound heM hrMid hirMid
        have hk1 : (mMulE (mScaleE (e.m, e.err) rMid irMid) sMe).Mem
            (balMat (r0ToMat e.x) rM * sMat) := mMulE_sound hmb hsMe
        have hnk1 : phiKills (mMulE (mScaleE (e.m, e.err) rMid irMid) sMe)
            w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = false := by
          cases h : phiKills (mMulE (mScaleE (e.m, e.err) rMid irMid) sMe)
              w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi
          · rfl
          · exfalso
            have := phiKills_sound hk1 hw ht hu hrw hrt hru hw0 ht0 hu0 h
            linarith
        have hnk2 : phiKills (mMulE mCiE (mMulE (mScaleE (e.m, e.err) rMid irMid) sMe))
            w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = false := by
          cases h : phiKills (mMulE mCiE (mMulE (mScaleE (e.m, e.err) rMid irMid) sMe))
              w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi
          · rfl
          · exfalso
            have := phiKills_sound (mMulE_sound mem_mCiE hk1) hw ht hu hrw hrt hru hw0 ht0 hu0 h
            linarith
        have hk3 := mMulE_sound htiMe (mInvE_sound hmb)
        have hnk3 : phiKills (mMulE tiMe (mInvE (mScaleE (e.m, e.err) rMid irMid)))
            w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = false := by
          cases h : phiKills (mMulE tiMe (mInvE (mScaleE (e.m, e.err) rMid irMid)))
              w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi
          · rfl
          · exfalso
            have := phiKills_sound hk3 hw ht hu hrw hrt hru hw0 ht0 hu0 h
            linarith
        have hnk4 : phiKills (mMulE (mMulE tiMe (mInvE (mScaleE (e.m, e.err) rMid irMid))) mCE)
            w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = false := by
          cases h : phiKills (mMulE (mMulE tiMe (mInvE (mScaleE (e.m, e.err) rMid irMid))) mCE)
              w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi
          · rfl
          · exfalso
            have := phiKills_sound (mMulE_sound hk3 mem_mCE) hw ht hu hrw hrt hru hw0 ht0 hu0 h
            linarith
        rw [hnk1, hnk2, hnk3, hnk4] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        exact List.mem_of_elem_eq_true hok
      · exact ih (fun x hx ↦ hsound x (List.mem_cons_of_mem a hx))
          (List.pairwise_cons.mp hsort).2 hchk.2 hrest

lemma checkBucket2_sound {bkt : List PoolEntry} {tn : ℤ}
    (hsound : ∀ e ∈ bkt, e.Sound tn) (hsort : bkt.Pairwise (fun a b ↦ a.fLo ≤ b.fLo))
    {fOrig fBal rMid irMid r2Lo ir2Lo : ℤ}
    {sm tim s2 ti2 : MPtE} {sMat tiMat s2Mat ti2Mat : Matrix (Fin 2) (Fin 2) ℂ}
    {f1 f2 f3 f4 f5 f6 : PhiFunc}
    {w0 t0B u0B : CPt} {w tb ub : ℂ} {radW radT radU w0Hi t0Hi u0Hi dHi : ℤ}
    (hf1 : f1 = mkPhiFunc mOneE sm false rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf2 : f2 = mkPhiFunc mCiE sm false rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf3 : f3 = mkPhiFunc ti2 sm false rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf4 : f4 = mkPhiFunc tim mOneE true rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf5 : f5 = mkPhiFunc tim mCE true rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hf6 : f6 = mkPhiFunc tim s2 true rMid irMid w0 t0B u0B
      radW radT radU w0Hi t0Hi u0Hi dHi)
    (hchk : checkBucket2 bkt fOrig fBal rMid irMid r2Lo ir2Lo sm tim s2 ti2 f1 f2 f3 f4 f5 f6
      w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = true)
    {e : PoolEntry} (he : e ∈ bkt) (hfOrig : e.fLo ≤ fOrig)
    (hrMid : 0 < rMid) (hirMid : irMid = divFloorBy (S * S) rMid)
    (hr2Lo : (r2Lo : ℝ) / (S : ℝ) ≤ ((rMid : ℝ) / (S : ℝ)) ^ 2)
    (hir2Lo : (ir2Lo : ℝ) / (S : ℝ) ≤ (((rMid : ℝ) / (S : ℝ))⁻¹) ^ 2)
    (hfb : sl2FrobSq (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) ≤ (fBal : ℝ) / (S : ℝ))
    (hsm : sm.Mem sMat) (htim : tim.Mem tiMat) (hs2 : s2.Mem s2Mat) (hti2 : ti2.Mem ti2Mat)
    (hw : w0.Mem radW w) (ht : t0B.Mem radT tb) (hu : u0B.Mem radU ub)
    (hrw : 0 ≤ radW) (hrt : 0 ≤ radT) (hru : 0 ≤ radU)
    (hw0 : ‖w0.toC‖ ≤ (w0Hi : ℝ) / (S : ℝ)) (ht0 : ‖t0B.toC‖ ≤ (t0Hi : ℝ) / (S : ℝ))
    (hu0 : ‖u0B.toC‖ ≤ (u0Hi : ℝ) / (S : ℝ))
    (h1 : ‖phiExact (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ)) * sMat) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ))
    (h2 : ‖phiExact (gC⁻¹.1.1 * (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ)) * sMat)) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ))
    (h3 : ‖phiExact (ti2Mat * (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ)) * sMat)) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ))
    (h4 : ‖phiExact (tiMat * !![(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 1,
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 1;
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 0,
        (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 0]) w tb ub‖ ≤ (dHi : ℝ) / (S : ℝ))
    (h5 : ‖phiExact ((tiMat * !![(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 1,
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 1;
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 0,
        (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 0]) * matC) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ))
    (h6 : ‖phiExact ((tiMat * !![(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 1,
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 1;
        -(balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 1 0,
        (balMat (r0ToMat e.x) ((rMid : ℝ) / (S : ℝ))) 0 0]) * s2Mat) w tb ub‖ ≤
      (dHi : ℝ) / (S : ℝ)) : False := by
  induction bkt with
  | nil => simp at he
  | cons a rest ih =>
    unfold checkBucket2 at hchk
    by_cases ha_gt : a.fLo > fOrig
    · rcases List.mem_cons.mp he with rfl | hrest
      · omega
      · have hle := (List.pairwise_cons.mp hsort).1 e hrest; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_gt)] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp he with rfl | hrest
      · have hes := hsound e (List.mem_cons_self ..)
        set rM : ℝ := (rMid : ℝ) / (S : ℝ)
        have hrM_pos : 0 < rM := div_pos (by exact_mod_cast hrMid) sPos
        have hfb_not_gt : ¬ (e.n00 + e.n11 + divFloor (e.n01 * r2Lo) +
            divFloor (e.n10 * ir2Lo) > fBal) := by
          intro hgt
          have h01 : (divFloor (e.n01 * r2Lo) : ℝ) / (S : ℝ) ≤
              ‖(balMat (r0ToMat e.x) rM) 0 1‖ ^ 2 := by
            simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrM_pos.le,
              mul_pow]
            have h1 := div_le_div_of_nonneg_right (divFloor_le (e.n01 * r2Lo)) sPos.le
            have hrew : ((e.n01 * r2Lo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                ((r2Lo : ℝ) / (S : ℝ)) * ((e.n01 : ℝ) / (S : ℝ)) := by push_cast; ring
            rw [hrew] at h1
            have hmul := mul_le_mul hr2Lo hes.2.2.2.2.2.2.2.2.2.1
              (div_nonneg (by exact_mod_cast hes.2.2.2.2.2.2.2.2.1) sPos.le) (sq_nonneg rM)
            linarith
          have h10 : (divFloor (e.n10 * ir2Lo) : ℝ) / (S : ℝ) ≤
              ‖(balMat (r0ToMat e.x) rM) 1 0‖ ^ 2 := by
            simp only [balMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hrM_pos.le, mul_pow]
            have h1 := div_le_div_of_nonneg_right (divFloor_le (e.n10 * ir2Lo)) sPos.le
            have hrew : ((e.n10 * ir2Lo : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) =
                ((ir2Lo : ℝ) / (S : ℝ)) * ((e.n10 : ℝ) / (S : ℝ)) := by push_cast; ring
            rw [hrew] at h1
            have hmul := mul_le_mul hir2Lo hes.2.2.2.2.2.2.2.2.2.2.2.1
              (div_nonneg (by exact_mod_cast hes.2.2.2.2.2.2.2.2.2.2.1) sPos.le) (sq_nonneg rM⁻¹)
            linarith
          have h00 : (e.n00 : ℝ) / (S : ℝ) ≤ ‖(balMat (r0ToMat e.x) rM) 0 0‖ ^ 2 := by
            simpa [balMat] using hes.2.2.2.2.2.2.2.1
          have h11 : (e.n11 : ℝ) / (S : ℝ) ≤ ‖(balMat (r0ToMat e.x) rM) 1 1‖ ^ 2 := by
            simpa [balMat] using hes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsum : ((e.n00 + e.n11 + divFloor (e.n01 * r2Lo) +
              divFloor (e.n10 * ir2Lo) : ℤ) : ℝ) / (S : ℝ) ≤
              sl2FrobSq (balMat (r0ToMat e.x) rM) := by
            unfold sl2FrobSq; push_cast
            have : ((e.n00 : ℝ) + (e.n11 : ℝ) + (divFloor (e.n01 * r2Lo) : ℝ) +
                (divFloor (e.n10 * ir2Lo) : ℝ)) / (S : ℝ) =
                (e.n00 : ℝ) / (S : ℝ) + (e.n11 : ℝ) / (S : ℝ) +
                (divFloor (e.n01 * r2Lo) : ℝ) / (S : ℝ) +
                (divFloor (e.n10 * ir2Lo) : ℝ) / (S : ℝ) := by ring
            linarith
          have hgt_r : (fBal : ℝ) / (S : ℝ) <
              ((e.n00 + e.n11 + divFloor (e.n01 * r2Lo) +
                divFloor (e.n10 * ir2Lo) : ℤ) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hgt) sPos
          linarith
        have hok := hchk.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfb_not_gt)] at hok
        have heM : MPtE.Mem (e.m, e.err) (r0ToMat e.x) := ⟨hes.2.2.2.2.1, hes.2.2.2.2.2.1⟩
        have hnf1 : funcKills f1 e = false := by
          cases h : funcKills f1 e
          · rfl
          · rw [hf1] at h
            have hlt := funcKills_sound mem_mOneE hsm hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul] at hlt; linarith
        have hnf2 : funcKills f2 e = false := by
          cases h : funcKills f2 e
          · rfl
          · rw [hf2] at h
            have hlt := funcKills_sound mem_mCiE hsm hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc] at hlt; linarith
        have hnf3 : funcKills f3 e = false := by
          cases h : funcKills f3 e
          · rfl
          · rw [hf3] at h
            have hlt := funcKills_sound hti2 hsm hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc] at hlt; linarith
        have hnf4 : funcKills f4 e = false := by
          cases h : funcKills f4 e
          · rfl
          · rw [hf4] at h
            have hlt := funcKills_sound htim mem_mOneE hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [↓reduceIte, Matrix.mul_one] at hlt; linarith
        have hnf5 : funcKills f5 e = false := by
          cases h : funcKills f5 e
          · rfl
          · rw [hf5] at h
            have hlt := funcKills_sound htim mem_mCE hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [↓reduceIte] at hlt; linarith
        have hnf6 : funcKills f6 e = false := by
          cases h : funcKills f6 e
          · rfl
          · rw [hf6] at h
            have hlt := funcKills_sound htim hs2 hrMid hirMid hw ht hu hrw hrt hru
              hw0 ht0 hu0 heM h
            simp only [↓reduceIte] at hlt; linarith
        rw [hnf1, hnf2, hnf3, hnf4, hnf5, hnf6] at hok
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
        have hmb : (mScaleE (e.m, e.err) rMid irMid).Mem (balMat (r0ToMat e.x) rM) :=
          mScaleE_sound heM hrMid hirMid
        have ham := mMulE_sound hmb hsm
        have hbim := mMulE_sound htim (mInvE_sound hmb)
        by_cases c1 : phiKills (mMulE (mScaleE (e.m, e.err) rMid irMid) sm)
            w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = true
        · linarith [phiKills_sound ham hw ht hu hrw hrt hru hw0 ht0 hu0 c1]
        · rw [Bool.eq_false_iff.mpr c1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          by_cases c2 : phiKills (mMulE mCiE (mMulE (mScaleE (e.m, e.err) rMid irMid) sm))
              w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = true
          · linarith [phiKills_sound (mMulE_sound mem_mCiE ham)
              hw ht hu hrw hrt hru hw0 ht0 hu0 c2]
          · rw [Bool.eq_false_iff.mpr c2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
            by_cases c3 : phiKills (mMulE ti2 (mMulE (mScaleE (e.m, e.err) rMid irMid) sm))
                w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = true
            · linarith [phiKills_sound (mMulE_sound hti2 ham) hw ht hu hrw hrt hru hw0 ht0 hu0 c3]
            · rw [Bool.eq_false_iff.mpr c3] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              by_cases c4 : phiKills (mMulE tim (mInvE (mScaleE (e.m, e.err) rMid irMid)))
                  w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = true
              · linarith [phiKills_sound hbim hw ht hu hrw hrt hru hw0 ht0 hu0 c4]
              · rw [Bool.eq_false_iff.mpr c4] at hok
                simp only [Bool.false_eq_true, ↓reduceIte] at hok
                by_cases c5 : phiKills
                    (mMulE (mMulE tim (mInvE (mScaleE (e.m, e.err) rMid irMid))) mCE)
                    w0 t0B u0B radW radT radU w0Hi t0Hi u0Hi dHi = true
                · linarith [phiKills_sound (mMulE_sound hbim mem_mCE)
                    hw ht hu hrw hrt hru hw0 ht0 hu0 c5]
                · rw [Bool.eq_false_iff.mpr c5] at hok
                  simp only [Bool.false_eq_true, ↓reduceIte] at hok
                  linarith [phiKills_sound (mMulE_sound hbim hs2)
                    hw ht hu hrw hrt hru hw0 ht0 hu0 hok]
      · exact ih (fun x hx ↦ hsound x (List.mem_cons_of_mem a hx))
          (List.pairwise_cons.mp hsort).2 hchk.2 hrest

/-! ### Mate balanced-Frobenius and trace bounds at any cell `(sElem, tElem)` -/

lemma sl2Wedge_matAct_bal (A B : SL2C) {rM : ℝ} (hrM : rM ≠ 0)
    (w t : ℂ) (ht : t ≠ 0) :
    sl2Wedge (sl2Act A (1, t)) (sl2Act B (w / t, 1)) =
      phiExact (balMat (B⁻¹ * A).1 rM) w (t / (rM : ℂ)) ((rM : ℂ) * (w / t)) := by
  have h1 : sl2Wedge (sl2Act A (1, t)) (sl2Act B (w / t, 1)) =
      sl2Wedge (sl2Act (B⁻¹ * A) (1, t)) (w / t, 1) := by
    rw [← sl2Wedge_inv B⁻¹ (sl2Act A (1, t)) (sl2Act B (w / t, 1)),
      ← sl2Act_mul, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
  rw [h1]
  exact sl2Wedge_bal_eq_phiExact (B⁻¹ * A).1 hrM w t ht

lemma sl2Wedge_matAct_bal_eq (A B : SL2C) {rM : ℝ} (hrM : rM ≠ 0)
    (w t : ℂ) (ht : t ≠ 0) :
    sl2Wedge (matAct (balMat A.1 rM) (1, t / (rM : ℂ)))
      (matAct (balMat B.1 rM) ((rM : ℂ) * (w / t), 1)) =
      sl2Wedge (sl2Act A (1, t)) (sl2Act B (w / t, 1)) := by
  have hdet : (balMat B.1 rM).det = 1 := balMat_det B hrM
  have hinv_eq : balMat B⁻¹.1 rM * balMat A.1 rM = balMat (B⁻¹ * A).1 rM := by
    rw [← balMat_mul _ _ hrM, Matrix.SpecialLinearGroup.coe_mul]
  rw [sl2Wedge_matAct_bal A B hrM w t ht, ← hinv_eq]
  have hba := balMat_inv B rM
  set bA := balMat A.1 rM; set bB := balMat B.1 rM
  set tb := t / (rM : ℂ); set ub := (rM : ℂ) * (w / t)
  have h00 : (balMat B⁻¹.1 rM * bA) 0 0 = bB 1 1 * bA 0 0 - bB 0 1 * bA 1 0 := by
    rw [hba]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h01 : (balMat B⁻¹.1 rM * bA) 0 1 = bB 1 1 * bA 0 1 - bB 0 1 * bA 1 1 := by
    rw [hba]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h10 : (balMat B⁻¹.1 rM * bA) 1 0 = -bB 1 0 * bA 0 0 + bB 0 0 * bA 1 0 := by
    rw [hba]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (balMat B⁻¹.1 rM * bA) 1 1 = -bB 1 0 * bA 0 1 + bB 0 0 * bA 1 1 := by
    rw [hba]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have htb_ub : tb * ub = w := by
    have hrc : (rM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrM
    dsimp only [tb, ub]; field_simp [ht, hrc]
  simp only [sl2Wedge, matAct, phiExact, h00, h01, h10, h11]
  rw [← htb_ub]; ring

/-- Core bound for any mate `M ∈ q7Group` at a cell `(sElem, tElem)`: gives the trace bound
`(r0Tr X).normInt ≤ trLim`, the balanced Frobenius bound `sl2FrobSq (balMat M rM) ≤ fBal / S`,
and the original Frobenius bound `sl2FrobSq M ≤ fOrig / S`. -/
lemma mate_cell_bounds {w t : ℂ} {rM : ℝ} (hrM : 0 < rM) (ht : t ≠ 0)
    {M sElem tElem : q7Group} {X : R0} (hXm : r0ToMat X = M.1.1)
    {dHi k2Hi l2HiCap kHi lHiCap wxyLo wxyLoSq nxHi nyHi dxyHi scaleFac : ℤ}
    (hdHi : ‖1 - w‖ ≤ (dHi : ℝ) / (S : ℝ))
    (hk2 : vNormSq (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) ≤
      (k2Hi : ℝ) / (S : ℝ))
    (hl2 : vNormSq (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) ≤
      (l2HiCap : ℝ) / (S : ℝ))
    (hkHi_sq : (k2Hi : ℝ) * (S : ℝ) ≤ (kHi : ℝ) ^ 2) (hkHi_nn : 0 ≤ kHi)
    (hlHi_sq : (l2HiCap : ℝ) * (S : ℝ) ≤ (lHiCap : ℝ) ^ 2) (hlHi_nn : 0 ≤ lHiCap)
    (hwxy_pos : 0 < wxyLo) (hwxySq_pos : 0 < wxyLoSq)
    (hwxy_lo : (wxyLo : ℝ) / (S : ℝ) ≤
      ‖sl2Wedge (sl2Act sElem.1 (1, t)) (sl2Act tElem.1 (w / t, 1))‖)
    (hwxySq_lo : (wxyLoSq : ℝ) / (S : ℝ) ≤ ((wxyLo : ℝ) / (S : ℝ)) ^ 2)
    (hnx : vNorm (matAct (balMat sElem.1.1 rM) (1, t / (rM : ℂ))) ≤ (nxHi : ℝ) / (S : ℝ))
    (hny : vNorm (matAct (balMat tElem.1.1 rM) ((rM : ℂ) * (w / t), 1)) ≤ (nyHi : ℝ) / (S : ℝ))
    (hdxy : ‖vDot (matAct (balMat sElem.1.1 rM) (1, t / (rM : ℂ)))
      (matAct (balMat tElem.1.1 rM) ((rM : ℂ) * (w / t), 1))‖ ≤ (dxyHi : ℝ) / (S : ℝ))
    (hscale : max (rM ^ 2) (rM⁻¹ ^ 2) ≤ (scaleFac : ℝ) / (S : ℝ))
    (hm_t : ‖sl2Wedge (sl2Act (M * sElem).1 (1, t)) (sl2Act tElem.1 (w / t, 1))‖ ≤ ‖1 - w‖)
    (hm_s : ‖sl2Wedge (sl2Act sElem.1 (1, t)) (sl2Act (M * tElem).1 (w / t, 1))‖ ≤ ‖1 - w‖) :
    let numFb := divCeil (k2Hi * divCeil (nyHi * nyHi) + l2HiCap * divCeil (nxHi * nxHi) +
      2 * divCeil (kHi * lHiCap) * dxyHi)
    let fBal := divCeilBy (numFb * S) wxyLoSq
    let fOrig := divCeil (fBal * scaleFac)
    (r0Tr X).normInt ≤ divFloorBy (4 * dHi * dHi) (wxyLo * wxyLo) ∧
    sl2FrobSq (balMat (r0ToMat X) rM) ≤ (fBal : ℝ) / (S : ℝ) ∧
    sl2FrobSq (r0ToMat X) ≤ (fOrig : ℝ) / (S : ℝ) := by
  intro numFb fBal fOrig
  have htr_le : (r0Tr X).normInt ≤ divFloorBy (4 * dHi * dHi) (wxyLo * wxyLo) := by
    have hcr := sl2_cross M.1 (sl2Act sElem.1 (1, t)) (sl2Act tElem.1 (w / t, 1))
    rw [← sl2Act_mul, ← sl2Act_mul] at hcr
    have hnorm : ‖Matrix.trace M.1.1‖ *
        ‖sl2Wedge (sl2Act sElem.1 (1, t)) (sl2Act tElem.1 (w / t, 1))‖ ≤ 2 * ‖1 - w‖ := by
      have h1 := norm_add_le (sl2Wedge (sl2Act (M.1 * sElem.1) (1, t)) (sl2Act tElem.1 (w / t, 1)))
        (sl2Wedge (sl2Act sElem.1 (1, t)) (sl2Act (M.1 * tElem.1) (w / t, 1)))
      rw [hcr, norm_mul] at h1
      have hm_t' : ‖sl2Wedge (sl2Act (M.1 * sElem.1) (1, t)) (sl2Act tElem.1 (w / t, 1))‖ ≤
          ‖1 - w‖ := hm_t
      have hm_s' : ‖sl2Wedge (sl2Act sElem.1 (1, t)) (sl2Act (M.1 * tElem.1) (w / t, 1))‖ ≤
          ‖1 - w‖ := hm_s
      exact le_trans h1 (by linarith)
    have hmul : ‖Matrix.trace M.1.1‖ * ((wxyLo : ℝ) / (S : ℝ)) ≤ 2 * ((dHi : ℝ) / (S : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hwxy_lo (norm_nonneg (Matrix.trace M.1.1))
      linarith
    have htr_sq : ((r0Tr X).normInt : ℝ) = ‖Matrix.trace M.1.1‖ ^ 2 := by
      rw [zw_normInt_eq_normSq, ← r0ToMat_trace, hXm, Complex.sq_norm]
    have hsq : ((r0Tr X).normInt : ℝ) * ((wxyLo : ℝ) / (S : ℝ)) ^ 2 ≤
        4 * ((dHi : ℝ) / (S : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ‖Matrix.trace M.1.1‖ * ((wxyLo : ℝ) / (S : ℝ)) :=
        mul_nonneg (norm_nonneg _) (div_nonneg (by exact_mod_cast hwxy_pos.le) sPos.le)
      have hp := pow_le_pow_left₀ hnn hmul 2
      rw [mul_pow, ← htr_sq] at hp; linarith
    have hint : (r0Tr X).normInt * (wxyLo * wxyLo) ≤ 4 * dHi * dHi := by
      have h1 : ((r0Tr X).normInt : ℝ) * ((wxyLo : ℝ) * (wxyLo : ℝ)) ≤
          4 * (dHi : ℝ) * (dHi : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (S : ℝ))
        have hrew1 : ((r0Tr X).normInt : ℝ) * ((wxyLo : ℝ) / (S : ℝ)) ^ 2 * (S : ℝ) ^ 2 =
            ((r0Tr X).normInt : ℝ) * ((wxyLo : ℝ) * (wxyLo : ℝ)) := by
          field_simp [sPos.ne']
        have hrew2 : 4 * ((dHi : ℝ) / (S : ℝ)) ^ 2 * (S : ℝ) ^ 2 =
            4 * (dHi : ℝ) * (dHi : ℝ) := by field_simp [sPos.ne']
        linarith
      exact_mod_cast h1
    have hpos : 0 < wxyLo * wxyLo := mul_pos hwxy_pos hwxy_pos
    have hlt := lt_divFloorBy_add_one (a := 4 * dHi * dHi) hpos
    have h1r : ((r0Tr X).normInt : ℝ) * ((wxyLo * wxyLo : ℤ) : ℝ) <
        ((divFloorBy (4 * dHi * dHi) (wxyLo * wxyLo) : ℝ) + 1) * ((wxyLo * wxyLo : ℤ) : ℝ) := by
      have hint_r : ((r0Tr X).normInt : ℝ) * ((wxyLo * wxyLo : ℤ) : ℝ) ≤
          ((4 * dHi * dHi : ℤ) : ℝ) := by exact_mod_cast hint
      linarith
    have hpos_r : (0 : ℝ) < ((wxyLo * wxyLo : ℤ) : ℝ) := by exact_mod_cast hpos
    have hlt_r : ((r0Tr X).normInt : ℝ) < (divFloorBy (4 * dHi * dHi) (wxyLo * wxyLo) : ℝ) + 1 :=
      lt_of_mul_lt_mul_right h1r hpos_r.le
    have hlt_i : (r0Tr X).normInt < divFloorBy (4 * dHi * dHi) (wxyLo * wxyLo) + 1 := by
      exact_mod_cast hlt_r
    omega
  -- Balanced Frobenius bound from `cramer_frob_bound`.
  set xb := matAct (balMat sElem.1.1 rM) (1, t / (rM : ℂ))
  set yb := matAct (balMat tElem.1.1 rM) ((rM : ℂ) * (w / t), 1)
  have hMx : matAct (balMat M.1.1 rM) xb =
      matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ)) := by
    have hmul : balMat M.1.1 rM * balMat sElem.1.1 rM = balMat (M * sElem).1.1 rM := by
      rw [← balMat_mul _ _ hrM.ne']; rfl
    rw [← hmul]
    apply Prod.ext <;> simp only [matAct, xb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hMy : matAct (balMat M.1.1 rM) yb =
      matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1) := by
    have hmul : balMat M.1.1 rM * balMat tElem.1.1 rM = balMat (M * tElem).1.1 rM := by
      rw [← balMat_mul _ _ hrM.ne']; rfl
    rw [← hmul]
    apply Prod.ext <;> simp only [matAct, yb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcr := cramer_frob_bound (balMat M.1.1 rM) xb yb
  rw [hMx, hMy, sl2Wedge_matAct_bal_eq sElem.1 tElem.1 hrM.ne' w t ht] at hcr
  have hnx2 : vNormSq xb ≤ (divCeil (nxHi * nxHi) : ℝ) / (S : ℝ) := by
    rw [← vNorm_sq]
    have h1 := pow_le_pow_left₀ (vNorm_nonneg xb) hnx 2
    have hrew : ((nxHi : ℝ) / (S : ℝ)) ^ 2 = (((nxHi * nxHi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      push_cast; ring
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
  have hny2 : vNormSq yb ≤ (divCeil (nyHi * nyHi) : ℝ) / (S : ℝ) := by
    rw [← vNorm_sq]
    have h1 := pow_le_pow_left₀ (vNorm_nonneg yb) hny 2
    have hrew : ((nyHi : ℝ) / (S : ℝ)) ^ 2 = (((nyHi * nyHi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      push_cast; ring
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
  have hvn_Mx : vNorm (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) ≤
      (kHi : ℝ) / (S : ℝ) := by
    have hsq : vNormSq (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) ≤
        ((kHi : ℝ) / (S : ℝ)) ^ 2 := by
      have h1 : (k2Hi : ℝ) / (S : ℝ) ≤ ((kHi : ℝ) / (S : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ sPos (sq_pos_of_pos sPos)]; nlinarith [sPos, hkHi_sq]
      linarith
    have hnn : (0 : ℝ) ≤ (kHi : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hkHi_nn) sPos.le
    nlinarith [vNorm_sq (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))),
      vNorm_nonneg (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ)))]
  have hvn_My : vNorm (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) ≤
      (lHiCap : ℝ) / (S : ℝ) := by
    have hsq : vNormSq (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) ≤
        ((lHiCap : ℝ) / (S : ℝ)) ^ 2 := by
      have h1 : (l2HiCap : ℝ) / (S : ℝ) ≤ ((lHiCap : ℝ) / (S : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ sPos (sq_pos_of_pos sPos)]; nlinarith [sPos, hlHi_sq]
      linarith
    have hnn : (0 : ℝ) ≤ (lHiCap : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hlHi_nn) sPos.le
    nlinarith [vNorm_sq (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)),
      vNorm_nonneg (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1))]
  have hterm1 : vNormSq (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) * vNormSq yb ≤
      ((k2Hi * divCeil (nyHi * nyHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
    have h1 := mul_le_mul hk2 hny2 (by unfold vNormSq; positivity)
      (le_trans (by unfold vNormSq; positivity) hk2)
    have hrew : (k2Hi : ℝ) / (S : ℝ) * ((divCeil (nyHi * nyHi) : ℝ) / (S : ℝ)) =
        ((k2Hi * divCeil (nyHi * nyHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hterm2 : vNormSq (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) * vNormSq xb ≤
      ((l2HiCap * divCeil (nxHi * nxHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
    have h1 := mul_le_mul hl2 hnx2 (by unfold vNormSq; positivity)
      (le_trans (by unfold vNormSq; positivity) hl2)
    have hrew : (l2HiCap : ℝ) / (S : ℝ) * ((divCeil (nxHi * nxHi) : ℝ) / (S : ℝ)) =
        ((l2HiCap * divCeil (nxHi * nxHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hterm3 : 2 * vNorm (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) *
      vNorm (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) * ‖vDot xb yb‖ ≤
      ((2 * divCeil (kHi * lHiCap) * dxyHi : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
    have hkl : vNorm (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) *
        vNorm (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) ≤
        (divCeil (kHi * lHiCap) : ℝ) / (S : ℝ) := by
      have h1 := mul_le_mul hvn_Mx hvn_My (vNorm_nonneg _)
        (div_nonneg (by exact_mod_cast hkHi_nn) sPos.le)
      have hrew : (kHi : ℝ) / (S : ℝ) * ((lHiCap : ℝ) / (S : ℝ)) =
          (((kHi * lHiCap : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      rw [hrew] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (le_divCeil _) sPos.le)
    have h1 := mul_le_mul hkl hdxy (norm_nonneg _)
      (le_trans (mul_nonneg (vNorm_nonneg _) (vNorm_nonneg _)) hkl)
    have hrew : 2 * ((divCeil (kHi * lHiCap) : ℝ) / (S : ℝ) * ((dxyHi : ℝ) / (S : ℝ))) =
        ((2 * divCeil (kHi * lHiCap) * dxyHi : ℤ) : ℝ) / (S : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hrhs_le : vNormSq (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) * vNormSq yb +
      vNormSq (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) * vNormSq xb +
      2 * vNorm (matAct (balMat (M * sElem).1.1 rM) (1, t / (rM : ℂ))) *
      vNorm (matAct (balMat (M * tElem).1.1 rM) ((rM : ℂ) * (w / t), 1)) * ‖vDot xb yb‖ ≤
      (numFb : ℝ) / (S : ℝ) := by
    have hsum : ((k2Hi * divCeil (nyHi * nyHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 +
        ((l2HiCap * divCeil (nxHi * nxHi) : ℤ) : ℝ) / (S : ℝ) ^ 2 +
        ((2 * divCeil (kHi * lHiCap) * dxyHi : ℤ) : ℝ) / (S : ℝ) ^ 2 =
        (((k2Hi * divCeil (nyHi * nyHi) + l2HiCap * divCeil (nxHi * nxHi) +
          2 * divCeil (kHi * lHiCap) * dxyHi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      push_cast; ring
    have hceil := div_le_div_of_nonneg_right (le_divCeil (k2Hi * divCeil (nyHi * nyHi) +
      l2HiCap * divCeil (nxHi * nxHi) + 2 * divCeil (kHi * lHiCap) * dxyHi)) sPos.le
    linarith
  have hwxy_sq : (wxyLoSq : ℝ) / (S : ℝ) ≤
      ‖sl2Wedge (sl2Act sElem.1 (1, t)) (sl2Act tElem.1 (w / t, 1))‖ ^ 2 :=
    le_trans hwxySq_lo (pow_le_pow_left₀
      (div_nonneg (by exact_mod_cast hwxy_pos.le) sPos.le) hwxy_lo 2)
  have hfBal_le : sl2FrobSq (balMat (r0ToMat X) rM) ≤ (fBal : ℝ) / (S : ℝ) := by
    rw [hXm]
    have h1 : ((wxyLoSq : ℝ) / (S : ℝ)) * sl2FrobSq (balMat M.1.1 rM) ≤ (numFb : ℝ) / (S : ℝ) := by
      have hfnn : 0 ≤ sl2FrobSq (balMat M.1.1 rM) := by unfold sl2FrobSq; positivity
      have hmul := mul_le_mul_of_nonneg_right hwxy_sq hfnn
      linarith
    have h2 : (numFb : ℝ) / (S : ℝ) ≤ ((wxyLoSq : ℝ) / (S : ℝ)) * ((fBal : ℝ) / (S : ℝ)) := by
      have hc := le_divCeilBy (a := numFb * S) hwxySq_pos
      have hcr' : (numFb : ℝ) * (S : ℝ) ≤ (fBal : ℝ) * (wxyLoSq : ℝ) := by
        simpa [Int.cast_mul] using hc
      have hdiv := div_le_div_of_nonneg_right hcr' (sq_nonneg (S : ℝ))
      have hrew1 : (numFb : ℝ) * (S : ℝ) / (S : ℝ) ^ 2 = (numFb : ℝ) / (S : ℝ) := by
        field_simp [sPos.ne']
      have hrew2 : (fBal : ℝ) * (wxyLoSq : ℝ) / (S : ℝ) ^ 2 =
          ((wxyLoSq : ℝ) / (S : ℝ)) * ((fBal : ℝ) / (S : ℝ)) := by ring
      linarith
    have hwpos : (0 : ℝ) < (wxyLoSq : ℝ) / (S : ℝ) :=
      div_pos (by exact_mod_cast hwxySq_pos) sPos
    exact le_of_mul_le_mul_left (le_trans h1 h2) hwpos
  have hfOrig_le : sl2FrobSq (r0ToMat X) ≤ (fOrig : ℝ) / (S : ℝ) := by
    have h1 := sl2FrobSq_le_balMat (r0ToMat X) hrM
    have h2 := mul_le_mul hscale hfBal_le (by unfold sl2FrobSq; positivity)
      (le_trans (by positivity) hscale)
    have hrew : ((scaleFac : ℝ) / (S : ℝ)) * ((fBal : ℝ) / (S : ℝ)) =
        (((fBal * scaleFac : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
    rw [hrew] at h2
    exact le_trans h1 (le_trans h2 (div_le_div_of_nonneg_right (le_divCeil _) sPos.le))
  exact ⟨htr_le, hfBal_le, hfOrig_le⟩

end Depth1.CoverCheck
end
