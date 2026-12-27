/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified scaled-integer interval arithmetic for `Depth1`

This file provides a lightweight, kernel-fast fixed-scale integer interval library (`S = 10^6`)
for real numbers (`Ival`), complex numbers (`Cval`), and `2 × 2` complex matrices (`Mval`),
together with certified enclosures for `√2`, `√7`, `pRe`, `pIm`, `wC`, `wbC`, `lamC`, `muC`,
`a0C`, `a3C`, `c0C`, `matA`, `matC`, `matA * matC`, and arbitrary elements `r0ToMat x` of `R₀`.
-/

@[expose] public section

namespace Depth1.Approx

open Complex Matrix Depth1

/-- Fixed integer denominator `S = 10^6` for scaled interval arithmetic. -/
def S : ℤ := 1000000

lemma S_pos : (0 : ℤ) < S := by decide

lemma S_real_pos : (0 : ℝ) < (S : ℝ) := by
  exact_mod_cast S_pos

/-- Floor division by `S` (rounding down). -/
def divFloor (a : ℤ) : ℤ := a / S

/-- Ceiling division by `S` (rounding up). -/
def divCeil (a : ℤ) : ℤ := -((-a) / S)

lemma divFloor_le (a : ℤ) : S * divFloor a ≤ a := by
  unfold divFloor
  have hmod : 0 ≤ a % S := Int.emod_nonneg a (ne_of_gt S_pos)
  have hdiv : S * (a / S) + a % S = a := Int.mul_ediv_add_emod a S
  omega

lemma le_divCeil (a : ℤ) : a ≤ S * divCeil a := by
  unfold divCeil
  have h := divFloor_le (-a)
  unfold divFloor at h
  have hneg : S * -((-a) / S) = -(S * ((-a) / S)) := mul_neg _ _
  omega

lemma divFloor_real_le (a : ℤ) : (S : ℝ) * (divFloor a : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast divFloor_le a

lemma le_divCeil_real (a : ℤ) : (a : ℝ) ≤ (S : ℝ) * (divCeil a : ℝ) := by
  exact_mod_cast le_divCeil a

/-! ### Real intervals `Ival` -/

/-- Scaled integer interval `[lo / S, hi / S]`. -/
structure Ival : Type where
  /-- Scaled lower endpoint `lo ≤ S * x`. -/
  lo : ℤ
  /-- Scaled upper endpoint `S * x ≤ hi`. -/
  hi : ℤ
  deriving DecidableEq

namespace Ival

/-- Membership predicate `x ∈ [a.lo / S, a.hi / S]`. -/
def Mem (a : Ival) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (a.hi : ℝ)

/-- Exact integer point `[n, n]`. -/
def ofInt (n : ℤ) : Ival := ⟨n * S, n * S⟩

lemma mem_ofInt (n : ℤ) : (ofInt n).Mem (n : ℝ) := by
  constructor <;> simp [ofInt, mul_comm]

/-- Exact rational point `p / q` (`q > 0`). -/
def ofRat (p : ℤ) (q : ℤ) : Ival := ⟨(p * S) / q, -((-(p * S)) / q)⟩

lemma mem_ofRat {p q : ℤ} (hq : 0 < q) : (ofRat p q).Mem ((p : ℝ) / (q : ℝ)) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmul : (S : ℝ) * ((p : ℝ) / (q : ℝ)) = ((p * S : ℤ) : ℝ) / (q : ℝ) := by
    push_cast; ring
  constructor
  · rw [hmul, le_div_iff₀ hqr]
    have h1 : q * ((p * S) / q) ≤ p * S := by
      have hm := Int.emod_nonneg (p * S) (ne_of_gt hq)
      have hd := Int.mul_ediv_add_emod (p * S) q
      omega
    have h1r : ((q * ((p * S) / q) : ℤ) : ℝ) ≤ ((p * S : ℤ) : ℝ) := by exact_mod_cast h1
    dsimp only [ofRat]
    rw [Int.cast_mul] at h1r
    linarith
  · rw [hmul, div_le_iff₀ hqr]
    have h2 : p * S ≤ q * (-((-(p * S)) / q)) := by
      have hm := Int.emod_nonneg (-(p * S)) (ne_of_gt hq)
      have hd := Int.mul_ediv_add_emod (-(p * S)) q
      have hneg : q * (-((-(p * S)) / q)) = -(q * ((-(p * S)) / q)) := mul_neg _ _
      omega
    have h2r : ((p * S : ℤ) : ℝ) ≤ ((q * (-((-(p * S)) / q)) : ℤ) : ℝ) := by exact_mod_cast h2
    dsimp only [ofRat]
    rw [Int.cast_mul (m := q)] at h2r
    linarith

/-- Interval addition. -/
def add (a b : Ival) : Ival := ⟨a.lo + b.lo, a.hi + b.hi⟩

lemma mem_add {a b : Ival} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  constructor <;> simp only [add, Int.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval negation. -/
def neg (a : Ival) : Ival := ⟨-a.hi, -a.lo⟩

lemma mem_neg {a : Ival} {x : ℝ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  constructor <;> simp only [neg, Int.cast_neg] <;> linarith [hx.1, hx.2]

/-- Interval subtraction. -/
def sub (a b : Ival) : Ival := ⟨a.lo - b.hi, a.hi - b.lo⟩

lemma mem_sub {a b : Ival} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  constructor <;> simp only [sub, Int.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Multiplication of an interval by an exact integer. -/
def mulInt (k : ℤ) (a : Ival) : Ival :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

lemma mem_mulInt (k : ℤ) {a : Ival} {x : ℝ} (hx : a.Mem x) :
    (mulInt k a).Mem ((k : ℝ) * x) := by
  unfold mulInt
  split_ifs with hk
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    constructor <;> push_cast <;> nlinarith [hx.1, hx.2]
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    constructor <;> push_cast <;> nlinarith [hx.1, hx.2]

/-- Interval multiplication with safe floor/ceil rounding. -/
def mul (a b : Ival) : Ival :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨divFloor (min (min p1 p2) (min p3 p4)), divCeil (max (max p1 p2) (max p3 p4))⟩

private lemma prod_between {al ah bl bh u v : ℝ}
    (hal : al ≤ u) (hah : u ≤ ah) (hbl : bl ≤ v) (hbh : v ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ u * v ∧
    u * v ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  have h1 : min (al * bl) (al * bh) ≤ al * v ∧ al * v ≤ max (al * bl) (al * bh) := by
    by_cases ha : 0 ≤ al
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have h2 : min (ah * bl) (ah * bh) ≤ ah * v ∧ ah * v ≤ max (ah * bl) (ah * bh) := by
    by_cases ha : 0 ≤ ah
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  by_cases hv : 0 ≤ v
  · exact ⟨le_trans (min_le_left _ _) (le_trans h1.1 (by nlinarith)),
      le_trans (by nlinarith) (le_trans h2.2 (le_max_right _ _))⟩
  · exact ⟨le_trans (min_le_right _ _) (le_trans h2.1 (by nlinarith)),
      le_trans (by nlinarith) (le_trans h1.2 (le_max_left _ _))⟩

lemma mem_mul {a b : Ival} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_real_pos
  have hprod := prod_between hx.1 hx.2 hy.1 hy.2
  have hxy : ((S : ℝ) * x) * ((S : ℝ) * y) = (S : ℝ) * ((S : ℝ) * (x * y)) := by ring
  rw [hxy] at hprod
  constructor
  · dsimp only [mul]
    have hf := divFloor_real_le
      (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))
    push_cast at hf
    nlinarith [hprod.1]
  · dsimp only [mul]
    have hc := le_divCeil_real
      (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
    push_cast at hc
    nlinarith [hprod.2]

/-- Tight interval squaring (`0 ≤ x²` when `0 ∈ a`). -/
def sq (a : Ival) : Ival :=
  let s1 := a.lo * a.lo
  let s2 := a.hi * a.hi
  let lo' := if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else divFloor (min s1 s2)
  ⟨lo', divCeil (max s1 s2)⟩

lemma mem_sq {a : Ival} {x : ℝ} (hx : a.Mem x) : a.sq.Mem (x ^ 2) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_real_pos
  have hsq : ((S : ℝ) * x) * ((S : ℝ) * x) = (S : ℝ) * ((S : ℝ) * x ^ 2) := by ring
  constructor
  · dsimp only [sq]
    split_ifs with h0
    · simp only [Int.cast_zero]
      exact mul_nonneg hS.le (sq_nonneg x)
    · have hmin : min ((a.lo : ℝ) * a.lo) ((a.hi : ℝ) * a.hi) ≤ (S : ℝ) * ((S : ℝ) * x ^ 2) := by
        rw [← hsq]
        have hpos : 0 < a.lo ∨ a.hi < 0 := by omega
        rcases hpos with hl | hh
        · have hlr : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hl
          exact le_trans (min_le_left _ _) (by nlinarith [hx.1])
        · have hhr : (a.hi : ℝ) < 0 := by exact_mod_cast hh
          exact le_trans (min_le_right _ _) (by nlinarith [hx.2])
      have hf := divFloor_real_le (min (a.lo * a.lo) (a.hi * a.hi))
      push_cast at hf
      nlinarith
  · dsimp only [sq]
    have hmax : (S : ℝ) * ((S : ℝ) * x ^ 2) ≤ max ((a.lo : ℝ) * a.lo) ((a.hi : ℝ) * a.hi) := by
      rw [← hsq]
      by_cases hx0 : 0 ≤ (S : ℝ) * x
      · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
    have hc := le_divCeil_real (max (a.lo * a.lo) (a.hi * a.hi))
    push_cast at hc
    nlinarith

/-- Positive reciprocal enclosure `[1 / a.hi, 1 / a.lo]` for strictly positive `a`. -/
def invPos (a : Ival) : Ival :=
  ⟨(S * S) / a.hi, -((-(S * S)) / a.lo)⟩

lemma mem_invPos {a : Ival} {x : ℝ} (hx : a.Mem x) (hlo : 0 < a.lo) :
    a.invPos.Mem x⁻¹ := by
  have hS : (0 : ℝ) < (S : ℝ) := S_real_pos
  have hlor : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hlo
  have hSx : 0 < (S : ℝ) * x := lt_of_lt_of_le hlor hx.1
  have hxpos : 0 < x := by nlinarith
  have hhir : (0 : ℝ) < (a.hi : ℝ) := lt_of_lt_of_le hSx hx.2
  have hhi : 0 < a.hi := by exact_mod_cast hhir
  constructor
  · have h1 : a.hi * ((S * S) / a.hi) ≤ S * S := by
      have hm := Int.emod_nonneg (S * S) (ne_of_gt hhi)
      have hd := Int.mul_ediv_add_emod (S * S) a.hi
      omega
    have h1r : ((a.hi * ((S * S) / a.hi) : ℤ) : ℝ) ≤ ((S * S : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r
    dsimp only [invPos]
    have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
    have : (a.hi : ℝ) * ((S * S / a.hi : ℤ) : ℝ) ≤ (a.hi : ℝ) * ((S : ℝ) * x⁻¹) := by
      have h2 : (S : ℝ) * (S : ℝ) = ((S : ℝ) * x) * ((S : ℝ) * x⁻¹) := by
        calc (S : ℝ) * (S : ℝ) = (S : ℝ) * (S : ℝ) * (x * x⁻¹) := by rw [hinv, mul_one]
          _ = ((S : ℝ) * x) * ((S : ℝ) * x⁻¹) := by ring
      nlinarith [hx.2, inv_pos.mpr hxpos]
    nlinarith
  · have h2 : S * S ≤ a.lo * (-((-(S * S)) / a.lo)) := by
      have hm := Int.emod_nonneg (-(S * S)) (ne_of_gt hlo)
      have hd := Int.mul_ediv_add_emod (-(S * S)) a.lo
      have hneg : a.lo * (-((-(S * S)) / a.lo)) = -(a.lo * ((-(S * S)) / a.lo)) := mul_neg _ _
      omega
    have h2r : ((S * S : ℤ) : ℝ) ≤ ((a.lo * (-((-(S * S)) / a.lo)) : ℤ) : ℝ) := by
      exact_mod_cast h2
    have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
    have h2' : (S : ℝ) * (S : ℝ) = ((S : ℝ) * x) * ((S : ℝ) * x⁻¹) := by
      calc (S : ℝ) * (S : ℝ) = (S : ℝ) * (S : ℝ) * (x * x⁻¹) := by rw [hinv, mul_one]
        _ = ((S : ℝ) * x) * ((S : ℝ) * x⁻¹) := by ring
    dsimp only [invPos]
    have h2r' : (S : ℝ) * (S : ℝ) ≤ (a.lo : ℝ) * ((-((-(S * S)) / a.lo) : ℤ) : ℝ) := by
      simpa only [Int.cast_mul] using h2r
    have hmul_le : (a.lo : ℝ) * ((S : ℝ) * x⁻¹) ≤ (S : ℝ) * (S : ℝ) := by
      nlinarith [hx.1, inv_pos.mpr hxpos, h2']
    nlinarith

/-- Comparison `a.hi ≤ b.lo` implies `x ≤ y`. -/
lemma le_of_hi_le_lo {a b : Ival} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y)
    (h : a.hi ≤ b.lo) : x ≤ y := by
  have hr : (a.hi : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast h
  nlinarith [S_real_pos, hx.2, hy.1]

/-- Strict comparison `a.hi < b.lo` implies `x < y`. -/
lemma lt_of_hi_lt_lo {a b : Ival} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y)
    (h : a.hi < b.lo) : x < y := by
  have hr : (a.hi : ℝ) < (b.lo : ℝ) := by exact_mod_cast h
  nlinarith [S_real_pos, hx.2, hy.1]

/-- Positive lower bound `0 < a.lo` implies `0 < x`. -/
lemma pos_of_lo_pos {a : Ival} {x : ℝ} (hx : a.Mem x) (h : 0 < a.lo) : 0 < x := by
  have hr : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast h
  nlinarith [S_real_pos, hx.1]

/-- Enclosure of `Real.sqrt y` from a certified integer bracket `[lo, hi]`. -/
lemma mem_sqrt {lo hi : ℤ} {y : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : (lo : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 * y) (hhi : (S : ℝ) ^ 2 * y ≤ (hi : ℝ) ^ 2) :
    (Ival.mk lo hi).Mem (Real.sqrt y) := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos S_real_pos
  have hy : 0 ≤ y := by nlinarith [sq_nonneg (lo : ℝ)]
  have hsq : ((S : ℝ) * Real.sqrt y) ^ 2 = (S : ℝ) ^ 2 * y := by
    rw [mul_pow, Real.sq_sqrt hy]
  have hnn : 0 ≤ (S : ℝ) * Real.sqrt y := mul_nonneg S_real_pos.le (Real.sqrt_nonneg y)
  have hlor : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhir : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  constructor <;> nlinarith

end Ival

/-! ### Complex intervals `Cval` and `2 × 2` matrix intervals `Mval` -/

/-- Complex rectangle `re + i * im`. -/
structure Cval : Type where
  /-- Real part interval. -/
  re : Ival
  /-- Imaginary part interval. -/
  im : Ival
  deriving DecidableEq

namespace Cval

/-- Membership predicate `z ∈ c`. -/
def Mem (c : Cval) (z : ℂ) : Prop := c.re.Mem z.re ∧ c.im.Mem z.im

/-- Zero complex interval. -/
def zero : Cval := ⟨Ival.ofInt 0, Ival.ofInt 0⟩

/-- One complex interval. -/
def one : Cval := ⟨Ival.ofInt 1, Ival.ofInt 0⟩

lemma mem_zero : zero.Mem 0 :=
  ⟨by simpa [zero] using Ival.mem_ofInt 0, by simpa [zero] using Ival.mem_ofInt 0⟩
lemma mem_one : one.Mem 1 :=
  ⟨by simpa [one] using Ival.mem_ofInt 1, by simpa [one] using Ival.mem_ofInt 0⟩

/-- Addition of complex intervals. -/
def add (a b : Cval) : Cval := ⟨a.re.add b.re, a.im.add b.im⟩

lemma mem_add {a b : Cval} {z w : ℂ} (hz : a.Mem z) (hw : b.Mem w) :
    (a.add b).Mem (z + w) :=
  ⟨Ival.mem_add hz.1 hw.1, Ival.mem_add hz.2 hw.2⟩

/-- Subtraction of complex intervals. -/
def sub (a b : Cval) : Cval := ⟨a.re.sub b.re, a.im.sub b.im⟩

lemma mem_sub {a b : Cval} {z w : ℂ} (hz : a.Mem z) (hw : b.Mem w) :
    (a.sub b).Mem (z - w) :=
  ⟨Ival.mem_sub hz.1 hw.1, Ival.mem_sub hz.2 hw.2⟩

/-- Negation of complex intervals. -/
def neg (a : Cval) : Cval := ⟨a.re.neg, a.im.neg⟩

lemma mem_neg {a : Cval} {z : ℂ} (hz : a.Mem z) : a.neg.Mem (-z) :=
  ⟨Ival.mem_neg hz.1, Ival.mem_neg hz.2⟩

/-- Multiplication of complex intervals. -/
def mul (a b : Cval) : Cval :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

lemma mem_mul {a b : Cval} {z w : ℂ} (hz : a.Mem z) (hw : b.Mem w) :
    (a.mul b).Mem (z * w) :=
  ⟨by simpa [mul] using Ival.mem_sub (Ival.mem_mul hz.1 hw.1) (Ival.mem_mul hz.2 hw.2),
   by simpa [mul] using Ival.mem_add (Ival.mem_mul hz.1 hw.2) (Ival.mem_mul hz.2 hw.1)⟩

/-- Squared modulus enclosure `‖z‖² ∈ normSq a`. -/
def normSq (a : Cval) : Ival := a.re.sq.add a.im.sq

lemma mem_normSq {a : Cval} {z : ℂ} (hz : a.Mem z) : a.normSq.Mem (‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  exact Ival.mem_add (Ival.mem_sq hz.1) (Ival.mem_sq hz.2)

/-- Complex scaling by a real interval. -/
def smulReal (r : Ival) (a : Cval) : Cval := ⟨r.mul a.re, r.mul a.im⟩

lemma mem_smulReal {r : Ival} {a : Cval} {t : ℝ} {z : ℂ} (ht : r.Mem t) (hz : a.Mem z) :
    (smulReal r a).Mem ((t : ℂ) * z) := by
  constructor
  · simpa [smulReal] using Ival.mem_mul ht hz.1
  · simpa [smulReal] using Ival.mem_mul ht hz.2

end Cval

/-- `2 × 2` complex matrix interval. -/
structure Mval : Type where
  /-- `(0, 0)` entry. -/
  m00 : Cval
  /-- `(0, 1)` entry. -/
  m01 : Cval
  /-- `(1, 0)` entry. -/
  m10 : Cval
  /-- `(1, 1)` entry. -/
  m11 : Cval
  deriving DecidableEq

namespace Mval

/-- Membership predicate `M ∈ A`. -/
def Mem (A : Mval) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A.m00.Mem (M 0 0) ∧ A.m01.Mem (M 0 1) ∧ A.m10.Mem (M 1 0) ∧ A.m11.Mem (M 1 1)

/-- Matrix addition. -/
def add (A B : Mval) : Mval :=
  ⟨A.m00.add B.m00, A.m01.add B.m01, A.m10.add B.m10, A.m11.add B.m11⟩

lemma mem_add {A B : Mval} {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : A.Mem M) (hN : B.Mem N) :
    (A.add B).Mem (M + N) :=
  ⟨Cval.mem_add hM.1 hN.1, Cval.mem_add hM.2.1 hN.2.1,
   Cval.mem_add hM.2.2.1 hN.2.2.1, Cval.mem_add hM.2.2.2 hN.2.2.2⟩

/-- Scalar multiplication by a complex interval. -/
def smul (c : Cval) (A : Mval) : Mval :=
  ⟨c.mul A.m00, c.mul A.m01, c.mul A.m10, c.mul A.m11⟩

lemma mem_smul {c : Cval} {A : Mval} {z : ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hz : c.Mem z) (hM : A.Mem M) : (smul c A).Mem (z • M) :=
  ⟨Cval.mem_mul hz hM.1, Cval.mem_mul hz hM.2.1,
   Cval.mem_mul hz hM.2.2.1, Cval.mem_mul hz hM.2.2.2⟩

/-- Matrix multiplication. -/
def mul (A B : Mval) : Mval :=
  ⟨(A.m00.mul B.m00).add (A.m01.mul B.m10),
   (A.m00.mul B.m01).add (A.m01.mul B.m11),
   (A.m10.mul B.m00).add (A.m11.mul B.m10),
   (A.m10.mul B.m01).add (A.m11.mul B.m11)⟩

lemma mem_mul {A B : Mval} {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : A.Mem M) (hN : B.Mem N) :
    (A.mul B).Mem (M * N) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · exact Cval.mem_add (Cval.mem_mul hM.1 hN.1) (Cval.mem_mul hM.2.1 hN.2.2.1)
  · exact Cval.mem_add (Cval.mem_mul hM.1 hN.2.1) (Cval.mem_mul hM.2.1 hN.2.2.2)
  · exact Cval.mem_add (Cval.mem_mul hM.2.2.1 hN.1) (Cval.mem_mul hM.2.2.2 hN.2.2.1)
  · exact Cval.mem_add (Cval.mem_mul hM.2.2.1 hN.2.1) (Cval.mem_mul hM.2.2.2 hN.2.2.2)

/-- Action of a matrix interval on a vector of complex intervals. -/
def act (A : Mval) (v : Cval × Cval) : Cval × Cval :=
  ((A.m00.mul v.1).add (A.m01.mul v.2), (A.m10.mul v.1).add (A.m11.mul v.2))

lemma mem_act {A : Mval} {v : Cval × Cval} {g : UPMech.SL2C} {u : ℂ × ℂ}
    (hA : A.Mem g.1) (hu : v.1.Mem u.1 ∧ v.2.Mem u.2) :
    (A.act v).1.Mem (UPMech.sl2Act g u).1 ∧ (A.act v).2.Mem (UPMech.sl2Act g u).2 :=
  ⟨Cval.mem_add (Cval.mem_mul hA.1 hu.1) (Cval.mem_mul hA.2.1 hu.2),
   Cval.mem_add (Cval.mem_mul hA.2.2.1 hu.1) (Cval.mem_mul hA.2.2.2 hu.2)⟩

/-- Determinant pairing `u.1 * v.2 - u.2 * v.1` on complex interval vectors. -/
def wedge (u v : Cval × Cval) : Cval :=
  (u.1.mul v.2).sub (u.2.mul v.1)

lemma mem_wedge {u v : Cval × Cval} {p q : ℂ × ℂ}
    (hp : u.1.Mem p.1 ∧ u.2.Mem p.2) (hq : v.1.Mem q.1 ∧ v.2.Mem q.2) :
    (wedge u v).Mem (UPMech.sl2Wedge p q) :=
  Cval.mem_sub (Cval.mem_mul hp.1 hq.2) (Cval.mem_mul hp.2 hq.1)

end Mval

/-! ### Certified enclosures for `√2`, `√7`, `pRe`, `pIm`, `lamC`, `muC`, `matA`, `matC` -/

/-- Certified enclosure of `√2`. -/
def ivSqrt2 : Ival := ⟨1414213, 1414214⟩

/-- Certified enclosure of `√7`. -/
def ivSqrt7 : Ival := ⟨2645751, 2645752⟩

/-- Certified enclosure of `pRe = √(2√2 - 11/4)`. -/
def ivPRe : Ival := ⟨280048, 280049⟩

/-- Certified enclosure of `pIm = √(2√2 + 11/4)`. -/
def ivPIm : Ival := ⟨2361869, 2361870⟩

lemma mem_ivSqrt2 : ivSqrt2.Mem (Real.sqrt 2) := by
  apply Ival.mem_sqrt (by decide) (by decide) <;> norm_num [S]

lemma mem_ivSqrt7 : ivSqrt7.Mem (Real.sqrt 7) := by
  apply Ival.mem_sqrt (by decide) (by decide) <;> norm_num [S]

lemma mem_ivPRe : ivPRe.Mem pRe := by
  have h2lo : (1414213562 : ℝ) ≤ (10 ^ 9 : ℝ) * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2hi : (10 ^ 9 : ℝ) * Real.sqrt 2 ≤ (1414213563 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  apply Ival.mem_sqrt (by decide) (by decide) <;> (norm_num [S]; nlinarith)

lemma mem_ivPIm : ivPIm.Mem pIm := by
  have h2lo : (1414213562 : ℝ) ≤ (10 ^ 9 : ℝ) * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2hi : (10 ^ 9 : ℝ) * Real.sqrt 2 ≤ (1414213563 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  apply Ival.mem_sqrt (by decide) (by decide) <;> (norm_num [S]; nlinarith)

/-- Enclosure of `1 / 2`. -/
def ivHalf : Ival := Ival.ofRat 1 2

lemma mem_ivHalf : ivHalf.Mem (1 / 2 : ℝ) := by
  simpa [ivHalf] using Ival.mem_ofRat (p := 1) (q := 2) (by decide)

/-- Enclosure of `ω = (1 + i√7) / 2`. -/
def cvW : Cval := ⟨ivHalf, ivSqrt7.mul ivHalf⟩

lemma mem_cvW : cvW.Mem wC := by
  constructor
  · exact mem_ivHalf
  · simpa [cvW, wC, div_eq_mul_inv, one_div] using Ival.mem_mul mem_ivSqrt7 mem_ivHalf

/-- Enclosure of `ω̄ = (1 - i√7) / 2`. -/
def cvWB : Cval := ⟨ivHalf, (ivSqrt7.mul ivHalf).neg⟩

lemma mem_cvWB : cvWB.Mem wbC := by
  constructor
  · exact mem_ivHalf
  · simpa [cvWB, wbC, div_eq_mul_inv, one_div] using
      Ival.mem_neg (Ival.mem_mul mem_ivSqrt7 mem_ivHalf)

/-- Enclosure of `w₀ = pRe - i pIm`. -/
def cvW0 : Cval := ⟨ivPRe, ivPIm.neg⟩

lemma mem_cvW0 : cvW0.Mem w0 := ⟨mem_ivPRe, Ival.mem_neg mem_ivPIm⟩

/-- Enclosure of `λ = (ω̄ + w₀) / 2`. -/
def cvLam : Cval := Cval.smulReal ivHalf (cvWB.add cvW0)

lemma mem_cvLam : cvLam.Mem lamC := by
  have h : lamC = ((1 / 2 : ℝ) : ℂ) * (wbC + w0) := by
    dsimp only [lamC]; push_cast; ring
  rw [h]
  exact Cval.mem_smulReal mem_ivHalf (Cval.mem_add mem_cvWB mem_cvW0)

/-- Enclosure of `μ = (ω̄ - w₀) / 2`. -/
def cvMu : Cval := Cval.smulReal ivHalf (cvWB.sub cvW0)

lemma mem_cvMu : cvMu.Mem muC := by
  have h : muC = ((1 / 2 : ℝ) : ℂ) * (wbC - w0) := by
    dsimp only [muC]; push_cast; ring
  rw [h]
  exact Cval.mem_smulReal mem_ivHalf (Cval.mem_sub mem_cvWB mem_cvW0)

/-- Enclosure of `a₀ = (-2 ω - μ ω̄) / w₀ = (-2 ω - μ ω̄) * conj(w₀) / (4 √2)`. -/
def cvA0 : Cval :=
  let num := ((cvW.neg.add cvW.neg).sub (cvMu.mul cvWB)).mul ⟨ivPRe, ivPIm⟩
  let invDen := (Ival.mulInt 4 ivSqrt2).invPos
  Cval.smulReal invDen num

lemma mem_cvA0 : cvA0.Mem a0C := by
  have hw0_nsq : w0 * ⟨pRe, pIm⟩ = ((4 * Real.sqrt 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [w0, mul_re, ofReal_re]
      nlinarith [pRe_sq, pIm_sq]
    · simp only [w0, mul_im, ofReal_im]
      ring
  have h42_ne : ((4 * Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (4 * Real.sqrt 2 : ℝ) ≠ 0 by positivity)
  have ha0_eq : a0C = (((4 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      ((-wC + -wC - muC * wbC) * ⟨pRe, pIm⟩) := by
    dsimp only [a0C]
    rw [div_eq_iff w0_ne_zero]
    symm
    calc (((4 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((-wC + -wC - muC * wbC) * ⟨pRe, pIm⟩) * w0
        = (((4 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (w0 * ⟨pRe, pIm⟩) * (-2 * wC - muC * wbC) := by ring
      _ = (((4 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((4 * Real.sqrt 2 : ℝ) : ℂ) * (-2 * wC - muC * wbC) := by rw [hw0_nsq]
      _ = -2 * wC - muC * wbC := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  rw [ha0_eq]
  have hden : (Ival.mulInt 4 ivSqrt2).Mem (4 * Real.sqrt 2) := by
    simpa using Ival.mem_mulInt 4 mem_ivSqrt2
  have hinv : (Ival.mulInt 4 ivSqrt2).invPos.Mem (4 * Real.sqrt 2)⁻¹ :=
    Ival.mem_invPos hden (by decide)
  have hnum : (((cvW.neg.add cvW.neg).sub (cvMu.mul cvWB)).mul ⟨ivPRe, ivPIm⟩).Mem
      ((-wC + -wC - muC * wbC) * ⟨pRe, pIm⟩) :=
    Cval.mem_mul
      (Cval.mem_sub (Cval.mem_add (Cval.mem_neg mem_cvW) (Cval.mem_neg mem_cvW))
        (Cval.mem_mul mem_cvMu mem_cvWB))
      ⟨mem_ivPRe, mem_ivPIm⟩
  exact Cval.mem_smulReal hinv hnum

/-- Enclosure of `a₃ = ω̄ - a₀`. -/
def cvA3 : Cval := cvWB.sub cvA0

lemma mem_cvA3 : cvA3.Mem a3C := Cval.mem_sub mem_cvWB mem_cvA0

/-- Enclosure of `c₀ = i√2`. -/
def cvC0 : Cval := ⟨Ival.ofInt 0, ivSqrt2⟩

lemma mem_cvC0 : cvC0.Mem c0C :=
  ⟨by simpa [cvC0, c0C] using Ival.mem_ofInt 0, mem_ivSqrt2⟩

/-- Certified enclosure of `zwToC x` for any `x : ZW`. -/
def cvZW (x : ZW) : Cval :=
  ⟨(Ival.ofInt x.u).add (Ival.mulInt x.v cvW.re), Ival.mulInt x.v cvW.im⟩

lemma mem_cvZW (x : ZW) : (cvZW x).Mem (zwToC x) := by
  have hre : (zwToC x).re = (x.u : ℝ) + (x.v : ℝ) * wC.re := by
    simp [zwToC]
  have him : (zwToC x).im = (x.v : ℝ) * wC.im := by
    simp [zwToC]
  constructor
  · rw [hre]
    exact Ival.mem_add (Ival.mem_ofInt x.u) (Ival.mem_mulInt x.v mem_cvW.1)
  · rw [him]
    exact Ival.mem_mulInt x.v mem_cvW.2

/-- Certified enclosure of `1 ∈ M₂(ℂ)`. -/
def mvOne : Mval := ⟨Cval.one, Cval.zero, Cval.zero, Cval.one⟩

lemma mem_mvOne : mvOne.Mem (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mvOne] using Cval.mem_one
  · simpa [mvOne] using Cval.mem_zero
  · simpa [mvOne] using Cval.mem_zero
  · simpa [mvOne] using Cval.mem_one

/-- Certified enclosure of `matA`. -/
def mvA : Mval := ⟨cvA0, cvC0, cvC0, cvA3⟩

lemma mem_mvA : mvA.Mem matA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mvA, matA] using mem_cvA0
  · simpa [mvA, matA] using mem_cvC0
  · simpa [mvA, matA] using mem_cvC0
  · simpa [mvA, matA] using mem_cvA3

/-- Certified enclosure of `matC`. -/
def mvC : Mval := ⟨cvLam, Cval.zero, Cval.zero, cvMu⟩

lemma mem_mvC : mvC.Mem matC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mvC, matC] using mem_cvLam
  · simpa [mvC, matC] using Cval.mem_zero
  · simpa [mvC, matC] using Cval.mem_zero
  · simpa [mvC, matC] using mem_cvMu

/-- Certified enclosure of `matA * matC`. -/
def mvAC : Mval := mvA.mul mvC

lemma mem_mvAC : mvAC.Mem (matA * matC) := Mval.mem_mul mem_mvA mem_mvC

/-- Certified enclosure of `r0ToMat x` for any `x : R0`. -/
def mvR0 (x : R0) : Mval :=
  (((mvOne.smul (cvZW x.c0)).add (mvA.smul (cvZW x.c1))).add
    (mvC.smul (cvZW x.c2))).add (mvAC.smul (cvZW x.c3))

lemma mem_mvR0 (x : R0) : (mvR0 x).Mem (r0ToMat x) := by
  unfold r0ToMat mvR0
  exact Mval.mem_add
    (Mval.mem_add
      (Mval.mem_add (Mval.mem_smul (mem_cvZW x.c0) mem_mvOne)
        (Mval.mem_smul (mem_cvZW x.c1) mem_mvA))
      (Mval.mem_smul (mem_cvZW x.c2) mem_mvC))
    (Mval.mem_smul (mem_cvZW x.c3) mem_mvAC)

/-! ### Precomputed concrete literal enclosures for fast kernel `decide` -/

/-- Interval widening check: `a ⊆ b`. -/
def Ival.subset (a b : Ival) : Bool := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)

lemma Ival.mem_of_subset {a b : Ival} {x : ℝ} (hx : a.Mem x) (h : a.subset b = true) : b.Mem x := by
  simp only [Ival.subset, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨le_trans (by exact_mod_cast h.1) hx.1, le_trans hx.2 (by exact_mod_cast h.2)⟩

/-- Complex rectangle widening check `a ⊆ b`. -/
def Cval.subset (a b : Cval) : Bool := a.re.subset b.re && a.im.subset b.im

lemma Cval.mem_of_subset {a b : Cval} {z : ℂ} (hz : a.Mem z) (h : a.subset b = true) : b.Mem z := by
  simp only [Cval.subset, Bool.and_eq_true] at h
  exact ⟨Ival.mem_of_subset hz.1 h.1, Ival.mem_of_subset hz.2 h.2⟩

/-- Matrix interval widening check `A ⊆ B`. -/
def Mval.subset (A B : Mval) : Bool :=
  A.m00.subset B.m00 && A.m01.subset B.m01 && A.m10.subset B.m10 && A.m11.subset B.m11

lemma Mval.mem_of_subset {A B : Mval} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : A.Mem M) (h : A.subset B = true) : B.Mem M := by
  simp only [Mval.subset, Bool.and_eq_true] at h
  exact ⟨Cval.mem_of_subset hM.1 h.1.1.1, Cval.mem_of_subset hM.2.1 h.1.1.2,
   Cval.mem_of_subset hM.2.2.1 h.1.2, Cval.mem_of_subset hM.2.2.2 h.2⟩

/-- Concrete literal enclosure of `ω`. -/
def cvWLit : Cval := ⟨⟨500000, 500000⟩, ⟨1322875, 1322877⟩⟩

/-- Concrete literal enclosure of `matA`. -/
def mvALit : Mval :=
  ⟨⟨⟨1066110, 1066130⟩, ⟨-864065, -864045⟩⟩,
   ⟨⟨0, 0⟩, ⟨1414213, 1414214⟩⟩,
   ⟨⟨0, 0⟩, ⟨1414213, 1414214⟩⟩,
   ⟨⟨-566130, -566110⟩, ⟨-458832, -458812⟩⟩⟩

/-- Concrete literal enclosure of `matC`. -/
def mvCLit : Mval :=
  ⟨⟨⟨390020, 390030⟩, ⟨-1842376, -1842369⟩⟩,
   Cval.zero,
   Cval.zero,
   ⟨⟨109972, 109980⟩, ⟨519493, 519501⟩⟩⟩

/-- Concrete literal enclosure of `matA * matC`. -/
def mvACLit : Mval :=
  ⟨⟨⟨-1176150, -1176045⟩, ⟨-2301250, -2301140⟩⟩,
   ⟨⟨-734730, -734628⟩, ⟨155478, 155582⟩⟩,
   ⟨⟨2605455, 2605560⟩, ⟨551525, 551630⟩⟩,
   ⟨⟨176045, 176150⟩, ⟨-344610, -344505⟩⟩⟩

lemma mem_cvWLit : cvWLit.Mem wC := Cval.mem_of_subset mem_cvW (by decide)
lemma mem_mvALit : mvALit.Mem matA := Mval.mem_of_subset mem_mvA (by decide)
lemma mem_mvCLit : mvCLit.Mem matC := Mval.mem_of_subset mem_mvC (by decide)
lemma mem_mvACLit : mvACLit.Mem (matA * matC) := Mval.mem_of_subset mem_mvAC (by decide)

/-- Fast literal enclosure of `zwToC x`. -/
def cvZWLit (x : ZW) : Cval :=
  ⟨(Ival.ofInt x.u).add (Ival.mulInt x.v cvWLit.re), Ival.mulInt x.v cvWLit.im⟩

lemma mem_cvZWLit (x : ZW) : (cvZWLit x).Mem (zwToC x) := by
  have hre : (zwToC x).re = (x.u : ℝ) + (x.v : ℝ) * wC.re := by simp [zwToC]
  have him : (zwToC x).im = (x.v : ℝ) * wC.im := by simp [zwToC]
  constructor
  · rw [hre]; exact Ival.mem_add (Ival.mem_ofInt x.u) (Ival.mem_mulInt x.v mem_cvWLit.1)
  · rw [him]; exact Ival.mem_mulInt x.v mem_cvWLit.2

/-- Fast literal enclosure of `r0ToMat x` for kernel `decide`. -/
def mvR0Lit (x : R0) : Mval :=
  (((mvOne.smul (cvZWLit x.c0)).add (mvALit.smul (cvZWLit x.c1))).add
    (mvCLit.smul (cvZWLit x.c2))).add (mvACLit.smul (cvZWLit x.c3))

lemma mem_mvR0Lit (x : R0) : (mvR0Lit x).Mem (r0ToMat x) := by
  unfold r0ToMat mvR0Lit
  exact Mval.mem_add
    (Mval.mem_add
      (Mval.mem_add (Mval.mem_smul (mem_cvZWLit x.c0) mem_mvOne)
        (Mval.mem_smul (mem_cvZWLit x.c1) mem_mvALit))
      (Mval.mem_smul (mem_cvZWLit x.c2) mem_mvCLit))
    (Mval.mem_smul (mem_cvZWLit x.c3) mem_mvACLit)

end Depth1.Approx
end
