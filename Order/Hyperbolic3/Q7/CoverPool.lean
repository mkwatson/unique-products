/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverPoolData
public import Order.Hyperbolic3.Q7.Enum
public import Order.Hyperbolic3.Q7.Approx
public import Order.Hyperbolic3.Q7.TraceGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified pool of 376 short elements of `q7Group` (`F ≤ 95`, `‖tr‖² ≤ 17`)

This module enumerates and certifies the complete pool of all 376 nontrivial elements
`X ∈ q7Group` with `sl2FrobSq (r0ToMat X) ≤ 95` and `(r0Tr X).normInt ≤ 17`, partitioned into
four trace-norm buckets (`N(tr) ∈ {2, 8, 14, 16}`), each sorted by Frobenius lower bound `fLo`
and equipped with point-plus-radius matrix enclosures at scale `S = 10^6`.
-/

@[expose] public section

namespace Depth1.CoverPool

open Complex Matrix UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Approx Depth1.TraceGap Depth1.Enum

/-! ### Point-plus-radius complex and matrix enclosures at scale `S = 10^6` -/

/-- Exact point-plus-radius membership `‖z - (re/S + im/S * I)‖ ≤ e / S`. -/
def CPt.Mem (p : CPt) (e : ℤ) (z : ℂ) : Prop :=
  ‖z - (⟨(p.re : ℝ) / (S : ℝ), (p.im : ℝ) / (S : ℝ)⟩ : ℂ)‖ ≤ (e : ℝ) / (S : ℝ)

/-- Entrywise point-plus-radius matrix enclosure. -/
def MPt.Mem (M : MPt) (e : ℤ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M.m00.Mem e (A 0 0) ∧ M.m01.Mem e (A 0 1) ∧ M.m10.Mem e (A 1 0) ∧ M.m11.Mem e (A 1 1)

/-- Soundness predicate for a `PoolEntry` in trace-norm bucket `tn`. -/
def PoolEntry.Sound (e : PoolEntry) (tn : ℤ) : Prop :=
  r0Norm e.x = 1 ∧ chi4 e.x = 1 ∧ e.x ≠ r0One ∧ (r0Tr e.x).normInt = tn ∧
  0 ≤ e.err ∧ e.m.Mem e.err (r0ToMat e.x) ∧
  0 ≤ e.n00 ∧ (e.n00 : ℝ) / (S : ℝ) ≤ ‖(r0ToMat e.x) 0 0‖ ^ 2 ∧
  0 ≤ e.n01 ∧ (e.n01 : ℝ) / (S : ℝ) ≤ ‖(r0ToMat e.x) 0 1‖ ^ 2 ∧
  0 ≤ e.n10 ∧ (e.n10 : ℝ) / (S : ℝ) ≤ ‖(r0ToMat e.x) 1 0‖ ^ 2 ∧
  0 ≤ e.n11 ∧ (e.n11 : ℝ) / (S : ℝ) ≤ ‖(r0ToMat e.x) 1 1‖ ^ 2 ∧
  (e.fLo : ℝ) / (S : ℝ) ≤ sl2FrobSq (r0ToMat e.x)

lemma cpt_mem_of_cval {c : Cval} {p : CPt} {e : ℤ} {z : ℂ}
    (hz : c.Mem z) (he : 0 ≤ e)
    (hsq : (max (p.re - c.re.lo) (c.re.hi - p.re)) ^ 2 +
           (max (p.im - c.im.lo) (c.im.hi - p.im)) ^ 2 ≤ e ^ 2) :
    p.Mem e z := by
  unfold CPt.Mem
  set er : ℤ := max (p.re - c.re.lo) (c.re.hi - p.re)
  set ei : ℤ := max (p.im - c.im.lo) (c.im.hi - p.im)
  have hSpos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
  have hcoord : ∀ {iv : Ival} {v : ℝ} {q b : ℤ}, iv.Mem v →
      q - iv.lo ≤ b → iv.hi - q ≤ b → |v - (q : ℝ) / (S : ℝ)| ≤ (b : ℝ) / (S : ℝ) := by
    intro iv v q b hv h1 h2
    have h1r : (q : ℝ) - (iv.lo : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
    have h2r : (iv.hi : ℝ) - (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
    have hlo : (iv.lo : ℝ) / (S : ℝ) ≤ v := (div_le_iff₀' hSpos).mpr hv.1
    have hhi : v ≤ (iv.hi : ℝ) / (S : ℝ) := (le_div_iff₀' hSpos).mpr hv.2
    rw [abs_le]
    constructor
    · have : -(b : ℝ) / (S : ℝ) ≤ ((iv.lo : ℝ) - (q : ℝ)) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hSpos.le
      have : -((b : ℝ) / (S : ℝ)) ≤ (iv.lo : ℝ) / (S : ℝ) - (q : ℝ) / (S : ℝ) := by
        simpa [neg_div, sub_div] using this
      linarith
    · have : ((iv.hi : ℝ) - (q : ℝ)) / (S : ℝ) ≤ (b : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hSpos.le
      have : (iv.hi : ℝ) / (S : ℝ) - (q : ℝ) / (S : ℝ) ≤ (b : ℝ) / (S : ℝ) := by
        simpa [sub_div] using this
      linarith
  have her : |z.re - (p.re : ℝ) / (S : ℝ)| ≤ (er : ℝ) / (S : ℝ) :=
    hcoord hz.1 (le_max_left (p.re - c.re.lo) (c.re.hi - p.re))
      (le_max_right (p.re - c.re.lo) (c.re.hi - p.re))
  have hei : |z.im - (p.im : ℝ) / (S : ℝ)| ≤ (ei : ℝ) / (S : ℝ) :=
    hcoord hz.2 (le_max_left (p.im - c.im.lo) (c.im.hi - p.im))
      (le_max_right (p.im - c.im.lo) (c.im.hi - p.im))
  have hsq_r : ((er : ℝ) / (S : ℝ)) ^ 2 + ((ei : ℝ) / (S : ℝ)) ^ 2 ≤ ((e : ℝ) / (S : ℝ)) ^ 2 := by
    have hsqr : (er : ℝ) ^ 2 + (ei : ℝ) ^ 2 ≤ (e : ℝ) ^ 2 := by exact_mod_cast hsq
    rw [div_pow, div_pow, div_pow, ← add_div]
    exact div_le_div_of_nonneg_right hsqr (sq_nonneg _)
  have hnorm_sq : ‖z - (⟨(p.re : ℝ) / (S : ℝ), (p.im : ℝ) / (S : ℝ)⟩ : ℂ)‖ ^ 2 ≤
      ((e : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have hre2 : (z.re - (p.re : ℝ) / (S : ℝ)) ^ 2 ≤ ((er : ℝ) / (S : ℝ)) ^ 2 := by
      rw [← sq_abs (z.re - (p.re : ℝ) / (S : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) her 2
    have him2 : (z.im - (p.im : ℝ) / (S : ℝ)) ^ 2 ≤ ((ei : ℝ) / (S : ℝ)) ^ 2 := by
      rw [← sq_abs (z.im - (p.im : ℝ) / (S : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hei 2
    nlinarith
  have he_nn : (0 : ℝ) ≤ (e : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast he) hSpos.le
  nlinarith [norm_nonneg (z - (⟨(p.re : ℝ) / (S : ℝ), (p.im : ℝ) / (S : ℝ)⟩ : ℂ))]

/-! ### Complete list of the 8 admissible small traces with `N(t) ≤ 17` -/

/-- All 8 elements `t ∈ ℤ[ω]` with `N(t) ≤ 17`, `φ₄(t) = 2`, and `t ≠ ±2`. -/
def smallTraces : List ZW :=
  [⟨1, -1⟩, ⟨-1, 1⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨-3, -1⟩, ⟨3, 1⟩, ⟨4, -2⟩, ⟨-4, 2⟩]

private lemma smallTraces_complete :
    ((zwDisk 17).filter fun z ↦
      decide (ZW.phi4 z = 2 ∧ z ≠ ⟨2, 0⟩ ∧ z ≠ ⟨-2, 0⟩)).all
      (fun z ↦ smallTraces.elem z) = true := by decide

lemma mem_smallTraces {X : R0} (hN : r0Norm X = 1) (hC : chi4 X = 1)
    (hne : X ≠ r0One) (hbd : (r0Tr X).normInt ≤ 17) :
    r0Tr X ∈ smallTraces := by
  have hphi : ZW.phi4 (r0Tr X) = 2 := by rw [phi4_r0Tr, hC, mul_one]
  have hne2 : r0Tr X ≠ ⟨2, 0⟩ := by
    intro h2
    have hn0 : r0Norm (r0Sub X r0One) = 0 := by rw [r0Norm_sub_one, hN, h2]; decide
    have h0 := r0Norm_eq_zero_imp _ hn0
    apply hne
    apply R0.ext
    · exact sub_eq_zero.mp (congrArg R0.c0 h0)
    · exact sub_eq_zero.mp (congrArg R0.c1 h0)
    · exact sub_eq_zero.mp (congrArg R0.c2 h0)
    · exact sub_eq_zero.mp (congrArg R0.c3 h0)
  have hnem2 : r0Tr X ≠ ⟨-2, 0⟩ := by
    intro hm2
    have hn0 : r0Norm (r0Add X r0One) = 0 := by rw [r0Norm_add_one, hN, hm2]; decide
    have h0 := r0Norm_eq_zero_imp _ hn0
    have hXm1 : X = r0Neg r0One := by
      apply R0.ext
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c0 h0)
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c1 h0)
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c2 h0)
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c3 h0)
    have hchi : chi4 (r0Neg r0One) = 3 := by decide
    rw [hXm1, hchi] at hC
    exact absurd hC (by decide)
  have hdisk : r0Tr X ∈ zwDisk 17 := mem_zwDisk (by omega)
  have hfilt : r0Tr X ∈ (zwDisk 17).filter
      fun z ↦ decide (ZW.phi4 z = 2 ∧ z ≠ ⟨2, 0⟩ ∧ z ≠ ⟨-2, 0⟩) :=
    List.mem_filter.mpr ⟨hdisk, by simp [hphi, hne2, hnem2]⟩
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp smallTraces_complete (r0Tr X) hfilt)

lemma smallTraces_normInt {t : ZW} (ht : t ∈ smallTraces) :
    t.normInt = 2 ∨ t.normInt = 8 ∨ t.normInt = 14 ∨ t.normInt = 16 := by
  have hall : smallTraces.all (fun z ↦
      decide (z.normInt = 2 ∨ z.normInt = 8 ∨ z.normInt = 14 ∨ z.normInt = 16)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall t ht)

/-! ### The 4 sorted trace-norm buckets (376 entries total) -/

/-! ### Soundness, sortedness, and completeness of the 376-element pool -/

private def checkCPt (c : Cval) (p : CPt) (e : ℤ) : Bool :=
  let er := max (p.re - c.re.lo) (c.re.hi - p.re)
  let ei := max (p.im - c.im.lo) (c.im.hi - p.im)
  decide (er * er + ei * ei ≤ e * e)

private def checkPoolEntry (tn : ℤ) (e : PoolEntry) : Bool :=
  let mv := mvR0Lit e.x
  decide (r0Norm e.x = 1) && decide (chi4 e.x = 1) && decide (e.x ≠ r0One) &&
  decide ((r0Tr e.x).normInt = tn) && decide (0 ≤ e.err) &&
  checkCPt mv.m00 e.m.m00 e.err && checkCPt mv.m01 e.m.m01 e.err &&
  checkCPt mv.m10 e.m.m10 e.err && checkCPt mv.m11 e.m.m11 e.err &&
  decide (0 ≤ e.n00) && decide (e.n00 ≤ mv.m00.normSq.lo) &&
  decide (0 ≤ e.n01) && decide (e.n01 ≤ mv.m01.normSq.lo) &&
  decide (0 ≤ e.n10) && decide (e.n10 ≤ mv.m10.normSq.lo) &&
  decide (0 ≤ e.n11) && decide (e.n11 ≤ mv.m11.normSq.lo) &&
  decide (e.fLo ≤ e.n00 + e.n01 + e.n10 + e.n11)

private lemma poolEntry_sound_of_check {tn : ℤ} {e : PoolEntry}
    (h : checkPoolEntry tn e = true) : e.Sound tn := by
  unfold checkPoolEntry checkCPt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hC⟩, hne⟩, htn⟩, herr⟩,
    hc00⟩, hc01⟩, hc10⟩, hc11⟩,
    hn00_0⟩, hn00⟩, hn01_0⟩, hn01⟩, hn10_0⟩, hn10⟩, hn11_0⟩, hn11⟩, hfLo⟩
  have hmv := mem_mvR0Lit e.x
  have hSpos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
  have hsq : ∀ {c : Cval} {n : ℤ} {z : ℂ}, c.Mem z → n ≤ c.normSq.lo →
      (n : ℝ) / (S : ℝ) ≤ ‖z‖ ^ 2 := by
    intro c n z hz hn
    have hnsq := Cval.mem_normSq hz
    have hnr : (n : ℝ) ≤ (c.normSq.lo : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀' hSpos).mpr (le_trans hnr hnsq.1)
  have h00 := hsq hmv.1 hn00
  have h01 := hsq hmv.2.1 hn01
  have h10 := hsq hmv.2.2.1 hn10
  have h11 := hsq hmv.2.2.2 hn11
  refine ⟨hN, hC, hne, htn, herr,
    ⟨cpt_mem_of_cval hmv.1 herr (by simpa [sq] using hc00),
     cpt_mem_of_cval hmv.2.1 herr (by simpa [sq] using hc01),
     cpt_mem_of_cval hmv.2.2.1 herr (by simpa [sq] using hc10),
     cpt_mem_of_cval hmv.2.2.2 herr (by simpa [sq] using hc11)⟩,
    hn00_0, h00, hn01_0, h01, hn10_0, h10, hn11_0, h11, ?_⟩
  have hflr : (e.fLo : ℝ) ≤ (e.n00 : ℝ) + (e.n01 : ℝ) + (e.n10 : ℝ) + (e.n11 : ℝ) := by
    exact_mod_cast hfLo
  have hsum : (e.fLo : ℝ) / (S : ℝ) ≤
      (e.n00 : ℝ) / (S : ℝ) + (e.n01 : ℝ) / (S : ℝ) +
      (e.n10 : ℝ) / (S : ℝ) + (e.n11 : ℝ) / (S : ℝ) := by
    have : ((e.n00 : ℝ) + (e.n01 : ℝ) + (e.n10 : ℝ) + (e.n11 : ℝ)) / (S : ℝ) =
        (e.n00 : ℝ) / (S : ℝ) + (e.n01 : ℝ) / (S : ℝ) +
        (e.n10 : ℝ) / (S : ℝ) + (e.n11 : ℝ) / (S : ℝ) := by ring
    rw [← this]
    exact div_le_div_of_nonneg_right hflr hSpos.le
  unfold sl2FrobSq
  linarith

private lemma check_poolT2 : poolT2.all (checkPoolEntry 2) = true := by decide
private lemma check_poolT8 : poolT8.all (checkPoolEntry 8) = true := by decide
private lemma check_poolT14 : poolT14.all (checkPoolEntry 14) = true := by decide
private lemma check_poolT16 : poolT16.all (checkPoolEntry 16) = true := by decide

lemma poolT2_sound : ∀ e ∈ poolT2, e.Sound 2 := fun e he ↦
  poolEntry_sound_of_check (List.all_eq_true.mp check_poolT2 e he)

lemma poolT8_sound : ∀ e ∈ poolT8, e.Sound 8 := fun e he ↦
  poolEntry_sound_of_check (List.all_eq_true.mp check_poolT8 e he)

lemma poolT14_sound : ∀ e ∈ poolT14, e.Sound 14 := fun e he ↦
  poolEntry_sound_of_check (List.all_eq_true.mp check_poolT14 e he)

lemma poolT16_sound : ∀ e ∈ poolT16, e.Sound 16 := fun e he ↦
  poolEntry_sound_of_check (List.all_eq_true.mp check_poolT16 e he)

private def checkSorted : List PoolEntry → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.fLo ≤ b.fLo) && checkSorted (b :: rest)

private lemma pairwise_of_checkSorted : ∀ {l : List PoolEntry},
    checkSorted l = true → l.Pairwise (fun a b ↦ a.fLo ≤ b.fLo)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold checkSorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_checkSorted h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact h.1
    · exact le_trans h.1 ((List.pairwise_cons.mp ih).1 c hrest)

lemma poolT2_sorted : poolT2.Pairwise (fun a b ↦ a.fLo ≤ b.fLo) :=
  pairwise_of_checkSorted (by decide)

lemma poolT8_sorted : poolT8.Pairwise (fun a b ↦ a.fLo ≤ b.fLo) :=
  pairwise_of_checkSorted (by decide)

lemma poolT14_sorted : poolT14.Pairwise (fun a b ↦ a.fLo ≤ b.fLo) :=
  pairwise_of_checkSorted (by decide)

lemma poolT16_sorted : poolT16.Pairwise (fun a b ↦ a.fLo ≤ b.fLo) :=
  pairwise_of_checkSorted (by decide)

/-- Frobenius lower bound at scale `S` from `mvR0Lit X`. -/
private def mvFrobLo (X : R0) : ℤ :=
  let mv := mvR0Lit X
  mv.m00.normSq.lo + mv.m01.normSq.lo + mv.m10.normSq.lo + mv.m11.normSq.lo

private lemma mvFrobLo_le (X : R0) :
    (mvFrobLo X : ℝ) / (S : ℝ) ≤ sl2FrobSq (r0ToMat X) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
  have hmv := mem_mvR0Lit X
  have h00 := (Cval.mem_normSq hmv.1).1
  have h01 := (Cval.mem_normSq hmv.2.1).1
  have h10 := (Cval.mem_normSq hmv.2.2.1).1
  have h11 := (Cval.mem_normSq hmv.2.2.2).1
  rw [div_le_iff₀' hSpos]
  unfold mvFrobLo sl2FrobSq
  simp only [Int.cast_add]
  linarith

private def poolT2Xs : List R0 := poolT2.map PoolEntry.x
private def poolT8Xs : List R0 := poolT8.map PoolEntry.x
private def poolT14Xs : List R0 := poolT14.map PoolEntry.x
private def poolT16Xs : List R0 := poolT16.map PoolEntry.x

private def checkEnumElem (X : R0) : Bool :=
  let tn := (r0Tr X).normInt
  let inBkt :=
    if tn = 2 then poolT2Xs.elem X
    else if tn = 8 then poolT8Xs.elem X
    else if tn = 14 then poolT14Xs.elem X
    else if tn = 16 then poolT16Xs.elem X
    else false
  inBkt || decide (mvFrobLo X > 95000000)

/-- Single-`c3` slice of `enumQ7ByBound 95000 smallTraces`. -/
private def enumStep95 (c3 : ZW) : List R0 :=
  let c3n := c3.normInt.toNat
  if 5656 * c3n > 95000 then []
  else
    let sCap := (95000 - 5656 * c3n) / 1000
    (zwDisk sCap).flatMap fun s ↦
      let d1 := s - ZW.omegaBar * c3
      if d1.u % 2 ≠ 0 ∨ d1.v % 2 ≠ 0 then []
      else
        let c1 : ZW := ⟨d1.u / 2, d1.v / 2⟩
        let fOffLo := 5656 * c3n + 1000 * s.normInt.toNat
        if 95000 < fOffLo then []
        else
          let rem : ℕ := 95000 - fOffLo
          let P := diagProdZW c1 c3
          if rem * rem < 4000000 * P.normInt.toNat then []
          else
            smallTraces.flatMap fun t ↦
              if (rem : ℤ) * 2 < (t.normInt * 1000) then []
              else
                let rhs := ⟨-5, -1⟩ * (t * t - ⟨4, 0⟩ * P)
                (zwSqrts rhs).filterMap fun D ↦
                  let num2 := D - ⟨1, -3⟩ * c1 - ⟨-6, 2⟩ * c3
                  match zwDivExact num2 ⟨-5, -1⟩ with
                  | none => none
                  | some c2 =>
                    let num0 := t - ZW.omegaBar * c1 - ZW.omegaBar * c2 + ⟨0, 2⟩ * c3
                    if num0.u % 2 = 0 ∧ num0.v % 2 = 0 then
                      let X : R0 := ⟨⟨num0.u / 2, num0.v / 2⟩, c1, c2, c3⟩
                      if decide (chi4 X = 1) && decide (r0Norm X = 1) then some X else none
                    else none

private def c3Chunk0 : List ZW := [⟨-1, -1⟩]
private def c3Chunk1 : List ZW := [⟨0, -1⟩]
private def c3Chunk2 : List ZW := [⟨1, -1⟩]
private def c3Chunk3 : List ZW := [⟨2, -1⟩]
private def c3Chunk4 : List ZW := [⟨-2, 0⟩]
private def c3Chunk5 : List ZW := [⟨-1, 0⟩]
private def c3Chunk6 : List ZW := [⟨0, 0⟩]
private def c3Chunk7 : List ZW := [⟨1, 0⟩]
private def c3Chunk8 : List ZW := [⟨2, 0⟩]
private def c3Chunk9 : List ZW := [⟨-2, 1⟩]
private def c3Chunk10 : List ZW := [⟨-1, 1⟩]
private def c3Chunk11 : List ZW := [⟨0, 1⟩]
private def c3Chunk12 : List ZW := [⟨1, 1⟩]
private def c3Chunk13 : List ZW := [⟨1, -3⟩, ⟨4, -2⟩, ⟨4, 0⟩, ⟨-1, 2⟩]
private def c3Chunk14 : List ZW := [⟨2, -3⟩, ⟨-3, -1⟩, ⟨-4, 1⟩, ⟨0, 2⟩]
private def c3Chunk15 : List ZW := [⟨-2, -2⟩, ⟨-2, -1⟩, ⟨-3, 1⟩, ⟨1, 2⟩]
private def c3Chunk16 : List ZW := [⟨-1, -2⟩, ⟨3, -1⟩, ⟨2, 1⟩, ⟨2, 2⟩]
private def c3Chunk17 : List ZW := [⟨0, -2⟩, ⟨4, -1⟩, ⟨3, 1⟩, ⟨-2, 3⟩]
private def c3Chunk18 : List ZW := [⟨1, -2⟩, ⟨-4, 0⟩, ⟨-4, 2⟩, ⟨-1, 3⟩]
private def c3Chunk19 : List ZW := [⟨2, -2⟩, ⟨-3, 0⟩, ⟨-3, 2⟩]
private def c3Chunk20 : List ZW := [⟨3, -2⟩, ⟨3, 0⟩, ⟨-2, 2⟩]

private def c3Chunks : List (List ZW) := [
  c3Chunk0, c3Chunk1, c3Chunk2, c3Chunk3, c3Chunk4, c3Chunk5, c3Chunk6,
  c3Chunk7, c3Chunk8, c3Chunk9, c3Chunk10, c3Chunk11, c3Chunk12, c3Chunk13,
  c3Chunk14, c3Chunk15, c3Chunk16, c3Chunk17, c3Chunk18, c3Chunk19, c3Chunk20]

private lemma zwDisk16_subset_chunks :
    (zwDisk (95000 / 5656)).all (fun c3 ↦ c3Chunks.any (fun ch ↦ ch.elem c3)) = true := by
  decide

private lemma enum95_chunk0_ok :
    c3Chunk0.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk1_ok :
    c3Chunk1.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk2_ok :
    c3Chunk2.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk3_ok :
    c3Chunk3.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk4_ok :
    c3Chunk4.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk5_ok :
    c3Chunk5.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk6_ok :
    c3Chunk6.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk7_ok :
    c3Chunk7.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk8_ok :
    c3Chunk8.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk9_ok :
    c3Chunk9.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk10_ok :
    c3Chunk10.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk11_ok :
    c3Chunk11.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk12_ok :
    c3Chunk12.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk13_ok :
    c3Chunk13.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk14_ok :
    c3Chunk14.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk15_ok :
    c3Chunk15.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk16_ok :
    c3Chunk16.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk17_ok :
    c3Chunk17.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk18_ok :
    c3Chunk18.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk19_ok :
    c3Chunk19.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide
private lemma enum95_chunk20_ok :
    c3Chunk20.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by decide

private lemma enum95_chunks_ok :
    ∀ ch ∈ c3Chunks, ch.all (fun c3 ↦ (enumStep95 c3).all checkEnumElem) = true := by
  intro ch hch
  simp only [c3Chunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enum95_chunk0_ok
  · exact enum95_chunk1_ok
  · exact enum95_chunk2_ok
  · exact enum95_chunk3_ok
  · exact enum95_chunk4_ok
  · exact enum95_chunk5_ok
  · exact enum95_chunk6_ok
  · exact enum95_chunk7_ok
  · exact enum95_chunk8_ok
  · exact enum95_chunk9_ok
  · exact enum95_chunk10_ok
  · exact enum95_chunk11_ok
  · exact enum95_chunk12_ok
  · exact enum95_chunk13_ok
  · exact enum95_chunk14_ok
  · exact enum95_chunk15_ok
  · exact enum95_chunk16_ok
  · exact enum95_chunk17_ok
  · exact enum95_chunk18_ok
  · exact enum95_chunk19_ok
  · exact enum95_chunk20_ok

private lemma enum95_all_ok :
    (enumQ7ByBound 95000 smallTraces).all checkEnumElem = true := by
  refine List.all_eq_true.mpr fun X hX ↦ ?_
  have hflat : enumQ7ByBound 95000 smallTraces = (zwDisk (95000 / 5656)).flatMap enumStep95 := rfl
  rw [hflat] at hX
  obtain ⟨c3, hc3, hXc3⟩ := List.mem_flatMap.mp hX
  have hany := List.all_eq_true.mp zwDisk16_subset_chunks c3 hc3
  obtain ⟨ch, hch, hc3ch⟩ := List.any_eq_true.mp hany
  have hok := enum95_chunks_ok ch hch
  exact List.all_eq_true.mp (List.all_eq_true.mp hok c3 (List.mem_of_elem_eq_true hc3ch)) X hXc3

/-- **Pool completeness**: every nontrivial `X ∈ q7Group` with `(r0Tr X).normInt ≤ 17` and
`sl2FrobSq (r0ToMat X) ≤ 95` appears in its exact trace-norm bucket. -/
theorem mem_poolBucket_of_bounds {X : R0}
    (hN : r0Norm X = 1) (hC : chi4 X = 1) (hne : X ≠ r0One)
    (hT : (r0Tr X).normInt ≤ 17) (hF : sl2FrobSq (r0ToMat X) ≤ 95) :
    ∃ e ∈ (if (r0Tr X).normInt = 2 then poolT2
           else if (r0Tr X).normInt = 8 then poolT8
           else if (r0Tr X).normInt = 14 then poolT14
           else poolT16), e.x = X := by
  have htr_mem := mem_smallTraces hN hC hne hT
  have hX_enum : X ∈ enumQ7ByBound 95000 smallTraces :=
    mem_enumQ7ByBound hN hC htr_mem (by norm_num; linarith)
  have hchk := List.all_eq_true.mp enum95_all_ok X hX_enum
  unfold checkEnumElem at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hnot_gt : ¬ (mvFrobLo X > 95000000) := by
    intro hgt
    have hle := mvFrobLo_le X
    have hgt_r : (95 : ℝ) < (mvFrobLo X : ℝ) / (S : ℝ) := by
      unfold S
      have : (95000000 : ℝ) < (mvFrobLo X : ℝ) := by exact_mod_cast hgt
      linarith
    linarith
  have hin : (if (r0Tr X).normInt = 2 then poolT2Xs.elem X
              else if (r0Tr X).normInt = 8 then poolT8Xs.elem X
              else if (r0Tr X).normInt = 14 then poolT14Xs.elem X
              else if (r0Tr X).normInt = 16 then poolT16Xs.elem X
              else false) = true := hchk.resolve_right hnot_gt
  rcases smallTraces_normInt htr_mem with h2 | h8 | h14 | h16
  · simp only [h2, ↓reduceIte] at hin ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_elem_eq_true hin)
    exact ⟨e, he, rfl⟩
  · simp only [h8, show (8 : ℤ) ≠ 2 by decide, ↓reduceIte] at hin ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_elem_eq_true hin)
    exact ⟨e, he, rfl⟩
  · simp only [h14, show (14 : ℤ) ≠ 2 by decide, show (14 : ℤ) ≠ 8 by decide, ↓reduceIte] at hin ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_elem_eq_true hin)
    exact ⟨e, he, rfl⟩
  · simp only [h16, show (16 : ℤ) ≠ 2 by decide, show (16 : ℤ) ≠ 8 by decide,
      show (16 : ℤ) ≠ 14 by decide, ↓reduceIte] at hin ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_elem_eq_true hin)
    exact ⟨e, he, rfl⟩

end Depth1.CoverPool
end
