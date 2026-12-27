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
# Symmetry reduction at `g = C` to the 4D Weierstrass root box

This module proves `Depth1.ReduceC.reduce_bad_at_C`: to close every bad triple `(p, q)` at `g = gC`
at depth `2` from `{1, gC}` in `q7Group`, it suffices to close every `ReducedBad w r s` inside the
4D scaled-integer box
`rootBox = [-1, 1] × [-1, 1] × [0, 1.38] × [-1, 1]`.

The reduction uses zero trigonometry:
1. Nonzero coordinates `p₁, p₂, q₁, q₂ ≠ 0` and scalar invariance normalize to
   `p = (1, t)`, `q = (w / t, 1)`.
2. Swapping `(p, q)` preserves `{1, gC}` and sends `w ↦ 1 / w`, giving `‖w‖ ≤ 1`.
3. Integer powers of the diagonal normalizer `S₁ = 1 - C` (`d₁ / d₀ = -μ`, `‖μ‖ = ‖λ‖⁻¹`) place
   `‖t‖² ∈ [‖w‖, ‖w‖ · ‖λ‖²]`.
4. Combining the antidiagonal normalizer `S₂ = 1 + ω̄ A - C` (`S₂ C S₂⁻¹ = C⁻¹`), right-shift by
   `gC`, swap `(p, q)`, and `S₁` preserves `w` and sends `t ↦ -λ w / t`, folding
   `‖t‖²` into `[‖w‖, ‖w‖ · ‖λ‖]`.
5. The diagonal normalizer `S₀ = 1 - ω C` (`d₁ / d₀ = -1`) flips `t ↦ -t`, giving `0 ≤ t.re`.
6. The rational Weierstrass parameter `s = t.im / (‖t‖ + t.re) ∈ [-1, 1]` satisfies
   `t = ‖t‖ · weierU s` algebraically.
-/

@[expose] public section

namespace Depth1.ReduceC

open Complex Matrix Finset UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Enum
  Depth1.Orbit Depth1.CoverPool Depth1.CoverArith Depth1.CoverCheck
open Depth1.Approx (S)

/-- Root 4D box `[-1, 1] × [-1, 1] × [0, 1.38] × [-1, 1]` at scale `S = 10^6`. -/
def rootBox : Box4 := ⟨-S, S, -S, S, 0, 1380000, -S, S⟩

/-! ### Invariance of `PeakClosedDepth` under scalar scaling, swap, and right-shift -/

/-- Scalar invariance of `PeakClosedDepth` under `(p, q) ↦ (α • p, β • q)` for `α, β ≠ 0`. -/
lemma peakClosedDepth_of_smul [DecidableEq q7Group] {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {p q : ℂ × ℂ} {k : ℕ} {S T : Finset q7Group}
    (h : PeakClosedDepth (sl2Pairing q7Group) (α * p.1, α * p.2) (β * q.1, β * q.2) k S T) :
    PeakClosedDepth (sl2Pairing q7Group) p q k S T := by
  have hab : 0 < ‖α * β‖ := norm_pos_iff.mpr (mul_ne_zero hα hβ)
  have hw : ∀ (a b : q7Group),
      ‖sl2Wedge (sl2Act a.1 (α * p.1, α * p.2)) (sl2Act b.1 (β * q.1, β * q.2))‖ =
        ‖α * β‖ * ‖sl2Wedge (sl2Act a.1 p) (sl2Act b.1 q)‖ := by
    intro a b
    rw [sl2Act_smul, sl2Act_smul, sl2Wedge_smul, norm_mul]
  have hw0 : ‖sl2Wedge (α * p.1, α * p.2) (β * q.1, β * q.2)‖ =
      ‖α * β‖ * ‖sl2Wedge p q‖ := by
    rw [sl2Wedge_smul, norm_mul]
  induction h with
  | prune x y hx hy hgt =>
    refine PeakClosedDepth.prune x y hx hy ?_
    dsimp only [sl2Pairing] at hgt ⊢
    rw [hw x y, hw0] at hgt
    exact lt_of_mul_lt_mul_left hgt hab.le
  | branch x y hx hy _ ih =>
    refine PeakClosedDepth.branch x y hx hy fun g hg ht hs ↦ ?_
    refine ih g hg (fun t ht' ↦ ?_) (fun s hs' ↦ ?_)
    · dsimp only [sl2Pairing] at ht ⊢
      rw [hw (g * x) t, hw0]
      exact mul_le_mul_of_nonneg_left (ht t ht') hab.le
    · dsimp only [sl2Pairing] at hs ⊢
      rw [hw s (g * y), hw0]
      exact mul_le_mul_of_nonneg_left (hs s hs') hab.le

/-- Swap invariance of `PeakClosedDepth`: swapping `(p, q)` swaps `(S, T)`. -/
lemma peakClosedDepth_of_swap [DecidableEq q7Group] {p q : ℂ × ℂ} {k : ℕ} {S T : Finset q7Group}
    (h : PeakClosedDepth (sl2Pairing q7Group) q p k T S) :
    PeakClosedDepth (sl2Pairing q7Group) p q k S T := by
  have hsw : ∀ u v : ℂ × ℂ, ‖sl2Wedge u v‖ = ‖sl2Wedge v u‖ := fun u v ↦ by
    rw [sl2Wedge_swap, norm_neg]
  induction h with
  | prune y x hy hx hgt =>
    refine PeakClosedDepth.prune x y hx hy ?_
    dsimp only [sl2Pairing] at hgt ⊢
    rwa [hsw (sl2Act y.1 q) (sl2Act x.1 p), hsw q p] at hgt
  | branch y x hy hx _ ih =>
    refine PeakClosedDepth.branch x y hx hy fun g hg ht hs ↦ ?_
    refine ih g hg (fun s hs' ↦ ?_) (fun t ht' ↦ ?_)
    · dsimp only [sl2Pairing] at hs ⊢
      rw [hsw (sl2Act (g * y).1 q) (sl2Act s.1 p), hsw q p]
      exact hs s hs'
    · dsimp only [sl2Pairing] at ht ⊢
      rw [hsw (sl2Act t.1 q) (sl2Act (g * x).1 p), hsw q p]
      exact ht t ht'

/-- Right-shift invariance of `PeakClosedDepth` by `h : q7Group`: replaces `(p, q)` by
`(h p, h q)` and shifts `(S, T)` on the right by `h⁻¹`. -/
lemma peakClosedDepth_of_right_shift [DecidableEq q7Group] (h : q7Group)
    {p q : ℂ × ℂ} {k : ℕ} {S' T' : Finset q7Group}
    (hc : PeakClosedDepth (sl2Pairing q7Group) (sl2Act h.1 p) (sl2Act h.1 q) k S' T') :
    ∀ {S T : Finset q7Group}, S' = S.image (· * h⁻¹) → T' = T.image (· * h⁻¹) →
      PeakClosedDepth (sl2Pairing q7Group) p q k S T := by
  have hact : ∀ (a : q7Group) (v : ℂ × ℂ), sl2Act (a * h⁻¹).1 (sl2Act h.1 v) = sl2Act a.1 v := by
    intro a v
    rw [← sl2Act_mul]
    have hmul : (a * h⁻¹).1 * h.1 = a.1 := by
      change (a * h⁻¹ * h).1 = a.1; group
    rw [hmul]
  have hw0 : sl2Wedge (sl2Act h.1 p) (sl2Act h.1 q) = sl2Wedge p q := sl2Wedge_inv h.1 p q
  induction hc with
  | prune x' y' hx' hy' hgt =>
    intro S T hS hT; subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    refine PeakClosedDepth.prune x y hx hy ?_
    dsimp only [sl2Pairing] at hgt ⊢
    rwa [hact x p, hact y q, hw0] at hgt
  | branch x' y' hx' hy' _ ih =>
    intro S T hS hT; subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    refine PeakClosedDepth.branch x y hx hy fun g hg ht hs ↦ ?_
    refine ih g hg (fun t' ht' ↦ ?_) (fun s' hs' ↦ ?_) ?_ ?_
    · obtain ⟨t, htm, rfl⟩ := mem_image.mp ht'
      dsimp only [sl2Pairing] at ht ⊢
      have hmul : g * (x * h⁻¹) = (g * x) * h⁻¹ := by group
      rw [hmul, hact (g * x) p, hact t q, hw0]
      exact ht t htm
    · obtain ⟨s, hsm, rfl⟩ := mem_image.mp hs'
      dsimp only [sl2Pairing] at hs ⊢
      have hmul : g * (y * h⁻¹) = (g * y) * h⁻¹ := by group
      rw [hmul, hact s p, hact (g * y) q, hw0]
      exact hs s hsm
    · rw [image_insert]; congr 1; group
    · rw [image_insert]; congr 1; group

/-- `IsBadTriple` invariance under scalar scaling. -/
lemma isBadTriple_of_smul {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {g : q7Group} {p q : ℂ × ℂ}
    (h : IsBadTriple (sl2Pairing q7Group) g p q) :
    IsBadTriple (sl2Pairing q7Group) g (α * p.1, α * p.2) (β * q.1, β * q.2) := by
  have hab : α * β ≠ 0 := mul_ne_zero hα hβ
  have hab_pos : 0 < ‖α * β‖ := norm_pos_iff.mpr hab
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · dsimp only [sl2Pairing] at h ⊢
    rw [sl2Wedge_smul]; exact mul_ne_zero hab h.2.1
  · dsimp only [sl2Pairing] at h ⊢
    rw [sl2Act_smul, sl2Act_smul, sl2Wedge_smul, sl2Wedge_smul]
    intro heq; exact h.2.2.1 (mul_left_cancel₀ hab heq)
  · have h1 := h.2.2.2.1; dsimp only [sl2Pairing] at h1 ⊢
    rw [sl2Act_smul, sl2Wedge_smul, sl2Wedge_smul, norm_mul (α * β), norm_mul (α * β)]
    exact mul_le_mul_of_nonneg_left h1 hab_pos.le
  · have h2 := h.2.2.2.2; dsimp only [sl2Pairing] at h2 ⊢
    rw [sl2Act_smul, sl2Wedge_smul, sl2Wedge_smul, norm_mul (α * β), norm_mul (α * β)]
    exact mul_le_mul_of_nonneg_left h2 hab_pos.le

/-- `IsBadTriple` invariance under swapping `(p, q)`. -/
lemma isBadTriple_of_swap {g : q7Group} {p q : ℂ × ℂ}
    (h : IsBadTriple (sl2Pairing q7Group) g p q) :
    IsBadTriple (sl2Pairing q7Group) g q p := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · have h0 := h.2.1; dsimp only [sl2Pairing] at h0 ⊢
    rw [sl2Wedge_swap]; exact neg_ne_zero.mpr h0
  · have h0 := h.2.2.1; dsimp only [sl2Pairing] at h0 ⊢
    rw [sl2Wedge_swap p (sl2Act g.1 q), sl2Wedge_swap (sl2Act g.1 p) q]
    intro heq
    exact h0 (neg_inj.mp heq).symm
  · have h0 := h.2.2.2.2; dsimp only [sl2Pairing] at h0 ⊢
    rw [sl2Wedge_swap p (sl2Act g.1 q), sl2Wedge_swap p q, norm_neg, norm_neg]
    exact h0
  · have h0 := h.2.2.2.1; dsimp only [sl2Pairing] at h0 ⊢
    rw [sl2Wedge_swap (sl2Act g.1 p) q, sl2Wedge_swap p q, norm_neg, norm_neg]
    exact h0

/-- `IsBadTriple` invariance under `g ↦ g⁻¹` combined with `(p, q) ↦ (g⁻¹ p, g⁻¹ q)`. -/
lemma isBadTriple_of_inv_shift {g : q7Group} {p q : ℂ × ℂ}
    (h : IsBadTriple (sl2Pairing q7Group) g⁻¹ p q) :
    IsBadTriple (sl2Pairing q7Group) g (sl2Act g⁻¹.1 p) (sl2Act g⁻¹.1 q) := by
  have h1 : sl2Act g.1 (sl2Act g⁻¹.1 p) = p := by
    rw [← sl2Act_mul]; change sl2Act (g * g⁻¹).1 p = p; simp
  have h2 : sl2Act g.1 (sl2Act g⁻¹.1 q) = q := by
    rw [← sl2Act_mul]; change sl2Act (g * g⁻¹).1 q = q; simp
  have hw0 : sl2Wedge (sl2Act g⁻¹.1 p) (sl2Act g⁻¹.1 q) = sl2Wedge p q := sl2Wedge_inv g⁻¹.1 p q
  refine ⟨fun h1g ↦ h.1 (by simp [h1g]), ?_, ?_, ?_, ?_⟩
  · dsimp only [sl2Pairing] at h ⊢; rw [hw0]; exact h.2.1
  · dsimp only [sl2Pairing] at h ⊢
    rw [h1, h2]
    intro heq; exact h.2.2.1 heq.symm
  · dsimp only [sl2Pairing] at h ⊢
    rw [h1, hw0]; exact h.2.2.2.2
  · dsimp only [sl2Pairing] at h ⊢
    rw [h2, hw0]; exact h.2.2.2.1

/-! ### The three explicit `R₀`-normalizers `S₀`, `S₁`, `S₂` at `g = gC` -/

private def r0S0 : R0 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩
private def r0S1 : R0 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
private def r0S2 : R0 := ⟨⟨1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩

private lemma checkR0S0 : checkR0Norm r0S0 = true := by decide
private lemma checkR0S1 : checkR0Norm r0S1 = true := by decide
private lemma checkR0S2 : checkR0Norm r0S2 = true := by decide

private lemma r0S0_conj_C :
    r0Mul r0S0 (r0Mul r0C (r0Conj r0S0)) = r0Smul (r0Norm r0S0) r0C := by decide

private lemma r0S1_conj_C :
    r0Mul r0S1 (r0Mul r0C (r0Conj r0S1)) = r0Smul (r0Norm r0S1) r0C := by decide

private lemma r0S2_conj_C :
    r0Mul r0S2 (r0Mul r0C (r0Conj r0S2)) = r0Smul (r0Norm r0S2) (r0Conj r0C) := by decide

private noncomputable def sl2S0 : SL2C := normSL2 r0S0 (checkR0Norm_preservesR0 checkR0S0).1
private noncomputable def sl2S1 : SL2C := normSL2 r0S1 (checkR0Norm_preservesR0 checkR0S1).1
private noncomputable def sl2S2 : SL2C := normSL2 r0S2 (checkR0Norm_preservesR0 checkR0S2).1

private lemma sl2S0_norm : NormalizesPM sl2S0 ∧ NormalizesPM sl2S0⁻¹ :=
  ⟨normalizesPM_of_preservesR0 (checkR0Norm_preservesR0 checkR0S0).2.1,
   normalizesPM_of_preservesR0 (checkR0Norm_preservesR0 checkR0S0).2.2⟩

private lemma sl2S1_norm : NormalizesPM sl2S1 ∧ NormalizesPM sl2S1⁻¹ :=
  ⟨normalizesPM_of_preservesR0 (checkR0Norm_preservesR0 checkR0S1).2.1,
   normalizesPM_of_preservesR0 (checkR0Norm_preservesR0 checkR0S1).2.2⟩

private lemma sl2S2_norm : NormalizesPM sl2S2 ∧ NormalizesPM sl2S2⁻¹ :=
  ⟨normalizesPM_of_preservesR0 (checkR0Norm_preservesR0 checkR0S2).2.1,
   normalizesPM_of_preservesR0 (checkR0Norm_preservesR0 checkR0S2).2.2⟩

private lemma r0ToMat_r0Conj_r0C :
    r0ToMat (r0Conj r0C) = !![muC, 0; 0, lamC] := by
  have hmul : r0Mul r0C (r0Conj r0C) = r0One := by decide
  have hm : matC * r0ToMat (r0Conj r0C) = 1 := by
    have h := congrArg r0ToMat hmul
    rwa [r0ToMat_mul, r0ToMat_one, show r0ToMat r0C = matC by simp [r0ToMat, r0C]] at h
  have hinv : !![muC, 0; 0, lamC] * matC = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matC, mul_comm muC lamC, lamC_mul_muC]
  calc r0ToMat (r0Conj r0C) = 1 * r0ToMat (r0Conj r0C) := (Matrix.one_mul _).symm
    _ = (!![muC, 0; 0, lamC] * matC) * r0ToMat (r0Conj r0C) := by rw [hinv]
    _ = !![muC, 0; 0, lamC] * (matC * r0ToMat (r0Conj r0C)) := Matrix.mul_assoc _ _ _
    _ = !![muC, 0; 0, lamC] := by rw [hm, Matrix.mul_one]

private lemma sl2S0_conj_gC : conjEquiv sl2S0 sl2S0_norm.1 sl2S0_norm.2 gC = gC := by
  apply conjMap_unique sl2S0 sl2S0_norm.1
  left
  apply Subtype.ext
  have hmc : gC.1.1 = r0ToMat r0C := by simp [gC, q7ElemOfR0, r0ToSL2]
  have hnz : zwToC (r0Norm r0S0) ≠ 0 := by
    have h := (checkR0Norm_preservesR0 checkR0S0).1
    exact fun h0 ↦ h (zwToC_injective (h0.trans (map_zero zwToC).symm))
  change sl2S0.1 * gC.1.1 * sl2S0⁻¹.1 = gC.1.1
  rw [hmc, sl2S0, normSL2_conj_mat, Matrix.mul_assoc, ← r0ToMat_mul, ← r0ToMat_mul,
    r0S0_conj_C, r0ToMat_smul, smul_smul, inv_mul_cancel₀ hnz, one_smul]

private lemma sl2S1_conj_gC : conjEquiv sl2S1 sl2S1_norm.1 sl2S1_norm.2 gC = gC := by
  apply conjMap_unique sl2S1 sl2S1_norm.1
  left
  apply Subtype.ext
  have hmc : gC.1.1 = r0ToMat r0C := by simp [gC, q7ElemOfR0, r0ToSL2]
  have hnz : zwToC (r0Norm r0S1) ≠ 0 := by
    have h := (checkR0Norm_preservesR0 checkR0S1).1
    exact fun h0 ↦ h (zwToC_injective (h0.trans (map_zero zwToC).symm))
  change sl2S1.1 * gC.1.1 * sl2S1⁻¹.1 = gC.1.1
  rw [hmc, sl2S1, normSL2_conj_mat, Matrix.mul_assoc, ← r0ToMat_mul, ← r0ToMat_mul,
    r0S1_conj_C, r0ToMat_smul, smul_smul, inv_mul_cancel₀ hnz, one_smul]

private lemma sl2S2_conj_gC : conjEquiv sl2S2 sl2S2_norm.1 sl2S2_norm.2 gC = gC⁻¹ := by
  apply conjMap_unique sl2S2 sl2S2_norm.1
  left
  apply Subtype.ext
  have hmc : gC.1.1 = r0ToMat r0C := by simp [gC, q7ElemOfR0, r0ToSL2]
  have hmci : gC⁻¹.1.1 = r0ToMat (r0Conj r0C) := by
    have h1 := sl2_inv_coe gC.1
    change (gC.1)⁻¹.1 = _ at h1
    have hc : gC.1.1 = matC := by simp [gC, q7ElemOfR0, r0ToSL2, r0ToMat, r0C]
    change (gC.1)⁻¹.1 = _
    rw [h1, hc, r0ToMat_r0Conj_r0C]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
  have hnz : zwToC (r0Norm r0S2) ≠ 0 := by
    have h := (checkR0Norm_preservesR0 checkR0S2).1
    exact fun h0 ↦ h (zwToC_injective (h0.trans (map_zero zwToC).symm))
  change sl2S2.1 * gC.1.1 * sl2S2⁻¹.1 = gC⁻¹.1.1
  rw [hmc, hmci, sl2S2, normSL2_conj_mat, Matrix.mul_assoc, ← r0ToMat_mul, ← r0ToMat_mul,
    r0S2_conj_C, r0ToMat_smul, smul_smul, inv_mul_cancel₀ hnz, one_smul]

/-- Explicit matrix entries of `r0ToMat r0S0`: diagonal `(1 - ω λ, 1 - ω μ)` with ratio `-1`. -/
private lemma r0S0_entries :
    r0ToMat r0S0 = !![1 - wC * lamC, 0; 0, -(1 - wC * lamC)] := by
  have hsum : (1 - wC * lamC) + (1 - wC * muC) = 0 := by
    have h1 : wC * wbC = 2 := by
      have : (ZW.omega * ZW.omegaBar : ZW) = ⟨2, 0⟩ := by decide
      have h2 := congrArg zwToC this
      rw [map_mul, zwToC_omega, zwToC_omegaBar] at h2
      simpa [zwToC] using h2
    calc (1 - wC * lamC) + (1 - wC * muC)
        = 2 - wC * (lamC + muC) := by ring
      _ = 2 - wC * wbC := by rw [lamC_add_muC]
      _ = 0 := by rw [h1]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [r0ToMat, r0S0, matC, zwToC]; ring
  · simp [r0ToMat, r0S0, matC, zwToC]
  · simp [r0ToMat, r0S0, matC, zwToC]
  · simp [r0ToMat, r0S0, matC, zwToC]; linear_combination hsum

/-- Explicit matrix entries of `r0ToMat r0S1`: diagonal `(1 - λ, 1 - μ)` with
`1 - μ = -μ (1 - λ)`. -/
private lemma r0S1_entries :
    r0ToMat r0S1 = !![1 - lamC, 0; 0, -muC * (1 - lamC)] := by
  have h11 : 1 - muC = -muC * (1 - lamC) := by
    calc 1 - muC = lamC * muC - muC := by rw [lamC_mul_muC]
      _ = -muC * (1 - lamC) := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r0ToMat, r0S1, matC, zwToC, ← h11] <;> ring

/-- Explicit matrix entries of `r0ToMat r0S2`: antidiagonal `!![0, ω̄ c₀; ω̄ c₀, 0]`. -/
private lemma r0S2_entries :
    r0ToMat r0S2 = !![0, wbC * c0C; wbC * c0C, 0] := by
  have hcomm : r0Mul r0S2 r0C = r0Mul (r0Conj r0C) r0S2 := by decide
  have hm := congrArg r0ToMat hcomm
  rw [r0ToMat_mul, r0ToMat_mul, show r0ToMat r0C = matC by simp [r0ToMat, r0C],
    r0ToMat_r0Conj_r0C] at hm
  have hne : lamC - muC ≠ 0 := by rw [lamC_sub_muC]; exact w0_ne_zero
  have h00 : r0ToMat r0S2 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matC, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero] at h
    have hz : r0ToMat r0S2 0 0 * (lamC - muC) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hz).resolve_right hne
  have h11 : r0ToMat r0S2 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matC, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, zero_add] at h
    have hz : r0ToMat r0S2 1 1 * (lamC - muC) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hz).resolve_right hne
  have h1m : (1 : ℂ) + -wC = wbC := by
    apply Complex.ext <;> simp [wC, wbC]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · simp [r0ToMat, r0S2, matA, matC, zwToC, h1m]
  · simp [r0ToMat, r0S2, matA, matC, zwToC, h1m]
  · exact h11

/-! ### Action of the three normalizers on `(1, t), (w / t, 1)` -/

/-- Applying `sl2S0` preserves `gC` and flips `t ↦ -t` (preserving `w`). -/
private lemma step_S0 [DecidableEq q7Group] {w t : ℂ} (ht : t ≠ 0)
    (hbad : IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1))
    (hc : IsBadTriple (sl2Pairing q7Group) gC (1, -t) (w / (-t), 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, -t) (w / (-t), 1) 2 {1, gC} {1, gC}) :
    PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
  set s := Classical.choose (exists_csqrt (zwToC (r0Norm r0S0)))
  have hs : s ^ 2 = zwToC (r0Norm r0S0) :=
    Classical.choose_spec (exists_csqrt (zwToC (r0Norm r0S0)))
  have hnz : zwToC (r0Norm r0S0) ≠ 0 := by
    have h := (checkR0Norm_preservesR0 checkR0S0).1
    exact fun h0 ↦ h (zwToC_injective (h0.trans (map_zero zwToC).symm))
  have hs0 : s ≠ 0 := fun h0 ↦ hnz (by rw [← hs, h0, zero_pow (by norm_num)])
  set d := s⁻¹ * (1 - wC * lamC)
  have hd0 : d ≠ 0 := by
    intro h0
    have hdet := sl2_det sl2S0
    change sl2S0.1 0 0 * sl2S0.1 1 1 - sl2S0.1 0 1 * sl2S0.1 1 0 = 1 at hdet
    have h00 : sl2S0.1 0 0 = d := by
      change (s⁻¹ • r0ToMat r0S0) 0 0 = d; rw [r0S0_entries]; simp [d]
    have h01 : sl2S0.1 0 1 = 0 := by
      change (s⁻¹ • r0ToMat r0S0) 0 1 = 0; rw [r0S0_entries]; simp
    rw [h00, h01, h0] at hdet; norm_num at hdet
  have hp : sl2Act sl2S0 (1, t) = (d * 1, d * (-t)) := by
    apply Prod.ext
    · change (s⁻¹ • r0ToMat r0S0) 0 0 * 1 + (s⁻¹ • r0ToMat r0S0) 0 1 * t = _
      rw [r0S0_entries]; simp [d]
    · change (s⁻¹ • r0ToMat r0S0) 1 0 * 1 + (s⁻¹ • r0ToMat r0S0) 1 1 * t = _
      rw [r0S0_entries]; simp [d]; ring
  have hq : sl2Act sl2S0 (w / t, 1) = ((-d) * (w / (-t)), (-d) * 1) := by
    apply Prod.ext
    · change (s⁻¹ • r0ToMat r0S0) 0 0 * (w / t) + (s⁻¹ • r0ToMat r0S0) 0 1 * 1 = _
      rw [r0S0_entries]; simp [d, div_neg]
    · change (s⁻¹ • r0ToMat r0S0) 1 0 * (w / t) + (s⁻¹ • r0ToMat r0S0) 1 1 * 1 = _
      rw [r0S0_entries]; simp [d]; ring
  have hbad1 : IsBadTriple (sl2Pairing q7Group) gC
      (sl2Act sl2S0 (1, t)) (sl2Act sl2S0 (w / t, 1)) := by
    rw [← sl2S0_conj_gC]
    exact isBadTriple_of_conj sl2S0 sl2S0_norm.1 sl2S0_norm.2 hbad
  rw [hp, hq] at hbad1
  have hp2 : (d⁻¹ * (d * 1), d⁻¹ * (d * -t)) = (1, -t) := by
    apply Prod.ext <;> field_simp [hd0]
  have hq2 : ((-d)⁻¹ * (-d * (w / -t)), (-d)⁻¹ * (-d * 1)) = (w / -t, 1) := by
    apply Prod.ext <;> field_simp [neg_ne_zero.mpr hd0]
  have hbad2 : IsBadTriple (sl2Pairing q7Group) gC (1, -t) (w / (-t), 1) := by
    have h := isBadTriple_of_smul (inv_ne_zero hd0) (inv_ne_zero (neg_ne_zero.mpr hd0)) hbad1
    rwa [hp2, hq2] at h
  have hc1 := hc hbad2
  have hc1' : PeakClosedDepth (sl2Pairing q7Group)
      (d⁻¹ * (d * 1), d⁻¹ * (d * -t)) ((-d)⁻¹ * (-d * (w / -t)), (-d)⁻¹ * (-d * 1))
      2 {1, gC} {1, gC} := by rwa [hp2, hq2]
  have hc2 := peakClosedDepth_of_smul (p := (d * 1, d * -t)) (q := ((-d) * (w / -t), (-d) * 1))
    (inv_ne_zero hd0) (inv_ne_zero (neg_ne_zero.mpr hd0)) hc1'
  rw [← hp, ← hq] at hc2
  have himg : ({1, gC} : Finset q7Group) =
      ({1, gC} : Finset q7Group).image (conjEquiv sl2S0 sl2S0_norm.1 sl2S0_norm.2) := by
    rw [image_insert, image_singleton, map_one, sl2S0_conj_gC]
  exact peakClosedDepth_of_conj sl2S0 sl2S0_norm.1 sl2S0_norm.2 hc2 himg himg

/-- Applying `sl2S1` (or `sl2S1⁻¹`) preserves `gC` and scales `t ↦ (-μ) * t` (or `(-λ) * t`). -/
private lemma step_S1 [DecidableEq q7Group] {w t : ℂ} (ht : t ≠ 0)
    (hbad : IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1))
    (hc : IsBadTriple (sl2Pairing q7Group) gC (1, (-muC) * t) (w / ((-muC) * t), 1) →
      PeakClosedDepth (sl2Pairing q7Group)
        (1, (-muC) * t) (w / ((-muC) * t), 1) 2 {1, gC} {1, gC}) :
    PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
  set s := Classical.choose (exists_csqrt (zwToC (r0Norm r0S1)))
  have hs : s ^ 2 = zwToC (r0Norm r0S1) :=
    Classical.choose_spec (exists_csqrt (zwToC (r0Norm r0S1)))
  have hnz : zwToC (r0Norm r0S1) ≠ 0 := by
    have h := (checkR0Norm_preservesR0 checkR0S1).1
    exact fun h0 ↦ h (zwToC_injective (h0.trans (map_zero zwToC).symm))
  have hs0 : s ≠ 0 := fun h0 ↦ hnz (by rw [← hs, h0, zero_pow (by norm_num)])
  set d := s⁻¹ * (1 - lamC)
  have hd0 : d ≠ 0 := by
    intro h0
    have hdet := sl2_det sl2S1
    change sl2S1.1 0 0 * sl2S1.1 1 1 - sl2S1.1 0 1 * sl2S1.1 1 0 = 1 at hdet
    have h00 : sl2S1.1 0 0 = d := by
      change (s⁻¹ • r0ToMat r0S1) 0 0 = d; rw [r0S1_entries]; simp [d]
    have h01 : sl2S1.1 0 1 = 0 := by
      change (s⁻¹ • r0ToMat r0S1) 0 1 = 0; rw [r0S1_entries]; simp
    rw [h00, h01, h0] at hdet; norm_num at hdet
  have hmu0 : muC ≠ 0 := by
    intro h0; have := lamC_mul_muC; rw [h0, mul_zero] at this; norm_num at this
  have hdm0 : (-muC * d) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hmu0) hd0
  have hp : sl2Act sl2S1 (1, t) = (d * 1, d * ((-muC) * t)) := by
    apply Prod.ext
    · change (s⁻¹ • r0ToMat r0S1) 0 0 * 1 + (s⁻¹ • r0ToMat r0S1) 0 1 * t = _
      rw [r0S1_entries]; simp [d]
    · change (s⁻¹ • r0ToMat r0S1) 1 0 * 1 + (s⁻¹ • r0ToMat r0S1) 1 1 * t = _
      rw [r0S1_entries]; simp [d]; ring
  have hq : sl2Act sl2S1 (w / t, 1) = ((-muC * d) * (w / ((-muC) * t)), (-muC * d) * 1) := by
    apply Prod.ext
    · change (s⁻¹ • r0ToMat r0S1) 0 0 * (w / t) + (s⁻¹ • r0ToMat r0S1) 0 1 * 1 = _
      rw [r0S1_entries]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
      dsimp only [d]; field_simp [ht, hmu0]; ring
    · change (s⁻¹ • r0ToMat r0S1) 1 0 * (w / t) + (s⁻¹ • r0ToMat r0S1) 1 1 * 1 = _
      rw [r0S1_entries]; simp [d]; ring
  have hbad1 : IsBadTriple (sl2Pairing q7Group) gC
      (sl2Act sl2S1 (1, t)) (sl2Act sl2S1 (w / t, 1)) := by
    rw [← sl2S1_conj_gC]
    exact isBadTriple_of_conj sl2S1 sl2S1_norm.1 sl2S1_norm.2 hbad
  rw [hp, hq] at hbad1
  have hp2 : (d⁻¹ * (d * 1), d⁻¹ * (d * (-muC * t))) = (1, -muC * t) := by
    apply Prod.ext <;> field_simp [hd0]
  have hq2 : ((-muC * d)⁻¹ * (-muC * d * (w / (-muC * t))), (-muC * d)⁻¹ * (-muC * d * 1)) =
      (w / (-muC * t), 1) := by apply Prod.ext <;> field_simp [hdm0]
  have hbad2 : IsBadTriple (sl2Pairing q7Group) gC (1, (-muC) * t) (w / ((-muC) * t), 1) := by
    have h := isBadTriple_of_smul (inv_ne_zero hd0) (inv_ne_zero hdm0) hbad1
    rwa [hp2, hq2] at h
  have hc1 := hc hbad2
  have hc1' : PeakClosedDepth (sl2Pairing q7Group)
      (d⁻¹ * (d * 1), d⁻¹ * (d * (-muC * t)))
      ((-muC * d)⁻¹ * (-muC * d * (w / (-muC * t))), (-muC * d)⁻¹ * (-muC * d * 1))
      2 {1, gC} {1, gC} := by rwa [hp2, hq2]
  have hc2 := peakClosedDepth_of_smul (p := (d * 1, d * (-muC * t)))
    (q := ((-muC * d) * (w / (-muC * t)), (-muC * d) * 1))
    (inv_ne_zero hd0) (inv_ne_zero hdm0) hc1'
  rw [← hp, ← hq] at hc2
  have himg : ({1, gC} : Finset q7Group) =
      ({1, gC} : Finset q7Group).image (conjEquiv sl2S1 sl2S1_norm.1 sl2S1_norm.2) := by
    rw [image_insert, image_singleton, map_one, sl2S1_conj_gC]
  exact peakClosedDepth_of_conj sl2S1 sl2S1_norm.1 sl2S1_norm.2 hc2 himg himg

/-- Inverse of `step_S1`: scales `t ↦ (-λ) * t`. -/
private lemma step_S1_inv [DecidableEq q7Group] {w t : ℂ} (ht : t ≠ 0)
    (hbad : IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1))
    (hc : IsBadTriple (sl2Pairing q7Group) gC (1, (-lamC) * t) (w / ((-lamC) * t), 1) →
      PeakClosedDepth (sl2Pairing q7Group)
        (1, (-lamC) * t) (w / ((-lamC) * t), 1) 2 {1, gC} {1, gC}) :
    PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
  have hlam0 : lamC ≠ 0 := by
    intro h0; have := lamC_mul_muC; rw [h0, zero_mul] at this; norm_num at this
  have hmu0 : muC ≠ 0 := by
    intro h0; have := lamC_mul_muC; rw [h0, mul_zero] at this; norm_num at this
  -- Conjugate by `sl2S1⁻¹` directly!
  have hconj_inv : conjEquiv sl2S1⁻¹ sl2S1_norm.2 (by simpa using sl2S1_norm.1) gC = gC := by
    have h1 := congrArg (conjEquiv sl2S1⁻¹ sl2S1_norm.2 (by simpa using sl2S1_norm.1)) sl2S1_conj_gC
    have hcancel : ∀ x : q7Group,
        conjEquiv sl2S1⁻¹ sl2S1_norm.2 (by simpa using sl2S1_norm.1)
          (conjEquiv sl2S1 sl2S1_norm.1 sl2S1_norm.2 x) = x := by
      intro x
      exact (conjEquiv sl2S1 sl2S1_norm.1 sl2S1_norm.2).symm_apply_apply x
    rw [hcancel] at h1; exact h1.symm
  set s := Classical.choose (exists_csqrt (zwToC (r0Norm r0S1)))
  set d := s⁻¹ * (1 - lamC)
  have hd0 : d ≠ 0 := by
    intro h0
    have hdet := sl2_det sl2S1
    change sl2S1.1 0 0 * sl2S1.1 1 1 - sl2S1.1 0 1 * sl2S1.1 1 0 = 1 at hdet
    have h00 : sl2S1.1 0 0 = d := by
      change (s⁻¹ • r0ToMat r0S1) 0 0 = d; rw [r0S1_entries]; simp [d]
    have h01 : sl2S1.1 0 1 = 0 := by
      change (s⁻¹ • r0ToMat r0S1) 0 1 = 0; rw [r0S1_entries]; simp
    rw [h00, h01, h0] at hdet; norm_num at hdet
  have hinv_mat : sl2S1⁻¹.1 = !![-muC * d, 0; 0, d] := by
    rw [sl2_inv_coe]
    have h00 : sl2S1.1 0 0 = d := by
      change (s⁻¹ • r0ToMat r0S1) 0 0 = d; rw [r0S1_entries]; simp [d]
    have h01 : sl2S1.1 0 1 = 0 := by
      change (s⁻¹ • r0ToMat r0S1) 0 1 = 0; rw [r0S1_entries]; simp
    have h10 : sl2S1.1 1 0 = 0 := by
      change (s⁻¹ • r0ToMat r0S1) 1 0 = 0; rw [r0S1_entries]; simp
    have h11 : sl2S1.1 1 1 = -muC * d := by
      change (s⁻¹ • r0ToMat r0S1) 1 1 = -muC * d; rw [r0S1_entries]; simp [d]; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hdm0 : -muC * d ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hmu0) hd0
  have hp : sl2Act sl2S1⁻¹ (1, t) = ((-muC * d) * 1, (-muC * d) * ((-lamC) * t)) := by
    apply Prod.ext
    · simp [sl2Act, hinv_mat]
    · simp only [sl2Act, hinv_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_add]
      calc d * t = (lamC * muC) * (d * t) := by rw [lamC_mul_muC, one_mul]
        _ = -muC * d * (-lamC * t) := by ring
  have hq : sl2Act sl2S1⁻¹ (w / t, 1) = (d * (w / ((-lamC) * t)), d * 1) := by
    apply Prod.ext
    · simp only [sl2Act, hinv_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero]
      field_simp [ht, hlam0]
      linear_combination -w * lamC_mul_muC
    · simp [sl2Act, hinv_mat]
  have hbad1 : IsBadTriple (sl2Pairing q7Group) gC
      (sl2Act sl2S1⁻¹ (1, t)) (sl2Act sl2S1⁻¹ (w / t, 1)) := by
    rw [← hconj_inv]
    exact isBadTriple_of_conj sl2S1⁻¹ sl2S1_norm.2 (by simpa using sl2S1_norm.1) hbad
  rw [hp, hq] at hbad1
  have hp2 : ((-muC * d)⁻¹ * (-muC * d * 1), (-muC * d)⁻¹ * (-muC * d * (-lamC * t))) =
      (1, -lamC * t) := by apply Prod.ext <;> field_simp [hdm0]
  have hq2 : (d⁻¹ * (d * (w / (-lamC * t))), d⁻¹ * (d * 1)) = (w / (-lamC * t), 1) := by
    apply Prod.ext <;> field_simp [hd0]
  have hbad2 : IsBadTriple (sl2Pairing q7Group) gC (1, (-lamC) * t) (w / ((-lamC) * t), 1) := by
    have h := isBadTriple_of_smul (inv_ne_zero hdm0) (inv_ne_zero hd0) hbad1
    rwa [hp2, hq2] at h
  have hc1 := hc hbad2
  have hc1' : PeakClosedDepth (sl2Pairing q7Group)
      ((-muC * d)⁻¹ * (-muC * d * 1), (-muC * d)⁻¹ * (-muC * d * (-lamC * t)))
      (d⁻¹ * (d * (w / (-lamC * t))), d⁻¹ * (d * 1)) 2 {1, gC} {1, gC} := by rwa [hp2, hq2]
  have hc2 := peakClosedDepth_of_smul (p := ((-muC * d) * 1, (-muC * d) * (-lamC * t)))
    (q := (d * (w / (-lamC * t)), d * 1)) (inv_ne_zero hdm0) (inv_ne_zero hd0) hc1'
  rw [← hp, ← hq] at hc2
  have himg : ({1, gC} : Finset q7Group) =
      ({1, gC} : Finset q7Group).image
        (conjEquiv sl2S1⁻¹ sl2S1_norm.2 (by simpa using sl2S1_norm.1)) := by
    rw [image_insert, image_singleton, map_one, hconj_inv]
  exact peakClosedDepth_of_conj sl2S1⁻¹ sl2S1_norm.2 (by simpa using sl2S1_norm.1) hc2 himg himg

/-- Combining `sl2S2`, right-shift by `gC⁻¹`, and swap `(p, q)` preserves `gC` and `w`, and sends
`t ↦ lamC ^ 2 * w / t`. -/
private lemma step_S2_fold [DecidableEq q7Group] {w t : ℂ} (hw : w ≠ 0) (ht : t ≠ 0)
    (hbad : IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1))
    (hc : IsBadTriple (sl2Pairing q7Group) gC (1, lamC ^ 2 * w / t)
        (w / (lamC ^ 2 * w / t), 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, lamC ^ 2 * w / t)
        (w / (lamC ^ 2 * w / t), 1) 2 {1, gC} {1, gC}) :
    PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
  have hlam0 : lamC ≠ 0 := by
    intro h0; have := lamC_mul_muC; rw [h0, zero_mul] at this; norm_num at this
  have hmu0 : muC ≠ 0 := by
    intro h0; have := lamC_mul_muC; rw [h0, mul_zero] at this; norm_num at this
  set s := Classical.choose (exists_csqrt (zwToC (r0Norm r0S2)))
  set c := s⁻¹ * (wbC * c0C)
  have hc0 : c ≠ 0 := by
    intro h0
    have hdet := sl2_det sl2S2
    change sl2S2.1 0 0 * sl2S2.1 1 1 - sl2S2.1 0 1 * sl2S2.1 1 0 = 1 at hdet
    have h00 : sl2S2.1 0 0 = 0 := by
      change (s⁻¹ • r0ToMat r0S2) 0 0 = 0; rw [r0S2_entries]; simp
    have h01 : sl2S2.1 0 1 = c := by
      change (s⁻¹ • r0ToMat r0S2) 0 1 = c; rw [r0S2_entries]; simp [c]
    rw [h00, h01, h0] at hdet; norm_num at hdet
  have hS2_mat : sl2S2.1 = !![0, c; c, 0] := by
    change s⁻¹ • r0ToMat r0S2 = !![0, c; c, 0]
    rw [r0S2_entries]; ext i j; fin_cases i <;> fin_cases j <;> simp [c]
  have hCi_mat : gC⁻¹.1.1 = !![muC, 0; 0, lamC] := by
    change (gC.1)⁻¹.1 = _
    have h2 : gC.1.1 = matC := by simp [gC, q7ElemOfR0, r0ToSL2, r0ToMat, r0C]
    rw [sl2_inv_coe, h2]; ext i j; fin_cases i <;> fin_cases j <;> simp [matC]
  -- Step 1: conjugate by `sl2S2`, obtaining a bad triple at `gC⁻¹`.
  have hbad1 : IsBadTriple (sl2Pairing q7Group) gC⁻¹
      (sl2Act sl2S2 (1, t)) (sl2Act sl2S2 (w / t, 1)) := by
    rw [← sl2S2_conj_gC]
    exact isBadTriple_of_conj sl2S2 sl2S2_norm.1 sl2S2_norm.2 hbad
  -- Step 2: right-shift by `gC⁻¹`, obtaining a bad triple at `gC`.
  have hbad2 := isBadTriple_of_inv_shift hbad1
  -- Step 3: swap `(p, q)`.
  have hbad3 := isBadTriple_of_swap hbad2
  -- Compute exact scaled coordinates of `(gC⁻¹ (S2 q), gC⁻¹ (S2 p))`.
  set α : ℂ := c * muC
  set β : ℂ := c * lamC
  have hα0 : α ≠ 0 := mul_ne_zero hc0 hmu0
  have hβ0 : β ≠ 0 := mul_ne_zero hc0 hlam0
  have hp_eq : sl2Act gC⁻¹.1 (sl2Act sl2S2 (w / t, 1)) =
      (α * 1, α * (lamC ^ 2 * w / t)) := by
    apply Prod.ext
    · simp only [sl2Act, hS2_mat, hCi_mat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, α]
      ring
    · simp only [sl2Act, hS2_mat, hCi_mat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, α]
      calc lamC * (c * (w / t)) = (lamC * muC) * (lamC * (c * (w / t))) := by
            rw [lamC_mul_muC, one_mul]
        _ = c * muC * (lamC ^ 2 * w / t) := by ring
  have hq_eq : sl2Act gC⁻¹.1 (sl2Act sl2S2 (1, t)) =
      (β * (w / (lamC ^ 2 * w / t)), β * 1) := by
    apply Prod.ext
    · simp only [sl2Act, hS2_mat, hCi_mat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, β]
      have hw_div : w / (lamC ^ 2 * w / t) = t / lamC ^ 2 := by field_simp [hw, ht, hlam0]
      rw [hw_div]
      field_simp [hlam0]
      rw [mul_comm]; exact lamC_mul_muC
    · simp only [sl2Act, hS2_mat, hCi_mat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, β]
      ring
  rw [hp_eq, hq_eq] at hbad3
  have hp4 : (α⁻¹ * (α * 1), α⁻¹ * (α * (lamC ^ 2 * w / t))) = (1, lamC ^ 2 * w / t) := by
    apply Prod.ext <;> field_simp [hα0]
  have hq4 : (β⁻¹ * (β * (w / (lamC ^ 2 * w / t))), β⁻¹ * (β * 1)) =
      (w / (lamC ^ 2 * w / t), 1) := by apply Prod.ext <;> field_simp [hβ0]
  have hbad4 : IsBadTriple (sl2Pairing q7Group) gC
      (1, lamC ^ 2 * w / t) (w / (lamC ^ 2 * w / t), 1) := by
    have h := isBadTriple_of_smul (inv_ne_zero hα0) (inv_ne_zero hβ0) hbad3
    rwa [hp4, hq4] at h
  have hc4 := hc hbad4
  -- Pull `PeakClosedDepth` back through scaling, swap, right-shift `gC⁻¹`, and `sl2S2`.
  have hc4' : PeakClosedDepth (sl2Pairing q7Group)
      (α⁻¹ * (α * 1), α⁻¹ * (α * (lamC ^ 2 * w / t)))
      (β⁻¹ * (β * (w / (lamC ^ 2 * w / t))), β⁻¹ * (β * 1)) 2 {1, gC} {1, gC} := by
    rwa [hp4, hq4]
  have hc3 := peakClosedDepth_of_smul
    (p := (α * 1, α * (lamC ^ 2 * w / t))) (q := (β * (w / (lamC ^ 2 * w / t)), β * 1))
    (inv_ne_zero hα0) (inv_ne_zero hβ0) hc4'
  rw [← hp_eq, ← hq_eq] at hc3
  have hc2 := peakClosedDepth_of_swap hc3
  have hshift_set : ({1, gC} : Finset q7Group) =
      ({1, gC⁻¹} : Finset q7Group).image (· * (gC⁻¹)⁻¹) := by
    rw [image_insert, image_singleton, inv_inv, one_mul, inv_mul_cancel, Finset.pair_comm]
  have hc1 := peakClosedDepth_of_right_shift gC⁻¹ hc2 hshift_set hshift_set
  have himg : ({1, gC⁻¹} : Finset q7Group) =
      ({1, gC} : Finset q7Group).image (conjEquiv sl2S2 sl2S2_norm.1 sl2S2_norm.2) := by
    rw [image_insert, image_singleton, map_one, sl2S2_conj_gC]
  exact peakClosedDepth_of_conj sl2S2 sl2S2_norm.1 sl2S2_norm.2 hc1 himg himg

/-! ### Full symmetry reduction from any bad triple at `g = gC` to `rootBox` -/

/-- Step 1: Any bad triple at `g = gC` has all four coordinates nonzero. -/
private lemma bad_at_C_coords_ne_zero {p q : ℂ × ℂ}
    (hbad : IsBadTriple (sl2Pairing q7Group) gC p q) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 := by
  have hc : gC.1.1 = matC := by simp [gC, q7ElemOfR0, r0ToSL2, r0ToMat, r0C]
  have hlam_gt : 1 < ‖lamC‖ := by
    have h := lamC_norm_bounds.1; unfold lLo S at h; norm_num at h; linarith
  have hw0 : p.1 * q.2 - p.2 * q.1 ≠ 0 := hbad.2.1
  have h1 : ‖lamC * p.1 * q.2 - muC * p.2 * q.1‖ ≤ ‖p.1 * q.2 - p.2 * q.1‖ := by
    have := hbad.2.2.2.1; dsimp only [sl2Pairing, sl2Wedge, sl2Act] at this
    simpa [hc, matC, mul_assoc] using this
  have h2 : ‖muC * p.1 * q.2 - lamC * p.2 * q.1‖ ≤ ‖p.1 * q.2 - p.2 * q.1‖ := by
    have := hbad.2.2.2.2; dsimp only [sl2Pairing, sl2Wedge, sl2Act] at this
    have heq : p.1 * (muC * q.2) - p.2 * (lamC * q.1) = muC * p.1 * q.2 - lamC * p.2 * q.1 := by
      ring
    simpa [hc, matC, heq] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp1
    rw [hp1] at hw0 h2
    simp only [zero_mul, mul_zero, zero_sub, norm_neg, norm_mul] at hw0 h2
    have hpos : 0 < ‖p.2 * q.1‖ := norm_pos_iff.mpr (neg_ne_zero.mp hw0)
    have h2' : ‖lamC‖ * ‖p.2 * q.1‖ ≤ ‖p.2 * q.1‖ := by
      simpa [norm_mul, mul_assoc] using h2
    nlinarith
  · intro hp2
    rw [hp2] at hw0 h1
    simp only [zero_mul, mul_zero, sub_zero, norm_mul] at hw0 h1
    have hpos : 0 < ‖p.1 * q.2‖ := norm_pos_iff.mpr hw0
    have h1' : ‖lamC‖ * ‖p.1 * q.2‖ ≤ ‖p.1 * q.2‖ := by
      simpa [norm_mul, mul_assoc] using h1
    nlinarith
  · intro hq1
    rw [hq1] at hw0 h1
    simp only [mul_zero, sub_zero, norm_mul] at hw0 h1
    have hpos : 0 < ‖p.1 * q.2‖ := norm_pos_iff.mpr hw0
    have h1' : ‖lamC‖ * ‖p.1 * q.2‖ ≤ ‖p.1 * q.2‖ := by
      simpa [norm_mul, mul_assoc] using h1
    nlinarith
  · intro hq2
    rw [hq2] at hw0 h2
    simp only [mul_zero, zero_sub, norm_neg, norm_mul] at hw0 h2
    have hpos : 0 < ‖p.2 * q.1‖ := norm_pos_iff.mpr (neg_ne_zero.mp hw0)
    have h2' : ‖lamC‖ * ‖p.2 * q.1‖ ≤ ‖p.2 * q.1‖ := by
      simpa [norm_mul, mul_assoc] using h2
    nlinarith

/-- Step 2: Integer powers of `S₁` place `‖t‖²` in `[‖w‖, ‖w‖ * ‖λ‖²]`. -/
private lemma reduce_t_window [DecidableEq q7Group]
    (hwin : ∀ w t : ℂ, w ≠ 0 → t ≠ 0 → ‖w‖ ≤ 1 →
      ‖w‖ ≤ ‖t‖ ^ 2 → ‖t‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ ^ 2 →
      IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC})
    {w t : ℂ} (hw : w ≠ 0) (ht : t ≠ 0) (hw1 : ‖w‖ ≤ 1)
    (hbad : IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1)) :
    PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
  have hlam_gt : 1 < ‖lamC‖ := by
    have h := lamC_norm_bounds.1; unfold lLo S at h; norm_num at h; linarith
  have hlam2_gt : 1 < ‖lamC‖ ^ 2 := by nlinarith
  have hmu_eq : ‖muC‖ = ‖lamC‖⁻¹ := by
    have h := congrArg norm lamC_mul_muC
    rw [norm_mul, norm_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hlam0 : lamC ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam_gt; linarith
  have hmu0 : muC ≠ 0 := by
    intro h0; have := lamC_mul_muC; rw [h0, mul_zero] at this; norm_num at this
  -- Case 1: `‖t‖² > ‖w‖ * ‖λ‖²`, descend by `step_S1` (`‖t‖ ↦ ‖t‖ / ‖λ‖`).
  have hdown : ∀ n : ℕ, ∀ t' : ℂ, t' ≠ 0 → ‖w‖ ≤ ‖t'‖ ^ 2 →
      ‖t'‖ ^ 2 ≤ ‖w‖ * (‖lamC‖ ^ 2) ^ (n + 1) →
      IsBadTriple (sl2Pairing q7Group) gC (1, t') (w / t', 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t') (w / t', 1) 2 {1, gC} {1, gC} := by
    intro n
    induction n with
    | zero =>
      intro t' ht' hlo hhi hb
      exact hwin w t' hw ht' hw1 hlo (by simpa using hhi) hb
    | succ k ih =>
      intro t' ht' hlo hhi hb
      by_cases hle : ‖t'‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ ^ 2
      · exact hwin w t' hw ht' hw1 hlo hle hb
      · push Not at hle
        apply step_S1 ht' hb
        intro hb'
        have ht'' : (-muC) * t' ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hmu0) ht'
        have hnorm' : ‖(-muC) * t'‖ ^ 2 = ‖t'‖ ^ 2 / ‖lamC‖ ^ 2 := by
          rw [norm_mul, norm_neg, hmu_eq, mul_pow, inv_pow, div_eq_inv_mul]
        have hlo' : ‖w‖ ≤ ‖(-muC) * t'‖ ^ 2 := by
          rw [hnorm', le_div_iff₀ (by positivity)]; linarith
        have hhi' : ‖(-muC) * t'‖ ^ 2 ≤ ‖w‖ * (‖lamC‖ ^ 2) ^ (k + 1) := by
          rw [hnorm', div_le_iff₀ (by positivity)]
          calc ‖t'‖ ^ 2 ≤ ‖w‖ * (‖lamC‖ ^ 2) ^ (k + 1 + 1) := hhi
            _ = ‖w‖ * (‖lamC‖ ^ 2) ^ (k + 1) * ‖lamC‖ ^ 2 := by rw [pow_succ]; ring
        exact ih ((-muC) * t') ht'' hlo' hhi' hb'
  -- Case 2: `‖t‖² < ‖w‖`, ascend by `step_S1_inv` (`‖t‖ ↦ ‖λ‖ * ‖t‖`).
  have hup : ∀ n : ℕ, ∀ t' : ℂ, t' ≠ 0 → ‖w‖ ≤ ‖t'‖ ^ 2 * (‖lamC‖ ^ 2) ^ n →
      ‖t'‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ ^ 2 →
      IsBadTriple (sl2Pairing q7Group) gC (1, t') (w / t', 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t') (w / t', 1) 2 {1, gC} {1, gC} := by
    intro n
    induction n with
    | zero =>
      intro t' ht' hlo hhi hb
      exact hwin w t' hw ht' hw1 (by simpa using hlo) hhi hb
    | succ k ih =>
      intro t' ht' hlo hhi hb
      by_cases hge : ‖w‖ ≤ ‖t'‖ ^ 2
      · exact hwin w t' hw ht' hw1 hge hhi hb
      · push Not at hge
        apply step_S1_inv ht' hb
        intro hb'
        have ht'' : (-lamC) * t' ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam0) ht'
        have hnorm' : ‖(-lamC) * t'‖ ^ 2 = ‖t'‖ ^ 2 * ‖lamC‖ ^ 2 := by
          rw [norm_mul, norm_neg, mul_pow]; ring
        have hlo' : ‖w‖ ≤ ‖(-lamC) * t'‖ ^ 2 * (‖lamC‖ ^ 2) ^ k := by
          rw [hnorm']
          calc ‖w‖ ≤ ‖t'‖ ^ 2 * (‖lamC‖ ^ 2) ^ (k + 1) := hlo
            _ = ‖t'‖ ^ 2 * ‖lamC‖ ^ 2 * (‖lamC‖ ^ 2) ^ k := by rw [pow_succ]; ring
        have hhi' : ‖(-lamC) * t'‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ ^ 2 := by
          rw [hnorm']
          exact mul_le_mul_of_nonneg_right hge.le (sq_nonneg _)
        exact ih ((-lamC) * t') ht'' hlo' hhi' hb'
  have hpow_gt : ∀ B : ℝ, ∃ n : ℕ, B < (‖lamC‖ ^ 2) ^ n := by
    intro B
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (‖lamC‖ ^ 2 - 1) ≤ (‖lamC‖ ^ 2) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ (‖lamC‖ ^ 2), Nat.cast_succ]
        have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ ‖lamC‖ ^ 2)
        have hsq : 0 ≤ (k : ℝ) * (‖lamC‖ ^ 2 - 1) ^ 2 :=
          mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
        linarith
    obtain ⟨n, hn⟩ := Archimedean.arch (max B 0) (sub_pos.mpr hlam2_gt)
    refine ⟨n, ?_⟩
    have h1 : B ≤ (n : ℝ) * (‖lamC‖ ^ 2 - 1) := by
      have : max B 0 ≤ n • (‖lamC‖ ^ 2 - 1) := hn
      rw [nsmul_eq_mul] at this
      exact le_trans (le_max_left B 0) this
    linarith [hbern n]
  by_cases hge : ‖w‖ ≤ ‖t‖ ^ 2
  · obtain ⟨n, hn⟩ := hpow_gt (‖t‖ ^ 2 / ‖w‖)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hhi : ‖t‖ ^ 2 ≤ ‖w‖ * (‖lamC‖ ^ 2) ^ (n + 1) := by
      have h1 : ‖t‖ ^ 2 < ‖w‖ * (‖lamC‖ ^ 2) ^ n := (div_lt_iff₀' hw_pos).mp hn
      have h2 : (‖lamC‖ ^ 2) ^ n ≤ (‖lamC‖ ^ 2) ^ (n + 1) := by
        rw [pow_succ (‖lamC‖ ^ 2)]; nlinarith [pow_nonneg (sq_nonneg ‖lamC‖) n]
      nlinarith
    exact hdown n t ht hge hhi hbad
  · push Not at hge
    have ht_pos : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
    obtain ⟨n, hn⟩ := hpow_gt (‖w‖ / ‖t‖ ^ 2)
    have hlo : ‖w‖ ≤ ‖t‖ ^ 2 * (‖lamC‖ ^ 2) ^ n := ((div_lt_iff₀' ht_pos).mp hn).le
    have hhi : ‖t‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact hup n t ht hlo hhi hbad

/-- **Main reduction of `ReduceC.lean`**: if every `ReducedBad w r s` in `rootBox` closes at
depth `2` from `{1, gC}` in `q7Group`, then every bad triple at `g = gC` closes at depth `2`. -/
theorem reduce_bad_at_C
    (hroot : letI := Classical.decEq q7Group
      ∀ (w : ℂ) (r s : ℝ), rootBox.Mem w r s → ReducedBad w r s →
        PeakClosedDepth (sl2Pairing q7Group)
          (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1) 2 {1, gC} {1, gC}) :
    letI := Classical.decEq q7Group
    ∀ p q : ℂ × ℂ, IsBadTriple (sl2Pairing q7Group) gC p q →
      PeakClosedDepth (sl2Pairing q7Group) p q 2 {1, gC} {1, gC} := by
  let _ := Classical.decEq q7Group
  -- Stage 6: from `0 ≤ t.re` and `‖w‖ ≤ ‖t‖² ≤ ‖w‖ * ‖λ‖` to `rootBox` + `ReducedBad`.
  have hStage6 : ∀ w t : ℂ, w ≠ 0 → t ≠ 0 → ‖w‖ ≤ 1 →
      ‖w‖ ≤ ‖t‖ ^ 2 → ‖t‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ → 0 ≤ t.re →
      IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
    intro w t hw ht hw1 hlo hhi hre hbad
    set r : ℝ := ‖t‖
    have hr_pos : 0 < r := norm_pos_iff.mpr ht
    have hr_re_pos : 0 < r + t.re := by linarith
    set s : ℝ := t.im / (r + t.re)
    have ht_sq : t.re ^ 2 + t.im ^ 2 = r ^ 2 := by
      dsimp only [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hs_abs : -1 ≤ s ∧ s ≤ 1 := by
      have hsq : s ^ 2 ≤ 1 := by
        dsimp only [s]; rw [div_pow, div_le_one (sq_pos_of_pos hr_re_pos)]
        nlinarith [ht_sq, hr_pos, hre]
      constructor <;> nlinarith
    have hweier_eq : (r : ℂ) * weierU s = t := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          weierU, s]
        have h1 : 1 + (t.im / (r + t.re)) ^ 2 = 2 * r / (r + t.re) := by
          field_simp [hr_re_pos.ne']; nlinarith [ht_sq]
        rw [h1]
        have h2 : 1 - (t.im / (r + t.re)) ^ 2 = 2 * t.re / (r + t.re) := by
          field_simp [hr_re_pos.ne']; nlinarith [ht_sq]
        rw [h2]; field_simp [hr_pos.ne', hr_re_pos.ne']
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          weierU, s]
        have h1 : 1 + (t.im / (r + t.re)) ^ 2 = 2 * r / (r + t.re) := by
          field_simp [hr_re_pos.ne']; nlinarith [ht_sq]
        rw [h1]; field_simp [hr_pos.ne', hr_re_pos.ne']
    have hred : ReducedBad w r s := by
      refine ⟨hw1, hr_pos, hlo, hhi, hs_abs.1, hs_abs.2, ?_⟩
      rwa [hweier_eq]
    have hmem : rootBox.Mem w r s := by
      have hwre : |w.re| ≤ 1 := le_trans (Complex.abs_re_le_norm w) hw1
      have hwim : |w.im| ≤ 1 := le_trans (Complex.abs_im_le_norm w) hw1
      rw [abs_le] at hwre hwim
      have hr138 : r ≤ 138 / 100 := by
        have hl : ‖lamC‖ ≤ 1883210 / 1000000 := by
          simpa [lHi, S] using lamC_norm_bounds.2
        have hr2 : r ^ 2 ≤ 1883210 / 1000000 := by nlinarith [norm_nonneg lamC]
        nlinarith [hr_pos]
      unfold Box4.Mem rootBox S
      norm_num
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    have hc := hroot w r s hmem hred
    rwa [hweier_eq] at hc
  -- Stage 5: flip `t ↦ -t` via `step_S0` to get `0 ≤ t.re`.
  have hStage5 : ∀ w t : ℂ, w ≠ 0 → t ≠ 0 → ‖w‖ ≤ 1 →
      ‖w‖ ≤ ‖t‖ ^ 2 → ‖t‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ →
      IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
    intro w t hw ht hw1 hlo hhi hbad
    by_cases hre : 0 ≤ t.re
    · exact hStage6 w t hw ht hw1 hlo hhi hre hbad
    · push Not at hre
      apply step_S0 ht hbad
      intro hb'
      exact hStage6 w (-t) hw (neg_ne_zero.mpr ht) hw1 (by simpa using hlo)
        (by simpa using hhi) (by simp; linarith) hb'
  -- Stage 4: fold `‖t‖² ∈ [‖w‖, ‖w‖ * ‖λ‖²]` into `[‖w‖, ‖w‖ * ‖λ‖]` via `S2` and `S1`.
  have hStage4 : ∀ w t : ℂ, w ≠ 0 → t ≠ 0 → ‖w‖ ≤ 1 →
      ‖w‖ ≤ ‖t‖ ^ 2 → ‖t‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ ^ 2 →
      IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
    intro w t hw ht hw1 hlo hhi hbad
    by_cases hhalf : ‖t‖ ^ 2 ≤ ‖w‖ * ‖lamC‖
    · exact hStage5 w t hw ht hw1 hlo hhalf hbad
    · push Not at hhalf
      have hlam0 : lamC ≠ 0 := by
        intro h0; have := lamC_mul_muC; rw [h0, zero_mul] at this; norm_num at this
      have hmu0 : muC ≠ 0 := by
        intro h0; have := lamC_mul_muC; rw [h0, mul_zero] at this; norm_num at this
      have hmu_eq : ‖muC‖ = ‖lamC‖⁻¹ := by
        have h := congrArg norm lamC_mul_muC
        rw [norm_mul, norm_one] at h; exact eq_inv_of_mul_eq_one_right h
      apply step_S2_fold hw ht hbad
      intro hb1
      have ht1 : lamC ^ 2 * w / t ≠ 0 :=
        div_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0) hw) ht
      apply step_S1 ht1 hb1
      intro hb2
      set t2 := (-muC) * (lamC ^ 2 * w / t)
      have ht2 : t2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hmu0) ht1
      have ht2_norm : ‖t2‖ ^ 2 = ‖lamC‖ ^ 2 * ‖w‖ ^ 2 / ‖t‖ ^ 2 := by
        dsimp only [t2]
        rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, hmu_eq]
        have hln : ‖lamC‖ ≠ 0 := norm_ne_zero_iff.mpr hlam0
        field_simp [hln, (norm_ne_zero_iff.mpr ht)]
      have ht_pos : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
      have hlo2 : ‖w‖ ≤ ‖t2‖ ^ 2 := by
        rw [ht2_norm, le_div_iff₀ ht_pos]; nlinarith [norm_nonneg w]
      have hhi2 : ‖t2‖ ^ 2 ≤ ‖w‖ * ‖lamC‖ := by
        rw [ht2_norm, div_le_iff₀ ht_pos]
        have hmul := mul_le_mul_of_nonneg_left hhalf.le
          (mul_nonneg (norm_nonneg w) (norm_nonneg lamC))
        nlinarith [sq_nonneg ‖lamC‖, norm_nonneg w]
      exact hStage5 w t2 hw ht2 hw1 hlo2 hhi2 hb2
  -- Stage 3: reduce `‖w‖ > 1` to `‖w‖ ≤ 1` via swap `(p, q)`.
  have hStage3 : ∀ w t : ℂ, w ≠ 0 → t ≠ 0 →
      IsBadTriple (sl2Pairing q7Group) gC (1, t) (w / t, 1) →
      PeakClosedDepth (sl2Pairing q7Group) (1, t) (w / t, 1) 2 {1, gC} {1, gC} := by
    intro w t hw ht hbad
    by_cases hw1 : ‖w‖ ≤ 1
    · exact reduce_t_window hStage4 hw ht hw1 hbad
    · push Not at hw1
      have hbad_sw := isBadTriple_of_swap hbad
      have hwt : w / t ≠ 0 := div_ne_zero hw ht
      have hbad_sc := isBadTriple_of_smul (inv_ne_zero hwt) (inv_ne_zero ht) hbad_sw
      have hp_sc : ((w / t)⁻¹ * (w / t), (w / t)⁻¹ * 1) = (1, t / w) := by
        apply Prod.ext <;> field_simp [hw, ht]
      have hq_sc : (t⁻¹ * 1, t⁻¹ * t) = ((1 / w) / (t / w), 1) := by
        apply Prod.ext <;> field_simp [hw, ht]
      rw [hp_sc, hq_sc] at hbad_sc
      have hw1' : ‖(1 : ℂ) / w‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr hw)]; linarith
      have hc_sc := reduce_t_window hStage4 (one_div_ne_zero hw) (div_ne_zero ht hw) hw1' hbad_sc
      have hc_sc' : PeakClosedDepth (sl2Pairing q7Group)
          ((w / t)⁻¹ * (w / t), (w / t)⁻¹ * 1) (t⁻¹ * 1, t⁻¹ * t) 2 {1, gC} {1, gC} := by
        rwa [hp_sc, hq_sc]
      have hc_sw := peakClosedDepth_of_smul (p := (w / t, 1)) (q := (1, t))
        (inv_ne_zero hwt) (inv_ne_zero ht) hc_sc'
      exact peakClosedDepth_of_swap hc_sw
  -- Stage 1: normalize arbitrary `(p, q)` to `(1, t), (w / t, 1)`.
  intro p q hbad
  obtain ⟨hp1, hp2, hq1, hq2⟩ := bad_at_C_coords_ne_zero hbad
  set t := p.2 / p.1
  set w := (p.2 * q.1) / (p.1 * q.2)
  have ht : t ≠ 0 := div_ne_zero hp2 hp1
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero hp2 hq1) (mul_ne_zero hp1 hq2)
  have hp_sc : (p.1⁻¹ * p.1, p.1⁻¹ * p.2) = (1, t) := by
    apply Prod.ext <;> simp [t, hp1, div_eq_inv_mul]
  have hq_sc : (q.2⁻¹ * q.1, q.2⁻¹ * q.2) = (w / t, 1) := by
    apply Prod.ext
    · dsimp only [w, t]; field_simp [hp1, hp2, hq2]
    · simp [hq2]
  have hbad_sc := isBadTriple_of_smul (inv_ne_zero hp1) (inv_ne_zero hq2) hbad
  rw [hp_sc, hq_sc] at hbad_sc
  have hc_sc := hStage3 w t hw ht hbad_sc
  have hc_sc' : PeakClosedDepth (sl2Pairing q7Group)
      (p.1⁻¹ * p.1, p.1⁻¹ * p.2) (q.2⁻¹ * q.1, q.2⁻¹ * q.2) 2 {1, gC} {1, gC} := by
    rwa [hp_sc, hq_sc]
  exact peakClosedDepth_of_smul (inv_ne_zero hp1) (inv_ne_zero hq2) hc_sc'

end Depth1.ReduceC
end
