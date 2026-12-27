/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Approx
public import Order.Hyperbolic3.Q7.TraceGap
public import Order.Hyperbolic3.PeakFree.AxisGap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theorems 4 and 5: 12-element ravel and failure of depth 0, depth 1, and `AxisGap`

This file proves:
* `Depth1.Ravel.c6Hom_range_not_diffuse`: the image `c6Hom.range ≤ q7Group` contains a 12-element
  ravel and hence fails `Collision.Diffuse`.
* `Depth1.Ravel.q7Group_not_diffuse` (Theorem 4): `q7Group` contains a 12-element ravel and
  hence fails `Collision.Diffuse`.
* `Depth1.Ravel.q7Group_not_depthOne` (Theorem 5): `q7Group` fails depth-1 peak-freeness,
  `UPMech.AxisGap`, and depth-0 peak-freeness.
-/

@[expose] public section

namespace Depth1.Ravel

open Complex Matrix Finset UPMech UPMech.SL2 Depth1 Depth1.Order Depth1.Approx Depth1.TraceGap

/-! ### Helper for evaluating words in `c6Hom.range` -/

private lemma q7ElemOfR0_inv_mat (x : R0) (hn : r0Norm x = 1) (hc : chi4 x = 1) :
    ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1 = r0ToMat (r0Conj x) := by
  have hmul : r0ToMat (r0Conj x) * (q7ElemOfR0 x hn hc).1.1 = 1 := by
    change r0ToMat (r0Conj x) * r0ToMat x = 1
    rw [← r0ToMat_mul, r0Conj_mul, hn]
    simp [r0ToMat]
  have hinv : (q7ElemOfR0 x hn hc).1.1 * ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1 = 1 := by
    change (q7ElemOfR0 x hn hc).1.1 * (q7ElemOfR0 x hn hc).1⁻¹.1 = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1
      = (r0ToMat (r0Conj x) * (q7ElemOfR0 x hn hc).1.1) *
          ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1 := by rw [hmul, Matrix.one_mul]
    _ = r0ToMat (r0Conj x) *
          ((q7ElemOfR0 x hn hc).1.1 * ((q7ElemOfR0 x hn hc)⁻¹ : q7Group).1.1) := by
        rw [Matrix.mul_assoc]
    _ = r0ToMat (r0Conj x) := by rw [hinv, Matrix.mul_one]

private lemma c6Hom_word_val (l : List (C6Gen × Bool)) :
    (c6Hom (PresentedGroup.mk c6Rels (c6Word l))).1.1 = r0ToMat (r0Word l) := by
  have hmk : c6Hom (PresentedGroup.mk c6Rels (c6Word l)) = FreeGroup.lift c6GenMap (c6Word l) := by
    rfl
  rw [hmk]
  clear hmk
  induction l with
  | nil =>
    simp [c6Word, r0Word, r0ToMat_one]
  | cons s t ih =>
    simp only [c6Word, List.map_cons, List.prod_cons, map_mul, r0Word, r0ToMat_mul]
    change (FreeGroup.lift c6GenMap (c6Lit s)).1.1 *
      (FreeGroup.lift c6GenMap (c6Word t)).1.1 = _
    rw [ih]
    congr 1
    rcases s with ⟨g, b⟩
    have hof : FreeGroup.lift c6GenMap (FreeGroup.of g) = c6GenMap g := by simp
    cases b
    · simp only [c6Lit, map_inv, hof]
      cases g <;> exact q7ElemOfR0_inv_mat _ (by decide) (by decide)
    · simp only [c6Lit, hof]
      cases g <;> rfl

/-! ### Part 1: Explicit 12-element ravel in `c6Hom.range` and `q7Group` (Theorem 4) -/

/-- The 12 words in `{a, b, c}` forming a ravel in `c6Hom.range ≤ q7Group`. -/
def ravelWord : Fin 12 → List (C6Gen × Bool)
  | 0 => [(.c, false)]
  | 1 => [(.c, false), (.a, true)]
  | 2 => [(.c, false), (.c, false), (.a, false)]
  | 3 => [(.c, false), (.b, false), (.a, false)]
  | 4 => [(.c, false), (.c, false), (.b, true), (.c, false), (.a, false)]
  | 5 => [(.c, false), (.b, false), (.a, false), (.b, false), (.a, false)]
  | 6 => [(.c, false), (.c, false), (.b, true), (.c, false),
          (.c, false), (.b, true), (.c, false), (.a, false)]
  | 7 => [(.a, false)]
  | 8 => [(.c, false), (.b, false), (.a, false), (.b, false), (.c, true),
          (.b, false), (.a, false), (.b, false), (.a, false)]
  | 9 => [(.c, false), (.a, false)]
  | 10 => [(.a, false), (.c, true), (.a, false)]
  | 11 => [(.c, false), (.a, true), (.a, true), (.b, true), (.a, true)]

/-- The exact `R₀` values of the 12 ravel elements. -/
def ravelR0 : Fin 12 → R0
  | 0 => ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
  | 1 => ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩⟩
  | 2 => ⟨⟨-5, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩
  | 3 => ⟨⟨-4, 2⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩
  | 4 => ⟨⟨1, 3⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩
  | 5 => ⟨⟨-1, 5⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨2, 0⟩⟩
  | 6 => ⟨⟨-7, 3⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩⟩
  | 7 => ⟨⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 8 => ⟨⟨-4, -2⟩, ⟨0, 1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩⟩
  | 9 => ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
  | 10 => ⟨⟨0, 2⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | 11 => ⟨⟨3, -3⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩

/-- For each `i : Fin 12`, indices `(j, k)` with `j ≠ i` such that `g = x_j * x_i⁻¹` satisfies
`g * x_i = x_j` and `g⁻¹ * x_i = x_k`. -/
def ravelMate : Fin 12 → Fin 12 × Fin 12
  | 0 => (1, 9)
  | 1 => (3, 11)
  | 2 => (3, 4)
  | 3 => (0, 5)
  | 4 => (6, 9)
  | 5 => (2, 8)
  | 6 => (5, 10)
  | 7 => (0, 10)
  | 8 => (1, 6)
  | 9 => (2, 7)
  | 10 => (4, 11)
  | 11 => (7, 8)

private lemma r0Word_ravelWord (i : Fin 12) : r0Word (ravelWord i) = ravelR0 i := by
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have htail : r0Word [(.c, false), (.b, true), (.c, false), (.a, false)] =
        ⟨⟨-4, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ := by decide
    change r0Mul (r0Lit (.c, false)) (r0Mul (r0Lit (.c, false))
      (r0Mul (r0Lit (.b, true)) (r0Mul (r0Lit (.c, false)) (r0Word _)))) = _
    rw [htail]; decide
  · decide
  · have htail : r0Word [(.c, true), (.b, false), (.a, false), (.b, false), (.a, false)] =
        ⟨⟨-2, -2⟩, ⟨-2, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩⟩ := by decide
    change r0Mul (r0Lit (.c, false)) (r0Mul (r0Lit (.b, false))
      (r0Mul (r0Lit (.a, false)) (r0Mul (r0Lit (.b, false)) (r0Word _)))) = _
    rw [htail]; decide
  · decide
  · decide
  · decide

private lemma ravelR0_injective : Function.Injective ravelR0 := by
  decide

private lemma ravelR0_mate_check :
    ∀ i : Fin 12,
      (ravelMate i).1 ≠ i ∧
      r0Norm (ravelR0 i) = 1 ∧
      r0Mul (r0Conj (r0Mul (ravelR0 (ravelMate i).1) (r0Conj (ravelR0 i)))) (ravelR0 i) =
        ravelR0 (ravelMate i).2 := by
  decide

/-- The 12 ravel elements inside `c6Hom.range`. -/
noncomputable def ravelElemRange (i : Fin 12) : c6Hom.range :=
  ⟨c6Hom (PresentedGroup.mk c6Rels (c6Word (ravelWord i))),
    ⟨PresentedGroup.mk c6Rels (c6Word (ravelWord i)), rfl⟩⟩

private lemma ravelElemRange_mat (i : Fin 12) :
    (ravelElemRange i).1.1.1 = r0ToMat (ravelR0 i) := by
  change (c6Hom (PresentedGroup.mk c6Rels (c6Word (ravelWord i)))).1.1 = r0ToMat (ravelR0 i)
  rw [c6Hom_word_val, r0Word_ravelWord]

private lemma ravelElemRange_injective : Function.Injective ravelElemRange := by
  intro i j h
  have hm : r0ToMat (ravelR0 i) = r0ToMat (ravelR0 j) := by
    rw [← ravelElemRange_mat i, ← ravelElemRange_mat j, h]
  exact ravelR0_injective (r0ToMat_injective hm)

private lemma ravel_range_isRavel :
    let S : Finset c6Hom.range := Finset.univ.image ravelElemRange
    S.card = 12 ∧ Collision.IsRavel S := by
  classical
  set S : Finset c6Hom.range := Finset.univ.image ravelElemRange
  have hcard : S.card = 12 := by
    rw [Finset.card_image_of_injective _ ravelElemRange_injective, Finset.card_fin]
  refine ⟨hcard, ⟨ravelElemRange 0, mem_image_of_mem _ (mem_univ 0)⟩, fun x hx ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  obtain ⟨hj_ne, hni, hmate⟩ := ravelR0_mate_check i
  let j := (ravelMate i).1
  let k := (ravelMate i).2
  let g : c6Hom.range := ravelElemRange j * (ravelElemRange i)⁻¹
  have hg_ne : g ≠ 1 := by
    intro h1
    have heq : ravelElemRange j = ravelElemRange i := mul_inv_eq_one.mp h1
    exact hj_ne (ravelElemRange_injective heq)
  have hgx : g * ravelElemRange i ∈ S := by
    have : g * ravelElemRange i = ravelElemRange j := inv_mul_cancel_right _ _
    rw [this]
    exact mem_image_of_mem _ (mem_univ j)
  have hginvx : g⁻¹ * ravelElemRange i ∈ S := by
    have hginv_eq : g⁻¹ * ravelElemRange i = ravelElemRange k := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      have hmat_inv : ∀ y : c6Hom.range, ∀ X : R0, r0Norm X = 1 → y.1.1.1 = r0ToMat X →
          (y⁻¹).1.1.1 = r0ToMat (r0Conj X) := by
        intro y X hX hy
        have hmul : r0ToMat (r0Conj X) * y.1.1.1 = 1 := by
          rw [hy, ← r0ToMat_mul, r0Conj_mul, hX]
          simp [r0ToMat]
        have hinv : y.1.1.1 * (y⁻¹).1.1.1 = 1 := by
          change y.1.1.1 * y.1.1⁻¹.1 = 1
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        calc (y⁻¹).1.1.1 = (r0ToMat (r0Conj X) * y.1.1.1) * (y⁻¹).1.1.1 := by
              rw [hmul, Matrix.one_mul]
          _ = r0ToMat (r0Conj X) * (y.1.1.1 * (y⁻¹).1.1.1) := by rw [Matrix.mul_assoc]
          _ = r0ToMat (r0Conj X) := by rw [hinv, Matrix.mul_one]
      have hg_mat : g.1.1.1 = r0ToMat (r0Mul (ravelR0 j) (r0Conj (ravelR0 i))) := by
        change (ravelElemRange j).1.1.1 * ((ravelElemRange i)⁻¹).1.1.1 = _
        rw [ravelElemRange_mat j, hmat_inv _ _ hni (ravelElemRange_mat i), ← r0ToMat_mul]
      have hgnorm : r0Norm (r0Mul (ravelR0 j) (r0Conj (ravelR0 i))) = 1 := by
        rw [r0Norm_mul, (ravelR0_mate_check j).2.1, r0Norm_conj, hni, mul_one]
      change (g⁻¹).1.1.1 * (ravelElemRange i).1.1.1 = (ravelElemRange k).1.1.1
      rw [hmat_inv g _ hgnorm hg_mat, ravelElemRange_mat i, ravelElemRange_mat k,
        ← r0ToMat_mul, hmate]
    rw [hginv_eq]
    exact mem_image_of_mem _ (mem_univ k)
  exact ⟨g, hg_ne, hgx, hginvx⟩

/-- `c6Hom.range` fails `Collision.Diffuse`. -/
lemma c6Hom_range_not_diffuse : ¬ Collision.Diffuse c6Hom.range := by
  intro hd
  obtain ⟨-, hrav⟩ := ravel_range_isRavel
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hd) _ hrav

/-- **Theorem 4 (Non-diffuseness via a 12-element ravel)**: `q7Group` contains a 12-element
ravel and therefore is not diffuse (`¬ Collision.Diffuse q7Group`). -/
theorem q7Group_not_diffuse :
    (∃ S : Finset q7Group, S.card = 12 ∧ Collision.IsRavel S) ∧ ¬ Collision.Diffuse q7Group := by
  obtain ⟨hcard, hrav⟩ := ravel_range_isRavel
  let emb : c6Hom.range ↪ q7Group := ⟨Subtype.val, Subtype.val_injective⟩
  let S' : Finset q7Group := (Finset.univ.image ravelElemRange).map emb
  have hcard' : S'.card = 12 := by rw [Finset.card_map]; exact hcard
  have hrav' : Collision.IsRavel S' := by
    have hiff := Collision.isRavel_map_iff c6Hom.range.subtype Subtype.val_injective
      (A := Finset.univ.image ravelElemRange)
    exact hiff.mpr hrav
  refine ⟨⟨S', hcard', hrav'⟩, fun hd ↦ ?_⟩
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hd) S' hrav'

/-! ### Part 2: Failure of depth 1, `AxisGap`, and depth 0 (Theorem 5) -/

/-- Exact `R₀` mate `B * C⁻¹` for cell `(C, 1)`. -/
private def mateBC : R0 := r0Mul r0B (r0Conj r0C)

/-- Exact `R₀` mate `C * A⁻¹` for cell `(1, C)`. -/
private def mateCA : R0 := r0Mul r0C (r0Conj r0A)

/-- Interval vectors `p = (1, (-3 + 2i)/4)` and `q = ((1 + i)/2, 1)`. -/
private def d1Pv : Cval × Cval := (Cval.one, ⟨Ival.ofRat (-3) 4, Ival.ofRat 2 4⟩)
private def d1Qv : Cval × Cval := (⟨Ival.ofRat 1 2, Ival.ofRat 1 2⟩, Cval.one)

/-- Certified `decide` check of all 10 inequalities and non-degeneracy for the rational depth-1
counterexample at `g = C`, `p = (1, (-3 + 2i)/4)`, `q = ((1 + i)/2, 1)`. -/
private def d1WitnessCheck : Bool :=
  let pv := d1Pv
  let qv := d1Qv
  let cpv := mvCLit.act pv
  let cqv := mvCLit.act qv
  let w0 := Mval.wedge pv qv
  let dLo := w0.normSq.lo
  let wL := Mval.wedge cpv qv
  let wR := Mval.wedge pv cqv
  let mBC := mvR0Lit mateBC
  let mCA := mvR0Lit mateCA
  let hL_cp := mBC.act cpv
  let hL_q := mBC.act qv
  let hR_p := mCA.act pv
  let hR_cq := mCA.act cqv
  decide (0 < dLo) &&
  decide (0 < (wL.sub wR).normSq.lo) &&
  decide (wL.normSq.hi ≤ dLo) &&
  decide (wR.normSq.hi ≤ dLo) &&
  decide ((Mval.wedge hL_cp qv).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge hL_cp cqv).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge pv hL_q).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge cpv hL_q).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge hR_p qv).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge hR_p cqv).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge pv hR_cq).normSq.hi ≤ dLo) &&
  decide ((Mval.wedge cpv hR_cq).normSq.hi ≤ dLo)

private lemma d1WitnessCheck_eq_true : d1WitnessCheck = true := by decide

private lemma norm_le_of_ival {a b : Cval} {z w : ℂ} (hz : a.Mem z) (hw : b.Mem w)
    (h : a.normSq.hi ≤ b.normSq.lo) : ‖z‖ ≤ ‖w‖ := by
  have hsq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    Ival.le_of_hi_le_lo (Cval.mem_normSq hz) (Cval.mem_normSq hw) h
  nlinarith [norm_nonneg z, norm_nonneg w]

private lemma q7Group_not_depthOne_only : ¬ IsDepthPeakFree (sl2Pairing q7Group) 1 := by
  let _ := Classical.decEq q7Group
  intro hd1
  let gC : q7Group := q7ElemOfR0 r0C (by decide) (by decide)
  let hBC : q7Group := q7ElemOfR0 mateBC (by decide) (by decide)
  let hCA : q7Group := q7ElemOfR0 mateCA (by decide) (by decide)
  have hgC_ne : gC ≠ 1 := by
    intro h1
    have hmat : r0ToMat r0C = r0ToMat r0One := by
      rw [r0ToMat_one]
      exact congrArg (fun x : q7Group ↦ x.1.1) h1
    exact absurd (r0ToMat_injective hmat) (by decide)
  have hBC_ne : hBC ≠ 1 := by
    intro h1
    have hmat : r0ToMat mateBC = r0ToMat r0One := by
      rw [r0ToMat_one]
      exact congrArg (fun x : q7Group ↦ x.1.1) h1
    exact absurd (r0ToMat_injective hmat) (by decide)
  have hCA_ne : hCA ≠ 1 := by
    intro h1
    have hmat : r0ToMat mateCA = r0ToMat r0One := by
      rw [r0ToMat_one]
      exact congrArg (fun x : q7Group ↦ x.1.1) h1
    exact absurd (r0ToMat_injective hmat) (by decide)
  let p : ℂ × ℂ := (1, ⟨(-3 : ℝ) / 4, (2 : ℝ) / 4⟩)
  let q : ℂ × ℂ := (⟨(1 : ℝ) / 2, (1 : ℝ) / 2⟩, 1)
  have hp : d1Pv.1.Mem p.1 ∧ d1Pv.2.Mem p.2 :=
    ⟨Cval.mem_one, ⟨by simpa [d1Pv, p] using Ival.mem_ofRat (p := -3) (q := 4) (by decide),
      by simpa [d1Pv, p] using Ival.mem_ofRat (p := 2) (q := 4) (by decide)⟩⟩
  have hq : d1Qv.1.Mem q.1 ∧ d1Qv.2.Mem q.2 :=
    ⟨⟨by simpa [d1Qv, q] using Ival.mem_ofRat (p := 1) (q := 2) (by decide),
      by simpa [d1Qv, q] using Ival.mem_ofRat (p := 1) (q := 2) (by decide)⟩, Cval.mem_one⟩
  have hCmem : mvCLit.Mem gC.1.1 := by
    change mvCLit.Mem (r0ToMat r0C)
    have : r0ToMat r0C = matC := by simp [r0ToMat, r0C]
    rw [this]; exact mem_mvCLit
  have hBCmem : (mvR0Lit mateBC).Mem hBC.1.1 := mem_mvR0Lit mateBC
  have hCAmem : (mvR0Lit mateCA).Mem hCA.1.1 := mem_mvR0Lit mateCA
  have hcp := Mval.mem_act hCmem hp
  have hcq := Mval.mem_act hCmem hq
  have hw0 := Mval.mem_wedge hp hq
  have hwL := Mval.mem_wedge hcp hq
  have hwR := Mval.mem_wedge hp hcq
  have hchk := d1WitnessCheck_eq_true
  simp only [d1WitnessCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h_dpos, h_diff⟩, h_wl⟩, h_wr⟩, h_l1⟩, h_l2⟩, h_l3⟩, h_l4⟩, h_r1⟩, h_r2⟩, h_r3⟩, h_r4⟩
  have hnz : sl2Wedge p q ≠ 0 := by
    intro h0
    have hpos : 0 < ‖sl2Wedge p q‖ ^ 2 := Ival.pos_of_lo_pos (Cval.mem_normSq hw0) h_dpos
    rw [h0, norm_zero, zero_pow (by norm_num)] at hpos
    linarith
  have hcross : sl2Wedge (sl2Act gC.1 p) q ≠ sl2Wedge p (sl2Act gC.1 q) := by
    intro heq
    have hpos : 0 < ‖sl2Wedge (sl2Act gC.1 p) q - sl2Wedge p (sl2Act gC.1 q)‖ ^ 2 :=
      Ival.pos_of_lo_pos (Cval.mem_normSq (Cval.mem_sub hwL hwR)) h_diff
    rw [heq, sub_self, norm_zero, zero_pow (by norm_num)] at hpos
    linarith
  have hl : ‖sl2Wedge (sl2Act gC.1 p) q‖ ≤ ‖sl2Wedge p q‖ := norm_le_of_ival hwL hw0 h_wl
  have hr : ‖sl2Wedge p (sl2Act gC.1 q)‖ ≤ ‖sl2Wedge p q‖ := norm_le_of_ival hwR hw0 h_wr
  have hbad : IsBadTriple (sl2Pairing q7Group) gC p q := ⟨hgC_ne, hnz, hcross, hl, hr⟩
  have hclosed : PeakClosedDepth (sl2Pairing q7Group) p q 1 {1, gC} {1, gC} := hd1 gC p q hbad
  have hbase : ∀ x ∈ ({1, gC} : Finset q7Group), ∀ y ∈ ({1, gC} : Finset q7Group),
      ‖(sl2Pairing q7Group).ω ((sl2Pairing q7Group).act x p) ((sl2Pairing q7Group).act y q)‖ ≤
        ‖(sl2Pairing q7Group).ω p q‖ := by
    intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [(sl2Pairing q7Group).act_one, (sl2Pairing q7Group).act_one]
    · rw [(sl2Pairing q7Group).act_one]; exact hr
    · rw [(sl2Pairing q7Group).act_one]; exact hl
    · rw [(sl2Pairing q7Group).ω_inv]
  cases hclosed with
  | prune x y hx hy hgt =>
    exact hgt.not_ge (hbase x hx y hy)
  | branch x y hx hy hsteps =>
    have hkill : ∀ h : q7Group, h ≠ 1 →
        (∀ t ∈ ({1, gC} : Finset q7Group),
          ‖(sl2Pairing q7Group).ω ((sl2Pairing q7Group).act (h * x) p)
            ((sl2Pairing q7Group).act t q)‖ ≤ ‖(sl2Pairing q7Group).ω p q‖) →
        (∀ s ∈ ({1, gC} : Finset q7Group),
          ‖(sl2Pairing q7Group).ω ((sl2Pairing q7Group).act s p)
            ((sl2Pairing q7Group).act (h * y) q)‖ ≤ ‖(sl2Pairing q7Group).ω p q‖) →
        False := by
      intro h hh ht hs
      have h0 := hsteps h hh ht hs
      cases h0 with
      | prune a b ha hb hgt =>
        rw [mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rw [(sl2Pairing q7Group).act_mul, (sl2Pairing q7Group).act_mul,
            (sl2Pairing q7Group).ω_inv] at hgt
          exact hgt.not_ge (hbase x hx y hy)
        · exact hgt.not_ge (ht b hb')
        · exact hgt.not_ge (hs a ha')
        · exact hgt.not_ge (hbase a ha' b hb')
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · -- `(1, 1)`: mate `gC`.
      refine hkill gC hgC_ne ?_ ?_
      · intro t ht; rw [mul_one]; exact hbase gC (by simp) t ht
      · intro s hs; rw [mul_one]; exact hbase s hs gC (by simp)
    · -- `(1, gC)`: mate `hCA`.
      refine hkill hCA hCA_ne ?_ ?_
      · intro t ht
        rw [mul_one]
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [(sl2Pairing q7Group).act_one]
          exact norm_le_of_ival (Mval.mem_wedge (Mval.mem_act hCAmem hp) hq) hw0 h_r1
        · exact norm_le_of_ival (Mval.mem_wedge (Mval.mem_act hCAmem hp) hcq) hw0 h_r2
      · intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · rw [(sl2Pairing q7Group).act_one, (sl2Pairing q7Group).act_mul]
          exact norm_le_of_ival (Mval.mem_wedge hp (Mval.mem_act hCAmem hcq)) hw0 h_r3
        · rw [(sl2Pairing q7Group).act_mul]
          exact norm_le_of_ival (Mval.mem_wedge hcp (Mval.mem_act hCAmem hcq)) hw0 h_r4
    · -- `(gC, 1)`: mate `hBC`.
      refine hkill hBC hBC_ne ?_ ?_
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [(sl2Pairing q7Group).act_one, (sl2Pairing q7Group).act_mul]
          exact norm_le_of_ival (Mval.mem_wedge (Mval.mem_act hBCmem hcp) hq) hw0 h_l1
        · rw [(sl2Pairing q7Group).act_mul]
          exact norm_le_of_ival (Mval.mem_wedge (Mval.mem_act hBCmem hcp) hcq) hw0 h_l2
      · intro s hs
        rw [mul_one]
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · rw [(sl2Pairing q7Group).act_one]
          exact norm_le_of_ival (Mval.mem_wedge hp (Mval.mem_act hBCmem hq)) hw0 h_l3
        · exact norm_le_of_ival (Mval.mem_wedge hcp (Mval.mem_act hBCmem hq)) hw0 h_l4
    · -- `(gC, gC)`: mate `gC⁻¹`.
      refine hkill gC⁻¹ (inv_ne_one.mpr hgC_ne) ?_ ?_
      · intro t ht; rw [inv_mul_cancel]; exact hbase 1 (by simp) t ht
      · intro s hs; rw [inv_mul_cancel]; exact hbase s hs 1 (by simp)

/-- **Theorem 5 (Failure of depth 0, depth 1, and `AxisGap`)**: `q7Group` fails depth-1
peak-freeness, `AxisGap`, and depth-0 peak-freeness. -/
theorem q7Group_not_depthOne :
    ¬ IsDepthPeakFree (sl2Pairing q7Group) 1 ∧ ¬ AxisGap q7Group ∧
      ¬ IsDepthPeakFree (sl2Pairing q7Group) 0 := by
  have hd1 : ¬ IsDepthPeakFree (sl2Pairing q7Group) 1 := q7Group_not_depthOne_only
  have hax : ¬ AxisGap q7Group := fun hgap ↦
    hd1 (UPMech.AxisGap.sl2C_depthOne_of_axisGap q7Group q7Group_noOrderTwo hgap).1
  have hd0 : ¬ IsDepthPeakFree (sl2Pairing q7Group) 0 := fun h0 ↦
    q7Group_not_diffuse.2 (UPMech.Game.diffuse_of_depthZero_peakFree (sl2Pairing q7Group)
      q7Group_noOrderTwo h0)
  exact ⟨hd1, hax, hd0⟩

end Depth1.Ravel
end
