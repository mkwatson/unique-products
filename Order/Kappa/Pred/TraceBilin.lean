/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.BianchiRing
public import Order.Kappa.Geom.SL2C
public import Order.Kappa.Pred.SL2FiniteGroups

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace-Gram rigidity and universal exact capacity law (`κ = τ`)

Proves the Frobenius-extremal lemma in `SL₂(K)` and `PSL₂(K)`, the Gram-determinant rigidity
theorem over rigid trace fields, and all five theorems of Part 2:
* **Theorem 2** (`KappaPred.TraceGram.collisionCapacity_eq_finiteSubgroupCeiling_psl2`);
* **Theorem 3** (`KappaPred.TraceGram.collisionCapacity_eq_finiteSubgroupCeiling_sl2`);
* **Theorem 4** (`KappaPred.TraceGram.bianchi_subgroup_capacity_eq_tau`);
* **Theorem 5** (`KappaPred.TraceGram.bianchi_subgroup_sl2_capacity_eq_tau`);
* **Theorem 6** (`KappaPred.TraceGram.bianchi_subgroup_diffuse_iff_torsionFree`);
together with sharpened capacity bounds when `Q₈` or `Dic₃` pairs are absent (used in Parts 3–4).
-/

@[expose] public section

namespace KappaPred.TraceGram

open Collision Finset Matrix SL2FiniteGroups TraceGramData BianchiRing
open scoped Pointwise

/-! ### Section 1: Frobenius-extremal lemma in `SL₂(K)` and `PSL₂(K)` -/

/-- Squared Frobenius norm of `g ∈ SL₂(K)` embedded in `M₂(ℂ)`, reusing `KappaGeom.frobNormSq`. -/
noncomputable def frobNormSq (K : Subfield ℂ) (g : SL2 K) : ℝ :=
  KappaGeom.frobNormSq (SpecialLinearGroup.map K.subtype g)

lemma frobNormSq_eq (K : Subfield ℂ) (g : SL2 K) :
    frobNormSq K g = ∑ i : Fin 2, ∑ j : Fin 2, ‖(g.1 i j : ℂ)‖ ^ 2 := rfl

lemma frobNormSq_pos (K : Subfield ℂ) (g : SL2 K) : 0 < frobNormSq K g :=
  KappaGeom.Proved.frobNormSq_pos (SpecialLinearGroup.map K.subtype g)

lemma frobNormSq_negOne_mul (K : Subfield ℂ) (g : SL2 K) :
    frobNormSq K (negOneSL2 K * g) = frobNormSq K g := by
  rw [frobNormSq_eq, frobNormSq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [negOneSL2_mul_coe, Matrix.neg_apply, NegMemClass.coe_neg, norm_neg]

/-- Squared Frobenius norm descended to `PSL₂(K)`. -/
noncomputable def frobNormSqPSL (K : Subfield ℂ) : PSL2 K → ℝ :=
  Quotient.lift (frobNormSq K) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ negOneSubgroup K := QuotientGroup.leftRel_apply.mp hab
    rcases (mem_negOneSubgroup_iff (a⁻¹ * b)).mp hmem with h1 | hm1
    · have : a = b := inv_mul_eq_one.mp h1
      rw [this]
    · have hb : b = negOneSL2 K * a := by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * negOneSL2 K := by rw [hm1]
          _ = negOneSL2 K * a := negOneSL2_comm a
      rw [hb, frobNormSq_negOne_mul]

lemma frobNormSqPSL_mk (K : Subfield ℂ) (g : SL2 K) :
    frobNormSqPSL K (projPSL K g) = frobNormSq K g := rfl

private lemma complex_parallelogram (x y : ℂ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Frobenius parallelogram identity in `SL₂(K)`. -/
lemma frobNormSq_parallelogram (K : Subfield ℂ) (h g : SL2 K) :
    ‖((Matrix.trace h.1 : K) : ℂ)‖ ^ 2 * frobNormSq K g +
      ∑ i : Fin 2, ∑ j : Fin 2, ‖(((h * g).1 - (h⁻¹ * g).1) i j : ℂ)‖ ^ 2 =
    2 * frobNormSq K (h * g) + 2 * frobNormSq K (h⁻¹ * g) := by
  have hsum : (h * g).1 + (h⁻¹ * g).1 = Matrix.trace h.1 • g.1 := by
    calc (h * g).1 + (h⁻¹ * g).1 = (h.1 + (h⁻¹).1) * g.1 := by
            simp [SpecialLinearGroup.coe_mul, Matrix.add_mul]
      _ = (Matrix.trace h.1 • (1 : Matrix (Fin 2) (Fin 2) K)) * g.1 := by
            rw [sl2_add_inv_eq_trace_smul]
      _ = Matrix.trace h.1 • g.1 := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ i j : Fin 2,
      ‖((Matrix.trace h.1 : K) : ℂ)‖ ^ 2 * ‖(g.1 i j : ℂ)‖ ^ 2 +
        ‖(((h * g).1 - (h⁻¹ * g).1) i j : ℂ)‖ ^ 2 =
      2 * ‖((h * g).1 i j : ℂ)‖ ^ 2 + 2 * ‖((h⁻¹ * g).1 i j : ℂ)‖ ^ 2 := by
    intro i j
    have hadd : ((h * g).1 i j : ℂ) + ((h⁻¹ * g).1 i j : ℂ) =
        ((Matrix.trace h.1 : K) : ℂ) * (g.1 i j : ℂ) := by
      have := congrArg (Subtype.val : K → ℂ) (congrFun (congrFun hsum i) j)
      simpa using this
    have hsub : (((h * g).1 - (h⁻¹ * g).1) i j : ℂ) =
        ((h * g).1 i j : ℂ) - ((h⁻¹ * g).1 i j : ℂ) := by
      simp
    have hpar := complex_parallelogram ((h * g).1 i j : ℂ) ((h⁻¹ * g).1 i j : ℂ)
    rw [hadd, norm_mul, mul_pow, ← hsub] at hpar
    exact hpar
  rw [frobNormSq_eq, frobNormSq_eq, frobNormSq_eq]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linarith [hentry i j]

/-- Trace of `h` mapped to `ℂ` equals the coercion of `Matrix.trace h.1`. -/
lemma trace_map_subtype (K : Subfield ℂ) (h : SL2 K) :
    Matrix.trace (h.1.map (K.subtype : K →+* ℂ)) = ((Matrix.trace h.1 : K) : ℂ) := by
  simp [Matrix.trace, Matrix.diag]

/-- **Core Frobenius-extremal dichotomy in `SL₂(K)`**: if neither `h * g` nor `h⁻¹ * g`
strictly increases `frobNormSq`, then `h = 1`, `h = -I`, or `‖tr(h)‖ < 2`. -/
lemma sl2K_extremal_dichotomy (K : Subfield ℂ) (h g : SL2 K)
    (h1 : frobNormSq K (h * g) ≤ frobNormSq K g)
    (h2 : frobNormSq K (h⁻¹ * g) ≤ frobNormSq K g) :
    h = 1 ∨ h = negOneSL2 K ∨ ‖Matrix.trace (h.1.map (K.subtype : K →+* ℂ))‖ < 2 := by
  rw [trace_map_subtype]
  by_cases hlt : ‖((Matrix.trace h.1 : K) : ℂ)‖ < 2
  · exact Or.inr (Or.inr hlt)
  push Not at hlt
  have hpos := frobNormSq_pos K g
  have hpar := frobNormSq_parallelogram K h g
  set diffSq : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖(((h * g).1 - (h⁻¹ * g).1) i j : ℂ)‖ ^ 2
  have hdiff_nn : 0 ≤ diffSq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htr_sq : (4 : ℝ) ≤ ‖((Matrix.trace h.1 : K) : ℂ)‖ ^ 2 := by nlinarith
  have hdiff0 : diffSq = 0 := by nlinarith
  have hmat_eq : (h * g).1 = (h⁻¹ * g).1 := by
    apply Matrix.ext; intro i j
    have hi : ∑ j' : Fin 2, ‖(((h * g).1 - (h⁻¹ * g).1) i j' : ℂ)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hdiff0 i (Finset.mem_univ i)
    have hij : ‖(((h * g).1 - (h⁻¹ * g).1) i j : ℂ)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hsub : ((h * g).1 - (h⁻¹ * g).1) i j = 0 :=
      Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hij))
    exact sub_eq_zero.mp hsub
  have hh_inv : h = h⁻¹ := mul_right_cancel (Subtype.ext hmat_eq)
  have hadd := sl2_add_inv_eq_trace_smul h
  rw [← hh_inv] at hadd
  set c : K := Matrix.trace h.1 / 2
  have h2ne : (2 : K) ≠ 0 := fun h20 ↦ by
    have : (2 : ℂ) = 0 := congrArg Subtype.val h20
    norm_num at this
  have hh_scalar : h.1 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    apply Matrix.ext; intro i j
    have hij := congrFun (congrFun hadd i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    change h.1 i j = Matrix.trace h.1 / 2 * (1 : Matrix (Fin 2) (Fin 2) K) i j
    have : 2 * h.1 i j = Matrix.trace h.1 * (1 : Matrix (Fin 2) (Fin 2) K) i j := by
      linear_combination hij
    field_simp [h2ne]
    linear_combination this
  have hdet := h.2
  rw [hh_scalar, Matrix.det_fin_two] at hdet
  simp only [Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_eq_mul, mul_one, mul_zero, sub_zero] at hdet
  have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hfac with hc1 | hc2
  · left
    apply Subtype.ext
    simpa [sub_eq_zero.mp hc1] using hh_scalar
  · right; left
    apply Subtype.ext
    simpa [eq_neg_of_add_eq_zero_left hc2, negOneSL2] using hh_scalar

/-! ### Section 2: Trace bilinear form and Gram identities -/

/-- Symmetric trace bilinear form `B(X, Y) = tr(X adj(Y))` on `M₂(K)`. -/
def traceBilin {K : Type*} [CommRing K] (X Y : Matrix (Fin 2) (Fin 2) K) : K :=
  X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0

lemma traceBilin_symm {K : Type*} [CommRing K] (X Y : Matrix (Fin 2) (Fin 2) K) :
    traceBilin X Y = traceBilin Y X := by
  unfold traceBilin; ring

lemma traceBilin_self {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    traceBilin X X = 2 * X.det := by
  unfold traceBilin; rw [Matrix.det_fin_two]; ring

lemma traceBilin_sl2 {K : Subfield ℂ} (g h : SL2 K) :
    traceBilin g.1 h.1 = Matrix.trace (g * h⁻¹).1 := by
  unfold traceBilin
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma traceBilin_add_left {K : Type*} [CommRing K] (X Y Z : Matrix (Fin 2) (Fin 2) K) :
    traceBilin (X + Y) Z = traceBilin X Z + traceBilin Y Z := by
  unfold traceBilin; simp only [Matrix.add_apply]; ring

lemma traceBilin_sub_left {K : Type*} [CommRing K] (X Y Z : Matrix (Fin 2) (Fin 2) K) :
    traceBilin (X - Y) Z = traceBilin X Z - traceBilin Y Z := by
  unfold traceBilin; simp only [Matrix.sub_apply]; ring

lemma traceBilin_smul_left {K : Type*} [CommRing K] (c : K) (X Y : Matrix (Fin 2) (Fin 2) K) :
    traceBilin (c • X) Y = c * traceBilin X Y := by
  unfold traceBilin; simp only [Matrix.smul_apply, smul_eq_mul]; ring

lemma traceBilin_sum_left {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) K) (Y : Matrix (Fin 2) (Fin 2) K) :
    traceBilin (∑ i ∈ s, f i) Y = ∑ i ∈ s, traceBilin (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold traceBilin; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, traceBilin_add_left, ih]

lemma traceBilin_sum_right {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (X : Matrix (Fin 2) (Fin 2) K) (f : ι → Matrix (Fin 2) (Fin 2) K) :
    traceBilin X (∑ i ∈ s, f i) = ∑ i ∈ s, traceBilin X (f i) := by
  rw [traceBilin_symm, traceBilin_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ traceBilin_symm _ _

/-- Flattened coordinate vector `(X 0 0, X 0 1, X 1 0, X 1 1)` of a `2 × 2` matrix. -/
def matCoord {K : Type*} (X : Matrix (Fin 2) (Fin 2) K) : Fin 4 → K
  | 0 => X 0 0
  | 1 => X 0 1
  | 2 => X 1 0
  | 3 => X 1 1

/-- Standard `4 × 4` matrix of `traceBilin` in the coordinate basis (`det J4 = 1`). -/
def J4 (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  !![0, 0, 0, 1;
     0, 0, -1, 0;
     0, -1, 0, 0;
     1, 0, 0, 0]

lemma J4_det (K : Type*) [CommRing K] : (J4 K).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [J4, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

lemma J4_mul_J4 (K : Type*) [CommRing K] : J4 K * J4 K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

lemma traceBilin_eq_coord {K : Type*} [CommRing K] (X Y : Matrix (Fin 2) (Fin 2) K) :
    traceBilin X Y = ∑ a : Fin 4, ∑ b : Fin 4, matCoord X a * J4 K a b * matCoord Y b := by
  simp [traceBilin, matCoord, J4, Fin.sum_univ_four]
  ring

/-- The `4 × 4` Gram matrix of four `2 × 2` matrices factors as `P * J4 * Pᵀ`, so its
determinant is `(det P) ^ 2`. -/
lemma gram4_eq_P_J4_PT {K : Type*} [CommRing K] (X : Fin 4 → Matrix (Fin 2) (Fin 2) K) :
    let P : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ matCoord (X i) j
    (Matrix.of fun i j ↦ traceBilin (X i) (X j)) = P * J4 K * Pᵀ := by
  intro P
  ext i j
  rw [Matrix.of_apply, traceBilin_eq_coord, Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rfl

lemma gram4_det_eq_sq {K : Type*} [CommRing K] (X : Fin 4 → Matrix (Fin 2) (Fin 2) K) :
    ∃ d : K, (Matrix.of fun i j ↦ traceBilin (X i) (X j)).det = d ^ 2 := by
  let P : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ matCoord (X i) j
  refine ⟨P.det, ?_⟩
  rw [gram4_eq_P_J4_PT X]
  change (P * J4 K * Pᵀ).det = P.det ^ 2
  rw [Matrix.det_mul, Matrix.det_mul, J4_det, Matrix.det_transpose]
  ring

/-- If four matrices `X : Fin 4 → SL2 K` have Gram matrix `(gram4 a b c d e f).map Int.cast`
with `det4 a b c d e f ≠ 0`, then:
1. the inner-product vector `Y ↦ (traceBilin Y (X i).1)` is injective on `M₂(K)`;
2. every `Y : SL2 K` with integer inner products `v : Fin 4 → ℤ` satisfies
   `quad4 a b c d e f (v 0) (v 1) (v 2) (v 3) = 2 * det4 a b c d e f`. -/
lemma gram4_inj_and_quad {K : Subfield ℂ} (X : Fin 4 → SL2 K) {a b c d e f : ℤ}
    (hG : ∀ i j : Fin 4, traceBilin (X i).1 (X j).1 = (gram4 a b c d e f i j : K))
    (hdet_ne : det4 a b c d e f ≠ 0) :
    (∀ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) K,
      (∀ i : Fin 4, traceBilin Y₁ (X i).1 = traceBilin Y₂ (X i).1) → Y₁ = Y₂) ∧
    (∀ (Y : SL2 K) (v : Fin 4 → ℤ),
      (∀ i : Fin 4, traceBilin Y.1 (X i).1 = (v i : K)) →
      quad4 a b c d e f (v 0) (v 1) (v 2) (v 3) = 2 * det4 a b c d e f) := by
  let P : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ matCoord (X i).1 j
  let G : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ traceBilin (X i).1 (X j).1
  have hG_map : G = (gram4 a b c d e f).map (Int.castRingHom K) :=
    Matrix.ext fun i j ↦ hG i j
  have hdetG : G.det = (det4 a b c d e f : K) := by
    rw [hG_map]
    change ((Int.castRingHom K).mapMatrix (gram4 a b c d e f)).det = (det4 a b c d e f : K)
    rw [← RingHom.map_det, ← det4_eq_matrix_det]
    rfl
  have hdetK_ne : (det4 a b c d e f : K) ≠ 0 := fun h0 ↦
    hdet_ne (by
      have hC : ((det4 a b c d e f : ℤ) : ℂ) = 0 := congrArg Subtype.val h0
      exact_mod_cast hC)
  have hP_sq : P.det ^ 2 = (det4 a b c d e f : K) := by
    rw [← hdetG]
    have hfac : G = P * J4 K * Pᵀ := gram4_eq_P_J4_PT (fun i ↦ (X i).1)
    rw [hfac, Matrix.det_mul, Matrix.det_mul, J4_det, Matrix.det_transpose]
    ring
  have hP_ne : P.det ≠ 0 := fun h0 ↦ hdetK_ne (by rw [← hP_sq, h0]; ring)
  -- Express any `Y : M₂(K)` as `∑ i, w i • (X i).1`.
  have hspan : ∀ Y : Matrix (Fin 2) (Fin 2) K, ∃ w : Fin 4 → K, Y = ∑ i : Fin 4, w i • (X i).1 := by
    intro Y
    let w : Fin 4 → K := fun i ↦ P.det⁻¹ * ∑ k : Fin 4, matCoord Y k * P.adjugate k i
    have hwP : ∀ j : Fin 4, ∑ i : Fin 4, w i * P i j = matCoord Y j := by
      intro j
      calc ∑ i : Fin 4, w i * P i j
          = P.det⁻¹ * ∑ k : Fin 4, matCoord Y k * (∑ i : Fin 4, P.adjugate k i * P i j) := by
              simp only [w]
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = P.det⁻¹ * ∑ k : Fin 4, matCoord Y k * (if k = j then P.det else 0) := by
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hma := congrFun (congrFun (Matrix.adjugate_mul P) k) j
              simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (matCoord Y k * ·) hma
        _ = P.det⁻¹ * (matCoord Y j * P.det) := by simp
        _ = matCoord Y j := by field_simp [hP_ne]
    refine ⟨w, ?_⟩
    apply Matrix.ext; intro r c
    have h0 := hwP 0; have h1 := hwP 1; have h2 := hwP 2; have h3 := hwP 3
    fin_cases r <;> fin_cases c
    · simpa [P, matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h0.symm
    · simpa [P, matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h1.symm
    · simpa [P, matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h2.symm
    · simpa [P, matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h3.symm
  have hG_adj : ∀ i j : Fin 4,
      ∑ k : Fin 4, G i k * ((adj4 a b c d e f k j : ℤ) : K) =
        if i = j then (det4 a b c d e f : K) else 0 := by
    intro i j
    have hm := congrFun (congrFun (gram4_mul_adj4 a b c d e f) i) j
    have hmK := congrArg (Int.castRingHom K) hm
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_sum, map_mul] at hmK
    convert hmK using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show G i k = (gram4 a b c d e f i k : K) from hG i k]
      rfl
    · split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · intro Y₁ Y₂ hveq
    obtain ⟨w, hw⟩ := hspan (Y₁ - Y₂)
    have hv0 : ∀ j : Fin 4, ∑ i : Fin 4, w i * G i j = 0 := by
      intro j
      have hsub : traceBilin (Y₁ - Y₂) (X j).1 = 0 := by
        rw [traceBilin_sub_left, hveq j, sub_self]
      rw [hw, traceBilin_sum_left] at hsub
      simpa [G, traceBilin_smul_left] using hsub
    have hw0 : ∀ k : Fin 4, w k = 0 := by
      intro k
      have hsum : ∑ j : Fin 4,
          (∑ i : Fin 4, w i * G i j) * ((adj4 a b c d e f j k : ℤ) : K) = 0 := by
        simp [hv0]
      have hswap : ∑ j : Fin 4, (∑ i : Fin 4, w i * G i j) * ((adj4 a b c d e f j k : ℤ) : K) =
          w k * (det4 a b c d e f : K) := by
        calc ∑ j : Fin 4, (∑ i : Fin 4, w i * G i j) * ((adj4 a b c d e f j k : ℤ) : K)
            = ∑ i : Fin 4, w i * ∑ j : Fin 4, G i j * ((adj4 a b c d e f j k : ℤ) : K) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ i : Fin 4, w i * (if i = k then (det4 a b c d e f : K) else 0) := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hG_adj i k]
          _ = w k * (det4 a b c d e f : K) := by simp
      rw [hswap] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right hdetK_ne
    have hdiff : Y₁ - Y₂ = 0 := by rw [hw]; simp [hw0]
    exact sub_eq_zero.mp hdiff
  · intro Y v hv
    obtain ⟨w, hw⟩ := hspan Y.1
    have hv_w : ∀ j : Fin 4, (v j : K) = ∑ i : Fin 4, w i * G i j := by
      intro j
      rw [← hv j, hw, traceBilin_sum_left]
      simp [G, traceBilin_smul_left]
    have hquadK : ((quad4 a b c d e f (v 0) (v 1) (v 2) (v 3) : ℤ) : K) =
        ((2 * det4 a b c d e f : ℤ) : K) := by
      rw [quad4_eq_sum]
      push_cast
      have h1 : ∑ i : Fin 4, ∑ j : Fin 4, (v i : K) * (adj4 a b c d e f i j : K) * (v j : K) =
          (det4 a b c d e f : K) * ∑ r : Fin 4, w r * (v r : K) := by
        calc ∑ i : Fin 4, ∑ j : Fin 4, (v i : K) * (adj4 a b c d e f i j : K) * (v j : K)
            = ∑ j : Fin 4, (∑ i : Fin 4, (∑ r : Fin 4, w r * G r i) *
                (adj4 a b c d e f i j : K)) * (v j : K) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hv_w i]
          _ = ∑ j : Fin 4, (w j * (det4 a b c d e f : K)) * (v j : K) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                congr 1
                calc ∑ i : Fin 4, (∑ r : Fin 4, w r * G r i) * (adj4 a b c d e f i j : K)
                    = ∑ r : Fin 4, w r * ∑ i : Fin 4, G r i * (adj4 a b c d e f i j : K) := by
                        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ ↦ ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ ↦ by ring
                  _ = ∑ r : Fin 4, w r * (if r = j then (det4 a b c d e f : K) else 0) := by
                        refine Finset.sum_congr rfl fun r _ ↦ by rw [hG_adj r j]
                  _ = w j * (det4 a b c d e f : K) := by simp
          _ = (det4 a b c d e f : K) * ∑ j : Fin 4, w j * (v j : K) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ r : Fin 4, w r * (v r : K) = 2 := by
        have hself : traceBilin Y.1 Y.1 = 2 := by rw [traceBilin_self, Y.2, mul_one]
        rw [← hself]
        conv_rhs => arg 1; rw [hw]
        rw [traceBilin_sum_left]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [traceBilin_smul_left, traceBilin_symm, hv r]
      rw [h1, h2]; ring
    have hC : ((quad4 a b c d e f (v 0) (v 1) (v 2) (v 3) : ℤ) : ℂ) =
        ((2 * det4 a b c d e f : ℤ) : ℂ) := congrArg Subtype.val hquadK
    exact_mod_cast hC

/-- For three matrices `X : Fin 3 → SL2 K` with non-singular Gram matrix `gram3 a b c`, any
fourth matrix `Y : SL2 K` whose `4 × 4` Gram determinant vanishes lies in the `K`-span of `X`,
is uniquely determined by its inner products with `X`, and satisfies `quad3 = 2 * det3`. -/
lemma gram3_span_of_det4_zero {K : Subfield ℂ} (X : Fin 3 → SL2 K) {a b c : ℤ}
    (hG : ∀ i j : Fin 3, traceBilin (X i).1 (X j).1 = (gram3 a b c i j : K))
    (hdet_ne : det3 a b c ≠ 0) :
    (∀ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) K,
      (∃ w₁ : Fin 3 → K, Y₁ = ∑ i : Fin 3, w₁ i • (X i).1) →
      (∃ w₂ : Fin 3 → K, Y₂ = ∑ i : Fin 3, w₂ i • (X i).1) →
      (∀ i : Fin 3, traceBilin Y₁ (X i).1 = traceBilin Y₂ (X i).1) → Y₁ = Y₂) ∧
    (∀ (Y : SL2 K) (v : Fin 3 → ℤ),
      (∀ i : Fin 3, traceBilin Y.1 (X i).1 = (v i : K)) →
      (Matrix.of fun i j : Fin 4 ↦
        traceBilin
          (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K) (fun r : Fin 3 ↦ (X r).1) Y.1 i)
          (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K) (fun r : Fin 3 ↦ (X r).1) Y.1 j)).det =
        0 →
      (∃ w : Fin 3 → K, Y.1 = ∑ i : Fin 3, w i • (X i).1) ∧
      quad3 a b c (v 0) (v 1) (v 2) = 2 * det3 a b c) := by
  let G : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ traceBilin (X i).1 (X j).1
  have hdetK_ne : (det3 a b c : K) ≠ 0 := fun h0 ↦
    hdet_ne (by
      have hC : ((det3 a b c : ℤ) : ℂ) = 0 := congrArg Subtype.val h0
      exact_mod_cast hC)
  have hG_adj : ∀ i j : Fin 3,
      ∑ k : Fin 3, G i k * ((adj3 a b c k j : ℤ) : K) =
        if i = j then (det3 a b c : K) else 0 := by
    intro i j
    have hm := congrFun (congrFun (gram3_mul_adj3 a b c) i) j
    have hmK := congrArg (Int.castRingHom K) hm
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_sum, map_mul] at hmK
    convert hmK using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show G i k = (gram3 a b c i k : K) from hG i k]; rfl
    · split_ifs <;> simp
  have hli : ∀ w : Fin 3 → K, (∑ i : Fin 3, w i • (X i).1 = 0) → ∀ i : Fin 3, w i = 0 := by
    intro w hw i
    have hv0 : ∀ j : Fin 3, ∑ r : Fin 3, w r * G r j = 0 := by
      intro j
      have h0 : traceBilin (∑ r : Fin 3, w r • (X r).1) (X j).1 = 0 := by
        rw [hw]; unfold traceBilin; simp
      rw [traceBilin_sum_left] at h0
      simpa [G, traceBilin_smul_left] using h0
    have hsum : ∑ j : Fin 3, (∑ r : Fin 3, w r * G r j) * ((adj3 a b c j i : ℤ) : K) = 0 := by
      simp [hv0]
    have hswap : ∑ j : Fin 3, (∑ r : Fin 3, w r * G r j) * ((adj3 a b c j i : ℤ) : K) =
        w i * (det3 a b c : K) := by
      calc ∑ j : Fin 3, (∑ r : Fin 3, w r * G r j) * ((adj3 a b c j i : ℤ) : K)
          = ∑ r : Fin 3, w r * ∑ j : Fin 3, G r j * ((adj3 a b c j i : ℤ) : K) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ r : Fin 3, w r * (if r = i then (det3 a b c : K) else 0) := by
              refine Finset.sum_congr rfl fun r _ ↦ by rw [hG_adj r i]
        _ = w i * (det3 a b c : K) := by simp
    rw [hswap] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hdetK_ne
  refine ⟨?_, ?_⟩
  · rintro Y₁ Y₂ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩ hveq
    have hv0 : ∀ j : Fin 3, ∑ r : Fin 3, (w₁ r - w₂ r) * G r j = 0 := by
      intro j
      have h0 : traceBilin (∑ r : Fin 3, (w₁ r - w₂ r) • (X r).1) (X j).1 = 0 := by
        have hsub : ∑ r : Fin 3, (w₁ r - w₂ r) • (X r).1 =
            (∑ r : Fin 3, w₁ r • (X r).1) - (∑ r : Fin 3, w₂ r • (X r).1) := by
          simp [sub_smul, Finset.sum_sub_distrib]
        rw [hsub, traceBilin_sub_left, hveq j, sub_self]
      rw [traceBilin_sum_left] at h0
      simpa [G, traceBilin_smul_left] using h0
    have hw_eq : ∀ i : Fin 3, w₁ i = w₂ i := by
      intro i
      have hsum : ∑ j : Fin 3, (∑ r : Fin 3, (w₁ r - w₂ r) * G r j) *
          ((adj3 a b c j i : ℤ) : K) = 0 := by simp [hv0]
      have hswap : ∑ j : Fin 3, (∑ r : Fin 3, (w₁ r - w₂ r) * G r j) *
          ((adj3 a b c j i : ℤ) : K) = (w₁ i - w₂ i) * (det3 a b c : K) := by
        calc _ = ∑ r : Fin 3, (w₁ r - w₂ r) * ∑ j : Fin 3, G r j * ((adj3 a b c j i : ℤ) : K) := by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ r : Fin 3, (w₁ r - w₂ r) * (if r = i then (det3 a b c : K) else 0) := by
                refine Finset.sum_congr rfl fun r _ ↦ by rw [hG_adj r i]
          _ = (w₁ i - w₂ i) * (det3 a b c : K) := by simp
      rw [hswap] at hsum
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hdetK_ne)
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hw_eq i]
  · intro Y v hv hdet40
    let X4 : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
      Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K) (fun r : Fin 3 ↦ (X r).1) Y.1
    let P : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ matCoord (X4 i) j
    have hP0 : P.det = 0 := by
      have hsq : P.det ^ 2 = 0 := by
        have h1 : (Matrix.of fun i j ↦ traceBilin (X4 i) (X4 j)) = P * J4 K * Pᵀ :=
          gram4_eq_P_J4_PT X4
        have h2 := congrArg Matrix.det h1
        rw [hdet40, Matrix.det_mul, Matrix.det_mul, J4_det, Matrix.det_transpose] at h2
        linear_combination -h2
      exact sq_eq_zero_iff.mp hsq
    have hPT0 : Pᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hP0
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hPT0
    have hlin : ∑ i : Fin 4, u i • X4 i = 0 := by
      have hcoord : ∀ j : Fin 4, ∑ i : Fin 4, u i * matCoord (X4 i) j = 0 := fun j ↦ by
        have hj := congrFun hu_mul j
        simpa [Matrix.mulVec, dotProduct, P, mul_comm] using hj
      apply Matrix.ext; intro r c
      have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
      fin_cases r <;> fin_cases c
      · simpa [matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h0
      · simpa [matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h1
      · simpa [matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h2
      · simpa [matCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h3
    rw [Fin.sum_univ_castSucc] at hlin
    have hX4_cast : ∀ i : Fin 3, X4 i.castSucc = (X i).1 := fun i ↦ Fin.snoc_castSucc _ _ i
    have hX4_last : X4 (Fin.last 3) = Y.1 := Fin.snoc_last _ _
    simp_rw [hX4_cast, hX4_last] at hlin
    have hu3_ne : u (Fin.last 3) ≠ 0 := by
      intro hu3
      rw [hu3, zero_smul, add_zero] at hlin
      have h0 := hli (fun i ↦ u i.castSucc) hlin
      apply hu_ne
      funext i
      refine Fin.lastCases hu3 (fun j ↦ h0 j) i
    let w : Fin 3 → K := fun i ↦ -(u (Fin.last 3))⁻¹ * u i.castSucc
    have hw : Y.1 = ∑ i : Fin 3, w i • (X i).1 := by
      have h1 : u (Fin.last 3) • Y.1 = -(∑ i : Fin 3, u i.castSucc • (X i).1) :=
        eq_neg_of_add_eq_zero_right hlin
      have h2 := congrArg ((u (Fin.last 3))⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hu3_ne, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ ↦ by simp only [w, smul_smul, neg_mul, neg_smul]
    refine ⟨⟨w, hw⟩, ?_⟩
    have hv_w : ∀ j : Fin 3, (v j : K) = ∑ i : Fin 3, w i * G i j := by
      intro j
      rw [← hv j, hw, traceBilin_sum_left]
      simp [G, traceBilin_smul_left]
    have hquadK : ((quad3 a b c (v 0) (v 1) (v 2) : ℤ) : K) = ((2 * det3 a b c : ℤ) : K) := by
      rw [quad3_eq_sum]
      push_cast
      have h1 : ∑ i : Fin 3, ∑ j : Fin 3, (v i : K) * (adj3 a b c i j : K) * (v j : K) =
          (det3 a b c : K) * ∑ r : Fin 3, w r * (v r : K) := by
        calc ∑ i : Fin 3, ∑ j : Fin 3, (v i : K) * (adj3 a b c i j : K) * (v j : K)
            = ∑ j : Fin 3, (∑ i : Fin 3, (∑ r : Fin 3, w r * G r i) *
                (adj3 a b c i j : K)) * (v j : K) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hv_w i]
          _ = ∑ j : Fin 3, (w j * (det3 a b c : K)) * (v j : K) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                congr 1
                calc ∑ i : Fin 3, (∑ r : Fin 3, w r * G r i) * (adj3 a b c i j : K)
                    = ∑ r : Fin 3, w r * ∑ i : Fin 3, G r i * (adj3 a b c i j : K) := by
                        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ ↦ ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ ↦ by ring
                  _ = ∑ r : Fin 3, w r * (if r = j then (det3 a b c : K) else 0) := by
                        refine Finset.sum_congr rfl fun r _ ↦ by rw [hG_adj r j]
                  _ = w j * (det3 a b c : K) := by simp
          _ = (det3 a b c : K) * ∑ j : Fin 3, w j * (v j : K) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ r : Fin 3, w r * (v r : K) = 2 := by
        have hself : traceBilin Y.1 Y.1 = 2 := by rw [traceBilin_self, Y.2, mul_one]
        rw [← hself]
        conv_rhs => arg 1; rw [hw]
        rw [traceBilin_sum_left]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [traceBilin_smul_left, traceBilin_symm, hv r]
      rw [h1, h2]; ring
    have hC : ((quad3 a b c (v 0) (v 1) (v 2) : ℤ) : ℂ) = ((2 * det3 a b c : ℤ) : ℂ) :=
      congrArg Subtype.val hquadK
    exact_mod_cast hC

/-! ### Section 3: Singular `3 × 3` Gram lemma (`√(-3) ∉ K`) -/

/-- If `K ⊆ ℂ` avoids `√(-3)`, `g ∈ SL₂(K)` has `tr(g) = 1`, and `v ∈ M₂(K)` satisfies
`tr(v) = 0`, `det(v) = 0`, `tr(g * v) = 0`, then `v = 0`. -/
lemma nilpotent_trace_zero_eq_zero {K : Subfield ℂ}
    (h3 : ∀ x ∈ K, x ^ 2 ≠ (-3 : ℂ)) (g : SL2 K) (hg : Matrix.trace g.1 = 1)
    (v : Matrix (Fin 2) (Fin 2) K)
    (hv_tr : Matrix.trace v = 0) (hv_det : v.det = 0) (hgv_tr : Matrix.trace (g.1 * v) = 0) :
    v = 0 := by
  by_contra hv_ne
  have hex : ∃ i₀ j₀ : Fin 2, v i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hv0⟩ := hex
  have htr_v : v 0 0 + v 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hv_tr
  have hdet_v : v 0 0 * v 1 1 - v 0 1 * v 1 0 = 0 := by rwa [Matrix.det_fin_two] at hv_det
  have htr_gv : g.1 0 0 * v 0 0 + g.1 0 1 * v 1 0 + g.1 1 0 * v 0 1 + g.1 1 1 * v 1 1 = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] at hgv_tr
    linear_combination hgv_tr
  -- Produce `p : K` with `g.1 * v = p • v`.
  have heig : ∃ p : K, g.1 * v = p • v := by
    by_cases hv00 : v 0 0 = 0
    · have hv11 : v 1 1 = 0 := by linear_combination htr_v - hv00
      have hprod0 : v 0 1 * v 1 0 = 0 := by linear_combination -hdet_v + v 1 1 * hv00
      rcases mul_eq_zero.mp hprod0 with hv01 | hv10
      · have hv10_ne : v 1 0 ≠ 0 := by
          intro h10; apply hv_ne; apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;> simp [hv00, hv01, h10, hv11]
        have hg01 : g.1 0 1 = 0 := by
          have : g.1 0 1 * v 1 0 = 0 := by
            linear_combination htr_gv - g.1 0 0 * hv00 - g.1 1 0 * hv01 - g.1 1 1 * hv11
          exact (mul_eq_zero.mp this).resolve_right hv10_ne
        refine ⟨g.1 1 1, Matrix.ext fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hv00, hv01, hv11, hg01]
      · have hv01_ne : v 0 1 ≠ 0 := by
          intro h01; apply hv_ne; apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;> simp [hv00, h01, hv10, hv11]
        have hg10 : g.1 1 0 = 0 := by
          have : g.1 1 0 * v 0 1 = 0 := by
            linear_combination htr_gv - g.1 0 0 * hv00 - g.1 0 1 * hv10 - g.1 1 1 * hv11
          exact (mul_eq_zero.mp this).resolve_right hv01_ne
        refine ⟨g.1 0 0, Matrix.ext fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hv00, hv10, hv11, hg10]
    · refine ⟨(g.1 * v) 0 0 / v 0 0, Matrix.ext fun i j ↦ ?_⟩
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hv00]
      match i, j with
      | 0, 0 => simp only [Matrix.mul_apply, Fin.sum_univ_two]
      | 0, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination g.1 0 1 * hdet_v
      | 1, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -v 1 0 * htr_gv - g.1 1 0 * hdet_v +
          (g.1 1 0 * v 0 0 + g.1 1 1 * v 1 0) * htr_v
      | 1, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination v 0 0 * htr_gv - (g.1 0 0 * v 0 0 + g.1 0 1 * v 1 0) * htr_v
  obtain ⟨p, hgv_eq⟩ := heig
  have hch : g.1 * g.1 = g.1 - 1 := by rw [sl2_sq_eq_trace_sub_one, hg, one_smul]
  have hquad : (p ^ 2 - p + 1) • v = 0 := by
    have h1 : (g.1 * g.1) * v = (g.1 - 1) * v := by rw [hch]
    rw [Matrix.mul_assoc, hgv_eq, Matrix.mul_smul, hgv_eq, smul_smul, Matrix.sub_mul, hgv_eq,
      Matrix.one_mul] at h1
    apply Matrix.ext; intro i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  have hp_quad : p ^ 2 - p + 1 = 0 := by
    have hij := congrFun (congrFun hquad i₀) j₀
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
    exact (mul_eq_zero.mp hij).resolve_right hv0
  have hpC : (p : ℂ) ^ 2 - (p : ℂ) + 1 = 0 := by
    have hC := congrArg (Subtype.val : K → ℂ) hp_quad
    simpa using hC
  have hsq3 : ((p + p - 1 : K) : ℂ) ^ 2 = (-3 : ℂ) := by
    have hval : ((p + p - 1 : K) : ℂ) = (p : ℂ) + (p : ℂ) - 1 := by simp
    rw [hval]
    linear_combination 4 * hpC
  exact h3 ((p + p - 1 : K) : ℂ) (p + p - 1).2 hsq3

private lemma det3_eq_zero_cases {a b c : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (hc : c = -1 ∨ c = 0 ∨ c = 1)
    (hdet : det3 a b c = 0) :
    (a = -1 ∧ b = -1 ∧ c = -1) ∨ (a = -1 ∧ b = 1 ∧ c = 1) ∨
      (a = 1 ∧ b = -1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = -1) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp [det3] at hdet ⊢

/-- **Singular `3 × 3` rigidity**: over a subfield `K ⊆ ℂ` avoiding `√(-3)`, if `g, h ∈ SL₂(K)`
have `tr(g), tr(h), tr(g * h⁻¹) ∈ {-1, 0, 1}` and `det3 = 0`, then `tr(g) = ±1` and
`h = g⁻¹ ∨ h = negOneSL2 K * g⁻¹`. -/
lemma gram3_det_zero_imp_inv {K : Subfield ℂ}
    (h3 : ∀ x ∈ K, x ^ 2 ≠ (-3 : ℂ)) {g h : SL2 K} {a b c : ℤ}
    (ha : Matrix.trace g.1 = (a : K)) (hb : Matrix.trace h.1 = (b : K))
    (hc : Matrix.trace (g * h⁻¹).1 = (c : K))
    (ha_set : a = -1 ∨ a = 0 ∨ a = 1) (hb_set : b = -1 ∨ b = 0 ∨ b = 1)
    (hc_set : c = -1 ∨ c = 0 ∨ c = 1) (hdet0 : det3 a b c = 0) :
    (a = -1 ∨ a = 1) ∧ (h = g⁻¹ ∨ h = negOneSL2 K * g⁻¹) := by
  -- Helper for the normalized case `tr(g') = 1, tr(h') = 1, tr(g' * h'⁻¹) = -1`.
  have hnorm : ∀ g' h' : SL2 K,
      Matrix.trace g'.1 = 1 → Matrix.trace h'.1 = 1 → Matrix.trace (g' * h'⁻¹).1 = -1 →
      h' = g'⁻¹ := by
    intro g' h' hg' hh' hgh'
    let v : Matrix (Fin 2) (Fin 2) K := 1 - g'.1 - h'.1
    have hv_tr : Matrix.trace v = 0 := by
      simp only [v, Matrix.trace_sub, hg', hh']
      rw [← SpecialLinearGroup.coe_one, sl2_trace_one]; ring
    have hv_bilin : traceBilin v v = 0 := by
      have h1 : traceBilin (1 : Matrix (Fin 2) (Fin 2) K) 1 = 2 := by
        rw [traceBilin_self, Matrix.det_one, mul_one]
      have h2 : traceBilin (1 : Matrix (Fin 2) (Fin 2) K) g'.1 = 1 := by
        rw [traceBilin_symm]
        simpa [inv_one, mul_one] using (traceBilin_sl2 g' 1).trans (by simpa using hg')
      have h3' : traceBilin (1 : Matrix (Fin 2) (Fin 2) K) h'.1 = 1 := by
        rw [traceBilin_symm]
        simpa [inv_one, mul_one] using (traceBilin_sl2 h' 1).trans (by simpa using hh')
      have h4 : traceBilin g'.1 g'.1 = 2 := by rw [traceBilin_self, g'.2, mul_one]
      have h5 : traceBilin h'.1 h'.1 = 2 := by rw [traceBilin_self, h'.2, mul_one]
      have h6 : traceBilin g'.1 h'.1 = -1 := by rw [traceBilin_sl2, hgh']
      simp only [v, traceBilin_sub_left]
      rw [traceBilin_symm 1 (1 - g'.1 - h'.1), traceBilin_symm g'.1 (1 - g'.1 - h'.1),
        traceBilin_symm h'.1 (1 - g'.1 - h'.1)]
      simp only [traceBilin_sub_left]
      rw [h1, h2, h3', h4, h5, h6, traceBilin_symm g'.1 1, h2, traceBilin_symm h'.1 1, h3',
        traceBilin_symm h'.1 g'.1, h6]
      ring
    have hv_det : v.det = 0 := by
      rw [traceBilin_self] at hv_bilin
      have h2ne : (2 : K) ≠ 0 := fun h20 ↦ by
        have : (2 : ℂ) = 0 := congrArg Subtype.val h20; norm_num at this
      exact (mul_eq_zero.mp hv_bilin).resolve_left h2ne
    have hgv_tr : Matrix.trace (g'.1 * v) = 0 := by
      have h1 : Matrix.trace (g'.1 * v) =
          Matrix.trace g'.1 * Matrix.trace v - traceBilin g'.1 v := by
        unfold traceBilin
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have hgv_b : traceBilin g'.1 v = 0 := by
        rw [traceBilin_symm]
        simp only [v, traceBilin_sub_left]
        have h1' : traceBilin (1 : Matrix (Fin 2) (Fin 2) K) g'.1 = 1 := by
          rw [traceBilin_symm]
          simpa [inv_one, mul_one] using (traceBilin_sl2 g' 1).trans (by simpa using hg')
        have h4 : traceBilin g'.1 g'.1 = 2 := by rw [traceBilin_self, g'.2, mul_one]
        have h6 : traceBilin h'.1 g'.1 = -1 := by rw [traceBilin_symm, traceBilin_sl2, hgh']
        rw [h1', h4, h6]; ring
      rw [h1, hv_tr, hgv_b]; ring
    have hv0 : v = 0 := nilpotent_trace_zero_eq_zero h3 g' hg' v hv_tr hv_det hgv_tr
    have hadd := sl2_add_inv_eq_trace_smul g'
    rw [hg', one_smul] at hadd
    apply Subtype.ext
    have hv' : 1 - g'.1 - h'.1 = 0 := hv0
    calc h'.1 = (1 - g'.1) - (1 - g'.1 - h'.1) := by abel
      _ = 1 - g'.1 := by rw [hv', sub_zero]
      _ = (g'⁻¹).1 := by rw [← hadd]; abel
  rcases det3_eq_zero_cases ha_set hb_set hc_set hdet0 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- (-1, -1, -1): apply `hnorm` to `(-g, -h)`
    refine ⟨Or.inl rfl, Or.inl ?_⟩
    have h1 := hnorm (negOneSL2 K * g) (negOneSL2 K * h)
      (by rw [negOneSL2_trace, ha]; simp) (by rw [negOneSL2_trace, hb]; simp) (by
        have hni : (negOneSL2 K)⁻¹ = negOneSL2 K := inv_eq_of_mul_eq_one_right (negOneSL2_sq K)
        have : (negOneSL2 K * g) * (negOneSL2 K * h)⁻¹ = g * h⁻¹ := by
          rw [_root_.mul_inv_rev, hni, mul_assoc, ← mul_assoc g, negOneSL2_comm (g * h⁻¹),
            ← mul_assoc, negOneSL2_sq, one_mul]
        rw [this, hc]; simp)
    have hni : (negOneSL2 K)⁻¹ = negOneSL2 K := inv_eq_of_mul_eq_one_right (negOneSL2_sq K)
    rw [_root_.mul_inv_rev, hni, negOneSL2_comm g⁻¹] at h1
    exact mul_left_cancel h1
  · -- (-1, 1, 1): apply `hnorm` to `(-g, h)`
    refine ⟨Or.inl rfl, Or.inr ?_⟩
    have h1 := hnorm (negOneSL2 K * g) h
      (by rw [negOneSL2_trace, ha]; simp) (by rw [hb]; simp) (by
        rw [mul_assoc, negOneSL2_trace, hc]; simp)
    have hni : (negOneSL2 K)⁻¹ = negOneSL2 K := inv_eq_of_mul_eq_one_right (negOneSL2_sq K)
    rw [_root_.mul_inv_rev, hni, negOneSL2_comm g⁻¹] at h1
    exact h1
  · -- (1, -1, 1): apply `hnorm` to `(g, -h)`
    refine ⟨Or.inr rfl, Or.inr ?_⟩
    have h1 := hnorm g (negOneSL2 K * h)
      (by rw [ha]; simp) (by rw [negOneSL2_trace, hb]; simp) (by
        have hni : (negOneSL2 K)⁻¹ = negOneSL2 K := inv_eq_of_mul_eq_one_right (negOneSL2_sq K)
        have : g * (negOneSL2 K * h)⁻¹ = negOneSL2 K * (g * h⁻¹) := by
          rw [_root_.mul_inv_rev, hni, ← mul_assoc, negOneSL2_comm (g * h⁻¹)]
        rw [this, negOneSL2_trace, hc]; simp)
    calc h = negOneSL2 K * (negOneSL2 K * h) := by rw [← mul_assoc, negOneSL2_sq, one_mul]
      _ = negOneSL2 K * g⁻¹ := by rw [h1]
  · -- (1, 1, -1): apply `hnorm` to `(g, h)`
    exact ⟨Or.inr rfl, Or.inl (hnorm g h (by rw [ha]; simp) (by rw [hb]; simp) (by rw [hc]; simp))⟩

end KappaPred.TraceGram
