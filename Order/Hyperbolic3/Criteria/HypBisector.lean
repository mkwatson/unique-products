module

public import Order.Hyperbolic3.Criteria.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact `ℍ^{n+1}` Bisector Separation Threshold

This module proves `hypBisector_iff` and `kr_prop45_counterexample` from Section 2 of
`Order.Hyperbolic3.Criteria.Statement`, establishing that an axial isometry `γ(y, y₀) = (e^ℓ A y, e^ℓ y₀)` (`ℓ > 0`,
`A ∈ O(n)`) of real hyperbolic space `ℍ^{n+1}` satisfies Bowditch's bisector separation property
if and only if `1 + ‖A - I‖_op² / 2 ≤ cosh ℓ`, and providing the explicit counterexample to the
published converse of Kionke–Raimbault (Doc. Math. 21 (2016), Proposition 4.5).
-/

@[expose] public section

namespace HyperbolicUP.Proof

open Matrix Real

section HypBisector

private lemma ortho_transpose_mul_self {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A.1ᵀ * A.1 = 1 := by
  have h : A.1ᴴ * A.1 = 1 := (Unitary.mem_iff.mp A.2).1
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma ortho_inv_eq_transpose {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A⁻¹).1 = A.1ᵀ := by
  have h1 : A.1ᵀ * A.1 = 1 := ortho_transpose_mul_self A
  have h2 : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  calc (A⁻¹).1 = 1 * (A⁻¹).1 := (Matrix.one_mul _).symm
    _ = (A.1ᵀ * A.1) * (A⁻¹).1 := by rw [h1]
    _ = A.1ᵀ * (A.1 * (A⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = A.1ᵀ := by rw [h2, Matrix.mul_one]

private lemma toEuclideanLin_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanLin M v) i = M.mulVec v i :=
  rfl

private lemma toEuclideanLin_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) v = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  ext i
  simp [toEuclideanLin_entry, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i
  simp

private lemma toEuclideanLin_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M - N) v = Matrix.toEuclideanLin M v - Matrix.toEuclideanLin N v := by
  ext i
  simp [toEuclideanLin_entry]

private lemma inner_toEuclideanLin_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin M v) = inner ℝ (Matrix.toEuclideanLin Mᵀ u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_entry,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_ortho {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toEuclideanLin A.1 u) (Matrix.toEuclideanLin A.1 v) = inner ℝ u v := by
  rw [inner_toEuclideanLin_right, ← toEuclideanLin_mul, ortho_transpose_mul_self A,
    toEuclideanLin_one]

private lemma norm_ortho {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A.1 u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_ortho]

private lemma inner_diff_ortho {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toEuclideanLin (A.1 - 1) x) (Matrix.toEuclideanLin (A.1 - 1) y) =
      2 * inner ℝ x y - inner ℝ x (Matrix.toEuclideanLin A.1 y) -
        inner ℝ x (Matrix.toEuclideanLin (A⁻¹).1 y) := by
  have hswap : inner ℝ (Matrix.toEuclideanLin A.1 x) y =
      inner ℝ x (Matrix.toEuclideanLin (A⁻¹).1 y) := by
    rw [real_inner_comm, inner_toEuclideanLin_right, ← ortho_inv_eq_transpose, real_inner_comm]
  rw [toEuclideanLin_sub, toEuclideanLin_sub, toEuclideanLin_one, toEuclideanLin_one,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_ortho, hswap]
  ring

private lemma hypCosh_scaled_ortho {n : ℕ} (k : ℝ) (hk : 0 < k)
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (x₀ y₀ : ℝ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    2 * x₀ * y₀ * hypCosh x (k • Matrix.toEuclideanLin A.1 y) x₀ (k * y₀) =
      k⁻¹ * (‖x‖ ^ 2 + x₀ ^ 2) + k * (‖y‖ ^ 2 + y₀ ^ 2) -
        2 * inner ℝ x (Matrix.toEuclideanLin A.1 y) := by
  unfold hypCosh
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hk.le, norm_ortho, inner_smul_right]
  have hden : 2 * x₀ * (k * y₀) ≠ 0 := by positivity
  have hk0 : k ≠ 0 := hk.ne'
  have hx0 : x₀ ≠ 0 := hx₀.ne'
  have hy0 : y₀ ≠ 0 := hy₀.ne'
  field_simp [hden, hk0, hx0, hy0]
  ring

private lemma hypCosh_base {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (x₀ y₀ : ℝ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    2 * x₀ * y₀ * hypCosh x y x₀ y₀ =
      (‖x‖ ^ 2 + x₀ ^ 2) + (‖y‖ ^ 2 + y₀ ^ 2) - 2 * inner ℝ x y := by
  unfold hypCosh
  rw [norm_sub_sq_real]
  have hden : 2 * x₀ * y₀ ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma one_lt_cosh_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 1 < Real.cosh ℓ := by
  have hexp : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hpos : 0 < Real.exp ℓ := Real.exp_pos ℓ
  rw [Real.cosh_eq, Real.exp_neg]
  have hsq : 0 < (Real.exp ℓ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp)
  have hmul : 2 * Real.exp ℓ < Real.exp ℓ ^ 2 + 1 := by linarith
  have hdiv : (Real.exp ℓ ^ 2 + 1) / (2 * Real.exp ℓ) =
      (Real.exp ℓ + (Real.exp ℓ)⁻¹) / 2 := by
    field_simp [hpos.ne']
  rw [← hdiv]
  exact (one_lt_div (by positivity)).mpr hmul

/-- **Exact `ℍⁿ` Bisector Separation Theorem (correcting Kionke–Raimbault, Doc. Math. 21 (2016),
Proposition 4.5).** -/
theorem hypBisector_iff {n : ℕ} (_hn : 1 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    HypBisectorSep n ℓ A ↔ 1 + (absRotation A) ^ 2 / 2 ≤ Real.cosh ℓ := by
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (A.1 - (1 : Matrix (Fin n) (Fin n) ℝ))).toContinuousLinearMap
  have hD_norm : ‖D‖ = absRotation A := rfl
  have hcosh_gt : 1 < Real.cosh ℓ := one_lt_cosh_of_pos hℓ
  have hk_pos : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hki_pos : 0 < Real.exp (-ℓ) := Real.exp_pos (-ℓ)
  have hk_sum : Real.exp ℓ + Real.exp (-ℓ) = 2 * Real.cosh ℓ := by
    rw [Real.cosh_eq]; ring
  constructor
  · -- Necessity: if `cosh ℓ < 1 + ‖D‖² / 2`, pick `w` with `‖w‖ = 1` and `2(cosh ℓ - 1) < ‖D w‖²`.
    intro hsep
    by_contra hlt
    push Not at hlt
    let c : ℝ := Real.sqrt (2 * (Real.cosh ℓ - 1))
    have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = 2 * (Real.cosh ℓ - 1) := Real.sq_sqrt (by linarith)
    have hD_gt_c : c < ‖D‖ := by
      have hsq : c ^ 2 < ‖D‖ ^ 2 := by rw [hD_norm, hc_sq]; linarith
      nlinarith [norm_nonneg D]
    have hex : ∃ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ < ‖D v‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖D‖ ≤ c := ContinuousLinearMap.opNorm_le_bound D hc_nonneg hall
      exact not_lt_of_ge hle hD_gt_c
    obtain ⟨v, hv⟩ := hex
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, mul_zero] at hv
      exact lt_irrefl 0 hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hDw_gt : 2 * (Real.cosh ℓ - 1) < ‖D w‖ ^ 2 := by
      have hDw : c < ‖D w‖ := by
        rw [show D w = ‖v‖⁻¹ • D v from map_smul D ‖v‖⁻¹ v, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hv_pos.le)]
        exact (lt_inv_mul_iff₀ hv_pos).mpr (by simpa [mul_comm] using hv)
      rw [← hc_sq]
      nlinarith [norm_nonneg (D w)]
    have hinner_Aw : inner ℝ w (Matrix.toEuclideanLin A.1 w) = 1 - ‖D w‖ ^ 2 / 2 := by
      have h1 : ‖D w‖ ^ 2 = ‖Matrix.toEuclideanLin A.1 w - w‖ ^ 2 := by
        dsimp [D]
        rw [toEuclideanLin_sub, toEuclideanLin_one]
      rw [norm_sub_sq_real, norm_ortho, hw_norm,
        real_inner_comm w (Matrix.toEuclideanLin A.1 w)] at h1
      linarith
    have hinner_Aiw : inner ℝ w (Matrix.toEuclideanLin (A⁻¹).1 w) = 1 - ‖D w‖ ^ 2 / 2 := by
      rw [ortho_inv_eq_transpose, real_inner_comm, ← inner_toEuclideanLin_right, hinner_Aw]
    let gap : ℝ := ‖D w‖ ^ 2 - 2 * (Real.cosh ℓ - 1)
    have hgap_pos : 0 < gap := sub_pos.mpr hDw_gt
    let ε : ℝ := Real.sqrt (gap / (4 * (Real.cosh ℓ - 1)))
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hgap_pos (by linarith))
    have hε_sq : ε ^ 2 = gap / (4 * (Real.cosh ℓ - 1)) :=
      Real.sq_sqrt (div_nonneg hgap_pos.le (by linarith))
    have hlt_sep := hsep (-w) w ε ε hε_pos hε_pos
    have hbase := hypCosh_base (-w) w ε ε hε_pos hε_pos
    have hplus := hypCosh_scaled_ortho (Real.exp ℓ) hk_pos A (-w) w ε ε hε_pos hε_pos
    have hminus := hypCosh_scaled_ortho (Real.exp (-ℓ)) hki_pos A⁻¹ (-w) w ε ε hε_pos hε_pos
    have hbase' : 2 * ε * ε * hypCosh (-w) w ε ε = 2 * (1 + ε ^ 2) + 2 := by
      rw [hbase, norm_neg, hw_norm, inner_neg_left, real_inner_self_eq_norm_sq, hw_norm]
      ring
    have hplus' :
        2 * ε * ε * hypCosh (-w) (Real.exp ℓ • Matrix.toEuclideanLin A.1 w) ε (Real.exp ℓ * ε) =
          2 * Real.cosh ℓ * (1 + ε ^ 2) + 2 - ‖D w‖ ^ 2 := by
      rw [hplus, norm_neg, hw_norm, inner_neg_left, hinner_Aw, ← Real.exp_neg]
      have hsum : Real.exp (-ℓ) * (1 ^ 2 + ε ^ 2) + Real.exp ℓ * (1 ^ 2 + ε ^ 2) =
          (Real.exp ℓ + Real.exp (-ℓ)) * (1 + ε ^ 2) := by ring
      rw [hsum, hk_sum]
      ring
    have hminus' :
        2 * ε * ε *
          hypCosh (-w) (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 w) ε (Real.exp (-ℓ) * ε) =
          2 * Real.cosh ℓ * (1 + ε ^ 2) + 2 - ‖D w‖ ^ 2 := by
      rw [hminus, norm_neg, hw_norm, inner_neg_left, hinner_Aiw,
        show (Real.exp (-ℓ))⁻¹ = Real.exp ℓ by rw [Real.exp_neg, inv_inv]]
      have hsum : Real.exp ℓ * (1 ^ 2 + ε ^ 2) + Real.exp (-ℓ) * (1 ^ 2 + ε ^ 2) =
          (Real.exp ℓ + Real.exp (-ℓ)) * (1 + ε ^ 2) := by ring
      rw [hsum, hk_sum]
      ring
    have hneg_diff : 2 * Real.cosh ℓ * (1 + ε ^ 2) + 2 - ‖D w‖ ^ 2 < 2 * (1 + ε ^ 2) + 2 := by
      have h1 : 2 * (Real.cosh ℓ - 1) * ε ^ 2 = gap / 2 := by
        rw [hε_sq]
        have hne : Real.cosh ℓ - 1 ≠ 0 := by linarith
        field_simp [hne]
        ring
      dsimp [gap] at h1
      linarith
    have h2ε : 0 < 2 * ε * ε := by positivity
    have hle1 : hypCosh (-w) (Real.exp ℓ • Matrix.toEuclideanLin A.1 w) ε (Real.exp ℓ * ε) ≤
        hypCosh (-w) w ε ε :=
      (lt_of_mul_lt_mul_left (by rw [hplus', hbase']; exact hneg_diff) h2ε.le).le
    have hle2 :
        hypCosh (-w) (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 w) ε (Real.exp (-ℓ) * ε) ≤
        hypCosh (-w) w ε ε :=
      (lt_of_mul_lt_mul_left (by rw [hminus', hbase']; exact hneg_diff) h2ε.le).le
    exact not_lt_of_ge (max_le hle1 hle2) hlt_sep
  · -- Sufficiency: average `hypCosh(x, γ y)` and `hypCosh(x, γ⁻¹ y)` and apply Cauchy–Schwarz.
    intro hbound x y x₀ y₀ hx₀ hy₀
    have hbase := hypCosh_base x y x₀ y₀ hx₀ hy₀
    have hplus := hypCosh_scaled_ortho (Real.exp ℓ) hk_pos A x y x₀ y₀ hx₀ hy₀
    have hminus := hypCosh_scaled_ortho (Real.exp (-ℓ)) hki_pos A⁻¹ x y x₀ y₀ hx₀ hy₀
    have hsum_eq :
        2 * x₀ * y₀ *
          (hypCosh x (Real.exp ℓ • Matrix.toEuclideanLin A.1 y) x₀ (Real.exp ℓ * y₀) +
           hypCosh x (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 y) x₀ (Real.exp (-ℓ) * y₀) -
           2 * hypCosh x y x₀ y₀) =
        2 * (Real.cosh ℓ - 1) * (‖x‖ ^ 2 + x₀ ^ 2 + ‖y‖ ^ 2 + y₀ ^ 2) +
          2 * inner ℝ (D x) (D y) := by
      have h1 :
          2 * x₀ * y₀ *
            (hypCosh x (Real.exp ℓ • Matrix.toEuclideanLin A.1 y) x₀ (Real.exp ℓ * y₀) +
             hypCosh x (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 y) x₀ (Real.exp (-ℓ) * y₀) -
             2 * hypCosh x y x₀ y₀) =
          (2 * x₀ * y₀ *
            hypCosh x (Real.exp ℓ • Matrix.toEuclideanLin A.1 y) x₀ (Real.exp ℓ * y₀)) +
          (2 * x₀ * y₀ *
            hypCosh x (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 y) x₀ (Real.exp (-ℓ) * y₀)) -
          2 * (2 * x₀ * y₀ * hypCosh x y x₀ y₀) := by ring
      rw [h1, hplus, hminus, hbase, ← Real.exp_neg,
        show (Real.exp (-ℓ))⁻¹ = Real.exp ℓ by rw [Real.exp_neg, inv_inv]]
      have hinner : inner ℝ (D x) (D y) =
          2 * inner ℝ x y - inner ℝ x (Matrix.toEuclideanLin A.1 y) -
            inner ℝ x (Matrix.toEuclideanLin (A⁻¹).1 y) := inner_diff_ortho A x y
      rw [hinner, Real.cosh_eq]
      ring
    have hcs : -(inner ℝ (D x) (D y)) ≤ (‖D‖ ^ 2 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h1 : -(inner ℝ (D x) (D y)) ≤ |inner ℝ (D x) (D y)| := neg_le_abs _
      have h2 : |inner ℝ (D x) (D y)| ≤ ‖D x‖ * ‖D y‖ := abs_real_inner_le_norm (D x) (D y)
      have h3 : ‖D x‖ * ‖D y‖ ≤ (‖D‖ * ‖x‖) * (‖D‖ * ‖y‖) :=
        mul_le_mul (D.le_opNorm x) (D.le_opNorm y) (norm_nonneg _) (by positivity)
      have h4 : (‖D‖ * ‖x‖) * (‖D‖ * ‖y‖) ≤ (‖D‖ ^ 2 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖D‖]
      linarith
    have hpos_z : 0 < 2 * (Real.cosh ℓ - 1) * (x₀ ^ 2 + y₀ ^ 2) := by positivity
    have hge_xy : (‖D‖ ^ 2 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
        (Real.cosh ℓ - 1) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hxy : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
      have hb : ‖D‖ ^ 2 / 2 ≤ Real.cosh ℓ - 1 := by rw [hD_norm]; linarith
      exact mul_le_mul_of_nonneg_right hb hxy
    have htot_pos :
        0 < 2 * x₀ * y₀ *
          (hypCosh x (Real.exp ℓ • Matrix.toEuclideanLin A.1 y) x₀ (Real.exp ℓ * y₀) +
           hypCosh x (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 y) x₀ (Real.exp (-ℓ) * y₀) -
           2 * hypCosh x y x₀ y₀) := by
      rw [hsum_eq]
      linarith
    have h2xy : 0 < 2 * x₀ * y₀ := by positivity
    have havg_pos :
        0 < hypCosh x (Real.exp ℓ • Matrix.toEuclideanLin A.1 y) x₀ (Real.exp ℓ * y₀) +
          hypCosh x (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 y) x₀ (Real.exp (-ℓ) * y₀) -
          2 * hypCosh x y x₀ y₀ :=
      lt_of_mul_lt_mul_left (by simpa [mul_zero] using htot_pos) h2xy.le
    rcases le_total
      (hypCosh x (Real.exp ℓ • Matrix.toEuclideanLin A.1 y) x₀ (Real.exp ℓ * y₀))
      (hypCosh x (Real.exp (-ℓ) • Matrix.toEuclideanLin (A⁻¹).1 y) x₀ (Real.exp (-ℓ) * y₀))
      with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

private lemma absRotation_rot90 : absRotation rot90 = Real.sqrt 2 := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (rot90.1 - (1 : Matrix (Fin 2) (Fin 2) ℝ))).toContinuousLinearMap
  change ‖D‖ = Real.sqrt 2
  have hnorm_v : ∀ v : EuclideanSpace ℝ (Fin 2), ‖D v‖ = Real.sqrt 2 * ‖v‖ := by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp [D, rot90]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound D (Real.sqrt_nonneg 2) fun v ↦ (hnorm_v v).le
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hle := D.le_opNorm e₀
    rw [hnorm_v e₀, he₀, mul_one, mul_one] at hle
    exact hle

/-- **Explicit counterexample to the published converse of Kionke–Raimbault Proposition 4.5.** -/
theorem kr_prop45_counterexample :
    let ℓ := Real.log (2 + Real.sqrt 3)
    0 < ℓ ∧ HypBisectorSep 2 ℓ rot90 ∧ Real.cosh ℓ < 1 + absRotation rot90 := by
  dsimp only
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : 1 < 2 + Real.sqrt 3 := by linarith
  have hℓ : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos hgt1
  have hcosh : Real.cosh (Real.log (2 + Real.sqrt 3)) = 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith)]
    have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
      inv_eq_of_mul_eq_one_right hprod
    rw [hinv]
    ring
  have hrot : absRotation rot90 = Real.sqrt 2 := absRotation_rot90
  refine ⟨hℓ, ?_, ?_⟩
  · rw [hypBisector_iff (by norm_num) hℓ rot90, hrot, hcosh,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [hcosh, hrot]
    have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end HypBisector

end HyperbolicUP.Proof
end
