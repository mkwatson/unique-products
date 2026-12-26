/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Basic
public import Order.Hyperbolic3.Extremal.Padic.Dichotomy
public import Order.Hyperbolic3.Extremal.Padic.Collision

/-!
# Exact `SL₂(K)` trace formula, Bruhat–Tits tree hyperbolicity, and the ultrametric equality locus

This file specializes the non-archimedean minimal-polynomial dichotomy to `SL₂(K)`:

* `muUltra_sl2_of_nonscalar_proved`: for every non-scalar `h ∈ SL₂(K)`, `μ_∞(h) = ‖tr h‖` in every
  residue characteristic.
* `muUltra_sl2_proved`: when `‖(2 : K)‖ = 1`, `μ_∞(h) = ‖tr h‖` for every `h ∈ SL₂(K)`.
* `sl2_diffuse_of_one_lt_norm_trace_proved` and `sl2_uniqueProds_of_one_lt_norm_trace_proved`:
  purely hyperbolic subgroups (`1 < ‖tr g‖` for `g ≠ 1`) are diffuse and have `UniqueProds` in
  every residue characteristic.
* `sl2_integral_collision_equality_proved`: unit-trace subgroups over odd-residue-characteristic
  fields force every maximizer collision into the exact ultrametric equality locus.
-/

@[expose] public section

namespace PadicMu

open Matrix

section SL2

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- Cayley–Hamilton quadratic relation for any `2 × 2` matrix in `SL₂(K)`:
`h² - (tr h) • h + 1 = 0`. -/
lemma sl2_cayley_hamilton (h : Matrix.SpecialLinearGroup (Fin 2) K) :
    Polynomial.aeval (h : Matrix (Fin 2) (Fin 2) K)
      (Polynomial.X ^ 2 - Polynomial.C (Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)) *
        Polynomial.X + Polynomial.C (1 : K)) = 0 := by
  have hdet : (h : Matrix (Fin 2) (Fin 2) K) 0 0 * (h : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (h : Matrix (Fin 2) (Fin 2) K) 0 1 * (h : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    have := h.prop
    rw [Matrix.det_fin_two] at this
    exact this
  ext i j
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace,
    Matrix.diag, Matrix.zero_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, zero_ne_one, mul_zero, add_zero,
      zero_mul]
    calc _ = 1 - ((h : Matrix (Fin 2) (Fin 2) K) 0 0 * (h : Matrix (Fin 2) (Fin 2) K) 1 1 -
          (h : Matrix (Fin 2) (Fin 2) K) 0 1 * (h : Matrix (Fin 2) (Fin 2) K) 1 0) := by ring
      _ = 1 - 1 := by rw [hdet]
      _ = 0 := sub_self 1
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
    ring
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero, zero_mul,
      mul_one, zero_add]
    calc _ = 1 - ((h : Matrix (Fin 2) (Fin 2) K) 0 0 * (h : Matrix (Fin 2) (Fin 2) K) 1 1 -
          (h : Matrix (Fin 2) (Fin 2) K) 0 1 * (h : Matrix (Fin 2) (Fin 2) K) 1 0) := by ring
      _ = 1 - 1 := by rw [hdet]
      _ = 0 := sub_self 1

omit [IsUltrametricDist K] in
/-- Every non-scalar `h ∈ SL₂(K)` has minimal polynomial `X² - C (tr h) * X + C 1`. -/
lemma sl2_minpoly_of_nonscalar (h : Matrix.SpecialLinearGroup (Fin 2) K)
    (hns : 2 ≤ (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree) :
    minpoly K (h : Matrix (Fin 2) (Fin 2) K) =
      Polynomial.X ^ 2 - Polynomial.C (Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)) *
        Polynomial.X + Polynomial.C (1 : K) := by
  let q : Polynomial K :=
    Polynomial.X ^ 2 - Polynomial.C (Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)) *
      Polynomial.X + Polynomial.C (1 : K)
  have hq_deg : q.natDegree = 2 := by
    dsimp [q]
    compute_degree!
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg]
    simp [q, Polynomial.coeff_one]
  have hdvd : minpoly K (h : Matrix (Fin 2) (Fin 2) K) ∣ q :=
    minpoly.dvd K _ (sl2_cayley_hamilton h)
  have hdeg_le : (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree ≤ 2 := by
    have := Polynomial.natDegree_le_of_dvd hdvd hq_monic.ne_zero
    omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly_matrix_monic (h : Matrix (Fin 2) (Fin 2) K)) hq_monic hdvd
    (by omega)).symm

/-- **Exact `SL₂(K)` formula for non-scalar elements (all residue characteristics).** -/
theorem muUltra_sl2_of_nonscalar_proved
    (h : Matrix.SpecialLinearGroup (Fin 2) K)
    (hns : 2 ≤ (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree) :
    muUltra h.toGL = ‖Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)‖ := by
  have hm : minpoly K ((h.toGL : Matrix.GeneralLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) =
      Polynomial.X ^ 2 - Polynomial.C (Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)) *
        Polynomial.X + Polynomial.C (1 : K) := sl2_minpoly_of_nonscalar h hns
  rw [muUltra_eq_of_minpoly_deg_two_proved (n := 2) (by omega) h.toGL hm,
    norm_one, max_self, div_one]

/-- **Exact `SL₂(K)` formula in odd residue characteristic.** -/
theorem muUltra_sl2_proved
    (h2 : ‖(2 : K)‖ = 1)
    (h : Matrix.SpecialLinearGroup (Fin 2) K) :
    muUltra h.toGL = ‖Matrix.trace (h : Matrix (Fin 2) (Fin 2) K)‖ := by
  by_cases hns : 2 ≤ (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree
  · exact muUltra_sl2_of_nonscalar_proved h hns
  · have hpos : 0 < (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree :=
      natDegree_minpoly_pos (by omega) _
    have hdeg1 : (minpoly K (h : Matrix (Fin 2) (Fin 2) K)).natDegree = 1 := by omega
    obtain ⟨α, hm⟩ := exists_minpoly_eq_X_sub_C_of_natDegree_eq_one hdeg1
    have hmat : (h : Matrix (Fin 2) (Fin 2) K) = α • (1 : Matrix (Fin 2) (Fin 2) K) :=
      eq_smul_one_of_minpoly_deg_one hm
    have hdet : α ^ 2 = 1 := by
      have hd := h.prop
      rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
      exact hd
    have hnormα : ‖α‖ = 1 := by
      have hsq : ‖α‖ ^ 2 = 1 := by
        rw [← norm_pow, hdet, norm_one]
      nlinarith [norm_nonneg α]
    have hm_gl : minpoly K ((h.toGL : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) = Polynomial.X - Polynomial.C α := hm
    rw [muUltra_eq_of_minpoly_deg_one_proved (n := 2) (by omega) h.toGL hm_gl,
      hnormα, inv_one, max_self]
    have htr : Matrix.trace (h : Matrix (Fin 2) (Fin 2) K) = (2 : K) * α := by
      rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
      norm_cast
    rw [htr, norm_mul, h2, hnormα, mul_one]

/-- **Bruhat–Tits Tree Hyperbolicity Diffuseness Theorem.** -/
theorem sl2_diffuse_of_one_lt_norm_trace_proved
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ, g ≠ 1 →
      1 < ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖) :
    Collision.Diffuse Γ := by
  let f : Matrix.SpecialLinearGroup (Fin 2) K →* Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.SpecialLinearGroup.toGL
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg Units.val hab
  let Γ' : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) := Γ.map f
  have hdiff' : Collision.Diffuse Γ' := by
    refine diffuse_of_one_lt_muUltra_proved (n := 2) (by omega) Γ' ?_
    rintro ⟨_, g, hgΓ, rfl⟩ hgne
    have hg1 : (⟨g, hgΓ⟩ : Γ) ≠ 1 := by
      intro h1
      apply hgne
      apply Subtype.ext
      have hg_eq : g = 1 := congrArg Subtype.val h1
      simp [hg_eq]
    have hlt : 1 < ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) K)‖ := htr ⟨g, hgΓ⟩ hg1
    have hns : 2 ≤ (minpoly K (g : Matrix (Fin 2) (Fin 2) K)).natDegree := by
      by_contra hnot
      have hpos : 0 < (minpoly K (g : Matrix (Fin 2) (Fin 2) K)).natDegree :=
        natDegree_minpoly_pos (by omega) _
      have hdeg1 : (minpoly K (g : Matrix (Fin 2) (Fin 2) K)).natDegree = 1 := by omega
      obtain ⟨α, hm⟩ := exists_minpoly_eq_X_sub_C_of_natDegree_eq_one hdeg1
      have hmat : (g : Matrix (Fin 2) (Fin 2) K) = α • (1 : Matrix (Fin 2) (Fin 2) K) :=
        eq_smul_one_of_minpoly_deg_one hm
      have hdet : α ^ 2 = 1 := by
        have hd := g.prop
        rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
        exact hd
      have hnormα : ‖α‖ = 1 := by
        have hsq : ‖α‖ ^ 2 = 1 := by rw [← norm_pow, hdet, norm_one]
        nlinarith [norm_nonneg α]
      have htr_eq : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) = (2 : K) * α := by
        rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
        norm_cast
      have htr_le : ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) K)‖ ≤ 1 := by
        rw [htr_eq, norm_mul, hnormα, mul_one]
        simpa using norm_natCast_le_one (K := K) 2
      linarith
    simpa [f] using (muUltra_sl2_of_nonscalar_proved g hns).symm ▸ hlt
  let φ : Γ →* Γ' :=
    { toFun := fun g ↦ ⟨f g.1, g.1, g.2, rfl⟩
      map_one' := by ext; simp [f]
      map_mul' := fun a b ↦ by ext; simp [f] }
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  exact Collision.Diffuse.of_injective φ hφ_inj

/-- **Bruhat–Tits Tree Hyperbolicity Unique-Product Corollary.** -/
theorem sl2_uniqueProds_of_one_lt_norm_trace_proved
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ, g ≠ 1 →
      1 < ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖) :
    UniqueProds Γ := by
  have : Collision.Diffuse Γ := sl2_diffuse_of_one_lt_norm_trace_proved Γ htr
  exact Collision.Diffuse.toUniqueProds (G := Γ)

/-- **Ultrametric equality locus for unit-trace `SL₂(K)` subgroups.** -/
theorem sl2_integral_collision_equality_proved
    (h2 : ‖(2 : K)‖ = 1)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ,
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖ = 1)
    (u v : Matrix.GeneralLinearGroup (Fin 2) K)
    {A B : Finset Γ} {a₀ b₀ a₁ b₁ : Γ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      maxNorm ((u * (a * b : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) ≤
      maxNorm ((u * (a₀ * b₀ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K))
    (hcoll : a₁ * b₁ = a₀ * b₀) :
    max (maxNorm ((u * (a₁ * b₀ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K))
        (maxNorm ((u * (a₀ * b₁ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K)) =
      maxNorm ((u * (a₀ * b₀ : Γ).1.toGL * v : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) := by
  apply le_antisymm
  · exact max_le (hmax a₁ ha₁ b₀ hb₀) (hmax a₀ ha₀ b₁ hb₁)
  · let step : Γ := a₀⁻¹ * a₁
    have hmu1 : muUltra step.1.toGL = 1 := by
      rw [muUltra_sl2_proved h2 step.1, htr step]
    let a' : Matrix.GeneralLinearGroup (Fin 2) K := u * a₀.1.toGL
    let b' : Matrix.GeneralLinearGroup (Fin 2) K := b₀.1.toGL * v
    have hratio : 1 ≤ maxExtremalRatio step.1.toGL a' b' := by
      rw [← hmu1]
      exact muUltra_le_maxExtremalRatio step.1.toGL a' b'
    have h1 : a' * step.1.toGL * b' = u * (a₁ * b₀ : Γ).1.toGL * v := by
      simp only [a', b', step, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      group
    have hinv_step : step⁻¹ = b₁ * b₀⁻¹ := by
      have hst : a₁⁻¹ * a₀ = b₁ * b₀⁻¹ := by
        calc a₁⁻¹ * a₀ = a₁⁻¹ * (a₀ * b₀) * b₀⁻¹ := by group
          _ = a₁⁻¹ * (a₁ * b₁) * b₀⁻¹ := by rw [← hcoll]
          _ = b₁ * b₀⁻¹ := by group
      simpa [step, _root_.mul_inv_rev] using hst
    have h2' : a' * step.1.toGL⁻¹ * b' = u * (a₀ * b₁ : Γ).1.toGL * v := by
      have hinv_coe : step.1.toGL⁻¹ = (b₁ * b₀⁻¹ : Γ).1.toGL := by
        rw [← map_inv, ← Subgroup.coe_inv, hinv_step]
      rw [hinv_coe]
      simp only [a', b', Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      group
    have h0 : a' * b' = u * (a₀ * b₀ : Γ).1.toGL * v := by
      simp only [a', b', Subgroup.coe_mul, map_mul]
      group
    have hpos : 0 < maxNorm ((a' * b' : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) := maxNorm_gl_pos (by omega) (a' * b')
    unfold maxExtremalRatio at hratio
    rw [one_le_div hpos] at hratio
    simpa only [h1, h2', h0] using hratio

end SL2

end PadicMu
end
