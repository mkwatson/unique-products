/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Collision

/-!
# Specialization at `n = 2`: the complex-trace extremal principle on `SL₂(ℂ)`

This file proves the exact identity `μ_F(h) = ‖tr h‖ / 2` for every `h ∈ SL₂(ℂ)` (including `±I`)
and recovers all four complex-trace theorems on `SL₂(ℂ)`.
-/

@[expose] public section

namespace MuPoly

open Matrix

section SL2C

/-- Cayley–Hamilton identity for `2 × 2` matrices over `ℂ`. -/
lemma cayley_hamilton_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ^ 2 - (Matrix.trace M) • M + (Matrix.det M) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

/-- Proved version of `MuPoly.muF_sl2C`. -/
theorem muF_sl2C_proved (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    muF h.toGL = ‖Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ)‖ / 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (h : Matrix (Fin 2) (Fin 2) ℂ)
  have hval : (h.toGL : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
  let P : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C (Matrix.trace M) * Polynomial.X + Polynomial.C 1
  have hPann : Polynomial.aeval M P = 0 := by
    have hch := cayley_hamilton_fin2 M
    have hdet : Matrix.det M = 1 := h.prop
    rw [hdet] at hch
    simpa [P, Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using hch
  have hdvd : minpoly ℂ M ∣ P := minpoly.dvd ℂ M hPann
  have hPmon : P.Monic := by
    dsimp [P]
    monicity!
  have hPdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  have hdeg_le : (minpoly ℂ M).natDegree ≤ 2 := by
    have := Polynomial.natDegree_le_of_dvd hdvd hPmon.ne_zero
    omega
  have hdeg_ge : 1 ≤ (minpoly ℂ M).natDegree := natDegree_minpoly_pos (by omega) M
  by_cases hdeg1 : (minpoly ℂ M).natDegree = 1
  · obtain ⟨α, hα⟩ := exists_minpoly_eq_X_sub_C_of_natDegree_eq_one hdeg1
    have hMα : M = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := eq_smul_one_of_minpoly_deg_one hα
    have hdet : α ^ 2 = 1 := by
      have h1 : Matrix.det M = 1 := h.prop
      rw [hMα, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
      exact h1
    have hnorm : ‖α‖ = 1 := by
      have hsq : ‖α‖ ^ 2 = 1 := by
        rw [← norm_pow, hdet, norm_one]
      nlinarith [norm_nonneg α]
    have htr : Matrix.trace M = 2 * α := by
      rw [hMα, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [smul_eq_mul, mul_comm]
    rw [muF_eq_of_minpoly_deg_one_proved (by omega) h.toGL (by simpa [hval] using hα),
      hnorm, inv_one, max_self]
    change 1 = ‖Matrix.trace M‖ / 2
    rw [htr, norm_mul, hnorm, mul_one]
    norm_num
  · have hdeg2 : (minpoly ℂ M).natDegree = 2 := by omega
    have hmeq : minpoly ℂ M = P :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly_matrix_monic M) hPmon hdvd
        (by rw [hPdeg, hdeg2])).symm
    rw [muF_eq_of_minpoly_quad (by omega) h.toGL (s := Matrix.trace M) (p := 1) hmeq]
    norm_num
    rfl

/-- Proved version of `MuPoly.sl2C_diffuse_of_trace_ge_two`. -/
theorem sl2C_diffuse_of_trace_ge_two_proved
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    Collision.Diffuse Γ := by
  let f : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    Matrix.SpecialLinearGroup.toGL
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg Units.val hab
  let Γ' : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) := Γ.map f
  have hdiff' : Collision.Diffuse Γ' := by
    apply diffuse_of_muF_ge_one_proved (by omega) Γ'
    · intro x hx α _ hval
      obtain ⟨g, hgΓ, hfg⟩ := x.2
      have hgx : (⟨g, hgΓ⟩ : Γ) ≠ 1 := by
        intro hg1
        apply hx
        apply Subtype.ext
        rw [← hfg, show g = 1 from congrArg Subtype.val hg1, map_one]
        rfl
      have hM : (g : Matrix (Fin 2) (Fin 2) ℂ) = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have : (f g : Matrix (Fin 2) (Fin 2) ℂ) = (x.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
          congrArg Units.val hfg
        simpa [f] using this.trans hval
      have hα2 : α ^ 2 = 1 := by
        have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := g.prop
        rw [hM, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
        exact hdet
      have hg2 : (⟨g, hgΓ⟩ : Γ) ^ 2 = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        change (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 1
        rw [hM, smul_pow, one_pow, hα2, one_smul]
      exact hgx (hno2 ⟨g, hgΓ⟩ hg2)
    · intro x hx
      obtain ⟨g, hgΓ, hfg⟩ := x.2
      have hgx : (⟨g, hgΓ⟩ : Γ) ≠ 1 := by
        intro hg1
        apply hx
        apply Subtype.ext
        rw [← hfg, show g = 1 from congrArg Subtype.val hg1, map_one]
        rfl
      have hmu_eq : muF (x : Matrix.GeneralLinearGroup (Fin 2) ℂ) =
          ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)‖ / 2 := by
        rw [← hfg]
        exact muF_sl2C_proved g
      rw [hmu_eq]
      have h2 := htr ⟨g, hgΓ⟩ hgx
      linarith
  let φ : Γ →* Γ' :=
    { toFun := fun g ↦ ⟨f g.1, ⟨g.1, g.2, rfl⟩⟩
      map_one' := by apply Subtype.ext; exact map_one f
      map_mul' := fun a b ↦ by apply Subtype.ext; exact map_mul f a.1 b.1 }
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (hf_inj (congrArg Subtype.val hab))
  exact Collision.Diffuse.of_injective φ hφ_inj

/-- Proved version of `MuPoly.sl2C_uniqueProds_of_trace_ge_two`. -/
theorem sl2C_uniqueProds_of_trace_ge_two_proved
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    UniqueProds Γ := by
  have : Collision.Diffuse Γ := sl2C_diffuse_of_trace_ge_two_proved Γ hno2 htr
  exact Collision.Diffuse.toUniqueProds

/-- Proved version of `MuPoly.sl2C_ravel_trace_lt_two`. -/
theorem sl2C_ravel_trace_lt_two_proved
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    {A : Finset Γ} (hA : Collision.IsRavel A) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 := by
  by_contra hno
  push Not at hno
  have hdiff := sl2C_diffuse_of_trace_ge_two_proved Γ hno2 hno
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff) A hA

/-- Proved version of `MuPoly.sl2C_not_uniqueProds_trace_lt_two`. -/
theorem sl2C_not_uniqueProds_trace_lt_two_proved
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (hnu : ¬ UniqueProds Γ) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 := by
  by_contra hno
  push Not at hno
  exact hnu (sl2C_uniqueProds_of_trace_ge_two_proved Γ hno2 hno)

end SL2C

end MuPoly
end
