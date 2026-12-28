/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Statement

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Helper lemmas for the `ℤ²` dichotomy in `SL₃(ℤ)` (Theorem 3)

Contains the rational invariant-splitting reduction (`no_rat_simple_root`) and the unipotency
deduction for elements with reducible rational characteristic polynomial
(`unipotent_of_not_irreducible`).
-/

@[expose] public section

namespace Z2Z.Dichotomy

open Matrix Polynomial Z2Z.RankOne Module

lemma sl3MapMatrix_mul (R : Type*) [CommRing R]
    (M N : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    sl3MapMatrix R (M * N) = sl3MapMatrix R M * sl3MapMatrix R N := by
  ext i j
  simp [sl3MapMatrix, Matrix.mul_apply, Fin.sum_univ_three]

lemma sl3MapMatrix_one (R : Type*) [CommRing R] :
    sl3MapMatrix R 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3MapMatrix]

lemma sl3MapMatrix_det (R : Type*) [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    (sl3MapMatrix R M).det = 1 := by
  change ((Int.castRingHom R).mapMatrix M.1).det = 1
  rw [← RingHom.map_det, M.2, map_one]

/-- Casting an integer vector to `ℚ³`. -/
def intVecToRat (v : Fin 3 → ℤ) : Fin 3 → ℚ :=
  fun i => (v i : ℚ)

lemma intVecToRat_add (u v : Fin 3 → ℤ) :
    intVecToRat (u + v) = intVecToRat u + intVecToRat v := by
  ext i; simp [intVecToRat]

lemma intVecToRat_smul (c : ℤ) (v : Fin 3 → ℤ) :
    intVecToRat (c • v) = (c : ℚ) • intVecToRat v := by
  ext i; simp [intVecToRat]

lemma intVecToRat_mulVec (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    intVecToRat (M.1.mulVec v) = (sl3MapMatrix ℚ M).mulVec (intVecToRat v) := by
  ext i
  simp [intVecToRat, sl3MapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma rat_den_mul_self (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  conv_lhs => arg 2; rw [← Rat.num_div_den q]
  exact mul_div_cancel₀ _ hd

/-- Clear denominators of a rational vector in `ℚ³` to obtain a nonzero integer multiple. -/
lemma exists_pos_int_smul_eq_intVec (v : Fin 3 → ℚ) :
    ∃ (d : ℕ) (w : Fin 3 → ℤ), 0 < d ∧ (d : ℚ) • v = intVecToRat w := by
  let d : ℕ := (v 0).den * (v 1).den * (v 2).den
  have hd : 0 < d := mul_pos (mul_pos (v 0).den_pos (v 1).den_pos) (v 2).den_pos
  refine ⟨d, fun i => (v i).num * ((d / (v i).den : ℕ) : ℤ), hd, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, intVecToRat, Int.cast_mul, Int.cast_natCast]
  have hdvd : (v i).den ∣ d := by
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have hcast : ((v i).den : ℚ) * ((d / (v i).den : ℕ) : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [← hcast]
  linear_combination ((d / (v i).den : ℕ) : ℚ) * rat_den_mul_self (v i)

/-- A `3 × 3` matrix over a field with determinant `0` has a nonzero kernel vector. -/
lemma exists_mulVec_eq_zero_of_det_eq_zero {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} (hdet : A.det = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ A.mulVec v = 0 := by
  by_contra hno
  push Not at hno
  have hinj : Function.Injective A.mulVecLin := by
    intro w₁ w₂ hw
    by_contra hne
    have hsub : A.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hw
    exact hno (w₁ - w₂) (sub_ne_zero.mpr hne) hsub
  have hbij : Function.Bijective A.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofBijective A.mulVecLin hbij
  let Q : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => e.symm (Pi.single j 1) i)
  have hAQ : A * Q = 1 := by
    ext i j
    have hqcol : Q.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) := by
      ext k; simp [Q, Matrix.mulVec_single]
    have hcol : (A * Q).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hqcol]
      exact e.apply_symm_apply (Pi.single j 1)
    have := congrFun hcol i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have h1 := congrArg Matrix.det hAQ
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- A `3 × 3` matrix over a field with a nonzero kernel vector has determinant `0`. -/
lemma det_eq_zero_of_exists_mulVec_eq_zero {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} {v : Fin 3 → K} (hv : v ≠ 0) (hAv : A.mulVec v = 0) :
    A.det = 0 := by
  by_contra hne
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hne
  have h1 : (A⁻¹ * A).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec] at h1
  exact hv h1

/-- From three linearly independent vectors `u₀, u₁, u₂` in `K³` (`K` a field), construct an
invertible transition matrix `P` whose columns are `u₀, u₁, u₂` and its matrix inverse `Q`. -/
lemma exists_transition_matrix {K : Type*} [Field K] {u₀ u₁ u₂ : Fin 3 → K}
    (hli : LinearIndependent K ![u₀, u₁, u₂]) :
    let P : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => ![u₀, u₁, u₂] j i)
    ∃ Q : Matrix (Fin 3) (Fin 3) K, P * Q = 1 ∧ Q * P = 1 ∧ P.det ≠ 0 := by
  intro P
  have hP_mulVec : ∀ w : Fin 3 → K, P.mulVec w = w 0 • u₀ + w 1 • u₁ + w 2 • u₂ := by
    intro w; ext i
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hinj : Function.Injective P.mulVecLin := by
    intro w₁ w₂ hw
    have hsub : P.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hw
    rw [hP_mulVec] at hsub
    have hc := Fintype.linearIndependent_iff.mp hli (w₁ - w₂)
      (by simpa [Fin.sum_univ_three, add_assoc] using hsub)
    exact sub_eq_zero.mp (funext hc)
  have hbij : Function.Bijective P.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofBijective P.mulVecLin hbij
  let Q : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => e.symm (Pi.single j 1) i)
  have hPQ : P * Q = 1 := by
    ext i j
    have hqcol : Q.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) := by
      ext k; simp [Q, Matrix.mulVec_single]
    have hcol : (P * Q).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hqcol]
      exact e.apply_symm_apply (Pi.single j 1)
    have := congrFun hcol i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hQP : Q * P = 1 := by
    have hdetP : P.det ≠ 0 := by
      intro h0; have h1 := congrArg Matrix.det hPQ
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
    have hQeq : Q = P⁻¹ := by
      calc Q = (P⁻¹ * P) * Q := by
            rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hdetP), Matrix.one_mul]
        _ = P⁻¹ * (P * Q) := by rw [Matrix.mul_assoc]
        _ = P⁻¹ := by rw [hPQ, Matrix.mul_one]
    rw [hQeq, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hdetP)]
  have hdetP : P.det ≠ 0 := by
    intro h0; have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  exact ⟨Q, hPQ, hQP, hdetP⟩

/-- A matrix `M : M₃(ℚ)` having a `2`-dimensional eigenspace for eigenvalue `r` has
`(X - C r)^2 ∣ M.charpoly`. -/
lemma sq_X_sub_C_dvd_charpoly_of_finrank_eigenspace_ge_two
    (M : Matrix (Fin 3) (Fin 3) ℚ) (r : ℚ)
    (h2 : 2 ≤ Module.finrank ℚ
      (LinearMap.ker ((M - r • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVecLin))) :
    (X - C r) ^ 2 ∣ M.charpoly := by
  set V := LinearMap.ker ((M - r • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVecLin)
  let bV := Module.Free.chooseBasis ℚ V
  have hcardV : 2 ≤ Fintype.card (Module.Free.ChooseBasisIndex ℚ V) := by
    rwa [← Module.finrank_eq_card_basis bV]
  obtain ⟨i₀, i₁, hi01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card (Module.Free.ChooseBasisIndex ℚ V) by omega)
  let u₀ : Fin 3 → ℚ := (bV i₀).1
  let u₁ : Fin 3 → ℚ := (bV i₁).1
  have hu01_li : LinearIndependent ℚ ![u₀, u₁] := by
    have hliV := bV.linearIndependent.comp (fun j : Fin 2 => if j = 0 then i₀ else i₁)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all [hi01.symm])
    have hliQ := hliV.map' V.subtype V.ker_subtype
    convert hliQ using 1
    ext j; fin_cases j <;> rfl
  have hu0_eig : M.mulVec u₀ = r • u₀ := by
    have hmem : (M - r • 1).mulVec u₀ = 0 := (bV i₀).2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmem
    exact sub_eq_zero.mp hmem
  have hu1_eig : M.mulVec u₁ = r • u₁ := by
    have hmem : (M - r • 1).mulVec u₁ = 0 := (bV i₁).2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmem
    exact sub_eq_zero.mp hmem
  have hspan_lt : Submodule.span ℚ {u₀, u₁} < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range ![u₀, u₁])) = 2 := by
      rw [finrank_span_eq_card hu01_li, Fintype.card_fin]
    have hrange : Set.range ![u₀, u₁] = {u₀, u₁} := by
      ext x; simp; tauto
    rw [hrange, htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨u₂, -, hu₂_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
  have hli3 : LinearIndependent ℚ ![u₀, u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • u₀ + g 1 • u₁ + g 2 • u₂ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2ne
      apply hu₂_not
      have h2eq : u₂ = (-(g 0 / g 2)) • u₀ + (-(g 1 / g 2)) • u₁ := by
        ext k
        have hk := congrFun hsum k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
        field_simp [h2ne]; linarith
      rw [h2eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have h01 : g 0 • u₀ + g 1 • u₁ = 0 := by
      rw [hg2, zero_smul, add_zero] at hsum; exact hsum
    have h01' := Fintype.linearIndependent_iff.mp hu01_li ![g 0, g 1]
      (by simpa [Fin.sum_univ_two] using h01)
    intro i; fin_cases i
    · exact h01' 0
    · exact h01' 1
    · exact hg2
  set P : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of (fun i j => ![u₀, u₁, u₂] j i)
  obtain ⟨Q, hPQ, hQP, _⟩ := exists_transition_matrix hli3
  set N : Matrix (Fin 3) (Fin 3) ℚ := Q * M * P
  have hchar : M.charpoly = N.charpoly := by
    calc M.charpoly = (P * (Q * M)).charpoly := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      _ = ((Q * M) * P).charpoly := Matrix.charpoly_mul_comm P (Q * M)
  have hPcol : ∀ j : Fin 3, P.mulVec (Pi.single j 1) = ![u₀, u₁, u₂] j := by
    intro j; ext i; simp [P, Matrix.mulVec_single]
  have hcol0 : ∀ i : Fin 3, N i 0 = if i = 0 then r else 0 := by
    have hP0 : P.mulVec (Pi.single 0 1) = u₀ := hPcol 0
    have hcol : N.mulVec (Pi.single 0 1) = r • Pi.single 0 1 := by
      dsimp only [N]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hu0_eig, Matrix.mulVec_smul,
        ← hP0, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    intro i
    have := congrFun hcol i
    simpa [Matrix.mulVec_single, Pi.single_apply, eq_comm] using this
  have hcol1 : ∀ i : Fin 3, N i 1 = if i = 1 then r else 0 := by
    have hP1 : P.mulVec (Pi.single 1 1) = u₁ := hPcol 1
    have hcol : N.mulVec (Pi.single 1 1) = r • Pi.single 1 1 := by
      dsimp only [N]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1, hu1_eig, Matrix.mulVec_smul,
        ← hP1, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    intro i
    have := congrFun hcol i
    simpa [Matrix.mulVec_single, Pi.single_apply, eq_comm] using this
  rw [hchar]
  refine ⟨X - C (N 2 2), ?_⟩
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, hcol0, hcol1, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, map_zero]
  ring

/-- Key reduction: no `Δ ≅ ℤ² ≤ SL₃(ℤ)` can contain an element `δ` whose rational characteristic
polynomial has a simple rational root `r`. -/
theorem no_rat_simple_root
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    {δ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hδ : δ ∈ Δ)
    {r : ℚ} {q : Polynomial ℚ}
    (hfac : (sl3MapMatrix ℚ δ).charpoly = (X - C r) * q)
    (hq : q.eval r ≠ 0) : False := by
  obtain ⟨eΔ⟩ := hΔ
  set M := sl3MapMatrix ℚ δ
  set q₁ := q /ₘ (X - C r)
  have hq_div : q = (X - C r) * q₁ + C (q.eval r) := by
    have h1 := Polynomial.modByMonic_add_div q (X - C r)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
    exact h1.symm.trans (add_comm _ _)
  set c := (q.eval r)⁻¹
  have hc : c * q.eval r = 1 := inv_mul_cancel₀ hq
  set P₁ : Matrix (Fin 3) (Fin 3) ℚ := c • Polynomial.aeval M q
  set P₂ : Matrix (Fin 3) (Fin 3) ℚ := 1 - P₁
  have hchM : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  have hMP1 : (M - r • (1 : Matrix (Fin 3) (Fin 3) ℚ)) * P₁ = 0 := by
    have h1 : (M - r • 1) * Polynomial.aeval M q = 0 := by
      have := hchM
      rw [hfac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at this
      exact this
    rw [Matrix.mul_smul, h1, smul_zero]
  have hqP2 : Polynomial.aeval M q * P₂ = 0 := by
    have hP2_eq : P₂ = (-(c)) • ((M - r • 1) * Polynomial.aeval M q₁) := by
      have heval := congrArg (Polynomial.aeval M) hq_div
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at heval
      have hscale := congrArg (fun X => c • X) heval
      simp only [smul_add, smul_smul, hc, one_smul] at hscale
      change 1 - c • Polynomial.aeval M q = _
      rw [hscale]
      simp [neg_smul, sub_eq_add_neg, add_comm]
    rw [hP2_eq, Matrix.mul_smul, ← Matrix.mul_assoc]
    have h1 : Polynomial.aeval M q * (M - r • 1) = 0 := by
      have := hchM
      rw [hfac, mul_comm, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at this
      exact this
    rw [h1, Matrix.zero_mul, smul_zero]
  let V₁ : Submodule ℚ (Fin 3 → ℚ) :=
    LinearMap.ker ((M - r • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVecLin)
  let V₂ : Submodule ℚ (Fin 3 → ℚ) :=
    LinearMap.ker ((Polynomial.aeval M q).mulVecLin)
  have hcompl : IsCompl V₁ V₂ := by
    constructor
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      have hv1' : (M - r • 1).mulVec v = 0 := hv₁
      have hv2' : (Polynomial.aeval M q).mulVec v = 0 := hv₂
      have hP1v : P₁.mulVec v = 0 := by simp [P₁, Matrix.smul_mulVec, hv2']
      have hP2v : P₂.mulVec v = 0 := by
        have hP2_eq : P₂ = (-(c)) • (Polynomial.aeval M q₁ * (M - r • 1)) := by
          have heval := congrArg (Polynomial.aeval M) hq_div
          simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one] at heval
          have hcomm_q1 : (M - r • 1) * Polynomial.aeval M q₁ =
              Polynomial.aeval M q₁ * (M - r • 1) := by
            have h := congrArg (Polynomial.aeval M) (mul_comm (X - C r) q₁)
            simpa [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
              Algebra.algebraMap_eq_smul_one] using h
          rw [hcomm_q1] at heval
          have hscale := congrArg (fun X => c • X) heval
          simp only [smul_add, smul_smul, hc, one_smul] at hscale
          change 1 - c • Polynomial.aeval M q = _
          rw [hscale]
          simp [neg_smul, sub_eq_add_neg, add_comm]
        rw [hP2_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv1', Matrix.mulVec_zero, smul_zero]
      have hsum : P₁.mulVec v + P₂.mulVec v = v := by
        rw [← Matrix.add_mulVec]; simp [P₂]
      rw [hP1v, hP2v, add_zero] at hsum
      exact hsum.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨P₁.mulVec v, ?_, P₂.mulVec v, ?_, ?_⟩
      · change (M - r • 1).mulVec (P₁.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, hMP1, Matrix.zero_mulVec]
      · change (Polynomial.aeval M q).mulVec (P₂.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, hqP2, Matrix.zero_mulVec]
      · rw [← Matrix.add_mulVec]; simp [P₂]
  have hsum_dim : Module.finrank ℚ V₁ + Module.finrank ℚ V₂ = 3 := by
    have h := (Submodule.prodEquivOfIsCompl V₁ V₂ hcompl).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h
    exact h
  have hdim1_ge : 1 ≤ Module.finrank ℚ V₁ := by
    by_contra h0
    have hV1_bot : V₁ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hdet0 : (r • (1 : Matrix (Fin 3) (Fin 3) ℚ) - M).det = 0 := by
      have heval := congrArg (Polynomial.eval r) hfac
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul] at heval
      rw [Matrix.eval_charpoly] at heval
      have hsc : Matrix.scalar (Fin 3) r = r • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [← hsc]
      exact heval
    have hdet0' : (M - r • (1 : Matrix (Fin 3) (Fin 3) ℚ)).det = 0 := by
      have : M - r • (1 : Matrix (Fin 3) (Fin 3) ℚ) = -(r • 1 - M) := by abel
      rw [this, Matrix.det_neg, Fintype.card_fin]
      simp [hdet0]
    obtain ⟨v, hv0, hMv⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet0'
    have hvV1 : v ∈ V₁ := hMv
    rw [hV1_bot, Submodule.mem_bot] at hvV1
    exact hv0 hvV1
  have hdim1_le : Module.finrank ℚ V₁ ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ Module.finrank ℚ V₁ := by omega
    have hdvd := sq_X_sub_C_dvd_charpoly_of_finrank_eigenspace_ge_two M r h2
    rw [hfac, sq] at hdvd
    have hdvd_q : (X - C r) ∣ q :=
      (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero r)).mp hdvd
    exact hq (Polynomial.dvd_iff_isRoot.mp hdvd_q)
  have hdim1 : Module.finrank ℚ V₁ = 1 := by omega
  have hdim2 : Module.finrank ℚ V₂ = 2 := by omega
  have hcomm_mat : ∀ γ ∈ Δ, sl3MapMatrix ℚ γ * M = M * sl3MapMatrix ℚ γ := by
    intro γ hγ
    have hcomm_sub : (⟨γ, hγ⟩ : Δ) * ⟨δ, hδ⟩ = ⟨δ, hδ⟩ * ⟨γ, hγ⟩ := by
      apply eΔ.injective
      rw [map_mul, map_mul, mul_comm]
    have hcomm_sl : γ * δ = δ * γ := congrArg Subtype.val hcomm_sub
    rw [← sl3MapMatrix_mul, ← sl3MapMatrix_mul, hcomm_sl]
  have hV1_inv : ∀ γ ∈ Δ, ∀ v ∈ V₁, (sl3MapMatrix ℚ γ).mulVec v ∈ V₁ := by
    intro γ hγ v hv
    change (M - r • 1).mulVec ((sl3MapMatrix ℚ γ).mulVec v) = 0
    have hv' : (M - r • 1).mulVec v = 0 := hv
    have hcomm' : (M - r • 1) * sl3MapMatrix ℚ γ = sl3MapMatrix ℚ γ * (M - r • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hcomm_mat γ hγ]
    rw [Matrix.mulVec_mulVec, hcomm', ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  have hV2_inv : ∀ γ ∈ Δ, ∀ v ∈ V₂, (sl3MapMatrix ℚ γ).mulVec v ∈ V₂ := by
    intro γ hγ v hv
    change (Polynomial.aeval M q).mulVec ((sl3MapMatrix ℚ γ).mulVec v) = 0
    have hv' : (Polynomial.aeval M q).mulVec v = 0 := hv
    have hcomm_poly : ∀ p : Polynomial ℚ,
        Polynomial.aeval M p * sl3MapMatrix ℚ γ = sl3MapMatrix ℚ γ * Polynomial.aeval M p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, Matrix.add_mul, Matrix.mul_add, ih₁, ih₂]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul]
        congr 1
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, Matrix.mul_assoc, ← hcomm_mat γ hγ, ← Matrix.mul_assoc, ihn,
            Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, hcomm_poly q, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  let L : Submodule ℤ (Fin 3 → ℤ) :=
    { carrier := {w | intVecToRat w ∈ V₂}
      add_mem' := fun ha hb => by
        change intVecToRat (_ + _) ∈ V₂
        rw [intVecToRat_add]; exact V₂.add_mem ha hb
      zero_mem' := by
        change intVecToRat 0 ∈ V₂
        have : intVecToRat 0 = 0 := by ext i; simp [intVecToRat]
        rw [this]; exact V₂.zero_mem
      smul_mem' := fun c w hw => by
        change intVecToRat (c • w) ∈ V₂
        rw [intVecToRat_smul]; exact V₂.smul_mem (c : ℚ) hw }
  obtain ⟨nL, ⟨bL⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin 3)) L
  have hnL : nL = 2 := by
    have hli_Q : LinearIndependent ℚ (fun i : Fin nL => (⟨intVecToRat (bL i).1, (bL i).2⟩ : V₂)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let D : ℕ := ∏ i, (g i).den
      have hD_pos : 0 < D := Finset.prod_pos fun i _ => (g i).den_pos
      have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      let gZ : Fin nL → ℤ := fun i => (g i).num * ((D / (g i).den : ℕ) : ℤ)
      have hgZ_cast : ∀ i, (gZ i : ℚ) = (D : ℚ) * g i := by
        intro i
        have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hcast : ((g i).den : ℚ) * ((D / (g i).den : ℕ) : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        dsimp only [gZ]
        simp only [Int.cast_mul, Int.cast_natCast]
        rw [← hcast]
        linear_combination -((D / (g i).den : ℕ) : ℚ) * rat_den_mul_self (g i)
      have hsumZ : ∑ i, gZ i • bL i = 0 := by
        apply Subtype.ext
        ext k
        have hgk := congrFun (congrArg Subtype.val hg) k
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hgk
        have hmulD : (D : ℚ) * (∑ i, g i * intVecToRat (bL i).1 k) = 0 := by
          rw [hgk, mul_zero]
        rw [Finset.mul_sum] at hmulD
        have hsum_cast : ((∑ i, gZ i * (bL i).1 k : ℤ) : ℚ) = 0 := by
          push_cast
          convert hmulD using 2 with i
          rw [hgZ_cast i]; simp [intVecToRat]; ring
        have hsum_int : ∑ i, gZ i * (bL i).1 k = 0 := by exact_mod_cast hsum_cast
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using hsum_int
      have hgZ0 := Fintype.linearIndependent_iff.mp bL.linearIndependent gZ hsumZ
      intro i
      have h1 : (D : ℚ) * g i = 0 := by rw [← hgZ_cast i, hgZ0 i, Int.cast_zero]
      exact (mul_eq_zero.mp h1).resolve_left hD_ne
    have hle2 : nL ≤ 2 := by
      have := hli_Q.fintype_card_le_finrank
      simpa [hdim2] using this
    have hspan_top : Submodule.span ℚ
        (Set.range (fun i : Fin nL => (⟨intVecToRat (bL i).1, (bL i).2⟩ : V₂))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨d, w, hd, hw⟩ := exists_pos_int_smul_eq_intVec v.1
      have hwL : w ∈ L := by
        change intVecToRat w ∈ V₂
        rw [← hw]; exact V₂.smul_mem _ v.2
      have hw_sum := bL.sum_repr ⟨w, hwL⟩
      have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      have hv_eq : v = ∑ i : Fin nL, ((bL.repr ⟨w, hwL⟩ i : ℚ) / (d : ℚ)) •
          (⟨intVecToRat (bL i).1, (bL i).2⟩ : V₂) := by
        apply Subtype.ext; ext k
        have hwk : w k = ∑ i : Fin nL, bL.repr ⟨w, hwL⟩ i * (bL i).1 k := by
          have h := (congrFun (congrArg Subtype.val hw_sum) k).symm
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at h
          exact h
        have hvk : (d : ℚ) * v.1 k = (w k : ℚ) := by
          simpa [intVecToRat] using congrFun hw k
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, intVecToRat]
        have hcast : (w k : ℚ) = ∑ i : Fin nL, (bL.repr ⟨w, hwL⟩ i : ℚ) * ((bL i).1 k : ℚ) := by
          exact_mod_cast hwk
        have hsum_eq : ∑ i : Fin nL, (bL.repr ⟨w, hwL⟩ i : ℚ) / (d : ℚ) * ((bL i).1 k : ℚ) =
            (∑ i : Fin nL, (bL.repr ⟨w, hwL⟩ i : ℚ) * ((bL i).1 k : ℚ)) * (d : ℚ)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_eq_mul_inv, mul_right_comm]
        rw [hsum_eq, ← hcast, ← hvk, mul_comm (d : ℚ), mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hge2 : 2 ≤ nL := by
      let fL : Fin nL → V₂ := fun i => ⟨intVecToRat (bL i).1, (bL i).2⟩
      have h1 := finrank_span_le_card (R := ℚ) (Set.range fL)
      rw [hspan_top, finrank_top, hdim2, Set.toFinset_card] at h1
      have h2 : Fintype.card (Set.range fL) ≤ nL := by
        simpa using Fintype.card_range_le fL
      exact h1.trans h2
    omega
  subst hnL
  let b₂ : Module.Basis (Fin 2) ℤ L := bL
  let actL (γ : Δ) : L ≃ₗ[ℤ] L :=
    { toFun := fun w => ⟨γ.1.1.mulVec w.1, by
        change intVecToRat (γ.1.1.mulVec w.1) ∈ V₂
        rw [intVecToRat_mulVec]; exact hV2_inv γ.1 γ.2 _ w.2⟩
      invFun := fun w => ⟨(γ.1⁻¹).1.mulVec w.1, by
        change intVecToRat ((γ.1⁻¹).1.mulVec w.1) ∈ V₂
        rw [intVecToRat_mulVec]; exact hV2_inv γ.1⁻¹ (Δ.inv_mem γ.2) _ w.2⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ u.1 v.1)
      map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul _ c u.1)
      left_inv := fun w => by
        apply Subtype.ext
        change (γ.1⁻¹).1.mulVec (γ.1.1.mulVec w.1) = w.1
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
        simp
      right_inv := fun w => by
        apply Subtype.ext
        change γ.1.1.mulVec ((γ.1⁻¹).1.mulVec w.1) = w.1
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
        simp }
  let ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    { toFun := fun γ =>
        { val := LinearMap.toMatrix b₂ b₂ (actL γ).toLinearMap
          inv := LinearMap.toMatrix b₂ b₂ (actL γ).symm.toLinearMap
          val_inv := by
            rw [← LinearMap.toMatrix_comp]
            have : (actL γ).toLinearMap.comp (actL γ).symm.toLinearMap = LinearMap.id := by
              ext w; simp
            rw [this, LinearMap.toMatrix_id]
          inv_val := by
            rw [← LinearMap.toMatrix_comp]
            have : (actL γ).symm.toLinearMap.comp (actL γ).toLinearMap = LinearMap.id := by
              ext w; simp
            rw [this, LinearMap.toMatrix_id] }
      map_one' := by
        apply Units.ext
        change LinearMap.toMatrix b₂ b₂ (actL 1).toLinearMap = 1
        have h1 : (actL 1).toLinearMap = LinearMap.id := by
          ext w k; simp [actL]
        rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun γ₁ γ₂ => by
        apply Units.ext
        change LinearMap.toMatrix b₂ b₂ (actL (γ₁ * γ₂)).toLinearMap =
          LinearMap.toMatrix b₂ b₂ (actL γ₁).toLinearMap *
          LinearMap.toMatrix b₂ b₂ (actL γ₂).toLinearMap
        rw [← LinearMap.toMatrix_comp]
        congr 1
        ext w k
        simp [actL, Matrix.mulVec_mulVec] }
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro γ hργ
    have hact_id : ∀ w : L, (actL γ w).1 = w.1 := by
      intro w
      have hmat : LinearMap.toMatrix b₂ b₂ (actL γ).toLinearMap = 1 :=
        congrArg Units.val hργ
      have hlin : (actL γ).toLinearMap = LinearMap.id := by
        apply (LinearMap.toMatrix b₂ b₂).injective
        rw [hmat, LinearMap.toMatrix_id]
      exact congrArg Subtype.val (LinearMap.congr_fun hlin w)
    have hfixV2 : ∀ v ∈ V₂, (sl3MapMatrix ℚ γ.1).mulVec v = v := by
      intro v hv
      obtain ⟨d, w, hd, hw⟩ := exists_pos_int_smul_eq_intVec v
      have hwL : w ∈ L := by
        change intVecToRat w ∈ V₂; rw [← hw]; exact V₂.smul_mem _ hv
      have hfix_w : γ.1.1.mulVec w = w := hact_id ⟨w, hwL⟩
      have h1 : (sl3MapMatrix ℚ γ.1).mulVec ((d : ℚ) • v) = (d : ℚ) • v := by
        rw [hw, ← intVecToRat_mulVec, hfix_w]
      rw [Matrix.mulVec_smul] at h1
      exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) h1
    let bV1 := (Module.Free.chooseBasis ℚ V₁).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℚ V₁), hdim1]))
    let bV2 := (Module.Free.chooseBasis ℚ V₂).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℚ V₂), hdim2]))
    have hγv1_mem : (sl3MapMatrix ℚ γ.1).mulVec (bV1 0).1 ∈ V₁ := hV1_inv γ.1 γ.2 _ (bV1 0).2
    let s : ℚ := bV1.repr ⟨(sl3MapMatrix ℚ γ.1).mulVec (bV1 0).1, hγv1_mem⟩ 0
    have hγv1 : (sl3MapMatrix ℚ γ.1).mulVec (bV1 0).1 = s • (bV1 0).1 := by
      have hsum := bV1.sum_repr ⟨(sl3MapMatrix ℚ γ.1).mulVec (bV1 0).1, hγv1_mem⟩
      simp only [Fin.sum_univ_one] at hsum
      exact (congrArg Subtype.val hsum).symm
    have hli_all : LinearIndependent ℚ ![(bV1 0).1, (bV2 0).1, (bV2 1).1] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hv1_mem : g 0 • (bV1 0).1 ∈ V₁ := V₁.smul_mem _ (bV1 0).2
      have hv2_mem : g 1 • (bV2 0).1 + g 2 • (bV2 1).1 ∈ V₂ :=
        V₂.add_mem (V₂.smul_mem _ (bV2 0).2) (V₂.smul_mem _ (bV2 1).2)
      have hsum0 : g 0 • (bV1 0).1 + (g 1 • (bV2 0).1 + g 2 • (bV2 1).1) = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      have hneg_mem : g 0 • (bV1 0).1 ∈ V₂ := by
        have : g 0 • (bV1 0).1 = -(g 1 • (bV2 0).1 + g 2 • (bV2 1).1) :=
          eq_neg_of_add_eq_zero_left hsum0
        rw [this]; exact V₂.neg_mem hv2_mem
      have hv1_0 : g 0 • (bV1 0).1 = 0 :=
        Submodule.disjoint_def.mp hcompl.disjoint _ hv1_mem hneg_mem
      have hg0 : g 0 = 0 := by
        have hv1_sub : (g 0 • bV1 0 : V₁) = 0 := Subtype.ext hv1_0
        have := Fintype.linearIndependent_iff.mp bV1.linearIndependent (fun _ => g 0)
          (by simpa [Fin.sum_univ_one] using hv1_sub)
        exact this 0
      have hv2_0 : g 1 • (bV2 0).1 + g 2 • (bV2 1).1 = 0 := by
        rw [hv1_0, zero_add] at hsum0; exact hsum0
      have hv2_sub : (g 1 • bV2 0 + g 2 • bV2 1 : V₂) = 0 := Subtype.ext hv2_0
      have hg12 := Fintype.linearIndependent_iff.mp bV2.linearIndependent ![g 1, g 2]
        (by simpa [Fin.sum_univ_two] using hv2_sub)
      intro i; fin_cases i
      · exact hg0
      · exact hg12 0
      · exact hg12 1
    set P : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of (fun i j => ![(bV1 0).1, (bV2 0).1, (bV2 1).1] j i)
    obtain ⟨Q, hPQ, _, hdetP⟩ := exists_transition_matrix hli_all
    have hPcol : ∀ j : Fin 3, P.mulVec (Pi.single j 1) = ![(bV1 0).1, (bV2 0).1, (bV2 1).1] j := by
      intro j; ext i; simp [P, Matrix.mulVec_single]
    have hMP : sl3MapMatrix ℚ γ.1 * P = P * Matrix.diagonal ![s, 1, 1] := by
      ext i j
      have hcol : (sl3MapMatrix ℚ γ.1 * P).mulVec (Pi.single j 1) =
          (P * Matrix.diagonal ![s, 1, 1]).mulVec (Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPcol j]
        fin_cases j
        · change (sl3MapMatrix ℚ γ.1).mulVec (bV1 0).1 = _
          rw [hγv1]; ext k; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        · change (sl3MapMatrix ℚ γ.1).mulVec (bV2 0).1 = _
          rw [hfixV2 _ (bV2 0).2]; ext k; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · change (sl3MapMatrix ℚ γ.1).mulVec (bV2 1).1 = _
          rw [hfixV2 _ (bV2 1).2]; ext k; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have := congrFun hcol i
      simpa [Matrix.mulVec_single] using this
    have hs1 : s = 1 := by
      have hdet := congrArg Matrix.det hMP
      rw [Matrix.det_mul, Matrix.det_mul, sl3MapMatrix_det, one_mul, Matrix.det_diagonal] at hdet
      simp [Fin.prod_univ_three] at hdet
      exact mul_left_cancel₀ hdetP (by rw [mul_one]; exact hdet.symm)
    have hQ1 : sl3MapMatrix ℚ γ.1 = 1 := by
      have hdiag1 : Matrix.diagonal ![s, 1, 1] = 1 := by
        rw [hs1]; ext i j; fin_cases i <;> fin_cases j <;> simp
      calc sl3MapMatrix ℚ γ.1 = (sl3MapMatrix ℚ γ.1 * P) * Q := by
            rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
        _ = P * Q := by rw [hMP, hdiag1, Matrix.mul_one]
        _ = 1 := hPQ
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℚ => X i j) hQ1
    change ((γ.1.1 i j : ℤ) : ℚ) = (1 : Matrix (Fin 3) (Fin 3) ℚ) i j at hij
    change γ.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j
    by_cases heq : i = j
    · subst heq; simp only [Matrix.one_apply_eq] at hij ⊢; exact_mod_cast hij
    · simp only [Matrix.one_apply_ne heq] at hij ⊢; exact_mod_cast hij
  apply Z2Z.RankOne.no_z2_in_gl2_int
  refine ⟨ρ.range, ⟨?_⟩⟩
  exact (MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun x y h => hρ_inj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩).symm.trans eΔ

/-- A monic cubic polynomial over a field `K` that is not irreducible has a root in `K`. -/
lemma exists_root_of_not_irreducible_cubic {K : Type*} [Field K] {p : Polynomial K}
    (hmon : p.Monic) (hdeg : p.natDegree = 3) (hred : ¬ Irreducible p) :
    ∃ r : K, p.eval r = 0 := by
  have hnu : ¬ IsUnit p := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨a, b, hab, hna, hnb⟩ := hred hnu
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra h0
    have hdeg0 : a.natDegree = 0 := by omega
    have ha_eq : a = C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [ha_eq, h, map_zero])
    exact hna (by rw [ha_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra h0
    have hdeg0 : b.natDegree = 0 := by omega
    have hb_eq : b = C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hb_eq, h, map_zero])
    exact hnb (by rw [hb_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hdeg1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
  rcases hdeg1 with ha1 | hb1
  · refine ⟨-(a.coeff 0 / a.leadingCoeff), ?_⟩
    rw [hab, Polynomial.eval_mul]
    have ha_lc : a.coeff 1 = a.leadingCoeff := by rw [← ha1]; rfl
    have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
      rw [ha_lc] at h1; exact h1
    have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
    have ha_root : a.eval (-(a.coeff 0 / a.leadingCoeff)) = 0 := by
      conv_lhs => arg 2; rw [ha_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_neg, mul_div_cancel₀ _ hlc, neg_add_cancel]
    rw [ha_root, zero_mul]
  · refine ⟨-(b.coeff 0 / b.leadingCoeff), ?_⟩
    rw [hab, Polynomial.eval_mul]
    have hb_lc : b.coeff 1 = b.leadingCoeff := by rw [← hb1]; rfl
    have hb_eq : b = C b.leadingCoeff * X + C (b.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hb1)
      rw [hb_lc] at h1; exact h1
    have hlc : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
    have hb_root : b.eval (-(b.coeff 0 / b.leadingCoeff)) = 0 := by
      conv_lhs => arg 2; rw [hb_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_neg, mul_div_cancel₀ _ hlc, neg_add_cancel]
    rw [hb_root, mul_zero]

/-- If `δ ∈ Δ` (with `Δ ≅ ℤ² ≤ SL₃(ℤ)`) has reducible rational characteristic polynomial, then
`(δ - 1)^3 = 0`. -/
lemma unipotent_of_not_irreducible
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    {δ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hδ : δ ∈ Δ)
    (hred : ¬ Irreducible (sl3MapMatrix ℚ δ).charpoly) :
    ((δ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0 := by
  set p := (sl3MapMatrix ℚ δ).charpoly
  have hp_eq : p = X ^ 3 - C ((δ.1.trace : ℤ) : ℚ) * X ^ 2 +
      C ((principalMinors δ : ℤ) : ℚ) * X - 1 := sl3MapMatrix_charpoly ℚ δ
  have hmon : p.Monic := Matrix.charpoly_monic _
  have hdeg : p.natDegree = 3 := by
    dsimp only [p]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨r, hr⟩ := exists_root_of_not_irreducible_cubic hmon hdeg hred
  obtain ⟨q, hq_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hqr : q.eval r = 0 := by
    by_contra hne
    exact no_rat_simple_root Δ hΔ hδ hq_fac hne
  obtain ⟨q₂, hq2_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
  have hq2_mon : q₂.Monic := by
    have h1 : ((X - C r) * (X - C r)).Monic :=
      (Polynomial.monic_X_sub_C r).mul (Polynomial.monic_X_sub_C r)
    have hfac2 : p = (X - C r) * (X - C r) * q₂ := by rw [hq_fac, hq2_fac, mul_assoc]
    have hlc := congrArg Polynomial.leadingCoeff hfac2
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, h1.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq2_deg : q₂.natDegree = 1 := by
    have hfac2 : p = (X - C r) * ((X - C r) * q₂) := by rw [hq_fac, hq2_fac]
    have hne1 : (X - C r : Polynomial ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hne2 : q₂ ≠ 0 := hq2_mon.ne_zero
    have h1 := congrArg Polynomial.natDegree hfac2
    rw [hdeg, Polynomial.natDegree_mul hne1 (mul_ne_zero hne1 hne2),
      Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_X_sub_C] at h1
    omega
  set r₂ := -(q₂.coeff 0)
  have hq2_eq : q₂ = X - C r₂ := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq2_deg)
    have hlc : q₂.coeff 1 = q₂.leadingCoeff := by rw [← hq2_deg]; rfl
    rw [hlc, hq2_mon.leadingCoeff, map_one, one_mul] at h1
    rw [h1]; simp [r₂, sub_eq_add_neg]
  have hp_split : p = (X - C r) ^ 2 * (X - C r₂) := by
    rw [hq_fac, hq2_fac, hq2_eq]; ring
  have hr_eq : r₂ = r := by
    by_contra hne
    have hfac' : p = (X - C r₂) * (X - C r) ^ 2 := by rw [hp_split, mul_comm]
    have heval_ne : ((X - C r) ^ 2).eval r₂ ≠ 0 := by
      simp [sub_ne_zero.mpr hne]
    exact no_rat_simple_root Δ hΔ hδ hfac' heval_ne
  rw [hr_eq] at hp_split
  have hp_cube : p = (X - C r) ^ 3 := by rw [hp_split]; ring
  have hr3 : r ^ 3 = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hp_cube
    rw [hp_eq] at h0
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at h0
    linarith
  have hr1 : r = 1 := by
    have hfac : (r - 1) * (r ^ 2 + r + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso; nlinarith [sq_nonneg (r + 1 / 2)]
  rw [hr1] at hp_cube
  have hQ0 : (sl3MapMatrix ℚ δ - 1) ^ 3 = 0 := by
    have hch := Matrix.aeval_self_charpoly (sl3MapMatrix ℚ δ)
    change Polynomial.aeval (sl3MapMatrix ℚ δ) p = 0 at hch
    rw [hp_cube, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one] at hch
    exact hch
  ext i j
  have hmap : (Int.castRingHom ℚ).mapMatrix ((δ.1 - 1) ^ 3) = (sl3MapMatrix ℚ δ - 1) ^ 3 := by
    rw [map_pow, map_sub, map_one]; rfl
  have hQ_cast : ((Int.castRingHom ℚ).mapMatrix ((δ.1 - 1) ^ 3)) i j = 0 := by
    rw [hmap, hQ0]; rfl
  simpa [RingHom.mapMatrix_apply] using hQ_cast

end Z2Z.Dichotomy
