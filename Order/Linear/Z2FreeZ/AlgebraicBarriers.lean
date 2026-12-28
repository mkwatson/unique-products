/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.CoprodWord
public import Order.Linear.Z2FreeZ.Dichotomy
public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Statement
public import Order.Linear.Z2FreeZ.Unipotent

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal proper `ℚ`-algebraic subgroup elimination and transvection obstruction (Theorems 5–7b)

Proves:
* **Theorem 5 (`no_z2_in_so_form_int`)**: no `Δ ≅ ℤ² ≤ SL₃(ℤ)` preserves a nondegenerate rational
  symmetric bilinear form `Q ∈ M₃(ℚ)`.
* **Theorem 6 (`no_z2_free_z_preserving_rat_line_or_plane`)**: no injective `φ : ℤ² * ℤ →* SL₃(ℤ)`
  preserves a nonzero rational line or dual line.
* **Theorem 7 (`sl3_int_z2_free_z_structure`)**: master structural reduction combining Theorems 3–6
  with non-commutation and the rank-1 transvection-zero obstruction.
* **Theorem 7b (`cubic7_transvection_obstruction`)**: concrete obstruction for the totally real
  cubic unit group `⟨cubicA7, cubicB7⟩` paired with `elem01SL3 k` (`k ≠ 0`).
-/

@[expose] public section

namespace Z2Z.AlgebraicBarriers

open Matrix Polynomial Z2Z.CoprodWord Z2Z.RankOne Z2Z.Dichotomy Z2Z.Unipotent

/-! ### Helper: `SL₃(ℤ) →* SL₃(ℚ)` homomorphism -/

/-- Canonical embedding `SL₃(ℤ) →* SL₃(ℚ)`. -/
def sl3IntToRat : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℚ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)

lemma sl3IntToRat_coe (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    (sl3IntToRat M : Matrix (Fin 3) (Fin 3) ℚ) = sl3MapMatrix ℚ M := rfl

lemma sl3IntToRat_injective : Function.Injective sl3IntToRat := by
  intro M N hMN
  apply Subtype.ext
  ext i j
  have hij := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) ℚ => X.1 i j) hMN
  change ((M.1 i j : ℤ) : ℚ) = ((N.1 i j : ℤ) : ℚ) at hij
  exact_mod_cast hij

/-! ### Theorem 5: Orthogonal subgroup elimination in `SL₃(ℤ)` -/

/-- If `U = matExp X` (`X³ = 0`) and `U, U⁻¹, U², U⁻²` all preserve a symmetric matrix `Q`,
then `Xᵀ Q + Q X = 0` (so `Q X` is skew-symmetric). -/
private lemma skew_of_unipotent_preserves_form
    {Q X : Matrix (Fin 3) (Fin 3) ℚ} (_hX3 : X ^ 3 = 0)
    (h1 : (matExp X)ᵀ * Q * matExp X = Q)
    (hm1 : (matExp (-X))ᵀ * Q * matExp (-X) = Q)
    (h2 : (matExp ((2 : ℚ) • X))ᵀ * Q * matExp ((2 : ℚ) • X) = Q)
    (hm2 : (matExp ((-2 : ℚ) • X))ᵀ * Q * matExp ((-2 : ℚ) • X) = Q) :
    Xᵀ * Q + Q * X = 0 := by
  -- Expand `(matExp (c • X))ᵀ * Q * matExp (c • X) = Q` for `c = 1, -1, 2, -2`!
  have hexp : ∀ c : ℚ, (matExp (c • X))ᵀ * Q * matExp (c • X) =
      Q + c • (Xᵀ * Q + Q * X) +
      c ^ 2 • ((1 / 2 : ℚ) • (X ^ 2)ᵀ * Q + Xᵀ * Q * X + (1 / 2 : ℚ) • Q * X ^ 2) +
      c ^ 3 • ((1 / 2 : ℚ) • (X ^ 2)ᵀ * Q * X + (1 / 2 : ℚ) • Xᵀ * Q * X ^ 2) +
      c ^ 4 • ((1 / 4 : ℚ) • (X ^ 2)ᵀ * Q * X ^ 2) := by
    intro c
    have hsq : (c • X) ^ 2 = c ^ 2 • X ^ 2 := by
      simp [sq, Matrix.smul_mul, smul_smul]
    simp only [matExp, hsq, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have he1 := hexp 1; simp only [one_smul] at he1; rw [h1] at he1
  have hem1 := hexp (-1); simp only [neg_one_smul] at hem1; rw [hm1] at hem1
  have he2 := hexp 2; rw [h2] at he2
  have hem2 := hexp (-2); rw [hm2] at hem2
  ext i j
  have e1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) he1
  have em1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) hem1
  have e2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) he2
  have em2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) hem2
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at e1 em1 e2 em2 ⊢
  norm_num at e1 em1 e2 em2
  linarith

/-- **Theorem 5 (Orthogonal subgroup elimination in `SL₃(ℤ)`)**:
For every nondegenerate rational symmetric bilinear form `Q ∈ M₃(ℚ)` (`Qᵀ = Q`, `det Q ≠ 0`),
no subgroup `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` preserves `Q`. -/
theorem no_z2_in_so_form_int
    (Q : Matrix (Fin 3) (Fin 3) ℚ) (hQsym : Qᵀ = Q) (hQdet : Q.det ≠ 0) :
    ¬ ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ),
      Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)) ∧
      ∀ γ ∈ Δ, (sl3MapMatrix ℚ γ)ᵀ * Q * sl3MapMatrix ℚ γ = Q := by
  rintro ⟨Δ, ⟨eΔ⟩, hpres⟩
  -- Step 1: Every `γ ∈ Δ` has `principalMinors γ = γ.trace`, hence `charpoly.eval 1 = 0`,
  -- so `Δ` cannot be in the irreducible branch of `sl3_int_z2_dichotomy`, hence is purely unipotent!
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQunit
  have hQinv' : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQunit
  have hroot1 : ∀ γ ∈ Δ, (sl3MapMatrix ℚ γ).charpoly.eval 1 = 0 := by
    intro γ hγ
    have hM := hpres γ hγ
    -- `sl3MapMatrix ℚ γ⁻¹ = Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q`
    have hMinv : sl3MapMatrix ℚ γ⁻¹ = Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q := by
      have hmul1 : (sl3MapMatrix ℚ γ) * (sl3MapMatrix ℚ γ⁻¹) = 1 := by
        rw [← sl3IntToRat_coe, ← sl3IntToRat_coe, ← Matrix.SpecialLinearGroup.coe_mul,
          ← map_mul, mul_inv_cancel, map_one]; rfl
      have h1 : Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q * sl3MapMatrix ℚ γ = 1 := by
        calc Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q * sl3MapMatrix ℚ γ
            = Q⁻¹ * ((sl3MapMatrix ℚ γ)ᵀ * Q * sl3MapMatrix ℚ γ) := by simp only [Matrix.mul_assoc]
          _ = Q⁻¹ * Q := by rw [hM]
          _ = 1 := hQinv'
      calc sl3MapMatrix ℚ γ⁻¹
          = (Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q * sl3MapMatrix ℚ γ) * sl3MapMatrix ℚ γ⁻¹ := by
            rw [h1, Matrix.one_mul]
        _ = (Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q) * (sl3MapMatrix ℚ γ * sl3MapMatrix ℚ γ⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * (sl3MapMatrix ℚ γ)ᵀ * Q := by rw [hmul1, Matrix.mul_one]
    have htr_eq : (sl3MapMatrix ℚ γ⁻¹).trace = (sl3MapMatrix ℚ γ).trace := by
      rw [hMinv, Matrix.trace_mul_cycle, hQinv, Matrix.one_mul, Matrix.trace_transpose]
    have hpm_eq : (principalMinors γ : ℚ) = (γ.1.trace : ℚ) := by
      rw [principalMinors_eq_trace_inv]
      have h1 : (sl3MapMatrix ℚ γ⁻¹).trace = ((γ⁻¹).1.trace : ℚ) := by
        simp [sl3MapMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      have h2 : (sl3MapMatrix ℚ γ).trace = (γ.1.trace : ℚ) := by
        simp [sl3MapMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      rw [← h1, ← h2, htr_eq]
    rw [sl3MapMatrix_charpoly ℚ γ]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, one_pow, mul_one, hpm_eq]
    ring
  have hunip : ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0 := by
    rcases Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ ⟨eΔ⟩ with h | hirr
    · exact h
    · exfalso
      set γ₁ := (eΔ.symm (Multiplicative.ofAdd (1, 0))).1
      have hγ₁_mem : γ₁ ∈ Δ := (eΔ.symm (Multiplicative.ofAdd (1, 0))).2
      have hγ₁_ne : γ₁ ≠ 1 := by
        intro h1
        have h1' : eΔ.symm (Multiplicative.ofAdd (1, 0)) = eΔ.symm 1 := by
          rw [map_one]; exact Subtype.ext h1
        exact (by decide : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ≠ 1) (eΔ.symm.injective h1')
      have hirr1 := (hirr γ₁ hγ₁_mem hγ₁_ne).1
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hroot1 γ₁ hγ₁_mem)
      rcases hirr1.isUnit_or_isUnit hq with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have hdeg3 : (sl3MapMatrix ℚ γ₁).charpoly.natDegree = 3 := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have h1 := congrArg Polynomial.natDegree hq
        rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hu2.ne_zero,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1
        omega
  -- Step 2: Take logarithms `X₁, X₂` of the two generators of `Δ`!
  have hunipQ : ∀ γ ∈ Δ, (sl3MapMatrix ℚ γ - 1) ^ 3 = 0 := by
    intro γ hγ
    have hmap : (Int.castRingHom ℚ).mapMatrix ((γ.1 - 1) ^ 3) = (sl3MapMatrix ℚ γ - 1) ^ 3 := by
      rw [map_pow, map_sub, map_one]; rfl
    rw [← hmap, hunip γ hγ]; ext i j; simp
  set g₁ := eΔ.symm (Multiplicative.ofAdd (1, 0))
  set g₂ := eΔ.symm (Multiplicative.ofAdd (0, 1))
  set X₁ := matLog (sl3MapMatrix ℚ g₁.1)
  set X₂ := matLog (sl3MapMatrix ℚ g₂.1)
  have hX1_cube : X₁ ^ 3 = 0 := matLog_cube (hunipQ g₁.1 g₁.2)
  have hX2_cube : X₂ ^ 3 = 0 := matLog_cube (hunipQ g₂.1 g₂.2)
  have hU_comm : ∀ a b : Δ, sl3MapMatrix ℚ a.1 * sl3MapMatrix ℚ b.1 =
      sl3MapMatrix ℚ b.1 * sl3MapMatrix ℚ a.1 := by
    intro a b
    have h1 : a * b = b * a := by apply eΔ.injective; rw [map_mul, map_mul, mul_comm]
    rw [← sl3IntToRat_coe, ← sl3IntToRat_coe, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul]
    exact congrArg (fun x : Δ => (sl3IntToRat x.1).1) h1
  have hX_comm : X₁ * X₂ = X₂ * X₁ := matLog_comm (hU_comm g₁ g₂)
  have hlog_hom : ∀ m n : ℤ,
      matLog (sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (m, n))).1) =
        (m : ℚ) • X₁ + (n : ℚ) • X₂ := by
    let logAdd : ℤ × ℤ →+ Matrix (Fin 3) (Fin 3) ℚ :=
      { toFun := fun p => matLog (sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd p)).1)
        map_zero' := by
          have : sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (0 : ℤ × ℤ))).1 = 1 := by
            simp [sl3MapMatrix]
          rw [this]; simp [matLog]
        map_add' := fun p q => by
          rw [ofAdd_add, map_mul]
          have hmul : sl3MapMatrix ℚ ((eΔ.symm (Multiplicative.ofAdd p) *
              eΔ.symm (Multiplicative.ofAdd q) : Δ)).1 =
              sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd p)).1 *
              sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd q)).1 := by
            rw [← sl3IntToRat_coe, ← sl3IntToRat_coe, ← sl3IntToRat_coe,
              Subgroup.coe_mul, map_mul]; rfl
          rw [hmul]
          exact matLog_mul_of_comm (hunipQ _ (eΔ.symm _).2) (hunipQ _ (eΔ.symm _).2)
            (hU_comm _ _) }
    intro m n
    have hdecomp : (m, n) = m • ((1 : ℤ), (0 : ℤ)) + n • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    have h1 := congrArg logAdd hdecomp
    rw [map_add, map_zsmul, map_zsmul] at h1
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) h1
    change matLog (sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (m, n))).1) i j =
      m • X₁ i j + n • X₂ i j at hij
    simpa [Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul] using hij
  -- Linear independence of `X₁, X₂` over `ℚ`:
  have hli : ∀ a b : ℚ, a • X₁ + b • X₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    let D : ℕ := a.den * b.den
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast (mul_pos a.den_pos b.den_pos).ne'
    let m : ℤ := a.num * (b.den : ℤ)
    let n : ℤ := b.num * (a.den : ℤ)
    have hm_cast : (m : ℚ) = (D : ℚ) * a := by
      have ha := rat_den_mul_self a
      dsimp only [m, D]; push_cast; linear_combination -(b.den : ℚ) * ha
    have hn_cast : (n : ℚ) = (D : ℚ) * b := by
      have hb := rat_den_mul_self b
      dsimp only [n, D]; push_cast; linear_combination -(a.den : ℚ) * hb
    have hlog0 : matLog (sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (m, n))).1) = 0 := by
      rw [hlog_hom m n, hm_cast, hn_cast, mul_smul, mul_smul, ← smul_add, hab, smul_zero]
    have hU1 : sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (m, n))).1 = 1 := by
      rw [← matExp_matLog (hunipQ _ (eΔ.symm _).2), hlog0]; simp [matExp]
    have hmn0 : Multiplicative.ofAdd (m, n) = 1 := by
      apply eΔ.symm.injective
      apply Subtype.ext
      apply sl3IntToRat_injective
      apply Subtype.ext
      simpa [sl3IntToRat_coe] using hU1
    have hm0 : m = 0 := congrArg Prod.fst (congrArg Multiplicative.toAdd hmn0)
    have hn0 : n = 0 := congrArg Prod.snd (congrArg Multiplicative.toAdd hmn0)
    exact ⟨(mul_eq_zero.mp (by rw [← hm_cast, hm0, Int.cast_zero])).resolve_left hD_ne,
      (mul_eq_zero.mp (by rw [← hn_cast, hn0, Int.cast_zero])).resolve_left hD_ne⟩
  -- Step 3: Both `X₁` and `X₂` lie in `𝔰𝔬(Q)` (`Xᵀ Q + Q X = 0`)!
  have hskew1 : X₁ᵀ * Q + Q * X₁ = 0 := by
    have hpow_exp : ∀ k : ℤ,
        matExp ((k : ℚ) • X₁) = sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (k, 0))).1 := by
      intro k
      have := hlog_hom k 0
      simp only [Int.cast_zero, zero_smul, add_zero] at this
      rw [← this, matExp_matLog (hunipQ _ (eΔ.symm _).2)]
    apply skew_of_unipotent_preserves_form hX1_cube
    · have h := hpow_exp 1; simp only [Int.cast_one, one_smul] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
    · have h := hpow_exp (-1); simp only [Int.cast_neg, Int.cast_one, neg_one_smul] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
    · have h := hpow_exp 2; simp only [Int.cast_ofNat] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
    · have h := hpow_exp (-2); simp only [Int.cast_neg, Int.cast_ofNat] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
  have hskew2 : X₂ᵀ * Q + Q * X₂ = 0 := by
    have hpow_exp : ∀ k : ℤ,
        matExp ((k : ℚ) • X₂) = sl3MapMatrix ℚ (eΔ.symm (Multiplicative.ofAdd (0, k))).1 := by
      intro k
      have := hlog_hom 0 k
      simp only [Int.cast_zero, zero_smul, zero_add] at this
      rw [← this, matExp_matLog (hunipQ _ (eΔ.symm _).2)]
    apply skew_of_unipotent_preserves_form hX2_cube
    · have h := hpow_exp 1; simp only [Int.cast_one, one_smul] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
    · have h := hpow_exp (-1); simp only [Int.cast_neg, Int.cast_one, neg_one_smul] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
    · have h := hpow_exp 2; simp only [Int.cast_ofNat] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
    · have h := hpow_exp (-2); simp only [Int.cast_neg, Int.cast_ofNat] at h
      rw [h]; exact hpres _ (eΔ.symm _).2
  -- Step 4: Extract a nonzero rank-1 element `c₁ X₁ + c₂ X₂ = vecMulVec u α`, and contradict
  -- skew-symmetry of `Q * (c₁ X₁ + c₂ X₂) = vecMulVec (Q *ᵥ u) α`!
  obtain ⟨c₁, c₂, u, α, hu, hα, hrank1⟩ :=
    exists_rank_one_in_comm_nilpotent_span hX1_cube hX2_cube hX_comm hli
  set N := c₁ • X₁ + c₂ • X₂
  have hQN_skew : (Q * N)ᵀ = -(Q * N) := by
    have hsum0 : Nᵀ * Q + Q * N = 0 := by
      dsimp only [N]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul]
      calc c₁ • (X₁ᵀ * Q) + c₂ • (X₂ᵀ * Q) + (c₁ • (Q * X₁) + c₂ • (Q * X₂))
          = c₁ • (X₁ᵀ * Q + Q * X₁) + c₂ • (X₂ᵀ * Q + Q * X₂) := by
            simp only [smul_add]; abel
        _ = 0 := by rw [hskew1, hskew2]; simp
    rw [Matrix.transpose_mul, hQsym]
    exact eq_neg_of_add_eq_zero_left hsum0
  set w := Q.mulVec u
  have hw_ne : w ≠ 0 := by
    intro h0; apply hu
    have := congrArg Q⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, hQinv', Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hQN_eq : Q * N = Matrix.vecMulVec w α := by
    rw [hrank1]; ext i j
    simp [w, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hskew_ij : ∀ i j : Fin 3, w j * α i = -(w i * α j) := by
    intro i j
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) hQN_skew
    simpa [hQN_eq, Matrix.vecMulVec_apply] using this
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, w i ≠ 0 := by
    by_contra hall; push Not at hall; exact hw_ne (funext hall)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, α j ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  have hαi : α i = 0 := by
    have h1 := hskew_ij i i
    have h2 : w i * α i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hi
  have hij := hskew_ij i j
  rw [hαi, mul_zero] at hij
  exact mul_ne_zero hi hj (by linarith)

/-! ### Theorem 6: Parabolic / reducible elimination in `SL₃(ℤ)` -/

/-- **Theorem 6 (Parabolic / reducible elimination in `SL₃(ℤ)`)**:
No injective homomorphism `φ : ℤ² * ℤ →* SL₃(ℤ)` preserves a nonzero rational line `ℚ • v` or a
nonzero rational dual-line `ℚ • w` (equivalently, a rational plane `ker w`) in `ℚ³`. -/
theorem no_z2_free_z_preserving_rat_line_or_plane
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hφ : Function.Injective φ) :
    (∀ v : Fin 3 → ℚ, v ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ)).mulVec v = c • v) ∧
    (∀ w : Fin 3 → ℚ, w ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ))ᵀ.mulVec w = c • w) := by
  let Δ := (φ.comp Monoid.Coprod.inl).range
  have hφ_inl : Function.Injective (φ.comp Monoid.Coprod.inl) :=
    hφ.comp Monoid.Coprod.inl_injective
  have hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)) :=
    ⟨(MulEquiv.ofBijective (φ.comp Monoid.Coprod.inl).rangeRestrict
      ⟨fun x y h => hφ_inl (congrArg Subtype.val h),
        (φ.comp Monoid.Coprod.inl).rangeRestrict_surjective⟩).symm⟩
  -- Helper: if `φ(inl u)` has a rational root of its charpoly for some `u ≠ 1`, then `Δ` is
  -- purely unipotent by Theorem 3, contradicting Theorem 4!
  have hcontra_of_rat_root : ∀ (u : Multiplicative (ℤ × ℤ)), u ≠ 1 →
      (∃ c : ℚ, (sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).charpoly.eval c = 0) → False := by
    rintro u hu ⟨c, hc⟩
    have hred : ¬ Irreducible (sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).charpoly := by
      intro hirr
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have hdeg3 : (sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).charpoly.natDegree = 3 := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have h1 := congrArg Polynomial.natDegree hq
        rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hu2.ne_zero,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1
        omega
    have hmem : φ (Monoid.Coprod.inl u) ∈ Δ := ⟨u, rfl⟩
    have hne1 : φ (Monoid.Coprod.inl u) ≠ 1 := fun h => hu (hφ_inl (by rw [map_one]; exact h))
    have hunip : ∀ x : Multiplicative (ℤ × ℤ),
        ((sl3IntToRat (φ (Monoid.Coprod.inl x)) : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 3 = 0 := by
      rcases Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ hΔ with h | hirr
      · intro x
        have hxZ := h (φ (Monoid.Coprod.inl x)) ⟨x, rfl⟩
        have hmap : (Int.castRingHom ℚ).mapMatrix
            (((φ (Monoid.Coprod.inl x)).1 - 1) ^ 3) =
            ((sl3IntToRat (φ (Monoid.Coprod.inl x)) : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 3 := by
          rw [map_pow, map_sub, map_one]; rfl
        rw [← hmap, hxZ]; ext i j; simp
      · exact (hred (hirr _ hmem hne1).1).elim
    exact Z2Z.Unipotent.no_unipotent_z2_free_z_sl3_rat (sl3IntToRat.comp φ) hunip
      (sl3IntToRat_injective.comp hφ)
  constructor
  · intro v hv hline
    obtain ⟨c, hc⟩ := hline (Monoid.Coprod.inl (Multiplicative.ofAdd (1, 0)))
    apply hcontra_of_rat_root (Multiplicative.ofAdd (1, 0)) (by decide)
    refine ⟨c, ?_⟩
    rw [Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin 3) c = c • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    exact det_eq_zero_of_exists_mulVec_eq_zero hv
      (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc, sub_self])
  · intro w hw hplane
    obtain ⟨c, hc⟩ := hplane (Monoid.Coprod.inl (Multiplicative.ofAdd (1, 0)))
    apply hcontra_of_rat_root (Multiplicative.ofAdd (1, 0)) (by decide)
    refine ⟨c, ?_⟩
    rw [← Matrix.charpoly_transpose, Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin 3) c = c • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    exact det_eq_zero_of_exists_mulVec_eq_zero hw
      (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc, sub_self])

/-! ### Theorem 7 & Theorem 7b: Master structural reduction and cubic-unit transvection obstruction -/

/-- **Theorem 7 (Master structural reduction and transvection-zero obstruction in `SL₃(ℤ)`)**. -/
theorem sl3_int_z2_free_z_structure
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hφ : Function.Injective φ) :
    (∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 →
      Irreducible (sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).charpoly ∧
      0 < cubicDisc (φ (Monoid.Coprod.inl u)) ∧
      ∀ μ₁ μ₂ : ℝ,
        Polynomial.aeval μ₁ (sl3MapMatrix ℝ (φ (Monoid.Coprod.inl u))).charpoly = 0 →
        Polynomial.aeval μ₂ (sl3MapMatrix ℝ (φ (Monoid.Coprod.inl u))).charpoly = 0 →
        |μ₁| = |μ₂| → μ₁ = μ₂) ∧
    (∀ v : Fin 3 → ℚ, v ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ)).mulVec v = c • v) ∧
    (∀ w : Fin 3 → ℚ, w ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, ∃ c : ℚ, (sl3MapMatrix ℚ (φ γ))ᵀ.mulVec w = c • w) ∧
    (∀ Q : Matrix (Fin 3) (Fin 3) ℚ, Qᵀ = Q → Q.det ≠ 0 →
      ¬ ∀ γ : Z2FreeZ, (sl3MapMatrix ℚ (φ γ))ᵀ * Q * sl3MapMatrix ℚ (φ γ) = Q) ∧
    (∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 → ∀ r : Multiplicative ℤ, r ≠ 1 →
      φ (Monoid.Coprod.inr r) * φ (Monoid.Coprod.inl u) ≠
        φ (Monoid.Coprod.inl u) * φ (Monoid.Coprod.inr r)) ∧
    (∀ v ψ : Fin 3 → ℚ, dotProduct ψ v = 0 →
      sl3MapMatrix ℚ (φ (Monoid.Coprod.inr (Multiplicative.ofAdd 1))) = 1 + Matrix.vecMulVec v ψ →
      ∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 →
        dotProduct ψ ((sl3MapMatrix ℚ (φ (Monoid.Coprod.inl u))).mulVec v) ≠ 0) := by
  let Δ := (φ.comp Monoid.Coprod.inl).range
  have hφ_inl : Function.Injective (φ.comp Monoid.Coprod.inl) :=
    hφ.comp Monoid.Coprod.inl_injective
  have hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)) :=
    ⟨(MulEquiv.ofBijective (φ.comp Monoid.Coprod.inl).rangeRestrict
      ⟨fun x y h => hφ_inl (congrArg Subtype.val h),
        (φ.comp Monoid.Coprod.inl).rangeRestrict_surjective⟩).symm⟩
  have hline_plane := no_z2_free_z_preserving_rat_line_or_plane φ hφ
  refine ⟨?_, hline_plane.1, hline_plane.2, ?_, ?_, ?_⟩
  · -- (1) Purely irreducible totally real regular
    rcases Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ hΔ with hunip | hirr
    · exfalso
      have hunipQ : ∀ u : Multiplicative (ℤ × ℤ),
          ((sl3IntToRat (φ (Monoid.Coprod.inl u)) : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 3 = 0 := by
        intro u
        have huZ := hunip (φ (Monoid.Coprod.inl u)) ⟨u, rfl⟩
        have hmap : (Int.castRingHom ℚ).mapMatrix (((φ (Monoid.Coprod.inl u)).1 - 1) ^ 3) =
            ((sl3IntToRat (φ (Monoid.Coprod.inl u)) : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 3 := by
          rw [map_pow, map_sub, map_one]; rfl
        rw [← hmap, huZ]; ext i j; simp
      exact Z2Z.Unipotent.no_unipotent_z2_free_z_sl3_rat (sl3IntToRat.comp φ) hunipQ
        (sl3IntToRat_injective.comp hφ)
    · intro u hu
      exact hirr (φ (Monoid.Coprod.inl u)) ⟨u, rfl⟩
        (fun h => hu (hφ_inl (by rw [map_one]; exact h)))
  · -- (4) Preserves no nondegenerate rational symmetric bilinear form
    intro Q hQsym hQdet hpres
    apply no_z2_in_so_form_int Q hQsym hQdet
    refine ⟨Δ, hΔ, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hpres (Monoid.Coprod.inl u)
  · -- (5) Non-commutation
    intro u hu r hr heq
    apply inl_mul_inr_ne_inr_mul_inl hu hr
    apply hφ
    rw [map_mul, map_mul, heq]
  · -- (6) Rank-1 transvection-zero obstruction
    intro v ψ hdot htrans u hu hzero
    set r : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hr : r ≠ 1 := by decide
    have hr2 : r * r ≠ 1 := by decide
    set G := sl3IntToRat (φ (Monoid.Coprod.inr r))
    set D := sl3IntToRat (φ (Monoid.Coprod.inl u))
    set H := D * G * D⁻¹
    have hG2 : ((G : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2 = 0 := by
      have hGeq : (G : Matrix (Fin 3) (Fin 3) ℚ) - 1 = Matrix.vecMulVec v ψ := by
        rw [sl3IntToRat_coe, htrans, add_sub_cancel_left]
      rw [hGeq, sq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
      have hsum : ψ 0 * v 0 + ψ 1 * v 1 + ψ 2 * v 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hdot
      linear_combination v i * ψ j * hsum
    have hHsub : (H : Matrix (Fin 3) (Fin 3) ℚ) - 1 = D.1 * Matrix.vecMulVec v ψ * D⁻¹.1 := by
      have hDDi : D.1 * D⁻¹.1 = 1 := sl_mul_inv D
      have hGeq : (G : Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec v ψ := htrans
      simp only [H, Matrix.SpecialLinearGroup.coe_mul, hGeq, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hDDi, add_sub_cancel_left]
    have hH2 : ((H : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2 = 0 := by
      have hDiD : D⁻¹.1 * D.1 = 1 := sl_inv_mul D
      have hvv2 : Matrix.vecMulVec v ψ * Matrix.vecMulVec v ψ = 0 := by
        have hGeq : (G : Matrix (Fin 3) (Fin 3) ℚ) - 1 = Matrix.vecMulVec v ψ := by
          rw [sl3IntToRat_coe, htrans, add_sub_cancel_left]
        simpa [sq, hGeq] using hG2
      rw [hHsub]
      calc (D.1 * Matrix.vecMulVec v ψ * D⁻¹.1) ^ 2
          = D.1 * Matrix.vecMulVec v ψ * (D⁻¹.1 * D.1) * Matrix.vecMulVec v ψ * D⁻¹.1 := by
            simp only [sq, Matrix.mul_assoc]
        _ = D.1 * (Matrix.vecMulVec v ψ * Matrix.vecMulVec v ψ) * D⁻¹.1 := by
            rw [hDiD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hvv2]; simp
    have hGH0 : ((G : Matrix (Fin 3) (Fin 3) ℚ) - 1) * ((H : Matrix (Fin 3) (Fin 3) ℚ) - 1) = 0 := by
      have hGeq : (G : Matrix (Fin 3) (Fin 3) ℚ) - 1 = Matrix.vecMulVec v ψ := by
        rw [sl3IntToRat_coe, htrans, add_sub_cancel_left]
      rw [hGeq, hHsub]
      have hmid : Matrix.vecMulVec v ψ * D.1 * Matrix.vecMulVec v ψ = 0 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
        have hdotD : dotProduct ψ (D.1.mulVec v) = 0 := hzero
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hdotD
        linear_combination v i * ψ j * hdotD
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmid, Matrix.zero_mul]
    have hcomm := double_comm_eq_one_of_sq_zero_mul_zero hG2 hH2 (Or.inl hGH0)
    let aW : Z2FreeZ := Monoid.Coprod.inr r
    let bW : Z2FreeZ := Monoid.Coprod.inl u * Monoid.Coprod.inr r * (Monoid.Coprod.inl u)⁻¹
    let cW : Z2FreeZ := aW * bW * aW⁻¹ * bW⁻¹
    have hrel : (sl3IntToRat.comp φ) (aW * cW * aW⁻¹ * cW⁻¹) = 1 := by
      simpa [aW, bW, cW, G, D, H, map_mul, map_inv] using hcomm
    exact double_comm_inr_ne_one hu hr hr2
      ((sl3IntToRat_injective.comp hφ) (by
        change (sl3IntToRat.comp φ) (aW * cW * aW⁻¹ * cW⁻¹) = (sl3IntToRat.comp φ) 1
        rw [hrel, map_one]))

/-- **Theorem 7b (Concrete cubic-unit transvection obstruction)**:
For the totally real cubic norm-1 unit group `⟨cubicA7, cubicB7⟩` of `ℚ(2 cos(2π/7))` and every
nonzero integer `k`, the homomorphism `cubic7WithTransvectionHom k : ℤ² * ℤ →* SL₃(ℤ)` fails to be
injective (witnessed by `[g, [g, cubicB7⁻¹ g cubicB7]] = 1`). -/
theorem cubic7_transvection_obstruction (k : ℤ) (_hk : k ≠ 0) :
    ¬ Function.Injective (cubic7WithTransvectionHom k) := by
  intro hinj
  have h6 := (sl3_int_z2_free_z_structure (cubic7WithTransvectionHom k) hinj).2.2.2.2.2
  have htrans : sl3MapMatrix ℚ
      (cubic7WithTransvectionHom k (Monoid.Coprod.inr (Multiplicative.ofAdd 1))) =
      1 + Matrix.vecMulVec (![(k : ℚ), 0, 0]) (![0, 1, 0]) := by
    have hinr : cubic7WithTransvectionHom k (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) =
        elem01SL3 k := by
      change elem01SL3 k ^ (1 : ℤ) = elem01SL3 k
      exact zpow_one _
    rw [hinr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elem01SL3, sl3MapMatrix]
  have hdot : dotProduct (![(0 : ℚ), 1, 0]) (![(k : ℚ), 0, 0]) = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  apply h6 ![(k : ℚ), 0, 0] ![0, 1, 0] hdot htrans (Multiplicative.ofAdd (0, -1)) (by decide)
  -- Check `(cubicB7⁻¹) 1 0 = 0`!
  have hB7inv : ((cubicB7⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![-2, -1, -1; 0, 0, 1; 1, 1, 1] := by
    have hmul : (cubicB7 : Matrix (Fin 3) (Fin 3) ℤ) * !![-2, -1, -1; 0, 0, 1; 1, 1, 1] = 1 := by
      decide
    calc ((cubicB7⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
        = ((cubicB7⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
          ((cubicB7 : Matrix (Fin 3) (Fin 3) ℤ) * !![-2, -1, -1; 0, 0, 1; 1, 1, 1]) := by
          rw [hmul, Matrix.mul_one]
      _ = ((cubicB7⁻¹ * cubicB7 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) * !![-2, -1, -1; 0, 0, 1; 1, 1, 1] := by
          rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      _ = !![-2, -1, -1; 0, 0, 1; 1, 1, 1] := by simp
  have hval : cubic7WithTransvectionHom k (Monoid.Coprod.inl (Multiplicative.ofAdd (0, -1))) =
      cubicB7⁻¹ := by
    change cubicA7 ^ (0 : ℤ) * cubicB7 ^ (-1 : ℤ) = cubicB7⁻¹
    simp
  rw [hval]
  simp [sl3MapMatrix, hB7inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Z2Z.AlgebraicBarriers
