/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.CoprodWord
public import Order.Linear.Z2FreeZ.Statement

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-dimensional commuting nilpotent subalgebras of `M₃(ℚ)`

Proves `Z2Z.Unipotent.no_unipotent_z2_free_z_sl3_rat`: no homomorphism `φ : ℤ² * ℤ →* SL₃(ℚ)`
whose `ℤ²` factor is unipotent (`(φ(inl u) - 1)^3 = 0`) can be injective.

Also exports the reusable classification of 2-dimensional commuting nilpotent subalgebras of
`M₃(ℚ)` (`rank_two_comm_nilpotent_cases` and `exists_rank_one_in_comm_nilpotent_span`), used both
here and in Theorem 5 (`no_z2_in_so_form_int`).
-/

@[expose] public section

namespace Z2Z.Unipotent

open Matrix Z2Z.CoprodWord

/-! ### Logarithm, exponential, and rank-2 commuting nilpotent classification in `M₃(ℚ)` -/

/-- Matrix logarithm `log U = (U - 1) - (1/2) (U - 1)²` for 3-step unipotent matrices in `M₃(ℚ)`. -/
def matLog (U : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  (U - 1) - (1 / 2 : ℚ) • (U - 1) ^ 2

/-- Matrix exponential `exp X = 1 + X + (1/2) X²` for 3-step nilpotent matrices in `M₃(ℚ)`. -/
def matExp (X : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  1 + X + (1 / 2 : ℚ) • X ^ 2

/-- Standard regular nilpotent Jordan block `E₀₁ + E₁₂` in `M₃(ℚ)`. -/
def stdRegNilp : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

lemma stdRegNilp_sq : stdRegNilp ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdRegNilp, sq, Matrix.mul_apply, Fin.sum_univ_three]

lemma stdRegNilp_cube : stdRegNilp ^ 3 = 0 := by
  rw [pow_succ, stdRegNilp_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdRegNilp, Matrix.mul_apply, Fin.sum_univ_three]

lemma gl_mul_inv (P : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    (P : Matrix (Fin 3) (Fin 3) ℚ) * ((P : Matrix (Fin 3) (Fin 3) ℚ))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P.1 ((Matrix.isUnit_iff_isUnit_det P.1).mp P.isUnit)

lemma gl_inv_mul (P : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    ((P : Matrix (Fin 3) (Fin 3) ℚ))⁻¹ * (P : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
  Matrix.nonsing_inv_mul P.1 ((Matrix.isUnit_iff_isUnit_det P.1).mp P.isUnit)

lemma sl_mul_inv (G : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
    G.1 * G⁻¹.1 = 1 := by
  have h := congrArg Subtype.val (mul_inv_cancel G)
  rw [Matrix.SpecialLinearGroup.coe_mul] at h
  exact h

lemma sl_inv_mul (G : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
    G⁻¹.1 * G.1 = 1 := by
  have h := congrArg Subtype.val (inv_mul_cancel G)
  rw [Matrix.SpecialLinearGroup.coe_mul] at h
  exact h

lemma rat_den_mul_self (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  conv_lhs => arg 2; rw [← Rat.num_div_den q]
  exact mul_div_cancel₀ _ hd

lemma matLog_comm {U V : Matrix (Fin 3) (Fin 3) ℚ} (hUV : U * V = V * U) :
    matLog U * matLog V = matLog V * matLog U := by
  have h : ∀ A B : Matrix (Fin 3) (Fin 3) ℚ, A * B = B * A →
      (A - (1 / 2 : ℚ) • A ^ 2) * (B - (1 / 2 : ℚ) • B ^ 2) =
      (B - (1 / 2 : ℚ) • B ^ 2) * (A - (1 / 2 : ℚ) • A ^ 2) := by
    intro A B hAB
    have hA2B : A ^ 2 * B = B * A ^ 2 := by
      calc A ^ 2 * B = A * (A * B) := by rw [sq, Matrix.mul_assoc]
        _ = A * (B * A) := by rw [hAB]
        _ = (A * B) * A := by rw [← Matrix.mul_assoc]
        _ = (B * A) * A := by rw [hAB]
        _ = B * A ^ 2 := by rw [sq, Matrix.mul_assoc]
    have hAB2 : A * B ^ 2 = B ^ 2 * A := by
      calc A * B ^ 2 = (A * B) * B := by rw [sq, ← Matrix.mul_assoc]
        _ = (B * A) * B := by rw [hAB]
        _ = B * (A * B) := by rw [Matrix.mul_assoc]
        _ = B * (B * A) := by rw [hAB]
        _ = B ^ 2 * A := by rw [sq, ← Matrix.mul_assoc]
    have hA2B2 : A ^ 2 * B ^ 2 = B ^ 2 * A ^ 2 := by
      calc A ^ 2 * B ^ 2 = (A ^ 2 * B) * B := by rw [sq B, ← Matrix.mul_assoc]
        _ = (B * A ^ 2) * B := by rw [hA2B]
        _ = B * (A ^ 2 * B) := by rw [Matrix.mul_assoc]
        _ = B * (B * A ^ 2) := by rw [hA2B]
        _ = B ^ 2 * A ^ 2 := by rw [sq B, ← Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      hAB, hA2B, hAB2, hA2B2, smul_sub, smul_add]
    abel
  refine h (U - 1) (V - 1) ?_
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hUV]; abel

lemma matLog_cube {U : Matrix (Fin 3) (Fin 3) ℚ} (hU : (U - 1) ^ 3 = 0) :
    (matLog U) ^ 3 = 0 := by
  set N := U - 1
  have hN3 : N ^ 3 = 0 := hU
  have hN4 : N ^ 4 = 0 := by rw [pow_succ, hN3, Matrix.zero_mul]
  have hN5 : N ^ 5 = 0 := by rw [pow_succ, hN4, Matrix.zero_mul]
  have hN6 : N ^ 6 = 0 := by rw [pow_succ, hN5, Matrix.zero_mul]
  dsimp only [matLog]
  change (N - (1 / 2 : ℚ) • N ^ 2) ^ 3 = 0
  have hexp : (N - (1 / 2 : ℚ) • N ^ 2) ^ 3 =
      N ^ 3 - (3 / 2 : ℚ) • N ^ 4 + (3 / 4 : ℚ) • N ^ 5 - (1 / 8 : ℚ) • N ^ 6 := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hN3, hN4, hN5, hN6]
  simp

lemma matExp_matLog {U : Matrix (Fin 3) (Fin 3) ℚ} (hU : (U - 1) ^ 3 = 0) :
    matExp (matLog U) = U := by
  set N := U - 1
  have hN3 : N ^ 3 = 0 := hU
  have hN4 : N ^ 4 = 0 := by rw [pow_succ, hN3, Matrix.zero_mul]
  have hsq : (matLog U) ^ 2 = N ^ 2 - N ^ 3 + (1 / 4 : ℚ) • N ^ 4 := by
    dsimp only [matLog]
    change (N - (1 / 2 : ℚ) • N ^ 2) ^ 2 = _
    simp only [sq, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h3 : (N * (N * N)) i j = (N * N * N) i j := by simp only [Matrix.mul_assoc]
    have h4 : (N * N * (N * N)) i j = (N * N * N * N) i j := by simp only [Matrix.mul_assoc]
    linarith
  rw [matExp, hsq, hN3, hN4]
  dsimp only [matLog]
  change 1 + (N - (1 / 2 : ℚ) • N ^ 2) + (1 / 2 : ℚ) • (N ^ 2 - 0 + (1 / 4 : ℚ) • 0) = U
  ext i j
  simp only [N, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul]
  ring

lemma matLog_matExp {X : Matrix (Fin 3) (Fin 3) ℚ} (hX : X ^ 3 = 0) :
    matLog (matExp X) = X := by
  have hX4 : X ^ 4 = 0 := by rw [pow_succ, hX, Matrix.zero_mul]
  have hsub : matExp X - 1 = X + (1 / 2 : ℚ) • X ^ 2 := by
    dsimp only [matExp]; abel
  have hsq : (matExp X - 1) ^ 2 = X ^ 2 + X ^ 3 + (1 / 4 : ℚ) • X ^ 4 := by
    rw [hsub]
    simp only [sq, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h3 : (X * (X * X)) i j = (X * X * X) i j := by simp only [Matrix.mul_assoc]
    have h4 : (X * X * (X * X)) i j = (X * X * X * X) i j := by simp only [Matrix.mul_assoc]
    linarith
  dsimp only [matLog]
  rw [hsq, hsub, hX, hX4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

/-- If `X ∈ M₃(ℚ)` satisfies `X³ = 0` and `X² ≠ 0`, then `X` is `GL₃(ℚ)`-conjugate to `stdRegNilp`
and every nilpotent `Y` (`Y³ = 0`) commuting with `X` lies in `ℚ X + ℚ X²`. -/
lemma reg_nilpotent_conj_and_centralizer {X : Matrix (Fin 3) (Fin 3) ℚ}
    (hX3 : X ^ 3 = 0) (hX2 : X ^ 2 ≠ 0) :
    (∃ P : Matrix.GeneralLinearGroup (Fin 3) ℚ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X * P = stdRegNilp) ∧
    (∀ Y : Matrix (Fin 3) (Fin 3) ℚ, Y ^ 3 = 0 → X * Y = Y * X →
      ∃ c₁ c₂ : ℚ, Y = c₁ • X + c₂ • X ^ 2) := by
  -- Pick `v` with `X² *ᵥ v ≠ 0`.
  have hv_ex : ∃ v : Fin 3 → ℚ, (X ^ 2).mulVec v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hX2; ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  obtain ⟨v, hv⟩ := hv_ex
  set u₀ := (X ^ 2).mulVec v
  set u₁ := X.mulVec v
  set u₂ := v
  have hXu0 : X.mulVec u₀ = 0 := by
    rw [Matrix.mulVec_mulVec, ← pow_succ', hX3, Matrix.zero_mulVec]
  have hXu1 : X.mulVec u₁ = u₀ := by
    rw [Matrix.mulVec_mulVec, ← sq]
  have hXu2 : X.mulVec u₂ = u₁ := rfl
  have hli : LinearIndependent ℚ ![u₀, u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • u₀ + c 1 • u₁ + c 2 • u₂ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      have h := congrArg (X ^ 2).mulVec h0
      have hX2u0 : (X ^ 2).mulVec u₀ = 0 := by
        rw [Matrix.mulVec_mulVec, ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ', hX3,
          Matrix.mul_zero, Matrix.zero_mulVec]
      have hX2u1 : (X ^ 2).mulVec u₁ = 0 := by
        rw [Matrix.mulVec_mulVec, ← pow_succ, hX3, Matrix.zero_mulVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX2u0, hX2u1, smul_zero, zero_add,
        Matrix.mulVec_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_smul, add_zero] at h0
      have h := congrArg X.mulVec h0
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXu0, hXu1, smul_zero, zero_add,
        Matrix.mulVec_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    have hc0 : c 0 = 0 := by
      rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hv
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  -- Transition matrix `Pmat` with columns `u₀, u₁, u₂` is invertible!
  let Pmat : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of (fun i j => ![u₀, u₁, u₂] j i)
  have hPmat_mulVec : ∀ w : Fin 3 → ℚ, Pmat.mulVec w = w 0 • u₀ + w 1 • u₁ + w 2 • u₂ := by
    intro w; ext i
    simp [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hPmat_inj : Function.Injective Pmat.mulVecLin := by
    intro w₁ w₂ hw
    have hsub : Pmat.mulVec (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact hw
    rw [hPmat_mulVec] at hsub
    have hc := Fintype.linearIndependent_iff.mp hli (w₁ - w₂)
      (by simpa [Fin.sum_univ_three, add_assoc] using hsub)
    exact sub_eq_zero.mp (funext hc)
  have hPmat_bij : Function.Bijective Pmat.mulVecLin :=
    ⟨hPmat_inj, LinearMap.injective_iff_surjective.mp hPmat_inj⟩
  let eP : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) := LinearEquiv.ofBijective Pmat.mulVecLin hPmat_bij
  let Qmat : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of (fun i j => eP.symm (Pi.single j 1) i)
  have hPmat_Qmat : Pmat * Qmat = 1 := by
    ext i j
    have hqcol : Qmat.mulVec (Pi.single j 1) = eP.symm (Pi.single j 1) := by
      ext k; simp [Qmat, Matrix.mulVec_single]
    have hcol : (Pmat * Qmat).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hqcol]
      exact eP.apply_symm_apply (Pi.single j 1)
    have := congrFun hcol i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hPmat_det : Pmat.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPmat_Qmat
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let P : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPmat_det
  have hXP : X * Pmat = Pmat * stdRegNilp := by
    ext i j
    have hcol : ∀ k : Fin 3, (X * Pmat).mulVec (Pi.single k 1) =
        (Pmat * stdRegNilp).mulVec (Pi.single k 1) := by
      intro k
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPmat_mulVec]
      fin_cases k
      · simp [hXu0, stdRegNilp, hPmat_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [hXu1, stdRegNilp, hPmat_mulVec]
      · simp [hXu2, stdRegNilp, hPmat_mulVec]
    have := congrFun (hcol j) i
    simpa [Matrix.mulVec_single] using this
  have hconj : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X * P = stdRegNilp := by
    have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Pmat = 1 := gl_inv_mul P
    calc (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X * P
        = (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * (X * Pmat) := by rw [Matrix.mul_assoc]; rfl
      _ = (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * (Pmat * stdRegNilp) := by rw [hXP]
      _ = ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Pmat) * stdRegNilp := by rw [Matrix.mul_assoc]
      _ = stdRegNilp := by rw [hPinvP, Matrix.one_mul]
  refine ⟨⟨P, hconj⟩, fun Y hY3 hXY => ?_⟩
  -- Expand `Y *ᵥ u₂ = c₂ • u₀ + c₁ • u₁ + c₀ • u₂` via `eP.symm`.
  set coords : Fin 3 → ℚ := eP.symm (Y.mulVec u₂)
  have hYu2 : Y.mulVec u₂ = coords 0 • u₀ + coords 1 • u₁ + coords 2 • u₂ := by
    have h1 : Pmat.mulVec coords = Y.mulVec u₂ := eP.apply_symm_apply (Y.mulVec u₂)
    rw [← h1, hPmat_mulVec]
  have hYu1 : Y.mulVec u₁ = coords 1 • u₀ + coords 2 • u₁ := by
    rw [← hXu2, Matrix.mulVec_mulVec, ← hXY, ← Matrix.mulVec_mulVec, hYu2]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXu0, hXu1, hXu2, smul_zero, zero_add]
  have hYu0 : Y.mulVec u₀ = coords 2 • u₀ := by
    rw [← hXu1, Matrix.mulVec_mulVec, ← hXY, ← Matrix.mulVec_mulVec, hYu1]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXu0, hXu1, smul_zero, zero_add]
  have hc0 : coords 2 = 0 := by
    have hY3u0 : (Y ^ 3).mulVec u₀ = (coords 2 ^ 3) • u₀ := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, ← Matrix.mulVec_mulVec, hYu0,
        Matrix.mulVec_smul, smul_smul]
      congr 1; ring
    rw [hY3, Matrix.zero_mulVec] at hY3u0
    by_contra hne
    exact pow_ne_zero 3 hne ((smul_eq_zero.mp hY3u0.symm).resolve_right hv)
  refine ⟨coords 1, coords 0, ?_⟩
  -- Check equality on every vector `w = Pmat *ᵥ (eP.symm w)`!
  have heq_on : ∀ w : Fin 3 → ℚ, Y.mulVec w = (coords 1 • X + coords 0 • X ^ 2).mulVec w := by
    intro w
    have hw : w = eP.symm w 0 • u₀ + eP.symm w 1 • u₁ + eP.symm w 2 • u₂ := by
      have h1 : Pmat.mulVec (eP.symm w) = w := eP.apply_symm_apply w
      rw [hPmat_mulVec] at h1
      exact h1.symm
    rw [hw]
    have hX2u0 : (X ^ 2).mulVec u₀ = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ', hX3,
        Matrix.mul_zero, Matrix.zero_mulVec]
    have hX2u1 : (X ^ 2).mulVec u₁ = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_succ, hX3, Matrix.zero_mulVec]
    have hX2u2 : (X ^ 2).mulVec u₂ = u₀ := rfl
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      hYu0, hYu1, hYu2, hXu0, hXu1, hXu2, hX2u0, hX2u1, hX2u2, hc0, zero_smul, add_zero,
      smul_zero, zero_add, smul_add, smul_smul]
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext i j
  have := congrFun (heq_on (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- Any two commuting nilpotent matrices `X, Y ∈ M₃(ℚ)` (`X³ = Y³ = 0`, `X Y = Y X`) satisfy
`X² Y = 0` and `X Y² = 0`. -/
lemma comm_nilpotent_sq_mul_eq_zero {X Y : Matrix (Fin 3) (Fin 3) ℚ}
    (hX3 : X ^ 3 = 0) (hY3 : Y ^ 3 = 0) (hXY : X * Y = Y * X) :
    X ^ 2 * Y = 0 ∧ X * Y ^ 2 = 0 := by
  by_cases hX2 : X ^ 2 = 0
  · by_cases hY2 : Y ^ 2 = 0
    · rw [hX2, hY2, Matrix.zero_mul, Matrix.mul_zero]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, hcent⟩ := reg_nilpotent_conj_and_centralizer hY3 hY2
      obtain ⟨c₁, c₂, rfl⟩ := hcent X hX3 hXY.symm
      have hY4 : Y ^ 4 = 0 := by rw [pow_succ, hY3, Matrix.zero_mul]
      refine ⟨by rw [hX2, Matrix.zero_mul], ?_⟩
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← pow_succ', ← pow_add, hY3, hY4]
      simp
  · obtain ⟨_, hcent⟩ := reg_nilpotent_conj_and_centralizer hX3 hX2
    obtain ⟨c₁, c₂, rfl⟩ := hcent Y hY3 hXY
    have hX4 : X ^ 4 = 0 := by rw [pow_succ, hX3, Matrix.zero_mul]
    have hX5 : X ^ 5 = 0 := by rw [pow_succ, hX4, Matrix.zero_mul]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← pow_succ, ← pow_add, hX3, hX4]
      simp
    · simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      have h1 : X * (X * X) = 0 := by rw [← Matrix.mul_assoc, ← sq, ← pow_succ, hX3]
      rw [h1]; simp

lemma matExp_add_of_comm {X Y : Matrix (Fin 3) (Fin 3) ℚ}
    (hX3 : X ^ 3 = 0) (hY3 : Y ^ 3 = 0) (hXY : X * Y = Y * X) :
    matExp X * matExp Y = matExp (X + Y) := by
  obtain ⟨hX2Y, hXY2⟩ := comm_nilpotent_sq_mul_eq_zero hX3 hY3 hXY
  have hX2Y2 : X ^ 2 * Y ^ 2 = 0 := by
    rw [sq Y, ← Matrix.mul_assoc, hX2Y, Matrix.zero_mul]
  dsimp only [matExp]
  have hsq : (X + Y) ^ 2 = X ^ 2 + (2 : ℚ) • (X * Y) + Y ^ 2 := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, hXY]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hX2Y, hXY2, hX2Y2, smul_zero, add_zero]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma matLog_mul_of_comm {U V : Matrix (Fin 3) (Fin 3) ℚ}
    (hU : (U - 1) ^ 3 = 0) (hV : (V - 1) ^ 3 = 0) (hUV : U * V = V * U) :
    matLog (U * V) = matLog U + matLog V := by
  set X := matLog U
  set Y := matLog V
  have hX3 : X ^ 3 = 0 := matLog_cube hU
  have hY3 : Y ^ 3 = 0 := matLog_cube hV
  have hXY : X * Y = Y * X := matLog_comm hUV
  have hXY3 : (X + Y) ^ 3 = 0 := by
    obtain ⟨hX2Y, hXY2⟩ := comm_nilpotent_sq_mul_eq_zero hX3 hY3 hXY
    have hYX2 : Y * X ^ 2 = 0 := by
      calc Y * X ^ 2 = (Y * X) * X := by rw [sq, ← Matrix.mul_assoc]
        _ = (X * Y) * X := by rw [hXY]
        _ = X * (Y * X) := by rw [Matrix.mul_assoc]
        _ = X * (X * Y) := by rw [hXY]
        _ = X ^ 2 * Y := by rw [sq, ← Matrix.mul_assoc]
        _ = 0 := hX2Y
    have hY2X : Y ^ 2 * X = 0 := by
      calc Y ^ 2 * X = Y * (Y * X) := by rw [sq, Matrix.mul_assoc]
        _ = Y * (X * Y) := by rw [hXY]
        _ = (Y * X) * Y := by rw [← Matrix.mul_assoc]
        _ = (X * Y) * Y := by rw [hXY]
        _ = X * Y ^ 2 := by rw [sq, Matrix.mul_assoc]
        _ = 0 := hXY2
    have hXYX : X * Y * X = 0 := by rw [Matrix.mul_assoc, ← hXY, ← Matrix.mul_assoc, ← sq, hX2Y]
    have hYXY : Y * X * Y = 0 := by rw [← hXY, Matrix.mul_assoc, ← sq, hXY2]
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add]
    have h1 : X * X * X = 0 := by simpa [pow_succ] using hX3
    have h2 : Y * Y * Y = 0 := by simpa [pow_succ] using hY3
    have h3 : X * X * Y = 0 := by simpa [sq] using hX2Y
    have h4 : Y * X * X = 0 := by simpa [sq, Matrix.mul_assoc] using hYX2
    have h5 : X * Y * Y = 0 := by simpa [sq, Matrix.mul_assoc] using hXY2
    have h6 : Y * Y * X = 0 := by simpa [sq] using hY2X
    rw [h1, h2, h3, h4, h5, h6, hXYX, hYXY]
    simp
  have hprod : U * V = matExp (X + Y) := by
    rw [← matExp_matLog hU, ← matExp_matLog hV, matExp_add_of_comm hX3 hY3 hXY]
  rw [hprod, matLog_matExp hXY3]

/-- Any nonzero matrix `A ∈ M₃(ℚ)` with `A² = 0` is a rank-1 outer product `vecMulVec u α` with
`u ≠ 0`, `α ≠ 0`, and `α ⬝ᵥ u = 0`. -/
lemma rank_one_of_sq_eq_zero {A : Matrix (Fin 3) (Fin 3) ℚ} (hA0 : A ≠ 0) (hA2 : A ^ 2 = 0) :
    ∃ u α : Fin 3 → ℚ, u ≠ 0 ∧ α ≠ 0 ∧ dotProduct α u = 0 ∧ A = Matrix.vecMulVec u α := by
  have hcol_nz : ∃ j₀ : Fin 3, A.mulVec (Pi.single j₀ 1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hA0; ext i j
    have := congrFun (hall j) i
    simpa [Matrix.mulVec_single] using this
  obtain ⟨j₀, hj0⟩ := hcol_nz
  set u := A.mulVec (Pi.single j₀ 1)
  have hAu : A.mulVec u = 0 := by
    rw [Matrix.mulVec_mulVec, ← sq, hA2, Matrix.zero_mulVec]
  -- Every column `v = A *ᵥ e_j` is a scalar multiple of `u`: otherwise `u, v, e_{j₀}` are
  -- linearly independent in `ℚ³`, so they span `ℚ³`, hence `e_j = a u + b v + c e_{j₀}` and
  -- applying `A` yields `v = c u`, contradiction!
  have hcol_mult : ∀ j : Fin 3, ∃ c : ℚ, A.mulVec (Pi.single j 1) = c • u := by
    intro j
    by_contra hno
    set v := A.mulVec (Pi.single j 1)
    have hAv : A.mulVec v = 0 := by
      rw [Matrix.mulVec_mulVec, ← sq, hA2, Matrix.zero_mulVec]
    let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of (fun i k => ![u, v, Pi.single j₀ 1] k i)
    have hM_mulVec : ∀ w : Fin 3 → ℚ,
        M.mulVec w = w 0 • u + w 1 • v + w 2 • Pi.single j₀ 1 := by
      intro w; ext i
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hM_inj : Function.Injective M.mulVecLin := by
      intro w₁ w₂ hw
      have h0 : (w₁ - w₂) 0 • u + (w₁ - w₂) 1 • v + (w₁ - w₂) 2 • Pi.single j₀ 1 = 0 := by
        rw [← hM_mulVec, Matrix.mulVec_sub, sub_eq_zero]; exact hw
      have hw2 : (w₁ - w₂) 2 = 0 := by
        have h := congrArg A.mulVec h0
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAv, smul_zero, zero_add,
          Matrix.mulVec_zero] at h
        exact (smul_eq_zero.mp h).resolve_right hj0
      rw [hw2, zero_smul, add_zero] at h0
      have hw1 : (w₁ - w₂) 1 = 0 := by
        by_contra hne
        apply hno
        refine ⟨-((w₁ - w₂) 0 / (w₁ - w₂) 1), ?_⟩
        ext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        field_simp; linarith
      rw [hw1, zero_smul, add_zero] at h0
      have hw0 : (w₁ - w₂) 0 = 0 := (smul_eq_zero.mp h0).resolve_right hj0
      apply sub_eq_zero.mp; ext k; fin_cases k <;> assumption
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hM_inj (Pi.single j 1)
    have hspan : w 0 • u + w 1 • v + w 2 • Pi.single j₀ 1 = Pi.single j 1 := by
      rw [← hM_mulVec]; exact hw
    have hAspan := congrArg A.mulVec hspan
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAv, smul_zero, zero_add] at hAspan
    exact hno ⟨w 2, hAspan.symm⟩
  choose α hα using hcol_mult
  have hA_eq : A = Matrix.vecMulVec u α := by
    ext i j
    have := congrFun (hα j) i
    simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply, mul_comm] using this
  have hα0 : α ≠ 0 := by
    intro h0; apply hA0; rw [hA_eq, h0]; ext i j; simp [Matrix.vecMulVec_apply]
  have hdot : dotProduct α u = 0 := by
    have h1 : (dotProduct α u) • u = 0 := by
      have : A.mulVec u = (dotProduct α u) • u := by
        rw [hA_eq]; ext i
        simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [← this, hAu]
    exact (smul_eq_zero.mp h1).resolve_right hj0
  exact ⟨u, α, hj0, hα0, hdot, hA_eq⟩

/-- **Classification of 2-dimensional commuting nilpotent subalgebras of `M₃(ℚ)`**:
Every pair of linearly independent commuting nilpotent matrices `X₁, X₂ ∈ M₃(ℚ)` falls into
Type 2a (common 1-D image), Type 2b (common 2-D kernel), or Type 2c (regular nilpotent). -/
theorem rank_two_comm_nilpotent_cases {X₁ X₂ : Matrix (Fin 3) (Fin 3) ℚ}
    (h1 : X₁ ^ 3 = 0) (h2 : X₂ ^ 3 = 0) (hcomm : X₁ * X₂ = X₂ * X₁)
    (hli : ∀ a b : ℚ, a • X₁ + b • X₂ = 0 → a = 0 ∧ b = 0) :
    (∃ (u α₁ α₂ : Fin 3 → ℚ), u ≠ 0 ∧ dotProduct α₁ u = 0 ∧ dotProduct α₂ u = 0 ∧
      X₁ = Matrix.vecMulVec u α₁ ∧ X₂ = Matrix.vecMulVec u α₂) ∨
    (∃ (u₁ u₂ α : Fin 3 → ℚ), α ≠ 0 ∧ dotProduct α u₁ = 0 ∧ dotProduct α u₂ = 0 ∧
      X₁ = Matrix.vecMulVec u₁ α ∧ X₂ = Matrix.vecMulVec u₂ α) ∨
    (∃ (P : Matrix.GeneralLinearGroup (Fin 3) ℚ) (a₁ b₁ a₂ b₂ : ℚ),
      (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₁ * P = a₁ • stdRegNilp + b₁ • stdRegNilp ^ 2 ∧
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₂ * P = a₂ • stdRegNilp + b₂ • stdRegNilp ^ 2) := by
  by_cases hX1_sq : X₁ ^ 2 ≠ 0
  · -- Type 2c via `X₁`
    right; right
    obtain ⟨⟨P, hP⟩, hcent⟩ := reg_nilpotent_conj_and_centralizer h1 hX1_sq
    obtain ⟨c₁, c₂, hX2_eq⟩ := hcent X₂ h2 hcomm
    refine ⟨P, 1, 0, c₁, c₂, Or.inl one_ne_zero, by simp [hP], ?_⟩
    rw [hX2_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hP]
    have hPsq : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₁ ^ 2 * P = stdRegNilp ^ 2 := by
      have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
        gl_mul_inv P
      calc (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₁ ^ 2 * P
          = ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₁ * P) *
            ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₁ * P) := by
            simp only [sq, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℚ), hPPinv, Matrix.one_mul]
        _ = stdRegNilp ^ 2 := by rw [hP, sq]
    rw [hPsq]
  · push Not at hX1_sq
    by_cases hX2_sq : X₂ ^ 2 ≠ 0
    · -- Type 2c via `X₂`
      right; right
      obtain ⟨⟨P, hP⟩, hcent⟩ := reg_nilpotent_conj_and_centralizer h2 hX2_sq
      obtain ⟨c₁, c₂, hX1_eq⟩ := hcent X₁ h1 hcomm.symm
      refine ⟨P, c₁, c₂, 1, 0, Or.inr one_ne_zero, ?_, by simp [hP]⟩
      rw [hX1_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hP]
      have hPsq : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₂ ^ 2 * P = stdRegNilp ^ 2 := by
        have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
          gl_mul_inv P
        calc (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₂ ^ 2 * P
            = ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₂ * P) *
              ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * X₂ * P) := by
              simp only [sq, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℚ), hPPinv, Matrix.one_mul]
          _ = stdRegNilp ^ 2 := by rw [hP, sq]
      rw [hPsq]
    · push Not at hX2_sq
      -- Both `X₁² = 0` and `X₂² = 0`. Check whether `X₁ * X₂ = 0`!
      by_cases hprod : X₁ * X₂ ≠ 0
      · -- Then `Z = X₁ + X₂` has `Z² = 2 X₁ X₂ ≠ 0` and `Z³ = 0`, giving Type 2c!
        right; right
        set Z := X₁ + X₂
        have hZ2 : Z ^ 2 = (2 : ℚ) • (X₁ * X₂) := by
          have h1 : Z ^ 2 = X₁ ^ 2 + X₁ * X₂ + X₂ * X₁ + X₂ ^ 2 := by
            rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq, ← sq]; abel
          rw [h1, hX1_sq, hX2_sq, ← hcomm]
          ext i j; simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hZ2_ne : Z ^ 2 ≠ 0 := by
          rw [hZ2]; intro h0; apply hprod
          exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
        have hZ3 : Z ^ 3 = 0 := by
          have h1 : X₁ * X₂ * X₁ = 0 := by
            rw [hcomm, Matrix.mul_assoc, ← sq, hX1_sq, Matrix.mul_zero]
          have h2 : X₁ * X₂ * X₂ = 0 := by
            rw [Matrix.mul_assoc, ← sq, hX2_sq, Matrix.mul_zero]
          rw [pow_succ, hZ2, Matrix.smul_mul, Matrix.mul_add, h1, h2, add_zero, smul_zero]
        have hZX1 : Z * X₁ = X₁ * Z := by
          simp only [Z, Matrix.add_mul, Matrix.mul_add, hcomm]
        have hZX2 : Z * X₂ = X₂ * Z := by
          simp only [Z, Matrix.add_mul, Matrix.mul_add, hcomm]
        obtain ⟨⟨P, hP⟩, hcent⟩ := reg_nilpotent_conj_and_centralizer hZ3 hZ2_ne
        obtain ⟨a₁, b₁, hX1_eq⟩ := hcent X₁ h1 hZX1
        obtain ⟨a₂, b₂, hX2_eq⟩ := hcent X₂ h2 hZX2
        have hPsq : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Z ^ 2 * P = stdRegNilp ^ 2 := by
          have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
            gl_mul_inv P
          calc (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Z ^ 2 * P
              = ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Z * P) *
                ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Z * P) := by
                simp only [sq, Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℚ), hPPinv, Matrix.one_mul]
            _ = stdRegNilp ^ 2 := by rw [hP, sq]
        have ha_ne : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
          by_contra hboth; push Not at hboth
          have h12 := hli b₂ (-b₁) (by
            rw [hX1_eq, hX2_eq, hboth.1, hboth.2]
            simp only [zero_smul, zero_add, smul_smul, ← add_smul]
            have hz : b₂ * b₁ + -b₁ * b₂ = 0 := by ring
            rw [hz, zero_smul])
          have hb1_zero : b₁ = 0 := neg_eq_zero.mp h12.2
          have hX10 : X₁ = 0 := by rw [hX1_eq, hboth.1, hb1_zero]; simp
          exact one_ne_zero (hli 1 0 (by simp [hX10])).1
        refine ⟨P, a₁, b₁, a₂, b₂, ha_ne, ?_, ?_⟩
        · rw [hX1_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, hP, hPsq]
        · rw [hX2_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, hP, hPsq]
      · push Not at hprod
        -- `X₁² = X₂² = X₁ X₂ = X₂ X₁ = 0`! All three `X₁`, `X₂`, `X₁ + X₂` have rank 1!
        have hX1_ne : X₁ ≠ 0 := fun h => one_ne_zero (hli 1 0 (by simp [h])).1
        have hX2_ne : X₂ ≠ 0 := fun h => one_ne_zero (hli 0 1 (by simp [h])).2
        have hX12_ne : X₁ + X₂ ≠ 0 := fun h => one_ne_zero (hli 1 1 (by simpa using h)).1
        have hX12_sq : (X₁ + X₂) ^ 2 = 0 := by
          rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq, ← sq, hX1_sq, hX2_sq,
            hprod, ← hcomm, hprod]
          simp
        obtain ⟨u₁, α₁, hu1, hα1, hdot1, hX1_eq⟩ := rank_one_of_sq_eq_zero hX1_ne hX1_sq
        obtain ⟨u₂, α₂, hu2, hα2, hdot2, hX2_eq⟩ := rank_one_of_sq_eq_zero hX2_ne hX2_sq
        obtain ⟨u₃, α₃, hu3, hα3, _, hX12_eq⟩ := rank_one_of_sq_eq_zero hX12_ne hX12_sq
        -- Either `u₂ ∝ u₁` (Type 2a) or `α₂ ∝ α₁` (Type 2b).
        by_cases hu_dep : ∃ c : ℚ, u₂ = c • u₁
        · left
          obtain ⟨c, rfl⟩ := hu_dep
          refine ⟨u₁, α₁, c • α₂, hu1, hdot1, ?_, hX1_eq, ?_⟩
          · rw [smul_dotProduct, ← dotProduct_smul, hdot2]
          · rw [hX2_eq]; ext i j; simp [Matrix.vecMulVec_apply]; ring
        · by_cases hα_dep : ∃ c : ℚ, α₂ = c • α₁
          · right; left
            obtain ⟨c, rfl⟩ := hα_dep
            refine ⟨u₁, c • u₂, α₁, hα1, hdot1, ?_, hX1_eq, ?_⟩
            · rw [dotProduct_smul, ← smul_dotProduct, hdot2]
            · rw [hX2_eq]; ext i j; simp [Matrix.vecMulVec_apply]; ring
          · -- Contradiction: if neither `u₁, u₂` nor `α₁, α₂` are proportional, `X₁ + X₂`
            -- has rank 2.
            exfalso
            have hα_li : ∀ a b : ℚ, a • α₁ + b • α₂ = 0 → a = 0 ∧ b = 0 := by
              intro a b hab
              by_cases hb : b = 0
              · subst hb; simp only [zero_smul, add_zero] at hab
                exact ⟨(smul_eq_zero.mp hab).resolve_right hα1, rfl⟩
              · exfalso; apply hα_dep
                refine ⟨-(a / b), ?_⟩
                ext k
                have hk := congrFun hab k
                simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
                field_simp; linarith
            -- Find `w₁` with `α₁ ⬝ᵥ w₁ ≠ 0` and `α₂ ⬝ᵥ w₁ = 0`:
            have hex_dual : ∀ (β₁ β₂ : Fin 3 → ℚ),
                (∀ a b : ℚ, a • β₁ + b • β₂ = 0 → a = 0 ∧ b = 0) →
                ∃ w : Fin 3 → ℚ, dotProduct β₁ w ≠ 0 ∧ dotProduct β₂ w = 0 := by
              intro β₁ β₂ hβli
              by_contra hno; push Not at hno
              -- Then `∀ w, β₂ ⬝ᵥ w = 0 → β₁ ⬝ᵥ w = 0`, so `ker (β₂ ⬝ᵥ ·) ≤ ker (β₁ ⬝ᵥ ·)`!
              -- Pick `i₀` with `β₂ i₀ ≠ 0`. For every `k`, `w_k = β₂ i₀ • e_k - β₂ k • e_{i₀}`
              -- has `β₂ ⬝ᵥ w_k = 0`, hence `β₁ ⬝ᵥ w_k = 0`, giving `β₂ i₀ • β₁ - β₁ i₀ • β₂ = 0`!
              have hβ2_ne : β₂ ≠ 0 := fun h => one_ne_zero (hβli 0 1 (by simp [h])).2
              obtain ⟨i₀, hi0⟩ : ∃ i₀ : Fin 3, β₂ i₀ ≠ 0 := by
                by_contra hall; push Not at hall; exact hβ2_ne (funext hall)
              have hdep : β₂ i₀ • β₁ + (-(β₁ i₀)) • β₂ = 0 := by
                ext k
                let wk : Fin 3 → ℚ := β₂ i₀ • Pi.single k 1 - β₂ k • Pi.single i₀ 1
                have h2k : dotProduct β₂ wk = 0 := by
                  simp [wk, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul]; ring
                have h1k : dotProduct β₁ wk = 0 := by
                  by_contra hne; exact hno wk hne h2k
                simp [wk, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul] at h1k
                simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
                linarith
              exact hi0 (hβli _ _ hdep).1
            obtain ⟨w₁, hw1_1, hw1_2⟩ := hex_dual α₁ α₂ hα_li
            obtain ⟨w₂, hw2_2, hw2_1⟩ := hex_dual α₂ α₁ (fun a b h => (hα_li b a (by rwa [add_comm])).symm)
            have him1 : (X₁ + X₂).mulVec w₁ = (dotProduct α₁ w₁) • u₁ := by
              rw [Matrix.add_mulVec, hX1_eq, hX2_eq]
              ext i
              simp only [Pi.add_apply, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
                Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
              have h2 : α₂ 0 * w₁ 0 + α₂ 1 * w₁ 1 + α₂ 2 * w₁ 2 = 0 := by
                simpa [dotProduct, Fin.sum_univ_three] using hw1_2
              linear_combination u₂ i * h2
            have him2 : (X₁ + X₂).mulVec w₂ = (dotProduct α₂ w₂) • u₂ := by
              rw [Matrix.add_mulVec, hX1_eq, hX2_eq]
              ext i
              simp only [Pi.add_apply, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
                Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
              have h1 : α₁ 0 * w₂ 0 + α₁ 1 * w₂ 1 + α₁ 2 * w₂ 2 = 0 := by
                simpa [dotProduct, Fin.sum_univ_three] using hw2_1
              linear_combination u₁ i * h1
            have him1_3 : (X₁ + X₂).mulVec w₁ = (dotProduct α₃ w₁) • u₃ := by
              rw [hX12_eq]; ext i
              simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]; ring
            have him2_3 : (X₁ + X₂).mulVec w₂ = (dotProduct α₃ w₂) • u₃ := by
              rw [hX12_eq]; ext i
              simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]; ring
            have hu1_eq : u₁ = ((dotProduct α₃ w₁) / (dotProduct α₁ w₁)) • u₃ := by
              have h := him1.symm.trans him1_3
              rw [← inv_smul_smul₀ hw1_1 u₁, h, smul_smul, div_eq_inv_mul, mul_comm]
            have hu2_eq : u₂ = ((dotProduct α₃ w₂) / (dotProduct α₂ w₂)) • u₃ := by
              have h := him2.symm.trans him2_3
              rw [← inv_smul_smul₀ hw2_2 u₂, h, smul_smul, div_eq_inv_mul, mul_comm]
            have hα3w1 : dotProduct α₃ w₁ ≠ 0 := by
              intro h0; apply hu1; rw [hu1_eq, h0, zero_div, zero_smul]
            apply hu_dep
            refine ⟨((dotProduct α₃ w₂) / (dotProduct α₂ w₂)) /
                ((dotProduct α₃ w₁) / (dotProduct α₁ w₁)), ?_⟩
            rw [hu2_eq, hu1_eq, smul_smul,
              div_mul_cancel₀ _ (div_ne_zero hα3w1 hw1_1)]

/-- Corollary (used in Theorem 5): every 2-dimensional commuting nilpotent span in `M₃(ℚ)`
contains a nonzero rank-1 matrix `vecMulVec u α`. -/
theorem exists_rank_one_in_comm_nilpotent_span {X₁ X₂ : Matrix (Fin 3) (Fin 3) ℚ}
    (h1 : X₁ ^ 3 = 0) (h2 : X₂ ^ 3 = 0) (hcomm : X₁ * X₂ = X₂ * X₁)
    (hli : ∀ a b : ℚ, a • X₁ + b • X₂ = 0 → a = 0 ∧ b = 0) :
    ∃ (c₁ c₂ : ℚ) (u α : Fin 3 → ℚ), u ≠ 0 ∧ α ≠ 0 ∧
      c₁ • X₁ + c₂ • X₂ = Matrix.vecMulVec u α := by
  rcases rank_two_comm_nilpotent_cases h1 h2 hcomm hli with
    ⟨u, α₁, _, hu, _, _, hX1, _⟩ |
    ⟨u₁, _, α, hα, _, _, hX1, _⟩ |
    ⟨P, a₁, b₁, a₂, b₂, ha_ne, hP1, hP2⟩
  · have hα1 : α₁ ≠ 0 := by
      intro h0
      exact one_ne_zero (hli 1 0 (by rw [hX1, h0]; ext i j; simp [Matrix.vecMulVec_apply])).1
    exact ⟨1, 0, u, α₁, hu, hα1, by simp [hX1]⟩
  · have hu1 : u₁ ≠ 0 := by
      intro h0
      exact one_ne_zero (hli 1 0 (by rw [hX1, h0]; ext i j; simp [Matrix.vecMulVec_apply])).1
    exact ⟨1, 0, u₁, α, hu1, hα, by simp [hX1]⟩
  · -- `(-a₂) • X₁ + a₁ • X₂` conjugates to `(a₁ * b₂ - a₂ * b₁) • stdRegNilp²`!
    set det_ab := a₁ * b₂ - a₂ * b₁
    have hdet_ne : det_ab ≠ 0 := by
      intro h0
      have hconj0 : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * ((-a₂) • X₁ + a₁ • X₂) * P = 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hP1, hP2]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        linear_combination (stdRegNilp ^ 2) i j * h0
      have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
        gl_mul_inv P
      have hlin0 : (-a₂) • X₁ + a₁ • X₂ = 0 := by
        calc (-a₂) • X₁ + a₁ • X₂
            = ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) *
              ((-a₂) • X₁ + a₁ • X₂) *
              ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) := by
              rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
          _ = (P : Matrix (Fin 3) (Fin 3) ℚ) *
              ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * ((-a₂) • X₁ + a₁ • X₂) * P) *
              (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hconj0]; simp
      have ha0 := hli (-a₂) a₁ hlin0
      rcases ha_ne with h1' | h2'
      · exact h1' ha0.2
      · exact h2' (neg_eq_zero.mp ha0.1)
    let u : Fin 3 → ℚ := fun i => det_ab * (P : Matrix (Fin 3) (Fin 3) ℚ) i 0
    let α : Fin 3 → ℚ := fun j => (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) 2 j
    have hu_ne : u ≠ 0 := by
      intro h0
      have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * (P : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
        gl_inv_mul P
      have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) hPinvP
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h00
      have hc : ∀ i : Fin 3, (P : Matrix (Fin 3) (Fin 3) ℚ) i 0 = 0 := fun i =>
        (mul_eq_zero.mp (congrFun h0 i)).resolve_left hdet_ne
      simp [hc] at h00
    have hα_ne : α ≠ 0 := by
      intro h0
      have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * (P : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
        gl_inv_mul P
      have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 2 2) hPinvP
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h22
      have hr : ∀ j : Fin 3, (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) 2 j = 0 := fun j => congrFun h0 j
      simp [hr] at h22
    refine ⟨-a₂, a₁, u, α, hu_ne, hα_ne, ?_⟩
    have hconj : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * ((-a₂) • X₁ + a₁ • X₂) * P =
        det_ab • stdRegNilp ^ 2 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hP1, hP2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, det_ab]; ring
    have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
      gl_mul_inv P
    have hback : (-a₂) • X₁ + a₁ • X₂ =
        (P : Matrix (Fin 3) (Fin 3) ℚ) * (det_ab • stdRegNilp ^ 2) *
          (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by
      calc (-a₂) • X₁ + a₁ • X₂
          = ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) *
            ((-a₂) • X₁ + a₁ • X₂) *
            ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) := by
            rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
        _ = (P : Matrix (Fin 3) (Fin 3) ℚ) *
            ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * ((-a₂) • X₁ + a₁ • X₂) * P) *
            (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by simp only [Matrix.mul_assoc]
        _ = (P : Matrix (Fin 3) (Fin 3) ℚ) * (det_ab • stdRegNilp ^ 2) *
            (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by rw [hconj]
    rw [hback, Matrix.mul_smul, Matrix.smul_mul, stdRegNilp_sq]
    ext i j
    simp only [u, α, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_three, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring

end Z2Z.Unipotent
