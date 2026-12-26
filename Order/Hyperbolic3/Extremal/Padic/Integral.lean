/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Basic

/-!
# Universal collapse on integral groups `SL_n(𝒪_K)` and `SL_n(ℤ) ↪ GL_n(ℚ_p)`

Every integral matrix `h ∈ SL_n(𝒪_K)` satisfies `‖h‖_∞ = ‖h⁻¹‖_∞ = 1`, attaining extremal ratio
`1` at `(1, 1)` and forcing `μ_∞(h) ≤ 1`. Consequently, every matrix in `SL_n(ℤ)` (and every
congruence subgroup `Γ_n(M)`) satisfies `μ_∞(h) ≤ 1` in `GL_n(ℚ_p)` at every prime `p`.
-/

@[expose] public section

namespace PadicMu

open Matrix

/-- **Universal non-archimedean collapse on `SL_n(𝒪_K)`.** Every matrix `h ∈ SL_n(K)` with integral
entries (`maxNorm h ≤ 1`) attains extremal ratio `1` at `(1, 1)` and satisfies `μ_∞(h) ≤ 1`. -/
theorem muUltra_le_one_of_sl_integral_proved {n : ℕ} {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (hn : 1 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hint : maxNorm (h : Matrix (Fin n) (Fin n) K) ≤ 1) :
    maxExtremalRatio h.toGL 1 1 = 1 ∧ muUltra h.toGL ≤ 1 := by
  have h1 : maxNorm (h : Matrix (Fin n) (Fin n) K) = 1 :=
    maxNorm_sl_eq_one_of_le_one hn h hint
  have hinv_le : maxNorm ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) ≤ 1 := maxNorm_sl_inv_le_one h hint
  have hinv1 : maxNorm ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 :=
    maxNorm_sl_eq_one_of_le_one hn h⁻¹ hinv_le
  have hgl_coe : (h.toGL : Matrix (Fin n) (Fin n) K) = (h : Matrix (Fin n) (Fin n) K) := rfl
  have hgl_inv_coe : ((h.toGL⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [← map_inv]
    rfl
  have hratio : maxExtremalRatio h.toGL 1 1 = 1 := by
    unfold maxExtremalRatio
    simp only [one_mul, mul_one, hgl_coe, hgl_inv_coe, h1, hinv1, max_self, Units.val_one,
      maxNorm_one hn, div_one]
  exact ⟨hratio, (muUltra_le_maxExtremalRatio h.toGL 1 1).trans_eq hratio⟩

/-- **Universal collapse on `SL_n(ℤ)` at every prime `p`.** Every matrix `h ∈ SL_n(ℤ)` embedded
in `GL_n(ℚ_[p])` satisfies `μ_∞(h) ≤ 1`. -/
theorem muUltra_sl_int_padic_le_one_proved {n : ℕ} (hn : 1 ≤ n)
    (p : ℕ) [Fact p.Prime]
    (h : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    muUltra (toPadicGL p h) ≤ 1 := by
  let hp : Matrix.SpecialLinearGroup (Fin n) ℚ_[p] :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) h
  have hint : maxNorm (hp : Matrix (Fin n) (Fin n) ℚ_[p]) ≤ 1 := by
    rw [maxNorm_le_iff zero_le_one]
    intro i j
    change ‖((h : Matrix (Fin n) (Fin n) ℤ) i j : ℚ_[p])‖ ≤ 1
    exact norm_intCast_le_one _
  exact (muUltra_le_one_of_sl_integral_proved hn hp hint).2

end PadicMu
end
