/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Nilpotent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal unipotent obstruction over `SL₃(ℚ)` (Theorem 4)

Proves `Z2Z.Unipotent.no_unipotent_z2_free_z_sl3_rat`: no homomorphism `φ : ℤ² * ℤ →* SL₃(ℚ)`
whose `ℤ²` factor is unipotent (`(φ(inl u) - 1)^3 = 0`) can be injective.
-/

@[expose] public section

namespace Z2Z.Unipotent

open Matrix Z2Z.CoprodWord

/-! ### Universal commutator identities for rank-1 unipotents and Bruhat cells -/

private lemma unip_double_comm_alg (A B : Matrix (Fin 3) (Fin 3) ℚ)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAB : A * B = 0 ∨ B * A = 0) :
    (1 + A) * ((1 + A) * (1 + B) * (1 - A) * (1 - B)) =
      ((1 + A) * (1 + B) * (1 - A) * (1 - B)) * (1 + A) := by
  rcases hAB with hAB0 | hBA0
  · have hC : (1 + A) * (1 + B) * (1 - A) * (1 - B) = 1 - B * A := by
      have h1 : (1 + A) * (1 + B) = 1 + A + B := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hAB0, add_zero]; abel
      have h2 : (1 - A) * (1 - B) = 1 - A - B := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hAB0, sub_zero]; abel
      rw [Matrix.mul_assoc ((1 + A) * (1 + B)), h1, h2]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        ← sq, hA2, hB2, hAB0]
      abel
    have hABA : A * (B * A) = 0 := by rw [← Matrix.mul_assoc, hAB0, Matrix.zero_mul]
    have hBA2 : B * A * A = 0 := by rw [Matrix.mul_assoc, ← sq, hA2, Matrix.mul_zero]
    rw [hC]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, hABA, hBA2]
    abel
  · have hC : (1 + A) * (1 + B) * (1 - A) * (1 - B) = 1 + A * B := by
      have h1 : (1 + B) * (1 - A) = 1 + B - A := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hBA0, sub_zero]; abel
      calc (1 + A) * (1 + B) * (1 - A) * (1 - B)
          = (1 + A) * ((1 + B) * (1 - A)) * (1 - B) := by simp only [Matrix.mul_assoc]
        _ = (1 + A) * (1 + B - A) * (1 - B) := by rw [h1]
        _ = (1 + B + A * B) * (1 - B) := by
            congr 1
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
              ← sq, hA2]
            abel
        _ = 1 + A * B := by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub,
              Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, ← sq, hB2, Matrix.mul_zero]
            abel
    have hA2B : A * (A * B) = 0 := by rw [← Matrix.mul_assoc, ← sq, hA2, Matrix.zero_mul]
    have hABA : A * B * A = 0 := by rw [Matrix.mul_assoc, hBA0, Matrix.mul_zero]
    rw [hC]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2B, hABA]
    abel

/-- If `A, B ∈ M₃(ℚ)` satisfy `A² = 0`, `B² = 0`, and `A * B = 0 ∨ B * A = 0`, then
`X = 1 + A` and `Y = 1 + B` satisfy `[X, [X, Y]] = 1`. -/
theorem double_comm_eq_one_of_sq_zero_mul_zero
    {X Y : Matrix.SpecialLinearGroup (Fin 3) ℚ}
    (hX2 : ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2 = 0)
    (hY2 : ((Y : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2 = 0)
    (hAB : ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) * ((Y : Matrix (Fin 3) (Fin 3) ℚ) - 1) = 0 ∨
      ((Y : Matrix (Fin 3) (Fin 3) ℚ) - 1) * ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) = 0) :
    let C : Matrix.SpecialLinearGroup (Fin 3) ℚ := X * Y * X⁻¹ * Y⁻¹
    X * C * X⁻¹ * C⁻¹ = 1 := by
  intro C
  set A : Matrix (Fin 3) (Fin 3) ℚ := (X : Matrix (Fin 3) (Fin 3) ℚ) - 1
  set B : Matrix (Fin 3) (Fin 3) ℚ := (Y : Matrix (Fin 3) (Fin 3) ℚ) - 1
  have hXeq : (X : Matrix (Fin 3) (Fin 3) ℚ) = 1 + A := by simp [A]
  have hYeq : (Y : Matrix (Fin 3) (Fin 3) ℚ) = 1 + B := by simp [B]
  have hXinv : ((X⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) = 1 - A := by
    have hmul : (X : Matrix (Fin 3) (Fin 3) ℚ) * (1 - A) = 1 := by
      have h1 : (1 + A) * (1 - A) = 1 := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← sq, hX2]; abel
      rw [hXeq, h1]
    calc ((X⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
        = ((X⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
          ((X : Matrix (Fin 3) (Fin 3) ℚ) * (1 - A)) := by rw [hmul, Matrix.mul_one]
      _ = (((X⁻¹ * X : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)) * (1 - A) := by
          rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      _ = 1 - A := by simp
  have hYinv : ((Y⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) = 1 - B := by
    have hmul : (Y : Matrix (Fin 3) (Fin 3) ℚ) * (1 - B) = 1 := by
      have h1 : (1 + B) * (1 - B) = 1 := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← sq, hY2]; abel
      rw [hYeq, h1]
    calc ((Y⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
        = ((Y⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
          ((Y : Matrix (Fin 3) (Fin 3) ℚ) * (1 - B)) := by rw [hmul, Matrix.mul_one]
      _ = (((Y⁻¹ * Y : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)) * (1 - B) := by
          rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      _ = 1 - B := by simp
  have hcomm : X * C = C * X := by
    apply Subtype.ext
    have hCmat : (C : Matrix (Fin 3) (Fin 3) ℚ) = (1 + A) * (1 + B) * (1 - A) * (1 - B) := by
      simp only [C, Matrix.SpecialLinearGroup.coe_mul, hXeq, hYeq, hXinv, hYinv]
    change (X : Matrix (Fin 3) (Fin 3) ℚ) * (C : Matrix (Fin 3) (Fin 3) ℚ) =
      (C : Matrix (Fin 3) (Fin 3) ℚ) * (X : Matrix (Fin 3) (Fin 3) ℚ)
    rw [hCmat, hXeq]
    exact unip_double_comm_alg A B hX2 hY2 hAB
  rw [hcomm, mul_inv_cancel_right, mul_inv_cancel]

/-- Explicit `3 × 3` Bruhat-cell commutator identity: for `Y₀ = !![1, α, 0; 0, 1, α; 0, 0, 1]`
and `B₀ = !![1, 0, 0; 0, 1, 0; c, 0, 1]`, setting `C₀ = Y₀ B₀ Y₀⁻¹` and `D₀ = C₀ B₀ C₀⁻¹`,
`D₀` and `B₀` commute. -/
private lemma bruhat_cell_comm (α c : ℚ) :
    let Y₀ : Matrix (Fin 3) (Fin 3) ℚ := !![1, α, 0; 0, 1, α; 0, 0, 1]
    let Y₀inv : Matrix (Fin 3) (Fin 3) ℚ := !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1]
    let B₀ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; c, 0, 1]
    let B₀inv : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; -c, 0, 1]
    let C₀ := Y₀ * B₀ * Y₀inv
    let C₀inv := Y₀ * B₀inv * Y₀inv
    let D₀ := C₀ * B₀ * C₀inv
    D₀ * B₀ = B₀ * D₀ := by
  intro Y₀ Y₀inv B₀ B₀inv C₀ C₀inv D₀
  -- Observe directly that row 0 of `C₀` and `C₀inv` is `(1, 0, 0)`!
  have hC0_row0 : ∀ j : Fin 3, C₀ 0 j = if j = 0 then 1 else 0 := by
    intro j; fin_cases j <;>
      simp [C₀, Y₀, Y₀inv, B₀, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hC0inv_row0 : ∀ j : Fin 3, C₀inv 0 j = if j = 0 then 1 else 0 := by
    intro j; fin_cases j <;>
      simp [C₀inv, Y₀, Y₀inv, B₀inv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hCC : C₀ * C₀inv = 1 := by
    have hYY : Y₀inv * Y₀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y₀, Y₀inv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hYY' : Y₀ * Y₀inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y₀, Y₀inv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hBB : B₀ * B₀inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B₀, B₀inv, Fin.sum_univ_three] <;> ring
    calc C₀ * C₀inv = Y₀ * B₀ * (Y₀inv * Y₀) * B₀inv * Y₀inv := by simp only [C₀, C₀inv, Matrix.mul_assoc]
      _ = Y₀ * (B₀ * B₀inv) * Y₀inv := by rw [hYY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBB, Matrix.mul_one, hYY']
  -- Hence `D₀ - 1 = c • (col₂ C₀) ⊗ e₀*` with `(col₂ C₀)_0 = C₀ 0 2 = 0`!
  have hD0_form : ∀ i j : Fin 3, D₀ i j = (1 : Matrix (Fin 3) (Fin 3) ℚ) i j +
      if j = 0 then c * C₀ i 2 else 0 := by
    intro i j
    have hB0_split : B₀ = 1 + Matrix.of (fun a b : Fin 3 => if a = 2 ∧ b = 0 then c else 0) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [B₀]
    have hD_exp : D₀ = 1 + C₀ * Matrix.of (fun a b : Fin 3 => if a = 2 ∧ b = 0 then c else 0) * C₀inv := by
      dsimp only [D₀]
      rw [hB0_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hCC]
    rw [hD_exp]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      hC0inv_row0]
    fin_cases j <;> simp <;> ring
  have hC0_02 : C₀ 0 2 = 0 := by simpa using hC0_row0 2
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hD0_form]
  fin_cases i <;> fin_cases j <;> simp [B₀, hC0_02, Matrix.one_apply] <;> ring

/-- Type 2a obstruction: if `φ(inl (1, 0)) = 1 + u₀ ⊗ α₁` and `φ(inl (0, 1)) = 1 + u₀ ⊗ α₂`
(with `α₁ ⬝ᵥ u₀ = α₂ ⬝ᵥ u₀ = 0`), then `φ` is not injective. -/
private lemma not_injective_of_type2a
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ)
    (u₀ α₁ α₂ : Fin 3 → ℚ)
    (hd1 : dotProduct α₁ u₀ = 0) (hd2 : dotProduct α₂ u₀ = 0)
    (hX1 : (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (1, 0))) : Matrix (Fin 3) (Fin 3) ℚ) =
      1 + Matrix.vecMulVec u₀ α₁)
    (hX2 : (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (0, 1))) : Matrix (Fin 3) (Fin 3) ℚ) =
      1 + Matrix.vecMulVec u₀ α₂) :
    ¬ Function.Injective φ := by
  intro hφ
  have hmul_vv : ∀ β₁ β₂ : Fin 3 → ℚ, dotProduct β₁ u₀ = 0 →
      (1 + Matrix.vecMulVec u₀ β₁) * (1 + Matrix.vecMulVec u₀ β₂) =
      1 + Matrix.vecMulVec u₀ (β₁ + β₂) := by
    intro β₁ β₂ hd
    have hvv : Matrix.vecMulVec u₀ β₁ * Matrix.vecMulVec u₀ β₂ = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
      have hsum : β₁ 0 * u₀ 0 + β₁ 1 * u₀ 1 + β₁ 2 * u₀ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hd
      linear_combination u₀ i * β₂ j * hsum
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hvv,
      add_zero, add_assoc]
    congr 1
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hzpow_vv : ∀ (M : Matrix.SpecialLinearGroup (Fin 3) ℚ) (β : Fin 3 → ℚ),
      dotProduct β u₀ = 0 → (M : Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec u₀ β →
      ∀ k : ℤ, ((M ^ k : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 + Matrix.vecMulVec u₀ ((k : ℚ) • β) := by
    intro M β hd hM k
    have hnat : ∀ n : ℕ, ((M ^ n : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 + Matrix.vecMulVec u₀ ((n : ℚ) • β) := by
      intro n
      induction n with
      | zero => ext i j; simp
      | succ n ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hM,
          hmul_vv ((n : ℚ) • β) β (by rw [smul_dotProduct, hd, smul_zero])]
        congr 1; ext i j
        simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring
    have hinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 + Matrix.vecMulVec u₀ (-β) := by
      have hmul1 : (M : Matrix (Fin 3) (Fin 3) ℚ) * (1 + Matrix.vecMulVec u₀ (-β)) = 1 := by
        rw [hM, hmul_vv β (-β) hd, add_neg_cancel]
        ext i j; simp
      calc ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
          = ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            ((M : Matrix (Fin 3) (Fin 3) ℚ) * (1 + Matrix.vecMulVec u₀ (-β))) := by
            rw [hmul1, Matrix.mul_one]
        _ = ((M⁻¹ * M : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            (1 + Matrix.vecMulVec u₀ (-β)) := by
            rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
        _ = 1 + Matrix.vecMulVec u₀ (-β) := by simp
    have hnat_inv : ∀ n : ℕ,
        (((M⁻¹) ^ n : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
          1 + Matrix.vecMulVec u₀ ((n : ℚ) • (-β)) := by
      intro n
      induction n with
      | zero => ext i j; simp
      | succ n ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hinv,
          hmul_vv ((n : ℚ) • (-β)) (-β) (by rw [smul_dotProduct, neg_dotProduct, hd, neg_zero, smul_zero])]
        congr 1; ext i j
        simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hnat n
    · rw [zpow_neg, zpow_natCast, ← inv_pow, hnat_inv n]
      congr 1; ext i j; simp [Matrix.vecMulVec_apply]
  have hformula : ∀ m n : ℤ,
      (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 + Matrix.vecMulVec u₀ ((m : ℚ) • α₁ + (n : ℚ) • α₂) := by
    intro m n
    have hdecomp : Multiplicative.ofAdd (m, n) =
        (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ m *
        (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ^ n := by
      apply Multiplicative.toAdd.injective
      ext <;> simp
    rw [hdecomp, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow,
      Matrix.SpecialLinearGroup.coe_mul,
      hzpow_vv _ α₁ hd1 hX1 m, hzpow_vv _ α₂ hd2 hX2 n,
      hmul_vv _ _ (by rw [smul_dotProduct, hd1, smul_zero])]
  -- Helper: given any `q₁ q₂ : ℚ`, find `(m, n) ≠ (0, 0)` in `ℤ × ℤ` with `m * q₁ + n * q₂ = 0`.
  have hex_int_rel : ∀ q₁ q₂ : ℚ, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ (m : ℚ) * q₁ + (n : ℚ) * q₂ = 0 := by
    intro q₁ q₂
    by_cases h1 : q₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1]⟩
    · refine ⟨q₂.num * (q₁.den : ℤ), -(q₁.num * (q₂.den : ℤ)), Or.inr ?_, ?_⟩
      · have hq1n : q₁.num ≠ 0 := Rat.num_ne_zero.mpr h1
        have hq2d : (q₂.den : ℤ) ≠ 0 := by exact_mod_cast q₂.den_pos.ne'
        exact neg_ne_zero.mpr (mul_ne_zero hq1n hq2d)
      · simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        linear_combination (q₂.num : ℚ) * rat_den_mul_self q₁ - (q₁.num : ℚ) * rat_den_mul_self q₂
  set G : Matrix.SpecialLinearGroup (Fin 3) ℚ := φ (Monoid.Coprod.inr (Multiplicative.ofAdd 1))
  obtain ⟨m, n, hmn, hdotG⟩ :=
    hex_int_rel (dotProduct α₁ (G.1.mulVec u₀)) (dotProduct α₂ (G.1.mulVec u₀))
  obtain ⟨m', n', hmn', hdotGi⟩ :=
    hex_int_rel (dotProduct α₁ (G⁻¹.1.mulVec u₀)) (dotProduct α₂ (G⁻¹.1.mulVec u₀))
  set u : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (m, n)
  set v : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (m', n')
  set r : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hu : u ≠ 1 := by
    intro h; have := congrArg Multiplicative.toAdd h
    rcases hmn with hm | hn
    · exact hm (congrArg Prod.fst this)
    · exact hn (congrArg Prod.snd this)
  have hv : v ≠ 1 := by
    intro h; have := congrArg Multiplicative.toAdd h
    rcases hmn' with hm | hn
    · exact hm (congrArg Prod.fst this)
    · exact hn (congrArg Prod.snd this)
  have hr : r ≠ 1 := by decide
  -- Show `φ (inl u)` commutes with `G * φ (inl v) * G⁻¹`!
  set β : Fin 3 → ℚ := (m : ℚ) • α₁ + (n : ℚ) • α₂
  set β' : Fin 3 → ℚ := (m' : ℚ) • α₁ + (n' : ℚ) • α₂
  have hβ_Gu : dotProduct β (G.1.mulVec u₀) = 0 := by
    simp only [β, add_dotProduct, smul_dotProduct, smul_eq_mul]; exact hdotG
  have hβ'_Giu : dotProduct β' (G⁻¹.1.mulVec u₀) = 0 := by
    simp only [β', add_dotProduct, smul_dotProduct, smul_eq_mul]; exact hdotGi
  have hcomm_mat : (φ (Monoid.Coprod.inl u)) * (G * φ (Monoid.Coprod.inl v) * G⁻¹) =
      (G * φ (Monoid.Coprod.inl v) * G⁻¹) * (φ (Monoid.Coprod.inl u)) := by
    apply Subtype.ext
    have hT : (φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec u₀ β :=
      hformula m n
    have hT' : (φ (Monoid.Coprod.inl v) : Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec u₀ β' :=
      hformula m' n'
    have hS : ((G * φ (Monoid.Coprod.inl v) * G⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) =
        1 + G.1 * Matrix.vecMulVec u₀ β' * G⁻¹.1 := by
      calc ((G * φ (Monoid.Coprod.inl v) * G⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
              Matrix (Fin 3) (Fin 3) ℚ)
          = G.1 * (1 + Matrix.vecMulVec u₀ β') * G⁻¹.1 := by
            simp only [Matrix.SpecialLinearGroup.coe_mul, hT']
        _ = G.1 * G⁻¹.1 + G.1 * Matrix.vecMulVec u₀ β' * G⁻¹.1 := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
        _ = 1 + G.1 * Matrix.vecMulVec u₀ β' * G⁻¹.1 := by rw [sl_mul_inv G]
    have h12 : Matrix.vecMulVec u₀ β * (G.1 * Matrix.vecMulVec u₀ β' * G⁻¹.1) = 0 := by
      have hmid : Matrix.vecMulVec u₀ β * G.1 * Matrix.vecMulVec u₀ β' = 0 := by
        ext i j
        have hdot : dotProduct β (G.1.mulVec u₀) = 0 := hβ_Gu
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hdot
        linear_combination u₀ i * β' j * hdot
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmid, Matrix.zero_mul]
    have h21 : (G.1 * Matrix.vecMulVec u₀ β' * G⁻¹.1) * Matrix.vecMulVec u₀ β = 0 := by
      have hmid : Matrix.vecMulVec u₀ β' * G⁻¹.1 * Matrix.vecMulVec u₀ β = 0 := by
        ext i j
        have hdot : dotProduct β' (G⁻¹.1.mulVec u₀) = 0 := hβ'_Giu
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hdot
        linear_combination u₀ i * β j * hdot
      calc (G.1 * Matrix.vecMulVec u₀ β' * G⁻¹.1) * Matrix.vecMulVec u₀ β
          = G.1 * (Matrix.vecMulVec u₀ β' * G⁻¹.1 * Matrix.vecMulVec u₀ β) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hmid, Matrix.mul_zero]
    simp only [Matrix.SpecialLinearGroup.coe_mul, hT, hS, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, h12, h21]
    abel
  -- Hence `[inl u, inr r * inl v * (inr r)⁻¹]` lies in `ker φ`, contradicting `comm_inl_conj_ne_one`!
  let a : Z2FreeZ := Monoid.Coprod.inl u
  let b : Z2FreeZ := Monoid.Coprod.inr r * Monoid.Coprod.inl v * (Monoid.Coprod.inr r)⁻¹
  have hrel : φ (a * b * a⁻¹ * b⁻¹) = 1 := by
    have hba : φ b = G * φ (Monoid.Coprod.inl v) * G⁻¹ := by
      simp [b, G, r, map_mul, map_inv]
    simp only [map_mul, map_inv, hba]
    change φ (Monoid.Coprod.inl u) * (G * φ (Monoid.Coprod.inl v) * G⁻¹) *
      (φ (Monoid.Coprod.inl u))⁻¹ * (G * φ (Monoid.Coprod.inl v) * G⁻¹)⁻¹ = 1
    rw [hcomm_mat, mul_inv_cancel_right, mul_inv_cancel]
  exact comm_inl_conj_ne_one hu hv hr (hφ (by rw [hrel, map_one]))

/-- Helper: upper-unitriangular conjugation turns `1 + G (t E₀₂) G⁻¹` (with `G 2 0 ≠ 0`,
`G⁻¹ 2 0 ≠ 0`) into `1 + (t * G 2 0 * G⁻¹ 2 0) E₂₀` in a few lines via `vecMulVec`. -/
private lemma bruhat_conj_B (G Gi : Matrix (Fin 3) (Fin 3) ℚ) (t : ℚ)
    (hGiG : Gi * G = 1) (hG20 : G 2 0 ≠ 0) (hGi20 : Gi 2 0 ≠ 0) :
    let pU : ℚ := -(Gi 2 1 / Gi 2 0)
    let rU : ℚ := G 0 0 / G 2 0
    let qU : ℚ := G 1 0 / G 2 0
    let U : Matrix (Fin 3) (Fin 3) ℚ := !![1, pU, rU; 0, 1, qU; 0, 0, 1]
    let Uinv : Matrix (Fin 3) (Fin 3) ℚ := !![1, -pU, pU * qU - rU; 0, 1, -qU; 0, 0, 1]
    Uinv * (1 + G * (t • stdRegNilp ^ 2) * Gi) * U =
      !![1, 0, 0; 0, 1, 0; t * G 2 0 * Gi 2 0, 0, 1] := by
  intro pU rU qU U Uinv
  have hUinvU : Uinv * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hGiG20 : Gi 2 0 * G 0 0 + Gi 2 1 * G 1 0 + Gi 2 2 * G 2 0 = 0 := by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 2 0) hGiG
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  -- Factor `G * (t • E₀₂) * Gi = t • vecMulVec (col₀ G) (row₂ Gi)`!
  set vcol : Fin 3 → ℚ := fun i => G i 0
  set vrow : Fin 3 → ℚ := fun j => Gi 2 j
  have hfac : G * (t • stdRegNilp ^ 2) * Gi = t • Matrix.vecMulVec vcol vrow := by
    rw [stdRegNilp_sq]
    ext i j
    simp [vcol, vrow, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]
    ring
  have hUinv_v : Uinv.mulVec vcol = ![0, 0, G 2 0] := by
    ext i; fin_cases i
    · simp [Uinv, vcol, pU, qU, rU, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hG20, hGi20]; ring
    · simp [Uinv, vcol, qU, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hG20]; ring
    · simp [Uinv, vcol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv_U : Matrix.vecMul vrow U = ![Gi 2 0, 0, 0] := by
    ext j; fin_cases j
    · simp [U, vrow, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [U, vrow, pU, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      field_simp [hGi20]; ring
    · simp [U, vrow, qU, rU, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      field_simp [hG20]
      linear_combination hGiG20
  have hconj_vv : Uinv * Matrix.vecMulVec vcol vrow * U =
      Matrix.vecMulVec (Uinv.mulVec vcol) (Matrix.vecMul vrow U) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three]
    ring
  rw [hfac, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUinvU,
    Matrix.mul_smul, Matrix.smul_mul, hconj_vv, hUinv_v, hv_U]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Helper for Type 2c (already conjugated into `ℚ stdRegNilp + ℚ stdRegNilp²`). -/
private lemma no_unipotent_type2c
    (ψ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ)
    (hψ : Function.Injective ψ)
    (a₁ b₁ a₂ b₂ : ℚ) (ha_ne : a₁ ≠ 0 ∨ a₂ ≠ 0)
    (hψ_exp : ∀ m n : ℤ,
      (ψ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) : Matrix (Fin 3) (Fin 3) ℚ) =
        matExp (((m : ℚ) * a₁ + (n : ℚ) * a₂) • stdRegNilp +
          ((m : ℚ) * b₁ + (n : ℚ) * b₂) • stdRegNilp ^ 2)) : False := by
  have hex_u1 : ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ (p : ℚ) * a₁ + (q : ℚ) * a₂ = 0 := by
    by_cases h1 : a₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1]⟩
    · refine ⟨a₂.num * (a₁.den : ℤ), -(a₁.num * (a₂.den : ℤ)), Or.inr ?_, ?_⟩
      · exact neg_ne_zero.mpr (mul_ne_zero (Rat.num_ne_zero.mpr h1)
          (by exact_mod_cast a₂.den_pos.ne'))
      · simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        linear_combination (a₂.num : ℚ) * rat_den_mul_self a₁ - (a₁.num : ℚ) * rat_den_mul_self a₂
  obtain ⟨p, q, hpq_ne, hpq_a⟩ := hex_u1
  set u₁ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (p, q)
  have hu1_ne : u₁ ≠ 1 := by
    intro h; have := congrArg Multiplicative.toAdd h
    rcases hpq_ne with hp | hq
    · exact hp (congrArg Prod.fst this)
    · exact hq (congrArg Prod.snd this)
  have hu1_sq_ne : u₁ * u₁ ≠ 1 := by
    intro h; have := congrArg Multiplicative.toAdd h
    rcases hpq_ne with hp | hq
    · have := congrArg Prod.fst this; simp [u₁] at this; omega
    · have := congrArg Prod.snd this; simp [u₁] at this; omega
  set t : ℚ := (p : ℚ) * b₁ + (q : ℚ) * b₂
  set X := ψ (Monoid.Coprod.inl u₁)
  have hX_mat : (X : Matrix (Fin 3) (Fin 3) ℚ) = 1 + t • stdRegNilp ^ 2 := by
    have h1 := hψ_exp p q
    rw [hpq_a, zero_smul, zero_add] at h1
    have hN4 : stdRegNilp ^ 4 = 0 := by rw [pow_succ, stdRegNilp_cube, Matrix.zero_mul]
    have hsq : (t • stdRegNilp ^ 2) ^ 2 = 0 := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, ← pow_add, hN4, smul_zero, smul_zero]
    simpa [X, u₁, t, matExp, hsq] using h1
  have ht_ne : t ≠ 0 := by
    intro h0
    apply hu1_ne
    apply Monoid.Coprod.inl_injective (M := Multiplicative (ℤ × ℤ)) (N := Multiplicative ℤ)
    apply hψ
    apply Subtype.ext
    simpa [h0] using hX_mat
  set r : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hr_ne : r ≠ 1 := by decide
  set G := ψ (Monoid.Coprod.inr r)
  set Gi : Matrix (Fin 3) (Fin 3) ℚ := G⁻¹.1
  set B := G * X * G⁻¹
  have hGGi : G.1 * Gi = 1 := sl_mul_inv G
  have hGiG : Gi * G.1 = 1 := sl_inv_mul G
  have hX2 : ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2 = 0 := by
    have hN4 : stdRegNilp ^ 4 = 0 := by rw [pow_succ, stdRegNilp_cube, Matrix.zero_mul]
    rw [hX_mat, add_sub_cancel_left, sq, Matrix.smul_mul, Matrix.mul_smul, ← pow_add, hN4]
    simp
  have hB_exp : B.1 = 1 + G.1 * (t • stdRegNilp ^ 2) * Gi := by
    simp only [B, Gi, Matrix.SpecialLinearGroup.coe_mul, hX_mat, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hGGi]
  have hB2 : ((B : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2 = 0 := by
    have hBsub : (B : Matrix (Fin 3) (Fin 3) ℚ) - 1 =
        G.1 * ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) * Gi := by
      rw [hB_exp, hX_mat, add_sub_cancel_left, add_sub_cancel_left]
    rw [hBsub]
    calc (G.1 * ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) * Gi) ^ 2
        = G.1 * ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) * (Gi * G.1) *
          ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) * Gi := by simp only [sq, Matrix.mul_assoc]
      _ = G.1 * (((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 2) * Gi := by
          rw [hGiG, Matrix.mul_one]; simp only [sq, Matrix.mul_assoc]
      _ = 0 := by rw [hX2]; simp
  by_cases hG20 : G.1 2 0 = 0 ∨ Gi 2 0 = 0
  · -- Subcase 2c(i): `(X - 1)(B - 1) = 0 ∨ (B - 1)(X - 1) = 0` -> `[X, [X, B]] = 1`!
    have hAB : ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) * ((B : Matrix (Fin 3) (Fin 3) ℚ) - 1) = 0 ∨
        ((B : Matrix (Fin 3) (Fin 3) ℚ) - 1) * ((X : Matrix (Fin 3) (Fin 3) ℚ) - 1) = 0 := by
      have hBsub : (B : Matrix (Fin 3) (Fin 3) ℚ) - 1 = G.1 * (t • stdRegNilp ^ 2) * Gi := by
        rw [hB_exp, add_sub_cancel_left]
      have hXsub : (X : Matrix (Fin 3) (Fin 3) ℚ) - 1 = t • stdRegNilp ^ 2 := by
        rw [hX_mat, add_sub_cancel_left]
      rw [hXsub, hBsub, stdRegNilp_sq]
      rcases hG20 with h1 | h2
      · left; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1]
      · right; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h2]
    have hcomm := double_comm_eq_one_of_sq_zero_mul_zero hX2 hB2 hAB
    let aW : Z2FreeZ := Monoid.Coprod.inl u₁
    let bW : Z2FreeZ := Monoid.Coprod.inr r * Monoid.Coprod.inl u₁ * (Monoid.Coprod.inr r)⁻¹
    let cW : Z2FreeZ := aW * bW * aW⁻¹ * bW⁻¹
    have hrel : ψ (aW * cW * aW⁻¹ * cW⁻¹) = 1 := by
      simpa [aW, bW, cW, X, G, B, map_mul, map_inv] using hcomm
    exact double_comm_inl_ne_one hu1_ne hu1_sq_ne hr_ne (hψ (by rw [hrel, map_one]))
  · -- Subcase 2c(ii): `G 2 0 ≠ 0 ∧ Gi 2 0 ≠ 0` -> Bruhat-cell upper-unitriangular conjugation!
    push Not at hG20
    obtain ⟨hG20_ne, hGi20_ne⟩ := hG20
    set pU : ℚ := -(Gi 2 1 / Gi 2 0)
    set rU : ℚ := G.1 0 0 / G.1 2 0
    set qU : ℚ := G.1 1 0 / G.1 2 0
    let U : Matrix (Fin 3) (Fin 3) ℚ := !![1, pU, rU; 0, 1, qU; 0, 0, 1]
    let Uinv : Matrix (Fin 3) (Fin 3) ℚ := !![1, -pU, pU * qU - rU; 0, 1, -qU; 0, 0, 1]
    have hUUinv : U * Uinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hUinvU : Uinv * U = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    set c : ℚ := t * G.1 2 0 * Gi 2 0
    have hUinvBU : Uinv * B.1 * U = !![1, 0, 0; 0, 1, 0; c, 0, 1] := by
      rw [hB_exp]; exact bruhat_conj_B G.1 Gi t hGiG hG20_ne hGi20_ne
    obtain ⟨p₂, q₂, a, b, ha_ne0, hψ_u2_comb⟩ :
        ∃ (p₂ q₂ : ℤ) (a b : ℚ), a ≠ 0 ∧
          ∀ m n : ℤ,
            (ψ (Monoid.Coprod.inl (Multiplicative.ofAdd (m * p₂ + n * p, m * q₂ + n * q))) :
              Matrix (Fin 3) (Fin 3) ℚ) =
              matExp (((m : ℚ) * a) • stdRegNilp + ((m : ℚ) * b + (n : ℚ) * t) • stdRegNilp ^ 2) := by
      rcases ha_ne with ha1 | ha2
      · refine ⟨1, 0, a₁, b₁, ha1, fun m n => ?_⟩
        rw [hψ_exp]; congr 1
        have hA : ((m * 1 + n * p : ℤ) : ℚ) * a₁ + ((m * 0 + n * q : ℤ) : ℚ) * a₂ =
            (m : ℚ) * a₁ := by push_cast; linear_combination (n : ℚ) * hpq_a
        have hB : ((m * 1 + n * p : ℤ) : ℚ) * b₁ + ((m * 0 + n * q : ℤ) : ℚ) * b₂ =
            (m : ℚ) * b₁ + (n : ℚ) * t := by dsimp only [t]; push_cast; ring
        rw [hA, hB]
      · refine ⟨0, 1, a₂, b₂, ha2, fun m n => ?_⟩
        rw [hψ_exp]; congr 1
        have hA : ((m * 0 + n * p : ℤ) : ℚ) * a₁ + ((m * 1 + n * q : ℤ) : ℚ) * a₂ =
            (m : ℚ) * a₂ := by push_cast; linear_combination (n : ℚ) * hpq_a
        have hB : ((m * 0 + n * p : ℤ) : ℚ) * b₁ + ((m * 1 + n * q : ℤ) : ℚ) * b₂ =
            (m : ℚ) * b₂ + (n : ℚ) * t := by dsimp only [t]; push_cast; ring
        rw [hA, hB]
    set r₁ : ℚ := (b + a * (qU - pU)) / t
    set r₂ : ℚ := (a ^ 2 / 2) / t
    set m : ℤ := ((r₁.den * r₂.den : ℕ) : ℤ)
    set n : ℤ := -(r₁.num * (r₂.den : ℤ) + r₂.num * ((r₁.den : ℤ) ^ 2 * (r₂.den : ℤ)))
    have hm_pos : 0 < m := Int.natCast_pos.mpr (mul_pos r₁.den_pos r₂.den_pos)
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hz0 : (m : ℚ) * (b + a * (qU - pU)) + (m : ℚ) ^ 2 * (a ^ 2 / 2) + (n : ℚ) * t = 0 := by
      have hsum : (m : ℚ) * r₁ + (m : ℚ) ^ 2 * r₂ + (n : ℚ) = 0 := by
        dsimp only [m, n]; simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_pow,
          Int.cast_natCast, Nat.cast_mul]
        linear_combination (r₂.den : ℚ) * rat_den_mul_self r₁ +
          (r₁.den : ℚ) ^ 2 * (r₂.den : ℚ) * rat_den_mul_self r₂
      have hmul := congrArg (fun x => x * t) hsum
      simp only [r₁, r₂, add_mul, mul_assoc, div_mul_cancel₀ _ ht_ne, zero_mul] at hmul
      linarith
    set u₀ : Multiplicative (ℤ × ℤ) :=
      Multiplicative.ofAdd (m * p₂ + n * p, m * q₂ + n * q)
    set Y := ψ (Monoid.Coprod.inl u₀)
    set α : ℚ := (m : ℚ) * a
    have hα_ne : α ≠ 0 := mul_ne_zero (by exact_mod_cast hm_ne) ha_ne0
    have hUinvYU : Uinv * Y.1 * U = !![1, α, 0; 0, 1, α; 0, 0, 1] := by
      have hY_eq := hψ_u2_comb m n
      have hY_explicit : Y.1 =
          !![1, α, (m : ℚ) * b + (n : ℚ) * t + α ^ 2 / 2; 0, 1, α; 0, 0, 1] := by
        change (ψ (Monoid.Coprod.inl (Multiplicative.ofAdd (m * p₂ + n * p, m * q₂ + n * q))) :
          Matrix (Fin 3) (Fin 3) ℚ) = _
        rw [hY_eq]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [matExp, stdRegNilp, sq, α] <;> ring
      rw [hY_explicit]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three, α]
      linear_combination hz0
    have hu0_ne : u₀ ≠ 1 := by
      intro h1
      have hY1 : Y.1 = 1 := by
        change (ψ (Monoid.Coprod.inl u₀) : Matrix (Fin 3) (Fin 3) ℚ) = 1
        rw [h1, map_one, map_one]; rfl
      rw [hY1, Matrix.mul_one, hUinvU] at hUinvYU
      have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 1) hUinvYU
      simp at h01
      exact hα_ne h01.symm
    have hUinvYinvU : Uinv * Y⁻¹.1 * U = !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1] := by
      have hYYi : (!![1, α, 0; 0, 1, α; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
          !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      calc Uinv * Y⁻¹.1 * U
          = (Uinv * Y⁻¹.1 * U) * ((Uinv * Y.1 * U) * !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1]) := by
            rw [hUinvYU, hYYi, Matrix.mul_one]
        _ = Uinv * (Y⁻¹.1 * ((U * Uinv) * Y.1)) * U * !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1] := by
            simp only [Matrix.mul_assoc]
        _ = !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1] := by
            rw [hUUinv, Matrix.one_mul, sl_inv_mul Y, Matrix.mul_one, hUinvU, Matrix.one_mul]
    have hUinvBinvU : Uinv * B⁻¹.1 * U = !![1, 0, 0; 0, 1, 0; -c, 0, 1] := by
      have hBBi : (!![1, 0, 0; 0, 1, 0; c, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
          !![1, 0, 0; 0, 1, 0; -c, 0, 1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      calc Uinv * B⁻¹.1 * U
          = (Uinv * B⁻¹.1 * U) * ((Uinv * B.1 * U) * !![1, 0, 0; 0, 1, 0; -c, 0, 1]) := by
            rw [hUinvBU, hBBi, Matrix.mul_one]
        _ = Uinv * (B⁻¹.1 * ((U * Uinv) * B.1)) * U * !![1, 0, 0; 0, 1, 0; -c, 0, 1] := by
            simp only [Matrix.mul_assoc]
        _ = !![1, 0, 0; 0, 1, 0; -c, 0, 1] := by
            rw [hUUinv, Matrix.one_mul, sl_inv_mul B, Matrix.mul_one, hUinvU, Matrix.one_mul]
    set γ_sl := Y * B * Y⁻¹
    set δ_sl := γ_sl * B * γ_sl⁻¹
    have hUinvγU : Uinv * γ_sl.1 * U =
        !![1, α, 0; 0, 1, α; 0, 0, 1] * !![1, 0, 0; 0, 1, 0; c, 0, 1] *
        !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1] := by
      rw [← hUinvYU, ← hUinvBU, ← hUinvYinvU]
      simp only [γ_sl, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul,
        ← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul]
    have hUinvγinvU : Uinv * γ_sl⁻¹.1 * U =
        !![1, α, 0; 0, 1, α; 0, 0, 1] * !![1, 0, 0; 0, 1, 0; -c, 0, 1] *
        !![1, -α, α ^ 2; 0, 1, -α; 0, 0, 1] := by
      have hγinv : γ_sl⁻¹ = Y * B⁻¹ * Y⁻¹ := by
        simp [γ_sl, _root_.mul_inv_rev, mul_assoc]
      rw [hγinv, ← hUinvYU, ← hUinvBinvU, ← hUinvYinvU]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul,
        ← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul]
    have hUinvδU : Uinv * δ_sl.1 * U =
        (Uinv * γ_sl.1 * U) * (Uinv * B.1 * U) * (Uinv * γ_sl⁻¹.1 * U) := by
      simp only [δ_sl, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul,
        ← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul]
    have hδB_conj : (Uinv * δ_sl.1 * U) * (Uinv * B.1 * U) =
        (Uinv * B.1 * U) * (Uinv * δ_sl.1 * U) := by
      rw [hUinvδU, hUinvγU, hUinvγinvU, hUinvBU]
      exact bruhat_cell_comm α c
    have hδB : δ_sl * B = B * δ_sl := by
      apply Subtype.ext
      have h1 : Uinv * (δ_sl.1 * B.1) * U = Uinv * (B.1 * δ_sl.1) * U := by
        calc Uinv * (δ_sl.1 * B.1) * U
            = (Uinv * δ_sl.1 * U) * (Uinv * B.1 * U) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul]
          _ = (Uinv * B.1 * U) * (Uinv * δ_sl.1 * U) := hδB_conj
          _ = Uinv * (B.1 * δ_sl.1) * U := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul]
      calc (δ_sl * B : Matrix.SpecialLinearGroup (Fin 3) ℚ).1
          = U * (Uinv * (δ_sl.1 * B.1) * U) * Uinv := by
            simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uinv * (B.1 * δ_sl.1) * U) * Uinv := by rw [h1]
        _ = (B * δ_sl : Matrix.SpecialLinearGroup (Fin 3) ℚ).1 := by
            simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uinv, hUUinv, Matrix.one_mul, Matrix.mul_one]
    let y₀W : Z2FreeZ := Monoid.Coprod.inl u₀
    let βW : Z2FreeZ := Monoid.Coprod.inr r * Monoid.Coprod.inl u₁ * (Monoid.Coprod.inr r)⁻¹
    let γW : Z2FreeZ := y₀W * βW * y₀W⁻¹
    let δW : Z2FreeZ := γW * βW * γW⁻¹
    have hrel : ψ (δW * βW * δW⁻¹ * βW⁻¹) = 1 := by
      have hψβ : ψ βW = B := by simp [βW, B, G, X, map_mul, map_inv]
      have hψγ : ψ γW = γ_sl := by simp [γW, y₀W, γ_sl, Y, hψβ, map_mul, map_inv]
      have hψδ : ψ δW = δ_sl := by simp [δW, δ_sl, hψγ, hψβ, map_mul, map_inv]
      simp only [map_mul, map_inv, hψδ, hψβ]
      rw [hδB, mul_inv_cancel_right, mul_inv_cancel]
    exact bruhat_comm_ne_one hu0_ne hu1_ne hr_ne (hψ (by rw [hrel, map_one]))

/-- **Theorem 4 (Universal unipotent obstruction over `SL₃(ℚ)`)**:
No homomorphism `φ : ℤ² * ℤ →* SL₃(ℚ)` whose `ℤ²` factor consists of unipotent matrices is
injective. -/
theorem no_unipotent_z2_free_z_sl3_rat
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ)
    (hunip : ∀ u : Multiplicative (ℤ × ℤ),
      ((φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) - 1) ^ 3 = 0) :
    ¬ Function.Injective φ := by
  intro hφ
  set U₁ : Matrix (Fin 3) (Fin 3) ℚ := (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (1, 0)))).1
  set U₂ : Matrix (Fin 3) (Fin 3) ℚ := (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (0, 1)))).1
  set X₁ := matLog U₁
  set X₂ := matLog U₂
  have hU1 : (U₁ - 1) ^ 3 = 0 := hunip _
  have hU2 : (U₂ - 1) ^ 3 = 0 := hunip _
  have hX1_cube : X₁ ^ 3 = 0 := matLog_cube hU1
  have hX2_cube : X₂ ^ 3 = 0 := matLog_cube hU2
  have hU_comm : ∀ u v : Multiplicative (ℤ × ℤ),
      (φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) *
      (φ (Monoid.Coprod.inl v) : Matrix (Fin 3) (Fin 3) ℚ) =
      (φ (Monoid.Coprod.inl v) : Matrix (Fin 3) (Fin 3) ℚ) *
      (φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) := by
    intro u v
    have h1 : φ (Monoid.Coprod.inl u) * φ (Monoid.Coprod.inl v) =
        φ (Monoid.Coprod.inl v) * φ (Monoid.Coprod.inl u) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm u v]
    exact congrArg Subtype.val h1
  have hX_comm : X₁ * X₂ = X₂ * X₁ := matLog_comm (hU_comm _ _)
  have hlog_hom : ∀ m n : ℤ,
      matLog (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) : Matrix (Fin 3) (Fin 3) ℚ) =
        (m : ℚ) • X₁ + (n : ℚ) • X₂ := by
    have hlog_add : ∀ u v : Multiplicative (ℤ × ℤ),
        matLog (φ (Monoid.Coprod.inl (u * v)) : Matrix (Fin 3) (Fin 3) ℚ) =
        matLog (φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) +
        matLog (φ (Monoid.Coprod.inl v) : Matrix (Fin 3) (Fin 3) ℚ) := by
      intro u v
      have hmul : (φ (Monoid.Coprod.inl (u * v)) : Matrix (Fin 3) (Fin 3) ℚ) =
          (φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) *
          (φ (Monoid.Coprod.inl v) : Matrix (Fin 3) (Fin 3) ℚ) := by
        rw [map_mul, map_mul]; rfl
      rw [hmul]
      exact matLog_mul_of_comm (hunip u) (hunip v) (hU_comm u v)
    let logAddHom : ℤ × ℤ →+ Matrix (Fin 3) (Fin 3) ℚ :=
      { toFun := fun p =>
          matLog (φ (Monoid.Coprod.inl (Multiplicative.ofAdd p)) : Matrix (Fin 3) (Fin 3) ℚ)
        map_zero' := by
          have : (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (0 : ℤ × ℤ))) :
              Matrix (Fin 3) (Fin 3) ℚ) = 1 := by simp
          rw [this]; simp [matLog]
        map_add' := fun p q => by
          rw [ofAdd_add]; exact hlog_add _ _ }
    intro m n
    have hdecomp : (m, n) = m • ((1 : ℤ), (0 : ℤ)) + n • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    have h1 := congrArg logAddHom hdecomp
    rw [map_add, map_zsmul, map_zsmul] at h1
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) h1
    change matLog (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) : Matrix (Fin 3) (Fin 3) ℚ)
        i j = m • (X₁ i j) + n • (X₂ i j) at hij
    simpa [Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul] using hij
  have hli : ∀ a b : ℚ, a • X₁ + b • X₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    let D : ℕ := a.den * b.den
    have hD_pos : 0 < D := mul_pos a.den_pos b.den_pos
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    let m : ℤ := a.num * (b.den : ℤ)
    let n : ℤ := b.num * (a.den : ℤ)
    have hm_cast : (m : ℚ) = (D : ℚ) * a := by
      dsimp only [m, D]; simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      linear_combination -(b.den : ℚ) * rat_den_mul_self a
    have hn_cast : (n : ℚ) = (D : ℚ) * b := by
      dsimp only [n, D]; simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      linear_combination -(a.den : ℚ) * rat_den_mul_self b
    have hlog0 : matLog (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) :
        Matrix (Fin 3) (Fin 3) ℚ) = 0 := by
      rw [hlog_hom m n, hm_cast, hn_cast, mul_smul, mul_smul, ← smul_add, hab, smul_zero]
    have hU1' : (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) :
        Matrix (Fin 3) (Fin 3) ℚ) = 1 := by
      rw [← matExp_matLog (hunip _), hlog0]; simp [matExp]
    have hmn0 : Multiplicative.ofAdd (m, n) = 1 := by
      apply Monoid.Coprod.inl_injective (M := Multiplicative (ℤ × ℤ)) (N := Multiplicative ℤ)
      apply hφ
      apply Subtype.ext
      simpa using hU1'
    have hm0 : m = 0 := congrArg Prod.fst (congrArg Multiplicative.toAdd hmn0)
    have hn0 : n = 0 := congrArg Prod.snd (congrArg Multiplicative.toAdd hmn0)
    exact ⟨(mul_eq_zero.mp (by rw [← hm_cast, hm0, Int.cast_zero])).resolve_left hD_ne,
      (mul_eq_zero.mp (by rw [← hn_cast, hn0, Int.cast_zero])).resolve_left hD_ne⟩
  have hexp_vv : ∀ (U : Matrix (Fin 3) (Fin 3) ℚ) (u α : Fin 3 → ℚ),
      (U - 1) ^ 3 = 0 → dotProduct α u = 0 → matLog U = Matrix.vecMulVec u α →
      U = 1 + Matrix.vecMulVec u α := by
    intro U u α hU hd hlog
    have hsq : (Matrix.vecMulVec u α) ^ 2 = 0 := by
      rw [sq]; ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
      have hsum : α 0 * u 0 + α 1 * u 1 + α 2 * u 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hd
      linear_combination u i * α j * hsum
    rw [← matExp_matLog hU, hlog]
    simp [matExp, hsq]
  rcases rank_two_comm_nilpotent_cases hX1_cube hX2_cube hX_comm hli with
    ⟨u₀, α₁, α₂, _, hd1, hd2, hX1_eq, hX2_eq⟩ |
    ⟨u₁, u₂, α, _, hd1, hd2, hX1_eq, hX2_eq⟩ |
    ⟨P, a₁, b₁, a₂, b₂, ha_ne, hP1, hP2⟩
  · exact not_injective_of_type2a φ u₀ α₁ α₂ hd1 hd2
      (hexp_vv U₁ u₀ α₁ hU1 hd1 hX1_eq) (hexp_vv U₂ u₀ α₂ hU2 hd2 hX2_eq) hφ
  · -- Type 2b: reduce to Type 2a via contragredient `M ↦ (M⁻¹)ᵀ`!
    let contra : Matrix.SpecialLinearGroup (Fin 3) ℚ →* Matrix.SpecialLinearGroup (Fin 3) ℚ :=
      { toFun := fun M => ⟨((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
          Matrix (Fin 3) (Fin 3) ℚ)ᵀ, by rw [Matrix.det_transpose]; exact M⁻¹.2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun M N => by
          apply Subtype.ext
          change (((M * N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ)ᵀ =
            ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ *
            ((N⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ
          rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul] }
    have hcontra_inj : Function.Injective contra := by
      intro M N hMN
      have h1 : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀᵀ =
          ((N⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀᵀ :=
        congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) ℚ =>
          (X : Matrix (Fin 3) (Fin 3) ℚ)ᵀ) hMN
      rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at h1
      exact inv_injective (Subtype.ext h1)
    have hinv_trans : ∀ (M : Matrix.SpecialLinearGroup (Fin 3) ℚ) (u : Fin 3 → ℚ),
        dotProduct α u = 0 → (M : Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec u α →
        (contra M : Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec α (-u) := by
      intro M u hd hM
      have hsq : Matrix.vecMulVec u α * Matrix.vecMulVec u α = 0 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_three]
        have hsum : α 0 * u 0 + α 1 * u 1 + α 2 * u 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hd
        linear_combination u i * α j * hsum
      have hMinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
          1 - Matrix.vecMulVec u α := by
        have hmul : (M : Matrix (Fin 3) (Fin 3) ℚ) * (1 - Matrix.vecMulVec u α) = 1 := by
          rw [hM, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]; abel
        calc ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
            = ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
              ((M : Matrix (Fin 3) (Fin 3) ℚ) * (1 - Matrix.vecMulVec u α)) := by
              rw [hmul, Matrix.mul_one]
          _ = ((M⁻¹ * M : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
              (1 - Matrix.vecMulVec u α) := by
              rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
          _ = 1 - Matrix.vecMulVec u α := by simp
      change ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ = _
      rw [hMinv]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.vecMulVec_apply]; ring
      · have hji : j ≠ i := fun h => hij h.symm
        simp [Matrix.vecMulVec_apply, hij, hji]; ring
    have hdot1' : dotProduct (-u₁) α = 0 := by
      rw [neg_dotProduct, dotProduct_comm, hd1, neg_zero]
    have hdot2' : dotProduct (-u₂) α = 0 := by
      rw [neg_dotProduct, dotProduct_comm, hd2, neg_zero]
    exact not_injective_of_type2a (contra.comp φ) α (-u₁) (-u₂) hdot1' hdot2'
      (hinv_trans _ u₁ hd1 (hexp_vv U₁ u₁ α hU1 hd1 hX1_eq))
      (hinv_trans _ u₂ hd2 (hexp_vv U₂ u₂ α hU2 hd2 hX2_eq)) (hcontra_inj.comp hφ)
  · -- Type 2c: conjugate `φ` by `P` and invoke `no_unipotent_type2c`!
    let conjP : Matrix.SpecialLinearGroup (Fin 3) ℚ →* Matrix.SpecialLinearGroup (Fin 3) ℚ :=
      { toFun := fun M => ⟨(P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * M.1 * P, by
          rw [Matrix.det_mul, Matrix.det_mul, M.2, mul_one, mul_comm, ← Matrix.det_mul,
            gl_mul_inv P, Matrix.det_one]⟩
        map_one' := by apply Subtype.ext; simp [gl_inv_mul P]
        map_mul' := fun M N => by
          apply Subtype.ext
          change (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * (M.1 * N.1) * P =
            ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * M.1 * P) *
            ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * N.1 * P)
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℚ), gl_mul_inv P, Matrix.one_mul] }
    have hconjP_inj : Function.Injective conjP := by
      intro M N hMN
      have h1 : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * M.1 * P =
          (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * N.1 * P := congrArg Subtype.val hMN
      apply Subtype.ext
      calc M.1 = ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) * M.1 *
            ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) := by
            rw [gl_mul_inv P, Matrix.one_mul, Matrix.mul_one]
        _ = (P : Matrix (Fin 3) (Fin 3) ℚ) * ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * M.1 * P) *
            (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by simp only [Matrix.mul_assoc]
        _ = (P : Matrix (Fin 3) (Fin 3) ℚ) * ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * N.1 * P) *
            (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by rw [h1]
        _ = ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) * N.1 *
            ((P : Matrix (Fin 3) (Fin 3) ℚ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) := by
            simp only [Matrix.mul_assoc]
        _ = N.1 := by rw [gl_mul_inv P, Matrix.one_mul, Matrix.mul_one]
    refine no_unipotent_type2c (conjP.comp φ) (hconjP_inj.comp hφ) a₁ b₁ a₂ b₂ ha_ne ?_
    intro m n
    have hconj_exp : ∀ Y : Matrix (Fin 3) (Fin 3) ℚ,
        (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * matExp Y * P =
        matExp ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Y * P) := by
      intro Y
      have hYsq : ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Y * P) ^ 2 =
          (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) * Y ^ 2 * P := by
        simp only [sq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℚ), gl_mul_inv P, Matrix.one_mul]
      simp only [matExp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, gl_inv_mul P,
        Matrix.mul_smul, Matrix.smul_mul, hYsq]
    change (P⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) *
      (φ (Monoid.Coprod.inl (Multiplicative.ofAdd (m, n))) : Matrix (Fin 3) (Fin 3) ℚ) * P = _
    rw [← matExp_matLog (hunip _), hlog_hom m n, hconj_exp]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hP1, hP2]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

end Z2Z.Unipotent
