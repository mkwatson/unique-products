/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.CoprodWord
public import Order.Linear.Z2FreeZ.Statement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit `SL₃(ℤ[1/2])` witness for `ℤ² * ℤ` (Theorem 1)

Proves `Z2Z.Witness.witness_z2FreeZ_sl3_zInvTwo`: the explicit 3-matrix homomorphism
`Z2Z.witnessHom : Z2FreeZ →* SL₃(ℤ[1/2])` is injective, certified by 2-adic projective ping-pong
on `ℚ³` using elementary 2-local arithmetic (`ℤ_(2)`). Consequently `ℤ² * ℤ` embeds into
`SL₃(ℤ[1/2])`, `SL₃(ℚ)`, and `SL₃(ℝ)`.

Literature credit: existence of embeddings `ℤ² * F_m ↪ SL₃(ℤ[1/p])` is due to G. A. Soifer
(*Int. J. Algebra Comput.* 22, 2012), and the nonarchimedean projective ping-pong framework in
`ℙ²(k)` is due to S. Douba, D. Kubrak, and K. Tsouvalas (arXiv:2505.13639, 2025).
-/

@[expose] public section

namespace Z2Z.Witness

open Matrix Z2Z Z2Z.CoprodWord

/-! ### Elementary 2-local arithmetic in `ℚ` -/

/-- Rational numbers belonging to the localization `ℤ_(2)`: ratios `a / b` with `b` odd. -/
def IsTwoInt (q : ℚ) : Prop :=
  ∃ a b : ℤ, Odd b ∧ q = (a : ℚ) / (b : ℚ)

/-- Units of `ℤ_(2)`: ratios `a / b` with both `a` and `b` odd. -/
def IsTwoUnit (q : ℚ) : Prop :=
  ∃ a b : ℤ, Odd a ∧ Odd b ∧ q = (a : ℚ) / (b : ℚ)

/-- Rational numbers congruent to `1` modulo `4 ℤ_(2)`. -/
def IsModFourOne (q : ℚ) : Prop :=
  ∃ r : ℚ, IsTwoInt r ∧ q = 1 + 4 * r

private lemma odd_ne_zero {b : ℤ} (hb : Odd b) : (b : ℚ) ≠ 0 := by
  rcases hb with ⟨k, rfl⟩
  exact_mod_cast (by omega : (2 * k + 1 : ℤ) ≠ 0)

private lemma isTwoInt_int (n : ℤ) : IsTwoInt (n : ℚ) :=
  ⟨n, 1, odd_one, by simp⟩

private lemma isTwoInt_natPow_two (k : ℕ) : IsTwoInt ((2 : ℚ) ^ k) :=
  ⟨(2 : ℤ) ^ k, 1, odd_one, by norm_cast; simp⟩

private lemma isTwoInt_add {x y : ℚ} (hx : IsTwoInt x) (hy : IsTwoInt y) :
    IsTwoInt (x + y) := by
  rcases hx with ⟨a, b, hb, rfl⟩
  rcases hy with ⟨c, d, hd, rfl⟩
  refine ⟨a * d + c * b, b * d, hb.mul hd, ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := odd_ne_zero hb
  have hd0 : (d : ℚ) ≠ 0 := odd_ne_zero hd
  push_cast
  field_simp

private lemma isTwoInt_neg {x : ℚ} (hx : IsTwoInt x) : IsTwoInt (-x) := by
  rcases hx with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma isTwoInt_sub {x y : ℚ} (hx : IsTwoInt x) (hy : IsTwoInt y) :
    IsTwoInt (x - y) := by
  rw [sub_eq_add_neg]
  exact isTwoInt_add hx (isTwoInt_neg hy)

private lemma isTwoInt_mul {x y : ℚ} (hx : IsTwoInt x) (hy : IsTwoInt y) :
    IsTwoInt (x * y) := by
  rcases hx with ⟨a, b, hb, rfl⟩
  rcases hy with ⟨c, d, hd, rfl⟩
  refine ⟨a * c, b * d, hb.mul hd, ?_⟩
  push_cast
  ring

private lemma isTwoUnit_ne_zero {x : ℚ} (hx : IsTwoUnit x) : x ≠ 0 := by
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  exact div_ne_zero (odd_ne_zero ha) (odd_ne_zero hb)

private lemma isTwoUnit_to_isTwoInt {x : ℚ} (hx : IsTwoUnit x) : IsTwoInt x := by
  rcases hx with ⟨a, b, _, hb, rfl⟩
  exact ⟨a, b, hb, rfl⟩

private lemma isTwoUnit_inv {x : ℚ} (hx : IsTwoUnit x) : IsTwoUnit x⁻¹ := by
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  exact ⟨b, a, hb, ha, by simp [inv_div]⟩

private lemma isTwoUnit_div {x y : ℚ} (hx : IsTwoUnit x) (hy : IsTwoUnit y) :
    IsTwoUnit (x / y) := by
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  rcases hy with ⟨c, d, hc, hd, rfl⟩
  refine ⟨a * d, b * c, ha.mul hd, hb.mul hc, ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := odd_ne_zero hb
  have hc0 : (c : ℚ) ≠ 0 := odd_ne_zero hc
  have hd0 : (d : ℚ) ≠ 0 := odd_ne_zero hd
  push_cast
  field_simp

private lemma isTwoInt_div_unit {x y : ℚ} (hx : IsTwoInt x) (hy : IsTwoUnit y) :
    IsTwoInt (x / y) := by
  rw [div_eq_mul_inv]
  exact isTwoInt_mul hx (isTwoUnit_to_isTwoInt (isTwoUnit_inv hy))

private lemma isTwoUnit_of_odd_add_two_mul {m : ℤ} (hm : Odd m) {r : ℚ} (hr : IsTwoInt r) :
    IsTwoUnit ((m : ℚ) + 2 * r) := by
  rcases hr with ⟨a, b, hb, rfl⟩
  refine ⟨m * b + 2 * a, b, ?_, hb, ?_⟩
  · rcases hm.mul hb with ⟨k, hk⟩
    exact ⟨k + a, by omega⟩
  · have hb0 : (b : ℚ) ≠ 0 := odd_ne_zero hb
    push_cast
    field_simp

private lemma isModFourOne_to_unit {q : ℚ} (hq : IsModFourOne q) : IsTwoUnit q := by
  rcases hq with ⟨r, hr, rfl⟩
  have h1 : (1 : ℚ) + 4 * r = ((1 : ℤ) : ℚ) + 2 * (2 * r) := by push_cast; ring
  rw [h1]
  exact isTwoUnit_of_odd_add_two_mul odd_one (isTwoInt_mul (isTwoInt_int 2) hr)

private lemma isModFourOne_div {x y : ℚ} (hx : IsModFourOne x) (hy : IsModFourOne y) :
    IsModFourOne (x / y) := by
  have hy_unit : IsTwoUnit y := isModFourOne_to_unit hy
  have hy0 : y ≠ 0 := isTwoUnit_ne_zero hy_unit
  rcases hx with ⟨r₁, hr₁, rfl⟩
  rcases hy with ⟨r₂, hr₂, rfl⟩
  refine ⟨(r₁ - r₂) / (1 + 4 * r₂), isTwoInt_div_unit (isTwoInt_sub hr₁ hr₂) hy_unit, ?_⟩
  field_simp
  ring

private lemma isModFourOne_one : IsModFourOne 1 :=
  ⟨0, isTwoInt_int 0, by ring⟩

private lemma not_isTwoUnit_of_sum_eq_one {u₁ u₃ : ℚ}
    (hu₁ : IsTwoInt u₁) (hsum : u₁ + u₃ = 1) (hdiv : IsTwoUnit (u₃ / u₁)) : False := by
  rcases hu₁ with ⟨p, q, hq, rfl⟩
  rcases hdiv with ⟨a, b, ha, hb, hdiv_eq⟩
  have hq0 : (q : ℚ) ≠ 0 := odd_ne_zero hq
  have hb0 : (b : ℚ) ≠ 0 := odd_ne_zero hb
  have hp0 : (p : ℚ) ≠ 0 := by
    intro hp
    rw [hp, zero_div, div_zero] at hdiv_eq
    exact odd_ne_zero ha (by
      have := hdiv_eq.symm
      exact (div_eq_zero_iff.mp this).resolve_right hb0)
  have hu3 : u₃ = 1 - (p : ℚ) / (q : ℚ) := by linarith
  rw [hu3] at hdiv_eq
  have hrat : ((a + b : ℤ) : ℚ) * (p : ℚ) = (b : ℚ) * (q : ℚ) := by
    have h1 : (1 - (p : ℚ) / (q : ℚ)) * (b : ℚ) = (a : ℚ) * ((p : ℚ) / (q : ℚ)) := by
      have := congrArg (fun t => t * ((p : ℚ) / (q : ℚ)) * (b : ℚ)) hdiv_eq
      have hpq0 : (p : ℚ) / (q : ℚ) ≠ 0 := div_ne_zero hp0 hq0
      field_simp at this ⊢
      linarith
    push_cast
    field_simp at h1
    linarith
  have hint : (a + b) * p = b * q := by exact_mod_cast hrat
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  rcases hq with ⟨kq, rfl⟩
  have hodd : ¬ (2 ∣ (2 * kb + 1) * (2 * kq + 1)) := by
    rintro ⟨t, ht⟩
    have h1 : (2 * kb + 1) * (2 * kq + 1) = 2 * (2 * kb * kq + kb + kq) + 1 := by ring
    omega
  apply hodd
  rw [← hint]
  exact ⟨(ka + kb + 1) * p, by ring⟩

/-! ### Explicit `ℚ`-realization of the witness matrices -/

/-- Canonical ring homomorphism `ℤ[1/2] →+* ℚ`. -/
noncomputable def zInvTwoToRat : ZInvTwo →+* ℚ :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℚ)
    (isUnit_iff_ne_zero.mpr (by norm_num : (Int.castRingHom ℚ (2 : ℤ)) ≠ 0))

lemma zInvTwoToRat_invTwo : zInvTwoToRat invTwo = (1 / 2 : ℚ) := by
  have h := congrArg zInvTwoToRat two_mul_invTwo
  simp only [map_mul, map_ofNat, map_one] at h
  linarith

lemma zInvTwoToRat_injective : Function.Injective zInvTwoToRat := by
  intro x y hxy
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (2 : ℤ)) x
  obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (2 : ℤ)) y
  obtain ⟨k, hk⟩ := s.2
  obtain ⟨m, hm⟩ := t.2
  have hx' : x * (2 : ZInvTwo) ^ k = algebraMap ℤ ZInvTwo a := by
    simpa [← hk, map_pow] using hx
  have hy' : y * (2 : ZInvTwo) ^ m = algebraMap ℤ ZInvTwo b := by
    simpa [← hm, map_pow] using hy
  have hxa : zInvTwoToRat x * ((2 : ℚ) ^ k) = (a : ℚ) := by
    have := congrArg zInvTwoToRat hx'
    rw [map_mul, map_pow, map_ofNat] at this
    have halg : zInvTwoToRat (algebraMap ℤ ZInvTwo a) = (a : ℚ) := by
      simpa [zInvTwoToRat] using IsLocalization.Away.lift_eq (2 : ℤ)
        (g := Int.castRingHom ℚ)
        (isUnit_iff_ne_zero.mpr (by norm_num : (Int.castRingHom ℚ (2 : ℤ)) ≠ 0)) a
    rw [halg] at this
    exact this
  have hyb : zInvTwoToRat y * ((2 : ℚ) ^ m) = (b : ℚ) := by
    have := congrArg zInvTwoToRat hy'
    rw [map_mul, map_pow, map_ofNat] at this
    have halg : zInvTwoToRat (algebraMap ℤ ZInvTwo b) = (b : ℚ) := by
      simpa [zInvTwoToRat] using IsLocalization.Away.lift_eq (2 : ℤ)
        (g := Int.castRingHom ℚ)
        (isUnit_iff_ne_zero.mpr (by norm_num : (Int.castRingHom ℚ (2 : ℤ)) ≠ 0)) b
    rw [halg] at this
    exact this
  have hab_q : (a : ℚ) * (2 : ℚ) ^ m = (b : ℚ) * (2 : ℚ) ^ k := by
    rw [← hxa, ← hyb, hxy]; ring
  have hab : a * (2 : ℤ) ^ m = b * (2 : ℤ) ^ k := by exact_mod_cast hab_q
  have hmul : x * (2 : ZInvTwo) ^ (k + m) = y * (2 : ZInvTwo) ^ (k + m) := by
    calc x * (2 : ZInvTwo) ^ (k + m)
        = (x * (2 : ZInvTwo) ^ k) * (2 : ZInvTwo) ^ m := by rw [pow_add, mul_assoc]
      _ = algebraMap ℤ ZInvTwo (a * (2 : ℤ) ^ m) := by rw [hx', map_mul, map_pow, map_ofNat]
      _ = algebraMap ℤ ZInvTwo (b * (2 : ℤ) ^ k) := by rw [hab]
      _ = (y * (2 : ZInvTwo) ^ m) * (2 : ZInvTwo) ^ k := by rw [hy', map_mul, map_pow, map_ofNat]
      _ = y * (2 : ZInvTwo) ^ (k + m) := by rw [pow_add, mul_comm ((2 : ZInvTwo) ^ k), mul_assoc]
  calc x = x * ((2 : ZInvTwo) * invTwo) ^ (k + m) := by rw [two_mul_invTwo, one_pow, mul_one]
    _ = (x * (2 : ZInvTwo) ^ (k + m)) * invTwo ^ (k + m) := by rw [mul_pow, mul_assoc]
    _ = (y * (2 : ZInvTwo) ^ (k + m)) * invTwo ^ (k + m) := by rw [hmul]
    _ = y * ((2 : ZInvTwo) * invTwo) ^ (k + m) := by rw [mul_pow, mul_assoc]
    _ = y := by rw [two_mul_invTwo, one_pow, mul_one]

/-- Group homomorphism `SL₃(ℤ[1/2]) →* SL₃(ℚ)` induced by `zInvTwoToRat`. -/
noncomputable def sl3ZInvTwoToRat :
    Matrix.SpecialLinearGroup (Fin 3) ZInvTwo →* Matrix.SpecialLinearGroup (Fin 3) ℚ :=
  Matrix.SpecialLinearGroup.map zInvTwoToRat

lemma sl3ZInvTwoToRat_injective : Function.Injective sl3ZInvTwoToRat := by
  intro M N hMN
  ext i j
  have hij := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) ℚ =>
    (X : Matrix (Fin 3) (Fin 3) ℚ) i j) hMN
  exact zInvTwoToRat_injective hij

/-- Explicit `ℚ` matrix `P = [[1, 1, 1], [1, 2, 5], [1, 0, 1]]`. -/
def matP : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1, 1; 1, 2, 5; 1, 0, 1]

/-- Explicit `ℚ` matrix `4 P⁻¹ = [[2, -1, 3], [4, 0, -4], [-2, 1, 1]]`. -/
def matQ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, -1, 3; 4, 0, -4; -2, 1, 1]

lemma matP_mul_matQ : matP * matQ = (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matP, matQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma matQ_mul_matP : matQ * matP = (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matP, matQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Diagonal generator `A_ℚ = diag(4, 1/2, 1/2)` in `SL₃(ℚ)`. -/
def matA : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![4, (1 / 2 : ℚ), (1 / 2 : ℚ)]

/-- Diagonal generator `B_ℚ = diag(1/2, 4, 1/2)` in `SL₃(ℚ)`. -/
def matB : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![(1 / 2 : ℚ), 4, (1 / 2 : ℚ)]

/-- Ping-pong partner `G_ℚ = P diag(1/4, 1, 4) P⁻¹` in `SL₃(ℚ)`. -/
def matG : Matrix (Fin 3) (Fin 3) ℚ :=
  (1 / 16 : ℚ) • !![(-14 : ℚ), 15, 3; -126, 79, 51; -30, 15, 19]

lemma sl3ZInvTwoToRat_witnessA :
    (sl3ZInvTwoToRat witnessA : Matrix (Fin 3) (Fin 3) ℚ) = matA := by
  ext i j
  change zInvTwoToRat ((witnessA : Matrix (Fin 3) (Fin 3) ZInvTwo) i j) = matA i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, matA, zInvTwoToRat_invTwo, map_ofNat]

lemma sl3ZInvTwoToRat_witnessB :
    (sl3ZInvTwoToRat witnessB : Matrix (Fin 3) (Fin 3) ℚ) = matB := by
  ext i j
  change zInvTwoToRat ((witnessB : Matrix (Fin 3) (Fin 3) ZInvTwo) i j) = matB i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessB, matB, zInvTwoToRat_invTwo, map_ofNat]

lemma sl3ZInvTwoToRat_witnessG :
    (sl3ZInvTwoToRat witnessG : Matrix (Fin 3) (Fin 3) ℚ) = matG := by
  ext i j
  change zInvTwoToRat ((witnessG : Matrix (Fin 3) (Fin 3) ZInvTwo) i j) = matG i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessG, matG, zInvTwoToRat_invTwo, map_ofNat, map_neg, map_mul, map_pow] <;> norm_num

lemma matQ_mul_matG_eq :
    matQ * matG = Matrix.diagonal ![(1 / 4 : ℚ), 1, 4] * matQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ, matG, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma matG_zpow_mulVec (k : ℤ) (v : Fin 3 → ℚ) :
    ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v =
      (1 / 4 : ℚ) • matP.mulVec
        ((Matrix.diagonal ![(4 : ℚ) ^ (-k), 1, (4 : ℚ) ^ k]).mulVec (matQ.mulVec v)) := by
  -- Prove `matQ * G^k = D^k * matQ` for all `k : ℤ`, where `D = diag(1/4, 1, 4)`.
  let D : Matrix.SpecialLinearGroup (Fin 3) ℚ :=
    ⟨Matrix.diagonal ![(1 / 4 : ℚ), 1, 4], by
      simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩
  have hQ_conj : ∀ r : ℤ,
      matQ * ((sl3ZInvTwoToRat (witnessG ^ r) : Matrix (Fin 3) (Fin 3) ℚ)) =
        ((D ^ r : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) * matQ := by
    have h1 : matQ * (sl3ZInvTwoToRat witnessG : Matrix (Fin 3) (Fin 3) ℚ) =
        (D : Matrix (Fin 3) (Fin 3) ℚ) * matQ := by
      rw [sl3ZInvTwoToRat_witnessG]
      exact matQ_mul_matG_eq
    have hinv : matQ * (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) =
        ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) * matQ := by
      have hmul : (D : Matrix (Fin 3) (Fin 3) ℚ) *
          (matQ * (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) =
          matQ := by
        calc (D : Matrix (Fin 3) (Fin 3) ℚ) *
              (matQ * (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ))
            = ((D : Matrix (Fin 3) (Fin 3) ℚ) * matQ) *
              (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by rw [Matrix.mul_assoc]
          _ = (matQ * (sl3ZInvTwoToRat witnessG : Matrix (Fin 3) (Fin 3) ℚ)) *
              (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) := by rw [← h1]
          _ = matQ * ((sl3ZInvTwoToRat (witnessG * witnessG⁻¹) : Matrix (Fin 3) (Fin 3) ℚ)) := by
              rw [Matrix.mul_assoc, map_mul]; rfl
          _ = matQ := by simp
      calc matQ * (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)
          = ((D⁻¹ * D : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            (matQ * (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ)) := by simp
        _ = ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            ((D : Matrix (Fin 3) (Fin 3) ℚ) *
              (matQ * (sl3ZInvTwoToRat witnessG⁻¹ : Matrix (Fin 3) (Fin 3) ℚ))) := by
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        _ = ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) * matQ := by
            rw [hmul]
    have hnat : ∀ n : ℕ,
        matQ * ((sl3ZInvTwoToRat (witnessG ^ n) : Matrix (Fin 3) (Fin 3) ℚ)) =
          ((D ^ n : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) * matQ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, ih,
          Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, ← pow_succ]
    intro r
    rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
    · simpa using hnat n
    · have hnat_inv : ∀ n : ℕ,
          matQ * ((sl3ZInvTwoToRat ((witnessG⁻¹) ^ n) : Matrix (Fin 3) (Fin 3) ℚ)) =
            (((D⁻¹) ^ n : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) * matQ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, ih,
            Matrix.mul_assoc, hinv, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, ← pow_succ]
      simpa [zpow_neg, zpow_natCast, inv_pow] using hnat_inv n
  have hDpow : ((D ^ k : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
      Matrix.diagonal ![(4 : ℚ) ^ (-k), 1, (4 : ℚ) ^ k] := by
    have hnat : ∀ n : ℕ,
        ((D ^ n : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
          Matrix.diagonal ![(1 / 4 : ℚ) ^ n, 1, (4 : ℚ) ^ n] := by
      intro n
      induction n with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [D, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    have hDinv : ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        Matrix.diagonal ![(4 : ℚ), 1, (1 / 4 : ℚ)] := by
      have hmul : ((D : Matrix (Fin 3) (Fin 3) ℚ)) *
          Matrix.diagonal ![(4 : ℚ), 1, (1 / 4 : ℚ)] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, Matrix.mul_apply, Fin.sum_univ_three]
      calc ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
          = ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            (((D : Matrix (Fin 3) (Fin 3) ℚ)) *
              Matrix.diagonal ![(4 : ℚ), 1, (1 / 4 : ℚ)]) := by rw [hmul, Matrix.mul_one]
        _ = ((D⁻¹ * D : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            Matrix.diagonal ![(4 : ℚ), 1, (1 / 4 : ℚ)] := by
            rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
        _ = Matrix.diagonal ![(4 : ℚ), 1, (1 / 4 : ℚ)] := by simp
    have hnat_inv : ∀ n : ℕ,
        (((D⁻¹) ^ n : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
          Matrix.diagonal ![(4 : ℚ) ^ n, 1, (1 / 4 : ℚ) ^ n] := by
      intro n
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hDinv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, hnat n]
      ext i j; fin_cases i <;> fin_cases j <;> simp [zpow_neg, inv_pow, one_div]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, hnat_inv n]
      ext i j; fin_cases i <;> fin_cases j <;> simp [zpow_neg, inv_pow, one_div]
  have hM : ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ)) =
      (1 / 4 : ℚ) • (matP * Matrix.diagonal ![(4 : ℚ) ^ (-k), 1, (4 : ℚ) ^ k] * matQ) := by
    calc ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ))
        = (1 / 4 : ℚ) • (((4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
            ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ))) := by
          simp [smul_smul]
      _ = (1 / 4 : ℚ) • ((matP * matQ) *
            ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ))) := by
          rw [matP_mul_matQ]
      _ = (1 / 4 : ℚ) • (matP * (matQ *
            ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ)))) := by
          rw [Matrix.mul_assoc]
      _ = (1 / 4 : ℚ) • (matP * (((D ^ k : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ) * matQ)) := by
          rw [hQ_conj k]
      _ = (1 / 4 : ℚ) • (matP * Matrix.diagonal ![(4 : ℚ) ^ (-k), 1, (4 : ℚ) ^ k] * matQ) := by
          rw [hDpow, Matrix.mul_assoc]
  rw [hM, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma witnessAB_zpow_mulVec (m n : ℤ) (v : Fin 3 → ℚ) :
    ((sl3ZInvTwoToRat (witnessA ^ m * witnessB ^ n) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v =
      (2 : ℚ) ^ (-(m + n)) •
        ![((2 : ℚ) ^ (3 * m)) * v 0, ((2 : ℚ) ^ (3 * n)) * v 1, v 2] := by
  have hdiag : ∀ (M : Matrix.SpecialLinearGroup (Fin 3) ℚ) (d : Fin 3 → ℚ),
      (M : Matrix (Fin 3) (Fin 3) ℚ) = Matrix.diagonal d →
      (∀ i, d i ≠ 0) →
      ∀ r : ℤ, ((M ^ r : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        Matrix.diagonal (fun i => d i ^ r) := by
    intro M d hM hd r
    have hnat : ∀ k : ℕ, ((M ^ k : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        Matrix.diagonal (fun i => d i ^ k) := by
      intro k
      induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hM, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; exact (pow_succ (d i) k).symm
    have hinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        Matrix.diagonal (fun i => (d i)⁻¹) := by
      have hmul : (M : Matrix (Fin 3) (Fin 3) ℚ) * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
        rw [hM, Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ (hd _)]
      calc ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
          = ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            ((M : Matrix (Fin 3) (Fin 3) ℚ) * Matrix.diagonal (fun i => (d i)⁻¹)) := by
            rw [hmul, Matrix.mul_one]
        _ = ((M⁻¹ * M : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
            Matrix.diagonal (fun i => (d i)⁻¹) := by
            rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
        _ = Matrix.diagonal (fun i => (d i)⁻¹) := by simp
    have hnat_inv : ∀ k : ℕ,
        (((M⁻¹) ^ k : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
          Matrix.diagonal (fun i => (d i)⁻¹ ^ k) := by
      intro k
      induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hinv, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; exact (pow_succ (d i)⁻¹ k).symm
    rcases Int.eq_nat_or_neg r with ⟨k, rfl | rfl⟩
    · simpa using hnat k
    · rw [zpow_neg, zpow_natCast, ← inv_pow, hnat_inv k]
      congr 1; ext i; simp [zpow_neg, inv_pow]
  have hA : ((sl3ZInvTwoToRat (witnessA ^ m) : Matrix (Fin 3) (Fin 3) ℚ)) =
      Matrix.diagonal (fun i => (![(4 : ℚ), 1 / 2, 1 / 2] i) ^ m) := by
    rw [map_zpow]
    exact hdiag (sl3ZInvTwoToRat witnessA) ![4, 1 / 2, 1 / 2] sl3ZInvTwoToRat_witnessA
      (fun i => by fin_cases i <;> norm_num) m
  have hB : ((sl3ZInvTwoToRat (witnessB ^ n) : Matrix (Fin 3) (Fin 3) ℚ)) =
      Matrix.diagonal (fun i => (![(1 / 2 : ℚ), 4, 1 / 2] i) ^ n) := by
    rw [map_zpow]
    exact hdiag (sl3ZInvTwoToRat witnessB) ![1 / 2, 4, 1 / 2] sl3ZInvTwoToRat_witnessB
      (fun i => by fin_cases i <;> norm_num) n
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, hA, hB, Matrix.diagonal_mul_diagonal]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h4 : (4 : ℚ) ^ m = (2 : ℚ) ^ (2 * m) := by
      have : (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) := by norm_num
      rw [this, ← zpow_mul]
    have hhalf : (1 / 2 : ℚ) ^ n = (2 : ℚ) ^ (-n) := by
      rw [one_div, inv_zpow, ← zpow_neg]
    rw [h4, hhalf, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hexp : -(m + n) + 3 * m = 2 * m + -n := by ring
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hexp]
  · simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by
      have : (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) := by norm_num
      rw [this, ← zpow_mul]
    have hhalf : (1 / 2 : ℚ) ^ m = (2 : ℚ) ^ (-m) := by
      rw [one_div, inv_zpow, ← zpow_neg]
    rw [h4, hhalf, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hexp : -(m + n) + 3 * n = -m + 2 * n := by ring
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hexp]
  · simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hhalf : ∀ r : ℤ, (1 / 2 : ℚ) ^ r = (2 : ℚ) ^ (-r) := fun r => by
      rw [one_div, inv_zpow, ← zpow_neg]
    rw [hhalf m, hhalf n, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hexp : -m + -n = -(m + n) := by ring
    rw [hexp]

/-! ### 2-adic ping-pong sets in `ℚ³` -/

/-- The 2-adic open box `B = {v ∈ ℚ³ | v₂ ≠ 0, v₀/v₂ ∈ 1 + 4 ℤ_(2), v₁/v₂ ∈ 1 + 4 ℤ_(2)}`. -/
def pingSetB : Set (Fin 3 → ℚ) :=
  {v | v 2 ≠ 0 ∧ IsModFourOne (v 0 / v 2) ∧ IsModFourOne (v 1 / v 2)}

/-- The complementary ping-pong set `A`: `c = (4 P⁻¹) v` satisfies `c₁ ≠ 0`, `c₃ ≠ 0`,
`c₃ / c₁ ∈ ℤ_(2)^×`, and `c₂ / c₁ ∈ ℤ_(2)`. -/
def pingSetA : Set (Fin 3 → ℚ) :=
  {v | let c := matQ.mulVec v
       c 0 ≠ 0 ∧ c 2 ≠ 0 ∧ IsTwoUnit (c 2 / c 0) ∧ IsTwoInt (c 1 / c 0)}

lemma pingSet_disjoint : Disjoint pingSetA pingSetB := by
  rw [Set.disjoint_left]
  intro v hA hB
  rcases hA with ⟨hc0, hc2, hunit, _⟩
  rcases hB with ⟨hv2, ⟨α, hα, hx⟩, ⟨β, hβ, hy⟩⟩
  set c := matQ.mulVec v
  have hc0_eq : c 0 / (4 * v 2) = 1 + 2 * α - β := by
    have h1 : c 0 = 2 * v 0 - v 1 + 3 * v 2 := by
      simp [c, matQ, dotProduct, Fin.sum_univ_three]; ring
    have hv0 : v 0 = (1 + 4 * α) * v 2 := (div_eq_iff hv2).mp hx
    have hv1 : v 1 = (1 + 4 * β) * v 2 := (div_eq_iff hv2).mp hy
    rw [h1, hv0, hv1]
    field_simp
    ring
  have hc2_eq : c 2 / (4 * v 2) = β - 2 * α := by
    have h1 : c 2 = -2 * v 0 + v 1 + v 2 := by
      simp [c, matQ, dotProduct, Fin.sum_univ_three]
    have hv0 : v 0 = (1 + 4 * α) * v 2 := (div_eq_iff hv2).mp hx
    have hv1 : v 1 = (1 + 4 * β) * v 2 := (div_eq_iff hv2).mp hy
    rw [h1, hv0, hv1]
    field_simp
    ring
  have hu1 : IsTwoInt (c 0 / (4 * v 2)) := by
    rw [hc0_eq]
    exact isTwoInt_sub (isTwoInt_add (isTwoInt_int 1) (isTwoInt_mul (isTwoInt_int 2) hα)) hβ
  have hsum : c 0 / (4 * v 2) + c 2 / (4 * v 2) = 1 := by
    rw [hc0_eq, hc2_eq]; ring
  have hratio : (c 2 / (4 * v 2)) / (c 0 / (4 * v 2)) = c 2 / c 0 := by
    have h4v : (4 : ℚ) * v 2 ≠ 0 := mul_ne_zero (by norm_num) hv2
    field_simp
  exact not_isTwoUnit_of_sum_eq_one hu1 hsum (hratio.symm ▸ hunit)

lemma pingSetB_scale {v : Fin 3 → ℚ} {t : ℚ} (ht : t ≠ 0) (hv : v ∈ pingSetB) :
    t • v ∈ pingSetB := by
  rcases hv with ⟨hv2, hx, hy⟩
  refine ⟨mul_ne_zero ht hv2, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht] using hx
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht] using hy

lemma pingSetA_scale {v : Fin 3 → ℚ} {t : ℚ} (ht : t ≠ 0) (hv : v ∈ pingSetA) :
    t • v ∈ pingSetA := by
  rcases hv with ⟨hc0, hc2, hunit, hint⟩
  change (matQ.mulVec (t • v)) 0 ≠ 0 ∧ (matQ.mulVec (t • v)) 2 ≠ 0 ∧
    IsTwoUnit ((matQ.mulVec (t • v)) 2 / (matQ.mulVec (t • v)) 0) ∧
    IsTwoInt ((matQ.mulVec (t • v)) 1 / (matQ.mulVec (t • v)) 0)
  rw [Matrix.mulVec_smul]
  refine ⟨mul_ne_zero ht hc0, mul_ne_zero ht hc2, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht] using hunit
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht] using hint

lemma witnessAB_maps_B_to_A (u : Multiplicative (ℤ × ℤ)) (hu : u ≠ 1)
    (v : Fin 3 → ℚ) (hv : v ∈ pingSetB) :
    ((sl3ZInvTwoToRat (witnessHom (Monoid.Coprod.inl u)) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v ∈
      pingSetA := by
  set m := (Multiplicative.toAdd u).1
  set n := (Multiplicative.toAdd u).2
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    change Multiplicative.ofAdd (Multiplicative.toAdd u) = Multiplicative.ofAdd (0, 0)
    congr 1
    exact Prod.ext h.1 h.2
  change ((sl3ZInvTwoToRat (witnessA ^ m * witnessB ^ n) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v ∈
    pingSetA
  rw [witnessAB_zpow_mulVec]
  apply pingSetA_scale (zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))
  rcases hv with ⟨hv2, ⟨α, hα, hx⟩, ⟨β, hβ, hy⟩⟩
  set x0 := v 0 / v 2
  set y0 := v 1 / v 2
  have hx0 : x0 = 1 + 4 * α := hx
  have hy0 : y0 = 1 + 4 * β := hy
  have hx0_int : IsTwoInt x0 := by
    rw [hx0]; exact isTwoInt_add (isTwoInt_int 1) (isTwoInt_mul (isTwoInt_int 4) hα)
  have hy0_int : IsTwoInt y0 := by
    rw [hy0]; exact isTwoInt_add (isTwoInt_int 1) (isTwoInt_mul (isTwoInt_int 4) hβ)
  have hvec : ![(2 : ℚ) ^ (3 * m) * v 0, (2 : ℚ) ^ (3 * n) * v 1, v 2] =
      v 2 • ![(2 : ℚ) ^ (3 * m) * x0, (2 : ℚ) ^ (3 * n) * y0, 1] := by
    ext i; fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, x0]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        y0]
      field_simp
    · simp
  rw [hvec]
  apply pingSetA_scale hv2
  -- Now work on `w = ![2^(3m) x0, 2^(3n) y0, 1]`!
  set c := matQ.mulVec ![(2 : ℚ) ^ (3 * m) * x0, (2 : ℚ) ^ (3 * n) * y0, 1]
  have hc0 : c 0 = (2 : ℚ) ^ (3 * m + 1) * x0 - (2 : ℚ) ^ (3 * n) * y0 + 3 := by
    simp [c, matQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]; ring
  have hc1 : c 1 = (2 : ℚ) ^ (3 * m + 2) * x0 - 4 := by
    simp [c, matQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
  have hc2 : c 2 = -(2 : ℚ) ^ (3 * m + 1) * x0 + (2 : ℚ) ^ (3 * n) * y0 + 1 := by
    simp [c, matQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]; ring
  -- Helper: scaling `(c 0, c 1, c 2)` by any nonzero `s` preserves membership in `pingSetA`.
  have hfrom_scale : ∀ s : ℚ, s ≠ 0 →
      IsTwoUnit (s * c 0) → IsTwoUnit (s * c 2) → IsTwoInt (s * c 1) →
      c 0 ≠ 0 ∧ c 2 ≠ 0 ∧ IsTwoUnit (c 2 / c 0) ∧ IsTwoInt (c 1 / c 0) := by
    intro s hs hu0 hu2 hi1
    have hsc0 : s * c 0 ≠ 0 := isTwoUnit_ne_zero hu0
    have hsc2 : s * c 2 ≠ 0 := isTwoUnit_ne_zero hu2
    refine ⟨right_ne_zero_of_mul hsc0, right_ne_zero_of_mul hsc2, ?_, ?_⟩
    · simpa [mul_div_mul_left _ _ hs] using isTwoUnit_div hu2 hu0
    · simpa [mul_div_mul_left _ _ hs] using isTwoInt_div_unit hi1 hu0
  -- Case split on the minimum of `{3m + 1, 3n, 0}`:
  by_cases h1 : 3 * m + 1 < 0 ∧ 3 * m + 1 < 3 * n
  · -- Case 1: `3m + 1` is the unique minimum; scale by `s = 2^(-(3m + 1))`.
    have hk : 0 < -(3 * m + 1) := by omega
    have hd : 0 < 3 * n - (3 * m + 1) := by omega
    set k : ℕ := (-(3 * m + 1)).toNat
    set d : ℕ := (3 * n - (3 * m + 1)).toNat
    have hk_eq : (k : ℤ) = -(3 * m + 1) := Int.toNat_of_nonneg (by omega)
    have hd_eq : (d : ℤ) = 3 * n - (3 * m + 1) := Int.toNat_of_nonneg (by omega)
    have hk1 : 1 ≤ k := by omega
    have hd1 : 1 ≤ d := by omega
    apply hfrom_scale ((2 : ℚ) ^ (-(3 * m + 1))) (zpow_ne_zero _ (by norm_num))
    · -- `s * c 0 = x0 - 2^d y0 + 3 * 2^k = 1 + 2 * (2 α - 2^(d-1) y0 + 3 * 2^(k-1))`
      have heq : (2 : ℚ) ^ (-(3 * m + 1)) * c 0 =
          ((1 : ℤ) : ℚ) + 2 * (2 * α - (2 : ℚ) ^ (d - 1) * y0 + 3 * (2 : ℚ) ^ (k - 1)) := by
        rw [hc0, hx0, mul_add, mul_sub, ← mul_assoc, ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        have he1 : -(3 * m + 1) + (3 * m + 1) = 0 := by ring
        have he2 : -(3 * m + 1) + 3 * n = (d : ℤ) := by omega
        rw [he1, he2, ← hk_eq, zpow_zero, one_mul, zpow_natCast, zpow_natCast]
        have hd_pow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ'];
        have hk_pow : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'];
        rw [hd_pow, hk_pow]; push_cast; ring
      rw [heq]
      exact isTwoUnit_of_odd_add_two_mul odd_one
        (isTwoInt_add (isTwoInt_sub (isTwoInt_mul (isTwoInt_int 2) hα)
          (isTwoInt_mul (isTwoInt_natPow_two _) hy0_int))
          (isTwoInt_mul (isTwoInt_int 3) (isTwoInt_natPow_two _)))
    · -- `s * c 2 = -x0 + 2^d y0 + 2^k = -1 + 2 * (-2 α + 2^(d-1) y0 + 2^(k-1))`
      have heq : (2 : ℚ) ^ (-(3 * m + 1)) * c 2 =
          ((-1 : ℤ) : ℚ) + 2 * (-2 * α + (2 : ℚ) ^ (d - 1) * y0 + (2 : ℚ) ^ (k - 1)) := by
        rw [hc2, hx0, mul_add, mul_add, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        have he1 : -(3 * m + 1) + (3 * m + 1) = 0 := by ring
        have he2 : -(3 * m + 1) + 3 * n = (d : ℤ) := by omega
        rw [he1, he2, ← hk_eq, zpow_zero, one_mul, zpow_natCast, zpow_natCast]
        have hd_pow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ'];
        have hk_pow : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'];
        rw [hd_pow, hk_pow]; push_cast; ring
      rw [heq]
      exact isTwoUnit_of_odd_add_two_mul (by exact ⟨-1, by omega⟩)
        (isTwoInt_add (isTwoInt_add (isTwoInt_mul (isTwoInt_int (-2)) hα)
          (isTwoInt_mul (isTwoInt_natPow_two _) hy0_int)) (isTwoInt_natPow_two _))
    · -- `s * c 1 = 2 * x0 - 4 * 2^k`
      have heq : (2 : ℚ) ^ (-(3 * m + 1)) * c 1 = 2 * x0 - 4 * (2 : ℚ) ^ k := by
        rw [hc1, mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        have he1 : -(3 * m + 1) + (3 * m + 2) = 1 := by ring
        rw [he1, ← hk_eq, zpow_one, zpow_natCast]; ring
      rw [heq]
      exact isTwoInt_sub (isTwoInt_mul (isTwoInt_int 2) hx0_int)
        (isTwoInt_mul (isTwoInt_int 4) (isTwoInt_natPow_two _))
  · by_cases h2 : 3 * n < 0 ∧ 3 * n < 3 * m + 1
    · -- Case 2: `3n` is the unique minimum; scale by `s = 2^(-3n)`.
      set k : ℕ := (-(3 * n)).toNat
      set d : ℕ := (3 * m + 1 - 3 * n).toNat
      have hk_eq : (k : ℤ) = -(3 * n) := Int.toNat_of_nonneg (by omega)
      have hd_eq : (d : ℤ) = 3 * m + 1 - 3 * n := Int.toNat_of_nonneg (by omega)
      have hk1 : 1 ≤ k := by omega
      have hd1 : 1 ≤ d := by omega
      apply hfrom_scale ((2 : ℚ) ^ (-(3 * n))) (zpow_ne_zero _ (by norm_num))
      · have heq : (2 : ℚ) ^ (-(3 * n)) * c 0 =
            ((-1 : ℤ) : ℚ) + 2 * ((2 : ℚ) ^ (d - 1) * x0 - 2 * β + 3 * (2 : ℚ) ^ (k - 1)) := by
          rw [hc0, hy0, mul_add, mul_sub, ← mul_assoc, ← mul_assoc,
            ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
          have he1 : -(3 * n) + (3 * m + 1) = (d : ℤ) := by omega
          have he2 : -(3 * n) + 3 * n = 0 := by ring
          rw [he1, he2, ← hk_eq, zpow_zero, one_mul, zpow_natCast, zpow_natCast]
          have hd_pow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ'];
          have hk_pow : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'];
          rw [hd_pow, hk_pow]; push_cast; ring
        rw [heq]
        exact isTwoUnit_of_odd_add_two_mul (by exact ⟨-1, by omega⟩)
          (isTwoInt_add (isTwoInt_sub (isTwoInt_mul (isTwoInt_natPow_two _) hx0_int)
            (isTwoInt_mul (isTwoInt_int 2) hβ))
            (isTwoInt_mul (isTwoInt_int 3) (isTwoInt_natPow_two _)))
      · have heq : (2 : ℚ) ^ (-(3 * n)) * c 2 =
            ((1 : ℤ) : ℚ) + 2 * (-(2 : ℚ) ^ (d - 1) * x0 + 2 * β + (2 : ℚ) ^ (k - 1)) := by
          rw [hc2, hy0, mul_add, mul_add, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
            ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
          have he1 : -(3 * n) + (3 * m + 1) = (d : ℤ) := by omega
          have he2 : -(3 * n) + 3 * n = 0 := by ring
          rw [he1, he2, ← hk_eq, zpow_zero, one_mul, zpow_natCast, zpow_natCast]
          have hd_pow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ'];
          have hk_pow : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'];
          rw [hd_pow, hk_pow]; push_cast; ring
        rw [heq]
        exact isTwoUnit_of_odd_add_two_mul odd_one
          (isTwoInt_add (isTwoInt_add (isTwoInt_mul (isTwoInt_neg (isTwoInt_natPow_two _)) hx0_int)
            (isTwoInt_mul (isTwoInt_int 2) hβ)) (isTwoInt_natPow_two _))
      · have heq : (2 : ℚ) ^ (-(3 * n)) * c 1 =
            (2 : ℚ) ^ (d + 1) * x0 - 4 * (2 : ℚ) ^ k := by
          rw [hc1, mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
          have he1 : -(3 * n) + (3 * m + 2) = ((d + 1 : ℕ) : ℤ) := by omega
          rw [he1, ← hk_eq, zpow_natCast, zpow_natCast]; ring
        rw [heq]
        exact isTwoInt_sub (isTwoInt_mul (isTwoInt_natPow_two _) hx0_int)
          (isTwoInt_mul (isTwoInt_int 4) (isTwoInt_natPow_two _))
    · -- Case 3: `m ≥ 0` and `n ≥ 0` (since `3m + 1 ≠ 3n` always!)
      have hm0 : 0 ≤ m := by omega
      have hn0 : 0 ≤ n := by omega
      by_cases hn_pos : 0 < n
      · -- Subcase 3a: `n > 0` and `m ≥ 0`, scale by `s = 1`.
        set em : ℕ := (3 * m).toNat
        set en : ℕ := (3 * n - 1).toNat
        have hem : (em : ℤ) = 3 * m := Int.toNat_of_nonneg (by omega)
        have hen : (en : ℤ) = 3 * n - 1 := Int.toNat_of_nonneg (by omega)
        apply hfrom_scale 1 one_ne_zero
        · have heq : (1 : ℚ) * c 0 =
              ((3 : ℤ) : ℚ) + 2 * ((2 : ℚ) ^ em * x0 - (2 : ℚ) ^ en * y0) := by
            rw [one_mul, hc0]
            have h1 : (2 : ℚ) ^ (3 * m + 1) = 2 * (2 : ℚ) ^ em := by
              rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, ← hem, zpow_natCast]; ring
            have h2 : (2 : ℚ) ^ (3 * n) = 2 * (2 : ℚ) ^ en := by
              have : 3 * n = (en : ℤ) + 1 := by omega
              rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast]; ring
            rw [h1, h2]; push_cast; ring
          rw [heq]
          exact isTwoUnit_of_odd_add_two_mul (by exact ⟨1, by omega⟩)
            (isTwoInt_sub (isTwoInt_mul (isTwoInt_natPow_two _) hx0_int)
              (isTwoInt_mul (isTwoInt_natPow_two _) hy0_int))
        · have heq : (1 : ℚ) * c 2 =
              ((1 : ℤ) : ℚ) + 2 * (-(2 : ℚ) ^ em * x0 + (2 : ℚ) ^ en * y0) := by
            rw [one_mul, hc2]
            have h1 : (2 : ℚ) ^ (3 * m + 1) = 2 * (2 : ℚ) ^ em := by
              rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, ← hem, zpow_natCast]; ring
            have h2 : (2 : ℚ) ^ (3 * n) = 2 * (2 : ℚ) ^ en := by
              have : 3 * n = (en : ℤ) + 1 := by omega
              rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast]; ring
            rw [h1, h2]; push_cast; ring
          rw [heq]
          exact isTwoUnit_of_odd_add_two_mul odd_one
            (isTwoInt_add (isTwoInt_mul (isTwoInt_neg (isTwoInt_natPow_two _)) hx0_int)
              (isTwoInt_mul (isTwoInt_natPow_two _) hy0_int))
        · have heq : (1 : ℚ) * c 1 = (2 : ℚ) ^ (em + 2) * x0 - 4 := by
            rw [one_mul, hc1]
            have : 3 * m + 2 = ((em + 2 : ℕ) : ℤ) := by omega
            rw [this, zpow_natCast]
          rw [heq]
          exact isTwoInt_sub (isTwoInt_mul (isTwoInt_natPow_two _) hx0_int) (isTwoInt_int 4)
      · -- Subcase 3b: `n = 0` and `m > 0`, scale by `s = 1 / 2`.
        have hn_eq : n = 0 := by omega
        have hm_pos : 0 < m := by omega
        set em : ℕ := (3 * m - 1).toNat
        have hem : (em : ℤ) = 3 * m - 1 := Int.toNat_of_nonneg (by omega)
        apply hfrom_scale (1 / 2 : ℚ) (by norm_num)
        · have heq : (1 / 2 : ℚ) * c 0 =
              ((1 : ℤ) : ℚ) + 2 * ((2 : ℚ) ^ em * x0 - β) := by
            rw [hc0, hn_eq, hy0]
            have h1 : (2 : ℚ) ^ (3 * m + 1) = 4 * (2 : ℚ) ^ em := by
              have : 3 * m + 1 = (em : ℤ) + 2 := by omega
              rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]; norm_num; ring
            rw [h1]; push_cast; ring
          rw [heq]
          exact isTwoUnit_of_odd_add_two_mul odd_one
            (isTwoInt_sub (isTwoInt_mul (isTwoInt_natPow_two _) hx0_int) hβ)
        · have heq : (1 / 2 : ℚ) * c 2 =
              ((1 : ℤ) : ℚ) + 2 * (-(2 : ℚ) ^ em * x0 + β) := by
            rw [hc2, hn_eq, hy0]
            have h1 : (2 : ℚ) ^ (3 * m + 1) = 4 * (2 : ℚ) ^ em := by
              have : 3 * m + 1 = (em : ℤ) + 2 := by omega
              rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]; norm_num; ring
            rw [h1]; push_cast; ring
          rw [heq]
          exact isTwoUnit_of_odd_add_two_mul odd_one
            (isTwoInt_add (isTwoInt_mul (isTwoInt_neg (isTwoInt_natPow_two _)) hx0_int) hβ)
        · have heq : (1 / 2 : ℚ) * c 1 = (2 : ℚ) ^ (em + 2) * x0 - 2 := by
            rw [hc1]
            have h1 : (2 : ℚ) ^ (3 * m + 2) = 2 * (2 : ℚ) ^ (em + 2) := by
              have : 3 * m + 2 = ((em + 2 : ℕ) : ℤ) + 1 := by omega
              rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast]; ring
            rw [h1]; ring
          rw [heq]
          exact isTwoInt_sub (isTwoInt_mul (isTwoInt_natPow_two _) hx0_int) (isTwoInt_int 2)

lemma witnessG_maps_A_to_B (r : Multiplicative ℤ) (hr : r ≠ 1)
    (v : Fin 3 → ℚ) (hv : v ∈ pingSetA) :
    ((sl3ZInvTwoToRat (witnessHom (Monoid.Coprod.inr r)) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v ∈
      pingSetB := by
  set k : ℤ := Multiplicative.toAdd r
  have hk : k ≠ 0 := by
    intro h0; apply hr
    change Multiplicative.ofAdd (Multiplicative.toAdd r) = Multiplicative.ofAdd 0
    exact congrArg Multiplicative.ofAdd h0
  change ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v ∈ pingSetB
  rw [matG_zpow_mulVec]
  apply pingSetB_scale (by norm_num : (1 / 4 : ℚ) ≠ 0)
  rcases hv with ⟨hc0, hc2, hunit, hint⟩
  set c := matQ.mulVec v
  set w := matP.mulVec ((Matrix.diagonal ![(4 : ℚ) ^ (-k), 1, (4 : ℚ) ^ k]).mulVec c)
  have hw0 : w 0 = (4 : ℚ) ^ (-k) * c 0 + c 1 + (4 : ℚ) ^ k * c 2 := by
    simp [w, matP, Matrix.vecMul_diagonal, dotProduct, Fin.sum_univ_three]
  have hw1 : w 1 = (4 : ℚ) ^ (-k) * c 0 + 2 * c 1 + 5 * ((4 : ℚ) ^ k * c 2) := by
    simp [w, matP, Matrix.vecMul_diagonal, dotProduct, Fin.sum_univ_three]; ring
  have hw2 : w 2 = (4 : ℚ) ^ (-k) * c 0 + (4 : ℚ) ^ k * c 2 := by
    simp [w, matP, Matrix.vecMul_diagonal, dotProduct, Fin.sum_univ_three]
  have h4pow_int : ∀ m : ℕ, IsTwoInt ((4 : ℚ) ^ m) := fun m =>
    ⟨(4 : ℤ) ^ m, 1, odd_one, by norm_cast; simp⟩
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · -- `k < 0`: write `k = -(m + 1)`; divide by `4^(m+1) * c 2`.
    set m : ℕ := (-k - 1).toNat
    have hm : -(k : ℤ) = (m : ℤ) + 1 := by omega
    have hs : (4 : ℚ) ^ (-k) = 4 * (4 : ℚ) ^ m := by
      rw [hm, zpow_add₀ (by norm_num : (4 : ℚ) ≠ 0), zpow_one, zpow_natCast]; ring
    have hs' : (4 : ℚ) ^ k = (4 * (4 : ℚ) ^ m)⁻¹ := by
      rw [← hs, zpow_neg, inv_inv]
    set s : ℚ := (4 : ℚ) ^ k * c 2
    have hs0 : s ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) hc2
    have h4k_div : (4 : ℚ) ^ (-k) / (4 : ℚ) ^ k = 16 * ((4 : ℚ) ^ m) ^ 2 := by
      rw [hs, hs', div_inv_eq_mul]; ring
    have h1_div : 1 / (4 : ℚ) ^ k = 4 * (4 : ℚ) ^ m := by
      rw [hs', one_div, inv_inv]
    have hc02 : IsTwoInt (c 0 / c 2) := isTwoUnit_to_isTwoInt (by
      have := isTwoUnit_inv hunit; simpa [inv_div] using this)
    have hc12 : IsTwoInt (c 1 / c 2) := by
      have : c 1 / c 2 = (c 1 / c 0) / (c 2 / c 0) := by field_simp
      rw [this]
      exact isTwoInt_div_unit hint hunit
    have hden : IsModFourOne (w 2 / s) := by
      have heq : w 2 / s = 1 + 4 * (4 * ((4 : ℚ) ^ m) ^ 2 * (c 0 / c 2)) := by
        rw [hw2]
        have h40 : (4 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
        have : ((4 : ℚ) ^ (-k) * c 0 + (4 : ℚ) ^ k * c 2) / ((4 : ℚ) ^ k * c 2) =
            ((4 : ℚ) ^ (-k) / (4 : ℚ) ^ k) * (c 0 / c 2) + 1 := by field_simp
        rw [this, h4k_div]; ring
      rw [heq]
      exact ⟨4 * ((4 : ℚ) ^ m) ^ 2 * (c 0 / c 2),
        by
          have hsq : IsTwoInt (((4 : ℚ) ^ m) ^ 2) := by
            rw [sq]; exact isTwoInt_mul (h4pow_int m) (h4pow_int m)
          exact isTwoInt_mul (isTwoInt_mul (isTwoInt_int 4) hsq) hc02,
        rfl⟩
    have hnum0 : IsModFourOne (w 0 / s) := by
      have heq : w 0 / s = 1 + 4 * ((4 : ℚ) ^ m * (c 1 / c 2) +
          4 * ((4 : ℚ) ^ m) ^ 2 * (c 0 / c 2)) := by
        rw [hw0]
        have h40 : (4 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
        have : ((4 : ℚ) ^ (-k) * c 0 + c 1 + (4 : ℚ) ^ k * c 2) / ((4 : ℚ) ^ k * c 2) =
            ((4 : ℚ) ^ (-k) / (4 : ℚ) ^ k) * (c 0 / c 2) +
            (1 / (4 : ℚ) ^ k) * (c 1 / c 2) + 1 := by field_simp
        rw [this, h4k_div, h1_div]; ring
      rw [heq]
      exact ⟨_, isTwoInt_add (isTwoInt_mul (h4pow_int m) hc12)
        (isTwoInt_mul (isTwoInt_mul (isTwoInt_int 4) (isTwoInt_mul (h4pow_int m) (h4pow_int m))) hc02),
        by push_cast; ring⟩
    have hnum1 : IsModFourOne (w 1 / s) := by
      have heq : w 1 / s = 1 + 4 * (1 + 2 * (4 : ℚ) ^ m * (c 1 / c 2) +
          4 * ((4 : ℚ) ^ m) ^ 2 * (c 0 / c 2)) := by
        rw [hw1]
        have h40 : (4 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
        have : ((4 : ℚ) ^ (-k) * c 0 + 2 * c 1 + 5 * ((4 : ℚ) ^ k * c 2)) / ((4 : ℚ) ^ k * c 2) =
            ((4 : ℚ) ^ (-k) / (4 : ℚ) ^ k) * (c 0 / c 2) +
            2 * (1 / (4 : ℚ) ^ k) * (c 1 / c 2) + 5 := by field_simp
        rw [this, h4k_div, h1_div]; ring
      rw [heq]
      exact ⟨_, isTwoInt_add (isTwoInt_add (isTwoInt_int 1)
        (isTwoInt_mul (isTwoInt_mul (isTwoInt_int 2) (h4pow_int m)) hc12))
        (isTwoInt_mul (isTwoInt_mul (isTwoInt_int 4) (isTwoInt_mul (h4pow_int m) (h4pow_int m))) hc02),
        by push_cast; ring⟩
    have hw2_ne : w 2 ≠ 0 := by
      intro h0
      have := isTwoUnit_ne_zero (isModFourOne_to_unit hden)
      rw [h0, zero_div] at this
      exact this rfl
    refine ⟨hw2_ne, ?_, ?_⟩
    · have : w 0 / w 2 = (w 0 / s) / (w 2 / s) := by field_simp
      rw [this]; exact isModFourOne_div hnum0 hden
    · have : w 1 / w 2 = (w 1 / s) / (w 2 / s) := by field_simp
      rw [this]; exact isModFourOne_div hnum1 hden
  · -- `k > 0`: write `k = m + 1`; divide by `4^(-k) * c 0`.
    set m : ℕ := (k - 1).toNat
    have hm : (k : ℤ) = (m : ℤ) + 1 := by omega
    have hs : (4 : ℚ) ^ k = 4 * (4 : ℚ) ^ m := by
      rw [hm, zpow_add₀ (by norm_num : (4 : ℚ) ≠ 0), zpow_one, zpow_natCast]; ring
    have hs' : (4 : ℚ) ^ (-k) = (4 * (4 : ℚ) ^ m)⁻¹ := by
      rw [zpow_neg, hs]
    set s : ℚ := (4 : ℚ) ^ (-k) * c 0
    have hs0 : s ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) hc0
    have h4k_div : (4 : ℚ) ^ k / (4 : ℚ) ^ (-k) = 16 * ((4 : ℚ) ^ m) ^ 2 := by
      rw [hs, hs', div_inv_eq_mul]; ring
    have h1_div : 1 / (4 : ℚ) ^ (-k) = 4 * (4 : ℚ) ^ m := by
      rw [hs', one_div, inv_inv]
    have hc20 : IsTwoInt (c 2 / c 0) := isTwoUnit_to_isTwoInt hunit
    have hden : IsModFourOne (w 2 / s) := by
      have heq : w 2 / s = 1 + 4 * (4 * ((4 : ℚ) ^ m) ^ 2 * (c 2 / c 0)) := by
        rw [hw2]
        have h40 : (4 : ℚ) ^ (-k) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have : ((4 : ℚ) ^ (-k) * c 0 + (4 : ℚ) ^ k * c 2) / ((4 : ℚ) ^ (-k) * c 0) =
            1 + ((4 : ℚ) ^ k / (4 : ℚ) ^ (-k)) * (c 2 / c 0) := by field_simp
        rw [this, h4k_div]; ring
      rw [heq]
      exact ⟨_, isTwoInt_mul (isTwoInt_mul (isTwoInt_int 4) (isTwoInt_mul (h4pow_int m) (h4pow_int m))) hc20,
        by push_cast; ring⟩
    have hnum0 : IsModFourOne (w 0 / s) := by
      have heq : w 0 / s = 1 + 4 * ((4 : ℚ) ^ m * (c 1 / c 0) +
          4 * ((4 : ℚ) ^ m) ^ 2 * (c 2 / c 0)) := by
        rw [hw0]
        have h40 : (4 : ℚ) ^ (-k) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have : ((4 : ℚ) ^ (-k) * c 0 + c 1 + (4 : ℚ) ^ k * c 2) / ((4 : ℚ) ^ (-k) * c 0) =
            1 + (1 / (4 : ℚ) ^ (-k)) * (c 1 / c 0) +
            ((4 : ℚ) ^ k / (4 : ℚ) ^ (-k)) * (c 2 / c 0) := by field_simp
        rw [this, h4k_div, h1_div]; ring
      rw [heq]
      exact ⟨_, isTwoInt_add (isTwoInt_mul (h4pow_int m) hint)
        (isTwoInt_mul (isTwoInt_mul (isTwoInt_int 4) (isTwoInt_mul (h4pow_int m) (h4pow_int m))) hc20),
        by push_cast; ring⟩
    have hnum1 : IsModFourOne (w 1 / s) := by
      have heq : w 1 / s = 1 + 4 * (2 * (4 : ℚ) ^ m * (c 1 / c 0) +
          20 * ((4 : ℚ) ^ m) ^ 2 * (c 2 / c 0)) := by
        rw [hw1]
        have h40 : (4 : ℚ) ^ (-k) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have : ((4 : ℚ) ^ (-k) * c 0 + 2 * c 1 + 5 * ((4 : ℚ) ^ k * c 2)) / ((4 : ℚ) ^ (-k) * c 0) =
            1 + 2 * (1 / (4 : ℚ) ^ (-k)) * (c 1 / c 0) +
            5 * ((4 : ℚ) ^ k / (4 : ℚ) ^ (-k)) * (c 2 / c 0) := by field_simp
        rw [this, h4k_div, h1_div]; ring
      rw [heq]
      exact ⟨_, isTwoInt_add (isTwoInt_mul (isTwoInt_mul (isTwoInt_int 2) (h4pow_int m)) hint)
        (isTwoInt_mul (isTwoInt_mul (isTwoInt_int 20) (isTwoInt_mul (h4pow_int m) (h4pow_int m))) hc20),
        by push_cast; ring⟩
    have hw2_ne : w 2 ≠ 0 := by
      intro h0
      have := isTwoUnit_ne_zero (isModFourOne_to_unit hden)
      rw [h0, zero_div] at this
      exact this rfl
    refine ⟨hw2_ne, ?_, ?_⟩
    · have : w 0 / w 2 = (w 0 / s) / (w 2 / s) := by field_simp
      rw [this]; exact isModFourOne_div hnum0 hden
    · have : w 1 / w 2 = (w 1 / s) / (w 2 / s) := by field_simp
      rw [this]; exact isModFourOne_div hnum1 hden

/-! ### Theorem 1: Injectivity of `witnessHom` and `HasZ2FreeZ` contrasts -/

/-- **Theorem 1 (Explicit `SL₃(ℤ[1/2])` witness and positive contrast)**:
The explicit 3-matrix homomorphism `witnessHom : ℤ² * ℤ →* SL₃(ℤ[1/2])` is injective (certified by
2-adic projective ping-pong). Consequently, `ℤ² * ℤ` embeds as a subgroup of `SL₃(ℤ[1/2])`,
`SL₃(ℚ)`, and `SL₃(ℝ)`. -/
theorem witness_z2FreeZ_sl3_zInvTwo :
    Function.Injective witnessHom ∧
    HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ZInvTwo) ∧
    HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ℚ) ∧
    HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ℝ) := by
  let fQ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ := sl3ZInvTwoToRat.comp witnessHom
  have hfQ_inj : Function.Injective fQ := by
    refine pingPong_injective fQ
      (fun M v => (M : Matrix (Fin 3) (Fin 3) ℚ).mulVec v)
      (fun v => by simp)
      (fun M₁ M₂ v => by simp [Matrix.mulVec_mulVec])
      pingSetA pingSetB pingSet_disjoint
      (![1, 1, 1] : Fin 3 → ℚ)
      ⟨by norm_num, by simpa using isModFourOne_one, by simpa using isModFourOne_one⟩
      witnessAB_maps_B_to_A
      witnessG_maps_A_to_B
      (fun g => by
        by_cases h1 : g = Multiplicative.ofAdd (1, 0)
        · refine ⟨Multiplicative.ofAdd (0, 1), by decide, ?_⟩
          rw [h1]; decide
        · refine ⟨Multiplicative.ofAdd (-1, 0), by decide, ?_⟩
          intro heq
          apply h1
          have hadd := congrArg Multiplicative.toAdd heq
          change (-1, 0) + Multiplicative.toAdd g = (0, 0) at hadd
          have hpair : Multiplicative.toAdd g = (1, 0) := by
            have hfst : -1 + (Multiplicative.toAdd g).1 = 0 := congrArg Prod.fst hadd
            have hsnd : 0 + (Multiplicative.toAdd g).2 = 0 := congrArg Prod.snd hadd
            exact Prod.ext (by omega) (by omega)
          exact (Multiplicative.toAdd.injective hpair))
      (fun r hr h1 => by
        set k : ℤ := Multiplicative.toAdd r
        have hk : k ≠ 0 := by
          intro h0; apply hr
          change Multiplicative.ofAdd (Multiplicative.toAdd r) = Multiplicative.ofAdd 0
          exact congrArg Multiplicative.ofAdd h0
        have hv := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℚ =>
          (M : Matrix (Fin 3) (Fin 3) ℚ).mulVec (![1, 1, 1] : Fin 3 → ℚ) 0) h1
        have hv' : ((sl3ZInvTwoToRat (witnessG ^ k) : Matrix (Fin 3) (Fin 3) ℚ)).mulVec
            ![1, 1, 1] 0 = 1 := by
          simpa [fQ, witnessHom, witnessZHom, k] using hv
        rw [matG_zpow_mulVec] at hv'
        have hcalc : ((1 / 4 : ℚ) • matP.mulVec
            ((Matrix.diagonal ![(4 : ℚ) ^ (-k), 1, (4 : ℚ) ^ k]).mulVec
              (matQ.mulVec ![1, 1, 1]))) 0 = (4 : ℚ) ^ (-k) := by
          simp [matP, matQ, Matrix.vecMul_diagonal, dotProduct, Fin.sum_univ_three]
          ring
        rw [hcalc] at hv'
        have h4 : (4 : ℚ) ^ (-k) ≠ 1 := by
          intro heq
          rcases lt_or_gt_of_ne hk with hneg | hpos
          · have hgt : (1 : ℚ) < (4 : ℚ) ^ (-k) := one_lt_zpow₀ (by norm_num) (by omega)
            linarith
          · have hlt : (4 : ℚ) ^ (-k) < 1 := by
              rw [zpow_neg]
              exact inv_lt_one_of_one_lt₀ (one_lt_zpow₀ (by norm_num) hpos)
            linarith
        exact h4 hv')
  have hf_inj : Function.Injective witnessHom :=
    Function.Injective.of_comp (f := sl3ZInvTwoToRat) hfQ_inj
  have hHasZInvTwo : HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ZInvTwo) :=
    ⟨witnessHom.range, ⟨(MulEquiv.ofBijective witnessHom.rangeRestrict
      ⟨fun x y h => hf_inj (congrArg Subtype.val h), witnessHom.rangeRestrict_surjective⟩).symm⟩⟩
  have hHasQ : HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ℚ) :=
    ⟨fQ.range, ⟨(MulEquiv.ofBijective fQ.rangeRestrict
      ⟨fun x y h => hfQ_inj (congrArg Subtype.val h), fQ.rangeRestrict_surjective⟩).symm⟩⟩
  let sl3RatToReal : Matrix.SpecialLinearGroup (Fin 3) ℚ →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    Matrix.SpecialLinearGroup.map (Rat.castHom ℝ)
  have hRatToReal_inj : Function.Injective sl3RatToReal := by
    intro M N hMN
    ext i j
    have hij := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
      (X : Matrix (Fin 3) (Fin 3) ℝ) i j) hMN
    exact Rat.cast_injective hij
  let fR : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℝ := sl3RatToReal.comp fQ
  have hfR_inj : Function.Injective fR := hRatToReal_inj.comp hfQ_inj
  have hHasR : HasZ2FreeZ (Matrix.SpecialLinearGroup (Fin 3) ℝ) :=
    ⟨fR.range, ⟨(MulEquiv.ofBijective fR.rangeRestrict
      ⟨fun x y h => hfR_inj (congrArg Subtype.val h), fR.rangeRestrict_surjective⟩).symm⟩⟩
  exact ⟨hf_inj, hHasZInvTwo, hHasQ, hHasR⟩

end Z2Z.Witness
