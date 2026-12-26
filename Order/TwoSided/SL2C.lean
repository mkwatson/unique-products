module

public import Collision
public import Order.TwoSided.Statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized complex-linear and simultaneous two-sided trace extremal theory in `SL₂(ℂ)`

This file proves the generalized complex-linear and simultaneous two-sided trace extremal theorems in `SL₂(ℂ)` on the definitions of `Order.TwoSided.Statement`:

* `TwoSided.Proved.sl2C_linear_extremal_trace`: for any `ℂ`-linear map `L : M₂(ℂ) →ₗ[ℂ] V` into a
  complex inner product space `V` and any maximizer `(a₀, b₀)` of `‖L (a * b)‖` with
  `L (a₀ * b₀) ≠ 0`, every collision `a₁ * b₁ = a₀ * b₀` satisfies `‖trace (a₁ * a₀⁻¹)‖ ≤ 2`, with
  strict inequality whenever `L (a₁ * b₀) ≠ L (a₀ * b₁)`.
* `TwoSided.Proved.sl2C_shifted_frobenius_extremal_trace`: specialization to the shifted Frobenius
  map `L(M) = P * M * Q` for `P, Q ∈ GL₂(ℂ)`.
* `TwoSided.Proved.sl2C_twoSided_trace_extremal`: specialization to `L = Matrix.trace`, yielding
  simultaneous compatible short-trace collisions in `A * B` and `B * A` at a single shared
  maximizer `(a₀, b₀)` whenever `max ‖trace (a * b)‖ > 2`.
-/

@[expose] public section

namespace TwoSided.Proved

open Collision Finset Matrix
open scoped Pointwise

universe u

/-! ### `SL₂(ℂ)` Cayley–Hamilton identities -/

/-- For `h ∈ SL₂(ℂ)`, Cayley–Hamilton gives `h + h⁻¹ = (trace h) • 1`. -/
private lemma sl2C_add_inv_eq_trace_smul (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    h.1 + (h⁻¹).1 = Matrix.trace h.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag]
  ring

/-- Any involution `h = h⁻¹` in `SL₂(ℂ)` is either `1` or `-1`. -/
private lemma sl2C_eq_one_or_neg_one_of_eq_inv {h : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hh : h = h⁻¹) :
    h = 1 ∨ h.1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hadd := sl2C_add_inv_eq_trace_smul h
  rw [← hh] at hadd
  set c : ℂ := Matrix.trace h.1 / 2
  have hh_scalar : h.1 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have hij := congrFun (congrFun hadd i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    change h.1 i j = Matrix.trace h.1 / 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    linear_combination hij / 2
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
  · right
    simpa [eq_neg_of_add_eq_zero_left hc2] using hh_scalar

/-! ### Headline theorems -/

/-- **Generalized complex-linear extremal principle in `SL₂(ℂ)`**: for any subgroup `G ≤ SL₂(ℂ)`,
any `ℂ`-linear map `L : M₂(ℂ) →ₗ[ℂ] V` into a complex inner product space `V`, and any maximizer
`(a₀, b₀) ∈ A × B` of `‖L (a * b)‖` with `L (a₀ * b₀) ≠ 0`, every collision `a₁ * b₁ = a₀ * b₀`
satisfies `‖trace (a₁ * a₀⁻¹)‖ ≤ 2`, with strict inequality `< 2` whenever
`L (a₁ * b₀) ≠ L (a₀ * b₁)`. -/
theorem sl2C_linear_extremal_trace
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] V)
    {A B : Finset G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      ‖L (a * b : G).1.1‖ ≤ ‖L (a₀ * b₀ : G).1.1‖)
    (hL0 : L (a₀ * b₀ : G).1.1 ≠ 0)
    {a₁ b₁ : G} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (hprod : a₁ * b₁ = a₀ * b₀) :
    ‖Matrix.trace (a₁ * a₀⁻¹ : G).1.1‖ ≤ 2 ∧
      (L (a₁ * b₀ : G).1.1 = L (a₀ * b₁ : G).1.1 ∨
        ‖Matrix.trace (a₁ * a₀⁻¹ : G).1.1‖ < 2) := by
  let h : Matrix.SpecialLinearGroup (Fin 2) ℂ := (a₁ * a₀⁻¹ : G).1
  have hmul₁ : (a₁ * b₀ : G).1 = h * (a₀ * b₀ : G).1 := by
    simp [h]
  have hmul₂ : (a₀ * b₁ : G).1 = h⁻¹ * (a₀ * b₀ : G).1 := by
    have heq : (a₀ * b₁ : G) = (a₁ * a₀⁻¹)⁻¹ * (a₀ * b₀) := by
      rw [← hprod]; group
    simpa [h] using congrArg Subtype.val heq
  have hmat_sum : (a₁ * b₀ : G).1.1 + (a₀ * b₁ : G).1.1 =
      Matrix.trace h.1 • (a₀ * b₀ : G).1.1 := by
    calc
      (a₁ * b₀ : G).1.1 + (a₀ * b₁ : G).1.1
          = (h * (a₀ * b₀ : G).1).1 + (h⁻¹ * (a₀ * b₀ : G).1).1 := by rw [hmul₁, hmul₂]
      _ = (h.1 + (h⁻¹).1) * (a₀ * b₀ : G).1.1 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.add_mul]
      _ = (Matrix.trace h.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (a₀ * b₀ : G).1.1 := by
          rw [sl2C_add_inv_eq_trace_smul h]
      _ = Matrix.trace h.1 • (a₀ * b₀ : G).1.1 := by rw [Matrix.smul_mul, Matrix.one_mul]
  set u : V := L (a₁ * b₀ : G).1.1
  set v : V := L (a₀ * b₁ : G).1.1
  set w : V := L (a₀ * b₀ : G).1.1
  have huv : u + v = Matrix.trace h.1 • w := by
    rw [← map_add, hmat_sum, map_smul]
  have hu_le : ‖u‖ ≤ ‖w‖ := hmax a₁ ha₁ b₀ hb₀
  have hv_le : ‖v‖ ≤ ‖w‖ := hmax a₀ ha₀ b₁ hb₁
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hL0
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    parallelogram_law_with_norm ℂ u v
  rw [huv, norm_smul, mul_pow] at hpar
  have hle4 : ‖Matrix.trace h.1‖ ^ 2 * ‖w‖ ^ 2 + ‖u - v‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
    have hu_sq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg w]
    have hv_sq : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg w]
    linarith
  have htr_nonneg : 0 ≤ ‖Matrix.trace h.1‖ := norm_nonneg _
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  have hle2 : ‖Matrix.trace h.1‖ ≤ 2 := by
    have htr_sq : ‖Matrix.trace h.1‖ ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg ‖u - v‖]
    nlinarith
  refine ⟨hle2, ?_⟩
  by_cases heq : u = v
  · exact Or.inl heq
  · right
    have hdiff_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr heq)
    have htr_sq_lt : ‖Matrix.trace h.1‖ ^ 2 < 4 := by nlinarith
    nlinarith

open scoped Classical in
/-- **Shifted hyperbolic basepoint Frobenius extremal principle**: for any `G ≤ SL₂(ℂ)`, any
`P, Q ∈ GL₂(ℂ)`, and finite nonempty `A, B ⊆ G`, some maximizer `g₀ ∈ A * B` of
`shiftedFrobNormSq P Q` has all distinct collision ratios `a₁ * a₂⁻¹` equal to `-1` or having
`‖trace (a₁ * a₂⁻¹)‖ < 2`. -/
theorem sl2C_shifted_frobenius_extremal_trace
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (P Q : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ g₀ ∈ A * B,
      (∀ g ∈ A * B, shiftedFrobNormSq P Q g.1 ≤ shiftedFrobNormSq P Q g₀.1) ∧
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ * b₁ = g₀ → a₂ * b₂ = g₀ →
        a₁ = a₂ ∨
        ((a₁ * a₂⁻¹ : G).1.1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
        ‖Matrix.trace (a₁ * a₂⁻¹ : G).1.1‖ < 2 := by
  classical
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    { toFun := fun M ↦ WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ (P.1 * M * Q.1) p.1 p.2
      map_add' := fun M₁ M₂ ↦ by
        ext ⟨i, j⟩
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by
        ext ⟨i, j⟩
        simp }
  have hL_normSq : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ‖L g.1‖ ^ 2 = shiftedFrobNormSq P Q g := by
    intro g
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hL_inj : Function.Injective L := by
    intro M₁ M₂ hM
    have hmat : P.1 * M₁ * Q.1 = P.1 * M₂ * Q.1 := by
      ext i j
      have hij := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ v (i, j)) hM
      simpa [L] using hij
    have hP : (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ).1 * P.1 = 1 := by
      simp
    have hQ : Q.1 * (Q⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ).1 = 1 := by
      simp
    calc
      M₁ = 1 * M₁ * 1 := by simp
      _ = (P⁻¹.1 * P.1) * M₁ * (Q.1 * Q⁻¹.1) := by rw [hP, hQ]
      _ = P⁻¹.1 * (P.1 * M₁ * Q.1) * Q⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = P⁻¹.1 * (P.1 * M₂ * Q.1) * Q⁻¹.1 := by rw [hmat]
      _ = (P⁻¹.1 * P.1) * M₂ * (Q.1 * Q⁻¹.1) := by simp only [Matrix.mul_assoc]
      _ = 1 * M₂ * 1 := by rw [hP, hQ]
      _ = M₂ := by simp
  have hAB : (A * B).Nonempty := hA.mul hB
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    Finset.exists_max_image (A * B) (fun g : G ↦ shiftedFrobNormSq P Q g.1) hAB
  refine ⟨g₀, hg₀_mem, hg₀_max, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2 ↦ ?_⟩
  have hmaxL : ∀ a ∈ A, ∀ b ∈ B, ‖L (a * b : G).1.1‖ ≤ ‖L (a₂ * b₂ : G).1.1‖ := by
    intro a ha b hb
    have hsq : ‖L (a * b : G).1.1‖ ^ 2 ≤ ‖L (a₂ * b₂ : G).1.1‖ ^ 2 := by
      rw [hL_normSq, hL_normSq, h2]
      exact hg₀_max (a * b) (mul_mem_mul ha hb)
    nlinarith [norm_nonneg (L (a * b : G).1.1), norm_nonneg (L (a₂ * b₂ : G).1.1)]
  have hL0 : L (a₂ * b₂ : G).1.1 ≠ 0 := by
    intro hzero
    have hmat0 : (a₂ * b₂ : G).1.1 = 0 := hL_inj (hzero.trans (map_zero L).symm)
    have hdet := (a₂ * b₂ : G).1.2
    rw [hmat0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  have hlin := sl2C_linear_extremal_trace G L ha₂ hb₂ hmaxL hL0 ha₁ hb₁ (h1.trans h2.symm)
  rcases hlin.2 with hLeq | hlt
  · have hmat_eq : (a₁ * b₂ : G).1.1 = (a₂ * b₁ : G).1.1 := hL_inj hLeq
    have hgrp_eq : (a₁ * b₂ : G) = a₂ * b₁ := Subtype.ext (Subtype.ext hmat_eq)
    let h : Matrix.SpecialLinearGroup (Fin 2) ℂ := (a₁ * a₂⁻¹ : G).1
    have hhg : h * g₀.1 = h⁻¹ * g₀.1 := by
      have heq1 : (a₁ * a₂⁻¹ : G) * g₀ = a₁ * b₂ := by rw [← h2]; group
      have heq2 : (a₁ * a₂⁻¹ : G)⁻¹ * g₀ = a₂ * b₁ := by rw [← h1]; group
      have hGeq : (a₁ * a₂⁻¹ : G) * g₀ = (a₁ * a₂⁻¹ : G)⁻¹ * g₀ :=
        heq1.trans (hgrp_eq.trans heq2.symm)
      simpa [h] using congrArg Subtype.val hGeq
    rcases sl2C_eq_one_or_neg_one_of_eq_inv (mul_right_cancel hhg) with h1' | hneg
    · left
      exact mul_inv_eq_one.mp (Subtype.ext h1' : (a₁ * a₂⁻¹ : G) = 1)
    · exact Or.inr (Or.inl hneg)
  · exact Or.inr (Or.inr hlt)

open scoped Classical in
/-- **Simultaneous two-sided trace-extremal compatibility in `SL₂(ℂ)`**: for every two-sided unit
support `(A, B)` in `G ≤ SL₂(ℂ)`, either every product in `A * B` satisfies `‖trace g‖ ≤ 2`, or
at some shared maximizer `(a₀, b₀) ∈ A × B` of `‖trace (a * b)‖ = ‖trace (b * a)‖ > 2`, there
simultaneously exist an `A * B`-collision `a₁ * b₁ = a₀ * b₀` with `‖trace (a₁ * a₀⁻¹)‖ ≤ 2` and
a `B * A`-collision `b₂ * a₂ = b₀ * a₀` with `‖trace (a₀ * a₂⁻¹)‖ ≤ 2`. -/
theorem sl2C_twoSided_trace_extremal
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {A B : Finset G} (hAB : IsTwoSidedUnitSupport A B) :
    (∀ g ∈ A * B, ‖Matrix.trace g.1.1‖ ≤ 2) ∨
    ∃ a₀ ∈ A, ∃ b₀ ∈ B,
      2 < ‖Matrix.trace (a₀ * b₀ : G).1.1‖ ∧
      (∀ a ∈ A, ∀ b ∈ B,
        ‖Matrix.trace (a * b : G).1.1‖ ≤ ‖Matrix.trace (a₀ * b₀ : G).1.1‖) ∧
      (∃ a₁ ∈ A, ∃ b₁ ∈ B, a₁ ≠ a₀ ∧ a₁ * b₁ = a₀ * b₀ ∧
        ‖Matrix.trace (a₁ * a₀⁻¹ : G).1.1‖ ≤ 2) ∧
      (∃ b₂ ∈ B, ∃ a₂ ∈ A, a₂ ≠ a₀ ∧ b₂ * a₂ = b₀ * a₀ ∧
        ‖Matrix.trace (a₀ * a₂⁻¹ : G).1.1‖ ≤ 2) := by
  by_cases hle : ∀ g ∈ A * B, ‖Matrix.trace g.1.1‖ ≤ 2
  · exact Or.inl hle
  right
  push Not at hle
  obtain ⟨gBig, hgBig_mem, hgBig_gt⟩ := hle
  have hAB_ne : (A * B).Nonempty := ⟨gBig, hgBig_mem⟩
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    Finset.exists_max_image (A * B) (fun g : G ↦ ‖Matrix.trace g.1.1‖) hAB_ne
  rcases mem_mul.mp hg₀_mem with ⟨a₀, ha₀, b₀, hb₀, hg₀_eq⟩
  have hgt2 : 2 < ‖Matrix.trace (a₀ * b₀ : G).1.1‖ := by
    rw [hg₀_eq]
    exact lt_of_lt_of_le hgBig_gt (hg₀_max gBig hgBig_mem)
  have hmaxAB : ∀ a ∈ A, ∀ b ∈ B,
      ‖Matrix.trace (a * b : G).1.1‖ ≤ ‖Matrix.trace (a₀ * b₀ : G).1.1‖ := by
    intro a ha b hb
    rw [hg₀_eq]
    exact hg₀_max (a * b) (mul_mem_mul ha hb)
  have htr_comm : ∀ x y : G,
      Matrix.trace (x * y : G).1.1 = Matrix.trace (y * x : G).1.1 := fun x y ↦
    Matrix.trace_mul_comm x.1.1 y.1.1
  have htr_one : ‖Matrix.trace (1 : G).1.1‖ = 2 := by
    have h1 : Matrix.trace (1 : G).1.1 = (2 : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    rw [h1]
    norm_num
  have hab_ne1 : a₀ * b₀ ≠ 1 := by
    intro h1
    rw [h1, htr_one] at hgt2
    linarith
  have hba_ne1 : b₀ * a₀ ≠ 1 := by
    intro h1
    have h2 := hgt2
    rw [htr_comm a₀ b₀, h1, htr_one] at h2
    linarith
  have htrAB_ne0 : Matrix.trace (a₀ * b₀ : G).1.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgt2
    linarith
  have htrBA_ne0 : Matrix.trace (b₀ * a₀ : G).1.1 ≠ 0 := by
    rwa [htr_comm b₀ a₀]
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  -- Extract a distinct `A * B`-collision at `a₀ * b₀`.
  have hrepAB : 2 ≤ repCount A B (a₀ * b₀) :=
    hAB.2.2.2.1 (a₀ * b₀) (by convert mul_mem_mul ha₀ hb₀) hab_ne1
  rw [repCount_eq_card_filter] at hrepAB
  obtain ⟨⟨a₁, b₁⟩, hp₁, hne₁⟩ :=
    exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hrepAB) (a₀, b₀)
  rw [mem_filter, mem_product] at hp₁
  dsimp only at hp₁
  have ha₁_ne : a₁ ≠ a₀ := by
    intro heq
    apply hne₁
    exact Prod.ext heq (mul_left_cancel (by rw [hp₁.2, ← heq] : a₁ * b₁ = a₁ * b₀))
  have htr₁ : ‖Matrix.trace (a₁ * a₀⁻¹ : G).1.1‖ ≤ 2 :=
    (sl2C_linear_extremal_trace G L ha₀ hb₀ hmaxAB htrAB_ne0 hp₁.1.1 hp₁.1.2 hp₁.2).1
  -- Extract a distinct `B * A`-collision at `b₀ * a₀`.
  have hrepBA : 2 ≤ repCount B A (b₀ * a₀) :=
    hAB.2.2.2.2 (b₀ * a₀) (by convert mul_mem_mul hb₀ ha₀) hba_ne1
  rw [repCount_eq_card_filter] at hrepBA
  obtain ⟨⟨b₂, a₂⟩, hp₂, hne₂⟩ :=
    exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hrepBA) (b₀, a₀)
  rw [mem_filter, mem_product] at hp₂
  dsimp only at hp₂
  have ha₂_ne : a₂ ≠ a₀ := by
    intro heq
    apply hne₂
    exact Prod.ext (mul_right_cancel (by rw [hp₂.2, ← heq] : b₂ * a₂ = b₀ * a₂)) heq
  have hmaxBA : ∀ b ∈ B, ∀ a ∈ A,
      ‖Matrix.trace (b * a : G).1.1‖ ≤ ‖Matrix.trace (b₀ * a₀ : G).1.1‖ := by
    intro b hb a ha
    rw [htr_comm b a, htr_comm b₀ a₀]
    exact hmaxAB a ha b hb
  have htr₂_b : ‖Matrix.trace (b₂ * b₀⁻¹ : G).1.1‖ ≤ 2 :=
    (sl2C_linear_extremal_trace G L hb₀ ha₀ hmaxBA htrBA_ne0 hp₂.1.1 hp₂.1.2 hp₂.2).1
  have htr₂ : ‖Matrix.trace (a₀ * a₂⁻¹ : G).1.1‖ ≤ 2 := by
    have hconj : b₀⁻¹ * b₂ = a₀ * a₂⁻¹ := by
      calc
        b₀⁻¹ * b₂ = b₀⁻¹ * (b₂ * a₂) * a₂⁻¹ := by group
        _ = b₀⁻¹ * (b₀ * a₀) * a₂⁻¹ := by rw [hp₂.2]
        _ = a₀ * a₂⁻¹ := by group
    have htr_eq : Matrix.trace (a₀ * a₂⁻¹ : G).1.1 = Matrix.trace (b₂ * b₀⁻¹ : G).1.1 := by
      rw [← hconj, htr_comm b₀⁻¹ b₂]
    rwa [htr_eq]
  exact ⟨a₀, ha₀, b₀, hb₀, hgt2, hmaxAB,
    ⟨a₁, hp₁.1.1, b₁, hp₁.1.2, ha₁_ne, hp₁.2, htr₁⟩,
    ⟨b₂, hp₂.1.1, a₂, hp₂.1.2, ha₂_ne, hp₂.2, htr₂⟩⟩

end TwoSided.Proved
