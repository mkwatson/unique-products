/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.SevenPoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polymorphic `O(7^{8k})` Residual Expansion for `p = 7` (All `k ≥ 2`)

Proves the cyclic-matrix binomial approximation `cyc3_binPow_one_add_approx`, Horner power-series
soundness `eval_powSeries`, and the modular residual theorems `poly27Eval_at_U_approx` over any
commutative ring `S` receiving a ring homomorphism `f : ℤ_[7] →+* S`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-- Matrix-free associative cyclic algebra identity for diagonal `σ`: `Cyc3.mul` corresponds to
multiplication of `3 × 3` matrices `cycMat7`. -/
def cycMat7 {R : Type*} [CommRing R] (ζ π : R) (X : Cyc3 R (-2) 0) :
    Matrix (Fin 3) (Fin 3) (CubicRing R (-2) 0) :=
  let s := Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩
  let p := CubicRing.ofBase (c₀ := (-2 : R)) (c₁ := 0) π
  !![X.a, X.b, X.c;
     p * s X.c, s X.a, s X.b;
     p * s (s X.b), p * s (s X.c), s (s X.a)]

theorem cycMat7_one {R : Type*} [CommRing R] (ζ π : R) :
    cycMat7 ζ π (Cyc3.one : Cyc3 R (-2) 0) = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [cycMat7, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]

theorem cycMat7_add {R : Type*} [CommRing R] (ζ π : R) (X Y : Cyc3 R (-2) 0) :
    cycMat7 ζ π (Cyc3.add X Y) = cycMat7 ζ π X + cycMat7 ζ π Y := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat7, Cyc3.add, Cyc3.applySig_add, mul_add]

theorem cycMat7_smul {R : Type*} [CommRing R] (ζ π c : R) (X : Cyc3 R (-2) 0) :
    cycMat7 ζ π (Cyc3.smul c X) =
      Matrix.scalar (Fin 3) (CubicRing.ofBase c) * cycMat7 ζ π X := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat7, Cyc3.smul, Cyc3.applySig_smul, Matrix.scalar_apply, Matrix.diagonal_mul] <;>
    ring

theorem cycMat7_mul {R : Type*} [CommRing R] (ζ π : R) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (X Y : Cyc3 R (-2) 0) :
    cycMat7 ζ π (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π X Y) =
      cycMat7 ζ π X * cycMat7 ζ π Y := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hs_mul : ∀ x y : CubicRing R (-2) 0,
      Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ (x * y) =
      Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ x *
      Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ y := by
    intro x y
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.applySig]
    · linear_combination -2 * (x.a₁ * y.a₂ + x.a₂ * y.a₁) * hζ3
    · linear_combination -2 * (x.a₂ * y.a₂) * ζ * hζ3
    · ring
  have hs_base : ∀ r : R,
      Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩
        (CubicRing.ofBase r) = CubicRing.ofBase r := fun r ↦ by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.applySig, CubicRing.ofBase]
  have hs3 : ∀ x : CubicRing R (-2) 0,
      Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩
        (Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩
          (Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ x)) = x := by
    intro x
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.applySig]
    · linear_combination x.a₁ * hζ3
    · linear_combination x.a₂ * (ζ ^ 3 + 1) * hζ3
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat7, Cyc3.mul, Matrix.mul_apply, Fin.sum_univ_three,
      Cyc3.applySig_add, hs_mul, hs_base, hs3] <;> ring

theorem cycMat7_binPow {R : Type*} [CommRing R] (ζ π : R) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (X : Cyc3 R (-2) 0) (n : ℕ) :
    cycMat7 ζ π (Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π X n) =
      cycMat7 ζ π X ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [Cyc3.binPow_zero, pow_zero, cycMat7_one]
    | succ k =>
      have hk : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [Cyc3.binPow_succ]
      split_ifs with heven
      · rw [cycMat7_mul ζ π hζ, ih _ hk, ← pow_add]
        congr 1; omega
      · rw [cycMat7_mul ζ π hζ, cycMat7_mul ζ π hζ, ih _ hk, ← pow_add, ← pow_succ]
        congr 1; omega

/-- Truncated degree-7 binomial expansion for `(1 + dX)^L` in `Cyc3 R (-2) 0` over any commutative
ring `R` with `ζ² + ζ + 1 = 0`. -/
theorem cyc3_binPow_one_add_approx {R : Type*} [CommRing R] (ζ π : R)
    (hζ : ζ ^ 2 + ζ + 1 = 0) {T : R} (dX : Cyc3 R (-2) 0) (hdX : Cyc3.Dvd T dX) (L : ℕ) :
    let pow := Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π
    let approx : Cyc3 R (-2) 0 :=
      (List.range 8).foldl
        (fun acc j ↦ Cyc3.add acc (Cyc3.smul (L.choose j : R) (pow dX j))) Cyc3.zero
    Cyc3.Dvd (T ^ 8) (Cyc3.sub (pow (Cyc3.add Cyc3.one dX) L) approx) := by
  intro pow approx
  let A := cycMat7 ζ π dX
  have hmat_eq : cycMat7 ζ π (pow (Cyc3.add Cyc3.one dX) L) = (1 + A) ^ L := by
    rw [cycMat7_binPow ζ π hζ, cycMat7_add, cycMat7_one]
  have hbinom : (1 + A) ^ L =
      ∑ j ∈ Finset.range (L + 1),
        Matrix.scalar (Fin 3) (CubicRing.ofBase (L.choose j : R)) * A ^ j := by
    rw [add_comm, (Commute.one_right A).add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one]
    have hnat : (L.choose j : Matrix (Fin 3) (Fin 3) (CubicRing R (-2) 0)) =
        Matrix.scalar (Fin 3) (CubicRing.ofBase (L.choose j : R)) := by
      have h1 : (L.choose j : CubicRing R (-2) 0) = CubicRing.ofBase (L.choose j : R) := rfl
      rw [← h1, map_natCast]
    rw [hnat]
    apply Matrix.ext; intro a b
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hA_dvd : ∀ i j : Fin 3, Cyc3.ElemDvd T (A i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [A, cycMat7, Matrix.of_apply]
    · exact hdX.1
    · exact hdX.2.1
    · exact hdX.2.2
    · exact Cyc3.elemDvd_mul_left _ (Cyc3.elemDvd_applySig _ _ hdX.2.2)
    · exact Cyc3.elemDvd_applySig _ _ hdX.1
    · exact Cyc3.elemDvd_applySig _ _ hdX.2.1
    · exact Cyc3.elemDvd_mul_left _ (Cyc3.elemDvd_applySig _ _ (Cyc3.elemDvd_applySig _ _ hdX.2.1))
    · exact Cyc3.elemDvd_mul_left _ (Cyc3.elemDvd_applySig _ _ (Cyc3.elemDvd_applySig _ _ hdX.2.2))
    · exact Cyc3.elemDvd_applySig _ _ (Cyc3.elemDvd_applySig _ _ hdX.1)
  have hApow_dvd : ∀ (m : ℕ) (i j : Fin 3), Cyc3.ElemDvd (T ^ m) ((A ^ m) i j) := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero]
      exact ⟨one_dvd _, one_dvd _, one_dvd _⟩
    | succ m ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      refine Cyc3.elemDvd_add (Cyc3.elemDvd_add ?_ ?_) ?_
      · exact Cyc3.elemDvd_mul (ih i 0) (hA_dvd 0 j)
      · exact Cyc3.elemDvd_mul (ih i 1) (hA_dvd 1 j)
      · exact Cyc3.elemDvd_mul (ih i 2) (hA_dvd 2 j)
  have hfold_mat : cycMat7 ζ π approx =
      ∑ j ∈ Finset.range 8,
        Matrix.scalar (Fin 3) (CubicRing.ofBase (L.choose j : R)) * A ^ j := by
    have hfold : ∀ (l : List ℕ) (init : Cyc3 R (-2) 0),
        cycMat7 ζ π (l.foldl
          (fun acc j ↦ Cyc3.add acc (Cyc3.smul (L.choose j : R) (pow dX j))) init) =
        cycMat7 ζ π init + (l.map fun j ↦
          Matrix.scalar (Fin 3) (CubicRing.ofBase (L.choose j : R)) * A ^ j).sum := by
      intro l init
      induction l generalizing init with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, cycMat7_add,
          cycMat7_smul, pow, cycMat7_binPow ζ π hζ, A]
        abel
    have hzero_mat : cycMat7 ζ π (Cyc3.zero : Cyc3 R (-2) 0) = 0 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [cycMat7, Cyc3.zero, Cyc3.applySig_zero]
    rw [show approx = _ from rfl, hfold, hzero_mat, zero_add]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.range_succ,
      List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, zero_add, add_zero]
  have hdiff_mat : ∀ i j : Fin 3,
      Cyc3.ElemDvd (T ^ 8) ((cycMat7 ζ π (pow (Cyc3.add Cyc3.one dX) L) -
        cycMat7 ζ π approx) i j) := by
    intro i j
    rw [hmat_eq, hbinom, hfold_mat]
    let f : ℕ → Matrix (Fin 3) (Fin 3) (CubicRing R (-2) 0) := fun t ↦
      Matrix.scalar (Fin 3) (CubicRing.ofBase (L.choose t : R)) * A ^ t
    have hpad : ∀ M : ℕ, 8 ≤ M → L + 1 ≤ M →
        ∑ t ∈ Finset.range (L + 1), f t = ∑ t ∈ Finset.range M, f t := by
      intro M _ hLM
      apply Finset.sum_subset (Finset.range_mono hLM)
      intro t _ ht
      simp only [Finset.mem_range, not_lt] at ht
      simp only [f, Nat.choose_eq_zero_of_lt (by omega : L < t), Nat.cast_zero]
      have h0 : CubicRing.ofBase (c₀ := (-2 : R)) (c₁ := 0) (0 : R) = 0 := rfl
      rw [h0, map_zero, zero_mul]
    let M := max 8 (L + 1)
    rw [hpad M (le_max_left _ _) (le_max_right _ _)]
    have hsplit : ∑ t ∈ Finset.range M, f t - ∑ t ∈ Finset.range 8, f t =
        ∑ t ∈ Finset.Ico 8 M, f t := by
      rw [← Finset.sum_range_add_sum_Ico f (le_max_left 8 (L + 1))]
      abel
    rw [hsplit, Matrix.sum_apply]
    have hterm : ∀ t ∈ Finset.Ico 8 M, Cyc3.ElemDvd (T ^ 8) (f t i j) := by
      intro t ht
      have ht8 : 8 ≤ t := (Finset.mem_Ico.mp ht).1
      have hAt : Cyc3.ElemDvd (T ^ 8) ((A ^ t) i j) := by
        have h1 := hApow_dvd t i j
        have hpow : T ^ 8 ∣ T ^ t := pow_dvd_pow T ht8
        exact ⟨dvd_trans hpow h1.1, dvd_trans hpow h1.2.1, dvd_trans hpow h1.2.2⟩
      have hfij : f t i j = CubicRing.ofBase (L.choose t : R) * (A ^ t) i j := by
        simp [f, Matrix.scalar_apply, Matrix.diagonal_mul]
      rw [hfij]
      exact Cyc3.elemDvd_mul_left _ hAt
    refine Finset.sum_induction (fun t ↦ f t i j) (Cyc3.ElemDvd (T ^ 8))
      (fun _ _ ha hb ↦ Cyc3.elemDvd_add ha hb) ⟨dvd_zero _, dvd_zero _, dvd_zero _⟩ hterm
  refine ⟨?_, ?_, ?_⟩
  · simpa [cycMat7, Cyc3.sub] using hdiff_mat 0 0
  · simpa [cycMat7, Cyc3.sub] using hdiff_mat 0 1
  · simpa [cycMat7, Cyc3.sub] using hdiff_mat 0 2

/-- Soundness of Horner `CycPoly.powSeries`: `(powSeries D C_S dU).eval` agrees modulo `T ^ 8`
with `D^7 • ∑_{j=0}^7 (C_S j).eval • dX^j` when `dU.eval = D • dX`. -/
theorem eval_powSeries {R : Type*} [CommRing R] (ζ r x₀ x₁ : R)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁)
    (D : ℕ) (C_S : ℕ → K4Int) (dU : CycPoly) (dX : Cyc3 R (-2) 0)
    (hdU : dU.eval ζ r x₀ x₁ = Cyc3.smul (D : R) dX) :
    let pow := Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7
    let exact : Cyc3 R (-2) 0 :=
      (List.range 8).foldl
        (fun acc j ↦ Cyc3.add acc (Cyc3.smul ((C_S j).eval ζ r) (pow dX j))) Cyc3.zero
    Cyc3.Dvd (T ^ 8) (Cyc3.sub
      (Cyc3.smul ((D : R) ^ 7) exact)
      ((CycPoly.powSeries D C_S dU).eval ζ r x₀ x₁)) := by
  intro pow exact
  let mul := Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7
  let c : ℕ → R := fun j ↦ (C_S j).eval ζ r
  let d : R := (D : R)
  have hstep_dvd : ∀ (j : ℕ) (k : ℕ) (P : CycPoly) (E : Cyc3 R (-2) 0),
      Cyc3.Dvd (T ^ 8) (Cyc3.sub E (P.eval ζ r x₀ x₁)) →
      Cyc3.Dvd (T ^ 8) (Cyc3.sub
        (Cyc3.add (Cyc3.smul (c j * d ^ k) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E))
        ((CycPoly.add (CycPoly.scale (C_S j) (CycPoly.scaleZ ((D : ℤ) ^ k) CycPoly.one))
          (CycPoly.mul dU P)).eval ζ r x₀ x₁)) := by
    intro j k P E hPE
    rw [CycPoly.eval_add, CycPoly.eval_scale ζ r x₀ x₁ hζ hr, CycPoly.eval_scaleZ,
      CycPoly.eval_one]
    have hsm : Cyc3.smul (c j) (Cyc3.smul (((D : ℤ) ^ k : ℤ) : R) (Cyc3.one : Cyc3 R (-2) 0)) =
        Cyc3.smul (c j * d ^ k) Cyc3.one := by
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [Cyc3.smul, Cyc3.one, CubicRing.ofBase, d]
    rw [hsm]
    have hsub_add : ∀ A B₁ B₂ : Cyc3 R (-2) 0,
        Cyc3.sub (Cyc3.add A B₁) (Cyc3.add A B₂) = Cyc3.sub B₁ B₂ := fun _ _ _ ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub]
    rw [hsub_add]
    have hmul_split : Cyc3.sub (mul (dU.eval ζ r x₀ x₁) E)
          ((CycPoly.mul dU P).eval ζ r x₀ x₁) =
        Cyc3.add (mul (dU.eval ζ r x₀ x₁) (Cyc3.sub E (P.eval ζ r x₀ x₁)))
          (Cyc3.sub (mul (dU.eval ζ r x₀ x₁) (P.eval ζ r x₀ x₁))
            ((CycPoly.mul dU P).eval ζ r x₀ x₁)) := by
      dsimp only [mul]
      rw [Cyc3.cyc3_mul_sub_right]
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub]
    rw [hmul_split]
    exact Cyc3.dvd_add (Cyc3.dvd_mul_left _ _ _ _ hPE)
      (CycPoly.eval_mul ζ r x₀ x₁ hζ hr hx₀ hx₁ dU P)
  let E7 : Cyc3 R (-2) 0 := Cyc3.smul (c 7) Cyc3.one
  let E6 := Cyc3.add (Cyc3.smul (c 6 * d ^ 1) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E7)
  let E5 := Cyc3.add (Cyc3.smul (c 5 * d ^ 2) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E6)
  let E4 := Cyc3.add (Cyc3.smul (c 4 * d ^ 3) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E5)
  let E3 := Cyc3.add (Cyc3.smul (c 3 * d ^ 4) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E4)
  let E2 := Cyc3.add (Cyc3.smul (c 2 * d ^ 5) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E3)
  let E1 := Cyc3.add (Cyc3.smul (c 1 * d ^ 6) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E2)
  let E0 := Cyc3.add (Cyc3.smul (c 0 * d ^ 7) Cyc3.one) (mul (dU.eval ζ r x₀ x₁) E1)
  have h7 : Cyc3.Dvd (T ^ 8)
      (Cyc3.sub E7 ((CycPoly.scale (C_S 7) CycPoly.one).eval ζ r x₀ x₁)) := by
    rw [CycPoly.eval_scale ζ r x₀ x₁ hζ hr, CycPoly.eval_one, Cyc3.sub_self]
    exact Cyc3.dvd_zero _
  have h6 : Cyc3.Dvd (T ^ 8) (Cyc3.sub E6
      ((CycPoly.add (CycPoly.scale (C_S 6) (CycPoly.scaleZ (D : ℤ) CycPoly.one))
        (CycPoly.mul dU (CycPoly.scale (C_S 7) CycPoly.one))).eval ζ r x₀ x₁)) := by
    simpa [E6, pow_one] using hstep_dvd 6 1 (CycPoly.scale (C_S 7) CycPoly.one) E7 h7
  have h5 := hstep_dvd 5 2 _ E6 h6
  have h4 := hstep_dvd 4 3 _ E5 h5
  have h3 := hstep_dvd 3 4 _ E4 h4
  have h2 := hstep_dvd 2 5 _ E3 h3
  have h1 := hstep_dvd 1 6 _ E2 h2
  have h0 := hstep_dvd 0 7 _ E1 h1
  have hE0_eq : E0 = Cyc3.smul (d ^ 7) exact := by
    have hmat_inj : ∀ X Y : Cyc3 R (-2) 0, cycMat7 ζ 7 X = cycMat7 ζ 7 Y → X = Y := by
      intro X Y hM
      refine Cyc3.ext ?_ ?_ ?_
      · simpa [cycMat7] using congrArg (fun M ↦ M 0 0) hM
      · simpa [cycMat7] using congrArg (fun M ↦ M 0 1) hM
      · simpa [cycMat7] using congrArg (fun M ↦ M 0 2) hM
    apply hmat_inj
    let A := cycMat7 ζ 7 dX
    let sc : R → Matrix (Fin 3) (Fin 3) (CubicRing R (-2) 0) :=
      fun s ↦ Matrix.scalar (Fin 3) (CubicRing.ofBase s)
    have hsc_mul : ∀ a b : R, sc a * sc b = sc (a * b) := fun a b ↦ by
      simp only [sc, ← map_mul]
      congr 1
      exact (CubicRing.ofBaseHom.map_mul a b).symm
    have hsc_A : ∀ a : R, A * sc a = sc a * A := fun a ↦ by
      apply Matrix.ext; intro i j
      simp [sc, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hB : cycMat7 ζ 7 (dU.eval ζ r x₀ x₁) = sc d * A := by
      rw [hdU, cycMat7_smul]
    have hApow_sc : ∀ (n : ℕ) (x : R), A ^ n * sc x = sc x * A ^ n := by
      intro n x
      induction n with
      | zero => simp
      | succ t iht => rw [pow_succ, mul_assoc, hsc_A, ← mul_assoc, iht, mul_assoc]
    have hterm_eq : ∀ (k m : ℕ) (a : R),
        (sc d * A) ^ m * sc (a * d ^ k) = sc (d ^ (k + m)) * (sc a * A ^ m) := by
      intro k m a
      have hBpow : (sc d * A) ^ m = sc (d ^ m) * A ^ m := by
        induction m with
        | zero =>
          simp only [pow_zero, mul_one, sc]
          change 1 = Matrix.scalar (Fin 3) (1 : CubicRing R (-2) 0)
          simp
        | succ n ih =>
          calc (sc d * A) ^ (n + 1)
              = (sc (d ^ n) * A ^ n) * (sc d * A) := by rw [pow_succ, ih]
            _ = sc (d ^ n) * ((A ^ n * sc d) * A) := by simp only [mul_assoc]
            _ = (sc (d ^ n) * sc d) * (A ^ n * A) := by rw [hApow_sc n d]; simp only [mul_assoc]
            _ = sc (d ^ (n + 1)) * A ^ (n + 1) := by rw [hsc_mul, ← pow_succ, ← pow_succ]
      rw [hBpow, mul_assoc, hApow_sc m (a * d ^ k), ← mul_assoc, hsc_mul,
        ← mul_assoc (sc (d ^ (k + m))), hsc_mul]
      congr 2; rw [pow_add]; ring
    have hLHS : cycMat7 ζ 7 E0 =
        sc (d ^ 7) * (sc (c 0) * A ^ 0 + sc (c 1) * A ^ 1 + sc (c 2) * A ^ 2 +
          sc (c 3) * A ^ 3 + sc (c 4) * A ^ 4 + sc (c 5) * A ^ 5 +
          sc (c 6) * A ^ 6 + sc (c 7) * A ^ 7) := by
      let B := sc d * A
      have hE : cycMat7 ζ 7 E0 =
          sc (c 0 * d ^ 7) + B * (sc (c 1 * d ^ 6) + B * (sc (c 2 * d ^ 5) +
            B * (sc (c 3 * d ^ 4) + B * (sc (c 4 * d ^ 3) + B * (sc (c 5 * d ^ 2) +
              B * (sc (c 6 * d ^ 1) + B * sc (c 7 * d ^ 0))))))) := by
        simp only [E0, E1, E2, E3, E4, E5, E6, E7, mul, cycMat7_add, cycMat7_smul, cycMat7_one,
          cycMat7_mul ζ 7 hζ, hB, B, mul_one, pow_zero]
        rfl
      have hexp :
          sc (c 0 * d ^ 7) + B * (sc (c 1 * d ^ 6) + B * (sc (c 2 * d ^ 5) +
            B * (sc (c 3 * d ^ 4) + B * (sc (c 4 * d ^ 3) + B * (sc (c 5 * d ^ 2) +
              B * (sc (c 6 * d ^ 1) + B * sc (c 7 * d ^ 0))))))) =
          B ^ 0 * sc (c 0 * d ^ 7) + B ^ 1 * sc (c 1 * d ^ 6) + B ^ 2 * sc (c 2 * d ^ 5) +
            B ^ 3 * sc (c 3 * d ^ 4) + B ^ 4 * sc (c 4 * d ^ 3) + B ^ 5 * sc (c 5 * d ^ 2) +
            B ^ 6 * sc (c 6 * d ^ 1) + B ^ 7 * sc (c 7 * d ^ 0) := by
        simp only [mul_add, ← mul_assoc, pow_succ, pow_zero, one_mul]
        abel
      rw [hE, hexp]
      simp only [B, hterm_eq, mul_add]
    have hRHS : cycMat7 ζ 7 (Cyc3.smul (d ^ 7) exact) =
        sc (d ^ 7) * (sc (c 0) * A ^ 0 + sc (c 1) * A ^ 1 + sc (c 2) * A ^ 2 +
          sc (c 3) * A ^ 3 + sc (c 4) * A ^ 4 + sc (c 5) * A ^ 5 +
          sc (c 6) * A ^ 6 + sc (c 7) * A ^ 7) := by
      have hz : cycMat7 ζ 7 (Cyc3.zero : Cyc3 R (-2) 0) = 0 := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [cycMat7, Cyc3.zero, Cyc3.applySig_zero]
      have hfold : ∀ (l : List ℕ) (init : Cyc3 R (-2) 0),
          cycMat7 ζ 7 (l.foldl
            (fun acc j ↦ Cyc3.add acc (Cyc3.smul ((C_S j).eval ζ r) (pow dX j))) init) =
          cycMat7 ζ 7 init + (l.map fun j ↦ sc (c j) * A ^ j).sum := by
        intro l init
        induction l generalizing init with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, cycMat7_add,
            cycMat7_smul, pow, cycMat7_binPow ζ 7 hζ, A, c, sc]
          abel
      rw [cycMat7_smul, show exact = _ from rfl, hfold, hz, zero_add]
      congr 1
      simp [List.range_succ]
      abel
    rw [hLHS, hRHS]
  rw [← hE0_eq]
  exact h0

private theorem cyc3_dvd_smul_right {R : Type*} [CommRing R] {c₀ c₁ d : R}
    (a : R) {X : Cyc3 R c₀ c₁} (hX : Cyc3.Dvd d X) : Cyc3.Dvd d (Cyc3.smul a X) := by
  have he : ∀ {x : CubicRing R c₀ c₁}, Cyc3.ElemDvd d x →
      Cyc3.ElemDvd d (CubicRing.ofBase a * x) := fun hx ↦
    ⟨by simpa [CubicRing.ofBase] using dvd_mul_of_dvd_right hx.1 a,
     by simpa [CubicRing.ofBase] using dvd_mul_of_dvd_right hx.2.1 a,
     by simpa [CubicRing.ofBase] using dvd_mul_of_dvd_right hx.2.2 a⟩
  exact ⟨he hX.1, he hX.2.1, he hX.2.2⟩

private theorem cyc3_dvd_mono {R : Type*} [CommRing R] {c₀ c₁ d₁ d₂ : R}
    (hd : d₁ ∣ d₂) {X : Cyc3 R c₀ c₁} (hX : Cyc3.Dvd d₂ X) : Cyc3.Dvd d₁ X :=
  ⟨⟨dvd_trans hd hX.1.1, dvd_trans hd hX.1.2.1, dvd_trans hd hX.1.2.2⟩,
   ⟨dvd_trans hd hX.2.1.1, dvd_trans hd hX.2.1.2.1, dvd_trans hd hX.2.1.2.2⟩,
   ⟨dvd_trans hd hX.2.2.1, dvd_trans hd hX.2.2.2.1, dvd_trans hd hX.2.2.2.2⟩⟩

private theorem cyc3_dvd_smul_both {R : Type*} [CommRing R] {c₀ c₁ d₁ d₂ a : R}
    (ha : d₁ ∣ a) {X : Cyc3 R c₀ c₁} (hX : Cyc3.Dvd d₂ X) :
    Cyc3.Dvd (d₁ * d₂) (Cyc3.smul a X) := by
  have he : ∀ {x : CubicRing R c₀ c₁}, Cyc3.ElemDvd d₂ x →
      Cyc3.ElemDvd (d₁ * d₂) (CubicRing.ofBase a * x) := fun hx ↦
    ⟨by simpa [CubicRing.ofBase] using mul_dvd_mul ha hx.1,
     by simpa [CubicRing.ofBase] using mul_dvd_mul ha hx.2.1,
     by simpa [CubicRing.ofBase] using mul_dvd_mul ha hx.2.2⟩
  exact ⟨he hX.1, he hX.2.1, he hX.2.2⟩

private theorem cancel_unit_dvd {S : Type*} [CommRing S] {d u a : S}
    (hu : IsUnit u) (hdiv : d ∣ u * a) : d ∣ a := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨↑u'⁻¹ * q, ?_⟩
  have h1 := congrArg (fun z ↦ (↑u'⁻¹ : S) * z) hq
  rw [← mul_assoc, Units.inv_mul, one_mul] at h1
  rw [h1]; ring

private theorem fin9_dvd_of_cyc3 {S : Type*} [CommRing S] {d : S} {X : Cyc3 S (-2) 0}
    (hX : Cyc3.Dvd d X) (idx : Fin 9) : d ∣ cyc3ToFin9 X idx := by
  fin_cases idx
  · exact hX.1.1
  · exact hX.1.2.1
  · exact hX.1.2.2
  · exact hX.2.1.1
  · exact hX.2.1.2.1
  · exact hX.2.1.2.2
  · exact hX.2.2.1
  · exact hX.2.2.2.1
  · exact hX.2.2.2.2

private theorem smul_mul_seven {S : Type*} [CommRing S] (ζ a b : S) (X Y : Cyc3 S (-2) 0) :
    Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 (Cyc3.smul a X) (Cyc3.smul b Y) =
      Cyc3.smul (a * b) (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X Y) := by
  rw [Cyc3.cyc3_mul_smul_left, Cyc3.cyc3_mul_smul_right]
  refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [Cyc3.smul, CubicRing.ofBase] <;> ring

private theorem pow1_seven {S : Type*} [CommRing S] (ζ : S) (X : Cyc3 S (-2) 0) :
    Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X 1 = X := by
  have h1 : Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X 1 =
      Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7
        (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 Cyc3.one Cyc3.one) X := by
    simp [Cyc3.binPow_succ, Cyc3.binPow_zero]
  rw [h1]
  refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]

private theorem pow2_seven {S : Type*} [CommRing S] (ζ : S) (X : Cyc3 S (-2) 0) :
    Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X 2 =
      Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X X := by
  have h2 : Cyc3.binPow (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X 2 =
      Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7
        (Cyc3.binPow ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X 1)
        (Cyc3.binPow ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X 1) := by
    simp [Cyc3.binPow_succ]
  rw [h2, pow1_seven]

private theorem mul_approx_seven {S : Type*} [CommRing S] {ζ r x₀ x₁ T : S}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁)
    {A B : CycPoly} {aE bE : Cyc3 S (-2) 0}
    (hA : Cyc3.Dvd (T ^ 8) (Cyc3.sub aE (A.eval ζ r x₀ x₁)))
    (hB : Cyc3.Dvd (T ^ 8) (Cyc3.sub bE (B.eval ζ r x₀ x₁))) :
    Cyc3.Dvd (T ^ 8) (Cyc3.sub
      (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 aE bE)
      ((CycPoly.mul A B).eval ζ r x₀ x₁)) := by
  have hsplit : Cyc3.sub
      (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 aE bE)
      ((CycPoly.mul A B).eval ζ r x₀ x₁) =
      Cyc3.add (Cyc3.add
        (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 (Cyc3.sub aE (A.eval ζ r x₀ x₁)) bE)
        (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 (A.eval ζ r x₀ x₁) (Cyc3.sub bE (B.eval ζ r x₀ x₁))))
        (Cyc3.sub (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 (A.eval ζ r x₀ x₁) (B.eval ζ r x₀ x₁))
          ((CycPoly.mul A B).eval ζ r x₀ x₁)) := by
    rw [Cyc3.cyc3_mul_sub_left, Cyc3.cyc3_mul_sub_right]
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub]
  rw [hsplit]
  exact Cyc3.dvd_add (Cyc3.dvd_add (Cyc3.dvd_mul_right _ _ _ hA _)
    (Cyc3.dvd_mul_left _ _ _ _ hB)) (CycPoly.eval_mul ζ r x₀ x₁ hζ hr hx₀ hx₁ A B)

private theorem pow_series_diff_approx [Fact (Nat.Prime 7)] {S : Type*} [CommRing S]
    (f : ℤ_[7] →+* S) {ζ r : ℤ_[7]}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {D k N_exp : ℕ} (hk : 2 ≤ k) {α : ℤ_[7]} {C_S : ℕ → K4Int}
    (hclose : (7 : ℤ_[7]) ^ (6 * k) ∣ ((N_exp : ℤ_[7]) - α))
    (hfact : ∀ j ≤ 7, (j.factorial : ℤ_[7]) * (C_S j).eval ζ r =
      (s7Scale : ℤ_[7]) * ∏ i ∈ Finset.range j, (α - (i : ℤ_[7])))
    {x₀ x₁ : S} (hx₀ : f ((7 : ℤ_[7]) ^ k) ∣ x₀) (hx₁ : f ((7 : ℤ_[7]) ^ k) ∣ x₁)
    (dXP : CycPoly) (dX : Cyc3 S (-2) 0)
    (hdXP : dXP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) dX)
    (hdX_dvd : Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k)) dX) :
    let T : S := f ((7 : ℤ_[7]) ^ k)
    let pow := Cyc3.binPow (⟨0, f ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, f ζ ^ 2⟩ 7
    Cyc3.Dvd (T ^ 8) (Cyc3.sub
      (Cyc3.smul ((s7Scale : S) * (D : S) ^ 7)
        (Cyc3.sub (pow (Cyc3.add Cyc3.one dX) N_exp) (Cyc3.smul (f ((N_exp : ℤ_[7]) - α)) dX)))
      ((CycPoly.powSeries D C_S dXP).eval (f ζ) (f r) x₀ x₁)) := by
  intro T pow
  have hζS : f ζ ^ 2 + f ζ + 1 = 0 := by have := congrArg f hζ; simpa using this
  have hrS : f r ^ 2 + 4 + 11 * f ζ = 0 := by have := congrArg f hr; simpa [map_ofNat] using this
  have hbin_pow := cyc3_binPow_one_add_approx (f ζ) 7 hζS dX hdX_dvd N_exp
  have hps := eval_powSeries (f ζ) (f r) x₀ x₁ hζS hrS hx₀ hx₁ D C_S dXP dX hdXP
  obtain ⟨hb0, hb1, hb26, hb7⟩ := binom_diff_padic7 (N := 6 * k) (by omega) hclose hfact
  have hpow_dvd : ∀ j : ℕ, Cyc3.Dvd (T ^ j) (pow dX j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero =>
        rw [pow_zero]; exact ⟨⟨one_dvd _, one_dvd _, one_dvd _⟩,
          ⟨one_dvd _, one_dvd _, one_dvd _⟩, ⟨one_dvd _, one_dvd _, one_dvd _⟩⟩
      | succ m =>
        have hm : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hsq : Cyc3.Dvd (T ^ (2 * ((m + 1) / 2)))
            (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7
              (pow dX ((m + 1) / 2)) (pow dX ((m + 1) / 2))) := by
          rw [two_mul, pow_add]; exact Cyc3.dvd_mul _ _ _ (ih _ hm) (ih _ hm)
        simp only [pow, Cyc3.binPow_succ]
        split_ifs with heven
        · convert hsq using 2; omega
        · have h3 : Cyc3.Dvd (T ^ (2 * ((m + 1) / 2) + 1))
              (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7
                (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7
                  (pow dX ((m + 1) / 2)) (pow dX ((m + 1) / 2))) dX) := by
            rw [pow_succ]; exact Cyc3.dvd_mul _ _ _ hsq hdX_dvd
          convert h3 using 2; omega
  have hT_pow : ∀ m : ℕ, T ^ m = f ((7 : ℤ_[7]) ^ (k * m)) := fun m ↦ by
    simp only [T, ← map_pow, ← pow_mul]
  have hS7f : f (s7Scale : ℤ_[7]) = (s7Scale : S) := by simp [s7Scale, map_ofNat]
  have hterm : ∀ j ≤ 7,
      Cyc3.Dvd (T ^ 8) (Cyc3.sub
        (Cyc3.smul ((s7Scale : S) * (N_exp.choose j : S) - (C_S j).eval (f ζ) (f r)) (pow dX j))
        (if j = 1 then Cyc3.smul ((s7Scale : S) * f ((N_exp : ℤ_[7]) - α)) dX
          else Cyc3.zero)) := by
    intro j hj
    have hf_diff : (s7Scale : S) * (N_exp.choose j : S) - (C_S j).eval (f ζ) (f r) =
        f ((s7Scale : ℤ_[7]) * (N_exp.choose j : ℤ_[7]) - (C_S j).eval ζ r) := by
      simp [map_sub, map_mul, hS7f, K4Int.map_eval]
    rw [hf_diff]
    have hsub0 : ∀ X : Cyc3 S (-2) 0, Cyc3.sub X Cyc3.zero = X := fun X ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.sub, Cyc3.zero]
    interval_cases j
    · simp only [hb0, map_zero, show ¬ (0 = 1) by omega, ite_false, hsub0]
      have hz : Cyc3.smul (0 : S) (pow dX 0) = Cyc3.zero := by
        refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
          simp [Cyc3.smul, Cyc3.zero, CubicRing.ofBase]
      rw [hz]; exact Cyc3.dvd_zero _
    · simp only [hb1, map_mul, hS7f, ite_true, pow, pow1_seven, Cyc3.sub_self]
      exact Cyc3.dvd_zero _
    · simp only [show ¬ (2 = 1) by omega, ite_false, hsub0]
      have hmul := cyc3_dvd_smul_both (map_dvd f (hb26 2 (by omega) (by omega))) (hpow_dvd 2)
      rw [hT_pow 2, ← map_mul, ← pow_add, show 6 * k + k * 2 = k * 8 by omega, ← hT_pow 8] at hmul
      exact hmul
    · simp only [show ¬ (3 = 1) by omega, ite_false, hsub0]
      have hmul := cyc3_dvd_smul_both (map_dvd f (hb26 3 (by omega) (by omega))) (hpow_dvd 3)
      rw [hT_pow 3, ← map_mul, ← pow_add] at hmul
      exact cyc3_dvd_mono (by rw [hT_pow 8]; exact map_dvd f (pow_dvd_pow _ (by omega))) hmul
    · simp only [show ¬ (4 = 1) by omega, ite_false, hsub0]
      have hmul := cyc3_dvd_smul_both (map_dvd f (hb26 4 (by omega) (by omega))) (hpow_dvd 4)
      rw [hT_pow 4, ← map_mul, ← pow_add] at hmul
      exact cyc3_dvd_mono (by rw [hT_pow 8]; exact map_dvd f (pow_dvd_pow _ (by omega))) hmul
    · simp only [show ¬ (5 = 1) by omega, ite_false, hsub0]
      have hmul := cyc3_dvd_smul_both (map_dvd f (hb26 5 (by omega) (by omega))) (hpow_dvd 5)
      rw [hT_pow 5, ← map_mul, ← pow_add] at hmul
      exact cyc3_dvd_mono (by rw [hT_pow 8]; exact map_dvd f (pow_dvd_pow _ (by omega))) hmul
    · simp only [show ¬ (6 = 1) by omega, ite_false, hsub0]
      have hmul := cyc3_dvd_smul_both (map_dvd f (hb26 6 (by omega) (by omega))) (hpow_dvd 6)
      rw [hT_pow 6, ← map_mul, ← pow_add] at hmul
      exact cyc3_dvd_mono (by rw [hT_pow 8]; exact map_dvd f (pow_dvd_pow _ (by omega))) hmul
    · simp only [show ¬ (7 = 1) by omega, ite_false, hsub0]
      have hmul := cyc3_dvd_smul_both (map_dvd f hb7) (hpow_dvd 7)
      rw [hT_pow 7, ← map_mul, ← pow_add] at hmul
      exact cyc3_dvd_mono (by rw [hT_pow 8]; exact map_dvd f (pow_dvd_pow _ (by omega))) hmul
  let approxN : Cyc3 S (-2) 0 :=
    (List.range 8).foldl
      (fun acc j ↦ Cyc3.add acc (Cyc3.smul (N_exp.choose j : S) (pow dX j))) Cyc3.zero
  let approxInf : Cyc3 S (-2) 0 :=
    (List.range 8).foldl
      (fun acc j ↦ Cyc3.add acc (Cyc3.smul ((C_S j).eval (f ζ) (f r)) (pow dX j))) Cyc3.zero
  have hseries_diff : Cyc3.Dvd (T ^ 8) (Cyc3.sub
      (Cyc3.sub (Cyc3.smul (s7Scale : S) approxN)
        (Cyc3.smul ((s7Scale : S) * f ((N_exp : ℤ_[7]) - α)) dX))
      approxInf) := by
    have hsum := Cyc3.dvd_add
      (Cyc3.dvd_add (Cyc3.dvd_add (hterm 0 (by omega)) (hterm 1 (by omega)))
        (Cyc3.dvd_add (hterm 2 (by omega)) (hterm 3 (by omega))))
      (Cyc3.dvd_add (Cyc3.dvd_add (hterm 4 (by omega)) (hterm 5 (by omega)))
        (Cyc3.dvd_add (hterm 6 (by omega)) (hterm 7 (by omega))))
    convert hsum using 1
    simp only [approxN, approxInf, List.range_succ, List.range_zero, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ite_true, show ¬ (0 = 1) by omega,
      show ¬ (2 = 1) by omega, show ¬ (3 = 1) by omega, show ¬ (4 = 1) by omega,
      show ¬ (5 = 1) by omega, show ¬ (6 = 1) by omega, show ¬ (7 = 1) by omega, ite_false]
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.add, Cyc3.sub, Cyc3.smul, Cyc3.zero, CubicRing.ofBase] <;> ring
  have hbin_pow' : Cyc3.Dvd (T ^ 8) (Cyc3.sub (pow (Cyc3.add Cyc3.one dX) N_exp) approxN) :=
    hbin_pow
  have hps' : Cyc3.Dvd (T ^ 8) (Cyc3.sub (Cyc3.smul ((D : S) ^ 7) approxInf)
      ((CycPoly.powSeries D C_S dXP).eval (f ζ) (f r) x₀ x₁)) := hps
  have h1 := cyc3_dvd_smul_right ((s7Scale : S) * (D : S) ^ 7) hbin_pow'
  have h2 := cyc3_dvd_smul_right ((D : S) ^ 7) hseries_diff
  have hcomb := Cyc3.dvd_add (Cyc3.dvd_add h1 h2) hps'
  convert hcomb using 1
  refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [Cyc3.add, Cyc3.sub, Cyc3.smul, CubicRing.ofBase] <;> ring

private theorem mul_shift_seven [Fact (Nat.Prime 7)] {S : Type*} [CommRing S]
    (f : ℤ_[7] →+* S) (ζ : S) {k : ℕ} {X dZ : Cyc3 S (-2) 0} {δ : ℤ_[7]}
    (hX : Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k)) (Cyc3.sub X Cyc3.one))
    (hdZ : Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k)) dZ)
    (hδ : (7 : ℤ_[7]) ^ (6 * k) ∣ δ) :
    Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k) ^ 8)
      (Cyc3.sub (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X
        (Cyc3.smul (f δ) dZ)) (Cyc3.smul (f δ) dZ)) := by
  have h1L : Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 Cyc3.one
      (Cyc3.smul (f δ) dZ) = Cyc3.smul (f δ) dZ := by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  have hdecomp : Cyc3.sub (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X
        (Cyc3.smul (f δ) dZ)) (Cyc3.smul (f δ) dZ) =
      Cyc3.smul (f δ) (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 (Cyc3.sub X Cyc3.one) dZ) := by
    symm
    rw [← Cyc3.cyc3_mul_smul_right, Cyc3.cyc3_mul_sub_left, h1L]
  rw [hdecomp]
  have h2 : Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k) ^ 2)
      (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 (Cyc3.sub X Cyc3.one) dZ) := by
    rw [pow_two]; exact Cyc3.dvd_mul _ _ _ hX hdZ
  have h3 := cyc3_dvd_smul_both (map_dvd f hδ) h2
  have hT8 : f ((7 : ℤ_[7]) ^ (6 * k)) * f ((7 : ℤ_[7]) ^ k) ^ 2 = f ((7 : ℤ_[7]) ^ k) ^ 8 := by
    simp only [← map_pow, ← map_mul, ← pow_mul, ← pow_add]
    congr 2; omega
  rwa [hT8] at h3

private theorem eval_unpack_smul {S : Type*} [CommRing S] (ζ r x₀ x₁ Dinv : S) (D : ℕ)
    (hDinv : Dinv * (D : S) = 1) (U : Fin 27 → PolySparse) (off : ℕ) (hoff : off + 8 < 27)
    (b : Bool) :
    (CycPoly.unpack D U off hoff b).eval ζ r x₀ x₁ =
      Cyc3.smul (D : S)
        (unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0)
          (fun i ↦ Dinv * PolySparse.eval ζ r x₀ x₁ (U i)) off hoff b) := by
  rw [CycPoly.eval_unpack]
  have hDmul : ∀ i : Fin 27, (D : S) * (Dinv * PolySparse.eval ζ r x₀ x₁ (U i)) =
      PolySparse.eval ζ r x₀ x₁ (U i) := fun i ↦ by
    rw [← mul_assoc, mul_comm (D : S), hDinv, one_mul]
  cases b <;> refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [unpackCyc3, Cyc3.smul, CubicRing.ofBase, mul_add, hDmul]

private theorem unpack_dvd_of_all {S : Type*} [CommRing S] {T : S} {v : Fin 27 → S}
    (hv : ∀ i : Fin 27, T ∣ v i) (off : ℕ) (hoff : off + 8 < 27) :
    Cyc3.Dvd T (unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v off hoff false) :=
  ⟨⟨by simpa [unpackCyc3] using hv ⟨off, by omega⟩, hv _, hv _⟩,
   ⟨hv _, hv _, hv _⟩, ⟨hv _, hv _, hv _⟩⟩

private theorem unpack_true_eq_add_one {S : Type*} [CommRing S] (v : Fin 27 → S)
    (off : ℕ) (hoff : off + 8 < 27) :
    unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v off hoff true =
      Cyc3.add Cyc3.one (unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v off hoff false) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [unpackCyc3, Cyc3.add, Cyc3.one, add_comm]

private theorem fin9_sub_smul {S : Type*} [CommRing S] (a : S) (A B : Cyc3 S (-2) 0)
    (idx : Fin 9) :
    cyc3ToFin9 (Cyc3.sub (Cyc3.smul a A) B) idx = a * cyc3ToFin9 A idx - cyc3ToFin9 B idx := by
  fin_cases idx <;> simp [cyc3ToFin9, Cyc3.sub, Cyc3.smul, CubicRing.ofBase]

private theorem fin9_add_smul {S : Type*} [CommRing S] (a : S) (A B : Cyc3 S (-2) 0)
    (idx : Fin 9) :
    cyc3ToFin9 (Cyc3.add A (Cyc3.smul a B)) idx = cyc3ToFin9 A idx + a * cyc3ToFin9 B idx := by
  fin_cases idx <;> simp [cyc3ToFin9, Cyc3.add, Cyc3.smul, CubicRing.ofBase]

private theorem fin9_unpack_drop0 {S : Type*} [CommRing S] (v : Fin 27 → S)
    (off : ℕ) (hoff : off + 8 < 27) (j : Fin 8) :
    cyc3ToFin9 (unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v off hoff false)
      (dropFin9 ⟨0, by omega⟩ j) = v ⟨off + j.1 + 1, by omega⟩ := by
  fin_cases j <;> rfl

private theorem mul_sub_one_dvd {S : Type*} [CommRing S] {ζ T : S} {v : Fin 27 → S}
    (hv : ∀ i : Fin 27, T ∣ v i) :
    let y := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 0 (by omega) true
    let h := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 18 (by omega) true
    Cyc3.Dvd T (Cyc3.sub (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 y h)
      Cyc3.one) := by
  intro y h
  let dy := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 0 (by omega) false
  let dh := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 18 (by omega) false
  have h1L : ∀ Z : Cyc3 S (-2) 0,
      Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 Cyc3.one Z = Z := fun Z ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  have h1R : ∀ Z : Cyc3 S (-2) 0,
      Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 Z Cyc3.one = Z := fun Z ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  have hdecomp : Cyc3.sub (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 y h)
      Cyc3.one = Cyc3.add (Cyc3.add dy dh) (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 dy dh) := by
    change Cyc3.sub (Cyc3.mul _ _ _ (unpackCyc3 v 0 _ true) (unpackCyc3 v 18 _ true)) Cyc3.one = _
    rw [unpack_true_eq_add_one v 0 (by omega), unpack_true_eq_add_one v 18 (by omega),
      Cyc3.cyc3_mul_add_left, Cyc3.cyc3_mul_add_right, Cyc3.cyc3_mul_add_right, h1L, h1L, h1R]
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub, dy, dh] <;> ring
  rw [hdecomp]
  exact Cyc3.dvd_add (Cyc3.dvd_add (unpack_dvd_of_all hv 0 (by omega))
    (unpack_dvd_of_all hv 18 (by omega)))
    (Cyc3.dvd_mul_left _ _ _ _ (unpack_dvd_of_all hv 18 (by omega)))

/-- Standard `p = 7` `Poly27Params` over any commutative ring `S` receiving `ζ : S`. -/
def sevenPoly27Params {S : Type*} [CommRing S] (ζ : S) (L M : ℕ) : Poly27Params S (-2) 0 where
  π := 7
  σw := ⟨0, ζ, 0⟩
  σw2 := ⟨0, 0, ζ ^ 2⟩
  cw₁ := CubicRing.ofBase (ζ ^ 2)
  cw₂ := CubicRing.ofBase ζ
  L := L
  M := M
  m₁ := 1
  m₂ := 2
  n₁ := 1
  n₂ := 2
  dropIdx := ⟨0, by omega⟩

private theorem poly27Eval_at_U_E1Det {S : Type*} [CommRing S]
    {ζ r x₀ x₁ T Dinv : S} {D : ℕ}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hD_unit : IsUnit (D : S)) (hDinv : Dinv * (D : S) = 1)
    (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁)
    {U : Fin 27 → PolySparse} (hE1_det : checkPoly27E1Det D U = true) (L M : ℕ) :
    let v : Fin 27 → S := fun i ↦ Dinv * PolySparse.eval ζ r x₀ x₁ (U i)
    (∀ i : Fin 27, T ∣ v i) ∧
    (∀ i : Fin 27, i.1 < 8 ∨ 24 ≤ i.1 → T ^ 8 ∣ poly27Eval (sevenPoly27Params ζ L M) v i) := by
  intro v
  simp only [checkPoly27E1Det, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at hE1_det
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnoC, hE1_1⟩, hE1_2⟩, hE1_3⟩, hE1_4⟩, hE1_5⟩, hE1_6⟩, hE1_7⟩, hE1_8⟩,
    hd1_z⟩, hd2_z⟩, hd3_z⟩ := hE1_det
  have hv_dvd : ∀ i : Fin 27, T ∣ v i := fun i ↦
    dvd_mul_of_dvd_right (PolySparse.dvd_eval_of_noConst ζ r x₀ x₁ (hnoC i) hx₀ hx₁) _
  let yP := CycPoly.unpack D U 0 (by omega) true
  let gP := CycPoly.unpack D U 9 (by omega) true
  let hP := CycPoly.unpack D U 18 (by omega) true
  let y := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 0 (by omega) true
  let g := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 9 (by omega) true
  let h := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 18 (by omega) true
  have hyP : yP.eval ζ r x₀ x₁ = Cyc3.smul (D : S) y :=
    eval_unpack_smul ζ r x₀ x₁ Dinv D hDinv U 0 (by omega) true
  have hgP : gP.eval ζ r x₀ x₁ = Cyc3.smul (D : S) g :=
    eval_unpack_smul ζ r x₀ x₁ Dinv D hDinv U 9 (by omega) true
  have hhP : hP.eval ζ r x₀ x₁ = Cyc3.smul (D : S) h :=
    eval_unpack_smul ζ r x₀ x₁ Dinv D hDinv U 18 (by omega) true
  have hxP := CycPoly.eval_mul ζ r x₀ x₁ hζ hr hx₀ hx₁ yP hP
  rw [hyP, hhP, smul_mul_seven, ← pow_two] at hxP
  let E₁ := Cyc3.sub (Cyc3.tau1 (CubicRing.ofBase (ζ ^ 2)) (CubicRing.ofBase ζ)
    (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7
      (Cyc3.mul ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 y (Cyc3.binPow ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 h 1))
      (Cyc3.binPow ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 g 1))) y
  let E₁P := CycPoly.sub (CycPoly.t1 (CycPoly.mul (CycPoly.mul yP hP) gP))
    (CycPoly.scaleZ ((D : ℤ) ^ 2) yP)
  have hE1_dvd : Cyc3.Dvd (T ^ 8)
      (Cyc3.sub (Cyc3.smul ((D : S) ^ 3) E₁) (E₁P.eval ζ r x₀ x₁)) := by
    have hxg := mul_approx_seven hζ hr hx₀ hx₁ hxP
      (by rw [hgP, Cyc3.sub_self]; exact Cyc3.dvd_zero _)
    rw [smul_mul_seven, ← pow_succ] at hxg
    have ht1g := Cyc3.dvd_tau1 (CubicRing.ofBase (ζ ^ 2)) (CubicRing.ofBase ζ) hxg
    convert ht1g using 1
    simp only [E₁, E₁P, pow1_seven, CycPoly.eval_sub, CycPoly.eval_t1 ζ r x₀ x₁ hζ hr,
      CycPoly.eval_scaleZ, hyP]
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.tau1, Cyc3.sub, Cyc3.smul, CubicRing.ofBase] <;> ring
  have hdet_dvd : ∀ (XP : CycPoly) (X : Cyc3 S (-2) 0),
      XP.eval ζ r x₀ x₁ = Cyc3.smul (D : S) X →
      (PolySparse.psub (CycPoly.det0 XP)
        (PolySparse.pconst (K4Int.ofInt ((D : ℤ) ^ 3)))).isZero = true →
      T ^ 8 ∣ (Cyc3.det0 (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 X - 1) := by
    intro XP X hXP hz
    have hzero := PolySparse.eval_eq_zero_of_isZero ζ r x₀ x₁ hz
    rw [PolySparse.eval_psub, PolySparse.eval_pconst, K4Int.eval_ofInt] at hzero
    have hdetP : PolySparse.eval ζ r x₀ x₁ (CycPoly.det0 XP) = (D : S) ^ 3 := by
      simpa using sub_eq_zero.mp hzero
    have hd := CycPoly.eval_det0 ζ r x₀ x₁ hζ hr hx₀ hx₁ XP
    rw [hXP, hdetP] at hd
    have hdet_smul : Cyc3.det0 (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7
        (Cyc3.smul (D : S) X) =
        (D : S) ^ 3 * Cyc3.det0 ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X := by
      have hc : Cyc3.detCubic (⟨0, ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7
          (Cyc3.smul (D : S) X) =
          CubicRing.ofBase ((D : S) ^ 3) * Cyc3.detCubic ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X := by
        simp only [Cyc3.detCubic, Cyc3.smul, Cyc3.applySig_smul]
        have h3 : CubicRing.ofBase (c₀ := (-2 : S)) (c₁ := 0) ((D : S) ^ 3) =
            CubicRing.ofBase (D : S) ^ 3 := by
          refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, pow_succ]
        rw [h3]; ring
      simpa [Cyc3.det0, CubicRing.ofBase] using congrArg CubicRing.a₀ hc
    rw [hdet_smul, show (D : S) ^ 3 * Cyc3.det0 ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X - (D : S) ^ 3 =
      (D : S) ^ 3 * (Cyc3.det0 ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ 7 X - 1) by ring] at hd
    exact cancel_unit_dvd (hD_unit.pow 3) hd
  refine ⟨hv_dvd, fun i hi ↦ ?_⟩
  simp only [poly27Eval, sevenPoly27Params, pack27]
  split_ifs with h1 h2 h3 h24 h25
  · have hd := fin9_dvd_of_cyc3 hE1_dvd (dropFin9 ⟨0, by omega⟩ ⟨i.1, h1⟩)
    rw [fin9_sub_smul] at hd
    have hz : ∀ j : Fin 8,
        cyc3ToFin9 (E₁P.eval ζ r x₀ x₁) (dropFin9 ⟨0, by omega⟩ j) = 0 := by
      intro j; fin_cases j
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_1
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_2
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_3
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_4
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_5
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_6
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_7
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE1_8
    rw [hz ⟨i.1, h1⟩, sub_zero] at hd
    exact cancel_unit_dvd (hD_unit.pow 3) hd
  · omega
  · omega
  · exact hdet_dvd yP y hyP hd1_z
  · exact hdet_dvd gP g hgP hd2_z
  · exact hdet_dvd hP h hhP hd3_z

private theorem poly27Eval_at_U_E2 [Fact (Nat.Prime 7)] {S : Type*} [CommRing S]
    (f : ℤ_[7] →+* S) {ζ r L_inf : ℤ_[7]}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {D : ℕ} (hD_unit : IsUnit (D : ℤ_[7])) (hS7_unit : IsUnit (s7Scale : ℤ_[7]))
    {U : Fin 27 → PolySparse} {cLS : ℕ → K4Int}
    (hE2 : checkPoly27E2 D cLS U = true)
    (hCL_fact : ∀ j ≤ 7, (j.factorial : ℤ_[7]) * (cLS j).eval ζ r =
      (s7Scale : ℤ_[7]) * ∏ i ∈ Finset.range j, (L_inf - (i : ℤ_[7])))
    {k L M : ℕ} (hk : 2 ≤ k)
    (hL_close : (7 : ℤ_[7]) ^ (6 * k) ∣ ((L : ℤ_[7]) - L_inf))
    {x₀ x₁ : S} (hx₀ : f ((7 : ℤ_[7]) ^ k) ∣ x₀) (hx₁ : f ((7 : ℤ_[7]) ^ k) ∣ x₁)
    (hv_dvd : ∀ i : Fin 27, f ((7 : ℤ_[7]) ^ k) ∣
      f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * PolySparse.eval (f ζ) (f r) x₀ x₁ (U i)) :
    let v : Fin 27 → S :=
      fun i ↦ f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * PolySparse.eval (f ζ) (f r) x₀ x₁ (U i)
    ∀ i : Fin 27, (h8 : 8 ≤ i.1) → (h16 : i.1 < 16) →
      f ((7 : ℤ_[7]) ^ k) ^ 8 ∣
        (poly27Eval (sevenPoly27Params (f ζ) L M) v i +
          f ((L : ℤ_[7]) - L_inf) * v ⟨i.1 + 2, by omega⟩) := by
  intro v i h8 h16
  have hζS : f ζ ^ 2 + f ζ + 1 = 0 := by have := congrArg f hζ; simpa using this
  have hrS : f r ^ 2 + 4 + 11 * f ζ = 0 := by have := congrArg f hr; simpa [map_ofNat] using this
  have hDinv_mul : f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * (D : S) = 1 := by
    rw [← map_natCast f D, ← map_mul]
    simp
  have hD_unitS : IsUnit (D : S) := by simpa using hD_unit.map f
  have hS7_unitS : IsUnit (s7Scale : S) := by simpa using hS7_unit.map f
  let yP := CycPoly.unpack D U 0 (by omega) true
  let hP := CycPoly.unpack D U 18 (by omega) true
  let dgP := CycPoly.unpack D U 9 (by omega) false
  let y := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 0 (by omega) true
  let g := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 9 (by omega) true
  let h := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 18 (by omega) true
  let dg := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 9 (by omega) false
  have hyP : yP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) y :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 0 (by omega) true
  have hhP : hP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) h :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 18 (by omega) true
  have hdgP : dgP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) dg :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 9 (by omega) false
  have hxP := CycPoly.eval_mul (f ζ) (f r) x₀ x₁ hζS hrS hx₀ hx₁ yP hP
  rw [hyP, hhP, smul_mul_seven, ← pow_two] at hxP
  have hh2 := CycPoly.eval_mul (f ζ) (f r) x₀ x₁ hζS hrS hx₀ hx₁ hP hP
  rw [hhP, smul_mul_seven, ← pow_two] at hh2
  have hyh2 := mul_approx_seven hζS hrS hx₀ hx₁
    (by rw [hyP, Cyc3.sub_self]; exact Cyc3.dvd_zero _) hh2
  rw [smul_mul_seven] at hyh2
  have hlhs := cyc3_dvd_smul_right ((s7Scale : S) * (D : S) ^ 6)
    (Cyc3.dvd_tau2 (⟨0, f ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, f ζ ^ 2⟩ hyh2)
  have hdg_dvd : Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k)) dg := unpack_dvd_of_all hv_dvd 9 (by omega)
  have hgL_ps := pow_series_diff_approx f hζ hr hk hL_close hCL_fact hx₀ hx₁ dgP dg hdgP hdg_dvd
  rw [← unpack_true_eq_add_one v 9 (by omega)] at hgL_ps
  have hxgL := mul_approx_seven hζS hrS hx₀ hx₁ hxP hgL_ps
  rw [smul_mul_seven] at hxgL
  have hshift := cyc3_dvd_smul_right ((s7Scale : S) * (D : S) ^ 9)
    (mul_shift_seven f (f ζ) (mul_sub_one_dvd (ζ := f ζ) hv_dvd) hdg_dvd hL_close)
  let E₂ := Cyc3.sub
    (Cyc3.tau2 (⟨0, f ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, f ζ ^ 2⟩
      (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 y (Cyc3.binPow ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 h 2)))
    (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7
      (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 y (Cyc3.binPow ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 h 1))
      (Cyc3.binPow ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 g L))
  let E₂P := CycPoly.sub
    (CycPoly.scaleZ (s7Scale * (D : ℤ) ^ 6) (CycPoly.t2 (CycPoly.mul yP (CycPoly.mul hP hP))))
    (CycPoly.mul (CycPoly.mul yP hP) (CycPoly.powSeries D cLS dgP))
  have hE2_dvd : Cyc3.Dvd (f ((7 : ℤ_[7]) ^ k) ^ 8) (Cyc3.sub
      (Cyc3.smul ((s7Scale : S) * (D : S) ^ 9)
        (Cyc3.add E₂ (Cyc3.smul (f ((L : ℤ_[7]) - L_inf)) dg)))
      (E₂P.eval (f ζ) (f r) x₀ x₁)) := by
    have hcomb := Cyc3.dvd_sub hlhs (Cyc3.dvd_add hshift hxgL)
    convert hcomb using 1
    simp only [E₂, E₂P, pow1_seven, pow2_seven, CycPoly.eval_sub, CycPoly.eval_scaleZ,
      CycPoly.eval_t2 (f ζ) (f r) x₀ x₁ hζS hrS, Cyc3.cyc3_mul_sub_right]
    refine Cyc3.ext ?_ ?_ ?_ <;> (
      simp only [g, Cyc3.tau2, Cyc3.add, Cyc3.sub, Cyc3.smul, Cyc3.applySig_sub,
        Cyc3.applySig_smul]
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase] <;> ring)
  simp only [checkPoly27E2, Bool.and_eq_true] at hE2
  obtain ⟨⟨⟨⟨⟨⟨⟨hE2_1, hE2_2⟩, hE2_3⟩, hE2_4⟩, hE2_5⟩, hE2_6⟩, hE2_7⟩, hE2_8⟩ := hE2
  simp only [poly27Eval, sevenPoly27Params, pack27]
  split_ifs with h1
  · omega
  · have hd := fin9_dvd_of_cyc3 hE2_dvd (dropFin9 ⟨0, by omega⟩ ⟨i.1 - 8, by omega⟩)
    rw [fin9_sub_smul, fin9_add_smul] at hd
    have hz : ∀ j : Fin 8,
        cyc3ToFin9 (E₂P.eval (f ζ) (f r) x₀ x₁) (dropFin9 ⟨0, by omega⟩ j) = 0 := by
      intro j; fin_cases j
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_1
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_2
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_3
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_4
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_5
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_6
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_7
      · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE2_8
    have hdg_c : cyc3ToFin9 dg (dropFin9 ⟨0, by omega⟩ ⟨i.1 - 8, by omega⟩) =
        v ⟨i.1 + 2, by omega⟩ := by
      rw [fin9_unpack_drop0 v 9 (by omega) ⟨i.1 - 8, by omega⟩]
      congr 1; ext; dsimp; omega
    rw [hz ⟨i.1 - 8, by omega⟩, sub_zero, hdg_c] at hd
    exact cancel_unit_dvd (hS7_unitS.mul (hD_unitS.pow 9)) hd

private theorem poly27Eval_at_U_E3 [Fact (Nat.Prime 7)] {S : Type*} [CommRing S]
    (f : ℤ_[7] →+* S) {ζ r M_inf : ℤ_[7]}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {D : ℕ} (hD_unit : IsUnit (D : ℤ_[7])) (hS7_unit : IsUnit (s7Scale : ℤ_[7]))
    {U : Fin 27 → PolySparse} {cMS : ℕ → K4Int} {c1616 c1643 c1834 c1861 : K4Int}
    (hE3 : checkPoly27E3 D cMS U c1616 c1643 c1834 c1861 = true)
    (hCM_fact : ∀ j ≤ 7, (j.factorial : ℤ_[7]) * (cMS j).eval ζ r =
      (s7Scale : ℤ_[7]) * ∏ i ∈ Finset.range j, (M_inf - (i : ℤ_[7])))
    {k L M : ℕ} (hk : 2 ≤ k)
    (hM_close : (7 : ℤ_[7]) ^ (6 * k) ∣ ((M : ℤ_[7]) - M_inf))
    {x₀ x₁ : S} (hx₀ : f ((7 : ℤ_[7]) ^ k) ∣ x₀) (hx₁ : f ((7 : ℤ_[7]) ^ k) ∣ x₁)
    (hv_dvd : ∀ i : Fin 27, f ((7 : ℤ_[7]) ^ k) ∣
      f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * PolySparse.eval (f ζ) (f r) x₀ x₁ (U i)) :
    let T : S := f ((7 : ℤ_[7]) ^ k)
    let v : Fin 27 → S :=
      fun i ↦ f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * PolySparse.eval (f ζ) (f r) x₀ x₁ (U i)
    let P := sevenPoly27Params (f ζ) L M
    (∀ i : Fin 27, (h16 : 16 ≤ i.1) → (h24 : i.1 < 24) → i.1 ≠ 16 → i.1 ≠ 18 →
      T ^ 8 ∣ (poly27Eval P v i + f ((M : ℤ_[7]) - M_inf) * v ⟨i.1 + 3, by omega⟩)) ∧
    (T ^ 8 ∣ ((s7Scale : S) * poly27Eval P v ⟨16, by omega⟩ -
      (144 * f (c1616.eval ζ r) * x₀ * x₁ ^ 6 + 144 * f (c1643.eval ζ r) * x₀ ^ 4 * x₁ ^ 3 -
        (s7Scale : S) * f ((M : ℤ_[7]) - M_inf) * v ⟨19, by omega⟩))) ∧
    (T ^ 8 ∣ ((s7Scale : S) * poly27Eval P v ⟨18, by omega⟩ -
      (192 * f (c1834.eval ζ r) * x₀ ^ 3 * x₁ ^ 4 + 576 * f (c1861.eval ζ r) * x₀ ^ 6 * x₁ -
        (s7Scale : S) * f ((M : ℤ_[7]) - M_inf) * v ⟨21, by omega⟩))) := by
  intro T v P
  have hζS : f ζ ^ 2 + f ζ + 1 = 0 := by have := congrArg f hζ; simpa using this
  have hrS : f r ^ 2 + 4 + 11 * f ζ = 0 := by have := congrArg f hr; simpa [map_ofNat] using this
  have hDinv_mul : f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * (D : S) = 1 := by
    rw [← map_natCast f D, ← map_mul]
    simp
  have hD_unitS : IsUnit (D : S) := by simpa using hD_unit.map f
  have hS7_unitS : IsUnit (s7Scale : S) := by simpa using hS7_unit.map f
  let yP := CycPoly.unpack D U 0 (by omega) true
  let gP := CycPoly.unpack D U 9 (by omega) true
  let hP := CycPoly.unpack D U 18 (by omega) true
  let dhP := CycPoly.unpack D U 18 (by omega) false
  let y := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 0 (by omega) true
  let g := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 9 (by omega) true
  let h := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 18 (by omega) true
  let dh := unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 18 (by omega) false
  have hyP : yP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) y :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 0 (by omega) true
  have hgP : gP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) g :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 9 (by omega) true
  have hhP : hP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) h :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 18 (by omega) true
  have hdhP : dhP.eval (f ζ) (f r) x₀ x₁ = Cyc3.smul (D : S) dh :=
    eval_unpack_smul (f ζ) (f r) x₀ x₁ _ D hDinv_mul U 18 (by omega) false
  have hxP := CycPoly.eval_mul (f ζ) (f r) x₀ x₁ hζS hrS hx₀ hx₁ yP hP
  rw [hyP, hhP, smul_mul_seven, ← pow_two] at hxP
  have hg2 := CycPoly.eval_mul (f ζ) (f r) x₀ x₁ hζS hrS hx₀ hx₁ gP gP
  rw [hgP, smul_mul_seven, ← pow_two] at hg2
  have hxg2 := mul_approx_seven hζS hrS hx₀ hx₁ hxP hg2
  rw [smul_mul_seven] at hxg2
  have hlhs := cyc3_dvd_smul_right ((s7Scale : S) * (D : S) ^ 4)
    (Cyc3.dvd_tau1 (CubicRing.ofBase (f ζ ^ 2)) (CubicRing.ofBase (f ζ))
      (Cyc3.dvd_tau2 (⟨0, f ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, f ζ ^ 2⟩ hxg2))
  have hdh_dvd : Cyc3.Dvd T dh := unpack_dvd_of_all hv_dvd 18 (by omega)
  have hhM_ps := pow_series_diff_approx f hζ hr hk hM_close hCM_fact hx₀ hx₁ dhP dh hdhP hdh_dvd
  rw [← unpack_true_eq_add_one v 18 (by omega)] at hhM_ps
  have hyhM := mul_approx_seven hζS hrS hx₀ hx₁
    (by rw [hyP, Cyc3.sub_self]; exact Cyc3.dvd_zero _) hhM_ps
  rw [smul_mul_seven] at hyhM
  have hy_sub1 : Cyc3.Dvd T (Cyc3.sub y Cyc3.one) := by
    have : Cyc3.sub y Cyc3.one = unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) v 0 (by omega) false := by
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [y, unpackCyc3, Cyc3.sub, Cyc3.one]
    rw [this]; exact unpack_dvd_of_all hv_dvd 0 (by omega)
  have hshift := cyc3_dvd_smul_right ((s7Scale : S) * (D : S) ^ 8)
    (mul_shift_seven f (f ζ) hy_sub1 hdh_dvd hM_close)
  let E₃ := Cyc3.sub
    (Cyc3.tau1 (CubicRing.ofBase (f ζ ^ 2)) (CubicRing.ofBase (f ζ))
      (Cyc3.tau2 (⟨0, f ζ, 0⟩ : CubicRing S (-2) 0) ⟨0, 0, f ζ ^ 2⟩
        (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7
          (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 y (Cyc3.binPow ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 h 1))
          (Cyc3.binPow ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 g 2))))
    (Cyc3.mul ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 y (Cyc3.binPow ⟨0, f ζ, 0⟩ ⟨0, 0, f ζ ^ 2⟩ 7 h M))
  let E₃P := CycPoly.sub
    (CycPoly.scaleZ (s7Scale * (D : ℤ) ^ 4)
      (CycPoly.t1 (CycPoly.t2 (CycPoly.mul (CycPoly.mul yP hP) (CycPoly.mul gP gP)))))
    (CycPoly.mul yP (CycPoly.powSeries D cMS dhP))
  have hE3_dvd : Cyc3.Dvd (T ^ 8) (Cyc3.sub
      (Cyc3.smul ((s7Scale : S) * (D : S) ^ 8)
        (Cyc3.add E₃ (Cyc3.smul (f ((M : ℤ_[7]) - M_inf)) dh)))
      (E₃P.eval (f ζ) (f r) x₀ x₁)) := by
    have hcomb := Cyc3.dvd_sub hlhs (Cyc3.dvd_add hshift hyhM)
    convert hcomb using 1
    simp only [E₃, E₃P, pow1_seven, pow2_seven, CycPoly.eval_sub, CycPoly.eval_scaleZ,
      CycPoly.eval_t1 (f ζ) (f r) x₀ x₁ hζS hrS, CycPoly.eval_t2 (f ζ) (f r) x₀ x₁ hζS hrS,
      Cyc3.cyc3_mul_sub_right]
    refine Cyc3.ext ?_ ?_ ?_ <;> (
      simp only [h, Cyc3.tau1, Cyc3.tau2, Cyc3.add, Cyc3.sub, Cyc3.smul,
        Cyc3.applySig_sub, Cyc3.applySig_smul]
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase] <;> ring)
  simp only [checkPoly27E3, Bool.and_eq_true] at hE3
  obtain ⟨⟨⟨⟨⟨⟨⟨hE3_1, hE3_2⟩, hE3_3⟩, hE3_4⟩, hE3_5⟩, hE3_6⟩, hE3_7⟩, hE3_8⟩ := hE3
  refine ⟨?_, ?_, ?_⟩
  · intro i h16 h24 hne16 hne18
    simp only [poly27Eval, P, sevenPoly27Params, pack27]
    split_ifs with h1 h2
    · omega
    · omega
    · have hd := fin9_dvd_of_cyc3 hE3_dvd (dropFin9 ⟨0, by omega⟩ ⟨i.1 - 16, by omega⟩)
      rw [fin9_sub_smul, fin9_add_smul] at hd
      have hz : ∀ j : Fin 8, j.1 ≠ 0 → j.1 ≠ 2 →
          cyc3ToFin9 (E₃P.eval (f ζ) (f r) x₀ x₁) (dropFin9 ⟨0, by omega⟩ j) = 0 := by
        intro j hj0 hj2; fin_cases j
        · exact absurd rfl hj0
        · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE3_2
        · exact absurd rfl hj2
        · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE3_4
        · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE3_5
        · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE3_6
        · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE3_7
        · exact PolySparse.eval_eq_zero_of_isZero _ _ _ _ hE3_8
      have hdh_c : cyc3ToFin9 dh (dropFin9 ⟨0, by omega⟩ ⟨i.1 - 16, by omega⟩) =
          v ⟨i.1 + 3, by omega⟩ := by
        rw [fin9_unpack_drop0 v 18 (by omega) ⟨i.1 - 16, by omega⟩]
        congr 1; ext; dsimp; omega
      rw [hz ⟨i.1 - 16, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_zero, hdh_c] at hd
      exact cancel_unit_dvd (hS7_unitS.mul (hD_unitS.pow 8)) hd
  · have hd := fin9_dvd_of_cyc3 hE3_dvd ⟨1, by omega⟩
    rw [fin9_sub_smul, fin9_add_smul] at hd
    have h16_eq := PolySparse.eval_eq_zero_of_isZero (f ζ) (f r) x₀ x₁ hE3_1
    rw [PolySparse.eval_psub] at h16_eq
    have hE3_16 : cyc3ToFin9 (E₃P.eval (f ζ) (f r) x₀ x₁) ⟨1, by omega⟩ =
        (D : S) ^ 8 * (144 * f (c1616.eval ζ r) * x₀ * x₁ ^ 6 +
          144 * f (c1643.eval ζ r) * x₀ ^ 4 * x₁ ^ 3) := by
      change PolySparse.eval (f ζ) (f r) x₀ x₁ E₃P.a.a₁ = _
      rw [sub_eq_zero.mp h16_eq]
      simp only [PolySparse.eval, K4Int.eval_scaleZ, K4Int.map_eval, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, Int.cast_natCast, add_zero, pow_one]
      ring
    have hpoly16 : poly27Eval P v ⟨16, by omega⟩ = cyc3ToFin9 E₃ ⟨1, by omega⟩ := rfl
    have hdh1 : cyc3ToFin9 dh ⟨1, by omega⟩ = v ⟨19, by omega⟩ := rfl
    rw [hE3_16, ← hpoly16, hdh1] at hd
    have hfact :
        (s7Scale : S) * (D : S) ^ 8 * (poly27Eval P v ⟨16, by omega⟩ +
            f ((M : ℤ_[7]) - M_inf) * v ⟨19, by omega⟩) -
          (D : S) ^ 8 * (144 * f (c1616.eval ζ r) * x₀ * x₁ ^ 6 +
            144 * f (c1643.eval ζ r) * x₀ ^ 4 * x₁ ^ 3) =
        (D : S) ^ 8 * ((s7Scale : S) * poly27Eval P v ⟨16, by omega⟩ -
          (144 * f (c1616.eval ζ r) * x₀ * x₁ ^ 6 + 144 * f (c1643.eval ζ r) * x₀ ^ 4 * x₁ ^ 3 -
            (s7Scale : S) * f ((M : ℤ_[7]) - M_inf) * v ⟨19, by omega⟩)) := by ring
    rw [hfact] at hd
    exact cancel_unit_dvd (hD_unitS.pow 8) hd
  · have hd := fin9_dvd_of_cyc3 hE3_dvd ⟨3, by omega⟩
    rw [fin9_sub_smul, fin9_add_smul] at hd
    have h18_eq := PolySparse.eval_eq_zero_of_isZero (f ζ) (f r) x₀ x₁ hE3_3
    rw [PolySparse.eval_psub] at h18_eq
    have hE3_18 : cyc3ToFin9 (E₃P.eval (f ζ) (f r) x₀ x₁) ⟨3, by omega⟩ =
        (D : S) ^ 8 * (192 * f (c1834.eval ζ r) * x₀ ^ 3 * x₁ ^ 4 +
          576 * f (c1861.eval ζ r) * x₀ ^ 6 * x₁) := by
      change PolySparse.eval (f ζ) (f r) x₀ x₁ E₃P.b.a₀ = _
      rw [sub_eq_zero.mp h18_eq]
      simp only [PolySparse.eval, K4Int.eval_scaleZ, K4Int.map_eval, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, Int.cast_natCast, add_zero, pow_one]
      ring
    have hpoly18 : poly27Eval P v ⟨18, by omega⟩ = cyc3ToFin9 E₃ ⟨3, by omega⟩ := rfl
    have hdh3 : cyc3ToFin9 dh ⟨3, by omega⟩ = v ⟨21, by omega⟩ := rfl
    rw [hE3_18, ← hpoly18, hdh3] at hd
    have hfact :
        (s7Scale : S) * (D : S) ^ 8 * (poly27Eval P v ⟨18, by omega⟩ +
            f ((M : ℤ_[7]) - M_inf) * v ⟨21, by omega⟩) -
          (D : S) ^ 8 * (192 * f (c1834.eval ζ r) * x₀ ^ 3 * x₁ ^ 4 +
            576 * f (c1861.eval ζ r) * x₀ ^ 6 * x₁) =
        (D : S) ^ 8 * ((s7Scale : S) * poly27Eval P v ⟨18, by omega⟩ -
          (192 * f (c1834.eval ζ r) * x₀ ^ 3 * x₁ ^ 4 + 576 * f (c1861.eval ζ r) * x₀ ^ 6 * x₁ -
            (s7Scale : S) * f ((M : ℤ_[7]) - M_inf) * v ⟨21, by omega⟩)) := by ring
    rw [hfact] at hd
    exact cancel_unit_dvd (hD_unitS.pow 8) hd

/-- Master polymorphic `O(T^8)` residual theorem for `poly27Eval` at `v = D⁻¹ • U(x₀, x₁)` over
any commutative ring `S` receiving a ring homomorphism `f : ℤ_[7] →+* S`. -/
theorem poly27Eval_at_U_approx [Fact (Nat.Prime 7)] {S : Type*} [CommRing S]
    (f : ℤ_[7] →+* S)
    {ζ r L_inf M_inf : ℤ_[7]}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hL_inf : 2 * L_inf = 1 - 3 * ζ + r) (hM_inf : 2 * M_inf = 1 - 3 * ζ - r)
    {D : ℕ} (hD_unit : IsUnit (D : ℤ_[7])) (hS7_unit : IsUnit (s7Scale : ℤ_[7]))
    {U : Fin 27 → PolySparse} {cLS cMS : ℕ → K4Int} {c1616 c1643 c1834 c1861 : K4Int}
    (hE1_det : checkPoly27E1Det D U = true)
    (hE2 : checkPoly27E2 D cLS U = true)
    (hE3 : checkPoly27E3 D cMS U c1616 c1643 c1834 c1861 = true)
    (hBinom : checkBinomK4 cLS cMS = true)
    {k L M : ℕ} (hk : 2 ≤ k)
    (hL_close : (7 : ℤ_[7]) ^ (6 * k) ∣ ((L : ℤ_[7]) - L_inf))
    (hM_close : (7 : ℤ_[7]) ^ (6 * k) ∣ ((M : ℤ_[7]) - M_inf))
    {x₀ x₁ : S} (hx₀ : f ((7 : ℤ_[7]) ^ k) ∣ x₀) (hx₁ : f ((7 : ℤ_[7]) ^ k) ∣ x₁) :
    let T : S := f ((7 : ℤ_[7]) ^ k)
    let Dinv : ℤ_[7] := ↑(hD_unit.unit⁻¹)
    let v : Fin 27 → S := fun i ↦ f Dinv * PolySparse.eval (f ζ) (f r) x₀ x₁ (U i)
    let P := sevenPoly27Params (f ζ) L M
    (∀ i : Fin 27, T ∣ v i) ∧
    (∀ i : Fin 27, i.1 < 8 ∨ 24 ≤ i.1 → T ^ 8 ∣ poly27Eval P v i) ∧
    (∀ i : Fin 27, (h8 : 8 ≤ i.1) → (h16 : i.1 < 16) →
      T ^ 8 ∣ (poly27Eval P v i + f ((L : ℤ_[7]) - L_inf) * v ⟨i.1 + 2, by omega⟩)) ∧
    (∀ i : Fin 27, (h16 : 16 ≤ i.1) → (h24 : i.1 < 24) → i.1 ≠ 16 → i.1 ≠ 18 →
      T ^ 8 ∣ (poly27Eval P v i + f ((M : ℤ_[7]) - M_inf) * v ⟨i.1 + 3, by omega⟩)) ∧
    (T ^ 8 ∣ ((s7Scale : S) * poly27Eval P v ⟨16, by omega⟩ -
      (144 * f (c1616.eval ζ r) * x₀ * x₁ ^ 6 + 144 * f (c1643.eval ζ r) * x₀ ^ 4 * x₁ ^ 3 -
        (s7Scale : S) * f ((M : ℤ_[7]) - M_inf) * v ⟨19, by omega⟩))) ∧
    (T ^ 8 ∣ ((s7Scale : S) * poly27Eval P v ⟨18, by omega⟩ -
      (192 * f (c1834.eval ζ r) * x₀ ^ 3 * x₁ ^ 4 + 576 * f (c1861.eval ζ r) * x₀ ^ 6 * x₁ -
        (s7Scale : S) * f ((M : ℤ_[7]) - M_inf) * v ⟨21, by omega⟩))) := by
  have hζS : f ζ ^ 2 + f ζ + 1 = 0 := by have := congrArg f hζ; simpa using this
  have hrS : f r ^ 2 + 4 + 11 * f ζ = 0 := by have := congrArg f hr; simpa [map_ofNat] using this
  have hDinv_mul : f (↑(hD_unit.unit⁻¹) : ℤ_[7]) * (D : S) = 1 := by
    rw [← map_natCast f D, ← map_mul]
    simp
  have hD_unitS : IsUnit (D : S) := by simpa using hD_unit.map f
  obtain ⟨hv_dvd, h1⟩ := poly27Eval_at_U_E1Det hζS hrS hD_unitS hDinv_mul hx₀ hx₁ hE1_det L M
  obtain ⟨hCL_fact, hCM_fact⟩ := checkBinomK4_sound hBinom hζ hr hL_inf hM_inf
  have h2 := poly27Eval_at_U_E2 (M := M) f hζ hr hD_unit hS7_unit hE2 hCL_fact hk hL_close
    hx₀ hx₁ hv_dvd
  obtain ⟨h3, h16, h18⟩ :=
    poly27Eval_at_U_E3 (L := L) f hζ hr hD_unit hS7_unit hE3 hCM_fact hk hM_close hx₀ hx₁ hv_dvd
  exact ⟨hv_dvd, h1, h2, h3, h16, h18⟩

end Collision.D3.Proof
end
