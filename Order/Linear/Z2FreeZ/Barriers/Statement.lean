/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Statement
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for collapse laws and higher-space barriers for `ℤ² * ℤ` in `SL₃(ℤ)`

This file defines the `D = 81` cubic-unit witness homomorphism `Z2Z2.cubic81IrredHom`,
principal congruence subgroups `Z2Z2.principalCongruence`, `p`-adic integral embeddings
`Z2Z2.sl3IntToPadicInt` and `Z2Z2.sl3IntToProdPadicInt`, squares `Z2Z2.squaresOf`,
homogeneous full flags `Z2Z2.FlagHomog` and `Z2Z2.flagAct`, and the symmetric-space
Busemann function `Z2Z2.busemann` and squared Riemannian distance `Z2Z2.symDistSq`.
The theorems about these objects are proved in `Order.Linear.Z2FreeZ.Barriers.Proved`.
-/

@[expose] public section

namespace Z2Z2

open Matrix Z2Z

/-! ### Helper definitions for `D = 81` irreducible Nielsen-shift witness -/

/-- First commuting generator `!![-3, 1, 0; 0, 0, 1; 1, 0, 0]` in `SL₃(ℤ)`. -/
def cubicA81 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![-3, 1, 0; 0, 0, 1; 1, 0, 0], by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Second commuting generator `!![1, -1, 1; 1, -2, 2; -1, 1, -2]` in `SL₃(ℤ)`. -/
def cubicU81 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, -1, 1; 1, -2, 2; -1, 1, -2], by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Partner matrix `!![0, 0, 1; 1, 0, -1; 0, 1, 0]` in `SL₃(ℤ)`. -/
def cubicB81 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![0, 0, 1; 1, 0, -1; 0, 1, 0], by
    rw [Matrix.det_fin_three]
    simp⟩

lemma cubicA81_mul_cubicU81 : cubicA81 * cubicU81 = cubicU81 * cubicA81 := by
  apply Subtype.ext
  decide

/-- The `ℤ²` homomorphism `Multiplicative (ℤ × ℤ) →* SL₃(ℤ)` sending
`(m, n) ↦ cubicA81 ^ m * cubicU81 ^ n`. -/
def cubic81Z2Hom : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun u := cubicA81 ^ (Multiplicative.toAdd u).1 * cubicU81 ^ (Multiplicative.toAdd u).2
  map_one' := by simp
  map_mul' u v := by
    change cubicA81 ^ ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) *
        cubicU81 ^ ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) =
      (cubicA81 ^ (Multiplicative.toAdd u).1 * cubicU81 ^ (Multiplicative.toAdd u).2) *
      (cubicA81 ^ (Multiplicative.toAdd v).1 * cubicU81 ^ (Multiplicative.toAdd v).2)
    have hcomm : Commute (cubicU81 ^ (Multiplicative.toAdd u).2)
        (cubicA81 ^ (Multiplicative.toAdd v).1) :=
      Commute.zpow_right (Commute.zpow_left cubicA81_mul_cubicU81.symm _) _
    rw [_root_.zpow_add, _root_.zpow_add, mul_assoc,
      ← mul_assoc (cubicA81 ^ (Multiplicative.toAdd v).1), ← hcomm.eq, mul_assoc, mul_assoc]

/-- The free-product homomorphism `ℤ² * ℤ →* SL₃(ℤ)` pairing `⟨cubicA81, cubicU81⟩`
with `cubicB81`. -/
def cubic81IrredHom : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  Monoid.Coprod.lift cubic81Z2Hom
    { toFun := fun r => cubicB81 ^ Multiplicative.toAdd r
      map_one' := by simp
      map_mul' := fun u v => _root_.zpow_add cubicB81 _ _ }

/-! ### Principal congruence subgroups, squares, and `p`-adic embeddings -/

/-- The principal congruence subgroup `Γ(N) = {M ∈ SL₃(ℤ) | M ≡ I (mod N)}`. -/
def principalCongruence (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {M | ∀ i j : Fin 3, (N : ℤ) ∣ ((M : Matrix (Fin 3) (Fin 3) ℤ) - 1) i j}
  one_mem' := by intro i j; simp
  mul_mem' {A B} hA hB := by
    intro i j
    have hsplit :
        ((A * B : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) - 1 =
        ((A : Matrix (Fin 3) (Fin 3) ℤ) - 1) * (B : Matrix (Fin 3) (Fin 3) ℤ) +
          ((B : Matrix (Fin 3) (Fin 3) ℤ) - 1) := by
      simp [sub_mul, one_mul]
    rw [hsplit, Matrix.add_apply, Matrix.mul_apply]
    refine dvd_add ?_ (hB i j)
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) _
  inv_mem' {A} hA := by
    intro i j
    let B : Matrix (Fin 3) (Fin 3) ℤ := (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    have hBA : B * (A : Matrix (Fin 3) (Fin 3) ℤ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel A)
    have hsplit : B - 1 = (-B) * ((A : Matrix (Fin 3) (Fin 3) ℤ) - 1) := by
      rw [mul_sub, neg_mul, hBA, mul_one, sub_neg_eq_add, neg_add_eq_sub]
    change (N : ℤ) ∣ (B - 1) i j
    rw [hsplit, Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hA k j) _

/-- Canonical ring-homomorphism embedding `SL₃(ℤ) →* SL₃(ℤ_[p])`. -/
noncomputable def sl3IntToPadicInt (p : ℕ) [Fact p.Prime] :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ_[p] :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p])

/-- Diagonal embedding `SL₃(ℤ) →* ∏ i, SL₃(ℤ_[p i])` into a product of `p`-adic integral
groups. -/
noncomputable def sl3IntToProdPadicInt {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime] :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →*
      ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i] :=
  MonoidHom.pi fun i => sl3IntToPadicInt (p i)

/-- The subset of squares `{γ² | γ ∈ Δ}` inside a subgroup `Δ ≤ SL₃(ℤ)`. -/
def squaresOf (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ)) :
    Set (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
  {δ | ∃ γ ∈ Δ, δ = γ ^ 2}

/-! ### Full flag variety `ℱ(ℝ³)` in homogeneous coordinates -/

/-- Homogeneous full flags in `ℝ³`: pairs `(v, ξ)` of nonzero vectors with
`ξ ⬝ᵥ v = 0`. -/
def FlagHomog : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {f | f.1 ≠ 0 ∧ f.2 ≠ 0 ∧ dotProduct f.2 f.1 = 0}

/-- Action of `M ∈ SL₃(ℝ)` on a homogeneous flag `(v, ξ)`. -/
def flagAct (M : Matrix.SpecialLinearGroup (Fin 3) ℝ) (f : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  ((M : Matrix (Fin 3) (Fin 3) ℝ).mulVec f.1,
    ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec f.2)

/-! ### Symmetric space `SL₃(ℝ)/SO(3)` metric and Busemann function -/

/-- Euclidean 2-norm on `ℝ³`. -/
noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (v i) ^ 2)

/-- Busemann function
`2 (μ 0 - μ 1) log ‖g⁻¹ q₀‖₂ + 2 (μ 1 - μ 2) log ‖gᵀ q₂‖₂`
associated to `Q : Matrix (Fin 3) (Fin 3) ℝ` and `μ : Fin 3 → ℝ`. -/
noncomputable def busemann (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  let q0 : Fin 3 → ℝ := fun i => Q i 0
  let q2 : Fin 3 → ℝ := fun i => Q i 2
  2 * (μ 0 - μ 1) * Real.log (euclidNorm (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec q0)) +
  2 * (μ 1 - μ 2) * Real.log
    (euclidNorm ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q2))

/-- Symmetric Gram matrix `X * Xᵀ` of `X = x⁻¹ * g ∈ SL₃(ℝ)`. -/
def symGram (x g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let X : Matrix (Fin 3) (Fin 3) ℝ := (x⁻¹ * g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
  X * Xᵀ

lemma symGram_isHermitian (x g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    (symGram x g).IsHermitian := by
  simp [symGram, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Conjugation automorphism `M ↦ P⁻¹ M P` on `SL₃(ℝ)` induced by `P : GL₃(ℝ)`. -/
noncomputable def conjSL3 (P : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    Matrix.SpecialLinearGroup (Fin 3) ℝ →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun M :=
    ⟨(P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (M : Matrix (Fin 3) (Fin 3) ℝ) *
      (P : Matrix (Fin 3) (Fin 3) ℝ), by
      rw [Matrix.det_mul, Matrix.det_mul, M.prop, mul_one, ← Matrix.det_mul]
      simp⟩
  map_one' := by
    apply Subtype.ext
    change (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * 1 * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1
    simp
  map_mul' A C := by
    apply Subtype.ext
    change (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
        ((A : Matrix (Fin 3) (Fin 3) ℝ) * (C : Matrix (Fin 3) (Fin 3) ℝ)) *
        (P : Matrix (Fin 3) (Fin 3) ℝ) =
      ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ) *
        (P : Matrix (Fin 3) (Fin 3) ℝ)) *
      ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (C : Matrix (Fin 3) (Fin 3) ℝ) *
        (P : Matrix (Fin 3) (Fin 3) ℝ))
    have hPP : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      simp
    calc (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
          ((A : Matrix (Fin 3) (Fin 3) ℝ) * (C : Matrix (Fin 3) (Fin 3) ℝ)) *
          (P : Matrix (Fin 3) (Fin 3) ℝ)
        = (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ) *
            ((P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *
            (C : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) := by
          rw [hPP, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Squared Riemannian distance on `SL₃(ℝ)/SO(3)` between `x · I` and `g · I`, defined
via the eigenvalues of `symGram x g`. -/
noncomputable def symDistSq (x g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin 3, (Real.log ((symGram_isHermitian x g).eigenvalues i)) ^ 2

end Z2Z2
