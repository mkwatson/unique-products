/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Depth.Inv.Statement
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for embeddings of `ℤ² * ℤ` into `SL₃(ℤ)` and `SL₃(ℤ[1/2])`

This file defines `Z2Z.Z2FreeZ` and `Z2Z.HasZ2FreeZ` (matching
`FormalConjectures/Arxiv/2505.13639/Z2FreeZInSL3Z.lean` verbatim), the explicit
three-matrix homomorphism `Z2Z.witnessHom : Z2FreeZ →* SL₃(ℤ[1/2])`, the cubic
discriminant `Z2Z.cubicDisc`, the matrix cast `Z2Z.sl3MapMatrix`, and the cubic-unit
transvection homomorphism `Z2Z.cubic7WithTransvectionHom`. The theorems about these
objects are proved in `Order.Linear.Z2FreeZ.Proved`.
-/

@[expose] public section

namespace Z2Z

open Matrix

/-! ### Exact target definitions (from `FormalConjectures/Arxiv/2505.13639/Z2FreeZInSL3Z.lean`) -/

/-- The free product `ℤ² * ℤ` in Mathlib's `Monoid.Coprod` form, matching
`FormalConjectures/Arxiv/2505.13639/Z2FreeZInSL3Z.lean` verbatim. -/
abbrev Z2FreeZ : Type :=
  Monoid.Coprod (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ)

/-- Existence of a subgroup isomorphic to `ℤ² * ℤ`. Instantiating
`G = Matrix.SpecialLinearGroup (Fin 3) ℤ` gives the statement of
`Arxiv.«2505.13639».exists_subgroup_z2_free_z_sl3z`. -/
def HasZ2FreeZ (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, Nonempty (H ≃* Z2FreeZ)

/-! ### Explicit `SL₃(ℤ[1/2])` witness -/

/-- The ring `ℤ[1/2]` realized via Mathlib's `Localization.Away`. -/
abbrev ZInvTwo : Type :=
  Localization.Away (2 : ℤ)

/-- The inverse of `2` in `ℤ[1/2]`. -/
noncomputable def invTwo : ZInvTwo :=
  IsLocalization.Away.invSelf (2 : ℤ)

lemma two_mul_invTwo : (2 : ZInvTwo) * invTwo = 1 := by
  simpa [invTwo] using (IsLocalization.Away.mul_invSelf (2 : ℤ) (S := ZInvTwo))

/-- First diagonal generator `diag(4, 1/2, 1/2) ∈ SL₃(ℤ[1/2])`. -/
noncomputable def witnessA : Matrix.SpecialLinearGroup (Fin 3) ZInvTwo :=
  ⟨Matrix.diagonal ![4, invTwo, invTwo], by
    simp only [Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h2 : (2 : ZInvTwo) * invTwo = 1 := two_mul_invTwo
    calc (4 : ZInvTwo) * invTwo * invTwo
        = ((2 : ZInvTwo) * invTwo) * ((2 : ZInvTwo) * invTwo) := by ring
      _ = 1 := by rw [h2, mul_one]⟩

/-- Second diagonal generator `diag(1/2, 4, 1/2) ∈ SL₃(ℤ[1/2])`. -/
noncomputable def witnessB : Matrix.SpecialLinearGroup (Fin 3) ZInvTwo :=
  ⟨Matrix.diagonal ![invTwo, 4, invTwo], by
    simp only [Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h2 : (2 : ZInvTwo) * invTwo = 1 := two_mul_invTwo
    calc invTwo * (4 : ZInvTwo) * invTwo
        = ((2 : ZInvTwo) * invTwo) * ((2 : ZInvTwo) * invTwo) := by ring
      _ = 1 := by rw [h2, mul_one]⟩

/-- Partner matrix `P * diag(1/4, 1, 4) * P⁻¹` in `SL₃(ℤ[1/2])`, equal to
`1/16 * [[-14, 15, 3], [-126, 79, 51], [-30, 15, 19]]` where
`P = [[1, 1, 1], [1, 2, 5], [1, 0, 1]]`. -/
noncomputable def witnessG : Matrix.SpecialLinearGroup (Fin 3) ZInvTwo :=
  ⟨(invTwo ^ 4) • !![(-14 : ZInvTwo), 15, 3; -126, 79, 51; -30, 15, 19], by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
    have h2 : (2 : ZInvTwo) * invTwo = 1 := two_mul_invTwo
    calc (invTwo ^ 4) ^ 3 *
          ((-14 : ZInvTwo) * 79 * 19 - (-14) * 51 * 15 - 15 * (-126) * 19 +
            15 * 51 * (-30) + 3 * (-126) * 15 - 3 * 79 * (-30))
        = ((2 : ZInvTwo) * invTwo) ^ 12 := by ring
      _ = 1 := by rw [h2, one_pow]⟩

lemma witnessA_mul_witnessB : witnessA * witnessB = witnessB * witnessA := by
  ext i j
  change (Matrix.diagonal ![4, invTwo, invTwo] * Matrix.diagonal ![invTwo, 4, invTwo]) i j =
    (Matrix.diagonal ![invTwo, 4, invTwo] * Matrix.diagonal ![4, invTwo, invTwo]) i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The `ℤ²` factor homomorphism `Multiplicative (ℤ × ℤ) →* SL₃(ℤ[1/2])` sending
`(m, n) ↦ witnessA ^ m * witnessB ^ n`. -/
noncomputable def witnessZ2Hom :
    Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 3) ZInvTwo where
  toFun u := witnessA ^ (Multiplicative.toAdd u).1 * witnessB ^ (Multiplicative.toAdd u).2
  map_one' := by simp
  map_mul' u v := by
    change witnessA ^ ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) *
        witnessB ^ ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) =
      (witnessA ^ (Multiplicative.toAdd u).1 * witnessB ^ (Multiplicative.toAdd u).2) *
      (witnessA ^ (Multiplicative.toAdd v).1 * witnessB ^ (Multiplicative.toAdd v).2)
    have hcomm : Commute (witnessB ^ (Multiplicative.toAdd u).2)
        (witnessA ^ (Multiplicative.toAdd v).1) :=
      (Commute.zpow_right (Commute.zpow_left witnessA_mul_witnessB.symm _) _)
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (witnessA ^ (Multiplicative.toAdd v).1),
      ← hcomm.eq, mul_assoc, mul_assoc]

/-- The `ℤ` factor homomorphism `Multiplicative ℤ →* SL₃(ℤ[1/2])` sending
`k ↦ witnessG ^ k`. -/
noncomputable def witnessZHom :
    Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) ZInvTwo where
  toFun k := witnessG ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' u v := by
    change witnessG ^ (Multiplicative.toAdd u + Multiplicative.toAdd v) =
      witnessG ^ Multiplicative.toAdd u * witnessG ^ Multiplicative.toAdd v
    exact zpow_add witnessG _ _

/-- The free-product homomorphism `ℤ² * ℤ →* SL₃(ℤ[1/2])` generated by
`(witnessA, witnessB)` and `witnessG`. -/
noncomputable def witnessHom :
    Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ZInvTwo :=
  Monoid.Coprod.lift witnessZ2Hom witnessZHom

/-! ### Helper algebraic definitions for `SL₃(ℤ)` -/

/-- Exact discriminant of the characteristic polynomial `X³ - t X² + s X - 1` of a
matrix `M ∈ SL₃(ℤ)`, where `t = tr(M)` and `s` is the sum of its principal `2 × 2`
minors. -/
def cubicDisc (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) : ℤ :=
  let A : Matrix (Fin 3) (Fin 3) ℤ := M
  let t : ℤ := A.trace
  let s : ℤ :=
    (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
    (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)
  t ^ 2 * s ^ 2 - 4 * s ^ 3 - 4 * t ^ 3 + 18 * t * s - 27

/-- Cast a matrix in `SL₃(ℤ)` to a `3 × 3` matrix over a commutative ring `R`. -/
def sl3MapMatrix (R : Type*) [CommRing R] (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) R :=
  (M : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom R)

/-- Elementary transvection `I + k E_{0, 1}` in `SL₃(ℤ)`. -/
def elem01SL3 (k : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, k, 0; 0, 1, 0; 0, 0, 1], by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Companion matrix of `X³ + X² - 2X - 1` in `SL₃(ℤ)`. -/
def cubicA7 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![0, 0, 1; -1, 0, -2; 0, -1, -1], by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Second commuting matrix `-(cubicA7 + I)` in `SL₃(ℤ)`. -/
def cubicB7 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![-1, 0, -1; 1, -1, 2; 0, 1, 0], by
    rw [Matrix.det_fin_three]
    simp⟩

lemma cubicA7_mul_cubicB7 : cubicA7 * cubicB7 = cubicB7 * cubicA7 := by
  apply Subtype.ext
  decide

/-- The `ℤ²` homomorphism `Multiplicative (ℤ × ℤ) →* SL₃(ℤ)` sending
`(m, n) ↦ cubicA7 ^ m * cubicB7 ^ n`. -/
def cubic7Z2Hom : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun u := cubicA7 ^ (Multiplicative.toAdd u).1 * cubicB7 ^ (Multiplicative.toAdd u).2
  map_one' := by simp
  map_mul' u v := by
    change cubicA7 ^ ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) *
        cubicB7 ^ ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) =
      (cubicA7 ^ (Multiplicative.toAdd u).1 * cubicB7 ^ (Multiplicative.toAdd u).2) *
      (cubicA7 ^ (Multiplicative.toAdd v).1 * cubicB7 ^ (Multiplicative.toAdd v).2)
    have hcomm : Commute (cubicB7 ^ (Multiplicative.toAdd u).2)
        (cubicA7 ^ (Multiplicative.toAdd v).1) :=
      (Commute.zpow_right (Commute.zpow_left cubicA7_mul_cubicB7.symm _) _)
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (cubicA7 ^ (Multiplicative.toAdd v).1),
      ← hcomm.eq, mul_assoc, mul_assoc]

/-- The homomorphism `ℤ² * ℤ →* SL₃(ℤ)` pairing `⟨cubicA7, cubicB7⟩` with
`I + k E_{0, 1}`. -/
def cubic7WithTransvectionHom (k : ℤ) : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  Monoid.Coprod.lift cubic7Z2Hom
    { toFun := fun r => elem01SL3 k ^ Multiplicative.toAdd r
      map_one' := by simp
      map_mul' := fun u v => zpow_add (elem01SL3 k) _ _ }

end Z2Z
