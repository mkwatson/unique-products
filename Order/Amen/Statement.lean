module

public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Definitions: Unique products for virtually solvable groups of finite Hirsch length

Defines the local-indicability, finite-torsion-free-rank, finite-Hirsch-length, rationalized
abelianization, and explicit rational matrix group `Γ₃ ≤ GL₃(ℚ)` objects in `namespace AmenUP`,
built on Mathlib and `Collision.Diffuse`:

* `AmenUP.IsLocallyIndicable`: every nontrivial finitely generated subgroup surjects onto
  `Multiplicative ℤ`.
* `AmenUP.HasFiniteTorsionFreeRank`: `ℚ ⊗[ℤ] Additive A` is finite-dimensional over `ℚ`.
* `AmenUP.IsSolvableFiniteHirsch`: solvable with every derived factor of finite torsion-free rank.
* `AmenUP.IsVirtuallySolvableFiniteHirsch`: contains a finite-index subgroup that is solvable of
  finite Hirsch length.
* `AmenUP.abelianizationRatMap`: the `ℚ`-linear map `ℚ ⊗[ℤ] Additive (Abelianization H) →ₗ[ℚ]
  ℚ ⊗[ℤ] Additive (Abelianization G)` induced by a group homomorphism `H →* G`.
* `AmenUP.Gamma3`: the explicit 2-generated subgroup `⟨r, s⟩ ≤ GL₃(ℚ)` realizing the torsion-free
  non-polycyclic extension `ℤ[1/3]² · D_∞`.

All 13 headline theorems on these definitions are proved in the sibling modules under
`Order.Amen.*` and re-exported in `Order.Amen.Proved` (`namespace AmenUP.Proved`).
-/

@[expose] public section

namespace AmenUP

open scoped TensorProduct

/-! ### Core definitions -/

/-- A group `G` is *locally indicable* if every nontrivial finitely generated subgroup admits a
surjective homomorphism onto the infinite cyclic group `Multiplicative ℤ`. -/
def IsLocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ (K : Subgroup G) [Group.FG K] [Nontrivial K],
    ∃ f : K →* Multiplicative ℤ, Function.Surjective f

/-- A commutative group `A` has *finite torsion-free rank* if `ℚ ⊗[ℤ] Additive A` is
finite-dimensional over `ℚ`. -/
def HasFiniteTorsionFreeRank (A : Type*) [CommGroup A] : Prop :=
  Module.Finite ℚ (ℚ ⊗[ℤ] Additive A)

/-- A group `H` is *solvable of finite Hirsch length* if it is solvable and every derived factor
`H⁽ⁿ⁾ / H⁽ⁿ⁺¹⁾ ≃* Abelianization (derivedSeries H n)` has finite torsion-free rank. -/
def IsSolvableFiniteHirsch (H : Type*) [Group H] : Prop :=
  Group.IsSolvable H ∧ ∀ n : ℕ, HasFiniteTorsionFreeRank (Abelianization (derivedSeries H n))

/-- A group `G` is *virtually solvable of finite Hirsch length* if it contains a finite-index
subgroup that is solvable of finite Hirsch length. -/
def IsVirtuallySolvableFiniteHirsch (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsSolvableFiniteHirsch H

/-- The `ℚ`-linear map `ℚ ⊗[ℤ] Additive (Abelianization H) →ₗ[ℚ] ℚ ⊗[ℤ] Additive (Abelianization G)`
induced by a group homomorphism `f : H →* G`. -/
noncomputable def abelianizationRatMap {H G : Type*} [Group H] [Group G] (f : H →* G) :
    (ℚ ⊗[ℤ] Additive (Abelianization H)) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (Abelianization G)) :=
  ((Abelianization.map f).toAdditive.toIntLinearMap).baseChange ℚ

/-! ### Explicit 2-generated non-polycyclic separation witness `Γ₃ ≤ GL₃(ℚ)` -/

/-- First generator matrix of `Γ₃`: the affine reflection `(x, y) ↦ (x + 1/2, -y)`. -/
def gamma3RMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 1 / 2;
     0, -1, 0;
     0, 0, 1]

/-- Inverse of `gamma3RMat`. -/
def gamma3RInvMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -1 / 2;
     0, -1, 0;
     0, 0, 1]

/-- Second generator matrix of `Γ₃`: the affine reflection
`(x, y) ↦ ((5x + 8y)/3 + 2, (-2x - 5y)/3 - 1/2)`. -/
def gamma3SMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![5 / 3, 8 / 3, 2;
     -2 / 3, -5 / 3, -1 / 2;
     0, 0, 1]

/-- Inverse of `gamma3SMat`. -/
def gamma3SInvMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![5 / 3, 8 / 3, -2;
     -2 / 3, -5 / 3, 1 / 2;
     0, 0, 1]

/-- First generator `r ∈ GL₃(ℚ)` of `Γ₃`. -/
def gamma3R : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  ⟨gamma3RMat, gamma3RInvMat, by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma3RMat, gamma3RInvMat, Matrix.mul_apply, Fin.sum_univ_three],
   by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma3RMat, gamma3RInvMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Second generator `s ∈ GL₃(ℚ)` of `Γ₃`. -/
def gamma3S : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  ⟨gamma3SMat, gamma3SInvMat, by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma3SMat, gamma3SInvMat, Matrix.mul_apply, Fin.sum_univ_three],
   by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma3SMat, gamma3SInvMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- The explicit 2-generated subgroup `Γ₃ = ⟨r, s⟩ ≤ GL₃(ℚ)` realizing the torsion-free
virtually metabelian extension `ℤ[1/3]² · D_∞`. -/
def Gamma3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℚ) :=
  Subgroup.closure {gamma3R, gamma3S}

end AmenUP
