module

public import Collision
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases

/-!
# Definitions for the tree-width criterion for trivial units

This file contains the objects in which the four headline theorems of the tree-width development
are stated: the universal Coxeter group `W_ι = *_{i : ι} C₂`, the conjugation action of a lift on
the lattice `ℤⁿ`, the translation vector of a squared reflection, affine glide-reflections, and
the two explicit affine groups. The theorems themselves are proved in the files named below.

1. `UnitGen.Proofs.hasTrivialUnits_of_treeWidth` (`Order.UnitGen.TreeWidth`): the tree-width
   criterion for universal Coxeter quotients `W_ι = *_{i : ι} C₂` (`|ι| ≥ 2`) over `ℤⁿ` with real-valued direction homomorphisms
   `φ_i : ℤⁿ →+ ℝ` satisfying invariance, parity protection (`φ_i(y_i) ∉ 2 φ_i(ℤⁿ)`),
   transversality, and angular distortion `(2|ι| - 3) M ≤ λ`.
2. `UnitGen.Proofs.hasTrivialUnits_of_dihedralRealWidth` (`Order.UnitGen.TreeWidth`): higher-rank real dihedral criterion for
   extensions `1 → ℤⁿ → G → D_∞ → 1` of arbitrary rank `n` and involution signature, requiring
   only a two-dimensional real dual plane with `|c_{st} c_{ts}| ≥ 1`.
3. `UnitGen.Proofs.NonSolvable.separation` (`Order.UnitGen.NonSolvable`): an explicit finitely generated, non-solvable, linear
   (`≤ Equiv.Perm (Fin 2 → ℤ)`) torsion-free extension of `ℤ²` by `C₂ * C₂ * C₂` having
   `Collision.collisionCapacity G = 2` (so `¬ UniqueProds G` and `Collision.mUnit G ≠ ⊤`),
   `¬ IsSolvable G`, and `Collision.HasTrivialUnits R G` over every commutative integral domain `R`.
4. `UnitGen.Proofs.Irred4D.separation` (`Order.UnitGen.Irred4D`): an explicit torsion-free extension of `ℤ⁴` by `D_∞` with
   ℚ-irreducible signature-`(2, 2)` hyperbolic holonomy (requiring irrational real width forms in
   `ℤ[(1 + √5)/2]`) having `Collision.collisionCapacity G = 2`, `¬ UniqueProds G`, and
   `Collision.HasTrivialUnits R G` over every commutative integral domain `R`.
-/

@[expose] public section

namespace UnitGen

open Matrix

/-! ### Universal Coxeter groups and lattice-extension primitives -/

/-- The universal Coxeter group `W_ι = *_{i : ι} C₂`, realized as Mathlib's free product
`Monoid.CoprodI` of copies of `Multiplicative (ZMod 2)`. -/
abbrev UniversalCoxeter (ι : Type*) : Type _ :=
  Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))

/-- The `i`-th canonical involution generator of `UniversalCoxeter ι`. -/
def universalGen {ι : Type*} (i : ι) : UniversalCoxeter ι :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

/-- Every canonical generator of `UniversalCoxeter ι` has square `1`. -/
theorem universalGen_sq {ι : Type*} (i : ι) : universalGen i ^ 2 = 1 := by
  rw [universalGen, ← map_pow, sq, ← ofAdd_add]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, ofAdd_zero, map_one]

/-- Conjugation by `g : G` on `π.ker`, transported across `e : π.ker ≃* Multiplicative (Fin n → ℤ)`
to an additive automorphism of `Fin n → ℤ`. -/
def conjAddEquiv {G Q : Type*} [Group G] [Group Q] {n : ℕ}
    (π : G →* Q) (e : π.ker ≃* Multiplicative (Fin n → ℤ)) (g : G) :
    (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun v := Multiplicative.toAdd <| e ⟨g * (e.symm (Multiplicative.ofAdd v) : G) * g⁻¹, by
    have hv : π (e.symm (Multiplicative.ofAdd v) : G) = 1 := (e.symm (Multiplicative.ofAdd v)).2
    simp [hv]⟩
  invFun v := Multiplicative.toAdd <| e ⟨g⁻¹ * (e.symm (Multiplicative.ofAdd v) : G) * g, by
    have hv : π (e.symm (Multiplicative.ofAdd v) : G) = 1 := (e.symm (Multiplicative.ofAdd v)).2
    simp [hv]⟩
  left_inv v := by
    have hv : π (e.symm (Multiplicative.ofAdd v) : G) = 1 := (e.symm (Multiplicative.ofAdd v)).2
    have h : (⟨g⁻¹ * (g * (e.symm (Multiplicative.ofAdd v) : G) * g⁻¹) * g, by
        simp [hv]⟩ : π.ker) =
      e.symm (Multiplicative.ofAdd v) := by
      ext; simp [mul_assoc]
    simpa [MulEquiv.symm_apply_apply] using congrArg (fun x ↦ Multiplicative.toAdd (e x)) h
  right_inv v := by
    have hv : π (e.symm (Multiplicative.ofAdd v) : G) = 1 := (e.symm (Multiplicative.ofAdd v)).2
    have h : (⟨g * (g⁻¹ * (e.symm (Multiplicative.ofAdd v) : G) * g) * g⁻¹, by
        simp [hv]⟩ : π.ker) =
      e.symm (Multiplicative.ofAdd v) := by
      ext; simp [mul_assoc]
    simpa [MulEquiv.symm_apply_apply] using congrArg (fun x ↦ Multiplicative.toAdd (e x)) h
  map_add' u v := by
    have hu : π (e.symm (Multiplicative.ofAdd u) : G) = 1 := (e.symm (Multiplicative.ofAdd u)).2
    have hv : π (e.symm (Multiplicative.ofAdd v) : G) = 1 := (e.symm (Multiplicative.ofAdd v)).2
    have h : (⟨g * (e.symm (Multiplicative.ofAdd (u + v)) : G) * g⁻¹, by
        simp [ofAdd_add, hu, hv]⟩ : π.ker) =
      ⟨g * (e.symm (Multiplicative.ofAdd u) : G) * g⁻¹, by
        simp [hu]⟩ *
      ⟨g * (e.symm (Multiplicative.ofAdd v) : G) * g⁻¹, by
        simp [hv]⟩ := by
      ext; simp [ofAdd_add, mul_assoc]
    have h' := congrArg (fun x ↦ Multiplicative.toAdd (e x)) h
    exact h'.trans (by rw [map_mul, toAdd_mul])

/-- The lattice translation vector of `a ^ 2 ∈ π.ker` under `e`. -/
def squareVec {G Q : Type*} [Group G] [Group Q] {n : ℕ}
    (π : G →* Q) (e : π.ker ≃* Multiplicative (Fin n → ℤ)) (a : G) (ha : π (a ^ 2) = 1) :
    Fin n → ℤ :=
  Multiplicative.toAdd (e ⟨a ^ 2, ha⟩)

/-! ### Affine reflection helper for explicit linear models -/

/-- An affine glide-reflection `x ↦ M *ᵥ x + y` as a permutation of `Fin n → ℤ`, given
`M * M = 1` and `M *ᵥ y = y`. Its square is translation by `2 • y`. -/
def affineGlide {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ)
    (hM : M * M = 1) (hy : M *ᵥ y = y) : Equiv.Perm (Fin n → ℤ) where
  toFun x := M *ᵥ x + y
  invFun x := M *ᵥ x - y
  left_inv x := by
    simp only [mulVec_add, mulVec_mulVec, hM, one_mulVec, hy, add_sub_cancel_right]
  right_inv x := by
    simp only [mulVec_sub, mulVec_mulVec, hM, one_mulVec, hy, sub_add_cancel]

/-- Even lattice translation `x ↦ x + 2 • v` as a permutation of `Fin n → ℤ`. -/
def evenTrans {n : ℕ} (v : Fin n → ℤ) : Equiv.Perm (Fin n → ℤ) where
  toFun x := x + (2 : ℤ) • v
  invFun x := x - (2 : ℤ) • v
  left_inv x := add_sub_cancel_right x ((2 : ℤ) • v)
  right_inv x := sub_add_cancel x ((2 : ℤ) • v)

/-! ### The non-solvable example (`ℤ²`-by-`C₂ * C₂ * C₂`) -/

namespace NonSolvable

/-- The three `C₃`-symmetric hyperbolic reflections in `GL₂(ℤ)` with pairwise trace `-226`. -/
def mat : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![11, -20; 6, -11]
  | 1 => !![-5, -6; 4, 5]
  | 2 => !![9, -4; 20, -9]

/-- Primitive `+1`-eigenvectors of `mat 0`, `mat 1`, `mat 2`. -/
def axisVec : Fin 3 → Fin 2 → ℤ
  | 0 => ![2, 1]
  | 1 => ![-1, 1]
  | 2 => ![-1, -2]

/-- Each reflection matrix `mat i` is an involution. -/
theorem mat_sq (i : Fin 3) : mat i * mat i = 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Each `axisVec i` is a `+1`-eigenvector of `mat i`. -/
theorem mat_axisVec (i : Fin 3) : mat i *ᵥ axisVec i = axisVec i := by
  ext a
  fin_cases i <;> fin_cases a <;>
    simp [mat, axisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The three affine reflection generators of `NonSolvable.G`. -/
def gen (i : Fin 3) : Equiv.Perm (Fin 2 → ℤ) :=
  affineGlide (mat i) (axisVec i) (mat_sq i) (mat_axisVec i)

/-- Explicit non-solvable affine subgroup of `Equiv.Perm (Fin 2 → ℤ)` generated by three
`C₃`-symmetric hyperbolic glide-reflections and the even translation lattice `2ℤ²`. Its linear
image is isomorphic to `C₂ * C₂ * C₂` via ping-pong on `ℝP¹`. -/
def G : Subgroup (Equiv.Perm (Fin 2 → ℤ)) :=
  Subgroup.closure (Set.range gen ∪ Set.range (evenTrans (n := 2)))

end NonSolvable

/-! ### The irreducible example of signature `(2, 2)` in dimension 4 -/

namespace Irred4D

/-- First signature-`(2, 2)` involution in `GL₄(ℤ)`. -/
def matS : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Second signature-`(2, 2)` involution in `GL₄(ℤ)`, chosen so `matS * matT` is irreducible
over `ℚ` with real eigenforms in `ℤ[(1 + √5)/2]`. -/
def matT : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, 2, 2, 0;
     2, 5, 0, 2;
     -6, -8, -3, -2;
     -8, -14, -2, -5]

/-- Translation vector of `genS ^ 2` in `V_s⁺ \ (I + matS)(ℤ⁴)`. -/
def vecS : Fin 4 → ℤ := ![1, 0, 0, 0]

/-- Translation vector of `genT ^ 2` in `V_t⁺ \ (I + matT)(ℤ⁴)`. -/
def vecT : Fin 4 → ℤ := ![1, 0, -1, -1]

/-- `matS` is an involution in `GL₄(ℤ)`. -/
theorem matS_sq : matS * matS = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matS, Matrix.mul_apply, Fin.sum_univ_four]

/-- `matT` is an involution in `GL₄(ℤ)`. -/
theorem matT_sq : matT * matT = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matT, Matrix.mul_apply, Fin.sum_univ_four]

/-- `vecS` is a `+1`-eigenvector of `matS`. -/
theorem matS_vecS : matS *ᵥ vecS = vecS := by
  ext a
  fin_cases a <;>
    simp [matS, vecS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `vecT` is a `+1`-eigenvector of `matT`. -/
theorem matT_vecT : matT *ᵥ vecT = vecT := by
  ext a
  fin_cases a <;>
    simp [matT, vecT, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- First affine glide-involution generator of `Irred4D.G`. -/
def genS : Equiv.Perm (Fin 4 → ℤ) :=
  affineGlide matS vecS matS_sq matS_vecS

/-- Second affine glide-involution generator of `Irred4D.G`. -/
def genT : Equiv.Perm (Fin 4 → ℤ) :=
  affineGlide matT vecT matT_sq matT_vecT

/-- Explicit torsion-free extension of `ℤ⁴` by `D_∞` with `ℚ`-irreducible signature-`(2, 2)`
hyperbolic holonomy, lying outside integer-valued width forms yet certified by real eigenforms. -/
def G : Subgroup (Equiv.Perm (Fin 4 → ℤ)) :=
  Subgroup.closure ({genS, genT} ∪ Set.range (evenTrans (n := 4)))

end Irred4D

end UnitGen
