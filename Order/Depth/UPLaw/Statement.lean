/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Hyperbolic3.KRDiffuse.Statement
public import Order.Depth.UPLaw.TreeDeps
public import Order.Depth.UPLaw.M159Deps
public import Order.Hyperbolic3.Q7.Statement
public import Order.Depth.Inv.Statement
public import Order.Depth.Strict.Statement
public import Order.Hyperbolic3.PeakFree.Statement
public import Mathlib.Algebra.Group.Center
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Torsion

/-!
# Definitions: Structural Laws Separating Unique Products from Diffuseness

Defines `UPLaw.IsConcentrated`, `DihedralGroup 0` slice widths (`dInfIsRefl`, `dInfCoord`,
`dInfRotSlice`, `dInfReflSlice`, `finsetWidth`), and the explicit Bass–Serre line action of
`UPMech.PromislowG` on `ℤ` (`lineGraph`, `promislowLineHom`, `promislowLineAction`). Reuses
`KRDiffuse.PSL2C`, `KRDiffuse.IsQuadDisc`, and `KRDiffuse.IsQuadInt` directly from
`Order.Hyperbolic3.KRDiffuse.Statement`. The eight proved theorems are exported in
`Order.Depth.UPLaw.Proved` under `namespace UPLaw.Proved`.
-/

@[expose] public section

universe u v

namespace UPLaw

open Complex Matrix Finset UPMech DepthInv CubeUP KRDiffuse


/-- A subgroup `H ≤ G` is *concentrated* (in the sense of Bowditch 2000) if the left translation
action of `G` on the coset space `G ⧸ H` is weakly diffuse. -/
def IsConcentrated {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  CubeUP.IsWeaklyDiffuseAction G (G ⧸ H)

/-- Reflection indicator on the infinite dihedral group `DihedralGroup 0`: `false` on rotations
`r i` and `true` on reflections `sr i`. -/
def dInfIsRefl : DihedralGroup 0 → Bool
  | DihedralGroup.r _ => false
  | DihedralGroup.sr _ => true

/-- Integer coordinate of an element of `DihedralGroup 0` (`r i ↦ i`, `sr i ↦ i`). -/
def dInfCoord : DihedralGroup 0 → ℤ
  | DihedralGroup.r i => i
  | DihedralGroup.sr i => i

/-- The finite set of rotation coordinates appearing in `U : Finset (DihedralGroup 0)`. -/
def dInfRotSlice (U : Finset (DihedralGroup 0)) : Finset ℤ :=
  (U.filter (fun x ↦ dInfIsRefl x = false)).image dInfCoord

/-- The finite set of reflection coordinates appearing in `U : Finset (DihedralGroup 0)`. -/
def dInfReflSlice (U : Finset (DihedralGroup 0)) : Finset ℤ :=
  (U.filter (fun x ↦ dInfIsRefl x = true)).image dInfCoord

/-- Integer width `max S - min S` of a nonempty finite subset `S ⊆ ℤ`. -/
def finsetWidth (S : Finset ℤ) (hS : S.Nonempty) : ℤ :=
  S.max' hS - S.min' hS

/-! ### Part 2: Explicit Bass–Serre line action of `UPMech.PromislowG` -/

/-- The infinite line graph on `ℤ` with edges between consecutive integers. -/
def lineGraph : SimpleGraph ℤ where
  Adj m n := n = m + 1 ∨ m = n + 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

/-- Reflection `n ↦ -n` of `ℤ` fixing the vertex `0` without inverting any edge of `lineGraph`. -/
def lineRefl0 : Equiv.Perm ℤ where
  toFun n := -n
  invFun n := -n
  left_inv n := neg_neg n
  right_inv n := neg_neg n

/-- Reflection `n ↦ 2 - n` of `ℤ` fixing the vertex `1` without inverting any edge of
`lineGraph`. -/
def lineRefl1 : Equiv.Perm ℤ where
  toFun n := 2 - n
  invFun n := 2 - n
  left_inv n := sub_sub_cancel 2 n
  right_inv n := sub_sub_cancel 2 n

/-- Generator assignment `a ↦ lineRefl0`, `b ↦ lineRefl1` into `Equiv.Perm ℤ`. -/
def promislowLineGen : UPMech.PromislowGen → Equiv.Perm ℤ
  | UPMech.PromislowGen.a => lineRefl0
  | UPMech.PromislowGen.b => lineRefl1

lemma lineRefl0_sq : lineRefl0 * lineRefl0 = 1 := by
  ext n
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact neg_neg n

lemma lineRefl1_sq : lineRefl1 * lineRefl1 = 1 := by
  ext n
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact sub_sub_cancel 2 n

/-- The defining relators of `UPMech.PromislowG` vanish under `promislowLineGen`. -/
lemma promislowLine_rels (w : FreeGroup UPMech.PromislowGen)
    (hw : w ∈ UPMech.promislowRels) :
    FreeGroup.lift promislowLineGen w = 1 := by
  have ha : FreeGroup.lift promislowLineGen (FreeGroup.of UPMech.PromislowGen.a) = lineRefl0 :=
    FreeGroup.lift_apply_of
  have hb : FreeGroup.lift promislowLineGen (FreeGroup.of UPMech.PromislowGen.b) = lineRefl1 :=
    FreeGroup.lift_apply_of
  have h0inv : lineRefl0⁻¹ = lineRefl0 :=
    inv_eq_of_mul_eq_one_right lineRefl0_sq
  have h1inv : lineRefl1⁻¹ = lineRefl1 :=
    inv_eq_of_mul_eq_one_right lineRefl1_sq
  rcases hw with rfl | rfl
  · simp only [map_mul, map_inv, ha, hb, h0inv]
    rw [mul_assoc lineRefl0 lineRefl1 lineRefl1, lineRefl1_sq, mul_one,
      lineRefl0_sq, one_mul, lineRefl1_sq]
  · simp only [map_mul, map_inv, ha, hb, h1inv]
    rw [mul_assoc lineRefl1 lineRefl0 lineRefl0, lineRefl0_sq, mul_one,
      lineRefl1_sq, one_mul, lineRefl0_sq]

/-- Homomorphism `UPMech.PromislowG →* Equiv.Perm ℤ` realizing Promislow's group as an
edge-inversion-free action on the infinite line tree `lineGraph`. -/
noncomputable def promislowLineHom : UPMech.PromislowG →* Equiv.Perm ℤ :=
  PresentedGroup.toGroup promislowLine_rels

/-- Explicit Bass–Serre left action of `UPMech.PromislowG` on `ℤ`. -/
@[instance_reducible]
noncomputable def promislowLineAction : MulAction UPMech.PromislowG ℤ :=
  MulAction.compHom ℤ promislowLineHom

end UPLaw
