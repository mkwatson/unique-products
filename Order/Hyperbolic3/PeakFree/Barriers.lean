/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.DenseBarrier

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Structural barriers: finite-index diffuse, invariant bi-orders, and density

This file proves Theorems 13, 14, and 15 of `UPMech`:

* `UPMech.Barriers.promislow_indexTwo_leftOrderable_not_uniqueProds` (Theorem 13): Promislow's
  group is torsion-free and has an index-2 left-orderable (hence diffuse) normal subgroup, yet
  fails `UniqueProds`.
* `UPMech.Barriers.leftOrderable_of_invariant_biOrder_index_two` (Theorem 14): an index-2 normal
  subgroup with a `G`-conjugation-invariant left order forces `G` itself to be left-orderable and
  diffuse.
* `UPMech.Barriers.not_depthOne_of_dense_sl2C` (Theorem 15): no dense subgroup of `SL(2, ℂ)` with
  a nontrivial element of trace modulus `< 2` can satisfy depth-1 peak-freeness.
-/

@[expose] public section

namespace UPMech.Barriers

open Complex Matrix Finset UPMech UPMech.Game UPMech.SL2

/-! ### Part 1: Faithful affine model of Promislow's group and Theorem 13 -/

/-- Explicit 3-dimensional crystallographic ambient group `ℤ³ ⋊ (C₂ × C₂)`. -/
@[ext]
structure Aff3 where
  /-- Klein-four linear part `s ∈ {0, 1, 2, 3}`. -/
  s : Fin 4
  /-- First doubled coordinate. -/
  x : ℤ
  /-- Second doubled coordinate. -/
  y : ℤ
  /-- Third doubled coordinate. -/
  z : ℤ
  deriving DecidableEq

namespace Aff3

/-- Klein-four group addition on `Fin 4`. -/
def xor4 (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Sign of the linear action on the first coordinate. -/
def sx : Fin 4 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

/-- Sign of the linear action on the second coordinate. -/
def sy : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- Sign of the linear action on the third coordinate. -/
def sz : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

/-- Multiplication in `Aff3`. -/
def mul (g h : Aff3) : Aff3 :=
  ⟨xor4 g.s h.s, g.x + sx g.s * h.x, g.y + sy g.s * h.y, g.z + sz g.s * h.z⟩

/-- Identity in `Aff3`. -/
def one : Aff3 := ⟨0, 0, 0, 0⟩

/-- Inverse in `Aff3`. -/
def inv (g : Aff3) : Aff3 :=
  ⟨g.s, -(sx g.s * g.x), -(sy g.s * g.y), -(sz g.s * g.z)⟩

private lemma xor4_assoc (a b c : Fin 4) : xor4 (xor4 a b) c = xor4 a (xor4 b c) := by
  decide +revert
private lemma xor4_zero_left (a : Fin 4) : xor4 0 a = a := by decide +revert
private lemma xor4_zero_right (a : Fin 4) : xor4 a 0 = a := by decide +revert
private lemma xor4_self (a : Fin 4) : xor4 a a = 0 := by decide +revert
private lemma sx_xor4 (a b : Fin 4) : sx (xor4 a b) = sx a * sx b := by decide +revert
private lemma sy_xor4 (a b : Fin 4) : sy (xor4 a b) = sy a * sy b := by decide +revert
private lemma sz_xor4 (a b : Fin 4) : sz (xor4 a b) = sz a * sz b := by decide +revert

instance : Group Aff3 where
  mul := mul
  one := one
  inv := inv
  mul_assoc a b c := by
    apply Aff3.ext
    · exact xor4_assoc a.s b.s c.s
    · change a.x + sx a.s * b.x + sx (xor4 a.s b.s) * c.x = a.x + sx a.s * (b.x + sx b.s * c.x)
      rw [sx_xor4]; ring
    · change a.y + sy a.s * b.y + sy (xor4 a.s b.s) * c.y = a.y + sy a.s * (b.y + sy b.s * c.y)
      rw [sy_xor4]; ring
    · change a.z + sz a.s * b.z + sz (xor4 a.s b.s) * c.z = a.z + sz a.s * (b.z + sz b.s * c.z)
      rw [sz_xor4]; ring
  one_mul a := by
    apply Aff3.ext
    · exact xor4_zero_left a.s
    · change 0 + 1 * a.x = a.x; ring
    · change 0 + 1 * a.y = a.y; ring
    · change 0 + 1 * a.z = a.z; ring
  mul_one a := by
    apply Aff3.ext
    · exact xor4_zero_right a.s
    · change a.x + sx a.s * 0 = a.x; ring
    · change a.y + sy a.s * 0 = a.y; ring
    · change a.z + sz a.s * 0 = a.z; ring
  inv_mul_cancel a := by
    apply Aff3.ext
    · exact xor4_self a.s
    · change -(sx a.s * a.x) + sx a.s * a.x = 0; ring
    · change -(sy a.s * a.y) + sy a.s * a.y = 0; ring
    · change -(sz a.s * a.z) + sz a.s * a.z = 0; ring

@[simp] lemma mul_s (a b : Aff3) : (a * b).s = xor4 a.s b.s := rfl
@[simp] lemma mul_x (a b : Aff3) : (a * b).x = a.x + sx a.s * b.x := rfl
@[simp] lemma mul_y (a b : Aff3) : (a * b).y = a.y + sy a.s * b.y := rfl
@[simp] lemma mul_z (a b : Aff3) : (a * b).z = a.z + sz a.s * b.z := rfl
@[simp] lemma one_s : (1 : Aff3).s = 0 := rfl
@[simp] lemma one_x : (1 : Aff3).x = 0 := rfl
@[simp] lemma one_y : (1 : Aff3).y = 0 := rfl
@[simp] lemma one_z : (1 : Aff3).z = 0 := rfl
@[simp] lemma inv_s (a : Aff3) : (a⁻¹).s = a.s := rfl
@[simp] lemma inv_x (a : Aff3) : (a⁻¹).x = -(sx a.s * a.x) := rfl
@[simp] lemma inv_y (a : Aff3) : (a⁻¹).y = -(sy a.s * a.y) := rfl
@[simp] lemma inv_z (a : Aff3) : (a⁻¹).z = -(sz a.s * a.z) := rfl

/-- First Promislow generator `a = (1, 1, 1, 0)` in `Aff3`. -/
def genA : Aff3 := ⟨1, 1, 1, 0⟩

/-- Second Promislow generator `b = (2, 0, 1, 1)` in `Aff3`. -/
def genB : Aff3 := ⟨2, 0, 1, 1⟩

lemma zpow_pure (x y z n : ℤ) :
    (⟨0, x, y, z⟩ : Aff3) ^ n = ⟨0, n * x, n * y, n * z⟩ := by
  have hnat : ∀ m : ℕ,
      (⟨0, x, y, z⟩ : Aff3) ^ m = ⟨0, (m : ℤ) * x, (m : ℤ) * y, (m : ℤ) * z⟩ := by
    intro m
    induction m with
    | zero => rw [pow_zero]; apply Aff3.ext <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      apply Aff3.ext
      · exact xor4_zero_left 0
      · simp [sx]; ring
      · simp [sy]; ring
      · simp [sz]; ring
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc, hnat (m + 1)]
    apply Aff3.ext
    · rfl
    · simp [sx, Int.negSucc_eq]; ring
    · simp [sy, Int.negSucc_eq]; ring
    · simp [sz, Int.negSucc_eq]; ring

/-- Second bit of the Klein-four linear part `Aff3 →* Multiplicative (ZMod 2)`. -/
def bit2 : Aff3 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (if g.s = 2 ∨ g.s = 3 then (1 : ZMod 2) else 0)
  map_one' := rfl
  map_mul' g h := by
    have haux : ∀ a b : Fin 4,
        Multiplicative.ofAdd (if xor4 a b = 2 ∨ xor4 a b = 3 then (1 : ZMod 2) else 0) =
          Multiplicative.ofAdd (if a = 2 ∨ a = 3 then (1 : ZMod 2) else 0) *
          Multiplicative.ofAdd (if b = 2 ∨ b = 3 then (1 : ZMod 2) else 0) := by
      decide
    exact haux g.s h.s

end Aff3

/-! #### Faithful representation `PromislowG →* Aff3` and normal form -/

/-- Generator map from `PromislowGen` into `Aff3`. -/
def pGenAff : PromislowGen → Aff3
  | PromislowGen.a => Aff3.genA
  | PromislowGen.b => Aff3.genB

/-- The defining relators of `PromislowG` vanish in `Aff3`. -/
lemma pGenAff_rels (w : FreeGroup PromislowGen) (hw : w ∈ promislowRels) :
    FreeGroup.lift pGenAff w = 1 := by
  have ha : FreeGroup.lift pGenAff (FreeGroup.of PromislowGen.a) = Aff3.genA :=
    FreeGroup.lift_apply_of
  have hb : FreeGroup.lift pGenAff (FreeGroup.of PromislowGen.b) = Aff3.genB :=
    FreeGroup.lift_apply_of
  rcases hw with rfl | rfl <;> simp only [map_mul, map_inv, ha, hb] <;> decide

/-- Faithful affine homomorphism `PromislowG →* Aff3`. -/
def promislowToAff : PromislowG →* Aff3 :=
  PresentedGroup.toGroup pGenAff_rels

private def pA : PromislowG := PresentedGroup.of PromislowGen.a
private def pB : PromislowG := PresentedGroup.of PromislowGen.b
private def pX : PromislowG := pA * pA
private def pY : PromislowG := pB * pB
private def pZ : PromislowG := pA * pB * pA * pB

private lemma promislowToAff_pA : promislowToAff pA = Aff3.genA := by
  change PresentedGroup.toGroup pGenAff_rels (PresentedGroup.of PromislowGen.a) = pGenAff PromislowGen.a
  exact PresentedGroup.toGroup.of pGenAff_rels

private lemma promislowToAff_pB : promislowToAff pB = Aff3.genB := by
  change PresentedGroup.toGroup pGenAff_rels (PresentedGroup.of PromislowGen.b) = pGenAff PromislowGen.b
  exact PresentedGroup.toGroup.of pGenAff_rels

private lemma promislowToAff_pX : promislowToAff pX = ⟨0, 2, 0, 0⟩ := by
  simp only [pX, map_mul, promislowToAff_pA]; decide

private lemma promislowToAff_pY : promislowToAff pY = ⟨0, 0, 2, 0⟩ := by
  simp only [pY, map_mul, promislowToAff_pB]; decide

private lemma promislowToAff_pZ : promislowToAff pZ = ⟨0, 0, 0, -2⟩ := by
  simp only [pZ, map_mul, promislowToAff_pA, promislowToAff_pB]; decide

private lemma pRel1 : pA * pY * pA⁻¹ * pY = 1 := by
  have h : PresentedGroup.mk promislowRels
      (FreeGroup.of PromislowGen.a * FreeGroup.of PromislowGen.b * FreeGroup.of PromislowGen.b *
        (FreeGroup.of PromislowGen.a)⁻¹ * FreeGroup.of PromislowGen.b *
        FreeGroup.of PromislowGen.b) = 1 :=
    PresentedGroup.one_of_mem (Or.inl rfl)
  simp only [map_mul, map_inv] at h
  change pA * (pB * pB) * pA⁻¹ * (pB * pB) = 1
  simpa only [pA, pB, PresentedGroup.of, mul_assoc] using h

private lemma pRel2 : pB * pX * pB⁻¹ * pX = 1 := by
  have h : PresentedGroup.mk promislowRels
      (FreeGroup.of PromislowGen.b * FreeGroup.of PromislowGen.a * FreeGroup.of PromislowGen.a *
        (FreeGroup.of PromislowGen.b)⁻¹ * FreeGroup.of PromislowGen.a *
        FreeGroup.of PromislowGen.a) = 1 :=
    PresentedGroup.one_of_mem (Or.inr rfl)
  simp only [map_mul, map_inv] at h
  change pB * (pA * pA) * pB⁻¹ * (pA * pA) = 1
  simpa only [pA, pB, PresentedGroup.of, mul_assoc] using h

private lemma pA_conj_pY : pA * pY * pA⁻¹ = pY⁻¹ := eq_inv_of_mul_eq_one_left pRel1
private lemma pB_conj_pX : pB * pX * pB⁻¹ = pX⁻¹ := eq_inv_of_mul_eq_one_left pRel2

private lemma pA_mul_pY : pA * pY = pY⁻¹ * pA := by
  calc pA * pY = (pA * pY * pA⁻¹) * pA := by group
    _ = pY⁻¹ * pA := by rw [pA_conj_pY]

private lemma pX_mul_pB : pX * pB = pB * pX⁻¹ := by
  have h1 := congrArg (fun g ↦ pB⁻¹ * g * pB) pB_conj_pX
  have h2 : pX = pB⁻¹ * pX⁻¹ * pB := by simpa [mul_assoc] using h1
  have h3 := congrArg Inv.inv h2
  have h4 : pB⁻¹ * pX * pB = pX⁻¹ := by simpa [mul_assoc] using h3.symm
  calc pX * pB = pB * (pB⁻¹ * pX * pB) := by group
    _ = pB * pX⁻¹ := by rw [h4]

private lemma pY_mul_pA : pY * pA = pA * pY⁻¹ := by
  have h1 := congrArg (fun g ↦ pA⁻¹ * g * pA) pA_conj_pY
  have h2 : pY = pA⁻¹ * pY⁻¹ * pA := by simpa [mul_assoc] using h1
  have h3 := congrArg Inv.inv h2
  have h4 : pA⁻¹ * pY * pA = pY⁻¹ := by simpa [mul_assoc] using h3.symm
  calc pY * pA = pA * (pA⁻¹ * pY * pA) := by group
    _ = pA * pY⁻¹ := by rw [h4]

private lemma pA_conj_pZ : pA * pZ * pA⁻¹ = pZ⁻¹ := by
  have h1 : pA * pZ * pA⁻¹ = pB * pA⁻¹ * pB * pA⁻¹ := by
    calc pA * (pA * pB * pA * pB) * pA⁻¹
        = (pX * pB) * pA * pB * pA⁻¹ := by dsimp only [pX]; group
      _ = (pB * pX⁻¹) * pA * pB * pA⁻¹ := by rw [pX_mul_pB]
      _ = pB * pA⁻¹ * pB * pA⁻¹ := by dsimp only [pX]; group
  have h2 : pB * pA⁻¹ * pB = pB⁻¹ * pA⁻¹ * pB⁻¹ := by
    have hya : pA⁻¹ * pY = pY⁻¹ * pA⁻¹ := by
      calc pA⁻¹ * pY = pA⁻¹ * (pY * pA) * pA⁻¹ := by group
        _ = pA⁻¹ * (pA * pY⁻¹) * pA⁻¹ := by rw [pY_mul_pA]
        _ = pY⁻¹ * pA⁻¹ := by group
    calc pB * pA⁻¹ * pB = pB * (pA⁻¹ * pY) * pB⁻¹ := by dsimp only [pY]; group
      _ = pB * (pY⁻¹ * pA⁻¹) * pB⁻¹ := by rw [hya]
      _ = pB⁻¹ * pA⁻¹ * pB⁻¹ := by dsimp only [pY]; group
  rw [h1, h2]
  dsimp only [pZ]; group

private lemma pB_conj_pZ : pB * pZ * pB⁻¹ = pZ⁻¹ := by
  have h1 : pA⁻¹ * pZ * pA = pZ⁻¹ := by
    have := congrArg (fun g ↦ pA⁻¹ * g * pA) pA_conj_pZ
    have h2 : pZ = pA⁻¹ * pZ⁻¹ * pA := by simpa [mul_assoc] using this
    have h3 := congrArg Inv.inv h2
    simpa [mul_assoc] using h3.symm
  calc pB * pZ * pB⁻¹ = pB * (pA * pB * pA * pB) * pB⁻¹ := rfl
    _ = pA⁻¹ * (pA * pB * pA * pB) * pA := by group
    _ = pA⁻¹ * pZ * pA := rfl
    _ = pZ⁻¹ := h1

private lemma pA_mul_pZ : pA * pZ = pZ⁻¹ * pA := by
  calc pA * pZ = (pA * pZ * pA⁻¹) * pA := by group
    _ = pZ⁻¹ * pA := by rw [pA_conj_pZ]

private lemma pB_mul_pZ : pB * pZ = pZ⁻¹ * pB := by
  calc pB * pZ = (pB * pZ * pB⁻¹) * pB := by group
    _ = pZ⁻¹ * pB := by rw [pB_conj_pZ]

private lemma pX_comm_pY : Commute pX pY := by
  show pX * pY = pY * pX
  calc pX * pY = pA * (pA * pY) := by dsimp only [pX]; group
    _ = pA * (pY⁻¹ * pA) := by rw [pA_mul_pY]
    _ = (pA * pY⁻¹ * pA⁻¹) * pX := by dsimp only [pX]; group
    _ = pY * pX := by
      have : pA * pY⁻¹ * pA⁻¹ = pY := by
        have := congrArg Inv.inv pA_conj_pY; simpa [mul_assoc] using this
      rw [this]

private lemma pX_comm_pZ : Commute pX pZ := by
  show pX * pZ = pZ * pX
  calc pX * pZ = pA * (pA * pZ) := by dsimp only [pX]; group
    _ = pA * (pZ⁻¹ * pA) := by rw [pA_mul_pZ]
    _ = (pA * pZ⁻¹ * pA⁻¹) * pX := by dsimp only [pX]; group
    _ = pZ * pX := by
      have : pA * pZ⁻¹ * pA⁻¹ = pZ := by
        have := congrArg Inv.inv pA_conj_pZ; simpa [mul_assoc] using this
      rw [this]

private lemma pY_comm_pZ : Commute pY pZ := by
  show pY * pZ = pZ * pY
  calc pY * pZ = pB * (pB * pZ) := by dsimp only [pY]; group
    _ = pB * (pZ⁻¹ * pB) := by rw [pB_mul_pZ]
    _ = (pB * pZ⁻¹ * pB⁻¹) * pY := by dsimp only [pY]; group
    _ = pZ * pY := by
      have : pB * pZ⁻¹ * pB⁻¹ = pZ := by
        have := congrArg Inv.inv pB_conj_pZ; simpa [mul_assoc] using this
      rw [this]

private lemma pB_mul_pA : pB * pA = pX⁻¹ * pY * pZ⁻¹ * (pA * pB) := by
  have h1 : pB * pA * pB * pA = pZ⁻¹ := by
    have := pB_conj_pZ
    dsimp only [pZ] at this ⊢
    simpa [mul_assoc] using this
  have h2 : pB * pA = pZ⁻¹ * pA⁻¹ * pB⁻¹ := by
    calc pB * pA = (pB * pA * pB * pA) * pA⁻¹ * pB⁻¹ := by group
      _ = pZ⁻¹ * pA⁻¹ * pB⁻¹ := by rw [h1]
  have h3 : pA⁻¹ * pB⁻¹ = pX⁻¹ * pY * (pA * pB) := by
    have hya : pA * pY⁻¹ = pY * pA := by
      have h' := congrArg Inv.inv pA_conj_pY
      have h'' : pA * pY⁻¹ * pA⁻¹ = pY := by simpa [mul_assoc] using h'
      calc pA * pY⁻¹ = (pA * pY⁻¹ * pA⁻¹) * pA := by group
        _ = pY * pA := by rw [h'']
    calc pA⁻¹ * pB⁻¹ = pX⁻¹ * (pA * pY⁻¹) * pB := by dsimp only [pX, pY]; group
      _ = pX⁻¹ * (pY * pA) * pB := by rw [hya]
      _ = pX⁻¹ * pY * (pA * pB) := by group
  rw [h2, mul_assoc, h3]
  have hx : Commute pZ⁻¹ pX⁻¹ := pX_comm_pZ.symm.inv_left.inv_right
  have hy : Commute pZ⁻¹ pY := pY_comm_pZ.symm.inv_left
  calc pZ⁻¹ * (pX⁻¹ * pY * (pA * pB))
      = (pZ⁻¹ * pX⁻¹) * pY * (pA * pB) := by group
    _ = pX⁻¹ * (pZ⁻¹ * pY) * (pA * pB) := by rw [hx.eq]; group
    _ = pX⁻¹ * pY * pZ⁻¹ * (pA * pB) := by rw [hy.eq]; group

/-- Normal form `X^i Y^j Z^k r` (`r ∈ {1, a, b, ab}`) in `PromislowG`. -/
private def pNormal (i j k : ℤ) : Fin 4 → PromislowG
  | 0 => pX ^ i * pY ^ j * pZ ^ k
  | 1 => pX ^ i * pY ^ j * pZ ^ k * pA
  | 2 => pX ^ i * pY ^ j * pZ ^ k * pB
  | 3 => pX ^ i * pY ^ j * pZ ^ k * (pA * pB)

private lemma pA_conj_zpow (i j k : ℤ) :
    pA * (pX ^ i * pY ^ j * pZ ^ k) = pX ^ i * pY ^ (-j) * pZ ^ (-k) * pA := by
  have hx : pA * pX ^ i = pX ^ i * pA := by
    have hc : Commute pA pX := by show pA * (pA * pA) = pA * pA * pA; group
    exact (hc.zpow_right i).eq
  have hy : pA * pY ^ j = pY ^ (-j) * pA := by
    have : pA * pY ^ j * pA⁻¹ = (pA * pY * pA⁻¹) ^ j := by
      simpa using (MulAut.conj pA).map_zpow pY j
    rw [pA_conj_pY, inv_zpow, ← zpow_neg] at this
    calc pA * pY ^ j = (pA * pY ^ j * pA⁻¹) * pA := by group
      _ = pY ^ (-j) * pA := by rw [this]
  have hz : pA * pZ ^ k = pZ ^ (-k) * pA := by
    have : pA * pZ ^ k * pA⁻¹ = (pA * pZ * pA⁻¹) ^ k := by
      simpa using (MulAut.conj pA).map_zpow pZ k
    rw [pA_conj_pZ, inv_zpow, ← zpow_neg] at this
    calc pA * pZ ^ k = (pA * pZ ^ k * pA⁻¹) * pA := by group
      _ = pZ ^ (-k) * pA := by rw [this]
  calc pA * (pX ^ i * pY ^ j * pZ ^ k)
      = (pA * pX ^ i) * pY ^ j * pZ ^ k := by group
    _ = pX ^ i * (pA * pY ^ j) * pZ ^ k := by rw [hx]; group
    _ = pX ^ i * pY ^ (-j) * (pA * pZ ^ k) := by rw [hy]; group
    _ = pX ^ i * pY ^ (-j) * pZ ^ (-k) * pA := by rw [hz]; group

private lemma pB_conj_zpow (i j k : ℤ) :
    pB * (pX ^ i * pY ^ j * pZ ^ k) = pX ^ (-i) * pY ^ j * pZ ^ (-k) * pB := by
  have hx : pB * pX ^ i = pX ^ (-i) * pB := by
    have : pB * pX ^ i * pB⁻¹ = (pB * pX * pB⁻¹) ^ i := by
      simpa using (MulAut.conj pB).map_zpow pX i
    rw [pB_conj_pX, inv_zpow, ← zpow_neg] at this
    calc pB * pX ^ i = (pB * pX ^ i * pB⁻¹) * pB := by group
      _ = pX ^ (-i) * pB := by rw [this]
  have hy : pB * pY ^ j = pY ^ j * pB := by
    have hc : Commute pB pY := by show pB * (pB * pB) = pB * pB * pB; group
    exact (hc.zpow_right j).eq
  have hz : pB * pZ ^ k = pZ ^ (-k) * pB := by
    have : pB * pZ ^ k * pB⁻¹ = (pB * pZ * pB⁻¹) ^ k := by
      simpa using (MulAut.conj pB).map_zpow pZ k
    rw [pB_conj_pZ, inv_zpow, ← zpow_neg] at this
    calc pB * pZ ^ k = (pB * pZ ^ k * pB⁻¹) * pB := by group
      _ = pZ ^ (-k) * pB := by rw [this]
  calc pB * (pX ^ i * pY ^ j * pZ ^ k)
      = (pB * pX ^ i) * pY ^ j * pZ ^ k := by group
    _ = pX ^ (-i) * (pB * pY ^ j) * pZ ^ k := by rw [hx]; group
    _ = pX ^ (-i) * pY ^ j * (pB * pZ ^ k) := by rw [hy]; group
    _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) * pB := by rw [hz]; group

private lemma pXYZ_mul (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    (pX ^ i₁ * pY ^ j₁ * pZ ^ k₁) * (pX ^ i₂ * pY ^ j₂ * pZ ^ k₂) =
      pX ^ (i₁ + i₂) * pY ^ (j₁ + j₂) * pZ ^ (k₁ + k₂) := by
  have hxy : Commute (pY ^ j₁) (pX ^ i₂) := (pX_comm_pY.symm.zpow_left j₁).zpow_right i₂
  have hxz : Commute (pZ ^ k₁) (pX ^ i₂) := (pX_comm_pZ.symm.zpow_left k₁).zpow_right i₂
  have hyz : Commute (pZ ^ k₁) (pY ^ j₂) := (pY_comm_pZ.symm.zpow_left k₁).zpow_right j₂
  calc (pX ^ i₁ * pY ^ j₁ * pZ ^ k₁) * (pX ^ i₂ * pY ^ j₂ * pZ ^ k₂)
      = pX ^ i₁ * pY ^ j₁ * (pZ ^ k₁ * pX ^ i₂) * pY ^ j₂ * pZ ^ k₂ := by group
    _ = pX ^ i₁ * (pY ^ j₁ * pX ^ i₂) * (pZ ^ k₁ * pY ^ j₂) * pZ ^ k₂ := by
      rw [hxz.eq]; group
    _ = (pX ^ i₁ * pX ^ i₂) * (pY ^ j₁ * pY ^ j₂) * (pZ ^ k₁ * pZ ^ k₂) := by
      rw [hxy.eq, hyz.eq]; group
    _ = pX ^ (i₁ + i₂) * pY ^ (j₁ + j₂) * pZ ^ (k₁ + k₂) := by
      rw [← zpow_add, ← zpow_add, ← zpow_add]

private lemma exists_pNormal (g : PromislowG) :
    ∃ i j k : ℤ, ∃ r : Fin 4, g = pNormal i j k r := by
  let S : Set PromislowG := {x | ∃ i j k : ℤ, ∃ r : Fin 4, x = pNormal i j k r}
  have hmul_pX : ∀ (n : ℤ) (x : PromislowG), x ∈ S → pX ^ n * x ∈ S := by
    rintro n _ ⟨i, j, k, r, rfl⟩
    refine ⟨n + i, j, k, r, ?_⟩
    fin_cases r <;> simp only [pNormal, ← mul_assoc, ← zpow_add]
  have hmul_pY : ∀ (n : ℤ) (x : PromislowG), x ∈ S → pY ^ n * x ∈ S := by
    rintro n _ ⟨i, j, k, r, rfl⟩
    refine ⟨i, n + j, k, r, ?_⟩
    have hmul : pY ^ n * (pX ^ i * pY ^ j * pZ ^ k) = pX ^ i * pY ^ (n + j) * pZ ^ k := by
      simpa [zpow_zero] using pXYZ_mul 0 n 0 i j k
    fin_cases r <;> simp only [pNormal, ← mul_assoc, hmul]
  have hmul_pA : ∀ x ∈ S, pA * x ∈ S := by
    rintro _ ⟨i, j, k, r, rfl⟩
    fin_cases r
    · refine ⟨i, -j, -k, 1, ?_⟩
      simpa [pNormal] using pA_conj_zpow i j k
    · refine ⟨i + 1, -j, -k, 0, ?_⟩
      change pA * (pX ^ i * pY ^ j * pZ ^ k * pA) = pX ^ (i + 1) * pY ^ (-j) * pZ ^ (-k)
      rw [← mul_assoc, pA_conj_zpow, mul_assoc, show pA * pA = pX from rfl]
      simpa [zpow_one, zpow_zero] using pXYZ_mul i (-j) (-k) 1 0 0
    · refine ⟨i, -j, -k, 3, ?_⟩
      change pA * (pX ^ i * pY ^ j * pZ ^ k * pB) = pX ^ i * pY ^ (-j) * pZ ^ (-k) * (pA * pB)
      rw [← mul_assoc, pA_conj_zpow, mul_assoc]
    · refine ⟨i + 1, -j, -k, 2, ?_⟩
      change pA * (pX ^ i * pY ^ j * pZ ^ k * (pA * pB)) =
        pX ^ (i + 1) * pY ^ (-j) * pZ ^ (-k) * pB
      rw [← mul_assoc, pA_conj_zpow, mul_assoc, ← mul_assoc pA pA pB,
        show pA * pA = pX from rfl, ← mul_assoc]
      have hmul := pXYZ_mul i (-j) (-k) 1 0 0
      simp only [zpow_one, zpow_zero, mul_one, add_zero] at hmul
      rw [hmul]
  have hmul_pB : ∀ x ∈ S, pB * x ∈ S := by
    rintro _ ⟨i, j, k, r, rfl⟩
    fin_cases r
    · refine ⟨-i, j, -k, 2, ?_⟩
      simpa [pNormal] using pB_conj_zpow i j k
    · refine ⟨-i - 1, j + 1, -k - 1, 3, ?_⟩
      change pB * (pX ^ i * pY ^ j * pZ ^ k * pA) =
        pX ^ (-i - 1) * pY ^ (j + 1) * pZ ^ (-k - 1) * (pA * pB)
      rw [← mul_assoc, pB_conj_zpow, mul_assoc, pB_mul_pA, ← mul_assoc]
      have hmul := pXYZ_mul (-i) j (-k) (-1) 1 (-1)
      simp only [zpow_neg_one, zpow_one] at hmul
      simpa [sub_eq_add_neg] using congrArg (· * (pA * pB)) hmul
    · refine ⟨-i, j + 1, -k, 0, ?_⟩
      change pB * (pX ^ i * pY ^ j * pZ ^ k * pB) = pX ^ (-i) * pY ^ (j + 1) * pZ ^ (-k)
      rw [← mul_assoc, pB_conj_zpow, mul_assoc, show pB * pB = pY from rfl]
      simpa [zpow_one, zpow_zero] using pXYZ_mul (-i) j (-k) 0 1 0
    · refine ⟨-i - 1, j, -k - 1, 1, ?_⟩
      change pB * (pX ^ i * pY ^ j * pZ ^ k * (pA * pB)) =
        pX ^ (-i - 1) * pY ^ j * pZ ^ (-k - 1) * pA
      have hbab : pB * (pA * pB) = pX⁻¹ * pZ⁻¹ * pA := by
        have hstep : pB * (pA * pB) = pX⁻¹ * pY * pZ⁻¹ * (pA * pY) := by
          calc pB * (pA * pB) = (pB * pA) * pB := by group
            _ = (pX⁻¹ * pY * pZ⁻¹ * (pA * pB)) * pB := by rw [pB_mul_pA]
            _ = pX⁻¹ * pY * pZ⁻¹ * (pA * (pB * pB)) := by group
            _ = pX⁻¹ * pY * pZ⁻¹ * (pA * pY) := rfl
        rw [hstep, pA_mul_pY]
        have hyz : Commute pZ⁻¹ pY⁻¹ := pY_comm_pZ.symm.inv_left.inv_right
        calc pX⁻¹ * pY * pZ⁻¹ * (pY⁻¹ * pA)
            = pX⁻¹ * pY * (pZ⁻¹ * pY⁻¹) * pA := by group
          _ = pX⁻¹ * (pY * pY⁻¹) * pZ⁻¹ * pA := by rw [hyz.eq]; group
          _ = pX⁻¹ * pZ⁻¹ * pA := by group
      rw [← mul_assoc, pB_conj_zpow, mul_assoc, hbab, ← mul_assoc]
      have hmul := pXYZ_mul (-i) j (-k) (-1) 0 (-1)
      simp only [zpow_neg_one, zpow_zero, mul_one, add_zero] at hmul
      simpa [sub_eq_add_neg] using congrArg (· * pA) hmul
  have hmul_pAinv : ∀ x ∈ S, pA⁻¹ * x ∈ S := fun x hx ↦ by
    have : pA⁻¹ * x = pX ^ (-1 : ℤ) * (pA * x) := by dsimp only [pX]; group
    rw [this]; exact hmul_pX (-1) _ (hmul_pA x hx)
  have hmul_pBinv : ∀ x ∈ S, pB⁻¹ * x ∈ S := fun x hx ↦ by
    have : pB⁻¹ * x = pY ^ (-1 : ℤ) * (pB * x) := by dsimp only [pY]; group
    rw [this]; exact hmul_pY (-1) _ (hmul_pB x hx)
  -- Stabilizer subgroup `Stab(S)` contains `pA` and `pB`, hence equals `⊤`.
  let Stab : Subgroup PromislowG :=
    { carrier := {h | ∀ x, x ∈ S ↔ h * x ∈ S}
      one_mem' := fun x ↦ by rw [one_mul]
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ x ↦ by rw [mul_assoc]; exact (hh₂ x).trans (hh₁ (h₂ * x))
      inv_mem' := fun {h} hh x ↦ by
        have h' := hh (h⁻¹ * x)
        rw [mul_inv_cancel_left] at h'
        exact h'.symm }
  have hg_mem : g ∈ Stab := by
    apply PresentedGroup.generated_by
    intro gen
    cases gen with
    | a =>
      intro x
      exact ⟨hmul_pA x, fun hax ↦ by simpa using hmul_pAinv (pA * x) hax⟩
    | b =>
      intro x
      exact ⟨hmul_pB x, fun hbx ↦ by simpa using hmul_pBinv (pB * x) hbx⟩
  have h1S : (1 : PromislowG) ∈ S := ⟨0, 0, 0, 0, by simp [pNormal]⟩
  have hgS : g ∈ S := by simpa using (hg_mem 1).mp h1S
  exact hgS

/-- Evaluate normal-form coordinates into `Aff3`. -/
def evalAff (c : ℤ × ℤ × ℤ × Fin 4) : Aff3 :=
  match c.2.2.2 with
  | 0 => ⟨0, 2 * c.1, 2 * c.2.1, -2 * c.2.2.1⟩
  | 1 => ⟨1, 2 * c.1 + 1, 2 * c.2.1 + 1, -2 * c.2.2.1⟩
  | 2 => ⟨2, 2 * c.1, 2 * c.2.1 + 1, -2 * c.2.2.1 + 1⟩
  | 3 => ⟨3, 2 * c.1 + 1, 2 * c.2.1, -2 * c.2.2.1 - 1⟩

private lemma promislowToAff_pNormal (i j k : ℤ) (r : Fin 4) :
    promislowToAff (pNormal i j k r) = evalAff (i, j, k, r) := by
  have hxyz : promislowToAff (pX ^ i * pY ^ j * pZ ^ k) = ⟨0, 2 * i, 2 * j, -2 * k⟩ := by
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, promislowToAff_pX, promislowToAff_pY,
      promislowToAff_pZ, Aff3.zpow_pure, Aff3.zpow_pure, Aff3.zpow_pure]
    apply Aff3.ext <;> simp [Aff3.sx, Aff3.sy, Aff3.sz, Aff3.xor4] <;> ring
  fin_cases r
  · exact hxyz
  · change promislowToAff ((pX ^ i * pY ^ j * pZ ^ k) * pA) = _
    rw [map_mul, hxyz, promislowToAff_pA]
    apply Aff3.ext <;> simp [Aff3.genA, Aff3.sx, Aff3.sy, Aff3.sz, Aff3.xor4, evalAff]
  · change promislowToAff ((pX ^ i * pY ^ j * pZ ^ k) * pB) = _
    rw [map_mul, hxyz, promislowToAff_pB]
    apply Aff3.ext <;> simp [Aff3.genB, Aff3.sx, Aff3.sy, Aff3.sz, Aff3.xor4, evalAff]
  · change promislowToAff ((pX ^ i * pY ^ j * pZ ^ k) * (pA * pB)) = _
    rw [map_mul, hxyz, map_mul, promislowToAff_pA, promislowToAff_pB]
    apply Aff3.ext <;> simp [Aff3.genA, Aff3.genB, Aff3.sx, Aff3.sy, Aff3.sz, Aff3.xor4, evalAff] <;>
      ring

private lemma evalAff_injective : Function.Injective evalAff := by
  rintro ⟨i₁, j₁, k₁, r₁⟩ ⟨i₂, j₂, k₂, r₂⟩ heq
  have hs : r₁ = r₂ := by
    fin_cases r₁ <;> fin_cases r₂ <;> simp [evalAff] at heq <;> rfl
  subst hs
  rcases r₁ with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ =>
    have hx : 2 * i₁ = 2 * i₂ := congrArg Aff3.x heq
    have hy : 2 * j₁ = 2 * j₂ := congrArg Aff3.y heq
    have hz : -2 * k₁ = -2 * k₂ := congrArg Aff3.z heq
    have hi : i₁ = i₂ := by omega
    have hj : j₁ = j₂ := by omega
    have hk : k₁ = k₂ := by omega
    subst hi; subst hj; subst hk; rfl
  | 1, _ =>
    have hx : 2 * i₁ + 1 = 2 * i₂ + 1 := congrArg Aff3.x heq
    have hy : 2 * j₁ + 1 = 2 * j₂ + 1 := congrArg Aff3.y heq
    have hz : -2 * k₁ = -2 * k₂ := congrArg Aff3.z heq
    have hi : i₁ = i₂ := by omega
    have hj : j₁ = j₂ := by omega
    have hk : k₁ = k₂ := by omega
    subst hi; subst hj; subst hk; rfl
  | 2, _ =>
    have hx : 2 * i₁ = 2 * i₂ := congrArg Aff3.x heq
    have hy : 2 * j₁ + 1 = 2 * j₂ + 1 := congrArg Aff3.y heq
    have hz : -2 * k₁ + 1 = -2 * k₂ + 1 := congrArg Aff3.z heq
    have hi : i₁ = i₂ := by omega
    have hj : j₁ = j₂ := by omega
    have hk : k₁ = k₂ := by omega
    subst hi; subst hj; subst hk; rfl
  | 3, _ =>
    have hx : 2 * i₁ + 1 = 2 * i₂ + 1 := congrArg Aff3.x heq
    have hy : 2 * j₁ = 2 * j₂ := congrArg Aff3.y heq
    have hz : -2 * k₁ - 1 = -2 * k₂ - 1 := congrArg Aff3.z heq
    have hi : i₁ = i₂ := by omega
    have hj : j₁ = j₂ := by omega
    have hk : k₁ = k₂ := by omega
    subst hi; subst hj; subst hk; rfl

/-- Faithfulness: `promislowToAff : PromislowG →* Aff3` is injective. -/
lemma promislowToAff_injective : Function.Injective promislowToAff := by
  intro g₁ g₂ heq
  obtain ⟨i₁, j₁, k₁, r₁, rfl⟩ := exists_pNormal g₁
  obtain ⟨i₂, j₂, k₂, r₂, rfl⟩ := exists_pNormal g₂
  rw [promislowToAff_pNormal, promislowToAff_pNormal] at heq
  have h := evalAff_injective heq
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-! #### Torsion-freeness, index-2 left-orderable subgroup, and `12 × 12` non-UP witness -/

private lemma promislow_torsionFree : IsMulTorsionFree PromislowG where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : PromislowG := a * b⁻¹
    have hgn : g ^ n = 1 := by
      have hcomm : Commute a b⁻¹ := hab.inv_right
      rw [hcomm.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hg1 : g = 1 := by
      apply promislowToAff_injective
      rw [map_one]
      obtain ⟨i, j, k, r, hgr⟩ := exists_pNormal g
      have haff : promislowToAff g = evalAff (i, j, k, r) := by
        rw [hgr, promislowToAff_pNormal]
      have hgn2 : (promislowToAff g ^ 2) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hgn, map_one, one_pow]
      have hsq_pure : evalAff (i, j, k, r) ^ 2 =
          match r with
          | 0 => ⟨0, 4 * i, 4 * j, -4 * k⟩
          | 1 => ⟨0, 4 * i + 2, 0, 0⟩
          | 2 => ⟨0, 0, 4 * j + 2, 0⟩
          | 3 => ⟨0, 0, 0, -4 * k - 2⟩ := by
        rw [pow_two]
        fin_cases r <;> apply Aff3.ext <;>
          simp [evalAff, Aff3.xor4, Aff3.sx, Aff3.sy, Aff3.sz] <;> ring
      rw [haff, hsq_pure] at hgn2
      fin_cases r
      · simp only [Fin.zero_eta, Fin.isValue] at hgn2 ⊢
        have hz := Aff3.zpow_pure (4 * i) (4 * j) (-4 * k) (n : ℤ)
        rw [zpow_natCast] at hz
        rw [hz] at hgn2
        have hx : (n : ℤ) * (4 * i) = 0 := congrArg Aff3.x hgn2
        have hy : (n : ℤ) * (4 * j) = 0 := congrArg Aff3.y hgn2
        have hz' : (n : ℤ) * (-4 * k) = 0 := congrArg Aff3.z hgn2
        have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hi : i = 0 := by rcases mul_eq_zero.mp hx with h | h <;> [exact (hn' h).elim; omega]
        have hj : j = 0 := by rcases mul_eq_zero.mp hy with h | h <;> [exact (hn' h).elim; omega]
        have hk : k = 0 := by rcases mul_eq_zero.mp hz' with h | h <;> [exact (hn' h).elim; omega]
        rw [haff, hi, hj, hk]; rfl
      · simp only [Fin.mk_one, Fin.isValue] at hgn2
        have hz := Aff3.zpow_pure (4 * i + 2) 0 0 (n : ℤ)
        rw [zpow_natCast] at hz; rw [hz] at hgn2
        have hx : (n : ℤ) * (4 * i + 2) = 0 := congrArg Aff3.x hgn2
        have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rcases mul_eq_zero.mp hx with h | h
        · exact (hn' h).elim
        · omega
      · simp only [Fin.reduceFinMk, Fin.isValue] at hgn2
        have hz := Aff3.zpow_pure 0 (4 * j + 2) 0 (n : ℤ)
        rw [zpow_natCast] at hz; rw [hz] at hgn2
        have hy : (n : ℤ) * (4 * j + 2) = 0 := congrArg Aff3.y hgn2
        have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rcases mul_eq_zero.mp hy with h | h
        · exact (hn' h).elim
        · omega
      · simp only [Fin.reduceFinMk, Fin.isValue] at hgn2
        have hz := Aff3.zpow_pure 0 0 (-4 * k - 2) (n : ℤ)
        rw [zpow_natCast] at hz; rw [hz] at hgn2
        have hz' : (n : ℤ) * (-4 * k - 2) = 0 := congrArg Aff3.z hgn2
        have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rcases mul_eq_zero.mp hz' with h | h
        · exact (hn' h).elim
        · omega
    exact mul_inv_eq_one.mp hg1

private lemma bit2_comp_promislowToAff :
    Aff3.bit2.comp promislowToAff = promislowMod2 := by
  apply MonoidHom.ext
  intro g
  change g ∈ (Aff3.bit2.comp promislowToAff).eqLocus promislowMod2
  apply PresentedGroup.generated_by
  intro gen
  cases gen <;>
    (simp [MonoidHom.eqLocus, promislowToAff, promislowMod2, PresentedGroup.toGroup.of,
      pGenAff, promislowMod2Gen, Aff3.bit2, Aff3.genA, Aff3.genB]; rfl)

private lemma promislowIndex2_s_mem (g : promislowIndex2) :
    (promislowToAff g.1).s = 0 ∨ (promislowToAff g.1).s = 1 := by
  have hker : promislowMod2 g.1 = 1 := g.2
  rw [← bit2_comp_promislowToAff] at hker
  change Aff3.bit2 (promislowToAff g.1) = 1 at hker
  have haux : ∀ s : Fin 4,
      Multiplicative.ofAdd (if s = 2 ∨ s = 3 then (1 : ZMod 2) else 0) = 1 → s = 0 ∨ s = 1 := by
    decide
  exact haux (promislowToAff g.1).s hker

private lemma promislowIndex2_x_zero_s_zero (g : promislowIndex2)
    (hx : (promislowToAff g.1).x = 0) : (promislowToAff g.1).s = 0 := by
  obtain ⟨i, j, k, r, hr⟩ := exists_pNormal g.1
  have haff : promislowToAff g.1 = evalAff (i, j, k, r) := by rw [hr, promislowToAff_pNormal]
  have hs := promislowIndex2_s_mem g
  rw [haff] at hx hs ⊢
  fin_cases r <;> simp [evalAff] at hx hs ⊢ <;> omega

/-- Explicit left-invariant linear order on `promislowIndex2` via the short exact sequence
`1 → ℤ² → promislowIndex2 → ℤ → 1`. -/
private lemma promislowIndex2_leftOrderable : Collision.IsLeftOrderable promislowIndex2 := by
  classical
  let φ (g : promislowIndex2) : Aff3 := promislowToAff g.1
  have hφ_mul : ∀ g h : promislowIndex2, φ (g * h) = φ g * φ h := fun g h ↦
    map_mul promislowToAff g.1 h.1
  have hφ_inv : ∀ g : promislowIndex2, φ g⁻¹ = (φ g)⁻¹ := fun g ↦
    map_inv promislowToAff g.1
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (promislowToAff_injective h)
  have hφ_sx : ∀ g : promislowIndex2, Aff3.sx (φ g).s = 1 := fun g ↦ by
    rcases promislowIndex2_s_mem g with h | h <;> simp [φ, h, Aff3.sx]
  have hx_mul : ∀ g h : promislowIndex2, (φ (g * h)).x = (φ g).x + (φ h).x := fun g h ↦ by
    rw [hφ_mul, Aff3.mul_x, hφ_sx g, one_mul]
  have hx_inv : ∀ g : promislowIndex2, (φ g⁻¹).x = -(φ g).x := fun g ↦ by
    rw [hφ_inv, Aff3.inv_x, hφ_sx g, one_mul]
  let pos (d : promislowIndex2) : Prop :=
    0 < (φ d).x ∨ ((φ d).x = 0 ∧ (0 < (φ d).y ∨ ((φ d).y = 0 ∧ 0 < (φ d).z)))
  have hpos_not_one : ¬ pos 1 := by
    simp [pos, φ]
  have hpos_mul : ∀ a b : promislowIndex2, pos a → pos b → pos (a * b) := by
    intro a b ha hb
    rcases ha with hax | ⟨hax, hay⟩ <;> rcases hb with hbx | ⟨hbx, hby⟩
    · left; rw [hx_mul]; omega
    · left; rw [hx_mul]; omega
    · left; rw [hx_mul]; omega
    · right
      have hsa : (φ a).s = 0 := promislowIndex2_x_zero_s_zero a hax
      have hy_eq : (φ (a * b)).y = (φ a).y + (φ b).y := by
        rw [hφ_mul, Aff3.mul_y, hsa]; simp [Aff3.sy]
      have hz_eq : (φ (a * b)).z = (φ a).z + (φ b).z := by
        rw [hφ_mul, Aff3.mul_z, hsa]; simp [Aff3.sz]
      refine ⟨by rw [hx_mul]; omega, ?_⟩
      rcases hay with hay' | ⟨hay', haz'⟩ <;> rcases hby with hby' | ⟨hby', hbz'⟩
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨by omega, by omega⟩
  have hpos_tri : ∀ d : promislowIndex2, d = 1 ∨ pos d ∨ pos d⁻¹ := by
    intro d
    rcases lt_trichotomy 0 (φ d).x with hx | hx | hx
    · exact Or.inr (Or.inl (Or.inl hx))
    · have hs : (φ d).s = 0 := promislowIndex2_x_zero_s_zero d hx.symm
      have hx' : (φ d⁻¹).x = 0 := by rw [hx_inv]; omega
      have hy' : (φ d⁻¹).y = -(φ d).y := by rw [hφ_inv, Aff3.inv_y, hs]; simp [Aff3.sy]
      have hz' : (φ d⁻¹).z = -(φ d).z := by rw [hφ_inv, Aff3.inv_z, hs]; simp [Aff3.sz]
      rcases lt_trichotomy 0 (φ d).y with hy | hy | hy
      · exact Or.inr (Or.inl (Or.inr ⟨hx.symm, Or.inl hy⟩))
      · rcases lt_trichotomy 0 (φ d).z with hz | hz | hz
        · exact Or.inr (Or.inl (Or.inr ⟨hx.symm, Or.inr ⟨hy.symm, hz⟩⟩))
        · left; apply hφ_inj; apply Aff3.ext <;> simp [φ, hs, hx.symm, hy.symm, hz.symm]
        · exact Or.inr (Or.inr (Or.inr ⟨hx', Or.inr ⟨by omega, by omega⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx', Or.inl (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inl (by rw [hx_inv]; omega)))
  let ltRel (a b : promislowIndex2) : Prop := pos (a⁻¹ * b)
  let leRel (a b : promislowIndex2) : Prop := a = b ∨ ltRel a b
  have hlt_irrefl : ∀ a, ¬ ltRel a a := fun a h ↦ hpos_not_one (by simpa [ltRel] using h)
  have hlt_trans : ∀ a b c, ltRel a b → ltRel b c → ltRel a c := fun a b c hab hbc ↦ by
    have : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
    dsimp only [ltRel]; rw [this]; exact hpos_mul _ _ hab hbc
  have hlt_asym : ∀ a b, ltRel a b → ¬ ltRel b a := fun a b hab hba ↦
    hlt_irrefl a (hlt_trans a b a hab hba)
  letI : DecidableRel leRel := Classical.decRel _
  let instLO : LinearOrder promislowIndex2 :=
    { le := leRel
      lt := ltRel
      le_refl := fun a ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (hlt_trans a b c hab hbc)
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro hab
          refine ⟨Or.inr hab, ?_⟩
          rintro (hba | hba)
          · exact hlt_irrefl b (hba ▸ hab)
          · exact hlt_asym a b hab hba
        · rintro ⟨rfl | hab, hnba⟩
          · exact (hnba (Or.inl rfl)).elim
          · exact hab
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact (hlt_asym a b hab hba).elim
      le_total := fun a b ↦ by
        rcases hpos_tri (a⁻¹ * b) with h1 | hp | hi
        · left; left; exact inv_mul_eq_one.mp h1
        · left; right; exact hp
        · right; right
          have : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
          rwa [this] at hi
      toDecidableLE := inferInstance
      min := fun a b ↦ if leRel a b then a else b
      max := fun a b ↦ if leRel a b then b else a
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl }
  refine ⟨instLO, ⟨fun a b c hbc ↦ ?_⟩⟩
  change pos ((a * b)⁻¹ * (a * c))
  have : (a * b)⁻¹ * (a * c) = b⁻¹ * c := by group
  rw [this]
  exact hbc

/-! #### Asymmetric `12 × 12` non-UP witness for `PromislowG` -/

private def coordsA : Fin 12 → ℤ × ℤ × ℤ × Fin 4
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 0, 1)
  | 2 => (0, -1, 0, 2)
  | 3 => (0, 1, 0, 0)
  | 4 => (-1, 0, 0, 3)
  | 5 => (1, 0, 0, 2)
  | 6 => (0, -1, 0, 1)
  | 7 => (0, 0, -1, 1)
  | 8 => (-1, -1, -1, 1)
  | 9 => (0, -1, 0, 3)
  | 10 => (1, 0, 1, 0)
  | 11 => (0, 1, 1, 0)

private def coordsB : Fin 12 → ℤ × ℤ × ℤ × Fin 4
  | 0 => (0, 0, 0, 0)
  | 1 => (-1, 0, 0, 1)
  | 2 => (0, 1, -1, 3)
  | 3 => (-1, 0, -1, 3)
  | 4 => (0, -1, 0, 0)
  | 5 => (1, -1, 0, 2)
  | 6 => (0, 0, -1, 1)
  | 7 => (-1, -1, 0, 1)
  | 8 => (-1, -1, -1, 1)
  | 9 => (0, -2, 0, 2)
  | 10 => (0, 0, -1, 0)
  | 11 => (-1, -1, -1, 0)

private def mateRow : Fin 12 → Array (Fin 12 × Fin 12)
  | 0 => #[(1, 1), (2, 2), (4, 11), (4, 10), (6, 1), (5, 4),
           (7, 0), (8, 10), (8, 0), (2, 4), (7, 1), (8, 1)]
  | 1 => #[(6, 4), (3, 4), (9, 7), (4, 7), (5, 2), (10, 2),
           (10, 0), (3, 0), (11, 0), (11, 2), (10, 1), (11, 1)]
  | 2 => #[(3, 9), (8, 5), (3, 7), (6, 0), (8, 2), (4, 2),
           (4, 0), (9, 10), (9, 0), (9, 2), (4, 1), (6, 2)]
  | 3 => #[(7, 8), (4, 9), (7, 9), (8, 9), (4, 3), (5, 0),
           (7, 4), (11, 8), (8, 4), (2, 0), (7, 7), (8, 7)]
  | 4 => #[(2, 6), (6, 3), (2, 5), (5, 5), (11, 3), (8, 11),
           (8, 3), (1, 3), (7, 3), (7, 11), (0, 3), (0, 2)]
  | 5 => #[(3, 5), (7, 5), (11, 6), (10, 6), (7, 2), (6, 7),
           (6, 9), (9, 11), (6, 5), (9, 3), (11, 5), (10, 5)]
  | 6 => #[(10, 8), (8, 6), (9, 1), (11, 9), (7, 10), (5, 8),
           (10, 4), (0, 0), (11, 4), (5, 6), (10, 7), (11, 7)]
  | 7 => #[(0, 6), (0, 10), (9, 8), (4, 8), (3, 6), (5, 1),
           (10, 10), (3, 10), (11, 10), (3, 2), (9, 9), (3, 1)]
  | 8 => #[(0, 8), (0, 11), (9, 6), (4, 6), (3, 8), (2, 1),
           (10, 11), (3, 11), (11, 11), (3, 3), (9, 5), (4, 5)]
  | 9 => #[(2, 8), (10, 9), (2, 9), (5, 9), (10, 3), (0, 7),
           (0, 9), (1, 2), (0, 5), (1, 0), (2, 7), (5, 7)]
  | 10 => #[(1, 6), (1, 10), (1, 5), (9, 4), (6, 6), (5, 11),
            (5, 3), (6, 10), (2, 3), (2, 11), (7, 6), (0, 4)]
  | 11 => #[(1, 8), (1, 11), (1, 9), (4, 4), (6, 8), (5, 10),
            (1, 4), (6, 11), (0, 1), (2, 10), (1, 7), (8, 8)]

private def mate (i j : Fin 12) : Fin 12 × Fin 12 :=
  (mateRow i).getD j.val (0, 0)

private def affA (i : Fin 12) : Aff3 := evalAff (coordsA i)
private def affB (j : Fin 12) : Aff3 := evalAff (coordsB j)

private lemma affA_inj : Function.Injective affA := by decide
private lemma affB_inj : Function.Injective affB := by decide
private lemma mate_ne (i j : Fin 12) : mate i j ≠ (i, j) := by decide +revert
private lemma mate_mul (i j : Fin 12) :
    affA i * affB j = affA (mate i j).1 * affB (mate i j).2 := by decide +revert

private def evalP (c : ℤ × ℤ × ℤ × Fin 4) : PromislowG :=
  pNormal c.1 c.2.1 c.2.2.1 c.2.2.2

private lemma promislow_not_uniqueProds : ¬ UniqueProds PromislowG := by
  classical
  intro hup
  let A : Finset PromislowG := univ.image fun i : Fin 12 ↦ evalP (coordsA i)
  let B : Finset PromislowG := univ.image fun j : Fin 12 ↦ evalP (coordsB j)
  have hAne : A.Nonempty := ⟨evalP (coordsA 0), mem_image_of_mem _ (mem_univ 0)⟩
  have hBne : B.Nonempty := ⟨evalP (coordsB 0), mem_image_of_mem _ (mem_univ 0)⟩
  obtain ⟨a, ha, b, hb, huniq⟩ := hup.uniqueMul_of_nonempty hAne hBne
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨j, -, rfl⟩ := mem_image.mp hb
  let i' := (mate i j).1
  let j' := (mate i j).2
  have hprod : evalP (coordsA i') * evalP (coordsB j') = evalP (coordsA i) * evalP (coordsB j) := by
    apply promislowToAff_injective
    rw [map_mul, map_mul, evalP, evalP, evalP, evalP,
      promislowToAff_pNormal, promislowToAff_pNormal, promislowToAff_pNormal, promislowToAff_pNormal]
    exact (mate_mul i j).symm
  have ⟨heqA, heqB⟩ :=
    huniq (mem_image_of_mem _ (mem_univ i')) (mem_image_of_mem _ (mem_univ j')) hprod
  have hi : i' = i := affA_inj (by
    change evalAff (coordsA i') = evalAff (coordsA i)
    rw [← promislowToAff_pNormal, ← promislowToAff_pNormal]
    exact congrArg promislowToAff heqA)
  have hj : j' = j := affB_inj (by
    change evalAff (coordsB j') = evalAff (coordsB j)
    rw [← promislowToAff_pNormal, ← promislowToAff_pNormal]
    exact congrArg promislowToAff heqB)
  exact mate_ne i j (Prod.ext hi hj)

/-- **Theorem 13 (Finite-index diffuse barrier)**: Promislow's group `PromislowG` is torsion-free
and has an index-2 normal subgroup `promislowIndex2` that is left-orderable (hence diffuse), yet
`PromislowG` fails `UniqueProds`. -/
theorem promislow_indexTwo_leftOrderable_not_uniqueProds :
    IsMulTorsionFree PromislowG ∧ promislowIndex2.Normal ∧ promislowIndex2.index = 2 ∧
      Collision.IsLeftOrderable promislowIndex2 ∧ Collision.Diffuse promislowIndex2 ∧
      ¬ UniqueProds PromislowG := by
  have hnorm : promislowIndex2.Normal := MonoidHom.normal_ker promislowMod2
  have hsurj : Function.Surjective promislowMod2 := by
    intro q
    have hcases : q = 1 ∨ q = Multiplicative.ofAdd (1 : ZMod 2) := by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases this q.toAdd with h | h
      · left; exact Multiplicative.toAdd.injective (by simpa using h)
      · right; exact Multiplicative.toAdd.injective (by simpa using h)
    rcases hcases with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨pB, PresentedGroup.toGroup.of promislowMod2_rels⟩
  have hidx : promislowIndex2.index = 2 := by
    change promislowMod2.ker.index = 2
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
    have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) =
        Nat.card (Multiplicative (ZMod 2)) := Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hcard, Nat.card_eq_fintype_card]
    have : Fintype.card (Multiplicative (ZMod 2)) = Fintype.card (ZMod 2) :=
      Fintype.card_congr Multiplicative.toAdd
    rw [this, ZMod.card]
  have hlo : Collision.IsLeftOrderable promislowIndex2 := promislowIndex2_leftOrderable
  exact ⟨promislow_torsionFree, hnorm, hidx, hlo, hlo.diffuse, promislow_not_uniqueProds⟩

/-! ### Part 2: Theorem 14 (Invariant bi-order collapse barrier at index 2) -/

/-- **Theorem 14 (Invariant bi-order collapse barrier)**: if a group `G` with no element of
order `2` has an index-2 normal subgroup `K` admitting a `G`-conjugation-invariant left order
(equivalently a `G`-invariant bi-order), then `G` itself is left-orderable and hence diffuse. -/
theorem leftOrderable_of_invariant_biOrder_index_two {G : Type*} [Group G] (K : Subgroup G)
    (h2 : NoOrderTwo G) (hN : K.Normal) (hidx : K.index = 2)
    (ord : LinearOrder K) (hleft : MulLeftStrictMono K)
    (hconj : ∀ (g : G) (x y : K), x < y →
      (⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩ : K) < ⟨g * y * g⁻¹, hN.conj_mem _ y.2 g⟩) :
    Collision.IsLeftOrderable G ∧ Collision.Diffuse G := by
  classical
  letI : LinearOrder K := ord
  letI : MulLeftStrictMono K := hleft
  -- Index-2 normal subgroup absorbs every square `g * g` and every product of two non-members.
  have hcardQ : Nat.card (G ⧸ K) = 2 := by
    change K.index = 2 at hidx
    exact hidx
  haveI : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  have hfcard : Fintype.card (G ⧸ K) = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hsq_mem : ∀ g : G, g * g ∈ K := by
    intro g
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← pow_two, ← hfcard]
    exact pow_card_eq_one
  have hmul_not_mem : ∀ g h : G, g ∉ K → h ∉ K → g * h ∈ K := by
    intro g h hg hh
    have hq1 : (QuotientGroup.mk g : G ⧸ K) ≠ 1 := fun h1 ↦
      hg ((QuotientGroup.eq_one_iff g).mp h1)
    have hq2 : (QuotientGroup.mk h : G ⧸ K) ≠ 1 := fun h1 ↦
      hh ((QuotientGroup.eq_one_iff h).mp h1)
    -- In a group of order 2, the only two elements are `1` and the unique non-identity element.
    have heq : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk h := by
      have hcard_univ : (Finset.univ : Finset (G ⧸ K)).card = 2 := hfcard
      by_contra hne
      have h3 : ({1, QuotientGroup.mk g, QuotientGroup.mk h} : Finset (G ⧸ K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne]
        · simp [hq1.symm, hq2.symm]
      have hle : ({1, QuotientGroup.mk g, QuotientGroup.mk h} : Finset (G ⧸ K)).card ≤ 2 :=
        (Finset.card_le_univ _).trans_eq hcard_univ
      omega
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, heq, ← pow_two, ← hfcard]
    exact pow_card_eq_one
  -- Helper lemmas for `ord` on `K`.
  have hmul_pos : ∀ {x y : K}, (1 : K) < x → (1 : K) < y → (1 : K) < x * y := fun {x y} hx hy ↦
    hx.trans (by simpa using mul_lt_mul_right hy x)
  have hmul_le_one : ∀ {x y : K}, x ≤ 1 → y ≤ 1 → x * y ≤ 1 := fun {x y} hx hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hylt
    · simpa using hx
    · exact (by simpa using mul_lt_mul_right hylt x : x * y < x).le.trans hx
  have hconj_pos : ∀ (g : G) {x : K}, (1 : K) < x →
      (1 : K) < ⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩ := by
    intro g x hx
    have h := hconj g 1 x hx
    have h1 : (⟨g * (1 : K) * g⁻¹, hN.conj_mem _ (1 : K).2 g⟩ : K) = 1 :=
      Subtype.ext (by simp)
    rwa [h1] at h
  have hconj_le_one : ∀ (g : G) {x : K}, x ≤ 1 →
      (⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩ : K) ≤ 1 := by
    intro g x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_of_eq (Subtype.ext (by simp))
    · have h := hconj g x 1 hlt
      have h1 : (⟨g * (1 : K) * g⁻¹, hN.conj_mem _ (1 : K).2 g⟩ : K) = 1 :=
        Subtype.ext (by simp)
      rw [h1] at h
      exact h.le
  have hpos_iff_sq : ∀ x : K, (1 : K) < x ↔ (1 : K) < x * x := by
    intro x
    constructor
    · intro hx; exact hmul_pos hx hx
    · intro hsq
      rcases lt_trichotomy (1 : K) x with h | h | h
      · exact h
      · rw [← h, mul_one] at hsq; exact (lt_irrefl _ hsq).elim
      · exact (not_lt_of_ge (hmul_le_one h.le h.le) hsq).elim
  -- Positive cone `P_G = {g : G | 1 < g²}` in `K`.
  let pos (g : G) : Prop := (1 : K) < ⟨g * g, hsq_mem g⟩
  have hpos_not_one : ¬ pos 1 := by
    intro h
    change (1 : K) < ⟨1 * 1, hsq_mem 1⟩ at h
    have h1 : (⟨1 * 1, hsq_mem 1⟩ : K) = 1 := Subtype.ext (mul_one 1)
    rw [h1] at h
    exact lt_irrefl _ h
  have hpos_tri : ∀ g : G, g = 1 ∨ pos g ∨ pos g⁻¹ := by
    intro g
    rcases lt_trichotomy (1 : K) ⟨g * g, hsq_mem g⟩ with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · left
      exact h2 g (congrArg Subtype.val heq.symm)
    · right; right
      have hinv : (⟨g * g, hsq_mem g⟩ : K)⁻¹ = ⟨g⁻¹ * g⁻¹, hsq_mem g⁻¹⟩ :=
        Subtype.ext (by simp [mul_inv_rev])
      have hmul := mul_lt_mul_right hgt (⟨g * g, hsq_mem g⟩ : K)⁻¹
      rw [inv_mul_cancel, mul_one, hinv] at hmul
      exact hmul
  have hpos_mul : ∀ g h : G, pos g → pos h → pos (g * h) := by
    intro g h hg hh
    by_cases hgK : g ∈ K <;> by_cases hhK : h ∈ K
    · have hg' : (1 : K) < ⟨g, hgK⟩ := (hpos_iff_sq ⟨g, hgK⟩).mpr hg
      have hh' : (1 : K) < ⟨h, hhK⟩ := (hpos_iff_sq ⟨h, hhK⟩).mpr hh
      have hgh' : (1 : K) < ⟨g * h, K.mul_mem hgK hhK⟩ := hmul_pos hg' hh'
      exact (hpos_iff_sq ⟨g * h, K.mul_mem hgK hhK⟩).mp hgh'
    · have hg' : (1 : K) < ⟨g, hgK⟩ := (hpos_iff_sq ⟨g, hgK⟩).mpr hg
      have hconj_g : (1 : K) < ⟨h * g * h⁻¹, hN.conj_mem _ hgK h⟩ := hconj_pos h hg'
      have hprod : (1 : K) <
          (⟨g, hgK⟩ : K) * (⟨h * g * h⁻¹, hN.conj_mem _ hgK h⟩ : K) * ⟨h * h, hsq_mem h⟩ :=
        hmul_pos (hmul_pos hg' hconj_g) hh
      have heq : (⟨g, hgK⟩ : K) * ⟨h * g * h⁻¹, hN.conj_mem _ hgK h⟩ * ⟨h * h, hsq_mem h⟩ =
          ⟨(g * h) * (g * h), hsq_mem (g * h)⟩ := by
        apply Subtype.ext; dsimp; group
      rwa [heq] at hprod
    · have hh' : (1 : K) < ⟨h, hhK⟩ := (hpos_iff_sq ⟨h, hhK⟩).mpr hh
      have hconj_h : (1 : K) < ⟨g⁻¹ * h * g, by simpa using hN.conj_mem _ hhK g⁻¹⟩ := by
        simpa using hconj_pos g⁻¹ hh'
      have hprod : (1 : K) <
          (⟨g * g, hsq_mem g⟩ : K) *
            (⟨g⁻¹ * h * g, by simpa using hN.conj_mem _ hhK g⁻¹⟩ : K) * ⟨h, hhK⟩ :=
        hmul_pos (hmul_pos hg hconj_h) hh'
      have heq : (⟨g * g, hsq_mem g⟩ : K) *
            ⟨g⁻¹ * h * g, by simpa using hN.conj_mem _ hhK g⁻¹⟩ * ⟨h, hhK⟩ =
          ⟨(g * h) * (g * h), hsq_mem (g * h)⟩ := by
        apply Subtype.ext; dsimp; group
      rwa [heq] at hprod
    · -- Both `g, h ∉ K`, so `k = g * h ∈ K` satisfies `k * (h⁻¹ * k * h) = g² * h² > 1`.
      have hghK : g * h ∈ K := hmul_not_mem g h hgK hhK
      let k : K := ⟨g * h, hghK⟩
      have hk_pos : (1 : K) < k := by
        by_contra hle
        push Not at hle
        have hck : (⟨h⁻¹ * k * h, by simpa using hN.conj_mem _ k.2 h⁻¹⟩ : K) ≤ 1 := by
          simpa using hconj_le_one h⁻¹ hle
        have hprod_le : k * ⟨h⁻¹ * k * h, by simpa using hN.conj_mem _ k.2 h⁻¹⟩ ≤ 1 :=
          hmul_le_one hle hck
        have hprod_eq : k * ⟨h⁻¹ * k * h, by simpa using hN.conj_mem _ k.2 h⁻¹⟩ =
            (⟨g * g, hsq_mem g⟩ : K) * ⟨h * h, hsq_mem h⟩ := by
          apply Subtype.ext; dsimp [k]; group
        rw [hprod_eq] at hprod_le
        exact not_lt_of_ge hprod_le (hmul_pos hg hh)
      exact (hpos_iff_sq k).mp hk_pos
  -- Assemble the left-invariant `LinearOrder` on `G`.
  let ltRel (a b : G) : Prop := pos (a⁻¹ * b)
  let leRel (a b : G) : Prop := a = b ∨ ltRel a b
  have hlt_irrefl : ∀ a, ¬ ltRel a a := fun a h ↦ hpos_not_one (by simpa [ltRel] using h)
  have hlt_trans : ∀ a b c, ltRel a b → ltRel b c → ltRel a c := fun a b c hab hbc ↦ by
    have : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
    dsimp only [ltRel]; rw [this]; exact hpos_mul _ _ hab hbc
  have hlt_asym : ∀ a b, ltRel a b → ¬ ltRel b a := fun a b hab hba ↦
    hlt_irrefl a (hlt_trans a b a hab hba)
  letI : DecidableRel leRel := Classical.decRel _
  let instLO : LinearOrder G :=
    { le := leRel
      lt := ltRel
      le_refl := fun a ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (hlt_trans a b c hab hbc)
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro hab
          refine ⟨Or.inr hab, ?_⟩
          rintro (hba | hba)
          · exact hlt_irrefl b (hba ▸ hab)
          · exact hlt_asym a b hab hba
        · rintro ⟨rfl | hab, hnba⟩
          · exact (hnba (Or.inl rfl)).elim
          · exact hab
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact (hlt_asym a b hab hba).elim
      le_total := fun a b ↦ by
        rcases hpos_tri (a⁻¹ * b) with h1 | hp | hi
        · left; left; exact inv_mul_eq_one.mp h1
        · left; right; exact hp
        · right; right
          have : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
          rwa [this] at hi
      toDecidableLE := inferInstance
      min := fun a b ↦ if leRel a b then a else b
      max := fun a b ↦ if leRel a b then b else a
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl }
  have hlo : Collision.IsLeftOrderable G := by
    refine ⟨instLO, ⟨fun a b c hbc ↦ ?_⟩⟩
    change pos ((a * b)⁻¹ * (a * c))
    have : (a * b)⁻¹ * (a * c) = b⁻¹ * c := by group
    rw [this]
    exact hbc
  exact ⟨hlo, hlo.diffuse⟩


end UPMech.Barriers

end
