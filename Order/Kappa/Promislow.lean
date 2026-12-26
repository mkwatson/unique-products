module

public import Order.Kappa.DiffuseExt
public import Order.Kappa.Extensions
public import Order.Kappa.Statement

import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Normal form, torsion-freeness, and index-2 diffuse subgroup of Promislow's group

This file builds the faithful affine representation `promislowToAff : PromislowGroup →* Aff3`,
proves that it is injective via the explicit normal form `X^i * Y^j * Z^k * r`, and deduces:

* `Kappa.promislow_torsionFree`: `PromislowGroup` is torsion-free.
* `Kappa.promislowIndex2`: an explicit index-2 diffuse subgroup of `PromislowGroup`.
* `Kappa.collisionCapacity_promislow_le`: `collisionCapacity PromislowGroup ≤ 2`.
-/

@[expose] public section

namespace Kappa

open Collision KappaLaws

/-! ### Explicit affine group `Aff3 = ℤ³ ⋊ C₂²` -/

/-- Elements of the 3-dimensional crystallographic ambient group `ℤ³ ⋊ (C₂ × C₂)`. -/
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
private lemma sx_sq (a : Fin 4) : sx a * sx a = 1 := by decide +revert
private lemma sy_sq (a : Fin 4) : sy a * sy a = 1 := by decide +revert
private lemma sz_sq (a : Fin 4) : sz a * sz a = 1 := by decide +revert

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

/-- First Promislow generator `a = (1, 1, 1, 0)` in `Aff3`. -/
def genA : Aff3 := ⟨1, 1, 1, 0⟩

/-- Second Promislow generator `b = (2, 0, 1, 1)` in `Aff3`. -/
def genB : Aff3 := ⟨2, 0, 1, 1⟩

lemma rel1 : genA * genB ^ 2 * genA⁻¹ * genB ^ 2 = 1 := by decide

lemma rel2 : genB * genA ^ 2 * genB⁻¹ * genA ^ 2 = 1 := by decide

/-- Second bit of the Klein-four linear part as a homomorphism `Aff3 →* Multiplicative (ZMod 2)`. -/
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

lemma zpow_pure (x y z n : ℤ) :
    (⟨0, x, y, z⟩ : Aff3) ^ n = ⟨0, n * x, n * y, n * z⟩ := by
  have hnat : ∀ m : ℕ, (⟨0, x, y, z⟩ : Aff3) ^ m = ⟨0, (m : ℤ) * x, (m : ℤ) * y, (m : ℤ) * z⟩ := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      apply Aff3.ext <;> simp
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

end Aff3

/-! ### Faithful representation `PromislowGroup →* Aff3` -/

/-- Canonical generator `a` of `PromislowGroup`. -/
def pA : PromislowGroup := PresentedGroup.of false

/-- Canonical generator `b` of `PromislowGroup`. -/
def pB : PromislowGroup := PresentedGroup.of true

/-- Lattice translation generator `X = a²` in `PromislowGroup`. -/
def pX : PromislowGroup := pA ^ 2

/-- Lattice translation generator `Y = b²` in `PromislowGroup`. -/
def pY : PromislowGroup := pB ^ 2

/-- Lattice translation generator `Z = (a * b)²` in `PromislowGroup`. -/
def pZ : PromislowGroup := (pA * pB) ^ 2

/-- The faithful homomorphism `PromislowGroup →* Aff3` sending `a ↦ (1, 1, 1, 0)` and
`b ↦ (2, 0, 1, 1)`. -/
def promislowToAff : PromislowGroup →* Aff3 :=
  PresentedGroup.toGroup (f := fun b : Bool ↦ if b then Aff3.genB else Aff3.genA) (by
    intro r hr
    rcases hr with rfl | rfl
    · simpa using Aff3.rel1
    · simpa using Aff3.rel2)

lemma promislowToAff_pA : promislowToAff pA = Aff3.genA := by
  simp [promislowToAff, pA]

lemma promislowToAff_pB : promislowToAff pB = Aff3.genB := by
  simp [promislowToAff, pB]

lemma promislowToAff_pX : promislowToAff pX = ⟨0, 2, 0, 0⟩ := by
  simp only [pX, map_pow, promislowToAff_pA]; decide

lemma promislowToAff_pY : promislowToAff pY = ⟨0, 0, 2, 0⟩ := by
  simp only [pY, map_pow, promislowToAff_pB]; decide

lemma promislowToAff_pZ : promislowToAff pZ = ⟨0, 0, 0, -2⟩ := by
  simp only [pZ, map_pow, map_mul, promislowToAff_pA, promislowToAff_pB]; decide

lemma promislowToAff_pA_pB : promislowToAff (pA * pB) = ⟨3, 1, 0, -1⟩ := by
  simp only [map_mul, promislowToAff_pA, promislowToAff_pB]; decide

private lemma pRel1 : pA * pB ^ 2 * pA⁻¹ * pB ^ 2 = 1 := by
  have hmem : FreeGroup.of false * FreeGroup.of true ^ 2 * (FreeGroup.of false)⁻¹ *
      FreeGroup.of true ^ 2 ∈ promislowRels := Or.inl rfl
  have h1 := PresentedGroup.one_of_mem hmem
  simpa [pA, pB, PresentedGroup.of] using h1

private lemma pRel2 : pB * pA ^ 2 * pB⁻¹ * pA ^ 2 = 1 := by
  have hmem : FreeGroup.of true * FreeGroup.of false ^ 2 * (FreeGroup.of true)⁻¹ *
      FreeGroup.of false ^ 2 ∈ promislowRels := Or.inr rfl
  have h1 := PresentedGroup.one_of_mem hmem
  simpa [pA, pB, PresentedGroup.of] using h1

private lemma pA_mul_pY : pA * pY = pY⁻¹ * pA := by
  have h : pA * pY * pA⁻¹ * pY = 1 := pRel1
  have h1 : pA * pY * pA⁻¹ = pY⁻¹ := eq_inv_of_mul_eq_one_left h
  calc
    pA * pY = (pA * pY * pA⁻¹) * pA := by group
    _ = pY⁻¹ * pA := by rw [h1]

private lemma pB_mul_pX : pB * pX = pX⁻¹ * pB := by
  have h : pB * pX * pB⁻¹ * pX = 1 := pRel2
  have h1 : pB * pX * pB⁻¹ = pX⁻¹ := eq_inv_of_mul_eq_one_left h
  calc
    pB * pX = (pB * pX * pB⁻¹) * pB := by group
    _ = pX⁻¹ * pB := by rw [h1]

private lemma pA_mul_pY_inv : pA * pY⁻¹ = pY * pA := by
  calc
    pA * pY⁻¹ = pY * (pY⁻¹ * pA) * pY⁻¹ := by group
    _ = pY * (pA * pY) * pY⁻¹ := by rw [← pA_mul_pY]
    _ = pY * pA := by group

private lemma pB_mul_pX_inv : pB * pX⁻¹ = pX * pB := by
  calc
    pB * pX⁻¹ = pX * (pX⁻¹ * pB) * pX⁻¹ := by group
    _ = pX * (pB * pX) * pX⁻¹ := by rw [← pB_mul_pX]
    _ = pX * pB := by group

private lemma pA_mul_pZ : pA * pZ = pZ⁻¹ * pA := by
  have hprod : pA * pZ * pA⁻¹ * pZ = 1 := by
    have hZ : pZ = pA * pB * pA * pB := by simp [pZ, sq, mul_assoc]
    have hX : pX = pA * pA := sq pA
    have hY : pY = pB * pB := sq pB
    calc
      pA * pZ * pA⁻¹ * pZ
          = pA * pA * pB * (pA * (pB * pB)) * pA * pB := by rw [hZ]; group
      _ = pX * pB * (pA * pY) * pA * pB := by rw [← hX, ← hY]
      _ = pX * pB * (pY⁻¹ * pA) * pA * pB := by rw [pA_mul_pY]
      _ = pX * (pB * pY⁻¹) * pX * pB := by rw [hX]; group
      _ = pX * pB⁻¹ * pX * pB := by rw [hY]; group
      _ = pX * (pB⁻¹ * (pX * pB)) := by group
      _ = pX * (pB⁻¹ * (pB * pX⁻¹)) := by rw [← pB_mul_pX_inv]
      _ = 1 := by group
  have h1 : pA * pZ * pA⁻¹ = pZ⁻¹ := eq_inv_of_mul_eq_one_left hprod
  calc
    pA * pZ = (pA * pZ * pA⁻¹) * pA := by group
    _ = pZ⁻¹ * pA := by rw [h1]

private lemma pB_mul_pZ : pB * pZ = pZ⁻¹ * pB := by
  have hprod : pZ * pB * pZ * pB⁻¹ = 1 := by
    have hZ : pZ = pA * pB * pA * pB := by simp [pZ, sq, mul_assoc]
    have hX : pX = pA * pA := sq pA
    have hY : pY = pB * pB := sq pB
    calc
      pZ * pB * pZ * pB⁻¹
          = pA * pB * (pA * (pB * pB)) * pA * pB * pA := by rw [hZ]; group
      _ = pA * pB * (pA * pY) * pA * pB * pA := by rw [← hY]
      _ = pA * pB * (pY⁻¹ * pA) * pA * pB * pA := by rw [pA_mul_pY]
      _ = pA * (pB * pY⁻¹) * pX * pB * pA := by rw [hX]; group
      _ = pA * pB⁻¹ * pX * pB * pA := by rw [hY]; group
      _ = pA * (pB⁻¹ * (pX * pB)) * pA := by group
      _ = pA * (pB⁻¹ * (pB * pX⁻¹)) * pA := by rw [← pB_mul_pX_inv]
      _ = pA * pX⁻¹ * pA := by group
      _ = 1 := by rw [hX]; group
  have h1 : pZ * pB * pZ = pB := eq_of_mul_inv_eq_one hprod
  calc
    pB * pZ = pZ⁻¹ * (pZ * pB * pZ) := by group
    _ = pZ⁻¹ * pB := by rw [h1]

private lemma pX_comm_pY : Commute pX pY := by
  change pX * pY = pY * pX
  calc
    pX * pY = pA * (pA * pY) := by rw [pX, sq, mul_assoc]
    _ = pA * (pY⁻¹ * pA) := by rw [pA_mul_pY]
    _ = (pA * pY⁻¹) * pA := by rw [mul_assoc]
    _ = (pY * pA) * pA := by rw [pA_mul_pY_inv]
    _ = pY * pX := by rw [pX, sq, mul_assoc]

private lemma pX_comm_pZ : Commute pX pZ := by
  change pX * pZ = pZ * pX
  have hinv : pA * pZ⁻¹ = pZ * pA := by
    calc
      pA * pZ⁻¹ = pZ * (pZ⁻¹ * pA) * pZ⁻¹ := by group
      _ = pZ * (pA * pZ) * pZ⁻¹ := by rw [← pA_mul_pZ]
      _ = pZ * pA := by group
  calc
    pX * pZ = pA * (pA * pZ) := by rw [pX, sq, mul_assoc]
    _ = pA * (pZ⁻¹ * pA) := by rw [pA_mul_pZ]
    _ = (pA * pZ⁻¹) * pA := by rw [mul_assoc]
    _ = (pZ * pA) * pA := by rw [hinv]
    _ = pZ * pX := by rw [pX, sq, mul_assoc]

private lemma pY_comm_pZ : Commute pY pZ := by
  change pY * pZ = pZ * pY
  have hinv : pB * pZ⁻¹ = pZ * pB := by
    calc
      pB * pZ⁻¹ = pZ * (pZ⁻¹ * pB) * pZ⁻¹ := by group
      _ = pZ * (pB * pZ) * pZ⁻¹ := by rw [← pB_mul_pZ]
      _ = pZ * pB := by group
  calc
    pY * pZ = pB * (pB * pZ) := by rw [pY, sq, mul_assoc]
    _ = pB * (pZ⁻¹ * pB) := by rw [pB_mul_pZ]
    _ = (pB * pZ⁻¹) * pB := by rw [mul_assoc]
    _ = (pZ * pB) * pB := by rw [hinv]
    _ = pZ * pY := by rw [pY, sq, mul_assoc]

/-- The coset representative `r ∈ {1, a, b, ab}` indexed by `Fin 4`. -/
def pRem : Fin 4 → PromislowGroup
  | 0 => 1
  | 1 => pA
  | 2 => pB
  | 3 => pA * pB

/-- Normal form element `X^i * Y^j * Z^k * pRem r` in `PromislowGroup`. -/
def pNormal (i j k : ℤ) (r : Fin 4) : PromislowGroup :=
  pX ^ i * pY ^ j * pZ ^ k * pRem r

private lemma pA_mul_zpow_X (i : ℤ) : pA * pX ^ i = pX ^ i * pA := by
  have hcomm : Commute pA pX := by simp [Commute, SemiconjBy, pX, sq, mul_assoc]
  exact hcomm.zpow_right i

private lemma pA_mul_zpow_Y (j : ℤ) : pA * pY ^ j = pY ^ (-j) * pA := by
  have hconj : pA * pY * pA⁻¹ = pY⁻¹ := by rw [pA_mul_pY]; group
  have hz : pA * pY ^ j * pA⁻¹ = (pA * pY * pA⁻¹) ^ j := conj_zpow.symm
  rw [hconj, inv_zpow, ← zpow_neg] at hz
  calc
    pA * pY ^ j = (pA * pY ^ j * pA⁻¹) * pA := by group
    _ = pY ^ (-j) * pA := by rw [hz]

private lemma pA_mul_zpow_Z (k : ℤ) : pA * pZ ^ k = pZ ^ (-k) * pA := by
  have hconj : pA * pZ * pA⁻¹ = pZ⁻¹ := by rw [pA_mul_pZ]; group
  have hz : pA * pZ ^ k * pA⁻¹ = (pA * pZ * pA⁻¹) ^ k := conj_zpow.symm
  rw [hconj, inv_zpow, ← zpow_neg] at hz
  calc
    pA * pZ ^ k = (pA * pZ ^ k * pA⁻¹) * pA := by group
    _ = pZ ^ (-k) * pA := by rw [hz]

private lemma pB_mul_zpow_X (i : ℤ) : pB * pX ^ i = pX ^ (-i) * pB := by
  have hconj : pB * pX * pB⁻¹ = pX⁻¹ := by rw [pB_mul_pX]; group
  have hz : pB * pX ^ i * pB⁻¹ = (pB * pX * pB⁻¹) ^ i := conj_zpow.symm
  rw [hconj, inv_zpow, ← zpow_neg] at hz
  calc
    pB * pX ^ i = (pB * pX ^ i * pB⁻¹) * pB := by group
    _ = pX ^ (-i) * pB := by rw [hz]

private lemma pB_mul_zpow_Y (j : ℤ) : pB * pY ^ j = pY ^ j * pB := by
  have hcomm : Commute pB pY := by simp [Commute, SemiconjBy, pY, sq, mul_assoc]
  exact hcomm.zpow_right j

private lemma pB_mul_zpow_Z (k : ℤ) : pB * pZ ^ k = pZ ^ (-k) * pB := by
  have hconj : pB * pZ * pB⁻¹ = pZ⁻¹ := by rw [pB_mul_pZ]; group
  have hz : pB * pZ ^ k * pB⁻¹ = (pB * pZ * pB⁻¹) ^ k := conj_zpow.symm
  rw [hconj, inv_zpow, ← zpow_neg] at hz
  calc
    pB * pZ ^ k = (pB * pZ ^ k * pB⁻¹) * pB := by group
    _ = pZ ^ (-k) * pB := by rw [hz]

private lemma lattice_mul (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    (pX ^ i₁ * pY ^ j₁ * pZ ^ k₁) * (pX ^ i₂ * pY ^ j₂ * pZ ^ k₂) =
      pX ^ (i₁ + i₂) * pY ^ (j₁ + j₂) * pZ ^ (k₁ + k₂) := by
  have cXY : pY ^ j₁ * pX ^ i₂ = pX ^ i₂ * pY ^ j₁ := (pX_comm_pY.zpow_zpow i₂ j₁).symm
  have cXZ : pZ ^ k₁ * pX ^ i₂ = pX ^ i₂ * pZ ^ k₁ := (pX_comm_pZ.zpow_zpow i₂ k₁).symm
  have cYZ : pZ ^ k₁ * pY ^ j₂ = pY ^ j₂ * pZ ^ k₁ := (pY_comm_pZ.zpow_zpow j₂ k₁).symm
  calc
    pX ^ i₁ * pY ^ j₁ * pZ ^ k₁ * (pX ^ i₂ * pY ^ j₂ * pZ ^ k₂)
        = pX ^ i₁ * pY ^ j₁ * (pZ ^ k₁ * pX ^ i₂) * pY ^ j₂ * pZ ^ k₂ := by group
    _ = pX ^ i₁ * (pY ^ j₁ * pX ^ i₂) * (pZ ^ k₁ * pY ^ j₂) * pZ ^ k₂ := by rw [cXZ]; group
    _ = (pX ^ i₁ * pX ^ i₂) * (pY ^ j₁ * pY ^ j₂) * (pZ ^ k₁ * pZ ^ k₂) := by
        rw [cXY, cYZ]; group
    _ = pX ^ (i₁ + i₂) * pY ^ (j₁ + j₂) * pZ ^ (k₁ + k₂) := by
        rw [← zpow_add, ← zpow_add, ← zpow_add]

private lemma pB_mul_pA : pB * pA = pX ^ (-1 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (-1 : ℤ) * (pA * pB) := by
  have hinvA : pA⁻¹ = pX⁻¹ * pA := by rw [pX, sq]; group
  have hinvB : pB⁻¹ = pY⁻¹ * pB := by rw [pY, sq]; group
  have hZinv : (pA * pB) * pZ⁻¹ = pB⁻¹ * pA⁻¹ := by rw [pZ, sq]; group
  have h1 : pB⁻¹ * pA⁻¹ = pY⁻¹ * pX * (pB * pA) := by
    calc
      pB⁻¹ * pA⁻¹ = pY⁻¹ * (pB * pX⁻¹) * pA := by rw [hinvA, hinvB]; group
      _ = pY⁻¹ * (pX * pB) * pA := by rw [pB_mul_pX_inv]
      _ = pY⁻¹ * pX * (pB * pA) := by group
  have h2 : pB * pA = pX⁻¹ * pY * (pA * pB * pZ⁻¹) := by
    rw [hZinv, h1]
    group
  have h3 : (pA * pB) * pZ⁻¹ = pZ⁻¹ * (pA * pB) := by
    calc
      pA * pB * pZ⁻¹ = pA * (pB * pZ ^ (-1 : ℤ)) := by simp [mul_assoc]
      _ = pA * (pZ ^ (1 : ℤ) * pB) := by rw [pB_mul_zpow_Z]; simp
      _ = (pA * pZ ^ (1 : ℤ)) * pB := by rw [mul_assoc]
      _ = (pZ ^ (-1 : ℤ) * pA) * pB := by rw [pA_mul_zpow_Z]
      _ = pZ⁻¹ * (pA * pB) := by simp [mul_assoc]
  rw [h2, h3]
  simp only [zpow_neg, zpow_one]
  group

/-- Every element of `PromislowGroup` admits the normal form `X^i * Y^j * Z^k * pRem r`. -/
lemma exists_pNormal (g : PromislowGroup) : ∃ i j k : ℤ, ∃ r : Fin 4, g = pNormal i j k r := by
  have hleft_a : ∀ i j k : ℤ, ∀ r : Fin 4,
      ∃ i' j' k' : ℤ, ∃ r' : Fin 4, pA * pNormal i j k r = pNormal i' j' k' r' := by
    intro i j k r
    have hpush : pA * (pX ^ i * pY ^ j * pZ ^ k) = pX ^ i * pY ^ (-j) * pZ ^ (-k) * pA := by
      calc
        pA * (pX ^ i * pY ^ j * pZ ^ k) = (pA * pX ^ i) * pY ^ j * pZ ^ k := by group
        _ = pX ^ i * (pA * pY ^ j) * pZ ^ k := by rw [pA_mul_zpow_X]; group
        _ = pX ^ i * pY ^ (-j) * (pA * pZ ^ k) := by rw [pA_mul_zpow_Y]; group
        _ = pX ^ i * pY ^ (-j) * pZ ^ (-k) * pA := by rw [pA_mul_zpow_Z]; group
    fin_cases r
    · refine ⟨i, -j, -k, 1, ?_⟩
      simp only [pNormal, pRem, mul_one, hpush]
    · refine ⟨i + 1, -j, -k, 0, ?_⟩
      have haa : pA * pA = pX ^ (1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (0 : ℤ) := by
        simp [pX, sq]
      calc
        pA * pNormal i j k 1 = (pA * (pX ^ i * pY ^ j * pZ ^ k)) * pA := by
          simp [pNormal, pRem, mul_assoc]
        _ = pX ^ i * pY ^ (-j) * pZ ^ (-k) * (pA * pA) := by rw [hpush]; group
        _ = pX ^ i * pY ^ (-j) * pZ ^ (-k) * (pX ^ (1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (0 : ℤ)) := by
            rw [haa]
        _ = pNormal (i + 1) (-j) (-k) 0 := by rw [lattice_mul]; simp [pNormal, pRem]
    · refine ⟨i, -j, -k, 3, ?_⟩
      calc
        pA * pNormal i j k 2 = (pA * (pX ^ i * pY ^ j * pZ ^ k)) * pB := by
          simp [pNormal, pRem, mul_assoc]
        _ = pNormal i (-j) (-k) 3 := by rw [hpush]; simp [pNormal, pRem, mul_assoc]
    · refine ⟨i + 1, -j, -k, 2, ?_⟩
      have haa : pA * (pA * pB) = (pX ^ (1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (0 : ℤ)) * pB := by
        simp [pX, sq, mul_assoc]
      calc
        pA * pNormal i j k 3 = (pA * (pX ^ i * pY ^ j * pZ ^ k)) * (pA * pB) := by
          simp [pNormal, pRem, mul_assoc]
        _ = pX ^ i * pY ^ (-j) * pZ ^ (-k) * (pA * (pA * pB)) := by rw [hpush]; group
        _ = pX ^ i * pY ^ (-j) * pZ ^ (-k) * (pX ^ (1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (0 : ℤ)) * pB := by
            rw [haa]; group
        _ = pNormal (i + 1) (-j) (-k) 2 := by rw [lattice_mul]; simp [pNormal, pRem]
  have hleft_b : ∀ i j k : ℤ, ∀ r : Fin 4,
      ∃ i' j' k' : ℤ, ∃ r' : Fin 4, pB * pNormal i j k r = pNormal i' j' k' r' := by
    intro i j k r
    have hpush : pB * (pX ^ i * pY ^ j * pZ ^ k) = pX ^ (-i) * pY ^ j * pZ ^ (-k) * pB := by
      calc
        pB * (pX ^ i * pY ^ j * pZ ^ k) = (pB * pX ^ i) * pY ^ j * pZ ^ k := by group
        _ = pX ^ (-i) * (pB * pY ^ j) * pZ ^ k := by rw [pB_mul_zpow_X]; group
        _ = pX ^ (-i) * pY ^ j * (pB * pZ ^ k) := by rw [pB_mul_zpow_Y]; group
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) * pB := by rw [pB_mul_zpow_Z]; group
    fin_cases r
    · refine ⟨-i, j, -k, 2, ?_⟩
      simp only [pNormal, pRem, mul_one, hpush]
    · refine ⟨-i + (-1), j + 1, -k + (-1), 3, ?_⟩
      calc
        pB * pNormal i j k 1 = (pB * (pX ^ i * pY ^ j * pZ ^ k)) * pA := by
          simp [pNormal, pRem, mul_assoc]
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) * (pB * pA) := by rw [hpush]; group
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) *
            (pX ^ (-1 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (-1 : ℤ)) * (pA * pB) := by
            rw [pB_mul_pA]; group
        _ = pNormal (-i + -1) (j + 1) (-k + -1) 3 := by rw [lattice_mul]; rfl
    · refine ⟨-i, j + 1, -k, 0, ?_⟩
      have hbb : pB * pB = pX ^ (0 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (0 : ℤ) := by
        simp [pY, sq]
      calc
        pB * pNormal i j k 2 = (pB * (pX ^ i * pY ^ j * pZ ^ k)) * pB := by
          simp [pNormal, pRem, mul_assoc]
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) * (pB * pB) := by rw [hpush]; group
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) * (pX ^ (0 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (0 : ℤ)) := by
            rw [hbb]
        _ = pNormal (-i) (j + 1) (-k) 0 := by rw [lattice_mul]; simp [pNormal, pRem]
    · refine ⟨-i + (-1), j, -k + (-1), 1, ?_⟩
      have hbab : pB * (pA * pB) = (pX ^ (-1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (-1 : ℤ)) * pA := by
        have h1 : pA * (pB * pB) = pY ^ (-1 : ℤ) * pA := by
          change pA * pY = pY⁻¹ * pA; exact pA_mul_pY
        calc
          pB * (pA * pB) = (pB * pA) * pB := by group
          _ = pX ^ (-1 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (-1 : ℤ) * (pA * (pB * pB)) := by
              rw [pB_mul_pA]; group
          _ = pX ^ (-1 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (-1 : ℤ) * (pY ^ (-1 : ℤ) * pA) := by
              rw [h1]
          _ = (pX ^ (-1 : ℤ) * pY ^ (1 : ℤ) * pZ ^ (-1 : ℤ)) *
              (pX ^ (0 : ℤ) * pY ^ (-1 : ℤ) * pZ ^ (0 : ℤ)) * pA := by simp [mul_assoc]
          _ = pX ^ (-1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (-1 : ℤ) * pA := by
              rw [lattice_mul]; simp
      calc
        pB * pNormal i j k 3 = (pB * (pX ^ i * pY ^ j * pZ ^ k)) * (pA * pB) := by
          simp [pNormal, pRem, mul_assoc]
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) * (pB * (pA * pB)) := by rw [hpush]; group
        _ = pX ^ (-i) * pY ^ j * pZ ^ (-k) *
            (pX ^ (-1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (-1 : ℤ)) * pA := by rw [hbab]; group
        _ = pNormal (-i + -1) j (-k + -1) 1 := by rw [lattice_mul]; simp [pNormal, pRem]
  have hleft_lat : ∀ a b c i j k : ℤ, ∀ r : Fin 4,
      (pX ^ a * pY ^ b * pZ ^ c) * pNormal i j k r = pNormal (a + i) (b + j) (c + k) r := by
    intro a b c i j k r
    rw [pNormal, pNormal, ← mul_assoc _ _ (pRem r), lattice_mul]
  have hleft_a_inv : ∀ i j k : ℤ, ∀ r : Fin 4,
      ∃ i' j' k' : ℤ, ∃ r' : Fin 4, pA⁻¹ * pNormal i j k r = pNormal i' j' k' r' := by
    intro i j k r
    obtain ⟨i', j', k', r', h⟩ := hleft_a i j k r
    refine ⟨-1 + i', 0 + j', 0 + k', r', ?_⟩
    have hinv : pA⁻¹ = (pX ^ (-1 : ℤ) * pY ^ (0 : ℤ) * pZ ^ (0 : ℤ)) * pA := by
      simp [pX, sq]
    rw [hinv, mul_assoc, h, hleft_lat]
  have hleft_b_inv : ∀ i j k : ℤ, ∀ r : Fin 4,
      ∃ i' j' k' : ℤ, ∃ r' : Fin 4, pB⁻¹ * pNormal i j k r = pNormal i' j' k' r' := by
    intro i j k r
    obtain ⟨i', j', k', r', h⟩ := hleft_b i j k r
    refine ⟨0 + i', -1 + j', 0 + k', r', ?_⟩
    have hinv : pB⁻¹ = (pX ^ (0 : ℤ) * pY ^ (-1 : ℤ) * pZ ^ (0 : ℤ)) * pB := by
      simp [pY, sq]
    rw [hinv, mul_assoc, h, hleft_lat]
  -- Define the submonoid of elements preserving normal forms under left multiplication.
  let P : PromislowGroup → Prop := fun x ↦
    ∀ i j k : ℤ, ∀ r : Fin 4,
      ∃ i' j' k' : ℤ, ∃ r' : Fin 4, x * pNormal i j k r = pNormal i' j' k' r'
  have hP1 : P 1 := fun i j k r ↦ ⟨i, j, k, r, one_mul _⟩
  have hPmul : ∀ x y, P x → P y → P (x * y) := by
    intro x y hx hy i j k r
    obtain ⟨i₁, j₁, k₁, r₁, h₁⟩ := hy i j k r
    obtain ⟨i₂, j₂, k₂, r₂, h₂⟩ := hx i₁ j₁ k₁ r₁
    exact ⟨i₂, j₂, k₂, r₂, by rw [mul_assoc, h₁, h₂]⟩
  have hPg : P g := by
    induction g using QuotientGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | one => exact hP1
      | of b =>
        cases b
        · exact hleft_a
        · exact hleft_b
      | inv_of b =>
        cases b
        · change P pA⁻¹; exact hleft_a_inv
        · change P pB⁻¹; exact hleft_b_inv
      | mul w₁ w₂ ih₁ ih₂ =>
        change P (QuotientGroup.mk w₁ * QuotientGroup.mk w₂)
        exact hPmul _ _ ih₁ ih₂
  obtain ⟨i, j, k, r, h⟩ := hPg 0 0 0 0
  have h1 : pNormal 0 0 0 0 = 1 := by simp [pNormal, pRem]
  rw [h1, mul_one] at h
  exact ⟨i, j, k, r, h⟩

/-- Explicit evaluation of `promislowToAff` on a normal form `pNormal i j k r`. -/
lemma promislowToAff_pNormal (i j k : ℤ) (r : Fin 4) :
    promislowToAff (pNormal i j k r) =
      match r with
      | 0 => ⟨0, 2 * i, 2 * j, -2 * k⟩
      | 1 => ⟨1, 2 * i + 1, 2 * j + 1, -2 * k⟩
      | 2 => ⟨2, 2 * i, 2 * j + 1, -2 * k + 1⟩
      | 3 => ⟨3, 2 * i + 1, 2 * j, -2 * k - 1⟩ := by
  have hlat : promislowToAff (pX ^ i * pY ^ j * pZ ^ k) = ⟨0, 2 * i, 2 * j, -2 * k⟩ := by
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow,
      promislowToAff_pX, promislowToAff_pY, promislowToAff_pZ,
      Aff3.zpow_pure, Aff3.zpow_pure, Aff3.zpow_pure]
    apply Aff3.ext
    · simp only [Aff3.mul_s]; decide
    · simp only [Aff3.mul_x, Aff3.mul_s, Aff3.xor4_zero_left, Aff3.sx]; ring
    · simp only [Aff3.mul_y, Aff3.mul_s, Aff3.xor4_zero_left, Aff3.sy]; ring
    · simp only [Aff3.mul_z, Aff3.mul_s, Aff3.xor4_zero_left, Aff3.sz]; ring
  rw [pNormal, map_mul, hlat]
  fin_cases r <;> dsimp only
  · simp only [pRem, map_one, mul_one]
  · change ⟨0, 2 * i, 2 * j, -2 * k⟩ * promislowToAff pA = _
    rw [promislowToAff_pA]
    apply Aff3.ext
    · exact Aff3.xor4_zero_left 1
    · simp only [Aff3.genA, Aff3.mul_x, Aff3.sx]; ring
    · simp only [Aff3.genA, Aff3.mul_y, Aff3.sy]; ring
    · simp only [Aff3.genA, Aff3.mul_z, Aff3.sz]; ring
  · change ⟨0, 2 * i, 2 * j, -2 * k⟩ * promislowToAff pB = _
    rw [promislowToAff_pB]
    apply Aff3.ext
    · exact Aff3.xor4_zero_left 2
    · simp only [Aff3.genB, Aff3.mul_x, Aff3.sx]; ring
    · simp only [Aff3.genB, Aff3.mul_y, Aff3.sy]; ring
    · simp only [Aff3.genB, Aff3.mul_z, Aff3.sz]; ring
  · change ⟨0, 2 * i, 2 * j, -2 * k⟩ * promislowToAff (pA * pB) = _
    rw [promislowToAff_pA_pB]
    apply Aff3.ext
    · exact Aff3.xor4_zero_left 3
    · simp only [Aff3.mul_x, Aff3.sx]; ring
    · simp only [Aff3.mul_y, Aff3.sy]; ring
    · simp only [Aff3.mul_z, Aff3.sz]; ring

/-- The affine representation `promislowToAff : PromislowGroup →* Aff3` is injective. -/
theorem promislowToAff_injective : Function.Injective promislowToAff := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨i, j, k, r, rfl⟩ := exists_pNormal g
  rw [promislowToAff_pNormal] at hg
  fin_cases r <;> dsimp only at hg
  · simp only [Aff3.ext_iff] at hg
    change 0 = (0 : Fin 4) ∧ 2 * i = 0 ∧ 2 * j = 0 ∧ -2 * k = 0 at hg
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    simp [pNormal, pRem, hi, hj, hk]
  · have h := (Aff3.ext_iff.mp hg).1
    change (1 : Fin 4) = 0 at h
    exact absurd h (by decide)
  · have h := (Aff3.ext_iff.mp hg).1
    change (2 : Fin 4) = 0 at h
    exact absurd h (by decide)
  · have h := (Aff3.ext_iff.mp hg).1
    change (3 : Fin 4) = 0 at h
    exact absurd h (by decide)

/-! ### Torsion-freeness and index-2 diffuse subgroup of `PromislowGroup` -/

/-- `PromislowGroup` is torsion-free. -/
theorem promislow_torsionFree : IsMulTorsionFree PromislowGroup where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : PromislowGroup := a * b⁻¹
    have hgn : g ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hg1 : g = 1 := by
      apply promislowToAff_injective
      rw [map_one]
      obtain ⟨i, j, k, r, hg⟩ := exists_pNormal g
      have haff : promislowToAff g ^ n = 1 := by rw [← map_pow, hgn, map_one]
      rw [hg, promislowToAff_pNormal] at haff ⊢
      fin_cases r <;> dsimp only at haff ⊢
      · have hp : (⟨0, 2 * i, 2 * j, -2 * k⟩ : Aff3) ^ n =
            ⟨0, (n : ℤ) * (2 * i), (n : ℤ) * (2 * j), (n : ℤ) * (-2 * k)⟩ := by
          simpa using Aff3.zpow_pure (2 * i) (2 * j) (-2 * k) (n : ℤ)
        rw [hp] at haff
        simp only [Aff3.ext_iff] at haff
        change 0 = (0 : Fin 4) ∧ (n : ℤ) * (2 * i) = 0 ∧ (n : ℤ) * (2 * j) = 0 ∧
          (n : ℤ) * (-2 * k) = 0 at haff
        have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
        have hi : i = 0 := by
          have := (mul_eq_zero.mp haff.2.1).resolve_left hn'; omega
        have hj : j = 0 := by
          have := (mul_eq_zero.mp haff.2.2.1).resolve_left hn'; omega
        have hk : k = 0 := by
          have := (mul_eq_zero.mp haff.2.2.2).resolve_left hn'; omega
        subst hi; subst hj; subst hk
        rfl
      · exfalso
        have hsq : (⟨1, 2 * i + 1, 2 * j + 1, -2 * k⟩ : Aff3) ^ 2 =
            ⟨0, 2 * (2 * i + 1), 0, 0⟩ := by
          rw [sq]; apply Aff3.ext
          · exact Aff3.xor4_self 1
          · change (2 * i + 1) + 1 * (2 * i + 1) = 2 * (2 * i + 1); ring
          · change (2 * j + 1) + -1 * (2 * j + 1) = 0; ring
          · change -2 * k + -1 * (-2 * k) = 0; ring
        have h2n : ((⟨1, 2 * i + 1, 2 * j + 1, -2 * k⟩ : Aff3) ^ 2) ^ n = 1 := by
          rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, haff, one_pow]
        rw [hsq] at h2n
        have hp : (⟨0, 2 * (2 * i + 1), 0, 0⟩ : Aff3) ^ n =
            ⟨0, (n : ℤ) * (2 * (2 * i + 1)), 0, 0⟩ := by
          simpa using Aff3.zpow_pure (2 * (2 * i + 1)) 0 0 (n : ℤ)
        rw [hp] at h2n
        have hx0 : (n : ℤ) * (2 * (2 * i + 1)) = 0 := (Aff3.ext_iff.mp h2n).2.1
        have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
        have := (mul_eq_zero.mp hx0).resolve_left hn'
        omega
      · exfalso
        have hsq : (⟨2, 2 * i, 2 * j + 1, -2 * k + 1⟩ : Aff3) ^ 2 =
            ⟨0, 0, 2 * (2 * j + 1), 0⟩ := by
          rw [sq]; apply Aff3.ext
          · exact Aff3.xor4_self 2
          · change 2 * i + -1 * (2 * i) = 0; ring
          · change (2 * j + 1) + 1 * (2 * j + 1) = 2 * (2 * j + 1); ring
          · change (-2 * k + 1) + -1 * (-2 * k + 1) = 0; ring
        have h2n : ((⟨2, 2 * i, 2 * j + 1, -2 * k + 1⟩ : Aff3) ^ 2) ^ n = 1 := by
          rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, haff, one_pow]
        rw [hsq] at h2n
        have hp : (⟨0, 0, 2 * (2 * j + 1), 0⟩ : Aff3) ^ n =
            ⟨0, 0, (n : ℤ) * (2 * (2 * j + 1)), 0⟩ := by
          simpa using Aff3.zpow_pure 0 (2 * (2 * j + 1)) 0 (n : ℤ)
        rw [hp] at h2n
        have hy0 : (n : ℤ) * (2 * (2 * j + 1)) = 0 := (Aff3.ext_iff.mp h2n).2.2.1
        have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
        have := (mul_eq_zero.mp hy0).resolve_left hn'
        omega
      · exfalso
        have hsq : (⟨3, 2 * i + 1, 2 * j, -2 * k - 1⟩ : Aff3) ^ 2 =
            ⟨0, 0, 0, 2 * (-2 * k - 1)⟩ := by
          rw [sq]; apply Aff3.ext
          · exact Aff3.xor4_self 3
          · change (2 * i + 1) + -1 * (2 * i + 1) = 0; ring
          · change 2 * j + -1 * (2 * j) = 0; ring
          · change (-2 * k - 1) + 1 * (-2 * k - 1) = 2 * (-2 * k - 1); ring
        have h2n : ((⟨3, 2 * i + 1, 2 * j, -2 * k - 1⟩ : Aff3) ^ 2) ^ n = 1 := by
          rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, haff, one_pow]
        rw [hsq] at h2n
        have hp : (⟨0, 0, 0, 2 * (-2 * k - 1)⟩ : Aff3) ^ n =
            ⟨0, 0, 0, (n : ℤ) * (2 * (-2 * k - 1))⟩ := by
          simpa using Aff3.zpow_pure 0 0 (2 * (-2 * k - 1)) (n : ℤ)
        rw [hp] at h2n
        have hz0 : (n : ℤ) * (2 * (-2 * k - 1)) = 0 := (Aff3.ext_iff.mp h2n).2.2.2
        have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
        have := (mul_eq_zero.mp hz0).resolve_left hn'
        omega
    exact mul_inv_eq_one.mp hg1

/-- The canonical index-2 subgroup of `PromislowGroup` fixing the orientation of the first
coordinate (kernel of `Aff3.bit2 ∘ promislowToAff`). -/
def promislowIndex2 : Subgroup PromislowGroup :=
  (Aff3.bit2.comp promislowToAff).ker

lemma promislowIndex2_index : promislowIndex2.index = 2 := by
  let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  let φ : PromislowGroup →* Multiplicative (ZMod 2) := Aff3.bit2.comp promislowToAff
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective q
    fin_cases a
    · exact ⟨1, map_one φ⟩
    · refine ⟨pB, ?_⟩
      change Aff3.bit2 (promislowToAff pB) = Multiplicative.ofAdd (1 : ZMod 2)
      rw [promislowToAff_pB]
      rfl
  have hker := Subgroup.index_ker φ
  rw [MonoidHom.range_eq_top.mpr hsurj] at hker
  change φ.ker.index = 2
  rw [hker]
  have htop : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) =
      Fintype.card (Multiplicative (ZMod 2)) := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  rw [htop, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

instance promislowIndex2_finiteIndex : promislowIndex2.FiniteIndex :=
  ⟨by rw [promislowIndex2_index]; omega⟩

/-- The index-2 subgroup `promislowIndex2` is diffuse (poly-`ℤ`: maps to `ℤ` with kernel in
`ℤ²`). -/
instance promislowIndex2_diffuse : Diffuse promislowIndex2 := by
  have hs01 : ∀ g : promislowIndex2,
      (promislowToAff g.1).s = 0 ∨ (promislowToAff g.1).s = 1 := by
    intro g
    have hg : Aff3.bit2 (promislowToAff g.1) = 1 := g.2
    have haux : ∀ s : Fin 4,
        Multiplicative.ofAdd (if s = 2 ∨ s = 3 then (1 : ZMod 2) else 0) = 1 →
        s = 0 ∨ s = 1 := by decide
    exact haux (promislowToAff g.1).s hg
  -- Coordinate-0 homomorphism `χ : promislowIndex2 →* Multiplicative ℤ`.
  let χ : promislowIndex2 →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (promislowToAff g.1).x
      map_one' := rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hsx : Aff3.sx (promislowToAff g₁.1).s = 1 := by
          rcases hs01 g₁ with h | h <;> simp [h, Aff3.sx]
        rw [Subgroup.coe_mul, map_mul]
        change Multiplicative.ofAdd ((promislowToAff g₁.1).x +
            Aff3.sx (promislowToAff g₁.1).s * (promislowToAff g₂.1).x) =
          Multiplicative.ofAdd ((promislowToAff g₁.1).x + (promislowToAff g₂.1).x)
        rw [hsx, one_mul] }
  -- Every element of `χ.ker` has `s = 0`, so `(y, z)` embeds `χ.ker` into `ℤ × ℤ`.
  have hker_s0 : ∀ g : χ.ker, (promislowToAff g.1.1).s = 0 := by
    intro g
    obtain ⟨i, j, k, r, hr⟩ := exists_pNormal g.1.1
    have hx0 : (promislowToAff g.1.1).x = 0 := g.2
    have h01 := hs01 g.1
    rw [hr, promislowToAff_pNormal] at hx0 h01 ⊢
    fin_cases r
    · rfl
    · dsimp only at hx0; omega
    · dsimp only at h01; rcases h01 with h | h <;> exact absurd h (by decide)
    · dsimp only at h01; rcases h01 with h | h <;> exact absurd h (by decide)
  let emb : χ.ker →* Multiplicative ℤ × Multiplicative ℤ :=
    { toFun := fun g ↦
        (Multiplicative.ofAdd (promislowToAff g.1.1).y,
         Multiplicative.ofAdd (promislowToAff g.1.1).z)
      map_one' := rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hs0 := hker_s0 g₁
        apply Prod.ext
        · change Multiplicative.ofAdd (promislowToAff (g₁.1.1 * g₂.1.1)).y =
            Multiplicative.ofAdd ((promislowToAff g₁.1.1).y + (promislowToAff g₂.1.1).y)
          rw [map_mul]
          change Multiplicative.ofAdd ((promislowToAff g₁.1.1).y +
              Aff3.sy (promislowToAff g₁.1.1).s * (promislowToAff g₂.1.1).y) = _
          rw [hs0, Aff3.sy, one_mul]
        · change Multiplicative.ofAdd (promislowToAff (g₁.1.1 * g₂.1.1)).z =
            Multiplicative.ofAdd ((promislowToAff g₁.1.1).z + (promislowToAff g₂.1.1).z)
          rw [map_mul]
          change Multiplicative.ofAdd ((promislowToAff g₁.1.1).z +
              Aff3.sz (promislowToAff g₁.1.1).s * (promislowToAff g₂.1.1).z) = _
          rw [hs0, Aff3.sz, one_mul] }
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ heq
    apply Subtype.ext
    apply Subtype.ext
    apply promislowToAff_injective
    have hy : (promislowToAff g₁.1.1).y = (promislowToAff g₂.1.1).y :=
      congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.1) heq
    have hz : (promislowToAff g₁.1.1).z = (promislowToAff g₂.1.1).z :=
      congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.2) heq
    have hx₁ : (promislowToAff g₁.1.1).x = 0 := g₁.2
    have hx₂ : (promislowToAff g₂.1.1).x = 0 := g₂.2
    exact Aff3.ext ((hker_s0 g₁).trans (hker_s0 g₂).symm) (hx₁.trans hx₂.symm) hy hz
  have : Diffuse (Multiplicative ℤ × Multiplicative ℤ) :=
    diffuse_prod (Multiplicative ℤ) (Multiplicative ℤ)
  have : Diffuse χ.ker := Diffuse.of_injective emb hemb_inj
  exact diffuse_of_ker_and_quotient χ

/-- Upper bound `collisionCapacity PromislowGroup ≤ 2` from the index-2 diffuse subgroup. -/
theorem collisionCapacity_promislow_le : collisionCapacity PromislowGroup ≤ 2 := by
  have h := collisionCapacity_le_index_of_diffuse promislowIndex2
  rwa [promislowIndex2_index] at h

end Kappa
