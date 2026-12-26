/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Definitions: Degree-3 `p`-adic division algebra congruence groups

Defines the explicit rank-3 cubic ring, Frobenius lifts, and principal congruence subgroups
`SL₁^k(𝒪_{D₃})` of the maximal order `𝒪_{D₃}` in the degree-3
cyclic division algebra `D₃ = (E / ℚ_p, σ, p)` over `ℚ_p`, where `E / ℚ_p` is the unramified
cubic extension.

## Main definitions

* `Collision.D3.CubicRing R c₀ c₁`: the explicit free rank-3 commutative algebra
  `R[w] / (w³ + c₁ w + c₀)` over a commutative ring `R`.
* `Collision.D3.CubicPadicInt p c₀ c₁`: specialization to `R = ℤ_[p]`, modeling `𝒪_E` for
  monic polynomials `X³ + c₁ X + c₀` irreducible modulo `p`.
* `Collision.D3.IsFrobeniusLift p c₀ c₁ σ`: predicate asserting that `σ` is a `ℤ_[p]`-linear
  ring automorphism of `CubicPadicInt p c₀ c₁` of order `3` lifting the `p`-th power Frobenius
  automorphism modulo `p`.
* `Collision.D3.SL1CyclicOrder3 R σ π`: the subgroup of `Matrix.SpecialLinearGroup (Fin 3) R`
  satisfying the cyclic-algebra Frobenius-twist identity `Π * A = A.map σ * Π`, modeling
  `SL₁(𝒪_D)` in the `3 × 3` matrix representation over `𝒪_E`.
* `Collision.D3.SL1D3GammaK p c₀ c₁ σ k`: the `k`-th principal congruence subgroup
  `SL₁^k(𝒪_{D₃}) = { A ∈ SL₁(𝒪_{D₃}) | A ≡ I (mod p^k) }`.

All 11 headline theorems on these definitions are proved in the sibling modules under
`Order.Uniform.D3.*` and re-exported in `Order.Uniform.D3.Proved`
(`namespace Collision.D3.Proved`).

## Headline results

1. **Finite-Automorphism Two-Chain Ravel Criterion (`not_diffuse_of_twoChain_aut`):**
   If a group `G` admits a finite subgroup `H ≤ MulAut G`, automorphisms `τ₁, τ₂ ∈ H`, elements
   `y, g, h ∈ G` with `g ≠ 1`, `h ≠ 1`, and positive integers `1 ≤ m₁, m₂ < L`, `1 ≤ n₁, n₂ < M`
   such that `x = y * h ^ n₁` satisfies `y = τ₁ (x * g ^ m₁)`, `x * g ^ L = τ₂ (y * h ^ n₂)`, and
   `y * h ^ M = (τ₁ * τ₂) (x * g ^ m₂)`, then `G` contains an explicit ravel of cardinality at
   most `Nat.card H * (L + M - 2)` and fails `Collision.Diffuse`.
2. **Existence of Frobenius lifts (`exists_frobeniusLift_seven`, `exists_frobeniusLift_five`,
   `exists_frobeniusLift_three`, `exists_frobeniusLift_two`):**
   Each explicit unramified cubic model (`X³ - 2` for `p = 7`, `X³ + X + 1` for `p = 5` and
   `p = 2`, `X³ - X + 1` for `p = 3`) admits a Frobenius lift `σ`.
3. **Torsion-freeness (`sl1D3GammaK_isMulTorsionFree`):**
   In the uniform range (`k ≥ 1` for odd `p`, `k ≥ 2` for `p = 2`), `SL₁^k(𝒪_{D₃})` is
   torsion-free.
4. **Failure of diffuseness in `SL₁^k(𝒪_{D₃})` (`sl1D3GammaK_seven_not_diffuse`,
   `sl1D3GammaK_five_not_diffuse`, `sl1D3GammaK_three_not_diffuse`,
   `sl1D3GammaK_two_not_diffuse`, and non-left-orderability corollaries):**
   `SL₁^k(𝒪_{D₃})` fails `Collision.Diffuse` (and hence fails `Collision.IsLeftOrderable`) for
   `p = 7` and every `k ≥ 1` (via `H ≅ C₃ × C₃`), and for `p = 5` (`k = 1`, `H ≅ C₃₁ ⋊ C₃`),
   `p = 3` (`k = 1`, `H ≅ C₁₃ ⋊ C₃`), and `p = 2` (`k = 2`, `H ≅ C₇ ⋊ C₃`).
-/

@[expose] public section

namespace Collision.D3

/-! ### Part 1: Explicit free rank-3 cubic ring `R[w] / (w³ + c₁ w + c₀)` -/

/-- The explicit rank-3 commutative algebra `R[w] / (w³ + c₁ w + c₀)` over a commutative ring `R`,
whose elements are triples `a₀ + a₁ w + a₂ w²` with `w³ = -c₀ - c₁ w`. -/
@[ext]
structure CubicRing (R : Type*) (c₀ c₁ : R) where
  /-- Constant coefficient (coefficient of `1`). -/
  a₀ : R
  /-- Linear coefficient (coefficient of `w`). -/
  a₁ : R
  /-- Quadratic coefficient (coefficient of `w²`). -/
  a₂ : R
  deriving DecidableEq

namespace CubicRing

variable {R S : Type*} [CommRing R] [CommRing S] {c₀ c₁ : R}

/-- Embedding of the base ring `R` into `CubicRing R c₀ c₁`. -/
def ofBase (r : R) : CubicRing R c₀ c₁ := ⟨r, 0, 0⟩

/-- The distinguished generator `w` satisfying `w³ + c₁ w + c₀ = 0`. -/
def gen : CubicRing R c₀ c₁ := ⟨0, 1, 0⟩

instance : Zero (CubicRing R c₀ c₁) := ⟨⟨0, 0, 0⟩⟩
instance : One (CubicRing R c₀ c₁) := ⟨⟨1, 0, 0⟩⟩

instance : Add (CubicRing R c₀ c₁) :=
  ⟨fun x y ↦ ⟨x.a₀ + y.a₀, x.a₁ + y.a₁, x.a₂ + y.a₂⟩⟩

instance : Neg (CubicRing R c₀ c₁) :=
  ⟨fun x ↦ ⟨-x.a₀, -x.a₁, -x.a₂⟩⟩

instance : Sub (CubicRing R c₀ c₁) :=
  ⟨fun x y ↦ ⟨x.a₀ - y.a₀, x.a₁ - y.a₁, x.a₂ - y.a₂⟩⟩

instance : Mul (CubicRing R c₀ c₁) :=
  ⟨fun x y ↦
    let d₀ := x.a₀ * y.a₀
    let d₁ := x.a₀ * y.a₁ + x.a₁ * y.a₀
    let d₂ := x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀
    let d₃ := x.a₁ * y.a₂ + x.a₂ * y.a₁
    let d₄ := x.a₂ * y.a₂
    -- Using `w³ = -c₀ - c₁ w` and `w⁴ = -c₀ w - c₁ w²`:
    ⟨d₀ - c₀ * d₃, d₁ - c₁ * d₃ - c₀ * d₄, d₂ - c₁ * d₄⟩⟩

instance : NatCast (CubicRing R c₀ c₁) := ⟨fun n ↦ ⟨n, 0, 0⟩⟩
instance : IntCast (CubicRing R c₀ c₁) := ⟨fun z ↦ ⟨z, 0, 0⟩⟩

@[simp] lemma zero_a₀ : (0 : CubicRing R c₀ c₁).a₀ = 0 := rfl
@[simp] lemma zero_a₁ : (0 : CubicRing R c₀ c₁).a₁ = 0 := rfl
@[simp] lemma zero_a₂ : (0 : CubicRing R c₀ c₁).a₂ = 0 := rfl
@[simp] lemma one_a₀ : (1 : CubicRing R c₀ c₁).a₀ = 1 := rfl
@[simp] lemma one_a₁ : (1 : CubicRing R c₀ c₁).a₁ = 0 := rfl
@[simp] lemma one_a₂ : (1 : CubicRing R c₀ c₁).a₂ = 0 := rfl
@[simp] lemma add_a₀ (x y : CubicRing R c₀ c₁) : (x + y).a₀ = x.a₀ + y.a₀ := rfl
@[simp] lemma add_a₁ (x y : CubicRing R c₀ c₁) : (x + y).a₁ = x.a₁ + y.a₁ := rfl
@[simp] lemma add_a₂ (x y : CubicRing R c₀ c₁) : (x + y).a₂ = x.a₂ + y.a₂ := rfl
@[simp] lemma neg_a₀ (x : CubicRing R c₀ c₁) : (-x).a₀ = -x.a₀ := rfl
@[simp] lemma neg_a₁ (x : CubicRing R c₀ c₁) : (-x).a₁ = -x.a₁ := rfl
@[simp] lemma neg_a₂ (x : CubicRing R c₀ c₁) : (-x).a₂ = -x.a₂ := rfl
@[simp] lemma sub_a₀ (x y : CubicRing R c₀ c₁) : (x - y).a₀ = x.a₀ - y.a₀ := rfl
@[simp] lemma sub_a₁ (x y : CubicRing R c₀ c₁) : (x - y).a₁ = x.a₁ - y.a₁ := rfl
@[simp] lemma sub_a₂ (x y : CubicRing R c₀ c₁) : (x - y).a₂ = x.a₂ - y.a₂ := rfl
@[simp] lemma mul_a₀ (x y : CubicRing R c₀ c₁) :
    (x * y).a₀ = x.a₀ * y.a₀ - c₀ * (x.a₁ * y.a₂ + x.a₂ * y.a₁) := rfl
@[simp] lemma mul_a₁ (x y : CubicRing R c₀ c₁) :
    (x * y).a₁ = (x.a₀ * y.a₁ + x.a₁ * y.a₀) - c₁ * (x.a₁ * y.a₂ + x.a₂ * y.a₁) -
      c₀ * (x.a₂ * y.a₂) := rfl
@[simp] lemma mul_a₂ (x y : CubicRing R c₀ c₁) :
    (x * y).a₂ = (x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀) - c₁ * (x.a₂ * y.a₂) := rfl
@[simp] lemma natCast_a₀ (n : ℕ) : (n : CubicRing R c₀ c₁).a₀ = n := rfl
@[simp] lemma natCast_a₁ (n : ℕ) : (n : CubicRing R c₀ c₁).a₁ = 0 := rfl
@[simp] lemma natCast_a₂ (n : ℕ) : (n : CubicRing R c₀ c₁).a₂ = 0 := rfl
@[simp] lemma intCast_a₀ (z : ℤ) : (z : CubicRing R c₀ c₁).a₀ = z := rfl
@[simp] lemma intCast_a₁ (z : ℤ) : (z : CubicRing R c₀ c₁).a₁ = 0 := rfl
@[simp] lemma intCast_a₂ (z : ℤ) : (z : CubicRing R c₀ c₁).a₂ = 0 := rfl

instance : CommRing (CubicRing R c₀ c₁) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- The canonical base ring homomorphism `R →+* CubicRing R c₀ c₁`. -/
def ofBaseHom : R →+* CubicRing R c₀ c₁ where
  toFun := ofBase
  map_one' := rfl
  map_mul' x y := by ext <;> simp [ofBase]
  map_zero' := rfl
  map_add' x y := by ext <;> simp [ofBase]

/-- Functoriality of `CubicRing` along a ring homomorphism `f : R →+* S`. -/
def map (f : R →+* S) : CubicRing R c₀ c₁ →+* CubicRing S (f c₀) (f c₁) where
  toFun x := ⟨f x.a₀, f x.a₁, f x.a₂⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_mul, map_add, map_sub]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The generator `w` satisfies `w³ + c₁ w + c₀ = 0`. -/
theorem gen_cube_add (R : Type*) [CommRing R] (c₀ c₁ : R) :
    (gen : CubicRing R c₀ c₁) ^ 3 + ofBase c₁ * gen + ofBase c₀ = 0 := by
  ext <;> simp [pow_succ, gen, ofBase]

end CubicRing

/-- The rank-3 `ℤ_p`-algebra `ℤ_p[w] / (w³ + c₁ w + c₀)`, modeling the maximal order `𝒪_E`
of the unramified cubic extension `E / ℚ_p` when `X³ + c₁ X + c₀` is irreducible modulo `p`. -/
abbrev CubicPadicInt (p : ℕ) [Fact p.Prime] (c₀ c₁ : ℤ_[p]) : Type :=
  CubicRing ℤ_[p] c₀ c₁

/-- Reduction modulo `p^k` on `CubicPadicInt p c₀ c₁`. -/
noncomputable def cubicToZModPow (p : ℕ) [Fact p.Prime] (c₀ c₁ : ℤ_[p]) (k : ℕ) :
    CubicPadicInt p c₀ c₁ →+*
      CubicRing (ZMod (p ^ k)) (PadicInt.toZModPow k c₀) (PadicInt.toZModPow k c₁) :=
  CubicRing.map (PadicInt.toZModPow k)

/-- A ring automorphism `σ` of `CubicPadicInt p c₀ c₁` is a *Frobenius lift* if it fixes `ℤ_p`
pointwise, has order `3` (`σ³ = id`), and agrees with the `p`-th power Frobenius endomorphism
modulo `p` on the generator `w`. -/
def IsFrobeniusLift (p : ℕ) [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁) : Prop :=
  (∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r) ∧
  (∀ x : CubicPadicInt p c₀ c₁, σ (σ (σ x)) = x) ∧
  cubicToZModPow p c₀ c₁ 1 (σ CubicRing.gen) =
    cubicToZModPow p c₀ c₁ 1 (CubicRing.gen ^ p)

/-! ### Part 2: `3 × 3` Frobenius-twisted matrix model of `SL₁^k(𝒪_{D₃})` -/

/-- The uniformizer matrix `Π ∈ M₃(R)` with `Π³ = π I₃`. -/
def piMatrix {R : Type*} [CommRing R] (π : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, 0;
     0, 0, 1;
     π, 0, 0]

/-- The norm-1 subgroup `SL₁(𝒪_D)` of the cyclic algebra order `𝒪_D = R ⊕ R Π ⊕ R Π²`
(`Π³ = π`, `Π x = σ(x) Π`), realized explicitly as the subgroup of
`Matrix.SpecialLinearGroup (Fin 3) R` satisfying `Π * A = A.map σ * Π`. -/
def SL1CyclicOrder3 (R : Type*) [CommRing R] (σ : R ≃+* R) (π : R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) R) where
  carrier := { A | piMatrix π * A.1 = A.1.map σ * piMatrix π }
  one_mem' := by
    change piMatrix π * (1 : Matrix (Fin 3) (Fin 3) R) =
      (1 : Matrix (Fin 3) (Fin 3) R).map σ * piMatrix π
    rw [Matrix.map_one σ (map_zero σ) (map_one σ), mul_one, one_mul]
  mul_mem' := by
    intro A B hA hB
    change piMatrix π * (A.1 * B.1) = (A.1 * B.1).map σ * piMatrix π
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc,
      ← Matrix.map_mul]
  inv_mem' := by
    intro A hA
    change piMatrix π * (A⁻¹).1 = (A⁻¹).1.map σ * piMatrix π
    have hmulL : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have hmulR : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have hmapL : (A⁻¹).1.map σ * A.1.map σ = 1 := by
      rw [← Matrix.map_mul, hmulL, Matrix.map_one σ (map_zero σ) (map_one σ)]
    calc
      piMatrix π * (A⁻¹).1
          = 1 * (piMatrix π * (A⁻¹).1) := (one_mul _).symm
      _ = ((A⁻¹).1.map σ * A.1.map σ) * (piMatrix π * (A⁻¹).1) := by rw [hmapL]
      _ = (A⁻¹).1.map σ * ((A.1.map σ * piMatrix π) * (A⁻¹).1) := by
            simp only [Matrix.mul_assoc]
      _ = (A⁻¹).1.map σ * ((piMatrix π * A.1) * (A⁻¹).1) := by rw [hA]
      _ = (A⁻¹).1.map σ * (piMatrix π * (A.1 * (A⁻¹).1)) := by
            simp only [Matrix.mul_assoc]
      _ = (A⁻¹).1.map σ * (piMatrix π * 1) := by rw [hmulR]
      _ = (A⁻¹).1.map σ * piMatrix π := by rw [mul_one]

/-- The `k`-th principal congruence subgroup `SL₁^k(𝒪_{D₃})` of the degree-3 cyclic division
algebra order `𝒪_{D₃}` over `ℤ_p`, defined as the elements of `SL1CyclicOrder3` congruent to
the identity matrix modulo `p^k`. For `p` odd with `k ≥ 1` and for `p = 2` with `k ≥ 2`,
this is an `8`-dimensional anisotropic uniform pro-`p` group. -/
noncomputable def SL1D3GammaK (p : ℕ) [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁) (k : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (CubicPadicInt p c₀ c₁)) :=
  SL1CyclicOrder3 (CubicPadicInt p c₀ c₁) σ (CubicRing.ofBase (p : ℤ_[p])) ⊓
    (Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k)).ker

end Collision.D3
