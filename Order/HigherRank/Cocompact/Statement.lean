module

public import Collision
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Definitions for diffuseness in cocompact higher-rank lattices

Unipotent obstructions to diffuseness (the `A₂` Heisenberg hexagon and `B₂` octagon criteria)
force zero translation length, so they cannot occur in a torsion-free `CAT(0)` group or in a
cocompact lattice of a higher-rank semisimple Lie group. This file contains the objects for the
cocompact theory; the fourteen headline theorems about them are collected in
`Order.HigherRank.Cocompact.Proved` (namespace `Collision.Cocompact.Proved`).

1. Klein-bottle cycles (`IsKleinCycle`) and the finitely presented group `KleinCycleGroup m k`
   that they define. A group containing a nontrivial Klein-bottle cycle has an explicit ravel of
   size `O(∑ log |k i|)` and is not diffuse.
2. Rattaggi's `10`-generator, `24`-relator `(12, 8)`-group `RattaggiSigma`, acting on the product
   of trees `T₁₂ × T₈`, and its index-`4` even-even subgroup `RattaggiSigma0`, which Rattaggi
   (arXiv:math/0411546, Theorem 3.5) proved to be simple and torsion-free. It contains a
   Klein-bottle `4`-cycle and hence a `13`-element ravel.
3. Net subgroups of `GLₙ(ℂ)` in Borel's sense (`IsNetMatrixGroup`). A net group cannot contain a
   Klein-bottle relation `g * h * g⁻¹ = h⁻¹` with `h` having an eigenvalue other than `1`.
4. The quaternion order `QuatOrder` in `D = (2, 2 + φ / ℚ(√5))`, split at both real places and
   ramified at `(2)` and `(√5)`, its norm-one group `QuatNormOne` and the lattice
   `PSL2x2Lattice = QuatNormOne ⧸ centralSign` in `PSL₂(ℝ) × PSL₂(ℝ)`, with its two real
   matrix representations `quatToMatReal`. This lattice is torsion-free, contains no unipotent
   elements and no Klein-bottle relations, and is still not diffuse.
-/

@[expose] public section

namespace Collision.Cocompact

open Finset Matrix

/-! ### Part 1: The Klein-bottle cycle criterion -/

/-- A Klein-bottle cycle of length `m` in a group `H`: `m` elements `x : ZMod m → H` (at least one
nontrivial) with nonzero integer exponents `k : ZMod m → ℤ` such that each `x i` conjugates
`x (i + 1) ^ k (i + 1)` to its inverse. -/
structure IsKleinCycle {H : Type*} [Group H] (m : ℕ) (x : ZMod m → H) (k : ZMod m → ℤ) : Prop where
  exp_ne_zero : ∀ i : ZMod m, k i ≠ 0
  conj_inv : ∀ i : ZMod m,
    x i * x (i + 1) ^ k (i + 1) * (x i)⁻¹ = (x (i + 1) ^ k (i + 1))⁻¹
  nontrivial : ∃ i : ZMod m, x i ≠ 1

/-- The `m` defining relators of the universal Klein-bottle cycle group `KleinCycleGroup m k`. -/
def kleinCycleRelators (m : ℕ) (k : ZMod m → ℤ) : Set (FreeGroup (ZMod m)) :=
  Set.range fun i : ZMod m =>
    FreeGroup.of i * FreeGroup.of (i + 1) ^ k (i + 1) * (FreeGroup.of i)⁻¹ *
      FreeGroup.of (i + 1) ^ k (i + 1)

/-- The finitely presented universal Klein-bottle cycle group on `m` generators and `m` relators. -/
abbrev KleinCycleGroup (m : ℕ) (k : ZMod m → ℤ) : Type :=
  PresentedGroup (kleinCycleRelators m k)

/-! ### Part 2: Rattaggi's `2`-dimensional `CAT(0)` lattice `Σ` and simple subgroup `Σ₀` -/

/-- Signed generator in `FreeGroup (Fin 10)`: `0..5` are the six horizontal generators
`a, b, c, d, e, f` and `6..9` are the four vertical generators `x, y, z, w` of Rattaggi's
`(12, 8)`-group `Σ`. -/
def rattaggiSGen (i : Fin 10) (pos : Bool) : FreeGroup (Fin 10) :=
  if pos then FreeGroup.of i else (FreeGroup.of i)⁻¹

/-- A square relator `h₁ * v₁ * h₂ * v₂` in `FreeGroup (Fin 10)`. -/
def rattaggiSqRel (h₁ : Fin 10 × Bool) (v₁ : Fin 10 × Bool)
    (h₂ : Fin 10 × Bool) (v₂ : Fin 10 × Bool) : FreeGroup (Fin 10) :=
  rattaggiSGen h₁.1 h₁.2 * rattaggiSGen v₁.1 v₁.2 *
    rattaggiSGen h₂.1 h₂.2 * rattaggiSGen v₂.1 v₂.2

/-- The `24` square relators defining Rattaggi's `(12, 8)`-group `Σ ≤ Aut(T₁₂) × Aut(T₈)`
(Rattaggi, *A finitely presented torsion-free simple group*, Example 3.4), embedding Wise's
`(8, 6)`-group `Δ` as its first `12` squares. Generators `0..5` correspond to `a₁..a₆` and
`6..9` correspond to `b₁..b₄`. -/
def rattaggiRelators : Set (FreeGroup (Fin 10)) :=
  { rattaggiSqRel (0, true) (6, true) (1, false) (7, false),
    rattaggiSqRel (0, true) (7, true) (0, false) (6, false),
    rattaggiSqRel (0, true) (8, true) (1, false) (8, false),
    rattaggiSqRel (0, true) (8, false) (1, false) (7, true),
    rattaggiSqRel (0, true) (6, false) (1, false) (8, true),
    rattaggiSqRel (1, true) (7, true) (1, false) (6, false),
    rattaggiSqRel (2, true) (6, true) (3, false) (7, false),
    rattaggiSqRel (2, true) (7, true) (2, false) (6, false),
    rattaggiSqRel (2, true) (8, true) (3, false) (8, false),
    rattaggiSqRel (2, true) (8, false) (3, false) (7, true),
    rattaggiSqRel (2, true) (6, false) (3, false) (8, true),
    rattaggiSqRel (3, true) (7, true) (3, false) (6, false),
    rattaggiSqRel (0, true) (9, true) (2, true) (9, true),
    rattaggiSqRel (0, true) (9, false) (1, true) (9, false),
    rattaggiSqRel (1, true) (9, true) (4, true) (9, true),
    rattaggiSqRel (2, true) (9, false) (3, false) (9, false),
    rattaggiSqRel (3, true) (9, false) (4, true) (9, false),
    rattaggiSqRel (4, true) (6, true) (5, false) (7, true),
    rattaggiSqRel (4, true) (7, true) (5, false) (7, false),
    rattaggiSqRel (4, true) (8, true) (4, false) (8, false),
    rattaggiSqRel (4, true) (7, false) (5, false) (6, false),
    rattaggiSqRel (4, true) (6, false) (5, false) (6, true),
    rattaggiSqRel (5, true) (8, true) (5, false) (9, false),
    rattaggiSqRel (5, true) (9, true) (5, false) (8, true) }

/-- Rattaggi's finitely presented `(12, 8)`-group `Σ ≤ Aut(T₁₂) × Aut(T₈)`. -/
abbrev RattaggiSigma : Type :=
  PresentedGroup rattaggiRelators

/-- The parity homomorphism `Σ →* (ZMod 2 × ZMod 2)` sending horizontal generators `0..5` to
`(1, 0)` and vertical generators `6..9` to `(0, 1)`. -/
def rattaggiParity : RattaggiSigma →* Multiplicative (ZMod 2 × ZMod 2) :=
  PresentedGroup.toGroup
    (f := fun i : Fin 10 =>
      Multiplicative.ofAdd (if i.val < 6 then (1, 0) else (0, 1)))
    (by
      intro r hr
      simp only [rattaggiRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide)

/-- Rattaggi's index-`4` even-even subgroup `Σ₀ = ker(rattaggiParity) ≤ Σ`, proved simple and
torsion-free in Rattaggi (arXiv:math/0411546, Theorem 3.5); it is a cocompact lattice in
`Aut(T₁₂) × Aut(T₈)` and hence `CAT(0)`. -/
abbrev RattaggiSigma0 : Subgroup RattaggiSigma :=
  rattaggiParity.ker

/-! ### Part 3: The netness barrier for Klein-bottle relations -/

/-- A subgroup `H ≤ GLₙ(ℂ)` is *net* (in the sense of Borel) if for every `g ∈ H`, the subgroup of
`ℂˣ` generated by all eigenvalues of `g` is torsion-free. -/
def IsNetMatrixGroup {n : ℕ} (H : Subgroup (GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  ∀ g ∈ H,
    IsMulTorsionFree
      (Subgroup.closure
        {μ : ℂˣ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ g.1.mulVec v = (μ : ℂ) • v})

/-! ### Part 4: A torsion-free, net, cocompact lattice in `PSL₂(ℝ) × PSL₂(ℝ)` that is not diffuse -/

/-- The ring of integers `ℤ[φ] = ℤ[X]/(X² - X - 1)` of `ℚ(√5)`, implemented via Mathlib's
`QuadraticAlgebra ℤ 1 1`. -/
abbrev GoldenRing : Type :=
  QuadraticAlgebra ℤ 1 1

/-- The quaternion order `𝒪_D = ℤ[φ] + ℤ[φ]i + ℤ[φ]j + ℤ[φ]ij` inside the division algebra
`D = (2, 2 + φ / ℚ(√5))` (split at both real places, ramified at `(2)` and `(√5)`), implemented via
Mathlib's `QuaternionAlgebra`. -/
abbrev QuatOrder : Type :=
  QuaternionAlgebra GoldenRing 2 0 ⟨2, 1⟩

/-- The norm-one unit group `𝒪_D¹` as a subgroup of `QuatOrderˣ`, consisting of units satisfying
`u * star u = 1`. -/
def QuatNormOne : Subgroup QuatOrderˣ where
  carrier := {u | u.1 * star u.1 = 1}
  mul_mem' {u v} hu hv := by
    change (u.1 * v.1) * star (u.1 * v.1) = 1
    calc (u.1 * v.1) * star (u.1 * v.1)
        = u.1 * (v.1 * star v.1) * star u.1 := by
          rw [star_mul]
          simp only [mul_assoc]
      _ = 1 := by rw [hv, mul_one, hu]
  one_mem' := by
    change (1 : QuatOrder) * star (1 : QuatOrder) = 1
    simp
  inv_mem' {u} hu := by
    change (u⁻¹ : QuatOrderˣ).1 * star (u⁻¹ : QuatOrderˣ).1 = 1
    have hinv : (u⁻¹ : QuatOrderˣ).1 = star u.1 :=
      Units.inv_eq_of_mul_eq_one_right hu
    rw [hinv, star_star, ← hinv]
    exact u.inv_mul

/-- The element `-1` of `QuatNormOne`. -/
def negOneNormOne : QuatNormOne :=
  ⟨-1, by
    change (-1 : QuatOrder) * star (-1 : QuatOrder) = 1
    simp⟩

/-- The central subgroup `{±1}` of `QuatNormOne`. -/
def centralSign : Subgroup QuatNormOne :=
  Subgroup.closure {negOneNormOne}

instance centralSign_normal : centralSign.Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [centralSign, Subgroup.mem_closure_singleton] at hx ⊢
  obtain ⟨k, rfl⟩ := hx
  refine ⟨k, ?_⟩
  have hcomm : Commute g negOneNormOne := by
    apply Subtype.ext
    apply Units.ext
    change g.1.1 * (-1 : QuatOrder) = (-1 : QuatOrder) * g.1.1
    simp
  have hcommk : Commute g (negOneNormOne ^ k) := hcomm.zpow_right k
  rw [hcommk.eq, mul_inv_cancel_right]

/-- The irreducible cocompact arithmetic lattice `Γ = 𝒪_D¹ / {±1} ≤ PSL₂(ℝ) × PSL₂(ℝ)`. -/
abbrev PSL2x2Lattice : Type :=
  QuatNormOne ⧸ centralSign

/-- Real embedding of `ℤ[φ]` into `ℝ` sending `φ ↦ (1 + √5) / 2` (for `sign = true`) or
`φ ↦ (1 - √5) / 2` (for `sign = false`). -/
noncomputable def goldenToReal (sign : Bool) : GoldenRing →+* ℝ :=
  (QuadraticAlgebra.lift
    ⟨(if sign then (1 + Real.sqrt 5) / 2 else (1 - Real.sqrt 5) / 2), by
      cases sign <;>
        · simp only [Bool.false_eq_true, ↓reduceIte]
          ring_nf
          rw [Real.sq_sqrt (by norm_num)]
          ring⟩).toRingHom

/-- Explicit `2 × 2` real matrix representation of `QuatOrder` at each real place `sign ∈ {true,
false}`, sending `x₀ + x₁i + x₂j + x₃k` into `M₂(ℝ)` with determinant equal to the reduced norm. -/
noncomputable def quatToMatReal (sign : Bool) (x : QuatOrder) : Matrix (Fin 2) (Fin 2) ℝ :=
  let σ := goldenToReal sign
  let s2 := Real.sqrt 2
  let b := σ ⟨2, 1⟩
  !![σ x.re + σ x.imI * s2, σ x.imJ + σ x.imK * s2;
     b * (σ x.imJ - σ x.imK * s2), σ x.re - σ x.imI * s2]

end Collision.Cocompact
