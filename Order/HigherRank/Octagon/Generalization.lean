module

public import Collision
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The `B₂` octagon criterion for non-diffuseness and the distortion barrier: definitions

The Heisenberg hexagon criterion (`A₂`) shows that every split Chevalley group containing an `A₂`
root subsystem fails to be virtually diffuse. Among irreducible reduced root systems of rank at
least `2`, the sole system without an `A₂` subsystem is `B₂ ≅ C₂`, corresponding to the symplectic
group `Sp₄(ℤ)`.

This file collects the definitions for the `B₂` octagon criterion: the structure `IsB2Octagon`,
the finitely presented twenty-relator universal octagon group `OctagonGroup α β γ` and its
one-parameter specialization `Sp4OctagonGroup N`, the principal congruence subgroup `SpGamma n N`
of `Matrix.symplecticGroup (Fin n) ℤ`, and symmetric subadditive group length functions
`IsGroupLength`. The proved theorems are collected in `Order.HigherRank.Octagon.HexGen` under
`namespace Collision.HexGen.Proved`.
-/

@[expose] public section

namespace Collision.HexGen

open Filter Finset Matrix

/-- The embedding `j ↦ 2 * j` from `ZMod 4` onto the even (long-root) indices of `ZMod 8`. -/
def longIdx (j : ZMod 4) : ZMod 8 :=
  (2 * j.val : ℕ)

/-- A `B₂` octagon in a group `H`: eight elements `s : ZMod 8 → H` (even indices representing
long roots, odd indices representing short roots) with nonzero integer parameters
`α, γ : ZMod 4 → ℤ` and `β : ZMod 4 → ℤ` satisfying the zero-drift relation `2 * β j = α j * γ j`,
adjacent commutation, orthogonal long-root commutation, step-2 Heisenberg conjugation at each long
root, step-3 Borel conjugation at each short root, and nontriviality of at least one element. -/
structure IsB2Octagon {H : Type*} [Group H] (s : ZMod 8 → H) (α β γ : ZMod 4 → ℤ) : Prop where
  comm_adj : ∀ i : ZMod 8, Commute (s i) (s (i + 1))
  comm_long : ∀ j : ZMod 4, Commute (s (longIdx j)) (s (longIdx j + 2))
  conj_short : ∀ j : ZMod 4,
    s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹ =
      s (longIdx j + 1) * s (longIdx j + 2) ^ γ j
  conj_long : ∀ j : ZMod 4,
    s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ =
      s (longIdx j) * s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j
  zero_drift : ∀ j : ZMod 4, 2 * β j = α j * γ j
  alpha_ne_zero : ∀ j : ZMod 4, α j ≠ 0
  gamma_ne_zero : ∀ j : ZMod 4, γ j ≠ 0
  nontrivial : ∃ i : ZMod 8, s i ≠ 1

/-- The twenty defining relators of the universal `B₂` octagon group `OctagonGroup α β γ` on
eight generators indexed by `ZMod 8`. -/
def octagonRelators (α β γ : ZMod 4 → ℤ) : Set (FreeGroup (ZMod 8)) :=
  (Set.range fun i : ZMod 8 =>
    FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ * (FreeGroup.of (i + 1))⁻¹) ∪
  (Set.range fun j : ZMod 4 =>
    FreeGroup.of (longIdx j) * FreeGroup.of (longIdx j + 2) *
      (FreeGroup.of (longIdx j))⁻¹ * (FreeGroup.of (longIdx j + 2))⁻¹) ∪
  (Set.range fun j : ZMod 4 =>
    FreeGroup.of (longIdx j + 3) * FreeGroup.of (longIdx j + 1) *
      (FreeGroup.of (longIdx j + 3))⁻¹ * (FreeGroup.of (longIdx j + 2)) ^ (-γ j) *
      (FreeGroup.of (longIdx j + 1))⁻¹) ∪
  (Set.range fun j : ZMod 4 =>
    FreeGroup.of (longIdx j + 3) * FreeGroup.of (longIdx j) *
      (FreeGroup.of (longIdx j + 3))⁻¹ * (FreeGroup.of (longIdx j + 2)) ^ (-β j) *
      (FreeGroup.of (longIdx j + 1)) ^ (-α j) * (FreeGroup.of (longIdx j))⁻¹)

/-- The finitely presented universal `B₂` octagon group on eight generators and twenty relators. -/
abbrev OctagonGroup (α β γ : ZMod 4 → ℤ) : Type :=
  PresentedGroup (octagonRelators α β γ)

/-- The one-parameter `Sp₄` specialization of `OctagonGroup` with `α = N`, `β = N²`, and
`γ = 2N`. -/
abbrev Sp4OctagonGroup (N : ℤ) : Type :=
  OctagonGroup (fun _ => N) (fun _ => N ^ 2) (fun _ => 2 * N)

/-! ### Symplectic congruence subgroups -/

/-- Reduction modulo `N` from `Sp_{2n}(ℤ)` to `Sp_{2n}(ℤ/Nℤ)`. -/
def spModNHom (n N : ℕ) :
    Matrix.symplecticGroup (Fin n) ℤ →* Matrix.symplecticGroup (Fin n) (ZMod N) where
  toFun A := ⟨(A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).map (Int.castRingHom (ZMod N)),
    SymplecticGroup.map_mem A.2 (Int.castRingHom (ZMod N))⟩
  map_one' := by
    apply Subtype.ext
    change ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).map (Int.castRingHom (ZMod N))) = 1
    simp
  map_mul' A B := by
    apply Subtype.ext
    change ((A.1 * B.1).map (Int.castRingHom (ZMod N))) =
      A.1.map (Int.castRingHom (ZMod N)) * B.1.map (Int.castRingHom (ZMod N))
    exact Matrix.map_mul

/-- The principal congruence subgroup `SpGamma n N = ker(Sp_{2n}(ℤ) → Sp_{2n}(ℤ/Nℤ))`. -/
def SpGamma (n N : ℕ) : Subgroup (Matrix.symplecticGroup (Fin n) ℤ) :=
  (spModNHom n N).ker

/-! ### Group length functions for the distortion barrier -/

/-- A nonnegative, symmetric, subadditive length function on a group `H`. This captures both word
metrics on finitely generated groups and orbital displacement `g ↦ dist (g • x₀) x₀` for any
isometric action of `H` on a metric space. -/
structure IsGroupLength {H : Type*} [Group H] (ℓ : H → ℝ) : Prop where
  map_one : ℓ 1 = 0
  nonneg : ∀ g : H, 0 ≤ ℓ g
  symm : ∀ g : H, ℓ g⁻¹ = ℓ g
  triangle : ∀ g h : H, ℓ (g * h) ≤ ℓ g + ℓ h

end Collision.HexGen
