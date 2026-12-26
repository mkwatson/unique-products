module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Heisenberg hexagons and ravels: definitions

A group is diffuse (Bowditch 2000; Kionke–Raimbault 2016) if every finite nonempty subset has an
extremal point. A single discrete Heisenberg group is bi-orderable and hence diffuse. In contrast,
six elements forming a *Heisenberg hexagon* (adjacent pairs commute and distance-two commutators
equal nonzero powers of the intervening element, as in the `A₂` root system of `SL₃(ℤ)`) force an
explicit finite ravel of size `O(log M)` in the maximum commutator exponent `M`.

This file contains the definitions: extremal points, diffuse groups and ravels in Bowditch's
convention, Heisenberg hexagons, the finitely presented group `HexagonGroup m` on six generators
and twelve relators, and the principal congruence subgroups `Gamma n N ≤ SLₙ(ℤ)`. The theorems
are in `Order.HigherRank.RavelWhy`, and `Order.HigherRank.Convention` compares `Diffuse` with
`Fibres.Diffuse`.
-/
@[expose] public section
namespace HigherRank

/-- An extremal point of a finite subset of a group (Bowditch). -/
def IsExtremal {H : Type*} [Group H] (A : Finset H) (a : H) : Prop :=
  a ∈ A ∧ ∀ g : H, g ≠ 1 → g * a ∉ A ∨ g⁻¹ * a ∉ A

/-- A group is diffuse if every finite nonempty subset has an extremal point. -/
def Diffuse (H : Type*) [Group H] : Prop :=
  ∀ A : Finset H, A.Nonempty → ∃ a, IsExtremal A a

/-- A finite nonempty subset of a group with no extremal points (Bowditch's ravel). -/
def IsRavel {H : Type*} [Group H] (A : Finset H) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, ¬ IsExtremal A a

/-- A Heisenberg hexagon in a group `H`: six elements `s : ZMod 6 → H` with nonzero integer
exponents `m : ZMod 6 → ℤ` such that adjacent elements commute, each distance-two commutator
`[s (i - 1), s (i + 1)]` equals `s i ^ m i`, and at least one element is nontrivial. -/
structure IsHeisenbergHexagon {H : Type*} [Group H] (s : ZMod 6 → H) (m : ZMod 6 → ℤ) : Prop where
  comm_adj : ∀ i : ZMod 6, Commute (s i) (s (i + 1))
  comm_dist2 : ∀ i : ZMod 6,
    s (i - 1) * s (i + 1) * (s (i - 1))⁻¹ * (s (i + 1))⁻¹ = s i ^ m i
  exp_ne_zero : ∀ i : ZMod 6, m i ≠ 0
  nontrivial : ∃ i : ZMod 6, s i ≠ 1

/-- The twelve defining relators of the universal Heisenberg hexagon group `W_hex(m)`. -/
def hexagonRelators (m : ZMod 6 → ℤ) : Set (FreeGroup (ZMod 6)) :=
  (Set.range fun i : ZMod 6 =>
    FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ * (FreeGroup.of (i + 1))⁻¹) ∪
  (Set.range fun i : ZMod 6 =>
    FreeGroup.of (i - 1) * FreeGroup.of (i + 1) * (FreeGroup.of (i - 1))⁻¹ *
      (FreeGroup.of (i + 1))⁻¹ * (FreeGroup.of i) ^ (-m i))

/-- The finitely presented Heisenberg hexagon group `W_hex(m)` on six generators and twelve
relators. -/
abbrev HexagonGroup (m : ZMod 6 → ℤ) : Type :=
  PresentedGroup (hexagonRelators m)

/-- Reduction modulo `N` from `SLₙ(ℤ)` to `SLₙ(ℤ/Nℤ)`. -/
def modNHom (n N : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin n) (ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- The principal congruence subgroup `Γ(N) = ker(SLₙ(ℤ) → SLₙ(ℤ/Nℤ))`. -/
def Gamma (n N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  (modNHom n N).ker

end HigherRank
end
