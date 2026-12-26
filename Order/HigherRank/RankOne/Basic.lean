module

public import Collision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The first congruence subgroup of `SL₂(ℤ_p)` and residually-`p` groups

Craig and Linnell conjecture that every uniform pro-`p` group has unique products. The smallest
non-solvable example is `SL₂¹(ℤ_p) = ker(SL₂(ℤ_p) → SL₂(ℤ/pℤ))`, a uniform pro-`p` group of
dimension three for odd `p`. This file defines that group together with the notion of a
residually-`p` group, which governs which abstract groups can embed in a congruence subgroup of
`SLₙ(ℤ)` of level `p`.
-/

@[expose] public section

namespace Collision.BW14

/-- The first congruence subgroup `SL₂¹(ℤ_p) = ker(SL₂(ℤ_p) → SL₂(ℤ/pℤ))`, a 3-dimensional
uniform pro-`p` group for every odd prime `p`. -/
noncomputable def SL2PadicGamma1 (p : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]) :=
  (Matrix.SpecialLinearGroup.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ker

/-- A group `G` is *residually-`p`* (residually a finite `p`-group) if every nontrivial element
lies outside a normal subgroup of `p`-power index. -/
def IsResiduallyP (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G), N.Normal ∧ ∃ k : ℕ, N.index = p ^ k ∧ g ∉ N

end Collision.BW14
