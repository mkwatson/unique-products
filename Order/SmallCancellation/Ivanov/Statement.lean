/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Torsion
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classical Metric Small Cancellation Definitions and the Family `IvanovGroup m`

This file defines the classical metric small cancellation conditions (`IsCyclicallyReduced`,
`Symmetrized`, `IsPiece`, `SatisfiesCPrime`, `NoProperPower`, following Lyndon and Schupp,
*Combinatorial Group Theory*, Chapter V.2) and the two-generator, two-relator family
`IvanovGroup m = ⟨u, s | u s u² s ⋯ uᵐ s, u⁻¹ s u⁻² s ⋯ u⁻ᵐ s⟩`.
The proved theorems on these definitions are exported in
`Order.SmallCancellation.Ivanov.Proved`.
-/

@[expose] public section


namespace Ivanov

open Classify

/-! ### Part 1: Classical metric small cancellation definitions (Lyndon–Schupp Ch. V.2) -/

/-- Two signed letters cancel in the free group if they share the same generator with opposite
signs. -/
def isInvLetter {n : ℕ} (x y : Fin n × Bool) : Bool :=
  x.1 == y.1 && x.2 == !y.2

/-- A word `w : Word n` is *cyclically reduced* if no two cyclically adjacent letters are formal
inverses (including wrap-around from the last letter to the first). -/
def IsCyclicallyReduced {n : ℕ} (w : Word n) : Prop :=
  ∀ (i : ℕ) (hi : i < w.length),
    isInvLetter (w[i]'hi) (w[(i + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) = false

/-- The symmetrized closure `R*` of a finite relator list `R`: all cyclic rotations of all words
in `R` and their formal inverses. -/
def Symmetrized {n : ℕ} (R : List (Word n)) : Set (Word n) :=
  {u | ∃ r ∈ R, ∃ k : ℕ, u = rotateWord r k ∨ u = rotateWord (wordInv r) k}

/-- A word `p : Word n` is a *piece* relative to `R` if `p` is a common prefix of two distinct
words in `Symmetrized R` (Lyndon–Schupp Ch. V.2). -/
def IsPiece {n : ℕ} (R : List (Word n)) (p : Word n) : Prop :=
  ∃ r₁ ∈ Symmetrized R, ∃ r₂ ∈ Symmetrized R, r₁ ≠ r₂ ∧ p <+: r₁ ∧ p <+: r₂

/-- The classical metric small cancellation condition `C'(λ)` for a finite relator list `R`:
`0 < λ`, every relator in `R` is nonempty and cyclically reduced, and every piece `p` that is a
prefix of a symmetrized relator `r ∈ Symmetrized R` satisfies `|p| < λ |r|`. -/
def SatisfiesCPrime {n : ℕ} (R : List (Word n)) (lam : ℚ) : Prop :=
  0 < lam ∧
  (∀ r ∈ R, r ≠ [] ∧ IsCyclicallyReduced r) ∧
  ∀ r ∈ Symmetrized R, ∀ p : Word n, IsPiece R p → p <+: r →
    (p.length : ℚ) < lam * (r.length : ℚ)

/-- A finite relator list `R` has *no proper powers* if no symmetrized relator represents a `k`-th
power `v ^ k` (`k ≥ 2`) in `FreeGroup (Fin n)`. -/
def NoProperPower {n : ℕ} (R : List (Word n)) : Prop :=
  ∀ r ∈ Symmetrized R, ∀ (v : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k → FreeGroup.mk r ≠ v ^ k

/-! ### Part 2: The explicit 2-generator, 2-relator classical `C'(λ)` family `IvanovGroup m` -/

/-- Positive two-monoid relator `u¹ s u² s ⋯ u^m s` on `Fin 2`. -/
def ivanovPosRel (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ repeatWord [g0] (i + 1) ++ [g1]

/-- Negative two-monoid relator `u⁻¹ s u⁻² s ⋯ u⁻ᵐ s` on `Fin 2`. -/
def ivanovNegRel (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ repeatWord [G0] (i + 1) ++ [g1]

/-- Two-relator presentation list `[ivanovPosRel m, ivanovNegRel m]`. -/
def ivanovRels (m : ℕ) : List (Word 2) :=
  [ivanovPosRel m, ivanovNegRel m]

/-- Explicit 2-generator, 2-relator group
`G_m = ⟨u, s | u¹ s u² s ⋯ u^m s, u⁻¹ s u⁻² s ⋯ u⁻ᵐ s⟩` as Mathlib's `PresentedGroup`. -/
abbrev IvanovGroup (m : ℕ) : Type :=
  PresGroup (ivanovRels m)

/-- Sharp `C'(1/6)` threshold instance `G₂₀ = IvanovGroup 20` (`H₁ = ℤ/10ℤ ⊕ ℤ/840ℤ`,
`|H₁| = 8400`, relator length `230`, maximum piece length `38 < 230 / 6`). -/
abbrev IvanovGroup20 : Type :=
  PresGroup (ivanovRels 20)

/-- Sharp `C'(1/8)` threshold instance `G₂₈ = IvanovGroup 28` (`H₁ = ℤ/14ℤ ⊕ ℤ/1624ℤ`,
`|H₁| = 22736`, relator length `434`, maximum piece length `54 < 434 / 8`). -/
abbrev IvanovGroup28 : Type :=
  PresGroup (ivanovRels 28)

/-- Direct `Classify.NonUPCert.twoMonoid` certificate for `IvanovGroup m` (`m ≥ 3`) using the
upper-triangular modular representation `u ↦ [[1, 2], [0, 1]]`, `s ↦ [[1, 1], [0, 1]]` in
`SL₂(ℤ/mℤ)`. -/
def ivanovCert (m : ℕ) : NonUPCert 2 :=
  .twoMonoid
    { modulus := m, gens := [⟨1 % m, 2 % m, 0, 1 % m⟩, ⟨1 % m, 1 % m, 0, 1 % m⟩] }
    [g0] [g1]
    ((List.range m).map (· + 1))
    ((List.range m).map (· + 1))
    [⟨0, 0, 0, true⟩]
    [⟨0, 1, 0, true⟩]

end Ivanov
end
