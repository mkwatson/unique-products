/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Collision.Diffuse
public import Order.SmallCancellation.Ivanov.Statement
public import Order.SmallCancellation.SignLaw.Statement
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Torsion
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Non-Metric and Angular Small Cancellation Definitions and `T(4)` Families

This file defines the classical small cancellation conditions `C(p)` and `T(q)` (`SatisfiesC`,
`CancelsBoundary`, `SatisfiesT`, `StarAdj`, `IsPositiveRels`, following Lyndon and Schupp,
*Combinatorial Group Theory*, Chapter V.2), the all-positive family
`PosT4Group m = ⟨a, b | ∏_{i=1}^m (a b)^i a, ∏_{i=1}^m b (a b)^i⟩`, and its commutator analogue
`CommT4Group m` obtained by substituting `A = [x, y]` and `B = [x, y⁻¹]`. The proved theorems are
exported in `Order.SmallCancellation.T4UP.Proved`.
-/

@[expose] public section

namespace T4UP

open Classify Ivanov SignLaw

/-! ### Part 1: Non-metric and angular small cancellation (Lyndon and Schupp, Ch. V.2) -/

/-- The classical non-metric small cancellation condition `C(p)` (Lyndon and Schupp, Chapter V.2):
every relator is nonempty and cyclically reduced, and no element of `Symmetrized R` is a
concatenation of fewer than `p` pieces. -/
def SatisfiesC {n : ℕ} (R : List (Word n)) (p : ℕ) : Prop :=
  (∀ r ∈ R, r ≠ [] ∧ IsCyclicallyReduced r) ∧
  ∀ r ∈ Symmetrized R, ∀ ps : List (Word n),
    (∀ u ∈ ps, IsPiece R u) → ps.flatten = r → p ≤ ps.length

/-- Two words cancel at their concatenation boundary if the last letter of `u` is the formal
inverse of the first letter of `v`. -/
def CancelsBoundary {n : ℕ} (u v : Word n) : Prop :=
  ∃ (a b : Fin n × Bool) (u' v' : Word n),
    u = u' ++ [a] ∧ v = b :: v' ∧ isInvLetter a b = true

/-- The classical angular small cancellation condition `T(q)` (Lyndon and Schupp, Chapter V.2):
for every `3 ≤ h < q` and every cyclic sequence `w : Fin h → Word n` of elements of
`Symmetrized R` with no adjacent formal inverses, at least one adjacent product `w i ++ w (i + 1)`
has no boundary cancellation. -/
def SatisfiesT {n : ℕ} (R : List (Word n)) (q : ℕ) : Prop :=
  ∀ (h : ℕ) (_ : 3 ≤ h) (_ : h < q) (w : Fin h → Word n),
    (∀ i, w i ∈ Symmetrized R) →
    (∀ i : Fin h,
      w i ≠ wordInv (w ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩)) →
    ∃ i : Fin h,
      ¬ CancelsBoundary (w i) (w ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩)

/-- Adjacency in the simple Whitehead (star) graph of `R` on signed letters `Fin n × Bool`:
`x` and `y` are adjacent if some nonempty `r ∈ Symmetrized R` starts with `x` and ends with
`invLetter y`. -/
def StarAdj {n : ℕ} (R : List (Word n)) (x y : Fin n × Bool) : Prop :=
  ∃ r ∈ Symmetrized R, ∃ hr : r ≠ [],
    r.head hr = x ∧ r.getLast hr = invLetter y

/-- A finite relator list `R` is positive if every letter of every relator has sign `true`. -/
def IsPositiveRels {n : ℕ} (R : List (Word n)) : Prop :=
  ∀ r ∈ R, ∀ l ∈ r, l.2 = true

/-! ### Part 2: Explicit `C'(λ)-T(4)` families (`PosT4Group` and `CommT4Group`) -/

/-- First all-positive relator `∏_{i=1}^m (a b)^i a` on `Fin 2`. -/
def posT4Rel1 (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ repeatWord [g0, g1] (i + 1) ++ [g0]

/-- Second all-positive relator `∏_{i=1}^m b (a b)^i` on `Fin 2`. -/
def posT4Rel2 (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ [g1] ++ repeatWord [g0, g1] (i + 1)

/-- All-positive two-relator presentation `[posT4Rel1 m, posT4Rel2 m]` on `Fin 2`. -/
def posT4Rels (m : ℕ) : List (Word 2) :=
  [posT4Rel1 m, posT4Rel2 m]

/-- Explicit two-generator, two-relator all-positive group
`H_m = ⟨a, b | ∏_{i=1}^m (a b)^i a, ∏_{i=1}^m b (a b)^i⟩`. -/
abbrev PosT4Group (m : ℕ) : Type :=
  PresGroup (posT4Rels m)

/-- Sharp `C'(1/4)-T(4)` threshold instance `H₁₃ = PosT4Group 13`
(`H₁ = ℤ/13ℤ ⊕ ℤ/195ℤ`, `|H₁| = 2535`, relator length `195`,
piece bound `48 < 195 / 4`). -/
abbrev PosT4Group13 : Type :=
  PosT4Group 13

/-- Sharp `C'(1/6)-T(4)` threshold instance `H₂₁ = PosT4Group 21`
(`H₁ = ℤ/21ℤ ⊕ ℤ/483ℤ`, `|H₁| = 10143`, relator length `483`,
piece bound `80 < 483 / 6`). -/
abbrev PosT4Group21 : Type :=
  PosT4Group 21

/-- Sharp `C'(1/8)-T(4)` threshold instance `H₂₉ = PosT4Group 29`
(`H₁ = ℤ/29ℤ ⊕ ℤ/899ℤ`, `|H₁| = 26071`, relator length `899`,
piece bound `112 < 899 / 8`). -/
abbrev PosT4Group29 : Type :=
  PosT4Group 29

/-- Commutator word `A = [x, y] = x y x⁻¹ y⁻¹` on `Fin 2`. -/
def commA : Word 2 :=
  [g0, g1, G0, G1]

/-- Commutator word `B = [x, y⁻¹] = x y⁻¹ x⁻¹ y` on `Fin 2`. -/
def commB : Word 2 :=
  [g0, G1, G0, g1]

/-- First commutator `T(4)` relator `∏_{i=1}^m (A B)^i A` on `Fin 2`. -/
def commT4Rel1 (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ repeatWord (commA ++ commB) (i + 1) ++ commA

/-- Second commutator `T(4)` relator `∏_{i=1}^m B (A B)^i` on `Fin 2`. -/
def commT4Rel2 (m : ℕ) : Word 2 :=
  (List.range m).flatMap fun i ↦ commB ++ repeatWord (commA ++ commB) (i + 1)

/-- Two-relator commutator `T(4)` presentation `[commT4Rel1 m, commT4Rel2 m]` on `Fin 2`. -/
def commT4Rels (m : ℕ) : List (Word 2) :=
  [commT4Rel1 m, commT4Rel2 m]

/-- Explicit two-generator, two-relator commutator group `CommT4Group m` with `H₁ = ℤ²`. -/
abbrev CommT4Group (m : ℕ) : Type :=
  PresGroup (commT4Rels m)

/-- Sharp `C'(1/6)-T(4)` commutator instance `CommT4Group 21`
(`H₁ = ℤ²`, relator length `1932`, max piece `321 < 1932 / 6`). -/
abbrev CommT4Group21 : Type :=
  CommT4Group 21

/-- Sharp `C'(1/8)-T(4)` commutator instance `CommT4Group 29`
(`H₁ = ℤ²`, relator length `3596`, max piece `449 < 3596 / 8`). -/
abbrev CommT4Group29 : Type :=
  CommT4Group 29

end T4UP
