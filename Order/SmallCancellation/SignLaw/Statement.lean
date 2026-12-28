/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Collision.Diffuse
public import Order.SmallCancellation.SignLaw.CubeDeps
public import Order.SmallCancellation.Ivanov.Statement
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Torsion

/-!
# Vertex-Link Definitions and the Commutator Family `CommBarrierGroup m`

This file defines vertex links (`cycleLinkAt`, `cycleLinks`, `LinksPairwiseIntersect`,
`HasPureLink`, `HasTwoMonoidLinkPattern`), sign-monotone words (`IsSignMonotone`, `IsPairMonotone`),
and the two-generator, two-relator commutator family `CommBarrierGroup m` built from
`u = [a, b]` and `s = [b⁻¹, a⁻²]`. The proved theorems are exported in
`Order.SmallCancellation.SignLaw.Proved`.
-/

@[expose] public section

namespace SignLaw

open Classify Ivanov

/-! ### Part 1: Vertex links and sign profiles -/

/-- Formal inverse of a single signed letter. -/
def invLetter {n : ℕ} (l : Fin n × Bool) : Fin n × Bool :=
  (l.1, !l.2)

/-- Evaluation of a single signed letter in `PresGroup R`. -/
def evalLetter {n : ℕ} (R : List (Word n)) (l : Fin n × Bool) : PresGroup R :=
  evalWord R [l]

/-- The vertex link at position `i` of a cycle labeled by `w`: the outgoing backward letter
`invLetter w[i - 1]` and the outgoing forward letter `w[i]`. -/
def cycleLinkAt {n : ℕ} (w : Word n) (i : ℕ) (hi : i < w.length) : Finset (Fin n × Bool) :=
  {invLetter (w[(i + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))), w[i]'hi}

/-- The set of all vertex links occurring around the cycle `w`. -/
def cycleLinks {n : ℕ} (w : Word n) : Set (Finset (Fin n × Bool)) :=
  {σ | ∃ (i : ℕ) (hi : i < w.length), σ = cycleLinkAt w i hi}

/-- Two words satisfy bipartite link intersection if every vertex link of `r₁` intersects every
vertex link of `r₂`. -/
def LinksPairwiseIntersect {n : ℕ} (r₁ r₂ : Word n) : Prop :=
  ∀ σ ∈ cycleLinks r₁, ∀ τ ∈ cycleLinks r₂, (σ ∩ τ).Nonempty

/-- A word uses at least two distinct generators in `Fin n`. -/
def UsesTwoGens {n : ℕ} (w : Word n) : Prop :=
  ∃ l₁ ∈ w, ∃ l₂ ∈ w, l₁.1 ≠ l₂.1

/-- A word contains the pure link `{(g, true), (g, false)}` of generator `g`, corresponding to
two cyclically adjacent identical signed letters of generator `g`. -/
def HasPureLink {n : ℕ} (w : Word n) (g : Fin n) : Prop :=
  ({(g, true), (g, false)} : Finset (Fin n × Bool)) ∈ cycleLinks w

/-- A word `w` is `ε`-monotone if every letter `(i, b)` in `w` satisfies `b = ε i`. -/
def IsSignMonotone {n : ℕ} (ε : Fin n → Bool) (w : Word n) : Prop :=
  ∀ l ∈ w, l.2 = ε l.1

/-- A word `w` is `(u, s)`-pair-monotone with signs `(eu, es)` if every letter of `w` lies in
`{(u, eu), (s, es)}`, or every letter lies in `{(u, !eu), (s, !es)}`. -/
def IsPairMonotone {n : ℕ} (u s : Fin n) (eu es : Bool) (w : Word n) : Prop :=
  (∀ l ∈ w, l = (u, eu) ∨ l = (s, es)) ∨ (∀ l ∈ w, l = (u, !eu) ∨ l = (s, !es))

/-- Opposite pair-monotone link pattern on two distinct generators `u, s : Fin n` with no
complementary pure-link collision. -/
def HasTwoMonoidLinkPattern {n : ℕ} (r₁ r₂ : Word n) : Prop :=
  ∃ (u s : Fin n) (eu es : Bool),
    u ≠ s ∧
    IsPairMonotone u s eu es r₁ ∧
    IsPairMonotone u s (!eu) es r₂ ∧
    ¬ (HasPureLink r₁ u ∧ HasPureLink r₂ s) ∧
    ¬ (HasPureLink r₁ s ∧ HasPureLink r₂ u)

/-- `u` is a contiguous subword of `w`. -/
def IsSubword {n : ℕ} (u w : Word n) : Prop :=
  ∃ p q : Word n, w = p ++ u ++ q

/-! ### Part 2: The commutator barrier family -/

/-- Commutator word `u = [a, b] = a b a⁻¹ b⁻¹` on `Fin 2`. -/
def commU : Word 2 :=
  [g0, g1, G0, G1]

/-- Commutator word `s = [b⁻¹, a⁻²] = b⁻¹ a⁻² b a²` on `Fin 2`. -/
def commS : Word 2 :=
  [G1, G0, G0, g1, g0, g0]

/-- Two-relator commutator barrier presentation `[∏ (uⁱ s), ∏ (u⁻ⁱ s)]` on `Fin 2`. -/
def commBarrierRels (m : ℕ) : List (Word 2) :=
  [posRelWord commU commS ((List.range m).map (· + 1)),
   negRelWord commU commS ((List.range m).map (· + 1))]

/-- Presented group for `commBarrierRels m`. -/
abbrev CommBarrierGroup (m : ℕ) : Type :=
  PresGroup (commBarrierRels m)

/-- `C'(1/6)` threshold instance `CommBarrierGroup 20` (`H₁ = ℤ²`, relator length `960`,
piece bound `154 < 960 / 6`). -/
abbrev CommBarrierGroup20 : Type :=
  CommBarrierGroup 20

/-- `C'(1/8)` threshold instance `CommBarrierGroup 28` (`H₁ = ℤ²`, relator length `1792`,
piece bound `218 < 1792 / 8`). -/
abbrev CommBarrierGroup28 : Type :=
  CommBarrierGroup 28

end SignLaw
