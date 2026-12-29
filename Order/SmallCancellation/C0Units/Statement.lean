/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Amen.Statement
public import Order.Hyperbolic3.Census.Statement
public import Order.SmallCancellation.Ivanov.Statement
public import Collision.Units
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Definitions: Weighted Small Cancellation Van Kampen Diagrams and Two-Cycle Rigidity

Defines weighted small cancellation `C'_ω(λ)` (`wordWeight`, `SatisfiesWeightedCPrime`,
`InWeightedBall`, `HasLeftWeightedDiamLe`, `HasRightWeightedDiamLe`), two-cycle block supports
(`blockA`, `blockB`, `gmRels`, `sWeight`, `Gm2`, `Gm7`, `Gm20`, `gmBlockA`, `gmBlockB`), and
index-2 group-ring helpers (`embedSubgroup`, `elemConjHom`). Reuses `Ivanov.isInvLetter`,
`Ivanov.IsCyclicallyReduced`, `Ivanov.Symmetrized`, and `Ivanov.IsPiece` from
`Order.SmallCancellation.Ivanov.Statement`, `Classify.PresGroup` from
`Order.Hyperbolic3.Census.Statement`, `Collision.HasTrivialUnits`, and `AmenUP.IsLocallyIndicable`.
The seven proved theorems are exported in `Order.SmallCancellation.C0Units.Proved` under
`namespace C0Units2.Proved`.
-/

@[expose] public section

namespace C0Units2

open Classify Ivanov Finset MonoidAlgebra

/-! ### Part 1: Weighted small cancellation definitions (`C'_ω(λ)`) -/

/-- Total nonnegative weight `ω(w) = ∑ ω(l.1)` of `w : Word n` under `ω : Fin n → ℕ`. -/
def wordWeight {n : ℕ} (ω : Fin n → ℕ) (w : Word n) : ℕ :=
  (w.map fun l => ω l.1).sum

/-- Weighted metric small cancellation condition `C'_ω(λ)` for a finite relator list `R`:
`0 < λ`, every relator `r ∈ R` is nonempty, cyclically reduced, and of positive `ω`-weight, and
every piece `p` that is a prefix of a symmetrized relator `r ∈ Symmetrized R` satisfies
`ω(p) < λ * ω(r)`. Setting `ω ≡ 1` recovers classical `C'(λ)`. -/
def SatisfiesWeightedCPrime {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n))
    (lam : ℚ) : Prop :=
  0 < lam ∧
  (∀ r ∈ R, r ≠ [] ∧ IsCyclicallyReduced r ∧ 0 < wordWeight ω r) ∧
  ∀ r ∈ Symmetrized R, ∀ p : Word n, IsPiece R p → p <+: r →
    (wordWeight ω p : ℚ) < lam * (wordWeight ω r : ℚ)

/-- Membership in the weighted ball `B_ω(r)` of radius `r` around `1` in `PresGroup R`. -/
def InWeightedBall {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n)) (r : ℕ)
    (g : PresGroup R) : Prop :=
  ∃ w : Word n, evalWord R w = g ∧ wordWeight ω w ≤ r

/-- Left-invariant weighted diameter bound `ω(x⁻¹ y) ≤ d` on a finite subset `A`. -/
def HasLeftWeightedDiamLe {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n)) (d : ℕ)
    (A : Finset (PresGroup R)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, InWeightedBall ω R d (x⁻¹ * y)

/-- Right-invariant weighted diameter bound `ω(x y⁻¹) ≤ d` on a finite subset `B`. -/
def HasRightWeightedDiamLe {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n)) (d : ℕ)
    (B : Finset (PresGroup R)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, InWeightedBall ω R d (x * y⁻¹)

/-- A pair `(a, b) ∈ A × B` is a unique product of `(A, B)` if `a * b` has no other factorization
in `A × B`. -/
def IsUniqueProduct {G : Type*} [Mul G] (A B : Finset G) (a b : G) : Prop :=
  a ∈ A ∧ b ∈ B ∧ ∀ a' ∈ A, ∀ b' ∈ B, a' * b' = a * b → a' = a ∧ b' = b

/-! ### Part 2: Two-cycle block supports -/

/-- The left block support `⋃_{i, 0 ≤ r ≤ p i} {x i * u ^ r}` of a two-cycle block system. -/
def blockA {G : Type*} [Group G] {m : ℕ} (x : ZMod m → G) (u : G)
    (p : ZMod m → ℕ) : Set G :=
  {g | ∃ (i : ZMod m) (r : ℕ), r ≤ p i ∧ g = x i * u ^ r}

/-- The right block support `⋃_{j, 0 ≤ t ≤ q j} {u ^ t * y j}` of a two-cycle block system. -/
def blockB {G : Type*} [Group G] {m : ℕ} (y : ZMod m → G) (u : G)
    (q : ZMod m → ℕ) : Set G :=
  {g | ∃ (j : ZMod m) (t : ℕ), t ≤ q j ∧ g = u ^ t * y j}

/-! ### Part 3: The `G_m` family and canonical non-UP supports -/

/-- Relators `[u¹ s u² s ⋯ uᵐ s, u⁻¹ s u⁻² s ⋯ u⁻ᵐ s]` for `G_m`. -/
def gmRels (m : ℕ) : List (Word 2) :=
  [posRelWord [g0] [g1] ((List.range m).map (· + 1)),
   negRelWord [g0] [g1] ((List.range m).map (· + 1))]

/-- The `s`-count generator weight `ω(u) = 0, ω(s) = 1` on `Fin 2`. -/
def sWeight : Fin 2 → ℕ :=
  fun i => if i = ⟨1, by decide⟩ then 1 else 0

/-- Sharpness instance `G₂` (`H₁ = ℤ/12`, abelian of order `12`). -/
abbrev Gm2 : Type := PresGroup (gmRels 2)

/-- Weighted `C(7)` threshold instance `G₇` (`H₁ = ℤ/7 ⊕ ℤ/56`, `|H₁| = 392`). -/
abbrev Gm7 : Type := PresGroup (gmRels 7)

/-- Classical `C'(1/6)` threshold instance `G₂₀`
(`H₁ = ℤ/10 ⊕ ℤ/840`, `|H₁| = 8400`). -/
abbrev Gm20 : Type := PresGroup (gmRels 20)

/-- The `k`-th block prefix word `u¹ s u² s ⋯ uᵏ s` for `G_m`. -/
def gmPrefixWord (k : ℕ) : Word 2 :=
  posRelWord [g0] [g1] ((List.range k).map (· + 1))

/-- The `k`-th block suffix word `(u⁻¹ s u⁻² s ⋯ u⁻ᵏ s)⁻¹` for `G_m`. -/
def gmSuffixWord (k : ℕ) : Word 2 :=
  wordInv (negRelWord [g0] [g1] ((List.range k).map (· + 1)))

/-- Explicit word list for the canonical left non-UP support `A_m` in `G_m`. -/
def gmBlockAList (m : ℕ) : List (Word 2) :=
  (List.range m).flatMap fun i =>
    (List.range (i + 2)).map fun r =>
      gmPrefixWord i ++ repeatWord [g0] r

/-- Explicit word list for the canonical right non-UP support `B_m` in `G_m`. -/
def gmBlockBList (m : ℕ) : List (Word 2) :=
  (List.range m).flatMap fun j =>
    (List.range (j + 2)).map fun t =>
      repeatWord [g0] t ++ gmSuffixWord j

/-- Canonical left non-UP support `A_m ⊆ G_m`. -/
def gmBlockA (m : ℕ) : Set (PresGroup (gmRels m)) :=
  evalWord (gmRels m) '' {w | w ∈ gmBlockAList m}

/-- Canonical right non-UP support `B_m ⊆ G_m`. -/
def gmBlockB (m : ℕ) : Set (PresGroup (gmRels m)) :=
  evalWord (gmRels m) '' {w | w ∈ gmBlockBList m}

/-! ### Part 4: Index-2 group-ring helpers -/

/-- Canonical ring inclusion `R[H] →+* R[G]` for a subgroup `H ≤ G`. -/
noncomputable def embedSubgroup {R G : Type*} [Semiring R] [Group G] (H : Subgroup G) :
    MonoidAlgebra R H →+* MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainRingHom R H.subtype

/-- Conjugation `h ↦ t * h * t⁻¹` of `π.ker` by a coset representative `t ∈ G`. -/
def elemConjHom {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (t : G) :
    π.ker →* π.ker where
  toFun h := ⟨t * (h : G) * t⁻¹, by
    simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp h.2]⟩
  map_one' := by
    ext
    simp
  map_mul' x y := by
    ext
    simp [mul_assoc]

end C0Units2
