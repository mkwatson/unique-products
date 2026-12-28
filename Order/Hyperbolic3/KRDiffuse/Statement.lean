/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Hyperbolic3.PeakFree.Statement
public import Mathlib.Algebra.Group.Center
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Torsion

/-!
# Definitions for `SL(2, ℂ)` and `PSL(2, ℂ)` groups with quadratic integer traces

This file defines negative quadratic discriminants, fundamental negative discriminants,
embedded imaginary quadratic orders `𝒪_D ⊂ ℂ`, and `PSL(2, ℂ)`. The proved theorems on
these definitions are exported in `Order.Hyperbolic3.KRDiffuse.Proved`.

## Main definitions

* `KRDiffuse.IsQuadDisc`: a negative integer `D < 0` with `4 ∣ D` or `4 ∣ (D - 1)`.
* `KRDiffuse.IsFundamentalNegDisc`: a negative integer `D < 0` that is either squarefree
  with `4 ∣ (D - 1)` or divisible by `4` with `D / 4` squarefree and congruent to `2` or
  `3` modulo `4`.
* `KRDiffuse.exceptionalDiscs`: the finite set `{-3, -4, -7, -8, -11}`.
* `KRDiffuse.quadInt`: the complex number `(a + b * i * √(-D)) / 2`.
* `KRDiffuse.IsQuadInt`: existence of integers `a, b` with `2 ∣ (a - b * D)` and
  `z = quadInt D a b`.
* `KRDiffuse.PSL2C`: the quotient group `SL(2, ℂ) ⧸ Z(SL(2, ℂ))`.
-/

@[expose] public section

namespace KRDiffuse

open Complex Matrix UPMech

/-- A negative integer `D < 0` satisfying `4 ∣ D` or `4 ∣ (D - 1)`. -/
def IsQuadDisc (D : ℤ) : Prop :=
  D < 0 ∧ (4 ∣ D ∨ 4 ∣ (D - 1))

/-- A negative integer `D < 0` such that either `4 ∣ (D - 1)` and `D` is squarefree, or
`4 ∣ D`, `D / 4` is squarefree, and `4 ∣ (D / 4 - 2)` or `4 ∣ (D / 4 - 3)`. -/
def IsFundamentalNegDisc (D : ℤ) : Prop :=
  D < 0 ∧
    ((4 ∣ (D - 1) ∧ Squarefree D) ∨
      (4 ∣ D ∧ Squarefree (D / 4) ∧ (4 ∣ (D / 4 - 2) ∨ 4 ∣ (D / 4 - 3))))

/-- The five integers `{-3, -4, -7, -8, -11}`. -/
def exceptionalDiscs : Finset ℤ :=
  {-3, -4, -7, -8, -11}

/-- The complex number `(a + b * i * √(-D)) / 2` for integers `D, a, b`. -/
noncomputable def quadInt (D : ℤ) (a b : ℤ) : ℂ :=
  ⟨(a : ℝ) / 2, (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2⟩

/-- Existence of integers `a, b` with `2 ∣ (a - b * D)` and `z = quadInt D a b`. -/
def IsQuadInt (D : ℤ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, 2 ∣ (a - b * D) ∧ z = quadInt D a b

/-- The projective special linear group `SL(2, ℂ) / Z(SL(2, ℂ))`. -/
abbrev PSL2C : Type :=
  UPMech.SL2C ⧸ Subgroup.center UPMech.SL2C

end KRDiffuse
