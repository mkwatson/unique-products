/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.Mechanism
public import Order.Units.Commensuration
public import Order.Units.CoreBarrier
public import Order.Units.Valuation
public import Order.Units.FreeBall
public import Order.Units.LRAT

/-!
# Where Integral Units Can Come From

Unified Lean 4 development collecting twelve headline theorems on integral group-ring unit
mechanisms, commensuration and valuation barriers, and certified finite-support exclusions
on top of the `Collision` library:

* `Units.Mechanism`: noncommutative O'Neill-Astra commutator gain, conjugation-debt ideal
  containment, and noncommutative Bartholdi-Mikhailov twisted-unitary commutators.
* `Units.Commensuration`: exact cyclic-subgroup Ore dichotomy and torsion-abelianization collapse
  of commensurated infinite cyclic subgroups.
* `Units.CoreBarrier`: non-Ore coset-separation core barrier and the no-`ℤ²` inversion obstruction.
* `Units.Valuation`: ring-valuation collapse under torsion abelianization and `p`-integrality of
  augmentation-`1` rational units when `𝔽_p[G]` has no zero divisors.
* `Units.FreeBall`: diffuseness of free groups (`Collision.Diffuse`) and the Free-Ball Girth
  Unit-Exclusion Theorem.
* `Units.LRAT`: kernel-verified universal two-sided LRAT unit-exclusion soundness over every
  nontrivial semiring without zero divisors.
-/
