module

public import Collision
public import Order.Kappa.Extensions
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions: Geometric upper bounds for collision capacity

Defines the `SL₂(ℂ)` sub-2 trace-clique invariants and inversion-free simplicial tree action
predicate in `namespace KappaGeom`, built on top of `Collision` and `Order.Kappa.Extensions`. The
12 headline theorems on these definitions are proved in the sibling modules under
`Order.Kappa.Geom.*` and re-exported in `Order.Kappa.Geom.Proved` (`namespace KappaGeom.Proved`).
-/

@[expose] public section

namespace KappaGeom

open Collision Finset
open scoped Pointwise

/-! ### Part 1: The `SL₂(ℂ)` Frobenius-trace ceiling and trace-clique invariants -/

/-- Squared Frobenius norm `∑ i j, ‖g i j‖ ^ 2` of a matrix in `SL₂(ℂ)`. -/
noncomputable def frobNormSq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖g.1 i j‖ ^ 2

/-- A finite subset `S` of a subgroup `G ≤ SL₂(ℂ)` is a *sub-2 trace clique* if every pair of
distinct elements `u, v ∈ S` satisfies `‖trace (u * v⁻¹)‖ < 2`. -/
def IsSubTwoTraceClique (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (S : Finset G) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ‖Matrix.trace (u * v⁻¹ : G).1.1‖ < 2

/-- The *sub-2 trace-clique number* `ω_{<2}(G)` of a subgroup `G ≤ SL₂(ℂ)`: the supremum in `ℕ∞`
of cardinalities of finite sub-2 trace cliques in `G`. -/
noncomputable def traceCliqueNumber (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ S : Finset G, IsSubTwoTraceClique G S ∧ (S.card : ℕ∞) = n }

/-- A subgroup `G ≤ SL₂(ℂ)` is *discrete* if every Frobenius-norm ball in `G` is finite. -/
def IsDiscreteSL2C (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∀ R : ℝ, { g : G | frobNormSq g.1 ≤ R }.Finite

/-- A subgroup `G ≤ SL₂(ℂ)` is *purely loxodromic* if no nontrivial element has real trace in the
closed interval `[-2, 2]` (ruling out `-I`, elliptics, parabolics, and non-commuting elements
sharing an eigenvector). -/
def IsPurelyLoxodromic (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∀ g : G, g ≠ 1 → ¬ ((Matrix.trace g.1.1).im = 0 ∧ |(Matrix.trace g.1.1).re| ≤ 2)

/-- A subgroup `G ≤ SL₂(ℂ)` has *finitely many short classes* if every nontrivial element with
`‖trace g‖ < 2` is conjugate in `G` to an element of a single finite subset `C ⊆ G`. -/
def HasFinitelyManyShortClasses (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ C : Finset G, ∀ g : G, g ≠ 1 → ‖Matrix.trace g.1.1‖ < 2 →
    ∃ γ ∈ C, ∃ x : G, g = x * γ * x⁻¹

/-! ### Part 2: Inversion-free simplicial tree actions -/

/-- A group `G` acts on a graph `(V, T)` as a *tree action without edge inversions* if `T` is a
tree, every `g ∈ G` preserves adjacency, and no `g ∈ G` exchanges the endpoints of an edge. -/
def IsTreeActionWithoutInversions {G V : Type*} [Group G] [MulAction G V]
    (T : SimpleGraph V) : Prop :=
  T.IsTree ∧
  (∀ (g : G) {u v : V}, T.Adj u v → T.Adj (g • u) (g • v)) ∧
  (∀ (g : G) {u v : V}, T.Adj u v → ¬ (g • u = v ∧ g • v = u))

end KappaGeom
