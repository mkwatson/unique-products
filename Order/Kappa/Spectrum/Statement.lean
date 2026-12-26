module

public import Collision
public import Order.Uniform.Statement
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Definitions: Residual `p`-group floors and quantitative two-monoid minimality

Defines the residual finite-`p`-group predicate `IsResiduallyPGroup`, the alias
`SLnPadicGammaK` (reusing `Collision.Uniform.SLnPadicGammaK`), and the two-monoid prefix/suffix
supports and canonical-collision predicates in `namespace Spectrum`, built on top of `Collision`
and `Order.Uniform.Statement`:

* `Spectrum.IsResiduallyPGroup`: every nontrivial element lies outside a normal subgroup of
  finite `p`-power index.
* `Spectrum.SLnPadicGammaK`: alias for `Collision.Uniform.SLnPadicGammaK`.
* `Spectrum.TwoMonoidIdx`, `Spectrum.finPrev`, `Spectrum.twoMonoidLeftElem`,
  `Spectrum.twoMonoidRightElem`, `Spectrum.twoMonoidLeft`, `Spectrum.twoMonoidRight`,
  `Spectrum.IsCanonicalTwoMonoidCollision`, `Spectrum.HasOnlyCanonicalCollisions`.

All 19 headline theorems on these definitions are proved in the sibling modules under
`Order.Kappa.Spectrum.*` and re-exported in `Order.Kappa.Spectrum.Proved`
(`namespace Spectrum.Proved`).
-/

@[expose] public section

namespace Spectrum

open Collision Finset
open scoped Pointwise

universe u v

/-! ### Part 1: Residually-(finite `p`-group) predicate -/

/-- A group `G` is *residually a finite `p`-group* if every nontrivial element lies outside a
normal subgroup `N` whose quotient `G ⧸ N` is a finite `p`-group. -/
def IsResiduallyPGroup (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N) ∧ g ∉ N

/-! ### Part 2: Principal congruence subgroups `SL_n^k(ℤ_p)` -/

/-- The `k`-th principal congruence subgroup
`SL_n^k(ℤ_p) = ker(SL_n(ℤ_p) → SL_n(ℤ / p^k ℤ))`, reusing `Collision.Uniform.SLnPadicGammaK`. -/
noncomputable abbrev SLnPadicGammaK (n p k : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :=
  Collision.Uniform.SLnPadicGammaK n p k

/-! ### Part 3: Two-monoid prefix/suffix supports and canonical collisions -/

/-- Index type `Σ i : Fin ps.length, Fin (ps[i] + 1)` parametrizing the prefixes of the positive
two-monoid relation `(u^{p₀} s) ⋯ (u^{p_{m-1}} s) = 1`. -/
abbrev TwoMonoidIdx (ps : List ℕ) : Type :=
  Σ i : Fin ps.length, Fin (ps[i.1] + 1)

/-- Cyclic predecessor on `Fin m` (`m > 0`). -/
def finPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  if h : i.1 = 0 then ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ else ⟨i.1 - 1, by omega⟩

/-- Left prefix element `((u^{p₀} s) ⋯ (u^{p_{i-1}} s)) * u^r` for `(i, r) : TwoMonoidIdx ps`. -/
def twoMonoidLeftElem {G : Type u} [Group G] (u s : G) (ps : List ℕ)
    (α : TwoMonoidIdx ps) : G :=
  ((ps.map fun p ↦ u ^ p * s).take α.1.1).prod * u ^ α.2.1

/-- Right suffix element `u^t * ((u^{-qⱼ} s) ⋯ (u^{-q_{k-1}} s))` for
`(j, t) : TwoMonoidIdx qs`. -/
def twoMonoidRightElem {G : Type u} [Group G] (u s : G) (qs : List ℕ)
    (β : TwoMonoidIdx qs) : G :=
  u ^ β.2.1 * ((qs.map fun q ↦ u⁻¹ ^ q * s).drop β.1.1).prod

open scoped Classical in
/-- Left prefix support `A_TM` of a two-monoid relation `(u^{p₀} s) ⋯ (u^{p_{m-1}} s) = 1`. -/
noncomputable def twoMonoidLeft {G : Type u} [Group G] (u s : G) (ps : List ℕ) : Finset G :=
  Finset.univ.image (twoMonoidLeftElem u s ps)

open scoped Classical in
/-- Right suffix support `B_TM` of a two-monoid relation `(u^{-q₀} s) ⋯ (u^{-q_{k-1}} s) = 1`. -/
noncomputable def twoMonoidRight {G : Type u} [Group G] (u s : G) (qs : List ℕ) : Finset G :=
  Finset.univ.image (twoMonoidRightElem u s qs)

/-- Two index pairs `(α, β)` and `(α', β')` form a *canonical two-monoid collision* if either they
lie in the same `(i, j)` block with the same `u`-exponent sum `r + t = r' + t'`, or one is a
block start `(0, 0)` and the other is the cyclic-predecessor block end `(p_{i-1}, q_{j-1})`. -/
def IsCanonicalTwoMonoidCollision {ps qs : List ℕ}
    (hps : 0 < ps.length) (hqs : 0 < qs.length)
    (α α' : TwoMonoidIdx ps) (β β' : TwoMonoidIdx qs) : Prop :=
  (α.1 = α'.1 ∧ β.1 = β'.1 ∧ α.2.1 + β.2.1 = α'.2.1 + β'.2.1) ∨
  (α.2.1 = 0 ∧ β.2.1 = 0 ∧ α'.1 = finPrev hps α.1 ∧ β'.1 = finPrev hqs β.1 ∧
    α'.2.1 = ps[α'.1.1] ∧ β'.2.1 = qs[β'.1.1]) ∨
  (α'.2.1 = 0 ∧ β'.2.1 = 0 ∧ α.1 = finPrev hps α'.1 ∧ β.1 = finPrev hqs β'.1 ∧
    α.2.1 = ps[α.1.1] ∧ β.2.1 = qs[β.1.1])

/-- A two-monoid configuration `(u, s, ps, qs)` has *only canonical collisions* if the prefix and
suffix parametrizations are injective and every product equality in `A_TM × B_TM` is canonical. -/
def HasOnlyCanonicalCollisions {G : Type u} [Group G] (u s : G)
    (ps qs : List ℕ) (hps : 0 < ps.length) (hqs : 0 < qs.length) : Prop :=
  Function.Injective (twoMonoidLeftElem u s ps) ∧
  Function.Injective (twoMonoidRightElem u s qs) ∧
  ∀ (α α' : TwoMonoidIdx ps) (β β' : TwoMonoidIdx qs),
    twoMonoidLeftElem u s ps α * twoMonoidRightElem u s qs β =
      twoMonoidLeftElem u s ps α' * twoMonoidRightElem u s qs β' →
    IsCanonicalTwoMonoidCollision hps hqs α α' β β'

end Spectrum
