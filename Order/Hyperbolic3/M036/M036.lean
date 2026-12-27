module
public import Order.Hyperbolic3.M036.M036Proved

/-!
# A non-diffuse group with unique products: `π₁(m036(-3, 2))`

This library gives a self-contained, kernel-checked proof that the two-generator
fundamental group of the closed orientable arithmetic hyperbolic 3-manifold
`m036(-3, 2)`,

`G = ⟨a, b | a a b a a b⁻¹ b⁻¹ a⁻¹ b⁻¹ b⁻¹, a b b a b b b a b b a b a a b⟩`,

has the unique product property (Mathlib's `UniqueProds`) yet is not diffuse in
the sense of Bowditch. Together, the two headline theorems `M036.Proved.up` and
`M036.Proved.not_diffuse_final` (matching the frozen statements in `Statement.lean`
definitionally) answer Question 1 of Steffen Kionke and Jean Raimbault
(*On geometric aspects of diffuse groups*, Doc. Math. 21 (2016), 873–915,
arXiv:1411.6449).

Every step of both proofs is checked inside Lean's kernel (`decide +kernel`, no
unverified compiler reductions, no unproven placeholders, no heartbeat limit bumps,
and only the three standard axioms `propext`, `Classical.choice`, `Quot.sound`).

## Proof architecture

### 1. The non-diffuse ravel (`Order`, `Checker`, `M44`, `NotDiffuse`)
A finite nonempty subset `S ⊆ G` is a *ravel* if every `x ∈ S` admits `g ≠ 1`
with both `g x` and `g⁻¹ x` in `S`. `M44.lean` exhibits an explicit eight-element
subset of `G`, separates its eight elements via a homomorphism `G → S₈`, and
certifies all eight midpoint relations with explicit relator scripts.
`NotDiffuse.lean` constructs the group isomorphism between the internal
presentation `Witness.M44.GroupOfFilling` and the frozen `PresentedGroup`
`M036.G`, establishing `¬ M036.Diffuse M036.G`.

### 2. The Eisenstein `SL₂(ℂ)` representation and faithfulness (`Five`, `Kernel`, `Nine`, `Character`, `Words`, `Representation`, `Automorphisms`, `SymmetricFrame`, `Dirichlet`, `Faithfulness`)
Let `t = (1 + i√3) / 2` be a primitive sixth root of unity (`t² = t - 1`).
`Representation.lean` builds the explicit diagonal-frame representation
`ρ : G → SL₂(ℂ)` sending `a` to `diag(λ, μ)` with `λ + μ = t`, `λ μ = 1`,
`1.539 < |λ| < 1.540`, and `b` to a conjugate of `a` with `tr(ρ(ab)) = 1 - t`.
The matrix of every word expands over the Eisenstein order `ℤ[t]{I, A, B, AB}`
(`Words.lean`), giving two finite-quotient trace invariants:
- Modulo 2 (`Five.lean`), every element of the index-5 cyclic subgroup
  `K = ker(G → ℤ/5)` has even Eisenstein trace (hence `|tr| ≥ 2` when nonzero).
- Modulo 3 (`Nine.lean`), every element satisfies `|tr(ρ g)|² = 3k + 1`, so any
  short-trace element (`|tr| < 2`) has `tr ∈ {±t, ±(1 - t), ±1}`, and the
  index-9 subgroup `K₉ = ker(G → (ℤ/3)²)` is already diffuse once `tr = -1`
  is excluded.

To avoid importing external manifold topology, `SymmetricFrame.lean`,
`Dirichlet.lean`, and `Faithfulness.lean` prove directly in Lean that `ρ` is
faithful and discrete:
- Conjugating `ρ` into a symmetric Hermitian frame `ρSym` makes the squared
  Frobenius norm `2 F_sym(v) = a + b√3` (`a, b ∈ ℕ`) strictly discrete, and an
  exhaustive finite check (`small_elements`) classifies `F_sym ≤ 7/2` as
  `{I, a±1, b±1}`.
- In Minkowski coordinates `Φ(m) = m m* ∈ ℝ^{3,1}`, the 22-face Dirichlet
  polyhedron around `I` has Klein radius `< 81/100` (certified via `V₄` symmetry
  and a 654-leaf exact integer KD-tree). This gives Dirichlet descent into the
  certified finite balls `B₁₀` (`F_sym ≤ 10`, 67 elements) and `B₁₂`
  (`F_sym ≤ 12`, 103 elements), ruling out `tr = -1` (`Nine.NoThird`) and
  showing every short-trace element is conjugate to one of 48 short words in
  `Partners.lean`.
- `Automorphisms.lean` constructs explicit automorphisms `swap`, `inv`, `σ`, `τ`
  of `G` via relator scripts and shows that all 48 short words lie in the orbit
  of `a`.
- `Faithfulness.lean` certifies the complete `67 × 67` multiplication table of
  `B₁₀` with relator scripts and applies an elementary 2D dyadic Lebesgue grid
  homotopy in Minkowski space to telescope any loop with `ρSym(w) = I` to
  `w = 1` in `G`.

### 3. The norm-growth cover argument for unique products (`Boundary`, `Estimates`, `Frame`, `Certificate`, `Enclosure`, `Condition`, `FullBase`, `FullPool`, `CoverBase`, `SharpBounds`, `CoverGeom`, `CoverPrune`, `MovePool*`, `CoverVerifier`, `CoverShard*`, `M036Proved`)
Suppose `G` failed unique products (`X, Y ⊆ G` nonempty finite with no unique
product). By separating linear forms (`Boundary.lean`, `Frame.lean`), there is a
maximal wedge product `|ρ(x)p ∧ ρ(y)q|` on `X × Y`; any collision at the peak
produces a nontrivial element `g` whose trace satisfies `|tr(ρ g)| < 2` by the
complex parallelogram law (`Boundary.sharp`). Conjugating and applying the
automorphism orbit sends `g` to `a = diag(λ, μ)`. Rescaling `(p, q)` to
`(1, t), (u, 1)` and quotienting by the normalizer `σ` and the involution
`(t, u) ↦ (-u, -t)` (`CoverBase.rays_neg_swap`) confines `(t, u)` to a compact
4-dimensional domain `HalfRegion ⊂ ℂ²`.

Why is checking `HalfRegion` a **finite** computation?
1. *Norm ceiling*: at any point `(t, u) ∈ HalfRegion` and any current anchor
   pair `(x, y)` in a derivation tree, any group element `m` that can keep both
   `(m x) ∧ y` and `x ∧ (m y)` inside the peak area `D = |1 - tu|` must satisfy
   both the exact trace ceiling `|tr(m)| · |x ∧ y| ≤ 2 D` (`SharpBounds.trace_bound`,
   confining `|tr(m)|²` to at most five Eisenstein rings `1, 4, 7, 13, 16`) and
   the diagonal-scaled Frobenius ceiling `F_α(m) ≤ ceiling(D_α x, D_α y)`
   (`SharpBounds.scaled_ceiling`) for a chosen diagonal scaling
   `D_α = diag(α, α⁻¹)` with `α² ∈ {5/6, 1, 5/4, 4/3}`.
2. *Complete finite move pool*: `Condition.lean` proves `F_sym(g) ≤ (7/4) F_diag(g)`,
   and `FullBase.lean` / `FullPool.lean` (with 16 generated data shards
   `FullShard0..15`) certify by `V₄`-orbit `W₂₂`-closure that the 95,173-element
   ball `B₃₅₀` contains every element with `F_diag ≤ 200`, which in turn contains
   every `D_α`-scaled move with `F_α ≤ 112` (`CoverGeom.discrete_alpha_pool_bound`).
   The `MovePool*` layer filters `B₃₅₀` to the 31,234 elements with `F_diag ≤ 200`
   and certifies hierarchical Bloch-sphere `ClusterTree` tables for all four
   scalings `α`, indexed by trace ring and Frobenius bucket.
3. *Compact finite cover*: because `HalfRegion` is compact and every point closes
   at finite depth with a strict margin, adaptive 1D bisection of `rootBox ⊇ HalfRegion`
   terminates in a finite covering tree: 45,850 closed leaves and 1,064,834
   branch/leaf nodes checked in pure `Nat` fixed-point arithmetic by
   `CoverVerifier.checkCoverLeaf` across 1,406 generated shard modules
   (`CoverShard0..219` and sub-shards) and assembled in `M036Proved.lean`.

## Module layers

- **Statement (frozen)**: `Statement`
- **Non-diffuseness**: `Order`, `Checker`, `M44`, `NotDiffuse`
- **Trace invariants & representation**: `Five`, `Kernel`, `Nine`, `Boundary`,
  `Character`, `Words`, `Partners`, `Estimates`, `Frame`, `Certificate`,
  `Algebra`, `Enclosure`, `Representation`, `Automorphisms`
- **Dirichlet domain & faithfulness**: `SymmetricFrame`, `DirichletData` (data),
  `Dirichlet`, `FaithfulnessData` (data), `Faithfulness`
- **Certified move pools**: `Condition`, `FullBase`, `FullReps` (data),
  `FullShard0..15` (data), `FullPool`, `CoverBase`, `SharpBounds`, `CoverGeom`,
  `CoverPrune`, `MovePoolBase`, `MovePoolEngine`, `MovePoolBaseData` (data),
  `MovePoolValidUtil`, `MovePoolFilter0..15` (data), `MovePoolData*` (data),
  `MovePoolDef*` (data), `MovePoolValid*` (data), `MovePoolCert*` (data),
  `MovePoolAll`
- **Cover verifier & sharded witness**: `CoverVerifier`,
  `CoverShard0..219` & `CoverShard*_*` (data), `M036Proved`, `M036`
-/

@[expose] public section
namespace M036

/-- Kernel-checked proof of the frozen headline `M036.up : UniqueProds M036.G`. -/
theorem up_proved : UniqueProds M036.G :=
  M036.Proved.up

/-- Kernel-checked proof of the frozen headline `M036.not_diffuse : ¬ M036.Diffuse M036.G`. -/
theorem not_diffuse_proved : ¬ M036.Diffuse M036.G :=
  M036.Proved.not_diffuse_final

/-- Kernel-checked proof of `¬ Collision.Diffuse M036.G`. -/
theorem not_collision_diffuse_proved : ¬ Collision.Diffuse M036.G :=
  M036.Proved.not_collision_diffuse

/-- Definitional-equality check that `M036.Proved.up` has the exact frozen type. -/
example : UniqueProds M036.G =
    UniqueProds (PresentedGroup ({M036.rel₁, M036.rel₂} : Set (FreeGroup M036.Gen))) := rfl

/-- Definitional-equality check that `M036.Proved.not_diffuse_final` has the exact frozen type. -/
example : (¬ M036.Diffuse M036.G) =
    (¬ ∀ A : Finset (PresentedGroup ({M036.rel₁, M036.rel₂} : Set (FreeGroup M036.Gen))),
      A.Nonempty → ∃ a, a ∈ A ∧ ∀ g, g ≠ 1 → g * a ∉ A ∨ g⁻¹ * a ∉ A) := rfl

end M036
end
