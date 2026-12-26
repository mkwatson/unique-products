module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for the collision capacity and unit-support statements

These are the definitions from the statement file of the Flagship 2 development, with the
statements that are not proved here omitted. They are the objects in which the headline theorems
`QuantitativeCollision.Proofs.flagship2_hyperbolic_dihedral_separation` and its three companions
are stated: the `k`-fold collision numbers `m₁` and `m₂`, the collision capacity `κ(G)`, the
unit-defect number `m_unit(G)` and the unit support `u_R(G)`. The `Collision` library carries the
same notions in reusable form, and `Order.Flagship2.CharterBridge` proves that the two agree.
-/

@[expose] public section
namespace QuantitativeCollision

open scoped Pointwise
open Classical

noncomputable section

universe u v

/-! ## Core multiplicity primitives -/

/-- Number of ordered representations of `g` as `a * b` with `a ∈ A` and `b ∈ B`. -/
def repCount {G : Type*} [Group G] (A B : Finset G) (g : G) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1 * p.2 = g).card

/-- Number of uniquely represented products in `A * B`. -/
def uniqueProdCount {G : Type*} [Group G] (A B : Finset G) : ℕ :=
  ((A * B).filter fun g => repCount A B g = 1).card

/-- Every product in `A * B` occurs with ordered multiplicity at least `k`, with `A, B` nonempty. -/
def HasMinMult {G : Type*} [Group G] (A B : Finset G) (k : ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ ∀ g ∈ A * B, k ≤ repCount A B g

/-! ## The three unifying invariants -/

/-- The symmetric `k`-fold collision number `m₁(G; k)`: least size of a finite nonempty subset
`A ⊆ G` whose product set `A * A` has minimum ordered multiplicity at least `k` (`⊤` if none).
At `k = 2` this is Tabei's `m₁(G)`; in odd-order abelian groups `k = 3` recovers Green 27. -/
def m1 (G : Type*) [Group G] (k : ℕ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A : Finset G, HasMinMult A A k ∧ (A.card : ℕ∞) = n }

/-- The two-sided `k`-fold collision number `m₂(G; k)`: least value of `|A| + |B|` over finite
nonempty `A, B ⊆ G` whose product set `A * B` has minimum ordered multiplicity at least `k`.
At `k = 2` this is Tabei's `m₂(G)`. -/
def m2 (G : Type*) [Group G] (k : ℕ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A B : Finset G, HasMinMult A B k ∧ ((A.card + B.card : ℕ) : ℕ∞) = n }

/-- The collision capacity `κ(G)`: supremum of `k : ℕ` for which `m₂(G; k) < ⊤`.
A group satisfies Mathlib's `UniqueProds` if and only if `κ(G) = 1`. -/
def collisionCapacity (G : Type*) [Group G] : ℕ∞ :=
  sSup { k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ m2 G m ≠ ⊤ }

/-- The unit-defect collision number `m_unit(G)`: least value of `|A| + |B|` over finite subsets
`A, B ⊆ G` of size at least `2` with at most one uniquely represented product in `A * B`. -/
def mUnit (G : Type*) [Group G] : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A B : Finset G, 2 ≤ A.card ∧ 2 ≤ B.card ∧
    uniqueProdCount A B ≤ 1 ∧ ((A.card + B.card : ℕ) : ℕ∞) = n }

/-- The minimal total support `u_R(G)` of a nontrivial two-sided unit pair `(α, β)` in the group
ring `MonoidAlgebra R G`. Equal to `⊤` if and only if `R[G]` has only trivial units. -/
def unitSupport (R : Type*) [CommRing R] (G : Type*) [Group G] : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ α β : MonoidAlgebra R G,
    α * β = 1 ∧ β * α = 1 ∧ 2 ≤ α.coeff.support.card ∧
    ((α.coeff.support.card + β.coeff.support.card : ℕ) : ℕ∞) = n }

/-! ## Group-theoretic predicates and helpers -/

/-- An element `a ∈ A` is extremal in `A` if for every `g ≠ 1`, either `g * a ∉ A` or
`g⁻¹ * a ∉ A` (Bowditch; Kionke and Raimbault). -/
def IsExtremal {G : Type*} [Group G] (A : Finset G) (a : G) : Prop :=
  a ∈ A ∧ ∀ g : G, g ≠ 1 → g * a ∉ A ∨ g⁻¹ * a ∉ A

/-- A group is diffuse if every finite nonempty subset has an extremal element. -/
def Diffuse (G : Type*) [Group G] : Prop :=
  ∀ A : Finset G, A.Nonempty → ∃ a, IsExtremal A a

/-- A group is left-orderable if it admits a left-invariant strict total order. -/
def LeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ (_ : LinearOrder G), ∀ a b c : G, b < c → a * b < a * c



/-- Conjugation matrix of `g ∈ G` on a normal subgroup `L ≃* ℤ²` identified with
`Multiplicative (Fin 2 → ℤ)`. -/
def conjMatrix {G : Type*} [Group G] (L : Subgroup G) [L.Normal]
    (e : L ≃* Multiplicative (Fin 2 → ℤ)) (g : G) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j =>
    let ej : Fin 2 → ℤ := Pi.single j 1
    let x : L := e.symm (Multiplicative.ofAdd ej)
    let y : L := ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› x.1 x.2 g⟩
    Multiplicative.toAdd (e y) i


end

end QuantitativeCollision
end
