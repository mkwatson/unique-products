module
public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Statement: a non-diffuse group with unique products

Definitions for the fundamental group
`G = π₁(m036(-3, 2)) = ⟨a, b | aabaaBBABB, abbabbbabbabaab⟩`
(capitals denote inverses).

The headline theorems `M036.Proved.up : UniqueProds M036.G` and
`M036.Proved.not_diffuse_final : ¬ M036.Diffuse M036.G` (proved in
`Order.Hyperbolic3.M036.M036Proved` and re-exported in `Order.Hyperbolic3.M036.M036`)
answer Question 1 of Kionke and Raimbault (*On geometric aspects of diffuse groups*,
Doc. Math. 21 (2016), 873–915, arXiv:1411.6449, Section 2, p. 5):
"Does there exist a group which is not diffuse but has unique products?"
-/

@[expose] public section
namespace M036

/-- The two generators `a` and `b` of `π₁(m036(-3, 2))`. -/
inductive Gen : Type
  | a
  | b
  deriving DecidableEq

/-- First relator `aabaaBBABB` (capitals denote inverses). -/
def rel₁ : FreeGroup Gen :=
  let a := FreeGroup.of Gen.a
  let b := FreeGroup.of Gen.b
  a * a * b * a * a * b⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * b⁻¹

/-- Second relator `abbabbbabbabaab`. -/
def rel₂ : FreeGroup Gen :=
  let a := FreeGroup.of Gen.a
  let b := FreeGroup.of Gen.b
  a * b * b * a * b * b * b * a * b * b * a * b * a * a * b

/-- The presented group `G = ⟨a, b | aabaaBBABB, abbabbbabbabaab⟩`. -/
abbrev G : Type := PresentedGroup ({rel₁, rel₂} : Set (FreeGroup Gen))

/-- An element `a ∈ A` is extremal in a finite subset `A` of a group `H` if for every
`g ∈ H \ {1}`, either `g * a ∉ A` or `g⁻¹ * a ∉ A`. Reuses `Collision.IsExtremal`
(definitionally identical). -/
abbrev IsExtremal {H : Type*} [Group H] (A : Finset H) (a : H) : Prop :=
  Collision.IsExtremal A a

/-- A group `H` is *diffuse* if every finite nonempty subset `A ⊆ H` has an extremal point.

Source definition:
- Kionke and Raimbault, *On geometric aspects of diffuse groups*, Doc. Math. 21 (2016),
  873–915 (arXiv:1411.6449, Introduction, p. 1):
  "Following B. Bowditch we say that a group Γ is *diffuse*, if every finite non-empty
  subset A ⊂ Γ has an *extremal point*, this is, an element a ∈ A such that for any
  g ∈ Γ \ {1} either ga or g⁻¹a is not in A."
- Bowditch, *A variation on the unique product property*, J. London Math. Soc. 62 (2000),
  813–826: defines a diffuse action of a group Γ on a set X by requiring every finite
  subset A ⊆ X with |A| ≥ 2 to have at least two extremal points, and a weakly diffuse
  action by requiring every finite nonempty subset to have at least one extremal point.
  For a group acting on itself by left translation (a free action), these two conditions
  are equivalent (Linnell and Witte Morris, Prop. 6.2; cf. Kionke and Raimbault, Section 2.1).
-/
def Diffuse (H : Type*) [Group H] : Prop :=
  ∀ A : Finset H, A.Nonempty → ∃ a, IsExtremal A a

end M036
end
