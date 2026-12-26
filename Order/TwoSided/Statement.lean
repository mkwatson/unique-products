module

public import Collision
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions: Two-sided unit supports, collapse barrier, and `SL₂(ℂ)` extremal theory

Defines the direct-finiteness, residual-finiteness, two-sided unit-support, shifted Frobenius,
and twisted-unitary predicates and constructions in `namespace TwoSided`, built on top of
`Collision`:

* `TwoSided.IsDirectlyFinite` and `TwoSided.IsResiduallyFinite`
* `TwoSided.IsTwoSidedUnitSupport`, `TwoSided.HasTwoSidedUP`, and `TwoSided.mUnit2`
* `TwoSided.shiftedFrobNormSq`
* `TwoSided.twistedStar`, `TwoSided.sl2CConjTranspose`, `TwoSided.sl2CCartan`, and
  `TwoSided.cartanAut`

All 17 headline theorems on these definitions are proved in the sibling modules under
`Order.TwoSided.*` and re-exported in `Order.TwoSided.Proved` (`namespace TwoSided.Proved`).
-/

@[expose] public section

namespace TwoSided

open Collision Finset Matrix MonoidAlgebra
open scoped Pointwise

universe u v

/-! ### Part 1: Direct finiteness of residually finite group rings -/

/-- A semiring `R` is *directly finite* (or Dedekind finite) if every right inverse is a left
inverse: `a * b = 1 → b * a = 1`. -/
def IsDirectlyFinite (R : Type u) [Semiring R] : Prop :=
  ∀ a b : R, a * b = 1 → b * a = 1

/-- A group `G` is *residually finite* if every nontrivial element lies outside some normal
subgroup of finite index. -/
def IsResiduallyFinite (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-! ### Part 2: Two-sided unit supports, `HasTwoSidedUP`, and `mUnit2` -/

open scoped Classical in
/-- A pair `(A, B)` of finite subsets of a group `G` is a *two-sided unit support* if `|A| ≥ 2`,
`|B| ≥ 2`, `1 ∈ A * B` (equivalently `1 ∈ B * A`), and every non-identity product in `A * B` and
every non-identity product in `B * A` has representation count at least `2`. -/
def IsTwoSidedUnitSupport {G : Type u} [Group G] (A B : Finset G) : Prop :=
  2 ≤ A.card ∧ 2 ≤ B.card ∧ (1 : G) ∈ A * B ∧
    (∀ g ∈ A * B, g ≠ 1 → 2 ≤ Collision.repCount A B g) ∧
    (∀ h ∈ B * A, h ≠ 1 → 2 ≤ Collision.repCount B A h)

open scoped Classical in
/-- In any group, `1 ∈ A * B` if and only if `1 ∈ B * A`. -/
theorem one_mem_mul_iff_comm {G : Type u} [Group G] (A B : Finset G) :
    (1 : G) ∈ A * B ↔ (1 : G) ∈ B * A := by
  constructor <;>
  · intro h
    rcases Finset.mem_mul.mp h with ⟨x, hx, y, hy, hxy⟩
    exact Finset.mem_mul.mpr ⟨y, hy, x, hx, mul_eq_one_iff_eq_inv.mpr
      (inv_eq_of_mul_eq_one_right hxy).symm⟩

/-- A group `G` satisfies the *two-sided unique product property* if it admits no two-sided unit
support: for all finite `A, B ⊆ G` with `|A| ≥ 2`, `|B| ≥ 2`, and `1 ∈ A * B ∩ B * A`, some
non-identity element of `A * B` or of `B * A` has a unique representation. -/
def HasTwoSidedUP (G : Type u) [Group G] : Prop :=
  ∀ A B : Finset G, ¬ IsTwoSidedUnitSupport A B

/-- The *two-sided unit-defect number* `m_{unit, 2}(G)`: the minimal value of `|A| + |B|` over
two-sided unit supports `(A, B)` in `G` (`⊤` if none exists). -/
noncomputable def mUnit2 (G : Type u) [Group G] : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A B : Finset G, IsTwoSidedUnitSupport A B ∧
    ((A.card + B.card : ℕ) : ℕ∞) = n }

/-! ### Part 3: Shifted Frobenius norm in `SL₂(ℂ)` -/

/-- Shifted squared Frobenius norm `∑ i j, ‖(P * g * Q) i j‖ ^ 2` of `g ∈ SL₂(ℂ)` relative to
basepoint matrices `P, Q ∈ GL₂(ℂ)`. -/
noncomputable def shiftedFrobNormSq
    (P Q : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖(P.1 * g.1 * Q.1) i j‖ ^ 2

/-! ### Part 4: Twisted star involution and the Cartan involution on `SL₂(ℂ)` -/

/-- The `τ`-twisted star involution `∑ c_g g ↦ ∑ c_g τ(g⁻¹)` on a group ring
`MonoidAlgebra R G`. -/
noncomputable def twistedStar {R : Type u} {G : Type v} [Semiring R] [Group G] (τ : G ≃* G)
    (a : MonoidAlgebra R G) : MonoidAlgebra R G :=
  a.coeff.sum fun g c ↦ MonoidAlgebra.single (τ g⁻¹) c

/-- The conjugate-transpose `gᴴ` of a matrix in `SL₂(ℂ)`, which again lies in `SL₂(ℂ)`. -/
noncomputable def sl2CConjTranspose (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨g.1.conjTranspose, by rw [Matrix.det_conjTranspose, g.2, star_one]⟩

private lemma sl2CConjTranspose_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2CConjTranspose (g * h) = sl2CConjTranspose h * sl2CConjTranspose g := by
  apply Subtype.ext
  change (g.1 * h.1).conjTranspose = h.1.conjTranspose * g.1.conjTranspose
  exact Matrix.conjTranspose_mul g.1 h.1

private lemma sl2CConjTranspose_one :
    sl2CConjTranspose (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) = 1 := by
  apply Subtype.ext
  simp [sl2CConjTranspose]

private lemma sl2CConjTranspose_invol (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2CConjTranspose (sl2CConjTranspose g) = g := by
  apply Subtype.ext
  simp [sl2CConjTranspose]

private lemma sl2CConjTranspose_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2CConjTranspose g⁻¹ = (sl2CConjTranspose g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← sl2CConjTranspose_mul, inv_mul_cancel, sl2CConjTranspose_one]

/-- The Cartan involution `g ↦ (gᴴ)⁻¹` as a group automorphism of `SL₂(ℂ)`. -/
noncomputable def sl2CCartan :
    Matrix.SpecialLinearGroup (Fin 2) ℂ ≃* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := (sl2CConjTranspose g)⁻¹
  invFun g := (sl2CConjTranspose g)⁻¹
  left_inv g := by
    change (sl2CConjTranspose (sl2CConjTranspose g)⁻¹)⁻¹ = g
    rw [sl2CConjTranspose_inv, sl2CConjTranspose_invol, inv_inv]
  right_inv g := by
    change (sl2CConjTranspose (sl2CConjTranspose g)⁻¹)⁻¹ = g
    rw [sl2CConjTranspose_inv, sl2CConjTranspose_invol, inv_inv]
  map_mul' g h := by
    rw [sl2CConjTranspose_mul, _root_.mul_inv_rev]

/-- Restriction of the Cartan involution `g ↦ (gᴴ)⁻¹` to a Cartan-invariant subgroup
`G ≤ SL₂(ℂ)`. -/
noncomputable def cartanAut (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hG : ∀ g : G, sl2CCartan g.1 ∈ G) : G ≃* G where
  toFun g := ⟨sl2CCartan g.1, hG g⟩
  invFun g := ⟨sl2CCartan g.1, hG g⟩
  left_inv g := Subtype.ext (sl2CCartan.left_inv g.1)
  right_inv g := Subtype.ext (sl2CCartan.right_inv g.1)
  map_mul' g h := Subtype.ext (sl2CCartan.map_mul g.1 h.1)

end TwoSided
