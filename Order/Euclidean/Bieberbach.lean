module

public import Order.Euclidean.TranslationLattice
public import Order.Classification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-! From a geometric crystallographic group to unique products and diffuseness. -/

@[expose] public section
noncomputable section

namespace Bieberbach
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An explicit group isomorphism with the additive group of integer n-tuples,
after choosing an integral basis for the lattice. -/
def translationCoordinates {n : ℕ} (Γ : Subgroup (Space n ≃ᵢ Space n)) [DiscreteTopology Γ]
    [CompactSpace ((Space n ≃ᵢ Space n) ⧸ Γ)] :
    translations Γ ≃* Multiplicative (Fin n → ℤ) := by
  have hr := (first Γ).2.2.trans finrank_euclideanSpace_fin
  let b := Module.finBasisOfFinrankEq ℤ (vectors Γ) hr
  exact (translationEquiv Γ).symm.trans (AddEquiv.toMultiplicative b.equivFun.toAddEquiv)

/-- The translation lattice supplies the finite-index abelian subgroup in Theorem 1. -/
theorem geometric {n : ℕ} (Γ : Subgroup (Space n ≃ᵢ Space n)) [DiscreteTopology Γ]
    [CompactSpace ((Space n ≃ᵢ Space n) ⧸ Γ)] :
    (translations Γ).FiniteIndex ∧ IsZLattice ℝ (vectors Γ) ∧
    Module.finrank ℤ (vectors Γ) = n ∧
    (UniqueProds Γ ↔ Fibres.Diffuse Γ) ∧ (UniqueProds Γ ↔ Fibres.Left Γ) ∧
    (UniqueProds Γ ↔ Fibres.Local Γ) := by
  obtain ⟨hi, hl, hr⟩ := first Γ
  let _ : IsMulCommutative (translations Γ) := by
    refine ⟨⟨fun x y => (translationEquiv Γ).symm.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  have h := Fibres.virtually_abelian (translations Γ)
  exact ⟨hi, hl, hr.trans finrank_euclideanSpace_fin,
    (Fibres.diffuse_iff h).symm, (Fibres.left_iff h).symm, h⟩

end Bieberbach
