module

public import Order.Binary.Generators
public import Order.Euclidean.Bieberbach

/-! Binary units for Bieberbach groups with two commuting point generators. -/

@[expose] public section

namespace Bieberbach

/-- The generators belong to the point group. Their lifts need not commute. -/
theorem rank_two_units {n : ℕ} (Γ : Subgroup (Space n ≃ᵢ Space n)) [DiscreteTopology Γ]
    [CompactSpace ((Space n ≃ᵢ Space n) ⧸ Γ)] [IsMulTorsionFree Γ]
    (x y : (point Γ).range) (c : Commute x y) (h : Cross.Spans x y) :
    (UniqueProds Γ ↔ Fibres.Diffuse Γ) ∧ (UniqueProds Γ ↔ Cross.Trivial Γ) := by
  let _ := finite_point Γ (covering_radius Γ)
  let _ : IsMulCommutative (point Γ).rangeRestrict.ker := by
    rw [(point Γ).ker_rangeRestrict]
    change IsMulCommutative (translations Γ)
    refine ⟨⟨fun a b => (translationEquiv Γ).symm.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  exact Cross.coincidence (point Γ).rangeRestrict (Cross.two_generators c h)

end Bieberbach
