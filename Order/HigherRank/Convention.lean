module

public import Order.HigherRank.RavelWhy
public import Order.Indicable

/-!
# Comparison with `Fibres.Diffuse`

`HigherRank.Diffuse` is Bowditch's definition: every finite nonempty set has an extremal point,
with neighbours taken on the left. `Fibres.Diffuse`, used elsewhere in this repository, asks for
two distinct extreme points with neighbours taken on the right. Inverting a finite set exchanges
the two sides, so the second condition implies the first, and every failure of diffuseness proved
in this directory is also a failure of `Fibres.Diffuse`.
-/

@[expose] public section
namespace HigherRank

/-- Diffuseness in the convention of `Fibres.Diffuse` implies Bowditch's diffuseness. -/
theorem Diffuse.of_fibres {G : Type} [Group G] (h : Fibres.Diffuse G) : Diffuse G := by
  classical
  intro A hA
  obtain ⟨x, hx, y, hy, hext, -, -⟩ := h (A.image (·⁻¹)) (hA.image _)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨a, ha, fun g hg => ?_⟩
  by_contra! hboth
  apply hg
  have hg' : g⁻¹ = 1 := hext g⁻¹
    (Finset.mem_image.mpr ⟨g * a, hboth.1, by simp [mul_inv_rev]⟩)
    (Finset.mem_image.mpr ⟨g⁻¹ * a, hboth.2, by simp [mul_inv_rev]⟩)
  exact inv_eq_one.mp hg'

/-- For every `n ≥ 3`, no finite-index subgroup of `SLₙ(ℤ)` satisfies `Fibres.Diffuse`. -/
theorem Proved.sl_finiteIndex_not_fibres_diffuse {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ¬ Fibres.Diffuse H :=
  fun h => Proved.sl_finiteIndex_not_diffuse hn H (Diffuse.of_fibres h)

end HigherRank
end
