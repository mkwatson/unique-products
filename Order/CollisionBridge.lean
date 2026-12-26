module

public import Collision.Diffuse
public import Order.HigherRank.Convention

/-!
# The `Collision` library and the two earlier notions of diffuseness

This repository carries two earlier definitions of a diffuse group, `HigherRank.Diffuse` and
`Fibres.Diffuse`. Both are kept. This file proves that they agree with `Collision.Diffuse`, so
that results stated for one can be used for another.

`HigherRank.Diffuse` is the same condition as `Collision.Diffuse`, written without a class.
`Fibres.Diffuse` asks for two distinct extreme points with neighbours taken on the right. It
implies `Collision.Diffuse` by `HigherRank.Diffuse.of_fibres`, and conversely every finite
subset of size at least two has two extremal points in a diffuse group, which we transport
along `a ↦ a⁻¹`.
-/

@[expose] public section

namespace Collision

/-- `HigherRank.IsExtremal` is `Collision.IsExtremal`. -/
theorem isExtremal_iff_higherRank {G : Type*} [Group G] (A : Finset G) (a : G) :
    IsExtremal A a ↔ HigherRank.IsExtremal A a :=
  Iff.rfl

/-- `HigherRank.Diffuse` agrees with `Collision.Diffuse`. -/
theorem diffuse_iff_higherRank {G : Type*} [Group G] :
    Diffuse G ↔ HigherRank.Diffuse G :=
  ⟨fun h _ hA ↦ h.exists_isExtremal hA, fun h ↦ ⟨fun _ hA ↦ h _ hA⟩⟩

/-- `Fibres.Diffuse` agrees with `Collision.Diffuse` for groups in the lowest universe. -/
theorem diffuse_iff_fibres {G : Type} [Group G] : Diffuse G ↔ Fibres.Diffuse G := by
  classical
  refine ⟨fun h A hA ↦ ?_, fun h ↦ diffuse_iff_higherRank.mpr (HigherRank.Diffuse.of_fibres h)⟩
  -- Right neighbours in `A` are left neighbours in `A⁻¹`.
  set B : Finset G := A.image (·⁻¹) with hB
  have hcardB : B.card = A.card := Finset.card_image_of_injective _ inv_injective
  have hmem {a : G} (ha : a ∈ B) : a⁻¹ ∈ A := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    simpa using hz
  have hext {a : G} (ha : IsExtremal B a) : Fibres.Extreme A a⁻¹ := by
    intro g h1 h2
    by_contra hg
    rcases ha.2 g⁻¹ (inv_ne_one.mpr hg) with h | h
    · exact h (Finset.mem_image.mpr ⟨a⁻¹ * g, h1, by simp [mul_inv_rev]⟩)
    · exact h (Finset.mem_image.mpr ⟨a⁻¹ * g⁻¹, h2, by simp⟩)
  by_cases hcard : 2 ≤ A.card
  · obtain ⟨a, ha, b, hb, hab, hea, heb⟩ :=
      Diffuse.exists_two_isExtremal (A := B) (hcardB ▸ hcard)
    exact ⟨a⁻¹, hmem ha, b⁻¹, hmem hb, hext hea, hext heb, fun _ ↦ inv_injective.ne hab⟩
  · obtain ⟨a, ha⟩ := Diffuse.exists_isExtremal (A := B) (hA.image _)
    exact ⟨a⁻¹, hmem ha.1, a⁻¹, hmem ha.1, hext ha, hext ha, fun h ↦ absurd h (by omega)⟩

end Collision
