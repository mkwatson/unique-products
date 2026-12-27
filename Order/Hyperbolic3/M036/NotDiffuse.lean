module
public import Order.Hyperbolic3.M036.Statement
public import Order.Hyperbolic3.M036.M44

/-!
# Non-diffuseness of `M036.G`

Transports the unconditional eight-element ravel proof from `Witness.M44.result`
to the frozen presentation `M036.G`.
-/

@[expose] public section
namespace M036.Proved

open Proof Proof.L Witness.M44

/-- Generator map from `M036.Gen` into `Witness.M44.GroupOfFilling`. -/
def toM44Gen : M036.Gen → GroupOfFilling
  | M036.Gen.a => gen r s false
  | M036.Gen.b => gen r s true

/-- Generator map from `Bool` into `M036.G`. -/
def fromM44Gen : Bool → M036.G
  | false => PresentedGroup.of M036.Gen.a
  | true => PresentedGroup.of M036.Gen.b

lemma toM44_rels (w : FreeGroup M036.Gen)
    (hw : w ∈ ({M036.rel₁, M036.rel₂} : Set (FreeGroup M036.Gen))) :
    FreeGroup.lift toM44Gen w = 1 := by
  have ha : FreeGroup.lift toM44Gen (FreeGroup.of M036.Gen.a) = gen r s false :=
    FreeGroup.lift_apply_of
  have hb : FreeGroup.lift toM44Gen (FreeGroup.of M036.Gen.b) = gen r s true :=
    FreeGroup.lift_apply_of
  rcases hw with rfl | rfl
  · have h1 : ev (gen r s) [a, a, b, a, a, B, B, A, B, B] = 1 := Proof.rel₁ r s
    simp only [ev, letter, mul_one] at h1
    simp only [M036.rel₁, map_mul, map_inv, ha, hb]
    simpa only [mul_assoc] using h1
  · have h2 : ev (gen r s) [a, b, b, a, b, b, b, a, b, b, a, b, a, a, b] = 1 := Proof.rel₂ r s
    simp only [ev, letter, mul_one] at h2
    simp only [M036.rel₂, map_mul, ha, hb]
    simpa only [mul_assoc] using h2

lemma fromM44_rels (w : FreeGroup Bool)
    (hw : w ∈ Proof.rels r s) :
    FreeGroup.lift fromM44Gen w = 1 := by
  have ha : FreeGroup.lift fromM44Gen (FreeGroup.of false) =
      PresentedGroup.of M036.Gen.a := FreeGroup.lift_apply_of
  have hb : FreeGroup.lift fromM44Gen (FreeGroup.of true) =
      PresentedGroup.of M036.Gen.b := FreeGroup.lift_apply_of
  let R : Set (FreeGroup M036.Gen) := {M036.rel₁, M036.rel₂}
  have hr1 : PresentedGroup.mk R M036.rel₁ = 1 :=
    PresentedGroup.one_of_mem (by simp [R])
  have hr2 : PresentedGroup.mk R M036.rel₂ = 1 :=
    PresentedGroup.one_of_mem (by simp [R])
  rcases (show w = ev FreeGroup.of r ∨ w = ev FreeGroup.of s by simpa [Proof.rels] using hw) with rfl | rfl
  · rw [show r = [a, a, b, a, a, B, B, A, B, B] from rfl]
    simp only [ev, letter, map_mul, map_inv, ha, hb, mul_one]
    have h1 := hr1
    unfold M036.rel₁ at h1
    simp only [map_mul, map_inv] at h1
    simpa only [PresentedGroup.of, mul_assoc] using h1
  · rw [show s = [a, b, b, a, b, b, b, a, b, b, a, b, a, a, b] from rfl]
    simp only [ev, letter, map_mul, ha, hb, mul_one]
    have h2 := hr2
    unfold M036.rel₂ at h2
    simp only [map_mul] at h2
    simpa only [PresentedGroup.of, mul_assoc] using h2

/-- Group homomorphism `M036.G →* Witness.M44.GroupOfFilling`. -/
def toM44 : M036.G →* GroupOfFilling :=
  PresentedGroup.toGroup toM44_rels

/-- Group homomorphism `Witness.M44.GroupOfFilling →* M036.G`. -/
def fromM44 : GroupOfFilling →* M036.G :=
  PresentedGroup.toGroup fromM44_rels

lemma fromM44_toM44 (x : M036.G) : fromM44 (toM44 x) = x := by
  have h : fromM44.comp toM44 = MonoidHom.id M036.G := by
    apply MonoidHom.ext
    intro y
    change y ∈ (fromM44.comp toM44).eqLocus (MonoidHom.id M036.G)
    apply PresentedGroup.generated_by
    intro g
    cases g <;>
      simp [MonoidHom.eqLocus, toM44, fromM44, PresentedGroup.toGroup.of,
        toM44Gen, fromM44Gen, gen]
  exact congrArg (fun φ => φ x) h

lemma toM44_fromM44 (x : GroupOfFilling) : toM44 (fromM44 x) = x := by
  have h : toM44.comp fromM44 = MonoidHom.id GroupOfFilling := by
    apply MonoidHom.ext
    intro y
    change y ∈ (toM44.comp fromM44).eqLocus (MonoidHom.id GroupOfFilling)
    apply PresentedGroup.generated_by
    intro b
    cases b <;>
      simp [MonoidHom.eqLocus, toM44, fromM44, PresentedGroup.toGroup.of,
        toM44Gen, fromM44Gen, gen]
  exact congrArg (fun φ => φ x) h

/-- Group isomorphism between the frozen presentation `M036.G` and `Witness.M44.GroupOfFilling`. -/
def equivM44 : M036.G ≃* GroupOfFilling where
  toFun := toM44
  invFun := fromM44
  left_inv := fromM44_toM44
  right_inv := toM44_fromM44
  map_mul' := toM44.map_mul

/-- `M036.Diffuse` agrees with `Extreme.Diffuse`. -/
theorem diffuse_iff_extreme {H : Type*} [Group H] :
    M036.Diffuse H ↔ Extreme.Diffuse H := by
  constructor
  · intro h S ⟨hne, hrav⟩
    obtain ⟨a, ha, hex⟩ := h S hne
    obtain ⟨g, hg, hga, hgia⟩ := hrav a ha
    rcases hex g hg with h1 | h2
    · exact h1 hga
    · exact h2 hgia
  · intro h A hne
    by_contra hno
    apply h A
    refine ⟨hne, ?_⟩
    intro a ha
    have hnot : ¬ M036.IsExtremal A a := fun hex => hno ⟨a, hex⟩
    unfold M036.IsExtremal Collision.IsExtremal at hnot
    push Not at hnot
    exact hnot ha

/-- `M036.Diffuse` is equivalent to `Collision.Diffuse`. -/
theorem diffuse_iff_collision {H : Type*} [Group H] :
    M036.Diffuse H ↔ Collision.Diffuse H :=
  ⟨fun h => ⟨fun _ hne => h _ hne⟩, fun h _ hne => h.exists_isExtremal hne⟩

/-- Transport `Extreme.Diffuse` across a group isomorphism. -/
theorem extreme_diffuse_of_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (h : Extreme.Diffuse H₁) : Extreme.Diffuse H₂ := by
  intro S ⟨hne, hrav⟩
  let S' : Finset H₁ := S.map e.symm.toEquiv.toEmbedding
  apply h S'
  refine ⟨hne.map, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨g, hg, hgy, hgiy⟩ := hrav y hy
  refine ⟨e.symm g, fun he => hg (e.symm.injective (he.trans (map_one e.symm).symm)), ?_, ?_⟩
  · change e.symm g * e.symm y ∈ S'
    rw [← map_mul]
    exact Finset.mem_map.mpr ⟨g * y, hgy, rfl⟩
  · change (e.symm g)⁻¹ * e.symm y ∈ S'
    rw [← map_inv, ← map_mul]
    exact Finset.mem_map.mpr ⟨g⁻¹ * y, hgiy, rfl⟩

/-- The frozen group `M036.G` is not diffuse. -/
theorem not_diffuse : ¬ M036.Diffuse M036.G := by
  intro h
  exact Witness.M44.result.1 (extreme_diffuse_of_mulEquiv equivM44 (diffuse_iff_extreme.mp h))

/-- The frozen group `M036.G` is not diffuse in the `Collision.Diffuse` typeclass. -/
theorem not_collision_diffuse : ¬ Collision.Diffuse M036.G :=
  fun h => not_diffuse (diffuse_iff_collision.mpr h)

end M036.Proved
end
