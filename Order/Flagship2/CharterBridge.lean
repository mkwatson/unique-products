module

public import Order.Flagship2.Charter
public import Collision

/-!
# Bridge between the `Collision` library and the `Charter` definitions

This file identifies the core definitions in `Order.Flagship2.Charter` (`QuantitativeCollision`)
with their library counterparts in `Collision` and immediately deduces the three supporting
theorems (`uniqueProds_iff_capacity_eq_one`, `mUnit_le_unitSupport`, and
`flagship1a_coset_ceiling`) by delegating directly to `Collision`.
-/

@[expose] public section

namespace QuantitativeCollision.Proofs

universe u v

/-! ### Definitional bridges to `Collision` -/

/-- `QuantitativeCollision.repCount` agrees with `Collision.repCount`. -/
theorem repCount_eq {G : Type u} [Group G] (A B : Finset G) (g : G) :
    QuantitativeCollision.repCount A B g = Collision.repCount A B g := by
  classical
  rw [Collision.repCount_eq_card_filter]
  unfold QuantitativeCollision.repCount
  convert rfl

/-- `QuantitativeCollision.uniqueProdCount` agrees with `Collision.uniqueProdCount`. -/
theorem uniqueProdCount_eq {G : Type u} [Group G] (A B : Finset G) :
    QuantitativeCollision.uniqueProdCount A B = Collision.uniqueProdCount A B := by
  classical
  unfold QuantitativeCollision.uniqueProdCount Collision.uniqueProdCount
  have hrep : (fun g ↦ QuantitativeCollision.repCount A B g = 1) =
      (fun g ↦ Collision.repCount A B g = 1) := by
    funext g
    rw [repCount_eq]
  simp only [hrep]

/-- `QuantitativeCollision.HasMinMult` agrees with `Collision.HasMinMult`. -/
theorem hasMinMult_iff {G : Type u} [Group G] (A B : Finset G) (k : ℕ) :
    QuantitativeCollision.HasMinMult A B k ↔ Collision.HasMinMult A B k := by
  classical
  unfold QuantitativeCollision.HasMinMult Collision.HasMinMult
  simp only [repCount_eq]

/-- `QuantitativeCollision.m2` agrees with `Collision.m2`. -/
theorem m2_eq (G : Type u) [Group G] (k : ℕ) :
    QuantitativeCollision.m2 G k = Collision.m2 G k := by
  simp only [QuantitativeCollision.m2, Collision.m2, hasMinMult_iff]

/-- `QuantitativeCollision.collisionCapacity` agrees with `Collision.collisionCapacity`. -/
theorem collisionCapacity_eq (G : Type u) [Group G] :
    QuantitativeCollision.collisionCapacity G = Collision.collisionCapacity G := by
  simp only [QuantitativeCollision.collisionCapacity, Collision.collisionCapacity, m2_eq]

/-- `QuantitativeCollision.mUnit` agrees with `Collision.mUnit`. -/
theorem mUnit_eq (G : Type u) [Group G] :
    QuantitativeCollision.mUnit G = Collision.mUnit G := by
  simp only [QuantitativeCollision.mUnit, Collision.mUnit, uniqueProdCount_eq]

/-- `QuantitativeCollision.unitSupport` agrees with `Collision.unitSupport`. -/
theorem unitSupport_eq (R : Type v) [CommRing R] (G : Type u) [Group G] :
    QuantitativeCollision.unitSupport R G = Collision.unitSupport R G := by
  unfold QuantitativeCollision.unitSupport Collision.unitSupport
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, β, hαβ, hβα, hcard, rfl⟩
    exact ⟨Units.mk α β hαβ hβα, hcard, rfl⟩
  · rintro ⟨u, hcard, rfl⟩
    exact ⟨u.val, u.inv, u.mul_inv, u.inv_mul, hcard, rfl⟩

/-- `QuantitativeCollision.Diffuse` agrees with `Collision.Diffuse`. -/
theorem diffuse_iff {G : Type u} [Group G] :
    QuantitativeCollision.Diffuse G ↔ Collision.Diffuse G :=
  ⟨fun h ↦ ⟨fun _ hA ↦ h _ hA⟩, fun h _ hA ↦ h.exists_isExtremal hA⟩

/-- `QuantitativeCollision.LeftOrderable` agrees with `Collision.IsLeftOrderable`. -/
theorem leftOrderable_iff {G : Type u} [Group G] :
    QuantitativeCollision.LeftOrderable G ↔ Collision.IsLeftOrderable G := by
  constructor
  · rintro ⟨inst, hmul⟩
    exact ⟨inst, ⟨fun a b c hbc ↦ hmul a b c hbc⟩⟩
  · rintro ⟨inst, hmul⟩
    let _ : LinearOrder G := inst
    let _ : MulLeftStrictMono G := hmul
    exact ⟨inst, fun a b c hbc ↦ mul_lt_mul_right hbc a⟩

/-! ### Supporting Charter theorems via `Collision` -/

/-- Charter bridge property 1: a group has `UniqueProds` if and only if its collision capacity
equals `1`. -/
theorem uniqueProds_iff_capacity_eq_one (G : Type u) [Group G] :
    UniqueProds G ↔ QuantitativeCollision.collisionCapacity G = 1 := by
  rw [collisionCapacity_eq]
  exact Collision.uniqueProds_iff_capacity_eq_one

/-- Charter bridge property 2: over every commutative integral domain `R`, the unit-defect
collision number lower-bounds the total support of every nontrivial unit pair in `R[G]`. -/
theorem mUnit_le_unitSupport (R : Type v) [CommRing R] [IsDomain R] (G : Type u) [Group G] :
    QuantitativeCollision.mUnit G ≤ QuantitativeCollision.unitSupport R G := by
  rw [mUnit_eq, unitSupport_eq]
  exact Collision.mUnit_le_unitSupport R G

/-- **Flagship 1a (Diffuse and left-orderable coset ceiling)**: if `H ≤ G` has finite index and
is either diffuse or left-orderable, then `κ(G) ≤ [G : H]`. -/
theorem flagship1a_coset_ceiling {G : Type u} [Group G] (H : Subgroup G)
    (hfin : H.index ≠ 0)
    (hH : QuantitativeCollision.Diffuse H ∨ QuantitativeCollision.LeftOrderable H) :
    QuantitativeCollision.collisionCapacity G ≤ (H.index : ℕ∞) := by
  rw [collisionCapacity_eq]
  have : H.FiniteIndex := ⟨hfin⟩
  rcases hH with hdiff | hlo
  · have : Collision.Diffuse H := diffuse_iff.mp hdiff
    exact Collision.collisionCapacity_le_index_of_diffuse H
  · exact Collision.collisionCapacity_le_index_of_isLeftOrderable H (leftOrderable_iff.mp hlo)

end QuantitativeCollision.Proofs
