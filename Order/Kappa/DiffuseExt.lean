module

public import Collision.Diffuse
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finset.Max

/-!
# Closure properties of diffuse groups

This file provides reusable closure lemmas for `Collision.Diffuse`:

* `Kappa.diffuse_of_ker_and_quotient`: any extension of a diffuse group by a diffuse group is
  diffuse.
* `Kappa.diffuse_prod`: the direct product of two diffuse groups is diffuse.
* `Kappa.diffuse_pi_fin`: any finite direct power `Fin n → G` of a diffuse group is diffuse.
* `Kappa.diffuse_of_subsingleton`: every subsingleton (trivial) group is diffuse.
-/

@[expose] public section

namespace Kappa

open Collision Finset

/-- Any trivial (subsingleton) group is diffuse. -/
lemma diffuse_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : Diffuse G where
  exists_isExtremal {A} hA := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, isExtremal_iff.mpr ⟨ha, fun g _ _ ↦ Subsingleton.elim g 1⟩⟩

/-- **Extension closure for diffuseness**: if `φ : G →* Q` is a group homomorphism with both
`φ.ker` and `Q` diffuse, then `G` is diffuse. -/
theorem diffuse_of_ker_and_quotient {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) [Diffuse φ.ker] [Diffuse Q] : Diffuse G where
  exists_isExtremal {A} hA := by
    classical
    obtain ⟨q, hq_ext⟩ := Diffuse.exists_isExtremal (hA.image φ)
    let Aq : Finset G := A.filter fun a ↦ φ a = q
    obtain ⟨a₀, ha₀, hφa₀⟩ := mem_image.mp hq_ext.1
    have ha₀q : a₀ ∈ Aq := mem_filter.mpr ⟨ha₀, hφa₀⟩
    let W : Finset φ.ker :=
      Aq.preimage (fun k : φ.ker ↦ (k : G) * a₀)
        (fun _ _ _ _ h ↦ Subtype.ext (mul_right_cancel h))
    have hWne : W.Nonempty := ⟨1, mem_preimage.mpr (by simpa using ha₀q)⟩
    obtain ⟨kstar, hkstar_ext⟩ := Diffuse.exists_isExtremal hWne
    let astar : G := (kstar : G) * a₀
    have hastar_q : astar ∈ Aq :=
      (mem_preimage (f := fun k : φ.ker ↦ (k : G) * a₀)).mp hkstar_ext.1
    have hastar_A : astar ∈ A := (mem_filter.mp hastar_q).1
    have hφ_astar : φ astar = q := (mem_filter.mp hastar_q).2
    refine ⟨astar, isExtremal_iff.mpr ⟨hastar_A, fun g h₁ h₂ ↦ ?_⟩⟩
    have hq₁ : φ g * q ∈ A.image φ := by
      rw [← hφ_astar, ← map_mul]
      exact mem_image_of_mem φ h₁
    have hq₂ : (φ g)⁻¹ * q ∈ A.image φ := by
      rw [← hφ_astar, ← map_inv, ← map_mul]
      exact mem_image_of_mem φ h₂
    have hker : φ g = 1 := hq_ext.eq_one_of_mul_mem hq₁ hq₂
    let u : φ.ker := ⟨g, hker⟩
    have hu₁ : u * kstar ∈ W := by
      refine mem_preimage.mpr (mem_filter.mpr ⟨?_, ?_⟩)
      · change (g * (kstar : G)) * a₀ ∈ A
        rwa [mul_assoc]
      · change φ ((g * (kstar : G)) * a₀) = q
        rw [mul_assoc, map_mul, hker, one_mul, hφ_astar]
    have hu₂ : u⁻¹ * kstar ∈ W := by
      refine mem_preimage.mpr (mem_filter.mpr ⟨?_, ?_⟩)
      · change (g⁻¹ * (kstar : G)) * a₀ ∈ A
        rwa [mul_assoc]
      · change φ ((g⁻¹ * (kstar : G)) * a₀) = q
        rw [mul_assoc, map_mul, map_inv, hker, inv_one, one_mul, hφ_astar]
    exact congrArg Subtype.val (hkstar_ext.eq_one_of_mul_mem hu₁ hu₂)

/-- The direct product of two diffuse groups is diffuse. -/
theorem diffuse_prod (G H : Type*) [Group G] [Group H] [Diffuse G] [Diffuse H] :
    Diffuse (G × H) := by
  let φ : G × H →* H := MonoidHom.snd G H
  let e : G ≃* φ.ker :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨g, h⟩, hh⟩ ↦ by
        have hh' : h = 1 := hh
        subst hh'
        rfl
      map_mul' := fun _ _ ↦ by ext <;> simp }
  have : Diffuse φ.ker := e.diffuse_iff.mp inferInstance
  exact diffuse_of_ker_and_quotient φ

/-- Any finite direct power `Fin n → G` of a diffuse group is diffuse. -/
theorem diffuse_pi_fin (n : ℕ) (G : Type*) [Group G] [Diffuse G] : Diffuse (Fin n → G) := by
  induction n with
  | zero => exact diffuse_of_subsingleton (Fin 0 → G)
  | succ n ih =>
    let e : (Fin (n + 1) → G) ≃* G × (Fin n → G) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨g, f⟩ ↦ by
          ext
          · simp
          · simp
        map_mul' := fun _ _ ↦ rfl }
    have : Diffuse (G × (Fin n → G)) := diffuse_prod G (Fin n → G)
    exact e.diffuse_iff.mpr this

/-- `Multiplicative ℤ` is diffuse (maximum element under `Multiplicative.toAdd` is extremal). -/
instance diffuse_multiplicative_int : Diffuse (Multiplicative ℤ) where
  exists_isExtremal {A} hA := by
    obtain ⟨a, ha, hmax⟩ := exists_max_image A Multiplicative.toAdd hA
    refine ⟨a, isExtremal_iff.mpr ⟨ha, fun g h₁ h₂ ↦ ?_⟩⟩
    have hle₁ : Multiplicative.toAdd (g * a) ≤ Multiplicative.toAdd a := hmax (g * a) h₁
    have hle₂ : Multiplicative.toAdd (g⁻¹ * a) ≤ Multiplicative.toAdd a := hmax (g⁻¹ * a) h₂
    rw [toAdd_mul] at hle₁ hle₂
    rw [toAdd_inv] at hle₂
    have hg0 : Multiplicative.toAdd g = 0 := by omega
    exact Multiplicative.toAdd.injective (by simpa using hg0)

end Kappa
