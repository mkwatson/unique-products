module

public import Order.Kappa.Coprod
public import Order.Kappa.DiffuseExt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group

/-!
# Finite groups and the modular group model `C₂ ∗ C₃`

This file proves:

* `Kappa.collisionCapacity_of_fintype`: every finite group `G` satisfies
  `collisionCapacity G = Fintype.card G`.
* `Kappa.card_dvd_index_of_torsionFree`: if `K ≤ G` is a finite-index torsion-free subgroup and
  `H` embeds into `G`, then `Fintype.card H ∣ K.index`.
* `Kappa.collisionCapacity_zmod2_coprod_zmod3`: `κ(C₂ ∗ C₃) = 3`.
* `Kappa.six_le_index_of_diffuse_zmod2_coprod_zmod3`: every finite-index diffuse subgroup of
  `C₂ ∗ C₃` has index at least `6`.
-/

@[expose] public section

namespace Kappa

open Collision Finset
open scoped Pointwise

/-- Every finite group `G` has collision capacity equal to its cardinality `Fintype.card G`. -/
theorem collisionCapacity_of_fintype (G : Type*) [Group G] [Fintype G] :
    collisionCapacity G = (Fintype.card G : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · have : Diffuse (⊥ : Subgroup G) := diffuse_of_subsingleton _
    have hle := collisionCapacity_le_index_of_diffuse (⊥ : Subgroup G)
    rwa [Subgroup.index_bot, Nat.card_eq_fintype_card] at hle
  · have hmin : HasMinMult (univ : Finset G) univ (Fintype.card G) := by
      refine ⟨univ_nonempty, univ_nonempty, fun g _ ↦ ?_⟩
      rw [repCount_eq_card_filter]
      have hcard : Fintype.card G ≤ ((univ ×ˢ univ).filter fun p : G × G ↦ p.1 * p.2 = g).card := by
        rw [← card_univ]
        refine card_le_card_of_injOn (fun a : G ↦ (a, a⁻¹ * g)) ?_ ?_
        · intro a _
          rw [mem_coe, mem_filter, mem_product]
          exact ⟨⟨mem_univ a, mem_univ _⟩, mul_inv_cancel_left a g⟩
        · intro a₁ _ a₂ _ h
          exact congrArg Prod.fst h
      exact hcard
    exact le_sSup ⟨Fintype.card G, rfl, m2_ne_top_iff.mpr ⟨univ, univ, hmin⟩⟩

/-- **Torsion-free index divisibility**: if `K ≤ G` is a finite-index torsion-free subgroup and
`f : H →* G` is an injective homomorphism from a finite group `H`, then
`Fintype.card H ∣ K.index`. -/
theorem card_dvd_index_of_torsionFree {G H : Type*} [Group G] [Group H] [Fintype H]
    (K : Subgroup G) [K.FiniteIndex] [IsMulTorsionFree K]
    (f : H →* G) (hf : Function.Injective f) :
    Fintype.card H ∣ K.index := by
  classical
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  -- `H` acts on `G ⧸ K` by left multiplication via `f`.
  let act : H → G ⧸ K → G ⧸ K := fun h x ↦ f h • x
  have hact_mk : ∀ (h : H) (g : G), act h (g : G ⧸ K) = ((f h * g : G) : G ⧸ K) :=
    fun _ _ ↦ rfl
  -- Every `H`-orbit has size `Fintype.card H` because the action is free.
  have hfree : ∀ (h : H) (x : G ⧸ K), act h x = x → h = 1 := by
    intro h x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [hact_mk] at hx
      have hmemK : g⁻¹ * f h * g ∈ K := by
        have h1 : (f h * g)⁻¹ * g ∈ K := QuotientGroup.eq.mp hx
        have h2 : ((f h * g)⁻¹ * g)⁻¹ ∈ K := K.inv_mem h1
        have heq : ((f h * g)⁻¹ * g)⁻¹ = g⁻¹ * f h * g := by group
        rwa [heq] at h2
      have hn : Fintype.card H ≠ 0 := Fintype.card_ne_zero
      let k : K := ⟨g⁻¹ * f h * g, hmemK⟩
      have hkpow : k ^ Fintype.card H = 1 ^ Fintype.card H := by
        apply Subtype.ext
        change (g⁻¹ * f h * g) ^ Fintype.card H = 1 ^ Fintype.card H
        have hconj : ∀ m : ℕ, (g⁻¹ * f h * g) ^ m = g⁻¹ * (f h) ^ m * g := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ, pow_succ, ih]; group
        rw [one_pow, hconj, ← map_pow, pow_card_eq_one, map_one]
        group
      have hk1 : k = 1 :=
        IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (Commute.one_right k) hkpow
      have hval : g⁻¹ * f h * g = 1 := congrArg Subtype.val hk1
      have hfh : f h = 1 := by
        calc
          f h = g * (g⁻¹ * f h * g) * g⁻¹ := by group
          _ = g * 1 * g⁻¹ := by rw [hval]
          _ = 1 := by group
      exact hf (hfh.trans (map_one f).symm)
  -- Partition `G ⧸ K` into orbits of the `H`-action.
  let R : Setoid (G ⧸ K) :=
    { r := fun x y ↦ ∃ h : H, act h x = y
      iseqv :=
        { refl := fun x ↦ ⟨1, by
            induction x using QuotientGroup.induction_on with
            | H g => rw [hact_mk, map_one, one_mul]⟩
          symm := fun {x y} ⟨h, hh⟩ ↦ ⟨h⁻¹, by
            rw [← hh]
            induction x using QuotientGroup.induction_on with
            | H g =>
              rw [hact_mk, hact_mk, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
          trans := fun {x y z} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by
            rw [← hh₂, ← hh₁]
            induction x using QuotientGroup.induction_on with
            | H g => rw [hact_mk, hact_mk, hact_mk, ← mul_assoc, ← map_mul]⟩ } }
  -- Every equivalence class has cardinality `Fintype.card H`.
  let orbit (x : G ⧸ K) : Finset (G ⧸ K) := univ.image (fun h : H ↦ act h x)
  have horbit_card : ∀ x : G ⧸ K, (orbit x).card = Fintype.card H := by
    intro x
    rw [card_image_of_injective]
    · exact card_univ
    · intro h₁ h₂ heq
      dsimp only at heq
      have hmul : act (h₁⁻¹ * h₂) x = x := by
        induction x using QuotientGroup.induction_on with
        | H g =>
          rw [hact_mk] at heq ⊢
          have hmem : (f h₁ * g)⁻¹ * (f h₂ * g) ∈ K := QuotientGroup.eq.mp heq
          apply QuotientGroup.eq.mpr
          have heq' : (f (h₁⁻¹ * h₂) * g)⁻¹ * g = ((f h₁ * g)⁻¹ * (f h₂ * g))⁻¹ := by
            rw [map_mul, map_inv]
            group
          rw [heq']
          exact K.inv_mem hmem
      have h12 : h₁⁻¹ * h₂ = 1 := hfree (h₁⁻¹ * h₂) x hmul
      exact inv_mul_eq_one.mp h12
  -- Sum orbit sizes over the quotient `Quotient R`.
  have hmem_orbit : ∀ x y : G ⧸ K, y ∈ orbit x ↔ R.r x y := by
    intro x y
    simp only [orbit, mem_image, mem_univ, true_and]
    rfl
  have hsum : Fintype.card (G ⧸ K) =
      ∑ c : Quotient R, (univ.filter fun y : G ⧸ K ↦ Quotient.mk R y = c).card := by
    rw [← card_univ, ← card_biUnion]
    · congr 1
      ext y
      simp
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hne ((mem_filter.mp hy₁).2.symm.trans (mem_filter.mp hy₂).2)
  have hfiber : ∀ c : Quotient R,
      (univ.filter fun y : G ⧸ K ↦ Quotient.mk R y = c).card = Fintype.card H := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      have hset : (univ.filter fun y : G ⧸ K ↦ Quotient.mk R y = Quotient.mk R x) = orbit x := by
        ext y
        simp only [mem_filter, mem_univ, true_and, Quotient.eq, hmem_orbit]
        exact ⟨R.iseqv.symm, R.iseqv.symm⟩
      rw [hset, horbit_card x]
  rw [show K.index = Fintype.card (G ⧸ K) from Nat.card_eq_fintype_card, hsum]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  exact dvd_mul_left (Fintype.card H) (Fintype.card (Quotient R))

/-- The modular group model `C₂ ∗ C₃ ≅ PSL₂(ℤ)` has collision capacity `3`. -/
theorem collisionCapacity_zmod2_coprod_zmod3 :
    collisionCapacity (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) = 3 := by
  let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  let _ : Fintype (Multiplicative (ZMod 3)) := Fintype.ofEquiv (ZMod 3) Multiplicative.ofAdd
  rw [collisionCapacity_coprod, collisionCapacity_of_fintype, collisionCapacity_of_fintype]
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [h2, h3]
  decide

/-- Every finite-index diffuse subgroup of `C₂ ∗ C₃` has index at least `6`, strictly exceeding
its collision capacity `3`. -/
theorem six_le_index_of_diffuse_zmod2_coprod_zmod3
    (K : Subgroup (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))
    [K.FiniteIndex] [Diffuse K] : 6 ≤ K.index := by
  let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  let _ : Fintype (Multiplicative (ZMod 3)) := Fintype.ofEquiv (ZMod 3) Multiplicative.ofAdd
  have hdvd2 : 2 ∣ K.index := by
    have h := card_dvd_index_of_torsionFree K Monoid.Coprod.inl Monoid.Coprod.inl_injective
    have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rwa [h2] at h
  have hdvd3 : 3 ∣ K.index := by
    have h := card_dvd_index_of_torsionFree K Monoid.Coprod.inr Monoid.Coprod.inr_injective
    have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rwa [h3] at h
  have hdvd6 : 6 ∣ K.index := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd2 hdvd3
  have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  exact Nat.le_of_dvd hpos hdvd6

end Kappa
