module

public import Collision
public import Order.TwoSided.Statement

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Involutive coset-parity obstruction in `𝔽₂[G]` and Cartan-involution triviality in `SL₂(ℂ)`

This file proves the involutive coset-parity obstruction in `𝔽₂[G]` and Cartan-involution triviality in `SL₂(ℂ)` on the definitions of `Order.TwoSided.Statement`:

* `TwoSided.Proved.twistedUnitary_coset_parity`: for any involutive automorphism `τ : G ≃* G`
  and any solution `a ∈ 𝔽₂[G]` of `a * twistedStar τ a = 1`, the support of `a` meets `Fix(τ)`
  in an odd number of elements and every nontrivial left coset `u · Fix(τ)` in an even number of
  elements.
* `TwoSided.Proved.twistedUnitary_trivial_of_fix_disjoint`: if
  `(supp(a)⁻¹ * supp(a)) ∩ Fix(τ) ⊆ {1}`, then `a` is a single monomial `single h 1` with
  `τ h = h`.
* `TwoSided.Proved.sl2C_cartan_twistedUnitary_eq_one`: for any Cartan-invariant subgroup
  `G ≤ SL₂(ℂ)` meeting `SU(2)` trivially, `a = 1` is the unique Cartan-twisted-unitary unit in
  `MonoidAlgebra (ZMod 2) G`.
-/

@[expose] public section

namespace TwoSided.Proved

open Finset MonoidAlgebra

universe u

/-! ### Helper lemmas for `ZMod 2` and `twistedStar` -/

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact (hc rfl).elim
  · rfl

private lemma odd_iff_natCast_zmod_two_eq_one {n : ℕ} :
    Odd n ↔ (n : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  constructor
  · intro h
    rw [← Nat.div_add_mod n 2, h]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exfalso
      have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [hz] at h
      exact zero_ne_one h
    · exact h1

private lemma even_iff_natCast_zmod_two_eq_zero {n : ℕ} :
    Even n ↔ (n : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

section TwistedStar

variable {G : Type u} [Group G]

/-- Under an involutive automorphism `τ`, `g ↦ τ g⁻¹` is an involution. -/
private lemma twisted_inv_invol (τ : G ≃* G) (hτ : ∀ g : G, τ (τ g) = g) (g : G) :
    τ (τ g⁻¹)⁻¹ = g := by
  rw [map_inv, hτ, inv_inv]

/-- Coefficient formula for `twistedStar τ a` when `τ` is an involution. -/
private lemma coeff_twistedStar_of_invol (τ : G ≃* G) (hτ : ∀ g : G, τ (τ g) = g)
    (a : MonoidAlgebra (ZMod 2) G) (x : G) :
    (twistedStar τ a).coeff x = a.coeff (τ x⁻¹) := by
  classical
  unfold twistedStar
  rw [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hx : τ x⁻¹ ∈ a.coeff.support
  · rw [Finset.sum_eq_single (τ x⁻¹)]
    · rw [coeff_single, twisted_inv_invol τ hτ x, Finsupp.single_eq_same]
    · intro g _ hne
      have hτne : τ g⁻¹ ≠ x := by
        intro heq
        apply hne
        rw [← heq, twisted_inv_invol τ hτ g]
      rw [coeff_single, Finsupp.single_apply, ite_eq_right hτne]
    · intro hnot
      exact (hnot hx).elim
  · have hzero : a.coeff (τ x⁻¹) = 0 := Finsupp.notMem_support_iff.mp hx
    rw [hzero]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hτne : τ g⁻¹ ≠ x := by
      intro heq
      apply hx
      rwa [← heq, twisted_inv_invol τ hτ g]
    rw [coeff_single, Finsupp.single_apply, ite_eq_right hτne]

open scoped Classical in
/-- Over `ZMod 2`, the `g`-coefficient of `a * twistedStar τ a` is the parity of the number of
pairs `(v, w) ∈ supp(a) × supp(a)` with `v * τ w⁻¹ = g`. -/
private lemma coeff_mul_twistedStar_zmod_two (τ : G ≃* G) (hτ : ∀ g : G, τ (τ g) = g)
    (a : MonoidAlgebra (ZMod 2) G) (g : G) :
    (a * twistedStar τ a).coeff g =
      (((a.coeff.support ×ˢ a.coeff.support).filter fun p ↦ p.1 * τ p.2⁻¹ = g).card : ZMod 2) := by
  have hsupp_star : (twistedStar τ a).coeff.support =
      a.coeff.support.image fun w ↦ τ w⁻¹ := by
    ext y
    rw [Finsupp.mem_support_iff, coeff_twistedStar_of_invol τ hτ, mem_image]
    constructor
    · intro hnz
      exact ⟨τ y⁻¹, Finsupp.mem_support_iff.mpr hnz, twisted_inv_invol τ hτ y⟩
    · rintro ⟨w, hw, rfl⟩
      rw [twisted_inv_invol τ hτ w]
      exact Finsupp.mem_support_iff.mp hw
  have hτ_inj : Function.Injective (fun w : G ↦ τ w⁻¹) := fun x y hxy ↦ by
    have := congrArg (fun z : G ↦ τ z⁻¹) hxy
    simpa only [twisted_inv_invol τ hτ] using this
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  simp_rw [Finsupp.sum, hsupp_star, Finset.sum_image (fun x _ y _ h ↦ hτ_inj h)]
  rw [← Finset.sum_product']
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases mem_product.mp hp with ⟨hp1, hp2⟩
  have h1 : a.coeff p.1 = 1 := zmod_two_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hp1)
  have h2 : (twistedStar τ a).coeff (τ p.2⁻¹) = 1 := by
    rw [coeff_twistedStar_of_invol τ hτ, twisted_inv_invol τ hτ]
    exact zmod_two_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hp2)
  rw [h1, h2, mul_one]
  split_ifs <;> simp

end TwistedStar

/-! ### Headline theorems -/

open scoped Classical in
/-- **Involutive coset-parity obstruction in `𝔽₂[G]`**: for any group `G`, any involutive
automorphism `τ : G ≃* G`, and any `a : MonoidAlgebra (ZMod 2) G` satisfying
`a * twistedStar τ a = 1`, the support `A = supp(a)` meets `Fix(τ)` in an odd number of elements
and every nontrivial left coset `u · Fix(τ)` in an even number of elements. -/
theorem twistedUnitary_coset_parity {G : Type u} [Group G] (τ : G ≃* G)
    (hτ : ∀ g : G, τ (τ g) = g)
    {a : MonoidAlgebra (ZMod 2) G} (ha : a * twistedStar τ a = 1) :
    Odd (a.coeff.support.filter fun g ↦ τ g = g).card ∧
      ∀ u : G, τ u ≠ u →
        Even (a.coeff.support.filter fun g ↦ τ (u⁻¹ * g) = u⁻¹ * g).card := by
  let A : Finset G := a.coeff.support
  -- For every `u : G`, the parity of `|A ∩ u · Fix(τ)|` equals `[u * τ u⁻¹](a * twistedStar τ a)`.
  have hcoset : ∀ u : G,
      ((A.filter fun v ↦ τ (u⁻¹ * v) = u⁻¹ * v).card : ZMod 2) =
        (1 : MonoidAlgebra (ZMod 2) G).coeff (u * τ u⁻¹) := by
    intro u
    let g : G := u * τ u⁻¹
    have hτg : τ g⁻¹ = g := by
      dsimp only [g]
      rw [mul_inv_rev, map_mul, map_inv, map_inv, map_inv, hτ, inv_inv]
    let F : Finset (G × G) := (A ×ˢ A).filter fun p ↦ p.1 * τ p.2⁻¹ = g
    let D : Finset (G × G) := F.filter fun p ↦ p.1 = p.2
    let O : Finset (G × G) := F.filter fun p ↦ p.1 ≠ p.2
    have hF_split : F.card = D.card + O.card := by
      have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun p : G × G ↦ p.1 = p.2)
      simpa [D, O] using h.symm
    -- Off-diagonal pairs `(v, w) ∈ O` pair off under `(v, w) ↦ (w, v)`, so `|O| ≡ 0 (mod 2)`.
    have hO_zero : (O.card : ZMod 2) = 0 := by
      have hcard_sum : (O.card : ZMod 2) = ∑ _p ∈ O, (1 : ZMod 2) := by simp
      rw [hcard_sum]
      refine Finset.sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro _ _; decide
      · intro p hp _ heq
        have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
        exact hne (congrArg Prod.fst heq).symm
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpF, hpne⟩
        rcases mem_filter.mp hpF with ⟨hpAA, hpprod⟩
        rcases mem_product.mp hpAA with ⟨hp1, hp2⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp2, hp1⟩, ?_⟩, hpne.symm⟩
        calc
          p.2 * τ p.1⁻¹ = τ (τ p.2) * τ p.1⁻¹ := by rw [hτ]
          _ = τ (τ p.2 * p.1⁻¹) := (map_mul τ _ _).symm
          _ = τ (p.1 * τ p.2⁻¹)⁻¹ := by rw [mul_inv_rev, map_inv, inv_inv]
          _ = τ g⁻¹ := by rw [hpprod]
          _ = g := hτg
      · intro _ _; rfl
    -- Diagonal pairs `(v, v) ∈ D` correspond bijectively to `v ∈ A ∩ u · Fix(τ)`.
    have hD_card : D.card = (A.filter fun v ↦ τ (u⁻¹ * v) = u⁻¹ * v).card := by
      symm
      refine card_bij (fun v _ ↦ (v, v)) ?_ ?_ ?_
      · intro v hv
        rcases mem_filter.mp hv with ⟨hvA, hvfix⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvA, hvA⟩, ?_⟩, rfl⟩
        have hτv : τ u⁻¹ * τ v = u⁻¹ * v := by
          simpa only [map_mul] using hvfix
        calc
          v * τ v⁻¹ = u * (u⁻¹ * v) * τ v⁻¹ := by group
          _ = u * (τ u⁻¹ * τ v) * τ v⁻¹ := by rw [← hτv]
          _ = u * τ u⁻¹ := by rw [map_inv, map_inv]; group
      · intro v₁ _ v₂ _ heq
        exact congrArg Prod.fst heq
      · rintro ⟨v, w⟩ hp
        rcases mem_filter.mp hp with ⟨hpF, hvw⟩
        dsimp only at hvw
        subst hvw
        rcases mem_filter.mp hpF with ⟨hpAA, hpprod⟩
        refine ⟨v, mem_filter.mpr ⟨(mem_product.mp hpAA).1, ?_⟩, rfl⟩
        dsimp only [g] at hpprod
        rw [map_mul, map_inv]
        calc
          (τ u)⁻¹ * τ v = u⁻¹ * (u * τ u⁻¹) * τ v := by rw [map_inv]; group
          _ = u⁻¹ * (v * τ v⁻¹) * τ v := by rw [← hpprod]
          _ = u⁻¹ * v := by rw [map_inv]; group
    have hcoeff := coeff_mul_twistedStar_zmod_two τ hτ a g
    rw [ha] at hcoeff
    have hF_eq : (F.card : ZMod 2) = (1 : MonoidAlgebra (ZMod 2) G).coeff g := hcoeff.symm
    rw [hF_split, Nat.cast_add, hO_zero, add_zero, hD_card] at hF_eq
    exact hF_eq
  refine ⟨?_, ?_⟩
  · rw [odd_iff_natCast_zmod_two_eq_one]
    have h1 := hcoset 1
    simp only [inv_one, one_mul, map_one, one_def, coeff_single, Finsupp.single_eq_same] at h1
    exact h1
  · intro u hu
    rw [even_iff_natCast_zmod_two_eq_zero]
    have hu' := hcoset u
    have hne : (1 : G) ≠ u * τ u⁻¹ := by
      intro h1
      rw [map_inv] at h1
      exact hu (mul_inv_eq_one.mp h1.symm).symm
    rw [one_def, coeff_single, Finsupp.single_apply, ite_eq_right hne] at hu'
    exact hu'

/-- **Support-diameter triviality for involutive twisted-unitary units in `𝔽₂[G]`**: if
`(supp(a)⁻¹ * supp(a)) ∩ Fix(τ) ⊆ {1}`, then every `τ`-twisted-unitary unit `a` in
`MonoidAlgebra (ZMod 2) G` has singleton support (is a trivial monomial `single h 1` with
`τ h = h`). -/
theorem twistedUnitary_trivial_of_fix_disjoint {G : Type u} [Group G] (τ : G ≃* G)
    (hτ : ∀ g : G, τ (τ g) = g)
    {a : MonoidAlgebra (ZMod 2) G} (ha : a * twistedStar τ a = 1)
    (hdisj : ∀ x ∈ a.coeff.support, ∀ y ∈ a.coeff.support, τ (x⁻¹ * y) = x⁻¹ * y → x = y) :
    ∃ h : G, τ h = h ∧ a = MonoidAlgebra.single h 1 := by
  classical
  obtain ⟨hodd, heven⟩ := twistedUnitary_coset_parity τ hτ ha
  have hFne : (a.coeff.support.filter fun g ↦ τ g = g).Nonempty := by
    rw [← card_pos]
    rcases hodd with ⟨k, hk⟩
    omega
  obtain ⟨h, hhF⟩ := hFne
  rcases mem_filter.mp hhF with ⟨hhA, hτh⟩
  have hsub : a.coeff.support ⊆ {h} := by
    intro u huA
    rw [mem_singleton]
    by_cases hτu : τ u = u
    · refine hdisj u huA h hhA ?_
      rw [map_mul, map_inv, hτu, hτh]
    · exfalso
      have hFu_even : Even (a.coeff.support.filter fun g ↦ τ (u⁻¹ * g) = u⁻¹ * g).card :=
        heven u hτu
      have hFu_eq : (a.coeff.support.filter fun g ↦ τ (u⁻¹ * g) = u⁻¹ * g) = {u} := by
        ext g
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hgA, hgfix⟩
          exact (hdisj u huA g hgA hgfix).symm
        · rintro rfl
          exact ⟨huA, by rw [inv_mul_cancel, map_one]⟩
      rw [hFu_eq, card_singleton] at hFu_even
      exact Nat.not_even_one hFu_even
  have ha_eq : a = MonoidAlgebra.single h 1 := by
    apply coeff_injective
    ext x
    rw [coeff_single, Finsupp.single_apply]
    by_cases hx : h = x
    · subst hx
      simp [zmod_two_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hhA)]
    · rw [ite_eq_right hx]
      by_contra hnz
      have hxA : x ∈ a.coeff.support := Finsupp.mem_support_iff.mpr hnz
      exact hx (mem_singleton.mp (hsub hxA)).symm
  exact ⟨h, hτh, ha_eq⟩

/-- **Global Cartan-involution triviality in `SL₂(ℂ)`**: let `G ≤ SL₂(ℂ)` be closed under the
Cartan involution `g ↦ (gᴴ)⁻¹` and meet `SU(2)` trivially (as holds for every discrete torsion-free
or purely loxodromic subgroup of `SL₂(ℂ)`). Then `1` is the unique Cartan-twisted-unitary unit in
`MonoidAlgebra (ZMod 2) G`. -/
theorem sl2C_cartan_twistedUnitary_eq_one
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hG : ∀ g : G, sl2CCartan g.1 ∈ G)
    (hSU2 : ∀ g : G, g.1.1.conjTranspose * g.1.1 = 1 → g = 1)
    {a : MonoidAlgebra (ZMod 2) G}
    (ha : a * twistedStar (cartanAut G hG) a = 1) :
    a = 1 := by
  let τ : G ≃* G := cartanAut G hG
  have hτ : ∀ g : G, τ (τ g) = g := fun g ↦ (cartanAut G hG).left_inv g
  have hfix : ∀ g : G, τ g = g → g = 1 := by
    intro g hg
    apply hSU2 g
    have hval : (sl2CConjTranspose g.1)⁻¹ = g.1 := congrArg Subtype.val hg
    have hmul : sl2CConjTranspose g.1 * g.1 = 1 := by
      calc
        sl2CConjTranspose g.1 * g.1 = sl2CConjTranspose g.1 * (sl2CConjTranspose g.1)⁻¹ := by
          rw [hval]
        _ = 1 := mul_inv_cancel _
    exact congrArg Subtype.val hmul
  have hdisj : ∀ x ∈ a.coeff.support, ∀ y ∈ a.coeff.support,
      τ (x⁻¹ * y) = x⁻¹ * y → x = y := by
    intro x _ y _ hxy
    exact inv_mul_eq_one.mp (hfix (x⁻¹ * y) hxy)
  obtain ⟨h, hτh, ha_eq⟩ := twistedUnitary_trivial_of_fix_disjoint τ hτ ha hdisj
  have hh1 : h = 1 := hfix h hτh
  rw [ha_eq, hh1, MonoidAlgebra.one_def]

end TwoSided.Proved
