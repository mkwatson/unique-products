/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Amen.Main
public import Order.SmallCancellation.C0Units.Statement
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Algebraic Barriers to Non-Amenable Finite-Index Constructions

This module proves `optionB_indexTwo_commonRightMultiple_and_locallyIndicable_barrier`:

1. Index-2 non-Ore common-right-multiple and left-coprimality barrier: in any index-2
   extension `π : G →* Multiplicative (ZMod 2)` with `π t = ofAdd 1` whose kernel `H = π.ker`
   satisfies `Collision.HasTrivialUnits R H` and `NoZeroDivisors (MonoidAlgebra R H)`, every
   nontrivial unit `u = a + b * t` (`2 ≤ |supp u|`) with inverse `u⁻¹ = c + d * t` has
   `a, b, c, d ≠ 0`, forces `a * d = -(b * c^t) ≠ 0`, and forces every common left factor of
   `a` and `b` to be a trivial monomial.
2. Locally indicable trivial-units barrier: every locally indicable group `G`
   (`AmenUP.IsLocallyIndicable G`) satisfies `Collision.HasTrivialUnits R G` over every
   nontrivial semiring `R` without zero divisors.
-/

@[expose] public section

namespace C0Units2.OptionBBarriers

open C0Units2 Collision MonoidAlgebra

/-! ### Section 1: Coset decomposition in an index-2 group ring -/

private lemma single_mul_embedSubgroup {R G : Type*} [Ring R] [Group G]
    (π : G →* Multiplicative (ZMod 2)) (t : G) (x : MonoidAlgebra R π.ker) :
    MonoidAlgebra.single t (1 : R) * embedSubgroup π.ker x =
      embedSubgroup π.ker (MonoidAlgebra.mapDomain (elemConjHom π t) x) *
        MonoidAlgebra.single t (1 : R) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    rw [map_add, mul_add, ihx, ihy, MonoidAlgebra.mapDomain_add, map_add, add_mul]
  | single h r =>
    simp only [embedSubgroup, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    change t * (h : G) = (t * (h : G) * t⁻¹) * t
    simp [mul_assoc]

private lemma single_t_mul_single_t {R G : Type*} [Ring R] [Group G]
    (π : G →* Multiplicative (ZMod 2)) (t : G) (ht : π t = Multiplicative.ofAdd 1) :
    ∃ t2 : π.ker,
      MonoidAlgebra.single t (1 : R) * MonoidAlgebra.single t (1 : R) =
        embedSubgroup π.ker (MonoidAlgebra.single t2 (1 : R)) := by
  have ht2 : t * t ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, ht, ← ofAdd_add]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2]; rfl
  refine ⟨⟨t * t, ht2⟩, ?_⟩
  simp [embedSubgroup, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.single_mul_single]

private lemma coeff_embedSubgroup_of_mem {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) (x : MonoidAlgebra R H) (h : H) :
    (embedSubgroup H x).coeff (h : G) = x.coeff h := by
  change (Finsupp.mapDomain H.subtype x.coeff) (h : G) = x.coeff h
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective x.coeff h

private lemma coeff_embedSubgroup_of_notMem {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) (x : MonoidAlgebra R H) {g : G} (hg : g ∉ H) :
    (embedSubgroup H x).coeff g = 0 := by
  change (Finsupp.mapDomain H.subtype x.coeff) g = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨h, rfl⟩
  exact hg h.2

private lemma coeff_embedSubgroup_mul_single {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) (x : MonoidAlgebra R H) (t g : G) :
    (embedSubgroup H x * MonoidAlgebra.single t (1 : R)).coeff g =
      (embedSubgroup H x).coeff (g * t⁻¹) := by
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]

private lemma coset_decomp_eq_zero {R G : Type*} [Ring R] [Group G]
    (π : G →* Multiplicative (ZMod 2)) (t : G) (ht : π t = Multiplicative.ofAdd 1)
    {x y : MonoidAlgebra R π.ker}
    (hxy : embedSubgroup π.ker x + embedSubgroup π.ker y * MonoidAlgebra.single t 1 = 0) :
    x = 0 ∧ y = 0 := by
  have h_one_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    exact one_ne_zero this
  have hx : x = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext h
    have hcoeff := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff (h : G)) hxy
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, coeff_embedSubgroup_of_mem, coeff_embedSubgroup_mul_single] at hcoeff
    have hnot : (h : G) * t⁻¹ ∉ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.mp h.2, one_mul, ht]
      intro hinv
      exact h_one_ne (inv_eq_one.mp hinv)
    rw [coeff_embedSubgroup_of_notMem _ _ hnot, add_zero] at hcoeff
    simpa using hcoeff
  have hy : y = 0 := by
    rw [hx, map_zero, zero_add] at hxy
    apply MonoidAlgebra.coeff_injective
    ext h
    have hcoeff := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff ((h : G) * t)) hxy
    rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      coeff_embedSubgroup_mul_single, mul_inv_cancel_right,
      coeff_embedSubgroup_of_mem] at hcoeff
    simpa using hcoeff
  exact ⟨hx, hy⟩

private lemma coset_decomp_eq {R G : Type*} [Ring R] [Group G]
    (π : G →* Multiplicative (ZMod 2)) (t : G) (ht : π t = Multiplicative.ofAdd 1)
    {x₁ y₁ x₂ y₂ : MonoidAlgebra R π.ker}
    (heq : embedSubgroup π.ker x₁ + embedSubgroup π.ker y₁ * MonoidAlgebra.single t 1 =
      embedSubgroup π.ker x₂ + embedSubgroup π.ker y₂ * MonoidAlgebra.single t 1) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hsub : embedSubgroup π.ker (x₁ - x₂) +
      embedSubgroup π.ker (y₁ - y₂) * MonoidAlgebra.single t 1 = 0 := by
    rw [map_sub, map_sub, sub_mul]
    have : embedSubgroup π.ker x₁ + embedSubgroup π.ker y₁ * MonoidAlgebra.single t 1 -
        (embedSubgroup π.ker x₂ + embedSubgroup π.ker y₂ * MonoidAlgebra.single t 1) = 0 :=
      sub_eq_zero.mpr heq
    rw [← this]
    abel
  obtain ⟨hx, hy⟩ := coset_decomp_eq_zero π t ht hsub
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩

private lemma isUnit_of_mul_eq_one {A : Type*} [Ring A] [Nontrivial A] [NoZeroDivisors A]
    {p w : A} (hpw : p * w = 1) : IsUnit p := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, mul_zero] at hpw
    exact zero_ne_one hpw
  have hwp : w * p = 1 := by
    have h0 : (w * p - 1) * w = 0 := by
      rw [sub_mul, mul_assoc, hpw, mul_one, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact absurd h2 hw0
  exact ⟨Units.mk p w hpw hwp, rfl⟩

private lemma elemConjHom_bijective {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (t : G) : Function.Bijective (elemConjHom π t) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · apply Subtype.ext
    have hv := congrArg Subtype.val h
    change t * (x : G) * t⁻¹ = t * (y : G) * t⁻¹ at hv
    exact mul_left_cancel (mul_right_cancel hv)
  · refine ⟨⟨t⁻¹ * (y : G) * t, ?_⟩, ?_⟩
    · simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp y.2]
    · apply Subtype.ext
      change t * (t⁻¹ * (y : G) * t) * t⁻¹ = (y : G)
      group

private lemma mapDomain_elemConjHom_eq_zero_iff {R G Q : Type*} [Ring R] [Group G] [Group Q]
    (π : G →* Q) (t : G) (x : MonoidAlgebra R π.ker) :
    MonoidAlgebra.mapDomain (elemConjHom π t) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply MonoidAlgebra.coeff_injective
    ext k
    have hcoeff := congrArg (fun z : MonoidAlgebra R π.ker ↦ z.coeff (elemConjHom π t k)) h
    change (Finsupp.mapDomain (elemConjHom π t) x.coeff) (elemConjHom π t k) = 0 at hcoeff
    rw [Finsupp.mapDomain_apply_of_injective (elemConjHom_bijective π t).1] at hcoeff
    simpa using hcoeff
  · intro h
    rw [h, MonoidAlgebra.mapDomain_zero]

/-! ### Section 2: Option (b) Barriers -/

/-- Headline 7: index-2 non-Ore common-right-multiple / left-coprimality barrier and
locally indicable trivial-units barrier. -/
theorem optionB_indexTwo_commonRightMultiple_and_locallyIndicable_barrier :
    (∀ {R G : Type*} [Ring R] [Nontrivial R] [Group G]
      (π : G →* Multiplicative (ZMod 2)) (t : G),
      π t = Multiplicative.ofAdd 1 →
      Collision.HasTrivialUnits R π.ker →
      NoZeroDivisors (MonoidAlgebra R π.ker) →
      ∀ (u : (MonoidAlgebra R G)ˣ) (a b c d : MonoidAlgebra R π.ker),
        2 ≤ (u : MonoidAlgebra R G).coeff.support.card →
        (u : MonoidAlgebra R G) =
          embedSubgroup π.ker a + embedSubgroup π.ker b * MonoidAlgebra.single t 1 →
        ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) =
          embedSubgroup π.ker c + embedSubgroup π.ker d * MonoidAlgebra.single t 1 →
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        a * d = -(b * MonoidAlgebra.mapDomain (elemConjHom π t) c) ∧
        a * d ≠ 0 ∧
        (∀ p a₀ b₀ : MonoidAlgebra R π.ker, a = p * a₀ → b = p * b₀ →
          ∃ (h : π.ker) (r : Rˣ), p = MonoidAlgebra.single h (r : R))) ∧
    (∀ (G : Type) [Group G], AmenUP.IsLocallyIndicable G →
      ∀ (R : Type*) [Semiring R] [Nontrivial R] [NoZeroDivisors R],
        Collision.HasTrivialUnits R G) := by
  constructor
  · intro R G _ _ _ π t ht htriv hnz u a b c d hcard hu hinv
    obtain ⟨t2, ht2⟩ := single_t_mul_single_t (R := R) π t ht
    -- Expand `u * u⁻¹ = 1` in coset form `embedSubgroup π.ker _ + embedSubgroup π.ker _ * t`.
    have hprod :
        embedSubgroup π.ker
            (a * c + b * MonoidAlgebra.mapDomain (elemConjHom π t) d *
              MonoidAlgebra.single t2 1) +
          embedSubgroup π.ker
            (a * d + b * MonoidAlgebra.mapDomain (elemConjHom π t) c) *
            MonoidAlgebra.single t 1 =
        embedSubgroup π.ker (1 : MonoidAlgebra R π.ker) +
          embedSubgroup π.ker (0 : MonoidAlgebra R π.ker) * MonoidAlgebra.single t 1 := by
      have hmul : (u : MonoidAlgebra R G) * ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) =
          1 := u.mul_inv
      rw [hu, hinv] at hmul
      calc
        embedSubgroup π.ker
            (a * c + b * MonoidAlgebra.mapDomain (elemConjHom π t) d *
              MonoidAlgebra.single t2 1) +
          embedSubgroup π.ker
            (a * d + b * MonoidAlgebra.mapDomain (elemConjHom π t) c) *
            MonoidAlgebra.single t 1
            = (embedSubgroup π.ker a + embedSubgroup π.ker b * MonoidAlgebra.single t 1) *
                (embedSubgroup π.ker c + embedSubgroup π.ker d * MonoidAlgebra.single t 1) := by
              symm
              rw [add_mul, mul_add, mul_add]
              rw [mul_assoc (embedSubgroup π.ker b),
                single_mul_embedSubgroup π t c,
                ← mul_assoc (embedSubgroup π.ker b),
                mul_assoc (embedSubgroup π.ker b) (MonoidAlgebra.single t 1),
                ← mul_assoc (MonoidAlgebra.single t 1) (embedSubgroup π.ker d),
                single_mul_embedSubgroup π t d,
                mul_assoc (embedSubgroup π.ker (MonoidAlgebra.mapDomain (elemConjHom π t) d)),
                ht2,
                ← mul_assoc (embedSubgroup π.ker b),
                ← mul_assoc (embedSubgroup π.ker a) (embedSubgroup π.ker d)]
              rw [map_add, map_add, add_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
              abel
        _ = 1 := hmul
        _ = embedSubgroup π.ker (1 : MonoidAlgebra R π.ker) +
              embedSubgroup π.ker (0 : MonoidAlgebra R π.ker) * MonoidAlgebra.single t 1 := by
              simp
    obtain ⟨heven, hodd⟩ := coset_decomp_eq π t ht hprod
    have had_eq : a * d = -(b * MonoidAlgebra.mapDomain (elemConjHom π t) c) :=
      eq_neg_of_add_eq_zero_left hodd
    have hntH : Nontrivial (MonoidAlgebra R π.ker) := inferInstance
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_mul, zero_mul, add_zero] at heven
      have ha_unit : IsUnit a := isUnit_of_mul_eq_one heven
      obtain ⟨ua, hua⟩ := ha_unit
      obtain ⟨h, r, hr⟩ := htriv ua
      rw [hua] at hr
      have hu_single : (u : MonoidAlgebra R G) = MonoidAlgebra.single (h : G) (r : R) := by
        rw [hu, hb0, hr]
        simp [embedSubgroup, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      have hcard1 : (u : MonoidAlgebra R G).coeff.support.card = 1 := by
        rw [hu_single, MonoidAlgebra.coeff_single]
        simp [r.ne_zero]
      omega
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul, zero_add] at heven
      have hmul1 : b * (MonoidAlgebra.mapDomain (elemConjHom π t) d *
          MonoidAlgebra.single t2 1) = 1 := by
        simpa [mul_assoc] using heven
      have hb_unit : IsUnit b := isUnit_of_mul_eq_one hmul1
      obtain ⟨ub, hub⟩ := hb_unit
      obtain ⟨h, r, hr⟩ := htriv ub
      rw [hub] at hr
      have hu_single : (u : MonoidAlgebra R G) = MonoidAlgebra.single ((h : G) * t) (r : R) := by
        rw [hu, ha0, hr]
        simp [embedSubgroup, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
          MonoidAlgebra.single_mul_single]
      have hcard1 : (u : MonoidAlgebra R G).coeff.support.card = 1 := by
        rw [hu_single, MonoidAlgebra.coeff_single]
        simp [r.ne_zero]
      omega
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, MonoidAlgebra.mapDomain_zero, mul_zero, neg_zero] at had_eq
      rcases mul_eq_zero.mp had_eq with h1 | h2
      · exact ha_ne h1
      · have hinv0 : ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) = 0 := by
          rw [hinv, hc0, h2]; simp
        exact (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero hinv0
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0, mul_zero] at had_eq
      have hbc0 : b * MonoidAlgebra.mapDomain (elemConjHom π t) c = 0 :=
        neg_eq_zero.mp had_eq.symm
      rcases mul_eq_zero.mp hbc0 with h1 | h2
      · exact hb_ne h1
      · exact hc_ne ((mapDomain_elemConjHom_eq_zero_iff π t c).mp h2)
    have had_ne : a * d ≠ 0 := mul_ne_zero ha_ne hd_ne
    refine ⟨ha_ne, hb_ne, hc_ne, hd_ne, had_eq, had_ne, ?_⟩
    intro p a₀ b₀ hap hbp
    have hpw : p * (a₀ * c + b₀ * MonoidAlgebra.mapDomain (elemConjHom π t) d *
        MonoidAlgebra.single t2 1) = 1 := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hap, ← hbp]
      exact heven
    obtain ⟨up, hup⟩ := isUnit_of_mul_eq_one hpw
    obtain ⟨h, r, hr⟩ := htriv up
    exact ⟨h, r, hup ▸ hr⟩
  · intro G _ hli R _ _ _
    have hlo : Collision.IsLeftOrderable G :=
      AmenUP.Main.isLeftOrderable_of_fibres_left
        (AmenUP.Main.fibres_local_of_isLocallyIndicable hli).left
    have hdiff : Collision.Diffuse G := Collision.IsLeftOrderable.diffuse hlo
    have _ : UniqueProds G := @Collision.Diffuse.toUniqueProds G _ hdiff
    exact Collision.hasTrivialUnits_of_uniqueProds R G

end C0Units2.OptionBBarriers
