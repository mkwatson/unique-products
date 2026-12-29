/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.BvsCNF
public import Order.Hyperbolic3.SatLift.Encode
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.List.Nodup
import Std.Data.HashMap.Lemmas

/-!
# Shared Group-Ring Lemmas, Characteristic-0 Ternary Reduction, and Encoder Helpers

Provides:
* Theorem 3 (`ternary_charZero_unit_reduces_zmod2`),
* `nontrivial_unit_two_elems`, `projected_fibre_sums`, `unit_zmod2_odd_aug`,
* `OrderedGroups` invariants (`OGWF`, `ogVals`), and
* `forIn` / `Nat.fold` / `atLeastTwoClauses_sound` helpers shared by `SoundnessUniv2` and
  `SoundnessF2`.
-/

@[expose] public section

namespace SatLift.Soundness

open BVS LratBits SatLift.BvsCNF SatLift.Encode

/-! ### Section 1: Characteristic-0 ternary unit reduction (`Theorem 3`) -/

/-- Ring homomorphism on `MonoidAlgebra` induced by a ring homomorphism on coefficients. -/
private noncomputable def mapCoeffRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    (f : R →+* S) : MonoidAlgebra R G →+* MonoidAlgebra S G :=
  MonoidAlgebra.liftNCRingHom
    (MonoidAlgebra.singleOneRingHom.comp f) (MonoidAlgebra.of S G)
    (fun r g => by
      simp [MonoidAlgebra.singleOneRingHom, MonoidAlgebra.of_apply])

private lemma coeff_sum_eq {R G ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp

private lemma coeff_mapCoeffRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    (f : R →+* S) (a : MonoidAlgebra R G) (g : G) :
    (mapCoeffRingHom f a).coeff g = f (a.coeff g) := by
  classical
  have ha : a = ∑ x ∈ a.coeff.support, MonoidAlgebra.single x (a.coeff x) := by
    ext y
    rw [coeff_sum_eq]
    simp only [MonoidAlgebra.coeff_single]
    by_cases hy : y ∈ a.coeff.support
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [hxy]
      · intro h; exact absurd hy h
    · rw [Finsupp.notMem_support_iff.mp hy, Eq.comm]
      apply Finset.sum_eq_zero; intro x hx
      have hxy : x ≠ y := fun heq => hy (heq ▸ hx)
      simp [hxy]
  conv_lhs => rw [ha, map_sum]
  rw [coeff_sum_eq]
  have hterm : ∀ x, (mapCoeffRingHom f (MonoidAlgebra.single x (a.coeff x))).coeff g =
      if x = g then f (a.coeff x) else 0 := by
    intro x
    have hsingle : mapCoeffRingHom f (MonoidAlgebra.single x (a.coeff x)) =
        MonoidAlgebra.single x (f (a.coeff x)) := by
      simp [mapCoeffRingHom, MonoidAlgebra.liftNCRingHom_single,
        MonoidAlgebra.singleOneRingHom, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    rw [hsingle, MonoidAlgebra.coeff_single]
    by_cases hxg : x = g <;> simp [hxg]
  simp_rw [hterm]
  by_cases hg : g ∈ a.coeff.support
  · rw [Finset.sum_eq_single g]
    · simp
    · intro x _ hxg; simp [hxg]
    · intro h; exact absurd hg h
  · rw [Finsupp.notMem_support_iff.mp hg, map_zero]
    apply Finset.sum_eq_zero; intro x hx
    have hxg : x ≠ g := fun heq => hg (heq ▸ hx)
    simp [hxg]

/-- Lift a ternary-coefficient element of `MonoidAlgebra R G` over a characteristic-0 ring `R`
to `MonoidAlgebra ℤ G` with identical support. -/
private noncomputable def liftTernary {R G : Type*} [Ring R] [CharZero R]
    (f : MonoidAlgebra R G) : MonoidAlgebra ℤ G := by
  classical
  exact MonoidAlgebra.coeffEquiv.symm <|
    Finsupp.onFinset f.coeff.support
      (fun g =>
        if f.coeff g = 0 then (0 : ℤ)
        else if f.coeff g = 1 then 1
        else -1)
      (fun g hg => by
        by_contra hmem
        have h0 : f.coeff g = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [h0] at hg)

private lemma neg_one_ne_one_charZero {R : Type*} [Ring R] [CharZero R] : (-1 : R) ≠ 1 := by
  intro heq
  have h2 : ((2 : ℤ) : R) = 0 := by
    have h11 : (2 : ℤ) = 1 + 1 := by decide
    rw [h11, Int.cast_add, Int.cast_one]
    calc (1 : R) + 1 = -1 + 1 := by rw [heq]
      _ = 0 := neg_add_cancel 1
  simp at h2

private lemma mapCoeff_liftTernary {R G : Type*} [Ring R] [CharZero R] [Monoid G]
    (f : MonoidAlgebra R G)
    (htern : ∀ g : G, f.coeff g = 0 ∨ f.coeff g = 1 ∨ f.coeff g = -1) :
    mapCoeffRingHom (Int.castRingHom R) (liftTernary f) = f := by
  classical
  ext g
  rw [coeff_mapCoeffRingHom]
  change Int.castRingHom R ((MonoidAlgebra.coeffEquiv (liftTernary f)) g) = f.coeff g
  simp only [liftTernary, Equiv.apply_symm_apply, Finsupp.onFinset_apply]
  rcases htern g with h0 | h1 | hm1
  · simp [h0]
  · have h10 : (1 : R) ≠ 0 := one_ne_zero
    simp [h1, h10]
  · have hm10 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hm11 : (-1 : R) ≠ 1 := neg_one_ne_one_charZero
    simp [hm1, hm10, hm11]

private lemma mapCoeff_intCast_injective {R G : Type*} [Ring R] [CharZero R] [Monoid G] :
    Function.Injective (mapCoeffRingHom (G := G) (Int.castRingHom R)) := by
  intro f₁ f₂ h
  ext g
  have hg := congrArg (fun x => x.coeff g) h
  rw [coeff_mapCoeffRingHom, coeff_mapCoeffRingHom] at hg
  exact Int.cast_injective hg

/-- **Theorem 3 (Proved):** Every ternary unit in `MonoidAlgebra R G` over a ring `R` of
characteristic `0` reduces to a unit in `MonoidAlgebra (ZMod 2) G` with identical supports. -/
theorem ternary_charZero_unit_reduces_zmod2
    {R G : Type*} [Ring R] [CharZero R] [Group G]
    (u : (MonoidAlgebra R G)ˣ)
    (hternA : ∀ g : G,
      (u : MonoidAlgebra R G).coeff g = 0 ∨
      (u : MonoidAlgebra R G).coeff g = 1 ∨
      (u : MonoidAlgebra R G).coeff g = -1)
    (hternB : ∀ g : G,
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = 0 ∨
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = 1 ∨
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = -1) :
    ∃ u₂ : (MonoidAlgebra (ZMod 2) G)ˣ,
      (u₂ : MonoidAlgebra (ZMod 2) G).coeff.support =
        (u : MonoidAlgebra R G).coeff.support ∧
      ((u₂⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support =
        ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support := by
  classical
  let aZ : MonoidAlgebra ℤ G := liftTernary (u : MonoidAlgebra R G)
  let bZ : MonoidAlgebra ℤ G := liftTernary ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  let φR : MonoidAlgebra ℤ G →+* MonoidAlgebra R G :=
    mapCoeffRingHom (Int.castRingHom R)
  have haR : φR aZ = (u : MonoidAlgebra R G) := mapCoeff_liftTernary _ hternA
  have hbR : φR bZ = ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) :=
    mapCoeff_liftTernary _ hternB
  have habZ : aZ * bZ = 1 := by
    apply mapCoeff_intCast_injective (R := R)
    change φR (aZ * bZ) = φR 1
    rw [map_mul, map_one, haR, hbR, Units.mul_inv]
  have hbaZ : bZ * aZ = 1 := by
    apply mapCoeff_intCast_injective (R := R)
    change φR (bZ * aZ) = φR 1
    rw [map_mul, map_one, haR, hbR, Units.inv_mul]
  let φ2 : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod 2) G :=
    mapCoeffRingHom (Int.castRingHom (ZMod 2))
  let a2 := φ2 aZ
  let b2 := φ2 bZ
  have hab2 : a2 * b2 = 1 := by dsimp [a2, b2]; rw [← map_mul, habZ, map_one]
  have hba2 : b2 * a2 = 1 := by dsimp [a2, b2]; rw [← map_mul, hbaZ, map_one]
  refine ⟨Units.mk a2 b2 hab2 hba2, ?_, ?_⟩
  · ext g
    simp only [Finsupp.mem_support_iff, a2, φ2, coeff_mapCoeffRingHom]
    change Int.castRingHom (ZMod 2) ((MonoidAlgebra.coeffEquiv aZ) g) ≠ 0 ↔ _
    simp only [aZ, liftTernary, Equiv.apply_symm_apply, Finsupp.onFinset_apply]
    rcases hternA g with h0 | h1 | hm1
    · simp [h0]
    · have h10 : (1 : R) ≠ 0 := one_ne_zero
      simp [h1, h10]
    · have hm10 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hm11 : (-1 : R) ≠ 1 := neg_one_ne_one_charZero
      simp [hm1, hm10, hm11]
  · ext g
    simp only [Units.inv_mk, Finsupp.mem_support_iff, b2, φ2, coeff_mapCoeffRingHom]
    change Int.castRingHom (ZMod 2) ((MonoidAlgebra.coeffEquiv bZ) g) ≠ 0 ↔ _
    simp only [bZ, liftTernary, Equiv.apply_symm_apply, Finsupp.onFinset_apply]
    rcases hternB g with h0 | h1 | hm1
    · simp [h0]
    · have h10 : (1 : R) ≠ 0 := one_ne_zero
      simp [h1, h10]
    · have hm10 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hm11 : (-1 : R) ≠ 1 := neg_one_ne_one_charZero
      simp [hm1, hm10, hm11]

/-! ### Section 2: Group-ring projection and support lemmas -/

/-- A nontrivial unit in `MonoidAlgebra R G` (over a nontrivial semiring without zero divisors)
has at least two distinct elements in both `supp u` and `supp u⁻¹`. -/
theorem nontrivial_unit_two_elems
    {R G : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    (u : (MonoidAlgebra R G)ˣ)
    (hnontriv : ¬ ∃ (g : G) (r : Rˣ), (u : MonoidAlgebra R G) = MonoidAlgebra.single g (r : R)) :
    (∃ g₁ g₂ : G, g₁ ≠ g₂ ∧
      g₁ ∈ (u : MonoidAlgebra R G).coeff.support ∧
      g₂ ∈ (u : MonoidAlgebra R G).coeff.support) ∧
    (∃ h₁ h₂ : G, h₁ ≠ h₂ ∧
      h₁ ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support ∧
      h₂ ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support) := by
  classical
  set a : MonoidAlgebra R G := (u : MonoidAlgebra R G)
  set b : MonoidAlgebra R G := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  have hab : a * b = 1 := u.mul_inv
  have hba : b * a = 1 := u.inv_mul
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact zero_ne_one hab
  have hb_ne : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact zero_ne_one hab
  have ha_nonempty : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; apply ha_ne; ext g; exact congrArg (fun f => f g) h0
  have hb_nonempty : b.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; apply hb_ne; ext g; exact congrArg (fun f => f g) h0
  constructor
  · by_contra hle
    push Not at hle
    obtain ⟨g, hg⟩ := ha_nonempty
    have ha_single : a = MonoidAlgebra.single g (a.coeff g) := by
      ext x
      by_cases hx : x = g
      · subst hx; simp
      · have hxm : x ∉ a.coeff.support := fun hmem => hle x g hx hmem hg
        rw [Finsupp.notMem_support_iff.mp hxm, MonoidAlgebra.coeff_single]
        simp [Ne.symm hx]
    have hcoeff_a_ne : a.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
    have hb_only : ∀ h ∈ b.coeff.support, h = g⁻¹ := by
      intro h hh
      have hcoeff_b_ne : b.coeff h ≠ 0 := Finsupp.mem_support_iff.mp hh
      have hprod_ne : a.coeff g * b.coeff h ≠ 0 := mul_ne_zero hcoeff_a_ne hcoeff_b_ne
      have hcoeff_ab : (a * b).coeff (g * h) = a.coeff g * b.coeff h := by
        rw [ha_single, MonoidAlgebra.coeff_single_mul_apply]
        simp
      rw [hab, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hcoeff_ab
      by_cases hgh : g * h = 1
      · exact eq_inv_of_mul_eq_one_right hgh
      · rw [Finsupp.single_eq_of_ne hgh] at hcoeff_ab
        exact (hprod_ne hcoeff_ab.symm).elim
    have hb_single : b = MonoidAlgebra.single g⁻¹ (b.coeff g⁻¹) := by
      ext x
      by_cases hx : x = g⁻¹
      · subst hx; simp
      · have hxm : x ∉ b.coeff.support := fun hmem => hx (hb_only x hmem)
        rw [Finsupp.notMem_support_iff.mp hxm, MonoidAlgebra.coeff_single]
        simp [Ne.symm hx]
    have hrs : a.coeff g * b.coeff g⁻¹ = 1 := by
      have h1 := congrArg (fun f : MonoidAlgebra R G => f.coeff 1) hab
      rw [ha_single, hb_single, MonoidAlgebra.single_mul_single, mul_inv_cancel] at h1
      simpa using h1
    have hsr : b.coeff g⁻¹ * a.coeff g = 1 := by
      have h1 := congrArg (fun f : MonoidAlgebra R G => f.coeff 1) hba
      rw [ha_single, hb_single, MonoidAlgebra.single_mul_single, inv_mul_cancel] at h1
      simpa using h1
    exact hnontriv ⟨g, Units.mk (a.coeff g) (b.coeff g⁻¹) hrs hsr, ha_single⟩
  · by_contra hle
    push Not at hle
    obtain ⟨h, hh⟩ := hb_nonempty
    have hb_single : b = MonoidAlgebra.single h (b.coeff h) := by
      ext x
      by_cases hx : x = h
      · subst hx; simp
      · have hxm : x ∉ b.coeff.support := fun hmem => hle x h hx hmem hh
        rw [Finsupp.notMem_support_iff.mp hxm, MonoidAlgebra.coeff_single]
        simp [Ne.symm hx]
    have hcoeff_b_ne : b.coeff h ≠ 0 := Finsupp.mem_support_iff.mp hh
    have ha_only : ∀ g ∈ a.coeff.support, g = h⁻¹ := by
      intro g hg
      have hcoeff_a_ne : a.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
      have hprod_ne : b.coeff h * a.coeff g ≠ 0 := mul_ne_zero hcoeff_b_ne hcoeff_a_ne
      have hcoeff_ba : (b * a).coeff (h * g) = b.coeff h * a.coeff g := by
        rw [hb_single, MonoidAlgebra.coeff_single_mul_apply]
        simp
      rw [hba, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hcoeff_ba
      by_cases hhg : h * g = 1
      · exact eq_inv_of_mul_eq_one_right hhg
      · rw [Finsupp.single_eq_of_ne hhg] at hcoeff_ba
        exact (hprod_ne hcoeff_ba.symm).elim
    have ha_single : a = MonoidAlgebra.single h⁻¹ (a.coeff h⁻¹) := by
      ext x
      by_cases hx : x = h⁻¹
      · subst hx; simp
      · have hxm : x ∉ a.coeff.support := fun hmem => hx (ha_only x hmem)
        rw [Finsupp.notMem_support_iff.mp hxm, MonoidAlgebra.coeff_single]
        simp [Ne.symm hx]
    have hrs : a.coeff h⁻¹ * b.coeff h = 1 := by
      have h1 := congrArg (fun f : MonoidAlgebra R G => f.coeff 1) hab
      rw [ha_single, hb_single, MonoidAlgebra.single_mul_single, inv_mul_cancel] at h1
      simpa using h1
    have hsr : b.coeff h * a.coeff h⁻¹ = 1 := by
      have h1 := congrArg (fun f : MonoidAlgebra R G => f.coeff 1) hba
      rw [ha_single, hb_single, MonoidAlgebra.single_mul_single, mul_inv_cancel] at h1
      simpa using h1
    exact hnontriv ⟨h⁻¹, Units.mk (a.coeff h⁻¹) (b.coeff h) hrs hsr, ha_single⟩

/-- Fibre sum equation for a two-sided unit pushed forward along `φ : G →* Q` injective on
`W₁` and `W₂`. -/
theorem projected_fibre_sums
    {R G Q : Type*} [Semiring R] [Group G] [Group Q] [DecidableEq Q]
    (φ : G →* Q) (W₁ W₂ : List G)
    (hnodup₁ : (W₁.map φ).Nodup) (hnodup₂ : (W₂.map φ).Nodup)
    (u : (MonoidAlgebra R G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ W₁)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ W₂) :
    (∀ h : Q,
      (∑ i : Fin W₁.length, ∑ j : Fin W₂.length,
        if φ W₁[i.1] * φ W₂[j.1] = h then
          (u : MonoidAlgebra R G).coeff W₁[i.1] *
            ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff W₂[j.1]
        else 0) = if h = 1 then (1 : R) else 0) ∧
    (∀ h : Q,
      (∑ i : Fin W₁.length, ∑ j : Fin W₂.length,
        if φ W₂[j.1] * φ W₁[i.1] = h then
          ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff W₂[j.1] *
            (u : MonoidAlgebra R G).coeff W₁[i.1]
        else 0) = if h = 1 then (1 : R) else 0) := by
  classical
  set a : MonoidAlgebra R G := (u : MonoidAlgebra R G)
  set b : MonoidAlgebra R G := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  have hnodupW₁ : W₁.Nodup := List.Nodup.of_map φ hnodup₁
  have hnodupW₂ : W₂.Nodup := List.Nodup.of_map φ hnodup₂
  have hrepA : a = ∑ i : Fin W₁.length, MonoidAlgebra.single W₁[i.1] (a.coeff W₁[i.1]) := by
    ext g
    rw [coeff_sum_eq]
    simp only [MonoidAlgebra.coeff_single]
    by_cases hg : g ∈ W₁
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : W₁[k.1] ≠ W₁[i.1] := fun heq =>
          hki (Fin.ext ((List.Nodup.getElem_inj_iff hnodupW₁).mp heq))
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have h0 : a.coeff g = 0 := Finsupp.notMem_support_iff.mp (fun hmem => hg (hA g hmem))
      rw [h0, Eq.comm]
      apply Finset.sum_eq_zero
      intro k _
      have hne : W₁[k.1] ≠ g := fun heq => hg (heq ▸ List.getElem_mem k.isLt)
      simp [hne]
  have hrepB : b = ∑ j : Fin W₂.length, MonoidAlgebra.single W₂[j.1] (b.coeff W₂[j.1]) := by
    ext g
    rw [coeff_sum_eq]
    simp only [MonoidAlgebra.coeff_single]
    by_cases hg : g ∈ W₂
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : W₂[k.1] ≠ W₂[j.1] := fun heq =>
          hkj (Fin.ext ((List.Nodup.getElem_inj_iff hnodupW₂).mp heq))
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · have h0 : b.coeff g = 0 := Finsupp.notMem_support_iff.mp (fun hmem => hg (hB g hmem))
      rw [h0, Eq.comm]
      apply Finset.sum_eq_zero
      intro k _
      have hne : W₂[k.1] ≠ g := fun heq => hg (heq ▸ List.getElem_mem k.isLt)
      simp [hne]
  let Φ : MonoidAlgebra R G →+* MonoidAlgebra R Q := MonoidAlgebra.mapDomainRingHom R φ
  have hΦa : Φ a = ∑ i : Fin W₁.length, MonoidAlgebra.single (φ W₁[i.1]) (a.coeff W₁[i.1]) := by
    conv_lhs => rw [hrepA]
    rw [map_sum]
    congr 1; ext i
    simp [Φ, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have hΦb : Φ b = ∑ j : Fin W₂.length, MonoidAlgebra.single (φ W₂[j.1]) (b.coeff W₂[j.1]) := by
    conv_lhs => rw [hrepB]
    rw [map_sum]
    congr 1; ext j
    simp [Φ, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have hΦab : Φ a * Φ b = 1 := by rw [← map_mul, u.mul_inv, map_one]
  have hΦba : Φ b * Φ a = 1 := by rw [← map_mul, u.inv_mul, map_one]
  constructor
  · intro h
    have hc := congrArg (fun f : MonoidAlgebra R Q => f.coeff h) hΦab
    rw [hΦa, hΦb, Finset.sum_mul] at hc
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single] at hc
    rw [coeff_sum_eq] at hc
    simp_rw [coeff_sum_eq, MonoidAlgebra.coeff_single] at hc
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc
    convert hc using 1
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases heq : φ W₁[i.1] * φ W₂[j.1] = h <;> simp [heq]
    · by_cases heq : h = 1 <;> simp [heq]
  · intro h
    have hc := congrArg (fun f : MonoidAlgebra R Q => f.coeff h) hΦba
    rw [hΦa, hΦb, Finset.sum_mul] at hc
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single] at hc
    rw [coeff_sum_eq] at hc
    simp_rw [coeff_sum_eq, MonoidAlgebra.coeff_single] at hc
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc
    rw [Finset.sum_comm]
    convert hc using 1
    · apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      by_cases heq : φ W₂[j.1] * φ W₁[i.1] = h <;> simp [heq]
    · by_cases heq : h = 1 <;> simp [heq]

/-- Odd augmentation for units in `MonoidAlgebra (ZMod 2) G`. -/
theorem unit_zmod2_odd_aug
    {G : Type*} [Group G]
    (W₁ W₂ : List G) (hnodup₁ : W₁.Nodup) (hnodup₂ : W₂.Nodup)
    (u : (MonoidAlgebra (ZMod 2) G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra (ZMod 2) G).coeff.support, g ∈ W₁)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support,
      g ∈ W₂) :
    (∑ i : Fin W₁.length, (u : MonoidAlgebra (ZMod 2) G).coeff W₁[i.1]) = 1 ∧
    (∑ j : Fin W₂.length,
      ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff W₂[j.1]) = 1 := by
  classical
  let ε : MonoidAlgebra (ZMod 2) G →+* ZMod 2 :=
    MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod 2)) (1 : G →* ZMod 2)
      (fun _ _ => mul_comm _ _)
  have hε_apply : ∀ (W : List G) (hW : W.Nodup) (f : MonoidAlgebra (ZMod 2) G),
      (∀ g ∈ f.coeff.support, g ∈ W) →
      ε f = ∑ i : Fin W.length, f.coeff W[i.1] := by
    intro W hW f hsupp
    have hf : f = ∑ i : Fin W.length, MonoidAlgebra.single W[i.1] (f.coeff W[i.1]) := by
      ext g
      rw [coeff_sum_eq]
      simp only [MonoidAlgebra.coeff_single]
      by_cases hg : g ∈ W
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          have hne : W[k.1] ≠ W[i.1] := fun heq =>
            hki (Fin.ext ((List.Nodup.getElem_inj_iff hW).mp heq))
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · have h0 : f.coeff g = 0 := Finsupp.notMem_support_iff.mp (fun hmem => hg (hsupp g hmem))
        rw [h0, Eq.comm]
        apply Finset.sum_eq_zero
        intro k _
        have hne : W[k.1] ≠ g := fun heq => hg (heq ▸ List.getElem_mem k.isLt)
        simp [hne]
    conv_lhs => rw [hf]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    change MonoidAlgebra.liftNC (RingHom.id (ZMod 2)) (1 : G →* ZMod 2)
      (MonoidAlgebra.single W[i.1] (f.coeff W[i.1])) = f.coeff W[i.1]
    simp [MonoidAlgebra.liftNC_single]
  have hmul : ε (u : MonoidAlgebra (ZMod 2) G) *
      ε ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G) = 1 := by
    rw [← map_mul, u.mul_inv, map_one]
  rw [hε_apply W₁ hnodup₁ _ hA, hε_apply W₂ hnodup₂ _ hB] at hmul
  generalize hx : (∑ i : Fin W₁.length, (u : MonoidAlgebra (ZMod 2) G).coeff W₁[i.1]) = x at hmul
  generalize hy : (∑ j : Fin W₂.length,
    ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff W₂[j.1]) = y at hmul
  fin_cases x <;> fin_cases y
  · exfalso; exact (by decide : (0 : ZMod 2) * 0 ≠ 1) hmul
  · exfalso; exact (by decide : (0 : ZMod 2) * 1 ≠ 1) hmul
  · exfalso; exact (by decide : (1 : ZMod 2) * 0 ≠ 1) hmul
  · exact ⟨rfl, rfl⟩

/-! ### Section 3: `OrderedGroups` invariants and loop/clause helpers -/

instance instLawfulHashableOfDecidableEq {Q : Type*} [DecidableEq Q] [Hashable Q] :
    LawfulHashable Q where
  hash_eq {a b} h := by
    have : a = b := eq_of_beq h
    subst this; rfl

/-- Well-formedness invariant for `OrderedGroups Q α`. -/
structure OGWF {Q α : Type*} [DecidableEq Q] [Hashable Q] (g : OrderedGroups Q α) : Prop where
  idx_lt : ∀ (k : Q) (idx : Nat), g.idxMap[k]? = some idx → idx < g.buckets.size
  idx_key : ∀ (k : Q) (idx : Nat) (h : idx < g.buckets.size),
    g.idxMap[k]? = some idx → (g.buckets[idx]'h).1 = k
  bucket_idx : ∀ (idx : Nat) (h : idx < g.buckets.size),
    g.idxMap[(g.buckets[idx]'h).1]? = some idx

lemma ogwf_empty {Q α : Type*} [DecidableEq Q] [Hashable Q] :
    OGWF (OrderedGroups.empty : OrderedGroups Q α) where
  idx_lt k idx h := by simp [OrderedGroups.empty] at h
  idx_key k idx h _ := by simp [OrderedGroups.empty] at h
  bucket_idx idx h := by simp [OrderedGroups.empty] at h

lemma ogwf_push {Q α : Type*} [DecidableEq Q] [Hashable Q]
    {g : OrderedGroups Q α} (hg : OGWF g) (key : Q) (val : α) :
    OGWF (g.push key val) := by
  unfold OrderedGroups.push
  cases hget : g.idxMap[key]? with
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · intro k idx h
      rw [Std.HashMap.getElem?_insert] at h
      by_cases hk : (key == k) = true
      · simp only [hk, ↓reduceIte, Option.some.injEq] at h
        subst h; simp
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        have := hg.idx_lt k idx h
        simp; omega
    · intro k idx hlt h
      rw [Std.HashMap.getElem?_insert] at h
      by_cases hk : (key == k) = true
      · simp only [hk, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hkeq : key = k := eq_of_beq hk
        simp [hkeq]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        have hlt' : idx < g.buckets.size := hg.idx_lt k idx h
        rw [Array.getElem_push_lt hlt']
        exact hg.idx_key k idx hlt' h
    · intro idx hlt
      rw [Std.HashMap.getElem?_insert]
      by_cases hlt' : idx < g.buckets.size
      · rw [Array.getElem_push_lt hlt']
        have hne : ¬ ((key == (g.buckets[idx]'hlt').1) = true) := by
          intro hbeq
          have hkeq : key = (g.buckets[idx]'hlt').1 := eq_of_beq hbeq
          have := hg.bucket_idx idx hlt'
          rw [← hkeq, hget] at this
          cases this
        simp [hne, hg.bucket_idx idx hlt']
      · have heq : idx = g.buckets.size := by simp at hlt; omega
        subst heq
        simp
  | some j =>
    have hj : j < g.buckets.size := hg.idx_lt key j hget
    simp only [hj, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · intro k idx h; simp only [Array.size_set]; exact hg.idx_lt k idx h
    · intro k idx hlt h
      have hlt' : idx < g.buckets.size := by simpa using hlt
      by_cases hij : j = idx
      · subst hij; rw [Array.getElem_set_self]; exact hg.idx_key k j hlt' h
      · simp only [Array.getElem_set, hij, ↓reduceIte]; exact hg.idx_key k idx hlt' h
    · intro idx hlt
      have hlt' : idx < g.buckets.size := by simpa using hlt
      by_cases hij : j = idx
      · subst hij; rw [Array.getElem_set_self]; exact hg.bucket_idx j hlt'
      · simp only [Array.getElem_set, hij, ↓reduceIte]; exact hg.bucket_idx idx hlt'

/-- Bucket values list for key `k` in `OrderedGroups`. -/
def ogVals {Q α : Type*} [DecidableEq Q] [Hashable Q] (g : OrderedGroups Q α) (k : Q) : List α :=
  ((g.get? k).map Array.toList).getD []

lemma ogVals_empty {Q α : Type*} [DecidableEq Q] [Hashable Q] (k : Q) :
    ogVals (OrderedGroups.empty : OrderedGroups Q α) k = [] := by
  simp [ogVals, OrderedGroups.get?, OrderedGroups.empty]

lemma ogVals_push {Q α : Type*} [DecidableEq Q] [Hashable Q]
    {g : OrderedGroups Q α} (hg : OGWF g) (key : Q) (val : α) (k : Q) :
    ogVals (g.push key val) k = if k = key then ogVals g k ++ [val] else ogVals g k := by
  unfold ogVals OrderedGroups.get? OrderedGroups.push
  cases hget : g.idxMap[key]? with
  | none =>
    simp only [Std.HashMap.getElem?_insert]
    by_cases hkq : (key == k) = true
    · have hkeq : k = key := (eq_of_beq hkq).symm
      subst hkeq; simp [hget]
    · have hne : k ≠ key := fun h => hkq (by simp [h])
      simp only [hkq, ↓reduceIte, hne]
      cases hkget : g.idxMap[k]? with
      | none => rfl
      | some idx =>
        have hlt : idx < g.buckets.size := hg.idx_lt k idx hkget
        simp [Array.getElem?_push, hlt, Nat.ne_of_lt hlt]
  | some j =>
    have hj : j < g.buckets.size := hg.idx_lt key j hget
    simp only [hj, ↓reduceDIte]
    by_cases hkeq : k = key
    · subst hkeq; simp [hget, Array.getElem?_eq_getElem hj, Array.getElem?_set_self hj]
    · simp only [hkeq, ↓reduceIte]
      cases hkget : g.idxMap[k]? with
      | none => rfl
      | some idx =>
        have hlt : idx < g.buckets.size := hg.idx_lt k idx hkget
        have hij : j ≠ idx := by
          intro heq; subst heq
          have h1 := hg.idx_key key j hj hget
          have h2 := hg.idx_key k j hj hkget
          exact hkeq (h2.symm.trans h1)
        simp [Array.getElem?_eq_getElem hlt, Array.getElem?_set_ne hj hij]

lemma ogwf_mem_buckets_eq_vals {Q α : Type*} [DecidableEq Q] [Hashable Q]
    {g : OrderedGroups Q α} (hg : OGWF g) {h : Q} {vs : Array α}
    (hmem : (h, vs) ∈ g.buckets.toList) : vs.toList = ogVals g h := by
  obtain ⟨idx, hlt, heq⟩ := Array.mem_iff_getElem.mp (by simpa using hmem)
  have h1 : (g.buckets[idx]'hlt).1 = h := congrArg Prod.fst heq
  have h2 : (g.buckets[idx]'hlt).2 = vs := congrArg Prod.snd heq
  rw [← h2, ← h1]
  unfold ogVals OrderedGroups.get?
  rw [hg.bucket_idx idx hlt]
  simp [Array.getElem?_eq_getElem hlt]

lemma clauseTrue_iff (a : Nat → Bool) (c : BVS.Clause) :
    ClauseTrue a c ↔ ∃ l ∈ c, a l.1 = l.2 := by
  simp [ClauseTrue, List.any_eq_true]

lemma clauseTrue_of_mem {a : Nat → Bool} {c : BVS.Clause} {v : Nat} {b : Bool}
    (hmem : (v, b) ∈ c) (hval : a v = b) : ClauseTrue a c :=
  (clauseTrue_iff a c).mpr ⟨(v, b), hmem, hval⟩

lemma clauseTrue_of_agree {a a' : Nat → Bool} {c : BVS.Clause} {bound : Nat}
    (hagree : ∀ v < bound, a' v = a v) (hvars : ∀ l ∈ c, l.1 < bound)
    (htrue : ClauseTrue a c) : ClauseTrue a' c := by
  rw [clauseTrue_iff] at htrue ⊢
  obtain ⟨l, hmem, hval⟩ := htrue
  exact ⟨l, hmem, by rw [hagree l.1 (hvars l hmem), hval]⟩

lemma nat_fold_ind {α : Type*} (n : Nat) (init : α)
    (f : (i : Nat) → i < n → α → α) (P : Nat → α → Prop)
    (h0 : P 0 init)
    (hstep : ∀ (i : Nat) (hi : i < n) (st : α), P i st → P (i + 1) (f i hi st)) :
    P n (Nat.fold n f init) := by
  induction n with
  | zero => simpa [Nat.fold_zero] using h0
  | succ m ih =>
    rw [Nat.fold_succ]
    apply hstep m (Nat.lt_succ_self m)
    exact ih (fun i hi => f i (Nat.lt_succ_of_lt hi))
      (fun i hi st h => hstep i (Nat.lt_succ_of_lt hi) st h)

lemma forIn_range_inv {α : Type*} (n : Nat) (init : α)
    (body : Nat → α → α) (P : Nat → α → Prop)
    (h0 : P 0 init)
    (hstep : ∀ i < n, ∀ st, P i st → P (i + 1) (body i st)) :
    P n (Id.run (forIn [0:n] init (fun i st => pure (.yield (body i st))))) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hlist : ∀ (k start : Nat) (st : α), start + k = n → P start st →
      P n (Id.run (forIn (List.range' start k 1) st (fun i s => pure (.yield (body i s))))) := by
    intro k
    induction k with
    | zero =>
      intro start st hsum hP
      have : start = n := by omega
      subst this; simpa using hP
    | succ k ih =>
      intro start st hsum hP
      simp only [List.range'_succ, List.forIn_cons, pure, Id.run]
      exact ih (start + 1) (body start st) (by omega) (hstep start (by omega) st hP)
  have hsz : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  simpa [hsz] using hlist n 0 init (by omega) h0

lemma forIn_array_inv {α β : Type*} (arr : Array α) (init : β)
    (body : α → β → β) (P : β → Prop)
    (h0 : P init)
    (hstep : ∀ x ∈ arr.toList, ∀ st, P st → P (body x st)) :
    P (Id.run (forIn arr init (fun x st => pure (.yield (body x st))))) := by
  have hlist : ∀ (xs : List α) (st : β),
      (∀ x ∈ xs, ∀ s, P s → P (body x s)) → P st →
      P (Id.run (forIn xs st (fun x s => pure (.yield (body x s))))) := by
    intro xs
    induction xs with
    | nil => intro st _ hP; simpa using hP
    | cons x xs ih =>
      intro st hst hP
      simp only [List.forIn_cons, pure, Id.run]
      exact ih (body x st) (fun y hy => hst y (List.mem_cons_of_mem x hy))
        (hst x (List.mem_cons_self ..) st hP)
  have heq : (forIn arr init (fun x st => (pure (.yield (body x st)) : Id (ForInStep β)))) =
      forIn arr.toList init (fun x st => (pure (.yield (body x st)) : Id (ForInStep β))) := by
    rw [Array.forIn_toList]
  rw [heq]
  exact hlist arr.toList init hstep h0

lemma atLeastTwoClauses_sound (a : Nat → Bool) (vs : Array Nat)
    (htwo : ∃ i j, ∃ (hi : i < vs.size) (hj : j < vs.size),
      i ≠ j ∧ a (vs[i]'hi) = true ∧ a (vs[j]'hj) = true) :
    (∀ c ∈ (atLeastTwoClauses vs).toList, ClauseTrue a c) ∧
    (∀ c ∈ (atLeastTwoClauses vs).toList, ∀ l ∈ c, ∃ i, ∃ (hi : i < vs.size), l.1 = vs[i]'hi) := by
  obtain ⟨i₁, i₂, hi₁, hi₂, hne, ha₁, ha₂⟩ := htwo
  have hmkEmpty : ∀ {β : Type} (c : Nat), (Array.mkEmpty (α := β) c).toList = [] := fun _ => rfl
  have hmem_inner : ∀ (idx : Nat) (hidx : idx < vs.size),
      let cl := Id.run do
        let mut cl : Array (Nat × Bool) := Array.mkEmpty vs.size
        cl := cl.push (vs[idx]!, false)
        for k in [0:vs.size] do
          if k != idx then
            cl := cl.push (vs[k]!, true)
        return cl
      (∀ k (hk : k < vs.size), k ≠ idx → (vs[k]'hk, true) ∈ cl.toList) ∧
      (∀ l ∈ cl.toList, ∃ m, ∃ (hm : m < vs.size), l.1 = vs[m]'hm) := by
    intro idx hidx
    let initCl : Array (Nat × Bool) := (Array.mkEmpty vs.size).push (vs[idx]!, false)
    let body : Nat → Array (Nat × Bool) → Array (Nat × Bool) :=
      fun k cl => if k != idx then cl.push (vs[k]!, true) else cl
    have hcl_eq : (Id.run do
        let mut cl : Array (Nat × Bool) := Array.mkEmpty vs.size
        cl := cl.push (vs[idx]!, false)
        for k in [0:vs.size] do
          if k != idx then
            cl := cl.push (vs[k]!, true)
        return cl) =
        Id.run (forIn [0:vs.size] initCl (fun k cl => pure (.yield (body k cl)))) := by
      have hfn : (fun k cl => if (k != idx) = true then
          (pure (.yield (cl.push (vs[k]!, true))) : Id (ForInStep (Array (Nat × Bool))))
          else pure (.yield cl)) =
          (fun k cl => (pure (.yield (body k cl)) : Id (ForInStep (Array (Nat × Bool))))) := by
        funext k cl; dsimp [body]; split_ifs <;> rfl
      change Id.run (do let __s ← forIn [0:vs.size] initCl _; pure __s) = _
      rw [hfn]
    rw [hcl_eq]
    exact forIn_range_inv vs.size initCl body
      (fun m cl =>
        (∀ k (hk : k < m) (hkv : k < vs.size), k ≠ idx → (vs[k]'hkv, true) ∈ cl.toList) ∧
        (∀ l ∈ cl.toList, ∃ r, ∃ (hr : r < vs.size), l.1 = vs[r]'hr))
      ⟨fun k hk => by omega, fun l hl => by
        simp only [initCl, Array.toList_push, hmkEmpty, List.nil_append, List.mem_singleton] at hl
        subst hl
        exact ⟨idx, hidx, by simp [getElem!_pos vs idx hidx]⟩⟩
      (fun k hk cl ⟨hprev, hvars⟩ => by
        dsimp [body]
        by_cases hki : k = idx
        · subst hki
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun r hr hrv hne => hprev r (by omega) hrv hne, hvars⟩
        · have hbne : (k != idx) = true := bne_iff_ne.mpr hki
          simp only [hbne, ↓reduceIte]
          refine ⟨fun r hr hrv hrne => ?_, fun l hl => ?_⟩
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton]
            by_cases hrk : r = k
            · subst hrk; right; simp [getElem!_pos vs r hk]
            · left; exact hprev r (by omega) hrv hrne
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hl
            rcases hl with hl | rfl
            · exact hvars l hl
            · exact ⟨k, hk, by simp [getElem!_pos vs k hk]⟩)
    |> fun ⟨h1, h2⟩ => ⟨fun k hk hne => h1 k hk hk hne, h2⟩
  unfold atLeastTwoClauses
  let initOut : Array BVS.Clause :=
    (Array.mkEmpty (vs.size + 1)).push (vs.toList.map fun v => (v, true))
  let outerBody : Nat → Array BVS.Clause → Array BVS.Clause := fun idx out =>
    let cl := Id.run do
      let mut cl : Array (Nat × Bool) := Array.mkEmpty vs.size
      cl := cl.push (vs[idx]!, false)
      for k in [0:vs.size] do
        if k != idx then
          cl := cl.push (vs[k]!, true)
      return cl
    out.push cl.toList
  exact forIn_range_inv vs.size initOut outerBody
    (fun _ out =>
      (∀ c ∈ out.toList, ClauseTrue a c) ∧
      (∀ c ∈ out.toList, ∀ l ∈ c, ∃ i, ∃ (hi : i < vs.size), l.1 = vs[i]'hi))
    ⟨fun c hc => by
      simp only [initOut, Array.toList_push, hmkEmpty, List.nil_append, List.mem_singleton] at hc
      subst hc
      exact clauseTrue_of_mem
        (List.mem_map.mpr ⟨vs[i₁]'hi₁, Array.getElem_mem_toList hi₁, rfl⟩) ha₁,
     fun c hc l hl => by
      simp only [initOut, Array.toList_push, hmkEmpty, List.nil_append, List.mem_singleton] at hc
      subst hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (by simpa using hv)
      exact ⟨idx, hidx, rfl⟩⟩
    (fun idx hidx out ⟨hsat, hvars⟩ => by
      dsimp [outerBody]
      obtain ⟨hcl_mem, hcl_vars⟩ := hmem_inner idx hidx
      refine ⟨fun c hc => ?_, fun c hc l hl => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hsat c hc
        · by_cases h1 : i₁ = idx
          · exact clauseTrue_of_mem (hcl_mem i₂ hi₂ (by omega)) ha₂
          · exact clauseTrue_of_mem (hcl_mem i₁ hi₁ h1) ha₁
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hvars c hc l hl
        · exact hcl_vars l hl)

end SatLift.Soundness
