/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Valuation Collapse and `p`-Integrality of Rational Units

We isolate the two valuation theorems that bracket what valuation methods can and cannot prove
about characteristic-zero group-ring units:

* `Units.valuation_eq_one_on_int_units_of_torsion_ab`: when `Abelianization G` is torsion, every
  ring valuation on any ring receiving `ℤ[G]` evaluates to `1` on every unit of `ℤ[G]`.
* `Units.rat_unit_p_integral_of_noZeroDivisors_zmod`: on the positive side of Lazard's
  filtration, if `𝔽_p[G]` has no zero divisors, every augmentation-`1` unit of `ℚ[G]` has no
  `p`-denominators.
-/

@[expose] public section

namespace Units

open MonoidAlgebra

private lemma valuation_eq_one_on_group_of_torsion_ab {G D Γ₀ : Type*} [Group G] [Ring D]
    [LinearOrderedCommGroupWithZero Γ₀]
    (htors : ∀ x : Abelianization G, ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    (v : Valuation D Γ₀) (φ : G →* D) :
    ∀ g : G, v (φ g) = 1 := by
  have hv_ne : ∀ g : G, v (φ g) ≠ 0 := by
    intro g h0
    have h1 : v (φ g) * v (φ g⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let ψ : G →* Γ₀ˣ :=
    { toFun := fun g => Units.mk0 (v (φ g)) (hv_ne g)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  intro g
  obtain ⟨n, hn, hpow⟩ := htors (Abelianization.of g)
  have hlift : Abelianization.lift ψ (Abelianization.of g) = ψ g :=
    DFunLike.congr_fun (Abelianization.lift.symm_apply_apply ψ) g
  have hψn : (ψ g) ^ n = 1 := by
    rw [← hlift, ← map_pow, hpow, map_one]
  have hvn : v (φ g) ^ n = 1 := by
    have := congrArg Units.val hψn
    simpa [ψ] using this
  rcases lt_trichotomy (v (φ g)) 1 with hlt | heq | hgt
  · exfalso
    have hlt' : v (φ g) ^ n < 1 := pow_lt_one₀ zero_le hlt hn.ne'
    exact hlt'.ne hvn
  · exact heq
  · exfalso
    have hgt' : 1 < v (φ g) ^ n := one_lt_pow₀ hgt hn.ne'
    exact hgt'.ne' hvn

private lemma valuation_map_int_le_one {D Γ₀ : Type*} [Ring D] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation D Γ₀) (n : ℤ) : v (n : D) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one]
    exact (v.map_add _ _).trans (max_le ih (by simp))
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one]
    exact (v.map_sub _ _).trans (max_le ih (by simp))

private lemma valuation_monoidAlgebra_le_one {R G D Γ₀ : Type*} [CommRing R] [Group G] [Ring D]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation D Γ₀) (ι : MonoidAlgebra R G →+* D)
    (hR : ∀ r : R, v (ι (MonoidAlgebra.single 1 r)) ≤ 1)
    (hG : ∀ g : G, v (ι (MonoidAlgebra.single g 1)) = 1) :
    ∀ x : MonoidAlgebra R G, v (ι x) ≤ 1 := by
  intro x
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero =>
    change v (ι 0) ≤ 1
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    change v (ι (MonoidAlgebra.ofCoeff f₁ + MonoidAlgebra.ofCoeff f₂)) ≤ 1
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ih₁ ih₂)
  | single g r =>
    change v (ι (MonoidAlgebra.single g r)) ≤ 1
    have hsplit : MonoidAlgebra.single g r =
        MonoidAlgebra.single g (1 : R) * MonoidAlgebra.single (1 : G) r := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hsplit, map_mul, map_mul, hG g, one_mul]
    exact hR r

private lemma eq_one_of_le_one_of_mul_eq_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b : Γ₀} (ha : a ≤ 1) (hb : b ≤ 1) (hab : a * b = 1) : a = 1 := by
  by_contra hne
  have hlt : a < 1 := lt_of_le_of_ne ha hne
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hab; exact zero_ne_one hab
  have hbpos : 0 < b := zero_lt_iff.mpr hb0
  have hmul : a * b < 1 * b := mul_lt_mul_of_pos_right hlt hbpos
  rw [hab, one_mul] at hmul
  exact not_lt_of_ge hb hmul

/-- **Integral Valuation and Product-Formula Collapse.**
If `Abelianization G` is torsion, then for every ring `D`, every valuation `v : Valuation D Γ₀`,
and every ring homomorphism `ι : ℤ[G] →+* D`:
1. `v (ι x) ≤ 1` for all `x ∈ ℤ[G]`; and
2. `v (ι u) = 1` for every unit `u ∈ ℤ[G]ˣ`. -/
theorem valuation_eq_one_on_int_units_of_torsion_ab {G D Γ₀ : Type*} [Group G] [Ring D]
    [LinearOrderedCommGroupWithZero Γ₀]
    (htors : ∀ x : Abelianization G, ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    (v : Valuation D Γ₀) (ι : MonoidAlgebra ℤ G →+* D) :
    (∀ x : MonoidAlgebra ℤ G, v (ι x) ≤ 1) ∧
    (∀ u : (MonoidAlgebra ℤ G)ˣ, v (ι u.val) = 1) := by
  let φ : G →* D :=
    { toFun := fun g => ι (MonoidAlgebra.single g 1)
      map_one' := by rw [← MonoidAlgebra.one_def, map_one]
      map_mul' := fun a b => by
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }
  have hG : ∀ g : G, v (ι (MonoidAlgebra.single g 1)) = 1 :=
    valuation_eq_one_on_group_of_torsion_ab htors v φ
  have hR : ∀ n : ℤ, v (ι (MonoidAlgebra.single (1 : G) n)) ≤ 1 := by
    intro n
    have hcast : MonoidAlgebra.single (1 : G) n = (n : MonoidAlgebra ℤ G) :=
      (map_intCast (MonoidAlgebra.singleOneRingHom (R := ℤ) (M := G)) n).symm
    rw [hcast, map_intCast]
    exact valuation_map_int_le_one v n
  have hle : ∀ x : MonoidAlgebra ℤ G, v (ι x) ≤ 1 :=
    valuation_monoidAlgebra_le_one v ι hR hG
  refine ⟨hle, fun u => ?_⟩
  have hprod : v (ι u.val) * v (ι u.inv) = 1 := by
    rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
  exact eq_one_of_le_one_of_mul_eq_one (hle u.val) (hle u.inv) hprod

/-- Augmentation homomorphism `R[G] →+* R` sending every group element to `1`. -/
noncomputable def augHom (R G : Type*) [CommRing R] [Group G] : MonoidAlgebra R G →+* R :=
  (MonoidAlgebra.liftNCAlgHom (Algebra.ofId R R) (1 : G →* R) fun _ _ => Commute.all _ _).toRingHom

private lemma augHom_single {R G : Type*} [CommRing R] [Group G] (g : G) (r : R) :
    augHom R G (MonoidAlgebra.single g r) = r := by
  simp [augHom, MonoidAlgebra.liftNCAlgHom, MonoidAlgebra.liftNCRingHom_single]

private def ratDenVal (p : ℕ) (q : ℚ) : ℕ := Nat.factorization q.den p

/-- **`p`-Integrality of Augmentation-`1` Rational Units.**
If `𝔽_p[G]` has no zero divisors, then every unit `u ∈ ℚ[G]ˣ` of augmentation `1` is `p`-integral
(`¬ p ∣ (u g).den` for every `g ∈ G`). -/
theorem rat_unit_p_integral_of_noZeroDivisors_zmod {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    [NoZeroDivisors (MonoidAlgebra (ZMod p) G)]
    (u : (MonoidAlgebra ℚ G)ˣ) (haug : augHom ℚ G u.val = 1) :
    ∀ g : G, ¬ (p ∣ (u.val.coeff g).den) := by
  classical
  have hp : p.Prime := Fact.out
  let eu : ℕ := u.val.coeff.support.sup (fun g => ratDenVal p (u.val.coeff g))
  let ev : ℕ := u.inv.coeff.support.sup (fun g => ratDenVal p (u.inv.coeff g))
  have hden_le : ∀ (x : MonoidAlgebra ℚ G) (e : ℕ),
      (∀ g ∈ x.coeff.support, ratDenVal p (x.coeff g) ≤ e) →
      ∀ g, ¬ (p ∣ (((p : ℚ) ^ e * x.coeff g)).den) := by
    intro x e he g hdiv
    by_cases hg : g ∈ x.coeff.support
    · have hle := he g hg
      let q := x.coeff g
      have hfac_den : q.den = p ^ ratDenVal p q * (q.den / p ^ ratDenVal p q) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd q.den p)).symm
      have hndvd_rem : ¬ (p ∣ q.den / p ^ ratDenVal p q) :=
        Nat.not_dvd_ordCompl hp q.den_ne_zero
      let m := q.den / p ^ ratDenVal p q
      have hfac_m : q.den = p ^ ratDenVal p q * m := hfac_den
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by
        rw [hm0, mul_zero] at hfac_m; exact q.den_ne_zero hfac_m)
      have hfrac : (p : ℚ) ^ e * q =
          (((p : ℤ) ^ (e - ratDenVal p q) * q.num : ℤ) : ℚ) / (m : ℚ) := by
        have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        have hpq : (p : ℚ) ^ ratDenVal p q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hpe : (p : ℚ) ^ e = (p : ℚ) ^ (e - ratDenVal p q) * (p : ℚ) ^ ratDenVal p q := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        conv_lhs => rw [hq, hfac_m, hpe]
        push_cast
        field_simp [hpq, hm0]
      have hdvd_m : (((p : ℚ) ^ e * q).den) ∣ m := by
        have hdiv_int :
            (((p : ℤ) ^ (e - ratDenVal p q) * q.num : ℤ) : ℚ) / ((m : ℤ) : ℚ) =
              Rat.divInt ((p : ℤ) ^ (e - ratDenVal p q) * q.num) (m : ℤ) :=
          (Rat.divInt_eq_div _ _).symm
        have hfrac' : (p : ℚ) ^ e * q =
            Rat.divInt ((p : ℤ) ^ (e - ratDenVal p q) * q.num) (m : ℤ) := by
          simpa using hfrac.trans hdiv_int
        rw [hfrac']
        exact Int.ofNat_dvd.mp (Rat.den_dvd _ _)
      exact hndvd_rem (dvd_trans hdiv hdvd_m)
    · have h0 : x.coeff g = 0 := Finsupp.notMem_support_iff.mp hg
      rw [h0, mul_zero] at hdiv
      exact hp.not_dvd_one hdiv
  let redQ : ℚ → ZMod p := fun q => (q.num : ZMod p) * (q.den : ZMod p)⁻¹
  have hredQ_mul : ∀ q₁ q₂ : ℚ, ¬ (p ∣ q₁.den) → ¬ (p ∣ q₂.den) →
      redQ (q₁ * q₂) = redQ q₁ * redQ q₂ := by
    intro q₁ q₂ h1 h2
    have h1' : (q₁.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q₁.den p).mp h1
    have h2' : (q₂.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q₂.den p).mp h2
    have h12 : ¬ (p ∣ (q₁ * q₂).den) := by
      intro hd
      have hdvd : (q₁ * q₂).den ∣ q₁.den * q₂.den := Rat.mul_den_dvd q₁ q₂
      exact (hp.dvd_mul.mp (dvd_trans hd hdvd)).elim h1 h2
    have h12' : ((q₁ * q₂).den : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff (q₁ * q₂).den p).mp h12
    have heqQ : ((q₁ * q₂).num : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) =
        (q₁.num : ℚ) * (q₂.num : ℚ) * ((q₁ * q₂).den : ℚ) := by
      have hq1 := Rat.mul_den_eq_num q₁
      have hq2 := Rat.mul_den_eq_num q₂
      have hq12 := Rat.mul_den_eq_num (q₁ * q₂)
      linear_combination (q₁.den : ℚ) * (q₂.den : ℚ) * hq12.symm +
        ((q₁ * q₂).den : ℚ) * (q₂ * (q₂.den : ℚ) * hq1 + (q₁.num : ℚ) * hq2)
    have heqZ : ((q₁ * q₂).num : ℤ) * (q₁.den : ℤ) * (q₂.den : ℤ) =
        (q₁.num : ℤ) * (q₂.num : ℤ) * ((q₁ * q₂).den : ℤ) := by
      exact_mod_cast heqQ
    have heqM := congrArg (fun z : ℤ => (z : ZMod p)) heqZ
    simp only [Int.cast_mul, Int.cast_natCast] at heqM
    dsimp [redQ]
    field_simp [h1', h2', h12']
    linear_combination heqM
  have hredQ_add : ∀ q₁ q₂ : ℚ, ¬ (p ∣ q₁.den) → ¬ (p ∣ q₂.den) →
      redQ (q₁ + q₂) = redQ q₁ + redQ q₂ := by
    intro q₁ q₂ h1 h2
    have h1' : (q₁.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q₁.den p).mp h1
    have h2' : (q₂.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q₂.den p).mp h2
    have h12 : ¬ (p ∣ (q₁ + q₂).den) := by
      intro hd
      have hdvd : (q₁ + q₂).den ∣ q₁.den * q₂.den := Rat.add_den_dvd q₁ q₂
      exact (hp.dvd_mul.mp (dvd_trans hd hdvd)).elim h1 h2
    have h12' : ((q₁ + q₂).den : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff (q₁ + q₂).den p).mp h12
    have heqQ : ((q₁ + q₂).num : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) =
        ((q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ)) * ((q₁ + q₂).den : ℚ) := by
      have hq1 := Rat.mul_den_eq_num q₁
      have hq2 := Rat.mul_den_eq_num q₂
      have hq12 := Rat.mul_den_eq_num (q₁ + q₂)
      linear_combination (q₁.den : ℚ) * (q₂.den : ℚ) * hq12.symm +
        ((q₁ + q₂).den : ℚ) * ((q₂.den : ℚ) * hq1 + (q₁.den : ℚ) * hq2)
    have heqZ : ((q₁ + q₂).num : ℤ) * (q₁.den : ℤ) * (q₂.den : ℤ) =
        ((q₁.num : ℤ) * (q₂.den : ℤ) + (q₂.num : ℤ) * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ) := by
      exact_mod_cast heqQ
    have heqM := congrArg (fun z : ℤ => (z : ZMod p)) heqZ
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at heqM
    dsimp [redQ]
    field_simp [h1', h2', h12']
    linear_combination heqM
  have hredQ_zero : redQ 0 = 0 := by simp [redQ]
  have hredQ_sum : ∀ (s : Finset G) (f : G → ℚ),
      (∀ i ∈ s, ¬ (p ∣ (f i).den)) →
      ¬ (p ∣ (∑ i ∈ s, f i).den) ∧ redQ (∑ i ∈ s, f i) = ∑ i ∈ s, redQ (f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp [hredQ_zero, hp.not_dvd_one]
    | @insert a t ha ih =>
      have ⟨ht_ndvd, ht_eq⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have ha_ndvd := hf a (Finset.mem_insert_self a t)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨?_, ?_⟩
      · intro hd
        have hdvd := Rat.add_den_dvd (f a) (∑ i ∈ t, f i)
        exact (hp.dvd_mul.mp (dvd_trans hd hdvd)).elim ha_ndvd ht_ndvd
      · rw [hredQ_add _ _ ha_ndvd ht_ndvd, ht_eq]
  let u' : MonoidAlgebra ℚ G := ((p : ℚ) ^ eu) • u.val
  let v' : MonoidAlgebra ℚ G := ((p : ℚ) ^ ev) • u.inv
  have hu'_int : ∀ g, ¬ (p ∣ (u'.coeff g).den) := fun g =>
    hden_le u.val eu (fun h hh => Finset.le_sup (f := fun x => ratDenVal p (u.val.coeff x)) hh) g
  have hv'_int : ∀ g, ¬ (p ∣ (v'.coeff g).den) := fun g =>
    hden_le u.inv ev (fun h hh => Finset.le_sup (f := fun x => ratDenVal p (u.inv.coeff x)) hh) g
  let ubar : MonoidAlgebra (ZMod p) G := MonoidAlgebra.ofCoeff (u'.coeff.mapRange redQ hredQ_zero)
  let vbar : MonoidAlgebra (ZMod p) G := MonoidAlgebra.ofCoeff (v'.coeff.mapRange redQ hredQ_zero)
  have hprod_eq : u' * v' = ((p : ℚ) ^ (eu + ev)) • (1 : MonoidAlgebra ℚ G) := by
    simp only [u', v', smul_mul_smul_comm, u.val_inv, pow_add]
  have hbar_mul : ubar * vbar =
      MonoidAlgebra.ofCoeff ((u' * v').coeff.mapRange redQ hredQ_zero) := by
    ext g
    simp only [ubar, vbar, Finsupp.mapRange_apply]
    have hinner : ∀ a ∈ u'.coeff.support,
        ¬ (p ∣ (∑ b ∈ v'.coeff.support, if a * b = g then u'.coeff a * v'.coeff b else 0).den) ∧
        redQ (∑ b ∈ v'.coeff.support, if a * b = g then u'.coeff a * v'.coeff b else 0) =
        ∑ b ∈ v'.coeff.support, redQ (if a * b = g then u'.coeff a * v'.coeff b else 0) := by
      intro a _
      apply hredQ_sum
      intro b _
      split_ifs
      · intro hd
        exact (hp.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd _ _))).elim (hu'_int a) (hv'_int b)
      · exact hp.not_dvd_one
    have houter := hredQ_sum u'.coeff.support
      (fun a => ∑ b ∈ v'.coeff.support, if a * b = g then u'.coeff a * v'.coeff b else 0)
      (fun a ha => (hinner a ha).1)
    have hsum_eq : (u' * v').coeff g =
        ∑ a ∈ u'.coeff.support,
          ∑ b ∈ v'.coeff.support, if a * b = g then u'.coeff a * v'.coeff b else 0 := by
      simp [MonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [hsum_eq, houter.2]
    have hL : (MonoidAlgebra.ofCoeff (u'.coeff.mapRange redQ hredQ_zero) *
        MonoidAlgebra.ofCoeff (v'.coeff.mapRange redQ hredQ_zero)).coeff g =
        ∑ a ∈ u'.coeff.support, ∑ b ∈ v'.coeff.support,
          if a * b = g then redQ (u'.coeff a) * redQ (v'.coeff b) else 0 := by
      rw [MonoidAlgebra.coeff_mul]
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (by intro a _; simp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (by intro b _; simp)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Finsupp.mapRange_apply]
    rw [hL]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hinner a ha).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact (hredQ_mul _ _ (hu'_int a) (hv'_int b)).symm
    · exact hredQ_zero.symm
  have hbar_ne_zero : ∀ (x : MonoidAlgebra ℚ G) (e : ℕ)
      (he : e = x.coeff.support.sup (fun g => ratDenVal p (x.coeff g)))
      (haugx : augHom ℚ G x = 1)
      (hxint : ∀ g, ¬ (p ∣ (((p : ℚ) ^ e • x).coeff g).den)),
      MonoidAlgebra.ofCoeff ((((p : ℚ) ^ e • x).coeff).mapRange redQ hredQ_zero) ≠ 0 := by
    intro x e he haugx hxint h0
    by_cases he0 : e = 0
    · subst he0
      have hcoeff0 : ∀ g, redQ (x.coeff g) = 0 := by
        intro g
        have := congrArg (fun y : MonoidAlgebra (ZMod p) G => y.coeff g) h0
        simpa [Finsupp.mapRange_apply] using this
      have haug_sum_all : ∀ y : MonoidAlgebra ℚ G,
          augHom ℚ G y = ∑ g ∈ y.coeff.support, y.coeff g := by
        intro y
        rcases y with ⟨f⟩
        change augHom ℚ G (MonoidAlgebra.ofCoeff f) = ∑ g ∈ f.support, f g
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          have h1 : augHom ℚ G (MonoidAlgebra.ofCoeff (f₁ + f₂)) =
              augHom ℚ G (MonoidAlgebra.ofCoeff f₁) + augHom ℚ G (MonoidAlgebra.ofCoeff f₂) :=
            map_add (augHom ℚ G) (MonoidAlgebra.ofCoeff f₁) (MonoidAlgebra.ofCoeff f₂)
          rw [h1, ih₁, ih₂]
          change (∑ g ∈ f₁.support, f₁ g) + (∑ g ∈ f₂.support, f₂ g) =
            ∑ g ∈ (f₁ + f₂).support, (f₁ + f₂) g
          have hs1 : ∑ g ∈ f₁.support, f₁ g = ∑ g ∈ f₁.support ∪ f₂.support, f₁ g :=
            Finset.sum_subset Finset.subset_union_left
              (fun g _ hg => Finsupp.notMem_support_iff.mp hg)
          have hs2 : ∑ g ∈ f₂.support, f₂ g = ∑ g ∈ f₁.support ∪ f₂.support, f₂ g :=
            Finset.sum_subset Finset.subset_union_right
              (fun g _ hg => Finsupp.notMem_support_iff.mp hg)
          have hs12 : ∑ g ∈ (f₁ + f₂).support, (f₁ + f₂) g =
              ∑ g ∈ f₁.support ∪ f₂.support, (f₁ + f₂) g :=
            Finset.sum_subset Finsupp.support_add
              (fun g _ hg => Finsupp.notMem_support_iff.mp hg)
          rw [hs1, hs2, hs12, ← Finset.sum_add_distrib]
          rfl
        | single g r =>
          by_cases hr : r = 0
          · subst hr; simp
          · simp [augHom_single, Finsupp.support_single, hr]
      have haug_sum : augHom ℚ G x = ∑ g ∈ x.coeff.support, x.coeff g := haug_sum_all x
      have hsum_red := (hredQ_sum x.coeff.support (fun g => x.coeff g)
        (fun g _ => by simpa using hxint g)).2
      rw [← haug_sum, haugx] at hsum_red
      have h10 : (1 : ZMod p) = 0 := by
        calc
          (1 : ZMod p) = redQ 1 := by simp [redQ]
          _ = ∑ g ∈ x.coeff.support, redQ (x.coeff g) := hsum_red
          _ = ∑ _g ∈ x.coeff.support, (0 : ZMod p) := Finset.sum_congr rfl fun g _ => hcoeff0 g
          _ = 0 := Finset.sum_const_zero
      exact one_ne_zero h10
    · have hne : x.coeff.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at he
        exact he0 he
      obtain ⟨g, _, hge⟩ := Finset.exists_mem_eq_sup x.coeff.support hne
        (fun g => ratDenVal p (x.coeff g))
      rw [← he] at hge
      have hred0 : redQ ((p : ℚ) ^ e * x.coeff g) = 0 := by
        have := congrArg (fun y : MonoidAlgebra (ZMod p) G => y.coeff g) h0
        simpa [Finsupp.mapRange_apply] using this
      let q := x.coeff g
      have hfac : q.den = p ^ e * (q.den / p ^ e) := by
        rw [hge]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd q.den p)).symm
      have hcop : ¬ (p ∣ q.num.natAbs) := by
        intro hdiv
        have hd : p ∣ q.den := by
          rw [hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self p he0) _
        have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdiv hd
        rw [q.reduced] at hgcd
        exact hp.not_dvd_one hgcd
      let m := q.den / p ^ e
      have hfac_m : q.den = p ^ e * m := hfac
      have hm0 : (m : ℚ) ≠ 0 := by
        intro hm0; have : m = 0 := by exact_mod_cast hm0
        rw [this, mul_zero] at hfac_m; exact q.den_ne_zero hfac_m
      have hq_val : (p : ℚ) ^ e * q = (q.num : ℚ) / (m : ℚ) := by
        have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        have hpe : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        conv_lhs => rw [hq, hfac_m]
        push_cast
        field_simp [hpe, hm0]
      have hnum_eq : ((p : ℚ) ^ e * q).num * (m : ℤ) = q.num * (((p : ℚ) ^ e * q).den : ℤ) := by
        have hq' := Rat.mul_den_eq_num ((p : ℚ) ^ e * q)
        have hq'' : (((p : ℚ) ^ e * q).num : ℚ) * (m : ℚ) =
            (q.num : ℚ) * (((p : ℚ) ^ e * q).den : ℚ) := by
          have h1 : ((p : ℚ) ^ e * q) * (m : ℚ) = (q.num : ℚ) := by
            rw [hq_val]; field_simp [hm0]
          linear_combination (m : ℚ) * hq'.symm + (((p : ℚ) ^ e * q).den : ℚ) * h1
        exact_mod_cast hq''
      have hnum0 : (((p : ℚ) ^ e * q).num : ZMod p) = 0 := by
        have hd' : (((p : ℚ) ^ e * q).den : ZMod p) ≠ 0 :=
          mt (ZMod.natCast_eq_zero_iff _ p).mp (by simpa using hxint g)
        dsimp [redQ] at hred0
        exact (mul_eq_zero.mp hred0).resolve_right (inv_ne_zero hd')
      have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hnum_eq
      simp only [Int.cast_mul, Int.cast_natCast, hnum0, zero_mul] at hmod
      have hd' : (((p : ℚ) ^ e * q).den : ZMod p) ≠ 0 :=
        mt (ZMod.natCast_eq_zero_iff _ p).mp (by simpa using hxint g)
      have hqnum0 : (q.num : ZMod p) = 0 := (mul_eq_zero.mp hmod.symm).resolve_right hd'
      have hzdvd : (p : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hqnum0
      exact hcop (Int.natCast_dvd.mp hzdvd)
  have haug_inv : augHom ℚ G u.inv = 1 := by
    have h1 := congrArg (augHom ℚ G) u.val_inv
    rw [map_mul, map_one, haug, one_mul] at h1
    exact h1
  have hubar_ne : ubar ≠ 0 := hbar_ne_zero u.val eu rfl haug hu'_int
  have hvbar_ne : vbar ≠ 0 := hbar_ne_zero u.inv ev rfl haug_inv hv'_int
  have heu0 : eu = 0 := by
    by_contra hne
    have hpos : 0 < eu + ev := by omega
    have hzero : ubar * vbar = 0 := by
      rw [hbar_mul, hprod_eq]
      ext g
      rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, _root_.smul_eq_mul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hg : (1 : G) = g
      · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), mul_one, ← Nat.cast_pow]
        have : (((p ^ (eu + ev) : ℕ) : ℚ).num) = (p ^ (eu + ev) : ℤ) ∧
            (((p ^ (eu + ev) : ℕ) : ℚ).den) = 1 := ⟨rfl, rfl⟩
        simp only [redQ, this.1, this.2, Nat.cast_one, inv_one, mul_one, Int.cast_pow,
          Int.cast_natCast, ZMod.natCast_self, zero_pow hpos.ne']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hg), mul_zero]; exact hredQ_zero
    exact (mul_eq_zero.mp hzero).elim hubar_ne hvbar_ne
  intro g
  have := hu'_int g
  simpa [u', heu0] using this

end Units
