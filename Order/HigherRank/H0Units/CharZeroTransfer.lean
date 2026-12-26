module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Passman's fixed-prime valuation transfer from characteristic `p` to characteristic `0`

If `G` is a group whose group algebra `k[G]` has no zero divisors over every field `k` of
characteristic `p` (for a fixed prime `p`), then `K[G]` has no zero divisors over every field `K`
of characteristic `0`.
-/

@[expose] public section

namespace H0Units

open MonoidAlgebra IsLocalRing

/-- Given a field `K` of characteristic `0` and a prime `p`, there exists a valuation subring
`V : ValuationSubring K` whose residue field has characteristic `p`. -/
theorem exists_valuationSubring_residue_charP (K : Type*) [Field K] [CharZero K]
    (p : ℕ) (hp : p.Prime) :
    ∃ V : ValuationSubring K, CharP (IsLocalRing.ResidueField V) p := by
  let A : Subring K := (Int.castRingHom K).range
  let eZ : ℤ ≃+* A := RingEquiv.ofBijective (Int.castRingHom K).rangeRestrict
    ⟨fun a b h => Int.cast_injective (congrArg Subtype.val h),
     (Int.castRingHom K).rangeRestrict_surjective⟩
  let P : Ideal A := Ideal.span {((p : ℤ) : A)}
  have hP_prime : P.IsPrime := by
    have hprimeZ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime := by
      rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
      exact Nat.prime_iff_prime_int.mp hp
    have hmap : P = (Ideal.span {(p : ℤ)} : Ideal ℤ).map eZ.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [hmap]
    exact Ideal.map_isPrime_of_equiv eZ
  have : P.IsPrime := hP_prime
  let L : LocalSubring K := LocalSubring.ofPrime A P
  obtain ⟨V, hLV⟩ := L.exists_le_valuationSubring
  refine ⟨V, ?_⟩
  have hp_mem_L : (p : K) ∈ L.toSubring :=
    LocalSubring.le_ofPrime A P ⟨(p : ℤ), by simp⟩
  have hp_not_unit_L : ¬ IsUnit (⟨(p : K), hp_mem_L⟩ : L.toSubring) := by
    intro hu
    have hmem : (⟨(p : K), hp_mem_L⟩ : L.toSubring) ∈ IsLocalRing.maximalIdeal L.toSubring := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
      have hcast : (⟨(p : K), hp_mem_L⟩ : L.toSubring) =
          algebraMap A L.toSubring ((p : ℤ) : A) := by
        apply Subtype.ext; simp
      rw [hcast]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu
  have hp_not_unit_V : ¬ IsUnit (p : V) := by
    intro huV
    have hloc : IsLocalHom (Subring.inclusion hLV.1) := hLV.2
    have heq : Subring.inclusion hLV.1 ⟨(p : K), hp_mem_L⟩ = (p : V) := by
      apply Subtype.ext; simp
    rw [← heq] at huV
    exact hp_not_unit_L (isUnit_of_map_unit (Subring.inclusion hLV.1) _ huV)
  have hp_zero : ((p : ℕ) : IsLocalRing.ResidueField V) = 0 := by
    change IsLocalRing.residue V (p : V) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hp_not_unit_V
  exact (CharP.charP_iff_prime_eq_zero hp).mpr hp_zero

/-- Map coefficients of `MonoidAlgebra R G` along a ring homomorphism `f : R →+* S`. -/
private noncomputable def mapCoeffRingHom {R S G : Type*} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) : MonoidAlgebra R G →+* MonoidAlgebra S G where
  toFun x := MonoidAlgebra.ofCoeff (x.coeff.mapRange f (map_zero f))
  map_one' := by
    ext g
    simp [MonoidAlgebra.one_def, Finsupp.mapRange_apply, Finsupp.single_apply, apply_ite f]
  map_mul' x y := by
    have hadd : ∀ a b : MonoidAlgebra R G,
        MonoidAlgebra.ofCoeff ((a + b).coeff.mapRange f (map_zero f)) =
        MonoidAlgebra.ofCoeff (a.coeff.mapRange f (map_zero f)) +
        MonoidAlgebra.ofCoeff (b.coeff.mapRange f (map_zero f)) := fun a b => by
      ext g; simp [MonoidAlgebra.coeff_add, Finsupp.mapRange_apply]
    have hsingle : ∀ (a : G) (r : R) (b : G) (s : R),
        MonoidAlgebra.ofCoeff ((MonoidAlgebra.single a r * MonoidAlgebra.single b s).coeff.mapRange f (map_zero f)) =
        MonoidAlgebra.ofCoeff ((MonoidAlgebra.single a r).coeff.mapRange f (map_zero f)) *
        MonoidAlgebra.ofCoeff ((MonoidAlgebra.single b s).coeff.mapRange f (map_zero f)) := by
      intro a r b s
      have hs : ∀ (g : G) (c : R),
          MonoidAlgebra.ofCoeff ((MonoidAlgebra.single g c).coeff.mapRange f (map_zero f)) =
          MonoidAlgebra.single g (f c) := fun g c => by
        ext g'; simp [MonoidAlgebra.coeff_single, Finsupp.mapRange_apply, apply_ite f]
      rw [MonoidAlgebra.single_mul_single, hs, hs, hs, MonoidAlgebra.single_mul_single, map_mul]
    rcases x with ⟨fx⟩
    rcases y with ⟨fy⟩
    induction fx using Finsupp.induction_linear with
    | zero =>
      change MonoidAlgebra.ofCoeff (((0 : MonoidAlgebra R G) * _).coeff.mapRange f (map_zero f)) =
        MonoidAlgebra.ofCoeff ((0 : MonoidAlgebra R G).coeff.mapRange f (map_zero f)) * _
      rw [zero_mul]
      have h0 : MonoidAlgebra.ofCoeff ((0 : MonoidAlgebra R G).coeff.mapRange f (map_zero f)) = 0 := by
        ext g; simp
      rw [h0, zero_mul]
    | add fx₁ fx₂ ih₁ ih₂ =>
      change MonoidAlgebra.ofCoeff (((MonoidAlgebra.ofCoeff fx₁ + MonoidAlgebra.ofCoeff fx₂) * _).coeff.mapRange f _) =
        MonoidAlgebra.ofCoeff ((MonoidAlgebra.ofCoeff fx₁ + MonoidAlgebra.ofCoeff fx₂).coeff.mapRange f _) * _
      rw [add_mul, hadd, hadd, add_mul, ih₁, ih₂]
    | single a r =>
      induction fy using Finsupp.induction_linear with
      | zero =>
        change MonoidAlgebra.ofCoeff ((_ * (0 : MonoidAlgebra R G)).coeff.mapRange f (map_zero f)) =
          _ * MonoidAlgebra.ofCoeff ((0 : MonoidAlgebra R G).coeff.mapRange f (map_zero f))
        rw [mul_zero]
        have h0 : MonoidAlgebra.ofCoeff ((0 : MonoidAlgebra R G).coeff.mapRange f (map_zero f)) = 0 := by
          ext g; simp
        rw [h0, mul_zero]
      | add fy₁ fy₂ ih₁ ih₂ =>
        change MonoidAlgebra.ofCoeff ((_ * (MonoidAlgebra.ofCoeff fy₁ + MonoidAlgebra.ofCoeff fy₂)).coeff.mapRange f _) =
          _ * MonoidAlgebra.ofCoeff ((MonoidAlgebra.ofCoeff fy₁ + MonoidAlgebra.ofCoeff fy₂).coeff.mapRange f _)
        rw [mul_add, hadd, hadd, mul_add, ih₁, ih₂]
      | single b s =>
        exact hsingle a r b s
  map_zero' := by ext g; simp
  map_add' x y := by
    ext g
    simp [MonoidAlgebra.coeff_add, Finsupp.mapRange_apply]

private lemma mapCoeffRingHom_coeff {R S G : Type*} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) (x : MonoidAlgebra R G) (g : G) :
    (mapCoeffRingHom f x).coeff g = f (x.coeff g) := by
  simp [mapCoeffRingHom]

/-- **Passman's fixed-prime valuation transfer**: if `k[G]` has no zero divisors for every field
`k` of characteristic `p`, then `K[G]` has no zero divisors for every field `K` of
characteristic `0`. -/
theorem noZeroDivisors_charZero_of_charP.{u} {G : Type*} [Group G] (p : ℕ) (hp : p.Prime)
    (hcharP : ∀ (k : Type u) [Field k] [CharP k p], NoZeroDivisors (MonoidAlgebra k G))
    (K : Type u) [Field K] [CharZero K] :
    NoZeroDivisors (MonoidAlgebra K G) := by
  classical
  obtain ⟨V, hcharV⟩ := exists_valuationSubring_residue_charP K p hp
  have : CharP (IsLocalRing.ResidueField V) p := hcharV
  have hdom : NoZeroDivisors (MonoidAlgebra (IsLocalRing.ResidueField V) G) :=
    hcharP (IsLocalRing.ResidueField V)
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have rescale : ∀ x : MonoidAlgebra K G, x ≠ 0 →
      ∃ c : K, c ≠ 0 ∧ (∀ g : G, c * x.coeff g ∈ V) ∧ ∃ g₀ : G, c * x.coeff g₀ = 1 := by
    intro x hx
    have hxc : x.coeff ≠ 0 := fun h => hx (MonoidAlgebra.ext h)
    have hsupp : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hxc
    obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_max_image x.coeff.support
      (fun g => V.valuation (x.coeff g)) hsupp
    have hxg₀ : x.coeff g₀ ≠ 0 := Finsupp.mem_support_iff.mp hg₀
    refine ⟨(x.coeff g₀)⁻¹, inv_ne_zero hxg₀, ?_, g₀, inv_mul_cancel₀ hxg₀⟩
    intro g
    by_cases hg : g ∈ x.coeff.support
    · rw [← V.valuation_le_one_iff]
      rw [map_mul, map_inv₀]
      have hle : V.valuation (x.coeff g) ≤ V.valuation (x.coeff g₀) := hmax g hg
      have hpos : V.valuation (x.coeff g₀) ≠ 0 := (Valuation.ne_zero_iff V.valuation).mpr hxg₀
      exact (inv_mul_le_iff₀ (zero_lt_iff.mpr hpos)).mpr (by simpa using hle)
    · rw [Finsupp.notMem_support_iff.mp hg, mul_zero]
      exact V.zero_mem
  obtain ⟨ca, hca, haV, ga, hga⟩ := rescale a ha
  obtain ⟨cb, hcb, hbV, gb, hgb⟩ := rescale b hb
  let res : V →+* IsLocalRing.ResidueField V := IsLocalRing.residue V
  let aV : MonoidAlgebra V G :=
    MonoidAlgebra.ofCoeff <|
      Finsupp.onFinset a.coeff.support (fun g => ⟨ca * a.coeff g, haV g⟩) fun g hg => by
        by_contra hnot
        apply hg
        apply Subtype.ext
        change ca * a.coeff g = 0
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  let bV : MonoidAlgebra V G :=
    MonoidAlgebra.ofCoeff <|
      Finsupp.onFinset b.coeff.support (fun g => ⟨cb * b.coeff g, hbV g⟩) fun g hg => by
        by_contra hnot
        apply hg
        apply Subtype.ext
        change cb * b.coeff g = 0
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  have haV_apply : ∀ g : G, (aV.coeff g : K) = ca * a.coeff g := fun _ => rfl
  have hbV_apply : ∀ g : G, (bV.coeff g : K) = cb * b.coeff g := fun _ => rfl
  let ι : MonoidAlgebra V G →+* MonoidAlgebra K G := mapCoeffRingHom V.subtype
  have hι_aV : ι aV = ca • a := by
    ext g
    rw [mapCoeffRingHom_coeff]
    exact haV_apply g
  have hι_bV : ι bV = cb • b := by
    ext g
    rw [mapCoeffRingHom_coeff]
    exact hbV_apply g
  have habV : aV * bV = 0 := by
    ext g
    change V.subtype ((aV * bV).coeff g) = (0 : K)
    rw [← mapCoeffRingHom_coeff V.subtype (aV * bV) g, map_mul, hι_aV, hι_bV,
      smul_mul_smul_comm, hab, smul_zero]
    simp
  let φ : MonoidAlgebra V G →+* MonoidAlgebra (IsLocalRing.ResidueField V) G :=
    mapCoeffRingHom res
  have hφa_ne : φ aV ≠ 0 := by
    intro h0
    have := congrArg (fun f : MonoidAlgebra (IsLocalRing.ResidueField V) G => f.coeff ga) h0
    rw [mapCoeffRingHom_coeff] at this
    have h1 : aV.coeff ga = 1 := Subtype.ext hga
    rw [h1, map_one] at this
    exact one_ne_zero this
  have hφb_ne : φ bV ≠ 0 := by
    intro h0
    have := congrArg (fun f : MonoidAlgebra (IsLocalRing.ResidueField V) G => f.coeff gb) h0
    rw [mapCoeffRingHom_coeff] at this
    have h1 : bV.coeff gb = 1 := Subtype.ext hgb
    rw [h1, map_one] at this
    exact one_ne_zero this
  have hφab : φ aV * φ bV = 0 := by rw [← map_mul, habV, map_zero]
  exact (hdom.eq_zero_or_eq_zero_of_mul_eq_zero hφab).elim hφa_ne hφb_ne

end H0Units
