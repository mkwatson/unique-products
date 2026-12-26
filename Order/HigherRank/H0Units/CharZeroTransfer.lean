module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Passman's fixed-prime valuation transfer from characteristic `p` to characteristic `0`

Proves `H0Units.noZeroDivisors_charZero_of_charP`: if `k[G]` has no zero divisors over every
field `k` of characteristic `p` (for a fixed prime `p`), then `K[G]` has no zero divisors over
every field `K` of characteristic `0`.

The proof embeds `ℤ` into `K`, dominates the localization `ℤ_(p) ⊆ K` by a valuation subring
`V ⊆ K` whose residue field has characteristic `p`, and rescales any purported zero divisors
`a, b ∈ K[G]` by their maximal-valuation coefficients so that they descend to nonzero zero
divisors over the residue field of `V`.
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
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h),
     (Int.castRingHom K).rangeRestrict_surjective⟩
  let P : Ideal A := Ideal.span {((p : ℤ) : A)}
  have : P.IsPrime := by
    have hprimeZ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime := by
      rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
      exact Nat.prime_iff_prime_int.mp hp
    have hmap : P = (Ideal.span {(p : ℤ)} : Ideal ℤ).map eZ.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    exact hmap ▸ Ideal.map_isPrime_of_equiv eZ
  let L : LocalSubring K := LocalSubring.ofPrime A P
  obtain ⟨V, hLV⟩ := L.exists_le_valuationSubring
  refine ⟨V, (CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  have hp_mem_L : (p : K) ∈ L.toSubring :=
    LocalSubring.le_ofPrime A P ⟨(p : ℤ), by simp⟩
  have hp_not_unit_L : ¬ IsUnit (⟨(p : K), hp_mem_L⟩ : L.toSubring) := by
    have hmem : (⟨(p : K), hp_mem_L⟩ : L.toSubring) ∈ IsLocalRing.maximalIdeal L.toSubring := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
      have hcast : (⟨(p : K), hp_mem_L⟩ : L.toSubring) =
          algebraMap A L.toSubring ((p : ℤ) : A) := Subtype.ext (by simp)
      exact hcast ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem
  have hp_not_unit_V : ¬ IsUnit (p : V) := fun huV => by
    have : IsLocalHom (Subring.inclusion hLV.1) := hLV.2
    have heq : Subring.inclusion hLV.1 ⟨(p : K), hp_mem_L⟩ = (p : V) := Subtype.ext (by simp)
    exact hp_not_unit_L (isUnit_of_map_unit (Subring.inclusion hLV.1) _ (heq ▸ huV))
  change IsLocalRing.residue V (p : V) = 0
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hp_not_unit_V)

/-- Coefficient-wise ring homomorphism `R[G] →+* S[G]` induced by `f : R →+* S`. -/
private noncomputable def mapCoeffRingHom {R S G : Type*} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) : MonoidAlgebra R G →+* MonoidAlgebra S G :=
  MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom.comp f) (MonoidAlgebra.of S G)
    fun r g => by
      simp [Commute, SemiconjBy, MonoidAlgebra.singleOneRingHom, MonoidAlgebra.of_apply,
        MonoidAlgebra.single_mul_single]

private lemma mapCoeffRingHom_single {R S G : Type*} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) (g : G) (r : R) :
    mapCoeffRingHom f (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) := by
  simp [mapCoeffRingHom, MonoidAlgebra.liftNCRingHom_single, MonoidAlgebra.singleOneRingHom,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

private lemma mapCoeffRingHom_coeff {R S G : Type*} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) (x : MonoidAlgebra R G) (g : G) :
    (mapCoeffRingHom f x).coeff g = f (x.coeff g) := by
  rcases x with ⟨fx⟩
  induction fx using Finsupp.induction_linear with
  | zero => change (mapCoeffRingHom f 0).coeff g = f ((0 : MonoidAlgebra R G).coeff g); simp
  | add fx₁ fx₂ ih₁ ih₂ =>
    change (mapCoeffRingHom f (MonoidAlgebra.ofCoeff fx₁ + MonoidAlgebra.ofCoeff fx₂)).coeff g =
      f ((MonoidAlgebra.ofCoeff fx₁ + MonoidAlgebra.ofCoeff fx₂).coeff g)
    simp [map_add, ih₁, ih₂]
  | single a r =>
    classical
    change (mapCoeffRingHom f (MonoidAlgebra.single a r)).coeff g =
      f ((MonoidAlgebra.single a r).coeff g)
    rw [mapCoeffRingHom_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply, apply_ite f, map_zero]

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
  let ι : MonoidAlgebra V G →+* MonoidAlgebra K G := mapCoeffRingHom V.subtype
  let φ : MonoidAlgebra V G →+* MonoidAlgebra (IsLocalRing.ResidueField V) G :=
    mapCoeffRingHom (IsLocalRing.residue V)
  have rescale : ∀ x : MonoidAlgebra K G, x ≠ 0 →
      ∃ (c : K) (xV : MonoidAlgebra V G), ι xV = c • x ∧ φ xV ≠ 0 := by
    intro x hx
    have hsupp : x.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hx (MonoidAlgebra.ext h)
    obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_max_image x.coeff.support
      (fun g => V.valuation (x.coeff g)) hsupp
    have hxg₀ : x.coeff g₀ ≠ 0 := Finsupp.mem_support_iff.mp hg₀
    have hV : ∀ g : G, (x.coeff g₀)⁻¹ * x.coeff g ∈ V := fun g => by
      by_cases hg : g ∈ x.coeff.support
      · rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
        have hpos : V.valuation (x.coeff g₀) ≠ 0 := (Valuation.ne_zero_iff V.valuation).mpr hxg₀
        exact (inv_mul_le_iff₀ (zero_lt_iff.mpr hpos)).mpr (by simpa using hmax g hg)
      · rw [Finsupp.notMem_support_iff.mp hg, mul_zero]
        exact V.zero_mem
    let xV : MonoidAlgebra V G :=
      ∑ g ∈ x.coeff.support, MonoidAlgebra.single g ⟨(x.coeff g₀)⁻¹ * x.coeff g, hV g⟩
    have hxV_coeff : ∀ g : G, (xV.coeff g : K) = (x.coeff g₀)⁻¹ * x.coeff g := fun g => by
      have hval : xV.coeff g = if g ∈ x.coeff.support then
          ⟨(x.coeff g₀)⁻¹ * x.coeff g, hV g⟩ else 0 := by
        simp [xV, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [hval]
      split_ifs with hg
      · rfl
      · simp [Finsupp.notMem_support_iff.mp hg]
    refine ⟨(x.coeff g₀)⁻¹, xV, ?_, ?_⟩
    · ext g
      rw [mapCoeffRingHom_coeff]
      exact hxV_coeff g
    · intro h0
      have h := congrArg (fun f : MonoidAlgebra (IsLocalRing.ResidueField V) G => f.coeff g₀) h0
      rw [mapCoeffRingHom_coeff] at h
      have h1 : xV.coeff g₀ = 1 := Subtype.ext ((hxV_coeff g₀).trans (inv_mul_cancel₀ hxg₀))
      rw [h1, map_one] at h
      exact one_ne_zero h
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ca, aV, hιa, hφa⟩ := rescale a hne.1
  obtain ⟨cb, bV, hιb, hφb⟩ := rescale b hne.2
  have habV : aV * bV = 0 := by
    ext g
    change V.subtype ((aV * bV).coeff g) = 0
    rw [← mapCoeffRingHom_coeff, map_mul, hιa, hιb, smul_mul_smul_comm, hab, smul_zero]
    simp
  have hφab : φ aV * φ bV = 0 := by rw [← map_mul, habV, map_zero]
  exact (hdom.eq_zero_or_eq_zero_of_mul_eq_zero hφab).elim hφa hφb

end H0Units
