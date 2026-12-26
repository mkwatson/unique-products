module

public import Collision
public import Order.TwoSided.Statement
public import Order.TwoSided.Barrier

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Direct finiteness of residually finite group rings

This file proves direct finiteness for residually finite group rings on the definitions of `Order.TwoSided.Statement`:

* `TwoSided.Proved.isDirectlyFinite_monoidAlgebra_of_residuallyFinite`: for every residually
  finite group `G` and every commutative ring `R`, the group ring `MonoidAlgebra R G` is directly
  finite (`a * b = 1 → b * a = 1`).
* `TwoSided.Proved.trivial_right_inverse_of_residuallyFinite_of_hasTwoSidedUP`: for a residually
  finite group with `HasTwoSidedUP`, every one-sided inverse `a * b = 1` over a commutative
  integral domain `R` is a trivial monomial.

The proof embeds any finite group ring `R[Q]` faithfully into the matrix ring `Matrix Q Q R` via
the left regular representation `(regMat x) i j = x.coeff (i * j⁻¹)` and uses determinant-based
direct finiteness of square matrices over commutative rings (`mul_eq_one_comm`), then reduces a
residually finite group to a finite quotient separating the support of `b * a - 1`.
-/

@[expose] public section

namespace TwoSided.Proved

open Finset MonoidAlgebra

universe u v

/-! ### Direct finiteness for finite group rings via the regular matrix representation -/

section FiniteGroupRing

variable {R : Type u} {Q : Type v} [CommRing R] [Group Q]

/-- The left regular matrix representation `M_x(i, j) = x.coeff (i * j⁻¹)` of an element
`x : MonoidAlgebra R Q`. -/
private def regMat (x : MonoidAlgebra R Q) : Matrix Q Q R :=
  Matrix.of fun i j ↦ x.coeff (i * j⁻¹)

private lemma regMat_one [DecidableEq Q] : regMat (1 : MonoidAlgebra R Q) = 1 := by
  ext i j
  simp only [regMat, Matrix.of_apply, one_def, coeff_single, Finsupp.single_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (1 : Q) ≠ i * j⁻¹ := fun h ↦ hij (mul_inv_eq_one.mp h.symm)
    simp [hij, hne]

private lemma coeff_mul_eq_fintype_sum [Fintype Q] (x y : MonoidAlgebra R Q) (g : Q) :
    (x * y).coeff g = ∑ u : Q, x.coeff u * y.coeff (u⁻¹ * g) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_fintype _ _ (by intro a; simp)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (by intro b; simp)]
  rw [Finset.sum_eq_single (u⁻¹ * g)]
  · simp
  · intro b _ hne
    have hne' : u * b ≠ g := fun h ↦ hne (eq_inv_mul_of_mul_eq h)
    simp [hne']
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma regMat_mul [Fintype Q] (x y : MonoidAlgebra R Q) :
    regMat (x * y) = regMat x * regMat y := by
  ext i k
  simp only [regMat, Matrix.of_apply, Matrix.mul_apply, coeff_mul_eq_fintype_sum]
  let e : Q ≃ Q := (Equiv.inv Q).trans (Equiv.mulLeft i)
  symm
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  have he : e j = i * j⁻¹ := rfl
  rw [he]
  congr 2
  group

private lemma regMat_injective : Function.Injective (regMat (R := R) (Q := Q)) := by
  intro x y hxy
  apply coeff_injective
  ext g
  have h := congrFun (congrFun hxy g) 1
  simpa [regMat] using h

/-- Every finite group ring over a commutative ring is directly finite. -/
lemma isDirectlyFinite_monoidAlgebra_of_finite [Finite Q] :
    IsDirectlyFinite (MonoidAlgebra R Q) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  intro a b hab
  have hmat : regMat a * regMat b = 1 := by
    rw [← regMat_mul, hab, regMat_one]
  have hmat' : regMat b * regMat a = 1 := mul_eq_one_comm.mp hmat
  apply regMat_injective
  rw [regMat_mul, hmat', regMat_one]

end FiniteGroupRing

/-! ### Finite-index normal separation in residually finite groups -/

section ResidualFiniteness

variable {G : Type v} [Group G]

/-- In a residually finite group, any finite set `S` avoiding `1` is disjoint from some normal
subgroup of finite index. -/
lemma exists_normal_finiteIndex_disjoint (hG : IsResiduallyFinite G) (S : Finset G)
    (h1 : (1 : G) ∉ S) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ s ∈ S, s ∉ N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊤, inferInstance, ?_, fun _ hs ↦ (notMem_empty _ hs).elim⟩
    rw [Subgroup.finiteIndex_iff]
    simp
  | @insert s T hsT ih =>
    have hs1 : s ≠ 1 := fun h ↦ h1 (h ▸ mem_insert_self s T)
    have h1T : (1 : G) ∉ T := fun h ↦ h1 (mem_insert_of_mem h)
    obtain ⟨N₁, hN₁_norm, hN₁_fin, hN₁_disj⟩ := ih h1T
    obtain ⟨N₂, hN₂_norm, hN₂_fin, hN₂_disj⟩ := hG s hs1
    have : N₁.Normal := hN₁_norm
    have : N₂.Normal := hN₂_norm
    have : N₁.FiniteIndex := hN₁_fin
    have : N₂.FiniteIndex := hN₂_fin
    refine ⟨N₁ ⊓ N₂, inferInstance, ?_, fun x hx hmem ↦ ?_⟩
    · -- `G ⧸ (N₁ ⊓ N₂)` injects into `(G ⧸ N₁) × (G ⧸ N₂)`, so `N₁ ⊓ N₂` has finite index.
      have hfin : Finite (G ⧸ (N₁ ⊓ N₂)) := by
        let φ : G ⧸ (N₁ ⊓ N₂) → (G ⧸ N₁) × (G ⧸ N₂) :=
          QuotientGroup.lift (N₁ ⊓ N₂)
            ((QuotientGroup.mk' N₁).prod (QuotientGroup.mk' N₂))
            (fun g hg ↦ by
              change ((QuotientGroup.mk' N₁ g), (QuotientGroup.mk' N₂ g)) = (1, 1)
              rw [Prod.mk.injEq]
              exact ⟨(QuotientGroup.eq_one_iff g).mpr hg.1,
                (QuotientGroup.eq_one_iff g).mpr hg.2⟩)
        have hφ : Function.Injective φ := by
          intro q₁ q₂ hq
          refine QuotientGroup.induction_on q₁ (fun g₁ ↦ ?_) hq
          refine QuotientGroup.induction_on q₂ (fun g₂ hq ↦ ?_)
          have h12 : QuotientGroup.mk' N₁ g₁ = QuotientGroup.mk' N₁ g₂ ∧
              QuotientGroup.mk' N₂ g₁ = QuotientGroup.mk' N₂ g₂ := by
            simpa [φ] using hq
          rw [QuotientGroup.eq]
          exact ⟨QuotientGroup.eq.mp h12.1, QuotientGroup.eq.mp h12.2⟩
        exact Finite.of_injective φ hφ
      exact Subgroup.finiteIndex_of_finite_quotient
    · rcases mem_insert.mp hx with rfl | hxT
      · exact hN₂_disj hmem.2
      · exact hN₁_disj x hxT hmem.1

end ResidualFiniteness

/-! ### Headline theorems -/

/-- **Direct finiteness of residually finite group rings**: for every residually finite group `G`
and every commutative ring `R`, the group ring `MonoidAlgebra R G` is directly finite. -/
theorem isDirectlyFinite_monoidAlgebra_of_residuallyFinite
    (R : Type u) (G : Type v) [CommRing R] [Group G] (hG : IsResiduallyFinite G) :
    IsDirectlyFinite (MonoidAlgebra R G) := by
  classical
  intro a b hab
  by_contra hba
  let d : MonoidAlgebra R G := b * a - 1
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hba
  have hsupp_ne : d.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hd0 (coeff_injective (h0.trans coeff_zero.symm))
  obtain ⟨g₀, hg₀⟩ := hsupp_ne
  let S : Finset G := (d.coeff.support.erase g₀).image (fun x ↦ g₀⁻¹ * x)
  have h1S : (1 : G) ∉ S := by
    intro hmem
    rcases mem_image.mp hmem with ⟨x, hx, hxeq⟩
    have hne : x ≠ g₀ := (mem_erase.mp hx).1
    exact hne (inv_mul_eq_one.mp hxeq).symm
  obtain ⟨N, hN_norm, hN_fin, hN_disj⟩ := exists_normal_finiteIndex_disjoint hG S h1S
  have : N.Normal := hN_norm
  have : N.FiniteIndex := hN_fin
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let φ : MonoidAlgebra R G →+* MonoidAlgebra R (G ⧸ N) := MonoidAlgebra.mapDomainRingHom R π
  have hφab : φ a * φ b = 1 := by
    rw [← map_mul, hab, map_one]
  have hφba : φ b * φ a = 1 :=
    isDirectlyFinite_monoidAlgebra_of_finite (φ a) (φ b) hφab
  have hφd : φ d = 0 := by
    dsimp only [d]
    rw [map_sub, map_mul, map_one, hφba, sub_self]
  -- Evaluate `(φ d).coeff (π g₀)`: only `x = g₀` in `d.coeff.support` maps to `π g₀`.
  have hcoeff_eq : (φ d).coeff (π g₀) = d.coeff g₀ := by
    change (Finsupp.mapDomain π d.coeff) (π g₀) = d.coeff g₀
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    rw [Finsupp.sum, Finset.sum_eq_single g₀]
    · simp
    · intro x hx hne
      have hπne : π x ≠ π g₀ := by
        intro hq
        have hmemN : g₀⁻¹ * x ∈ N := QuotientGroup.eq.mp hq.symm
        have hmemS : g₀⁻¹ * x ∈ S := mem_image.mpr ⟨x, mem_erase.mpr ⟨hne, hx⟩, rfl⟩
        exact hN_disj _ hmemS hmemN
      simp [hπne]
    · intro hnot
      exact (hnot hg₀).elim
  have hnz : d.coeff g₀ ≠ 0 := Finsupp.mem_support_iff.mp hg₀
  rw [← hcoeff_eq, hφd, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hnz
  exact hnz rfl

/-- For a residually finite group with `HasTwoSidedUP`, every one-sided inverse `a * b = 1` in
`MonoidAlgebra R G` over any commutative integral domain `R` is a trivial monomial. -/
theorem trivial_right_inverse_of_residuallyFinite_of_hasTwoSidedUP
    (R : Type u) (G : Type v) [CommRing R] [IsDomain R] [Group G]
    (hrf : IsResiduallyFinite G) (h : HasTwoSidedUP G)
    {a b : MonoidAlgebra R G} (hab : a * b = 1) :
    ∃ (g : G) (r : Rˣ), a = MonoidAlgebra.single g (r : R) := by
  have hba : b * a = 1 :=
    isDirectlyFinite_monoidAlgebra_of_residuallyFinite R G hrf a b hab
  exact hasTrivialUnits_of_hasTwoSidedUP R G h (Units.mk a b hab hba)

end TwoSided.Proved
