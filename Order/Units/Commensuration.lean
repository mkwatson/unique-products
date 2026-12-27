/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic-Subgroup Ore Dichotomy and Commensuration Collapse

We characterize when a cyclic subgroup `H = ⟨t⟩ ≤ G` supports a non-monomial Ore localization
inside `R[G]`, and show that under finite generation and torsion abelianization, commensuration
collapses to normality:

* `Units.subgroup_oreSet_monomial_of_disjoint_conj`: if `H` has `TwoUniqueProds` and
  `H ∩ g H g⁻¹ = {1}` for some `g ∈ G`, every left Ore set in `R[H] \ {0}` consists solely of
  monomials.
* `Units.cyclic_commensurated_oreSet`: conversely, if `⟨t⟩ ≅ ℤ` is commensurated in `G`, then
  `K[⟨t⟩] \ {0}` is a left Ore set in `K[G]` for every field `K`.
* `Units.commensurated_cyclic_normal_of_fg_torsion_ab`: if `G` is finitely generated with torsion
  abelianization, any commensurated infinite cyclic subgroup contains a nontrivial normal
  infinite cyclic subgroup `⟨t^M⟩ ⊴ G`.
-/

@[expose] public section

namespace Units

open MonoidAlgebra

/-- Ring homomorphism `R[H] →+* R[G]` induced by subgroup inclusion `H ≤ G`. -/
noncomputable def subgroupEmbed (R : Type*) [Semiring R] {G : Type*} [Group G] (H : Subgroup G) :
    MonoidAlgebra R H →+* MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainRingHom R H.subtype

/-- Coefficient of `subgroupEmbed R H f` at an element of `H`. -/
lemma subgroupEmbed_coeff_mem {R : Type*} [Semiring R] {G : Type*} [Group G]
    (H : Subgroup G) (f : MonoidAlgebra R H) (h : H) :
    (subgroupEmbed R H f).coeff (h : G) = f.coeff h := by
  change (Finsupp.mapDomain (H.subtype : H → G) f.coeff) (H.subtype h) = f.coeff h
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective f.coeff h

/-- Coefficient of `subgroupEmbed R H f` outside `H` vanishes. -/
lemma subgroupEmbed_coeff_not_mem {R : Type*} [Semiring R] {G : Type*} [Group G]
    (H : Subgroup G) (f : MonoidAlgebra R H) {x : G} (hx : x ∉ H) :
    (subgroupEmbed R H f).coeff x = 0 := by
  change (Finsupp.mapDomain H.subtype f.coeff) x = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨h, rfl⟩
  exact hx h.2

/-- Left-coset slice of `r ∈ R[G]` along `u H`, landing in `R[H]`. -/
noncomputable def cosetSlice {R G : Type*} [Semiring R] [Group G]
    (H : Subgroup G) (u : G) (r : MonoidAlgebra R G) : MonoidAlgebra R H :=
  MonoidAlgebra.ofCoeff <|
    Finsupp.onFinset
      (r.coeff.support.preimage (fun h : H => u * (h : G))
        (fun _ _ _ _ hab => Subtype.ext (mul_left_cancel hab)))
      (fun h : H => r.coeff (u * (h : G)))
      (fun _ hr => Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr hr))

/-- Coefficient formula for `cosetSlice`. -/
lemma cosetSlice_coeff {R G : Type*} [Semiring R] [Group G]
    (H : Subgroup G) (u : G) (r : MonoidAlgebra R G) (h : H) :
    (cosetSlice H u r).coeff h = r.coeff (u * (h : G)) := rfl

/-- Right multiplication by `R[H]` commutes with `cosetSlice`. -/
lemma cosetSlice_mul_coeff {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) (u : G) (r : MonoidAlgebra R G) (f : MonoidAlgebra R H) (h : H) :
    (r * subgroupEmbed R H f).coeff (u * (h : G)) = (cosetSlice H u r * f).coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, MonoidAlgebra.coeff_mul_apply_right]
  change (Finsupp.mapDomain H.subtype f.coeff).sum
      (fun x c => r.coeff (u * (h : G) * x⁻¹) * c) =
    f.coeff.sum (fun b c => (cosetSlice H u r).coeff (h * b⁻¹) * c)
  rw [Finsupp.sum_mapDomain_index_inj (f := H.subtype) Subtype.val_injective]
  refine Finsupp.sum_congr fun b _ => ?_
  simp only [cosetSlice_coeff, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

private lemma subgroup_leftOre_disjoint_conj {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) {g : G}
    (hdisj : ∀ h : G, h ∈ H → g⁻¹ * h * g ∈ H → h = 1)
    {f s : MonoidAlgebra R H} (hs : s ≠ 0) {r : MonoidAlgebra R G}
    (hore : subgroupEmbed R H s * single g (1 : R) = r * subgroupEmbed R H f) :
    ∃ (r₀ : MonoidAlgebra R H) (c : R), c ≠ 0 ∧ r₀ * f = single 1 c := by
  have hs_ex : ∃ h₁ : H, s.coeff h₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs (MonoidAlgebra.coeff_injective (Finsupp.ext hall))
  rcases hs_ex with ⟨h₁, hh₁⟩
  refine ⟨cosetSlice H ((h₁ : G) * g) r, s.coeff h₁, hh₁, ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext h₂
  have hcoeff := congrArg (fun x : MonoidAlgebra R G => x.coeff ((h₁ : G) * g * (h₂ : G))) hore
  rw [cosetSlice_mul_coeff, MonoidAlgebra.coeff_mul_single_apply, mul_one] at hcoeff
  rw [← hcoeff, MonoidAlgebra.coeff_single]
  by_cases hh₂ : h₂ = 1
  · subst hh₂
    simp only [OneMemClass.coe_one, mul_one, _root_.mul_inv_cancel_right, subgroupEmbed_coeff_mem,
      Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hh₂]
    apply subgroupEmbed_coeff_not_mem
    intro hmem
    have hrel : (h₁ : G)⁻¹ * ((h₁ : G) * g * (h₂ : G) * g⁻¹) ∈ H := H.mul_mem (H.inv_mem h₁.2) hmem
    have hconj : g⁻¹ * ((h₁ : G)⁻¹ * ((h₁ : G) * g * (h₂ : G) * g⁻¹)) * g = (h₂ : G) := by group
    have h1 : (h₁ : G)⁻¹ * ((h₁ : G) * g * (h₂ : G) * g⁻¹) = 1 :=
      hdisj _ hrel (by rw [hconj]; exact h₂.2)
    have hh2_1 : (h₂ : G) = 1 := by rw [← hconj, h1, mul_one, inv_mul_cancel]
    exact hh₂ (Subtype.ext hh2_1)

/-- **Unique-Product Subgroup Ore Collapse.**
If `H ≤ G` has `TwoUniqueProds H` (in particular, `H = ⟨t⟩ ≅ ℤ`) and `H ∩ g H g⁻¹ = {1}` for
some `g ∈ G`, then any left Ore set `S ⊆ R[H] \ {0}` in `R[G]` (for any domain `R`) consists
solely of monomials `single h c`. -/
theorem subgroup_oreSet_monomial_of_disjoint_conj {R G : Type*} [CommRing R] [IsDomain R] [Group G]
    (H : Subgroup G) [TwoUniqueProds H]
    {g : G} (hdisj : ∀ h : G, h ∈ H → g⁻¹ * h * g ∈ H → h = 1)
    {S : Submonoid (MonoidAlgebra R G)} [OreLocalization.OreSet S]
    (hS : ∀ s : S, ∃ s₀ : MonoidAlgebra R H, s₀ ≠ 0 ∧ subgroupEmbed R H s₀ = s)
    {f : MonoidAlgebra R H} (hf : subgroupEmbed R H f ∈ S) :
    ∃ (h : H) (c : R), c ≠ 0 ∧ f = single h c := by
  classical
  let fS : S := ⟨subgroupEmbed R H f, hf⟩
  have hore := OreLocalization.ore_eq (single g (1 : R)) fS
  rcases hS (OreLocalization.oreDenom (single g (1 : R)) fS) with ⟨s₀, hs₀_ne, hs₀_eq⟩
  rw [← hs₀_eq] at hore
  rcases subgroup_leftOre_disjoint_conj H hdisj hs₀_ne hore with ⟨r₀, c, hc_ne, hrf⟩
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrf
    have h1 := congrArg (fun x : MonoidAlgebra R H => x.coeff 1) hrf.symm
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h1
    exact hc_ne h1
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrf
    have h1 := congrArg (fun x : MonoidAlgebra R H => x.coeff 1) hrf.symm
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h1
    exact hc_ne h1
  have hcard : f.coeff.support.card = 1 := by
    have hsup1 : (r₀ * f).coeff.support = {1} := by
      rw [hrf, MonoidAlgebra.coeff_single, Finsupp.support_single _ hc_ne]
    by_contra hne
    have hpos_r : 0 < r₀.coeff.support.card :=
      Finset.card_pos.mpr
        (Finsupp.support_nonempty_iff.mpr (fun h0 => hr₀_ne (MonoidAlgebra.coeff_injective h0)))
    have hpos_f : 0 < f.coeff.support.card :=
      Finset.card_pos.mpr
        (Finsupp.support_nonempty_iff.mpr (fun h0 => hf_ne (MonoidAlgebra.coeff_injective h0)))
    have h2_f : 2 ≤ f.coeff.support.card := by omega
    have h1lt : 1 < r₀.coeff.support.card * f.coeff.support.card := by nlinarith
    rcases TwoUniqueProds.uniqueMul_of_one_lt_card h1lt with
      ⟨p1, hp1, p2, hp2, hne12, huniq1, huniq2⟩
    rcases Finset.mem_product.mp hp1 with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp2 with ⟨ha₂, hb₂⟩
    have hmem : ∀ {a b : H}, a ∈ r₀.coeff.support → b ∈ f.coeff.support →
        UniqueMul r₀.coeff.support f.coeff.support a b → a * b ∈ (r₀ * f).coeff.support := by
      intro a b ha hb huniq
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul_apply_left]
      change (∑ x ∈ r₀.coeff.support, r₀.coeff x * f.coeff (x⁻¹ * (a * b))) ≠ 0
      have hsum : (∑ x ∈ r₀.coeff.support, r₀.coeff x * f.coeff (x⁻¹ * (a * b))) =
          r₀.coeff a * f.coeff b := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro x hx hne_x
          by_cases hmem_b : x⁻¹ * (a * b) ∈ f.coeff.support
          · exfalso
            exact hne_x (huniq hx hmem_b (_root_.mul_inv_cancel_left x (a * b))).1
          · have h0 : f.coeff (x⁻¹ * (a * b)) = 0 := Finsupp.notMem_support_iff.mp hmem_b
            rw [h0, mul_zero]
        · intro hna; exact absurd ha hna
      rw [hsum]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    have hmem1 := hmem ha₁ hb₁ huniq1
    have hmem2 := hmem ha₂ hb₂ huniq2
    rw [hsup1, Finset.mem_singleton] at hmem1 hmem2
    have hprod_eq : p1.1 * p1.2 = p2.1 * p2.2 := hmem1.trans hmem2.symm
    have hpair := huniq1 ha₂ hb₂ hprod_eq.symm
    exact hne12 (Prod.ext hpair.1.symm hpair.2.symm)
  rcases Finset.card_eq_one.mp hcard with ⟨h, hh⟩
  have hfh : f.coeff h ≠ 0 := by
    rw [← Finsupp.mem_support_iff, hh]
    exact Finset.mem_singleton_self h
  refine ⟨h, f.coeff h, hfh, ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_single]
  by_cases hx : x = h
  · subst hx; simp
  · rw [Finsupp.single_eq_of_ne hx]
    by_contra hfx
    have : x ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hfx
    rw [hh, Finset.mem_singleton] at this
    exact hx this

private noncomputable def zpowersEquivInt {G : Type*} [Group G] {t : G}
    (hinf : ∀ m : ℤ, t ^ m = 1 → m = 0) :
    Subgroup.zpowers t ≃* Multiplicative ℤ where
  toFun h := Multiplicative.ofAdd (Classical.choose h.2)
  invFun k := ⟨t ^ (Multiplicative.toAdd k), ⟨Multiplicative.toAdd k, rfl⟩⟩
  left_inv h := Subtype.ext (Classical.choose_spec h.2)
  right_inv k := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    have hspec : t ^ Classical.choose (⟨t ^ (Multiplicative.toAdd k),
      ⟨Multiplicative.toAdd k, rfl⟩⟩ : Subgroup.zpowers t).2 = t ^ (Multiplicative.toAdd k) :=
      Classical.choose_spec (⟨t ^ (Multiplicative.toAdd k),
        ⟨Multiplicative.toAdd k, rfl⟩⟩ : Subgroup.zpowers t).2
    have hdiff : t ^ (Classical.choose (⟨t ^ Multiplicative.toAdd k,
        ⟨Multiplicative.toAdd k, rfl⟩⟩ : Subgroup.zpowers t).2 - Multiplicative.toAdd k) = 1 := by
      rw [zpow_sub, hspec, mul_inv_cancel]
    linarith [hinf _ hdiff]
  map_mul' h₁ h₂ := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    have h1 : t ^ Classical.choose h₁.2 = (h₁ : G) := Classical.choose_spec h₁.2
    have h2 : t ^ Classical.choose h₂.2 = (h₂ : G) := Classical.choose_spec h₂.2
    have h12 : t ^ Classical.choose (h₁ * h₂).2 = ((h₁ * h₂ : Subgroup.zpowers t) : G) :=
      Classical.choose_spec (h₁ * h₂).2
    have hdiff : t ^ (Classical.choose (h₁ * h₂).2 -
        (Classical.choose h₁.2 + Classical.choose h₂.2)) = 1 := by
      rw [zpow_sub, zpow_add, h12, h1, h2]
      simp [Subgroup.coe_mul]
    linarith [hinf _ hdiff]

/-- For an infinite-order element `t : G`, `K[⟨t⟩]` has no zero divisors. -/
lemma zpowers_monoidAlgebra_noZeroDivisors {K G : Type*} [Field K] [Group G] {t : G}
    (hinf : ∀ m : ℤ, t ^ m = 1 → m = 0) :
    NoZeroDivisors (MonoidAlgebra K (Subgroup.zpowers t)) := by
  let eRing : MonoidAlgebra K (Subgroup.zpowers t) ≃+* MonoidAlgebra K (Multiplicative ℤ) :=
    MonoidAlgebra.mapDomainRingEquiv K (zpowersEquivInt hinf)
  have : NoZeroDivisors (MonoidAlgebra K (Multiplicative ℤ)) := inferInstance
  exact eRing.injective.noZeroDivisors eRing.toRingHom (map_zero _) (map_mul _)

/-- **Sharp Converse: Commensurated Cyclic Subgroups Yield Ore Sets.**
Over a field `K`, if `t : G` has infinite order and `H = ⟨t⟩` is commensurated in `G`, then the
nonzero elements `S = K[H] \ {0}` form a left Ore set in `K[G]` (`Nonempty (OreSet S)`). -/
theorem cyclic_commensurated_oreSet {K G : Type*} [Field K] [Group G]
    {t : G} (hinf : ∀ m : ℤ, t ^ m = 1 → m = 0)
    (hcomm : ∀ g : G, ∃ m n : ℤ, m ≠ 0 ∧ g * t ^ m * g⁻¹ = t ^ n) :
    let H := Subgroup.zpowers t
    letI : NoZeroDivisors (MonoidAlgebra K H) := zpowers_monoidAlgebra_noZeroDivisors hinf
    let S : Submonoid (MonoidAlgebra K G) :=
      { carrier := { x | ∃ f : MonoidAlgebra K H, f ≠ 0 ∧ subgroupEmbed K H f = x }
        mul_mem' := by
          rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
          exact ⟨f₁ * f₂, mul_ne_zero hf₁ hf₂, map_mul (subgroupEmbed K H) f₁ f₂⟩
        one_mem' := ⟨1, one_ne_zero, map_one _⟩ }
    Nonempty (OreLocalization.OreSet S) := by
  intro H
  have : NoZeroDivisors (MonoidAlgebra K H) := zpowers_monoidAlgebra_noZeroDivisors hinf
  intro S
  have hcancel : ∀ (r₁ r₂ : MonoidAlgebra K G) (s : S), r₁ * s = r₂ * s →
      ∃ s' : S, (s' : MonoidAlgebra K G) * r₁ = (s' : MonoidAlgebra K G) * r₂ := by
    intro r₁ r₂ s heq
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rcases s.2 with ⟨f, hf_ne, hf_eq⟩
    have hdiff : (r₁ - r₂) * subgroupEmbed K H f = 0 := by
      rw [sub_mul, hf_eq, heq, sub_self]
    have hzero : r₁ - r₂ = 0 := by
      apply MonoidAlgebra.coeff_injective
      ext g
      by_contra hne
      have hslice_ne : cosetSlice H g (r₁ - r₂) ≠ 0 := by
        intro h0
        have := congrArg (fun x : MonoidAlgebra K H => x.coeff 1) h0
        rw [cosetSlice_coeff, OneMemClass.coe_one, mul_one] at this
        exact hne this
      have hprod_zero : cosetSlice H g (r₁ - r₂) * f = 0 := by
        apply MonoidAlgebra.coeff_injective
        ext h₂
        rw [← cosetSlice_mul_coeff, hdiff]
        simp
      exact (mul_ne_zero hslice_ne hf_ne) hprod_zero
    exact sub_eq_zero.mp hzero
  have hnorm_sub : ∀ (m : ℤ) (_ : m ≠ 0) (f : MonoidAlgebra K H), f ≠ 0 →
      ∃ (u : MonoidAlgebra K H) (w : MonoidAlgebra K (Subgroup.zpowers (t ^ m))),
        w ≠ 0 ∧ u * f = MonoidAlgebra.mapDomainRingHom K
          (Subgroup.inclusion (show Subgroup.zpowers (t ^ m) ≤ H from
            Subgroup.zpowers_le.mpr ⟨m, rfl⟩)) w := by
    intro m hm f hf_ne
    let Hm := Subgroup.zpowers (t ^ m)
    have hHm : Hm ≤ H := Subgroup.zpowers_le.mpr ⟨m, rfl⟩
    let : CommGroup Hm :=
      { (inferInstance : Group Hm) with
        mul_comm := fun a b => by
          rcases a.2 with ⟨ka, ha⟩; rcases b.2 with ⟨kb, hb⟩
          ext; change (a : G) * (b : G) = (b : G) * (a : G)
          rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm] }
    let : CommGroup H :=
      { (inferInstance : Group H) with
        mul_comm := fun a b => by
          rcases a.2 with ⟨ka, ha⟩; rcases b.2 with ⟨kb, hb⟩
          ext; change (a : G) * (b : G) = (b : G) * (a : G)
          rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm] }
    let incl : MonoidAlgebra K Hm →+* MonoidAlgebra K H :=
      MonoidAlgebra.mapDomainRingHom K (Subgroup.inclusion hHm)
    let : Algebra (MonoidAlgebra K Hm) (MonoidAlgebra K H) := incl.toAlgebra
    have hincl_single : ∀ (a : Hm) (c : K),
        incl (single a c) = single (Subgroup.inclusion hHm a) c := by
      intro a c
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (Subgroup.inclusion hHm) (Finsupp.single a c) =
        Finsupp.single (Subgroup.inclusion hHm a) c
      exact Finsupp.mapDomain_single
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
    let ht_el : MonoidAlgebra K H := single (⟨t, ⟨1, zpow_one t⟩⟩ : H) (1 : K)
    let hti_el : MonoidAlgebra K H := single (⟨t⁻¹, ⟨-1, zpow_neg_one t⟩⟩ : H) (1 : K)
    have ht_int : IsIntegral (MonoidAlgebra K Hm) ht_el := by
      have htm : t ^ (m.natAbs : ℤ) ∈ Hm := by
        rcases Int.natAbs_eq m with hpos | hneg
        · exact ⟨1, by dsimp only; rw [zpow_one]; exact congrArg (t ^ ·) hpos⟩
        · exact ⟨-1, by
            dsimp only; rw [zpow_neg_one, ← zpow_neg]; exact congrArg (t ^ ·) (by omega)⟩
      refine ⟨Polynomial.X ^ m.natAbs - Polynomial.C (single ⟨t ^ (m.natAbs : ℤ), htm⟩ (1 : K)),
        Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hm_pos), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      dsimp [ht_el]
      rw [MonoidAlgebra.single_pow, one_pow]
      change single _ (1 : K) - incl (single _ (1 : K)) = 0
      rw [hincl_single]
      have : (⟨t, ⟨1, zpow_one t⟩⟩ : H) ^ m.natAbs =
          Subgroup.inclusion hHm ⟨t ^ (m.natAbs : ℤ), htm⟩ := by
        ext; change t ^ m.natAbs = t ^ (m.natAbs : ℤ); exact (zpow_natCast t m.natAbs).symm
      rw [this, sub_self]
    have hti_int : IsIntegral (MonoidAlgebra K Hm) hti_el := by
      have htm : (t⁻¹) ^ (m.natAbs : ℤ) ∈ Hm := by
        rcases Int.natAbs_eq m with hpos | hneg
        · exact ⟨-1, by
            dsimp only; rw [zpow_neg_one, inv_zpow]; exact congrArg (fun k => (t ^ k)⁻¹) hpos⟩
        · exact ⟨1, by dsimp only; rw [zpow_one, inv_zpow, ← zpow_neg]; exact congrArg (t ^ ·) hneg⟩
      refine ⟨Polynomial.X ^ m.natAbs - Polynomial.C (single ⟨(t⁻¹) ^ (m.natAbs : ℤ), htm⟩ (1 : K)),
        Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hm_pos), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      dsimp [hti_el]
      rw [MonoidAlgebra.single_pow, one_pow]
      change single _ (1 : K) - incl (single _ (1 : K)) = 0
      rw [hincl_single]
      have : (⟨t⁻¹, ⟨-1, zpow_neg_one t⟩⟩ : H) ^ m.natAbs =
          Subgroup.inclusion hHm ⟨(t⁻¹) ^ (m.natAbs : ℤ), htm⟩ := by
        ext; change (t⁻¹) ^ m.natAbs = (t⁻¹) ^ (m.natAbs : ℤ); exact (zpow_natCast _ _).symm
      rw [this, sub_self]
    have hint_pow : ∀ {z : MonoidAlgebra K H},
        IsIntegral (MonoidAlgebra K Hm) z → ∀ n : ℕ, IsIntegral (MonoidAlgebra K Hm) (z ^ n) := by
      intro z hz n
      induction n with
      | zero => simpa using isIntegral_one
      | succ n ih => rw [pow_succ]; exact IsIntegral.mul ih hz
    have hmem_int : ∀ x : MonoidAlgebra K H, IsIntegral (MonoidAlgebra K Hm) x := by
      intro x
      rcases x with ⟨fx⟩
      induction fx using Finsupp.induction_linear with
      | zero => exact isIntegral_zero
      | add a b iha ihb =>
        change IsIntegral (MonoidAlgebra K Hm) (MonoidAlgebra.ofCoeff a + MonoidAlgebra.ofCoeff b)
        exact IsIntegral.add iha ihb
      | single h c =>
        change IsIntegral (MonoidAlgebra K Hm) (single h c)
        have hscal : single h c = algebraMap (MonoidAlgebra K Hm) (MonoidAlgebra K H)
            (single 1 c) * single h (1 : K) := by
          change single h c = incl (single 1 c) * single h (1 : K)
          rw [hincl_single, map_one, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        rw [hscal]
        refine IsIntegral.mul isIntegral_algebraMap ?_
        rcases h.2 with ⟨k, hk⟩
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · have heq : single h (1 : K) = ht_el ^ n := by
            dsimp [ht_el]; rw [MonoidAlgebra.single_pow, one_pow]; congr 1; ext; simp [← hk]
          rw [heq]; exact hint_pow ht_int n
        · have heq : single h (1 : K) = hti_el ^ n := by
            dsimp [hti_el]; rw [MonoidAlgebra.single_pow, one_pow]
            congr 1; ext; simp [← hk, zpow_neg]
          rw [heq]; exact hint_pow hti_int n
    classical
    have hpoly : ∃ p : Polynomial (MonoidAlgebra K Hm), p ≠ 0 ∧ Polynomial.aeval f p = 0 := by
      rcases hmem_int f with ⟨p, hp_monic, hp_eval⟩
      exact ⟨p, hp_monic.ne_zero, hp_eval⟩
    let P : ℕ → Prop := fun d => ∃ p : Polynomial (MonoidAlgebra K Hm),
      p ≠ 0 ∧ p.natDegree = d ∧ Polynomial.aeval f p = 0
    have hP_ex : ∃ d, P d := by
      rcases hpoly with ⟨p, hp0, hpe⟩
      exact ⟨p.natDegree, p, hp0, rfl, hpe⟩
    let d := Nat.find hP_ex
    rcases Nat.find_spec hP_ex with ⟨p, hp_ne, hp_deg, hp_eval⟩
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc0
      let q := Polynomial.divX p
      have hpq : Polynomial.X * q = p := by
        have := Polynomial.X_mul_divX_add p
        rw [hc0, map_zero, add_zero] at this
        exact this
      have hq_ne : q ≠ 0 := by
        intro hq0; rw [hq0, mul_zero] at hpq; exact hp_ne hpq.symm
      have hq_eval : Polynomial.aeval f q = 0 := by
        have : f * Polynomial.aeval f q = 0 := by
          have := congrArg (Polynomial.aeval f) hpq
          simpa [map_mul, Polynomial.aeval_X, hp_eval] using this
        exact (mul_eq_zero.mp this).resolve_left hf_ne
      have hq_deg : q.natDegree < d := by
        have hdeg : p.natDegree = q.natDegree + 1 := by
          rw [← hpq, Polynomial.natDegree_X_mul hq_ne]
        omega
      exact Nat.find_min hP_ex hq_deg ⟨q, hq_ne, rfl, hq_eval⟩
    refine ⟨-Polynomial.aeval f (Polynomial.divX p), p.coeff 0, hc0, ?_⟩
    have hsplit := congrArg (Polynomial.aeval f) (Polynomial.X_mul_divX_add p)
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hp_eval] at hsplit
    have hcomm_f : Polynomial.aeval f (Polynomial.divX p) * f +
        algebraMap (MonoidAlgebra K Hm) (MonoidAlgebra K H) (p.coeff 0) = 0 := by
      rw [mul_comm]; exact hsplit
    calc
      -Polynomial.aeval f (Polynomial.divX p) * f
          = -(Polynomial.aeval f (Polynomial.divX p) * f) := neg_mul _ _
      _ = algebraMap (MonoidAlgebra K Hm) (MonoidAlgebra K H) (p.coeff 0) :=
            neg_eq_of_add_eq_zero_right hcomm_f
      _ = incl (p.coeff 0) := rfl
  have hore_single : ∀ (g : G) (f : MonoidAlgebra K H), f ≠ 0 →
      ∃ (r' : MonoidAlgebra K G) (s' : MonoidAlgebra K H),
        s' ≠ 0 ∧ subgroupEmbed K H s' * single g (1 : K) = r' * subgroupEmbed K H f := by
    intro g f hf_ne
    rcases hcomm g with ⟨m, n, hm_ne, hrel⟩
    rcases hnorm_sub m hm_ne f hf_ne with ⟨u, w, hw_ne, huw⟩
    have hconj_mem : ∀ x : Subgroup.zpowers (t ^ m), g * (x : G) * g⁻¹ ∈ H := by
      rintro ⟨_, k, rfl⟩
      have : g * (t ^ m) ^ k * g⁻¹ = (g * t ^ m * g⁻¹) ^ k := conj_zpow.symm
      rw [this, hrel]
      exact ⟨n * k, zpow_mul t n k⟩
    let ψ : Subgroup.zpowers (t ^ m) →* H :=
      { toFun := fun x => ⟨g * (x : G) * g⁻¹, hconj_mem x⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp [mul_assoc] }
    have hψ_inj : Function.Injective ψ := fun x y hxy =>
      Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
    let s' : MonoidAlgebra K H := MonoidAlgebra.mapDomainRingHom K ψ w
    have hs'_ne : s' ≠ 0 := by
      intro h0
      apply hw_ne
      apply MonoidAlgebra.coeff_injective
      ext x
      have := congrArg (fun z : MonoidAlgebra K H => z.coeff (ψ x)) h0
      change (Finsupp.mapDomain (ψ : Subgroup.zpowers (t ^ m) → H) w.coeff) (ψ x) = 0 at this
      exact (Finsupp.mapDomain_apply_of_injective hψ_inj w.coeff x).symm.trans this
    have hψ_single : ∀ (a : Subgroup.zpowers (t ^ m)) (c : K),
        MonoidAlgebra.mapDomainRingHom K ψ (single a c) = single (ψ a) c := by
      intro a c
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain ψ (Finsupp.single a c) = Finsupp.single (ψ a) c
      exact Finsupp.mapDomain_single
    have hincl_single : ∀ (a : Subgroup.zpowers (t ^ m)) (c : K),
        MonoidAlgebra.mapDomainRingHom K
          (Subgroup.inclusion (show Subgroup.zpowers (t ^ m) ≤ H from
            Subgroup.zpowers_le.mpr ⟨m, rfl⟩)) (single a c) =
        single (Subgroup.inclusion (show Subgroup.zpowers (t ^ m) ≤ H from
            Subgroup.zpowers_le.mpr ⟨m, rfl⟩) a) c := by
      intro a c
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain _ (Finsupp.single a c) = Finsupp.single _ c
      exact Finsupp.mapDomain_single
    have hsub_single : ∀ (a : H) (c : K), subgroupEmbed K H (single a c) = single (a : G) c := by
      intro a c
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain H.subtype (Finsupp.single a c) = Finsupp.single (a : G) c
      exact Finsupp.mapDomain_single
    refine ⟨single g (1 : K) * subgroupEmbed K H u, s', hs'_ne, ?_⟩
    rw [mul_assoc, ← map_mul, huw]
    have hpull : ∀ w₀ : MonoidAlgebra K (Subgroup.zpowers (t ^ m)),
        subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K ψ w₀) * single g (1 : K) =
        single g (1 : K) * subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K
          (Subgroup.inclusion (show Subgroup.zpowers (t ^ m) ≤ H from
            Subgroup.zpowers_le.mpr ⟨m, rfl⟩)) w₀) := by
      intro w₀
      rcases w₀ with ⟨fw⟩
      induction fw using Finsupp.induction_linear with
      | zero =>
        change subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K ψ 0) * single g (1 : K) =
          single g (1 : K) * subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K _ 0)
        simp
      | add a b iha ihb =>
        change subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K ψ
            (MonoidAlgebra.ofCoeff a + MonoidAlgebra.ofCoeff b)) * single g (1 : K) =
          single g (1 : K) * subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K _
            (MonoidAlgebra.ofCoeff a + MonoidAlgebra.ofCoeff b))
        simp only [map_add, add_mul, mul_add]
        rw [iha, ihb]
      | single x c =>
        change subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K ψ (single x c)) *
            single g (1 : K) =
          single g (1 : K) * subgroupEmbed K H (MonoidAlgebra.mapDomainRingHom K _ (single x c))
        rw [hψ_single, hincl_single, hsub_single, hsub_single, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, one_mul, mul_one]
        congr 1
        change g * (x : G) * g⁻¹ * g = g * (x : G)
        group
    exact hpull w
  have hore_all : ∀ (r : MonoidAlgebra K G) (s : S),
      ∃ (r' : MonoidAlgebra K G) (s' : S),
        (s' : MonoidAlgebra K G) * r = r' * (s : MonoidAlgebra K G) := by
    intro r s
    rcases s.2 with ⟨f, hf_ne, hf_eq⟩
    rw [← hf_eq]
    rcases r with ⟨fr⟩
    induction fr using Finsupp.induction_linear with
    | zero => exact ⟨0, 1, by simp⟩
    | add a b iha ihb =>
      rcases iha with ⟨r₁', ⟨_, f₁, hf₁_ne, rfl⟩, h₁⟩
      rcases ihb with ⟨r₂', ⟨_, f₂, hf₂_ne, rfl⟩, h₂⟩
      change subgroupEmbed K H f₁ * MonoidAlgebra.ofCoeff a = r₁' * subgroupEmbed K H f at h₁
      change subgroupEmbed K H f₂ * MonoidAlgebra.ofCoeff b = r₂' * subgroupEmbed K H f at h₂
      refine ⟨subgroupEmbed K H f₂ * r₁' + subgroupEmbed K H f₁ * r₂',
        ⟨subgroupEmbed K H (f₁ * f₂), f₁ * f₂, mul_ne_zero hf₁_ne hf₂_ne, rfl⟩, ?_⟩
      change subgroupEmbed K H (f₁ * f₂) * (MonoidAlgebra.ofCoeff a + MonoidAlgebra.ofCoeff b) = _
      simp only [map_mul, mul_add, add_mul]
      have hcomm12 : subgroupEmbed K H f₁ * subgroupEmbed K H f₂ =
          subgroupEmbed K H f₂ * subgroupEmbed K H f₁ := by
        have hmul_comm_H : f₁ * f₂ = f₂ * f₁ := by
          let : CommGroup H :=
            { (inferInstance : Group H) with
              mul_comm := fun x y => by
                rcases x.2 with ⟨kx, hx⟩; rcases y.2 with ⟨ky, hy⟩
                ext; change (x : G) * (y : G) = (y : G) * (x : G)
                rw [← hx, ← hy, ← zpow_add, ← zpow_add, add_comm] }
          exact mul_comm f₁ f₂
        rw [← map_mul, ← map_mul, hmul_comm_H]
      rw [hcomm12, mul_assoc (subgroupEmbed K H f₂), h₁, ← hcomm12,
        mul_assoc (subgroupEmbed K H f₁), h₂, mul_assoc, mul_assoc]
    | single g c =>
      rcases hore_single g f hf_ne with ⟨r', s', hs'_ne, hsg⟩
      refine ⟨c • r', ⟨subgroupEmbed K H s', s', hs'_ne, rfl⟩, ?_⟩
      change subgroupEmbed K H s' * single g c = _
      have hsc : single g c = c • single g (1 : K) := by
        apply MonoidAlgebra.coeff_injective
        ext x
        simp [MonoidAlgebra.coeff_single]
      rw [hsc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hsg]
  exact OreLocalization.nonempty_oreSet_iff.mpr ⟨hcancel, hore_all⟩

/-- **Torsion-Abelianization Collapse of Commensurated Cyclic Subgroups.**
If `G` is finitely generated with torsion abelianization and `t : G` has infinite order with
`⟨t⟩` commensurated in `G`, then there exists `M > 0` such that `⟨t^M⟩` is a nontrivial normal
infinite cyclic subgroup of `G`. -/
theorem commensurated_cyclic_normal_of_fg_torsion_ab {G : Type*} [Group G] [Group.FG G]
    (htors : ∀ x : Abelianization G, ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    {t : G} (hinf : ∀ m : ℤ, t ^ m = 1 → m = 0)
    (hcomm : ∀ g : G, ∃ m n : ℤ, m ≠ 0 ∧ g * t ^ m * g⁻¹ = t ^ n) :
    ∃ M : ℕ, 0 < M ∧ (Subgroup.zpowers (t ^ (M : ℤ))).Normal := by
  have hwell : ∀ (g : G) (m₁ n₁ m₂ n₂ : ℤ), m₁ ≠ 0 → m₂ ≠ 0 →
      g * t ^ m₁ * g⁻¹ = t ^ n₁ → g * t ^ m₂ * g⁻¹ = t ^ n₂ →
      (n₁ : ℚ) / (m₁ : ℚ) = (n₂ : ℚ) / (m₂ : ℚ) := by
    intro g m₁ n₁ m₂ n₂ hm₁ hm₂ h1 h2
    have hpow : t ^ (n₁ * m₂) = t ^ (n₂ * m₁) := by
      calc
        t ^ (n₁ * m₂) = (t ^ n₁) ^ m₂ := zpow_mul t n₁ m₂
        _ = (g * t ^ m₁ * g⁻¹) ^ m₂ := by rw [h1]
        _ = g * (t ^ m₁) ^ m₂ * g⁻¹ := conj_zpow
        _ = g * (t ^ m₂) ^ m₁ * g⁻¹ := by rw [← zpow_mul, ← zpow_mul, mul_comm m₁ m₂]
        _ = (g * t ^ m₂ * g⁻¹) ^ m₁ := conj_zpow.symm
        _ = (t ^ n₂) ^ m₁ := by rw [h2]
        _ = t ^ (n₂ * m₁) := (zpow_mul t n₂ m₁).symm
    have heq : n₁ * m₂ = n₂ * m₁ := by
      have hdiff : t ^ (n₁ * m₂ - n₂ * m₁) = 1 := by
        rw [zpow_sub, hpow, mul_inv_cancel]
      linarith [hinf _ hdiff]
    have hm1q : (m₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₁
    have hm2q : (m₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₂
    rw [div_eq_div_iff hm1q hm2q]
    exact_mod_cast heq
  have hn_ne : ∀ (g : G) (m n : ℤ), m ≠ 0 → g * t ^ m * g⁻¹ = t ^ n → n ≠ 0 := by
    intro g m n hm hrel hn0
    rw [hn0, zpow_zero] at hrel
    have : t ^ m = 1 := by
      calc
        t ^ m = g⁻¹ * (g * t ^ m * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hrel]
        _ = 1 := by group
    exact hm (hinf m this)
  let Δfun : G → ℚˣ := fun g =>
    let m := Classical.choose (hcomm g)
    let n := Classical.choose (Classical.choose_spec (hcomm g))
    have hsp := Classical.choose_spec (Classical.choose_spec (hcomm g))
    Units.mk0 ((n : ℚ) / (m : ℚ))
      (div_ne_zero (Int.cast_ne_zero.mpr (hn_ne g m n hsp.1 hsp.2)) (Int.cast_ne_zero.mpr hsp.1))
  have hΔ_eq : ∀ (g : G) (m n : ℤ), m ≠ 0 → g * t ^ m * g⁻¹ = t ^ n →
      (Δfun g : ℚ) = (n : ℚ) / (m : ℚ) := by
    intro g m n hm hrel
    dsimp [Δfun]
    have hsp := Classical.choose_spec (Classical.choose_spec (hcomm g))
    exact hwell g _ _ m n hsp.1 hm hsp.2 hrel
  let Δ : G →* ℚˣ :=
    { toFun := Δfun
      map_one' := by
        ext
        rw [hΔ_eq 1 1 1 one_ne_zero (by simp)]
        simp
      map_mul' := fun g₁ g₂ => by
        ext
        rcases hcomm g₁ with ⟨m₁, n₁, hm₁, h1⟩
        rcases hcomm g₂ with ⟨m₂, n₂, hm₂, h2⟩
        have h12 : (g₁ * g₂) * t ^ (m₂ * m₁) * (g₁ * g₂)⁻¹ = t ^ (n₂ * n₁) := by
          calc
            (g₁ * g₂) * t ^ (m₂ * m₁) * (g₁ * g₂)⁻¹
                = g₁ * (g₂ * (t ^ m₂) ^ m₁ * g₂⁻¹) * g₁⁻¹ := by rw [zpow_mul]; group
            _ = g₁ * (g₂ * t ^ m₂ * g₂⁻¹) ^ m₁ * g₁⁻¹ := by rw [conj_zpow]
            _ = g₁ * (t ^ n₂) ^ m₁ * g₁⁻¹ := by rw [h2]
            _ = g₁ * (t ^ m₁) ^ n₂ * g₁⁻¹ := by rw [← zpow_mul, ← zpow_mul, mul_comm n₂ m₁]
            _ = (g₁ * t ^ m₁ * g₁⁻¹) ^ n₂ := conj_zpow.symm
            _ = (t ^ n₁) ^ n₂ := by rw [h1]
            _ = t ^ (n₂ * n₁) := by rw [← zpow_mul, mul_comm n₁ n₂]
        rw [Units.val_mul, hΔ_eq (g₁ * g₂) (m₂ * m₁) (n₂ * n₁) (mul_ne_zero hm₂ hm₁) h12,
          hΔ_eq g₁ m₁ n₁ hm₁ h1, hΔ_eq g₂ m₂ n₂ hm₂ h2]
        push_cast
        ring }
  have hΔ_pm : ∀ g : G, (Δ g : ℚ) = 1 ∨ (Δ g : ℚ) = -1 := by
    intro g
    let Δ_ab : Abelianization G →* ℚˣ := Abelianization.lift Δ
    rcases htors (Abelianization.of g) with ⟨k, hk_pos, hk_eq⟩
    have hpow : (Δ g) ^ k = 1 := by
      have : Δ_ab ((Abelianization.of g) ^ k) = 1 := by rw [hk_eq, map_one]
      simpa [Δ_ab, map_pow, Abelianization.lift_of] using this
    have hq : ((Δ g : ℚ)) ^ k = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
    have habs : |(Δ g : ℚ)| ^ k = 1 := by rw [← abs_pow, hq, abs_one]
    have habs1 : |(Δ g : ℚ)| = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : |(Δ g : ℚ)| ^ k < 1 := pow_lt_one₀ (abs_nonneg _) hlt (Nat.ne_of_gt hk_pos)
        linarith
      · have hgt1 : 1 < |(Δ g : ℚ)| ^ k := one_lt_pow₀ hgt (Nat.ne_of_gt hk_pos)
        linarith
    exact eq_or_eq_neg_of_abs_eq habs1
  have hgen_pm : ∀ g : G, ∃ m : ℕ, 0 < m ∧
      (g * t ^ (m : ℤ) * g⁻¹ = t ^ (m : ℤ) ∨ g * t ^ (m : ℤ) * g⁻¹ = t ^ (-(m : ℤ))) := by
    intro g
    rcases hcomm g with ⟨m, n, hm, hrel⟩
    have hq : (Δ g : ℚ) = (n : ℚ) / (m : ℚ) := hΔ_eq g m n hm hrel
    have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rcases hΔ_pm g with h1 | hm1
    · rw [h1] at hq
      have hnm : n = m := by
        have : (n : ℚ) = (m : ℚ) := (div_eq_iff hm_ne).mp hq.symm |>.trans (one_mul _)
        exact_mod_cast this
      rw [hnm] at hrel
      refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, Or.inl ?_⟩
      rcases Int.natAbs_eq m with hpos | hneg
      · rw [← hpos]; exact hrel
      · have hinv : g * t ^ (-m) * g⁻¹ = t ^ (-m) := by
          rw [zpow_neg, ← conj_inv, hrel]
        have : (m.natAbs : ℤ) = -m := by omega
        rw [this]; exact hinv
    · rw [hm1] at hq
      have hnm : n = -m := by
        have : (n : ℚ) = -(m : ℚ) := by
          have := (div_eq_iff hm_ne).mp hq.symm
          linarith
        exact_mod_cast this
      rw [hnm] at hrel
      refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, Or.inr ?_⟩
      rcases Int.natAbs_eq m with hpos | hneg
      · rw [← hpos]; exact hrel
      · have hinv : g * t ^ (-m) * g⁻¹ = t ^ m := by
          rw [zpow_neg, ← conj_inv, hrel, zpow_neg, inv_inv]
        have : (m.natAbs : ℤ) = -m := by omega
        rw [this, neg_neg]; exact hinv
  classical
  obtain ⟨S, hS⟩ := (inferInstance : Group.FG G).out
  let Ssym : Finset G := S ∪ S.image (·⁻¹)
  choose m_of hm_pos hm_rel using hgen_pm
  let M : ℕ := ∏ g ∈ Ssym, m_of g
  have hM_pos : 0 < M :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun g _ => Nat.ne_of_gt (hm_pos g))
  have hM_sym : ∀ g ∈ Ssym,
      g * t ^ (M : ℤ) * g⁻¹ = t ^ (M : ℤ) ∨ g * t ^ (M : ℤ) * g⁻¹ = t ^ (-(M : ℤ)) := by
    intro g hg
    have hdvd : m_of g ∣ M := Finset.dvd_prod_of_mem m_of hg
    rcases hdvd with ⟨k, hk⟩
    have hMz : (M : ℤ) = (m_of g : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rcases hm_rel g with hpos | hneg
    · left
      rw [hMz, zpow_mul, ← conj_zpow, hpos]
    · right
      rw [hMz, ← neg_mul, zpow_mul, zpow_mul, ← conj_zpow, hneg]
  let N : Subgroup G :=
    { carrier := { g : G | ∀ x ∈ Subgroup.zpowers (t ^ (M : ℤ)),
        g * x * g⁻¹ ∈ Subgroup.zpowers (t ^ (M : ℤ)) ∧
        g⁻¹ * x * g ∈ Subgroup.zpowers (t ^ (M : ℤ)) }
      one_mem' := fun x hx => ⟨by simpa using hx, by simpa using hx⟩
      mul_mem' := fun {a b} ha hb x hx => by
        refine ⟨?_, ?_⟩
        · have : (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
          rw [this]; exact (ha _ (hb x hx).1).1
        · have : (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by group
          rw [this]; exact (hb _ (ha x hx).2).2
      inv_mem' := fun {a} ha x hx => by simpa [inv_inv] using And.symm (ha x hx) }
  have hS_sub : (S : Set G) ⊆ N := by
    intro g hg
    have hg1 : g ∈ Ssym := Finset.mem_union_left _ hg
    have hg2 : g⁻¹ ∈ Ssym := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
    rintro _ ⟨k, rfl⟩
    constructor
    · rw [← conj_zpow]
      rcases hM_sym g hg1 with h1 | h2
      · exact ⟨k, by rw [h1]⟩
      · exact ⟨-k, by rw [h2, zpow_neg, inv_zpow, ← zpow_neg]⟩
    · have : g⁻¹ * (t ^ (M : ℤ)) ^ k * g = (g⁻¹ * t ^ (M : ℤ) * (g⁻¹)⁻¹) ^ k := by
        rw [conj_zpow, inv_inv]
      rw [this]
      rcases hM_sym g⁻¹ hg2 with h1 | h2
      · exact ⟨k, by rw [inv_inv] at h1; rw [inv_inv, h1]⟩
      · exact ⟨-k, by rw [inv_inv] at h2; rw [inv_inv, h2, zpow_neg, inv_zpow, ← zpow_neg]⟩
  have hN_top : N = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hgS : g ∈ Subsemigroup.closure (S : Set G) := by rw [hS]; trivial
    exact Subsemigroup.closure_induction (p := fun x _ => x ∈ N)
      (fun x hx => hS_sub hx) (fun x y _ _ hx hy => N.mul_mem hx hy) hgS
  refine ⟨M, hM_pos, ⟨fun x hx g => ?_⟩⟩
  have hgN : g ∈ N := by rw [hN_top]; trivial
  exact (hgN x hx).1

end Units
