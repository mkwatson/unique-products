/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.Commensuration
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Non-Ore Core Barrier and the No-`ℤ²` Inversion Obstruction

Even without assuming an Ore localization (for example, inside Linnell's division ring),
clearing conjugation debt on a nonzero two-sided ideal forces a nonzero two-sided ideal inside
the principal left ideal `R[G] · C`:

* `Units.coset_separation_core_barrier`: if the commensurator of `H ≤ G` lies in an
  infinite-index subgroup `M`, no non-unit `C ∈ R[H]` can contain a nonzero two-sided ideal of
  `R[G]` inside `R[G] · C`.
* `Units.no_conj_inv_of_no_Z2`: in a torsion-free group with no `ℤ × ℤ` subgroup, no
  non-identity element is conjugate to its own inverse, ruling out the dihedral and Klein-bottle
  local atoms of both known integral unit constructions.
-/

@[expose] public section

namespace Units

open MonoidAlgebra

/-- **Coset-Separation Core Barrier (Non-Ore Cyclic Denominator Obstruction).**
Let `R` be a commutative ring, `G` a group, and `H ≤ G` a subgroup whose commensurator lies
inside an infinite-index subgroup `M ≤ G` (`Infinite (G ⧸ M)`). If `C ∈ R[H]` and `J` is a
nonzero two-sided ideal of `R[G]` contained in the principal left ideal `R[G] · C`, then there
exist `r₀ ∈ R[H]` and `c ∈ R \ {0}` with `r₀ * C = c · 1` in `R[H]`. -/
theorem coset_separation_core_barrier {R G : Type*} [CommRing R] [Group G]
    (H M : Subgroup G) [Infinite (G ⧸ M)]
    (hcomm : ∀ x : G, (∃ h ∈ H, h ≠ 1 ∧ x * h * x⁻¹ ∈ H) → x ∈ M)
    {C : MonoidAlgebra R H}
    {J : TwoSidedIdeal (MonoidAlgebra R G)} (hJ : J ≠ ⊥)
    (hle : ∀ y ∈ J, ∃ r : MonoidAlgebra R G, r * subgroupEmbed R H C = y) :
    ∃ (r₀ : MonoidAlgebra R H) (c : R), c ≠ 0 ∧ r₀ * C = single 1 c := by
  classical
  have hx_ex : ∃ x : MonoidAlgebra R G, x ∈ J ∧ x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hJ
    ext y
    constructor
    · intro hy; simp [hall y hy]
    · intro hy; simp only [TwoSidedIdeal.mem_bot] at hy; rw [hy]; exact J.zero_mem
  rcases hx_ex with ⟨x, hxJ, hx_ne⟩
  let F : Finset G :=
    ((x.coeff.support ×ˢ x.coeff.support).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1⁻¹ * p.2)
  have hcoset : ∀ f : G, f ∈ F → ∃ q : G ⧸ M, ∀ g : G, g⁻¹ * f * g ∈ H → (g : G ⧸ M) = q := by
    intro f hf
    by_cases hex : ∃ g₀ : G, g₀⁻¹ * f * g₀ ∈ H
    · rcases hex with ⟨g₀, hg₀⟩
      refine ⟨(g₀ : G ⧸ M), fun g hg => ?_⟩
      have hf_ne : f ≠ 1 := by
        rcases Finset.mem_image.mp hf with ⟨⟨u, v⟩, huv, rfl⟩
        have hne : u ≠ v := (Finset.mem_filter.mp huv).2
        intro h1
        exact hne (by rw [← mul_one u, ← h1, _root_.mul_inv_cancel_left])
      have h_in_M : g₀⁻¹ * g ∈ M := by
        apply hcomm
        refine ⟨g⁻¹ * f * g, hg, ?_, ?_⟩
        · intro h1
          apply hf_ne
          calc
            f = g * (g⁻¹ * f * g) * g⁻¹ := by group
            _ = g * 1 * g⁻¹ := by rw [h1]
            _ = 1 := by group
        · have : (g₀⁻¹ * g) * (g⁻¹ * f * g) * (g₀⁻¹ * g)⁻¹ = g₀⁻¹ * f * g₀ := by group
          rw [this]; exact hg₀
      exact (QuotientGroup.eq.mpr h_in_M).symm
    · push Not at hex
      exact ⟨((1 : G) : G ⧸ M), fun g hg => absurd hg (hex g)⟩
  choose q_of hq_of using hcoset
  let bad : Finset (G ⧸ M) := F.attach.image fun f => q_of f.1 f.2
  rcases Infinite.exists_notMem_finset bad with ⟨q₀, hq₀⟩
  rcases QuotientGroup.mk_surjective q₀ with ⟨g, hgq⟩
  have hg_avoid : ∀ u ∈ x.coeff.support, ∀ v ∈ x.coeff.support, u ≠ v →
      (u * g)⁻¹ * (v * g) ∉ H := by
    intro u hu v hv huv hmem
    have hf : u⁻¹ * v ∈ F := Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩
    have hconj : g⁻¹ * (u⁻¹ * v) * g ∈ H := by
      have : g⁻¹ * (u⁻¹ * v) * g = (u * g)⁻¹ * (v * g) := by group
      rw [this]; exact hmem
    have hq_eq : (g : G ⧸ M) = q_of (u⁻¹ * v) hf := hq_of (u⁻¹ * v) hf g hconj
    apply hq₀
    rw [← hgq, hq_eq]
    exact Finset.mem_image.mpr ⟨⟨u⁻¹ * v, hf⟩, Finset.mem_attach _ _, rfl⟩
  have hxg : x * single g (1 : R) ∈ J := J.mul_mem_right _ _ hxJ
  rcases hle _ hxg with ⟨r, hr⟩
  have hx_supp_ne : x.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h0 => hx_ne (MonoidAlgebra.coeff_injective h0))
  rcases hx_supp_ne with ⟨u₀, hu₀⟩
  have hu₀_ne : x.coeff u₀ ≠ 0 := Finsupp.mem_support_iff.mp hu₀
  refine ⟨cosetSlice H (u₀ * g) r, x.coeff u₀, hu₀_ne, ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext h₂
  have hcoeff := congrArg (fun z : MonoidAlgebra R G => z.coeff (u₀ * g * (h₂ : G))) hr
  rw [cosetSlice_mul_coeff, MonoidAlgebra.coeff_mul_single_apply, mul_one] at hcoeff
  rw [hcoeff, MonoidAlgebra.coeff_single]
  by_cases hh₂ : h₂ = 1
  · subst hh₂
    simp only [OneMemClass.coe_one, mul_one, _root_.mul_inv_cancel_right, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hh₂]
    by_contra hne0
    have hmem : u₀ * g * (h₂ : G) * g⁻¹ ∈ x.coeff.support := Finsupp.mem_support_iff.mpr hne0
    have hne_u : u₀ ≠ u₀ * g * (h₂ : G) * g⁻¹ := by
      intro heq
      have h1 : (h₂ : G) = 1 := by
        have : u₀ * g * (h₂ : G) = u₀ * g := by
          calc
            u₀ * g * (h₂ : G) = (u₀ * g * (h₂ : G) * g⁻¹) * g := by group
            _ = u₀ * g := by rw [← heq]
        exact mul_left_cancel (a := u₀ * g) (by simpa using this)
      exact hh₂ (Subtype.ext h1)
    have hmemH : (u₀ * g)⁻¹ * (u₀ * g * (h₂ : G) * g⁻¹ * g) ∈ H := by
      have : (u₀ * g)⁻¹ * (u₀ * g * (h₂ : G) * g⁻¹ * g) = (h₂ : G) := by group
      rw [this]; exact h₂.2
    exact hg_avoid u₀ hu₀ _ hmem hne_u hmemH

private lemma eq_one_of_pow_eq_one_of_torsionFree {G : Type*} [Group G] [IsMulTorsionFree G]
    {a : G} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 :=
  (pow_eq_one_iff_left hn).mp h

private lemma eq_one_of_zpow_eq_one_of_torsionFree {G : Type*} [Group G] [IsMulTorsionFree G]
    {a : G} {m : ℤ} (hm : m ≠ 0) (h : a ^ m = 1) : a = 1 := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · have hn : n ≠ 0 := fun h0 => hm (by simp [h0])
    exact eq_one_of_pow_eq_one_of_torsionFree hn (by simpa using h)
  · have hn : n ≠ 0 := fun h0 => hm (by simp [h0])
    have hinv : a ^ n = 1 := by
      have : (a ^ n)⁻¹ = 1 := by simpa [zpow_neg] using h
      exact inv_eq_one.mp this
    exact eq_one_of_pow_eq_one_of_torsionFree hn hinv

/-- **No-`ℤ²` Inversion Obstruction.**
In any torsion-free group `G` admitting no injective homomorphism `ℤ × ℤ ↪ G`, no non-identity
element is conjugate to its own inverse (`h * w * h⁻¹ = w⁻¹ → w = 1`). -/
theorem no_conj_inv_of_no_Z2 {G : Type*} [Group G] [IsMulTorsionFree G]
    (hnoZ2 : ∀ φ : Multiplicative (ℤ × ℤ) →* G, ¬ Function.Injective φ)
    {h w : G} (hconj : h * w * h⁻¹ = w⁻¹) : w = 1 := by
  by_contra hw
  have hh_ne : h ≠ 1 := by
    intro h1
    rw [h1, one_mul, inv_one, mul_one] at hconj
    have hw2 : w ^ 2 = 1 := by
      calc
        w ^ 2 = w * w := sq w
        _ = w * w⁻¹ := by conv_rhs => rw [← hconj]
        _ = 1 := mul_inv_cancel w
    exact hw (eq_one_of_pow_eq_one_of_torsionFree (by norm_num) hw2)
  have hcomm : h ^ 2 * w = w * h ^ 2 := by
    have h2 : h ^ 2 * w * (h ^ 2)⁻¹ = w := by
      calc
        h ^ 2 * w * (h ^ 2)⁻¹ = h * (h * w * h⁻¹) * h⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = h * w⁻¹ * h⁻¹ := by rw [hconj]
        _ = (h * w * h⁻¹)⁻¹ := conj_inv.symm
        _ = w := by rw [hconj, inv_inv]
    calc
      h ^ 2 * w = h ^ 2 * w * (h ^ 2)⁻¹ * h ^ 2 := by group
      _ = w * h ^ 2 := by rw [h2]
  let φ : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun p => w ^ (Multiplicative.toAdd p).1 * (h ^ 2) ^ (Multiplicative.toAdd p).2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        have hcz : (h ^ 2) ^ (Multiplicative.toAdd p).2 * w ^ (Multiplicative.toAdd q).1 =
            w ^ (Multiplicative.toAdd q).1 * (h ^ 2) ^ (Multiplicative.toAdd p).2 :=
          (Commute.zpow_zpow hcomm _ _).eq
        calc
          w ^ (Multiplicative.toAdd p).1 * w ^ (Multiplicative.toAdd q).1 *
              ((h ^ 2) ^ (Multiplicative.toAdd p).2 * (h ^ 2) ^ (Multiplicative.toAdd q).2)
              = w ^ (Multiplicative.toAdd p).1 *
                (w ^ (Multiplicative.toAdd q).1 * (h ^ 2) ^ (Multiplicative.toAdd p).2) *
                (h ^ 2) ^ (Multiplicative.toAdd q).2 := by group
          _ = w ^ (Multiplicative.toAdd p).1 *
                ((h ^ 2) ^ (Multiplicative.toAdd p).2 * w ^ (Multiplicative.toAdd q).1) *
                (h ^ 2) ^ (Multiplicative.toAdd q).2 := by rw [hcz]
          _ = w ^ (Multiplicative.toAdd p).1 * (h ^ 2) ^ (Multiplicative.toAdd p).2 *
                (w ^ (Multiplicative.toAdd q).1 * (h ^ 2) ^ (Multiplicative.toAdd q).2) := by
              group }
  apply hnoZ2 φ
  rw [injective_iff_map_eq_one]
  intro p hp
  have heq : w ^ (Multiplicative.toAdd p).1 = (h ^ 2) ^ (-(Multiplicative.toAdd p).2) := by
    have : w ^ (Multiplicative.toAdd p).1 * (h ^ 2) ^ (Multiplicative.toAdd p).2 = 1 := hp
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  have hneg : w ^ (-(Multiplicative.toAdd p).1) = w ^ (Multiplicative.toAdd p).1 := by
    calc
      w ^ (-(Multiplicative.toAdd p).1)
          = (w⁻¹) ^ (Multiplicative.toAdd p).1 := by rw [inv_zpow, zpow_neg]
      _ = (h * w * h⁻¹) ^ (Multiplicative.toAdd p).1 := by rw [hconj]
      _ = h * w ^ (Multiplicative.toAdd p).1 * h⁻¹ := conj_zpow
      _ = h * (h ^ 2) ^ (-(Multiplicative.toAdd p).2) * h⁻¹ := by rw [heq]
      _ = (h * h ^ 2 * h⁻¹) ^ (-(Multiplicative.toAdd p).2) := conj_zpow.symm
      _ = (h ^ 2) ^ (-(Multiplicative.toAdd p).2) := by
            have : h * h ^ 2 * h⁻¹ = h ^ 2 := by rw [sq]; group
            rw [this]
      _ = w ^ (Multiplicative.toAdd p).1 := heq.symm
  have h2a : w ^ (2 * (Multiplicative.toAdd p).1) = 1 := by
    rw [two_mul, zpow_add]
    have hstep : w ^ (Multiplicative.toAdd p).1 * w ^ (Multiplicative.toAdd p).1 =
        w ^ (Multiplicative.toAdd p).1 * w ^ (-(Multiplicative.toAdd p).1) :=
      congrArg (w ^ (Multiplicative.toAdd p).1 * ·) hneg.symm
    rw [hstep, ← zpow_add, add_neg_cancel, zpow_zero]
  have ha0 : (Multiplicative.toAdd p).1 = 0 := by
    by_contra hne
    exact hw (eq_one_of_zpow_eq_one_of_torsionFree (mul_ne_zero (by norm_num) hne) h2a)
  have hb0 : (Multiplicative.toAdd p).2 = 0 := by
    rw [ha0, zpow_zero] at heq
    have h2b : h ^ (2 * -(Multiplicative.toAdd p).2) = 1 := by
      rw [zpow_mul]
      simpa [zpow_ofNat] using heq.symm
    by_contra hne
    exact hh_ne (eq_one_of_zpow_eq_one_of_torsionFree (by omega) h2b)
  apply Multiplicative.toAdd.injective
  ext <;> simp [ha0, hb0]

end Units
