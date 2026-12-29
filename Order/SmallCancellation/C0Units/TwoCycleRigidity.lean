/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.C0Units.Statement
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic

/-!
# Two-Cycle Block-Polynomial Rigidity Past the Girth Threshold

This module proves Headline 4 (`twoCycleBlock_polynomialRigidity_no_unit_or_zd`): over any
integral domain `R` and any group `G` carrying a separated period-`m` (`m ≥ 3`) two-cycle
block system `(x, y, u, p, q)` with positive block degrees, corner gluing
`x (i + 1) * y (j + 1) = x i * u ^ (p i + q j) * y j`, degree-1 anchors `p i₀ = q j₀ = 1`,
and at least two indices of degree `≥ 2` on each side, no nonzero `α, β ∈ R[G]` supported in
any translate `(g A, B h)` satisfy `α * β = 0` or `|(α * β).supp| = 1` with
`2 ≤ |α.supp| ∨ 2 ≤ |β.supp|`.
-/

@[expose] public section

namespace C0Units2.TwoCycleRigidity

open C0Units2 Finset MonoidAlgebra

/-! ### Section 1: Translation invariance -/

private lemma support_card_single_mul {R G : Type*} [Ring R] [Group G]
    (g : G) (α : MonoidAlgebra R G) :
    (MonoidAlgebra.single g (1 : R) * α).coeff.support.card = α.coeff.support.card := by
  classical
  refine Finset.card_bij (fun z _ ↦ g⁻¹ * z) ?_ ?_ ?_
  · intro z hz
    rw [Finsupp.mem_support_iff] at hz ⊢
    rwa [MonoidAlgebra.coeff_single_mul_apply, one_mul] at hz
  · intro z₁ _ z₂ _ h; exact mul_left_cancel h
  · intro w hw
    refine ⟨g * w, ?_, inv_mul_cancel_left g w⟩
    rw [Finsupp.mem_support_iff] at hw ⊢
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel_left]
    exact hw

private lemma support_card_mul_single {R G : Type*} [Ring R] [Group G]
    (h : G) (β : MonoidAlgebra R G) :
    (β * MonoidAlgebra.single h (1 : R)).coeff.support.card = β.coeff.support.card := by
  classical
  refine Finset.card_bij (fun z _ ↦ z * h⁻¹) ?_ ?_ ?_
  · intro z hz
    rw [Finsupp.mem_support_iff] at hz ⊢
    rwa [MonoidAlgebra.coeff_mul_single_apply, mul_one] at hz
  · intro z₁ _ z₂ _ heq; exact mul_right_cancel heq
  · intro w hw
    refine ⟨w * h, ?_, mul_inv_cancel_right w h⟩
    rw [Finsupp.mem_support_iff] at hw ⊢
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, mul_inv_cancel_right]
    exact hw

/-! ### Section 2: Block coordinates and convolution formulas -/

section BlockSystem

variable {R G : Type*} [CommRing R] [IsDomain R] [Group G]
variable {m : ℕ} (hm : 3 ≤ m) (u : G)
variable (x y : ZMod m → G) (p q : ZMod m → ℕ)

private lemma zmod_add_one_ne_self (hm : 3 ≤ m) (i : ZMod m) : i + 1 ≠ i := by
  have _ : NeZero m := ⟨by omega⟩
  have h1 : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  intro heq
  exact h1 (add_left_cancel (heq.trans (add_zero i).symm))

private lemma zmod_sub_one_ne_self (hm : 3 ≤ m) (i : ZMod m) : i - 1 ≠ i := by
  intro heq
  apply zmod_add_one_ne_self hm (i - 1)
  simpa [sub_add_cancel] using heq.symm

private lemma blockA_inj
    (hq : ∀ j, 1 ≤ q j)
    (hsep : ∀ i₁ j₁ k₁ i₂ j₂ k₂,
      k₁ < p i₁ + q j₁ → k₂ < p i₂ + q j₂ →
      x i₁ * u ^ k₁ * y j₁ = x i₂ * u ^ k₂ * y j₂ →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂)
    {i₁ i₂ : ZMod m} {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ p i₁) (hr₂ : r₂ ≤ p i₂)
    (heq : x i₁ * u ^ r₁ = x i₂ * u ^ r₂) :
    i₁ = i₂ ∧ r₁ = r₂ := by
  have hmul : x i₁ * u ^ r₁ * y 0 = x i₂ * u ^ r₂ * y 0 := congrArg (· * y 0) heq
  have hq0 := hq 0
  obtain ⟨hi, _, hr⟩ := hsep i₁ 0 r₁ i₂ 0 r₂ (by omega) (by omega) hmul
  exact ⟨hi, hr⟩

private lemma blockB_inj
    (hp : ∀ i, 1 ≤ p i)
    (hsep : ∀ i₁ j₁ k₁ i₂ j₂ k₂,
      k₁ < p i₁ + q j₁ → k₂ < p i₂ + q j₂ →
      x i₁ * u ^ k₁ * y j₁ = x i₂ * u ^ k₂ * y j₂ →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂)
    {j₁ j₂ : ZMod m} {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ q j₁) (ht₂ : t₂ ≤ q j₂)
    (heq : u ^ t₁ * y j₁ = u ^ t₂ * y j₂) :
    j₁ = j₂ ∧ t₁ = t₂ := by
  have hmul : x 0 * u ^ t₁ * y j₁ = x 0 * u ^ t₂ * y j₂ := by
    rw [mul_assoc, heq, ← mul_assoc]
  have hp0 := hp 0
  obtain ⟨_, hj, ht⟩ := hsep 0 j₁ t₁ 0 j₂ t₂ (by omega) (by omega) hmul
  exact ⟨hj, ht⟩

/-- Untranslated core theorem: if `|(α * β).supp| ≤ 1` for nonzero `α, β` supported on
`(blockA x u p, blockB y u q)`, then `|α.supp| = 1`, `|β.supp| = 1`, and `α * β ≠ 0`. -/
private theorem core_rigidity
    (hm : 3 ≤ m) (u : G)
    (x y : ZMod m → G) (p q : ZMod m → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hq : ∀ j, 1 ≤ q j)
    (hglue : ∀ i j : ZMod m, x (i + 1) * y (j + 1) = x i * u ^ (p i + q j) * y j)
    (hsep : ∀ i₁ j₁ k₁ i₂ j₂ k₂,
      k₁ < p i₁ + q j₁ → k₂ < p i₂ + q j₂ →
      x i₁ * u ^ k₁ * y j₁ = x i₂ * u ^ k₂ * y j₂ →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂)
    (hanchor : ∃ i₀ j₀ : ZMod m, p i₀ = 1 ∧ q j₀ = 1)
    (hge2A : ∃ i₁ i₂ : ZMod m, i₁ ≠ i₂ ∧ 2 ≤ p i₁ ∧ 2 ≤ p i₂)
    (hge2B : ∃ j₁ j₂ : ZMod m, j₁ ≠ j₂ ∧ 2 ≤ q j₁ ∧ 2 ≤ q j₂)
    (α β : MonoidAlgebra R G)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hsuppA : (α.coeff.support : Set G) ⊆ blockA x u p)
    (hsuppB : (β.coeff.support : Set G) ⊆ blockB y u q)
    (hcard1 : (α * β).coeff.support.card ≤ 1) :
    α * β ≠ 0 ∧ α.coeff.support.card = 1 ∧ β.coeff.support.card = 1 := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  -- Define block coefficients `c i r` and `d j t`.
  let c : ZMod m → ℕ → R := fun i r ↦ if r ≤ p i then α.coeff (x i * u ^ r) else 0
  let d : ZMod m → ℕ → R := fun j t ↦ if t ≤ q j then β.coeff (u ^ t * y j) else 0
  have hc_gt : ∀ i r, p i < r → c i r = 0 := fun i r hr ↦ ite_eq_right_iff.mpr (by omega)
  have hd_gt : ∀ j t, q j < t → d j t = 0 := fun j t ht ↦ ite_eq_right_iff.mpr (by omega)
  -- Express `α` and `β` as explicit sums over their block coordinates.
  have hα_sum : α = ∑ i : ZMod m, ∑ r ∈ Finset.range (p i + 1),
      MonoidAlgebra.single (x i * u ^ r) (c i r) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hg : g ∈ α.coeff.support
    · obtain ⟨i₀, r₀, hr₀, rfl⟩ := hsuppA hg
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single r₀]
        · simp [c, hr₀]
        · intro r hr hne
          rw [Finset.mem_range] at hr
          split_ifs with heq
          · obtain ⟨_, hr'⟩ := blockA_inj u x y p q hq hsep (by omega) hr₀ heq
            exact absurd hr' hne
          · rfl
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro i _ hne
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        split_ifs with heq
        · obtain ⟨hi', _⟩ := blockA_inj u x y p q hq hsep (by omega) hr₀ heq
          exact absurd hi' hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · have h0 : α.coeff g = 0 := Finsupp.notMem_support_iff.mp hg
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      split_ifs with heq
      · subst heq; simp [c, Nat.le_of_lt_succ hr, h0]
      · rfl
  have hβ_sum : β = ∑ j : ZMod m, ∑ t ∈ Finset.range (q j + 1),
      MonoidAlgebra.single (u ^ t * y j) (d j t) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hg : g ∈ β.coeff.support
    · obtain ⟨j₀, t₀, ht₀, rfl⟩ := hsuppB hg
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single t₀]
        · simp [d, ht₀]
        · intro t ht hne
          rw [Finset.mem_range] at ht
          split_ifs with heq
          · obtain ⟨_, ht'⟩ := blockB_inj u x y p q hp hsep (by omega) ht₀ heq
            exact absurd ht' hne
          · rfl
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro j _ hne
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        split_ifs with heq
        · obtain ⟨hj', _⟩ := blockB_inj u x y p q hp hsep (by omega) ht₀ heq
          exact absurd hj' hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · have h0 : β.coeff g = 0 := Finsupp.notMem_support_iff.mp hg
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      split_ifs with heq
      · subst heq; simp [d, Nat.le_of_lt_succ ht, h0]
      · rfl
  -- Expand `(α * β).coeff g` as a 4-fold sum.
  have hprod_coeff : ∀ g : G, (α * β).coeff g =
      ∑ i : ZMod m, ∑ j : ZMod m,
        ∑ r ∈ Finset.range (p i + 1), ∑ t ∈ Finset.range (q j + 1),
          if x i * u ^ (r + t) * y j = g then c i r * d j t else 0 := by
    intro g
    conv_lhs => rw [hα_sum, hβ_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmul_eq : x i * u ^ r * (u ^ t * y j) = x i * u ^ (r + t) * y j := by
      rw [pow_add]; group
    rw [hmul_eq]
  -- Define convolution `conv i j k = ∑ r ∈ range (k + 1), c i r * d j (k - r)`.
  let conv : ZMod m → ZMod m → ℕ → R := fun i j k ↦
    ∑ r ∈ Finset.range (k + 1), c i r * d j (k - r)
  -- Interior coefficient formula: for `1 ≤ k < p i + q j`,
  -- `(α * β).coeff (x i * u^k * y j) = conv i j k`.
  have hcoeff_int : ∀ (i₀ j₀ : ZMod m) (k₀ : ℕ), 1 ≤ k₀ → k₀ < p i₀ + q j₀ →
      (α * β).coeff (x i₀ * u ^ k₀ * y j₀) = conv i₀ j₀ k₀ := by
    intro i₀ j₀ k₀ hk1 hk_lt
    rw [hprod_coeff]
    have hterm_zero : ∀ (i j : ZMod m) (r t : ℕ), r ≤ p i → t ≤ q j →
        x i * u ^ (r + t) * y j = x i₀ * u ^ k₀ * y j₀ →
        i = i₀ ∧ j = j₀ ∧ r + t = k₀ := by
      intro i j r t hr ht heq
      by_cases hlt : r + t < p i + q j
      · exact hsep i j (r + t) i₀ j₀ k₀ hlt hk_lt heq
      · have htop : r + t = p i + q j := by omega
        rw [htop, ← hglue i j] at heq
        have h0_eq : x (i + 1) * u ^ 0 * y (j + 1) = x i₀ * u ^ k₀ * y j₀ := by
          simpa using heq
        have hp1 := hp (i + 1); have hq1 := hq (j + 1)
        obtain ⟨_, _, hk0⟩ := hsep (i + 1) (j + 1) 0 i₀ j₀ k₀ (by omega) hk_lt h0_eq
        omega
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · unfold conv
        have hinner : ∀ r ∈ Finset.range (p i₀ + 1),
            (∑ t ∈ Finset.range (q j₀ + 1),
              if x i₀ * u ^ (r + t) * y j₀ = x i₀ * u ^ k₀ * y j₀ then c i₀ r * d j₀ t else 0) =
            if r ≤ k₀ then c i₀ r * d j₀ (k₀ - r) else 0 := by
          intro r hr
          rw [Finset.mem_range] at hr
          by_cases hrk : r ≤ k₀
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrk h)]
            by_cases hkr : k₀ - r ≤ q j₀
            · rw [Finset.sum_eq_single (k₀ - r)]
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [Nat.add_sub_cancel' hrk]) h)]
              · intro t ht hne
                rw [Finset.mem_range] at ht
                split_ifs with heq
                · obtain ⟨_, _, hsum⟩ := hterm_zero i₀ j₀ r t (by omega) (by omega) heq
                  omega
                · rfl
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
            · rw [hd_gt j₀ (k₀ - r) (by omega), mul_zero]
              refine Finset.sum_eq_zero fun t ht ↦ ?_
              rw [Finset.mem_range] at ht
              split_ifs with heq
              · obtain ⟨_, _, hsum⟩ := hterm_zero i₀ j₀ r t (by omega) (by omega) heq
                omega
              · rfl
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk)]
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [Finset.mem_range] at ht
            split_ifs with heq
            · obtain ⟨_, _, hsum⟩ := hterm_zero i₀ j₀ r t (by omega) (by omega) heq
              omega
            · rfl
        rw [Finset.sum_congr rfl hinner]
        -- Compare sums over `range (p i₀ + 1)` and `range (k₀ + 1)`.
        have hsplit : ∑ r ∈ Finset.range (p i₀ + 1),
              (if r ≤ k₀ then c i₀ r * d j₀ (k₀ - r) else 0) =
            ∑ r ∈ (Finset.range (p i₀ + 1) ∩ Finset.range (k₀ + 1)),
              c i₀ r * d j₀ (k₀ - r) := by
          rw [← Finset.sum_filter]
          congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter]; omega
        rw [hsplit]
        refine Finset.sum_subset (Finset.inter_subset_right) ?_
        intro r hr hnot
        rw [Finset.mem_range] at hr
        have hgt : p i₀ < r := by
          by_contra hle
          exact hnot (Finset.mem_inter.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hr⟩)
        rw [hc_gt i₀ r hgt, zero_mul]
      · intro j _ hjne
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_range] at hr ht
        split_ifs with heq
        · exact absurd (hterm_zero i₀ j r t (by omega) (by omega) heq).2.1 hjne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · intro i _ hine
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r hr ↦
        Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at hr ht
      split_ifs with heq
      · exact absurd (hterm_zero i j r t (by omega) (by omega) heq).1 hine
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  -- Corner coefficient formula:
  -- `(α * β).coeff (x i₀ * y j₀) = c i₀ 0 * d j₀ 0 + c (i₀-1) (p (i₀-1)) * d (j₀-1) (q (j₀-1))`.
  have hcoeff_corner : ∀ (i₀ j₀ : ZMod m),
      (α * β).coeff (x i₀ * y j₀) =
        c i₀ 0 * d j₀ 0 + c (i₀ - 1) (p (i₀ - 1)) * d (j₀ - 1) (q (j₀ - 1)) := by
    intro i₀ j₀
    rw [hprod_coeff]
    have h0_eq : x i₀ * y j₀ = x i₀ * u ^ 0 * y j₀ := by simp
    have hp0 := hp i₀; have hq0 := hq j₀
    have hmatch : ∀ (i j : ZMod m) (r t : ℕ), r ≤ p i → t ≤ q j →
        (x i * u ^ (r + t) * y j = x i₀ * y j₀ ↔
        (i = i₀ ∧ j = j₀ ∧ r = 0 ∧ t = 0) ∨
        (i = i₀ - 1 ∧ j = j₀ - 1 ∧ r = p (i₀ - 1) ∧ t = q (j₀ - 1))) := by
      intro i j r t hr ht
      constructor
      · intro heq
        rw [h0_eq] at heq
        by_cases hlt : r + t < p i + q j
        · obtain ⟨hi, hj, h0⟩ := hsep i j (r + t) i₀ j₀ 0 hlt (by omega) heq
          left; exact ⟨hi, hj, by omega, by omega⟩
        · have htop : r + t = p i + q j := by omega
          rw [htop, ← hglue i j] at heq
          have h1' : x (i + 1) * u ^ 0 * y (j + 1) = x i₀ * u ^ 0 * y j₀ := by simpa using heq
          have hp1 := hp (i + 1); have hq1 := hq (j + 1)
          obtain ⟨hi, hj, _⟩ := hsep (i + 1) (j + 1) 0 i₀ j₀ 0 (by omega) (by omega) h1'
          have hi' : i = i₀ - 1 := eq_sub_of_add_eq hi
          have hj' : j = j₀ - 1 := eq_sub_of_add_eq hj
          subst hi' hj'
          right; exact ⟨rfl, rfl, by omega, by omega⟩
      · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
        · simp
        · rw [← hglue (i₀ - 1) (j₀ - 1), sub_add_cancel, sub_add_cancel]
    have hne_i : i₀ - 1 ≠ i₀ := zmod_sub_one_ne_self hm i₀
    -- Sum over `i ∈ {i₀, i₀ - 1}`.
    rw [Finset.sum_eq_add i₀ (i₀ - 1) hne_i.symm]
    · congr 1
      · rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro t ht hne
              rw [Finset.mem_range] at ht
              rw [ite_eq_right_iff]; intro heq
              rcases (hmatch i₀ j₀ 0 t (by omega) (by omega)).mp heq with
                ⟨_, _, _, ht0⟩ | ⟨hi, _, _, _⟩
              · exact absurd ht0 hne
              · exact absurd hi.symm hne_i
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro r hr hne
            rw [Finset.mem_range] at hr
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [Finset.mem_range] at ht
            rw [ite_eq_right_iff]; intro heq
            rcases (hmatch i₀ j₀ r t (by omega) (by omega)).mp heq with
              ⟨_, _, hr0, _⟩ | ⟨hi, _, _, _⟩
            · exact absurd hr0 hne
            · exact absurd hi.symm hne_i
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro j _ hjne
          refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun t ht ↦ ?_
          rw [Finset.mem_range] at hr ht
          rw [ite_eq_right_iff]; intro heq
          rcases (hmatch i₀ j r t (by omega) (by omega)).mp heq with
            ⟨_, hj, _, _⟩ | ⟨hi, _, _, _⟩
          · exact absurd hj hjne
          · exact absurd hi.symm hne_i
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      · rw [Finset.sum_eq_single (j₀ - 1)]
        · rw [Finset.sum_eq_single (p (i₀ - 1))]
          · rw [Finset.sum_eq_single (q (j₀ - 1))]
            · rw [ite_eq_left_iff]; intro hnot
              exact absurd (by rw [← hglue (i₀ - 1) (j₀ - 1), sub_add_cancel, sub_add_cancel]) hnot
            · intro t ht hne
              rw [Finset.mem_range] at ht
              rw [ite_eq_right_iff]; intro heq
              rcases (hmatch (i₀ - 1) (j₀ - 1) (p (i₀ - 1)) t (le_refl _) (by omega)).mp heq with
                ⟨hi, _, _, _⟩ | ⟨_, _, _, htq⟩
              · exact absurd hi hne_i
              · exact absurd htq hne
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro r hr hne
            rw [Finset.mem_range] at hr
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [Finset.mem_range] at ht
            rw [ite_eq_right_iff]; intro heq
            rcases (hmatch (i₀ - 1) (j₀ - 1) r t (by omega) (by omega)).mp heq with
              ⟨hi, _, _, _⟩ | ⟨_, _, hrp, _⟩
            · exact absurd hi hne_i
            · exact absurd hrp hne
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro j _ hjne
          refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun t ht ↦ ?_
          rw [Finset.mem_range] at hr ht
          rw [ite_eq_right_iff]; intro heq
          rcases (hmatch (i₀ - 1) j r t (by omega) (by omega)).mp heq with
            ⟨hi, _, _, _⟩ | ⟨_, hj, _, _⟩
          · exact absurd hi hne_i
          · exact absurd hj hjne
        · intro hnot; exact absurd (Finset.mem_univ (j₀ - 1)) hnot
    · rintro i _ ⟨hne1, hne2⟩
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r hr ↦
        Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at hr ht
      rw [ite_eq_right_iff]; intro heq
      rcases (hmatch i j r t (by omega) (by omega)).mp heq with ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
      · exact absurd hi hne1
      · exact absurd hi hne2
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · intro hnot; exact absurd (Finset.mem_univ (i₀ - 1)) hnot
  -- Define per-block support sets and active index sets.
  let suppA : ZMod m → Finset ℕ := fun i ↦ (Finset.range (p i + 1)).filter (fun r ↦ c i r ≠ 0)
  let suppB : ZMod m → Finset ℕ := fun j ↦ (Finset.range (q j + 1)).filter (fun t ↦ d j t ≠ 0)
  let actA : Finset (ZMod m) := Finset.univ.filter (fun i ↦ (suppA i).Nonempty)
  let actB : Finset (ZMod m) := Finset.univ.filter (fun j ↦ (suppB j).Nonempty)
  have hactA_ne : actA.Nonempty := by
    have hne : α.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hα (coeff_injective (h0.trans coeff_zero.symm))
    obtain ⟨g, hg⟩ := hne
    obtain ⟨i, r, hr, rfl⟩ := hsuppA hg
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨r, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simp [c, hr, Finsupp.mem_support_iff.mp hg]⟩
  have hactB_ne : actB.Nonempty := by
    have hne : β.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hβ (coeff_injective (h0.trans coeff_zero.symm))
    obtain ⟨g, hg⟩ := hne
    obtain ⟨j, t, ht, rfl⟩ := hsuppB hg
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨t, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simp [d, ht, Finsupp.mem_support_iff.mp hg]⟩
  have hc_zero_of_notMem : ∀ i, i ∉ actA → ∀ r, c i r = 0 := by
    intro i hi r
    by_cases hr : r ≤ p i
    · by_contra hnz
      apply hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩⟩⟩
    · exact hc_gt i r (by omega)
  have hd_zero_of_notMem : ∀ j, j ∉ actB → ∀ t, d j t = 0 := by
    intro j hj t
    by_cases ht : t ≤ q j
    · by_contra hnz
      apply hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩⟩⟩
    · exact hd_gt j t (by omega)
  -- Helper: nonzero coefficients at min/max of active blocks.
  have hc_min : ∀ (i : ZMod m) (hi : i ∈ actA),
      c i ((suppA i).min' (Finset.mem_filter.mp hi).2) ≠ 0 := fun i hi ↦
    (Finset.mem_filter.mp (Finset.min'_mem (suppA i) (Finset.mem_filter.mp hi).2)).2
  have hc_max : ∀ (i : ZMod m) (hi : i ∈ actA),
      c i ((suppA i).max' (Finset.mem_filter.mp hi).2) ≠ 0 := fun i hi ↦
    (Finset.mem_filter.mp (Finset.max'_mem (suppA i) (Finset.mem_filter.mp hi).2)).2
  have hd_min : ∀ (j : ZMod m) (hj : j ∈ actB),
      d j ((suppB j).min' (Finset.mem_filter.mp hj).2) ≠ 0 := fun j hj ↦
    (Finset.mem_filter.mp (Finset.min'_mem (suppB j) (Finset.mem_filter.mp hj).2)).2
  have hd_max : ∀ (j : ZMod m) (hj : j ∈ actB),
      d j ((suppB j).max' (Finset.mem_filter.mp hj).2) ≠ 0 := fun j hj ↦
    (Finset.mem_filter.mp (Finset.max'_mem (suppB j) (Finset.mem_filter.mp hj).2)).2
  -- Helper: minimum and maximum nonzero degrees of an active block yield nonzero convolution terms.
  have hconv_min : ∀ (i : ZMod m) (hi : i ∈ actA) (j : ZMod m) (hj : j ∈ actB),
      conv i j ((suppA i).min' (Finset.mem_filter.mp hi).2 +
        (suppB j).min' (Finset.mem_filter.mp hj).2) ≠ 0 := by
    intro i hi j hj
    set r₀ := (suppA i).min' (Finset.mem_filter.mp hi).2
    set t₀ := (suppB j).min' (Finset.mem_filter.mp hj).2
    have hc_nz : c i r₀ ≠ 0 := hc_min i hi
    have hd_nz : d j t₀ ≠ 0 := hd_min j hj
    have hsum : conv i j (r₀ + t₀) = c i r₀ * d j t₀ := by
      unfold conv
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r hr hne
        rw [Finset.mem_range] at hr
        by_cases hlt : r < r₀
        · have hc0 : c i r = 0 := by
            by_contra hnz
            have hle : r ≤ p i := by
              by_contra hgt; exact hnz (hc_gt i r (by omega))
            have hmem : r ∈ suppA i := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
            have := Finset.min'_le (suppA i) r hmem
            omega
          rw [hc0, zero_mul]
        · have hlt_t : r₀ + t₀ - r < t₀ := by omega
          have hd0 : d j (r₀ + t₀ - r) = 0 := by
            by_contra hnz
            have hle : r₀ + t₀ - r ≤ q j := by
              by_contra hgt; exact hnz (hd_gt j _ (by omega))
            have hmem : r₀ + t₀ - r ∈ suppB j :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
            have := Finset.min'_le (suppB j) _ hmem
            omega
          rw [hd0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum]
    exact mul_ne_zero hc_nz hd_nz
  have hconv_max : ∀ (i : ZMod m) (hi : i ∈ actA) (j : ZMod m) (hj : j ∈ actB),
      conv i j ((suppA i).max' (Finset.mem_filter.mp hi).2 +
        (suppB j).max' (Finset.mem_filter.mp hj).2) ≠ 0 := by
    intro i hi j hj
    set r₁ := (suppA i).max' (Finset.mem_filter.mp hi).2
    set t₁ := (suppB j).max' (Finset.mem_filter.mp hj).2
    have hc_nz : c i r₁ ≠ 0 := hc_max i hi
    have hd_nz : d j t₁ ≠ 0 := hd_max j hj
    have hsum : conv i j (r₁ + t₁) = c i r₁ * d j t₁ := by
      unfold conv
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r hr hne
        rw [Finset.mem_range] at hr
        by_cases hgt : r₁ < r
        · have hc0 : c i r = 0 := by
            by_contra hnz
            have hle : r ≤ p i := by
              by_contra hgt'; exact hnz (hc_gt i r (by omega))
            have hmem : r ∈ suppA i := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
            have := Finset.le_max' (suppA i) r hmem
            omega
          rw [hc0, zero_mul]
        · have hgt_t : t₁ < r₁ + t₁ - r := by omega
          have hd0 : d j (r₁ + t₁ - r) = 0 := by
            by_contra hnz
            have hle : r₁ + t₁ - r ≤ q j := by
              by_contra hgt'; exact hnz (hd_gt j _ (by omega))
            have hmem : r₁ + t₁ - r ∈ suppB j :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
            have := Finset.le_max' (suppB j) _ hmem
            omega
          rw [hd0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum]
    exact mul_ne_zero hc_nz hd_nz
  -- Helper: from `|(α * β).supp| ≤ 1`, any two nonzero elements of `α * β` must coincide.
  have huniq_supp : ∀ g₁ g₂ : G, (α * β).coeff g₁ ≠ 0 → (α * β).coeff g₂ ≠ 0 → g₁ = g₂ := by
    intro g₁ g₂ h1 h2
    by_contra hne
    have hge2 : 2 ≤ (α * β).coeff.support.card :=
      Finset.one_lt_card.mpr ⟨g₁, Finsupp.mem_support_iff.mpr h1,
        g₂, Finsupp.mem_support_iff.mpr h2, hne⟩
    omega
  -- Helper: check if block `(i, j)` has a strictly interior nonzero term (`1 ≤ k < p i + q j`).
  have hasInt_of_min : ∀ (i : ZMod m) (hi : i ∈ actA) (j : ZMod m) (hj : j ∈ actB),
      let lo := (suppA i).min' (Finset.mem_filter.mp hi).2 +
                (suppB j).min' (Finset.mem_filter.mp hj).2
      1 ≤ lo → lo < p i + q j →
      ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    intro i hi j hj lo h1 hlt
    refine ⟨lo, h1, hlt, ?_⟩
    rw [hcoeff_int i j lo h1 hlt]
    exact hconv_min i hi j hj
  have hasInt_of_max : ∀ (i : ZMod m) (hi : i ∈ actA) (j : ZMod m) (hj : j ∈ actB),
      let hi_deg := (suppA i).max' (Finset.mem_filter.mp hi).2 +
                    (suppB j).max' (Finset.mem_filter.mp hj).2
      1 ≤ hi_deg → hi_deg < p i + q j →
      ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    intro i hi j hj hi_deg h1 hlt
    refine ⟨hi_deg, h1, hlt, ?_⟩
    rw [hcoeff_int i j hi_deg h1 hlt]
    exact hconv_max i hi j hj
  -- Two distinct blocks `(i₁, j₁) ≠ (i₂, j₂)` cannot BOTH have strictly interior nonzero terms.
  have hno_two_int : ∀ (i₁ j₁ i₂ j₂ : ZMod m), (i₁, j₁) ≠ (i₂, j₂) →
      (∃ k₁, 1 ≤ k₁ ∧ k₁ < p i₁ + q j₁ ∧ (α * β).coeff (x i₁ * u ^ k₁ * y j₁) ≠ 0) →
      (∃ k₂, 1 ≤ k₂ ∧ k₂ < p i₂ + q j₂ ∧ (α * β).coeff (x i₂ * u ^ k₂ * y j₂) ≠ 0) →
      False := by
    rintro i₁ j₁ i₂ j₂ hne ⟨k₁, _, hlt₁, hnz₁⟩ ⟨k₂, _, hlt₂, hnz₂⟩
    have heq := huniq_supp _ _ hnz₁ hnz₂
    obtain ⟨hi, hj, _⟩ := hsep i₁ j₁ k₁ i₂ j₂ k₂ hlt₁ hlt₂ heq
    exact hne (Prod.ext hi hj)
  -- Classification of active blocks: `isC` (constant 0), `isT` (top `p i`), `isF` (both 0 and top).
  let isCA : ZMod m → Prop := fun i ↦ ∃ hi : i ∈ actA,
    (suppA i).min' (Finset.mem_filter.mp hi).2 = 0 ∧
    (suppA i).max' (Finset.mem_filter.mp hi).2 = 0
  let isTA : ZMod m → Prop := fun i ↦ ∃ hi : i ∈ actA,
    (suppA i).min' (Finset.mem_filter.mp hi).2 = p i ∧
    (suppA i).max' (Finset.mem_filter.mp hi).2 = p i
  let isFA : ZMod m → Prop := fun i ↦ ∃ hi : i ∈ actA,
    (suppA i).min' (Finset.mem_filter.mp hi).2 = 0 ∧
    (suppA i).max' (Finset.mem_filter.mp hi).2 = p i
  let isCB : ZMod m → Prop := fun j ↦ ∃ hj : j ∈ actB,
    (suppB j).min' (Finset.mem_filter.mp hj).2 = 0 ∧
    (suppB j).max' (Finset.mem_filter.mp hj).2 = 0
  let isTB : ZMod m → Prop := fun j ↦ ∃ hj : j ∈ actB,
    (suppB j).min' (Finset.mem_filter.mp hj).2 = q j ∧
    (suppB j).max' (Finset.mem_filter.mp hj).2 = q j
  let isFB : ZMod m → Prop := fun j ↦ ∃ hj : j ∈ actB,
    (suppB j).min' (Finset.mem_filter.mp hj).2 = 0 ∧
    (suppB j).max' (Finset.mem_filter.mp hj).2 = q j
  -- Active `i` not in `isCA ∨ isTA ∨ isFA` gives a strictly interior term with every `j ∈ actB`.
  have hMA_int : ∀ (i : ZMod m) (hi : i ∈ actA), ¬ isCA i → ¬ isTA i → ¬ isFA i →
      ∀ (j : ZMod m) (hj : j ∈ actB),
        ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    intro i hi hnc hnt hnf j hj
    set loA := (suppA i).min' (Finset.mem_filter.mp hi).2
    set hiA := (suppA i).max' (Finset.mem_filter.mp hi).2
    set loB := (suppB j).min' (Finset.mem_filter.mp hj).2
    set hiB := (suppB j).max' (Finset.mem_filter.mp hj).2
    have hleA : loA ≤ hiA := Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hhiA_le : hiA ≤ p i :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
    have hhiB_le : hiB ≤ q j :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
    have hloB_le : loB ≤ hiB := Finset.min'_le _ _ (Finset.max'_mem _ _)
    by_cases h1 : 1 ≤ loA ∧ loA < p i
    · exact hasInt_of_min i hi j hj (by omega) (by omega)
    · have h2 : 1 ≤ hiA ∧ hiA < p i := by
        by_contra hnot
        have hlo0_or_p : loA = 0 ∨ loA = p i := by omega
        have hhi0_or_p : hiA = 0 ∨ hiA = p i := by omega
        rcases hlo0_or_p with hlo0 | hlop
        · rcases hhi0_or_p with hhi0 | hhip
          · exact hnc ⟨hi, hlo0, hhi0⟩
          · exact hnf ⟨hi, hlo0, hhip⟩
        · have : hiA = p i := by omega
          exact hnt ⟨hi, hlop, this⟩
      exact hasInt_of_max i hi j hj (by omega) (by omega)
  have hMB_int : ∀ (j : ZMod m) (hj : j ∈ actB), ¬ isCB j → ¬ isTB j → ¬ isFB j →
      ∀ (i : ZMod m) (hi : i ∈ actA),
        ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    intro j hj hnc hnt hnf i hi
    set loA := (suppA i).min' (Finset.mem_filter.mp hi).2
    set hiA := (suppA i).max' (Finset.mem_filter.mp hi).2
    set loB := (suppB j).min' (Finset.mem_filter.mp hj).2
    set hiB := (suppB j).max' (Finset.mem_filter.mp hj).2
    have hleB : loB ≤ hiB := Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hhiA_le : hiA ≤ p i :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
    have hhiB_le : hiB ≤ q j :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
    have hloA_le : loA ≤ hiA := Finset.min'_le _ _ (Finset.max'_mem _ _)
    by_cases h1 : 1 ≤ loB ∧ loB < q j
    · exact hasInt_of_min i hi j hj (by omega) (by omega)
    · have h2 : 1 ≤ hiB ∧ hiB < q j := by
        by_contra hnot
        have hlo0_or_q : loB = 0 ∨ loB = q j := by omega
        have hhi0_or_q : hiB = 0 ∨ hiB = q j := by omega
        rcases hlo0_or_q with hlo0 | hloq
        · rcases hhi0_or_q with hhi0 | hhiq
          · exact hnc ⟨hj, hlo0, hhi0⟩
          · exact hnf ⟨hj, hlo0, hhiq⟩
        · have : hiB = q j := by omega
          exact hnt ⟨hj, hloq, this⟩
      exact hasInt_of_max i hi j hj (by omega) (by omega)
  -- Cross-type interior terms.
  have hCT_int : ∀ i j, isCA i → (isTB j ∨ isFB j) →
      ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    rintro i j ⟨hi, _, hhiA⟩ (⟨hj, _, hhiB⟩ | ⟨hj, _, hhiB⟩)
    · have := hp i; have := hq j
      exact hasInt_of_max i hi j hj (by rw [hhiA, hhiB]; omega) (by rw [hhiA, hhiB]; omega)
    · have := hp i; have := hq j
      exact hasInt_of_max i hi j hj (by rw [hhiA, hhiB]; omega) (by rw [hhiA, hhiB]; omega)
  have hTC_int : ∀ i j, isTA i → (isCB j ∨ isFB j) →
      ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    rintro i j ⟨hi, hloA, _⟩ (⟨hj, hloB, _⟩ | ⟨hj, hloB, _⟩)
    · have := hp i; have := hq j
      exact hasInt_of_min i hi j hj (by rw [hloA, hloB]; omega) (by rw [hloA, hloB]; omega)
    · have := hp i; have := hq j
      exact hasInt_of_min i hi j hj (by rw [hloA, hloB]; omega) (by rw [hloA, hloB]; omega)
  have hFC_int : ∀ i j, isFA i → isCB j →
      ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    rintro i j ⟨hi, _, hhiA⟩ ⟨hj, _, hhiB⟩
    have := hp i; have := hq j
    exact hasInt_of_max i hi j hj (by rw [hhiA, hhiB]; omega) (by rw [hhiA, hhiB]; omega)
  have hFT_int : ∀ i j, isFA i → isTB j →
      ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
    rintro i j ⟨hi, hloA, _⟩ ⟨hj, hloB, _⟩
    have := hp i; have := hq j
    exact hasInt_of_min i hi j hj (by rw [hloA, hloB]; omega) (by rw [hloA, hloB]; omega)
  -- Case split on `actA.card = 1 ∧ actB.card = 1` vs `2 ≤ actA.card ∨ 2 ≤ actB.card`.
  by_cases h11 : actA.card = 1 ∧ actB.card = 1
  · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h11.1
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp h11.2
    have hi : i ∈ actA := by rw [hi_eq]; exact Finset.mem_singleton_self i
    have hj : j ∈ actB := by rw [hj_eq]; exact Finset.mem_singleton_self j
    have hi_ne_sub : i - 1 ∉ actA := by
      rw [hi_eq, Finset.mem_singleton]; exact zmod_sub_one_ne_self hm i
    have hi_ne_add : i + 1 ∉ actA := by
      rw [hi_eq, Finset.mem_singleton]; exact zmod_add_one_ne_self hm i
    set loA := (suppA i).min' (Finset.mem_filter.mp hi).2
    set hiA := (suppA i).max' (Finset.mem_filter.mp hi).2
    set loB := (suppB j).min' (Finset.mem_filter.mp hj).2
    set hiB := (suppB j).max' (Finset.mem_filter.mp hj).2
    have hloA_le : loA ≤ hiA := Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hloB_le : loB ≤ hiB := Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hhiA_le : hiA ≤ p i :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
    have hhiB_le : hiB ≤ q j :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
    have hnz_at : ∀ k, (k = loA + loB ∨ k = hiA + hiB) →
        (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have hlo0 : loA = 0 ∧ loB = 0 := by omega
        have hc0 : c i 0 ≠ 0 := hlo0.1 ▸ hc_min i hi
        have hd0 : d j 0 ≠ 0 := hlo0.2 ▸ hd_min j hj
        rw [pow_zero, mul_one, hcoeff_corner i j, hc_zero_of_notMem _ hi_ne_sub, zero_mul, add_zero]
        exact mul_ne_zero hc0 hd0
      · by_cases hktop : k = p i + q j
        · subst hktop
          have hhi_top : hiA = p i ∧ hiB = q j := by omega
          have hcp : c i (p i) ≠ 0 := hhi_top.1 ▸ hc_max i hi
          have hdq : d j (q j) ≠ 0 := hhi_top.2 ▸ hd_max j hj
          rw [← hglue i j, hcoeff_corner (i + 1) (j + 1), hc_zero_of_notMem _ hi_ne_add,
            zero_mul, zero_add, add_sub_cancel_right, add_sub_cancel_right]
          exact mul_ne_zero hcp hdq
        · rw [hcoeff_int i j k (by omega) (by omega)]
          rcases hk with rfl | rfl
          · exact hconv_min i hi j hj
          · exact hconv_max i hi j hj
    have hαβ_ne : α * β ≠ 0 := by
      intro h0
      have hnz := hnz_at (loA + loB) (Or.inl rfl)
      rw [h0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hnz
      exact hnz rfl
    have heq_lh : loA + loB = hiA + hiB := by
      by_contra hne
      have hlt : loA + loB < hiA + hiB := by omega
      have h1 := hnz_at (loA + loB) (Or.inl rfl)
      have h2 := hnz_at (hiA + hiB) (Or.inr rfl)
      have heq_g := huniq_supp _ _ h1 h2
      by_cases htop : hiA + hiB = p i + q j
      · rw [htop, ← hglue i j] at heq_g
        have heq_g' : x i * u ^ (loA + loB) * y j = x (i + 1) * u ^ 0 * y (j + 1) := by
          simpa using heq_g
        have := hp (i + 1); have := hq (j + 1)
        obtain ⟨hi_eq', _, _⟩ := hsep i j (loA + loB) (i + 1) (j + 1) 0 (by omega) (by omega) heq_g'
        exact zmod_add_one_ne_self hm i hi_eq'.symm
      · obtain ⟨_, _, hk_eq⟩ := hsep i j (loA + loB) i j (hiA + hiB) (by omega) (by omega) heq_g
        omega
    have hcardA1 : α.coeff.support.card = 1 := by
      refine Finset.card_eq_one.mpr ⟨x i * u ^ loA, ?_⟩
      ext g
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      constructor
      · intro hnz
        obtain ⟨i', r', hr', rfl⟩ := hsuppA (Finsupp.mem_support_iff.mpr hnz)
        have hi'_mem : i' ∈ actA := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [c, hr', hnz]⟩⟩⟩
        rw [hi_eq, Finset.mem_singleton] at hi'_mem
        have hr'_mem : r' ∈ suppA i :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hi'_mem]; omega), by
            rw [← hi'_mem]; simp [c, hr', hnz]⟩
        have hle1 := Finset.min'_le (suppA i) r' hr'_mem
        have hle2 := Finset.le_max' (suppA i) r' hr'_mem
        have hr'_eq : r' = loA := by omega
        rw [hi'_mem, hr'_eq]
      · rintro rfl
        have hmem : loA ∈ suppA i := Finset.min'_mem _ _
        have hle : loA ≤ p i :=
          Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
        have hcnz := (Finset.mem_filter.mp hmem).2
        simpa [c, hle] using hcnz
    have hcardB1 : β.coeff.support.card = 1 := by
      refine Finset.card_eq_one.mpr ⟨u ^ loB * y j, ?_⟩
      ext g
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      constructor
      · intro hnz
        obtain ⟨j', t', ht', rfl⟩ := hsuppB (Finsupp.mem_support_iff.mpr hnz)
        have hj'_mem : j' ∈ actB := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [d, ht', hnz]⟩⟩⟩
        rw [hj_eq, Finset.mem_singleton] at hj'_mem
        have ht'_mem : t' ∈ suppB j :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hj'_mem]; omega), by
            rw [← hj'_mem]; simp [d, ht', hnz]⟩
        have hle1 := Finset.min'_le (suppB j) t' ht'_mem
        have hle2 := Finset.le_max' (suppB j) t' ht'_mem
        have ht'_eq : t' = loB := by omega
        rw [hj'_mem, ht'_eq]
      · rintro rfl
        have hmem : loB ∈ suppB j := Finset.min'_mem _ _
        have hle : loB ≤ q j :=
          Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
        have hdnz := (Finset.mem_filter.mp hmem).2
        simpa [d, hle] using hdnz
    exact ⟨hαβ_ne, hcardA1, hcardB1⟩
  · -- Remaining case: `2 ≤ actA.card ∨ 2 ≤ actB.card` leads to `False`.
    exfalso
    -- Subcase A: `actA.card = 1` and `2 ≤ actB.card`.
    by_cases hA1 : actA.card = 1
    · have hB2 : 2 ≤ actB.card := by have := hactB_ne.card_pos; omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hA1
      have hi : i ∈ actA := by rw [hi_eq]; exact Finset.mem_singleton_self i
      have hi_ne_sub : i - 1 ∉ actA := by
        rw [hi_eq, Finset.mem_singleton]; exact zmod_sub_one_ne_self hm i
      have hi_ne_add : i + 1 ∉ actA := by
        rw [hi_eq, Finset.mem_singleton]; exact zmod_add_one_ne_self hm i
      obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < actB.card)
      -- Every `j ∈ actB` contributes an element of `(α * β).supp` with unique block tag `j`.
      by_cases hC : isCA i
      · rcases hC with ⟨_, hloA, hhiA⟩
        have hc0 : c i 0 ≠ 0 := hloA ▸ hc_min i hi
        have hcont : ∀ j ∈ actB, ∃ k < p i + q j, (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
          intro j hj
          by_cases hCB : isCB j
          · rcases hCB with ⟨_, hloB, _⟩
            have hd0 : d j 0 ≠ 0 := hloB ▸ hd_min j hj
            refine ⟨0, by have := hp i; have := hq j; omega, ?_⟩
            rw [pow_zero, mul_one, hcoeff_corner i j, hc_zero_of_notMem _ hi_ne_sub,
              zero_mul, add_zero]
            exact mul_ne_zero hc0 hd0
          · by_cases hTB : isTB j
            · obtain ⟨k, _, hlt, hnz⟩ := hCT_int i j ⟨hi, hloA, hhiA⟩ (Or.inl hTB)
              exact ⟨k, hlt, hnz⟩
            · by_cases hFB : isFB j
              · obtain ⟨k, _, hlt, hnz⟩ := hCT_int i j ⟨hi, hloA, hhiA⟩ (Or.inr hFB)
                exact ⟨k, hlt, hnz⟩
              · obtain ⟨k, _, hlt, hnz⟩ := hMB_int j hj hCB hTB hFB i hi
                exact ⟨k, hlt, hnz⟩
        obtain ⟨k₁, hlt₁, hnz₁⟩ := hcont j₁ hj₁
        obtain ⟨k₂, hlt₂, hnz₂⟩ := hcont j₂ hj₂
        have heq := huniq_supp _ _ hnz₁ hnz₂
        exact hjne (hsep i j₁ k₁ i j₂ k₂ hlt₁ hlt₂ heq).2.1
      · by_cases hT : isTA i
        · rcases hT with ⟨_, hloA, hhiA⟩
          have hcp : c i (p i) ≠ 0 := hhiA ▸ hc_max i hi
          have hcont : ∀ j ∈ actB,
              (∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0) ∨
              (α * β).coeff (x (i + 1) * y (j + 1)) ≠ 0 := by
            intro j hj
            by_cases hTB : isTB j
            · rcases hTB with ⟨_, _, hhiB⟩
              have hdq : d j (q j) ≠ 0 := hhiB ▸ hd_max j hj
              right
              rw [hcoeff_corner (i + 1) (j + 1), hc_zero_of_notMem _ hi_ne_add, zero_mul, zero_add,
                add_sub_cancel_right, add_sub_cancel_right]
              exact mul_ne_zero hcp hdq
            · left
              by_cases hCB : isCB j
              · exact hTC_int i j ⟨hi, hloA, hhiA⟩ (Or.inl hCB)
              · by_cases hFB : isFB j
                · exact hTC_int i j ⟨hi, hloA, hhiA⟩ (Or.inr hFB)
                · exact hMB_int j hj hCB hTB hFB i hi
          rcases hcont j₁ hj₁ with ⟨k₁, _, hlt₁, hnz₁⟩ | hnz₁ <;>
            rcases hcont j₂ hj₂ with ⟨k₂, _, hlt₂, hnz₂⟩ | hnz₂
          · exact hjne (hsep i j₁ k₁ i j₂ k₂ hlt₁ hlt₂ (huniq_supp _ _ hnz₁ hnz₂)).2.1
          · have heq := huniq_supp _ _ hnz₁ hnz₂
            have heq' : x i * u ^ k₁ * y j₁ = x (i + 1) * u ^ 0 * y (j₂ + 1) := by simpa using heq
            have := hp (i + 1); have := hq (j₂ + 1)
            exact zmod_add_one_ne_self hm i (hsep _ _ _ _ _ _ hlt₁ (by omega) heq').1.symm
          · have heq := huniq_supp _ _ hnz₁ hnz₂
            have heq' : x (i + 1) * u ^ 0 * y (j₁ + 1) = x i * u ^ k₂ * y j₂ := by simpa using heq
            have := hp (i + 1); have := hq (j₁ + 1)
            exact zmod_add_one_ne_self hm i (hsep _ _ _ _ _ _ (by omega) hlt₂ heq').1
          · have heq := huniq_supp _ _ hnz₁ hnz₂
            have heq' : x (i + 1) * u ^ 0 * y (j₁ + 1) = x (i + 1) * u ^ 0 * y (j₂ + 1) := by
              simpa using heq
            have := hp (i + 1); have := hq (j₁ + 1); have := hq (j₂ + 1)
            have hj12 := (hsep _ _ _ _ _ _ (by omega) (by omega) heq').2.1
            exact hjne (add_right_cancel hj12)
        · by_cases hF : isFA i
          · rcases hF with ⟨_, hloA, hhiA⟩
            have hc0 : c i 0 ≠ 0 := hloA ▸ hc_min i hi
            have hcp : c i (p i) ≠ 0 := hhiA ▸ hc_max i hi
            have hFB_contra : ∀ j, isFB j → False := by
              rintro j ⟨hj, hloB, hhiB⟩
              have hd0 : d j 0 ≠ 0 := hloB ▸ hd_min j hj
              have hdq : d j (q j) ≠ 0 := hhiB ▸ hd_max j hj
              have hnz1 : (α * β).coeff (x i * y j) ≠ 0 := by
                rw [hcoeff_corner i j, hc_zero_of_notMem _ hi_ne_sub, zero_mul, add_zero]
                exact mul_ne_zero hc0 hd0
              have hnz2 : (α * β).coeff (x (i + 1) * y (j + 1)) ≠ 0 := by
                rw [hcoeff_corner (i + 1) (j + 1), hc_zero_of_notMem _ hi_ne_add, zero_mul,
                  zero_add, add_sub_cancel_right, add_sub_cancel_right]
                exact mul_ne_zero hcp hdq
              have heq := huniq_supp _ _ hnz1 hnz2
              have heq' : x i * u ^ 0 * y j = x (i + 1) * u ^ 0 * y (j + 1) := by simpa using heq
              have := hp i; have := hq j; have := hp (i + 1); have := hq (j + 1)
              exact zmod_add_one_ne_self hm i (hsep _ _ _ _ _ _ (by omega) (by omega) heq').1.symm
            have hint_j : ∀ j ∈ actB,
                ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
              intro j hj
              by_cases hCB : isCB j
              · exact hFC_int i j ⟨hi, hloA, hhiA⟩ hCB
              · by_cases hTB : isTB j
                · exact hFT_int i j ⟨hi, hloA, hhiA⟩ hTB
                · by_cases hFB : isFB j
                  · exact absurd hFB (hFB_contra j)
                  · exact hMB_int j hj hCB hTB hFB i hi
            exact hno_two_int i j₁ i j₂ (fun h ↦ hjne (congrArg Prod.snd h))
              (hint_j j₁ hj₁) (hint_j j₂ hj₂)
          · exact hno_two_int i j₁ i j₂ (fun h ↦ hjne (congrArg Prod.snd h))
              (hMA_int i hi hC hT hF j₁ hj₁) (hMA_int i hi hC hT hF j₂ hj₂)
    -- Subcase B: `actB.card = 1` and `2 ≤ actA.card`.
    · by_cases hB1 : actB.card = 1
      · have hA2 : 2 ≤ actA.card := by have := hactA_ne.card_pos; omega
        obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hB1
        have hj : j ∈ actB := by rw [hj_eq]; exact Finset.mem_singleton_self j
        have hj_ne_sub : j - 1 ∉ actB := by
          rw [hj_eq, Finset.mem_singleton]; exact zmod_sub_one_ne_self hm j
        have hj_ne_add : j + 1 ∉ actB := by
          rw [hj_eq, Finset.mem_singleton]; exact zmod_add_one_ne_self hm j
        obtain ⟨i₁, hi₁, i₂, hi₂, hine⟩ := Finset.one_lt_card.mp (by omega : 1 < actA.card)
        by_cases hC : isCB j
        · rcases hC with ⟨_, hloB, hhiB⟩
          have hd0 : d j 0 ≠ 0 := hloB ▸ hd_min j hj
          have hcont : ∀ i ∈ actA, ∃ k < p i + q j, (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
            intro i hi
            by_cases hCA : isCA i
            · rcases hCA with ⟨_, hloA, _⟩
              have hc0 : c i 0 ≠ 0 := hloA ▸ hc_min i hi
              refine ⟨0, by have := hp i; have := hq j; omega, ?_⟩
              rw [pow_zero, mul_one, hcoeff_corner i j, hd_zero_of_notMem _ hj_ne_sub,
                mul_zero, add_zero]
              exact mul_ne_zero hc0 hd0
            · by_cases hTA : isTA i
              · obtain ⟨k, _, hlt, hnz⟩ := hTC_int i j hTA (Or.inl ⟨hj, hloB, hhiB⟩)
                exact ⟨k, hlt, hnz⟩
              · by_cases hFA : isFA i
                · obtain ⟨k, _, hlt, hnz⟩ := hFC_int i j hFA ⟨hj, hloB, hhiB⟩
                  exact ⟨k, hlt, hnz⟩
                · obtain ⟨k, _, hlt, hnz⟩ := hMA_int i hi hCA hTA hFA j hj
                  exact ⟨k, hlt, hnz⟩
          obtain ⟨k₁, hlt₁, hnz₁⟩ := hcont i₁ hi₁
          obtain ⟨k₂, hlt₂, hnz₂⟩ := hcont i₂ hi₂
          exact hine (hsep i₁ j k₁ i₂ j k₂ hlt₁ hlt₂ (huniq_supp _ _ hnz₁ hnz₂)).1
        · by_cases hT : isTB j
          · rcases hT with ⟨_, hloB, hhiB⟩
            have hdq : d j (q j) ≠ 0 := hhiB ▸ hd_max j hj
            have hcont : ∀ i ∈ actA,
                (∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0) ∨
                (α * β).coeff (x (i + 1) * y (j + 1)) ≠ 0 := by
              intro i hi
              by_cases hTA : isTA i
              · rcases hTA with ⟨_, _, hhiA⟩
                have hcp : c i (p i) ≠ 0 := hhiA ▸ hc_max i hi
                right
                rw [hcoeff_corner (i + 1) (j + 1), hd_zero_of_notMem _ hj_ne_add, mul_zero,
                  zero_add, add_sub_cancel_right, add_sub_cancel_right]
                exact mul_ne_zero hcp hdq
              · left
                by_cases hCA : isCA i
                · exact hCT_int i j hCA (Or.inl ⟨hj, hloB, hhiB⟩)
                · by_cases hFA : isFA i
                  · exact hFT_int i j hFA ⟨hj, hloB, hhiB⟩
                  · exact hMA_int i hi hCA hTA hFA j hj
            rcases hcont i₁ hi₁ with ⟨k₁, _, hlt₁, hnz₁⟩ | hnz₁ <;>
              rcases hcont i₂ hi₂ with ⟨k₂, _, hlt₂, hnz₂⟩ | hnz₂
            · exact hine (hsep i₁ j k₁ i₂ j k₂ hlt₁ hlt₂ (huniq_supp _ _ hnz₁ hnz₂)).1
            · have heq := huniq_supp _ _ hnz₁ hnz₂
              have heq' : x i₁ * u ^ k₁ * y j = x (i₂ + 1) * u ^ 0 * y (j + 1) := by simpa using heq
              have := hp (i₂ + 1); have := hq (j + 1)
              exact zmod_add_one_ne_self hm j (hsep _ _ _ _ _ _ hlt₁ (by omega) heq').2.1.symm
            · have heq := huniq_supp _ _ hnz₁ hnz₂
              have heq' : x (i₁ + 1) * u ^ 0 * y (j + 1) = x i₂ * u ^ k₂ * y j := by simpa using heq
              have := hp (i₁ + 1); have := hq (j + 1)
              exact zmod_add_one_ne_self hm j (hsep _ _ _ _ _ _ (by omega) hlt₂ heq').2.1
            · have heq := huniq_supp _ _ hnz₁ hnz₂
              have heq' : x (i₁ + 1) * u ^ 0 * y (j + 1) = x (i₂ + 1) * u ^ 0 * y (j + 1) := by
                simpa using heq
              have := hp (i₁ + 1); have := hp (i₂ + 1); have := hq (j + 1)
              exact hine (add_right_cancel (hsep _ _ _ _ _ _ (by omega) (by omega) heq').1)
          · by_cases hF : isFB j
            · rcases hF with ⟨_, hloB, hhiB⟩
              have hd0 : d j 0 ≠ 0 := hloB ▸ hd_min j hj
              have hdq : d j (q j) ≠ 0 := hhiB ▸ hd_max j hj
              have hFA_contra : ∀ i, isFA i → False := by
                rintro i ⟨hi, hloA, hhiA⟩
                have hc0 : c i 0 ≠ 0 := hloA ▸ hc_min i hi
                have hcp : c i (p i) ≠ 0 := hhiA ▸ hc_max i hi
                have hnz1 : (α * β).coeff (x i * y j) ≠ 0 := by
                  rw [hcoeff_corner i j, hd_zero_of_notMem _ hj_ne_sub, mul_zero, add_zero]
                  exact mul_ne_zero hc0 hd0
                have hnz2 : (α * β).coeff (x (i + 1) * y (j + 1)) ≠ 0 := by
                  rw [hcoeff_corner (i + 1) (j + 1), hd_zero_of_notMem _ hj_ne_add, mul_zero,
                    zero_add, add_sub_cancel_right, add_sub_cancel_right]
                  exact mul_ne_zero hcp hdq
                have heq := huniq_supp _ _ hnz1 hnz2
                have heq' : x i * u ^ 0 * y j = x (i + 1) * u ^ 0 * y (j + 1) := by simpa using heq
                have := hp i; have := hq j; have := hp (i + 1); have := hq (j + 1)
                exact zmod_add_one_ne_self hm j
                  (hsep _ _ _ _ _ _ (by omega) (by omega) heq').2.1.symm
              have hint_i : ∀ i ∈ actA,
                  ∃ k, 1 ≤ k ∧ k < p i + q j ∧ (α * β).coeff (x i * u ^ k * y j) ≠ 0 := by
                intro i hi
                by_cases hCA : isCA i
                · exact hCT_int i j hCA (Or.inr ⟨hj, hloB, hhiB⟩)
                · by_cases hTA : isTA i
                  · exact hTC_int i j hTA (Or.inr ⟨hj, hloB, hhiB⟩)
                  · by_cases hFA : isFA i
                    · exact absurd hFA (hFA_contra i)
                    · exact hMA_int i hi hCA hTA hFA j hj
              exact hno_two_int i₁ j i₂ j (fun h ↦ hine (congrArg Prod.fst h))
                (hint_i i₁ hi₁) (hint_i i₂ hi₂)
            · exact hno_two_int i₁ j i₂ j (fun h ↦ hine (congrArg Prod.fst h))
                (hMB_int j hj hC hT hF i₁ hi₁) (hMB_int j hj hC hT hF i₂ hi₂)
      -- Subcase C: `2 ≤ actA.card` AND `2 ≤ actB.card`!
      · have hA2 : 2 ≤ actA.card := by have := hactA_ne.card_pos; omega
        have hB2 : 2 ≤ actB.card := by have := hactB_ne.card_pos; omega
        obtain ⟨ia₁, hia₁, ia₂, hia₂, hiane⟩ := Finset.one_lt_card.mp (by omega : 1 < actA.card)
        obtain ⟨jb₁, hjb₁, jb₂, hjb₂, hjbne⟩ := Finset.one_lt_card.mp (by omega : 1 < actB.card)
        -- No Type M block on either side.
        have hnoMA : ∀ i ∈ actA, isCA i ∨ isTA i ∨ isFA i := by
          intro i hi
          by_contra hnot; push Not at hnot
          exact hno_two_int i jb₁ i jb₂ (fun h ↦ hjbne (congrArg Prod.snd h))
            (hMA_int i hi hnot.1 hnot.2.1 hnot.2.2 jb₁ hjb₁)
            (hMA_int i hi hnot.1 hnot.2.1 hnot.2.2 jb₂ hjb₂)
        have hnoMB : ∀ j ∈ actB, isCB j ∨ isTB j ∨ isFB j := by
          intro j hj
          by_contra hnot; push Not at hnot
          exact hno_two_int ia₁ j ia₂ j (fun h ↦ hiane (congrArg Prod.fst h))
            (hMB_int j hj hnot.1 hnot.2.1 hnot.2.2 ia₁ hia₁)
            (hMB_int j hj hnot.1 hnot.2.1 hnot.2.2 ia₂ hia₂)
        -- Every active `i` and active `j` must be Type F!
        have hnotCA : ∀ i ∈ actA, ¬ isCA i := by
          intro i hi hCA
          -- Cannot have 2 elements of `actB` of type `T ∨ F`; so at least one `j ∈ actB` is `C`.
          -- In fact, ANY `j ∈ actB` cannot be `T ∨ F`... Wait: check directly!
          have hallCB : ∀ j ∈ actB, isCB j := by
            intro j hj
            rcases hnoMB j hj with hCB | hTB | hFB
            · exact hCB
            · -- Then NO other `i' ∈ actA` can be `C` or `F` (gives 2nd interior term with `j`),
              -- all `i' ≠ i` are `T`, and all `j' ≠ j` are `C`, giving a 2nd interior term!
              -- giving `(i', j')` as `(T, C)` = 2nd interior term!
              obtain ⟨i', hi', hi'ne⟩ : ∃ i' ∈ actA, i' ≠ i := by
                by_cases h : ia₁ = i
                · exact ⟨ia₂, hia₂, fun heq ↦ hiane (h.trans heq.symm)⟩
                · exact ⟨ia₁, hia₁, h⟩
              obtain ⟨j', hj', hj'ne⟩ : ∃ j' ∈ actB, j' ≠ j := by
                by_cases h : jb₁ = j
                · exact ⟨jb₂, hjb₂, fun heq ↦ hjbne (h.trans heq.symm)⟩
                · exact ⟨jb₁, hjb₁, h⟩
              have h1 := hCT_int i j hCA (Or.inl hTB)
              rcases hnoMA i' hi' with hC' | hT' | hF'
              · exact absurd (hCT_int i' j hC' (Or.inl hTB))
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
              · rcases hnoMB j' hj' with hCB' | hTB' | hFB'
                · exact absurd (hTC_int i' j' hT' (Or.inl hCB'))
                    (fun h2 ↦ hno_two_int i j i' j'
                      (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
                · exact absurd (hCT_int i j' hCA (Or.inl hTB'))
                    (fun h2 ↦ hno_two_int i j i j' (fun h ↦ hj'ne (congrArg Prod.snd h).symm) h1 h2)
                · exact absurd (hCT_int i j' hCA (Or.inr hFB'))
                    (fun h2 ↦ hno_two_int i j i j' (fun h ↦ hj'ne (congrArg Prod.snd h).symm) h1 h2)
              · exact absurd (hFT_int i' j hF' hTB)
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
            · obtain ⟨i', hi', hi'ne⟩ : ∃ i' ∈ actA, i' ≠ i := by
                by_cases h : ia₁ = i
                · exact ⟨ia₂, hia₂, fun heq ↦ hiane (h.trans heq.symm)⟩
                · exact ⟨ia₁, hia₁, h⟩
              obtain ⟨j', hj', hj'ne⟩ : ∃ j' ∈ actB, j' ≠ j := by
                by_cases h : jb₁ = j
                · exact ⟨jb₂, hjb₂, fun heq ↦ hjbne (h.trans heq.symm)⟩
                · exact ⟨jb₁, hjb₁, h⟩
              have h1 := hCT_int i j hCA (Or.inr hFB)
              rcases hnoMA i' hi' with hC' | hT' | hF'
              · exact absurd (hCT_int i' j hC' (Or.inr hFB))
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
              · exact absurd (hTC_int i' j hT' (Or.inr hFB))
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
              · rcases hnoMB j' hj' with hCB' | hTB' | hFB'
                · exact absurd (hFC_int i' j' hF' hCB')
                    (fun h2 ↦ hno_two_int i j i' j'
                      (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
                · exact absurd (hCT_int i j' hCA (Or.inl hTB'))
                    (fun h2 ↦ hno_two_int i j i j' (fun h ↦ hj'ne (congrArg Prod.snd h).symm) h1 h2)
                · exact absurd (hCT_int i j' hCA (Or.inr hFB'))
                    (fun h2 ↦ hno_two_int i j i j' (fun h ↦ hj'ne (congrArg Prod.snd h).symm) h1 h2)
          -- Now all `j ∈ actB` are Type C, so `d j (q j) = 0` for all `j`!
          have hd_top0 : ∀ j : ZMod m, d j (q j) = 0 := by
            intro j
            by_cases hj : j ∈ actB
            · rcases hallCB j hj with ⟨_, _, hhiB⟩
              by_contra hnz
              have hmem : q j ∈ suppB j :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
              have := Finset.le_max' (suppB j) (q j) hmem
              have := hq j; omega
            · exact hd_zero_of_notMem j hj (q j)
          rcases hCA with ⟨_, hloA, _⟩
          have hc0 : c i 0 ≠ 0 := hloA ▸ hc_min i hi
          have hnz1 : (α * β).coeff (x i * y jb₁) ≠ 0 := by
            rcases hallCB jb₁ hjb₁ with ⟨_, hloB, _⟩
            have hd0 : d jb₁ 0 ≠ 0 := hloB ▸ hd_min jb₁ hjb₁
            rw [hcoeff_corner i jb₁, hd_top0, mul_zero, add_zero]
            exact mul_ne_zero hc0 hd0
          have hnz2 : (α * β).coeff (x i * y jb₂) ≠ 0 := by
            rcases hallCB jb₂ hjb₂ with ⟨_, hloB, _⟩
            have hd0 : d jb₂ 0 ≠ 0 := hloB ▸ hd_min jb₂ hjb₂
            rw [hcoeff_corner i jb₂, hd_top0, mul_zero, add_zero]
            exact mul_ne_zero hc0 hd0
          have heq := huniq_supp _ _ hnz1 hnz2
          have heq' : x i * u ^ 0 * y jb₁ = x i * u ^ 0 * y jb₂ := by simpa using heq
          have := hp i; have := hq jb₁; have := hq jb₂
          exact hjbne (hsep _ _ _ _ _ _ (by omega) (by omega) heq').2.1
        have hnotTA : ∀ i ∈ actA, ¬ isTA i := by
          intro i hi hTA
          have hallTB : ∀ j ∈ actB, isTB j := by
            intro j hj
            rcases hnoMB j hj with hCB | hTB | hFB
            · obtain ⟨i', hi', hi'ne⟩ : ∃ i' ∈ actA, i' ≠ i := by
                by_cases h : ia₁ = i
                · exact ⟨ia₂, hia₂, fun heq ↦ hiane (h.trans heq.symm)⟩
                · exact ⟨ia₁, hia₁, h⟩
              obtain ⟨j', hj', hj'ne⟩ : ∃ j' ∈ actB, j' ≠ j := by
                by_cases h : jb₁ = j
                · exact ⟨jb₂, hjb₂, fun heq ↦ hjbne (h.trans heq.symm)⟩
                · exact ⟨jb₁, hjb₁, h⟩
              have h1 := hTC_int i j hTA (Or.inl hCB)
              rcases hnoMA i' hi' with hC' | hT' | hF'
              · exact absurd hC' (hnotCA i' hi')
              · exact absurd (hTC_int i' j hT' (Or.inl hCB))
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
              · exact absurd (hFC_int i' j hF' hCB)
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
            · exact hTB
            · obtain ⟨i', hi', hi'ne⟩ : ∃ i' ∈ actA, i' ≠ i := by
                by_cases h : ia₁ = i
                · exact ⟨ia₂, hia₂, fun heq ↦ hiane (h.trans heq.symm)⟩
                · exact ⟨ia₁, hia₁, h⟩
              obtain ⟨j', hj', hj'ne⟩ : ∃ j' ∈ actB, j' ≠ j := by
                by_cases h : jb₁ = j
                · exact ⟨jb₂, hjb₂, fun heq ↦ hjbne (h.trans heq.symm)⟩
                · exact ⟨jb₁, hjb₁, h⟩
              have h1 := hTC_int i j hTA (Or.inr hFB)
              rcases hnoMA i' hi' with hC' | hT' | hF'
              · exact absurd hC' (hnotCA i' hi')
              · exact absurd (hTC_int i' j hT' (Or.inr hFB))
                  (fun h2 ↦ hno_two_int i j i' j (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
              · rcases hnoMB j' hj' with hCB' | hTB' | hFB'
                · exact absurd (hTC_int i j' hTA (Or.inl hCB'))
                    (fun h2 ↦ hno_two_int i j i j' (fun h ↦ hj'ne (congrArg Prod.snd h).symm) h1 h2)
                · exact absurd (hFT_int i' j' hF' hTB')
                    (fun h2 ↦ hno_two_int i j i' j'
                      (fun h ↦ hi'ne (congrArg Prod.fst h).symm) h1 h2)
                · exact absurd (hTC_int i j' hTA (Or.inr hFB'))
                    (fun h2 ↦ hno_two_int i j i j' (fun h ↦ hj'ne (congrArg Prod.snd h).symm) h1 h2)
          have hd_bot0 : ∀ j : ZMod m, d j 0 = 0 := by
            intro j
            by_cases hj : j ∈ actB
            · rcases hallTB j hj with ⟨_, hloB, _⟩
              by_contra hnz
              have hmem : 0 ∈ suppB j :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
              have := Finset.min'_le (suppB j) 0 hmem
              have := hq j; omega
            · exact hd_zero_of_notMem j hj 0
          rcases hTA with ⟨_, _, hhiA⟩
          have hcp : c i (p i) ≠ 0 := hhiA ▸ hc_max i hi
          have hnz1 : (α * β).coeff (x (i + 1) * y (jb₁ + 1)) ≠ 0 := by
            rcases hallTB jb₁ hjb₁ with ⟨_, _, hhiB⟩
            have hdq : d jb₁ (q jb₁) ≠ 0 := hhiB ▸ hd_max jb₁ hjb₁
            rw [hcoeff_corner (i + 1) (jb₁ + 1), hd_bot0, mul_zero, zero_add,
              add_sub_cancel_right, add_sub_cancel_right]
            exact mul_ne_zero hcp hdq
          have hnz2 : (α * β).coeff (x (i + 1) * y (jb₂ + 1)) ≠ 0 := by
            rcases hallTB jb₂ hjb₂ with ⟨_, _, hhiB⟩
            have hdq : d jb₂ (q jb₂) ≠ 0 := hhiB ▸ hd_max jb₂ hjb₂
            rw [hcoeff_corner (i + 1) (jb₂ + 1), hd_bot0, mul_zero, zero_add,
              add_sub_cancel_right, add_sub_cancel_right]
            exact mul_ne_zero hcp hdq
          have heq := huniq_supp _ _ hnz1 hnz2
          have heq' : x (i + 1) * u ^ 0 * y (jb₁ + 1) = x (i + 1) * u ^ 0 * y (jb₂ + 1) := by
            simpa using heq
          have := hp (i + 1); have := hq (jb₁ + 1); have := hq (jb₂ + 1)
          exact hjbne (add_right_cancel (hsep _ _ _ _ _ _ (by omega) (by omega) heq').2.1)
        have hallFA : ∀ i ∈ actA, isFA i := fun i hi ↦ by
          rcases hnoMA i hi with hC | hT | hF
          · exact absurd hC (hnotCA i hi)
          · exact absurd hT (hnotTA i hi)
          · exact hF
        have hallFB : ∀ j ∈ actB, isFB j := fun j hj ↦ by
          rcases hnoMB j hj with hC | hT | hF
          · exact absurd (hFC_int ia₂ j (hallFA ia₂ hia₂) hC)
              (fun h2 ↦ hno_two_int ia₁ j ia₂ j (fun h ↦ hiane (congrArg Prod.fst h))
                (hFC_int ia₁ j (hallFA ia₁ hia₁) hC) h2)
          · exact absurd (hFT_int ia₂ j (hallFA ia₂ hia₂) hT)
              (fun h2 ↦ hno_two_int ia₁ j ia₂ j (fun h ↦ hiane (congrArg Prod.fst h))
                (hFT_int ia₁ j (hallFA ia₁ hia₁) hT) h2)
          · exact hF
        -- Corner balance forces `actA × actB` to be invariant under `(i, j) ↦ (i + 1, j + 1)`.
        have hcorner_nz_in : ∀ i j, (i ∈ actA ∧ j ∈ actB) → ¬ (i - 1 ∈ actA ∧ j - 1 ∈ actB) →
            (α * β).coeff (x i * y j) ≠ 0 := by
          rintro i j ⟨hi, hj⟩ hnot
          rcases hallFA i hi with ⟨_, hloA, _⟩
          rcases hallFB j hj with ⟨_, hloB, _⟩
          have hc0 : c i 0 ≠ 0 := hloA ▸ hc_min i hi
          have hd0 : d j 0 ≠ 0 := hloB ▸ hd_min j hj
          rw [hcoeff_corner i j]
          have hprev0 : c (i - 1) (p (i - 1)) * d (j - 1) (q (j - 1)) = 0 := by
            by_cases h1 : i - 1 ∈ actA
            · have h2 : j - 1 ∉ actB := fun h2 ↦ hnot ⟨h1, h2⟩
              rw [hd_zero_of_notMem _ h2, mul_zero]
            · rw [hc_zero_of_notMem _ h1, zero_mul]
          rw [hprev0, add_zero]
          exact mul_ne_zero hc0 hd0
        have hcorner_nz_out : ∀ i j, ¬ (i ∈ actA ∧ j ∈ actB) → (i - 1 ∈ actA ∧ j - 1 ∈ actB) →
            (α * β).coeff (x i * y j) ≠ 0 := by
          rintro i j hnot ⟨hi, hj⟩
          rcases hallFA (i - 1) hi with ⟨_, _, hhiA⟩
          rcases hallFB (j - 1) hj with ⟨_, _, hhiB⟩
          have hcp : c (i - 1) (p (i - 1)) ≠ 0 := hhiA ▸ hc_max (i - 1) hi
          have hdq : d (j - 1) (q (j - 1)) ≠ 0 := hhiB ▸ hd_max (j - 1) hj
          rw [hcoeff_corner i j]
          have hcurr0 : c i 0 * d j 0 = 0 := by
            by_cases h1 : i ∈ actA
            · have h2 : j ∉ actB := fun h2 ↦ hnot ⟨h1, h2⟩
              rw [hd_zero_of_notMem _ h2, mul_zero]
            · rw [hc_zero_of_notMem _ h1, zero_mul]
          rw [hcurr0, zero_add]
          exact mul_ne_zero hcp hdq
        have hshift_closed : ∀ i j, (i ∈ actA ∧ j ∈ actB) → (i + 1 ∈ actA ∧ j + 1 ∈ actB) := by
          intro i j hij
          by_contra hnot
          -- We have an exit `(i+1, j+1)` where `(i, j) ∈ S` and `(i+1, j+1) ∉ S`.
          -- Since the shift `(a, b) ↦ (a+1, b+1)` is a bijection on `ZMod m × ZMod m`,
          -- `S \ shift(S)` is nonempty (has the same cardinality as `shift(S) \ S`!).
          set S : Finset (ZMod m × ZMod m) := actA ×ˢ actB
          let T : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
            { toFun := fun z ↦ (z.1 + 1, z.2 + 1)
              invFun := fun z ↦ (z.1 - 1, z.2 - 1)
              left_inv := fun ⟨a, b⟩ ↦ by simp
              right_inv := fun ⟨a, b⟩ ↦ by simp }
          have hcard_eq : (S.map T.toEmbedding).card = S.card := Finset.card_map _
          have hex_out : (i + 1, j + 1) ∈ (S.map T.toEmbedding) \ S := by
            rw [Finset.mem_sdiff, Finset.mem_map]
            refine ⟨⟨(i, j), Finset.mem_product.mpr hij, rfl⟩,
              fun hm' ↦ hnot (Finset.mem_product.mp hm')⟩
          have hcard_diff : (S \ S.map T.toEmbedding).card = ((S.map T.toEmbedding) \ S).card := by
            have h1 := Finset.card_sdiff_add_card_inter S (S.map T.toEmbedding)
            have h2 := Finset.card_sdiff_add_card_inter (S.map T.toEmbedding) S
            rw [Finset.inter_comm] at h2
            omega
          have hne_in : (S \ S.map T.toEmbedding).Nonempty :=
            Finset.card_pos.mp (by rw [hcard_diff]; exact Finset.card_pos.mpr ⟨_, hex_out⟩)
          obtain ⟨⟨i', j'⟩, hin⟩ := hne_in
          rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_map] at hin
          have hnot_prev : ¬ (i' - 1 ∈ actA ∧ j' - 1 ∈ actB) := by
            intro hprev
            apply hin.2
            refine ⟨(i' - 1, j' - 1), Finset.mem_product.mpr hprev, ?_⟩
            simp [T]
          have hnz1 := hcorner_nz_in i' j' hin.1 hnot_prev
          have hnz2 := hcorner_nz_out (i + 1) (j + 1) hnot (by simpa using hij)
          have heq := huniq_supp _ _ hnz1 hnz2
          have heq' : x i' * u ^ 0 * y j' = x (i + 1) * u ^ 0 * y (j + 1) := by simpa using heq
          have := hp i'; have := hq j'; have := hp (i + 1); have := hq (j + 1)
          obtain ⟨hi_eq', hj_eq', _⟩ := hsep _ _ _ _ _ _ (by omega) (by omega) heq'
          exact hnot ⟨hi_eq' ▸ hin.1.1, hj_eq' ▸ hin.1.2⟩
        -- Since `actA × actB` is nonempty and shift-invariant, every `i, j` is active.
        have hallA : ∀ i : ZMod m, i ∈ actA := by
          have hstep : ∀ k : ℕ, ia₁ + (k : ZMod m) ∈ actA ∧ jb₁ + (k : ZMod m) ∈ actB := by
            intro k
            induction k with
            | zero => simpa using And.intro hia₁ hjb₁
            | succ k ih =>
              have := hshift_closed _ _ ih
              simpa [Nat.cast_succ, add_assoc] using this
          intro i
          have h1 := (hstep (i - ia₁).val).1
          rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1
        have hallB : ∀ j : ZMod m, j ∈ actB := by
          have hstep : ∀ k : ℕ, ia₁ + (k : ZMod m) ∈ actA ∧ jb₁ + (k : ZMod m) ∈ actB := by
            intro k
            induction k with
            | zero => simpa using And.intro hia₁ hjb₁
            | succ k ih =>
              have := hshift_closed _ _ ih
              simpa [Nat.cast_succ, add_assoc] using this
          intro j
          have h1 := (hstep (j - jb₁).val).2
          rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1
        -- Every `i, j` is Type F, so `c i 0 ≠ 0, c i (p i) ≠ 0, d j 0 ≠ 0, d j (q j) ≠ 0`.
        have hc0_ne : ∀ i : ZMod m, c i 0 ≠ 0 := fun i ↦ by
          rcases hallFA i (hallA i) with ⟨_, hlo, _⟩
          exact hlo ▸ hc_min i (hallA i)
        have hcp_ne : ∀ i : ZMod m, c i (p i) ≠ 0 := fun i ↦ by
          rcases hallFA i (hallA i) with ⟨_, _, hhi⟩
          exact hhi ▸ hc_max i (hallA i)
        have hd0_ne : ∀ j : ZMod m, d j 0 ≠ 0 := fun j ↦ by
          rcases hallFB j (hallB j) with ⟨_, hlo, _⟩
          exact hlo ▸ hd_min j (hallB j)
        have hdq_ne : ∀ j : ZMod m, d j (q j) ≠ 0 := fun j ↦ by
          rcases hallFB j (hallB j) with ⟨_, _, hhi⟩
          exact hhi ▸ hd_max j (hallB j)
        -- Pick anchor `(i₀, j₀)` with `p i₀ = 1, q j₀ = 1`, and `(i, j)` with `p i ≥ 2, q j ≥ 2`
        -- avoiding the at-most-one nonzero coordinate of `α * β`!
        obtain ⟨i₀, j₀, hpi₀, hqj₀⟩ := hanchor
        obtain ⟨i₁, i₂, hi12, hpi₁, hpi₂⟩ := hge2A
        obtain ⟨j₁, j₂, hj12, hqj₁, hqj₂⟩ := hge2B
        -- There exists `i ∈ {i₁, i₂}` such that NO `(i, j', k)` (`1 ≤ k < p i + q j'`) is nonzero!
        have hex_i : ∃ i : ZMod m, 2 ≤ p i ∧
            ∀ (j' : ZMod m) (k : ℕ), 1 ≤ k → k < p i + q j' → conv i j' k = 0 := by
          by_cases h1 : ∀ (j' : ZMod m) (k : ℕ), 1 ≤ k → k < p i₁ + q j' → conv i₁ j' k = 0
          · exact ⟨i₁, hpi₁, h1⟩
          · push Not at h1
            obtain ⟨j', k', hk1, hklt, hnz'⟩ := h1
            refine ⟨i₂, hpi₂, fun j'' k'' hk1'' hklt'' ↦ ?_⟩
            by_contra hnz''
            have h1' : (α * β).coeff (x i₁ * u ^ k' * y j') ≠ 0 := by
              rw [hcoeff_int i₁ j' k' hk1 hklt]; exact hnz'
            have h2' : (α * β).coeff (x i₂ * u ^ k'' * y j'') ≠ 0 := by
              rw [hcoeff_int i₂ j'' k'' hk1'' hklt'']; exact hnz''
            exact hi12 (hsep i₁ j' k' i₂ j'' k'' hklt hklt'' (huniq_supp _ _ h1' h2')).1
        -- Similarly, pick `j ∈ {j₁, j₂}` with no nonzero `(i', j, k)` (`1 ≤ k < p i' + q j`).
        have hex_j : ∃ j : ZMod m, 2 ≤ q j ∧
            ∀ (i' : ZMod m) (k : ℕ), 1 ≤ k → k < p i' + q j → conv i' j k = 0 := by
          by_cases h1 : ∀ (i' : ZMod m) (k : ℕ), 1 ≤ k → k < p i' + q j₁ → conv i' j₁ k = 0
          · exact ⟨j₁, hqj₁, h1⟩
          · push Not at h1
            obtain ⟨i', k', hk1, hklt, hnz'⟩ := h1
            refine ⟨j₂, hqj₂, fun i'' k'' hk1'' hklt'' ↦ ?_⟩
            by_contra hnz''
            have h1' : (α * β).coeff (x i' * u ^ k' * y j₁) ≠ 0 := by
              rw [hcoeff_int i' j₁ k' hk1 hklt]; exact hnz'
            have h2' : (α * β).coeff (x i'' * u ^ k'' * y j₂) ≠ 0 := by
              rw [hcoeff_int i'' j₂ k'' hk1'' hklt'']; exact hnz''
            exact hj12 (hsep i' j₁ k' i'' j₂ k'' hklt hklt'' (huniq_supp _ _ h1' h2')).2.1
        obtain ⟨i, hpi2, hzero_i⟩ := hex_i
        obtain ⟨j, hqj2, hzero_j⟩ := hex_j
        -- Extract the 5 vanishing convolution equations from `(i, j₀)`, `(i₀, j)`, and `(i, j)`.
        have heq_ij0_1 : c i 0 * d j₀ 1 + c i 1 * d j₀ 0 = 0 := by
          have h := hzero_i j₀ 1 (by omega) (by omega)
          simpa [conv, Finset.sum_range_succ] using h
        have heq_ij0_2 : c i 0 * d j₀ 2 + c i 1 * d j₀ 1 + c i 2 * d j₀ 0 = 0 := by
          have h := hzero_i j₀ 2 (by omega) (by omega)
          simpa [conv, Finset.sum_range_succ] using h
        have hd_j0_2 : d j₀ 2 = 0 := hd_gt j₀ 2 (by omega)
        rw [hd_j0_2, mul_zero, zero_add] at heq_ij0_2
        have heq_i0j_1 : c i₀ 0 * d j 1 + c i₀ 1 * d j 0 = 0 := by
          have h := hzero_j i₀ 1 (by omega) (by omega)
          simpa [conv, Finset.sum_range_succ] using h
        have heq_i0j_2 : c i₀ 0 * d j 2 + c i₀ 1 * d j 1 + c i₀ 2 * d j 0 = 0 := by
          have h := hzero_j i₀ 2 (by omega) (by omega)
          simpa [conv, Finset.sum_range_succ] using h
        have hc_i0_2 : c i₀ 2 = 0 := hc_gt i₀ 2 (by omega)
        rw [hc_i0_2, zero_mul, add_zero] at heq_i0j_2
        have heq_ij_1 : c i 0 * d j 1 + c i 1 * d j 0 = 0 := by
          have h := hzero_i j 1 (by omega) (by omega)
          simpa [conv, Finset.sum_range_succ] using h
        have heq_ij_2 : c i 0 * d j 2 + c i 1 * d j 1 + c i 2 * d j 0 = 0 := by
          have h := hzero_i j 2 (by omega) (by omega)
          simpa [conv, Finset.sum_range_succ] using h
        -- From `(i, j₀)`, `(i₀, j)`, and `(i, j)` at degree 1, deduce the cross relation.
        -- Actually `c i 1 * d j₀ 0 = -c i 0 * d j₀ 1` and `c i₀ 0 * d j 1 = -c i₀ 1 * d j 0`.
        have hrel1 : c i 1 * d j₀ 0 = -(c i 0 * d j₀ 1) := eq_neg_of_add_eq_zero_right heq_ij0_1
        have hrel2 : c i 2 * d j₀ 0 = -(c i 1 * d j₀ 1) := eq_neg_of_add_eq_zero_right heq_ij0_2
        have hrel3 : c i₀ 0 * d j 1 = -(c i₀ 1 * d j 0) := eq_neg_of_add_eq_zero_left heq_i0j_1
        have hrel4 : c i₀ 0 * d j 2 = -(c i₀ 1 * d j 1) := eq_neg_of_add_eq_zero_left heq_i0j_2
        have hcross_prod : (c i₀ 0 * d j₀ 1 + c i₀ 1 * d j₀ 0) * (c i 0 * d j 0) = 0 := by
          calc (c i₀ 0 * d j₀ 1 + c i₀ 1 * d j₀ 0) * (c i 0 * d j 0)
              = -(c i₀ 0 * (-(c i 0 * d j₀ 1)) * d j 0) -
                  (c i 0 * (-(c i₀ 1 * d j 0)) * d j₀ 0) := by ring
            _ = -(c i₀ 0 * (c i 1 * d j₀ 0) * d j 0) -
                  (c i 0 * (c i₀ 0 * d j 1) * d j₀ 0) := by rw [← hrel1, ← hrel3]
            _ = -(c i₀ 0 * d j₀ 0) * (c i 0 * d j 1 + c i 1 * d j 0) := by ring
            _ = 0 := by rw [heq_ij_1, mul_zero]
        have hcross : c i₀ 1 * d j₀ 0 = -(c i₀ 0 * d j₀ 1) := by
          have h0 : c i₀ 0 * d j₀ 1 + c i₀ 1 * d j₀ 0 = 0 := by
            rcases mul_eq_zero.mp hcross_prod with h1 | h2
            · exact h1
            · exact absurd h2 (mul_ne_zero (hc0_ne i) (hd0_ne j))
          exact eq_neg_of_add_eq_zero_right h0
        -- Now compute `(c i₀ 0)^2 * (d j₀ 0)^2 * (c i 0 * d j 2 + c i 1 * d j 1 + c i 2 * d j 0)`!
        have hdeg2_eval : (c i₀ 0 * d j₀ 1) ^ 2 * (c i 0 * d j 0) = 0 := by
          have hstep1 : c i 2 * d j₀ 0 ^ 2 = c i 0 * d j₀ 1 ^ 2 := by
            calc c i 2 * d j₀ 0 ^ 2 = (c i 2 * d j₀ 0) * d j₀ 0 := by ring
              _ = -(c i 1 * d j₀ 1) * d j₀ 0 := by rw [hrel2]
              _ = -(c i 1 * d j₀ 0) * d j₀ 1 := by ring
              _ = -(-(c i 0 * d j₀ 1)) * d j₀ 1 := by rw [hrel1]
              _ = c i 0 * d j₀ 1 ^ 2 := by ring
          have hstep2 : c i₀ 0 ^ 2 * d j 2 = c i₀ 1 ^ 2 * d j 0 := by
            calc c i₀ 0 ^ 2 * d j 2 = c i₀ 0 * (c i₀ 0 * d j 2) := by ring
              _ = c i₀ 0 * (-(c i₀ 1 * d j 1)) := by rw [hrel4]
              _ = -c i₀ 1 * (c i₀ 0 * d j 1) := by ring
              _ = -c i₀ 1 * (-(c i₀ 1 * d j 0)) := by rw [hrel3]
              _ = c i₀ 1 ^ 2 * d j 0 := by ring
          have hcomb : (c i₀ 0 * d j₀ 0) ^ 2 *
              (c i 0 * d j 2 + c i 1 * d j 1 + c i 2 * d j 0) =
              (c i₀ 0 * d j₀ 1) ^ 2 * (c i 0 * d j 0) := by
            calc (c i₀ 0 * d j₀ 0) ^ 2 *
                  (c i 0 * d j 2 + c i 1 * d j 1 + c i 2 * d j 0)
                = d j₀ 0 ^ 2 * c i 0 * (c i₀ 0 ^ 2 * d j 2) +
                    c i₀ 0 * d j₀ 0 * (c i 1 * d j₀ 0) * (c i₀ 0 * d j 1) +
                    c i₀ 0 ^ 2 * (c i 2 * d j₀ 0 ^ 2) * d j 0 := by ring
              _ = d j₀ 0 ^ 2 * c i 0 * (c i₀ 1 ^ 2 * d j 0) +
                    c i₀ 0 * d j₀ 0 * (-(c i 0 * d j₀ 1)) * (-(c i₀ 1 * d j 0)) +
                    c i₀ 0 ^ 2 * (c i 0 * d j₀ 1 ^ 2) * d j 0 := by
                  rw [hstep2, hrel1, hrel3, hstep1]
              _ = ((c i₀ 1 * d j₀ 0) ^ 2 + (c i₀ 0 * d j₀ 1) * (c i₀ 1 * d j₀ 0) +
                    (c i₀ 0 * d j₀ 1) ^ 2) * (c i 0 * d j 0) := by ring
              _ = ((-(c i₀ 0 * d j₀ 1)) ^ 2 + (c i₀ 0 * d j₀ 1) * (-(c i₀ 0 * d j₀ 1)) +
                    (c i₀ 0 * d j₀ 1) ^ 2) * (c i 0 * d j 0) := by rw [hcross]
              _ = (c i₀ 0 * d j₀ 1) ^ 2 * (c i 0 * d j 0) := by ring
          rw [← hcomb, heq_ij_2, mul_zero]
        have hdj01_ne : d j₀ 1 ≠ 0 := hqj₀ ▸ hdq_ne j₀
        have hnz : (c i₀ 0 * d j₀ 1) ^ 2 * (c i 0 * d j 0) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (hc0_ne i₀) hdj01_ne))
            (mul_ne_zero (hc0_ne i) (hd0_ne j))
        exact hnz hdeg2_eval

end BlockSystem

/-! ### Section 3: `twoCycleBlock_polynomialRigidity_no_unit_or_zd` -/

/-- Headline 4: abstract two-cycle block-polynomial rigidity over every integral domain `R` and
every translate `(g A, B h)`. -/
theorem twoCycleBlock_polynomialRigidity_no_unit_or_zd
    {R G : Type*} [CommRing R] [IsDomain R] [Group G]
    (m : ℕ) (hm : 3 ≤ m) (u : G)
    (x y : ZMod m → G) (p q : ZMod m → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hq : ∀ j, 1 ≤ q j)
    (hglue : ∀ i j : ZMod m, x (i + 1) * y (j + 1) = x i * u ^ (p i + q j) * y j)
    (hsep : ∀ i₁ j₁ k₁ i₂ j₂ k₂,
      k₁ < p i₁ + q j₁ → k₂ < p i₂ + q j₂ →
      x i₁ * u ^ k₁ * y j₁ = x i₂ * u ^ k₂ * y j₂ →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂)
    (hanchor : ∃ i₀ j₀ : ZMod m, p i₀ = 1 ∧ q j₀ = 1)
    (hge2A : ∃ i₁ i₂ : ZMod m, i₁ ≠ i₂ ∧ 2 ≤ p i₁ ∧ 2 ≤ p i₂)
    (hge2B : ∃ j₁ j₂ : ZMod m, j₁ ≠ j₂ ∧ 2 ≤ q j₁ ∧ 2 ≤ q j₂)
    (g h : G) (α β : MonoidAlgebra R G)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hsuppA : (α.coeff.support : Set G) ⊆ (g * ·) '' blockA x u p)
    (hsuppB : (β.coeff.support : Set G) ⊆ (· * h) '' blockB y u q) :
    α * β ≠ 0 ∧
    ((2 ≤ α.coeff.support.card ∨ 2 ≤ β.coeff.support.card) →
      2 ≤ (α * β).coeff.support.card) := by
  let α' : MonoidAlgebra R G := MonoidAlgebra.single g⁻¹ 1 * α
  let β' : MonoidAlgebra R G := β * MonoidAlgebra.single h⁻¹ 1
  have hα' : α' ≠ 0 := by
    intro h0
    apply hα
    calc α = MonoidAlgebra.single g (1 : R) * α' := by
          simp [α', ← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
      _ = 0 := by rw [h0, mul_zero]
  have hβ' : β' ≠ 0 := by
    intro h0
    apply hβ
    calc β = β' * MonoidAlgebra.single h (1 : R) := by
          simp [β', mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
      _ = 0 := by rw [h0, zero_mul]
  have hsuppA' : (α'.coeff.support : Set G) ⊆ blockA x u p := by
    intro z hz
    rw [Finset.mem_coe, Finsupp.mem_support_iff,
      MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv] at hz
    obtain ⟨w, hw, hgw⟩ := hsuppA (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hz))
    have : z = w := mul_left_cancel hgw.symm
    exact this ▸ hw
  have hsuppB' : (β'.coeff.support : Set G) ⊆ blockB y u q := by
    intro z hz
    rw [Finset.mem_coe, Finsupp.mem_support_iff,
      MonoidAlgebra.coeff_mul_single_apply, mul_one, inv_inv] at hz
    obtain ⟨w, hw, hwh⟩ := hsuppB (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hz))
    have : z = w := mul_right_cancel hwh.symm
    exact this ▸ hw
  have hprod_eq : α' * β' = MonoidAlgebra.single g⁻¹ 1 * (α * β) * MonoidAlgebra.single h⁻¹ 1 := by
    simp [α', β', mul_assoc]
  have hcard_prod : (α' * β').coeff.support.card = (α * β).coeff.support.card := by
    rw [hprod_eq, support_card_mul_single, support_card_single_mul]
  have hcardA : α'.coeff.support.card = α.coeff.support.card := support_card_single_mul g⁻¹ α
  have hcardB : β'.coeff.support.card = β.coeff.support.card := support_card_mul_single h⁻¹ β
  constructor
  · intro h0
    have hle1 : (α' * β').coeff.support.card ≤ 1 := by
      rw [hcard_prod, h0, MonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.card_empty]
      omega
    have hne := (core_rigidity hm u x y p q hp hq hglue hsep hanchor hge2A hge2B α' β'
      hα' hβ' hsuppA' hsuppB' hle1).1
    rw [hprod_eq, h0, mul_zero, zero_mul] at hne
    exact hne rfl
  · intro h2
    by_contra hlt2
    have hle1 : (α' * β').coeff.support.card ≤ 1 := by rw [hcard_prod]; omega
    obtain ⟨_, hA1, hB1⟩ := core_rigidity hm u x y p q hp hq hglue hsep hanchor hge2A hge2B
      α' β' hα' hβ' hsuppA' hsuppB' hle1
    omega

end C0Units2.TwoCycleRigidity
