/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.Promislow
public import Order.Units.CharZero.MurrayPoly
import Mathlib.Tactic.Ring

/-!
# Coset-Slice Computations for Murray's 7-Polynomial Ansatz

This module provides the `z`-Laurent slice projection `evalSlice` and computes the individual
coset slices of `gardamDual (murrayElem f₁ … f₇) * murrayElem f₁ … f₇` used by `Units0.Murray`.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra LaurentPolynomial Units0

open Finset MonoidAlgebra LaurentPolynomial Units0

/-! ### 1. Coset-slice placement `placeZ` and normal form of `murrayElem` -/

/-- Place a `z`-Laurent polynomial `f` at the `(x^i y^j σ(a, b))` coset slice of `K[P]`. -/
noncomputable def placeZ {K : Type*} [CommRing K] (i j : ℤ) (a b : Bool)
    (f : LaurentPolynomial K) : MonoidAlgebra K PromislowGroup :=
  f.coeff.sum fun k r => MonoidAlgebra.single ⟨i, j, k, a, b⟩ r

lemma coeff_placeZ {K : Type*} [CommRing K] (i j : ℤ) (a b : Bool)
    (f : LaurentPolynomial K) (g : PromislowGroup) :
    (placeZ i j a b f).coeff g =
      if i = g.x ∧ j = g.y ∧ a = g.ca ∧ b = g.cb then f.coeff g.z else 0 := by
  classical
  dsimp only [placeZ, Finsupp.sum]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hmatch : i = g.x ∧ j = g.y ∧ a = g.ca ∧ b = g.cb
  · rw [ite_eq_left hmatch]
    rcases hmatch with ⟨rfl, rfl, rfl, rfl⟩
    by_cases hm : g.z ∈ f.coeff.support
    · rw [Finset.sum_eq_single g.z]
      · simp
      · intro k _ hne
        have : (⟨g.x, g.y, k, g.ca, g.cb⟩ : PromislowGroup) ≠ g := fun heq =>
          hne (congrArg PromislowGroup.z heq)
        rw [ite_eq_right this]
      · intro hn; exact (hn hm).elim
    · rw [Finset.sum_eq_zero]
      · exact (by simpa [Finsupp.mem_support_iff] using hm : f.coeff g.z = 0).symm
      · intro k hk
        have : (⟨g.x, g.y, k, g.ca, g.cb⟩ : PromislowGroup) ≠ g := fun heq =>
          hm (congrArg PromislowGroup.z heq ▸ hk)
        rw [ite_eq_right this]
  · rw [ite_eq_right hmatch]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : (⟨i, j, k, a, b⟩ : PromislowGroup) ≠ g := fun heq =>
      hmatch ⟨congrArg PromislowGroup.x heq, congrArg PromislowGroup.y heq,
        congrArg PromislowGroup.ca heq, congrArg PromislowGroup.cb heq⟩
    rw [ite_eq_right this]

private lemma placeZ_add {K : Type*} [CommRing K] (i j : ℤ) (a b : Bool)
    (f g : LaurentPolynomial K) :
    placeZ i j a b (f + g) = placeZ i j a b f + placeZ i j a b g := by
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_placeZ, coeff_placeZ, coeff_placeZ]
  split_ifs <;> simp

private lemma placeZ_neg {K : Type*} [CommRing K] (i j : ℤ) (a b : Bool)
    (f : LaurentPolynomial K) :
    placeZ i j a b (-f) = -placeZ i j a b f := by
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_placeZ, coeff_placeZ]
  split_ifs <;> simp

private lemma placeZ_mul_placeZ {K : Type*} [CommRing K]
    (i₁ j₁ : ℤ) (a₁ b₁ : Bool) (f : LaurentPolynomial K)
    (i₂ j₂ : ℤ) (a₂ b₂ : Bool) (g : LaurentPolynomial K) :
    placeZ i₁ j₁ a₁ b₁ f * placeZ i₂ j₂ a₂ b₂ g =
      let r := PromislowGroup.act a₁ b₁ i₂ j₂ 0
      let c := PromislowGroup.cocycle a₁ b₁ a₂ b₂
      placeZ (i₁ + r.1 + c.1) (j₁ + r.2.1 + c.2.1) (xor a₁ a₂) (xor b₁ b₂)
        (LaurentPolynomial.T c.2.2 * f * (if a₁ = b₁ then g else starZ g)) := by
  classical
  dsimp only
  set r := PromislowGroup.act a₁ b₁ i₂ j₂ 0
  set c := PromislowGroup.cocycle a₁ b₁ a₂ b₂
  -- Expand LHS using `placeZ` definition as finite sums of `single`.
  have h1 : placeZ i₁ j₁ a₁ b₁ f * placeZ i₂ j₂ a₂ b₂ g =
      ∑ k₁ ∈ f.coeff.support, ∑ k₂ ∈ g.coeff.support,
        MonoidAlgebra.single (⟨i₁, j₁, k₁, a₁, b₁⟩ * ⟨i₂, j₂, k₂, a₂, b₂⟩)
          (f.coeff k₁ * g.coeff k₂) := by
    dsimp only [placeZ, Finsupp.sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [MonoidAlgebra.single_mul_single]
  have hmul_g : ∀ k₁ k₂ : ℤ,
      (⟨i₁, j₁, k₁, a₁, b₁⟩ : PromislowGroup) * ⟨i₂, j₂, k₂, a₂, b₂⟩ =
      ⟨i₁ + r.1 + c.1, j₁ + r.2.1 + c.2.1,
        k₁ + (if a₁ = b₁ then k₂ else -k₂) + c.2.2, xor a₁ a₂, xor b₁ b₂⟩ := by
    intro k₁ k₂
    change PromislowGroup.mul _ _ = _
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp only [r, c, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle,
        Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [h1, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, hmul_g,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [coeff_placeZ]
  by_cases hm : i₁ + r.1 + c.1 = x.x ∧ j₁ + r.2.1 + c.2.1 = x.y ∧
      xor a₁ a₂ = x.ca ∧ xor b₁ b₂ = x.cb
  · rw [ite_eq_left hm]
    have heq_cond : ∀ k₁ k₂ : ℤ,
        ((⟨i₁ + r.1 + c.1, j₁ + r.2.1 + c.2.1,
          k₁ + (if a₁ = b₁ then k₂ else -k₂) + c.2.2, xor a₁ a₂, xor b₁ b₂⟩ :
            PromislowGroup) = x) ↔
        k₁ + (if a₁ = b₁ then k₂ else -k₂) + c.2.2 = x.z := by
      intro k₁ k₂
      constructor
      · intro h; exact congrArg PromislowGroup.z h
      · intro hz
        exact PromislowGroup.ext hm.1 hm.2.1 hz hm.2.2.1 hm.2.2.2
    simp_rw [heq_cond]
    -- Compute RHS `(T c.2.2 * f * g').coeff x.z`.
    set g' : LaurentPolynomial K := if a₁ = b₁ then g else starZ g
    have hrhs : (LaurentPolynomial.T c.2.2 * f * g').coeff x.z =
        ∑ k₁ ∈ f.coeff.support, ∑ k₂ ∈ g'.coeff.support,
          if k₁ + k₂ + c.2.2 = x.z then f.coeff k₁ * g'.coeff k₂ else 0 := by
      rw [mul_assoc, coeff_T_mul_eq]
      rw [AddMonoidAlgebra.mul_def]
      simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      have hiff : (k₁ + k₂ = x.z - c.2.2) ↔ (k₁ + k₂ + c.2.2 = x.z) := by omega
      by_cases h : k₁ + k₂ + c.2.2 = x.z
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    rw [hrhs]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    by_cases hab : a₁ = b₁
    · simp only [hab, ↓reduceIte, g']
    · simp only [hab, ↓reduceIte, g']
      refine Finset.sum_nbij' (fun k₂ => -k₂) (fun k₂ => -k₂) ?_ ?_ (fun _ _ => neg_neg _)
        (fun _ _ => neg_neg _) ?_
      · intro k₂ hk₂
        simp only [Finsupp.mem_support_iff] at hk₂ ⊢
        change (starZ g).coeff (-k₂) ≠ 0
        rw [coeff_starZ, neg_neg]; exact hk₂
      · intro k₂ hk₂
        simp only [Finsupp.mem_support_iff] at hk₂ ⊢
        change (starZ g).coeff k₂ ≠ 0 at hk₂
        rw [coeff_starZ] at hk₂; exact hk₂
      · intro k₂ _
        rw [coeff_starZ, neg_neg]
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => ?_
    have hne : (⟨i₁ + r.1 + c.1, j₁ + r.2.1 + c.2.1,
        k₁ + (if a₁ = b₁ then k₂ else -k₂) + c.2.2, xor a₁ a₂, xor b₁ b₂⟩ :
          PromislowGroup) ≠ x := fun h =>
      hm ⟨congrArg PromislowGroup.x h, congrArg PromislowGroup.y h,
        congrArg PromislowGroup.ca h, congrArg PromislowGroup.cb h⟩
    rw [ite_eq_right hne]

private lemma gardamDual_add {K : Type*} [CommRing K] (α β : MonoidAlgebra K PromislowGroup) :
    PromislowGroup.gardamDual (α + β) =
      PromislowGroup.gardamDual α + PromislowGroup.gardamDual β := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_gardamDual, coeff_gardamDual,
    coeff_gardamDual, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

private lemma gardamDual_placeZ {K : Type*} [CommRing K] (i j : ℤ) (a b : Bool)
    (f : LaurentPolynomial K) :
    PromislowGroup.gardamDual (placeZ i j a b f) =
      match a, b with
      | false, false => placeZ (i - 1) (-j) false false (starZ f)
      | true, false => placeZ (i - 1) j true false (-f)
      | false, true => placeZ i (j - 1) false true (-f)
      | true, true => placeZ i (-j) true true (LaurentPolynomial.T (-1) * starZ f) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rcases g with ⟨gx, gy, gz, ga, gb⟩
  rw [coeff_gardamDual, coeff_placeZ]
  cases a <;> cases b <;> cases ga <;> cases gb <;>
    simp only [PromislowGroup.gardamDualSign, gardamDualMapInv, coeff_placeZ,
      coeff_starZ, coeff_T_mul_eq]
  all_goals try (simp; done)
  · by_cases h : i = gx + 1 ∧ j = -gy
    · simp [h]
    · have h' : ¬ (i - 1 = gx ∧ -j = gy) := by omega
      simp [h, h']
  · by_cases h : i = gx ∧ j = gy + 1
    · simp [h, AddMonoidAlgebra.coeff_neg]
    · have h' : ¬ (i = gx ∧ j - 1 = gy) := by omega
      simp [h, h']
  · by_cases h : i = gx + 1 ∧ j = gy
    · simp [h, AddMonoidAlgebra.coeff_neg]
    · have h' : ¬ (i - 1 = gx ∧ j = gy) := by omega
      simp [h, h']
  · by_cases h : i = gx ∧ j = -gy
    · simp [h]; congr 1; omega
    · have h' : ¬ (i = gx ∧ -j = gy) := by omega
      simp [h, h']

/-- Explicit `placeZ` normal form of `PromislowGroup.murrayElem f₁ … f₇`. -/
lemma murrayElem_eq_placeZ {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇ =
      (placeZ 0 0 false false f₁ + placeZ 1 0 false false f₁ +
        placeZ 0 1 false false f₁ + placeZ 1 1 false false f₁) +
      (placeZ (-1) 0 true false f₂ + placeZ 0 0 true false (f₂ + f₃) +
        placeZ 0 (-1) true false (f₂ + f₃) + placeZ 1 (-1) true false f₂) +
      (placeZ 1 0 false true (f₄ + f₅) + placeZ 0 1 false true f₄ +
        placeZ 1 (-1) false true f₄ + placeZ 0 0 false true (f₄ + f₅)) +
      (placeZ 1 0 true true f₆ + placeZ (-1) 0 true true f₆ +
        placeZ 0 1 true true f₆ + placeZ 0 (-1) true true f₆ +
        placeZ 0 0 true true (4 * f₆ + f₇)) := by
  have hembed : ∀ f : LaurentPolynomial K, PromislowGroup.embedZ f = placeZ 0 0 false false f := by
    intro f
    apply MonoidAlgebra.coeff_injective
    ext g
    dsimp only [PromislowGroup.embedZ, placeZ, Finsupp.sum]
    have hz : ∀ k : ℤ, PromislowGroup.genZ ^ k = ⟨0, 0, k, false, false⟩ := fun k => by
      have hnat : ∀ n : ℕ, PromislowGroup.genZ ^ n = ⟨0, 0, n, false, false⟩ := fun n => by
        simpa [PromislowGroup.genZ] using promislow_trans_pow 0 0 1 n
      cases k with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        rw [zpow_negSucc, hnat (n + 1)]
        change PromislowGroup.inv _ = _
        simp only [PromislowGroup.inv, PromislowGroup.act, PromislowGroup.cocycle]
        refine PromislowGroup.ext rfl rfl ?_ rfl rfl
        dsimp only; omega
    simp_rw [hz]
  have hsingle : ∀ (i j : ℤ) (a b : Bool),
      MonoidAlgebra.single (⟨i, j, 0, a, b⟩ : PromislowGroup) (1 : K) =
        placeZ i j a b 1 := by
    intro i j a b
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [coeff_placeZ, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : (⟨i, j, 0, a, b⟩ : PromislowGroup) = g
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases hm : i = g.x ∧ j = g.y ∧ a = g.ca ∧ b = g.cb
      · rw [ite_eq_left hm]
        have hzne : g.z ≠ 0 := fun hz0 =>
          h (PromislowGroup.ext hm.1 hm.2.1 hz0.symm hm.2.2.1 hm.2.2.2)
        have h1 : (1 : LaurentPolynomial K).coeff g.z = 0 := by
          rw [← LaurentPolynomial.T_zero, coeff_T_eq, ite_eq_right (Ne.symm hzne)]
        exact h1.symm
      · rw [ite_eq_right hm]
  dsimp only [PromislowGroup.murrayElem]
  rw [hembed, hembed, hembed, hembed, hembed, hembed, hembed]
  have h1 : (1 : MonoidAlgebra K PromislowGroup) = placeZ 0 0 false false 1 := by
    rw [MonoidAlgebra.one_def]; exact hsingle 0 0 false false
  have hX : MonoidAlgebra.single PromislowGroup.genX (1 : K) = placeZ 1 0 false false 1 :=
    hsingle 1 0 false false
  have hXi : MonoidAlgebra.single PromislowGroup.genX⁻¹ (1 : K) = placeZ (-1) 0 false false 1 := by
    change MonoidAlgebra.single (PromislowGroup.inv PromislowGroup.genX) 1 = _
    exact hsingle (-1) 0 false false
  have hY : MonoidAlgebra.single PromislowGroup.genY (1 : K) = placeZ 0 1 false false 1 :=
    hsingle 0 1 false false
  have hYi : MonoidAlgebra.single PromislowGroup.genY⁻¹ (1 : K) = placeZ 0 (-1) false false 1 := by
    change MonoidAlgebra.single (PromislowGroup.inv PromislowGroup.genY) 1 = _
    exact hsingle 0 (-1) false false
  have hA : MonoidAlgebra.single PromislowGroup.genA (1 : K) = placeZ 0 0 true false 1 :=
    hsingle 0 0 true false
  have hB : MonoidAlgebra.single PromislowGroup.genB (1 : K) = placeZ 0 0 false true 1 :=
    hsingle 0 0 false true
  have hAB : MonoidAlgebra.single PromislowGroup.genAB (1 : K) = placeZ 0 0 true true 1 :=
    hsingle 0 0 true true
  have h2smul : (2 : K) • (placeZ 0 0 false false (1 : LaurentPolynomial K)) =
      placeZ 0 0 false false 2 := by
    apply MonoidAlgebra.coeff_injective; ext g
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_placeZ, coeff_placeZ]
    split_ifs
    · have h2 : (2 : LaurentPolynomial K) = (2 : K) • (1 : LaurentPolynomial K) := by
        rw [show (2 : K) = (1 : K) + 1 by norm_num, add_smul, one_smul]; norm_num
      rw [h2, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    · simp
  rw [h1, hX, hXi, hY, hYi, hA, hB, hAB, h2smul]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    Bool.xor_false, Bool.false_xor, ↓reduceIte, LaurentPolynomial.T_zero, one_mul, mul_one,
    add_zero, zero_add]
  have h4 : placeZ 0 0 true true (2 * f₆) + placeZ 0 0 true true (2 * f₆) =
      placeZ 0 0 true true (4 * f₆) := by
    rw [← placeZ_add]; congr 1; ring
  have h47 : placeZ 0 0 true true (4 * f₆) + placeZ 0 0 true true f₇ =
      placeZ 0 0 true true (4 * f₆ + f₇) := (placeZ_add _ _ _ _ _ _).symm
  have h23 : placeZ 0 0 true false f₂ + placeZ 0 0 true false f₃ =
      placeZ 0 0 true false (f₂ + f₃) := (placeZ_add _ _ _ _ _ _).symm
  have h23' : placeZ 0 (-1) true false f₂ + placeZ 0 (-1) true false f₃ =
      placeZ 0 (-1) true false (f₂ + f₃) := (placeZ_add _ _ _ _ _ _).symm
  have h45 : placeZ 1 0 false true f₄ + placeZ 1 0 false true f₅ =
      placeZ 1 0 false true (f₄ + f₅) := (placeZ_add _ _ _ _ _ _).symm
  have h45' : placeZ 0 0 false true f₄ + placeZ 0 0 false true f₅ =
      placeZ 0 0 false true (f₄ + f₅) := (placeZ_add _ _ _ _ _ _).symm
  rw [← h47, ← h4, ← h23, ← h23', ← h45, ← h45']
  abel

lemma murrayElem_isAbSymmetric {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    PromislowGroup.IsAbSymmetric (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) := by
  rw [isAbSymmetric_iff, murrayElem_eq_placeZ]
  rintro ⟨i, j, k, a, b⟩
  simp only [abSymMap, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_placeZ]
  cases a <;> cases b <;> dsimp only
  all_goals
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, ↓reduceIte,
      add_zero, zero_add, and_true]
  · -- (F, F): {0, 1} × {0, 1} invariant under (1 - i, 1 - j)
    simp only [show (0 : ℤ) = 1 - i ↔ 1 = i by omega, show (1 : ℤ) = 1 - i ↔ 0 = i by omega,
      show (0 : ℤ) = 1 - j ↔ 1 = j by omega, show (1 : ℤ) = 1 - j ↔ 0 = j by omega]
    ring
  · -- (F, T): invariant under (1 - i, -j)
    simp only [show (1 : ℤ) = 1 - i ↔ 0 = i by omega, show (0 : ℤ) = 1 - i ↔ 1 = i by omega,
      show (0 : ℤ) = -j ↔ 0 = j by omega, show (1 : ℤ) = -j ↔ -1 = j by omega,
      show (-1 : ℤ) = -j ↔ 1 = j by omega]
    ring
  · -- (T, F): invariant under (-i, -1 - j)
    simp only [show (-1 : ℤ) = -i ↔ 1 = i by omega, show (0 : ℤ) = -i ↔ 0 = i by omega,
      show (1 : ℤ) = -i ↔ -1 = i by omega, show (0 : ℤ) = -1 - j ↔ -1 = j by omega,
      show (-1 : ℤ) = -1 - j ↔ 0 = j by omega]
    ring
  · -- (T, T): invariant under (-i, -j)
    simp only [show (1 : ℤ) = -i ↔ -1 = i by omega, show (-1 : ℤ) = -i ↔ 1 = i by omega,
      show (0 : ℤ) = -i ↔ 0 = i by omega, show (1 : ℤ) = -j ↔ -1 = j by omega,
      show (-1 : ℤ) = -j ↔ 1 = j by omega, show (0 : ℤ) = -j ↔ 0 = j by omega]
    ring

/-! ### 2. Extracting the exact Laurent equations from `gardamDual α * α = single (genY ^ j) c` -/

/-- Projection extracting the `z`-Laurent polynomial at `(i, j, a, b)` from `gardamDual α * α`. -/
noncomputable def evalSlice {K : Type*} [CommRing K]
    (i j : ℤ) (a b : Bool) (α : MonoidAlgebra K PromislowGroup) : LaurentPolynomial K :=
  α.coeff.sum fun g r =>
    if g.x = i ∧ g.y = j ∧ g.ca = a ∧ g.cb = b then
      LaurentPolynomial.T g.z * LaurentPolynomial.C r
    else 0

private lemma coeff_evalSlice {K : Type*} [CommRing K]
    (i j : ℤ) (a b : Bool) (α : MonoidAlgebra K PromislowGroup) (k : ℤ) :
    (evalSlice i j a b α).coeff k = α.coeff ⟨i, j, k, a, b⟩ := by
  classical
  dsimp only [evalSlice, Finsupp.sum]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : (⟨i, j, k, a, b⟩ : PromislowGroup) ∈ α.coeff.support
  · rw [Finset.sum_eq_single ⟨i, j, k, a, b⟩]
    · simp only [and_self, ↓reduceIte, coeff_T_mul_eq, sub_self, coeff_C_eq]
    · intro g _ hne
      by_cases hcond : g.x = i ∧ g.y = j ∧ g.ca = a ∧ g.cb = b
      · rw [ite_eq_left hcond]
        have hzne : g.z ≠ k := fun hz =>
          hne (PromislowGroup.ext hcond.1 hcond.2.1 hz hcond.2.2.1 hcond.2.2.2)
        have hsub : k - g.z ≠ 0 := by omega
        rw [coeff_T_mul_eq, coeff_C_eq, ite_eq_right hsub]
      · rw [ite_eq_right hcond]; simp
    · intro hn; exact (hn hm).elim
  · rw [Finset.sum_eq_zero]
    · exact (by simpa [Finsupp.mem_support_iff] using hm : α.coeff ⟨i, j, k, a, b⟩ = 0).symm
    · intro g hg
      by_cases hcond : g.x = i ∧ g.y = j ∧ g.ca = a ∧ g.cb = b
      · rw [ite_eq_left hcond]
        have hzne : g.z ≠ k := fun hz => by
          have heq : g = ⟨i, j, k, a, b⟩ :=
            PromislowGroup.ext hcond.1 hcond.2.1 hz hcond.2.2.1 hcond.2.2.2
          exact hm (heq ▸ hg)
        have hsub : k - g.z ≠ 0 := by omega
        rw [coeff_T_mul_eq, coeff_C_eq, ite_eq_right hsub]
      · rw [ite_eq_right hcond]; simp

private lemma evalSlice_add {K : Type*} [CommRing K] (i j : ℤ) (a b : Bool)
    (α β : MonoidAlgebra K PromislowGroup) :
    evalSlice i j a b (α + β) = evalSlice i j a b α + evalSlice i j a b β := by
  ext k
  simp [coeff_evalSlice]

private lemma evalSlice_placeZ {K : Type*} [CommRing K] (i j i₀ j₀ : ℤ) (a b a₀ b₀ : Bool)
    (f : LaurentPolynomial K) :
    evalSlice i j a b (placeZ i₀ j₀ a₀ b₀ f) =
      if i₀ = i ∧ j₀ = j ∧ a₀ = a ∧ b₀ = b then f else 0 := by
  ext k
  rw [coeff_evalSlice, coeff_placeZ]
  split_ifs <;> simp

lemma evalSlice_single_genY_zpow {K : Type*} [CommRing K]
    (i j n : ℤ) (a b : Bool) (c : K) :
    evalSlice i j a b (MonoidAlgebra.single (PromislowGroup.genY ^ n) c) =
      if i = 0 ∧ j = n ∧ a = false ∧ b = false then LaurentPolynomial.C c else 0 := by
  have hgenY : PromislowGroup.genY ^ n = ⟨0, n, 0, false, false⟩ := by
    have hnat : ∀ k : ℕ, PromislowGroup.genY ^ k = ⟨0, k, 0, false, false⟩ := fun k => by
      simpa [PromislowGroup.genY] using promislow_trans_pow 0 1 0 k
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      rw [zpow_negSucc, hnat (k + 1)]
      change PromislowGroup.inv _ = _
      simp only [PromislowGroup.inv, PromislowGroup.act, PromislowGroup.cocycle]
      refine PromislowGroup.ext rfl ?_ rfl rfl rfl
      dsimp only; omega
  ext k
  rw [coeff_evalSlice, hgenY, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hcond : i = 0 ∧ j = n ∧ a = false ∧ b = false
  · rw [ite_eq_left hcond, coeff_C_eq]
    rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : (⟨0, j, 0, false, false⟩ : PromislowGroup) ≠ ⟨0, j, k, false, false⟩ :=
        fun h => hk (congrArg PromislowGroup.z h).symm
      rw [ite_eq_right hne, ite_eq_right hk]
  · rw [ite_eq_right hcond]
    have hne : (⟨0, n, 0, false, false⟩ : PromislowGroup) ≠ ⟨i, j, k, a, b⟩ := fun h =>
      hcond ⟨(congrArg PromislowGroup.x h).symm, (congrArg PromislowGroup.y h).symm,
        (congrArg PromislowGroup.ca h).symm, (congrArg PromislowGroup.cb h).symm⟩
    rw [ite_eq_right hne]; simp

/-- Coset-factored formula for
`evalSlice i y false false (gardamDual (murrayElem …) * murrayElem …)`:
only the `4` matching coset pairs (`(F,F)·(F,F)`, `(T,F)·(T,F)`, `(F,T)·(F,T)`, `(T,T)·(T,T)`)
contribute. -/
private lemma evalSlice_murray_FF {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) (i y : ℤ) :
    evalSlice i y false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    evalSlice i y false false (
      (placeZ (-1) 0 false false (starZ f₁) + placeZ 0 0 false false (starZ f₁) +
        placeZ (-1) (-1) false false (starZ f₁) + placeZ 0 (-1) false false (starZ f₁)) *
      (placeZ 0 0 false false f₁ + placeZ 1 0 false false f₁ +
        placeZ 0 1 false false f₁ + placeZ 1 1 false false f₁)) +
    evalSlice i y false false (
      (placeZ (-2) 0 true false (-f₂) + placeZ (-1) 0 true false (-(f₂ + f₃)) +
        placeZ (-1) (-1) true false (-(f₂ + f₃)) + placeZ 0 (-1) true false (-f₂)) *
      (placeZ (-1) 0 true false f₂ + placeZ 0 0 true false (f₂ + f₃) +
        placeZ 0 (-1) true false (f₂ + f₃) + placeZ 1 (-1) true false f₂)) +
    evalSlice i y false false (
      (placeZ 1 (-1) false true (-(f₄ + f₅)) + placeZ 0 0 false true (-f₄) +
        placeZ 1 (-2) false true (-f₄) + placeZ 0 (-1) false true (-(f₄ + f₅))) *
      (placeZ 1 0 false true (f₄ + f₅) + placeZ 0 1 false true f₄ +
        placeZ 1 (-1) false true f₄ + placeZ 0 0 false true (f₄ + f₅))) +
    evalSlice i y false false (
      (placeZ 1 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ (-1) 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ 0 (-1) true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ 0 1 true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ 0 0 true true (LaurentPolynomial.T (-1) * starZ (4 * f₆ + f₇))) *
      (placeZ 1 0 true true f₆ + placeZ (-1) 0 true true f₆ +
        placeZ 0 1 true true f₆ + placeZ 0 (-1) true true f₆ +
        placeZ 0 0 true true (4 * f₆ + f₇))) := by
  have hzero_coset : ∀ (i₁ j₁ i₂ j₂ : ℤ) (a₁ b₁ a₂ b₂ : Bool) (p q : LaurentPolynomial K),
      (xor a₁ a₂ ≠ false ∨ xor b₁ b₂ ≠ false) →
      evalSlice i y false false (placeZ i₁ j₁ a₁ b₁ p * placeZ i₂ j₂ a₂ b₂ q) = 0 := by
    intro i₁ j₁ i₂ j₂ a₁ b₁ a₂ b₂ p q hne
    rw [placeZ_mul_placeZ, evalSlice_placeZ]
    have hnot :
        ¬ (i₁ + (PromislowGroup.act a₁ b₁ i₂ j₂ 0).1 + (PromislowGroup.cocycle a₁ b₁ a₂ b₂).1 = i ∧
        j₁ + (PromislowGroup.act a₁ b₁ i₂ j₂ 0).2.1 + (PromislowGroup.cocycle a₁ b₁ a₂ b₂).2.1 = y ∧
        xor a₁ a₂ = false ∧ xor b₁ b₂ = false) := by
      rintro ⟨_, _, ha, hb⟩; rcases hne with h | h <;> exact h (by assumption)
    exact ite_eq_right hnot
  set A00 := placeZ 0 0 false false f₁ + placeZ 1 0 false false f₁ +
    placeZ 0 1 false false f₁ + placeZ 1 1 false false f₁
  set A10 := placeZ (-1) 0 true false f₂ + placeZ 0 0 true false (f₂ + f₃) +
    placeZ 0 (-1) true false (f₂ + f₃) + placeZ 1 (-1) true false f₂
  set A01 := placeZ 1 0 false true (f₄ + f₅) + placeZ 0 1 false true f₄ +
    placeZ 1 (-1) false true f₄ + placeZ 0 0 false true (f₄ + f₅)
  set A11 := placeZ 1 0 true true f₆ + placeZ (-1) 0 true true f₆ +
    placeZ 0 1 true true f₆ + placeZ 0 (-1) true true f₆ +
    placeZ 0 0 true true (4 * f₆ + f₇)
  have hα : PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇ = A00 + A10 + A01 + A11 :=
    murrayElem_eq_placeZ f₁ f₂ f₃ f₄ f₅ f₆ f₇
  set B00 := placeZ (-1) 0 false false (starZ f₁) + placeZ 0 0 false false (starZ f₁) +
    placeZ (-1) (-1) false false (starZ f₁) + placeZ 0 (-1) false false (starZ f₁)
  set B10 := placeZ (-2) 0 true false (-f₂) + placeZ (-1) 0 true false (-(f₂ + f₃)) +
    placeZ (-1) (-1) true false (-(f₂ + f₃)) + placeZ 0 (-1) true false (-f₂)
  set B01 := placeZ 1 (-1) false true (-(f₄ + f₅)) + placeZ 0 0 false true (-f₄) +
    placeZ 1 (-2) false true (-f₄) + placeZ 0 (-1) false true (-(f₄ + f₅))
  set B11 := placeZ 1 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ (-1) 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ 0 (-1) true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ 0 1 true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ 0 0 true true (LaurentPolynomial.T (-1) * starZ (4 * f₆ + f₇))
  have hα' : PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
      B00 + B10 + B01 + B11 := by
    rw [hα]
    dsimp only [A00, A10, A01, A11, B00, B10, B01, B11]
    simp only [gardamDual_add, gardamDual_placeZ,
      show -(0 : ℤ) = 0 by decide, show (0 : ℤ) - 1 = -1 by decide,
      show (-1 : ℤ) - 1 = -2 by decide, show -(-1 : ℤ) = 1 by decide,
      show (1 : ℤ) - 1 = 0 by decide]
  rw [hα', hα]
  simp only [add_mul, mul_add, evalSlice_add]
  have hkill : ∀ (X Y : MonoidAlgebra K PromislowGroup),
      (∀ g : PromislowGroup, g.ca = false → g.cb = false → (X * Y).coeff g = 0) →
      evalSlice i y false false (X * Y) = 0 := fun X Y h => by
    ext k; rw [coeff_evalSlice]; exact h _ rfl rfl
  -- All 12 off-diagonal coset products vanish by `hzero_coset`.
  have hcross : ∀ (X Y : MonoidAlgebra K PromislowGroup) (a₁ b₁ a₂ b₂ : Bool),
      (xor a₁ a₂ ≠ false ∨ xor b₁ b₂ ≠ false) →
      (∀ g : PromislowGroup, (g.ca ≠ a₁ ∨ g.cb ≠ b₁) → X.coeff g = 0) →
      (∀ g : PromislowGroup, (g.ca ≠ a₂ ∨ g.cb ≠ b₂) → Y.coeff g = 0) →
      evalSlice i y false false (X * Y) = 0 := by
    intro X Y a₁ b₁ a₂ b₂ hne hX hY
    apply hkill X Y
    intro g hga hgb
    rw [MonoidAlgebra.mul_def]
    simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have hpab : p.ca = a₁ ∧ p.cb = b₁ := by
      by_contra hc; push Not at hc
      have h0 : p.ca ≠ a₁ ∨ p.cb ≠ b₁ := by
        by_cases h1 : p.ca = a₁
        · exact Or.inr (hc h1)
        · exact Or.inl h1
      exact Finsupp.mem_support_iff.mp hp (hX p h0)
    have hqab : q.ca = a₂ ∧ q.cb = b₂ := by
      by_contra hc; push Not at hc
      have h0 : q.ca ≠ a₂ ∨ q.cb ≠ b₂ := by
        by_cases h1 : q.ca = a₂
        · exact Or.inr (hc h1)
        · exact Or.inl h1
      exact Finsupp.mem_support_iff.mp hq (hY q h0)
    have hpq_ne : p * q ≠ g := by
      intro heq
      have hca : xor p.ca q.ca = g.ca := congrArg PromislowGroup.ca heq
      have hcb : xor p.cb q.cb = g.cb := congrArg PromislowGroup.cb heq
      rw [hpab.1, hqab.1, hga] at hca
      rw [hpab.2, hqab.2, hgb] at hcb
      rcases hne with h | h
      · exact h hca
      · exact h hcb
    exact ite_eq_right hpq_ne
  have hsupp_place : ∀ (i₀ j₀ : ℤ) (a₀ b₀ : Bool) (p : LaurentPolynomial K) (g : PromislowGroup),
      (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → (placeZ i₀ j₀ a₀ b₀ p).coeff g = 0 := by
    intro i₀ j₀ a₀ b₀ p g hne
    rw [coeff_placeZ]
    have hnot : ¬ (i₀ = g.x ∧ j₀ = g.y ∧ a₀ = g.ca ∧ b₀ = g.cb) := by
      rintro ⟨_, _, ha, hb⟩; rcases hne with h | h
      · exact h ha.symm
      · exact h hb.symm
    exact ite_eq_right hnot
  have hsupp_add : ∀ (X Y : MonoidAlgebra K PromislowGroup) (a₀ b₀ : Bool),
      (∀ g, (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → X.coeff g = 0) →
      (∀ g, (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → Y.coeff g = 0) →
      ∀ g, (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → (X + Y).coeff g = 0 := fun X Y a₀ b₀ hX hY g h => by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hX g h, hY g h, add_zero]
  have hA00 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ false) → A00.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hA10 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ false) → A10.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hA01 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ true) → A01.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hA11 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ true) → A11.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _
      (hsupp_place _ _ _ _ _) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _))
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB00 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ false) → B00.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB10 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ false) → B10.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB01 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ true) → B01.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB11 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ true) → B11.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _
      (hsupp_place _ _ _ _ _) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _))
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  rw [hcross B00 A10 false false true false (by decide) hB00 hA10,
      hcross B00 A01 false false false true (by decide) hB00 hA01,
      hcross B00 A11 false false true true (by decide) hB00 hA11,
      hcross B10 A00 true false false false (by decide) hB10 hA00,
      hcross B10 A01 true false false true (by decide) hB10 hA01,
      hcross B10 A11 true false true true (by decide) hB10 hA11,
      hcross B01 A00 false true false false (by decide) hB01 hA00,
      hcross B01 A10 false true true false (by decide) hB01 hA10,
      hcross B01 A11 false true true true (by decide) hB01 hA11,
      hcross B11 A00 true true false false (by decide) hB11 hA00,
      hcross B11 A10 true true true false (by decide) hB11 hA10,
      hcross B11 A01 true true false true (by decide) hB11 hA01]
  simp only [add_zero, zero_add]

/-- Coset-factored formula for
`evalSlice i y true true (gardamDual (murrayElem …) * murrayElem …)`. -/
private lemma evalSlice_murray_TT {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) (i y : ℤ) :
    evalSlice i y true true
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    evalSlice i y true true (
      (placeZ (-1) 0 false false (starZ f₁) + placeZ 0 0 false false (starZ f₁) +
        placeZ (-1) (-1) false false (starZ f₁) + placeZ 0 (-1) false false (starZ f₁)) *
      (placeZ 1 0 true true f₆ + placeZ (-1) 0 true true f₆ +
        placeZ 0 1 true true f₆ + placeZ 0 (-1) true true f₆ +
        placeZ 0 0 true true (4 * f₆ + f₇))) +
    evalSlice i y true true (
      (placeZ (-2) 0 true false (-f₂) + placeZ (-1) 0 true false (-(f₂ + f₃)) +
        placeZ (-1) (-1) true false (-(f₂ + f₃)) + placeZ 0 (-1) true false (-f₂)) *
      (placeZ 1 0 false true (f₄ + f₅) + placeZ 0 1 false true f₄ +
        placeZ 1 (-1) false true f₄ + placeZ 0 0 false true (f₄ + f₅))) +
    evalSlice i y true true (
      (placeZ 1 (-1) false true (-(f₄ + f₅)) + placeZ 0 0 false true (-f₄) +
        placeZ 1 (-2) false true (-f₄) + placeZ 0 (-1) false true (-(f₄ + f₅))) *
      (placeZ (-1) 0 true false f₂ + placeZ 0 0 true false (f₂ + f₃) +
        placeZ 0 (-1) true false (f₂ + f₃) + placeZ 1 (-1) true false f₂)) +
    evalSlice i y true true (
      (placeZ 1 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ (-1) 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ 0 (-1) true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ 0 1 true true (LaurentPolynomial.T (-1) * starZ f₆) +
        placeZ 0 0 true true (LaurentPolynomial.T (-1) * starZ (4 * f₆ + f₇))) *
      (placeZ 0 0 false false f₁ + placeZ 1 0 false false f₁ +
        placeZ 0 1 false false f₁ + placeZ 1 1 false false f₁)) := by
  set A00 := placeZ 0 0 false false f₁ + placeZ 1 0 false false f₁ +
    placeZ 0 1 false false f₁ + placeZ 1 1 false false f₁
  set A10 := placeZ (-1) 0 true false f₂ + placeZ 0 0 true false (f₂ + f₃) +
    placeZ 0 (-1) true false (f₂ + f₃) + placeZ 1 (-1) true false f₂
  set A01 := placeZ 1 0 false true (f₄ + f₅) + placeZ 0 1 false true f₄ +
    placeZ 1 (-1) false true f₄ + placeZ 0 0 false true (f₄ + f₅)
  set A11 := placeZ 1 0 true true f₆ + placeZ (-1) 0 true true f₆ +
    placeZ 0 1 true true f₆ + placeZ 0 (-1) true true f₆ +
    placeZ 0 0 true true (4 * f₆ + f₇)
  have hα : PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇ = A00 + A10 + A01 + A11 :=
    murrayElem_eq_placeZ f₁ f₂ f₃ f₄ f₅ f₆ f₇
  set B00 := placeZ (-1) 0 false false (starZ f₁) + placeZ 0 0 false false (starZ f₁) +
    placeZ (-1) (-1) false false (starZ f₁) + placeZ 0 (-1) false false (starZ f₁)
  set B10 := placeZ (-2) 0 true false (-f₂) + placeZ (-1) 0 true false (-(f₂ + f₃)) +
    placeZ (-1) (-1) true false (-(f₂ + f₃)) + placeZ 0 (-1) true false (-f₂)
  set B01 := placeZ 1 (-1) false true (-(f₄ + f₅)) + placeZ 0 0 false true (-f₄) +
    placeZ 1 (-2) false true (-f₄) + placeZ 0 (-1) false true (-(f₄ + f₅))
  set B11 := placeZ 1 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ (-1) 0 true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ 0 (-1) true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ 0 1 true true (LaurentPolynomial.T (-1) * starZ f₆) +
    placeZ 0 0 true true (LaurentPolynomial.T (-1) * starZ (4 * f₆ + f₇))
  have hα' : PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
      B00 + B10 + B01 + B11 := by
    rw [hα]
    dsimp only [A00, A10, A01, A11, B00, B10, B01, B11]
    simp only [gardamDual_add, gardamDual_placeZ,
      show -(0 : ℤ) = 0 by decide, show (0 : ℤ) - 1 = -1 by decide,
      show (-1 : ℤ) - 1 = -2 by decide, show -(-1 : ℤ) = 1 by decide,
      show (1 : ℤ) - 1 = 0 by decide]
  rw [hα', hα]
  simp only [add_mul, mul_add, evalSlice_add]
  have hcross : ∀ (X Y : MonoidAlgebra K PromislowGroup) (a₁ b₁ a₂ b₂ : Bool),
      (xor a₁ a₂ ≠ true ∨ xor b₁ b₂ ≠ true) →
      (∀ g : PromislowGroup, (g.ca ≠ a₁ ∨ g.cb ≠ b₁) → X.coeff g = 0) →
      (∀ g : PromislowGroup, (g.ca ≠ a₂ ∨ g.cb ≠ b₂) → Y.coeff g = 0) →
      evalSlice i y true true (X * Y) = 0 := by
    intro X Y a₁ b₁ a₂ b₂ hne hX hY
    ext k; rw [coeff_evalSlice, MonoidAlgebra.mul_def]
    simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have hpab : p.ca = a₁ ∧ p.cb = b₁ := by
      by_contra hc; push Not at hc
      exact Finsupp.mem_support_iff.mp hp
        (hX p (if h1 : p.ca = a₁ then Or.inr (hc h1) else Or.inl h1))
    have hqab : q.ca = a₂ ∧ q.cb = b₂ := by
      by_contra hc; push Not at hc
      exact Finsupp.mem_support_iff.mp hq
        (hY q (if h1 : q.ca = a₂ then Or.inr (hc h1) else Or.inl h1))
    have hpq_ne : p * q ≠ ⟨i, y, k, true, true⟩ := by
      intro heq
      have hca : xor p.ca q.ca = true := congrArg PromislowGroup.ca heq
      have hcb : xor p.cb q.cb = true := congrArg PromislowGroup.cb heq
      rw [hpab.1, hqab.1] at hca; rw [hpab.2, hqab.2] at hcb
      rcases hne with h | h <;> exact h (by assumption)
    exact ite_eq_right hpq_ne
  have hsupp_place : ∀ (i₀ j₀ : ℤ) (a₀ b₀ : Bool) (p : LaurentPolynomial K) (g : PromislowGroup),
      (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → (placeZ i₀ j₀ a₀ b₀ p).coeff g = 0 := by
    intro i₀ j₀ a₀ b₀ p g hne
    rw [coeff_placeZ]
    exact ite_eq_right fun ⟨_, _, ha, hb⟩ => hne.elim (· ha.symm) (· hb.symm)
  have hsupp_add : ∀ (X Y : MonoidAlgebra K PromislowGroup) (a₀ b₀ : Bool),
      (∀ g, (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → X.coeff g = 0) →
      (∀ g, (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → Y.coeff g = 0) →
      ∀ g, (g.ca ≠ a₀ ∨ g.cb ≠ b₀) → (X + Y).coeff g = 0 := fun X Y a₀ b₀ hX hY g h => by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hX g h, hY g h, add_zero]
  have hA00 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ false) → A00.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hA10 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ false) → A10.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hA01 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ true) → A01.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hA11 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ true) → A11.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _
      (hsupp_place _ _ _ _ _) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _))
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB00 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ false) → B00.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB10 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ false) → B10.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB01 : ∀ g, (g.ca ≠ false ∨ g.cb ≠ true) → B01.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_place _ _ _ _ _)
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  have hB11 : ∀ g, (g.ca ≠ true ∨ g.cb ≠ true) → B11.coeff g = 0 :=
    hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _ (hsupp_add _ _ _ _
      (hsupp_place _ _ _ _ _) (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _))
      (hsupp_place _ _ _ _ _)) (hsupp_place _ _ _ _ _)
  rw [hcross B00 A00 false false false false (by decide) hB00 hA00,
      hcross B00 A10 false false true false (by decide) hB00 hA10,
      hcross B00 A01 false false false true (by decide) hB00 hA01,
      hcross B10 A00 true false false false (by decide) hB10 hA00,
      hcross B10 A10 true false true false (by decide) hB10 hA10,
      hcross B10 A11 true false true true (by decide) hB10 hA11,
      hcross B01 A00 false true false false (by decide) hB01 hA00,
      hcross B01 A01 false true false true (by decide) hB01 hA01,
      hcross B01 A11 false true true true (by decide) hB01 hA11,
      hcross B11 A10 true true true false (by decide) hB11 hA10,
      hcross B11 A01 true true false true (by decide) hB11 hA01,
      hcross B11 A11 true true true true (by decide) hB11 hA11]
  simp only [add_zero, zero_add]
  abel

lemma murray_slice_large {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) (y : ℤ) (hy : 3 ≤ |y|) :
    evalSlice 0 y false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) = 0 := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  norm_num
  have hne : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → k ≠ y := fun k h1 h2 h => by
    subst h; rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp only [show (-2 : ℤ) ≠ y from hne (-2) (by omega) (by omega),
    show (-1 : ℤ) ≠ y from hne (-1) (by omega) (by omega),
    show (0 : ℤ) ≠ y from hne 0 (by omega) (by omega),
    show (1 : ℤ) ≠ y from hne 1 (by omega) (by omega),
    show (2 : ℤ) ≠ y from hne 2 (by omega) (by omega),
    ↓reduceIte, add_zero]

lemma murray_slice_0_2 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 0 2 false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    -(f₄ * starZ f₄) + f₆ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_0_m2 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 0 (-2) false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    -(f₄ * starZ f₄) + f₆ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_0_1 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 0 1 false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    2 * f₁ * starZ f₁ - 2 * f₂ * starZ f₂ - f₂ * starZ f₃ - f₃ * starZ f₂ - f₃ * starZ f₃ -
    2 * f₄ * starZ f₄ - f₄ * starZ f₅ - f₅ * starZ f₄ +
    8 * f₆ * starZ f₆ + f₆ * starZ f₇ + f₇ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_0_m1 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 0 (-1) false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    2 * f₁ * starZ f₁ - 2 * f₂ * starZ f₂ - f₂ * starZ f₃ - f₃ * starZ f₂ - f₃ * starZ f₃ -
    2 * f₄ * starZ f₄ - f₄ * starZ f₅ - f₅ * starZ f₄ +
    8 * f₆ * starZ f₆ + f₆ * starZ f₇ + f₇ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_2_0 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 2 0 false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    -(f₂ * starZ f₂) + f₆ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_1_m1 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 1 (-1) false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    f₁ * starZ f₁ - f₂ * starZ f₂ - f₂ * starZ f₃ - f₄ * starZ f₄ - f₄ * starZ f₅ +
    2 * f₆ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_1_1 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 1 1 false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    f₁ * starZ f₁ - f₂ * starZ f₂ - f₃ * starZ f₂ - f₄ * starZ f₄ - f₅ * starZ f₄ +
    2 * f₆ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_1_0 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 1 0 false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    2 * f₁ * starZ f₁ - 2 * f₂ * starZ f₂ - f₂ * starZ f₃ - f₃ * starZ f₂ -
    2 * f₄ * starZ f₄ - f₄ * starZ f₅ - f₅ * starZ f₄ - f₅ * starZ f₅ +
    8 * f₆ * starZ f₆ + f₆ * starZ f₇ + f₇ * starZ f₆ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_0_0 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice 0 0 false false
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    4 * f₁ * starZ f₁ - 2 * f₂ * starZ f₂ - 2 * f₂ * starZ f₃ - 2 * f₃ * starZ f₂ -
    2 * f₃ * starZ f₃ - 2 * f₄ * starZ f₄ - 2 * f₄ * starZ f₅ - 2 * f₅ * starZ f₄ -
    2 * f₅ * starZ f₅ + 20 * f₆ * starZ f₆ + 4 * f₆ * starZ f₇ + 4 * f₇ * starZ f₆ +
    f₇ * starZ f₇ := by
  rw [evalSlice_murray_FF]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num
  ring

lemma murray_slice_TT_m2_m1 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice (-2) (-1) true true
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    LaurentPolynomial.T (-1) * f₁ * starZ f₆ - LaurentPolynomial.T (-1) * f₄ * starZ f₂ -
    f₂ * starZ f₄ + f₆ * starZ f₁ - LaurentPolynomial.T (-1) * f₅ * starZ f₂ := by
  rw [evalSlice_murray_TT]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num; ring

lemma murray_slice_TT_m2_0 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice (-2) 0 true true
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    LaurentPolynomial.T (-1) * f₁ * starZ f₆ - LaurentPolynomial.T (-1) * f₄ * starZ f₂ -
    f₂ * starZ f₄ + f₆ * starZ f₁ - f₂ * starZ f₅ := by
  rw [evalSlice_murray_TT]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num; ring

lemma murray_slice_TT_m1_m2 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice (-1) (-2) true true
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    LaurentPolynomial.T (-1) * f₁ * starZ f₆ - LaurentPolynomial.T (-1) * f₄ * starZ f₂ -
    f₂ * starZ f₄ + f₆ * starZ f₁ - f₃ * starZ f₄ := by
  rw [evalSlice_murray_TT]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num; ring

lemma murray_slice_TT_m1_1 {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) :
    evalSlice (-1) 1 true true
      (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
    LaurentPolynomial.T (-1) * f₁ * starZ f₆ - LaurentPolynomial.T (-1) * f₄ * starZ f₂ -
    f₂ * starZ f₄ + f₆ * starZ f₁ - LaurentPolynomial.T (-1) * f₄ * starZ f₃ := by
  rw [evalSlice_murray_TT]
  simp only [add_mul, mul_add, placeZ_mul_placeZ, PromislowGroup.act, PromislowGroup.cocycle,
    evalSlice_add, evalSlice_placeZ, Bool.xor_false, Bool.xor_true, map_add, map_mul, map_ofNat,
    LaurentPolynomial.T_zero]
  norm_num; ring


end Units0.Proved
