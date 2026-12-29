/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.CapacityLaw
public import Order.HigherRank.SL3UP.WitnessData
public import Order.Kappa.Pred.Minkowski

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contrast in higher rank: `E₃(2)`, `ℤ² ⋊ SL₂(ℤ)`, and exponential growth in `SL_{3k}(ℤ)` (Part 4)

Proves Theorems 11, 13, and 14 of `KappaPred/Statement.lean` (Theorem 12 is in
`KappaPred/Minkowski.lean`):
* **Theorem 11** (`KappaPred.HigherRank.e3_two_finiteSubgroupCeiling`): `τ(E₃(2)) = 2` and
  `2 ≤ κ(E₃(2))`.
* **Theorem 13** (`KappaPred.HigherRank.collisionCapacity_sl3UnimodularParabolic`):
  `κ(ℤ² ⋊ SL₂(ℤ)) = 6`.
* **Theorem 14** (`KappaPred.HigherRank.exists_torsionFree_finiteIndex_sln_capacity_ge_two_pow`):
  for every `k : ℕ`, `SL_{3k}(ℤ)` contains a torsion-free finite-index subgroup `H` with
  `2 ^ k ≤ κ(H)`.
-/

@[expose] public section

namespace KappaPred.HigherRank

open Collision Matrix SL2FiniteGroups BianchiRing TraceGram Minkowski

/-! ### Shared helpers -/

private lemma finite_zpowers_of_pow_eq_one {G : Type*} [Group G] {g : G} {n : ℕ}
    (hn : 0 < n) (hgn : g ^ n = 1) : Finite (Subgroup.zpowers g) := by
  refine Finite.of_surjective
    (f := fun i : Fin n ↦ (⟨g ^ i.val, ⟨i.val, by simp⟩⟩ : Subgroup.zpowers g)) ?_
  rintro ⟨_, ⟨k, rfl⟩⟩
  have hm : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
  have hlt : (k % (n : ℤ)).toNat < n := by
    have : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
    omega
  refine ⟨⟨(k % (n : ℤ)).toNat, hlt⟩, Subtype.ext ?_⟩
  have hdiv : k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ)) = k := Int.emod_add_mul_ediv k (n : ℤ)
  have hto : ((k % (n : ℤ)).toNat : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hm
  calc g ^ (k % (n : ℤ)).toNat
      = g ^ ((k % (n : ℤ)).toNat : ℤ) := (zpow_natCast g _).symm
    _ = g ^ (k % (n : ℤ)) := by rw [hto]
    _ = g ^ (k % (n : ℤ)) * (g ^ (n : ℤ)) ^ (k / (n : ℤ)) := by
          rw [zpow_natCast, hgn, one_zpow, mul_one]
    _ = g ^ (k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ))) := by rw [← zpow_mul, ← zpow_add]
    _ = g ^ k := by rw [hdiv]

private lemma int_dvd_two_of_zmod4_eq_two_mul {a : ℤ} {c : ZMod 2}
    (h : (a : ZMod 4) = 2 * (c.val : ZMod 4)) : (2 : ℤ) ∣ a := by
  have hcast : ((a - 2 * (c.val : ℤ) : ℤ) : ZMod 4) = 0 := by
    push_cast; rw [h, sub_self]
  have h4 : (4 : ℤ) ∣ a - 2 * (c.val : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hcast
  obtain ⟨k, hk⟩ := h4
  exact ⟨2 * k + c.val, by linarith⟩

private lemma int_cast_zmod2_of_two_mul_zmod4 {x : ℤ} {c : ZMod 2}
    (h : ((2 * x : ℤ) : ZMod 4) = 2 * (c.val : ZMod 4)) : (x : ZMod 2) = c := by
  have hcast : ((2 * (x - (c.val : ℤ)) : ℤ) : ZMod 4) = 0 := by
    push_cast; rw [mul_sub]; push_cast at h; rw [h, sub_self]
  have h4 : (4 : ℤ) ∣ 2 * (x - (c.val : ℤ)) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hcast
  have h2 : (2 : ℤ) ∣ x - (c.val : ℤ) := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by linarith⟩
  have hz2 : ((x - (c.val : ℤ) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  have hsub : (x : ZMod 2) - (c.val : ZMod 2) = 0 := by simpa using hz2
  rw [sub_eq_zero.mp hsub, ZMod.natCast_zmod_val]

private lemma half_mod2_idempotent_of_sq_eq_one {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℤ}
    (hM : M = 1 + (2 : ℤ) • X) (hsq : M ^ 2 = 1) :
    (X.map (Int.castRingHom (ZMod 2))) ^ 2 = X.map (Int.castRingHom (ZMod 2)) := by
  have hexp : (1 + (2 : ℤ) • X) ^ 2 = 1 + (4 : ℤ) • X + (4 : ℤ) • X ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, smul_mul_smul_comm]
    rw [show X * X = X ^ 2 from (sq X).symm]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← hM, hsq] at hexp
  have hX2 : X ^ 2 + X = 0 := by
    ext i j
    have hij := congrFun (congrFun hexp i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linarith
  ext i j
  have hmap : ((X.map (Int.castRingHom (ZMod 2))) ^ 2) i j = (((X ^ 2) i j : ℤ) : ZMod 2) := by
    rw [sq, sq, ← Matrix.map_mul]; rfl
  rw [hmap]
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  have hij : (X ^ 2) i j + X i j = 0 := by simpa using congrFun (congrFun hX2 i) j
  have hneg : (X ^ 2) i j = -X i j := eq_neg_of_add_eq_zero_left hij
  rw [hneg, Int.cast_neg]
  generalize (X i j : ZMod 2) = z
  fin_cases z <;> rfl

/-- Extract the mod-2 matrix `C` from `M ≡ 1 + 2 C (mod 4)` with `M ^ 2 = 1`,
proving `C ^ 2 = C`. -/
private lemma idempotent_of_mod4_eq_one_add_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {C : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hmod : ∀ i j : Fin n,
      (M i j : ZMod 4) =
        (1 : Matrix (Fin n) (Fin n) (ZMod 4)) i j + 2 * ((C i j).val : ZMod 4))
    (hsq : M ^ 2 = 1) : C ^ 2 = C := by
  have heven : ∀ i j : Fin n, (2 : ℤ) ∣ M i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
    intro i j
    apply int_dvd_two_of_zmod4_eq_two_mul (c := C i j)
    have h1cast : ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ZMod 4) =
        (1 : Matrix (Fin n) (Fin n) (ZMod 4)) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [Int.cast_sub, h1cast, hmod i j, add_sub_cancel_left]
  let X : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ (M i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j) / 2
  have hMX : M = 1 + (2 : ℤ) • X := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change M i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j +
      2 * ((M i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j) / 2)
    have hmul := Int.mul_ediv_cancel' (heven i j)
    linarith
  have hXmap : X.map (Int.castRingHom (ZMod 2)) = C := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    apply int_cast_zmod2_of_two_mul_zmod4
    have h1cast : ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ZMod 4) =
        (1 : Matrix (Fin n) (Fin n) (ZMod 4)) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have h2X : 2 * X i j = M i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j :=
      Int.mul_ediv_cancel' (heven i j)
    rw [h2X, Int.cast_sub, h1cast, hmod i j, add_sub_cancel_left]
  have hidemp := half_mod2_idempotent_of_sq_eq_one hMX hsq
  rwa [hXmap] at hidemp

/-! ### Theorem 11: `τ(E₃(2)) = 2` and `2 ≤ κ(E₃(2))` -/

private lemma zmod4_even_mul {x y : ZMod 4} (hx : x = 0 ∨ x = 2) (hy : y = 0 ∨ y = 2) :
    x * y = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma zmod4_even_add {x y : ZMod 4} (hx : x = 0 ∨ x = 2) (hy : y = 0 ∨ y = 2) :
    x + y = 0 ∨ x + y = 2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma zmod4_even_add_self {x : ZMod 4} (hx : x = 0 ∨ x = 2) : x + x = 0 := by
  rcases hx with rfl | rfl <;> decide

/-- Helper: `∑ k : Fin 3, (if k = i then b else if k = j then a else 0) = b + a` for `i ≠ j`. -/
private lemma sum_fin3_two_ite {R : Type*} [AddCommMonoid R] {i j : Fin 3} (hij : i ≠ j) (a b : R) :
    ∑ k : Fin 3, (if k = i then b else if k = j then a else 0) = b + a := by
  have hpt : ∀ k : Fin 3, (if k = i then b else if k = j then a else 0) =
      (if k = i then b else 0) + (if k = j then a else 0) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The mod-4 subgroup `V_off` of matrices `I + 2 X (mod 4)` with zero-diagonal `X`. -/
private def VOffMod4 : Subgroup (SpecialLinearGroup (Fin 3) (ZMod 4)) where
  carrier := { u | ∀ i j : Fin 3,
    (i = j → u.1 i j = 1) ∧ (i ≠ j → u.1 i j = 0 ∨ u.1 i j = 2) }
  one_mem' := fun i j ↦ ⟨fun h ↦ by simp [h], fun h ↦ Or.inl (by simp [h])⟩
  mul_mem' := by
    intro a b ha hb i j
    have hm : (a * b).1 i j = ∑ k : Fin 3, a.1 i k * b.1 k j := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    constructor
    · rintro rfl
      rw [hm, Finset.sum_eq_single i]
      · rw [(ha i i).1 rfl, (hb i i).1 rfl, mul_one]
      · intro k _ hki
        exact zmod4_even_mul ((ha i k).2 hki.symm) ((hb k i).2 hki)
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro hij
      rw [hm]
      have hterm : ∀ k : Fin 3, a.1 i k * b.1 k j =
          if k = i then b.1 i j else if k = j then a.1 i j else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [(ha k k).1 rfl]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, (hb k k).1 rfl]
          · simp [hki, hkj, zmod4_even_mul ((ha i k).2 (Ne.symm hki)) ((hb k j).2 hkj)]
      simp_rw [hterm]
      rw [sum_fin3_two_ite hij]
      exact zmod4_even_add ((hb i j).2 hij) ((ha i j).2 hij)
  inv_mem' := by
    intro a ha
    have hsq : a * a = 1 := by
      apply Subtype.ext; ext i j
      have hm : (a * a).1 i j = ∑ k : Fin 3, a.1 i k * a.1 k j := by
        simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      rw [hm]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · rw [(ha i i).1 rfl]; simp
        · intro k _ hki; exact zmod4_even_mul ((ha i k).2 hki.symm) ((ha k i).2 hki)
        · intro h; exact (h (Finset.mem_univ i)).elim
      · have hterm : ∀ k : Fin 3, a.1 i k * a.1 k j =
            if k = i then a.1 i j else if k = j then a.1 i j else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [(ha k k).1 rfl]
          · by_cases hkj : k = j
            · subst hkj; simp [hki, (ha k k).1 rfl]
            · simp [hki, hkj, zmod4_even_mul ((ha i k).2 (Ne.symm hki)) ((ha k j).2 hkj)]
        simp_rw [hterm]
        rw [sum_fin3_two_ite hij]
        simp [Matrix.one_apply_ne hij, zmod4_even_add_self ((ha i j).2 hij)]
    have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right hsq
    rwa [hinv]

private lemma voff_sq_eq_one {u : SpecialLinearGroup (Fin 3) (ZMod 4)} (hu : u ∈ VOffMod4) :
    u ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext; ext i j
  have hm : (u * u).1 i j = ∑ k : Fin 3, u.1 i k * u.1 k j := by
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  rw [hm]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · rw [(hu i i).1 rfl]; simp
    · intro k _ hki; exact zmod4_even_mul ((hu i k).2 hki.symm) ((hu k i).2 hki)
    · intro h; exact (h (Finset.mem_univ i)).elim
  · have hterm : ∀ k : Fin 3, u.1 i k * u.1 k j =
        if k = i then u.1 i j else if k = j then u.1 i j else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [(hu k k).1 rfl]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, (hu k k).1 rfl]
        · simp [hki, hkj, zmod4_even_mul ((hu i k).2 (Ne.symm hki)) ((hu k j).2 hkj)]
    simp_rw [hterm]
    rw [sum_fin3_two_ite hij]
    simp [Matrix.one_apply_ne hij, zmod4_even_add_self ((hu i j).2 hij)]

private lemma e3_two_mod4_mem_voff {g : SpecialLinearGroup (Fin 3) ℤ} (hg : g ∈ E3 2) :
    modNHom 3 4 g ∈ VOffMod4 := by
  have hle : E3 2 ≤ VOffMod4.comap (modNHom 3 4) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, hij, rfl⟩
    intro a b
    change (a = b → ((1 + Matrix.single i j (2 : ℤ)) a b : ZMod 4) = 1) ∧
      (a ≠ b → ((1 + Matrix.single i j (2 : ℤ)) a b : ZMod 4) = 0 ∨
        ((1 + Matrix.single i j (2 : ℤ)) a b : ZMod 4) = 2)
    fin_cases i <;> fin_cases j <;> try (exact (hij rfl).elim)
    all_goals fin_cases a <;> fin_cases b <;> decide
  exact hle hg

/-- Unique nonzero zero-diagonal idempotent in `M₃(ZMod 2)` is `J - I`. -/
private lemma unique_zeroDiag_idempotent (c01 c02 c10 c12 c20 c21 : ZMod 2) :
    (!![0, c01, c02; c10, 0, c12; c20, c21, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
      !![0, c01, c02; c10, 0, c12; c20, c21, 0] =
      !![0, c01, c02; c10, 0, c12; c20, c21, 0] →
    (c01 = 0 ∧ c02 = 0 ∧ c10 = 0 ∧ c12 = 0 ∧ c20 = 0 ∧ c21 = 0) ∨
    (c01 = 1 ∧ c02 = 1 ∧ c10 = 1 ∧ c12 = 1 ∧ c20 = 1 ∧ c21 = 1) := by
  intro h
  have h01 : c02 * c21 = c01 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 1
  have h02 : c01 * c12 = c02 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 2
  have h10 : c12 * c20 = c10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 1) 0
  have h12 : c10 * c02 = c12 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 1) 2
  have h20 : c21 * c10 = c20 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 2) 0
  have h21 : c20 * c01 = c21 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 2) 1
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    match x with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hz c01 with rfl | rfl
  · left
    have hc02 : c02 = 0 := by simpa using h02.symm
    have hc12 : c12 = 0 := by simpa [hc02] using h12.symm
    have hc10 : c10 = 0 := by simpa [hc12] using h10.symm
    have hc20 : c20 = 0 := by simpa [hc10] using h20.symm
    have hc21 : c21 = 0 := by simpa [hc20] using h21.symm
    exact ⟨rfl, hc02, hc10, hc12, hc20, hc21⟩
  · right
    have hc02 : c02 = 1 := by
      rcases hz c02 with h0 | h1
      · simp [h0] at h01
      · exact h1
    have hc21 : c21 = 1 := by
      rcases hz c21 with h0 | h1
      · simp [h0] at h01
      · exact h1
    have hc12 : c12 = 1 := by simpa [hc02] using h02
    have hc20 : c20 = 1 := by simpa [hc21] using h21
    have hc10 : c10 = 1 := by simpa [hc12, hc20] using h10.symm
    exact ⟨rfl, hc02, hc10, hc12, hc20, hc21⟩

private lemma elemSL3_inv (i j : Fin 3) (hij : i ≠ j) (m : ℤ) :
    (elemSL3 i j hij m)⁻¹ = elemSL3 i j hij (-m) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change (1 + Matrix.single i j (-m)) * (1 + Matrix.single i j m) = 1
  ext a b
  fin_cases i <;> fin_cases j <;> try (exact (hij rfl).elim)
  all_goals
    fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- **Theorem 11 (Level-2 elementary hexagon group torsion ceiling)**:
`τ(E₃(2)) = 2` and `2 ≤ κ(E₃(2))`. -/
theorem e3_two_finiteSubgroupCeiling :
    finiteSubgroupCeiling (E3 2) = 2 ∧ (2 : ℕ∞) ≤ Collision.collisionCapacity (E3 2) := by
  have hmem_pos : ∀ (i j : Fin 3) (hij : i ≠ j), elemSL3 i j hij 2 ∈ E3 2 :=
    fun i j hij ↦ Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  have hmem_neg : ∀ (i j : Fin 3) (hij : i ≠ j), elemSL3 i j hij (-2) ∈ E3 2 :=
    fun i j hij ↦ by rw [← elemSL3_inv]; exact (E3 2).inv_mem (hmem_pos i j hij)
  let wSL : SpecialLinearGroup (Fin 3) ℤ :=
    elemSL3 1 0 (by decide) (-2) * elemSL3 1 2 (by decide) (-2) *
    elemSL3 0 1 (by decide) (-2) * elemSL3 2 1 (by decide) 2 *
    elemSL3 0 2 (by decide) (-2) * elemSL3 2 0 (by decide) 2
  have hw_mem : wSL ∈ E3 2 :=
    (E3 2).mul_mem ((E3 2).mul_mem ((E3 2).mul_mem ((E3 2).mul_mem ((E3 2).mul_mem
      (hmem_neg 1 0 (by decide)) (hmem_neg 1 2 (by decide))) (hmem_neg 0 1 (by decide)))
      (hmem_pos 2 1 (by decide))) (hmem_neg 0 2 (by decide))) (hmem_pos 2 0 (by decide))
  let w : E3 2 := ⟨wSL, hw_mem⟩
  have hw_mat : w.1.1 = !![-3, -2, -2; 2, 1, 2; 2, 2, 1] := by
    dsimp only [w, wSL]
    simp only [SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elemSL3, Matrix.mul_apply, Fin.sum_univ_three]
  have hw_sq : w ^ 2 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [sq]
    change w.1.1 * w.1.1 = 1
    rw [hw_mat]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have h00 := congrArg (fun x : E3 2 ↦ x.1.1 0 0) h1
    rw [hw_mat] at h00
    simp at h00
  have hge2 : (2 : ℕ∞) ≤ finiteSubgroupCeiling (E3 2) := by
    have hord : orderOf w = 2 := orderOf_eq_prime hw_sq hw_ne1
    have _ : Finite (Subgroup.zpowers w) := finite_zpowers_of_pow_eq_one (by decide) hw_sq
    have hcard : Nat.card (Subgroup.zpowers w) = 2 := by rw [Nat.card_zpowers, hord]
    calc (2 : ℕ∞) = (Nat.card (Subgroup.zpowers w) : ℕ∞) := by rw [hcard]; rfl
      _ ≤ finiteSubgroupCeiling (E3 2) := card_le_finiteSubgroupCeiling (Subgroup.zpowers w)
  have hle2 : finiteSubgroupCeiling (E3 2) ≤ 2 := by
    refine iSup_le fun H ↦ iSup_le fun hfin ↦ ?_
    have _ : Finite H := hfin
    have htf4 : IsMulTorsionFree (Gamma 3 4) := gamma_torsionFree 3 4 (by decide)
    let JI : Matrix (Fin 3) (Fin 3) (ZMod 4) := !![1, 2, 2; 2, 1, 2; 2, 2, 1]
    have hmod_cases : ∀ h : H, (modNHom 3 4 h.1.1).1 = 1 ∨ (modNHom 3 4 h.1.1).1 = JI := by
      intro h
      by_cases h1 : h = 1
      · left; rw [h1]; simp
      · right
        have hfin_h : IsOfFinOrder h := isOfFinOrder_of_finite h
        obtain ⟨n, hn, hhn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_h
        have hvoff : modNHom 3 4 h.1.1 ∈ VOffMod4 := e3_two_mod4_mem_voff h.1.2
        have hsq_g4 : h.1.1 ^ 2 ∈ Gamma 3 4 := by
          change modNHom 3 4 (h.1.1 ^ 2) = 1
          rw [map_pow]; exact voff_sq_eq_one hvoff
        have hsq_eq1 : h.1.1 ^ 2 = 1 := by
          let g2 : Gamma 3 4 := ⟨h.1.1 ^ 2, hsq_g4⟩
          have hg2n : g2 ^ n = 1 := by
            apply Subtype.ext
            change (h.1.1 ^ 2) ^ n = 1
            rw [← pow_mul, mul_comm, pow_mul]
            have : h.1.1 ^ n = 1 := congrArg (fun x : H ↦ x.1.1) hhn
            rw [this, one_pow]
          have hg2_1 : g2 = 1 :=
            htf4.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right g2) (by rw [hg2n, one_pow])
          exact congrArg Subtype.val hg2_1
        have hMsq : h.1.1.1 ^ 2 = 1 := by
          have := congrArg (fun M : SpecialLinearGroup (Fin 3) ℤ ↦ M.1) hsq_eq1
          simpa [sq] using this
        let bit : ZMod 4 → ZMod 2 := fun z ↦ if z = 0 then 0 else 1
        let m4 : Matrix (Fin 3) (Fin 3) (ZMod 4) := (modNHom 3 4 h.1.1).1
        let C : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
          !![0, bit (m4 0 1), bit (m4 0 2);
             bit (m4 1 0), 0, bit (m4 1 2);
             bit (m4 2 0), bit (m4 2 1), 0]
        have hmodC : ∀ i j : Fin 3,
            (h.1.1.1 i j : ZMod 4) =
              (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((C i j).val : ZMod 4) := by
          have hoff : ∀ i j : Fin 3, i ≠ j →
              m4 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j +
                2 * ((bit (m4 i j)).val : ZMod 4) := fun i j hij ↦ by
            rw [Matrix.one_apply_ne hij, zero_add]
            rcases (hvoff i j).2 hij with h0 | h2
            · simp [m4, bit, h0]
            · rw [show m4 i j = 2 from h2]; decide
          intro i j
          change m4 i j = _
          match i, j with
          | 0, 0 => simp [C, m4, (hvoff 0 0).1 rfl]
          | 1, 1 => simp [C, m4, (hvoff 1 1).1 rfl]
          | 2, 2 => simp [C, m4, (hvoff 2 2).1 rfl]
          | 0, 1 => exact hoff 0 1 (by decide)
          | 0, 2 => exact hoff 0 2 (by decide)
          | 1, 0 => exact hoff 1 0 (by decide)
          | 1, 2 => exact hoff 1 2 (by decide)
          | 2, 0 => exact hoff 2 0 (by decide)
          | 2, 1 => exact hoff 2 1 (by decide)
        have hidemp : C * C = C := by
          rw [← sq]; exact idempotent_of_mod4_eq_one_add_two hmodC hMsq
        rcases unique_zeroDiag_idempotent _ _ _ _ _ _ hidemp with hzero | hall1
        · exfalso
          have hker : h.1.1 ∈ Gamma 3 4 := by
            apply Subtype.ext; ext i j
            have h1 := hmodC i j
            change (h.1.1.1 i j : ZMod 4) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j
            rw [h1]
            match i, j with
            | 0, 0 => simp [C]
            | 1, 1 => simp [C]
            | 2, 2 => simp [C]
            | 0, 1 => simp [C, hzero.1]
            | 0, 2 => simp [C, hzero.2.1]
            | 1, 0 => simp [C, hzero.2.2.1]
            | 1, 2 => simp [C, hzero.2.2.2.1]
            | 2, 0 => simp [C, hzero.2.2.2.2.1]
            | 2, 1 => simp [C, hzero.2.2.2.2.2]
          have hg1 : (⟨h.1.1, hker⟩ : Gamma 3 4) = 1 :=
            htf4.eq_of_pow_eq_pow_of_commute (by decide : (2 : ℕ) ≠ 0) (Commute.one_right _)
              (by rw [one_pow]; apply Subtype.ext; exact hsq_eq1)
          exact h1 (Subtype.ext (Subtype.ext (congrArg (fun x : Gamma 3 4 ↦ x.1) hg1)))
        · ext i j
          have h1 := hmodC i j
          have h2 : (2 : ZMod 4) * ZMod.cast (1 : ZMod 2) = 2 := by decide
          change (h.1.1.1 i j : ZMod 4) = JI i j
          rw [h1]
          match i, j with
          | 0, 0 => simp [C, JI]
          | 1, 1 => simp [C, JI]
          | 2, 2 => simp [C, JI]
          | 0, 1 => simp [C, JI, hall1.1, h2]
          | 0, 2 => simp [C, JI, hall1.2.1, h2]
          | 1, 0 => simp [C, JI, hall1.2.2.1, h2]
          | 1, 2 => simp [C, JI, hall1.2.2.2.1, h2]
          | 2, 0 => simp [C, JI, hall1.2.2.2.2.1, h2]
          | 2, 1 => simp [C, JI, hall1.2.2.2.2.2, h2]
    let emb : H → Fin 2 := fun h ↦ if (modNHom 3 4 h.1.1).1 = 1 then 0 else 1
    have hJI : JI ≠ 1 := fun h ↦ by
      have h01 : (2 : ZMod 4) = 0 := congrFun (congrFun h 0) 1
      revert h01; decide
    have hemb : Function.Injective emb := by
      intro h₁ h₂ heq
      have hsame : (modNHom 3 4 h₁.1.1).1 = (modNHom 3 4 h₂.1.1).1 := by
        rcases hmod_cases h₁ with ha | ha <;> rcases hmod_cases h₂ with hb | hb
        · rw [ha, hb]
        · exfalso; simp [emb, ha, hb, hJI] at heq
        · exfalso; simp [emb, ha, hb, hJI] at heq
        · rw [ha, hb]
      have hker : (h₁ * h₂⁻¹).1.1 ∈ Gamma 3 4 := by
        change modNHom 3 4 (h₁.1.1 * h₂.1.1⁻¹) = 1
        rw [map_mul, map_inv, Subtype.ext hsame, mul_inv_cancel]
      have hfin_diff : IsOfFinOrder (h₁ * h₂⁻¹) := isOfFinOrder_of_finite _
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_diff
      have hg1 : (⟨(h₁ * h₂⁻¹).1.1, hker⟩ : Gamma 3 4) = 1 :=
        htf4.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right _) (by
          apply Subtype.ext
          have := congrArg (fun x : H ↦ x.1.1) hpow
          simpa using this)
      have hdiff1 : h₁ * h₂⁻¹ = 1 :=
        Subtype.ext (Subtype.ext (congrArg (fun x : Gamma 3 4 ↦ x.1) hg1))
      exact mul_inv_eq_one.mp hdiff1
    have hcard_le : Nat.card H ≤ 2 := by
      let _ : Fintype H := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_injective emb hemb).trans (by simp)
    exact_mod_cast hcard_le
  have htau2 : finiteSubgroupCeiling (E3 2) = 2 := le_antisymm hle2 hge2
  exact ⟨htau2, htau2 ▸ finiteSubgroupCeiling_le_collisionCapacity (E3 2)⟩

/-! ### Theorem 13: `κ(SL3UnimodularParabolic) = 6` -/

/-- Top-left `2 × 2` block projection `SL3UnimodularParabolic →* SL₂(ℤ)`. -/
private def parabolicProj :
    SL3UnimodularParabolic →* SpecialLinearGroup (Fin 2) ℤ where
  toFun g :=
    ⟨!![g.1.1 0 0, g.1.1 0 1; g.1.1 1 0, g.1.1 1 1], by
      have hd := g.1.2
      rw [Matrix.det_fin_three] at hd
      simp only [g.2.1, g.2.2.1, g.2.2.2] at hd
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith⟩
  map_one' := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    change !![(a.1.1 * b.1.1) 0 0, (a.1.1 * b.1.1) 0 1;
              (a.1.1 * b.1.1) 1 0, (a.1.1 * b.1.1) 1 1] =
      !![a.1.1 0 0, a.1.1 0 1; a.1.1 1 0, a.1.1 1 1] *
      !![b.1.1 0 0, b.1.1 0 1; b.1.1 1 0, b.1.1 1 1]
    ext i j
    match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, a.2.1]
    | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, a.2.1]
    | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, a.2.2.1]
    | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, a.2.2.1]

/-- The kernel of `parabolicProj` embeds additively into `ℤ × ℤ`, hence is diffuse by
lexicographic extremality. -/
private lemma parabolicProj_ker_diffuse : Collision.Diffuse parabolicProj.ker := by
  let xCoord : parabolicProj.ker → ℤ := fun g ↦ g.1.1.1 2 0
  let yCoord : parabolicProj.ker → ℤ := fun g ↦ g.1.1.1 2 1
  have hcoord_mul : ∀ a b : parabolicProj.ker,
      xCoord (a * b) = xCoord a + xCoord b ∧ yCoord (a * b) = yCoord a + yCoord b := by
    intro a b
    have hb00 : b.1.1.1 0 0 = 1 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 0) b.2
    have hb01 : b.1.1.1 0 1 = 0 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 1) b.2
    have hb10 : b.1.1.1 1 0 = 0 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 1 0) b.2
    have hb11 : b.1.1.1 1 1 = 1 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 1 1) b.2
    constructor
    · change (a.1.1.1 * b.1.1.1) 2 0 = a.1.1.1 2 0 + b.1.1.1 2 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, hb00, hb10, a.1.2.2.2]
    · change (a.1.1.1 * b.1.1.1) 2 1 = a.1.1.1 2 1 + b.1.1.1 2 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, hb01, hb11, a.1.2.2.2]
  have hcoord_one : xCoord 1 = 0 ∧ yCoord 1 = 0 := ⟨by simp [xCoord], by simp [yCoord]⟩
  have hcoord_inv : ∀ g : parabolicProj.ker,
      xCoord g⁻¹ = -xCoord g ∧ yCoord g⁻¹ = -yCoord g := fun g ↦ by
    have h := hcoord_mul g g⁻¹
    rw [mul_inv_cancel, hcoord_one.1, hcoord_one.2] at h
    exact ⟨by linarith, by linarith⟩
  have hcoord_inj : ∀ a b : parabolicProj.ker,
      xCoord a = xCoord b → yCoord a = yCoord b → a = b := by
    intro a b hx hy
    have ha00 : a.1.1.1 0 0 = 1 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 0) a.2
    have ha01 : a.1.1.1 0 1 = 0 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 1) a.2
    have ha10 : a.1.1.1 1 0 = 0 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 1 0) a.2
    have ha11 : a.1.1.1 1 1 = 1 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 1 1) a.2
    have hb00 : b.1.1.1 0 0 = 1 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 0) b.2
    have hb01 : b.1.1.1 0 1 = 0 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 1) b.2
    have hb10 : b.1.1.1 1 0 = 0 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 1 0) b.2
    have hb11 : b.1.1.1 1 1 = 1 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 1 1) b.2
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i j
    match i, j with
    | 0, 0 => exact ha00.trans hb00.symm
    | 0, 1 => exact ha01.trans hb01.symm
    | 0, 2 => exact a.1.2.1.trans b.1.2.1.symm
    | 1, 0 => exact ha10.trans hb10.symm
    | 1, 1 => exact ha11.trans hb11.symm
    | 1, 2 => exact a.1.2.2.1.trans b.1.2.2.1.symm
    | 2, 0 => exact hx
    | 2, 1 => exact hy
    | 2, 2 => exact a.1.2.2.2.trans b.1.2.2.2.symm
  classical
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨a₁, ha₁, hxmax⟩ := Finset.exists_max_image A xCoord hA
  let B := A.filter fun a ↦ xCoord a = xCoord a₁
  have hBne : B.Nonempty := ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, rfl⟩⟩
  obtain ⟨a₀, ha₀B, hymax⟩ := Finset.exists_max_image B yCoord hBne
  have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀B).1
  have ha₀x : xCoord a₀ = xCoord a₁ := (Finset.mem_filter.mp ha₀B).2
  refine ⟨a₀, isExtremal_iff.mpr ⟨ha₀A, fun g h1 h2 ↦ ?_⟩⟩
  have hgx1 : xCoord g + xCoord a₀ ≤ xCoord a₀ := by
    have := hxmax (g * a₀) h1; rw [(hcoord_mul g a₀).1, ← ha₀x] at this; exact this
  have hgx2 : -xCoord g + xCoord a₀ ≤ xCoord a₀ := by
    have := hxmax (g⁻¹ * a₀) h2; rw [(hcoord_mul g⁻¹ a₀).1, (hcoord_inv g).1, ← ha₀x] at this
    exact this
  have hgx0 : xCoord g = 0 := by omega
  have h1B : g * a₀ ∈ B :=
    Finset.mem_filter.mpr ⟨h1, by rw [(hcoord_mul g a₀).1, hgx0, zero_add, ha₀x]⟩
  have h2B : g⁻¹ * a₀ ∈ B :=
    Finset.mem_filter.mpr
      ⟨h2, by rw [(hcoord_mul g⁻¹ a₀).1, (hcoord_inv g).1, hgx0, neg_zero, zero_add, ha₀x]⟩
  have hgy1 : yCoord g + yCoord a₀ ≤ yCoord a₀ := by
    have := hymax (g * a₀) h1B; rw [(hcoord_mul g a₀).2] at this; exact this
  have hgy2 : -yCoord g + yCoord a₀ ≤ yCoord a₀ := by
    have := hymax (g⁻¹ * a₀) h2B; rw [(hcoord_mul g⁻¹ a₀).2, (hcoord_inv g).2] at this; exact this
  have hgy0 : yCoord g = 0 := by omega
  exact hcoord_inj g 1 (hgx0.trans hcoord_one.1.symm) (hgy0.trans hcoord_one.2.symm)

/-- `κ(SL₂(ℤ)) ≤ 6` via Part 2 over `ℚ = ⊥ : Subfield ℂ` and the sum-of-squares
obstructions in `ℚ`. -/
private lemma collisionCapacity_sl2Z_le_six :
    Collision.collisionCapacity (SpecialLinearGroup (Fin 2) ℤ) ≤ 6 := by
  let K : Subfield ℂ := ⊥
  have hK : IsRigidTraceField K := ratSubfield_isRigidTraceField
  let toK : ℤ →+* K := Int.castRingHom K
  have htoK_inj : Function.Injective toK := fun a b hab ↦ by
    have hC : (a : ℂ) = (b : ℂ) := congrArg Subtype.val hab
    exact_mod_cast hC
  let sl2ToK : SpecialLinearGroup (Fin 2) ℤ →* SL2 K := SpecialLinearGroup.map toK
  have hsl2_inj : Function.Injective sl2ToK := map_sl2_injective htoK_inj
  let psl2ToK : PSL2 ℤ →* PSL2 K := mapPSL2 toK
  have hpsl2_inj : Function.Injective psl2ToK := mapPSL2_injective htoK_inj
  have htr_int : ∀ g : SpecialLinearGroup (Fin 2) ℤ,
      ‖Matrix.trace ((sl2ToK g).1.map K.subtype)‖ < 2 →
      Matrix.trace (sl2ToK g).1 ∈ ({(-1 : K), 0, 1} : Set K) := by
    intro g hlt
    have htrC : Matrix.trace ((sl2ToK g).1.map K.subtype) = ((Matrix.trace g.1 : ℤ) : ℂ) := by
      simp [sl2ToK, toK, Matrix.trace, Matrix.diag]
    rw [htrC] at hlt
    have hcases : Matrix.trace g.1 = -1 ∨ Matrix.trace g.1 = 0 ∨ Matrix.trace g.1 = 1 := by
      have habs : |((Matrix.trace g.1 : ℤ) : ℝ)| < 2 := by simpa [Complex.norm_intCast] using hlt
      have habsZ : |Matrix.trace g.1| < 2 := by exact_mod_cast habs
      rw [abs_lt] at habsZ; omega
    have htrK : Matrix.trace (sl2ToK g).1 = ((Matrix.trace g.1 : ℤ) : K) := by
      simp [sl2ToK, toK, Matrix.trace, Matrix.diag]
    rw [htrK]
    rcases hcases with h | h | h <;> simp [h]
  let eSL : SpecialLinearGroup (Fin 2) ℤ ≃* sl2ToK.range :=
    MulEquiv.ofBijective sl2ToK.rangeRestrict
      ⟨fun _ _ h ↦ hsl2_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have htrSL : HasIntegralSubTwoTraces K sl2ToK.range := by
    rintro ⟨_, g, rfl⟩ hlt; exact htr_int g hlt
  have hSL_eq_tau : Collision.collisionCapacity (SpecialLinearGroup (Fin 2) ℤ) =
      finiteSubgroupCeiling (SpecialLinearGroup (Fin 2) ℤ) := by
    rw [collisionCapacity_congr eSL, finiteSubgroupCeiling_congr eSL]
    exact (TraceGram.collisionCapacity_eq_finiteSubgroupCeiling_sl2 K hK sl2ToK.range htrSL).1
  have hmemQ : ∀ x : K, ∃ p : ℚ, (x : ℂ) = (p : ℂ) := by
    let S : Subfield ℂ :=
      { carrier := Set.range ((↑) : ℚ → ℂ)
        zero_mem' := ⟨0, by simp⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, by push_cast; rfl⟩
        neg_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨-p, by push_cast; rfl⟩
        mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, by push_cast; rfl⟩
        inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨p⁻¹, by push_cast; rfl⟩ }
    intro x
    obtain ⟨p, hp⟩ := (bot_le : K ≤ S) x.2
    exact ⟨p, hp.symm⟩
  have hno_sos : ∀ (c : ℕ) (X Y Z : K), 0 < c → X ^ 2 + Y ^ 2 + (c : K) * Z ^ 2 = 0 →
      X = 0 ∧ Y = 0 ∧ Z = 0 := by
    intro c X Y Z hc hsum
    obtain ⟨px, hpx⟩ := hmemQ X
    obtain ⟨py, hpy⟩ := hmemQ Y
    obtain ⟨pz, hpz⟩ := hmemQ Z
    have hQ : px ^ 2 + py ^ 2 + (c : ℚ) * pz ^ 2 = 0 := by
      have hC := congrArg K.subtype hsum
      simp only [map_add, map_pow, map_mul, map_natCast, map_zero] at hC
      change (X : ℂ) ^ 2 + (Y : ℂ) ^ 2 + (c : ℂ) * (Z : ℂ) ^ 2 = 0 at hC
      rw [hpx, hpy, hpz] at hC
      exact_mod_cast hC
    have hcQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hpx0 : px = 0 := by nlinarith [sq_nonneg px, sq_nonneg py, sq_nonneg pz]
    have hpy0 : py = 0 := by nlinarith [sq_nonneg px, sq_nonneg py, sq_nonneg pz]
    have hpz0 : pz = 0 := by
      rw [hpx0, hpy0] at hQ
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_add] at hQ
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ).resolve_left hcQ.ne')
    exact ⟨Subtype.ext (by simp [hpx, hpx0]), Subtype.ext (by simp [hpy, hpy0]),
      Subtype.ext (by simp [hpz, hpz0])⟩
  let ePSL : PSL2 ℤ ≃* psl2ToK.range :=
    MulEquiv.ofBijective psl2ToK.rangeRestrict
      ⟨fun _ _ h ↦ hpsl2_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have htrPSL : HasIntegralSubTwoTracesPSL K psl2ToK.range := by
    intro g hg hlt
    obtain ⟨q, hqg⟩ := hg
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hproj : projPSL K (sl2ToK g₀) = projPSL K g := hqg
    rcases (projPSL_eq_iff (sl2ToK g₀) g).mp hproj with h1 | h2
    · rw [← h1] at hlt ⊢; exact htr_int g₀ hlt
    · have hg_eq : g = negOneSL2 K * sl2ToK g₀ := by rw [h2, ← mul_assoc, negOneSL2_sq, one_mul]
      rw [hg_eq, trace_map_subtype, negOneSL2_trace, NegMemClass.coe_neg, norm_neg,
        ← trace_map_subtype] at hlt
      have hmem := htr_int g₀ hlt
      rw [hg_eq, negOneSL2_trace]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
      rcases hmem with h | h | h <;> simp [h]
  have hPSL_le3 : Collision.collisionCapacity (PSL2 ℤ) ≤ 3 := by
    rw [collisionCapacity_congr ePSL]
    refine (psl2_capacity_le_of_no_subgroups hK psl2ToK.range htrPSL).2 ?_ ?_
    · rintro ⟨u, v, _, _, hu0, hv0, huv0⟩
      set a := u.1 0 0; set b := u.1 0 1; set c := u.1 1 0
      set x := v.1 0 0; set y := v.1 0 1; set z := v.1 1 0
      have hu11 : u.1 1 1 = -a := by
        have : u.1 0 0 + u.1 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hu0
        linear_combination this
      have hv11 : v.1 1 1 = -x := by
        have : v.1 0 0 + v.1 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hv0
        linear_combination this
      have hdet_u : a ^ 2 + b * c = -1 := by
        have h := u.2; rw [Matrix.det_fin_two, hu11] at h; linear_combination -h
      have hdet_v : x ^ 2 + y * z = -1 := by
        have h := v.2; rw [Matrix.det_fin_two, hv11] at h; linear_combination -h
      have htr_uv : 2 * a * x + b * z + c * y = 0 := by
        have h := sl2_fricke u v
        rw [hu0, hv0, huv0, mul_zero, add_zero] at h
        simp only [SpecialLinearGroup.coe_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_two, hu11, hv11] at h
        linear_combination h
      have hsum : (b * x - a * y) ^ 2 + y ^ 2 + ((1 : ℕ) : K) * b ^ 2 = 0 := by
        push_cast; linear_combination b ^ 2 * hdet_v - b * y * htr_uv + y ^ 2 * hdet_u
      obtain ⟨_, _, hb0⟩ := hno_sos 1 _ _ _ Nat.zero_lt_one hsum
      rw [hb0, zero_mul, add_zero] at hdet_u
      obtain ⟨pa, hpa⟩ := hmemQ a
      have hQ : pa ^ 2 = -1 := by
        have hC := congrArg K.subtype hdet_u
        simp only [map_pow, map_neg, map_one] at hC
        change (a : ℂ) ^ 2 = -1 at hC
        rw [hpa] at hC
        exact_mod_cast hC
      nlinarith [sq_nonneg pa]
    · rintro ⟨u, v, _, _, hu1, hv0, huv0⟩
      set a := u.1 0 0; set b := u.1 0 1; set c := u.1 1 0
      set x := v.1 0 0; set y := v.1 0 1; set z := v.1 1 0
      have hu11 : u.1 1 1 = 1 - a := by
        have : u.1 0 0 + u.1 1 1 = 1 := by simpa [Matrix.trace, Matrix.diag] using hu1
        linear_combination this
      have hv11 : v.1 1 1 = -x := by
        have : v.1 0 0 + v.1 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hv0
        linear_combination this
      have hdet_u : a ^ 2 - a + b * c = -1 := by
        have h := u.2; rw [Matrix.det_fin_two, hu11] at h; linear_combination -h
      have hdet_v : x ^ 2 + y * z = -1 := by
        have h := v.2; rw [Matrix.det_fin_two, hv11] at h; linear_combination -h
      have htr_uv : (2 * a - 1) * x + b * z + c * y = 0 := by
        have h := sl2_fricke u v
        rw [hu1, hv0, huv0, mul_zero, add_zero] at h
        simp only [SpecialLinearGroup.coe_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_two, hu11, hv11] at h
        linear_combination h
      have hsum : (2 * b * x - (2 * a - 1) * y) ^ 2 + (2 * b) ^ 2 + ((3 : ℕ) : K) * y ^ 2 = 0 := by
        push_cast; linear_combination 4 * b ^ 2 * hdet_v - 4 * b * y * htr_uv + 4 * y ^ 2 * hdet_u
      obtain ⟨_, h2b0, _⟩ := hno_sos 3 _ _ _ (by decide) hsum
      have hb0 : b = 0 := by
        have h2ne : (2 : K) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp h2b0).resolve_left h2ne
      rw [hb0, zero_mul, add_zero] at hdet_u
      have haC : (a : ℂ) ^ 2 - (a : ℂ) = -1 := by
        have hC := congrArg (Subtype.val : K → ℂ) hdet_u
        simpa using hC
      have hsq3 : ((a + a - 1 : K) : ℂ) ^ 2 = (-3 : ℂ) := by
        have hval : ((a + a - 1 : K) : ℂ) = (a : ℂ) + (a : ℂ) - 1 := by simp
        rw [hval]; linear_combination 4 * haC
      exact hK.1 _ (a + a - 1).2 hsq3
  have hnegZ : negOneSL2 ℤ ≠ 1 := by
    intro h; have := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ ↦ M.1 0 0) h
    simp [negOneSL2] at this
  calc Collision.collisionCapacity (SpecialLinearGroup (Fin 2) ℤ)
      = finiteSubgroupCeiling (SpecialLinearGroup (Fin 2) ℤ) := hSL_eq_tau
    _ = 2 * finiteSubgroupCeiling (PSL2 ℤ) := finiteSubgroupCeiling_sl2_eq_two_mul_psl2 hnegZ
    _ ≤ 2 * Collision.collisionCapacity (PSL2 ℤ) :=
        mul_le_mul_right (finiteSubgroupCeiling_le_collisionCapacity (PSL2 ℤ)) 2
    _ ≤ 2 * 3 := mul_le_mul_right hPSL_le3 2
    _ = 6 := by decide

/-- **Theorem 13 (Exact capacity of `ℤ² ⋊ SL₂(ℤ)`)**:
`Collision.collisionCapacity SL3UnimodularParabolic = 6`. -/
theorem collisionCapacity_sl3UnimodularParabolic :
    Collision.collisionCapacity SL3UnimodularParabolic = 6 := by
  have _ : Collision.Diffuse parabolicProj.ker := parabolicProj_ker_diffuse
  have hle6 : Collision.collisionCapacity SL3UnimodularParabolic ≤ 6 :=
    (collisionCapacity_le_of_diffuse_ker parabolicProj).trans collisionCapacity_sl2Z_le_six
  let gSL : SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![0, -1, 0; 1, 1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; decide⟩
  let g : SL3UnimodularParabolic := ⟨gSL, ⟨by decide, by decide, by decide⟩⟩
  have hcoe_pow : ∀ k : ℕ, (g ^ k).1.1 = gSL.1 ^ k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (g ^ n).1.1 * gSL.1 = gSL.1 ^ n * gSL.1
      rw [ih]
  have hg6 : g ^ 6 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [hcoe_pow 6]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hg_ord : orderOf g = 6 := by
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hg6⟩
    have hdvd : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
    have hpos : 0 < orderOf g := hfin.orderOf_pos
    have hne : ∀ k : ℕ, 1 ≤ k → k < 6 → g ^ k ≠ 1 := by
      intro k hk1 hk6 h1
      have hm : gSL.1 ^ k = 1 := by rw [← hcoe_pow k, h1]; rfl
      interval_cases k
      · exact absurd (congrFun (congrFun hm 0) 0) (by decide)
      · exact absurd (congrFun (congrFun hm 0) 0) (by decide)
      · exact absurd (congrFun (congrFun hm 0) 0) (by decide)
      · exact absurd (congrFun (congrFun hm 0) 0) (by decide)
      · exact absurd (congrFun (congrFun hm 0) 1) (by decide)
    by_contra hne6
    have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    exact hne (orderOf g) hpos (by omega) (pow_orderOf_eq_one g)
  have _ : Finite (Subgroup.zpowers g) := finite_zpowers_of_pow_eq_one (by decide) hg6
  have hge6 : (6 : ℕ∞) ≤ Collision.collisionCapacity SL3UnimodularParabolic := by
    have hcard : Nat.card (Subgroup.zpowers g) = 6 := by rw [Nat.card_zpowers, hg_ord]
    calc (6 : ℕ∞) = (Nat.card (Subgroup.zpowers g) : ℕ∞) := by rw [hcard]; rfl
      _ ≤ Collision.collisionCapacity SL3UnimodularParabolic :=
          card_le_collisionCapacity_of_finite_subgroup (Subgroup.zpowers g)
  exact le_antisymm hle6 hge6

/-! ### Theorem 14: Exponential rank-growth `2 ^ k ≤ κ(H)` in `SL_{3k}(ℤ)` -/

/-- The four `3 × 3` mod-4 matrices of `V4Mod4 ≤ SL₃(ZMod 4)`. -/
private def v4Mat : Fin 4 → Matrix (Fin 3) (Fin 3) (ZMod 4)
  | 0 => SL3UP.v0Mat
  | 1 => SL3UP.v1Mat
  | 2 => SL3UP.v2Mat
  | 3 => SL3UP.v3Mat

/-- The four `3 × 3` mod-2 half-classes `X = (V - I)/2 mod 2`. -/
private def x4Mat : Fin 4 → Matrix (Fin 3) (Fin 3) (ZMod 2)
  | 0 => 0
  | 1 => SL3UP.x1Mat
  | 2 => SL3UP.x2Mat
  | 3 => SL3UP.x3Mat

private lemma v4Mat_zero : v4Mat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma v4Mat_mul : ∀ r s : Fin 4, ∃ t : Fin 4, v4Mat r * v4Mat s = v4Mat t := by
  intro r s; fin_cases r <;> fin_cases s
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

private lemma v4Mat_sq : ∀ r : Fin 4, v4Mat r * v4Mat r = 1 := by
  intro r; fin_cases r <;> decide

private lemma v4Mat_spec : ∀ (r : Fin 4) (i j : Fin 3),
    v4Mat r i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((x4Mat r i j).val : ZMod 4) := by
  intro r i j; fin_cases r <;> fin_cases i <;> fin_cases j <;> decide

private lemma x4Mat_idempotent_iff : ∀ r : Fin 4, x4Mat r * x4Mat r = x4Mat r → r = 0 := by
  decide

/-- Index equivalence `Fin k × Fin 3 ≃ Fin (3 * k)` (`(t, a) ↦ 3 * t + a`). -/
private def blockEquiv (k : ℕ) : Fin k × Fin 3 ≃ Fin (3 * k) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)
  left_inv p := by
    ext
    · change (3 * p.1.val + p.2.val) / 3 = p.1.val; omega
    · change (3 * p.1.val + p.2.val) % 3 = p.2.val; omega
  right_inv i := by
    ext; change 3 * (i.val / 3) + i.val % 3 = i.val; omega

private lemma blockEquiv_div (k : ℕ) (t : Fin k) (a : Fin 3) :
    (blockEquiv k (t, a)).val / 3 = t.val := by
  change (3 * t.val + a.val) / 3 = t.val; omega

private lemma blockEquiv_mod (k : ℕ) (t : Fin k) (a : Fin 3) :
    (blockEquiv k (t, a)).val % 3 = a.val := by
  change (3 * t.val + a.val) % 3 = a.val; omega

/-- Block-diagonal subgroup `V_k ≤ SL_{3k}(ZMod 4)` whose `k` diagonal `3 × 3` blocks lie in
`V4Mod4`. -/
private def VkMod4 (k : ℕ) : Subgroup (SpecialLinearGroup (Fin (3 * k)) (ZMod 4)) where
  carrier := { u | (∀ i j : Fin (3 * k), i.val / 3 ≠ j.val / 3 → u.1 i j = 0) ∧
    (∀ t : Fin k, ∃ r : Fin 4, ∀ a b : Fin 3,
      u.1 (blockEquiv k (t, a)) (blockEquiv k (t, b)) = v4Mat r a b) }
  one_mem' := ⟨fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ hij (by rw [h])
    simp [Matrix.one_apply_ne hne],
    fun t ↦ ⟨0, fun a b ↦ by
      rw [v4Mat_zero]
      by_cases hab : a = b
      · rw [hab]; simp
      · have hne : blockEquiv k (t, a) ≠ blockEquiv k (t, b) :=
          fun h ↦ hab (congrArg Prod.snd ((blockEquiv k).injective h))
        simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hab]⟩⟩
  mul_mem' := by
    rintro u v ⟨hu_off, hu_blk⟩ ⟨hv_off, hv_blk⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      change ∑ m : Fin (3 * k), u.1 i m * v.1 m j = 0
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases him : i.val / 3 = m.val / 3
      · rw [hv_off m j (by omega), mul_zero]
      · rw [hu_off i m him, zero_mul]
    · intro t
      obtain ⟨r₁, hr₁⟩ := hu_blk t
      obtain ⟨r₂, hr₂⟩ := hv_blk t
      obtain ⟨r₃, hr₃⟩ := v4Mat_mul r₁ r₂
      refine ⟨r₃, fun a b ↦ ?_⟩
      change ∑ m : Fin (3 * k),
        u.1 (blockEquiv k (t, a)) m * v.1 m (blockEquiv k (t, b)) = v4Mat r₃ a b
      rw [← (blockEquiv k).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single t]
      · rw [← hr₃, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ by rw [hr₁ a c, hr₂ c b]
      · intro s _ hst
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : (blockEquiv k (t, a)).val / 3 ≠ (blockEquiv k (s, c)).val / 3 := by
          rw [blockEquiv_div, blockEquiv_div]; exact fun heq ↦ hst (Fin.ext heq).symm
        rw [hu_off _ _ hne, zero_mul]
      · intro h; exact (h (Finset.mem_univ t)).elim
  inv_mem' := by
    rintro u ⟨hu_off, hu_blk⟩
    have hsq : u * u = 1 := by
      apply Subtype.ext; ext i j
      change ∑ m : Fin (3 * k), u.1 i m * u.1 m j =
        (1 : Matrix (Fin (3 * k)) (Fin (3 * k)) (ZMod 4)) i j
      by_cases hij : i.val / 3 = j.val / 3
      · let t : Fin k := ⟨i.val / 3, by omega⟩
        let a : Fin 3 := ⟨i.val % 3, by omega⟩
        let b : Fin 3 := ⟨j.val % 3, by omega⟩
        have hi : i = blockEquiv k (t, a) := by ext; simp [blockEquiv, t, a]; omega
        have hj : j = blockEquiv k (t, b) := by ext; simp [blockEquiv, t, b]; omega
        rw [hi, hj]
        obtain ⟨r, hr⟩ := hu_blk t
        rw [← (blockEquiv k).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single t]
        · have h1 := congrFun (congrFun (v4Mat_sq r) a) b
          rw [Matrix.mul_apply] at h1
          have hsum : ∑ c : Fin 3, u.1 (blockEquiv k (t, a)) (blockEquiv k (t, c)) *
              u.1 (blockEquiv k (t, c)) (blockEquiv k (t, b)) =
              (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) a b := by
            rw [← h1]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hr a c, hr c b]
          rw [hsum]
          by_cases hab : a = b
          · rw [hab]; simp
          · have hne : blockEquiv k (t, a) ≠ blockEquiv k (t, b) :=
              fun h ↦ hab (congrArg Prod.snd ((blockEquiv k).injective h))
            simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hab]
        · intro s _ hst
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hne : (blockEquiv k (t, a)).val / 3 ≠ (blockEquiv k (s, c)).val / 3 := by
            rw [blockEquiv_div, blockEquiv_div]; exact fun heq ↦ hst (Fin.ext heq).symm
          rw [hu_off _ _ hne, zero_mul]
        · intro h; exact (h (Finset.mem_univ t)).elim
      · have hne : i ≠ j := fun h ↦ hij (by rw [h])
        rw [Matrix.one_apply_ne hne]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases him : i.val / 3 = m.val / 3
        · rw [hu_off m j (by omega), mul_zero]
        · rw [hu_off i m him, zero_mul]
    have hinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hsq
    rw [hinv]; exact ⟨hu_off, hu_blk⟩

private lemma vkMod4_sq_eq_one {k : ℕ} {u : SpecialLinearGroup (Fin (3 * k)) (ZMod 4)}
    (hu : u ∈ VkMod4 k) : u ^ 2 = 1 := by
  rw [sq]
  rcases hu with ⟨hu_off, hu_blk⟩
  apply Subtype.ext; ext i j
  change ∑ m : Fin (3 * k), u.1 i m * u.1 m j =
    (1 : Matrix (Fin (3 * k)) (Fin (3 * k)) (ZMod 4)) i j
  by_cases hij : i.val / 3 = j.val / 3
  · let t : Fin k := ⟨i.val / 3, by omega⟩
    let a : Fin 3 := ⟨i.val % 3, by omega⟩
    let b : Fin 3 := ⟨j.val % 3, by omega⟩
    have hi : i = blockEquiv k (t, a) := by ext; simp [blockEquiv, t, a]; omega
    have hj : j = blockEquiv k (t, b) := by ext; simp [blockEquiv, t, b]; omega
    rw [hi, hj]
    obtain ⟨r, hr⟩ := hu_blk t
    rw [← (blockEquiv k).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · have h1 := congrFun (congrFun (v4Mat_sq r) a) b
      rw [Matrix.mul_apply] at h1
      have hsum : ∑ c : Fin 3, u.1 (blockEquiv k (t, a)) (blockEquiv k (t, c)) *
          u.1 (blockEquiv k (t, c)) (blockEquiv k (t, b)) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) a b := by
        rw [← h1]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hr a c, hr c b]
      rw [hsum]
      by_cases hab : a = b
      · rw [hab]; simp
      · have hne : blockEquiv k (t, a) ≠ blockEquiv k (t, b) :=
          fun h ↦ hab (congrArg Prod.snd ((blockEquiv k).injective h))
        simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hab]
    · intro s _ hst
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : (blockEquiv k (t, a)).val / 3 ≠ (blockEquiv k (s, c)).val / 3 := by
        rw [blockEquiv_div, blockEquiv_div]; exact fun heq ↦ hst (Fin.ext heq).symm
      rw [hu_off _ _ hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ t)).elim
  · have hne : i ≠ j := fun h ↦ hij (by rw [h])
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : i.val / 3 = m.val / 3
    · rw [hu_off m j (by omega), mul_zero]
    · rw [hu_off i m him, zero_mul]

/-- The block-diagonal subgroup `H_k = mod4⁻¹(V_k) ≤ SL_{3k}(ℤ)`. -/
private def Hk (k : ℕ) : Subgroup (SpecialLinearGroup (Fin (3 * k)) ℤ) :=
  (VkMod4 k).comap (modNHom (3 * k) 4)

private lemma hk_finiteIndex (k : ℕ) : (Hk k).FiniteIndex := by
  have _ : (Gamma (3 * k) 4).FiniteIndex := gamma_finiteIndex (3 * k) 4
  refine Subgroup.finiteIndex_of_le (H := Gamma (3 * k) 4) (K := Hk k) ?_
  intro g hg
  change modNHom (3 * k) 4 g ∈ VkMod4 k
  rw [show modNHom (3 * k) 4 g = 1 from hg]
  exact (VkMod4 k).one_mem

private lemma hk_torsionFree (k : ℕ) : IsMulTorsionFree (Hk k) := by
  have htf4 : IsMulTorsionFree (Gamma (3 * k) 4) := gamma_torsionFree (3 * k) 4 (by decide)
  apply isMulTorsionFree_of_prime_order
  intro g q hq hgq
  have hsq_g4 : g.1 ^ 2 ∈ Gamma (3 * k) 4 := by
    change modNHom (3 * k) 4 (g.1 ^ 2) = 1
    rw [map_pow]; exact vkMod4_sq_eq_one g.2
  have hsq_eq1 : g.1 ^ 2 = 1 := by
    let g2 : Gamma (3 * k) 4 := ⟨g.1 ^ 2, hsq_g4⟩
    have hg2q : g2 ^ q = 1 := by
      apply Subtype.ext
      change (g.1 ^ 2) ^ q = 1
      rw [← pow_mul, mul_comm 2 q, pow_mul]
      have : g.1 ^ q = 1 := congrArg (fun x : Hk k ↦ x.1) hgq
      rw [this, one_pow]
    have hg2_1 : g2 = 1 :=
      htf4.eq_of_pow_eq_pow_of_commute hq.ne_zero (Commute.one_right g2) (by rw [hg2q, one_pow])
    exact congrArg Subtype.val hg2_1
  have hMsq : g.1.1 ^ 2 = 1 := by
    have := congrArg (fun M : SpecialLinearGroup (Fin (3 * k)) ℤ ↦ M.1) hsq_eq1
    simpa [sq] using this
  rcases g.2 with ⟨hu_off, hu_blk⟩
  choose rblk hrblk using hu_blk
  let C : Matrix (Fin (3 * k)) (Fin (3 * k)) (ZMod 2) := fun i j ↦
    if _ : i.val / 3 = j.val / 3 then
      x4Mat (rblk ⟨i.val / 3, by omega⟩) ⟨i.val % 3, by omega⟩ ⟨j.val % 3, by omega⟩
    else 0
  have hmodC : ∀ i j : Fin (3 * k),
      (g.1.1 i j : ZMod 4) =
        (1 : Matrix (Fin (3 * k)) (Fin (3 * k)) (ZMod 4)) i j + 2 * ((C i j).val : ZMod 4) := by
    intro i j
    have hval : (g.1.1 i j : ZMod 4) = (modNHom (3 * k) 4 g.1).1 i j := rfl
    rw [hval]
    by_cases hij : i.val / 3 = j.val / 3
    · let t : Fin k := ⟨i.val / 3, by omega⟩
      let a : Fin 3 := ⟨i.val % 3, by omega⟩
      let b : Fin 3 := ⟨j.val % 3, by omega⟩
      have hi : i = blockEquiv k (t, a) := by ext; simp [blockEquiv, t, a]; omega
      have hj : j = blockEquiv k (t, b) := by ext; simp [blockEquiv, t, b]; omega
      have hCij : C i j = x4Mat (rblk t) a b := by simp [C, hij, t, a, b]
      rw [hCij, hi, hj, hrblk t a b, v4Mat_spec (rblk t) a b]
      congr 1
      by_cases hab : a = b
      · rw [hab]; simp
      · have hne : blockEquiv k (t, a) ≠ blockEquiv k (t, b) :=
          fun h ↦ hab (congrArg Prod.snd ((blockEquiv k).injective h))
        simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hab]
    · have hne : i ≠ j := fun h ↦ hij (by rw [h])
      simp [C, hij, hu_off i j hij, Matrix.one_apply_ne hne]
  have hidemp : C ^ 2 = C := idempotent_of_mod4_eq_one_add_two hmodC hMsq
  have hr_zero : ∀ t : Fin k, rblk t = 0 := by
    intro t
    apply x4Mat_idempotent_iff (rblk t)
    ext a b
    have hblk := congrFun (congrFun hidemp (blockEquiv k (t, a))) (blockEquiv k (t, b))
    rw [sq, Matrix.mul_apply, ← (blockEquiv k).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single t] at hblk
    · have hC_eq : ∀ u v : Fin 3,
          C (blockEquiv k (t, u)) (blockEquiv k (t, v)) = x4Mat (rblk t) u v := fun u v ↦ by
        simp only [C, blockEquiv_div, blockEquiv_mod, ↓reduceDIte]
      simp_rw [hC_eq] at hblk
      simpa [Matrix.mul_apply] using hblk
    · intro s _ hst
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : (blockEquiv k (t, a)).val / 3 ≠ (blockEquiv k (s, c)).val / 3 := by
        rw [blockEquiv_div, blockEquiv_div]; exact fun heq ↦ hst (Fin.ext heq).symm
      simp [C, hne]
    · intro h; exact (h (Finset.mem_univ t)).elim
  have hker : g.1 ∈ Gamma (3 * k) 4 := by
    apply Subtype.ext; ext i j
    have h1 := hmodC i j
    change (g.1.1 i j : ZMod 4) = (1 : Matrix (Fin (3 * k)) (Fin (3 * k)) (ZMod 4)) i j
    rw [h1]
    have hC0 : C i j = 0 := by
      simp only [C]
      split_ifs with h
      · rw [hr_zero]
        generalize (⟨i.val % 3, by omega⟩ : Fin 3) = a
        generalize (⟨j.val % 3, by omega⟩ : Fin 3) = b
        fin_cases a <;> fin_cases b <;> rfl
      · rfl
    simp [hC0]
  have hg1 : (⟨g.1, hker⟩ : Gamma (3 * k) 4) = 1 :=
    htf4.eq_of_pow_eq_pow_of_commute (by decide : (2 : ℕ) ≠ 0) (Commute.one_right _)
      (by rw [one_pow]; apply Subtype.ext; exact hsq_eq1)
  exact Subtype.ext (congrArg (fun x : Gamma (3 * k) 4 ↦ x.1) hg1)

/-! ### 12-element symmetric non-UP witness in `Hk 1` (`H₀ ≤ SL₃(ℤ)`) -/

/-- `Hk 1` equals `SL3UP.H0` as subgroups of `SL₃(ℤ)`, so `SL3UP.h0_not_uniqueProds`
immediately yields a `HasMinMult A B 2` witness in `Hk 1`. -/
private lemma hk1_exists_hasMinMult_two : ∃ A B : Finset (Hk 1), HasMinMult A B 2 := by
  have heq : Hk 1 = SL3UP.H0 := by
    ext g
    constructor
    · rintro ⟨_, hblk⟩
      obtain ⟨r, hr⟩ := hblk 0
      have hmat : (SL3UP.mod4Hom g).1 = v4Mat r := by
        ext a b
        have h := hr a b
        have ha : blockEquiv 1 (0, a) = a := by ext; simp [blockEquiv]
        have hb : blockEquiv 1 (0, b) = b := by ext; simp [blockEquiv]
        rw [ha, hb] at h
        exact h
      change (SL3UP.mod4Hom g).1 = SL3UP.v0Mat ∨ (SL3UP.mod4Hom g).1 = SL3UP.v1Mat ∨
        (SL3UP.mod4Hom g).1 = SL3UP.v2Mat ∨ (SL3UP.mod4Hom g).1 = SL3UP.v3Mat
      fin_cases r
      · exact Or.inl hmat
      · exact Or.inr (Or.inl hmat)
      · exact Or.inr (Or.inr (Or.inl hmat))
      · exact Or.inr (Or.inr (Or.inr hmat))
    · intro hg
      refine ⟨fun a b hab ↦ by omega, fun t ↦ ?_⟩
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      rcases hg with h0 | h1 | h2 | h3
      · refine ⟨0, fun a b ↦ ?_⟩
        have ha : blockEquiv 1 (0, a) = a := by ext; simp [blockEquiv]
        have hb : blockEquiv 1 (0, b) = b := by ext; simp [blockEquiv]
        rw [ha, hb]; exact congrFun (congrFun h0 a) b
      · refine ⟨1, fun a b ↦ ?_⟩
        have ha : blockEquiv 1 (0, a) = a := by ext; simp [blockEquiv]
        have hb : blockEquiv 1 (0, b) = b := by ext; simp [blockEquiv]
        rw [ha, hb]; exact congrFun (congrFun h1 a) b
      · refine ⟨2, fun a b ↦ ?_⟩
        have ha : blockEquiv 1 (0, a) = a := by ext; simp [blockEquiv]
        have hb : blockEquiv 1 (0, b) = b := by ext; simp [blockEquiv]
        rw [ha, hb]; exact congrFun (congrFun h2 a) b
      · refine ⟨3, fun a b ↦ ?_⟩
        have ha : blockEquiv 1 (0, a) = a := by ext; simp [blockEquiv]
        have hb : blockEquiv 1 (0, b) = b := by ext; simp [blockEquiv]
        rw [ha, hb]; exact congrFun (congrFun h3 a) b
  apply exists_hasMinMult_two_of_not_uniqueProds
  rw [heq]
  exact SL3UP.h0_not_uniqueProds

/-- Reindexed block equivalence `Fin 3 × Fin k ≃ Fin (3 * k)`. -/
private def blockEquiv' (k : ℕ) : Fin 3 × Fin k ≃ Fin (3 * k) :=
  (Equiv.prodComm (Fin 3) (Fin k)).trans (blockEquiv k)

private lemma blockEquiv'_apply (k : ℕ) (a : Fin 3) (t : Fin k) :
    blockEquiv' k (a, t) = blockEquiv k (t, a) := rfl

private lemma blockEquiv'_symm_snd (k : ℕ) (i : Fin (3 * k)) :
    ((blockEquiv' k).symm i).2 = ((blockEquiv k).symm i).1 := rfl

/-- Block-diagonal embedding `(Fin k → Hk 1) →* Hk k`. -/
private def blockDiagHom (k : ℕ) : (Fin k → Hk 1) →* Hk k where
  toFun f :=
    let M : Matrix (Fin (3 * k)) (Fin (3 * k)) ℤ :=
      Matrix.reindex (blockEquiv' k) (blockEquiv' k)
        (Matrix.blockDiagonal fun t : Fin k ↦ (f t).1.1)
    have hdet : M.det = 1 := by
      simp only [M, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
      exact Finset.prod_eq_one fun t _ ↦ (f t).1.2
    ⟨⟨M, hdet⟩, by
      refine ⟨fun i j hij ↦ ?_, fun t ↦ ?_⟩
      · change ((M i j : ℤ) : ZMod 4) = 0
        have hM0 : M i j = 0 := by
          simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
            blockEquiv'_symm_snd]
          have hne : ((blockEquiv k).symm i).1 ≠ ((blockEquiv k).symm j).1 := by
            intro heq; exact hij (congrArg Fin.val heq)
          simp [hne]
        rw [hM0, Int.cast_zero]
      · obtain ⟨r, hr⟩ := (f t).2.2 0
        refine ⟨r, fun a b ↦ ?_⟩
        change ((M (blockEquiv k (t, a)) (blockEquiv k (t, b)) : ℤ) : ZMod 4) = v4Mat r a b
        have hMab : M (blockEquiv k (t, a)) (blockEquiv k (t, b)) = (f t).1.1 a b := by
          rw [← blockEquiv'_apply k a t, ← blockEquiv'_apply k b t]
          simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
        rw [hMab]
        have ha : blockEquiv 1 (0, a) = a := by ext; simp [blockEquiv]
        have hb : blockEquiv 1 (0, b) = b := by ext; simp [blockEquiv]
        have h := hr a b
        rw [ha, hb] at h
        exact h⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Pi.one_apply, OneMemClass.coe_one, SpecialLinearGroup.coe_one]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij]
      split_ifs with h1
      · apply Matrix.one_apply_ne
        intro h2
        apply hij
        rw [← (blockEquiv' k).apply_symm_apply i, ← (blockEquiv' k).apply_symm_apply j]
        exact congrArg (blockEquiv' k) (Prod.ext h2 h1)
      · rfl
  map_mul' f g := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.reindex (blockEquiv' k) (blockEquiv' k)
        (Matrix.blockDiagonal fun t ↦ (f t).1.1 * (g t).1.1) =
      Matrix.reindex (blockEquiv' k) (blockEquiv' k)
        (Matrix.blockDiagonal fun t ↦ (f t).1.1) *
      Matrix.reindex (blockEquiv' k) (blockEquiv' k)
        (Matrix.blockDiagonal fun t ↦ (g t).1.1)
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← (blockEquiv' k).sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [← Matrix.mul_apply, ← Matrix.blockDiagonal_mul]

private lemma blockDiagHom_injective (k : ℕ) : Function.Injective (blockDiagHom k) := by
  intro f g hfg
  ext t a b
  have hM := congrArg (fun x : Hk k ↦ x.1.1 (blockEquiv k (t, a)) (blockEquiv k (t, b))) hfg
  simp only [blockDiagHom, MonoidHom.coe_mk, OneHom.coe_mk, ← blockEquiv'_apply k a t,
    ← blockEquiv'_apply k b t, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.blockDiagonal_apply, ↓reduceIte] at hM
  exact hM

/-- **Theorem 14 (Exponential rank-growth of torsion-free finite-index capacity in `SL_{3k}(ℤ)`)**:
for every `k : ℕ`, there exists a torsion-free finite-index subgroup `H ≤ SL_{3k}(ℤ)` with
`2 ^ k ≤ κ(H)`. -/
theorem exists_torsionFree_finiteIndex_sln_capacity_ge_two_pow (k : ℕ) :
    ∃ H : Subgroup (SpecialLinearGroup (Fin (3 * k)) ℤ),
      H.FiniteIndex ∧ IsMulTorsionFree H ∧ ((2 ^ k : ℕ) : ℕ∞) ≤ Collision.collisionCapacity H := by
  refine ⟨Hk k, hk_finiteIndex k, hk_torsionFree k, ?_⟩
  obtain ⟨A, B, hAB⟩ := exists_hasMinMult_pi_pow hk1_exists_hasMinMult_two k
  have hpush := hAB.map (blockDiagHom k).toMulHom (blockDiagHom_injective k)
  exact le_sSup ⟨2 ^ k, rfl, m2_ne_top_iff.mpr ⟨_, _, hpush⟩⟩

end KappaPred.HigherRank
