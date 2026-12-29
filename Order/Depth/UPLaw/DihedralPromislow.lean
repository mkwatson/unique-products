/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement

import Order.Depth.UPLaw.M159Witness
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Order.Hyperbolic3.PeakFree.Barriers
import Order.Hyperbolic3.PeakFree.Proved

/-!
# Infinite dihedral obstruction law and sharp Promislow tree breakdown

This module proves **Theorem 4**
(`UPLaw.DihedralPromislow.dihedralInf_width_matching_and_promislow_tree_breakdown`):

1. **Width-matching law**: for any homomorphism `π : G →* DihedralGroup 0` with `UniqueProds π.ker`
   and any non-UP pair `(A, B)` in `G`, the rotation and reflection slices of `A.image π` and
   `B.image π` are all nonempty and satisfy `width(U₀) = width(U₁)` and `width(V₀) = width(V₁)`.
2. **Reflection-step ravel law**: for any `π : G →* DihedralGroup 0` with `Collision.Diffuse π.ker`
   and any ravel `R ⊆ G`, `R.image π` meets both rotations and reflections, and some element of `R`
   has a ravel step mapping to a reflection (`dInfIsRefl (π g) = true`, `g ^ 2 ∈ π.ker`).
3. **Sharp breakdown of Theorem 2 without diffuse links**: under `UPLaw.promislowLineAction`,
   `UPMech.PromislowG` acts without edge inversions on the tree `UPLaw.lineGraph` with every vertex
   stabilizer left-orderable and diffuse, yet fails `UniqueProds` and `Collision.Diffuse`.
-/

@[expose] public section

universe u

namespace UPLaw.DihedralPromislow

open Finset UPMech UPMech.Barriers CubeUP IUPLaw UPLaw

/-! ### Part 1: `DihedralGroup 0` slice membership helpers and width-matching law -/

private def mkR (i : ℤ) : DihedralGroup 0 := DihedralGroup.r (i : ZMod 0)
private def mkSR (i : ℤ) : DihedralGroup 0 := DihedralGroup.sr (i : ZMod 0)

private lemma mkR_mul_mkR (i j : ℤ) : mkR i * mkR j = mkR (i + j) :=
  DihedralGroup.r_mul_r (n := 0) i j

private lemma mkR_mul_mkSR (i j : ℤ) : mkR i * mkSR j = mkSR (j - i) :=
  DihedralGroup.r_mul_sr (n := 0) i j

private lemma mkSR_mul_mkR (i j : ℤ) : mkSR i * mkR j = mkSR (i + j) :=
  DihedralGroup.sr_mul_r (n := 0) i j

private lemma mkSR_mul_mkSR (i j : ℤ) : mkSR i * mkSR j = mkR (j - i) :=
  DihedralGroup.sr_mul_sr (n := 0) i j

private lemma inv_mkR (i : ℤ) : (mkR i)⁻¹ = mkR (-i) :=
  DihedralGroup.inv_r (n := 0) i

private lemma mkR_inj {i j : ℤ} (h : mkR i = mkR j) : i = j := by
  have := DihedralGroup.r.inj h
  exact this

private lemma mkSR_inj {i j : ℤ} (h : mkSR i = mkSR j) : i = j := by
  have := DihedralGroup.sr.inj h
  exact this

private lemma dInf_cases (x : DihedralGroup 0) :
    (∃ i : ℤ, x = mkR i) ∨ (∃ i : ℤ, x = mkSR i) := by
  cases x with
  | r i => exact Or.inl ⟨i, rfl⟩
  | sr i => exact Or.inr ⟨i, rfl⟩

private lemma mem_dInfRotSlice {U : Finset (DihedralGroup 0)} {i : ℤ} :
    i ∈ dInfRotSlice U ↔ mkR i ∈ U := by
  classical
  simp only [dInfRotSlice, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxU, hxf⟩, rfl⟩
    cases x with
    | r j => exact hxU
    | sr j => simp [dInfIsRefl] at hxf
  · intro h
    exact ⟨mkR i, ⟨h, rfl⟩, rfl⟩

private lemma mem_dInfReflSlice {U : Finset (DihedralGroup 0)} {i : ℤ} :
    i ∈ dInfReflSlice U ↔ mkSR i ∈ U := by
  classical
  simp only [dInfReflSlice, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxU, hxt⟩, rfl⟩
    cases x with
    | r j => simp [dInfIsRefl] at hxt
    | sr j => exact hxU
  · intro h
    exact ⟨mkSR i, ⟨h, rfl⟩, rfl⟩

private lemma dInf_width_matching_of_nonUPPair (U V : Finset (DihedralGroup 0))
    (hUV : IUPLaw.IsNonUPPair U V) :
    ∃ (hU0 : (dInfRotSlice U).Nonempty) (hU1 : (dInfReflSlice U).Nonempty)
      (hV0 : (dInfRotSlice V).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
      finsetWidth (dInfRotSlice U) hU0 = finsetWidth (dInfReflSlice U) hU1 ∧
      finsetWidth (dInfRotSlice V) hV0 = finsetWidth (dInfReflSlice V) hV1 := by
  obtain ⟨hUne, hVne, hnonup⟩ := hUV
  have hrot_max : ∀ (hU0 : (dInfRotSlice U).Nonempty) (hV0 : (dInfRotSlice V).Nonempty),
      ∃ i ∈ dInfReflSlice U, ∃ j ∈ dInfReflSlice V,
        j - i = (dInfRotSlice U).max' hU0 + (dInfRotSlice V).max' hV0 := by
    intro hU0 hV0
    set A₀ := (dInfRotSlice U).max' hU0
    set B₀ := (dInfRotSlice V).max' hV0
    have hA₀U : mkR A₀ ∈ U := mem_dInfRotSlice.mp (max'_mem _ hU0)
    have hB₀V : mkR B₀ ∈ V := mem_dInfRotSlice.mp (max'_mem _ hV0)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ hA₀U _ hB₀V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkR_mul_mkR] at hmul
      have hij : i + j = A₀ + B₀ := mkR_inj hmul
      have hi : i ≤ A₀ := le_max' _ _ (mem_dInfRotSlice.mpr hu'U)
      have hj : j ≤ B₀ := le_max' _ _ (mem_dInfRotSlice.mpr hv'V)
      have hieq : i = A₀ := by omega
      have hjeq : j = B₀ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
    · rw [mkR_mul_mkSR, mkR_mul_mkR] at hmul; cases hmul
    · rw [mkSR_mul_mkR, mkR_mul_mkR] at hmul; cases hmul
    · rw [mkSR_mul_mkSR, mkR_mul_mkR] at hmul
      exact ⟨i, mem_dInfReflSlice.mpr hu'U, j, mem_dInfReflSlice.mpr hv'V, mkR_inj hmul⟩
  have hrot_min : ∀ (hU0 : (dInfRotSlice U).Nonempty) (hV0 : (dInfRotSlice V).Nonempty),
      ∃ i ∈ dInfReflSlice U, ∃ j ∈ dInfReflSlice V,
        j - i = (dInfRotSlice U).min' hU0 + (dInfRotSlice V).min' hV0 := by
    intro hU0 hV0
    set a₀ := (dInfRotSlice U).min' hU0
    set b₀ := (dInfRotSlice V).min' hV0
    have ha₀U : mkR a₀ ∈ U := mem_dInfRotSlice.mp (min'_mem _ hU0)
    have hb₀V : mkR b₀ ∈ V := mem_dInfRotSlice.mp (min'_mem _ hV0)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ ha₀U _ hb₀V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkR_mul_mkR] at hmul
      have hij : i + j = a₀ + b₀ := mkR_inj hmul
      have hi : a₀ ≤ i := min'_le _ _ (mem_dInfRotSlice.mpr hu'U)
      have hj : b₀ ≤ j := min'_le _ _ (mem_dInfRotSlice.mpr hv'V)
      have hieq : i = a₀ := by omega
      have hjeq : j = b₀ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
    · rw [mkR_mul_mkSR, mkR_mul_mkR] at hmul; cases hmul
    · rw [mkSR_mul_mkR, mkR_mul_mkR] at hmul; cases hmul
    · rw [mkSR_mul_mkSR, mkR_mul_mkR] at hmul
      exact ⟨i, mem_dInfReflSlice.mpr hu'U, j, mem_dInfReflSlice.mpr hv'V, mkR_inj hmul⟩
  have hsr_sr_max : ∀ (hU1 : (dInfReflSlice U).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
      ∃ i ∈ dInfRotSlice U, ∃ j ∈ dInfRotSlice V,
        i + j = (dInfReflSlice V).max' hV1 - (dInfReflSlice U).min' hU1 := by
    intro hU1 hV1
    set a₁ := (dInfReflSlice U).min' hU1
    set B₁ := (dInfReflSlice V).max' hV1
    have ha₁U : mkSR a₁ ∈ U := mem_dInfReflSlice.mp (min'_mem _ hU1)
    have hB₁V : mkSR B₁ ∈ V := mem_dInfReflSlice.mp (max'_mem _ hV1)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ ha₁U _ hB₁V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkSR_mul_mkSR] at hmul
      exact ⟨i, mem_dInfRotSlice.mpr hu'U, j, mem_dInfRotSlice.mpr hv'V, mkR_inj hmul⟩
    · rw [mkR_mul_mkSR, mkSR_mul_mkSR] at hmul; cases hmul
    · rw [mkSR_mul_mkR, mkSR_mul_mkSR] at hmul; cases hmul
    · rw [mkSR_mul_mkSR, mkSR_mul_mkSR] at hmul
      have hij : j - i = B₁ - a₁ := mkR_inj hmul
      have hi : a₁ ≤ i := min'_le _ _ (mem_dInfReflSlice.mpr hu'U)
      have hj : j ≤ B₁ := le_max' _ _ (mem_dInfReflSlice.mpr hv'V)
      have hieq : i = a₁ := by omega
      have hjeq : j = B₁ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
  have hsr_sr_min : ∀ (hU1 : (dInfReflSlice U).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
      ∃ i ∈ dInfRotSlice U, ∃ j ∈ dInfRotSlice V,
        i + j = (dInfReflSlice V).min' hV1 - (dInfReflSlice U).max' hU1 := by
    intro hU1 hV1
    set A₁ := (dInfReflSlice U).max' hU1
    set b₁ := (dInfReflSlice V).min' hV1
    have hA₁U : mkSR A₁ ∈ U := mem_dInfReflSlice.mp (max'_mem _ hU1)
    have hb₁V : mkSR b₁ ∈ V := mem_dInfReflSlice.mp (min'_mem _ hV1)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ hA₁U _ hb₁V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkSR_mul_mkSR] at hmul
      exact ⟨i, mem_dInfRotSlice.mpr hu'U, j, mem_dInfRotSlice.mpr hv'V, mkR_inj hmul⟩
    · rw [mkR_mul_mkSR, mkSR_mul_mkSR] at hmul; cases hmul
    · rw [mkSR_mul_mkR, mkSR_mul_mkSR] at hmul; cases hmul
    · rw [mkSR_mul_mkSR, mkSR_mul_mkSR] at hmul
      have hij : j - i = b₁ - A₁ := mkR_inj hmul
      have hi : i ≤ A₁ := le_max' _ _ (mem_dInfReflSlice.mpr hu'U)
      have hj : b₁ ≤ j := min'_le _ _ (mem_dInfReflSlice.mpr hv'V)
      have hieq : i = A₁ := by omega
      have hjeq : j = b₁ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
  have hr_sr_max : ∀ (hU0 : (dInfRotSlice U).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
      ∃ i ∈ dInfReflSlice U, ∃ j ∈ dInfRotSlice V,
        i + j = (dInfReflSlice V).max' hV1 - (dInfRotSlice U).min' hU0 := by
    intro hU0 hV1
    set a₀ := (dInfRotSlice U).min' hU0
    set B₁ := (dInfReflSlice V).max' hV1
    have ha₀U : mkR a₀ ∈ U := mem_dInfRotSlice.mp (min'_mem _ hU0)
    have hB₁V : mkSR B₁ ∈ V := mem_dInfReflSlice.mp (max'_mem _ hV1)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ ha₀U _ hB₁V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkR_mul_mkSR] at hmul; cases hmul
    · rw [mkR_mul_mkSR, mkR_mul_mkSR] at hmul
      have hij : j - i = B₁ - a₀ := mkSR_inj hmul
      have hi : a₀ ≤ i := min'_le _ _ (mem_dInfRotSlice.mpr hu'U)
      have hj : j ≤ B₁ := le_max' _ _ (mem_dInfReflSlice.mpr hv'V)
      have hieq : i = a₀ := by omega
      have hjeq : j = B₁ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
    · rw [mkSR_mul_mkR, mkR_mul_mkSR] at hmul
      exact ⟨i, mem_dInfReflSlice.mpr hu'U, j, mem_dInfRotSlice.mpr hv'V, mkSR_inj hmul⟩
    · rw [mkSR_mul_mkSR, mkR_mul_mkSR] at hmul; cases hmul
  have hr_sr_min : ∀ (hU0 : (dInfRotSlice U).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
      ∃ i ∈ dInfReflSlice U, ∃ j ∈ dInfRotSlice V,
        i + j = (dInfReflSlice V).min' hV1 - (dInfRotSlice U).max' hU0 := by
    intro hU0 hV1
    set A₀ := (dInfRotSlice U).max' hU0
    set b₁ := (dInfReflSlice V).min' hV1
    have hA₀U : mkR A₀ ∈ U := mem_dInfRotSlice.mp (max'_mem _ hU0)
    have hb₁V : mkSR b₁ ∈ V := mem_dInfReflSlice.mp (min'_mem _ hV1)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ hA₀U _ hb₁V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkR_mul_mkSR] at hmul; cases hmul
    · rw [mkR_mul_mkSR, mkR_mul_mkSR] at hmul
      have hij : j - i = b₁ - A₀ := mkSR_inj hmul
      have hi : i ≤ A₀ := le_max' _ _ (mem_dInfRotSlice.mpr hu'U)
      have hj : b₁ ≤ j := min'_le _ _ (mem_dInfReflSlice.mpr hv'V)
      have hieq : i = A₀ := by omega
      have hjeq : j = b₁ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
    · rw [mkSR_mul_mkR, mkR_mul_mkSR] at hmul
      exact ⟨i, mem_dInfReflSlice.mpr hu'U, j, mem_dInfRotSlice.mpr hv'V, mkSR_inj hmul⟩
    · rw [mkSR_mul_mkSR, mkR_mul_mkSR] at hmul; cases hmul
  have hsr_r_max : ∀ (hU1 : (dInfReflSlice U).Nonempty) (hV0 : (dInfRotSlice V).Nonempty),
      ∃ i ∈ dInfRotSlice U, ∃ j ∈ dInfReflSlice V,
        j - i = (dInfReflSlice U).max' hU1 + (dInfRotSlice V).max' hV0 := by
    intro hU1 hV0
    set A₁ := (dInfReflSlice U).max' hU1
    set B₀ := (dInfRotSlice V).max' hV0
    have hA₁U : mkSR A₁ ∈ U := mem_dInfReflSlice.mp (max'_mem _ hU1)
    have hB₀V : mkR B₀ ∈ V := mem_dInfRotSlice.mp (max'_mem _ hV0)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ hA₁U _ hB₀V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkSR_mul_mkR] at hmul; cases hmul
    · rw [mkR_mul_mkSR, mkSR_mul_mkR] at hmul
      exact ⟨i, mem_dInfRotSlice.mpr hu'U, j, mem_dInfReflSlice.mpr hv'V, mkSR_inj hmul⟩
    · rw [mkSR_mul_mkR, mkSR_mul_mkR] at hmul
      have hij : i + j = A₁ + B₀ := mkSR_inj hmul
      have hi : i ≤ A₁ := le_max' _ _ (mem_dInfReflSlice.mpr hu'U)
      have hj : j ≤ B₀ := le_max' _ _ (mem_dInfRotSlice.mpr hv'V)
      have hieq : i = A₁ := by omega
      have hjeq : j = B₀ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
    · rw [mkSR_mul_mkSR, mkSR_mul_mkR] at hmul; cases hmul
  have hsr_r_min : ∀ (hU1 : (dInfReflSlice U).Nonempty) (hV0 : (dInfRotSlice V).Nonempty),
      ∃ i ∈ dInfRotSlice U, ∃ j ∈ dInfReflSlice V,
        j - i = (dInfReflSlice U).min' hU1 + (dInfRotSlice V).min' hV0 := by
    intro hU1 hV0
    set a₁ := (dInfReflSlice U).min' hU1
    set b₀ := (dInfRotSlice V).min' hV0
    have ha₁U : mkSR a₁ ∈ U := mem_dInfReflSlice.mp (min'_mem _ hU1)
    have hb₀V : mkR b₀ ∈ V := mem_dInfRotSlice.mp (min'_mem _ hV0)
    obtain ⟨u', hu'U, v', hv'V, hne, hmul⟩ := hnonup _ ha₁U _ hb₀V
    rcases dInf_cases u' with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases dInf_cases v' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [mkR_mul_mkR, mkSR_mul_mkR] at hmul; cases hmul
    · rw [mkR_mul_mkSR, mkSR_mul_mkR] at hmul
      exact ⟨i, mem_dInfRotSlice.mpr hu'U, j, mem_dInfReflSlice.mpr hv'V, mkSR_inj hmul⟩
    · rw [mkSR_mul_mkR, mkSR_mul_mkR] at hmul
      have hij : i + j = a₁ + b₀ := mkSR_inj hmul
      have hi : a₁ ≤ i := min'_le _ _ (mem_dInfReflSlice.mpr hu'U)
      have hj : b₀ ≤ j := min'_le _ _ (mem_dInfRotSlice.mpr hv'V)
      have hieq : i = a₁ := by omega
      have hjeq : j = b₀ := by omega
      exact (hne (by rw [hieq, hjeq])).elim
    · rw [mkSR_mul_mkSR, mkSR_mul_mkR] at hmul; cases hmul
  -- Deduce nonemptiness of all four slices.
  have hU_either : (dInfRotSlice U).Nonempty ∨ (dInfReflSlice U).Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    cases u with
    | r i => exact Or.inl ⟨i, mem_dInfRotSlice.mpr hu⟩
    | sr i => exact Or.inr ⟨i, mem_dInfReflSlice.mpr hu⟩
  have hV_either : (dInfRotSlice V).Nonempty ∨ (dInfReflSlice V).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    cases v with
    | r j => exact Or.inl ⟨j, mem_dInfRotSlice.mpr hv⟩
    | sr j => exact Or.inr ⟨j, mem_dInfReflSlice.mpr hv⟩
  have hall : (dInfRotSlice U).Nonempty ∧ (dInfReflSlice U).Nonempty ∧
      (dInfRotSlice V).Nonempty ∧ (dInfReflSlice V).Nonempty := by
    rcases hU_either with hU0 | hU1 <;> rcases hV_either with hV0 | hV1
    · obtain ⟨i, hi, j, hj, _⟩ := hrot_max hU0 hV0
      exact ⟨hU0, ⟨i, hi⟩, hV0, ⟨j, hj⟩⟩
    · obtain ⟨i, hi, j, hj, _⟩ := hr_sr_max hU0 hV1
      exact ⟨hU0, ⟨i, hi⟩, ⟨j, hj⟩, hV1⟩
    · obtain ⟨i, hi, j, hj, _⟩ := hsr_r_max hU1 hV0
      exact ⟨⟨i, hi⟩, hU1, hV0, ⟨j, hj⟩⟩
    · obtain ⟨i, hi, j, hj, _⟩ := hsr_sr_max hU1 hV1
      exact ⟨⟨i, hi⟩, hU1, ⟨j, hj⟩, hV1⟩
  obtain ⟨hU0, hU1, hV0, hV1⟩ := hall
  refine ⟨hU0, hU1, hV0, hV1, ?_, ?_⟩
  -- Four extremal equations force equal widths.
  · obtain ⟨i1, hi1, j1, hj1, heq1⟩ := hrot_max hU0 hV0
    obtain ⟨i2, hi2, j2, hj2, heq2⟩ := hsr_sr_max hU1 hV1
    obtain ⟨i3, hi3, j3, hj3, heq3⟩ := hr_sr_max hU0 hV1
    obtain ⟨i4, hi4, j4, hj4, heq4⟩ := hsr_r_max hU1 hV0
    have hle1 : (dInfRotSlice U).max' hU0 + (dInfRotSlice V).max' hV0 ≤
        (dInfReflSlice V).max' hV1 - (dInfReflSlice U).min' hU1 := by
      have hi := min'_le _ _ hi1; have hj := le_max' _ _ hj1; omega
    have hle2 : (dInfReflSlice V).max' hV1 - (dInfReflSlice U).min' hU1 ≤
        (dInfRotSlice U).max' hU0 + (dInfRotSlice V).max' hV0 := by
      have hi := le_max' _ _ hi2; have hj := le_max' _ _ hj2; omega
    have hle3 : (dInfReflSlice V).max' hV1 - (dInfRotSlice U).min' hU0 ≤
        (dInfReflSlice U).max' hU1 + (dInfRotSlice V).max' hV0 := by
      have hi := le_max' _ _ hi3; have hj := le_max' _ _ hj3; omega
    have hle4 : (dInfReflSlice U).max' hU1 + (dInfRotSlice V).max' hV0 ≤
        (dInfReflSlice V).max' hV1 - (dInfRotSlice U).min' hU0 := by
      have hi := min'_le _ _ hi4; have hj := le_max' _ _ hj4; omega
    dsimp only [finsetWidth]
    omega
  · obtain ⟨i1, hi1, j1, hj1, heq1⟩ := hrot_max hU0 hV0
    obtain ⟨i2, hi2, j2, hj2, heq2⟩ := hsr_sr_max hU1 hV1
    obtain ⟨i5, hi5, j5, hj5, heq5⟩ := hr_sr_min hU0 hV1
    obtain ⟨i6, hi6, j6, hj6, heq6⟩ := hsr_r_min hU1 hV0
    have hle1 : (dInfRotSlice U).max' hU0 + (dInfRotSlice V).max' hV0 ≤
        (dInfReflSlice V).max' hV1 - (dInfReflSlice U).min' hU1 := by
      have hi := min'_le _ _ hi1; have hj := le_max' _ _ hj1; omega
    have hle2 : (dInfReflSlice V).max' hV1 - (dInfReflSlice U).min' hU1 ≤
        (dInfRotSlice U).max' hU0 + (dInfRotSlice V).max' hV0 := by
      have hi := le_max' _ _ hi2; have hj := le_max' _ _ hj2; omega
    have hle5 : (dInfReflSlice U).min' hU1 + (dInfRotSlice V).min' hV0 ≤
        (dInfReflSlice V).min' hV1 - (dInfRotSlice U).max' hU0 := by
      have hi := min'_le _ _ hi5; have hj := min'_le _ _ hj5; omega
    have hle6 : (dInfReflSlice V).min' hV1 - (dInfRotSlice U).max' hU0 ≤
        (dInfReflSlice U).min' hU1 + (dInfRotSlice V).min' hV0 := by
      have hi := le_max' _ _ hi6; have hj := min'_le _ _ hj6; omega
    dsimp only [finsetWidth]
    omega

/-! ### Part 2: Reflection-step ravel law -/

private lemma dihedralInf_ravel_reflection_step {G : Type u} [Group G]
    (π : G →* DihedralGroup 0) (hker : Collision.Diffuse π.ker)
    (R : Finset G) (hR : Collision.IsRavel R) :
    (dInfRotSlice (R.image π)).Nonempty ∧ (dInfReflSlice (R.image π)).Nonempty ∧
    ∃ a ∈ R, ∃ g : G, g ≠ 1 ∧ g * a ∈ R ∧ g⁻¹ * a ∈ R ∧
      dInfIsRefl (π g) = true ∧ g ^ 2 ∈ π.ker := by
  classical
  have hUne : (R.image π).Nonempty := hR.1.image π
  -- Given a nonempty fiber `R.filter (fun x ↦ π x = q)`, find a `ker π`-extremal element `a`
  -- inside that fiber.
  have hex_fiber_ext : ∀ q : DihedralGroup 0, (R.filter fun x ↦ π x = q).Nonempty →
      ∃ a ∈ R, π a = q ∧
        ∀ g : G, g ∈ π.ker → g * a ∈ R → g⁻¹ * a ∈ R → g = 1 := by
    intro q hFne
    obtain ⟨x₀, hx₀F⟩ := hFne
    have hx₀π : π x₀ = q := (mem_filter.mp hx₀F).2
    let B : Finset π.ker :=
      (R.filter fun x ↦ π x = q).attach.image fun x ↦
        ⟨x.1 * x₀⁻¹, by
          simp [MonoidHom.mem_ker, (mem_filter.mp x.2).2, hx₀π]⟩
    have hBne : B.Nonempty :=
      ⟨⟨x₀ * x₀⁻¹, by simp⟩, mem_image.mpr ⟨⟨x₀, hx₀F⟩, mem_attach _ _, rfl⟩⟩
    obtain ⟨b, hb⟩ := hker.exists_isExtremal hBne
    obtain ⟨⟨a, haF⟩, _, hbeq⟩ := mem_image.mp hb.1
    obtain ⟨haR, haπ⟩ := mem_filter.mp haF
    refine ⟨a, haR, haπ, fun g hgK hga hgia ↦ ?_⟩
    have hg1 : π g = 1 := hgK
    let gK : π.ker := ⟨g, hgK⟩
    have h1B : gK * b ∈ B := by
      have hf : g * a ∈ R.filter fun x ↦ π x = q :=
        mem_filter.mpr ⟨hga, by rw [map_mul, hg1, one_mul, haπ]⟩
      refine mem_image.mpr ⟨⟨g * a, hf⟩, mem_attach _ _, ?_⟩
      apply Subtype.ext; rw [← hbeq]; change (g * a) * x₀⁻¹ = g * (a * x₀⁻¹); rw [mul_assoc]
    have h2B : gK⁻¹ * b ∈ B := by
      have hf : g⁻¹ * a ∈ R.filter fun x ↦ π x = q :=
        mem_filter.mpr ⟨hgia, by rw [map_mul, map_inv, hg1, inv_one, one_mul, haπ]⟩
      refine mem_image.mpr ⟨⟨g⁻¹ * a, hf⟩, mem_attach _ _, ?_⟩
      apply Subtype.ext; rw [← hbeq]; change (g⁻¹ * a) * x₀⁻¹ = g⁻¹ * (a * x₀⁻¹); rw [mul_assoc]
    exact congrArg Subtype.val (hb.eq_one_of_mul_mem h1B h2B)
  have hU_either : (dInfRotSlice (R.image π)).Nonempty ∨ (dInfReflSlice (R.image π)).Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    cases u with
    | r i => exact Or.inl ⟨i, mem_dInfRotSlice.mpr hu⟩
    | sr i => exact Or.inr ⟨i, mem_dInfReflSlice.mpr hu⟩
  rcases hU_either with hU0 | hU1
  · set M := (dInfRotSlice (R.image π)).max' hU0
    have hMr : mkR M ∈ R.image π := mem_dInfRotSlice.mp (max'_mem _ hU0)
    obtain ⟨x₀, hx₀R, hx₀π⟩ := mem_image.mp hMr
    obtain ⟨a, haR, haπ, haext⟩ :=
      hex_fiber_ext (mkR M) ⟨x₀, mem_filter.mpr ⟨hx₀R, hx₀π⟩⟩
    obtain ⟨g, hgne, hga, hgia⟩ := hR.2 a haR
    rcases dInf_cases (π g) with ⟨k, hπg⟩ | ⟨k, hπg⟩
    · exfalso
      by_cases hk0 : k = 0
      · subst hk0
        have hgK : g ∈ π.ker := by
          change π g = 1
          rw [hπg]
          rfl
        exact hgne (haext g hgK hga hgia)
      · have h1 : k + M ∈ dInfRotSlice (R.image π) := by
          rw [mem_dInfRotSlice]
          refine mem_image.mpr ⟨g * a, hga, ?_⟩
          rw [map_mul, hπg, haπ, mkR_mul_mkR]
        have h2 : -k + M ∈ dInfRotSlice (R.image π) := by
          rw [mem_dInfRotSlice]
          refine mem_image.mpr ⟨g⁻¹ * a, hgia, ?_⟩
          rw [map_mul, map_inv, hπg, haπ, inv_mkR, mkR_mul_mkR]
        have hle1 := le_max' _ _ h1
        have hle2 := le_max' _ _ h2
        omega
    · have hU1 : (dInfReflSlice (R.image π)).Nonempty := by
        refine ⟨k + M, mem_dInfReflSlice.mpr (mem_image.mpr ⟨g * a, hga, ?_⟩)⟩
        rw [map_mul, hπg, haπ, mkSR_mul_mkR]
      have hsq : g ^ 2 ∈ π.ker := by
        change π (g ^ 2) = 1
        rw [pow_two, map_mul, hπg, mkSR_mul_mkSR, sub_self]
        rfl
      exact ⟨hU0, hU1, a, haR, g, hgne, hga, hgia, by rw [hπg]; rfl, hsq⟩
  · set M := (dInfReflSlice (R.image π)).max' hU1
    have hMsr : mkSR M ∈ R.image π := mem_dInfReflSlice.mp (max'_mem _ hU1)
    obtain ⟨x₀, hx₀R, hx₀π⟩ := mem_image.mp hMsr
    obtain ⟨a, haR, haπ, haext⟩ :=
      hex_fiber_ext (mkSR M) ⟨x₀, mem_filter.mpr ⟨hx₀R, hx₀π⟩⟩
    obtain ⟨g, hgne, hga, hgia⟩ := hR.2 a haR
    rcases dInf_cases (π g) with ⟨k, hπg⟩ | ⟨k, hπg⟩
    · exfalso
      by_cases hk0 : k = 0
      · subst hk0
        have hgK : g ∈ π.ker := by
          change π g = 1
          rw [hπg]
          rfl
        exact hgne (haext g hgK hga hgia)
      · have h1 : M - k ∈ dInfReflSlice (R.image π) := by
          rw [mem_dInfReflSlice]
          refine mem_image.mpr ⟨g * a, hga, ?_⟩
          rw [map_mul, hπg, haπ, mkR_mul_mkSR]
        have h2 : M - -k ∈ dInfReflSlice (R.image π) := by
          rw [mem_dInfReflSlice]
          refine mem_image.mpr ⟨g⁻¹ * a, hgia, ?_⟩
          rw [map_mul, map_inv, hπg, haπ, inv_mkR, mkR_mul_mkSR]
        have hle1 := le_max' _ _ h1
        have hle2 := le_max' _ _ h2
        omega
    · have hU0 : (dInfRotSlice (R.image π)).Nonempty := by
        refine ⟨M - k, mem_dInfRotSlice.mpr (mem_image.mpr ⟨g * a, hga, ?_⟩)⟩
        rw [map_mul, hπg, haπ, mkSR_mul_mkSR]
      have hsq : g ^ 2 ∈ π.ker := by
        change π (g ^ 2) = 1
        rw [pow_two, map_mul, hπg, mkSR_mul_mkSR, sub_self]
        rfl
      exact ⟨hU0, hU1, a, haR, g, hgne, hga, hgia, by rw [hπg]; rfl, hsq⟩

/-! ### Part 3: Explicit Bass–Serre line tree action of `UPMech.PromislowG` -/

/-- `UPLaw.lineGraph` is a simplicial tree (`SimpleGraph.IsTree`). -/
private lemma lineGraph_isTree : lineGraph.IsTree := by
  have hconn : lineGraph.Connected := by
    refine SimpleGraph.Connected.mk fun m n ↦ ?_
    induction hd : (m - n).natAbs generalizing m with
    | zero =>
      have hmn : m = n := by omega
      subst hmn
      exact SimpleGraph.Reachable.refl m
    | succ d ih =>
      by_cases hlt : m < n
      · have hadj : lineGraph.Adj m (m + 1) := Or.inl rfl
        exact hadj.reachable.trans (ih (m + 1) (by omega))
      · have hadj : lineGraph.Adj m (m - 1) := Or.inr (by omega)
        exact hadj.reachable.trans (ih (m - 1) (by omega))
  have hacyc : lineGraph.IsAcyclic := by
    have hdir : ∀ {a b : ℤ} (w : lineGraph.Walk a b), w.IsTrail →
        ∀ {a₀ : ℤ} (h₀ : lineGraph.Adj a₀ a), (SimpleGraph.Walk.cons h₀ w).IsTrail →
        (a = a₀ + 1 → a₀ < b) ∧ (a₀ = a + 1 → b < a₀) := by
      intro a b w
      induction w with
      | nil =>
        intro _ a₀ _ _
        exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      | @cons a c b h₁ rest ih =>
        intro htr a₀ h₀ htr0
        have hne : c ≠ a₀ := by
          intro hEq
          subst hEq
          have hnd := htr0.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inl Sym2.eq_swap)
        have hih := ih (SimpleGraph.Walk.IsTrail.of_cons htr) h₁ htr
        refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
        · have hc : c = a + 1 := by rcases h₁ with h | h <;> omega
          have := hih.1 hc
          omega
        · have hc : a = c + 1 := by rcases h₁ with h | h <;> omega
          have := hih.2 hc
          omega
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons v c _ h₀ rest =>
      have hres := hdir rest (SimpleGraph.Walk.IsTrail.of_cons hp.isTrail) h₀ hp.isTrail
      rcases h₀ with hc | hc
      · have := hres.1 hc; omega
      · have := hres.2 hc; omega
  exact ⟨hconn, hacyc⟩

private lemma sz_xor4 (a b : Fin 4) : Aff3.sz (Aff3.xor4 a b) = Aff3.sz a * Aff3.sz b := by
  decide +revert

private lemma sz_sq (a : Fin 4) : Aff3.sz a * Aff3.sz a = 1 := by
  decide +revert

/-- Exact affine formula for `promislowLineHom` in terms of `UPMech.Barriers.promislowToAff`:
`g • n = 2 * (promislowToAff g).z + sz (promislowToAff g).s * n`. -/
private lemma promislowLineHom_eq_aff (g : UPMech.PromislowG) (n : ℤ) :
    promislowLineHom g n =
      2 * (promislowToAff g).z + Aff3.sz (promislowToAff g).s * n := by
  let H : Subgroup UPMech.PromislowG :=
    { carrier := {x | ∀ k : ℤ, promislowLineHom x k =
        2 * (promislowToAff x).z + Aff3.sz (promislowToAff x).s * k}
      one_mem' := fun k ↦ by simp [Aff3.sz]
      mul_mem' := fun {x y} hx hy k ↦ by
        rw [map_mul, Equiv.Perm.mul_apply, hy k, hx, map_mul, Aff3.mul_z, Aff3.mul_s, sz_xor4]
        ring
      inv_mem' := fun {x} hx k ↦ by
        have h1 := hx (promislowLineHom x⁻¹ k)
        have h2 : promislowLineHom x (promislowLineHom x⁻¹ k) = k := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
        rw [h2] at h1
        rw [map_inv promislowToAff, Aff3.inv_z, Aff3.inv_s]
        have hsq := sz_sq (promislowToAff x).s
        calc promislowLineHom x⁻¹ k
            = Aff3.sz (promislowToAff x).s *
                (Aff3.sz (promislowToAff x).s * promislowLineHom x⁻¹ k) := by
              rw [← mul_assoc, hsq, one_mul]
          _ = Aff3.sz (promislowToAff x).s * (k - 2 * (promislowToAff x).z) := by
              congr 1; omega
          _ = 2 * -(Aff3.sz (promislowToAff x).s * (promislowToAff x).z) +
                Aff3.sz (promislowToAff x).s * k := by ring }
  have hg : g ∈ H := by
    apply PresentedGroup.generated_by
    intro gen k
    cases gen with
    | a =>
      have h1 : promislowLineHom (PresentedGroup.of UPMech.PromislowGen.a) = lineRefl0 :=
        PresentedGroup.toGroup.of promislowLine_rels
      have h2 : promislowToAff (PresentedGroup.of UPMech.PromislowGen.a) = Aff3.genA :=
        PresentedGroup.toGroup.of pGenAff_rels
      rw [h1, h2]; simp [lineRefl0, Aff3.genA, Aff3.sz]
    | b =>
      have h1 : promislowLineHom (PresentedGroup.of UPMech.PromislowGen.b) = lineRefl1 :=
        PresentedGroup.toGroup.of promislowLine_rels
      have h2 : promislowToAff (PresentedGroup.of UPMech.PromislowGen.b) = Aff3.genB :=
        PresentedGroup.toGroup.of pGenAff_rels
      rw [h1, h2]; simp [lineRefl1, Aff3.genB, Aff3.sz]; ring
  exact hg n

/-- Parity invariant of the `z`-coordinate of `promislowToAff g`: `z` is odd iff `s ∈ {2, 3}`. -/
private lemma promislowToAff_z_parity (g : UPMech.PromislowG) :
    ((promislowToAff g).z : ZMod 2) =
      if (promislowToAff g).s = 2 ∨ (promislowToAff g).s = 3 then 1 else 0 := by
  let bit2Z : Fin 4 → ZMod 2 := fun s ↦ if s = 2 ∨ s = 3 then 1 else 0
  have hbit2_xor : ∀ a b : Fin 4, bit2Z (Aff3.xor4 a b) = bit2Z a + bit2Z b := by decide
  have hsz_mod2 : ∀ a : Fin 4, (Aff3.sz a : ZMod 2) = 1 := by decide
  let H : Subgroup UPMech.PromislowG :=
    { carrier := {x | ((promislowToAff x).z : ZMod 2) = bit2Z (promislowToAff x).s}
      one_mem' := by simp [bit2Z]
      mul_mem' := fun {x y} hx hy ↦ by
        change ((promislowToAff x).z : ZMod 2) = bit2Z (promislowToAff x).s at hx
        change ((promislowToAff y).z : ZMod 2) = bit2Z (promislowToAff y).s at hy
        change ((promislowToAff (x * y)).z : ZMod 2) = bit2Z (promislowToAff (x * y)).s
        rw [map_mul, Aff3.mul_z, Aff3.mul_s, Int.cast_add, Int.cast_mul, hsz_mod2, one_mul,
          hx, hy, hbit2_xor]
      inv_mem' := fun {x} hx ↦ by
        change ((promislowToAff x).z : ZMod 2) = bit2Z (promislowToAff x).s at hx
        change ((promislowToAff x⁻¹).z : ZMod 2) = bit2Z (promislowToAff x⁻¹).s
        rw [map_inv, Aff3.inv_z, Aff3.inv_s, Int.cast_neg, Int.cast_mul, hsz_mod2, one_mul, hx]
        have hneg : ∀ u : ZMod 2, -u = u := by decide
        exact hneg _ }
  have hg : g ∈ H := by
    apply PresentedGroup.generated_by
    intro gen
    cases gen with
    | a =>
      have h : promislowToAff (PresentedGroup.of UPMech.PromislowGen.a) = Aff3.genA :=
        PresentedGroup.toGroup.of pGenAff_rels
      simp [H, h, Aff3.genA, bit2Z]
    | b =>
      have h : promislowToAff (PresentedGroup.of UPMech.PromislowGen.b) = Aff3.genB :=
        PresentedGroup.toGroup.of pGenAff_rels
      simp [H, h, Aff3.genB, bit2Z]
  exact hg

/-- Generator-swapping involution `a ↔ b` on `UPMech.PromislowG`. -/
private def promislowSwapGen : UPMech.PromislowGen → UPMech.PromislowG
  | UPMech.PromislowGen.a => PresentedGroup.of UPMech.PromislowGen.b
  | UPMech.PromislowGen.b => PresentedGroup.of UPMech.PromislowGen.a

private lemma promislowSwap_rels (w : FreeGroup UPMech.PromislowGen)
    (hw : w ∈ UPMech.promislowRels) :
    FreeGroup.lift promislowSwapGen w = 1 := by
  have ha : FreeGroup.lift promislowSwapGen (FreeGroup.of UPMech.PromislowGen.a) =
      PresentedGroup.of UPMech.PromislowGen.b := FreeGroup.lift_apply_of
  have hb : FreeGroup.lift promislowSwapGen (FreeGroup.of UPMech.PromislowGen.b) =
      PresentedGroup.of UPMech.PromislowGen.a := FreeGroup.lift_apply_of
  rcases hw with rfl | rfl
  · simp only [map_mul, map_inv, ha, hb]
    have h := PresentedGroup.one_of_mem (rels := UPMech.promislowRels) (Or.inr rfl)
    simpa [PresentedGroup.of, map_mul, map_inv] using h
  · simp only [map_mul, map_inv, ha, hb]
    have h := PresentedGroup.one_of_mem (rels := UPMech.promislowRels) (Or.inl rfl)
    simpa [PresentedGroup.of, map_mul, map_inv] using h

private def promislowSwap : UPMech.PromislowG →* UPMech.PromislowG :=
  PresentedGroup.toGroup promislowSwap_rels

private lemma promislowSwap_involutive (g : UPMech.PromislowG) :
    promislowSwap (promislowSwap g) = g := by
  have h : promislowSwap.comp promislowSwap = MonoidHom.id UPMech.PromislowG := by
    apply MonoidHom.ext
    intro x
    change x ∈ (promislowSwap.comp promislowSwap).eqLocus (MonoidHom.id UPMech.PromislowG)
    apply PresentedGroup.generated_by
    intro gen
    cases gen <;>
      simp [MonoidHom.eqLocus, promislowSwap, PresentedGroup.toGroup.of, promislowSwapGen]
  exact congrArg (fun f ↦ f g) h

private lemma promislowSwap_injective : Function.Injective promislowSwap :=
  Function.LeftInverse.injective promislowSwap_involutive

private lemma promislowMod2_eq_bit2 (g : UPMech.PromislowG) :
    UPMech.promislowMod2 g = Aff3.bit2 (promislowToAff g) := by
  have h : UPMech.promislowMod2 = Aff3.bit2.comp promislowToAff := by
    apply MonoidHom.ext
    intro x
    change x ∈ UPMech.promislowMod2.eqLocus (Aff3.bit2.comp promislowToAff)
    apply PresentedGroup.generated_by
    intro gen
    cases gen <;>
      (simp [MonoidHom.eqLocus, UPMech.promislowMod2, promislowToAff, PresentedGroup.toGroup.of,
        UPMech.promislowMod2Gen, pGenAff, Aff3.bit2, Aff3.genA, Aff3.genB]; rfl)
  exact congrArg (fun f ↦ f g) h

private def affBit1 : Aff3 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (if g.s = 1 ∨ g.s = 3 then (1 : ZMod 2) else 0)
  map_one' := rfl
  map_mul' g h := by
    have haux : ∀ a b : Fin 4,
        Multiplicative.ofAdd (if Aff3.xor4 a b = 1 ∨ Aff3.xor4 a b = 3 then (1 : ZMod 2) else 0) =
          Multiplicative.ofAdd (if a = 1 ∨ a = 3 then (1 : ZMod 2) else 0) *
          Multiplicative.ofAdd (if b = 1 ∨ b = 3 then (1 : ZMod 2) else 0) := by
      decide
    exact haux g.s h.s

private lemma promislowMod2_swap_eq_bit1 (g : UPMech.PromislowG) :
    UPMech.promislowMod2 (promislowSwap g) = affBit1 (promislowToAff g) := by
  have h : UPMech.promislowMod2.comp promislowSwap = affBit1.comp promislowToAff := by
    apply MonoidHom.ext
    intro x
    change x ∈ (UPMech.promislowMod2.comp promislowSwap).eqLocus (affBit1.comp promislowToAff)
    apply PresentedGroup.generated_by
    intro gen
    cases gen <;>
      (simp [MonoidHom.eqLocus, UPMech.promislowMod2, promislowSwap, promislowToAff,
        PresentedGroup.toGroup.of, UPMech.promislowMod2Gen, promislowSwapGen, pGenAff,
        affBit1, Aff3.genA, Aff3.genB]; rfl)
  exact congrArg (fun f ↦ f g) h

private lemma promislowLineAction_inversionFree :
    letI := promislowLineAction
    CubeUP.IsInversionFreeGraphAction (G := UPMech.PromislowG) lineGraph := by
  let _ := promislowLineAction
  refine ⟨?_, ?_⟩
  · intro g u v huv
    change lineGraph.Adj (promislowLineHom g u) (promislowLineHom g v)
    rw [promislowLineHom_eq_aff, promislowLineHom_eq_aff]
    have hsz : Aff3.sz (promislowToAff g).s = 1 ∨ Aff3.sz (promislowToAff g).s = -1 := by
      have : ∀ s : Fin 4, Aff3.sz s = 1 ∨ Aff3.sz s = -1 := by decide
      exact this _
    rcases huv with h | h <;> rcases hsz with hs | hs
    · left; rw [hs, h]; ring
    · right; rw [hs, h]; ring
    · right; rw [hs, h]; ring
    · left; rw [hs, h]; ring
  · intro g u v huv ⟨huv_eq, _⟩
    change promislowLineHom g u = v at huv_eq
    rw [promislowLineHom_eq_aff] at huv_eq
    have hmod : (promislowLineHom g u : ZMod 2) = (v : ZMod 2) := by
      rw [promislowLineHom_eq_aff, huv_eq]
    have hmodL : ((2 * (promislowToAff g).z + Aff3.sz (promislowToAff g).s * u : ℤ) : ZMod 2) =
        (u : ZMod 2) := by
      have hsz : ∀ s : Fin 4, (Aff3.sz s : ZMod 2) = 1 := by decide
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [hsz, h2]
    rw [promislowLineHom_eq_aff, hmodL] at hmod
    rcases huv with h | h
    · rw [h, Int.cast_add, Int.cast_one] at hmod
      have hbad : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact hbad (u : ZMod 2) hmod
    · rw [h, Int.cast_add, Int.cast_one] at hmod
      have hbad : ∀ x : ZMod 2, x + 1 ≠ x := by decide
      exact hbad (v : ZMod 2) hmod

private lemma promislowLineAction_stab_leftOrderable (v : ℤ) :
    letI := promislowLineAction
    Collision.IsLeftOrderable (MulAction.stabilizer UPMech.PromislowG v) := by
  let _ := promislowLineAction
  have hLO2 : Collision.IsLeftOrderable UPMech.promislowIndex2 :=
    UPMech.Proved.promislow_indexTwo_leftOrderable_not_uniqueProds.2.2.2.1
  have hpar_v : (v : ZMod 2) = 0 ∨ (v : ZMod 2) = 1 := by
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact this _
  rcases hpar_v with hv0 | hv1
  · -- Even `v`: every `g ∈ Stab v` has `s ∈ {0, 1}`, hence lies in `promislowIndex2`.
    have hsub : ∀ g : MulAction.stabilizer UPMech.PromislowG v, g.1 ∈ UPMech.promislowIndex2 := by
      intro g
      have hfix : promislowLineHom g.1 v = v := g.2
      rw [promislowLineHom_eq_aff] at hfix
      have hzp := promislowToAff_z_parity g.1
      change UPMech.promislowMod2 g.1 = 1
      rw [promislowMod2_eq_bit2]
      change Multiplicative.ofAdd
        (if (promislowToAff g.1).s = 2 ∨ (promislowToAff g.1).s = 3 then (1 : ZMod 2) else 0) = 1
      generalize hs : (promislowToAff g.1).s = s at hfix hzp ⊢
      fin_cases s
      · rfl
      · rfl
      · exfalso
        have hz : (promislowToAff g.1).z = v := by simp [Aff3.sz] at hfix; omega
        rw [hz, hv0] at hzp
        simp at hzp
      · exfalso
        have hz : (promislowToAff g.1).z = 0 := by simp [Aff3.sz] at hfix; omega
        rw [hz] at hzp
        simp at hzp
    let φ : MulAction.stabilizer UPMech.PromislowG v →* UPMech.promislowIndex2 :=
      { toFun := fun g ↦ ⟨g.1, hsub g⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl }
    have hφ_inj : Function.Injective φ := fun x y h ↦
      Subtype.ext (show x.1 = y.1 from congrArg (fun z : UPMech.promislowIndex2 ↦ z.1) h)
    exact Collision.IsLeftOrderable.of_injective φ hφ_inj hLO2
  · -- Odd `v`: every `g ∈ Stab v` has `s ∈ {0, 2}`, hence `promislowSwap g ∈ promislowIndex2`.
    have hsub : ∀ g : MulAction.stabilizer UPMech.PromislowG v,
        promislowSwap g.1 ∈ UPMech.promislowIndex2 := by
      intro g
      have hfix : promislowLineHom g.1 v = v := g.2
      rw [promislowLineHom_eq_aff] at hfix
      have hzp := promislowToAff_z_parity g.1
      change UPMech.promislowMod2 (promislowSwap g.1) = 1
      rw [promislowMod2_swap_eq_bit1]
      change Multiplicative.ofAdd
        (if (promislowToAff g.1).s = 1 ∨ (promislowToAff g.1).s = 3 then (1 : ZMod 2) else 0) = 1
      generalize hs : (promislowToAff g.1).s = s at hfix hzp ⊢
      fin_cases s
      · rfl
      · exfalso
        have hz : (promislowToAff g.1).z = v := by simp [Aff3.sz] at hfix; omega
        rw [hz, hv1] at hzp
        simp at hzp
      · rfl
      · exfalso
        have hz : (promislowToAff g.1).z = 0 := by simp [Aff3.sz] at hfix; omega
        rw [hz] at hzp
        simp at hzp
    let φ : MulAction.stabilizer UPMech.PromislowG v →* UPMech.promislowIndex2 :=
      { toFun := fun g ↦ ⟨promislowSwap g.1, hsub g⟩
        map_one' := Subtype.ext (map_one promislowSwap)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul promislowSwap g₁.1 g₂.1) }
    have hφ_inj : Function.Injective φ := fun x y h ↦
      Subtype.ext (promislowSwap_injective (show promislowSwap x.1 = promislowSwap y.1 from
        congrArg Subtype.val h))
    exact Collision.IsLeftOrderable.of_injective φ hφ_inj hLO2

/-- **Theorem 4 (Exact `DihedralGroup 0` obstruction law and sharp breakdown of Theorem 2 without
diffuse links on `UPMech.PromislowG`)**. -/
theorem dihedralInf_width_matching_and_promislow_tree_breakdown :
    (∀ {G : Type u} [Group G] (π : G →* DihedralGroup 0) (_hker : UniqueProds π.ker)
      (A B : Finset G), IUPLaw.IsNonUPPair A B →
      let U := A.image π
      let V := B.image π
      ∃ (hU0 : (dInfRotSlice U).Nonempty) (hU1 : (dInfReflSlice U).Nonempty)
        (hV0 : (dInfRotSlice V).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
        finsetWidth (dInfRotSlice U) hU0 = finsetWidth (dInfReflSlice U) hU1 ∧
        finsetWidth (dInfRotSlice V) hV0 = finsetWidth (dInfReflSlice V) hV1) ∧
    (∀ {G : Type u} [Group G] (π : G →* DihedralGroup 0) (_hker : Collision.Diffuse π.ker)
      (R : Finset G), Collision.IsRavel R →
      (dInfRotSlice (R.image π)).Nonempty ∧ (dInfReflSlice (R.image π)).Nonempty ∧
      ∃ a ∈ R, ∃ g : G, g ≠ 1 ∧ g * a ∈ R ∧ g⁻¹ * a ∈ R ∧
        dInfIsRefl (π g) = true ∧ g ^ 2 ∈ π.ker) ∧
    (letI := promislowLineAction;
      lineGraph.IsTree ∧
      CubeUP.IsInversionFreeGraphAction (G := UPMech.PromislowG) lineGraph ∧
      (∀ v : ℤ,
        Collision.IsLeftOrderable (MulAction.stabilizer UPMech.PromislowG v) ∧
        Collision.Diffuse (MulAction.stabilizer UPMech.PromislowG v)) ∧
      ¬ UniqueProds UPMech.PromislowG ∧
      ¬ Collision.Diffuse UPMech.PromislowG) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ π hker A B hAB
    have hUV : IUPLaw.IsNonUPPair (A.image π) (B.image π) :=
      IUPLaw.ShadowPeak.shadow_isNonUPPair π hker hAB
    exact dInf_width_matching_of_nonUPPair (A.image π) (B.image π) hUV
  · intro G _ π hker R hR
    exact dihedralInf_ravel_reflection_step π hker R hR
  · let _ := promislowLineAction
    have hnotUP : ¬ UniqueProds UPMech.PromislowG :=
      UPMech.Proved.promislow_indexTwo_leftOrderable_not_uniqueProds.2.2.2.2.2
    have hnotDiff : ¬ Collision.Diffuse UPMech.PromislowG := fun h ↦
      hnotUP Collision.Diffuse.toUniqueProds
    refine ⟨lineGraph_isTree, promislowLineAction_inversionFree, fun v ↦ ?_, hnotUP, hnotDiff⟩
    have hLO := promislowLineAction_stab_leftOrderable v
    exact ⟨hLO, hLO.diffuse⟩

end UPLaw.DihedralPromislow
