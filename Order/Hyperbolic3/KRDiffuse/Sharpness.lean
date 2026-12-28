/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.KRDiffuse.Diffuseness
public import Order.Hyperbolic3.Q7.TraceGap
public import Order.Hyperbolic3.Q7.Ravel
public import Order.Hyperbolic3.M036.Faithfulness
public import Order.Hyperbolic3.M036.M44

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpness across the five exceptional discriminants

This module proves:

* `exceptional_sl2C_trace_realizability`: for every `D ∈ {-3, -4, -7, -8, -11}`, an explicit
  torsion-free Borel congruence subgroup `Γ ≤ SL(2, ℂ)` has all matrix entries in `IsQuadInt D`
  and contains a nontrivial element with non-real trace of norm less than `2`, so
  `UPMech.sl2Pairing Γ` is not depth-`0` peak-free.
* `exceptional_nonDiffuse_neg3_and_neg7`: for `D = -3` and `D = -7`, the subgroups
  `UPMech.m036Subgroup` and `Depth1.q7Group` of `SL(2, ℂ)` are torsion-free, have all traces
  in `IsQuadInt D`, and fail `Collision.Diffuse`.
-/

@[expose] public section

namespace KRDiffuse.Sharpness

open Complex Matrix UPMech KRDiffuse KRDiffuse.NormBound KRDiffuse.Diffuseness

/-! ### Part 1: Uniform Borel congruence subgroups of `SL(2, 𝒪_D)` -/

/-- Injectivity of `quadInt D` on `ℤ × ℤ` for `D < 0`. -/
lemma quadInt_injective {D : ℤ} (hD : D < 0) {a₁ b₁ a₂ b₂ : ℤ}
    (h : quadInt D a₁ b₁ = quadInt D a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [quadInt_re, quadInt_im] at hre him
  have hpos : (0 : ℝ) < Real.sqrt (-(D : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have : (D : ℝ) < 0 := by exact_mod_cast hD
    linarith
  have haR : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
  have hbR : (b₁ : ℝ) = (b₂ : ℝ) := by
    have hmul :
        (b₁ : ℝ) * Real.sqrt (-(D : ℝ)) = (b₂ : ℝ) * Real.sqrt (-(D : ℝ)) := by
      linarith
    exact mul_right_cancel₀ hpos.ne' hmul
  exact ⟨by exact_mod_cast haR, by exact_mod_cast hbR⟩

/-- Reduction predicate: `z = quadInt D a b` with `2 ∣ (a - b * D)` and
`(a : ZMod p) + (b : ZMod p) * r = 2 * c`. -/
def HasQuadRed (D : ℤ) (p : ℕ) (r : ZMod p) (z : ℂ) (c : ZMod p) : Prop :=
  ∃ a b : ℤ, 2 ∣ (a - b * D) ∧ z = quadInt D a b ∧ (a : ZMod p) + (b : ZMod p) * r = 2 * c

lemma HasQuadRed.isQuadInt {D : ℤ} {p : ℕ} {r : ZMod p} {z : ℂ} {c : ZMod p}
    (h : HasQuadRed D p r z c) : IsQuadInt D z := by
  rcases h with ⟨a, b, h2, hz, _⟩
  exact ⟨a, b, h2, hz⟩

lemma HasQuadRed.unique {D : ℤ} (hD : D < 0) {p : ℕ} (hp2 : IsUnit (2 : ZMod p))
    {r : ZMod p} {z : ℂ} {c₁ c₂ : ZMod p}
    (h₁ : HasQuadRed D p r z c₁) (h₂ : HasQuadRed D p r z c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨a₁, b₁, _, hz₁, hr₁⟩
  rcases h₂ with ⟨a₂, b₂, _, hz₂, hr₂⟩
  obtain ⟨rfl, rfl⟩ := quadInt_injective hD (hz₁.symm.trans hz₂)
  have h2eq : (2 : ZMod p) * c₁ = (2 : ZMod p) * c₂ := hr₁.symm.trans hr₂
  exact hp2.mul_left_cancel h2eq

lemma hasQuadRed_int (D : ℤ) (p : ℕ) (r : ZMod p) (k : ℤ) :
    HasQuadRed D p r (k : ℂ) (k : ZMod p) := by
  refine ⟨2 * k, 0, ⟨k, by ring⟩, Complex.ext ?_ ?_, ?_⟩
  · simp [quadInt_re]
  · simp [quadInt_im]
  · push_cast; ring

lemma HasQuadRed.add {D : ℤ} {p : ℕ} {r : ZMod p} {z w : ℂ} {c₁ c₂ : ZMod p}
    (hz : HasQuadRed D p r z c₁) (hw : HasQuadRed D p r w c₂) :
    HasQuadRed D p r (z + w) (c₁ + c₂) := by
  rcases hz with ⟨a₁, b₁, ⟨k₁, hk₁⟩, rfl, hr₁⟩
  rcases hw with ⟨a₂, b₂, ⟨k₂, hk₂⟩, rfl, hr₂⟩
  refine ⟨a₁ + a₂, b₁ + b₂, ⟨k₁ + k₂, by linarith⟩, Complex.ext ?_ ?_, ?_⟩
  · simp [quadInt_re]; ring
  · simp [quadInt_im]; ring
  · push_cast; linear_combination hr₁ + hr₂

lemma HasQuadRed.neg {D : ℤ} {p : ℕ} {r : ZMod p} {z : ℂ} {c : ZMod p}
    (hz : HasQuadRed D p r z c) : HasQuadRed D p r (-z) (-c) := by
  rcases hz with ⟨a, b, ⟨k, hk⟩, rfl, hr⟩
  refine ⟨-a, -b, ⟨-k, by linarith⟩, Complex.ext ?_ ?_, ?_⟩
  · simp [quadInt_re]; ring
  · simp [quadInt_im]; ring
  · push_cast; linear_combination -hr

lemma HasQuadRed.sub {D : ℤ} {p : ℕ} {r : ZMod p} {z w : ℂ} {c₁ c₂ : ZMod p}
    (hz : HasQuadRed D p r z c₁) (hw : HasQuadRed D p r w c₂) :
    HasQuadRed D p r (z - w) (c₁ - c₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hz.add hw.neg

lemma HasQuadRed.mul {D : ℤ} (hD : IsQuadDisc D) {p : ℕ} (hp2 : IsUnit (2 : ZMod p))
    {r : ZMod p} (hrsq : r ^ 2 = (D : ZMod p)) {z w : ℂ} {c₁ c₂ : ZMod p}
    (hz : HasQuadRed D p r z c₁) (hw : HasQuadRed D p r w c₂) :
    HasQuadRed D p r (z * w) (c₁ * c₂) := by
  rcases hz with ⟨a₁, b₁, h2₁, rfl, hr₁⟩
  rcases hw with ⟨a₂, b₂, h2₂, rfl, hr₂⟩
  obtain ⟨a', b', h2', hmul⟩ :=
    isQuadInt_mul hD ⟨a₁, b₁, h2₁, rfl⟩ ⟨a₂, b₂, h2₂, rfl⟩
  have hnonneg : (0 : ℝ) ≤ -(D : ℝ) := by
    have : (D : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hD.1
    linarith
  have hsq : Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ)) = -(D : ℝ) :=
    Real.mul_self_sqrt hnonneg
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [Complex.mul_re, Complex.mul_im, quadInt_re, quadInt_im] at hre him
  have ha'_eq : 2 * a' = a₁ * a₂ + b₁ * b₂ * D := by
    have hR :
        (2 * a' : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) + (b₁ : ℝ) * (b₂ : ℝ) * (D : ℝ) := by
      have h1 : (a₁ : ℝ) / 2 * ((a₂ : ℝ) / 2) -
          (b₁ : ℝ) * Real.sqrt (-(D : ℝ)) / 2 *
            ((b₂ : ℝ) * Real.sqrt (-(D : ℝ)) / 2)
        = ((a₁ : ℝ) * (a₂ : ℝ) + (b₁ : ℝ) * (b₂ : ℝ) * (D : ℝ)) / 4 := by
        calc
          (a₁ : ℝ) / 2 * ((a₂ : ℝ) / 2) -
              (b₁ : ℝ) * Real.sqrt (-(D : ℝ)) / 2 *
                ((b₂ : ℝ) * Real.sqrt (-(D : ℝ)) / 2)
            = ((a₁ : ℝ) * (a₂ : ℝ) -
                (b₁ : ℝ) * (b₂ : ℝ) *
                  (Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ)))) / 4 := by ring
          _ = ((a₁ : ℝ) * (a₂ : ℝ) +
                (b₁ : ℝ) * (b₂ : ℝ) * (D : ℝ)) / 4 := by rw [hsq]; ring
      linarith
    exact_mod_cast hR
  have hb'_eq : 2 * b' = a₁ * b₂ + a₂ * b₁ := by
    have hpos : (0 : ℝ) < Real.sqrt (-(D : ℝ)) := by
      apply Real.sqrt_pos.mpr
      have : (D : ℝ) < 0 := by exact_mod_cast hD.1
      linarith
    have hR : ((2 * b' : ℤ) : ℝ) * Real.sqrt (-(D : ℝ)) =
        ((a₁ * b₂ + a₂ * b₁ : ℤ) : ℝ) * Real.sqrt (-(D : ℝ)) := by
      push_cast; linarith
    exact_mod_cast mul_right_cancel₀ hpos.ne' hR
  have ha'Z : (2 : ZMod p) * (a' : ZMod p) = (a₁ : ZMod p) * (a₂ : ZMod p) +
      (b₁ : ZMod p) * (b₂ : ZMod p) * (D : ZMod p) := by
    simpa using congrArg (Int.cast (R := ZMod p)) ha'_eq
  have hb'Z : (2 : ZMod p) * (b' : ZMod p) = (a₁ : ZMod p) * (b₂ : ZMod p) +
      (a₂ : ZMod p) * (b₁ : ZMod p) := by
    simpa using congrArg (Int.cast (R := ZMod p)) hb'_eq
  have h2eq : (2 : ZMod p) * ((a' : ZMod p) + (b' : ZMod p) * r) =
      (2 : ZMod p) * (2 * (c₁ * c₂)) := by
    calc
      (2 : ZMod p) * ((a' : ZMod p) + (b' : ZMod p) * r)
        = (2 : ZMod p) * (a' : ZMod p) + ((2 : ZMod p) * (b' : ZMod p)) * r := by ring
      _ = ((a₁ : ZMod p) * (a₂ : ZMod p) + (b₁ : ZMod p) * (b₂ : ZMod p) * r ^ 2) +
            ((a₁ : ZMod p) * (b₂ : ZMod p) + (a₂ : ZMod p) * (b₁ : ZMod p)) * r := by
          rw [ha'Z, hb'Z, hrsq]
      _ = ((a₁ : ZMod p) + (b₁ : ZMod p) * r) *
            ((a₂ : ZMod p) + (b₂ : ZMod p) * r) := by ring
      _ = (2 * c₁) * (2 * c₂) := by rw [hr₁, hr₂]
      _ = (2 : ZMod p) * (2 * (c₁ * c₂)) := by ring
  exact ⟨a', b', h2', hmul, hp2.mul_left_cancel h2eq⟩

/-- Subgroup of `SL(2, ℂ)` consisting of matrices whose entries reduce via `HasQuadRed D p r`
to upper-triangular matrices with diagonal entries in `U ≤ (ZMod p)ˣ`. -/
def borelCongSubgroup (D : ℤ) (hD : IsQuadDisc D) (p : ℕ) (hp2 : IsUnit (2 : ZMod p))
    (r : ZMod p) (hrsq : r ^ 2 = (D : ZMod p)) (U : Subgroup (ZMod p)ˣ) : Subgroup SL2C where
  carrier := {g : SL2C | ∃ u : U,
    HasQuadRed D p r (g.1 0 0) (u.1 : ZMod p) ∧
    (∃ b : ZMod p, HasQuadRed D p r (g.1 0 1) b) ∧
    HasQuadRed D p r (g.1 1 0) 0 ∧
    HasQuadRed D p r (g.1 1 1) ((u.1⁻¹ : (ZMod p)ˣ) : ZMod p)}
  one_mem' := by
    refine ⟨1, ?_, ⟨0, ?_⟩, ?_, ?_⟩
    · simpa using hasQuadRed_int D p r 1
    · simpa using hasQuadRed_int D p r 0
    · simpa using hasQuadRed_int D p r 0
    · simpa using hasQuadRed_int D p r 1
  mul_mem' := by
    rintro g h ⟨u₁, ha00, ⟨b₁, ha01⟩, ha10, ha11⟩
      ⟨u₂, hb00, ⟨b₂, hb01⟩, hb10, hb11⟩
    refine ⟨u₁ * u₂, ?_,
      ⟨(u₁.1 : ZMod p) * b₂ + b₁ * ((u₂.1⁻¹ : (ZMod p)ˣ) : ZMod p), ?_⟩, ?_, ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simpa using (ha00.mul hD hp2 hrsq hb00).add (ha01.mul hD hp2 hrsq hb10)
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact (ha00.mul hD hp2 hrsq hb01).add (ha01.mul hD hp2 hrsq hb11)
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simpa using (ha10.mul hD hp2 hrsq hb00).add (ha11.mul hD hp2 hrsq hb10)
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      have hinv : (((u₁ * u₂).1⁻¹ : (ZMod p)ˣ) : ZMod p) =
          ((u₁.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((u₂.1⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        simp [_root_.mul_inv_rev, mul_comm]
      rw [hinv]
      simpa using (ha10.mul hD hp2 hrsq hb01).add (ha11.mul hD hp2 hrsq hb11)
  inv_mem' := by
    rintro g ⟨u, ha00, ⟨b, ha01⟩, ha10, ha11⟩
    have hinv := UPMech.SL2.sl2_inv_coe g
    refine ⟨u⁻¹, ?_, ⟨-b, ?_⟩, ?_, ?_⟩
    · have : g⁻¹.1 0 0 = g.1 1 1 := congrArg (fun M ↦ M 0 0) hinv
      rw [this]; simpa using ha11
    · have : g⁻¹.1 0 1 = -g.1 0 1 := congrArg (fun M ↦ M 0 1) hinv
      rw [this]; exact ha01.neg
    · have : g⁻¹.1 1 0 = -g.1 1 0 := congrArg (fun M ↦ M 1 0) hinv
      rw [this]; simpa using ha10.neg
    · have : g⁻¹.1 1 1 = g.1 0 0 := congrArg (fun M ↦ M 1 1) hinv
      rw [this]; simpa using ha00

/-- Every matrix in `borelCongSubgroup` has all entries and trace in `IsQuadInt D`. -/
lemma borelCongSubgroup_entries_and_trace {D : ℤ} {hD : IsQuadDisc D} {p : ℕ}
    {hp2 : IsUnit (2 : ZMod p)} {r : ZMod p} {hrsq : r ^ 2 = (D : ZMod p)}
    {U : Subgroup (ZMod p)ˣ} {g : SL2C}
    (hg : g ∈ borelCongSubgroup D hD p hp2 r hrsq U) :
    (∀ i j : Fin 2, IsQuadInt D (g.1 i j)) ∧ IsQuadInt D (Matrix.trace g.1) := by
  rcases hg with ⟨u, ha00, ⟨b, ha01⟩, ha10, ha11⟩
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact ha00.isQuadInt
    · exact ha01.isQuadInt
    · exact ha10.isQuadInt
    · exact ha11.isQuadInt
  · rw [UPMech.SL2.sl2_trace]
    exact (ha00.add ha11).isQuadInt

/-- If no `u ∈ U` satisfies `u + u⁻¹ ∈ {-2, -1, 0, 1}` in `ZMod p`, then `borelCongSubgroup`
is torsion-free. -/
lemma borelCongSubgroup_torsionFree {D : ℤ} {hD : IsQuadDisc D} {p : ℕ}
    {hp2 : IsUnit (2 : ZMod p)} {r : ZMod p} {hrsq : r ^ 2 = (D : ZMod p)}
    {U : Subgroup (ZMod p)ˣ}
    (havoid : ∀ u ∈ U,
      (u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ -2 ∧
      (u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ -1 ∧
      (u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 ∧
      (u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 1) :
    IsMulTorsionFree (borelCongSubgroup D hD p hp2 r hrsq U) := by
  apply isMulTorsionFree_of_pow_ne_one
  intro g hg n hn hpow
  have hg1 : g.1 ≠ 1 := fun h ↦ hg (Subtype.ext h)
  have hpow1 : g.1 ^ n = 1 := congrArg Subtype.val hpow
  have htr_quad : IsQuadInt D (Matrix.trace g.1.1) :=
    (borelCongSubgroup_entries_and_trace g.2).2
  have hcases := sl2C_torsion_trace_mem hD.1 hn hg1 hpow1 htr_quad
  rcases g.2 with ⟨u, ha00, _, _, ha11⟩
  have htr_red : HasQuadRed D p r (Matrix.trace g.1.1)
      ((u.1 : ZMod p) + ((u.1⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    rw [UPMech.SL2.sl2_trace]
    exact ha00.add ha11
  have hu := havoid u.1 u.2
  rcases hcases with hm2 | hm1 | h0 | h1
  · have h := htr_red.unique hD.1 hp2 (by rw [hm2]; simpa using hasQuadRed_int D p r (-2))
    exact hu.1 h
  · have h := htr_red.unique hD.1 hp2 (by rw [hm1]; simpa using hasQuadRed_int D p r (-1))
    exact hu.2.1 h
  · have h := htr_red.unique hD.1 hp2 (by rw [h0]; simpa using hasQuadRed_int D p r 0)
    exact hu.2.2.1 h
  · have h := htr_red.unique hD.1 hp2 (by rw [h1]; simpa using hasQuadRed_int D p r 1)
    exact hu.2.2.2 h

/-- Realization helper for `U = ⊥`: for a non-real `t = quadInt D a b` with `‖t‖ ^ 2 < 4`
and `t ≡ 2 (mod (p, √D - r))`, the matrix `!![1, 1; t - 2, t - 1]` lies in
`borelCongSubgroup D hD p hp2 r hrsq ⊥` and witnesses failure of depth-`0` peak-freeness. -/
private lemma realize_gamma1 {D : ℤ} (hD : IsQuadDisc D) (p : ℕ) (hp2 : IsUnit (2 : ZMod p))
    (r : ZMod p) (hrsq : r ^ 2 = (D : ZMod p))
    (h2ne : (2 : ZMod p) ≠ -2 ∧ (2 : ZMod p) ≠ -1 ∧
      (2 : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 1)
    (a b : ℤ) (h2 : 2 ∣ (a - b * D)) (hb : b ≠ 0) (hlt4 : a ^ 2 - D * b ^ 2 < 16)
    (hred : (a : ZMod p) + (b : ZMod p) * r = 2 * (2 : ZMod p)) :
    ∃ Γ : Subgroup UPMech.SL2C,
      IsMulTorsionFree Γ ∧
      (∀ g ∈ Γ, ∀ i j : Fin 2, IsQuadInt D (g.1 i j)) ∧
      (∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) ∧
      (∃ g ∈ Γ, g ≠ 1 ∧ (Matrix.trace g.1).im ≠ 0 ∧ ‖Matrix.trace g.1‖ < 2) ∧
      ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 := by
  let Γ := borelCongSubgroup D hD p hp2 r hrsq ⊥
  have htf : IsMulTorsionFree Γ := by
    apply borelCongSubgroup_torsionFree
    intro u hu
    rw [Subgroup.mem_bot] at hu
    subst hu
    simpa [one_add_one_eq_two] using h2ne
  set t : ℂ := quadInt D a b
  let g : SL2C := ⟨!![1, 1; t - 2, t - 1], by simp [Matrix.det_fin_two]; ring⟩
  have ht_red : HasQuadRed D p r t 2 := ⟨a, b, h2, rfl, hred⟩
  have hg_mem : g ∈ Γ := by
    refine ⟨1, ?_, ⟨1, ?_⟩, ?_, ?_⟩
    · simpa [g] using hasQuadRed_int D p r 1
    · simpa [g] using hasQuadRed_int D p r 1
    · have hsub := ht_red.sub (hasQuadRed_int D p r 2)
      simpa [g] using hsub
    · have hsub := ht_red.sub (hasQuadRed_int D p r 1)
      have htwoSub : (2 : ZMod p) - 1 = 1 := by ring
      simpa [g, htwoSub] using hsub
  have hg_tr : Matrix.trace g.1 = t := by
    rw [UPMech.SL2.sl2_trace]
    simp [g]
  have hg_im : (Matrix.trace g.1).im ≠ 0 := by
    rw [hg_tr]
    exact (quadInt_im_ne_zero_iff hD.1 a b).mpr hb
  have hg_ne1 : g ≠ 1 := by
    intro h1
    have htr1 : Matrix.trace g.1 = 2 := by
      rw [h1, UPMech.SL2.sl2_trace]; norm_num
    apply hg_im
    rw [htr1]; simp
  have hg_norm : ‖Matrix.trace g.1‖ < 2 := by
    rw [hg_tr]
    have hsq : ‖t‖ ^ 2 < 4 := by
      rw [quadInt_normSq (le_of_lt hD.1)]
      have hlt16 : ((a : ℝ) ^ 2 - (D : ℝ) * (b : ℝ) ^ 2) < 16 := by exact_mod_cast hlt4
      linarith
    nlinarith [norm_nonneg t]
  have hno2 : NoOrderTwo Γ := fun x hx ↦
    eq_one_of_pow_eq_one htf (by norm_num : (2 : ℕ) ≠ 0) (by simpa [pow_two] using hx)
  have hnot0 : ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 := by
    intro h0
    have hall := (UPMech.SL2.sl2C_depthZero_iff_trace_ge_two Γ hno2).mp h0
    linarith [hall g hg_mem hg_ne1]
  exact ⟨Γ, htf,
    fun x hx ↦ (borelCongSubgroup_entries_and_trace hx).1,
    fun x hx ↦ (borelCongSubgroup_entries_and_trace hx).2,
    ⟨g, hg_mem, hg_ne1, hg_im, hg_norm⟩,
    hnot0⟩

/-- Realization helper for `D = -7`: preimage of the order-`5` Borel subgroup of
`SL(2, ZMod 11)`. -/
private lemma realize_neg7 :
    ∃ Γ : Subgroup UPMech.SL2C,
      IsMulTorsionFree Γ ∧
      (∀ g ∈ Γ, ∀ i j : Fin 2, IsQuadInt (-7) (g.1 i j)) ∧
      (∀ g ∈ Γ, IsQuadInt (-7) (Matrix.trace g.1)) ∧
      (∃ g ∈ Γ, g ≠ 1 ∧ (Matrix.trace g.1).im ≠ 0 ∧ ‖Matrix.trace g.1‖ < 2) ∧
      ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 := by
  have hD : IsQuadDisc (-7) := ⟨by norm_num, Or.inr ⟨-2, by norm_num⟩⟩
  have hp2 : IsUnit (2 : ZMod 11) := ⟨⟨2, 6, by decide, by decide⟩, rfl⟩
  have hrsq : (2 : ZMod 11) ^ 2 = ((-7 : ℤ) : ZMod 11) := by decide
  let u4 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
  let U : Subgroup (ZMod 11)ˣ := Subgroup.zpowers u4
  have hU_mem : ∀ u : (ZMod 11)ˣ, u ∈ U →
      u.1 = 1 ∨ u.1 = 4 ∨ u.1 = 5 ∨ u.1 = 9 ∨ u.1 = 3 := by
    intro u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hu5 : u4 ^ (5 : ℕ) = 1 := by decide
    have hpow : u4 ^ k = u4 ^ (k % 5) := by
      have hmod : 5 * (k / 5) + k % 5 = k := by omega
      calc
        u4 ^ k = u4 ^ (5 * (k / 5) + k % 5) := by rw [hmod]
        _ = (u4 ^ (5 : ℤ)) ^ (k / 5) * u4 ^ (k % 5) := by rw [zpow_add, zpow_mul]
        _ = 1 ^ (k / 5) * u4 ^ (k % 5) := by
          have : u4 ^ (5 : ℤ) = 1 := by simpa using hu5
          rw [this]
        _ = u4 ^ (k % 5) := by simp
    rw [hpow]
    have hlt : 0 ≤ k % 5 ∧ k % 5 < 5 := ⟨Int.emod_nonneg k (by norm_num),
      Int.emod_lt_of_pos k (by norm_num)⟩
    have hcases : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h] <;> decide
  let Γ := borelCongSubgroup (-7) hD 11 hp2 2 hrsq U
  have htf : IsMulTorsionFree Γ := by
    apply borelCongSubgroup_torsionFree
    intro u hu
    have h5 := hU_mem u hu
    have hinv : u.1 * (u⁻¹).1 = 1 := u.val_inv
    have hcheck : ∀ a b : ZMod 11, a * b = 1 →
        (a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 9 ∨ a = 3) →
        a + b ≠ -2 ∧ a + b ≠ -1 ∧ a + b ≠ 0 ∧ a + b ≠ 1 := by decide
    exact hcheck u.1 (u⁻¹).1 hinv h5
  set t : ℂ := quadInt (-7) 1 1
  let g : SL2C := ⟨!![4, 1; 4 * t - 17, t - 4], by simp [Matrix.det_fin_two]; ring⟩
  have ht_red : HasQuadRed (-7) 11 2 t 7 := ⟨1, 1, ⟨4, by norm_num⟩, rfl, by decide⟩
  have hg_mem : g ∈ Γ := by
    refine ⟨⟨u4, Subgroup.mem_zpowers u4⟩, ?_, ⟨1, ?_⟩, ?_, ?_⟩
    · simpa [g, u4] using hasQuadRed_int (-7) 11 2 4
    · simpa [g] using hasQuadRed_int (-7) 11 2 1
    · have h4t := (hasQuadRed_int (-7) 11 2 4).mul hD hp2 hrsq ht_red
      have hsub := h4t.sub (hasQuadRed_int (-7) 11 2 17)
      have hz : ((4 : ℤ) : ZMod 11) * 7 - ((17 : ℤ) : ZMod 11) = 0 := by decide
      rw [hz] at hsub
      simpa [g] using hsub
    · have hsub := ht_red.sub (hasQuadRed_int (-7) 11 2 4)
      have hz : (7 : ZMod 11) - ((4 : ℤ) : ZMod 11) =
          ((u4⁻¹ : (ZMod 11)ˣ) : ZMod 11) := by decide
      rw [hz] at hsub
      simpa [g] using hsub
  have hg_tr : Matrix.trace g.1 = t := by
    rw [UPMech.SL2.sl2_trace]; simp [g]
  have hg_im : (Matrix.trace g.1).im ≠ 0 := by
    rw [hg_tr]; exact (quadInt_im_ne_zero_iff (by norm_num) 1 1).mpr (by norm_num)
  have hg_ne1 : g ≠ 1 := by
    intro h1
    have htr1 : Matrix.trace g.1 = 2 := by rw [h1, UPMech.SL2.sl2_trace]; norm_num
    apply hg_im; rw [htr1]; simp
  have hg_norm : ‖Matrix.trace g.1‖ < 2 := by
    rw [hg_tr]
    have hsq : ‖t‖ ^ 2 = 2 := by rw [quadInt_normSq (by norm_num)]; norm_num
    nlinarith [norm_nonneg t]
  have hno2 : NoOrderTwo Γ := fun x hx ↦
    eq_one_of_pow_eq_one htf (by norm_num : (2 : ℕ) ≠ 0) (by simpa [pow_two] using hx)
  have hnot0 : ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 := by
    intro h0
    have hall := (UPMech.SL2.sl2C_depthZero_iff_trace_ge_two Γ hno2).mp h0
    linarith [hall g hg_mem hg_ne1]
  exact ⟨Γ, htf,
    fun x hx ↦ (borelCongSubgroup_entries_and_trace hx).1,
    fun x hx ↦ (borelCongSubgroup_entries_and_trace hx).2,
    ⟨g, hg_mem, hg_ne1, hg_im, hg_norm⟩,
    hnot0⟩

/-- For every `D ∈ exceptionalDiscs`, there exists a torsion-free subgroup `Γ ≤ SL(2, ℂ)`
whose matrix entries and traces all satisfy `IsQuadInt D`, containing a nontrivial element
with non-real trace of norm strictly less than `2`, so `UPMech.sl2Pairing Γ` is not
depth-`0` peak-free. -/
theorem exceptional_sl2C_trace_realizability (D : ℤ) (hD : D ∈ exceptionalDiscs) :
    ∃ Γ : Subgroup UPMech.SL2C,
      IsMulTorsionFree Γ ∧
      (∀ g ∈ Γ, ∀ i j : Fin 2, IsQuadInt D (g.1 i j)) ∧
      (∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) ∧
      (∃ g ∈ Γ, g ≠ 1 ∧ (Matrix.trace g.1).im ≠ 0 ∧ ‖Matrix.trace g.1‖ < 2) ∧
      ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 := by
  simp only [exceptionalDiscs, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl
  · exact realize_gamma1 ⟨by norm_num, Or.inr ⟨-1, by norm_num⟩⟩ 7
      ⟨⟨2, 4, by decide, by decide⟩, rfl⟩ 5 (by decide) (by decide)
      (-1) 1 ⟨1, by norm_num⟩ (by norm_num) (by norm_num) (by decide)
  · exact realize_gamma1 ⟨by norm_num, Or.inl ⟨-1, by norm_num⟩⟩ 5
      ⟨⟨2, 3, by decide, by decide⟩, rfl⟩ 4 (by decide) (by decide)
      0 1 ⟨2, by norm_num⟩ (by norm_num) (by norm_num) (by decide)
  · exact realize_neg7
  · exact realize_gamma1 ⟨by norm_num, Or.inl ⟨-2, by norm_num⟩⟩ 11
      ⟨⟨2, 6, by decide, by decide⟩, rfl⟩ 6 (by decide) (by decide)
      (-2) 1 ⟨3, by norm_num⟩ (by norm_num) (by norm_num) (by decide)
  · exact realize_gamma1 ⟨by norm_num, Or.inr ⟨-3, by norm_num⟩⟩ 5
      ⟨⟨2, 3, by decide, by decide⟩, rfl⟩ 3 (by decide) (by decide)
      1 1 ⟨6, by norm_num⟩ (by norm_num) (by norm_num) (by decide)

/-! ### Part 2: Non-diffuse sharpness for `D = -3` and `D = -7` -/

private lemma five_eval_eq_quadInt_neg3 (u v : ℤ) :
    Five.eval M036.Rep.t (u, v) = quadInt (-3) (2 * u + v) v := by
  apply Complex.ext
  · simp [Five.eval, M036.Rep.t, quadInt_re]; ring
  · simp [Five.eval, M036.Rep.t, quadInt_im]; ring

private lemma m036SL2_trace_eq (x : Witness.M44.GroupOfFilling) :
    Matrix.trace (UPMech.m036SL2 x).1 = Boundary.tr (M036.Rep.ρ x) := by
  rw [UPMech.SL2.sl2_trace]
  rfl

private lemma m036Subgroup_trace_quadInt (g : SL2C) (hg : g ∈ UPMech.m036Subgroup) :
    IsQuadInt (-3) (Matrix.trace g.1) := by
  rcases hg with ⟨x, rfl⟩
  obtain ⟨w, rfl⟩ := Five.represented x
  have htr : Matrix.trace (UPMech.m036SL2 (Proof.val Witness.M44.r Witness.M44.s w)).1 =
      Five.eval M036.Rep.t (Five.tr (Five.coeff w)) := by
    rw [m036SL2_trace_eq]
    exact M036.Rep.ρ_trace w
  rcases hpair : Five.tr (Five.coeff w) with ⟨u, v⟩
  rw [htr, hpair, five_eval_eq_quadInt_neg3]
  exact ⟨2 * u + v, v, ⟨u + 2 * v, by ring⟩, rfl⟩

private lemma m036Subgroup_torsionFree : IsMulTorsionFree UPMech.m036Subgroup := by
  apply isMulTorsionFree_of_pow_ne_one
  intro g hg n hn hpow
  have hg1 : g.1 ≠ 1 := fun h ↦ hg (Subtype.ext h)
  have hpow1 : g.1 ^ n = 1 := congrArg Subtype.val hpow
  have hcases := sl2C_torsion_trace_mem (by norm_num : (-3 : ℤ) < 0) hn hg1 hpow1
    (m036Subgroup_trace_quadInt g.1 g.2)
  rcases g.2 with ⟨x, hx⟩
  obtain ⟨w, rfl⟩ := Five.represented x
  have htr : Matrix.trace g.1.1 = Five.eval M036.Rep.t (Five.tr (Five.coeff w)) := by
    rw [← hx, m036SL2_trace_eq]
    exact M036.Rep.ρ_trace w
  rcases hpair : Five.tr (Five.coeff w) with ⟨u, v⟩
  rw [htr, hpair] at hcases
  have hinv := congrArg Prod.fst (Nine.invariant w)
  simp only [Nine.data, Nine.need, hpair] at hinv
  have hno3 := M036.Dirichlet.noThird w
  rw [hpair] at hno3
  rcases hcases with hm2 | hm1 | h0 | h1
  · have h : Five.eval M036.Rep.t (u, v) = Five.eval M036.Rep.t (-2, 0) := by
      rw [hm2]; simp [Five.eval]
    obtain ⟨rfl, rfl⟩ := M036.Rep.eval_t_inj h
    exact absurd hinv (by decide)
  · have h : Five.eval M036.Rep.t (u, v) = Five.eval M036.Rep.t (-1, 0) := by
      rw [hm1]; simp [Five.eval]
    obtain ⟨rfl, rfl⟩ := M036.Rep.eval_t_inj h
    exact hno3 rfl
  · have h : Five.eval M036.Rep.t (u, v) = Five.eval M036.Rep.t (0, 0) := by
      rw [h0]; simp [Five.eval]
    obtain ⟨rfl, rfl⟩ := M036.Rep.eval_t_inj h
    exact absurd hinv (by decide)
  · have h : Five.eval M036.Rep.t (u, v) = Five.eval M036.Rep.t (1, 0) := by
      rw [h1]; simp [Five.eval]
    obtain ⟨rfl, rfl⟩ := M036.Rep.eval_t_inj h
    exact absurd hinv (by decide)

private lemma m036Subgroup_not_diffuse : ¬ Collision.Diffuse UPMech.m036Subgroup := by
  intro hdiff
  have : Collision.Diffuse UPMech.m036SL2.range := hdiff
  have hinj : Function.Injective UPMech.m036SL2.rangeRestrict := by
    intro x y hxy
    apply M036.Faithful.ρ_inj
    have hval : (UPMech.m036SL2 x).1 = (UPMech.m036SL2 y).1 :=
      congrArg (fun m : UPMech.m036Subgroup ↦ m.1.1) hxy
    have ha : (M036.Rep.ρ x).a = (M036.Rep.ρ y).a :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hval
    have hb : (M036.Rep.ρ x).b = (M036.Rep.ρ y).b :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hval
    have hc : (M036.Rep.ρ x).c = (M036.Rep.ρ y).c :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hval
    have hd : (M036.Rep.ρ x).d = (M036.Rep.ρ y).d :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hval
    exact Character.same ha hb hc hd
  have hdiffG : Collision.Diffuse Witness.M44.GroupOfFilling :=
    Collision.Diffuse.of_injective UPMech.m036SL2.rangeRestrict hinj
  apply Witness.M44.result.1
  intro S ⟨hne, hrav⟩
  obtain ⟨a, ha, hex⟩ := hdiffG.exists_isExtremal hne
  obtain ⟨g, hg, hga, hgia⟩ := hrav a ha
  rcases hex g hg with h1 | h2
  · exact h1 hga
  · exact h2 hgia

private lemma zwToC_eq_quadInt_neg7 (x : Depth1.ZW) :
    Depth1.zwToC x = quadInt (-7) (2 * x.u + x.v) x.v := by
  apply Complex.ext
  · simp [Depth1.zwToC, Depth1.wC, quadInt_re]; ring
  · simp [Depth1.zwToC, Depth1.wC, quadInt_im]; ring

private lemma q7Group_trace_quadInt (g : SL2C) (hg : g ∈ Depth1.q7Group) :
    IsQuadInt (-7) (Matrix.trace g.1) := by
  rcases hg with ⟨x, _, _, hx⟩
  rw [← hx, Depth1.r0ToMat_trace, zwToC_eq_quadInt_neg7]
  exact ⟨2 * (Depth1.r0Tr x).u + (Depth1.r0Tr x).v, (Depth1.r0Tr x).v,
    ⟨(Depth1.r0Tr x).u + 4 * (Depth1.r0Tr x).v, by ring⟩, rfl⟩

/-- For each `D ∈ {-3, -7}`, there exists a torsion-free subgroup `Γ ≤ SL(2, ℂ)` whose traces
all satisfy `IsQuadInt D` and which is not diffuse. -/
theorem exceptional_nonDiffuse_neg3_and_neg7 (D : ℤ) (hD : D = -3 ∨ D = -7) :
    ∃ Γ : Subgroup UPMech.SL2C,
      IsMulTorsionFree Γ ∧
      (∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) ∧
      ¬ Collision.Diffuse Γ := by
  rcases hD with rfl | rfl
  · exact ⟨UPMech.m036Subgroup, m036Subgroup_torsionFree,
      m036Subgroup_trace_quadInt, m036Subgroup_not_diffuse⟩
  · exact ⟨Depth1.q7Group, Depth1.TraceGap.q7Group_trace_gap.1,
      q7Group_trace_quadInt, Depth1.Ravel.q7Group_not_diffuse.2⟩

end KRDiffuse.Sharpness
