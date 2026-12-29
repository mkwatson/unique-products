/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement

import Order.Hyperbolic3.Q7.Proved
import Order.Depth.UPLaw.M159Witness
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Order.Depth.UPLaw.TraceRavel
import Order.Hyperbolic3.PeakFree.Barriers
import Order.Hyperbolic3.PeakFree.Proved

/-!
# Sharpness barriers around the imaginary quadratic no-2-step-ravel law

This module proves **Theorem 8**
(`UPLaw.Barriers.quadInt_sharpness_barriers_degree4_and_torsion`):

1. **Order-3 torsion at `D = -3`**: the order-3 cyclic subgroup `⟨!![0, -1; 1, -1]⟩ ≤ SL(2, ℂ)`
   has all traces in `𝒪_{-3}` (`{-1, 2}`) and contains a 3-element 2-step ravel.
2. **Degree-4 arithmetic failure on `IUPLaw.M159MatGroup` (`m159(2, 3)`)**: `m159GenA` in
   `M159MatGroup` satisfies `‖tr g‖ = 1 < 2` and `‖tr(g²)‖ = √3 < 2`, forcing failure of `SL(2, ℂ)`
   depth-1 peak-freeness and `UniqueProds`.
3. **Converse barrier on `UPMech.PromislowG`**: `UPMech.PromislowG` is torsion-free and contains
   no 2-step ravel (via the Euclidean parallelogram law on `g ^ 2 ∈ ℤ³` in `UPMech.Barriers.Aff3`),
   yet fails `UniqueProds`.
-/

@[expose] public section

namespace UPLaw.Barriers

open Complex Matrix Finset UPMech UPMech.Barriers DepthInv IUPLaw KRDiffuse UPLaw

/-! ### Part 1: Order-3 torsion subgroup at `D = -3` with a 3-element 2-step ravel -/

private def ord3Mat : SL2C :=
  ⟨!![(0 : ℂ), -1; 1, -1], by
    rw [Matrix.det_fin_two]
    simp⟩

private lemma ord3Mat_sq :
    (ord3Mat ^ 2).1 = !![(-1 : ℂ), 1; -1, 0] := by
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ord3Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ord3Mat_cube : ord3Mat ^ 3 = 1 := by
  apply Subtype.ext
  rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ord3Mat_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ord3Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ord3Mat_zpow_cases (k : ℤ) :
    ord3Mat ^ k = 1 ∨ ord3Mat ^ k = ord3Mat ∨ ord3Mat ^ k = ord3Mat ^ 2 := by
  have hdiv : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  have hpow : ord3Mat ^ k = ord3Mat ^ (k % 3) := by
    conv_lhs => rw [hdiv]
    rw [zpow_add, zpow_mul, show ord3Mat ^ (3 : ℤ) = 1 from ord3Mat_cube, one_zpow, one_mul]
  rw [hpow]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h <;> rw [h]
  · left; simp
  · right; left; simp
  · right; right; rfl

private lemma isQuadInt_neg3_of_int (n : ℤ) : IsQuadInt (-3) (n : ℂ) := by
  refine ⟨2 * n, 0, ⟨n, by ring⟩, ?_⟩
  apply Complex.ext <;> simp [KRDiffuse.quadInt]

private lemma torsion_neg3_twoStepRavel :
    ∃ (Γ : Subgroup UPMech.SL2C),
      (∀ g : Γ, IsQuadInt (-3) (Matrix.trace g.1.1)) ∧
      ∃ A : Finset Γ, A.card = 3 ∧ DepthInv.IsStepRavel 2 A := by
  classical
  let Γ : Subgroup SL2C := Subgroup.zpowers ord3Mat
  have htr : ∀ g : Γ, IsQuadInt (-3) (Matrix.trace g.1.1) := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    rw [← hk]
    rcases ord3Mat_zpow_cases k with h | h | h <;> rw [h]
    · have ht : Matrix.trace (1 : SL2C).1 = ((2 : ℤ) : ℂ) := by
        simp [Matrix.trace, Matrix.diag]
      rw [ht]; exact isQuadInt_neg3_of_int 2
    · have ht : Matrix.trace ord3Mat.1 = ((-1 : ℤ) : ℂ) := by
        simp [ord3Mat, Matrix.trace, Matrix.diag]
      rw [ht]; exact isQuadInt_neg3_of_int (-1)
    · have ht : Matrix.trace (ord3Mat ^ 2).1 = ((-1 : ℤ) : ℂ) := by
        rw [ord3Mat_sq]; simp [Matrix.trace, Matrix.diag]
      rw [ht]; exact isQuadInt_neg3_of_int (-1)
  let e0 : Γ := 1
  let e1 : Γ := ⟨ord3Mat, Subgroup.mem_zpowers ord3Mat⟩
  let e2 : Γ := ⟨ord3Mat ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers ord3Mat) 2⟩
  have h01 : e0 ≠ e1 := fun h ↦ by
    have := congrArg (fun x : Γ ↦ x.1.1 0 0) h
    simp [e0, e1, ord3Mat] at this
  have h02 : e0 ≠ e2 := fun h ↦ by
    have := congrArg (fun x : Γ ↦ x.1.1 0 0) h
    change (1 : SL2C).1 0 0 = (ord3Mat ^ 2).1 0 0 at this
    rw [ord3Mat_sq] at this
    norm_num at this
  have h12 : e1 ≠ e2 := fun h ↦ by
    have := congrArg (fun x : Γ ↦ x.1.1 0 0) h
    change ord3Mat.1 0 0 = (ord3Mat ^ 2).1 0 0 at this
    rw [ord3Mat_sq] at this
    simp [ord3Mat] at this
  let A : Finset Γ := {e0, e1, e2}
  have hcard : A.card = 3 := by
    simp [A, h01, h02, h12]
  have hall : ∀ x : Γ, x ∈ A := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
    rcases ord3Mat_zpow_cases k with h | h | h
    · have hx : x = e0 := Subtype.ext (hk.symm.trans h)
      simp [A, hx]
    · have hx : x = e1 := Subtype.ext (hk.symm.trans h)
      simp [A, hx]
    · have hx : x = e2 := Subtype.ext (hk.symm.trans h)
      simp [A, hx]
  refine ⟨Γ, htr, A, hcard, ⟨e0, by simp [A]⟩, fun a _ ↦ ?_⟩
  exact ⟨e1, h01.symm, fun j _ ↦ hall (e1 ^ j * a)⟩

/-! ### Part 2: Degree-4 `IUPLaw.M159MatGroup` sharpness witness -/

private lemma m159_degree4_barrier :
    (∃ g : IUPLaw.M159MatGroup, g ≠ 1 ∧
      ‖Matrix.trace g.1.1‖ = 1 ∧ ‖Matrix.trace (g ^ 2).1.1‖ = Real.sqrt 3 ∧
      ‖Matrix.trace g.1.1‖ < 2 ∧ ‖Matrix.trace (g ^ 2).1.1‖ < 2) ∧
    ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing IUPLaw.M159MatGroup) 1 ∧
    ¬ UniqueProds IUPLaw.M159MatGroup := by
  have hg_mem : m159GenA ∈ M159MatGroup := by
    refine ⟨PresentedGroup.of (0 : Fin 2), ?_⟩
    change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) = m159GenA
    rw [PresentedGroup.toGroup.of]
    rfl
  let g : M159MatGroup := ⟨m159GenA, hg_mem⟩
  have hg_ne_sl2 : m159GenA ≠ 1 := fun h ↦ by
    have := congrArg (fun X : SL2C ↦ X.1 0 0) h
    simp [m159GenA] at this
  have hg_ne : g ≠ 1 := fun h ↦ hg_ne_sl2 (congrArg Subtype.val h)
  have htr1_eq : Matrix.trace g.1.1 = zeta12C := by
    change Matrix.trace m159GenA.1 = zeta12C
    simp [m159GenA, zz12ToC, ZZ12.trA, Matrix.trace, Matrix.diag]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htr1_norm : ‖Matrix.trace g.1.1‖ = 1 := by
    rw [htr1_eq]
    have hsq : ‖zeta12C‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [zeta12C]
      nlinarith
    nlinarith [norm_nonneg zeta12C]
  have htr2_eq : Matrix.trace (g ^ 2).1.1 = zeta12C ^ 2 - 2 := by
    change Matrix.trace (m159GenA ^ 2).1 = zeta12C ^ 2 - 2
    rw [UPLaw.TraceRavel.sl2_trace_sq, htr1_eq]
  have htr2_norm : ‖Matrix.trace (g ^ 2).1.1‖ = Real.sqrt 3 := by
    rw [htr2_eq]
    have hsq : ‖zeta12C ^ 2 - 2‖ ^ 2 = 3 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sq, zeta12C, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    nlinarith [norm_nonneg (zeta12C ^ 2 - 2), Real.sqrt_nonneg 3]
  have htr1_lt : ‖Matrix.trace g.1.1‖ < 2 := by linarith
  have htr2_lt : ‖Matrix.trace (g ^ 2).1.1‖ < 2 := by
    rw [htr2_norm]
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [h3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hnotD1 : ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing M159MatGroup) 1 := by
    apply Depth1.Proved.not_depthOne_of_trace_sq_lt_two M159MatGroup hg_mem hg_ne_sl2 htr1_lt
    right
    rw [← UPLaw.TraceRavel.sl2_trace_sq m159GenA]
    exact htr2_lt
  exact ⟨⟨g, hg_ne, htr1_norm, htr2_norm, htr1_lt, htr2_lt⟩, hnotD1,
    IUPLaw.M159NonUP.m159MatGroup_not_uniqueProds⟩

/-! ### Part 3: `UPMech.PromislowG` has no 2-step ravel yet fails `UniqueProds` -/

private def affNormSq (h : Aff3) : ℤ := h.x ^ 2 + h.y ^ 2 + h.z ^ 2

private lemma promislow_no_twoStepRavel (A : Finset UPMech.PromislowG) :
    ¬ DepthInv.IsStepRavel 2 A := by
  rintro ⟨hAne, hstep⟩
  have htf : IsMulTorsionFree UPMech.PromislowG :=
    UPMech.Proved.promislow_indexTwo_leftOrderable_not_uniqueProds.1
  obtain ⟨a, haA, hmax⟩ :=
    Finset.exists_max_image A (fun x ↦ affNormSq (promislowToAff x)) hAne
  obtain ⟨g, hgne, hpow⟩ := hstep a haA
  have hg2_mem : g ^ 2 * a ∈ A := by
    have h := hpow 2 (by decide)
    simpa using h
  have hgm2_mem : (g ^ 2)⁻¹ * a ∈ A := by
    have h := hpow (-2) (by decide)
    simpa [zpow_neg] using h
  set p : Aff3 := promislowToAff (g ^ 2)
  set q : Aff3 := promislowToAff a
  have hp_s : p.s = 0 := by
    dsimp only [p]
    rw [pow_two, map_mul, Aff3.mul_s]
    have hxor : ∀ s : Fin 4, Aff3.xor4 s s = 0 := by decide
    exact hxor _
  have hp_ne : p ≠ 1 := by
    intro h1
    have hg2_eq : g ^ 2 = 1 ^ 2 := by
      rw [one_pow]
      exact promislowToAff_injective (h1.trans (map_one promislowToAff).symm)
    exact hgne (htf.eq_of_pow_eq_pow_of_commute (by decide) (Commute.one_right g) hg2_eq)
  have hp_pos : 0 < affNormSq p := by
    by_contra hle
    push Not at hle
    unfold affNormSq at hle
    have hx : p.x = 0 := by nlinarith [sq_nonneg p.x, sq_nonneg p.y, sq_nonneg p.z]
    have hy : p.y = 0 := by nlinarith [sq_nonneg p.x, sq_nonneg p.y, sq_nonneg p.z]
    have hz : p.z = 0 := by nlinarith [sq_nonneg p.x, sq_nonneg p.y, sq_nonneg p.z]
    exact hp_ne (Aff3.ext hp_s hx hy hz)
  have hle1 : affNormSq (p * q) ≤ affNormSq q := by
    have := hmax (g ^ 2 * a) hg2_mem
    rwa [map_mul] at this
  have hle2 : affNormSq (p⁻¹ * q) ≤ affNormSq q := by
    have := hmax ((g ^ 2)⁻¹ * a) hgm2_mem
    rwa [map_mul, map_inv] at this
  have hpar : affNormSq (p * q) + affNormSq (p⁻¹ * q) = 2 * affNormSq q + 2 * affNormSq p := by
    simp only [affNormSq, Aff3.mul_x, Aff3.mul_y, Aff3.mul_z,
      Aff3.inv_x, Aff3.inv_y, Aff3.inv_z, Aff3.inv_s, hp_s, Aff3.sx, Aff3.sy, Aff3.sz]
    ring
  omega

/-- **Theorem 8 (Sharpness barriers around Theorem 7: torsion, degree-4 `m159(2, 3)`, and
non-UP no-2-step-ravel on `PromislowG`)**. -/
theorem quadInt_sharpness_barriers_degree4_and_torsion :
    (∃ (Γ : Subgroup UPMech.SL2C),
      (∀ g : Γ, IsQuadInt (-3) (Matrix.trace g.1.1)) ∧
      ∃ A : Finset Γ, A.card = 3 ∧ DepthInv.IsStepRavel 2 A) ∧
    ((∃ g : IUPLaw.M159MatGroup, g ≠ 1 ∧
        ‖Matrix.trace g.1.1‖ = 1 ∧ ‖Matrix.trace (g ^ 2).1.1‖ = Real.sqrt 3 ∧
        ‖Matrix.trace g.1.1‖ < 2 ∧ ‖Matrix.trace (g ^ 2).1.1‖ < 2) ∧
      ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing IUPLaw.M159MatGroup) 1 ∧
      ¬ UniqueProds IUPLaw.M159MatGroup) ∧
    (IsMulTorsionFree UPMech.PromislowG ∧
      (∀ A : Finset UPMech.PromislowG, ¬ DepthInv.IsStepRavel 2 A) ∧
      ¬ UniqueProds UPMech.PromislowG) :=
  ⟨torsion_neg3_twoStepRavel, m159_degree4_barrier,
    UPMech.Proved.promislow_indexTwo_leftOrderable_not_uniqueProds.1,
    promislow_no_twoStepRavel,
    UPMech.Proved.promislow_indexTwo_leftOrderable_not_uniqueProds.2.2.2.2.2⟩

end UPLaw.Barriers
