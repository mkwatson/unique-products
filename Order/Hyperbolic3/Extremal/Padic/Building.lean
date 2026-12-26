/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Basic
public import Order.Hyperbolic3.Extremal.Padic.Dichotomy
public import Order.Hyperbolic3.Extremal.Padic.DivisionAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Bruhat–Tits building Cartan projection and universal Bowditch bisector failure (`n ≥ 3`)

This file proves the Bruhat–Tits building Cartan-projection and bisector-failure theorems:

* `SL_n(𝒪_K)`-bi-invariance of `exteriorMaxNorm`, `cartanProj`, `btEuclideanDist`, and `btCombDist`.
* Trace-zero property `cartanProj_sum_eq_zero_proved` and span identity
  `btCombDist_eq_cartan_span_proved`.
* Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for every
  `S_n`-invariant positively homogeneous Finsler functional differentiable and positive at `ω₁^∨`
  (`btFinsler_bowditch_failure_proved`), for the `CAT(0)` Euclidean metric
  (`btEuclidean_bowditch_failure_proved`), and for the non-differentiable combinatorial building
  metric (`btComb_bowditch_failure_proved`), together with the odd-prime-degree division algebra
  corollary (`divisionAlgebra_bt_bowditch_failure_proved`).
-/

@[expose] public section

namespace PadicMu

open Matrix Filter Topology
open scoped TensorProduct

section ExteriorNorm

variable {n : ℕ} {K : Type*} [NormedField K]

lemma exteriorMaxNorm_nonneg (r : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    0 ≤ exteriorMaxNorm r M :=
  NNReal.coe_nonneg _

lemma norm_submatrix_det_le_exteriorMaxNorm (r : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (I J : Fin r → Fin n) :
    ‖(M.submatrix I J).det‖ ≤ exteriorMaxNorm r M := by
  unfold exteriorMaxNorm
  exact_mod_cast Finset.le_sup
    (f := fun p : (Fin r → Fin n) × (Fin r → Fin n) ↦ ‖(M.submatrix p.1 p.2).det‖₊)
    (Finset.mem_univ (I, J))

lemma exteriorMaxNorm_le_iff {r : ℕ} {M : Matrix (Fin n) (Fin n) K} {c : ℝ} (hc : 0 ≤ c) :
    exteriorMaxNorm r M ≤ c ↔ ∀ I J : Fin r → Fin n, ‖(M.submatrix I J).det‖ ≤ c := by
  constructor
  · intro h I J
    exact (norm_submatrix_det_le_exteriorMaxNorm r M I J).trans h
  · intro h
    unfold exteriorMaxNorm
    lift c to NNReal using hc
    exact_mod_cast Finset.sup_le fun p _ ↦ by exact_mod_cast h p.1 p.2

lemma exteriorMaxNorm_zero (M : Matrix (Fin n) (Fin n) K) :
    exteriorMaxNorm 0 M = 1 := by
  apply le_antisymm
  · rw [exteriorMaxNorm_le_iff zero_le_one]
    intro I J
    simp
  · have h := norm_submatrix_det_le_exteriorMaxNorm 0 M Fin.elim0 Fin.elim0
    simpa using h

lemma exteriorMaxNorm_one (M : Matrix (Fin n) (Fin n) K) :
    exteriorMaxNorm 1 M = maxNorm M := by
  apply le_antisymm
  · rw [exteriorMaxNorm_le_iff (maxNorm_nonneg M)]
    intro I J
    rw [Matrix.det_fin_one]
    exact norm_entry_le_maxNorm M (I 0) (J 0)
  · rw [maxNorm_le_iff (exteriorMaxNorm_nonneg 1 M)]
    intro i j
    have h := norm_submatrix_det_le_exteriorMaxNorm 1 M (fun _ ↦ i) (fun _ ↦ j)
    simpa [Matrix.det_fin_one] using h

lemma exteriorMaxNorm_transpose (r : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    exteriorMaxNorm r Mᵀ = exteriorMaxNorm r M := by
  apply le_antisymm
  · rw [exteriorMaxNorm_le_iff (exteriorMaxNorm_nonneg r M)]
    intro I J
    have hsub : (Mᵀ.submatrix I J) = (M.submatrix J I)ᵀ := rfl
    rw [hsub, Matrix.det_transpose]
    exact norm_submatrix_det_le_exteriorMaxNorm r M J I
  · rw [exteriorMaxNorm_le_iff (exteriorMaxNorm_nonneg r Mᵀ)]
    intro I J
    have hsub : (M.submatrix I J)ᵀ = Mᵀ.submatrix J I := rfl
    rw [← Matrix.det_transpose, hsub]
    exact norm_submatrix_det_le_exteriorMaxNorm r Mᵀ J I

/-- Permuting rows and columns of a square matrix preserves the norm of its determinant. -/
lemma norm_det_submatrix_perm {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (σ τ : Equiv.Perm (Fin r)) :
    ‖(M.submatrix σ τ).det‖ = ‖M.det‖ := by
  have hs : ∀ π : Equiv.Perm (Fin r), ‖((Equiv.Perm.sign π : ℤ) : K)‖ = 1 := fun π ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have h1 : (M.submatrix σ τ).det = ((M.submatrix σ id).submatrix id τ).det := rfl
  rw [h1, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Matrix.det_permute]
  simp only [norm_mul, hs, one_mul]

/-- Row-expansion formula for the determinant of a rectangular product `X * Y` (`r × n` times
`n × r`). -/
lemma det_mul_rect {r : ℕ} (X : Matrix (Fin r) (Fin n) K) (Y : Matrix (Fin n) (Fin r) K) :
    (X * Y).det = ∑ f : Fin r → Fin n, (∏ i : Fin r, X i (f i)) * (Y.submatrix f id).det := by
  rw [← Matrix.det_transpose (X * Y), Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin r),
      Equiv.Perm.sign σ • ∏ i : Fin r, (X * Y)ᵀ (σ i) i =
      ∑ f : Fin r → Fin n,
        (∏ i : Fin r, X i (f i)) *
          (Equiv.Perm.sign σ • ∏ i : Fin r, Y (f i) (σ i)) := by
    intro σ
    simp_rw [Matrix.transpose_apply, Matrix.mul_apply]
    rw [Fintype.prod_sum, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Matrix.det_transpose (Y.submatrix f id), Matrix.det_apply]
  rfl

/-- For any `g ∈ SL_n(K)`, `exteriorMaxNorm n g = 1`. -/
lemma exteriorMaxNorm_n_of_sl (g : Matrix.SpecialLinearGroup (Fin n) K) :
    exteriorMaxNorm n (g : Matrix (Fin n) (Fin n) K) = 1 := by
  apply le_antisymm
  · rw [exteriorMaxNorm_le_iff zero_le_one]
    intro I J
    by_cases hI : Function.Injective I
    · by_cases hJ : Function.Injective J
      · let eI : Equiv.Perm (Fin n) := Equiv.ofBijective I (Finite.injective_iff_bijective.mp hI)
        let eJ : Equiv.Perm (Fin n) := Equiv.ofBijective J (Finite.injective_iff_bijective.mp hJ)
        have hsub : (g : Matrix (Fin n) (Fin n) K).submatrix I J =
            (g : Matrix (Fin n) (Fin n) K).submatrix eI eJ := rfl
        rw [hsub, norm_det_submatrix_perm, g.prop, norm_one]
      · rw [Function.Injective] at hJ
        push Not at hJ
        obtain ⟨a, b, hab, hne⟩ := hJ
        have hcol : ((g : Matrix (Fin n) (Fin n) K).submatrix I J).det = 0 := by
          rw [← Matrix.det_transpose]
          exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
        simp [hcol]
    · rw [Function.Injective] at hI
      push Not at hI
      obtain ⟨a, b, hab, hne⟩ := hI
      have hrow : ((g : Matrix (Fin n) (Fin n) K).submatrix I J).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
      simp [hrow]
  · have h := norm_submatrix_det_le_exteriorMaxNorm n (g : Matrix (Fin n) (Fin n) K) id id
    simpa [g.prop] using h

/-- In dimension `m + 1`, the `m × m` minor norm of `g ∈ SL_{m+1}(K)` equals `maxNorm g⁻¹`. -/
lemma exteriorMaxNorm_succ_eq_maxNorm_inv {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
    exteriorMaxNorm m (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      maxNorm ((g⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
  have hinv_entry : ∀ i j : Fin (m + 1),
      ‖((g⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) K) j i‖ =
      ‖((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix i.succAbove j.succAbove).det‖ := by
    intro i j
    change ‖Matrix.adjugate (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) j i‖ = _
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i]
    have hsum : ∑ k : Fin (m + 1), (-1 : K) ^ (i.val + k.val) *
        Matrix.updateRow (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i (Pi.single j 1) i k *
        ((Matrix.updateRow (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i
          (Pi.single j 1)).submatrix i.succAbove k.succAbove).det =
        (-1 : K) ^ (i.val + j.val) *
          ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix i.succAbove j.succAbove).det := by
      rw [Finset.sum_eq_single j]
      · have hsub : (Matrix.updateRow (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i
            (Pi.single j 1)).submatrix i.succAbove j.succAbove =
            (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix i.succAbove j.succAbove := by
          ext a b
          simp [Fin.succAbove_ne i a]
        rw [hsub, Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      · intro k _ hkj
        rw [Matrix.updateRow_self, Pi.single_eq_of_ne hkj, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hsum, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hex_perm : ∀ (f : Fin m → Fin (m + 1)), Function.Injective f →
      ∃ (i₀ : Fin (m + 1)) (σ : Equiv.Perm (Fin m)), f = i₀.succAbove ∘ σ := by
    intro f hf
    have hnot_surj : ¬ Function.Surjective f := by
      intro hsurj
      have hcard := Fintype.card_le_of_surjective f hsurj
      simp at hcard
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨i₀, hi₀⟩ := hnot_surj
    have hmem : ∀ t : Fin m, f t ∈ Set.range i₀.succAbove := fun t ↦ by
      rw [Fin.range_succAbove]
      exact fun h ↦ hi₀ t h
    let σfun : Fin m → Fin m := fun t ↦ Classical.choose (hmem t)
    have hσ_eq : ∀ t : Fin m, i₀.succAbove (σfun t) = f t := fun t ↦
      Classical.choose_spec (hmem t)
    have hσ_inj : Function.Injective σfun := by
      intro a b hab
      apply hf
      rw [← hσ_eq a, ← hσ_eq b, hab]
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨i₀, σ, ?_⟩
    funext t
    exact (hσ_eq t).symm
  apply le_antisymm
  · rw [exteriorMaxNorm_le_iff (maxNorm_nonneg _)]
    intro I J
    by_cases hI : Function.Injective I
    · by_cases hJ : Function.Injective J
      · obtain ⟨i₀, σ, rfl⟩ := hex_perm I hI
        obtain ⟨j₀, τ, rfl⟩ := hex_perm J hJ
        have hsub : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix
              (i₀.succAbove ∘ σ) (j₀.succAbove ∘ τ) =
            ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix
              i₀.succAbove j₀.succAbove).submatrix σ τ := rfl
        rw [hsub, norm_det_submatrix_perm, ← hinv_entry i₀ j₀]
        exact norm_entry_le_maxNorm _ j₀ i₀
      · rw [Function.Injective] at hJ
        push Not at hJ
        obtain ⟨a, b, hab, hne⟩ := hJ
        have hcol : ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix I J).det = 0 := by
          rw [← Matrix.det_transpose]
          exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
        rw [hcol, norm_zero]
        exact maxNorm_nonneg _
    · rw [Function.Injective] at hI
      push Not at hI
      obtain ⟨a, b, hab, hne⟩ := hI
      have hrow : ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix I J).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
      rw [hrow, norm_zero]
      exact maxNorm_nonneg _
  · rw [maxNorm_le_iff (exteriorMaxNorm_nonneg m _)]
    intro j i
    rw [hinv_entry i j]
    exact norm_submatrix_det_le_exteriorMaxNorm m _ i.succAbove j.succAbove

/-- For `1 ≤ n` and `g ∈ SL_n(K)`, `exteriorMaxNorm (n - 1) g = maxNorm g⁻¹`. -/
lemma exteriorMaxNorm_sub_one_of_sl (hn : 1 ≤ n) (g : Matrix.SpecialLinearGroup (Fin n) K) :
    exteriorMaxNorm (n - 1) (g : Matrix (Fin n) (Fin n) K) =
      maxNorm ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  cases n with
  | zero => omega
  | succ m => exact exteriorMaxNorm_succ_eq_maxNorm_inv g

/-- The Cartan projection of every `g ∈ SL_n(K)` sums to `0`. -/
theorem cartanProj_sum_eq_zero_proved (g : Matrix.SpecialLinearGroup (Fin n) K) :
    ∑ i : Fin n, cartanProj g i = 0 := by
  unfold cartanProj
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    Real.log (exteriorMaxNorm (k + 1) (g : Matrix (Fin n) (Fin n) K)) -
      Real.log (exteriorMaxNorm k (g : Matrix (Fin n) (Fin n) K))) n]
  rw [Finset.sum_range_sub (fun k ↦ Real.log (exteriorMaxNorm k (g : Matrix (Fin n) (Fin n) K))) n]
  rw [exteriorMaxNorm_n_of_sl g, exteriorMaxNorm_zero, sub_self]

/-- The combinatorial building distance equals `κ(p⁻¹ q)₀ - κ(p⁻¹ q)_{n-1}`. -/
theorem btCombDist_eq_cartan_span_proved (hn : 1 ≤ n)
    (p q : Matrix.SpecialLinearGroup (Fin n) K) :
    btCombDist p q =
      cartanProj (p⁻¹ * q) ⟨0, hn⟩ -
        cartanProj (p⁻¹ * q) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  unfold btCombDist cartanProj
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hinv_eq : (p⁻¹ * q)⁻¹ = q⁻¹ * p := by group
  simp only [Nat.zero_add, hsub, exteriorMaxNorm_one, exteriorMaxNorm_zero,
    exteriorMaxNorm_n_of_sl, exteriorMaxNorm_sub_one_of_sl hn, hinv_eq, Real.log_one, sub_zero,
    zero_sub, sub_neg_eq_add]

end ExteriorNorm

section UltrametricExteriorInvariance

variable {n : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma exteriorMaxNorm_mul_le_of_left_le_one (r : ℕ) (A M : Matrix (Fin n) (Fin n) K)
    (hA : maxNorm A ≤ 1) :
    exteriorMaxNorm r (A * M) ≤ exteriorMaxNorm r M := by
  rw [exteriorMaxNorm_le_iff (exteriorMaxNorm_nonneg r M)]
  intro I J
  have hsub : (A * M).submatrix I J = (A.submatrix I id) * (M.submatrix id J) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [hsub, det_mul_rect]
  refine norm_finset_sum_le Finset.univ _ (exteriorMaxNorm_nonneg r M) fun f _ ↦ ?_
  rw [norm_mul, norm_prod]
  have hprod : ∏ i : Fin r, ‖A (I i) (f i)‖ ≤ 1 := by
    calc ∏ i : Fin r, ‖A (I i) (f i)‖
        ≤ ∏ _i : Fin r, (1 : ℝ) := by
          gcongr with i
          exact (norm_entry_le_maxNorm A (I i) (f i)).trans hA
      _ = 1 := by simp
  have hsubM : (M.submatrix id J).submatrix f id = M.submatrix f J := rfl
  rw [hsubM]
  calc (∏ i : Fin r, ‖A (I i) (f i)‖) * ‖(M.submatrix f J).det‖
      ≤ 1 * exteriorMaxNorm r M :=
        mul_le_mul hprod (norm_submatrix_det_le_exteriorMaxNorm r M f J) (norm_nonneg _) zero_le_one
    _ = exteriorMaxNorm r M := one_mul _

lemma exteriorMaxNorm_mul_le_of_right_le_one (r : ℕ) (M B : Matrix (Fin n) (Fin n) K)
    (hB : maxNorm B ≤ 1) :
    exteriorMaxNorm r (M * B) ≤ exteriorMaxNorm r M := by
  rw [← exteriorMaxNorm_transpose r (M * B), Matrix.transpose_mul, ← exteriorMaxNorm_transpose r M]
  exact exteriorMaxNorm_mul_le_of_left_le_one r Bᵀ Mᵀ (by simpa [maxNorm_transpose] using hB)

lemma exteriorMaxNorm_bi_integral (r : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    exteriorMaxNorm r
      (((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * M *
        (k₂ : Matrix (Fin n) (Fin n) K)) = exteriorMaxNorm r M := by
  have hk₁inv : maxNorm ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≤
      1 := maxNorm_sl_inv_le_one k₁ hk₁
  have hk₂inv : maxNorm ((k₂⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≤
      1 := maxNorm_sl_inv_le_one k₂ hk₂
  apply le_antisymm
  · exact (exteriorMaxNorm_mul_le_of_right_le_one r _ _ hk₂).trans
      (exteriorMaxNorm_mul_le_of_left_le_one r _ _ hk₁inv)
  · have hback : M = (k₁ : Matrix (Fin n) (Fin n) K) *
        ((((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * M *
          (k₂ : Matrix (Fin n) (Fin n) K)) *
          ((k₂⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
      have h1 : (k₁ : Matrix (Fin n) (Fin n) K) *
          ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 :=
        congrArg Subtype.val (mul_inv_cancel k₁)
      have h2 : (k₂ : Matrix (Fin n) (Fin n) K) *
          ((k₂⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 :=
        congrArg Subtype.val (mul_inv_cancel k₂)
      calc M = 1 * M * 1 := by simp
        _ = ((k₁ : Matrix (Fin n) (Fin n) K) *
              ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) * M *
              ((k₂ : Matrix (Fin n) (Fin n) K) *
                ((k₂⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
            rw [h1, h2]
        _ = _ := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    exact (exteriorMaxNorm_mul_le_of_left_le_one r _ _ hk₁).trans
      (exteriorMaxNorm_mul_le_of_right_le_one r _ _ hk₂inv)

/-- The Cartan projection `cartanProj (p⁻¹ * q)` is invariant under right multiplication by
`SL_n(𝒪_K)` in both arguments. -/
theorem cartanProj_right_integral_proved
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    cartanProj ((p * k₁)⁻¹ * (q * k₂)) = cartanProj (p⁻¹ * q) := by
  have heq : (((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
      ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (k₂ : Matrix (Fin n) (Fin n) K) := by
    have hgrp : (p * k₁)⁻¹ * (q * k₂) = k₁⁻¹ * (p⁻¹ * q) * k₂ := by group
    rw [hgrp]
    rfl
  ext i
  unfold cartanProj
  rw [heq, exteriorMaxNorm_bi_integral _ _ k₁ k₂ hk₁ hk₂,
    exteriorMaxNorm_bi_integral _ _ k₁ k₂ hk₁ hk₂]

/-- The `CAT(0)` Euclidean building distance descends to `SL_n(K) / SL_n(𝒪_K)`. -/
theorem btEuclideanDist_right_integral_proved
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    btEuclideanDist (p * k₁) (q * k₂) = btEuclideanDist p q := by
  unfold btEuclideanDist
  rw [cartanProj_right_integral_proved p q k₁ k₂ hk₁ hk₂]

/-- The combinatorial building distance descends to `SL_n(K) / SL_n(𝒪_K)`. -/
theorem btCombDist_right_integral_proved
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) K)
    (hk₁ : maxNorm (k₁ : Matrix (Fin n) (Fin n) K) ≤ 1)
    (hk₂ : maxNorm (k₂ : Matrix (Fin n) (Fin n) K) ≤ 1) :
    btCombDist (p * k₁) (q * k₂) = btCombDist p q := by
  have h1 : maxNorm (((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
      maxNorm ((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [← exteriorMaxNorm_one, ← exteriorMaxNorm_one]
    have hgrp : (p * k₁)⁻¹ * (q * k₂) = k₁⁻¹ * (p⁻¹ * q) * k₂ := by group
    rw [hgrp]
    exact exteriorMaxNorm_bi_integral 1 _ k₁ k₂ hk₁ hk₂
  have h2 : maxNorm (((q * k₂)⁻¹ * (p * k₁) : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
      maxNorm ((q⁻¹ * p : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [← exteriorMaxNorm_one, ← exteriorMaxNorm_one]
    have hgrp : (q * k₂)⁻¹ * (p * k₁) = k₂⁻¹ * (q⁻¹ * p) * k₁ := by group
    rw [hgrp]
    exact exteriorMaxNorm_bi_integral 1 _ k₂ k₁ hk₂ hk₁
  unfold btCombDist
  rw [h1, h2]

end UltrametricExteriorInvariance

section AsymptoticsAndFinsler

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K]

/-- The diagonal one-parameter subgroup `D_k = diag(π^{-k(n-1)}, π^k, ..., π^k) ∈ SL_n(K)`. -/
noncomputable def diagStepSL (hn : 1 ≤ n) (π : K) (hπ : π ≠ 0) (k : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) K :=
  ⟨Matrix.diagonal fun j : Fin n ↦ if j.val = 0 then (π ^ (k * (n - 1)))⁻¹ else π ^ k, by
    rw [Matrix.det_diagonal]
    have h0mem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ h0mem]
    have hrest : ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        (if j.val = 0 then (π ^ (k * (n - 1)))⁻¹ else π ^ k) =
        (π ^ k) ^ (n - 1) := by
      calc ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            (if j.val = 0 then (π ^ (k * (n - 1)))⁻¹ else π ^ k)
          = ∏ _j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), π ^ k := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              simp [hj0]
        _ = (π ^ k) ^ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card := Finset.prod_const _
        _ = (π ^ k) ^ (n - 1) := by
            rw [Finset.card_erase_of_mem h0mem, Finset.card_univ, Fintype.card_fin]
    rw [hrest, ← pow_mul]
    simp only [↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero _ hπ)⟩

/-- The scaling matrix `diag(π^{-2r}, π^r, π^r, 1, ..., 1) ∈ SL_n(K)` for `3 ≤ n`. -/
noncomputable def diagFrameSL (hn : 3 ≤ n) (π : K) (hπ : π ≠ 0) (r : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) K :=
  ⟨Matrix.diagonal fun j : Fin n ↦
      if j.val = 0 then (π ^ (2 * r))⁻¹
      else if j.val = 1 ∨ j.val = 2 then π ^ r else 1, by
    rw [Matrix.det_diagonal]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h0m : i0 ∈ Finset.univ := Finset.mem_univ _
    have h1m : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨by simp [i0, i1, Fin.ext_iff], Finset.mem_univ _⟩
    have h2m : i2 ∈ (Finset.univ.erase i0).erase i1 :=
      Finset.mem_erase.mpr ⟨by simp [i1, i2, Fin.ext_iff],
        Finset.mem_erase.mpr ⟨by simp [i0, i2, Fin.ext_iff], Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ h0m, ← Finset.mul_prod_erase _ _ h1m,
      ← Finset.mul_prod_erase _ _ h2m]
    have hrest : ∏ j ∈ ((Finset.univ.erase i0).erase i1).erase i2,
        (if j.val = 0 then (π ^ (2 * r))⁻¹
          else if j.val = 1 ∨ j.val = 2 then π ^ r else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have h2 : j.val ≠ 2 := fun h' ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h')
      have h1 : j.val ≠ 1 := fun h' ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h')
      have h0 : j.val ≠ 0 := fun h' ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1 (Fin.ext h')
      simp [h0, h1, h2]
    rw [hrest, mul_one]
    simp only [i0, i1, i2, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, or_true, true_or]
    rw [two_mul, pow_add, mul_inv, mul_assoc]
    field_simp [pow_ne_zero r hπ]⟩

/-- The max norm of all `r × r` minors of `Z` using column `0` (with injective column map). -/
noncomputable def col0MinorNorm (hn : 1 ≤ n) (r : ℕ) (Z : Matrix (Fin n) (Fin n) K) : ℝ := by
  classical
  exact (((Finset.univ.filter (fun p : (Fin r → Fin n) × (Fin r → Fin n) ↦
      Function.Injective p.2 ∧ (⟨0, hn⟩ : Fin n) ∈ Set.range p.2)).sup
    (fun p ↦ ‖(Z.submatrix p.1 p.2).det‖₊) : NNReal) : ℝ)

lemma col0MinorNorm_nonneg (hn : 1 ≤ n) (r : ℕ) (Z : Matrix (Fin n) (Fin n) K) :
    0 ≤ col0MinorNorm hn r Z := by
  unfold col0MinorNorm
  exact NNReal.coe_nonneg _

lemma norm_submatrix_det_le_col0MinorNorm (hn : 1 ≤ n) {r : ℕ} (Z : Matrix (Fin n) (Fin n) K)
    {I J : Fin r → Fin n} (hJ : Function.Injective J) (h0 : (⟨0, hn⟩ : Fin n) ∈ Set.range J) :
    ‖(Z.submatrix I J).det‖ ≤ col0MinorNorm hn r Z := by
  classical
  unfold col0MinorNorm
  have hmem : ((I, J) : (Fin r → Fin n) × (Fin r → Fin n)) ∈
      Finset.univ.filter (fun p : (Fin r → Fin n) × (Fin r → Fin n) ↦
        Function.Injective p.2 ∧ (⟨0, hn⟩ : Fin n) ∈ Set.range p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ, h0⟩
  exact_mod_cast Finset.le_sup
    (f := fun p : (Fin r → Fin n) × (Fin r → Fin n) ↦ ‖(Z.submatrix p.1 p.2).det‖₊) hmem

lemma col0MinorNorm_le_iff (hn : 1 ≤ n) {r : ℕ} {Z : Matrix (Fin n) (Fin n) K} {c : ℝ}
    (hc : 0 ≤ c) :
    col0MinorNorm hn r Z ≤ c ↔
      ∀ I J : Fin r → Fin n, Function.Injective J → (⟨0, hn⟩ : Fin n) ∈ Set.range J →
        ‖(Z.submatrix I J).det‖ ≤ c := by
  classical
  constructor
  · intro h I J hJ h0
    exact (norm_submatrix_det_le_col0MinorNorm hn Z hJ h0).trans h
  · intro h
    unfold col0MinorNorm
    lift c to NNReal using hc
    exact_mod_cast Finset.sup_le fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      exact_mod_cast h p.1 p.2 hp'.1 hp'.2

/-- For every `Z ∈ SL_n(K)` and `1 ≤ r ≤ n`, there is a nonzero `r × r` minor using column `0`. -/
lemma col0MinorNorm_pos (hn : 1 ≤ n) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (Z : Matrix.SpecialLinearGroup (Fin n) K) :
    0 < col0MinorNorm hn r (Z : Matrix (Fin n) (Fin n) K) := by
  let J : Fin r → Fin n := fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt hrn⟩
  have hJ_inj : Function.Injective J := fun a b h ↦ by
    apply Fin.ext
    simpa [J] using congrArg Fin.val h
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ Set.range J := ⟨⟨0, hr1⟩, by ext; rfl⟩
  have h1 : ((1 : Matrix (Fin n) (Fin n) K).submatrix J J).det = 1 := by
    have hsub : (1 : Matrix (Fin n) (Fin n) K).submatrix J J = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · have hne : J a ≠ J b := fun h ↦ hab (hJ_inj h)
        simp [hab, hne]
    rw [hsub, Matrix.det_one]
  have hinvZ : ((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (Z : Matrix (Fin n) (Fin n) K) = 1 := congrArg Subtype.val (inv_mul_cancel Z)
  have hprod : (((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).submatrix
      J id) * ((Z : Matrix (Fin n) (Fin n) K).submatrix id J) =
      (1 : Matrix (Fin n) (Fin n) K).submatrix J J := by
    ext a b
    have := congrFun (congrFun hinvZ (J a)) (J b)
    simpa [Matrix.mul_apply] using this
  have hsum : ∑ f : Fin r → Fin n,
      (∏ t : Fin r, ((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) (J t) (f t)) *
        ((Z : Matrix (Fin n) (Fin n) K).submatrix f J).det = 1 := by
    have hdet := det_mul_rect
      (((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).submatrix J id)
      ((Z : Matrix (Fin n) (Fin n) K).submatrix id J)
    rw [hprod, h1] at hdet
    exact hdet.symm
  have hex : ∃ I : Fin r → Fin n, ((Z : Matrix (Fin n) (Fin n) K).submatrix I J).det ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (1 : K) = 0 := by
      rw [← hsum]
      refine Finset.sum_eq_zero fun f _ ↦ by simp [hall f]
    exact one_ne_zero hzero
  obtain ⟨I, hI⟩ := hex
  exact lt_of_lt_of_le (norm_pos_iff.mpr hI)
    (norm_submatrix_det_le_col0MinorNorm hn (Z : Matrix (Fin n) (Fin n) K) hJ_inj h0_mem)

lemma col0MinorNorm_one (hn : 1 ≤ n) (Z : Matrix (Fin n) (Fin n) K) :
    col0MinorNorm hn 1 Z = col0Norm hn Z := by
  apply le_antisymm
  · rw [col0MinorNorm_le_iff hn (col0Norm_nonneg hn Z)]
    intro I J _ h0
    obtain ⟨t, ht⟩ := h0
    have ht0 : t = 0 := Subsingleton.elim t 0
    subst ht0
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ht]
    exact norm_col0_le_col0Norm hn Z (I 0)
  · rw [col0Norm_le_iff hn (col0MinorNorm_nonneg hn 1 Z)]
    intro i
    let I : Fin 1 → Fin n := fun _ ↦ i
    let J : Fin 1 → Fin n := fun _ ↦ ⟨0, hn⟩
    have hJ : Function.Injective J := fun a b _ ↦ Subsingleton.elim a b
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Set.range J := ⟨0, rfl⟩
    have h := norm_submatrix_det_le_col0MinorNorm hn Z hJ h0 (I := I)
    simpa [I, J, Matrix.det_fin_one] using h

lemma col0MinorNorm_n_of_sl (hn : 1 ≤ n) (Z : Matrix.SpecialLinearGroup (Fin n) K) :
    col0MinorNorm hn n (Z : Matrix (Fin n) (Fin n) K) = 1 := by
  apply le_antisymm
  · rw [col0MinorNorm_le_iff hn zero_le_one]
    intro I J _ _
    exact (norm_submatrix_det_le_exteriorMaxNorm n (Z : Matrix (Fin n) (Fin n) K) I J).trans_eq
      (exteriorMaxNorm_n_of_sl Z)
  · have h := norm_submatrix_det_le_col0MinorNorm hn (Z : Matrix (Fin n) (Fin n) K)
      (I := id) (J := id) Function.injective_id ⟨⟨0, hn⟩, rfl⟩
    simpa [Z.prop] using h

/-- Exact formula for `exteriorMaxNorm r (Z * diagStepSL)` for sufficiently large `k`. -/
lemma exteriorMaxNorm_mul_diagStepSL_eq (hn : 1 ≤ n) {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (Z : Matrix.SpecialLinearGroup (Fin n) K) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∀ᶠ k : ℕ in atTop,
      exteriorMaxNorm r ((Z : Matrix (Fin n) (Fin n) K) *
        (diagStepSL hn π (norm_pos_iff.mp hπ0) k : Matrix (Fin n) (Fin n) K)) =
      (‖π‖ ^ (k * (n - r)))⁻¹ * col0MinorNorm hn r (Z : Matrix (Fin n) (Fin n) K) := by
  have hcpos : 0 < col0MinorNorm hn r (Z : Matrix (Fin n) (Fin n) K) :=
    col0MinorNorm_pos hn hr1 hrn Z
  have htend : Tendsto (fun k : ℕ ↦ ‖π‖ ^ (k * n) *
      exteriorMaxNorm r (Z : Matrix (Fin n) (Fin n) K)) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (‖π‖ ^ n) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hπ0.le n)
        (pow_lt_one₀ hπ0.le hπ1 (by omega))
    have hpow' : Tendsto (fun k : ℕ ↦ ‖π‖ ^ (k * n)) atTop (nhds 0) := by
      convert hpow using 1
      ext k
      rw [← pow_mul, mul_comm]
    simpa using hpow'.mul_const (exteriorMaxNorm r (Z : Matrix (Fin n) (Fin n) K))
  filter_upwards [htend.eventually (gt_mem_nhds hcpos)] with k hk
  let d : Fin n → K := fun j ↦ if j.val = 0 then (π ^ (k * (n - 1)))⁻¹ else π ^ k
  have hdet_scale : ∀ (I J : Fin r → Fin n),
      (((Z : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d).submatrix I J).det =
      ((Z : Matrix (Fin n) (Fin n) K).submatrix I J).det * ∏ t : Fin r, d (J t) := by
    intro I J
    have hsub : ((Z : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d).submatrix I J =
        ((Z : Matrix (Fin n) (Fin n) K).submatrix I J) * Matrix.diagonal (d ∘ J) := by
      ext a b
      simp [Matrix.mul_diagonal]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    rfl
  have hprod_with0 : ∀ (J : Fin r → Fin n), Function.Injective J →
      (⟨0, hn⟩ : Fin n) ∈ Set.range J →
      ‖∏ t : Fin r, d (J t)‖ = (‖π‖ ^ (k * (n - r)))⁻¹ := by
    intro J hJ ⟨t₀, ht₀⟩
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
    have ht0_norm : ‖d (J t₀)‖ = (‖π‖ ^ (k * (n - 1)))⁻¹ := by
      simp [d, ht₀]
    have hrest : ∏ t ∈ Finset.univ.erase t₀, ‖d (J t)‖ = ‖π‖ ^ (k * (r - 1)) := by
      calc ∏ t ∈ Finset.univ.erase t₀, ‖d (J t)‖
          = ∏ _t ∈ Finset.univ.erase t₀, ‖π‖ ^ k := by
              refine Finset.prod_congr rfl fun t ht ↦ ?_
              have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
              have hJne : (J t).val ≠ 0 := fun h0 ↦ hne (hJ (by rw [ht₀]; exact Fin.ext h0))
              simp [d, hJne]
        _ = (‖π‖ ^ k) ^ (Finset.univ.erase t₀).card := Finset.prod_const _
        _ = (‖π‖ ^ k) ^ (r - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]
        _ = ‖π‖ ^ (k * (r - 1)) := (pow_mul ‖π‖ k (r - 1)).symm
    rw [ht0_norm, hrest]
    have hsplit : k * (n - 1) = k * (n - r) + k * (r - 1) := by
      rw [← mul_add]
      congr 1
      omega
    rw [hsplit, pow_add, mul_inv]
    have hpos1 : 0 < ‖π‖ ^ (k * (r - 1)) := pow_pos hπ0 _
    field_simp [hpos1.ne']
  have hprod_no0 : ∀ (J : Fin r → Fin n), (⟨0, hn⟩ : Fin n) ∉ Set.range J →
      ‖∏ t : Fin r, d (J t)‖ = ‖π‖ ^ (k * r) := by
    intro J h0
    rw [norm_prod]
    calc ∏ t : Fin r, ‖d (J t)‖
        = ∏ _t : Fin r, ‖π‖ ^ k := by
            refine Finset.prod_congr rfl fun t _ ↦ ?_
            have hJne : (J t).val ≠ 0 := fun h' ↦ h0 ⟨t, Fin.ext h'⟩
            simp [d, hJne]
      _ = (‖π‖ ^ k) ^ r := by simp
      _ = ‖π‖ ^ (k * r) := (pow_mul ‖π‖ k r).symm
  have hpos_pow : 0 < (‖π‖ ^ (k * (n - r)))⁻¹ := inv_pos.mpr (pow_pos hπ0 _)
  apply le_antisymm
  · rw [exteriorMaxNorm_le_iff (mul_nonneg hpos_pow.le hcpos.le)]
    intro I J
    change ‖(((Z : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d).submatrix I J).det‖ ≤ _
    rw [hdet_scale I J, norm_mul]
    by_cases hJ : Function.Injective J
    · by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ Set.range J
      · rw [hprod_with0 J hJ h0, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_submatrix_det_le_col0MinorNorm hn _ hJ h0) hpos_pow.le
      · rw [hprod_no0 J h0]
        have hle1 : ‖((Z : Matrix (Fin n) (Fin n) K).submatrix I J).det‖ * ‖π‖ ^ (k * r) ≤
            exteriorMaxNorm r (Z : Matrix (Fin n) (Fin n) K) * ‖π‖ ^ (k * r) :=
          mul_le_mul_of_nonneg_right (norm_submatrix_det_le_exteriorMaxNorm r _ I J)
            (pow_nonneg hπ0.le _)
        refine hle1.trans ?_
        have hsplit : k * n = k * (n - r) + k * r := by rw [← mul_add]; congr 1; omega
        have hpos_nr : 0 < ‖π‖ ^ (k * (n - r)) := pow_pos hπ0 _
        rw [inv_mul_eq_div, le_div_iff₀ hpos_nr]
        calc exteriorMaxNorm r (Z : Matrix (Fin n) (Fin n) K) * ‖π‖ ^ (k * r) *
              ‖π‖ ^ (k * (n - r))
            = ‖π‖ ^ (k * n) * exteriorMaxNorm r (Z : Matrix (Fin n) (Fin n) K) := by
                rw [hsplit, pow_add]; ring
          _ ≤ col0MinorNorm hn r (Z : Matrix (Fin n) (Fin n) K) := hk.le
    · rw [Function.Injective] at hJ
      push Not at hJ
      obtain ⟨a, b, hab, hne⟩ := hJ
      have hcol : ((Z : Matrix (Fin n) (Fin n) K).submatrix I J).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
      rw [hcol, norm_zero, zero_mul]
      exact mul_nonneg hpos_pow.le hcpos.le
  · rw [mul_comm, ← le_div_iff₀ hpos_pow,
      col0MinorNorm_le_iff hn (div_nonneg (exteriorMaxNorm_nonneg _ _) hpos_pow.le)]
    intro I J hJ h0
    rw [le_div_iff₀ hpos_pow, ← hprod_with0 J hJ h0, ← norm_mul, ← hdet_scale I J]
    exact norm_submatrix_det_le_exteriorMaxNorm r _ I J

/-- Exact asymptotic decomposition of `cartanProj (Z * diagStepSL k)` into
`L(k, Z) • omega1 n + δ(Z)` where `δ(Z)` is independent of `k`, satisfies `δ(Z) 0 = 0`, and
`∑ i, δ(Z) i = 0`. -/
lemma cartanProj_mul_diagStepSL_eventually_eq (hn : 2 ≤ n) {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (Z : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ δ : Fin n → ℝ, δ ⟨0, by omega⟩ = 0 ∧ (∑ i : Fin n, δ i) = 0 ∧
      ∀ᶠ k : ℕ in atTop,
        cartanProj (Z * diagStepSL (by omega) π (norm_pos_iff.mp hπ0) k) =
          (((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ +
            Real.log (col0Norm (by omega) (Z : Matrix (Fin n) (Fin n) K))) • omega1 n + δ := by
  have hn1 : 1 ≤ n := by omega
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ0
  have hCpos : ∀ r : Fin n, 0 < col0MinorNorm hn1 (r.val + 1) (Z : Matrix (Fin n) (Fin n) K) :=
    fun r ↦ col0MinorNorm_pos hn1 (by omega) (by omega) Z
  let C : ℕ → ℝ := fun r ↦ col0MinorNorm hn1 r (Z : Matrix (Fin n) (Fin n) K)
  let δ : Fin n → ℝ := fun i ↦
    if i.val = 0 then 0
    else Real.log (C (i.val + 1)) - Real.log (C i.val) + (1 / ((n : ℝ) - 1)) * Real.log (C 1)
  have hδ0 : δ ⟨0, hn1⟩ = 0 := by simp [δ]
  have hδsum : ∑ i : Fin n, δ i = 0 := by
    let i0 : Fin n := ⟨0, hn1⟩
    have h0mem : i0 ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ δ h0mem, hδ0, zero_add]
    have htele : ∑ i ∈ Finset.univ.erase i0, (Real.log (C (i.val + 1)) - Real.log (C i.val)) =
        Real.log (C n) - Real.log (C 1) := by
      have hfull : ∑ i : Fin n, (Real.log (C (i.val + 1)) - Real.log (C i.val)) =
          Real.log (C n) - Real.log (C 0) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.log (C (k + 1)) - Real.log (C k)) n]
        exact Finset.sum_range_sub (fun k ↦ Real.log (C k)) n
      rw [← Finset.add_sum_erase Finset.univ _ h0mem] at hfull
      simp only [i0, Nat.zero_add] at hfull
      linarith
    have hconst : ∑ _i ∈ Finset.univ.erase i0,
        ((1 / ((n : ℝ) - 1)) * Real.log (C 1)) = Real.log (C 1) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem h0mem, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      have hne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [hn_sub]
      field_simp [hne]
    have hsum_split : ∑ i ∈ Finset.univ.erase i0, δ i =
        (∑ i ∈ Finset.univ.erase i0, (Real.log (C (i.val + 1)) - Real.log (C i.val))) +
        ∑ _i ∈ Finset.univ.erase i0, ((1 / ((n : ℝ) - 1)) * Real.log (C 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [δ, hi0]
    rw [hsum_split, htele, hconst]
    have hCn : C n = 1 := col0MinorNorm_n_of_sl hn1 Z
    rw [hCn, Real.log_one]
    ring
  refine ⟨δ, hδ0, hδsum, ?_⟩
  have hall : ∀ r : Fin n, ∀ᶠ k : ℕ in atTop,
      exteriorMaxNorm (r.val + 1) ((Z : Matrix (Fin n) (Fin n) K) *
        (diagStepSL hn1 π hπne k : Matrix (Fin n) (Fin n) K)) =
      (‖π‖ ^ (k * (n - (r.val + 1))))⁻¹ * C (r.val + 1) := fun r ↦
    exteriorMaxNorm_mul_diagStepSL_eq hn1 hπ0 hπ1 Z (by omega) (by omega)
  filter_upwards [eventually_all.mpr hall] with k hk
  ext i
  unfold cartanProj
  change Real.log (exteriorMaxNorm (i.val + 1) ((Z : Matrix (Fin n) (Fin n) K) *
      (diagStepSL hn1 π hπne k : Matrix (Fin n) (Fin n) K))) -
    Real.log (exteriorMaxNorm i.val ((Z : Matrix (Fin n) (Fin n) K) *
      (diagStepSL hn1 π hπne k : Matrix (Fin n) (Fin n) K))) = _
  have hlog_inv_pow : ∀ m : ℕ, Real.log ((‖π‖ ^ m)⁻¹) = (m : ℝ) * Real.log ‖π‖⁻¹ := fun m ↦ by
    rw [Real.log_inv, Real.log_pow, Real.log_inv]
    ring
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn1⟩ := Fin.ext hi0
    subst hi_eq
    have hk0 := hk ⟨0, hn1⟩
    simp only [Nat.zero_add] at hk0 ⊢
    rw [hk0, exteriorMaxNorm_zero, Real.log_one, sub_zero,
      Real.log_mul (inv_ne_zero (pow_ne_zero _ hπ0.ne')) (hCpos ⟨0, hn1⟩).ne',
      hlog_inv_pow]
    have hC1 : C 1 = col0Norm hn1 (Z : Matrix (Fin n) (Fin n) K) := col0MinorNorm_one hn1 _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, omega1, δ, ↓reduceIte, mul_one, add_zero]
    rw [← hC1]
  · have hipos : 1 ≤ i.val := by omega
    let ipred : Fin n := ⟨i.val - 1, by omega⟩
    have hipred_succ : ipred.val + 1 = i.val := by dsimp [ipred]; omega
    have hk_hi := hk i
    have hk_lo := hk ipred
    rw [hipred_succ] at hk_lo
    rw [hk_hi, hk_lo,
      Real.log_mul (inv_ne_zero (pow_ne_zero _ hπ0.ne')) (hCpos i).ne',
      Real.log_mul (inv_ne_zero (pow_ne_zero _ hπ0.ne')) (hipred_succ ▸ hCpos ipred).ne',
      hlog_inv_pow, hlog_inv_pow]
    have hC1 : C 1 = col0Norm hn1 (Z : Matrix (Fin n) (Fin n) K) := col0MinorNorm_one hn1 _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, omega1, δ, hi0, ↓reduceIte, ← hC1]
    have hdiff_nat : (k * (n - (i.val + 1)) : ℕ) + k = (k * (n - i.val) : ℕ) := by
      have : n - (i.val + 1) + 1 = n - i.val := by omega
      calc k * (n - (i.val + 1)) + k = k * (n - (i.val + 1) + 1) := by ring
        _ = k * (n - i.val) := by rw [this]
    have hdiff_real : ((k * (n - (i.val + 1)) : ℕ) : ℝ) - ((k * (n - i.val) : ℕ) : ℝ) =
        -(k : ℝ) := by
      have hcast : ((k * (n - (i.val + 1)) : ℕ) : ℝ) + (k : ℝ) = ((k * (n - i.val) : ℕ) : ℝ) := by
        exact_mod_cast hdiff_nat
      linarith
    have hn_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast_mul : ((k * (n - 1) : ℕ) : ℝ) = (k : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast_mul]
    have hmain : ((k * (n - (i.val + 1)) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ -
        ((k * (n - i.val) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ = -(k : ℝ) * Real.log ‖π‖⁻¹ := by
      rw [← sub_mul, hdiff_real]
    have hsimp : (k : ℝ) * ((n : ℝ) - 1) * Real.log ‖π‖⁻¹ * -(1 / ((n : ℝ) - 1)) =
        -(k : ℝ) * Real.log ‖π‖⁻¹ := by
      field_simp [hn_ne]
    linarith

/-- Any `S_n`-invariant functional `N` Fréchet differentiable at `ω₁^∨` has `fderiv ℝ N ω₁^∨`
vanishing on every vector `δ` with `δ 0 = 0` and `∑ i, δ i = 0`. -/
lemma fderiv_apply_eq_zero_of_perm_inv (hn : 2 ≤ n) (N : (Fin n → ℝ) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    {δ : Fin n → ℝ} (hδ0 : δ ⟨0, by omega⟩ = 0) (hδsum : ∑ i : Fin n, δ i = 0) :
    fderiv ℝ N (omega1 n) δ = 0 := by
  have hcoord_eq : ∀ i j : Fin n, i.val ≠ 0 → j.val ≠ 0 →
      fderiv ℝ N (omega1 n) (Pi.single i 1) = fderiv ℝ N (omega1 n) (Pi.single j 1) := by
    intro i j hi hj
    let σ : Equiv.Perm (Fin n) := Equiv.swap i j
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; exact hi (congrArg Fin.val h).symm
      · intro h; exact hj (congrArg Fin.val h).symm
    let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      { toFun := fun x ↦ x ∘ σ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun t ↦ continuous_apply (σ t) }
    have hP_omega : P (omega1 n) = omega1 n := by
      ext t
      change omega1 n (σ t) = omega1 n t
      unfold omega1
      have hiff : (σ t).val = 0 ↔ t.val = 0 := by
        constructor
        · intro h
          have : σ t = ⟨0, by omega⟩ := Fin.ext h
          rw [← hσ0] at this
          exact congrArg Fin.val (σ.injective this)
        · intro h
          have : t = ⟨0, by omega⟩ := Fin.ext h
          rw [this, hσ0]
      simp [hiff]
    have hcomp : HasFDerivAt (N ∘ P) ((fderiv ℝ N (omega1 n)).comp P) (omega1 n) := by
      have h1 : HasFDerivAt N (fderiv ℝ N (omega1 n)) (P (omega1 n)) := by
        rw [hP_omega]
        exact hdiff.hasFDerivAt
      exact h1.comp (omega1 n) P.hasFDerivAt
    have hNP : N ∘ P = N := by
      ext x
      exact hperm σ x
    rw [hNP] at hcomp
    have hfderiv_eq : (fderiv ℝ N (omega1 n)).comp P = fderiv ℝ N (omega1 n) :=
      hcomp.unique hdiff.hasFDerivAt
    have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hfderiv_eq
    have hPj : P (Pi.single j 1) = Pi.single i 1 := by
      ext t
      change (Pi.single j (1 : ℝ) : Fin n → ℝ) (σ t) = (Pi.single i (1 : ℝ) : Fin n → ℝ) t
      by_cases hti : t = i
      · subst hti; simp [σ]
      · have hne : σ t ≠ j := by
          intro h
          apply hti
          have : σ t = σ i := by simp [σ, h]
          exact σ.injective this
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hti]
    simpa [ContinuousLinearMap.comp_apply, hPj] using happ
  let c : ℝ := fderiv ℝ N (omega1 n) (Pi.single ⟨1, hn⟩ 1)
  have hδ_decomp : δ = ∑ i : Fin n, δ i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hδ_decomp]
  rw [map_sum]
  have hterm : ∀ i : Fin n, fderiv ℝ N (omega1 n) (δ i • Pi.single i (1 : ℝ)) = δ i * c := by
    intro i
    rw [map_smul, smul_eq_mul]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hδ0, zero_mul, zero_mul]
    · rw [hcoord_eq i ⟨1, hn⟩ hi0 Nat.one_ne_zero]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hδsum, zero_mul]

/-- Asymptotic expansion `N (L k • ω₁^∨ + δ) - L k * N ω₁^∨ → 0` when `fderiv ℝ N ω₁^∨ δ = 0`. -/
lemma tendsto_sub_mul_of_fderiv_eq_zero (N : (Fin n → ℝ) → ℝ)
    (hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    {δ : Fin n → ℝ} (hℓ0 : fderiv ℝ N (omega1 n) δ = 0)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun k ↦ N (L k • omega1 n + δ) - L k * N (omega1 n)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlittle := hdiff.hasFDerivAt.isLittleO
  have hε' : 0 < ε / (‖δ‖ + 1) := div_pos hε (by positivity)
  have hbound := hlittle.bound hε'
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r, hrpos, hr⟩ := hbound
  have hinv_tend : Tendsto (fun k ↦ (L k)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hsmall : ∀ᶠ k in atTop, ‖(L k)⁻¹ • δ‖ < r := by
    have ht : Tendsto (fun k ↦ ‖(L k)⁻¹ • δ‖) atTop (nhds 0) := by
      have h0 : Tendsto (fun k ↦ |(L k)⁻¹| * ‖δ‖) atTop (nhds 0) := by
        simpa using hinv_tend.abs.mul_const ‖δ‖
      refine h0.congr fun k ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    exact ht.eventually (gt_mem_nhds hrpos)
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually (eventually_gt_atTop 0)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hsmall.and hLpos)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨hdist, hLk⟩ := hK₀ k hk
  have hmem : omega1 n + (L k)⁻¹ • δ ∈ Metric.ball (omega1 n) r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hdist
  have hstep := hr hmem
  simp only [add_sub_cancel_left] at hstep
  have hℓy : fderiv ℝ N (omega1 n) ((L k)⁻¹ • δ) = 0 := by
    rw [map_smul, hℓ0, smul_zero]
  rw [hℓy, sub_zero, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hLk)] at hstep
  have hhom : N (L k • omega1 n + δ) = L k * N (omega1 n + (L k)⁻¹ • δ) := by
    have harg : L k • omega1 n + δ = L k • (omega1 n + (L k)⁻¹ • δ) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hLk.ne', one_smul]
    rw [harg, hpos_hom (L k) hLk.le]
  rw [Real.dist_eq, sub_zero, hhom, ← mul_sub, abs_mul, abs_of_pos hLk]
  calc L k * |N (omega1 n + (L k)⁻¹ • δ) - N (omega1 n)|
      ≤ L k * (ε / (‖δ‖ + 1) * ((L k)⁻¹ * ‖δ‖)) :=
        mul_le_mul_of_nonneg_left hstep hLk.le
    _ = ε * (‖δ‖ / (‖δ‖ + 1)) := by field_simp [hLk.ne']
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := mul_one ε

/-- Build the `SL_n(K)` basis matrix `W'` for `h ∈ SL_n(K)` (`3 ≤ n`) with
`3 ≤ (minpoly K h).natDegree`, recording the column-0 norms against `diagFrameSL`. -/
lemma exists_bowditch_frame (hn : 3 ≤ n) {π : K} (hπ0 : 0 < ‖π‖)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree) :
    ∃ (W' : Matrix.SpecialLinearGroup (Fin n) K) (d : K), d ≠ 0 ∧
      ∀ (r : ℕ),
        let S := diagFrameSL hn π (norm_pos_iff.mp hπ0) r
        col0Norm (by omega) (S : Matrix (Fin n) (Fin n) K) = (‖π‖ ^ (2 * r))⁻¹ ∧
        col0Norm (by omega) ((S * (W'⁻¹ * h * W') : Matrix.SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = ‖π‖ ^ r ∧
        col0Norm (by omega) ((S * (W'⁻¹ * h⁻¹ * W') : Matrix.SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = ‖d‖ * ‖π‖ ^ r := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨v, hv⟩ := exists_linIndep_v_hv_hinvv h.toGL (by simpa using hdeg)
  obtain ⟨w, hw_indep, hw_eq⟩ := exists_extend_linearIndependent
    ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v,
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v] hv
  have hw0 : w ⟨0, hn1⟩ = v := by simpa using hw_eq ⟨0, hn1⟩ (show 0 < 3 by omega)
  have hw1 : w ⟨1, by omega⟩ = (h : Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨1, by omega⟩ (show 1 < 3 by omega)
  have hw2 : w ⟨2, by omega⟩ =
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨2, by omega⟩ (show 2 < 3 by omega)
  let W : Matrix.GeneralLinearGroup (Fin n) K := glOfCols hn1 w hw_indep
  let d : K := (W : Matrix (Fin n) (Fin n) K).det
  have hd : d ≠ 0 := by
    have h1 := congrArg Matrix.det (gl_mul_inv W)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact left_ne_zero_of_mul_eq_one h1
  let scale : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal fun j : Fin n ↦ if j.val = 2 then d⁻¹ else 1
  have hscale_det : scale.det = d⁻¹ := by
    rw [Matrix.det_diagonal]
    rw [Finset.prod_eq_single ⟨2, by omega⟩]
    · simp
    · intro j _ hj
      have hj2 : j.val ≠ 2 := fun h' ↦ hj (Fin.ext h')
      simp [hj2]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  let W' : Matrix.SpecialLinearGroup (Fin n) K :=
    ⟨(W : Matrix (Fin n) (Fin n) K) * scale, by
      rw [Matrix.det_mul, hscale_det]
      exact mul_inv_cancel₀ hd⟩
  have hW'_e0 : (W' : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn1⟩ 1 = v := by
    change ((W : Matrix (Fin n) (Fin n) K) * scale) *ᵥ Pi.single ⟨0, hn1⟩ 1 = v
    rw [← Matrix.mulVec_mulVec]
    have hs0 : scale *ᵥ Pi.single ⟨0, hn1⟩ (1 : K) = Pi.single ⟨0, hn1⟩ 1 := by
      ext i
      by_cases hi : i = ⟨0, hn1⟩
      · subst hi; simp [scale, Matrix.mulVec_diagonal]
      · simp [scale, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    rw [hs0, glOfCols_mulVec_single, hw0]
  have hW'inv_w1 : ((W'⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      w ⟨1, by omega⟩ = Pi.single ⟨1, by omega⟩ 1 := by
    have hW'e1 : (W' : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨1, by omega⟩ 1 =
        w ⟨1, by omega⟩ := by
      change ((W : Matrix (Fin n) (Fin n) K) * scale) *ᵥ Pi.single ⟨1, by omega⟩ 1 = _
      rw [← Matrix.mulVec_mulVec]
      have hs1 : scale *ᵥ Pi.single ⟨1, by omega⟩ (1 : K) = Pi.single ⟨1, by omega⟩ 1 := by
        ext i
        by_cases hi : i = ⟨1, by omega⟩
        · subst hi; simp [scale, Matrix.mulVec_diagonal]
        · simp [scale, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
      rw [hs1, glOfCols_mulVec_single]
    rw [← hW'e1, Matrix.mulVec_mulVec]
    have hmul : ((W'⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (W' : Matrix (Fin n) (Fin n) K) = 1 := congrArg Subtype.val (inv_mul_cancel W')
    rw [hmul, Matrix.one_mulVec]
  have hW'inv_w2 : ((W'⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      w ⟨2, by omega⟩ = d • Pi.single ⟨2, by omega⟩ 1 := by
    have hW'e2 : (W' : Matrix (Fin n) (Fin n) K) *ᵥ (d • Pi.single ⟨2, by omega⟩ 1) =
        w ⟨2, by omega⟩ := by
      change ((W : Matrix (Fin n) (Fin n) K) * scale) *ᵥ (d • Pi.single ⟨2, by omega⟩ 1) = _
      rw [← Matrix.mulVec_mulVec]
      have hs2 : scale *ᵥ (d • Pi.single ⟨2, by omega⟩ (1 : K)) = Pi.single ⟨2, by omega⟩ 1 := by
        ext i
        by_cases hi : i = ⟨2, by omega⟩
        · subst hi; simp [scale, Matrix.mulVec_diagonal, inv_mul_cancel₀ hd]
        · simp [scale, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
      rw [hs2, glOfCols_mulVec_single]
    rw [← hW'e2, Matrix.mulVec_mulVec]
    have hmul : ((W'⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (W' : Matrix (Fin n) (Fin n) K) = 1 := congrArg Subtype.val (inv_mul_cancel W')
    rw [hmul, Matrix.one_mulVec]
  refine ⟨W', d, hd, fun r ↦ ?_⟩
  intro S
  refine ⟨?_, ?_, ?_⟩
  · have hcol : (S : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn1⟩ 1 =
        (π ^ (2 * r))⁻¹ • Pi.single ⟨0, hn1⟩ 1 := by
      ext i
      by_cases hi : i = ⟨0, hn1⟩
      · subst hi; simp [S, diagFrameSL, Matrix.mulVec_diagonal]
      · simp [S, diagFrameSL, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    rw [col0Norm_eq_of_col0 hn1 _ _ hcol, sup_nnnorm_smul_single, norm_inv, norm_pow]
  · have hcol : ((S * (W'⁻¹ * h * W') : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn1⟩ 1 =
        (π ^ r) • Pi.single ⟨1, by omega⟩ 1 := by
      change ((S : Matrix (Fin n) (Fin n) K) *
        (((W'⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (h : Matrix (Fin n) (Fin n) K) * (W' : Matrix (Fin n) (Fin n) K))) *ᵥ
          Pi.single ⟨0, hn1⟩ 1 = _
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hW'_e0, ← hw1, hW'inv_w1]
      ext i
      by_cases hi : i = ⟨1, by omega⟩
      · subst hi; simp [S, diagFrameSL, Matrix.mulVec_diagonal]
      · simp [S, diagFrameSL, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    rw [col0Norm_eq_of_col0 hn1 _ _ hcol, sup_nnnorm_smul_single, norm_pow]
  · have hcol : ((S * (W'⁻¹ * h⁻¹ * W') : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn1⟩ 1 =
        (π ^ r * d) • Pi.single ⟨2, by omega⟩ 1 := by
      change ((S : Matrix (Fin n) (Fin n) K) *
        (((W'⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (W' : Matrix (Fin n) (Fin n) K))) *ᵥ Pi.single ⟨0, hn1⟩ 1 = _
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hW'_e0, ← hw2, hW'inv_w2,
        Matrix.mulVec_smul]
      ext i
      by_cases hi : i = ⟨2, by omega⟩
      · subst hi; simp [S, diagFrameSL, mul_comm]
      · simp [S, diagFrameSL, Pi.single_eq_of_ne hi]
    rw [col0Norm_eq_of_col0 hn1 _ _ hcol, sup_nnnorm_smul_single, norm_mul, norm_pow, mul_comm]

/-- **Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for
`S_n`-invariant Finsler metrics.** -/
theorem btFinsler_bowditch_failure_proved (hn : 3 ≤ n)
    (N : (Fin n → ℝ) → ℝ)
    (hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hpos : 0 < N (omega1 n))
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) K,
      N (cartanProj (p⁻¹ * (h * q))) ≤ N (cartanProj (p⁻¹ * q)) - R ∧
      N (cartanProj (p⁻¹ * (h⁻¹ * q))) ≤ N (cartanProj (p⁻¹ * q)) - R := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_norm_lt_one_pos K
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ0
  have hlogπ : 0 < Real.log ‖π‖⁻¹ := Real.log_pos (one_lt_inv₀ hπ0 |>.mpr hπ1)
  obtain ⟨W', d, hd, hframe⟩ := exists_bowditch_frame hn hπ0 h hdeg
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨r, hr⟩ := exists_nat_gt ((Real.log (max 1 ‖d‖) + (R + 1) / N (omega1 n)) /
    (3 * Real.log ‖π‖⁻¹))
  have hdrop : N (omega1 n) * (Real.log (max 1 ‖d‖) - 3 * (r : ℝ) * Real.log ‖π‖⁻¹) ≤ -R - 1 := by
    have h1 : Real.log (max 1 ‖d‖) + (R + 1) / N (omega1 n) < 3 * (r : ℝ) * Real.log ‖π‖⁻¹ := by
      have := (div_lt_iff₀ (by positivity : 0 < 3 * Real.log ‖π‖⁻¹)).mp hr
      linarith
    have h2 : Real.log (max 1 ‖d‖) - 3 * (r : ℝ) * Real.log ‖π‖⁻¹ < -((R + 1) / N (omega1 n)) := by
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 hpos
    rw [mul_neg, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
  let S : Matrix.SpecialLinearGroup (Fin n) K := diagFrameSL hn π hπne r
  obtain ⟨hC0, hCp, hCm⟩ := hframe r
  let Z₀ : Matrix.SpecialLinearGroup (Fin n) K := S
  let Zp : Matrix.SpecialLinearGroup (Fin n) K := S * (W'⁻¹ * h * W')
  let Zm : Matrix.SpecialLinearGroup (Fin n) K := S * (W'⁻¹ * h⁻¹ * W')
  obtain ⟨δ₀, hδ₀0, hδ₀sum, hκ₀⟩ := cartanProj_mul_diagStepSL_eventually_eq (by omega) hπ0 hπ1 Z₀
  obtain ⟨δp, hδp0, hδpsum, hκp⟩ := cartanProj_mul_diagStepSL_eventually_eq (by omega) hπ0 hπ1 Zp
  obtain ⟨δm, hδm0, hδmsum, hκm⟩ := cartanProj_mul_diagStepSL_eventually_eq (by omega) hπ0 hπ1 Zm
  have hL_tend : ∀ C : ℝ, Tendsto (fun k : ℕ ↦ ((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ + C)
      atTop atTop := fun C ↦ by
    have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * (((n - 1 : ℕ) : ℝ) * Real.log ‖π‖⁻¹)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (mul_pos (by exact_mod_cast (show 0 < n - 1 by omega)) hlogπ)
        tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) * (((n - 1 : ℕ) : ℝ) * Real.log ‖π‖⁻¹) + C)
        atTop atTop := hmul.atTop_add tendsto_const_nhds
    refine hadd.congr fun k ↦ ?_
    rw [Nat.cast_mul, mul_assoc]
  let L0 : ℕ → ℝ := fun k ↦ ((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ +
    Real.log (col0Norm (by omega) (Z₀ : Matrix (Fin n) (Fin n) K))
  let Lp : ℕ → ℝ := fun k ↦ ((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ +
    Real.log (col0Norm (by omega) (Zp : Matrix (Fin n) (Fin n) K))
  let Lm : ℕ → ℝ := fun k ↦ ((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ +
    Real.log (col0Norm (by omega) (Zm : Matrix (Fin n) (Fin n) K))
  have herr₀ := tendsto_sub_mul_of_fderiv_eq_zero N hpos_hom hdiff
    (fderiv_apply_eq_zero_of_perm_inv (by omega) N hperm hdiff hδ₀0 hδ₀sum)
    (L := L0) (hL_tend _)
  have herrp := tendsto_sub_mul_of_fderiv_eq_zero N hpos_hom hdiff
    (fderiv_apply_eq_zero_of_perm_inv (by omega) N hperm hdiff hδp0 hδpsum)
    (L := Lp) (hL_tend _)
  have herrm := tendsto_sub_mul_of_fderiv_eq_zero N hpos_hom hdiff
    (fderiv_apply_eq_zero_of_perm_inv (by omega) N hperm hdiff hδm0 hδmsum)
    (L := Lm) (hL_tend _)
  have hev : ∀ᶠ k : ℕ in atTop,
      cartanProj (Z₀ * diagStepSL (by omega) π hπne k) = L0 k • omega1 n + δ₀ ∧
      cartanProj (Zp * diagStepSL (by omega) π hπne k) = Lp k • omega1 n + δp ∧
      cartanProj (Zm * diagStepSL (by omega) π hπne k) = Lm k • omega1 n + δm ∧
      |N (L0 k • omega1 n + δ₀) - L0 k * N (omega1 n)| < 1 / 2 ∧
      |N (Lp k • omega1 n + δp) - Lp k * N (omega1 n)| < 1 / 2 ∧
      |N (Lm k • omega1 n + δm) - Lm k * N (omega1 n)| < 1 / 2 := by
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    filter_upwards [hκ₀, hκp, hκm,
      (Metric.tendsto_atTop.mp herr₀ (1 / 2) h12 |> fun ⟨M, hM⟩ ↦ eventually_atTop.mpr ⟨M, hM⟩),
      (Metric.tendsto_atTop.mp herrp (1 / 2) h12 |> fun ⟨M, hM⟩ ↦ eventually_atTop.mpr ⟨M, hM⟩),
      (Metric.tendsto_atTop.mp herrm (1 / 2) h12 |> fun ⟨M, hM⟩ ↦ eventually_atTop.mpr ⟨M, hM⟩)]
      with k h1 h2 h3 h4 h5 h6
    simp only [Real.dist_eq, sub_zero] at h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨k, hk0, hkp, hkm, he0, hep, hem⟩ := hev.exists
  let a : Matrix.SpecialLinearGroup (Fin n) K := S * W'⁻¹
  let p : Matrix.SpecialLinearGroup (Fin n) K := a⁻¹
  let q : Matrix.SpecialLinearGroup (Fin n) K := W' * diagStepSL (by omega) π hπne k
  have hpq : p⁻¹ * q = Z₀ * diagStepSL (by omega) π hπne k := by dsimp [p, q, a, Z₀]; group
  have hphq : p⁻¹ * (h * q) = Zp * diagStepSL (by omega) π hπne k := by dsimp [p, q, a, Zp]; group
  have hphiq : p⁻¹ * (h⁻¹ * q) = Zm * diagStepSL (by omega) π hπne k := by
    dsimp [p, q, a, Zm]; group
  have hlog0 : Real.log (col0Norm (by omega) (Z₀ : Matrix (Fin n) (Fin n) K)) =
      2 * (r : ℝ) * Real.log ‖π‖⁻¹ := by
    rw [hC0, Real.log_inv, Real.log_pow, Real.log_inv]; push_cast; ring
  have hlogp : Real.log (col0Norm (by omega) (Zp : Matrix (Fin n) (Fin n) K)) =
      -(r : ℝ) * Real.log ‖π‖⁻¹ := by
    rw [hCp, Real.log_pow, Real.log_inv]; ring
  have hlogm : Real.log (col0Norm (by omega) (Zm : Matrix (Fin n) (Fin n) K)) =
      Real.log ‖d‖ - (r : ℝ) * Real.log ‖π‖⁻¹ := by
    rw [hCm, Real.log_mul hdn.ne' (pow_ne_zero r hπ0.ne'), Real.log_pow, Real.log_inv]
    ring
  have hlog1_le : (0 : ℝ) ≤ Real.log (max 1 ‖d‖) := Real.log_nonneg (le_max_left 1 ‖d‖)
  have hlogd_le : Real.log ‖d‖ ≤ Real.log (max 1 ‖d‖) :=
    Real.log_le_log hdn (le_max_right 1 ‖d‖)
  refine ⟨p, q, ?_, ?_⟩
  · rw [hpq, hphq, hk0, hkp]
    have hdiff_L : (Lp k - L0 k) * N (omega1 n) ≤ -R - 1 := by
      dsimp only [Lp, L0]
      rw [hlogp, hlog0]
      have hring : ((((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ + -(r : ℝ) * Real.log ‖π‖⁻¹) -
          (((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ + 2 * (r : ℝ) * Real.log ‖π‖⁻¹)) *
          N (omega1 n) = N (omega1 n) * (0 - 3 * (r : ℝ) * Real.log ‖π‖⁻¹) := by ring
      rw [hring]
      exact (mul_le_mul_of_nonneg_left (by linarith) hpos.le).trans hdrop
    have he0' := abs_lt.mp he0
    have hep' := abs_lt.mp hep
    linarith
  · rw [hpq, hphiq, hk0, hkm]
    have hdiff_L : (Lm k - L0 k) * N (omega1 n) ≤ -R - 1 := by
      dsimp only [Lm, L0]
      rw [hlogm, hlog0]
      have hring : ((((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ +
            (Real.log ‖d‖ - (r : ℝ) * Real.log ‖π‖⁻¹)) -
          (((k * (n - 1) : ℕ) : ℝ) * Real.log ‖π‖⁻¹ + 2 * (r : ℝ) * Real.log ‖π‖⁻¹)) *
          N (omega1 n) = N (omega1 n) * (Real.log ‖d‖ - 3 * (r : ℝ) * Real.log ‖π‖⁻¹) := by ring
      rw [hring]
      exact (mul_le_mul_of_nonneg_left (by linarith) hpos.le).trans hdrop
    have he0' := abs_lt.mp he0
    have hem' := abs_lt.mp hem
    linarith

/-- **Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for the
`CAT(0)` Euclidean metric.** -/
theorem btEuclidean_bowditch_failure_proved (hn : 3 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) K,
      btEuclideanDist p (h * q) ≤ btEuclideanDist p q - R ∧
      btEuclideanDist p (h⁻¹ * q) ≤ btEuclideanDist p q - R := by
  let N : (Fin n → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ i : Fin n, (x i) ^ 2)
  have hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x := by
    intro t ht x
    dsimp only [N]
    have hsum : ∑ i : Fin n, (t * x i) ^ 2 = t ^ 2 * ∑ i : Fin n, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Pi.smul_apply, smul_eq_mul, hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x := by
    intro σ x
    dsimp only [N]
    congr 1
    exact Equiv.sum_comp σ fun i ↦ (x i) ^ 2
  have hsum_pos : 0 < ∑ i : Fin n, (omega1 n i) ^ 2 := by
    have hle : (omega1 n ⟨0, by omega⟩) ^ 2 ≤ ∑ i : Fin n, (omega1 n i) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin n ↦ (omega1 n i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
    have h0 : (omega1 n ⟨0, by omega⟩) ^ 2 = 1 := by simp [omega1]
    linarith
  have hpos : 0 < N (omega1 n) := Real.sqrt_pos.mpr hsum_pos
  have hdiff : DifferentiableAt ℝ N (omega1 n) := by
    have hsum_diff : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (x i) ^ 2) (omega1 n) :=
      DifferentiableAt.fun_sum fun i _ ↦ by
        simp_rw [sq]
        exact (differentiableAt_apply i (omega1 n)).mul (differentiableAt_apply i (omega1 n))
    exact (Real.hasDerivAt_sqrt hsum_pos.ne').differentiableAt.comp (omega1 n) hsum_diff
  exact btFinsler_bowditch_failure_proved hn N hpos_hom hperm hpos hdiff h hdeg R

end AsymptoticsAndFinsler

section CombBowditch

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **Universal failure of Bowditch bisector separation on `ℬ(SL_n(K))` (`n ≥ 3`) for the
combinatorial building metric `btCombDist`.** -/
theorem btComb_bowditch_failure_proved (hn : 3 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) K,
      btCombDist p (h * q) ≤ btCombDist p q - R ∧
      btCombDist p (h⁻¹ * q) ≤ btCombDist p q - R := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨π, hπ0, hπ1⟩ := exists_norm_lt_one_pos K
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ0
  have hlogπ : 0 < Real.log ‖π‖⁻¹ := Real.log_pos (one_lt_inv₀ hπ0 |>.mpr hπ1)
  obtain ⟨W', d, hd, hframe⟩ := exists_bowditch_frame hn hπ0 h hdeg
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let Up : Matrix (Fin n) (Fin n) K :=
    ((W'⁻¹ * h⁻¹ * W' : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let Um : Matrix (Fin n) (Fin n) K :=
    ((W'⁻¹ * h * W' : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let Mbound : ℝ := max (maxNorm Up) (‖d‖ * maxNorm Um)
  have hMpos : 0 < Mbound := by
    have hUp_pos : 0 < maxNorm Up := maxNorm_gl_pos hn1 (W'⁻¹ * h⁻¹ * W').toGL
    exact lt_of_lt_of_le hUp_pos (le_max_left _ _)
  obtain ⟨r, hr⟩ := exists_nat_gt ((Real.log Mbound + R) / (3 * Real.log ‖π‖⁻¹))
  have hdrop : Real.log Mbound - 3 * (r : ℝ) * Real.log ‖π‖⁻¹ ≤ -R := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 3 * Real.log ‖π‖⁻¹)).mp hr
    linarith
  let S : Matrix.SpecialLinearGroup (Fin n) K := diagFrameSL hn π hπne r
  obtain ⟨hC0, hCp, hCm⟩ := hframe r
  let Z₀ : Matrix.SpecialLinearGroup (Fin n) K := S
  let Zp : Matrix.SpecialLinearGroup (Fin n) K := S * (W'⁻¹ * h * W')
  let Zm : Matrix.SpecialLinearGroup (Fin n) K := S * (W'⁻¹ * h⁻¹ * W')
  have hSinv_val : ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun j : Fin n ↦
        if j.val = 0 then π ^ (2 * r)
        else if j.val = 1 ∨ j.val = 2 then (π ^ r)⁻¹ else 1 := by
    let Dinv : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun j : Fin n ↦
      if j.val = 0 then π ^ (2 * r)
      else if j.val = 1 ∨ j.val = 2 then (π ^ r)⁻¹ else 1
    have hmul : (S : Matrix (Fin n) (Fin n) K) * Dinv = 1 := by
      change Matrix.diagonal _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i.val = 0
        · simp [Matrix.diagonal, h0, inv_mul_cancel₀ (pow_ne_zero (2 * r) hπne)]
        · by_cases h12 : i.val = 1 ∨ i.val = 2
          · simp [Matrix.diagonal, h0, h12, mul_inv_cancel₀ (pow_ne_zero r hπne)]
          · simp [Matrix.diagonal, h0, h12]
      · simp [Matrix.diagonal, hij]
    have hinv_S : ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (S : Matrix (Fin n) (Fin n) K) = 1 := congrArg Subtype.val (inv_mul_cancel S)
    calc ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            ((S : Matrix (Fin n) (Fin n) K) * Dinv) := by rw [hmul, Matrix.mul_one]
      _ = (((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            (S : Matrix (Fin n) (Fin n) K)) * Dinv := (Matrix.mul_assoc _ _ _).symm
      _ = Dinv := by rw [hinv_S, Matrix.one_mul]
  have hSinv_norm : maxNorm ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (‖π‖ ^ r)⁻¹ := by
    rw [hSinv_val]
    have h1le : (1 : ℝ) ≤ (‖π‖ ^ r)⁻¹ :=
      one_le_inv₀ (pow_pos hπ0 r) |>.mpr (pow_le_one₀ hπ0.le hπ1.le)
    have h2r_le : ‖π‖ ^ (2 * r) ≤ (‖π‖ ^ r)⁻¹ :=
      (pow_le_one₀ hπ0.le hπ1.le).trans h1le
    apply le_antisymm
    · rw [maxNorm_le_iff (inv_nonneg.mpr (pow_nonneg hπ0.le r))]
      intro i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i.val = 0
        · simpa [Matrix.diagonal, h0] using h2r_le
        · by_cases h12 : i.val = 1 ∨ i.val = 2
          · simp [Matrix.diagonal, h0, h12]
          · simpa [Matrix.diagonal, h0, h12] using h1le
      · simp [Matrix.diagonal, hij]
    · have hle := norm_entry_le_maxNorm (Matrix.diagonal fun j : Fin n ↦
          if j.val = 0 then π ^ (2 * r)
          else if j.val = 1 ∨ j.val = 2 then (π ^ r)⁻¹ else 1) ⟨1, by omega⟩ ⟨1, by omega⟩
      simpa [Matrix.diagonal] using hle
  have h1_0 := exteriorMaxNorm_mul_diagStepSL_eq hn1 hπ0 hπ1 Z₀ le_rfl hn1
  have h1_p := exteriorMaxNorm_mul_diagStepSL_eq hn1 hπ0 hπ1 Zp le_rfl hn1
  have h1_m := exteriorMaxNorm_mul_diagStepSL_eq hn1 hπ0 hπ1 Zm le_rfl hn1
  have hDinv_val : ∀ k : ℕ,
      (((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun j : Fin n ↦ if j.val = 0 then π ^ (k * (n - 1)) else (π ^ k)⁻¹ := by
    intro k
    let Dinv : Matrix (Fin n) (Fin n) K :=
      Matrix.diagonal fun j : Fin n ↦ if j.val = 0 then π ^ (k * (n - 1)) else (π ^ k)⁻¹
    have hmul : (diagStepSL hn1 π hπne k : Matrix (Fin n) (Fin n) K) * Dinv = 1 := by
      change Matrix.diagonal _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i.val = 0
        · simp [Matrix.diagonal, h0, inv_mul_cancel₀ (pow_ne_zero _ hπne)]
        · simp [Matrix.diagonal, h0, mul_inv_cancel₀ (pow_ne_zero _ hπne)]
      · simp [Matrix.diagonal, hij]
    have hinv_D : (((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *
        (diagStepSL hn1 π hπne k : Matrix (Fin n) (Fin n) K) = 1 :=
      congrArg Subtype.val (inv_mul_cancel (diagStepSL hn1 π hπne k))
    calc (((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K)
        = (((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *
            ((diagStepSL hn1 π hπne k : Matrix (Fin n) (Fin n) K) * Dinv) := by
            rw [hmul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hinv_D, Matrix.one_mul]
  have hDinv_norm : ∀ k : ℕ,
      maxNorm (((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = (‖π‖ ^ k)⁻¹ := by
    intro k
    rw [hDinv_val k]
    have hle0 : ‖π‖ ^ (k * (n - 1)) ≤ (‖π‖ ^ k)⁻¹ :=
      (pow_le_one₀ hπ0.le hπ1.le).trans
        (one_le_inv₀ (pow_pos hπ0 k) |>.mpr (pow_le_one₀ hπ0.le hπ1.le))
    apply le_antisymm
    · rw [maxNorm_le_iff (inv_nonneg.mpr (pow_nonneg hπ0.le k))]
      intro i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i.val = 0
        · simpa [Matrix.diagonal, h0] using hle0
        · simp [Matrix.diagonal, h0]
      · simp [Matrix.diagonal, hij]
    · have hle := norm_entry_le_maxNorm (Matrix.diagonal fun j : Fin n ↦
          if j.val = 0 then π ^ (k * (n - 1)) else (π ^ k)⁻¹) ⟨1, by omega⟩ ⟨1, by omega⟩
      simpa [Matrix.diagonal] using hle
  obtain ⟨k, hk0, hkp, hkm⟩ := (h1_0.and (h1_p.and h1_m)).exists
  simp only [exteriorMaxNorm_one, col0MinorNorm_one hn1] at hk0 hkp hkm
  let a : Matrix.SpecialLinearGroup (Fin n) K := S * W'⁻¹
  let p : Matrix.SpecialLinearGroup (Fin n) K := a⁻¹
  let q : Matrix.SpecialLinearGroup (Fin n) K := W' * diagStepSL hn1 π hπne k
  have hpq : p⁻¹ * q = Z₀ * diagStepSL hn1 π hπne k := by dsimp [p, q, a, Z₀]; group
  have hphq : p⁻¹ * (h * q) = Zp * diagStepSL hn1 π hπne k := by dsimp [p, q, a, Zp]; group
  have hphiq : p⁻¹ * (h⁻¹ * q) = Zm * diagStepSL hn1 π hπne k := by dsimp [p, q, a, Zm]; group
  have hqp : q⁻¹ * p = (diagStepSL hn1 π hπne k)⁻¹ * Z₀⁻¹ := by dsimp [p, q, a, Z₀]; group
  have hqhp : (h * q)⁻¹ * p = (diagStepSL hn1 π hπne k)⁻¹ * Zp⁻¹ := by dsimp [p, q, a, Zp]; group
  have hqhip : (h⁻¹ * q)⁻¹ * p = (diagStepSL hn1 π hπne k)⁻¹ * Zm⁻¹ := by dsimp [p, q, a, Zm]; group
  have hnorm_qp_ge : (‖π‖ ^ k)⁻¹ * (‖π‖ ^ r)⁻¹ ≤
      maxNorm ((q⁻¹ * p : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [hqp]
    change _ ≤ maxNorm ((((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *
      ((Z₀⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
    rw [hDinv_val k, hSinv_val, Matrix.diagonal_mul_diagonal]
    have h11 := norm_entry_le_maxNorm (Matrix.diagonal fun j : Fin n ↦
        (if j.val = 0 then π ^ (k * (n - 1)) else (π ^ k)⁻¹) *
        (if j.val = 0 then π ^ (2 * r) else if j.val = 1 ∨ j.val = 2 then (π ^ r)⁻¹ else 1))
      ⟨1, by omega⟩ ⟨1, by omega⟩
    simpa [Matrix.diagonal, norm_mul, norm_inv, norm_pow] using h11
  have hnorm_inv_mul : ∀ (U : Matrix (Fin n) (Fin n) K) (Z : Matrix.SpecialLinearGroup (Fin n) K),
      ((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        U * ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) →
      maxNorm (((diagStepSL hn1 π hπne k)⁻¹ * Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤ (‖π‖ ^ k)⁻¹ * (maxNorm U * (‖π‖ ^ r)⁻¹) := by
    intro U Z hZ
    change maxNorm ((((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *
      ((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) ≤ _
    calc maxNorm _ ≤ maxNorm (((diagStepSL hn1 π hπne k)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *
          maxNorm ((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
          maxNorm_mul_le _ _
      _ ≤ (‖π‖ ^ k)⁻¹ * (maxNorm U * (‖π‖ ^ r)⁻¹) := by
          rw [hDinv_norm k, hZ, ← hSinv_norm]
          exact mul_le_mul_of_nonneg_left (maxNorm_mul_le _ _)
            (inv_nonneg.mpr (pow_nonneg hπ0.le k))
  have hnorm_qhp_le : maxNorm (((h * q)⁻¹ * p : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) ≤ (‖π‖ ^ k)⁻¹ * (maxNorm Up * (‖π‖ ^ r)⁻¹) := by
    rw [hqhp]
    exact hnorm_inv_mul Up Zp (by have : Zp⁻¹ = (W'⁻¹ * h⁻¹ * W') * S⁻¹ := by dsimp [Zp]; group
                                  rw [this]; rfl)
  have hnorm_qhip_le : maxNorm (((h⁻¹ * q)⁻¹ * p : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) ≤ (‖π‖ ^ k)⁻¹ * (maxNorm Um * (‖π‖ ^ r)⁻¹) := by
    rw [hqhip]
    exact hnorm_inv_mul Um Zm (by have : Zm⁻¹ = (W'⁻¹ * h * W') * S⁻¹ := by dsimp [Zm]; group
                                  rw [this]; rfl)
  have hpos_kn1 : 0 < (‖π‖ ^ (k * (n - 1)))⁻¹ := inv_pos.mpr (pow_pos hπ0 _)
  have hpos_k : 0 < (‖π‖ ^ k)⁻¹ := inv_pos.mpr (pow_pos hπ0 _)
  have hpos_r : 0 < ‖π‖ ^ r := pow_pos hπ0 r
  have hpos_2r : 0 < (‖π‖ ^ (2 * r))⁻¹ := inv_pos.mpr (pow_pos hπ0 _)
  have hbt0_ge : Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * (‖π‖ ^ (2 * r))⁻¹) +
      Real.log ((‖π‖ ^ k)⁻¹ * (‖π‖ ^ r)⁻¹) ≤ btCombDist p q := by
    unfold btCombDist
    rw [hpq, show maxNorm ((Z₀ * diagStepSL hn1 π hπne k : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = (‖π‖ ^ (k * (n - 1)))⁻¹ * (‖π‖ ^ (2 * r))⁻¹ from hC0 ▸ hk0]
    gcongr
  have hlogπ_neg : Real.log ‖π‖ = -Real.log ‖π‖⁻¹ := by rw [Real.log_inv, neg_neg]
  refine ⟨p, q, ?_, ?_⟩
  · have hbtp_le : btCombDist p (h * q) ≤
        Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * ‖π‖ ^ r) +
        Real.log ((‖π‖ ^ k)⁻¹ * (maxNorm Up * (‖π‖ ^ r)⁻¹)) := by
      unfold btCombDist
      rw [hphq, show maxNorm ((Zp * diagStepSL hn1 π hπne k : Matrix.SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = (‖π‖ ^ (k * (n - 1)))⁻¹ * ‖π‖ ^ r from hCp ▸ hkp]
      gcongr
      exact maxNorm_gl_pos hn1 ((h * q)⁻¹ * p).toGL
    have hdiff : (Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * ‖π‖ ^ r) +
          Real.log ((‖π‖ ^ k)⁻¹ * (maxNorm Up * (‖π‖ ^ r)⁻¹))) -
        (Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * (‖π‖ ^ (2 * r))⁻¹) +
          Real.log ((‖π‖ ^ k)⁻¹ * (‖π‖ ^ r)⁻¹)) ≤ -R := by
      have hUp_pos : 0 < maxNorm Up := maxNorm_gl_pos hn1 (W'⁻¹ * h⁻¹ * W').toGL
      rw [Real.log_mul hpos_kn1.ne' hpos_r.ne',
        Real.log_mul hpos_k.ne' (mul_pos hUp_pos (inv_pos.mpr hpos_r)).ne',
        Real.log_mul hUp_pos.ne' (inv_pos.mpr hpos_r).ne',
        Real.log_mul hpos_kn1.ne' hpos_2r.ne',
        Real.log_mul hpos_k.ne' (inv_pos.mpr hpos_r).ne']
      simp only [Real.log_inv, Real.log_pow]
      rw [hlogπ_neg]
      have hlogUp : Real.log (maxNorm Up) ≤ Real.log Mbound :=
        Real.log_le_log hUp_pos (le_max_left _ _)
      push_cast; linarith
    linarith
  · have hbtm_le : btCombDist p (h⁻¹ * q) ≤
        Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * (‖d‖ * ‖π‖ ^ r)) +
        Real.log ((‖π‖ ^ k)⁻¹ * (maxNorm Um * (‖π‖ ^ r)⁻¹)) := by
      unfold btCombDist
      rw [hphiq, show maxNorm ((Zm * diagStepSL hn1 π hπne k :
          Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (‖π‖ ^ (k * (n - 1)))⁻¹ * (‖d‖ * ‖π‖ ^ r) from hCm ▸ hkm]
      gcongr
      exact maxNorm_gl_pos hn1 ((h⁻¹ * q)⁻¹ * p).toGL
    have hdiff : (Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * (‖d‖ * ‖π‖ ^ r)) +
          Real.log ((‖π‖ ^ k)⁻¹ * (maxNorm Um * (‖π‖ ^ r)⁻¹))) -
        (Real.log ((‖π‖ ^ (k * (n - 1)))⁻¹ * (‖π‖ ^ (2 * r))⁻¹) +
          Real.log ((‖π‖ ^ k)⁻¹ * (‖π‖ ^ r)⁻¹)) ≤ -R := by
      have hUm_pos : 0 < maxNorm Um := maxNorm_gl_pos hn1 (W'⁻¹ * h * W').toGL
      rw [Real.log_mul hpos_kn1.ne' (mul_pos hdn hpos_r).ne',
        Real.log_mul hdn.ne' hpos_r.ne',
        Real.log_mul hpos_k.ne' (mul_pos hUm_pos (inv_pos.mpr hpos_r)).ne',
        Real.log_mul hUm_pos.ne' (inv_pos.mpr hpos_r).ne',
        Real.log_mul hpos_kn1.ne' hpos_2r.ne',
        Real.log_mul hpos_k.ne' (inv_pos.mpr hpos_r).ne']
      simp only [Real.log_inv, Real.log_pow]
      rw [hlogπ_neg]
      have hlogdUm : Real.log ‖d‖ + Real.log (maxNorm Um) ≤ Real.log Mbound := by
        rw [← Real.log_mul hdn.ne' hUm_pos.ne']
        exact Real.log_le_log (mul_pos hdn hUm_pos) (le_max_right _ _)
      push_cast; linarith
    linarith

end CombBowditch

/-- **Universal Bowditch bisector failure on `ℬ(SL_d(K))` for odd-prime-degree `SL₁(D)`.** -/
theorem divisionAlgebra_bt_bowditch_failure_proved {d : ℕ} (hd : Nat.Prime d) (h3 : 3 ≤ d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : D) (hns : x ∉ Set.range (algebraMap F D))
    (hdet : (splitEmbed e x).det = 1) (R : ℝ) :
    let h : Matrix.SpecialLinearGroup (Fin d) K := ⟨splitEmbed e x, hdet⟩
    (∃ p q : Matrix.SpecialLinearGroup (Fin d) K,
      btEuclideanDist p (h * q) ≤ btEuclideanDist p q - R ∧
      btEuclideanDist p (h⁻¹ * q) ≤ btEuclideanDist p q - R) ∧
    (∃ p q : Matrix.SpecialLinearGroup (Fin d) K,
      btCombDist p (h * q) ≤ btCombDist p q - R ∧
      btCombDist p (h⁻¹ * q) ≤ btCombDist p q - R) := by
  intro h
  have hdeg : 3 ≤ (minpoly K (h : Matrix (Fin d) (Fin d) K)).natDegree := by
    have heq : (minpoly K (splitEmbed e x)).natDegree = d :=
      divisionAlgebra_minpoly_deg_eq_prime_proved hd e x hns
    change 3 ≤ (minpoly K (splitEmbed e x)).natDegree
    omega
  exact ⟨btEuclidean_bowditch_failure_proved h3 h hdeg R,
    btComb_bowditch_failure_proved h3 h hdeg R⟩

end PadicMu
end
