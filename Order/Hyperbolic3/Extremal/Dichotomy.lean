/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Minimal-polynomial dichotomy and strict non-attainment over `ℝ` and `ℂ`

This file develops the linear-algebraic primitives (non-eigenvectors for non-scalar matrices,
cyclic vectors achieving the minimal polynomial via primary factorization, basis completion to
`GL_n(K)`), proves the matching upper bounds in degree `2` and degree `≥ 3` polymorphically over
`[RCLike K]` (covering both `ℝ` and `ℂ` simultaneously), and derives the headline theorems
`muF_eq_of_minpoly_deg_two`, `muF_eq_zero_of_three_le_natDegree_minpoly`, and
`muF_lt_frobExtremalRatio`.
-/

@[expose] public section

namespace MuPoly

open Matrix Finset

section LinearAlgebraHelpers

variable {n : ℕ} {K : Type*} [Field K]

/-- Build an element of `GL_n(K)` from an invertible linear map on `Fin n → K`. -/
noncomputable def glOfLinearEquiv (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

lemma glOfLinearEquiv_mulVec (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (x : Fin n → K) :
    ((glOfLinearEquiv e : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x =
      e x := by
  change (LinearMap.toMatrix' e.toLinearMap) *ᵥ x = e x
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- Build an element of `GL_n(K)` sending one linearly independent `n`-tuple `w` to another `y`. -/
noncomputable def glSendBasis (hn : 1 ≤ n) (w y : Fin n → (Fin n → K))
    (hw : LinearIndependent K w) (hy : LinearIndependent K y) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bw := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  let by_ := basisOfLinearIndependentOfCardEqFinrank hy (by simp)
  glOfLinearEquiv (bw.equiv by_ (Equiv.refl (Fin n)))

lemma glSendBasis_mulVec (hn : 1 ≤ n) (w y : Fin n → (Fin n → K))
    (hw : LinearIndependent K w) (hy : LinearIndependent K y) (j : Fin n) :
    ((glSendBasis hn w y hw hy : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ (w j) = y j := by
  unfold glSendBasis
  rw [glOfLinearEquiv_mulVec]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bw := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  let by_ := basisOfLinearIndependentOfCardEqFinrank hy (by simp)
  have hbw : bw j = w j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hw (by simp)) j
  have hby : by_ j = y j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hy (by simp)) j
  rw [← hbw, ← hby]
  exact Module.Basis.equiv_apply bw (b' := by_) (e := Equiv.refl (Fin n)) j

/-- Build an element of `GL_n(K)` whose `j`-th column is `w j`. -/
noncomputable def glOfCols (hn : 1 ≤ n) (w : Fin n → (Fin n → K)) (hw : LinearIndependent K w) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  glSendBasis hn (fun j ↦ Pi.single j (1 : K)) w
    (by
      convert (Pi.basisFun K (Fin n)).linearIndependent using 1
      ext j i
      simp [Pi.basisFun_apply])
    hw

lemma glOfCols_mulVec_single (hn : 1 ≤ n) (w : Fin n → (Fin n → K)) (hw : LinearIndependent K w)
    (j : Fin n) :
    ((glOfCols hn w hw : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1 = w j :=
  glSendBasis_mulVec hn _ w _ hw j

/-- Extend a linearly independent `k`-tuple of vectors in `Fin n → K` to a linearly independent
`n`-tuple agreeing with it on the first `k` indices. -/
lemma exists_extend_linearIndependent {k : ℕ} (v : Fin k → (Fin n → K))
    (hv : LinearIndependent K v) :
    ∃ w : Fin n → (Fin n → K), LinearIndependent K w ∧
      ∀ (j : Fin n) (hj : j.val < k), w j = v ⟨j.val, hj⟩ := by
  classical
  let U : Submodule K (Fin n → K) := Submodule.span K (Set.range v)
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  have hfinU : Module.finrank K U = k := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hfinSum : Module.finrank K U + Module.finrank K V = n := by
    have := Submodule.finrank_add_eq_of_isCompl hUV
    simpa [Module.finrank_fin_fun] using this
  have hkn : k ≤ n := by omega
  have hfinV : Module.finrank K V = n - k := by omega
  let bV : Module.Basis (Fin (n - k)) K V := (Module.finBasis K V).reindex (finCongr hfinV)
  let w : Fin n → (Fin n → K) := fun j ↦
    if hj : j.val < k then v ⟨j.val, hj⟩ else (bV ⟨j.val - k, by omega⟩ : Fin n → K)
  refine ⟨w, ?_, fun j hj ↦ by simp [w, hj]⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let cU : Fin k → K := fun i ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  let cV : Fin (n - k) → K := fun i ↦ c ⟨i.val + k, by omega⟩
  have hsplit : ∑ j : Fin n, c j • w j =
      (∑ i : Fin k, cU i • v i) + (∑ i : Fin (n - k), cV i • (bV i : Fin n → K)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k)]
    congr 1
    · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ _ j₂ _ h
        have hv' : j₁.val = j₂.val := congrArg (Fin.val (n := k)) h
        exact Fin.ext hv'
      · intro i _
        refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩
      · intro j hj
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        simp [w, hlt, cU]
    · refine Finset.sum_bij (fun j hj ↦ ⟨j.val - k, by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 : ¬ j₁.val < k := (Finset.mem_filter.mp hj₁).2
        have h2 : ¬ j₂.val < k := (Finset.mem_filter.mp hj₂).2
        have hv' : j₁.val - k = j₂.val - k := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨i.val + k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ i.val + k < k by omega⟩,
          by ext; dsimp; omega⟩
      · intro j hj
        have hge : ¬ j.val < k := (Finset.mem_filter.mp hj).2
        have hadd : j.val - k + k = j.val := by omega
        simp only [w, hge, ↓reduceDIte, cV]
        congr 2
        ext
        exact hadd.symm
  rw [hsplit] at hc
  have hmemU : ∑ i : Fin k, cU i • v i ∈ U :=
    Submodule.sum_mem U fun i _ ↦ Submodule.smul_mem U _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmemV : ∑ i : Fin (n - k), cV i • (bV i : Fin n → K) ∈ V :=
    Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (bV i).2
  have hU0 : ∑ i : Fin k, cU i • v i = 0 := by
    have hneg : ∑ i : Fin k, cU i • v i = -(∑ i : Fin (n - k), cV i • (bV i : Fin n → K)) :=
      eq_neg_of_add_eq_zero_left hc
    have hmemUV : ∑ i : Fin k, cU i • v i ∈ U ⊓ V := ⟨hmemU, hneg ▸ V.neg_mem hmemV⟩
    rw [hUV.inf_eq_bot, Submodule.mem_bot] at hmemUV
    exact hmemUV
  have hV0 : ∑ i : Fin (n - k), cV i • (bV i : Fin n → K) = 0 := by
    rw [hU0, zero_add] at hc
    exact hc
  have hcU0 : ∀ i : Fin k, cU i = 0 := (Fintype.linearIndependent_iff.mp hv) cU hU0
  have hcV0 : ∀ i : Fin (n - k), cV i = 0 := by
    have hV0' : ∑ i : Fin (n - k), cV i • bV i = 0 := by
      apply Subtype.ext
      simpa using hV0
    exact (Fintype.linearIndependent_iff.mp bV.linearIndependent) cV hV0'
  intro j
  by_cases hj : j.val < k
  · exact hcU0 ⟨j.val, hj⟩
  · have := hcV0 ⟨j.val - k, by omega⟩
    have hadd : j.val - k + k = j.val := by omega
    simpa [cV, Fin.ext_iff, hadd] using this

/-- Any non-scalar matrix (`2 ≤ deg(minpoly K M)`) admits a vector `v` such that `v` and `M *ᵥ v`
are linearly independent. -/
lemma exists_not_eigenvector_of_two_le_natDegree_minpoly (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) K)
    (hdeg : 2 ≤ (minpoly K M).natDegree) :
    ∃ v : Fin n → K, LinearIndependent K ![v, M *ᵥ v] := by
  by_contra hno
  push Not at hno
  have heig : ∀ v : Fin n → K, v ≠ 0 → ∃ c : K, M *ᵥ v = c • v := by
    intro v hv
    have hdep := hno v
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hgsum, i, hgi⟩ := hdep
    have hsum : g 0 • v + g 1 • (M *ᵥ v) = 0 := by
      simpa [Fin.sum_univ_two] using hgsum
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hsum
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
      fin_cases i
      · exact hgi hg0
      · exact hgi h1
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have h1 : g 1 • (M *ᵥ v) = -(g 0 • v) := eq_neg_of_add_eq_zero_right hsum
    have h2 := congrArg ((g 1)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
    exact h2
  let e0 : Fin n → K := Pi.single ⟨0, hn⟩ (1 : K)
  have he0 : e0 ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [e0] at this
  obtain ⟨c0, hc0⟩ := heig e0 he0
  have hall : ∀ v : Fin n → K, M *ᵥ v = c0 • v := by
    intro v
    by_cases hspan : ∃ t : K, v = t • e0
    · obtain ⟨t, rfl⟩ := hspan
      rw [Matrix.mulVec_smul, hc0, smul_comm]
    · have hv : v ≠ 0 := fun h0 ↦ hspan ⟨0, by simp [h0]⟩
      have hsum_ne : v + e0 ≠ 0 := by
        intro h0
        exact hspan ⟨-1, by simpa using eq_neg_of_add_eq_zero_left h0⟩
      obtain ⟨c1, hc1⟩ := heig v hv
      obtain ⟨c2, hc2⟩ := heig (v + e0) hsum_ne
      have hcomb : (c2 - c1) • v + (c2 - c0) • e0 = 0 := by
        have hlin : c2 • (v + e0) = c1 • v + c0 • e0 := by
          rw [← hc2, Matrix.mulVec_add, hc1, hc0]
        rw [smul_add] at hlin
        calc (c2 - c1) • v + (c2 - c0) • e0
            = (c2 • v + c2 • e0) - (c1 • v + c0 • e0) := by module
          _ = 0 := sub_eq_zero.mpr hlin
      have h1eq : c2 - c1 = 0 := by
        by_contra hne
        have hve : v = (-(c2 - c1)⁻¹ * (c2 - c0)) • e0 := by
          have h1 : (c2 - c1) • v = -((c2 - c0) • e0) := eq_neg_of_add_eq_zero_left hcomb
          have h2 := congrArg ((c2 - c1)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, smul_smul, ← neg_smul,
            ← neg_mul] at h2
          exact h2
        exact hspan ⟨-(c2 - c1)⁻¹ * (c2 - c0), hve⟩
      have h0eq : c2 - c0 = 0 := by
        rw [h1eq, zero_smul, zero_add] at hcomb
        exact (smul_eq_zero.mp hcomb).resolve_right he0
      have hc10 : c1 = c0 := by
        have h1 : c2 = c1 := sub_eq_zero.mp h1eq
        have h2 : c2 = c0 := sub_eq_zero.mp h0eq
        rw [← h1, h2]
      rw [hc1, hc10]
  have hM : M = c0 • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hdeg1 : (minpoly K M).natDegree = 1 := by
    rw [hM, minpoly_smul_one hn c0, Polynomial.natDegree_X_sub_C]
  omega

/-- Every matrix `M : Matrix (Fin n) (Fin n) K` has a vector `u` whose `M`-annihilator ideal is
generated by `minpoly K M`. -/
lemma exists_vec_minpoly_dvd_of_aeval_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) K) :
    ∃ u : Fin n → K, ∀ f : Polynomial K,
      (Polynomial.aeval M f) *ᵥ u = 0 → minpoly K M ∣ f := by
  classical
  let m := minpoly K M
  have hm0 : m ≠ 0 := minpoly_matrix_ne_zero M
  let F : Multiset (Polynomial K) := UniqueFactorizationMonoid.normalizedFactors m
  have hFprod : Associated F.prod m := UniqueFactorizationMonoid.prod_normalizedFactors hm0
  let S : Finset (Polynomial K) := F.toFinset
  have hSprod : ∏ p ∈ S, p ^ (F.count p) = F.prod := by
    simpa [S] using (Finset.prod_multiset_count F).symm
  have hSassoc : Associated (∏ p ∈ S, p ^ (F.count p)) m := hSprod ▸ hFprod
  have hSprime : ∀ p ∈ S, Prime p := fun p hp ↦
    UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hSnorm : ∀ p ∈ S, normalize p = p := fun p hp ↦
    UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hSpos : ∀ p ∈ S, 1 ≤ F.count p := fun p hp ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  let q : Polynomial K → Polynomial K := fun p ↦ ∏ r ∈ S.erase p, r ^ (F.count r)
  have hmul_q : ∀ p ∈ S, p ^ (F.count p) * q p = ∏ r ∈ S, r ^ (F.count r) := fun p hp ↦
    Finset.mul_prod_erase S (fun r ↦ r ^ (F.count r)) hp
  have hnot_dvd_q : ∀ p ∈ S, ¬ p ∣ q p := by
    intro p hp hdvd
    have hp' := hSprime p hp
    obtain ⟨r, hr, hpr⟩ := hp'.exists_mem_finset_dvd hdvd
    have hrS : r ∈ S := Finset.mem_of_mem_erase hr
    have hrne : r ≠ p := (Finset.mem_erase.mp hr).1
    have hpr1 : p ∣ r := hp'.dvd_of_dvd_pow hpr
    have hassoc : Associated p r := by
      have hirr := (hSprime r hrS).irreducible
      rcases hirr.dvd_iff.mp hpr1 with hunit | hass
      · exact (hp'.not_isUnit hunit).elim
      · exact hass.symm
    have heq : p = r := by
      rw [← hSnorm p hp, ← hSnorm r hrS]
      exact normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.symm.dvd⟩
    exact hrne heq.symm
  -- For each prime factor `p ∈ S`, pick `w p` witnessing that `q p * p ^ (count p - 1)` does not
  -- annihilate `M`, and define `v p = aeval M (q p) *ᵥ w p`.
  have hex_v : ∀ p : Polynomial K, p ∈ S →
      ∃ v : Fin n → K,
        (Polynomial.aeval M (p ^ (F.count p))) *ᵥ v = 0 ∧
        (Polynomial.aeval M (p ^ (F.count p - 1))) *ᵥ v ≠ 0 ∧
        ∀ r ∈ S, r ≠ p → (Polynomial.aeval M (q r)) *ᵥ v = 0 := by
    intro p hp
    have hnot_ann : Polynomial.aeval M (q p * p ^ (F.count p - 1)) ≠ 0 := by
      intro hann
      have hdvd_m : m ∣ q p * p ^ (F.count p - 1) := minpoly.dvd K M hann
      have hdvd_prod : p ^ (F.count p) * q p ∣ q p * p ^ (F.count p - 1) := by
        rw [hmul_q p hp]
        exact hSassoc.dvd.trans hdvd_m
      have hq0 : q p ≠ 0 := by
        intro hq
        have hzero : (∏ r ∈ S, r ^ (F.count r)) = 0 := by rw [← hmul_q p hp, hq, mul_zero]
        exact hm0 (zero_dvd_iff.mp (hzero ▸ hSassoc.dvd))
      have hdvd_pow : p ^ (F.count p) ∣ p ^ (F.count p - 1) := by
        rw [mul_comm (q p)] at hdvd_prod
        exact (mul_dvd_mul_iff_right hq0).mp hdvd_prod
      have hdeg_p : 1 ≤ p.natDegree := by
        have hirr := (hSprime p hp).irreducible
        have hp0 : p ≠ 0 := (hSprime p hp).ne_zero
        by_contra hlt
        have hd0 : p.natDegree = 0 := by omega
        have hunit : IsUnit p := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          have hc0 : p.coeff 0 ≠ 0 := by
            intro hc
            apply hp0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        exact hirr.not_isUnit hunit
      have hpow0 : p ^ (F.count p - 1) ≠ 0 := pow_ne_zero _ (hSprime p hp).ne_zero
      have hle := Polynomial.natDegree_le_of_dvd hdvd_pow hpow0
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
      have hk := hSpos p hp
      have hstep : (F.count p - 1) * p.natDegree + p.natDegree = F.count p * p.natDegree := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
      omega
    have hex_w : ∃ w : Fin n → K, (Polynomial.aeval M (q p * p ^ (F.count p - 1))) *ᵥ w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnot_ann
      ext i j
      have := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    obtain ⟨w, hw⟩ := hex_w
    refine ⟨(Polynomial.aeval M (q p)) *ᵥ w, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← map_mul, hmul_q p hp]
      have hdvd : m ∣ ∏ r ∈ S, r ^ (F.count r) := hSassoc.symm.dvd
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, map_mul, minpoly.aeval, Matrix.zero_mul, Matrix.zero_mulVec]
    · rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm]
      exact hw
    · intro r hr hrne
      rw [Matrix.mulVec_mulVec, ← map_mul]
      have hmem : p ∈ S.erase r := Finset.mem_erase.mpr ⟨hrne.symm, hp⟩
      have hdvd_qr : p ^ (F.count p) ∣ q r := Finset.dvd_prod_of_mem _ hmem
      have hdvd_prod : ∏ s ∈ S, s ^ (F.count s) ∣ q r * q p := by
        rw [← hmul_q p hp]
        exact mul_dvd_mul_right hdvd_qr (q p)
      have hdvd_m : m ∣ q r * q p := hSassoc.symm.dvd.trans hdvd_prod
      obtain ⟨c, hc⟩ := hdvd_m
      rw [hc, map_mul, minpoly.aeval, Matrix.zero_mul, Matrix.zero_mulVec]
  choose v hv_ann hv_ne hv_orth using hex_v
  let u : Fin n → K := ∑ p ∈ S.attach, v p.1 p.2
  refine ⟨u, fun f hf ↦ ?_⟩
  have hdvd_each : ∀ p ∈ S, p ^ (F.count p) ∣ f := by
    intro p hp
    have hqf_zero : (Polynomial.aeval M (q p * f)) *ᵥ v p hp = 0 := by
      have h1 : (Polynomial.aeval M (q p)) *ᵥ ((Polynomial.aeval M f) *ᵥ u) = 0 := by
        rw [hf, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← map_mul, Matrix.mulVec_sum] at h1
      have h2 : ∑ x ∈ S.attach, (Polynomial.aeval M (q p * f)) *ᵥ v x.1 x.2 =
          (Polynomial.aeval M (q p * f)) *ᵥ v p hp := by
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · intro x _ hxne
          have hxne' : x.1 ≠ p := fun h ↦ hxne (Subtype.ext h)
          rw [mul_comm (q p) f, map_mul, ← Matrix.mulVec_mulVec, hv_orth x.1 x.2 p hp hxne'.symm,
            Matrix.mulVec_zero]
        · intro hnot
          exact (hnot (Finset.mem_attach S ⟨p, hp⟩)).elim
      rw [h2] at h1
      exact h1
    let g := EuclideanDomain.gcd (q p * f) (p ^ (F.count p))
    have hg_zero : (Polynomial.aeval M g) *ᵥ v p hp = 0 := by
      have heq : g = EuclideanDomain.gcdA (q p * f) (p ^ F.count p) * (q p * f) +
          EuclideanDomain.gcdB (q p * f) (p ^ F.count p) * (p ^ F.count p) := by
        dsimp only [g]
        rw [EuclideanDomain.gcd_eq_gcd_ab, mul_comm (q p * f), mul_comm (p ^ F.count p)]
      rw [heq, map_add, Matrix.add_mulVec, map_mul (Polynomial.aeval M) _ (q p * f),
        map_mul (Polynomial.aeval M) _ (p ^ F.count p), ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hqf_zero, hv_ann p hp, Matrix.mulVec_zero, Matrix.mulVec_zero,
        add_zero]
    have hg_dvd_pow : g ∣ p ^ (F.count p) := EuclideanDomain.gcd_dvd_right _ _
    obtain ⟨j, hjle, hassoc⟩ := (dvd_prime_pow (hSprime p hp) (F.count p)).mp hg_dvd_pow
    have hjeq : j = F.count p := by
      by_contra hne
      have hjlt : j ≤ F.count p - 1 := by omega
      have hdvd_pred : g ∣ p ^ (F.count p - 1) :=
        hassoc.dvd.trans (pow_dvd_pow p hjlt)
      obtain ⟨c, hc⟩ := hdvd_pred
      apply hv_ne p hp
      rw [hc, mul_comm g c, map_mul, ← Matrix.mulVec_mulVec, hg_zero, Matrix.mulVec_zero]
    have hpow_dvd_qf : p ^ (F.count p) ∣ q p * f := by
      rw [← hjeq]
      exact hassoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hcop : IsCoprime (p ^ (F.count p)) (q p) :=
      ((hSprime p hp).irreducible.coprime_iff_not_dvd.mpr (hnot_dvd_q p hp)).pow_left
    exact hcop.dvd_of_dvd_mul_left hpow_dvd_qf
  have hcop_pair : Set.Pairwise (S : Set (Polynomial K))
      (fun a b ↦ IsCoprime (a ^ (F.count a)) (b ^ (F.count b))) := by
    intro a ha b hb hab
    have hnot : ¬ a ∣ b := by
      intro hdvd
      have hirr := (hSprime b hb).irreducible
      rcases hirr.dvd_iff.mp hdvd with hunit | hass
      · exact ((hSprime a ha).not_isUnit hunit).elim
      · have heq : a = b := by
          rw [← hSnorm a ha, ← hSnorm b hb]
          exact normalize_eq_normalize_iff.mpr ⟨hass.symm.dvd, hass.dvd⟩
        exact hab heq
    exact (((hSprime a ha).irreducible.coprime_iff_not_dvd.mpr hnot).pow_left).pow_right
  have hdvd_prod : (∏ p ∈ S, p ^ (F.count p)) ∣ f :=
    Finset.prod_dvd_of_coprime hcop_pair hdvd_each
  exact hSassoc.symm.dvd.trans hdvd_prod

/-- If `3 ≤ (minpoly K M).natDegree`, there exists `u : Fin n → K` such that `u`, `M *ᵥ u`, and
`M *ᵥ (M *ᵥ u)` are linearly independent. -/
lemma exists_linIndep_three_of_three_le_natDegree_minpoly (M : Matrix (Fin n) (Fin n) K)
    (hdeg : 3 ≤ (minpoly K M).natDegree) :
    ∃ u : Fin n → K, LinearIndependent K ![u, M *ᵥ u, M *ᵥ (M *ᵥ u)] := by
  obtain ⟨u, hu⟩ := exists_vec_minpoly_dvd_of_aeval_mulVec_eq_zero M
  refine ⟨u, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let f : Polynomial K :=
    Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 2) * Polynomial.X ^ 2
  have hf_ann : (Polynomial.aeval M f) *ᵥ u = 0 := by
    have h1 : Polynomial.aeval M f =
        c 0 • (1 : Matrix (Fin n) (Fin n) K) + c 1 • M + c 2 • M ^ 2 := by
      simp [f, Algebra.algebraMap_eq_smul_one]
    rw [h1, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sq, ← Matrix.mulVec_mulVec]
    simpa [Fin.sum_univ_three] using hc
  have hdvd : minpoly K M ∣ f := hu f hf_ann
  have hf0 : f = 0 := by
    by_contra hne
    have hle : (minpoly K M).natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hfdeg : f.natDegree ≤ 2 := by
      dsimp [f]
      compute_degree!
    omega
  intro i
  fin_cases i
  · have := congrArg (fun p : Polynomial K ↦ p.coeff 0) hf0
    simpa [f] using this
  · have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hf0
    simpa [f] using this
  · have := congrArg (fun p : Polynomial K ↦ p.coeff 2) hf0
    simpa [f] using this

end LinearAlgebraHelpers

section ScalingHelper

variable {n : ℕ} {K : Type*} [RCLike K]

/-- Diagonal scaling matrix `diag(M, 1, …, 1) ∈ GL_n(K)` for `M > 0`. -/
noncomputable def diagFirstGL (_hn : 1 ≤ n) (M : ℝ) (hM : 0 < M) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.diagonal (fun j : Fin n ↦ if j.val = 0 then (M : K) else 1)
  inv := Matrix.diagonal (fun j : Fin n ↦ if j.val = 0 then ((M⁻¹ : ℝ) : K) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with j
    split_ifs
    · rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hM.ne', RCLike.ofReal_one]
    · simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with j
    split_ifs
    · rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hM.ne', RCLike.ofReal_one]
    · simp

/-- Exact Frobenius norm squared of `A * diag(M, 1, …, 1)`: column 0 scales by `M²` while all
other columns remain unchanged. -/
lemma frobNorm_mul_diagFirstGL_sq (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K)
    (M : ℝ) (hM : 0 < M) :
    frobNorm (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K)) ^ 2 =
      M ^ 2 * (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) +
      ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2 := by
  rw [frobNorm_sq, Finset.sum_comm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [diagFirstGL, Matrix.mul_diagonal, Matrix.mulVec_single, norm_mul, mul_pow,
      Real.norm_of_nonneg hM.le, mul_comm]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [diagFirstGL, Matrix.mul_diagonal, hj0]

/-- Lower bound on `frobNorm (A * diag(M, 1, …, 1))` from column 0 alone. -/
lemma frobNorm_mul_diagFirstGL_ge_col0 (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K)
    (M : ℝ) (hM : 0 < M) :
    M * Real.sqrt (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) ≤
      frobNorm (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K)) := by
  have hsq := frobNorm_mul_diagFirstGL_sq hn A M hM
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcol : 0 ≤ ∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (M * Real.sqrt (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2)) ^ 2 ≤
      frobNorm (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcol, hsq]
    linarith
  nlinarith [mul_nonneg hM.le (Real.sqrt_nonneg (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2)),
    frobNorm_nonneg (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K))]

/-- Upper bound on `frobNorm (A * diag(M, 1, …, 1))` via `√(a + b) ≤ √a + √b`. -/
lemma frobNorm_mul_diagFirstGL_le (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K)
    (M : ℝ) (hM : 0 < M) :
    frobNorm (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K)) ≤
      M * Real.sqrt (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) +
      Real.sqrt (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2) := by
  have hsq := frobNorm_mul_diagFirstGL_sq hn A M hM
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcol : 0 ≤ ∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : frobNorm (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K)) ^ 2 ≤
      (M * Real.sqrt (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) +
        Real.sqrt (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2)) ^ 2 := by
    rw [hsq, add_sq, mul_pow, Real.sq_sqrt hcol, Real.sq_sqrt hrest]
    nlinarith [mul_nonneg hM.le
        (Real.sqrt_nonneg (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2)),
      Real.sqrt_nonneg (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2)]
  nlinarith [frobNorm_nonneg (A * (diagFirstGL (K := K) hn M hM : Matrix (Fin n) (Fin n) K)),
    mul_nonneg hM.le
      (Real.sqrt_nonneg (∑ i : Fin n, ‖(A *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2)),
    Real.sqrt_nonneg
      (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A i j‖ ^ 2)]

/-- Given `a, B ∈ GL_n(K)` whose column-0 norms satisfy `‖(a h B) e₀‖ ≤ c * ‖(a B) e₀‖` and
`‖(a h⁻¹ B) e₀‖ ≤ c * ‖(a B) e₀‖`, sending `M → ∞` in `b_M = B * diag(M, 1, …, 1)` yields
`μ_F(h) ≤ c`. -/
lemma muF_le_of_col0_bound (hn : 1 ≤ n) (h a B : Matrix.GeneralLinearGroup (Fin n) K)
    {c : ℝ}
    (h1 : Real.sqrt (∑ i : Fin n, ‖(((a * h * B : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) ≤
      c * Real.sqrt (∑ i : Fin n, ‖(((a * B : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2))
    (h2 : Real.sqrt (∑ i : Fin n, ‖(((a * h⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) ≤
      c * Real.sqrt (∑ i : Fin n, ‖(((a * B : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2)) :
    muF h ≤ c := by
  let A0 : Matrix (Fin n) (Fin n) K := (a * B : Matrix.GeneralLinearGroup (Fin n) K)
  let A1 : Matrix (Fin n) (Fin n) K := (a * h * B : Matrix.GeneralLinearGroup (Fin n) K)
  let A2 : Matrix (Fin n) (Fin n) K := (a * h⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) K)
  let d0 := Real.sqrt (∑ i : Fin n, ‖(A0 *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2)
  have hd0_pos : 0 < d0 := by
    apply Real.sqrt_pos.mpr
    have hvne : A0 *ᵥ Pi.single ⟨0, hn⟩ (1 : K) ≠ 0 := by
      intro hz
      have hmul := congrArg (((a * B)⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1 *ᵥ ·) hz
      rw [Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      have := congrFun hmul ⟨0, hn⟩
      simp at this
    obtain ⟨i0, hi0⟩ : ∃ i0, (A0 *ᵥ Pi.single ⟨0, hn⟩ (1 : K)) i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvne (funext hall)
    have hpos_i0 : 0 < ‖(A0 *ᵥ Pi.single ⟨0, hn⟩ (1 : K)) i0‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hi0)
    exact lt_of_lt_of_le hpos_i0
      (Finset.single_le_sum (f := fun i ↦ ‖(A0 *ᵥ Pi.single ⟨0, hn⟩ (1 : K)) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i0))
  let R1 := Real.sqrt (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A1 i j‖ ^ 2)
  let R2 := Real.sqrt (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∑ i : Fin n, ‖A2 i j‖ ^ 2)
  apply muF_le_of_forall_pos
  intro ε hε
  let M : ℝ := max 1 ((max R1 R2 + 1) / (ε * d0))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let D := diagFirstGL (K := K) hn M hM
  refine ⟨a, B * D, ?_⟩
  unfold frobExtremalRatio
  have hden_pos : 0 < frobNorm ((a * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := frobNorm_gl_pos hn _
  have hden_ge : M * d0 ≤ frobNorm ((a * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := by
    have heq : ((a * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        A0 * (D : Matrix (Fin n) (Fin n) K) := by
      simp [A0, Units.val_mul, Matrix.mul_assoc]
    rw [heq]
    exact frobNorm_mul_diagFirstGL_ge_col0 hn A0 M hM
  have hnum1 : frobNorm ((a * h * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) ≤ M * (c * d0) + R1 := by
    have heq : ((a * h * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = A1 * (D : Matrix (Fin n) (Fin n) K) := by
      simp [A1, Units.val_mul, Matrix.mul_assoc]
    rw [heq]
    have hle := frobNorm_mul_diagFirstGL_le hn A1 M hM
    nlinarith [h1, hM]
  have hnum2 : frobNorm ((a * h⁻¹ * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) ≤ M * (c * d0) + R2 := by
    have heq : ((a * h⁻¹ * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = A2 * (D : Matrix (Fin n) (Fin n) K) := by
      simp [A2, Units.val_mul, Matrix.mul_assoc]
    rw [heq]
    have hle := frobNorm_mul_diagFirstGL_le hn A2 M hM
    nlinarith [h2, hM]
  have hR : max R1 R2 ≤ ε * (M * d0) := by
    have hMge : (max R1 R2 + 1) / (ε * d0) ≤ M := le_max_right _ _
    have hprod : max R1 R2 + 1 ≤ M * (ε * d0) := (div_le_iff₀ (mul_pos hε hd0_pos)).mp hMge
    linarith
  rw [div_le_iff₀ hden_pos]
  have hmax_le : max
      (frobNorm ((a * h * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K))
      (frobNorm ((a * h⁻¹ * (B * D) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) ≤ (c + ε) * (M * d0) := by
    refine max_le ?_ ?_
    · have : R1 ≤ max R1 R2 := le_max_left _ _
      linarith
    · have : R2 ≤ max R1 R2 := le_max_right _ _
      linarith
  have hc_nonneg : 0 ≤ c := by
    have hnon : 0 ≤ Real.sqrt (∑ i : Fin n, ‖(A1 *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith [h1, hd0_pos]
  have hce_nonneg : 0 ≤ c + ε := by linarith
  exact le_trans hmax_le (mul_le_mul_of_nonneg_left hden_ge hce_nonneg)

end ScalingHelper

section UpperBounds

variable {n : ℕ} {K : Type*} [RCLike K]

/-- **Degree-2 upper bound over `ℝ` or `ℂ`.** If `minpoly K h = X² - s X + p`, then
`μ_F(h) ≤ ‖s‖ / (1 + ‖p‖)`. -/
lemma muF_le_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    muF h ≤ ‖s‖ / (1 + ‖p‖) := by
  have hp : p ≠ 0 := coeff_zero_ne_zero_of_minpoly_quad hn h hm
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hid := add_smul_inv_eq_of_minpoly_quad hm
  have hdeg2 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 2 := by
    rw [hm]
    compute_degree!
  obtain ⟨v, hv⟩ := exists_not_eigenvector_of_two_le_natDegree_minpoly hn
    (h : Matrix (Fin n) (Fin n) K) (by omega)
  have h2n : 2 ≤ n := by
    have hle := hv.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hle
  by_cases hs : s = 0
  · -- Trace-zero case `s = 0`: `h⁻¹ v = (-p⁻¹) • h v`, squash `h v` by `ε`.
    rw [hs, norm_zero, zero_div]
    obtain ⟨w, hw, hw01⟩ :=
      exists_extend_linearIndependent ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v] hv
    have hw0 : w ⟨0, hn⟩ = v := by simpa using hw01 ⟨0, hn⟩ (by change 0 < 2; omega)
    have hw1 : w ⟨1, h2n⟩ = (h : Matrix (Fin n) (Fin n) K) *ᵥ v := by
      simpa using hw01 ⟨1, h2n⟩ (by change 1 < 2; omega)
    have hinv_v : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
        (-p⁻¹) • ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
      have h0 : (h : Matrix (Fin n) (Fin n) K) *ᵥ v +
          p • (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ v) = 0 := by
        have := congrArg (· *ᵥ v) hid
        simpa [hs, Matrix.add_mulVec, Matrix.smul_mulVec] using this
      have h1 : p • (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) =
          -((h : Matrix (Fin n) (Fin n) K) *ᵥ v) := eq_neg_of_add_eq_zero_right h0
      have h2 := congrArg (p⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hp, one_smul, smul_neg, ← neg_smul] at h2
      exact h2
    have hle_eps : ∀ ε > 0, muF h ≤ ε * max 1 ‖p‖⁻¹ := by
      intro ε hε
      let y : Fin n → (Fin n → K) := fun j ↦
        if j.val = 1 then (ε : K) • Pi.single j (1 : K) else Pi.single j (1 : K)
      have hy : LinearIndependent K y := by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        have hcj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, y] at hcj
        have hsum : ∑ k : Fin n, c k * (if k.val = 1 then (ε : K) • Pi.single k (1 : K)
            else Pi.single k (1 : K)) j =
            c j * (if j.val = 1 then (ε : K) else 1) := by
          rw [Finset.sum_eq_single j]
          · split_ifs <;> simp
          · intro k _ hkj
            split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hkj)]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum] at hcj
        have hne : (if j.val = 1 then (ε : K) else 1) ≠ 0 := by
          split_ifs
          · exact_mod_cast hε.ne'
          · exact one_ne_zero
        exact (mul_eq_zero.mp hcj).resolve_right hne
      let a := glSendBasis hn w y hw hy
      let B := glOfCols hn w hw
      have haB0 : (((a * B : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          Pi.single ⟨0, hn⟩ 1) = Pi.single ⟨0, hn⟩ (1 : K) := by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, glOfCols_mulVec_single, glSendBasis_mulVec]
        simp [y]
      have hahB0 : (((a * h * B : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) =
          (ε : K) • Pi.single ⟨1, h2n⟩ (1 : K) := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, glOfCols_mulVec_single, hw0, ← hw1, glSendBasis_mulVec]
        simp [y]
      have hahinvB0 : (((a * h⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) =
          ((-p⁻¹) * (ε : K)) • Pi.single ⟨1, h2n⟩ (1 : K) := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, glOfCols_mulVec_single, hw0, hinv_v, Matrix.mulVec_smul,
          ← hw1, glSendBasis_mulVec]
        simp only [y, ↓reduceIte]
        rw [smul_smul]
      have hnorm_single : ∀ (k : Fin n) (t : K),
          Real.sqrt (∑ i : Fin n, ‖(t • Pi.single k (1 : K) : Fin n → K) i‖ ^ 2) = ‖t‖ := by
        intro k t
        have hsum : ∑ i : Fin n, ‖(t • Pi.single k (1 : K) : Fin n → K) i‖ ^ 2 = ‖t‖ ^ 2 := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [Pi.single_eq_of_ne hik]
          · intro h; exact (h (Finset.mem_univ k)).elim
        rw [hsum, Real.sqrt_sq (norm_nonneg t)]
      apply muF_le_of_col0_bound hn h a B
      · rw [haB0, hahB0]
        have h0' :
            Real.sqrt (∑ i : Fin n, ‖(Pi.single ⟨0, hn⟩ (1 : K) : Fin n → K) i‖ ^ 2) = 1 := by
          simpa using hnorm_single ⟨0, hn⟩ 1
        rw [h0', hnorm_single, RCLike.norm_ofReal, abs_of_pos hε, mul_one]
        exact le_mul_of_one_le_right hε.le (le_max_left _ _)
      · rw [haB0, hahinvB0]
        have h0' :
            Real.sqrt (∑ i : Fin n, ‖(Pi.single ⟨0, hn⟩ (1 : K) : Fin n → K) i‖ ^ 2) = 1 := by
          simpa using hnorm_single ⟨0, hn⟩ 1
        rw [h0', hnorm_single, norm_mul, norm_neg, norm_inv, RCLike.norm_ofReal, abs_of_pos hε,
          mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
    by_contra hpos
    push Not at hpos
    have hm_pos : 0 < max (1 : ℝ) ‖p‖⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hle := hle_eps (muF h / (2 * max 1 ‖p‖⁻¹)) (div_pos hpos (by positivity))
    have hsimp : muF h / (2 * max 1 ‖p‖⁻¹) * max 1 ‖p‖⁻¹ = muF h / 2 := by
      field_simp [hm_pos.ne']
    rw [hsimp] at hle
    linarith
  · -- Nonzero trace case `s ≠ 0`: put `η = p / ‖p‖`, `w₀ = h v`, `w₁ = η • h⁻¹ v`.
    let η : K := p / (‖p‖ : K)
    have hη_norm : ‖η‖ = 1 := by
      simp [η, norm_div, div_self hp_pos.ne']
    have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη_norm]; exact one_ne_zero)
    let w0 : Fin n → K := (h : Matrix (Fin n) (Fin n) K) *ᵥ v
    let w1 : Fin n → K := η • (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v)
    have hcomb : w0 + (‖p‖ : K) • w1 = s • v := by
      have h1 := congrArg (· *ᵥ v) hid
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      have hmul : (‖p‖ : K) * η = p := by
        dsimp [η]
        have hpK : (‖p‖ : K) ≠ 0 := by exact_mod_cast hp_pos.ne'
        exact mul_div_cancel₀ p hpK
      dsimp [w0, w1]
      rw [smul_smul, hmul]
      exact h1
    have hw01_li : LinearIndependent K ![w0, w1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • w0 + c 1 • w1 = 0 := by simpa [Fin.sum_univ_two] using hc
      -- Eliminate `w1` using `‖p‖ • w1 = s • v - w0`.
      have hmul_p := congrArg ((‖p‖ : K) • ·) hsum
      have hw1_sub : (‖p‖ : K) • w1 = s • v - w0 := eq_sub_of_add_eq' hcomb
      rw [smul_add, smul_comm (‖p‖ : K) (c 1) w1, hw1_sub,
        smul_sub, smul_smul, smul_zero] at hmul_p
      have hlin : (c 1 * s) • v + ((‖p‖ : K) * c 0 - c 1) • w0 = 0 := by
        have hmul_p' : ((‖p‖ : K) * c 0) • w0 + ((c 1 * s) • v - c 1 • w0) = 0 := by
          simpa only [smul_smul] using hmul_p
        calc (c 1 * s) • v + ((‖p‖ : K) * c 0 - c 1) • w0
            = ((‖p‖ : K) * c 0) • w0 + ((c 1 * s) • v - c 1 • w0) := by module
          _ = 0 := hmul_p'
      have hcoeff := (Fintype.linearIndependent_iff.mp hv) ![c 1 * s, (‖p‖ : K) * c 0 - c 1]
        (by simpa [Fin.sum_univ_two, w0] using hlin)
      have hc1s : c 1 * s = 0 := hcoeff 0
      have hc1 : c 1 = 0 := (mul_eq_zero.mp hc1s).resolve_right hs
      have hc0p : (‖p‖ : K) * c 0 - c 1 = 0 := hcoeff 1
      rw [hc1, sub_zero] at hc0p
      have hpK : (‖p‖ : K) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0p).resolve_left hpK
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    obtain ⟨w, hw, hw_eq⟩ := exists_extend_linearIndependent ![w0, w1] hw01_li
    have hw_at0 : w ⟨0, hn⟩ = w0 := by simpa using hw_eq ⟨0, hn⟩ (by change 0 < 2; omega)
    have hw_at1 : w ⟨1, h2n⟩ = w1 := by simpa using hw_eq ⟨1, h2n⟩ (by change 1 < 2; omega)
    -- Replace `w 0` by `v` to form a second basis `u_bas`.
    let u_bas : Fin n → (Fin n → K) := fun j ↦ if j.val = 0 then v else w j
    have hu_li : LinearIndependent K u_bas := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hv_expr : v = s⁻¹ • w ⟨0, hn⟩ + (s⁻¹ * (‖p‖ : K)) • w ⟨1, h2n⟩ := by
        rw [hw_at0, hw_at1]
        have := congrArg (s⁻¹ • ·) hcomb
        rw [smul_add, inv_smul_smul₀ hs, smul_smul] at this
        exact this.symm
      let c' : Fin n → K := fun j ↦
        if j.val = 0 then c ⟨0, hn⟩ * s⁻¹
        else if j.val = 1 then c j + c ⟨0, hn⟩ * (s⁻¹ * (‖p‖ : K))
        else c j
      have hsum_eq : ∑ j : Fin n, c' j • w j = ∑ j : Fin n, c j • u_bas j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
        have h1mem : (⟨1, h2n⟩ : Fin n) ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) :=
          Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
        have hrest : ∑ x ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).erase (⟨1, h2n⟩ : Fin n),
              c' x • w x =
            ∑ x ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).erase (⟨1, h2n⟩ : Fin n),
              c x • u_bas x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx1 : x.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
          have hx0 : x.val ≠ 0 := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 (Fin.ext h)
          simp [c', u_bas, hx0, hx1]
        rw [hrest]
        simp only [c', u_bas, ↓reduceIte, one_ne_zero]
        rw [hv_expr, smul_add, smul_smul, smul_smul, add_smul]
        abel
      have hc'0 : ∀ j : Fin n, c' j = 0 :=
        (Fintype.linearIndependent_iff.mp hw) c' (hsum_eq.trans hc)
      have hc0 : c ⟨0, hn⟩ = 0 := by
        have := hc'0 ⟨0, hn⟩
        simp only [c', ↓reduceIte] at this
        exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero hs)
      intro j
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, hn⟩ := Fin.ext hj0
        rwa [this]
      · by_cases hj1 : j.val = 1
        · have := hc'0 j
          simp only [c', hj1, ↓reduceIte, hc0, zero_mul, add_zero] at this
          exact this
        · have := hc'0 j
          simp only [c', hj0, hj1, ↓reduceIte] at this
          exact this
    have hle_delta : ∀ δ > 0, muF h ≤ Real.sqrt (1 + δ ^ 2) * (‖s‖ / (1 + ‖p‖)) := by
      intro δ hδ
      let y : Fin n → (Fin n → K) := fun j ↦
        if j.val = 1 then Pi.single ⟨0, hn⟩ (1 : K) + (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)
        else Pi.single j (1 : K)
      have hy : LinearIndependent K y := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h1 : c ⟨1, h2n⟩ = 0 := by
          have h := congrFun hc ⟨1, h2n⟩
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, y] at h
          have hsum : ∑ k : Fin n, c k * (if k.val = 1 then
              Pi.single ⟨0, hn⟩ (1 : K) + (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)
              else Pi.single k (1 : K)) ⟨1, h2n⟩ = c ⟨1, h2n⟩ * (δ : K) := by
            rw [Finset.sum_eq_single ⟨1, h2n⟩]
            · simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne (show (⟨1, h2n⟩ : Fin n) ≠ ⟨0, hn⟩ by simp [Fin.ext_iff]),
                zero_add, smul_eq_mul, mul_one]
            · intro k _ hk1
              have hkv : k.val ≠ 1 := fun hv' ↦ hk1 (Fin.ext hv')
              simp [hkv, Pi.single_eq_of_ne (Ne.symm hk1)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          rw [hsum] at h
          have hδK : (δ : K) ≠ 0 := by exact_mod_cast hδ.ne'
          exact (mul_eq_zero.mp h).resolve_right hδK
        intro j
        by_cases hj1 : j.val = 1
        · exact (Fin.ext hj1 : j = ⟨1, h2n⟩) ▸ h1
        · have h := congrFun hc j
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, y] at h
          have hsum : ∑ k : Fin n, c k * (if k.val = 1 then
              Pi.single ⟨0, hn⟩ (1 : K) + (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)
              else Pi.single k (1 : K)) j = c j := by
            rw [Finset.sum_eq_single j]
            · simp [hj1]
            · intro k _ hkj
              by_cases hk1 : k.val = 1
              · have hk_eq : k = ⟨1, h2n⟩ := Fin.ext hk1
                rw [hk_eq, h1, zero_mul]
              · simp [hk1, Pi.single_eq_of_ne (Ne.symm hkj)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          rwa [hsum] at h
      let a := glSendBasis hn w y hw hy
      let B := glOfCols hn u_bas hu_li
      have haB0 : (((a * B : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          Pi.single ⟨0, hn⟩ 1) =
          s⁻¹ • (((1 + ‖p‖ : ℝ) : K) • Pi.single ⟨0, hn⟩ (1 : K) +
            ((‖p‖ * δ : ℝ) : K) • Pi.single ⟨1, h2n⟩ (1 : K)) := by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, glOfCols_mulVec_single]
        simp only [u_bas, ↓reduceIte]
        have hv_eq : v = s⁻¹ • (w ⟨0, hn⟩ + (‖p‖ : K) • w ⟨1, h2n⟩) := by
          rw [hw_at0, hw_at1, hcomb, smul_smul, inv_mul_cancel₀ hs, one_smul]
        rw [hv_eq, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          glSendBasis_mulVec, glSendBasis_mulVec]
        have hy0 : y ⟨0, hn⟩ = Pi.single ⟨0, hn⟩ (1 : K) := by simp [y]
        have hy1 : y ⟨1, h2n⟩ = Pi.single ⟨0, hn⟩ (1 : K) +
            (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K) := by simp [y]
        rw [hy0, hy1, RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_mul]
        module
      have hahB0 : (((a * h * B : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) = Pi.single ⟨0, hn⟩ (1 : K) := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, glOfCols_mulVec_single]
        simp only [u_bas, ↓reduceIte]
        change ((a : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w0 = _
        rw [← hw_at0, glSendBasis_mulVec]
        simp [y]
      have hahinvB0 : (((a * h⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) =
          η⁻¹ • (Pi.single ⟨0, hn⟩ (1 : K) + (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)) := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, glOfCols_mulVec_single]
        simp only [u_bas, ↓reduceIte]
        have hinv_eq : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ v = η⁻¹ • w ⟨1, h2n⟩ := by
          rw [hw_at1]
          dsimp [w1]
          rw [smul_smul, inv_mul_cancel₀ hη_ne, one_smul]
        rw [hinv_eq, Matrix.mulVec_smul, glSendBasis_mulVec]
        simp [y]
      have h01_ne : (⟨0, hn⟩ : Fin n) ≠ ⟨1, h2n⟩ := by simp [Fin.ext_iff]
      have hd0_ge : (1 + ‖p‖) / ‖s‖ ≤
          Real.sqrt (∑ i : Fin n, ‖(((a * B : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) := by
        rw [haB0]
        have hterm0 : ‖(s⁻¹ • (((1 + ‖p‖ : ℝ) : K) • Pi.single ⟨0, hn⟩ (1 : K) +
            ((‖p‖ * δ : ℝ) : K) • Pi.single ⟨1, h2n⟩ (1 : K)) : Fin n → K) ⟨0, hn⟩‖ ^ 2 =
            ((1 + ‖p‖) / ‖s‖) ^ 2 := by
          have hnorm1p : ‖((1 + ‖p‖ : ℝ) : K)‖ = 1 + ‖p‖ := by
            rw [RCLike.norm_ofReal, abs_of_pos (by linarith)]
          simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h01_ne, smul_eq_mul, mul_one, mul_zero, add_zero, norm_mul,
            norm_inv, hnorm1p, div_eq_inv_mul]
        have hle : ((1 + ‖p‖) / ‖s‖) ^ 2 ≤
            ∑ i : Fin n, ‖(s⁻¹ • (((1 + ‖p‖ : ℝ) : K) • Pi.single ⟨0, hn⟩ (1 : K) +
              ((‖p‖ * δ : ℝ) : K) • Pi.single ⟨1, h2n⟩ (1 : K)) : Fin n → K) i‖ ^ 2 := by
          rw [← hterm0]
          exact Finset.single_le_sum
            (f := fun i ↦ ‖(s⁻¹ • (((1 + ‖p‖ : ℝ) : K) • Pi.single ⟨0, hn⟩ (1 : K) +
              ((‖p‖ * δ : ℝ) : K) • Pi.single ⟨1, h2n⟩ (1 : K)) : Fin n → K) i‖ ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
        have hnn : 0 ≤ (1 + ‖p‖) / ‖s‖ := div_nonneg (by linarith) (norm_nonneg s)
        simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hle
      have hn1_eq : Real.sqrt (∑ i : Fin n, ‖(((a * h * B : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) = 1 := by
        rw [hahB0]
        have hsum : ∑ i : Fin n, ‖(Pi.single ⟨0, hn⟩ (1 : K) : Fin n → K) i‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro i _ hi0; simp [Pi.single_eq_of_ne hi0]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        rw [hsum, Real.sqrt_one]
      have hn2_eq : Real.sqrt (∑ i : Fin n, ‖(((a * h⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) i‖ ^ 2) = Real.sqrt (1 + δ ^ 2) := by
        rw [hahinvB0]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
        have h1mem : (⟨1, h2n⟩ : Fin n) ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) :=
          Finset.mem_erase.mpr ⟨h01_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).erase (⟨1, h2n⟩ : Fin n),
            ‖(η⁻¹ • (Pi.single ⟨0, hn⟩ (1 : K) + (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)) :
              Fin n → K) i‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi1 : i ≠ ⟨1, h2n⟩ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1]
        rw [hrest, add_zero]
        have hterm0 : ‖(η⁻¹ • (Pi.single ⟨0, hn⟩ (1 : K) +
            (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)) : Fin n → K) ⟨0, hn⟩‖ ^ 2 = 1 := by
          simp [norm_inv, hη_norm]
        have hterm1 : ‖(η⁻¹ • (Pi.single ⟨0, hn⟩ (1 : K) +
            (δ : K) • Pi.single ⟨1, h2n⟩ (1 : K)) : Fin n → K) ⟨1, h2n⟩‖ ^ 2 = δ ^ 2 := by
          simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h01_ne.symm, zero_add, smul_eq_mul, mul_one, norm_mul, norm_inv,
            hη_norm, inv_one, one_mul, RCLike.norm_ofReal, sq_abs]
        rw [hterm0, hterm1]
      have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      have hden_pos : 0 < 1 + ‖p‖ := by linarith
      have hratio_nonneg : 0 ≤ ‖s‖ / (1 + ‖p‖) := div_nonneg hs_pos.le hden_pos.le
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (1 + δ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hprod : ‖s‖ / (1 + ‖p‖) * ((1 + ‖p‖) / ‖s‖) = 1 := by
        field_simp [hs_pos.ne', hden_pos.ne']
      apply muF_le_of_col0_bound hn h a B
      · rw [hn1_eq]
        calc (1 : ℝ) ≤ Real.sqrt (1 + δ ^ 2) := hsq1
          _ = Real.sqrt (1 + δ ^ 2) * (‖s‖ / (1 + ‖p‖)) * ((1 + ‖p‖) / ‖s‖) := by
              rw [mul_assoc, hprod, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hd0_ge (mul_nonneg (Real.sqrt_nonneg _) hratio_nonneg)
      · rw [hn2_eq]
        calc Real.sqrt (1 + δ ^ 2)
            = Real.sqrt (1 + δ ^ 2) * (‖s‖ / (1 + ‖p‖)) * ((1 + ‖p‖) / ‖s‖) := by
              rw [mul_assoc, hprod, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hd0_ge (mul_nonneg (Real.sqrt_nonneg _) hratio_nonneg)
    -- Let `δ → 0` using `√(1 + δ²) ≤ 1 + δ`.
    by_contra hgt
    push Not at hgt
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hden_pos : 0 < 1 + ‖p‖ := by linarith
    have hr_pos : 0 < ‖s‖ / (1 + ‖p‖) := div_pos hs_pos hden_pos
    let δ : ℝ := (muF h - ‖s‖ / (1 + ‖p‖)) / (2 * (‖s‖ / (1 + ‖p‖)))
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    have hle := hle_delta δ hδ
    have hsqrt_le : Real.sqrt (1 + δ ^ 2) ≤ 1 + δ := by
      have : 1 + δ ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
      calc Real.sqrt (1 + δ ^ 2) ≤ Real.sqrt ((1 + δ) ^ 2) := Real.sqrt_le_sqrt this
        _ = 1 + δ := Real.sqrt_sq (by linarith)
    have hbound : Real.sqrt (1 + δ ^ 2) * (‖s‖ / (1 + ‖p‖)) ≤
        (1 + δ) * (‖s‖ / (1 + ‖p‖)) := mul_le_mul_of_nonneg_right hsqrt_le hr_pos.le
    have hcalc : (1 + δ) * (‖s‖ / (1 + ‖p‖)) = (muF h + ‖s‖ / (1 + ‖p‖)) / 2 := by
      dsimp [δ]
      field_simp [hr_pos.ne']
      ring
    linarith

/-- **Degree-`≥ 3` vanishing over `ℝ` or `ℂ`.** If `3 ≤ (minpoly K h).natDegree`, then
`μ_F(h) = 0`. -/
lemma muF_eq_zero_of_three_le_natDegree_minpoly_field (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (hm : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree) :
    muF h = 0 := by
  refine le_antisymm ?_ (muF_nonneg h)
  obtain ⟨u, hu⟩ := exists_linIndep_three_of_three_le_natDegree_minpoly
    (h : Matrix (Fin n) (Fin n) K) hm
  have h3n : 3 ≤ n := by
    have hle := hu.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hle
  have h2n : 2 ≤ n := by omega
  let v : Fin n → K := (h : Matrix (Fin n) (Fin n) K) *ᵥ u
  have hv_li : LinearIndependent K
      ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v,
        ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hinv_v : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
        u := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec]
    have hsum : c 2 • u + c 0 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ u) +
        c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ u)) = 0 := by
      rw [Fin.sum_univ_three] at hc
      have h1 : c 0 • v + c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) + c 2 • u = 0 := by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hinv_v] using hc
      dsimp [v] at h1
      calc c 2 • u + c 0 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ u) +
            c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ u))
          = c 0 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ u) +
            c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ u)) +
            c 2 • u := by abel
        _ = 0 := h1
    have hc' := (Fintype.linearIndependent_iff.mp hu) ![c 2, c 0, c 1]
      (by simpa [Fin.sum_univ_three] using hsum)
    intro i
    fin_cases i
    · exact hc' 1
    · exact hc' 2
    · exact hc' 0
  obtain ⟨w, hw, hw_eq⟩ := exists_extend_linearIndependent
    ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v,
      ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v] hv_li
  have hw0 : w ⟨0, hn⟩ = v := by simpa using hw_eq ⟨0, hn⟩ (by change 0 < 3; omega)
  have hw1 : w ⟨1, h2n⟩ = (h : Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨1, h2n⟩ (by change 1 < 3; omega)
  have hw2 : w ⟨2, h3n⟩ = ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨2, h3n⟩ (by change 2 < 3; omega)
  have hle_eps : ∀ ε > 0, muF h ≤ ε := by
    intro ε hε
    let y : Fin n → (Fin n → K) := fun j ↦
      if j.val = 1 ∨ j.val = 2 then (ε : K) • Pi.single j (1 : K) else Pi.single j (1 : K)
    have hy : LinearIndependent K y := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hcj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, y] at hcj
      have hsum : ∑ k : Fin n, c k * (if k.val = 1 ∨ k.val = 2 then
          (ε : K) • Pi.single k (1 : K) else Pi.single k (1 : K)) j =
          c j * (if j.val = 1 ∨ j.val = 2 then (ε : K) else 1) := by
        rw [Finset.sum_eq_single j]
        · split_ifs <;> simp
        · intro k _ hkj
          split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h'; exact (h' (Finset.mem_univ j)).elim
      rw [hsum] at hcj
      have hne : (if j.val = 1 ∨ j.val = 2 then (ε : K) else 1) ≠ 0 := by
        split_ifs
        · exact_mod_cast hε.ne'
        · exact one_ne_zero
      exact (mul_eq_zero.mp hcj).resolve_right hne
    let a := glSendBasis hn w y hw hy
    let B := glOfCols hn w hw
    have haB0 : (((a * B : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        Pi.single ⟨0, hn⟩ 1) = Pi.single ⟨0, hn⟩ (1 : K) := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, glOfCols_mulVec_single, glSendBasis_mulVec]
      simp [y]
    have hahB0 : (((a * h * B : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        Pi.single ⟨0, hn⟩ 1) = (ε : K) • Pi.single ⟨1, h2n⟩ (1 : K) := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, glOfCols_mulVec_single, hw0, ← hw1, glSendBasis_mulVec]
      simp [y]
    have hahinvB0 : (((a * h⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1) =
        (ε : K) • Pi.single ⟨2, h3n⟩ (1 : K) := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, glOfCols_mulVec_single, hw0, ← hw2, glSendBasis_mulVec]
      simp [y]
    have hnorm_single : ∀ (k : Fin n) (t : K),
        Real.sqrt (∑ i : Fin n, ‖(t • Pi.single k (1 : K) : Fin n → K) i‖ ^ 2) = ‖t‖ := by
      intro k t
      have hsum : ∑ i : Fin n, ‖(t • Pi.single k (1 : K) : Fin n → K) i‖ ^ 2 = ‖t‖ ^ 2 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne hik]
        · intro h'; exact (h' (Finset.mem_univ k)).elim
      rw [hsum, Real.sqrt_sq (norm_nonneg t)]
    apply muF_le_of_col0_bound hn h a B
    · rw [haB0, hahB0]
      have h0' : Real.sqrt (∑ i : Fin n, ‖(Pi.single ⟨0, hn⟩ (1 : K) : Fin n → K) i‖ ^ 2) = 1 := by
        simpa using hnorm_single ⟨0, hn⟩ 1
      rw [h0', hnorm_single, RCLike.norm_ofReal, abs_of_pos hε, mul_one]
    · rw [haB0, hahinvB0]
      have h0' : Real.sqrt (∑ i : Fin n, ‖(Pi.single ⟨0, hn⟩ (1 : K) : Fin n → K) i‖ ^ 2) = 1 := by
        simpa using hnorm_single ⟨0, hn⟩ 1
      rw [h0', hnorm_single, RCLike.norm_ofReal, abs_of_pos hε, mul_one]
  by_contra hpos
  push Not at hpos
  have := hle_eps (muF h / 2) (by linarith)
  linarith

/-- Exact degree-2 formula over `ℝ` or `ℂ`: if `minpoly K h = X² - s X + p`, then
`μ_F(h) = ‖s‖ / (1 + ‖p‖)`. -/
lemma muF_eq_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    muF h = ‖s‖ / (1 + ‖p‖) :=
  le_antisymm (muF_le_of_minpoly_quad hn h hm)
    (norm_div_one_add_norm_le_muF_of_minpoly_quad hn h hm)

end UpperBounds

section ComplexDichotomy

variable {n : ℕ}

/-- Expand `(X - C α) * (X - C β)` into standard quadratic form `X² - C (α + β) * X + C (α * β)`. -/
lemma prod_X_sub_C_eq_quad {K : Type*} [CommRing K] (α β : K) :
    (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
      Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) := by
  simp only [map_add, map_mul]
  ring

/-- Any monic degree-2 polynomial over `K` has the form `X² - C s * X + C p`. -/
lemma eq_quad_of_monic_of_natDegree_eq_two {K : Type*} [Field K] {f : Polynomial K}
    (hmon : f.Monic) (hd : f.natDegree = 2) :
    f = Polynomial.X ^ 2 - Polynomial.C (-f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
  ext k
  by_cases hk : k ≤ 2
  · interval_cases k
    · simp
    · simp
    · have hc2 : f.coeff 2 = 1 := by
        rw [← hd]
        exact hmon.coeff_natDegree
      simp [hc2, Polynomial.coeff_X_pow]
  · have hlt : f.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    have hdeg_rhs : (Polynomial.X ^ 2 - Polynomial.C (-f.coeff 1) * Polynomial.X +
        Polynomial.C (f.coeff 0)).natDegree ≤ 2 := by
      compute_degree!
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rhs (by omega))]

/-- Proved version of `MuPoly.muF_eq_of_minpoly_deg_two`. -/
theorem muF_eq_of_minpoly_deg_two_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ) {α β : ℂ}
    (hm : minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) :
    muF h = ‖α + β‖ / (1 + ‖α * β‖) := by
  rw [prod_X_sub_C_eq_quad] at hm
  exact muF_eq_of_minpoly_quad hn h hm

/-- Proved version of `MuPoly.muF_eq_zero_of_three_le_natDegree_minpoly`. -/
theorem muF_eq_zero_of_three_le_natDegree_minpoly_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hm : 3 ≤ (minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ)).natDegree) :
    muF h = 0 :=
  muF_eq_zero_of_three_le_natDegree_minpoly_field hn h hm

/-- Proved version of `MuPoly.muF_lt_frobExtremalRatio`. -/
theorem muF_lt_frobExtremalRatio_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hm : 2 ≤ (minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ)).natDegree)
    (a b : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    muF h < frobExtremalRatio h a b := by
  by_cases h3 : 3 ≤ (minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ)).natDegree
  · rw [muF_eq_zero_of_three_le_natDegree_minpoly_proved hn h h3]
    exact frobExtremalRatio_pos hn h a b
  · have hdeg2 : (minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ)).natDegree = 2 := by omega
    have hq := eq_quad_of_monic_of_natDegree_eq_two (minpoly_matrix_monic _) hdeg2
    rw [muF_eq_of_minpoly_quad hn h hq]
    exact norm_div_one_add_norm_lt_frobExtremalRatio_of_minpoly_quad hn h hq a b

end ComplexDichotomy

end MuPoly
end
