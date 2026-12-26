/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Non-archimedean minimal-polynomial dichotomy, Newton-polygon criterion, and exact attainment

This file proves the full non-archimedean minimal-polynomial dichotomy for `muUltra`:

* `exists_attaining_pair_of_minpoly_deg_two_proved`: whenever `minpoly K h = X² - C s * X + C p`
  with `s ≠ 0`, `μ_∞(h) = ‖s‖ / max 1 ‖p‖` is **attained** by an explicit pair `(a, b) ∈ GL_n(K)²`.
* `muUltra_eq_of_minpoly_deg_two_proved`: for all `s, p ∈ K`, `μ_∞(h) = ‖s‖ / max 1 ‖p‖`.
* `one_lt_muUltra_iff_straddling_proved` and `muUltra_eq_min_of_straddling_proved`: Newton-polygon
  straddling criterion and exact formula `min ‖α‖ ‖β‖⁻¹`.
* `muUltra_eq_zero_of_three_le_natDegree_minpoly_proved`: `3 ≤ deg(minpoly K h) → μ_∞(h) = 0`.
* `twoJordan_muUltra_le_one_and_attained_proved`: `2`-Jordan unipotents satisfy `μ_∞(h) = ‖2‖ ≤ 1`
  and attain it whenever `(2 : K) ≠ 0`.
-/

@[expose] public section

namespace PadicMu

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

lemma glOfCols_inv_mulVec (hn : 1 ≤ n) (w : Fin n → (Fin n → K)) (hw : LinearIndependent K w)
    (j : Fin n) :
    (((glOfCols hn w hw)⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ w j = Pi.single j 1 := by
  rw [← glOfCols_mulVec_single hn w hw j, Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec]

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
        exact Fin.ext (congrArg (Fin.val (n := k)) h)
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

/-- If `h ∈ GL_n(K)` has `3 ≤ (minpoly K h).natDegree`, there exists `v : Fin n → K` such that
`v`, `h *ᵥ v`, and `h⁻¹ *ᵥ v` are linearly independent. -/
lemma exists_linIndep_v_hv_hinvv (h : Matrix.GeneralLinearGroup (Fin n) K)
    (hdeg : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree) :
    ∃ v : Fin n → K, LinearIndependent K
      ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v,
        ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v] := by
  obtain ⟨u, hu⟩ := exists_linIndep_three_of_three_le_natDegree_minpoly
    (h : Matrix (Fin n) (Fin n) K) hdeg
  let v : Fin n → K := (h : Matrix (Fin n) (Fin n) K) *ᵥ u
  refine ⟨v, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinv_v : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
      u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec]
  have hsum : c 2 • u + c 0 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ u) +
      c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ u)) = 0 := by
    have hc' : c 0 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ u) +
        c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ u)) +
        c 2 • u = 0 := by
      have hc0 : c 0 • v + c 1 • ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) +
          c 2 • (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ v) = 0 := by
        simpa [Fin.sum_univ_three] using hc
      rw [hinv_v] at hc0
      exact hc0
    rw [← hc']
    abel
  have hall := (Fintype.linearIndependent_iff.mp hu) ![c 2, c 0, c 1]
    (by simpa [Fin.sum_univ_three] using hsum)
  intro i
  fin_cases i
  · exact hall 1
  · exact hall 2
  · exact hall 0

end LinearAlgebraHelpers

section ColumnDomination

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K]

/-- The diagonal matrix `diag(M, 1, ..., 1) ∈ GL_n(K)` for `M ≠ 0`. -/
noncomputable def diagFirstGL (_hn : 1 ≤ n) (M : K) (hM : M ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.diagonal fun j : Fin n ↦ if j.val = 0 then M else 1
  inv := Matrix.diagonal fun j : Fin n ↦ if j.val = 0 then M⁻¹ else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0 <;> simp [Matrix.diagonal, h0, mul_inv_cancel₀ hM]
    · simp [Matrix.diagonal, hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0 <;> simp [Matrix.diagonal, h0, inv_mul_cancel₀ hM]
    · simp [Matrix.diagonal, hij]

/-- The diagonal matrix `diag(d) ∈ GL_n(K)` for a nowhere-vanishing vector `d : Fin n → K`. -/
noncomputable def diagGL (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.diagonal d
  inv := Matrix.diagonal fun i ↦ (d i)⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, mul_inv_cancel₀ (hd i)]
    · simp [Matrix.diagonal, hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, inv_mul_cancel₀ (hd i)]
    · simp [Matrix.diagonal, hij]

/-- The max norm of column `0` of `M`. -/
noncomputable def col0Norm (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) K) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ ‖M i ⟨0, hn⟩‖₊ : NNReal) : ℝ)

lemma col0Norm_nonneg (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) K) : 0 ≤ col0Norm hn M :=
  NNReal.coe_nonneg _

lemma norm_col0_le_col0Norm (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    ‖M i ⟨0, hn⟩‖ ≤ col0Norm hn M := by
  unfold col0Norm
  exact_mod_cast Finset.le_sup (f := fun i : Fin n ↦ ‖M i ⟨0, hn⟩‖₊) (Finset.mem_univ i)

lemma col0Norm_le_iff (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) K} {c : ℝ} (hc : 0 ≤ c) :
    col0Norm hn M ≤ c ↔ ∀ i : Fin n, ‖M i ⟨0, hn⟩‖ ≤ c := by
  constructor
  · intro h i
    exact (norm_col0_le_col0Norm hn M i).trans h
  · intro h
    unfold col0Norm
    lift c to NNReal using hc
    exact_mod_cast Finset.sup_le fun i _ ↦ by exact_mod_cast h i

lemma col0Norm_eq_of_col0 (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (hv : M *ᵥ Pi.single ⟨0, hn⟩ 1 = v) :
    col0Norm hn M = ((Finset.univ.sup fun i : Fin n ↦ ‖v i‖₊ : NNReal) : ℝ) := by
  unfold col0Norm
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  have hi : M i ⟨0, hn⟩ = v i := by
    have := congrFun hv i
    simpa [Matrix.mulVec_single] using this
  rw [hi]

/-- Exact column-0 domination: multiplying on the right by `diag(M, 1, ..., 1)` with `‖M‖` large
enough forces `maxNorm (X * diagFirstGL) = ‖M‖ * col0Norm X` with exact equality. -/
lemma maxNorm_mul_diagFirstGL_eq (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) K)
    {M : K} (hM : M ≠ 0) (hdom : maxNorm X ≤ ‖M‖ * col0Norm hn X) :
    maxNorm (X * (diagFirstGL hn M hM : Matrix (Fin n) (Fin n) K)) = ‖M‖ * col0Norm hn X := by
  apply le_antisymm
  · rw [maxNorm_le_iff (mul_nonneg (norm_nonneg M) (col0Norm_nonneg hn X))]
    intro i j
    change ‖(X * Matrix.diagonal fun k : Fin n ↦ if k.val = 0 then M else 1) i j‖ ≤ _
    rw [Matrix.mul_diagonal]
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      subst hj0
      simp only [↓reduceIte, norm_mul, mul_comm ‖X i ⟨0, hn⟩‖ ‖M‖]
      exact mul_le_mul_of_nonneg_left (norm_col0_le_col0Norm hn X i) (norm_nonneg M)
    · simp only [hj, ↓reduceIte, mul_one]
      exact (norm_entry_le_maxNorm X i j).trans hdom
  · have hMpos : 0 < ‖M‖ := norm_pos_iff.mpr hM
    rw [mul_comm, ← le_div_iff₀ hMpos, col0Norm_le_iff hn (div_nonneg (maxNorm_nonneg _) hMpos.le)]
    intro i
    rw [le_div_iff₀ hMpos, mul_comm]
    have hent : (X * (diagFirstGL hn M hM : Matrix (Fin n) (Fin n) K)) i ⟨0, hn⟩ =
        X i ⟨0, hn⟩ * M := by
      change (X * Matrix.diagonal fun k : Fin n ↦ if k.val = 0 then M else 1) i ⟨0, hn⟩ = _
      rw [Matrix.mul_diagonal]
      simp
    have hle := norm_entry_le_maxNorm (X * (diagFirstGL hn M hM : Matrix (Fin n) (Fin n) K))
      i ⟨0, hn⟩
    rw [hent, norm_mul, mul_comm] at hle
    exact hle

/-- Helper: sup norm of `t • Pi.single j 1` equals `‖t‖`. -/
lemma sup_nnnorm_smul_single (t : K) (j : Fin n) :
    ((Finset.univ.sup fun i : Fin n ↦
      ‖(t • Pi.single j (1 : K) : Fin n → K) i‖₊ : NNReal) : ℝ) = ‖t‖ := by
  have hnn : (Finset.univ.sup fun i : Fin n ↦
      ‖(t • Pi.single j (1 : K) : Fin n → K) i‖₊) = ‖t‖₊ := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    · have hle := Finset.le_sup
        (f := fun i : Fin n ↦ ‖(t • Pi.single j (1 : K) : Fin n → K) i‖₊) (Finset.mem_univ j)
      simpa using hle
  rw [hnn]
  rfl

/-- **Unified column-0 realization lemma.** Given `a, B₀ ∈ GL_n(K)` such that column `0` of
`a * B₀`, `a * h * B₀`, and `a * h⁻¹ * B₀` have positive max norm, there exists `b ∈ GL_n(K)`
attaining the exact ratio of column-0 norms. -/
lemma exists_maxExtremalRatio_eq_col0Norm (hn : 1 ≤ n)
    (h a B₀ : Matrix.GeneralLinearGroup (Fin n) K)
    (hc0 : 0 < col0Norm hn ((a * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K))
    (hc1 : 0 < col0Norm hn ((a * h * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K))
    (hc2 : 0 < col0Norm hn ((a * h⁻¹ * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) :
    ∃ b : Matrix.GeneralLinearGroup (Fin n) K,
      maxExtremalRatio h a b =
        max (col0Norm hn ((a * h * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K))
            (col0Norm hn ((a * h⁻¹ * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K)) /
          col0Norm hn ((a * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K) := by
  let X₀ : Matrix (Fin n) (Fin n) K :=
    ((a * B₀ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let X₁ : Matrix (Fin n) (Fin n) K :=
    ((a * h * B₀ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let X₂ : Matrix (Fin n) (Fin n) K :=
    ((a * h⁻¹ * B₀ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let C : ℝ := max (maxNorm X₀ / col0Norm hn X₀)
    (max (maxNorm X₁ / col0Norm hn X₁) (maxNorm X₂ / col0Norm hn X₂))
  obtain ⟨M, hM0, hMC⟩ := exists_large_norm K C
  have hMpos : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  have hdom0 : maxNorm X₀ ≤ ‖M‖ * col0Norm hn X₀ :=
    (div_le_iff₀ hc0).mp ((le_max_left _ _).trans hMC)
  have hdom1 : maxNorm X₁ ≤ ‖M‖ * col0Norm hn X₁ :=
    (div_le_iff₀ hc1).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hMC)
  have hdom2 : maxNorm X₂ ≤ ‖M‖ * col0Norm hn X₂ :=
    (div_le_iff₀ hc2).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hMC)
  refine ⟨B₀ * diagFirstGL hn M hM0, ?_⟩
  unfold maxExtremalRatio
  have heq0 : ((a * (B₀ * diagFirstGL hn M hM0) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = X₀ * (diagFirstGL hn M hM0 : Matrix (Fin n) (Fin n) K) := by
    simp [X₀, Matrix.mul_assoc]
  have heq1 : ((a * h * (B₀ * diagFirstGL hn M hM0) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = X₁ * (diagFirstGL hn M hM0 : Matrix (Fin n) (Fin n) K) := by
    simp [X₁, Matrix.mul_assoc]
  have heq2 : ((a * h⁻¹ * (B₀ * diagFirstGL hn M hM0) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = X₂ * (diagFirstGL hn M hM0 : Matrix (Fin n) (Fin n) K) := by
    simp [X₂, Matrix.mul_assoc]
  rw [heq0, heq1, heq2, maxNorm_mul_diagFirstGL_eq hn X₀ hM0 hdom0,
    maxNorm_mul_diagFirstGL_eq hn X₁ hM0 hdom1, maxNorm_mul_diagFirstGL_eq hn X₂ hM0 hdom2,
    ← mul_max_of_nonneg _ _ hMpos.le, mul_div_mul_left _ _ hMpos.ne']

end ColumnDomination

section DichotomyProofs

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- **Exact attainment in degree 2 (`s ≠ 0`)** and matching upper bound: whenever
`minpoly K h = X² - C s * X + C p` with `s ≠ 0`, there exists `(a, b) ∈ GL_n(K)²` with
`maxExtremalRatio h a b = ‖s‖ / max 1 ‖p‖`. -/
lemma exists_attaining_pair_val_of_minpoly_deg_two (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p)
    (hs : s ≠ 0) :
    ∃ a b : Matrix.GeneralLinearGroup (Fin n) K,
      maxExtremalRatio h a b = ‖s‖ / max 1 ‖p‖ := by
  have hdeg2 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 2 := by
    rw [hm]
    compute_degree!
  obtain ⟨v, hv⟩ := exists_not_eigenvector_of_two_le_natDegree_minpoly hn
    (h : Matrix (Fin n) (Fin n) K) (by omega)
  have hid := add_smul_inv_eq_of_minpoly_quad hm
  have hv_id : (h : Matrix (Fin n) (Fin n) K) *ᵥ v +
      p • (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      s • v := by
    have h1 := congrArg (· *ᵥ v) hid
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using h1
  let w1 : Fin n → K := (h : Matrix (Fin n) (Fin n) K) *ᵥ v
  let w2 : Fin n → K :=
    ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v
  have hw12 : LinearIndependent K ![w1, w2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • w1 + c 1 • w2 = 0 := by simpa [Fin.sum_univ_two] using hc
    have hh : (h : Matrix (Fin n) (Fin n) K) *ᵥ (c 0 • w1 + c 1 • w2) = 0 := by
      rw [hsum, Matrix.mulVec_zero]
    have h2v : (h : Matrix (Fin n) (Fin n) K) *ᵥ w1 =
        s • w1 - p • v := by
      have h0 : Polynomial.aeval (h : Matrix (Fin n) (Fin n) K)
          (minpoly K (h : Matrix (Fin n) (Fin n) K)) = 0 := minpoly.aeval K _
      rw [hm, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sq]
        at h0
      have h0v := congrArg (· *ᵥ v) h0
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.zero_mulVec, ← Matrix.mulVec_mulVec] at h0v
      dsimp only [w1]
      have : (h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) -
          (s • ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) - p • v) = 0 := by
        calc (h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) -
              (s • ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) - p • v)
            = (h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) -
              s • ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) + p • v := by module
          _ = 0 := h0v
      exact sub_eq_zero.mp this
    have hhw2 : (h : Matrix (Fin n) (Fin n) K) *ᵥ w2 = v := by
      dsimp only [w2]
      rw [Matrix.mulVec_mulVec, gl_mul_inv, Matrix.one_mulVec]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2v, hhw2] at hh
    have hcomb : (c 1 - c 0 * p) • v + (c 0 * s) • w1 = 0 := by
      calc (c 1 - c 0 * p) • v + (c 0 * s) • w1
          = c 0 • (s • w1 - p • v) + c 1 • v := by module
        _ = 0 := hh
    have hall := (Fintype.linearIndependent_iff.mp hv) ![c 1 - c 0 * p, c 0 * s]
      (by simpa [Fin.sum_univ_two, w1] using hcomb)
    have hc0s : c 0 * s = 0 := hall 1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0s).resolve_right hs
    have hc1p : c 1 - c 0 * p = 0 := hall 0
    have hc1 : c 1 = 0 := by simpa [hc0] using hc1p
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hn2 : 2 ≤ n := by
    have := LinearIndependent.fintype_card_le_finrank hw12
    simpa [Module.finrank_fin_fun] using this
  obtain ⟨w, hw_indep, hw_eq⟩ := exists_extend_linearIndependent ![w1, w2] hw12
  have hw0 : w ⟨0, hn⟩ = w1 := by simpa using hw_eq ⟨0, hn⟩ (show 0 < 2 by omega)
  have hw1 : w ⟨1, hn2⟩ = w2 := by simpa using hw_eq ⟨1, hn2⟩ (show 1 < 2 by omega)
  let W : Matrix.GeneralLinearGroup (Fin n) K := glOfCols hn w hw_indep
  -- Build `B₀` sending `e₀ ↦ v` and `e_j ↦ w j` for `j ≥ 1`.
  let bcols : Fin n → (Fin n → K) := fun j ↦ if j.val = 0 then v else w j
  have hv_lin : v = s⁻¹ • w1 + (s⁻¹ * p) • w2 := by
    have := congrArg (s⁻¹ • ·) hv_id
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at this
    exact this.symm
  have hb_indep : LinearIndependent K bcols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrewrite : ∑ j : Fin n, c j • bcols j =
        ∑ j : Fin n,
          (if j.val = 0 then c ⟨0, hn⟩ * s⁻¹
           else if j.val = 1 then c ⟨1, hn2⟩ + c ⟨0, hn⟩ * (s⁻¹ * p)
           else c j) • w j := by
      have h0mem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      have h1mem : (⟨1, hn2⟩ : Fin n) ∈ Finset.univ.erase ⟨0, hn⟩ :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      conv_rhs =>
        rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      have hrest :
          ∑ x ∈ (Finset.univ.erase ⟨0, hn⟩).erase ⟨1, hn2⟩, c x • bcols x =
          ∑ x ∈ (Finset.univ.erase ⟨0, hn⟩).erase ⟨1, hn2⟩,
            (if x.val = 0 then c ⟨0, hn⟩ * s⁻¹
             else if x.val = 1 then c ⟨1, hn2⟩ + c ⟨0, hn⟩ * (s⁻¹ * p)
             else c x) • w x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x ≠ ⟨1, hn2⟩ := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hv0 : x.val ≠ 0 := fun h' ↦ hx0 (Fin.ext h')
        have hv1 : x.val ≠ 1 := fun h' ↦ hx1 (Fin.ext h')
        simp [bcols, hv0, hv1]
      rw [hrest]
      simp only [bcols, ↓reduceIte, Nat.one_ne_zero, hw0, hw1, hv_lin]
      module
    rw [hrewrite] at hc
    have hall := (Fintype.linearIndependent_iff.mp hw_indep) _ hc
    have hc0 : c ⟨0, hn⟩ = 0 := by
      have h0 := hall ⟨0, hn⟩
      simp only [↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hs)
    intro j
    by_cases hj0 : j.val = 0
    · have : j = ⟨0, hn⟩ := Fin.ext hj0
      simpa [this] using hc0
    · by_cases hj1 : j.val = 1
      · have h1 := hall ⟨1, hn2⟩
        simp only [Nat.one_ne_zero, ↓reduceIte, hc0, zero_mul, add_zero] at h1
        have : j = ⟨1, hn2⟩ := Fin.ext hj1
        simpa [this] using h1
      · have hj := hall j
        simp only [hj0, hj1, ↓reduceIte] at hj
        exact hj
  let a : Matrix.GeneralLinearGroup (Fin n) K := W⁻¹
  let B₀ : Matrix.GeneralLinearGroup (Fin n) K := glOfCols hn bcols hb_indep
  have hcol0_0 : ((a * B₀ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single ⟨0, hn⟩ 1 =
      s⁻¹ • Pi.single ⟨0, hn⟩ (1 : K) + (s⁻¹ * p) • Pi.single ⟨1, hn2⟩ (1 : K) := by
    simp only [a, B₀, Units.val_mul, ← Matrix.mulVec_mulVec, glOfCols_mulVec_single]
    have hb0 : bcols ⟨0, hn⟩ = v := by simp [bcols]
    rw [hb0, hv_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hw0, ← hw1,
      glOfCols_inv_mulVec, glOfCols_inv_mulVec]
  have hcol0_1 : ((a * h * B₀ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single ⟨0, hn⟩ 1 = Pi.single ⟨0, hn⟩ (1 : K) := by
    simp only [a, B₀, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      glOfCols_mulVec_single]
    have hb0 : bcols ⟨0, hn⟩ = v := by simp [bcols]
    rw [hb0]
    change (((W⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w1) = _
    rw [← hw0]
    exact glOfCols_inv_mulVec hn w hw_indep ⟨0, hn⟩
  have hcol0_2 : ((a * h⁻¹ * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1 = Pi.single ⟨1, hn2⟩ (1 : K) := by
    simp only [a, B₀, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      glOfCols_mulVec_single]
    have hb0 : bcols ⟨0, hn⟩ = v := by simp [bcols]
    rw [hb0]
    change (((W⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w2) = _
    rw [← hw1]
    exact glOfCols_inv_mulVec hn w hw_indep ⟨1, hn2⟩
  have hnorm0 : col0Norm hn ((a * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = ‖s‖⁻¹ * max 1 ‖p‖ := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_0]
    let u : Fin n → K := s⁻¹ • Pi.single ⟨0, hn⟩ (1 : K) + (s⁻¹ * p) • Pi.single ⟨1, hn2⟩ (1 : K)
    change ((Finset.univ.sup fun i : Fin n ↦ ‖u i‖₊ : NNReal) : ℝ) = ‖s‖⁻¹ * max 1 ‖p‖
    apply le_antisymm
    · have hnn : 0 ≤ ‖s‖⁻¹ * max 1 ‖p‖ :=
        mul_nonneg (inv_nonneg.mpr (norm_nonneg s)) (le_trans zero_le_one (le_max_left 1 ‖p‖))
      lift (‖s‖⁻¹ * max 1 ‖p‖) to NNReal using hnn with c hc
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
      rw [← NNReal.coe_le_coe, hc]
      change ‖u i‖ ≤ ‖s‖⁻¹ * max 1 ‖p‖
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0
        have h01 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, hn2⟩ := by simp [Fin.ext_iff]
        simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne h01, mul_one, mul_zero, add_zero, norm_inv]
        calc ‖s‖⁻¹ = ‖s‖⁻¹ * 1 := (mul_one _).symm
          _ ≤ ‖s‖⁻¹ * max 1 ‖p‖ := mul_le_mul_of_nonneg_left (le_max_left 1 ‖p‖)
              (inv_nonneg.mpr (norm_nonneg s))
      · by_cases hi1 : i = ⟨1, hn2⟩
        · subst hi1
          have h10 : (⟨1, hn2⟩ : Fin n) ≠ ⟨0, hn⟩ := by simp [Fin.ext_iff]
          simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne h10, mul_one, mul_zero, zero_add, norm_mul, norm_inv]
          exact mul_le_mul_of_nonneg_left (le_max_right 1 ‖p‖) (inv_nonneg.mpr (norm_nonneg s))
        · simp [u, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1]
    · rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr (norm_nonneg s)), mul_one]
      refine max_le ?_ ?_
      · have h01 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, hn2⟩ := by simp [Fin.ext_iff]
        have hle : ‖u ⟨0, hn⟩‖ ≤ ((Finset.univ.sup fun i : Fin n ↦ ‖u i‖₊ : NNReal) : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun i : Fin n ↦ ‖u i‖₊) (Finset.mem_univ ⟨0, hn⟩)
        simpa [u, Pi.single_eq_of_ne h01] using hle
      · have h10 : (⟨1, hn2⟩ : Fin n) ≠ ⟨0, hn⟩ := by simp [Fin.ext_iff]
        have hle : ‖u ⟨1, hn2⟩‖ ≤ ((Finset.univ.sup fun i : Fin n ↦ ‖u i‖₊ : NNReal) : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun i : Fin n ↦ ‖u i‖₊) (Finset.mem_univ ⟨1, hn2⟩)
        simpa [u, Pi.single_eq_of_ne h10, norm_mul, norm_inv] using hle
  have hnorm1 : col0Norm hn ((a * h * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_1]
    simpa using sup_nnnorm_smul_single (1 : K) ⟨0, hn⟩
  have hnorm2 : col0Norm hn ((a * h⁻¹ * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_2]
    simpa using sup_nnnorm_smul_single (1 : K) ⟨1, hn2⟩
  have hc0 : 0 < col0Norm hn ((a * B₀ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := by
    rw [hnorm0]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hs))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖p‖))
  obtain ⟨b, hb⟩ := exists_maxExtremalRatio_eq_col0Norm hn h a B₀ hc0
    (by rw [hnorm1]; exact zero_lt_one) (by rw [hnorm2]; exact zero_lt_one)
  refine ⟨a, b, ?_⟩
  rw [hb, hnorm0, hnorm1, hnorm2, max_self]
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hppos : 0 < max (1 : ℝ) ‖p‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖p‖)
  field_simp [hspos.ne', hppos.ne']

omit [IsUltrametricDist K] in
/-- **Degree-2 upper bound when `s = 0` (`muUltra h = 0`).** -/
lemma muUltra_eq_zero_of_minpoly_quad_trace_zero (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C 0 * Polynomial.X + Polynomial.C p) :
    muUltra h = 0 := by
  have hp : p ≠ 0 := coeff_zero_ne_zero_of_minpoly_quad hn h hm
  have hid := add_smul_inv_eq_of_minpoly_quad hm
  have hinv_eq : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (-p⁻¹) • (h : Matrix (Fin n) (Fin n) K) := by
    have h1 : p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        -(h : Matrix (Fin n) (Fin n) K) := by
      rw [zero_smul] at hid
      exact eq_neg_of_add_eq_zero_right hid
    have h2 := congrArg (p⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hp, one_smul, smul_neg, ← neg_smul] at h2
    exact h2
  have hdeg2 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 2 := by
    rw [hm]
    compute_degree!
  obtain ⟨v, hv⟩ := exists_not_eigenvector_of_two_le_natDegree_minpoly hn
    (h : Matrix (Fin n) (Fin n) K) (by omega)
  have hn2 : 2 ≤ n := by
    have := LinearIndependent.fintype_card_le_finrank hv
    simpa [Module.finrank_fin_fun] using this
  obtain ⟨w, hw_indep, hw_eq⟩ := exists_extend_linearIndependent
    ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v] hv
  have hw0 : w ⟨0, hn⟩ = v := by simpa using hw_eq ⟨0, hn⟩ (show 0 < 2 by omega)
  have hw1 : w ⟨1, hn2⟩ = (h : Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨1, hn2⟩ (show 1 < 2 by omega)
  let W : Matrix.GeneralLinearGroup (Fin n) K := glOfCols hn w hw_indep
  apply le_antisymm _ (muUltra_nonneg h)
  refine muUltra_le_of_forall_pos fun ε hε ↦ ?_
  have hfac_pos : 0 < max (1 : ℝ) ‖p‖⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  obtain ⟨c, hc0, hc_le⟩ := exists_small_norm K (div_pos hε hfac_pos)
  let d : Fin n → K := fun j ↦ if j.val = 1 then c else 1
  have hd : ∀ j, d j ≠ 0 := fun j ↦ by
    dsimp only [d]
    split_ifs
    · exact hc0
    · exact one_ne_zero
  let a : Matrix.GeneralLinearGroup (Fin n) K := diagGL d hd * W⁻¹
  have hcol0_0 : ((a * W : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single ⟨0, hn⟩ 1 = Pi.single ⟨0, hn⟩ (1 : K) := by
    have haW : a * W = diagGL d hd := by simp [a]
    rw [haW]
    change Matrix.diagonal d *ᵥ Pi.single ⟨0, hn⟩ (1 : K) = _
    ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [Matrix.mulVec_diagonal, d]
    · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
  have hcol0_1 : ((a * h * W : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single ⟨0, hn⟩ 1 = c • Pi.single ⟨1, hn2⟩ (1 : K) := by
    simp only [a, W, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      glOfCols_mulVec_single, hw0]
    rw [← hw1, glOfCols_inv_mulVec]
    change Matrix.diagonal d *ᵥ Pi.single ⟨1, hn2⟩ (1 : K) = _
    ext i
    by_cases hi : i = ⟨1, hn2⟩
    · subst hi; simp [Matrix.mulVec_diagonal, d]
    · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
  have hcol0_2 : ((a * h⁻¹ * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1 =
      (-p⁻¹ * c) • Pi.single ⟨1, hn2⟩ (1 : K) := by
    have hmat : ((a * h⁻¹ * W : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) =
        (-p⁻¹) • ((a * h * W : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) := by
      simp only [Units.val_mul, hinv_eq, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, Matrix.smul_mulVec, hcol0_1, smul_smul]
  have hnorm0 : col0Norm hn ((a * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_0]
    simpa using sup_nnnorm_smul_single (1 : K) ⟨0, hn⟩
  have hnorm1 : col0Norm hn ((a * h * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = ‖c‖ := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_1, sup_nnnorm_smul_single]
  have hnorm2 : col0Norm hn ((a * h⁻¹ * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = ‖p‖⁻¹ * ‖c‖ := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_2, sup_nnnorm_smul_single, norm_mul, norm_neg, norm_inv]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hppos : 0 < ‖p‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hp)
  obtain ⟨b, hb⟩ := exists_maxExtremalRatio_eq_col0Norm hn h a W
    (by rw [hnorm0]; exact zero_lt_one)
    (by rw [hnorm1]; exact hcpos)
    (by rw [hnorm2]; exact mul_pos hppos hcpos)
  refine ⟨a, b, ?_⟩
  rw [hb, hnorm0, hnorm1, hnorm2, div_one, zero_add]
  calc max ‖c‖ (‖p‖⁻¹ * ‖c‖)
      = max (1 * ‖c‖) (‖p‖⁻¹ * ‖c‖) := by rw [one_mul]
    _ = max 1 ‖p‖⁻¹ * ‖c‖ := (max_mul_of_nonneg _ _ hcpos.le).symm
    _ ≤ max 1 ‖p‖⁻¹ * (ε / max 1 ‖p‖⁻¹) := mul_le_mul_of_nonneg_left hc_le hfac_pos.le
    _ = ε := mul_div_cancel₀ ε hfac_pos.ne'

/-- **Degree-2 case (split, irreducible, `2`-Jordan, or trace-zero).** -/
theorem muUltra_eq_of_minpoly_deg_two_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    muUltra h = ‖s‖ / max 1 ‖p‖ := by
  by_cases hs : s = 0
  · subst hs
    rw [norm_zero, zero_div]
    exact muUltra_eq_zero_of_minpoly_quad_trace_zero hn h hm
  · apply le_antisymm
    · obtain ⟨a, b, hab⟩ := exists_attaining_pair_val_of_minpoly_deg_two hn h hm hs
      exact (muUltra_le_maxExtremalRatio h a b).trans_eq hab
    · exact norm_div_max_one_norm_le_muUltra_of_minpoly_quad hn h hm

/-- **Exact attainment in degree 2 (`s ≠ 0`).** -/
theorem exists_attaining_pair_of_minpoly_deg_two_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p)
    (hs : s ≠ 0) :
    ∃ a b : Matrix.GeneralLinearGroup (Fin n) K, maxExtremalRatio h a b = muUltra h := by
  rw [muUltra_eq_of_minpoly_deg_two_proved hn h hm]
  exact exists_attaining_pair_val_of_minpoly_deg_two hn h hm hs

/-- Ultrametric strict triangle equality: if `‖a‖ ≠ ‖b‖`, then `‖a + b‖ = max ‖a‖ ‖b‖`. -/
lemma norm_add_eq_max_of_norm_ne {a b : K} (h : ‖a‖ ≠ ‖b‖) :
    ‖a + b‖ = max ‖a‖ ‖b‖ := by
  apply le_antisymm (IsUltrametricDist.norm_add_le_max a b)
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [max_eq_right hlt.le]
    have htri : ‖b‖ ≤ max ‖a + b‖ ‖a‖ := by
      have h1 : b = (a + b) + (-a) := by abel
      conv_lhs => rw [h1]
      simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (a + b) (-a)
    rcases le_max_iff.mp htri with h1 | h2
    · exact h1
    · linarith
  · rw [max_eq_left hlt.le]
    have htri : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
      have h1 : a = (a + b) + (-b) := by abel
      conv_lhs => rw [h1]
      simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rcases le_max_iff.mp htri with h1 | h2
    · exact h1
    · linarith

/-- **Newton-polygon valuation criterion for `1 < μ_∞(h)` in degree 2.** -/
theorem one_lt_muUltra_iff_straddling_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α β : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) :
    1 < muUltra h ↔ (‖β‖ < 1 ∧ 1 < ‖α‖) ∨ (‖α‖ < 1 ∧ 1 < ‖β‖) := by
  rw [prod_X_sub_C_eq_quad] at hm
  rw [muUltra_eq_of_minpoly_deg_two_proved hn h hm, norm_mul]
  have hden : 0 < max (1 : ℝ) (‖α‖ * ‖β‖) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [one_lt_div hden]
  constructor
  · intro hlt
    have hmax : ‖α + β‖ ≤ max ‖α‖ ‖β‖ := IsUltrametricDist.norm_add_le_max α β
    have h1 : 1 < max ‖α‖ ‖β‖ := lt_of_le_of_lt (le_max_left 1 _) (hlt.trans_le hmax)
    have h2 : ‖α‖ * ‖β‖ < max ‖α‖ ‖β‖ := lt_of_le_of_lt (le_max_right 1 _) (hlt.trans_le hmax)
    rcases le_total ‖β‖ ‖α‖ with hβα | hαβ
    · rw [max_eq_left hβα] at h1 h2
      left
      refine ⟨?_, h1⟩
      have hαpos : 0 < ‖α‖ := zero_lt_one.trans h1
      nlinarith
    · rw [max_eq_right hαβ] at h1 h2
      right
      refine ⟨?_, h1⟩
      have hβpos : 0 < ‖β‖ := zero_lt_one.trans h1
      nlinarith
  · rintro (⟨hβ, hα⟩ | ⟨hα, hβ⟩)
    · have hne : ‖α‖ ≠ ‖β‖ := (hβ.trans hα).ne'
      have hadd : ‖α + β‖ = max ‖α‖ ‖β‖ := norm_add_eq_max_of_norm_ne hne
      rw [hadd, max_eq_left (hβ.trans hα).le]
      exact max_lt hα (by nlinarith)
    · have hne : ‖α‖ ≠ ‖β‖ := (hα.trans hβ).ne
      have hadd : ‖α + β‖ = max ‖α‖ ‖β‖ := norm_add_eq_max_of_norm_ne hne
      rw [hadd, max_eq_right (hα.trans hβ).le]
      exact max_lt hβ (by nlinarith)

/-- **Exact straddling-eigenvalue formula.** -/
theorem muUltra_eq_min_of_straddling_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α β : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β))
    (hβ : ‖β‖ < 1) (hα : 1 < ‖α‖) :
    muUltra h = min ‖α‖ ‖β‖⁻¹ := by
  rw [prod_X_sub_C_eq_quad] at hm
  have hp : α * β ≠ 0 := coeff_zero_ne_zero_of_minpoly_quad hn h hm
  have hβ0 : β ≠ 0 := right_ne_zero_of_mul hp
  have hβpos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  have hαpos : 0 < ‖α‖ := zero_lt_one.trans hα
  rw [muUltra_eq_of_minpoly_deg_two_proved hn h hm, norm_mul]
  have hne : ‖α‖ ≠ ‖β‖ := (hβ.trans hα).ne'
  rw [norm_add_eq_max_of_norm_ne hne, max_eq_left (hβ.trans hα).le]
  rcases le_total 1 (‖α‖ * ‖β‖) with h1 | h1
  · rw [max_eq_right h1]
    have hmin : ‖β‖⁻¹ ≤ ‖α‖ := by
      rw [inv_le_iff_one_le_mul₀ hβpos]
      linarith
    rw [min_eq_right hmin]
    field_simp [hαpos.ne', hβpos.ne']
  · rw [max_eq_left h1, div_one]
    have hmin : ‖α‖ ≤ ‖β‖⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hβpos]
      linarith
    rw [min_eq_left hmin]

omit [IsUltrametricDist K] in
/-- **Degree-`≥ 3` vanishing.** If `3 ≤ (minpoly K h).natDegree`, then `μ_∞(h) = 0`. -/
theorem muUltra_eq_zero_of_three_le_natDegree_minpoly_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (hm : 3 ≤ (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree) :
    muUltra h = 0 := by
  obtain ⟨v, hv⟩ := exists_linIndep_v_hv_hinvv h hm
  have hn3 : 3 ≤ n := by
    have := LinearIndependent.fintype_card_le_finrank hv
    simpa [Module.finrank_fin_fun] using this
  obtain ⟨w, hw_indep, hw_eq⟩ := exists_extend_linearIndependent
    ![v, (h : Matrix (Fin n) (Fin n) K) *ᵥ v,
      ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v] hv
  have hw0 : w ⟨0, hn⟩ = v := by simpa using hw_eq ⟨0, hn⟩ (show 0 < 3 by omega)
  have hw1 : w ⟨1, by omega⟩ = (h : Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨1, by omega⟩ (show 1 < 3 by omega)
  have hw2 : w ⟨2, by omega⟩ =
      ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v := by
    simpa using hw_eq ⟨2, by omega⟩ (show 2 < 3 by omega)
  let W : Matrix.GeneralLinearGroup (Fin n) K := glOfCols hn w hw_indep
  apply le_antisymm _ (muUltra_nonneg h)
  refine muUltra_le_of_forall_pos fun ε hε ↦ ?_
  obtain ⟨c, hc0, hc_le⟩ := exists_small_norm K hε
  let d : Fin n → K := fun j ↦ if j.val = 1 ∨ j.val = 2 then c else 1
  have hd : ∀ j, d j ≠ 0 := fun j ↦ by
    dsimp only [d]
    split_ifs
    · exact hc0
    · exact one_ne_zero
  let a : Matrix.GeneralLinearGroup (Fin n) K := diagGL d hd * W⁻¹
  have hcol0_0 : ((a * W : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single ⟨0, hn⟩ 1 = Pi.single ⟨0, hn⟩ (1 : K) := by
    have haW : a * W = diagGL d hd := by simp [a]
    rw [haW]
    change Matrix.diagonal d *ᵥ Pi.single ⟨0, hn⟩ (1 : K) = _
    ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [Matrix.mulVec_diagonal, d]
    · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
  have hcol0_1 : ((a * h * W : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single ⟨0, hn⟩ 1 = c • Pi.single ⟨1, by omega⟩ (1 : K) := by
    simp only [a, W, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      glOfCols_mulVec_single, hw0]
    rw [← hw1, glOfCols_inv_mulVec]
    change Matrix.diagonal d *ᵥ Pi.single ⟨1, by omega⟩ (1 : K) = _
    ext i
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [Matrix.mulVec_diagonal, d]
    · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
  have hcol0_2 : ((a * h⁻¹ * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ Pi.single ⟨0, hn⟩ 1 = c • Pi.single ⟨2, by omega⟩ (1 : K) := by
    simp only [a, W, Units.val_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      glOfCols_mulVec_single, hw0]
    rw [← hw2, glOfCols_inv_mulVec]
    change Matrix.diagonal d *ᵥ Pi.single ⟨2, by omega⟩ (1 : K) = _
    ext i
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; simp [Matrix.mulVec_diagonal, d]
    · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
  have hnorm0 : col0Norm hn ((a * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_0]
    simpa using sup_nnnorm_smul_single (1 : K) ⟨0, hn⟩
  have hnorm1 : col0Norm hn ((a * h * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = ‖c‖ := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_1, sup_nnnorm_smul_single]
  have hnorm2 : col0Norm hn ((a * h⁻¹ * W : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = ‖c‖ := by
    rw [col0Norm_eq_of_col0 hn _ _ hcol0_2, sup_nnnorm_smul_single]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  obtain ⟨b, hb⟩ := exists_maxExtremalRatio_eq_col0Norm hn h a W
    (by rw [hnorm0]; exact zero_lt_one)
    (by rw [hnorm1]; exact hcpos)
    (by rw [hnorm2]; exact hcpos)
  refine ⟨a, b, ?_⟩
  rw [hb, hnorm0, hnorm1, hnorm2, max_self, div_one, zero_add]
  exact hc_le

/-- **Failure of `2`-Jordan unipotent exclusion in ultrametric norms.** -/
theorem twoJordan_muUltra_le_one_and_attained_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = (Polynomial.X - 1) ^ 2)
    (h2 : (2 : K) ≠ 0) :
    muUltra h = ‖(2 : K)‖ ∧ muUltra h ≤ 1 ∧
      ∃ a b : Matrix.GeneralLinearGroup (Fin n) K, maxExtremalRatio h a b = ‖(2 : K)‖ := by
  have hm_quad : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C (2 : K) * Polynomial.X + Polynomial.C (1 : K) := by
    rw [hm]
    simp only [map_ofNat, map_one]
    ring
  have hmu : muUltra h = ‖(2 : K)‖ := by
    rw [muUltra_eq_of_minpoly_deg_two_proved hn h hm_quad, norm_one, max_self, div_one]
  have hle : muUltra h ≤ 1 := by
    rw [hmu]
    simpa using norm_natCast_le_one (K := K) 2
  obtain ⟨a, b, hab⟩ := exists_attaining_pair_of_minpoly_deg_two_proved hn h hm_quad h2
  exact ⟨hmu, hle, a, b, hab.trans hmu⟩

end DichotomyProofs

end PadicMu
end
