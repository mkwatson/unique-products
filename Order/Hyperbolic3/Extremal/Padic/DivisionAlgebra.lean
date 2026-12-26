/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Basic
public import Order.Hyperbolic3.Extremal.Padic.Dichotomy
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Prime-degree division algebras and universal vanishing of `μ_∞` on `SL₁(D_d)` (`d ≥ 3` prime)

For any prime `d`, any division ring `D` over a field `F`, and any splitting isomorphism
`e : K ⊗[F] D ≃ₐ[K] M_d(K)`:

* `divisionAlgebra_minpoly_deg_eq_prime_proved`: every non-scalar element `x ∈ D` (`x ∉ F`) has
  minimal polynomial of exact degree `d` over `K`.
* `divisionAlgebra_muUltra_eq_zero_proved`: when `3 ≤ d` and `K` is a nontrivially valued
  non-archimedean field, every non-scalar unit `x ∈ Dˣ` satisfies `μ_∞(splitEmbedGL e x) = 0`.
-/

@[expose] public section

namespace PadicMu

open Matrix
open scoped TensorProduct

section DivisionAlgebra

/-- Every `F`-linearly independent family in `D` remains `K`-linearly independent under
`d ↦ 1 ⊗ₜ[F] d` into `K ⊗[F] D`. -/
lemma linearIndependent_includeRight {ι : Type*} {F D K : Type*}
    [Field F] [AddCommGroup D] [Module F D] [Field K] [Algebra F K]
    {v : ι → D} (hv : LinearIndependent F v) :
    LinearIndependent K (fun i ↦ (1 : K) ⊗ₜ[F] v i) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let U : Submodule F D := Submodule.span F (Set.range v)
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  let bU : Module.Basis ι F U := Module.Basis.span hv
  let projU : D →ₗ[F] U := Submodule.projectionOnto U V hUV
  let φ : D →ₗ[F] F := (bU.coord i).comp projU
  have hφ_apply : ∀ j : ι, φ (v j) = if j = i then 1 else 0 := by
    intro j
    have hvU : v j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    have hproj : projU (v j) = ⟨v j, hvU⟩ := Submodule.projectionOnto_apply_left hUV ⟨v j, hvU⟩
    have hbj : bU j = ⟨v j, hvU⟩ := Module.Basis.span_apply hv j
    dsimp only [φ]
    rw [LinearMap.comp_apply, hproj, ← hbj, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  let ψ : (K ⊗[F] D) →ₗ[K] K :=
    (TensorProduct.AlgebraTensorModule.rid F K K).toLinearMap.comp
      (LinearMap.baseChange K φ)
  have h0 : ψ (∑ j ∈ s, c j • ((1 : K) ⊗ₜ[F] v j)) = 0 := by rw [hc, map_zero]
  rw [map_sum] at h0
  have hterm : ∀ j ∈ s, ψ (c j • ((1 : K) ⊗ₜ[F] v j)) = if j = i then c i else 0 := by
    intro j _
    rw [map_smul]
    have hbase : ψ ((1 : K) ⊗ₜ[F] v j) = algebraMap F K (φ (v j)) := by
      dsimp only [ψ]
      rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
      change TensorProduct.AlgebraTensorModule.rid F K K ((1 : K) ⊗ₜ[F] φ (v j)) = _
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hbase, hφ_apply j]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [Finset.sum_congr rfl hterm] at h0
  simpa [hi] using h0

/-- A finite-dimensional subalgebra of a division ring is closed under multiplicative inverses. -/
lemma inv_mem_of_finiteDimensional_subalgebra {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] (L : Subalgebra F D) [FiniteDimensional F L] {y : D} (hy : y ∈ L) (hy0 : y ≠ 0) :
    y⁻¹ ∈ L := by
  let f : L →ₗ[F] L :=
    { toFun := fun z ↦ ⟨y * z.1, L.mul_mem hy z.2⟩
      map_add' := fun a b ↦ by ext; exact mul_add y a.1 b.1
      map_smul' := fun r a ↦ by ext; exact Algebra.mul_smul_comm r y a.1 }
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have h1 : y * a.1 = y * b.1 := congrArg Subtype.val hab
    exact mul_left_cancel₀ hy0 h1
  have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
  obtain ⟨z, hz⟩ := hf_surj 1
  have hyz : y * z.1 = 1 := congrArg Subtype.val hz
  have hz_eq : z.1 = y⁻¹ := by
    calc z.1 = y⁻¹ * (y * z.1) := by rw [← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
      _ = y⁻¹ := by rw [hyz, mul_one]
  exact hz_eq ▸ z.2

/-- A splitting `K ⊗[F] D ≃ₐ[K] M_d(K)` forces `FiniteDimensional F D` and `finrank F D = d * d`. -/
lemma finiteDimensional_and_finrank_of_split {d : ℕ} {F D K : Type*}
    [Field F] [DivisionRing D] [Algebra F D] [Field K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K) :
    FiniteDimensional F D ∧ Module.finrank F D = d * d := by
  let bD := Module.Basis.ofVectorSpace F D
  let bKD := bD.baseChange K
  have hfin_KD : Module.Finite K (K ⊗[F] D) := Module.Finite.equiv e.toLinearEquiv.symm
  have hfinrank_KD : Module.finrank K (K ⊗[F] D) = d * d := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one]
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex F D) := Module.Finite.finite_basis bKD
  let _instFintype : Fintype (Module.Basis.ofVectorSpaceIndex F D) := Fintype.ofFinite _
  have hfin_D : FiniteDimensional F D := Module.Finite.of_basis bD
  have hfinrank_D : Module.finrank F D = d * d := by
    rw [Module.finrank_eq_card_basis bD, ← Module.finrank_eq_card_basis bKD, hfinrank_KD]
  exact ⟨hfin_D, hfinrank_D⟩

/-- For a prime-degree division algebra `D` split by `K ⊗[F] D ≃ₐ[K] M_d(K)`, every non-scalar
element `x ∈ D` generates an `F`-subalgebra of `finrank` equal to `d`. -/
lemma finrank_adjoin_eq_prime {d : ℕ} (hd : Nat.Prime d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field K] [Algebra F K]
    [FiniteDimensional F D] (hfinrank_D : Module.finrank F D = d * d)
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : D) (hns : x ∉ Set.range (algebraMap F D)) :
    Module.finrank F (Algebra.adjoin F ({x} : Set D)) = d := by
  classical
  let L : Subalgebra F D := Algebra.adjoin F ({x} : Set D)
  have hfin_L : FiniteDimensional F L :=
    Submodule.finiteDimensional_of_le (le_top : L.toSubmodule ≤ ⊤)
  have hL_comm : ∀ a b : L, a * b = b * a := by
    intro a b
    have hrange : L = (Polynomial.aeval (R := F) x).range :=
      Algebra.adjoin_singleton_eq_range_aeval F x
    have ha : a.1 ∈ (Polynomial.aeval (R := F) x).range := hrange ▸ a.2
    have hb : b.1 ∈ (Polynomial.aeval (R := F) x).range := hrange ▸ b.2
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← hp, ← hq, ← map_mul, mul_comm p q, map_mul]
  let _instInvL : Inv L := ⟨fun a ↦
    if h0 : a.1 = 0 then 0 else ⟨a.1⁻¹, inv_mem_of_finiteDimensional_subalgebra L a.2 h0⟩⟩
  let _instCommRingL : CommRing L :=
    { (inferInstance : Ring L) with
      mul_comm := hL_comm }
  let _instFieldL : Field L :=
    { _instCommRingL, _instInvL with
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun a ha ↦ by
        have ha0 : a.1 ≠ 0 := fun h ↦ ha (Subtype.ext h)
        apply Subtype.ext
        change a.1 * (if h0 : a.1 = 0 then (0 : L) else ⟨a.1⁻¹, _⟩).1 = 1
        simp [ha0]
      inv_zero := by
        apply Subtype.ext
        change (if h0 : (0 : D) = 0 then (0 : L) else _).1 = 0
        simp
      nnqsmul := _
      qsmul := _ }
  let _instModLD : Module L D :=
    { smul := fun a y ↦ a.1 * y
      one_smul := fun y ↦ one_mul y
      mul_smul := fun a b y ↦ mul_assoc a.1 b.1 y
      smul_zero := fun a ↦ mul_zero a.1
      smul_add := fun a y z ↦ mul_add a.1 y z
      add_smul := fun a b y ↦ add_mul a.1 b.1 y
      zero_smul := fun y ↦ zero_mul y }
  let _instTower : IsScalarTower F L D :=
    ⟨fun r a y ↦ by
      change (r • a).1 * y = r • (a.1 * y)
      exact Algebra.smul_mul_assoc r a.1 y⟩
  have hmul_rank : Module.finrank F L * Module.finrank L D = d * d := by
    rw [Module.finrank_mul_finrank F L D, hfinrank_D]
  have hdvd : Module.finrank F L ∣ d * d := ⟨Module.finrank L D, hmul_rank.symm⟩
  have hne1 : Module.finrank F L ≠ 1 := by
    intro h1
    have hbot_le : (⊥ : Subalgebra F D).toSubmodule ≤ L.toSubmodule := by
      intro y hy
      obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hy
      exact L.algebraMap_mem r
    have hbot_rank : Module.finrank F (⊥ : Subalgebra F D).toSubmodule = 1 := by
      have hrange : (⊥ : Subalgebra F D).toSubmodule = LinearMap.range (Algebra.linearMap F D) := by
        ext y
        simp [Algebra.mem_bot]
      rw [hrange]
      have hinj : Function.Injective (Algebra.linearMap F D) := (algebraMap F D).injective
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    have heq : (⊥ : Subalgebra F D).toSubmodule = L.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hbot_le (hbot_rank.trans h1.symm)
    have hxL : x ∈ L.toSubmodule := Algebra.subset_adjoin (Set.mem_singleton x)
    rw [← heq] at hxL
    exact hns (Algebra.mem_bot.mp hxL)
  have hned2 : Module.finrank F L ≠ d * d := by
    intro hd2
    have htop : L.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfinrank_D]; exact hd2)
    have hD_comm : ∀ a b : D, a * b = b * a := by
      intro a b
      have ha : a ∈ L := by
        change a ∈ L.toSubmodule
        rw [htop]
        trivial
      have hb : b ∈ L := by
        change b ∈ L.toSubmodule
        rw [htop]
        trivial
      exact congrArg Subtype.val (hL_comm ⟨a, ha⟩ ⟨b, hb⟩)
    have hKD_comm : ∀ u v : K ⊗[F] D, u * v = v * u := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | tmul k₁ d₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
        | tmul k₂ d₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_comm k₁ k₂, hD_comm d₁ d₂]
    have hM_comm : ∀ A B : Matrix (Fin d) (Fin d) K, A * B = B * A := by
      intro A B
      have h1 := congrArg e (hKD_comm (e.symm A) (e.symm B))
      simpa [map_mul] using h1
    have hd2_le : 2 ≤ d := hd.two_le
    let E01 : Matrix (Fin d) (Fin d) K := Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : K)
    let E10 : Matrix (Fin d) (Fin d) K := Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ (1 : K)
    have h00 := congrFun (congrFun (hM_comm E01 E10) ⟨0, by omega⟩) ⟨0, by omega⟩
    have hlhs : (E01 * E10) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      simp [E01, E10, Matrix.mul_apply, Matrix.single_apply]
    have hrhs : (E10 * E01) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      simp [E01, E10, Matrix.mul_apply, Fin.ext_iff]
    rw [hlhs, hrhs] at h00
    exact one_ne_zero h00
  rw [← sq] at hdvd
  rcases (Nat.dvd_prime_pow hd).mp hdvd with ⟨k, hk, hfk⟩
  interval_cases k
  · exact (hne1 (by simpa using hfk)).elim
  · simpa using hfk
  · exact (hned2 (by simpa [sq] using hfk)).elim

/-- Helper: a linear combination `∑ i : Fin m, C (c i) * X ^ i.val` has `natDegree < m` whenever
`0 < m`. -/
lemma natDegree_fin_sum_C_mul_X_pow_lt {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (c : Fin m → F) :
    (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree < m := by
  have hle : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ i.val := by omega
    simp [hne]
  omega

/-- **Prime-degree division algebra minimal polynomial degree.** -/
theorem divisionAlgebra_minpoly_deg_eq_prime_proved {d : ℕ} (hd : Nat.Prime d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : D) (hns : x ∉ Set.range (algebraMap F D)) :
    (minpoly K (splitEmbed e x)).natDegree = d := by
  classical
  obtain ⟨hfin_D, hfinrank_D⟩ := finiteDimensional_and_finrank_of_split e
  let L : Subalgebra F D := Algebra.adjoin F ({x} : Set D)
  have hrank_L : Module.finrank F L = d :=
    finrank_adjoin_eq_prime hd hfinrank_D e x hns
  have hx_int : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hxL_mem : x ∈ L := Algebra.subset_adjoin (Set.mem_singleton x)
  -- Step 1: `(minpoly F x).natDegree = d`.
  have hmin_F_deg : (minpoly F x).natDegree = d := by
    let m := (minpoly F x).natDegree
    have hm_pos : 0 < m := minpoly.natDegree_pos hx_int
    have hmin_monic : (minpoly F x).Monic := minpoly.monic hx_int
    let pows : Fin m → L := fun i ↦ ⟨x ^ i.val, Subalgebra.pow_mem L hxL_mem i.val⟩
    have hpow_indep : LinearIndependent F pows := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let f : Polynomial F := ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val
      have hf_ann : Polynomial.aeval x f = 0 := by
        have hc' : ∑ i : Fin m, c i • x ^ i.val = 0 := by
          have := congrArg Subtype.val hc
          simpa [pows, AddSubmonoidClass.coe_finsetSum] using this
        simpa [f, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.smul_def] using hc'
      have hdvd_f : minpoly F x ∣ f := minpoly.dvd F x hf_ann
      have hf0 : f = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_f hne
        have hfdeg : f.natDegree < m := natDegree_fin_sum_C_mul_X_pow_lt hm_pos c
        omega
      intro i
      have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff i.val) hf0
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro j _ hji
        have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hpow_span : Submodule.span F (Set.range pows) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hrange : L = (Polynomial.aeval (R := F) x).range :=
        Algebra.adjoin_singleton_eq_range_aeval F x
      obtain ⟨p, hp⟩ := (hrange ▸ y.2 : y.1 ∈ (Polynomial.aeval (R := F) x).range)
      let r : Polynomial F := p %ₘ minpoly F x
      have hy_eq : y.1 = Polynomial.aeval x r := by
        have hdiv := Polynomial.modByMonic_add_div p (minpoly F x)
        have h1 := congrArg (Polynomial.aeval x) hdiv
        rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
        exact hp.symm.trans h1.symm
      have hr_deg : r.natDegree < m ∨ r = 0 := by
        by_cases hr0 : r = 0
        · exact Or.inr hr0
        · left
          refine Polynomial.natDegree_modByMonic_lt p hmin_monic fun h1 ↦ ?_
          dsimp only [m] at hm_pos
          rw [h1, Polynomial.natDegree_one] at hm_pos
          exact lt_irrefl 0 hm_pos
      have hy_sum : y = ∑ i : Fin m, r.coeff i.val • pows i := by
        apply Subtype.ext
        rw [hy_eq, AddSubmonoidClass.coe_finsetSum]
        rcases hr_deg with hlt | hr0
        · conv_lhs => rw [Polynomial.as_sum_range' r m hlt]
          rw [map_sum]
          have hrhs : ∑ i : Fin m, (r.coeff i.val • pows i : L).1 =
              ∑ k ∈ Finset.range m, r.coeff k • x ^ k := by
            simpa [pows] using Fin.sum_univ_eq_sum_range (fun k ↦ r.coeff k • x ^ k) m
          rw [hrhs]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Algebra.smul_def]
        · simp [hr0, pows]
      rw [hy_sum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hcard : Module.finrank F L = m := by
      rw [← finrank_top F L, ← hpow_span, finrank_span_eq_card hpow_indep, Fintype.card_fin]
    exact hcard.symm.trans hrank_L
  -- Step 2: Base change to `K` preserves the minimal polynomial degree.
  have hupper : (minpoly K (splitEmbed e x)).natDegree ≤ d := by
    let pK : Polynomial K := (minpoly F x).map (algebraMap F K)
    have hpK_monic : pK.Monic := (minpoly.monic hx_int).map (algebraMap F K)
    have hpK_deg : pK.natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hmin_F_deg]
    have hpK_ann : Polynomial.aeval (splitEmbed e x) pK = 0 := by
      dsimp only [pK]
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hdvdK : minpoly K (splitEmbed e x) ∣ pK := minpoly.dvd K _ hpK_ann
    have hle := Polynomial.natDegree_le_of_dvd hdvdK hpK_monic.ne_zero
    omega
  have hlower : d ≤ (minpoly K (splitEmbed e x)).natDegree := by
    have hF_indep : LinearIndependent F (fun i : Fin d ↦ x ^ i.val) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let f : Polynomial F := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.val
      have hf_ann : Polynomial.aeval x f = 0 := by
        simpa [f, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.smul_def] using hc
      have hdvd_f : minpoly F x ∣ f := minpoly.dvd F x hf_ann
      have hf0 : f = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_f hne
        have hfdeg : f.natDegree < d := natDegree_fin_sum_C_mul_X_pow_lt hd.pos c
        omega
      intro i
      have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff i.val) hf0
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro j _ hji
        have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hKD_indep : LinearIndependent K (fun i : Fin d ↦ (1 : K) ⊗ₜ[F] (x ^ i.val)) :=
      linearIndependent_includeRight (F := F) (D := D) (K := K) (v := fun i : Fin d ↦ x ^ i.val)
        hF_indep
    have hM_indep : LinearIndependent K (fun i : Fin d ↦ (splitEmbed e x) ^ i.val) := by
      have hfun : (fun i : Fin d ↦ (splitEmbed e x) ^ i.val) =
          e.toLinearEquiv ∘ (fun i : Fin d ↦ (1 : K) ⊗ₜ[F] (x ^ i.val)) := by
        funext i
        change (splitEmbed e x) ^ i.val = e ((1 : K) ⊗ₜ[F] (x ^ i.val))
        rw [← map_pow]
        simp [splitEmbed, Algebra.TensorProduct.includeRight_apply]
      rw [hfun]
      exact hKD_indep.map' e.toLinearEquiv.toLinearMap e.toLinearEquiv.ker
    by_contra hlt
    push Not at hlt
    let q := minpoly K (splitEmbed e x)
    have hq0 : q ≠ 0 := minpoly_matrix_ne_zero _
    have hq_ann : Polynomial.aeval (splitEmbed e x) q = 0 := minpoly.aeval K _
    have hsum : ∑ i : Fin d, q.coeff i.val • (splitEmbed e x) ^ i.val = 0 := by
      rw [← hq_ann]
      conv_rhs => rw [Polynomial.as_sum_range' q d hlt]
      rw [map_sum, Fin.sum_univ_eq_sum_range (fun k ↦ q.coeff k • (splitEmbed e x) ^ k) d]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Algebra.smul_def]
    have hall := (Fintype.linearIndependent_iff.mp hM_indep) (fun i : Fin d ↦ q.coeff i.val) hsum
    apply hq0
    rw [Polynomial.as_sum_range' q d hlt]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < d := Finset.mem_range.mp hk
    have hc0 : q.coeff k = 0 := hall ⟨k, hk'⟩
    simp [hc0]
  omega

/-- **Universal vanishing of `μ_∞` on odd-prime-degree division algebras (including `SL₁(D₃)`).** -/
theorem divisionAlgebra_muUltra_eq_zero_proved {d : ℕ} (hd : Nat.Prime d) (h3 : 3 ≤ d)
    {F D K : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [NontriviallyNormedField K] [Algebra F K]
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin d) (Fin d) K)
    (x : Dˣ) (hns : (x : D) ∉ Set.range (algebraMap F D)) :
    muUltra (splitEmbedGL e x) = 0 := by
  have hdeg : (minpoly K ((splitEmbedGL e x : Matrix.GeneralLinearGroup (Fin d) K) :
      Matrix (Fin d) (Fin d) K)).natDegree = d :=
    divisionAlgebra_minpoly_deg_eq_prime_proved hd e (x : D) hns
  exact muUltra_eq_zero_of_three_le_natDegree_minpoly_proved (by omega) (splitEmbedGL e x)
    (by omega)

end DivisionAlgebra

end PadicMu
end
