/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Barriers.Statement

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Universal adelic / product-of-places ping-pong collapse (Theorem 4)

Proves **Theorem 4 (`adelic_pingpong_collapse_to_real`)** together with the explicit slice helper
`adelic_pingpong_collapse_slices` used by Theorem 5: open-set Klein ping-pong on `X_ℝ × X_fin`
(for any family of primes `{p_i}` and any continuous `(∏_i SL₃(ℤ_[p_i]))`-space `X_fin`) collapses
via compact congruence subgroups and the tube lemma to purely real open-set Klein ping-pong on
`X_ℝ` for a finite-index congruence pair `(Δ ∩ Γ(N), B^m)`.
-/

@[expose] public section

namespace Z2Z2.Adelic

open Matrix Z2Z Z2Z2

/-! ### Compactness of `SL₃(ℤ_[p])` and congruence subgroups of `∏ i, SL₃(ℤ_[p i])` -/

private lemma padicInt_norm_add_le_max {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicInt.nonarchimedean x y

private lemma padicInt_norm_sum_fin3_le {p : ℕ} [Fact p.Prime] (f : Fin 3 → ℤ_[p]) {r : ℝ}
    (hf : ∀ c : Fin 3, ‖f c‖ ≤ r) :
    ‖∑ c : Fin 3, f c‖ ≤ r := by
  rw [Fin.sum_univ_three]
  exact (padicInt_norm_add_le_max _ _).trans (max_le
    ((padicInt_norm_add_le_max _ _).trans (max_le (hf 0) (hf 1))) (hf 2))

/-- `SL₃(ℤ_[p])` is compact as a closed subset of the compact space `M₃(ℤ_[p])`. -/
private lemma compactSpace_sl3_padicInt (p : ℕ) [Fact p.Prime] :
    CompactSpace (Matrix.SpecialLinearGroup (Fin 3) ℤ_[p]) := by
  let _ : CompactSpace (Matrix (Fin 3) (Fin 3) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → ℤ_[p]))
  have hclosed : IsClosed {M : Matrix (Fin 3) (Fin 3) ℤ_[p] | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Compact open congruence subgroup `H(F, k) = {g | ∀ i ∈ F, ‖(g i - 1) a b‖ ≤ p_i^{-k_i}}`
inside `∏ i, SL₃(ℤ_[p i])`. -/
private def padicCongruenceSubgroup {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (F : Finset ι) (k : ι → ℕ) :
    Subgroup (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) where
  carrier := {g | ∀ i ∈ F, ∀ a b : Fin 3,
    ‖((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) a b‖ ≤ (((p i : ℝ)⁻¹) ^ (k i))}
  one_mem' := by
    intro i _ a b
    simp only [Pi.one_apply, Matrix.SpecialLinearGroup.coe_one, sub_self, Matrix.zero_apply,
      norm_zero]
    positivity
  mul_mem' {g h} hg hh := by
    intro i hi a b
    have hsplit : (((g * h) i : Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) :
        Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1 =
        ((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) * (h i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) +
        ((h i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) := by
      simp [sub_mul, one_mul]
    rw [hsplit, Matrix.add_apply, Matrix.mul_apply]
    refine (padicInt_norm_add_le_max _ _).trans (max_le ?_ (hh i hi a b))
    refine padicInt_norm_sum_fin3_le _ fun c => ?_
    rw [norm_mul]
    have hle1 : ‖(h i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) c b‖ ≤ 1 := PadicInt.norm_le_one _
    have hnn : 0 ≤ (((p i : ℝ)⁻¹) ^ (k i)) := by positivity
    calc ‖((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) a c‖ *
            ‖(h i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) c b‖
        ≤ (((p i : ℝ)⁻¹) ^ (k i)) * 1 :=
          mul_le_mul (hg i hi a c) hle1 (norm_nonneg _) hnn
      _ = (((p i : ℝ)⁻¹) ^ (k i)) := mul_one _
  inv_mem' {g} hg := by
    intro i hi a b
    let B : Matrix (Fin 3) (Fin 3) ℤ_[p i] := ((g i)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i])
    have hBA : B * (g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) = 1 :=
      congrArg Subtype.val (inv_mul_cancel (g i))
    have hsplit : B - 1 = (-B) * ((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) := by
      rw [mul_sub, neg_mul, hBA, mul_one, sub_neg_eq_add, neg_add_eq_sub]
    change ‖(B - 1) a b‖ ≤ (((p i : ℝ)⁻¹) ^ (k i))
    rw [hsplit, Matrix.mul_apply]
    refine padicInt_norm_sum_fin3_le _ fun c => ?_
    rw [norm_mul]
    have hle1 : ‖(-B) a c‖ ≤ 1 := PadicInt.norm_le_one _
    have hnn : 0 ≤ (((p i : ℝ)⁻¹) ^ (k i)) := by positivity
    calc ‖(-B) a c‖ * ‖((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) c b‖
        ≤ 1 * (((p i : ℝ)⁻¹) ^ (k i)) :=
          mul_le_mul hle1 (hg i hi c b) (norm_nonneg _) (by positivity)
      _ = (((p i : ℝ)⁻¹) ^ (k i)) := one_mul _

private lemma isCompact_padicCongruenceSubgroup {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (F : Finset ι) (k : ι → ℕ) :
    IsCompact (padicCongruenceSubgroup p F k :
      Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i])) := by
  haveI : ∀ i : ι, CompactSpace (Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) :=
    fun i => compactSpace_sl3_padicInt (p i)
  have hclosed : IsClosed (padicCongruenceSubgroup p F k :
      Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i])) := by
    have hset : (padicCongruenceSubgroup p F k :
        Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i])) =
        ⋂ i ∈ F, ⋂ a : Fin 3, ⋂ b : Fin 3,
          {g | ‖((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) a b‖ ≤ (((p i : ℝ)⁻¹) ^ (k i))} := by
      ext g; simp [padicCongruenceSubgroup]
    rw [hset]
    refine isClosed_biInter fun i _ => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have hcont : Continuous (fun g : ∀ j : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p j] =>
        ‖((g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) a b‖) := by
      have hval : Continuous (fun M : Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i] =>
          (M : Matrix (Fin 3) (Fin 3) ℤ_[p i])) := continuous_subtype_val
      have h1 : Continuous (fun g : ∀ j : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p j] =>
          (g i : Matrix (Fin 3) (Fin 3) ℤ_[p i]) a b) :=
        ((continuous_apply b).comp ((continuous_apply a).comp
          (hval.comp (continuous_apply i))))
      exact (h1.sub continuous_const).norm
    exact isClosed_le hcont continuous_const
  exact hclosed.isCompact

/-- Any neighborhood `W` of `1` in `∏ i, SL₃(ℤ_[p i])` contains a congruence subgroup `H(F, k)`. -/
private lemma exists_padicCongruenceSubgroup_subset {ι : Type*} (p : ι → ℕ)
    [∀ i, Fact (p i).Prime]
    {W : Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i])} (hW : W ∈ nhds 1) :
    ∃ (F : Finset ι) (k : ι → ℕ),
      (padicCongruenceSubgroup p F k :
        Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i])) ⊆ W := by
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨F, U, hU_nhds, hFU⟩ := hW
  have hchoose : ∀ i : ι, ∃ ki : ℕ,
      {M : Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i] |
        ∀ a b : Fin 3, ‖((M : Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) a b‖ ≤
          (((p i : ℝ)⁻¹) ^ ki)} ⊆ U i := by
    intro i
    have hUi : U i ∈ nhds (⟨1, Matrix.det_one⟩ : Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) :=
      hU_nhds i
    rw [nhds_subtype_eq_comap] at hUi
    obtain ⟨V, hV_nhds, hV_sub⟩ := hUi
    let V' : Set (Fin 3 → Fin 3 → ℤ_[p i]) := V
    have hV_pi : V' ∈ nhds (fun a b : Fin 3 => (1 : Matrix (Fin 3) (Fin 3) ℤ_[p i]) a b) := hV_nhds
    rw [nhds_pi, Filter.mem_pi'] at hV_pi
    obtain ⟨_, Wrow, hWrow, hWrow_sub⟩ := hV_pi
    have hrow_k : ∀ a : Fin 3, ∃ ka : ℕ,
        ∀ v : Fin 3 → ℤ_[p i], (∀ b : Fin 3, ‖v b - (1 : Matrix (Fin 3) (Fin 3) ℤ_[p i]) a b‖ ≤
          (((p i : ℝ)⁻¹) ^ ka)) → v ∈ Wrow a := by
      intro a
      have hWa : Wrow a ∈ nhds (fun b : Fin 3 => (1 : Matrix (Fin 3) (Fin 3) ℤ_[p i]) a b) := hWrow a
      rw [nhds_pi, Filter.mem_pi'] at hWa
      obtain ⟨_, Wcol, hWcol, hWcol_sub⟩ := hWa
      have hcol_k : ∀ b : Fin 3, ∃ kab : ℕ,
          Metric.closedBall ((1 : Matrix (Fin 3) (Fin 3) ℤ_[p i]) a b) (((p i : ℝ)⁻¹) ^ kab) ⊆ Wcol b := by
        intro b
        obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (hWcol b)
        have hp_gt1 : (1 : ℝ) < (p i : ℝ) := by exact_mod_cast (Fact.out : (p i).Prime).one_lt
        obtain ⟨kab, hkab⟩ := exists_pow_lt_of_lt_one hε_pos (inv_lt_one_of_one_lt₀ hp_gt1)
        exact ⟨kab, (Metric.closedBall_subset_ball hkab).trans hball⟩
      choose kab hkab using hcol_k
      let ka : ℕ := max (kab 0) (max (kab 1) (kab 2))
      refine ⟨ka, fun v hv => hWcol_sub fun b _ => hkab b ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hle : kab b ≤ ka := by
        fin_cases b
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have hp_inv_le : ((p i : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : (p i).Prime).one_lt.le)
      exact (hv b).trans (pow_le_pow_of_le_one (by positivity) hp_inv_le hle)
    choose ka hka using hrow_k
    let ki : ℕ := max (ka 0) (max (ka 1) (ka 2))
    refine ⟨ki, fun M hM => hV_sub (hWrow_sub fun a _ => hka a (M.1 a) fun b => ?_)⟩
    have hle : ka a ≤ ki := by
      fin_cases a
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hp_inv_le : ((p i : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : (p i).Prime).one_lt.le)
    exact (hM a b).trans (pow_le_pow_of_le_one (by positivity) hp_inv_le hle)
  choose k hk using hchoose
  refine ⟨F, k, fun g hg => hFU fun i hi => hk i (hg i hi)⟩

/-- If `N = ∏ i ∈ F, p_i^{k_i}`, then `sl3IntToProdPadicInt p` maps `Γ(N)` into `H(F, k)`. -/
private lemma sl3IntToProdPadicInt_mem_padicCongruence {ι : Type*} (p : ι → ℕ)
    [∀ i, Fact (p i).Prime] (F : Finset ι) (k : ι → ℕ)
    {M : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hM : M ∈ principalCongruence (∏ i ∈ F, (p i) ^ (k i))) :
    sl3IntToProdPadicInt p M ∈ padicCongruenceSubgroup p F k := by
  intro i hi a b
  have hdvdN : ((p i : ℤ) ^ (k i)) ∣ ((∏ j ∈ F, (p j) ^ (k j) : ℕ) : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem (fun j => (p j) ^ (k j)) hi
  obtain ⟨q, hq⟩ := dvd_trans hdvdN (hM a b)
  have hentry : (((sl3IntToProdPadicInt p M i : Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) :
      Matrix (Fin 3) (Fin 3) ℤ_[p i]) - 1) a b =
      (((M : Matrix (Fin 3) (Fin 3) ℤ) - 1) a b : ℤ_[p i]) := by
    simp only [sl3IntToProdPadicInt, sl3IntToPadicInt, MonoidHom.pi_apply,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.sub_apply, Matrix.one_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    split_ifs <;> simp
  rw [hentry, hq]
  push_cast
  rw [norm_mul, norm_pow]
  have hp_norm : ‖((p i : ℤ_[p i]))‖ = ((p i : ℝ)⁻¹) := by
    simpa [PadicInt.norm_def] using (Padic.norm_p (p := p i))
  have hq_norm : ‖(q : ℤ_[p i])‖ ≤ 1 := PadicInt.norm_le_one _
  rw [hp_norm]
  calc (((p i : ℝ)⁻¹) ^ (k i)) * ‖(q : ℤ_[p i])‖
      ≤ (((p i : ℝ)⁻¹) ^ (k i)) * 1 := mul_le_mul_of_nonneg_left hq_norm (by positivity)
    _ = (((p i : ℝ)⁻¹) ^ (k i)) := mul_one _

/-! ### Finite-order congruence power and nontrivial congruence element in `Δ ≅ ℤ²` -/

/-- For every `N > 0` and `B ∈ SL₃(ℤ)`, there exists `m > 0` with `B^m ∈ Γ(N)`. -/
lemma exists_pow_mem_principalCongruence (N : ℕ) (hN : 0 < N)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    ∃ m : ℕ, 0 < m ∧ B ^ m ∈ principalCongruence N := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let red : ℕ → Matrix (Fin 3) (Fin 3) (ZMod N) :=
    fun k a b => (((B ^ k : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) a b : ZMod N)
  obtain ⟨k₁, k₂, hne, hred⟩ := Finite.exists_ne_map_eq_of_infinite red
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hred.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨k₂ - k₁, by omega, fun a b => ?_⟩
  have hpow : B ^ (k₂ - k₁) = B ^ k₂ * (B ^ k₁)⁻¹ := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add]
    congr 1; omega
  rw [hpow]
  have hsub : ((B ^ k₂ * (B ^ k₁)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) - 1 =
      ((B ^ k₂ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 - (B ^ k₁).1) * ((B ^ k₁)⁻¹).1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.sub_mul]
    have hmul : (B ^ k₁ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 * ((B ^ k₁)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (B ^ k₁))
    rw [hmul]
  rw [hsub, Matrix.mul_apply]
  refine Finset.dvd_sum fun c _ => dvd_mul_of_dvd_left ?_ _
  have hc : (((B ^ k₁ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 a c : ℤ) : ZMod N) =
      (((B ^ k₂ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 a c : ℤ) : ZMod N) :=
    congrFun (congrFun hred a) c
  have h0 : (((((B ^ k₂ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 a c -
      (B ^ k₁ : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 a c : ℤ) : ZMod N))) = 0 := by
    push_cast; rw [hc, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h0

/-- For every `N > 0`, `principalCongruence N` has finite index in `SL₃(ℤ)`. -/
lemma principalCongruence_finiteIndex (N : ℕ) (hN : 0 < N) :
    (principalCongruence N).FiniteIndex := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let φ : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod N) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  have hker : φ.ker = principalCongruence N := by
    ext M
    simp only [MonoidHom.mem_ker, principalCongruence, Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro h i j
      have hij := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod N) => X.1 i j) h
      change ((M.1 i j : ℤ) : ZMod N) = (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i j at hij
      have h0 : (((M.1 - 1) i j : ℤ) : ZMod N) = 0 := by
        simp only [Matrix.sub_apply, Matrix.one_apply]
        by_cases h' : i = j
        · subst h'; simp only [↓reduceIte, Int.cast_sub, Int.cast_one]
          simpa [Matrix.one_apply] using sub_eq_zero.mpr hij
        · simp only [h', ↓reduceIte, sub_zero]
          simpa [Matrix.one_apply, h'] using hij
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h0
    · intro h
      apply Subtype.ext; ext i j
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((M.1 - 1) i j) N).mpr (h i j)
      change ((M.1 i j : ℤ) : ZMod N) = (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i j
      by_cases h' : i = j
      · subst h'
        simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Int.cast_sub, Int.cast_one] at h0 ⊢
        exact sub_eq_zero.mp h0
      · simp only [Matrix.sub_apply, Matrix.one_apply, h', ↓reduceIte, sub_zero] at h0 ⊢
        exact h0
  rw [← hker]
  exact Subgroup.finiteIndex_ker φ

/-! ### Explicit slice collapse lemma and Theorem 4 -/

/-- Explicit compact-slice form of Theorem 4: produces `N, m > 0`, `B^m ∈ Γ(N)`, and a nonempty
compact subset `K ⊆ X_fin` such that the tube-lemma open sets
`A = {x | {x} ×ˢ K ⊆ U_B}` and `C = {x | {x} ×ˢ K ⊆ U_Δ}` form a real Klein ping-pong pair for
`(Δ ∩ Γ(N), B^m)`. -/
theorem adelic_pingpong_collapse_slices
    {X_ℝ X_fin : Type*} [TopologicalSpace X_ℝ] [TopologicalSpace X_fin]
    [MulAction (Matrix.SpecialLinearGroup (Fin 3) ℤ) X_ℝ]
    {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    [MulAction (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    [ContinuousSMul (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (B : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (U_Δ U_B : Set (X_ℝ × X_fin))
    (hUΔ_open : IsOpen U_Δ) (hUB_open : IsOpen U_B)
    (hUB_ne : U_B.Nonempty) (hdisj : Disjoint U_Δ U_B)
    (hΔ_pp : ∀ γ ∈ Δ, γ ≠ 1 → ∀ z ∈ U_B,
      (γ • z.1, sl3IntToProdPadicInt p γ • z.2) ∈ U_Δ)
    (hB_pp : ∀ n : ℤ, n ≠ 0 → ∀ z ∈ U_Δ,
      ((B ^ n) • z.1, sl3IntToProdPadicInt p (B ^ n) • z.2) ∈ U_B) :
    ∃ (N m : ℕ) (K : Set X_fin),
      0 < N ∧ 0 < m ∧ B ^ m ∈ principalCongruence N ∧ K.Nonempty ∧
      let A : Set X_ℝ := {x | ({x} : Set X_ℝ) ×ˢ K ⊆ U_B}
      let C : Set X_ℝ := {x | ({x} : Set X_ℝ) ×ˢ K ⊆ U_Δ}
      IsOpen A ∧ IsOpen C ∧ A.Nonempty ∧ C.Nonempty ∧ Disjoint A C ∧
      (∀ γ ∈ Δ ⊓ principalCongruence N, γ ≠ 1 → ∀ x ∈ A, γ • x ∈ C) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ x ∈ C, (B ^ m) ^ n • x ∈ A) := by
  obtain ⟨eΔ⟩ := hΔ
  obtain ⟨⟨x₀, y₀⟩, hz₀⟩ := hUB_ne
  -- Step 1: Open box `A₀ × V₀ ⊆ U_B` around `(x₀, y₀)` and open neighborhood `W ∋ 1` with `W • y₀ ⊆ V₀`.
  rw [isOpen_prod_iff] at hUB_open
  obtain ⟨A₀, V₀, _, hV₀_open, hx₀A₀, hy₀V₀, hbox⟩ := hUB_open x₀ y₀ hz₀
  have hcont_y₀ : Continuous (fun g : ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i] =>
      g • y₀) := continuous_id.smul continuous_const
  have hW_nhds : {g | g • y₀ ∈ V₀} ∈ nhds (1 : ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) :=
    hcont_y₀.continuousAt (by simpa [one_smul] using hV₀_open.mem_nhds hy₀V₀)
  obtain ⟨F, k, hFk_sub⟩ := exists_padicCongruenceSubgroup_subset p hW_nhds
  -- Step 2: Set `N = ∏ i ∈ F, p_i^{k_i}`, `H = H(F, k)`, and compact `H`-invariant orbit `K = H • y₀`.
  let N : ℕ := ∏ i ∈ F, (p i) ^ (k i)
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => pow_pos (Fact.out : (p i).Prime).pos _
  let H := padicCongruenceSubgroup p F k
  let K : Set X_fin := (fun g => g • y₀) ''
    (H : Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]))
  have hK_compact : IsCompact K :=
    (isCompact_padicCongruenceSubgroup p F k).image hcont_y₀
  have hy₀K : y₀ ∈ K := ⟨1, H.one_mem, one_smul _ _⟩
  have hK_ne : K.Nonempty := ⟨y₀, hy₀K⟩
  have hK_sub_V₀ : K ⊆ V₀ := by
    rintro _ ⟨g, hg, rfl⟩
    exact hFk_sub hg
  have hK_inv : ∀ g ∈ H, ∀ y ∈ K, g • y ∈ K := by
    rintro g hg _ ⟨h, hh, rfl⟩
    exact ⟨g * h, H.mul_mem hg hh, mul_smul g h y₀⟩
  -- Step 3: Find `m > 0` with `B^m ∈ Γ(N)` and nontrivial `γ₀ ∈ Δ ∩ Γ(N)`.
  obtain ⟨m, hm_pos, hBm⟩ := exists_pow_mem_principalCongruence N hN_pos B
  have hΔ_inf : Infinite Δ := Infinite.of_injective
    (fun n : ℤ => eΔ.symm (Multiplicative.ofAdd (n, 0)))
    (fun a b h => congrArg Prod.fst (congrArg Multiplicative.toAdd (eΔ.symm.injective h)))
  haveI : NeZero N := ⟨hN_pos.ne'⟩
  obtain ⟨γ₁, γ₂, hγne, hγred⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun γ : Δ => fun a b : Fin 3 => (γ.1.1 a b : ZMod N))
  have hγ₀_mem : γ₁.1 * γ₂.1⁻¹ ∈ Δ ⊓ principalCongruence N := by
    refine ⟨Δ.mul_mem γ₁.2 (Δ.inv_mem γ₂.2), fun a b => ?_⟩
    have hsub : ((γ₁.1 * γ₂.1⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) - 1 = (γ₁.1.1 - γ₂.1.1) * (γ₂.1⁻¹).1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.sub_mul]
      have hmul : γ₂.1.1 * (γ₂.1⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ₂.1)
      rw [hmul]
    rw [hsub, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => dvd_mul_of_dvd_left ?_ _
    have hc : (γ₁.1.1 a c : ZMod N) = (γ₂.1.1 a c : ZMod N) := congrFun (congrFun hγred a) c
    have h0 : (((γ₁.1.1 a c - γ₂.1.1 a c : ℤ) : ZMod N)) = 0 := by
      push_cast; rw [hc, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h0
  have hγ₀_ne : γ₁.1 * γ₂.1⁻¹ ≠ 1 := fun h1 => hγne (Subtype.ext (mul_inv_eq_one.mp h1))
  -- Step 4: Tube lemma openness and ping-pong for `A` and `C`!
  let A : Set X_ℝ := {x | ({x} : Set X_ℝ) ×ˢ K ⊆ U_B}
  let C : Set X_ℝ := {x | ({x} : Set X_ℝ) ×ˢ K ⊆ U_Δ}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, V, hU_open, _, hxU, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK_compact (isOpen_prod_iff.mpr hUB_open) hx
    refine Filter.mem_of_superset (hU_open.mem_nhds (hxU rfl)) fun x' hx' => ?_
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hUV ⟨hx', hKV hy⟩
  have hC_open : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, V, hU_open, _, hxU, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK_compact hUΔ_open hx
    refine Filter.mem_of_superset (hU_open.mem_nhds (hxU rfl)) fun x' hx' => ?_
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hUV ⟨hx', hKV hy⟩
  have hx₀A : x₀ ∈ A := by
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hbox ⟨hx₀A₀, hK_sub_V₀ hy⟩
  have hdisjAC : Disjoint A C := by
    rw [Set.disjoint_left]
    intro x hxA hxC
    exact Set.disjoint_left.mp hdisj
      (hxC (show (x, y₀) ∈ ({x} : Set X_ℝ) ×ˢ K from ⟨Set.mem_singleton x, hy₀K⟩))
      (hxA (show (x, y₀) ∈ ({x} : Set X_ℝ) ×ˢ K from ⟨Set.mem_singleton x, hy₀K⟩))
  have hΔ_real : ∀ γ ∈ Δ ⊓ principalCongruence N, γ ≠ 1 → ∀ x ∈ A, γ • x ∈ C := by
    intro γ ⟨hγΔ, hγN⟩ hγ1 x hxA
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    have hgH : sl3IntToProdPadicInt p γ ∈ H :=
      sl3IntToProdPadicInt_mem_padicCongruence p F k hγN
    have hy'K : (sl3IntToProdPadicInt p γ)⁻¹ • y ∈ K := hK_inv _ (H.inv_mem hgH) y hy
    have hmem := hΔ_pp γ hγΔ hγ1 (x, (sl3IntToProdPadicInt p γ)⁻¹ • y) (hxA ⟨rfl, hy'K⟩)
    simpa [smul_inv_smul] using hmem
  have hB_real : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ C, (B ^ m) ^ n • x ∈ A := by
    intro n hn x hxC
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    have hBmnN : (B ^ m) ^ n ∈ principalCongruence N := (principalCongruence N).zpow_mem hBm n
    have hgH : sl3IntToProdPadicInt p ((B ^ m) ^ n) ∈ H :=
      sl3IntToProdPadicInt_mem_padicCongruence p F k hBmnN
    have hy'K : (sl3IntToProdPadicInt p ((B ^ m) ^ n))⁻¹ • y ∈ K := hK_inv _ (H.inv_mem hgH) y hy
    have hmn_ne : (m : ℤ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast hm_pos.ne') hn
    have hpow_eq : (B ^ m) ^ n = B ^ ((m : ℤ) * n) := by
      rw [← zpow_natCast, ← _root_.zpow_mul]
    have hmem := hB_pp ((m : ℤ) * n) hmn_ne (x, (sl3IntToProdPadicInt p ((B ^ m) ^ n))⁻¹ • y)
      (hxC ⟨rfl, hy'K⟩)
    rw [← hpow_eq] at hmem
    simpa [smul_inv_smul] using hmem
  have hC_ne : C.Nonempty := ⟨(γ₁.1 * γ₂.1⁻¹) • x₀, hΔ_real _ hγ₀_mem hγ₀_ne x₀ hx₀A⟩
  exact ⟨N, m, K, hN_pos, hm_pos, hBm, hK_ne, hA_open, hC_open, ⟨x₀, hx₀A⟩, hC_ne,
    hdisjAC, hΔ_real, hB_real⟩

/-- **Theorem 4 (Universal adelic / product-of-places ping-pong collapse)**. -/
theorem adelic_pingpong_collapse_to_real
    {X_ℝ X_fin : Type*} [TopologicalSpace X_ℝ] [TopologicalSpace X_fin]
    [MulAction (Matrix.SpecialLinearGroup (Fin 3) ℤ) X_ℝ]
    {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    [MulAction (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    [ContinuousSMul (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3) ℤ_[p i]) X_fin]
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (B : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (U_Δ U_B : Set (X_ℝ × X_fin))
    (hUΔ_open : IsOpen U_Δ) (hUB_open : IsOpen U_B)
    (hUB_ne : U_B.Nonempty) (hdisj : Disjoint U_Δ U_B)
    (hΔ_pp : ∀ γ ∈ Δ, γ ≠ 1 → ∀ z ∈ U_B,
      (γ • z.1, sl3IntToProdPadicInt p γ • z.2) ∈ U_Δ)
    (hB_pp : ∀ n : ℤ, n ≠ 0 → ∀ z ∈ U_Δ,
      ((B ^ n) • z.1, sl3IntToProdPadicInt p (B ^ n) • z.2) ∈ U_B) :
    ∃ (N m : ℕ), 0 < N ∧ 0 < m ∧ B ^ m ∈ principalCongruence N ∧
      ∃ A C : Set X_ℝ,
        IsOpen A ∧ IsOpen C ∧ A.Nonempty ∧ C.Nonempty ∧ Disjoint A C ∧
        (∀ γ ∈ Δ ⊓ principalCongruence N, γ ≠ 1 → ∀ x ∈ A, γ • x ∈ C) ∧
        (∀ n : ℤ, n ≠ 0 → ∀ x ∈ C, (B ^ m) ^ n • x ∈ A) := by
  obtain ⟨N, m, K, hN, hm, hBm, _, hA_open, hC_open, hA_ne, hC_ne, hdisjAC, hΔ_r, hB_r⟩ :=
    adelic_pingpong_collapse_slices p Δ hΔ B U_Δ U_B hUΔ_open hUB_open hUB_ne hdisj hΔ_pp hB_pp
  exact ⟨N, m, hN, hm, hBm, _, _, hA_open, hC_open, hA_ne, hC_ne, hdisjAC, hΔ_r, hB_r⟩

end Z2Z2.Adelic
