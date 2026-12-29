/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.TraceBilin

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Master Trace-Gram Clique Rigidity Theorem

Proves `KappaPred.TraceGram.master_trace_clique_rigidity`: over any rigid trace field `K ⊆ ℂ`,
every finite projective sub-2 trace clique `T ⊆ SL₂(K)` containing `1` satisfies one of six
structural alternatives witnessed inside `Subgroup.closure T`.
-/

@[expose] public section

namespace KappaPred.TraceGram

open Collision Finset Matrix SL2FiniteGroups TraceGramData BianchiRing

/-- The six structural alternatives for a projective sub-2 trace clique `T ⊆ SL₂(K)`. -/
private def CliqueConclusion {K : Subfield ℂ} (T : Finset (SL2 K)) : Prop :=
  let G := Subgroup.closure (T : Set (SL2 K))
  T.card ≤ 1 ∨
  (T.card ≤ 2 ∧ ∃ g ∈ T, Matrix.trace g.1 = 0) ∨
  (T.card ≤ 3 ∧ ∃ g ∈ T, Matrix.trace g.1 = -1 ∨ Matrix.trace g.1 = 1) ∨
  (T.card ≤ 4 ∧ ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧
    Matrix.trace (u * v⁻¹).1 = 0) ∨
  (T.card ≤ 6 ∧ ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 0 ∧
    Matrix.trace (u * v⁻¹).1 = 0) ∨
  (T.card ≤ 12 ∧ ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 1 ∧
    Matrix.trace (u * v⁻¹).1 = 0)

private lemma neg_mem_m101 {t : ℤ} (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    -t = -1 ∨ -t = 0 ∨ -t = 1 := by
  rcases ht with rfl | rfl | rfl <;> decide

private lemma det3_ne_zero_has_zero_or_one {a b c : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (hc : c = -1 ∨ c = 0 ∨ c = 1)
    (hdet : det3 a b c ≠ 0) :
    a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 ∨ c = 0 ∨ c = 1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  · exfalso; exact hdet (by decide)
  all_goals tauto

private lemma quad4_id_32_det3 {p0 p1 p2 p3 : Fin 3}
    (h32 : quad4 0 0 0 0 0 0 (val3 p0) (val3 p1) (val3 p2) (val3 p3) = 32) :
    det3 0 (val3 p0) (val3 p1) = 4 := by
  revert p0 p1 p2 p3 h32; decide

private lemma clique_tr_int {K : Subfield ℂ} {T : Finset (SL2 K)}
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    {u v : SL2 K} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    ∃ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) ∧ Matrix.trace (u * v⁻¹).1 = (t : K) := by
  have hmem := hclique u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h
  · exact ⟨-1, Or.inl rfl, by simpa using h⟩
  · exact ⟨0, Or.inr (Or.inl rfl), by simpa using h⟩
  · exact ⟨1, Or.inr (Or.inr rfl), by simpa using h⟩

private lemma clique_ne_neg {K : Subfield ℂ} {T : Finset (SL2 K)}
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    {u v : SL2 K} (hu : u ∈ T) (hv : v ∈ T) :
    u ≠ negOneSL2 K * v := by
  intro hneg
  have huv : u ≠ v := by rw [hneg]; exact (sl2_ne_neg_self v).symm
  have htr := hclique u hu v hv huv
  have hratio : u * v⁻¹ = negOneSL2 K := by rw [hneg]; group
  rw [hratio, sl2_trace_negOne] at htr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htr
  rcases htr with h | h | h <;> norm_num at h

private lemma clique_norm_el {K : Subfield ℂ} {u : SL2 K} {t : ℤ}
    (hu : Matrix.trace u.1 = (t : K)) (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ∃ (u' : SL2 K) (s : Fin 2), Matrix.trace u'.1 = (val2 s : K) ∧
      ((val2 s = t ∧ u' = u) ∨ (val2 s = -t ∧ u' = negOneSL2 K * u)) := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨negOneSL2 K * u, 1, by rw [negOneSL2_trace, hu]; simp [val2], Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨u, 0, by simpa [val2] using hu, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨u, 1, by simpa [val2] using hu, Or.inl ⟨rfl, rfl⟩⟩

private lemma clique_tr_pm {K : Subfield ℂ} {T : Finset (SL2 K)}
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    {u u' v v' : SL2 K} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (hu' : u' = u ∨ u' = negOneSL2 K * u) (hv' : v' = v ∨ v' = negOneSL2 K * v) :
    ∃ s : Fin 3, Matrix.trace (u' * v'⁻¹).1 = (val3 s : K) := by
  obtain ⟨t, ht_set, htr⟩ := clique_tr_int hclique hu hv huv
  rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
  · obtain ⟨s, hs⟩ := val3_surj ht_set
    exact ⟨s, by rw [hu', hv', hs]; exact htr⟩
  · obtain ⟨s, hs⟩ := val3_surj (neg_mem_m101 ht_set)
    refine ⟨s, ?_⟩
    have hmul : u' * v'⁻¹ = negOneSL2 K * (u * v⁻¹) := by
      rw [hu', hv', _root_.mul_inv_rev, negOneSL2_inv, ← mul_assoc, negOneSL2_comm (u * v⁻¹)]
    rw [hmul, negOneSL2_trace, htr, hs]; simp
  · obtain ⟨s, hs⟩ := val3_surj (neg_mem_m101 ht_set)
    refine ⟨s, ?_⟩
    rw [hu', hv', mul_assoc, negOneSL2_trace, htr, hs]; simp
  · obtain ⟨s, hs⟩ := val3_surj ht_set
    refine ⟨s, ?_⟩
    have hmul : u' * v'⁻¹ = u * v⁻¹ := by
      rw [hu', hv', _root_.mul_inv_rev, negOneSL2_inv, mul_assoc, ← mul_assoc u,
        negOneSL2_comm (u * v⁻¹), ← mul_assoc, negOneSL2_sq, one_mul]
    rw [hmul, hs]; exact htr

private lemma clique_negOne_mem {K : Subfield ℂ} {G : Subgroup (SL2 K)}
    {g h : SL2 K} {a b c : ℤ} (hgG : g ∈ G) (hhG : h ∈ G)
    (hga : Matrix.trace g.1 = (a : K)) (hhb : Matrix.trace h.1 = (b : K))
    (hgh : Matrix.trace (g * h⁻¹).1 = (c : K))
    (ha_set : a = -1 ∨ a = 0 ∨ a = 1) (hb_set : b = -1 ∨ b = 0 ∨ b = 1)
    (hc_set : c = -1 ∨ c = 0 ∨ c = 1) (hdet : det3 a b c ≠ 0) :
    negOneSL2 K ∈ G := by
  have hghG : g * h⁻¹ ∈ G := Subgroup.mul_mem _ hgG (Subgroup.inv_mem _ hhG)
  rcases det3_ne_zero_has_zero_or_one ha_set hb_set hc_set hdet with
      rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : Matrix.trace g.1 = 0 := by rw [hga]; simp
    rw [← (order_of_trace_zero h0).1]; exact Subgroup.pow_mem _ hgG 2
  · have h1 : Matrix.trace g.1 = 1 := by rw [hga]; simp
    rw [← (order_of_trace_one h1).1]; exact Subgroup.pow_mem _ hgG 3
  · have h0 : Matrix.trace h.1 = 0 := by rw [hhb]; simp
    rw [← (order_of_trace_zero h0).1]; exact Subgroup.pow_mem _ hhG 2
  · have h1 : Matrix.trace h.1 = 1 := by rw [hhb]; simp
    rw [← (order_of_trace_one h1).1]; exact Subgroup.pow_mem _ hhG 3
  · have h0 : Matrix.trace (g * h⁻¹).1 = 0 := by rw [hgh]; simp
    rw [← (order_of_trace_zero h0).1]; exact Subgroup.pow_mem _ hghG 2
  · have h1 : Matrix.trace (g * h⁻¹).1 = 1 := by rw [hgh]; simp
    rw [← (order_of_trace_one h1).1]; exact Subgroup.pow_mem _ hghG 3

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α).card ≤ 3 := by
  calc ({x, y, z} : Finset α).card
      ≤ ({y, z} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({z} : Finset α).card + 1 + 1 := by linarith [Finset.card_insert_le y ({z} : Finset α)]
    _ = 3 := by simp

private lemma card_quad_le_four {α : Type*} [DecidableEq α] (w x y z : α) :
    ({w, x, y, z} : Finset α).card ≤ 4 := by
  calc ({w, x, y, z} : Finset α).card
      ≤ ({x, y, z} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ 4 := by linarith [card_triple_le_three x y z]

/-- Helper for the rank-2 case: all triples `(1, g, h)` have singular `det3 = 0`. -/
private lemma clique_rank2_case {K : Subfield ℂ} (hK : IsRigidTraceField K)
    {T : Finset (SL2 K)} (h1T : (1 : SL2 K) ∈ T)
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    {g : SL2 K} (hgT : g ∈ T) {a : ℤ}
    (ha_set : a = -1 ∨ a = 0 ∨ a = 1) (hga : Matrix.trace g.1 = (a : K))
    (hno3 : ∀ h ∈ T, h ≠ 1 → h ≠ g →
      ∃ b c : ℤ, Matrix.trace h.1 = (b : K) ∧ Matrix.trace (g * h⁻¹).1 = (c : K) ∧
        det3 a b c = 0) :
    CliqueConclusion T := by
  classical
  have hall_inv : ∀ h ∈ T, h ≠ 1 → h ≠ g →
      (a = -1 ∨ a = 1) ∧ (h = g⁻¹ ∨ h = negOneSL2 K * g⁻¹) := by
    intro h hhT hh1 hhg
    obtain ⟨b, hb_set, hhb⟩ := clique_tr_int hclique hhT h1T hh1
    rw [inv_one, mul_one] at hhb
    obtain ⟨c, hc_set, hgh_c⟩ := clique_tr_int hclique hgT hhT hhg.symm
    obtain ⟨b', c', hhb', hgh', hd0⟩ := hno3 h hhT hh1 hhg
    have hbb : b' = b := by
      have hC : ((b' : ℤ) : ℂ) = (b : ℂ) := congrArg Subtype.val (hhb'.symm.trans hhb)
      exact_mod_cast hC
    have hcc : c' = c := by
      have hC : ((c' : ℤ) : ℂ) = (c : ℂ) := congrArg Subtype.val (hgh'.symm.trans hgh_c)
      exact_mod_cast hC
    rw [hbb, hcc] at hd0
    exact gram3_det_zero_imp_inv hK.1 hga hhb hgh_c ha_set hb_set hc_set hd0
  have hcard3_of_pm1 : T.card ≤ 3 → (a = -1 ∨ a = 1) → CliqueConclusion T := by
    intro hT3 ha1
    refine Or.inr (Or.inr (Or.inl ⟨hT3, g, hgT, ?_⟩))
    rcases ha1 with rfl | rfl
    · exact Or.inl (by rw [hga]; simp)
    · exact Or.inr (by rw [hga]; simp)
  have hT3_of_inv : T.card ≤ 3 := by
    by_cases hg_inv : g⁻¹ ∈ T
    · have hsub : T ⊆ {1, g, g⁻¹} := by
        intro x hx
        by_cases h1 : x = 1; · simp [h1]
        by_cases h2 : x = g; · simp [h2]
        rcases (hall_inv x hx h1 h2).2 with rfl | rfl
        · simp
        · exact (clique_ne_neg hclique hx hg_inv rfl).elim
      exact (Finset.card_le_card hsub).trans (card_triple_le_three 1 g g⁻¹)
    · have hsub : T ⊆ {1, g, negOneSL2 K * g⁻¹} := by
        intro x hx
        by_cases h1 : x = 1; · simp [h1]
        by_cases h2 : x = g; · simp [h2]
        rcases (hall_inv x hx h1 h2).2 with rfl | rfl
        · exact (hg_inv hx).elim
        · simp
      exact (Finset.card_le_card hsub).trans (card_triple_le_three 1 g (negOneSL2 K * g⁻¹))
  rcases ha_set with rfl | rfl | rfl
  · exact hcard3_of_pm1 hT3_of_inv (Or.inl rfl)
  · have hsub : T ⊆ {1, g} := by
      intro x hx
      by_cases h1 : x = 1; · simp [h1]
      by_cases h2 : x = g; · simp [h2]
      have hcontr := (hall_inv x hx h1 h2).1
      omega
    have hT2 : T.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    exact Or.inr (Or.inl ⟨hT2, g, hgT, by rw [hga]; simp⟩)
  · exact hcard3_of_pm1 hT3_of_inv (Or.inr rfl)

/-- Helper: sign-flipping rows/cols of a `4 × 4` Gram matrix conjugates it by a `±1` diagonal
matrix `D` with `D.det ^ 2 = 1`. -/
private lemma gram4_sign_flip_det_eq {K : Subfield ℂ}
    (X Y : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (hsign : ∀ i : Fin 4, Y i = X i ∨ Y i = -X i) :
    (Matrix.of fun i j : Fin 4 ↦ traceBilin (Y i) (Y j)).det =
      (Matrix.of fun i j : Fin 4 ↦ traceBilin (X i) (X j)).det := by
  classical
  let s : Fin 4 → K := fun i ↦ if Y i = X i then 1 else -1
  have hs : ∀ i : Fin 4, Y i = s i • X i := fun i ↦ by
    rcases hsign i with h1 | h2
    · simp [s, h1]
    · by_cases heq : Y i = X i
      · simp [s, heq]
      · simp [s, h2]
  let D : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal s
  have hGrel : (Matrix.of fun i j : Fin 4 ↦ traceBilin (Y i) (Y j)) =
      D * (Matrix.of fun i j : Fin 4 ↦ traceBilin (X i) (X j)) * D := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply, D, Matrix.diagonal_apply,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hs i, hs j, traceBilin_smul_left, traceBilin_symm,
      traceBilin_smul_left, traceBilin_symm]
    ring
  have hDdet : D.det ^ 2 = 1 := by
    have hd : D.det = s 0 * s 1 * s 2 * s 3 := by
      simp [D, Matrix.det_diagonal, Fin.prod_univ_four]
    have hsq : ∀ i : Fin 4, s i ^ 2 = 1 := fun i ↦ by simp only [s]; split_ifs <;> ring
    rw [hd]
    calc (s 0 * s 1 * s 2 * s 3) ^ 2
        = s 0 ^ 2 * s 1 ^ 2 * s 2 ^ 2 * s 3 ^ 2 := by ring
      _ = 1 := by rw [hsq 0, hsq 1, hsq 2, hsq 3]; ring
  rw [hGrel, Matrix.det_mul, Matrix.det_mul]
  calc D.det * (Matrix.of fun i j : Fin 4 ↦ traceBilin (X i) (X j)).det * D.det
      = D.det ^ 2 * (Matrix.of fun i j : Fin 4 ↦ traceBilin (X i) (X j)).det := by ring
    _ = (Matrix.of fun i j : Fin 4 ↦ traceBilin (X i) (X j)).det := by rw [hDdet, one_mul]

/-- Helper: if a `4 × 4` Gram matrix of `X4' : Fin 4 → SL2 K` is non-singular over a field avoiding
`√(-3)`, then every `3 × 3` principal minor has nonzero `det3`. -/
private lemma gram4_no_zero_minor3 {K : Subfield ℂ} (h3 : ∀ x ∈ K, x ^ 2 ≠ (-3 : ℂ))
    {X4' : Fin 4 → SL2 K}
    (hdet4K_ne : (Matrix.of fun i j : Fin 4 ↦ traceBilin (X4' i).1 (X4' j).1).det ≠ 0)
    {i₀ i₁ i₂ : Fin 4} {x y z : ℤ} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hx : Matrix.trace (X4' i₁ * (X4' i₀)⁻¹).1 = (x : K))
    (hy : Matrix.trace (X4' i₂ * (X4' i₀)⁻¹).1 = (y : K))
    (hz : Matrix.trace (X4' i₁ * (X4' i₂)⁻¹).1 = (z : K))
    (hxs : x = -1 ∨ x = 0 ∨ x = 1) (hys : y = -1 ∨ y = 0 ∨ y = 1)
    (hzs : z = -1 ∨ z = 0 ∨ z = 1) :
    det3 x y z ≠ 0 := by
  classical
  intro hd0
  have hinv := gram3_det_zero_imp_inv h3 (g := X4' i₁ * (X4' i₀)⁻¹)
    (h := X4' i₂ * (X4' i₀)⁻¹) hx hy
    (by have : (X4' i₁ * (X4' i₀)⁻¹) * (X4' i₂ * (X4' i₀)⁻¹)⁻¹ = X4' i₁ * (X4' i₂)⁻¹ := by group
        rw [this]; exact hz) hxs hys hzs hd0
  have hch := sl2_add_inv_eq_trace_smul (X4' i₁ * (X4' i₀)⁻¹)
  rw [hx] at hch
  have hinv_mat : ((X4' i₁ * (X4' i₀)⁻¹)⁻¹).1 = (x : K) • 1 - (X4' i₁ * (X4' i₀)⁻¹).1 := by
    rw [← hch]; abel
  have hdep : ∃ c₀ c₁ : K, (X4' i₂).1 = c₀ • (X4' i₀).1 + c₁ • (X4' i₁).1 := by
    have hmul1 : (X4' i₁ * (X4' i₀)⁻¹).1 * (X4' i₀).1 = (X4' i₁).1 := by
      rw [← SpecialLinearGroup.coe_mul]; simp
    rcases hinv.2 with h1 | h2
    · refine ⟨(x : K), -1, ?_⟩
      have hmul : (X4' i₂).1 = ((X4' i₁ * (X4' i₀)⁻¹)⁻¹).1 * (X4' i₀).1 := by
        have : X4' i₂ = (X4' i₁ * (X4' i₀)⁻¹)⁻¹ * X4' i₀ := by rw [← h1]; group
        rw [this, SpecialLinearGroup.coe_mul]
      rw [hmul, hinv_mat, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hmul1]
      apply Matrix.ext; intro r c; simp [sub_eq_add_neg]
    · refine ⟨-(x : K), 1, ?_⟩
      have hmul : (X4' i₂).1 = -(((X4' i₁ * (X4' i₀)⁻¹)⁻¹).1 * (X4' i₀).1) := by
        have : X4' i₂ = negOneSL2 K * ((X4' i₁ * (X4' i₀)⁻¹)⁻¹ * X4' i₀) := by
          rw [← mul_assoc, ← h2]; group
        rw [this, negOneSL2_mul_coe, SpecialLinearGroup.coe_mul]
      rw [hmul, hinv_mat, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hmul1]
      apply Matrix.ext; intro r c; simp; ring
  obtain ⟨c₀, c₁, hcdep⟩ := hdep
  let v : Fin 4 → K := fun i ↦
    if i = i₂ then 1 else if i = i₀ then -c₀ else if i = i₁ then -c₁ else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i₂; simp [v] at this
  have hsum_mat : ∑ i : Fin 4, v i • (X4' i).1 = 0 := by
    have hpt : ∀ i : Fin 4, v i • (X4' i).1 =
        (if i = i₂ then (X4' i).1 else 0) +
        (if i = i₀ then (-c₀) • (X4' i).1 else 0) +
        (if i = i₁ then (-c₁) • (X4' i).1 else 0) := fun i ↦ by
      by_cases hi2 : i = i₂
      · subst hi2; simp [v, h02.symm, h12.symm]
      · by_cases hi0 : i = i₀
        · subst hi0; simp [v, h02, h01]
        · by_cases hi1 : i = i₁
          · subst hi1; simp [v, hi2, hi0]
          · simp [v, hi2, hi0, hi1]
    have hpart : ∑ i : Fin 4, v i • (X4' i).1 =
        (X4' i₂).1 + (-c₀) • (X4' i₀).1 + (-c₁) • (X4' i₁).1 := by
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hpart, hcdep, neg_smul, neg_smul]; abel
  have hmulv : (Matrix.of fun i j : Fin 4 ↦ traceBilin (X4' i).1 (X4' j).1).mulVec v = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h0 : traceBilin (X4' j).1 (∑ i : Fin 4, v i • (X4' i).1) = 0 := by
      rw [hsum_mat]; unfold traceBilin; simp
    rw [traceBilin_sum_right] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [traceBilin_symm (X4' j).1 (v i • (X4' i).1), traceBilin_smul_left,
      traceBilin_symm (X4' i).1 (X4' j).1, mul_comm]
  exact hdet4K_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmulv⟩)

/-- Helper: lift a `3 × 3` Gram triple inside `G` with `det3 = 6` or `4` to a `Dic₃` or `2A₄`
witness pair in `G`. -/
private lemma minor3_pair_in_subgroup {K : Subfield ℂ} {G : Subgroup (SL2 K)}
    {u₀ u₁ u₂ : SL2 K} {x y z : ℤ}
    (hu₀ : u₀ ∈ G) (hu₁ : u₁ ∈ G) (hu₂ : u₂ ∈ G)
    (hx : Matrix.trace (u₁ * u₀⁻¹).1 = (x : K))
    (hy : Matrix.trace (u₂ * u₀⁻¹).1 = (y : K))
    (hz : Matrix.trace (u₁ * u₂⁻¹).1 = (z : K))
    (hxs : x = -1 ∨ x = 0 ∨ x = 1) (hys : y = -1 ∨ y = 0 ∨ y = 1)
    (hzs : z = -1 ∨ z = 0 ∨ z = 1) :
    (det3 x y z = 6 → ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 0 ∧
      Matrix.trace (u * v⁻¹).1 = 0) ∧
    (det3 x y z = 4 → ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 1 ∧
      Matrix.trace (u * v⁻¹).1 = 0) := by
  have hle : Subgroup.closure ({u₁ * u₀⁻¹, u₂ * u₀⁻¹} : Set (SL2 K)) ≤ G :=
    (Subgroup.closure_le _).2 (by
      rintro w (rfl | rfl)
      · exact Subgroup.mul_mem _ hu₁ (Subgroup.inv_mem _ hu₀)
      · exact Subgroup.mul_mem _ hu₂ (Subgroup.inv_mem _ hu₀))
  have hgp := gram3_pair_of_det (g := u₁ * u₀⁻¹) (h := u₂ * u₀⁻¹) hx hy
    (by
      have hmul : (u₁ * u₀⁻¹) * (u₂ * u₀⁻¹)⁻¹ = u₁ * u₂⁻¹ := by group
      rw [hmul]; exact hz)
    hxs hys hzs
  exact ⟨fun h6 ↦ by obtain ⟨u, hu, v, hv, htr⟩ := hgp.2.1 h6; exact ⟨u, hle hu, v, hle hv, htr⟩,
    fun h4 ↦ by obtain ⟨u, hu, v, hv, htr⟩ := hgp.2.2 h4; exact ⟨u, hle hu, v, hle hv, htr⟩⟩

/-- Helper: `2 * R.card ≤ countQuad4 ...` for any finite set `R ⊆ T \ {1, g, h, k}` against a
non-singular `4 × 4` trace basis `X4'`. -/
private lemma rank4_remainder_bound {K : Subfield ℂ} {T R : Finset (SL2 K)}
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    (hRT : R ⊆ T) (X4' : Fin 4 → SL2 K) {sa sb sc : Fin 2} {sd se sf : Fin 3}
    (hG4' : ∀ i j : Fin 4,
      traceBilin (X4' i).1 (X4' j).1 =
        (gram4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) i j : K))
    (hdet4'_ne : det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) ≠ 0)
    (hR_vec : ∀ x ∈ R, ∃ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      traceBilin x.1 (X4' 0).1 = (val3 p.1 : K) ∧
      traceBilin x.1 (X4' 1).1 = (val3 p.2.1 : K) ∧
      traceBilin x.1 (X4' 2).1 = (val3 p.2.2.1 : K) ∧
      traceBilin x.1 (X4' 3).1 = (val3 p.2.2.2 : K)) :
    2 * R.card ≤
      countQuad4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)
        (2 * det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)) := by
  classical
  have hgram4 := gram4_inj_and_quad X4' hG4' hdet4'_ne
  choose fv hfv using fun x : R ↦ hR_vec x.1 x.2
  let fR : SL2 K → Fin 3 × Fin 3 × Fin 3 × Fin 3 := fun x ↦
    if hx : x ∈ R then fv ⟨x, hx⟩ else (1, 1, 1, 1)
  let neg3 : Fin 3 → Fin 3 | 0 => 2 | 1 => 1 | 2 => 0
  have hneg3_val : ∀ i : Fin 3, val3 (neg3 i) = -val3 i := by decide
  have hneg3_inv : ∀ i : Fin 3, neg3 (neg3 i) = i := by decide
  let neg3_4 : Fin 3 × Fin 3 × Fin 3 × Fin 3 → Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
    fun p ↦ (neg3 p.1, neg3 p.2.1, neg3 p.2.2.1, neg3 p.2.2.2)
  have hneg3_4_inv : ∀ p, neg3_4 (neg3_4 p) = p := fun ⟨_, _, _, _⟩ ↦ by
    simp [neg3_4, hneg3_inv]
  have hquad_neg : ∀ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      quad4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)
        (val3 (neg3_4 p).1) (val3 (neg3_4 p).2.1)
        (val3 (neg3_4 p).2.2.1) (val3 (neg3_4 p).2.2.2) =
      quad4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)
        (val3 p.1) (val3 p.2.1) (val3 p.2.2.1) (val3 p.2.2.2) := by
    intro p; simp only [neg3_4, hneg3_val, quad4]; ring
  let V : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    Finset.univ.filter fun p ↦
      quad4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)
        (val3 p.1) (val3 p.2.1) (val3 p.2.2.1) (val3 p.2.2.2) ==
      2 * det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)
  have hmemV : ∀ x ∈ R, fR x ∈ V := by
    intro x hx
    have hfRx : fR x = fv ⟨x, hx⟩ := by simp [fR, hx]
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, hfRx]
    have hspec := hfv ⟨x, hx⟩
    exact hgram4.2 x (fun i ↦ match i with
      | 0 => val3 (fv ⟨x, hx⟩).1 | 1 => val3 (fv ⟨x, hx⟩).2.1
      | 2 => val3 (fv ⟨x, hx⟩).2.2.1 | 3 => val3 (fv ⟨x, hx⟩).2.2.2)
      (fun i ↦ match i with | 0 => hspec.1 | 1 => hspec.2.1 | 2 => hspec.2.2.1 | 3 => hspec.2.2.2)
  have hnegV : ∀ x ∈ R, neg3_4 (fR x) ∈ V := by
    intro x hx
    have hm := hmemV x hx
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hm ⊢
    rw [hquad_neg, hm]
  have hfR_inj : Set.InjOn fR R := by
    intro x hx y hy hxy
    have hx' : x ∈ R := Finset.mem_coe.mp hx
    have hy' : y ∈ R := Finset.mem_coe.mp hy
    have hsx := hfv ⟨x, hx'⟩
    have hsy := hfv ⟨y, hy'⟩
    have hfRx : fR x = fv ⟨x, hx'⟩ := by simp [fR, hx']
    have hfRy : fR y = fv ⟨y, hy'⟩ := by simp [fR, hy']
    rw [hfRx, hfRy] at hxy
    apply Subtype.ext
    apply hgram4.1 x.1 y.1
    intro i
    match i with
    | 0 => rw [hsx.1, hsy.1, hxy]
    | 1 => rw [hsx.2.1, hsy.2.1, hxy]
    | 2 => rw [hsx.2.2.1, hsy.2.2.1, hxy]
    | 3 => rw [hsx.2.2.2, hsy.2.2.2, hxy]
  have hfR_neg_inj : Set.InjOn (fun x ↦ neg3_4 (fR x)) R := by
    intro x hx y hy hxy
    have hinv := congrArg neg3_4 hxy
    rw [hneg3_4_inv, hneg3_4_inv] at hinv
    exact hfR_inj hx hy hinv
  have hdisj : ∀ x ∈ R, ∀ y ∈ R, fR x ≠ neg3_4 (fR y) := by
    intro x hx y hy hxy
    have hsx := hfv ⟨x, hx⟩
    have hsy := hfv ⟨y, hy⟩
    have hfRx : fR x = fv ⟨x, hx⟩ := by simp [fR, hx]
    have hfRy : fR y = fv ⟨y, hy⟩ := by simp [fR, hy]
    rw [hfRx, hfRy] at hxy
    have heq_neg : x.1 = (negOneSL2 K * y).1 := by
      apply hgram4.1 x.1 (negOneSL2 K * y).1
      intro i
      rw [negOneSL2_mul_coe, show -y.1 = (-1 : K) • y.1 by simp, traceBilin_smul_left]
      match i with
      | 0 => rw [hsx.1, hsy.1, hxy]; simp [neg3_4, hneg3_val]
      | 1 => rw [hsx.2.1, hsy.2.1, hxy]; simp [neg3_4, hneg3_val]
      | 2 => rw [hsx.2.2.1, hsy.2.2.1, hxy]; simp [neg3_4, hneg3_val]
      | 3 => rw [hsx.2.2.2, hsy.2.2.2, hxy]; simp [neg3_4, hneg3_val]
    exact clique_ne_neg hclique (hRT hx) (hRT hy) (Subtype.ext heq_neg)
  let S₁ := R.image fR
  let S₂ := R.image (fun x ↦ neg3_4 (fR x))
  have h1 : S₁.card = R.card := Finset.card_image_of_injOn hfR_inj
  have h2 : S₂.card = R.card := Finset.card_image_of_injOn hfR_neg_inj
  have hdisj' : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp hp₂
    exact hdisj x hx y hy hyb.symm
  have hsub : S₁ ∪ S₂ ⊆ V := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₁; exact hmemV x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₂; exact hnegV x hx
  calc 2 * R.card = S₁.card + S₂.card := by omega
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj').symm
    _ ≤ V.card := Finset.card_le_card hsub

/-- Helper for the rank-4 case: there exist `g, h, k ∈ T` with non-singular `4 × 4` Gram matrix. -/
private lemma clique_rank4_case {K : Subfield ℂ} (hK : IsRigidTraceField K)
    {T : Finset (SL2 K)} (h1T : (1 : SL2 K) ∈ T)
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    {g h k : SL2 K} (hgT : g ∈ T) (hhT : h ∈ T) (hkT : k ∈ T)
    (hhg : h ≠ g) (hk1 : k ≠ 1) (hkg : k ≠ g) (hkh : k ≠ h)
    {a b c : ℤ} (ha_set : a = -1 ∨ a = 0 ∨ a = 1) (hb_set : b = -1 ∨ b = 0 ∨ b = 1)
    (hc_set : c = -1 ∨ c = 0 ∨ c = 1)
    (hga : Matrix.trace g.1 = (a : K)) (hhb : Matrix.trace h.1 = (b : K))
    (hgh_c : Matrix.trace (g * h⁻¹).1 = (c : K)) (hdet3_val_ne : det3 a b c ≠ 0)
    (hdet4_ne0 : (Matrix.of fun i j : Fin 4 ↦
      traceBilin
        (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
          (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1 i)
        (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
          (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1 j)).det ≠ 0) :
    CliqueConclusion T := by
  classical
  let G := Subgroup.closure (T : Set (SL2 K))
  obtain ⟨t_k, htk_set, hkt⟩ := clique_tr_int hclique hkT h1T hk1
  rw [inv_one, mul_one] at hkt
  obtain ⟨g', sa, hga', hg'rel⟩ := clique_norm_el hga ha_set
  obtain ⟨h', sb, hhb', hh'rel⟩ := clique_norm_el hhb hb_set
  obtain ⟨k', sc, hkc', hk'rel⟩ := clique_norm_el hkt htk_set
  have hg'u : g' = g ∨ g' = negOneSL2 K * g := hg'rel.imp And.right And.right
  have hh'u : h' = h ∨ h' = negOneSL2 K * h := hh'rel.imp And.right And.right
  have hk'u : k' = k ∨ k' = negOneSL2 K * k := hk'rel.imp And.right And.right
  obtain ⟨sd, hgh'⟩ := clique_tr_pm hclique hgT hhT hhg.symm hg'u hh'u
  obtain ⟨se, hgk'⟩ := clique_tr_pm hclique hgT hkT hkg.symm hg'u hk'u
  obtain ⟨sf, hhk'⟩ := clique_tr_pm hclique hhT hkT hkh.symm hh'u hk'u
  let X4' : Fin 4 → SL2 K := ![1, g', h', k']
  have hG4' : ∀ i j : Fin 4,
      traceBilin (X4' i).1 (X4' j).1 =
        (gram4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) i j : K) := by
    have hhg' : Matrix.trace (h' * g'⁻¹).1 = (val3 sd : K) := by
      rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgh'
    have hkg' : Matrix.trace (k' * g'⁻¹).1 = (val3 se : K) := by
      rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgk'
    have hkh' : Matrix.trace (k' * h'⁻¹).1 = (val3 sf : K) := by
      rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hhk'
    intro i j
    rw [traceBilin_sl2]
    match i, j with
    | 0, 0 => simp [X4', gram4]
    | 0, 1 =>
      change Matrix.trace (1 * g'⁻¹).1 = (val2 sa : K)
      rw [one_mul, sl2_trace_inv]; exact hga'
    | 0, 2 =>
      change Matrix.trace (1 * h'⁻¹).1 = (val2 sb : K)
      rw [one_mul, sl2_trace_inv]; exact hhb'
    | 0, 3 =>
      change Matrix.trace (1 * k'⁻¹).1 = (val2 sc : K)
      rw [one_mul, sl2_trace_inv]; exact hkc'
    | 1, 0 => simpa [X4', gram4] using hga'
    | 1, 1 => simp [X4', gram4]
    | 1, 2 => simpa [X4', gram4] using hgh'
    | 1, 3 => simpa [X4', gram4] using hgk'
    | 2, 0 => simpa [X4', gram4] using hhb'
    | 2, 1 => simpa [X4', gram4] using hhg'
    | 2, 2 => simp [X4', gram4]
    | 2, 3 => simpa [X4', gram4] using hhk'
    | 3, 0 => simpa [X4', gram4] using hkc'
    | 3, 1 => simpa [X4', gram4] using hkg'
    | 3, 2 => simpa [X4', gram4] using hkh'
    | 3, 3 => simp [X4', gram4]
  have hdet_X4'_eq : (Matrix.of fun i j : Fin 4 ↦ traceBilin (X4' i).1 (X4' j).1).det =
      (det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) : K) := by
    have hmap : (Matrix.of fun i j : Fin 4 ↦ traceBilin (X4' i).1 (X4' j).1) =
        (Int.castRingHom K).mapMatrix
          (gram4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf)) :=
      Matrix.ext fun i j ↦ hG4' i j
    rw [hmap, ← RingHom.map_det, ← det4_eq_matrix_det]; rfl
  have hdet4K_ne : (Matrix.of fun i j : Fin 4 ↦ traceBilin (X4' i).1 (X4' j).1).det ≠ 0 := by
    have hfl := gram4_sign_flip_det_eq
      (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
        (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1)
      (fun i ↦ (X4' i).1)
      (fun i ↦ match i with
        | 0 => Or.inl rfl
        | 1 => hg'u.imp (fun h1 ↦ by change g'.1 = g.1; rw [h1])
            (fun h2 ↦ by change g'.1 = -g.1; rw [h2, negOneSL2_mul_coe])
        | 2 => hh'u.imp (fun h1 ↦ by change h'.1 = h.1; rw [h1])
            (fun h2 ↦ by change h'.1 = -h.1; rw [h2, negOneSL2_mul_coe])
        | 3 => hk'u.imp (fun h1 ↦ by change k'.1 = k.1; rw [h1])
            (fun h2 ↦ by change k'.1 = -k.1; rw [h2, negOneSL2_mul_coe]))
    rw [hfl]; exact hdet4_ne0
  have hdet4'_ne : det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) ≠ 0 := by
    intro h0; apply hdet4K_ne; rw [hdet_X4'_eq, h0, Int.cast_zero]
  have hva_set : val2 sa = -1 ∨ val2 sa = 0 ∨ val2 sa = 1 := by fin_cases sa <;> decide
  have hvb_set : val2 sb = -1 ∨ val2 sb = 0 ∨ val2 sb = 1 := by fin_cases sb <;> decide
  have hvc_set : val2 sc = -1 ∨ val2 sc = 0 ∨ val2 sc = 1 := by fin_cases sc <;> decide
  have hvd_set : val3 sd = -1 ∨ val3 sd = 0 ∨ val3 sd = 1 := by fin_cases sd <;> decide
  have hve_set : val3 se = -1 ∨ val3 se = 0 ∨ val3 se = 1 := by fin_cases se <;> decide
  have hvf_set : val3 sf = -1 ∨ val3 sf = 0 ∨ val3 sf = 1 := by fin_cases sf <;> decide
  have hm_def : det3 (val3 sd) (val3 se) (val3 sf) ≠ 0 :=
    gram4_no_zero_minor3 hK.1 hdet4K_ne (i₀ := 1) (i₁ := 2) (i₂ := 3)
      (by decide) (by decide) (by decide)
      (by change Matrix.trace (h' * g'⁻¹).1 = _; rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]
          exact hgh')
      (by change Matrix.trace (k' * g'⁻¹).1 = _; rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]
          exact hgk')
      (by change Matrix.trace (h' * k'⁻¹).1 = _; exact hhk') hvd_set hve_set hvf_set
  have hm_bcf : det3 (val2 sb) (val2 sc) (val3 sf) ≠ 0 :=
    gram4_no_zero_minor3 hK.1 hdet4K_ne (i₀ := 0) (i₁ := 2) (i₂ := 3)
      (by decide) (by decide) (by decide)
      (by simpa [X4'] using hhb') (by simpa [X4'] using hkc') (by simpa [X4'] using hhk')
      hvb_set hvc_set hvf_set
  have hm_ace : det3 (val2 sa) (val2 sc) (val3 se) ≠ 0 :=
    gram4_no_zero_minor3 hK.1 hdet4K_ne (i₀ := 0) (i₁ := 1) (i₂ := 3)
      (by decide) (by decide) (by decide)
      (by simpa [X4'] using hga') (by simpa [X4'] using hkc') (by simpa [X4'] using hgk')
      hva_set hvc_set hve_set
  have hm_abd : det3 (val2 sa) (val2 sb) (val3 sd) ≠ 0 :=
    gram4_no_zero_minor3 hK.1 hdet4K_ne (i₀ := 0) (i₁ := 1) (i₂ := 2)
      (by decide) (by decide) (by decide)
      (by simpa [X4'] using hga') (by simpa [X4'] using hhb') (by simpa [X4'] using hgh')
      hva_set hvb_set hvd_set
  have hallMinors : allMinors3NeZero (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) =
      true := by
    simp [allMinors3NeZero, hm_def, hm_bcf, hm_ace, hm_abd]
  have hclass := gram4_classify sa sb sc sd se sf hallMinors hdet4'_ne
  obtain ⟨dK, hdK⟩ := gram4_det_eq_sq (fun i : Fin 4 ↦ (X4' i).1)
  have hdK_eq : (det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) : ℂ) =
      (dK : ℂ) ^ 2 := by
    rw [hdet_X4'_eq] at hdK
    have hC := congrArg K.subtype hdK
    simpa using hC
  have hdet_sq : det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) = 4 ∨
      det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) = 9 ∨
      det4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) = 16 := by
    rcases hclass.1 with h | h | h | h | h | h
    · exact Or.inl h
    · exfalso; rw [h] at hdK_eq; exact hK.2.1 dK dK.2 (by simpa using hdK_eq.symm)
    · exfalso; rw [h] at hdK_eq; exact hK.2.2.1 dK dK.2 (by simpa using hdK_eq.symm)
    · exact Or.inr (Or.inl h)
    · exfalso; rw [h] at hdK_eq; exact hK.2.2.2 dK dK.2 (by simpa using hdK_eq.symm)
    · exact Or.inr (Or.inr h)
  have hnegG : negOneSL2 K ∈ G :=
    clique_negOne_mem (Subgroup.subset_closure hgT) (Subgroup.subset_closure hhT)
      hga hhb hgh_c ha_set hb_set hc_set hdet3_val_ne
  have hg'G : g' ∈ G := hg'u.elim (fun h1 ↦ h1 ▸ Subgroup.subset_closure hgT)
    (fun h2 ↦ h2 ▸ Subgroup.mul_mem _ hnegG (Subgroup.subset_closure hgT))
  have hh'G : h' ∈ G := hh'u.elim (fun h1 ↦ h1 ▸ Subgroup.subset_closure hhT)
    (fun h2 ↦ h2 ▸ Subgroup.mul_mem _ hnegG (Subgroup.subset_closure hhT))
  have hk'G : k' ∈ G := hk'u.elim (fun h1 ↦ h1 ▸ Subgroup.subset_closure hkT)
    (fun h2 ↦ h2 ▸ Subgroup.mul_mem _ hnegG (Subgroup.subset_closure hkT))
  let R : Finset (SL2 K) := T.filter fun x ↦ x ≠ 1 ∧ x ≠ g ∧ x ≠ h ∧ x ≠ k
  have hT_le_R : T.card ≤ 4 + R.card := by
    have hsub : T ⊆ ({1, g, h, k} : Finset (SL2 K)) ∪ R := by
      intro x hx
      by_cases h4 : x = 1 ∨ x = g ∨ x = h ∨ x = k
      · refine Finset.mem_union_left _ ?_; rcases h4 with rfl | rfl | rfl | rfl <;> simp
      · push Not at h4; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h4⟩)
    calc T.card ≤ (({1, g, h, k} : Finset (SL2 K)) ∪ R).card := Finset.card_le_card hsub
      _ ≤ ({1, g, h, k} : Finset (SL2 K)).card + R.card := Finset.card_union_le _ _
      _ ≤ 4 + R.card := by linarith [card_quad_le_four (1 : SL2 K) g h k]
  have hR_vec : ∀ x ∈ R, ∃ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      traceBilin x.1 (X4' 0).1 = (val3 p.1 : K) ∧
      traceBilin x.1 (X4' 1).1 = (val3 p.2.1 : K) ∧
      traceBilin x.1 (X4' 2).1 = (val3 p.2.2.1 : K) ∧
      traceBilin x.1 (X4' 3).1 = (val3 p.2.2.2 : K) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨p0, hp0⟩ := clique_tr_pm hclique hx'.1 h1T hx'.2.1 (Or.inl rfl) (Or.inl rfl)
    obtain ⟨p1, hp1⟩ := clique_tr_pm hclique hx'.1 hgT hx'.2.2.1 (Or.inl rfl) hg'u
    obtain ⟨p2, hp2⟩ := clique_tr_pm hclique hx'.1 hhT hx'.2.2.2.1 (Or.inl rfl) hh'u
    obtain ⟨p3, hp3⟩ := clique_tr_pm hclique hx'.1 hkT hx'.2.2.2.2 (Or.inl rfl) hk'u
    exact ⟨(p0, p1, p2, p3), by rw [traceBilin_sl2]; exact hp0,
      by rw [traceBilin_sl2]; exact hp1,
      by rw [traceBilin_sl2]; exact hp2,
      by rw [traceBilin_sl2]; exact hp3⟩
  have hR_bound :=
    rank4_remainder_bound hclique (Finset.filter_subset _ T) X4' hG4' hdet4'_ne hR_vec
  rcases hdet_sq with h4 | h9 | h16
  · obtain ⟨hmin4, hcnt4⟩ := hclass.2.1 h4
    rw [h4] at hR_bound
    have hR_bound' : 2 * R.card ≤
        countQuad4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) 8 := hR_bound
    have hT12 : T.card ≤ 12 := by omega
    simp only [hasMinor3Eq, Bool.or_eq_true, beq_iff_eq] at hmin4
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hT12, ?_⟩))))
    rcases hmin4 with ((hd1 | hd2) | hd3) | hd4
    · exact (minor3_pair_in_subgroup hg'G hh'G hk'G
        (by rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgh')
        (by rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgk') hhk'
        hvd_set hve_set hvf_set).2 hd1
    · exact (minor3_pair_in_subgroup G.one_mem hh'G hk'G
        (by simpa using hhb') (by simpa using hkc') hhk' hvb_set hvc_set hvf_set).2 hd2
    · exact (minor3_pair_in_subgroup G.one_mem hg'G hk'G
        (by simpa using hga') (by simpa using hkc') hgk' hva_set hvc_set hve_set).2 hd3
    · exact (minor3_pair_in_subgroup G.one_mem hg'G hh'G
        (by simpa using hga') (by simpa using hhb') hgh' hva_set hvb_set hvd_set).2 hd4
  · obtain ⟨hmin6, hcnt9⟩ := hclass.2.2.1 h9
    rw [h9] at hR_bound
    have hR_bound' : 2 * R.card ≤
        countQuad4 (val2 sa) (val2 sb) (val2 sc) (val3 sd) (val3 se) (val3 sf) 18 := hR_bound
    have hT6 : T.card ≤ 6 := by omega
    simp only [hasMinor3Eq, Bool.or_eq_true, beq_iff_eq] at hmin6
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT6, ?_⟩))))
    rcases hmin6 with ((hd1 | hd2) | hd3) | hd4
    · exact (minor3_pair_in_subgroup hg'G hh'G hk'G
        (by rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgh')
        (by rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgk') hhk'
        hvd_set hve_set hvf_set).1 hd1
    · exact (minor3_pair_in_subgroup G.one_mem hh'G hk'G
        (by simpa using hhb') (by simpa using hkc') hhk' hvb_set hvc_set hvf_set).1 hd2
    · exact (minor3_pair_in_subgroup G.one_mem hg'G hk'G
        (by simpa using hga') (by simpa using hkc') hgk' hva_set hvc_set hve_set).1 hd3
    · exact (minor3_pair_in_subgroup G.one_mem hg'G hh'G
        (by simpa using hga') (by simpa using hhb') hgh' hva_set hvb_set hvd_set).1 hd4
  · obtain ⟨hsa, hsb, hsc, hsd, hse, hsf⟩ := hclass.2.2.2 h16
    subst hsa hsb hsc hsd hse hsf
    by_cases hRempty : R = ∅
    · have hT4 : T.card ≤ 4 := by rw [hRempty, Finset.card_empty] at hT_le_R; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hT4, g', hg'G, h', hh'G,
        by simpa [val2] using hga', by simpa [val2] using hhb', by simpa [val3] using hgh'⟩)))
    · obtain ⟨w, hwR⟩ := Finset.nonempty_iff_ne_empty.mpr hRempty
      have hcnt16 : countQuad4 (val2 0) (val2 0) (val2 0) (val3 1) (val3 1) (val3 1) 32 = 16 := by
        decide
      rw [h16] at hR_bound
      have hT12 : T.card ≤ 12 := by
        change 2 * R.card ≤ countQuad4 (val2 0) (val2 0) (val2 0) (val3 1) (val3 1) (val3 1) 32
          at hR_bound
        omega
      have hgram4 := gram4_inj_and_quad X4' hG4' hdet4'_ne
      obtain ⟨⟨p0, p1, p2, p3⟩, hp0, hp1, hp2, hp3⟩ := hR_vec w hwR
      have hq32 := hgram4.2 w (fun i ↦ match i with
        | 0 => val3 p0 | 1 => val3 p1 | 2 => val3 p2 | 3 => val3 p3)
        (fun i ↦ match i with | 0 => hp0 | 1 => hp1 | 2 => hp2 | 3 => hp3)
      have h32 : quad4 0 0 0 0 0 0 (val3 p0) (val3 p1) (val3 p2) (val3 p3) = 32 := by
        simpa [val2, val3, det4, adj4Entry, det3Raw] using hq32
      have hdet4_w : det3 0 (val3 p0) (val3 p1) = 4 := quad4_id_32_det3 h32
      have hwG : w ∈ G := Subgroup.subset_closure (Finset.mem_filter.mp hwR).1
      have hgp := (minor3_pair_in_subgroup G.one_mem hg'G hwG
        (by rw [inv_one, mul_one]; simpa [val2] using hga')
        (by rw [← traceBilin_sl2]; exact hp0)
        (by rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv, ← traceBilin_sl2]; exact hp1)
        (Or.inr (Or.inl rfl))
        (by fin_cases p0 <;> decide) (by fin_cases p1 <;> decide)).2 hdet4_w
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hT12, hgp⟩))))

/-- Helper for the rank-3 case: `(1, g, h)` has `det3 ≠ 0`, and every fourth element `x ∈ T` has
`det4(1, g, h, x) = 0`. -/
private lemma clique_rank3_case {K : Subfield ℂ}
    {T : Finset (SL2 K)} (h1T : (1 : SL2 K) ∈ T)
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K))
    {g h : SL2 K} (hgT : g ∈ T) (hhT : h ∈ T) (hhg : h ≠ g)
    {a b c : ℤ} (ha_set : a = -1 ∨ a = 0 ∨ a = 1) (hb_set : b = -1 ∨ b = 0 ∨ b = 1)
    (hc_set : c = -1 ∨ c = 0 ∨ c = 1)
    (hga : Matrix.trace g.1 = (a : K)) (hhb : Matrix.trace h.1 = (b : K))
    (hgh_c : Matrix.trace (g * h⁻¹).1 = (c : K)) (hdet3_val_ne : det3 a b c ≠ 0)
    (hno4 : ∀ k ∈ T, k ≠ 1 → k ≠ g → k ≠ h →
      (Matrix.of fun i j : Fin 4 ↦
        traceBilin
          (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
            (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1 i)
          (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
            (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1 j)).det = 0) :
    CliqueConclusion T := by
  classical
  let G := Subgroup.closure (T : Set (SL2 K))
  have hnegG : negOneSL2 K ∈ G :=
    clique_negOne_mem (Subgroup.subset_closure hgT) (Subgroup.subset_closure hhT)
      hga hhb hgh_c ha_set hb_set hc_set hdet3_val_ne
  obtain ⟨g', sa, hga', hg'rel⟩ := clique_norm_el hga ha_set
  obtain ⟨h', sb, hhb', hh'rel⟩ := clique_norm_el hhb hb_set
  have hg'u : g' = g ∨ g' = negOneSL2 K * g := hg'rel.imp And.right And.right
  have hh'u : h' = h ∨ h' = negOneSL2 K * h := hh'rel.imp And.right And.right
  obtain ⟨sc, hgh'⟩ := clique_tr_pm hclique hgT hhT hhg.symm hg'u hh'u
  let X3' : Fin 3 → SL2 K := ![1, g', h']
  have hG3' : ∀ i j : Fin 3,
      traceBilin (X3' i).1 (X3' j).1 = (gram3 (val2 sa) (val2 sb) (val3 sc) i j : K) := by
    have hhg' : Matrix.trace (h' * g'⁻¹).1 = (val3 sc : K) := by
      rw [← sl2_trace_inv, _root_.mul_inv_rev, inv_inv]; exact hgh'
    intro i j
    rw [traceBilin_sl2]
    match i, j with
    | 0, 0 => simp [X3', gram3]
    | 0, 1 =>
      change Matrix.trace (1 * g'⁻¹).1 = (val2 sa : K)
      rw [one_mul, sl2_trace_inv]; exact hga'
    | 0, 2 =>
      change Matrix.trace (1 * h'⁻¹).1 = (val2 sb : K)
      rw [one_mul, sl2_trace_inv]; exact hhb'
    | 1, 0 => simpa [X3', gram3] using hga'
    | 1, 1 => simp [X3', gram3]
    | 1, 2 => simpa [X3', gram3] using hgh'
    | 2, 0 => simpa [X3', gram3] using hhb'
    | 2, 1 => simpa [X3', gram3] using hhg'
    | 2, 2 => simp [X3', gram3]
  have hdet3'_ne : det3 (val2 sa) (val2 sb) (val3 sc) ≠ 0 := by
    have hdet_eq : det3 (val2 sa) (val2 sb) (val3 sc) = det3 a b c := by
      rcases hg'rel with ⟨ha_eq, hg_eq⟩ | ⟨ha_eq, hg_eq⟩ <;>
        rcases hh'rel with ⟨hb_eq, hh_eq⟩ | ⟨hb_eq, hh_eq⟩
      · have hc_eq : val3 sc = c := by
          have hKeq : ((val3 sc : ℤ) : K) = (c : K) := by rw [← hgh', hg_eq, hh_eq, hgh_c]
          have hC : ((val3 sc : ℤ) : ℂ) = (c : ℂ) := congrArg K.subtype hKeq
          exact_mod_cast hC
        rw [ha_eq, hb_eq, hc_eq]
      · have hc_eq : val3 sc = -c := by
          have hmul : g' * h'⁻¹ = negOneSL2 K * (g * h⁻¹) := by
            rw [hg_eq, hh_eq, _root_.mul_inv_rev, negOneSL2_inv, ← mul_assoc,
              negOneSL2_comm (g * h⁻¹)]
          have hKeq : ((val3 sc : ℤ) : K) = ((-c : ℤ) : K) := by
            rw [← hgh', hmul, negOneSL2_trace, hgh_c]; simp
          have hC : ((val3 sc : ℤ) : ℂ) = ((-c : ℤ) : ℂ) := congrArg K.subtype hKeq
          exact_mod_cast hC
        rw [ha_eq, hb_eq, hc_eq]; dsimp only [det3]; ring
      · have hc_eq : val3 sc = -c := by
          have hKeq : ((val3 sc : ℤ) : K) = ((-c : ℤ) : K) := by
            rw [← hgh', hg_eq, hh_eq, mul_assoc, negOneSL2_trace, hgh_c]; simp
          have hC : ((val3 sc : ℤ) : ℂ) = ((-c : ℤ) : ℂ) := congrArg K.subtype hKeq
          exact_mod_cast hC
        rw [ha_eq, hb_eq, hc_eq]; dsimp only [det3]; ring
      · have hc_eq : val3 sc = c := by
          have hmul : g' * h'⁻¹ = g * h⁻¹ := by
            rw [hg_eq, hh_eq, _root_.mul_inv_rev, negOneSL2_inv, mul_assoc, ← mul_assoc g,
              negOneSL2_comm (g * h⁻¹), ← mul_assoc, negOneSL2_sq, one_mul]
          have hKeq : ((val3 sc : ℤ) : K) = (c : K) := by rw [← hgh', hmul, hgh_c]
          have hC : ((val3 sc : ℤ) : ℂ) = (c : ℂ) := congrArg K.subtype hKeq
          exact_mod_cast hC
        rw [ha_eq, hb_eq, hc_eq]; dsimp only [det3]; ring
    rw [hdet_eq]; exact hdet3_val_ne
  have hgram3 := gram3_span_of_det4_zero X3' hG3' hdet3'_ne
  let R : Finset (SL2 K) := T.filter fun x ↦ x ≠ 1 ∧ x ≠ g ∧ x ≠ h
  have hT_le_R : T.card ≤ 3 + R.card := by
    have hsub : T ⊆ ({1, g, h} : Finset (SL2 K)) ∪ R := by
      intro x hx
      by_cases h3 : x = 1 ∨ x = g ∨ x = h
      · refine Finset.mem_union_left _ ?_; rcases h3 with rfl | rfl | rfl <;> simp
      · push Not at h3; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3⟩)
    calc T.card ≤ (({1, g, h} : Finset (SL2 K)) ∪ R).card := Finset.card_le_card hsub
      _ ≤ ({1, g, h} : Finset (SL2 K)).card + R.card := Finset.card_union_le _ _
      _ ≤ 3 + R.card := by linarith [card_triple_le_three (1 : SL2 K) g h]
  have hdet4_zero_X3' : ∀ x ∈ R,
      (Matrix.of fun i j : Fin 4 ↦
        traceBilin
          (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K) (fun r : Fin 3 ↦ (X3' r).1) x.1 i)
          (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
            (fun r : Fin 3 ↦ (X3' r).1) x.1 j)).det =
        0 := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hfl := gram4_sign_flip_det_eq
      (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
        (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) x.1)
      (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K) (fun r : Fin 3 ↦ (X3' r).1) x.1)
      (fun i ↦ match i with
        | 0 => Or.inl rfl
        | 1 => hg'u.imp (fun h1 ↦ by change g'.1 = g.1; rw [h1])
            (fun h2 ↦ by change g'.1 = -g.1; rw [h2, negOneSL2_mul_coe])
        | 2 => hh'u.imp (fun h1 ↦ by change h'.1 = h.1; rw [h1])
            (fun h2 ↦ by change h'.1 = -h.1; rw [h2, negOneSL2_mul_coe])
        | 3 => Or.inl rfl)
    rw [hfl]
    exact hno4 x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2
  have hR_vec3 : ∀ x ∈ R, ∃ p : Fin 3 × Fin 3 × Fin 3,
      traceBilin x.1 (X3' 0).1 = (val3 p.1 : K) ∧
      traceBilin x.1 (X3' 1).1 = (val3 p.2.1 : K) ∧
      traceBilin x.1 (X3' 2).1 = (val3 p.2.2 : K) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨p0, hp0⟩ := clique_tr_pm hclique hx'.1 h1T hx'.2.1 (Or.inl rfl) (Or.inl rfl)
    obtain ⟨p1, hp1⟩ := clique_tr_pm hclique hx'.1 hgT hx'.2.2.1 (Or.inl rfl) hg'u
    obtain ⟨p2, hp2⟩ := clique_tr_pm hclique hx'.1 hhT hx'.2.2.2 (Or.inl rfl) hh'u
    exact ⟨(p0, p1, p2), by rw [traceBilin_sl2]; exact hp0,
      by rw [traceBilin_sl2]; exact hp1,
      by rw [traceBilin_sl2]; exact hp2⟩
  have hR_card_le : R.card ≤
      countQuad3 (val2 sa) (val2 sb) (val3 sc) (2 * det3 (val2 sa) (val2 sb) (val3 sc)) := by
    choose fv hfv using fun x : R ↦ hR_vec3 x.1 x.2
    let fR : SL2 K → Fin 3 × Fin 3 × Fin 3 := fun x ↦
      if hx : x ∈ R then fv ⟨x, hx⟩ else (1, 1, 1)
    unfold countQuad3
    refine Finset.card_le_card_of_injOn fR ?_ ?_
    · intro x hx
      have hx' : x ∈ R := Finset.mem_coe.mp hx
      have hfRx : fR x = fv ⟨x, hx'⟩ := by simp [fR, hx']
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, hfRx]
      have hspec := hfv ⟨x, hx'⟩
      exact (hgram3.2 x (fun i ↦ match i with
        | 0 => val3 (fv ⟨x, hx'⟩).1 | 1 => val3 (fv ⟨x, hx'⟩).2.1 | 2 => val3 (fv ⟨x, hx'⟩).2.2)
        (fun i ↦ match i with | 0 => hspec.1 | 1 => hspec.2.1 | 2 => hspec.2.2)
        (hdet4_zero_X3' x hx')).2
    · intro x hx y hy hxy
      have hx' : x ∈ R := Finset.mem_coe.mp hx
      have hy' : y ∈ R := Finset.mem_coe.mp hy
      have hsx := hfv ⟨x, hx'⟩
      have hsy := hfv ⟨y, hy'⟩
      have hspanx := (hgram3.2 x (fun i ↦ match i with
        | 0 => val3 (fv ⟨x, hx'⟩).1 | 1 => val3 (fv ⟨x, hx'⟩).2.1 | 2 => val3 (fv ⟨x, hx'⟩).2.2)
        (fun i ↦ match i with | 0 => hsx.1 | 1 => hsx.2.1 | 2 => hsx.2.2)
        (hdet4_zero_X3' x hx')).1
      have hspany := (hgram3.2 y (fun i ↦ match i with
        | 0 => val3 (fv ⟨y, hy'⟩).1 | 1 => val3 (fv ⟨y, hy'⟩).2.1 | 2 => val3 (fv ⟨y, hy'⟩).2.2)
        (fun i ↦ match i with | 0 => hsy.1 | 1 => hsy.2.1 | 2 => hsy.2.2)
        (hdet4_zero_X3' y hy')).1
      have hfRx : fR x = fv ⟨x, hx'⟩ := by simp [fR, hx']
      have hfRy : fR y = fv ⟨y, hy'⟩ := by simp [fR, hy']
      rw [hfRx, hfRy] at hxy
      apply Subtype.ext
      apply hgram3.1 x.1 y.1 hspanx hspany
      intro i
      match i with
      | 0 => rw [hsx.1, hsy.1, hxy]
      | 1 => rw [hsx.2.1, hsy.2.1, hxy]
      | 2 => rw [hsx.2.2, hsy.2.2, hxy]
  have hclass3 := gram3_classify sa sb sc
  have hg'G : g' ∈ G := hg'u.elim (fun h1 ↦ h1 ▸ Subgroup.subset_closure hgT)
    (fun h2 ↦ h2 ▸ Subgroup.mul_mem _ hnegG (Subgroup.subset_closure hgT))
  have hh'G : h' ∈ G := hh'u.elim (fun h1 ↦ h1 ▸ Subgroup.subset_closure hhT)
    (fun h2 ↦ h2 ▸ Subgroup.mul_mem _ hnegG (Subgroup.subset_closure hhT))
  have hle' : Subgroup.closure ({g', h'} : Set (SL2 K)) ≤ G :=
    (Subgroup.closure_le _).2 (by
      rintro w (rfl | rfl)
      · exact hg'G
      · exact hh'G)
  have hgp3 := gram3_pair_of_det (g := g') (h := h') hga' hhb' hgh'
    (by fin_cases sa <;> decide) (by fin_cases sb <;> decide) (by fin_cases sc <;> decide)
  rcases hclass3.2.1 hdet3'_ne with h4 | h6 | h8
  · have hcnt := hclass3.2.2.2.2 h4
    rw [h4] at hR_card_le
    have hR_card_le' : R.card ≤ countQuad3 (val2 sa) (val2 sb) (val3 sc) 8 := hR_card_le
    have hT12 : T.card ≤ 12 := by omega
    obtain ⟨u, hu, v, hv, htr⟩ := hgp3.2.2 h4
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hT12, u, hle' hu, v, hle' hv, htr⟩))))
  · have hcnt := hclass3.2.2.2.1 h6
    rw [h6] at hR_card_le
    have hR_card_le' : R.card ≤ countQuad3 (val2 sa) (val2 sb) (val3 sc) 12 := hR_card_le
    have hT6 : T.card ≤ 6 := by omega
    obtain ⟨u, hu, v, hv, htr⟩ := hgp3.2.1 h6
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT6, u, hle' hu, v, hle' hv, htr⟩))))
  · have hcnt := (hclass3.2.2.1 h8).2.2.2
    rw [h8] at hR_card_le
    have hR_card_le' : R.card ≤ countQuad3 (val2 sa) (val2 sb) (val3 sc) 16 := hR_card_le
    have hT4 : T.card ≤ 4 := by omega
    obtain ⟨u, hu, v, hv, htr⟩ := hgp3.1 h8
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hT4, u, hle' hu, v, hle' hv, htr⟩)))

/-- **Master Trace-Gram Clique Rigidity Theorem**: over any rigid trace field `K ⊆ ℂ`, every
finite subset `T ⊆ SL₂(K)` containing `1` whose pairwise distinct ratios `u * v⁻¹` have trace in
`{-1, 0, 1}` satisfies one of six structural alternatives (all witnessed inside
`G_T = Subgroup.closure T`). -/
theorem master_trace_clique_rigidity {K : Subfield ℂ} (hK : IsRigidTraceField K)
    (T : Finset (SL2 K)) (h1T : (1 : SL2 K) ∈ T)
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K)) :
    let G := Subgroup.closure (T : Set (SL2 K))
    T.card ≤ 1 ∨
    (T.card ≤ 2 ∧ ∃ g ∈ T, Matrix.trace g.1 = 0) ∨
    (T.card ≤ 3 ∧ ∃ g ∈ T, Matrix.trace g.1 = -1 ∨ Matrix.trace g.1 = 1) ∨
    (T.card ≤ 4 ∧ ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧
      Matrix.trace (u * v⁻¹).1 = 0) ∨
    (T.card ≤ 6 ∧ ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 0 ∧
      Matrix.trace (u * v⁻¹).1 = 0) ∨
    (T.card ≤ 12 ∧ ∃ u ∈ G, ∃ v ∈ G, Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 1 ∧
      Matrix.trace (u * v⁻¹).1 = 0) := by
  classical
  change CliqueConclusion T
  by_cases hcard1 : T.card ≤ 1
  · exact Or.inl hcard1
  obtain ⟨g, hgT, hg1⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) (1 : SL2 K)
  obtain ⟨a, ha_set, hga⟩ := clique_tr_int hclique hgT h1T hg1
  rw [inv_one, mul_one] at hga
  by_cases hex3 : ∃ h ∈ T, h ≠ 1 ∧ h ≠ g ∧
      ∀ (b c : ℤ), Matrix.trace h.1 = (b : K) → Matrix.trace (g * h⁻¹).1 = (c : K) →
        det3 a b c ≠ 0
  · obtain ⟨h, hhT, hh1, hhg, hdet3_ne⟩ := hex3
    obtain ⟨b, hb_set, hhb⟩ := clique_tr_int hclique hhT h1T hh1
    rw [inv_one, mul_one] at hhb
    obtain ⟨c, hc_set, hgh_c⟩ := clique_tr_int hclique hgT hhT hhg.symm
    have hdet3_val_ne : det3 a b c ≠ 0 := hdet3_ne b c hhb hgh_c
    by_cases hex4 : ∃ k ∈ T, k ≠ 1 ∧ k ≠ g ∧ k ≠ h ∧
        (Matrix.of fun i j : Fin 4 ↦
          traceBilin
            (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
              (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1 i)
            (Fin.snoc (α := fun _ ↦ Matrix (Fin 2) (Fin 2) K)
              (fun r : Fin 3 ↦ ((![(1 : SL2 K), g, h] : Fin 3 → SL2 K) r).1) k.1 j)).det ≠ 0
    · obtain ⟨k, hkT, hk1, hkg, hkh, hdet4_ne0⟩ := hex4
      exact clique_rank4_case hK h1T hclique hgT hhT hkT hhg hk1 hkg hkh
        ha_set hb_set hc_set hga hhb hgh_c hdet3_val_ne hdet4_ne0
    · push Not at hex4
      exact clique_rank3_case h1T hclique hgT hhT hhg
        ha_set hb_set hc_set hga hhb hgh_c hdet3_val_ne hex4
  · push Not at hex3
    exact clique_rank2_case hK h1T hclique hgT ha_set hga hex3

end KappaPred.TraceGram
