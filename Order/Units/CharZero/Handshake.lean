/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed-Handshake and Finite-Order Unit Obstructions in Characteristic Zero

This module proves the combinatorial signed-handshake obstructions and the finite-order unit
collapse in characteristic zero frozen in `Statement.lean`:

* `Units0.Proved.selfPaired_signedHandshake_obstruction_charZero`
* `Units0.Proved.selfPaired_signedHandshake_no_nontrivial_unit_charZero`
* `Units0.Proved.twoGraph_signedHandshake_rootException_obstruction`
* `Units0.Proved.finiteOrder_unit_trivial_of_trivialIdempotents_charZero`

Each obstruction targets a specific positive-characteristic construction pattern (self-paired
weighted signed handshakes, simple two-graph root-exception signed handshakes, and finite-order
units `1 + ν` under trivial idempotents), rather than ruling out characteristic-zero units in
general.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra Units0

/-! ### Simultaneous-step involution identities for labelled graphs -/

private lemma card_filter_step_self_eq_zero {V T K : Type*} [Fintype V] [Fintype T]
    [DecidableEq T] [CommRing K] [IsDomain K] [CharZero K]
    (Γ : LabelledGraph V T) (σ : V → K) (c : T → K)
    (hσ : Γ.IsBipartiteSign σ) (hc : ∀ t : T, c (Γ.inv t) = c t) :
    ∑ x : V, σ x * Γ.weightedInter Γ c x x = 0 := by
  classical
  have h1 :
      ∑ x : V, σ x * Γ.weightedInter Γ c x x =
        ∑ p ∈ (Finset.univ : Finset (V × T)).filter (fun p => (Γ.step p.1 p.2).isSome),
          σ p.1 * c p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [LabelledGraph.weightedInter, Finset.inter_self, LabelledGraph.outLabels,
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  let S : Finset (V × T) :=
    (Finset.univ : Finset (V × T)).filter (fun p => (Γ.step p.1 p.2).isSome)
  let f : (p : V × T) → p ∈ S → V × T := fun p hp =>
    let hp' : (Γ.step p.1 p.2).isSome = true := (Finset.mem_filter.mp hp).2
    ((Γ.step p.1 p.2).get hp', Γ.inv p.2)
  have hf_mem : ∀ (p : V × T) (hp : p ∈ S), f p hp ∈ S := by
    intro p hp
    have hp' : (Γ.step p.1 p.2).isSome = true := (Finset.mem_filter.mp hp).2
    have hstep : Γ.step p.1 p.2 = some ((Γ.step p.1 p.2).get hp') := (Option.some_get hp').symm
    have hrev : Γ.step ((Γ.step p.1 p.2).get hp') (Γ.inv p.2) = some p.1 :=
      (Γ.step_symm p.1 p.2 _).mp hstep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hrev]⟩
  have hf_inv : ∀ (p : V × T) (hp : p ∈ S), f (f p hp) (hf_mem p hp) = p := by
    intro p hp
    have hp' : (Γ.step p.1 p.2).isSome = true := (Finset.mem_filter.mp hp).2
    have hstep : Γ.step p.1 p.2 = some ((Γ.step p.1 p.2).get hp') := (Option.some_get hp').symm
    have hrev : Γ.step ((Γ.step p.1 p.2).get hp') (Γ.inv p.2) = some p.1 :=
      (Γ.step_symm p.1 p.2 _).mp hstep
    refine Prod.ext ?_ (Γ.inv_involutive p.2)
    have hget : (Γ.step ((Γ.step p.1 p.2).get hp') (Γ.inv p.2)).get
        (Finset.mem_filter.mp (hf_mem p hp)).2 = p.1 :=
      Option.some.inj ((Option.some_get _).trans hrev)
    exact hget
  have hsum_neg :
      ∑ p ∈ S, σ p.1 * c p.2 = - ∑ p ∈ S, σ p.1 * c p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun p => if hp : p ∈ S then f p hp else p)
      (fun p => if hp : p ∈ S then f p hp else p) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [dite_eq_left, hp]; exact hf_mem p hp
    · intro p hp; simp only [dite_eq_left, hp]; exact hf_mem p hp
    · intro p hp
      simp only [dite_eq_left, hp, hf_mem p hp]
      exact hf_inv p hp
    · intro p hp
      simp only [dite_eq_left, hp, hf_mem p hp]
      exact hf_inv p hp
    · intro p hp
      simp only [dite_eq_left, hp]
      have hp' : (Γ.step p.1 p.2).isSome = true := (Finset.mem_filter.mp hp).2
      have hstep : Γ.step p.1 p.2 = some ((Γ.step p.1 p.2).get hp') := (Option.some_get hp').symm
      have hσ' : σ ((Γ.step p.1 p.2).get hp') = -σ p.1 := hσ p.1 p.2 _ hstep
      simp only [f, hσ', hc p.2]
      ring
  have htwo : (2 : K) * ∑ p ∈ S, σ p.1 * c p.2 = 0 := by
    have : ∑ p ∈ S, σ p.1 * c p.2 + ∑ p ∈ S, σ p.1 * c p.2 = 0 := by
      conv_lhs => rhs; rw [hsum_neg]
      ring
    linear_combination this
  rw [h1]
  have h2ne : (2 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left h2ne

private lemma two_graph_weighted_handshake_sum_zero {V₁ V₂ T K : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype T] [DecidableEq T]
    [CommRing K] [IsDomain K] [CharZero K]
    (Γ₁ : LabelledGraph V₁ T) (Γ₂ : LabelledGraph V₂ T)
    (hinv : Γ₁.inv = Γ₂.inv)
    (σ : V₁ → K) (c : T → K)
    (hσ : Γ₁.IsBipartiteSign σ) (hc : ∀ t : T, c (Γ₁.inv t) = c t) :
    ∑ x : V₁, ∑ y : V₂, σ x * Γ₁.weightedInter Γ₂ c x y = 0 := by
  classical
  let S : Finset (V₁ × V₂ × T) :=
    (Finset.univ : Finset (V₁ × V₂ × T)).filter
      (fun p => (Γ₁.step p.1 p.2.2).isSome && (Γ₂.step p.2.1 p.2.2).isSome)
  have h1 :
      ∑ x : V₁, ∑ y : V₂, σ x * Γ₁.weightedInter Γ₂ c x y =
        ∑ p ∈ S, σ p.1 * c p.2.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [LabelledGraph.weightedInter, LabelledGraph.outLabels, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp [Finset.mem_inter, Finset.mem_filter]
  let f : (p : V₁ × V₂ × T) → p ∈ S → V₁ × V₂ × T := fun p hp =>
    let hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
    ((Γ₁.step p.1 p.2.2).get hboth.1, (Γ₂.step p.2.1 p.2.2).get hboth.2, Γ₁.inv p.2.2)
  have hf_mem : ∀ (p : V₁ × V₂ × T) (hp : p ∈ S), f p hp ∈ S := by
    intro p hp
    have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
    have hstep1 : Γ₁.step p.1 p.2.2 = some ((Γ₁.step p.1 p.2.2).get hboth.1) :=
      (Option.some_get hboth.1).symm
    have hstep2 : Γ₂.step p.2.1 p.2.2 = some ((Γ₂.step p.2.1 p.2.2).get hboth.2) :=
      (Option.some_get hboth.2).symm
    have hrev1 : Γ₁.step ((Γ₁.step p.1 p.2.2).get hboth.1) (Γ₁.inv p.2.2) = some p.1 :=
      (Γ₁.step_symm p.1 p.2.2 _).mp hstep1
    have hrev2 : Γ₂.step ((Γ₂.step p.2.1 p.2.2).get hboth.2) (Γ₁.inv p.2.2) = some p.2.1 := by
      rw [hinv]
      exact (Γ₂.step_symm p.2.1 p.2.2 _).mp hstep2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hrev1, hrev2]⟩
  have hf_inv : ∀ (p : V₁ × V₂ × T) (hp : p ∈ S), f (f p hp) (hf_mem p hp) = p := by
    intro p hp
    have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
    have hstep1 : Γ₁.step p.1 p.2.2 = some ((Γ₁.step p.1 p.2.2).get hboth.1) :=
      (Option.some_get hboth.1).symm
    have hstep2 : Γ₂.step p.2.1 p.2.2 = some ((Γ₂.step p.2.1 p.2.2).get hboth.2) :=
      (Option.some_get hboth.2).symm
    have hrev1 : Γ₁.step ((Γ₁.step p.1 p.2.2).get hboth.1) (Γ₁.inv p.2.2) = some p.1 :=
      (Γ₁.step_symm p.1 p.2.2 _).mp hstep1
    have hrev2 : Γ₂.step ((Γ₂.step p.2.1 p.2.2).get hboth.2) (Γ₁.inv p.2.2) = some p.2.1 := by
      rw [hinv]
      exact (Γ₂.step_symm p.2.1 p.2.2 _).mp hstep2
    have hboth' := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp (hf_mem p hp)).2
    have hg1 : (Γ₁.step (f p hp).1 (f p hp).2.2).get hboth'.1 = p.1 :=
      Option.some.inj ((Option.some_get hboth'.1).trans hrev1)
    have hg2 : (Γ₂.step (f p hp).2.1 (f p hp).2.2).get hboth'.2 = p.2.1 :=
      Option.some.inj ((Option.some_get hboth'.2).trans hrev2)
    exact Prod.ext hg1 (Prod.ext hg2 (Γ₁.inv_involutive p.2.2))
  have hsum_neg :
      ∑ p ∈ S, σ p.1 * c p.2.2 = - ∑ p ∈ S, σ p.1 * c p.2.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun p => if hp : p ∈ S then f p hp else p)
      (fun p => if hp : p ∈ S then f p hp else p) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [dite_eq_left, hp]; exact hf_mem p hp
    · intro p hp; simp only [dite_eq_left, hp]; exact hf_mem p hp
    · intro p hp
      simp only [dite_eq_left, hp, hf_mem p hp]
      exact hf_inv p hp
    · intro p hp
      simp only [dite_eq_left, hp, hf_mem p hp]
      exact hf_inv p hp
    · intro p hp
      simp only [dite_eq_left, hp]
      have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
      have hstep1 : Γ₁.step p.1 p.2.2 = some ((Γ₁.step p.1 p.2.2).get hboth.1) :=
        (Option.some_get hboth.1).symm
      have hσ' : σ ((Γ₁.step p.1 p.2.2).get hboth.1) = -σ p.1 := hσ p.1 p.2.2 _ hstep1
      simp only [f, hσ', hc p.2.2]
      ring
  have htwo : (2 : K) * ∑ p ∈ S, σ p.1 * c p.2.2 = 0 := by
    have : ∑ p ∈ S, σ p.1 * c p.2.2 + ∑ p ∈ S, σ p.1 * c p.2.2 = 0 := by
      conv_lhs => rhs; rw [hsum_neg]
      ring
    linear_combination this
  rw [h1]
  have h2ne : (2 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left h2ne

private lemma group_ring_weighted_handshake_zero {V T G K : Type*}
    [Fintype V] [Fintype T] [DecidableEq T]
    [Group G] [CommRing K] [IsDomain K] [CharZero K]
    (Γ : LabelledGraph V T) (σ : V → K) (c : T → K)
    (g : V → G) (lbl : T → G)
    (hσ : Γ.IsBipartiteSign σ) (hc : ∀ t : T, c (Γ.inv t) = c t)
    (hg : ∀ v t v', Γ.step v t = some v' → g v' = g v * lbl t) :
    ∑ x : V, ∑ y : V,
      MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * Γ.weightedInter Γ c x y) =
      (0 : MonoidAlgebra K G) := by
  classical
  let S : Finset (V × V × T) :=
    (Finset.univ : Finset (V × V × T)).filter
      (fun p => (Γ.step p.1 p.2.2).isSome && (Γ.step p.2.1 p.2.2).isSome)
  have h1 :
      ∑ x : V, ∑ y : V,
        MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * Γ.weightedInter Γ c x y) =
      ∑ p ∈ S, MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (σ p.1 * c p.2.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [LabelledGraph.weightedInter, LabelledGraph.outLabels, Finset.mul_sum]
    have hsingle_sum : ∀ (s : Finset T) (f : T → K),
        MonoidAlgebra.single (g x * (g y)⁻¹) (∑ t ∈ s, f t) =
        ∑ t ∈ s, MonoidAlgebra.single (g x * (g y)⁻¹) (f t) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, MonoidAlgebra.single_add, ih, Finset.sum_cons]
    rw [hsingle_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp [Finset.mem_inter, Finset.mem_filter]
  let f : (p : V × V × T) → p ∈ S → V × V × T := fun p hp =>
    let hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
    ((Γ.step p.1 p.2.2).get hboth.1, (Γ.step p.2.1 p.2.2).get hboth.2, Γ.inv p.2.2)
  have hf_mem : ∀ (p : V × V × T) (hp : p ∈ S), f p hp ∈ S := by
    intro p hp
    have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
    have hrev1 := (Γ.step_symm p.1 p.2.2 _).mp (Option.some_get hboth.1).symm
    have hrev2 := (Γ.step_symm p.2.1 p.2.2 _).mp (Option.some_get hboth.2).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hrev1, hrev2]⟩
  have hf_inv : ∀ (p : V × V × T) (hp : p ∈ S), f (f p hp) (hf_mem p hp) = p := by
    intro p hp
    have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
    have hrev1 := (Γ.step_symm p.1 p.2.2 _).mp (Option.some_get hboth.1).symm
    have hrev2 := (Γ.step_symm p.2.1 p.2.2 _).mp (Option.some_get hboth.2).symm
    have hboth' := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp (hf_mem p hp)).2
    have hg1 : (Γ.step (f p hp).1 (f p hp).2.2).get hboth'.1 = p.1 :=
      Option.some.inj ((Option.some_get hboth'.1).trans hrev1)
    have hg2 : (Γ.step (f p hp).2.1 (f p hp).2.2).get hboth'.2 = p.2.1 :=
      Option.some.inj ((Option.some_get hboth'.2).trans hrev2)
    exact Prod.ext hg1 (Prod.ext hg2 (Γ.inv_involutive p.2.2))
  have hsum_neg :
      ∑ p ∈ S, MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (σ p.1 * c p.2.2) =
      - ∑ p ∈ S, MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (σ p.1 * c p.2.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun p => if hp : p ∈ S then f p hp else p)
      (fun p => if hp : p ∈ S then f p hp else p) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [dite_eq_left, hp]; exact hf_mem p hp
    · intro p hp; simp only [dite_eq_left, hp]; exact hf_mem p hp
    · intro p hp; simp only [dite_eq_left, hp, hf_mem p hp]; exact hf_inv p hp
    · intro p hp; simp only [dite_eq_left, hp, hf_mem p hp]; exact hf_inv p hp
    · intro p hp
      simp only [dite_eq_left, hp]
      have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2
      have hstep1 := (Option.some_get hboth.1).symm
      have hstep2 := (Option.some_get hboth.2).symm
      have hσ' : σ ((Γ.step p.1 p.2.2).get hboth.1) = -σ p.1 := hσ p.1 p.2.2 _ hstep1
      have hg1' := hg p.1 p.2.2 _ hstep1
      have hg2' := hg p.2.1 p.2.2 _ hstep2
      have hgrp : g (f p hp).1 * (g (f p hp).2.1)⁻¹ = g p.1 * (g p.2.1)⁻¹ := by
        dsimp only [f]
        rw [hg1', hg2', mul_inv_rev, ← mul_assoc, mul_assoc (g p.1), mul_inv_cancel, mul_one]
      rw [hgrp]
      dsimp only [f]
      rw [hσ', hc p.2.2, neg_mul, MonoidAlgebra.single_neg, neg_neg]
  rw [h1]
  apply MonoidAlgebra.coeff_injective
  ext x
  have hx := congrArg (fun z : MonoidAlgebra K G => z.coeff x) hsum_neg
  simp only [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, MonoidAlgebra.coeff_zero] at hx ⊢
  set val : K := (∑ p ∈ S, MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (σ p.1 * c p.2.2)).coeff x
  have htwo : (2 : K) * val = 0 := by
    have : val + val = 0 := by
      conv_lhs => rhs; rw [hx]
      exact add_neg_cancel val
    linear_combination this
  have h2ne : (2 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left h2ne

/-! ### Headline theorem 4: Self-paired signed-handshake obstruction in char 0 -/

/-- **Characteristic-zero obstruction for self-paired signed-handshake constructions.** -/
theorem selfPaired_signedHandshake_obstruction_charZero
    {V T K : Type*} [Fintype V] [Fintype T] [DecidableEq T]
    [CommRing K] [IsDomain K] [CharZero K]
    (Γ : LabelledGraph V T) (σ : V → K) (c : T → K) (lam : K)
    (hσ : Γ.IsBipartiteSign σ)
    (hc : ∀ t : T, c (Γ.inv t) = c t)
    (hoff : ∀ x y : V, x ≠ y → Γ.weightedInter Γ c x y = lam) :
    (-∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam)) ≠ 0 → Fintype.card V = 1 := by
  classical
  intro hcdiag
  set c_diag : K := -∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam)
  have hdiag0 : ∑ x : V, σ x * Γ.weightedInter Γ c x x = 0 :=
    card_filter_step_self_eq_zero Γ σ c hσ hc
  have hall0 : ∑ x : V, ∑ y : V, σ x * Γ.weightedInter Γ c x y = 0 :=
    two_graph_weighted_handshake_sum_zero Γ Γ rfl σ c hσ hc
  have hcdiag_eq : c_diag = lam * ∑ x : V, σ x := by
    dsimp only [c_diag]
    have hsub :
        ∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam) =
        (∑ x : V, σ x * Γ.weightedInter Γ c x x) - (∑ x : V, σ x) * lam := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsub, hdiag0, zero_sub, neg_neg, mul_comm]
  have hsplit :
      ∑ x : V, ∑ y : V, σ x * Γ.weightedInter Γ c x y =
      -c_diag + (Fintype.card V : K) * (lam * ∑ x : V, σ x) := by
    have hinner : ∀ x : V,
        ∑ y : V, σ x * Γ.weightedInter Γ c x y =
        σ x * (Γ.weightedInter Γ c x x - lam) + (Fintype.card V : K) * (σ x * lam) := by
      intro x
      have hrewrite :
          ∑ y : V, σ x * Γ.weightedInter Γ c x y =
          ∑ y : V, (if y = x then σ x * Γ.weightedInter Γ c x x else σ x * lam) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : y = x
        · simp [hxy]
        · simp [hxy, hoff x y (Ne.symm hxy)]
      rw [hrewrite]
      have hsplit_ite :
          ∑ y : V, (if y = x then σ x * Γ.weightedInter Γ c x x else σ x * lam) =
          ∑ y : V, (if y = x then σ x * (Γ.weightedInter Γ c x x - lam) else 0) +
          ∑ _y : V, σ x * lam := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [hsplit_ite, Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_add_distrib]
    have h2 : ∑ x : V, (Fintype.card V : K) * (σ x * lam) =
        (Fintype.card V : K) * (lam * ∑ x : V, σ x) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm (∑ x : V, σ x) lam]
    rw [h2]
    dsimp only [c_diag]
    ring
  rw [hall0, ← hcdiag_eq] at hsplit
  have hprod : ((Fintype.card V : K) - 1) * c_diag = 0 := by
    linear_combination -hsplit
  have hcardK : (Fintype.card V : K) = (1 : ℕ) := by
    simpa using sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hcdiag)
  exact Nat.cast_injective hcardK

/-! ### Headline theorem 5: Group-ring consequence for self-paired signed-handshake units -/

/-- **Group-ring consequence for self-paired signed-handshake units in characteristic zero.** -/
theorem selfPaired_signedHandshake_no_nontrivial_unit_charZero
    {V T G K : Type*} [Fintype V] [Fintype T] [DecidableEq T]
    [Group G] [CommRing K] [IsDomain K] [CharZero K]
    (Γ : LabelledGraph V T) (σ : V → K) (c : T → K) (lam : K)
    (g : V → G) (lbl : T → G)
    (hσ : Γ.IsBipartiteSign σ)
    (hc : ∀ t : T, c (Γ.inv t) = c t)
    (hoff : ∀ x y : V, x ≠ y → Γ.weightedInter Γ c x y = lam)
    (hlbl_inv : ∀ t : T, lbl (Γ.inv t) = (lbl t)⁻¹)
    (hg : ∀ v t v', Γ.step v t = some v' → g v' = g v * lbl t)
    (hcdiag : (-∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam)) ≠ 0) :
    let α : MonoidAlgebra K G := ∑ x : V, MonoidAlgebra.single (g x) (σ x)
    let β : MonoidAlgebra K G := ∑ y : V, MonoidAlgebra.single (g y)⁻¹ 1
    lam • (α * β) = MonoidAlgebra.single 1 (-∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam)) ∧
      α.coeff.support.card ≤ 1 ∧ β.coeff.support.card ≤ 1 := by
  classical
  have _ := hlbl_inv
  dsimp only
  have hcard : Fintype.card V = 1 :=
    selfPaired_signedHandshake_obstruction_charZero Γ σ c lam hσ hc hoff hcdiag
  have hzero := group_ring_weighted_handshake_zero Γ σ c g lbl hσ hc hg
  have hmul :
      lam • ((∑ x : V, MonoidAlgebra.single (g x) (σ x)) *
          (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (1 : K))) =
      MonoidAlgebra.single (1 : G) (-∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam)) := by
    have hexpand :
        lam • ((∑ x : V, MonoidAlgebra.single (g x) (σ x)) *
            (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (1 : K))) =
        ∑ x : V, ∑ y : V, MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * lam) := by
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [MonoidAlgebra.single_mul_single, mul_one, smul_single, smul_eq_mul, mul_comm]
    have hdiff :
        (∑ x : V, ∑ y : V, MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * Γ.weightedInter Γ c x y)) -
        (∑ x : V, ∑ y : V, MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * lam)) =
        MonoidAlgebra.single (1 : G) (∑ x : V, σ x * (Γ.weightedInter Γ c x x - lam)) := by
      rw [← Finset.sum_sub_distrib]
      have hinner : ∀ x : V,
          (∑ y : V, MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * Γ.weightedInter Γ c x y)) -
          (∑ y : V, MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * lam)) =
          MonoidAlgebra.single (1 : G) (σ x * (Γ.weightedInter Γ c x x - lam)) := by
        intro x
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ y : V,
            MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * Γ.weightedInter Γ c x y) -
            MonoidAlgebra.single (g x * (g y)⁻¹) (σ x * lam) =
            if y = x then MonoidAlgebra.single (1 : G) (σ x * (Γ.weightedInter Γ c x x - lam))
            else 0 := by
          intro y
          by_cases hxy : y = x
          · subst hxy
            rw [ite_eq_left rfl, mul_inv_cancel, ← MonoidAlgebra.single_sub, ← mul_sub]
          · rw [ite_eq_right hxy, hoff x y (Ne.symm hxy), sub_self]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
      simp_rw [hinner]
      have hsingle_sum : ∀ (s : Finset V) (f : V → K),
          ∑ x ∈ s, MonoidAlgebra.single (1 : G) (f x) =
            MonoidAlgebra.single (1 : G) (∑ x ∈ s, f x) :=
        fun s f => by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, ih, ← MonoidAlgebra.single_add, Finset.sum_cons]
      exact hsingle_sum Finset.univ _
    rw [hexpand]
    rw [hzero, zero_sub] at hdiff
    have := congrArg Neg.neg hdiff
    simpa only [neg_neg, MonoidAlgebra.single_neg] using this
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have huniv : (Finset.univ : Finset V) = {v₀} := by
    ext v; simp [hv₀ v]
  have hα : (∑ x : V, MonoidAlgebra.single (g x) (σ x)).coeff.support.card ≤ 1 := by
    rw [huniv, Finset.sum_singleton, MonoidAlgebra.coeff_single]
    exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
  have hβ : (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (1 : K)).coeff.support.card ≤ 1 := by
    rw [huniv, Finset.sum_singleton, MonoidAlgebra.coeff_single]
    exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
  exact ⟨hmul, hα, hβ⟩

/-! ### Headline theorem 6: Two-graph signed-handshake root-exception obstruction -/

/-- **Two-graph signed-handshake root-exception obstruction in characteristic zero.** -/
theorem twoGraph_signedHandshake_rootException_obstruction
    {V_A V_B T : Type*} [Fintype V_A] [Fintype V_B]
    [Fintype T] [DecidableEq T]
    (Γ_A : LabelledGraph V_A T) (Γ_B : LabelledGraph V_B T)
    (hinv : Γ_A.inv = Γ_B.inv)
    (σ : V_A → ℤ) (hσ_val : ∀ x : V_A, σ x = 1 ∨ σ x = -1)
    (hσ : Γ_A.IsBipartiteSign σ)
    (hsimple : Γ_B.IsSimple)
    (r_A : V_A) (r_B : V_B) (lam : ℤ) (hlam : 1 ≤ lam) (δ : ℤ) (hδ : δ ≠ 0)
    (hoff : ∀ x : V_A, ∀ y : V_B, (x, y) ≠ (r_A, r_B) →
      ((Γ_A.outLabels x ∩ Γ_B.outLabels y).card : ℤ) = lam)
    (hroot : ((Γ_A.outLabels r_A ∩ Γ_B.outLabels r_B).card : ℤ) = lam + δ) :
    Fintype.card V_A ≤ 1 ∧ Fintype.card V_B ≤ 1 := by
  classical
  have hzero :
      ∑ x : V_A, ∑ y : V_B, σ x * Γ_A.weightedInter Γ_B (fun _ => (1 : ℤ)) x y = 0 :=
    two_graph_weighted_handshake_sum_zero Γ_A Γ_B hinv σ (fun _ => (1 : ℤ)) hσ (fun _ => rfl)
  have hwi : ∀ x y, Γ_A.weightedInter Γ_B (fun _ => (1 : ℤ)) x y =
      ((Γ_A.outLabels x ∩ Γ_B.outLabels y).card : ℤ) := by
    intro x y
    simp [LabelledGraph.weightedInter]
  simp_rw [hwi] at hzero
  -- Rewrite the double sum using `hoff` and `hroot`.
  have hsum_eq :
      ∑ x : V_A, ∑ y : V_B, σ x * ((Γ_A.outLabels x ∩ Γ_B.outLabels y).card : ℤ) =
      lam * (∑ x : V_A, σ x) * (Fintype.card V_B : ℤ) + σ r_A * δ := by
    have hterm : ∀ x : V_A, ∀ y : V_B,
        σ x * ((Γ_A.outLabels x ∩ Γ_B.outLabels y).card : ℤ) =
        σ x * lam + if x = r_A ∧ y = r_B then σ r_A * δ else 0 := by
      intro x y
      by_cases hxy : x = r_A ∧ y = r_B
      · rcases hxy with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, hroot]; ring
      · have hne : (x, y) ≠ (r_A, r_B) := fun h => hxy ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        rw [ite_eq_right hxy, hoff x y hne, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ x : V_A, ∑ _y : V_B, σ x * lam =
        lam * (∑ x : V_A, σ x) * (Fintype.card V_B : ℤ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have h2 : ∑ x : V_A, ∑ y : V_B, (if x = r_A ∧ y = r_B then σ r_A * δ else 0) = σ r_A * δ := by
      have hinner : ∀ x : V_A,
          ∑ y : V_B, (if x = r_A ∧ y = r_B then σ r_A * δ else 0) =
          if x = r_A then σ r_A * δ else 0 := by
        intro x
        by_cases hx : x = r_A
        · subst hx
          simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · simp [hx]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq' Finset.univ r_A, ite_eq_left (Finset.mem_univ r_A)]
    rw [h1, h2]
  rw [hsum_eq] at hzero
  set S : ℤ := ∑ x : V_A, σ x
  have hS_ne : S ≠ 0 := by
    intro hS0
    rw [hS0, mul_zero, zero_mul, zero_add] at hzero
    rcases hσ_val r_A with h1 | h1 <;> rw [h1] at hzero <;> omega
  have habs_eq : |δ| = lam * |S| * (Fintype.card V_B : ℤ) := by
    have h1 : σ r_A * δ = -(lam * S * (Fintype.card V_B : ℤ)) := by linarith
    have habs1 : |σ r_A * δ| = |lam * S * (Fintype.card V_B : ℤ)| := by
      rw [h1, abs_neg]
    have hσabs : |σ r_A| = 1 := by rcases hσ_val r_A with h | h <;> simp [h]
    rw [abs_mul, hσabs, one_mul, abs_mul, abs_mul,
      abs_of_nonneg (by omega : 0 ≤ lam),
      abs_of_nonneg (Int.natCast_nonneg _)] at habs1
    exact habs1
  have habs_S : 1 ≤ |S| := by
    have : 0 < |S| := abs_pos.mpr hS_ne
    omega
  have habs_ge : lam * (Fintype.card V_B : ℤ) ≤ |δ| := by
    rw [habs_eq]
    have hcard_nn : (0 : ℤ) ≤ (Fintype.card V_B : ℤ) := Int.natCast_nonneg _
    have h1 : lam * 1 ≤ lam * |S| := mul_le_mul_of_nonneg_left habs_S (by omega)
    have h2 : (lam * 1) * (Fintype.card V_B : ℤ) ≤ (lam * |S|) * (Fintype.card V_B : ℤ) :=
      mul_le_mul_of_nonneg_right h1 hcard_nn
    simpa [mul_one] using h2
  -- Bound `|outLabels r_B| ≤ |V_B| - 1` from simplicity and looplessness.
  have hout_le : (Γ_B.outLabels r_B).card + 1 ≤ Fintype.card V_B := by
    let img : Finset V_B := (Finset.univ : Finset V_B).erase r_B
    have hcard_le : (Γ_B.outLabels r_B).card ≤ img.card := by
      refine Finset.card_le_card_of_injOn
        (fun t => (Γ_B.step r_B t).getD r_B) ?_ ?_
      · intro t ht
        have hsome : (Γ_B.step r_B t).isSome = true := (Finset.mem_filter.mp ht).2
        have hstep : Γ_B.step r_B t = some ((Γ_B.step r_B t).get hsome) :=
          (Option.some_get hsome).symm
        have hne : (Γ_B.step r_B t).get hsome ≠ r_B := fun h =>
          Γ_B.loopless r_B t (by rw [hstep, h])
        dsimp only
        rw [hstep, Option.getD_some]
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      · intro t₁ ht₁ t₂ ht₂ heq
        have hs1 : (Γ_B.step r_B t₁).isSome = true := (Finset.mem_filter.mp ht₁).2
        have hs2 : (Γ_B.step r_B t₂).isSome = true := (Finset.mem_filter.mp ht₂).2
        have h1 : Γ_B.step r_B t₁ = some ((Γ_B.step r_B t₁).get hs1) := (Option.some_get hs1).symm
        have h2 : Γ_B.step r_B t₂ = some ((Γ_B.step r_B t₂).get hs2) := (Option.some_get hs2).symm
        dsimp only at heq
        rw [h1, h2, Option.getD_some, Option.getD_some] at heq
        rw [heq] at h1
        exact hsimple r_B t₁ t₂ _ h1 h2
    have himg_card : img.card + 1 = Fintype.card V_B := by
      simp [img, Finset.card_erase_of_mem (Finset.mem_univ r_B),
        Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨r_B⟩)]
    omega
  -- Split on the sign of `δ`.
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · -- `δ < 0`: `0 ≤ lam + δ` forces `|V_B| ≤ 1`, then looplessness forces `|V_A| ≤ 1`.
    have hnonneg : (0 : ℤ) ≤ lam + δ := by
      rw [← hroot]; exact Int.natCast_nonneg _
    have habs_neg : |δ| = -δ := abs_of_neg hneg
    rw [habs_neg] at habs_ge
    have hVB1 : Fintype.card V_B ≤ 1 := by nlinarith
    have hout0 : (Γ_B.outLabels r_B).card = 0 := by omega
    have hVA1 : Fintype.card V_A ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < (Finset.univ : Finset V_A).card := by simpa [Finset.card_univ] using hgt
      obtain ⟨x₁, _, x₂, _, hne⟩ := Finset.one_lt_card.mp hgt'
      have hex : ∃ x : V_A, x ≠ r_A := by
        by_cases h1 : x₁ = r_A
        · exact ⟨x₂, by rw [← h1]; exact Ne.symm hne⟩
        · exact ⟨x₁, h1⟩
      obtain ⟨x, hxr⟩ := hex
      have hne_pair : (x, r_B) ≠ (r_A, r_B) := fun h => hxr (Prod.mk.inj h).1
      have hcard_inter : (Γ_A.outLabels x ∩ Γ_B.outLabels r_B).card = 0 := by
        have hle : (Γ_A.outLabels x ∩ Γ_B.outLabels r_B).card ≤ (Γ_B.outLabels r_B).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have hlam0 := hoff x r_B hne_pair
      rw [hcard_inter] at hlam0
      omega
    exact ⟨hVA1, hVB1⟩
  · -- `δ > 0`: `|outLabels r_B| ≥ lam + δ ≥ |V_B| + 1`, contradicting `hout_le`.
    have habs_pos : |δ| = δ := abs_of_pos hpos
    rw [habs_pos] at habs_ge
    have hinter_le : (Γ_A.outLabels r_A ∩ Γ_B.outLabels r_B).card ≤ (Γ_B.outLabels r_B).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hinter_leZ : ((Γ_A.outLabels r_A ∩ Γ_B.outLabels r_B).card : ℤ) ≤
        ((Γ_B.outLabels r_B).card : ℤ) := Int.ofNat_le.mpr hinter_le
    have hVB_pos : (1 : ℤ) ≤ (Fintype.card V_B : ℤ) :=
      Int.ofNat_le.mpr (Fintype.card_pos_iff.mpr ⟨r_B⟩)
    nlinarith

/-! ### Headline theorem 7: Finite-order unit collapse in characteristic zero -/

/-- **Finite-order unit collapse in characteristic zero.**
Because every group algebra `K[G]` admits the augmentation homomorphism `ε : K[G] →+* K`,
normalizing any finite-order unit `u` (`u^n = 1`) to `v = ε(u)⁻¹ • u` yields an element with
`v^n = 1` and `ε(v) = 1`. In characteristic `0`, the Maschke average
`e = (n : K)⁻¹ • ∑ j ∈ range n, v^j` is an idempotent in `K[G]` with `ε(e) = 1 ≠ 0`, so
trivial idempotents in `K[G]` force `e = 1` and hence `v = v * e = e = 1`, without requiring
roots of unity in `K`. -/
theorem finiteOrder_unit_trivial_of_trivialIdempotents_charZero
    {K G : Type*} [Field K] [CharZero K] [Group G]
    (hidem : ∀ e : MonoidAlgebra K G, e * e = e → e = 0 ∨ e = 1)
    (u : (MonoidAlgebra K G)ˣ) (n : ℕ) (hn : 0 < n) (hord : u ^ n = 1) :
    ∃ c : Kˣ, (u : MonoidAlgebra K G) = MonoidAlgebra.single 1 (c : K) := by
  -- Augmentation ring homomorphism `ε : K[G] →+* K` sending every group element to `1`.
  let εAlg : MonoidAlgebra K G →ₐ[K] K := MonoidAlgebra.lift K K G (1 : G →* K)
  let ε : MonoidAlgebra K G →+* K := εAlg.toRingHom
  have hε_smul : ∀ (r : K) (x : MonoidAlgebra K G), ε (r • x) = r * ε x := fun r x =>
    map_smul εAlg r x
  have ha_unit : IsUnit (ε (u : MonoidAlgebra K G)) :=
    (u.isUnit).map ε
  obtain ⟨c, hc⟩ := ha_unit
  have hc_val : (c : K) = ε (u : MonoidAlgebra K G) := hc
  have hun : ((u : MonoidAlgebra K G)) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hord, Units.val_one]
  have hcn : (c : K) ^ n = 1 := by
    rw [hc_val, ← map_pow, hun, map_one]
  -- Normalize `v = c⁻¹ • u`, which satisfies `v ^ n = 1` and `ε v = 1`.
  let v : MonoidAlgebra K G := ((c : K)⁻¹) • (u : MonoidAlgebra K G)
  have hv_pow : v ^ n = 1 := by
    dsimp only [v]
    rw [smul_pow, hun, inv_pow, hcn, inv_one, one_smul]
  have hεv : ε v = 1 := by
    dsimp only [v]
    rw [hε_smul, ← hc_val, inv_mul_cancel₀ c.ne_zero]
  -- Define the Maschke averaging idempotent `e = (n : K)⁻¹ • ∑ j ∈ range n, v ^ j`.
  let S : MonoidAlgebra K G := ∑ j ∈ Finset.range n, v ^ j
  have hvS : v * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hshift : ∑ j ∈ Finset.range n, v * v ^ j = ∑ j ∈ Finset.range n, v ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hshift]
    cases n with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, hv_pow, add_comm]
  have hvpowS : ∀ k : ℕ, v ^ k * S = S := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, ih, hvS]
  have hSS : S * S = (n : K) • S := by
    calc S * S = (∑ k ∈ Finset.range n, v ^ k) * S := rfl
      _ = ∑ k ∈ Finset.range n, v ^ k * S := Finset.sum_mul _ _ _
      _ = ∑ _k ∈ Finset.range n, S := Finset.sum_congr rfl fun k _ => hvpowS k
      _ = n • S := by rw [Finset.sum_const, Finset.card_range]
      _ = (n : K) • S := (Nat.cast_smul_eq_nsmul K n S).symm
  let e : MonoidAlgebra K G := ((n : K)⁻¹) • S
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have he_idem : e * e = e := by
    dsimp only [e]
    rw [smul_mul_smul_comm, hSS, smul_smul, mul_assoc, inv_mul_cancel₀ hnK, mul_one]
  have hεe : ε e = 1 := by
    dsimp only [e, S]
    rw [hε_smul, map_sum]
    have hterms : ∑ j ∈ Finset.range n, ε (v ^ j) = (n : K) := by
      have : ∀ j ∈ Finset.range n, ε (v ^ j) = 1 := fun j _ => by
        rw [map_pow, hεv, one_pow]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hterms, inv_mul_cancel₀ hnK]
  have he_ne_zero : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hεe
    exact zero_ne_one hεe
  have he_eq_one : e = 1 := (hidem e he_idem).resolve_left he_ne_zero
  have hv_eq_one : v = 1 := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * e := by rw [he_eq_one]
      _ = ((n : K)⁻¹) • (v * S) := by dsimp only [e]; rw [mul_smul_comm]
      _ = ((n : K)⁻¹) • S := by rw [hvS]
      _ = e := rfl
      _ = 1 := he_eq_one
  refine ⟨c, ?_⟩
  have hu_eq : (u : MonoidAlgebra K G) = (c : K) • v := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]
  rw [hu_eq, hv_eq_one, MonoidAlgebra.one_def, smul_single, smul_eq_mul, mul_one]

end Units0.Proved
