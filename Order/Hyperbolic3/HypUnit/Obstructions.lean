/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characteristic-Zero Obstructions to Positive-Characteristic Lift Mechanisms (Theorems 1–4)

This module proves:
* `HypUnit.Proved.directlyFinite_of_trivialIdempotents` (Theorem 1, classical),
* `HypUnit.Proved.unipotent_unit_trivial_of_isReduced` (Theorem 2),
* `HypUnit.Proved.positiveWeight_selfPaired_rootException_rigidity` (Theorem 3),
* `HypUnit.Proved.bilinear_selfPaired_signedHandshake_identity` (Theorem 4).
-/

@[expose] public section

namespace HypUnit.Proved

open Finset MonoidAlgebra

/-- **Theorem 1 (Proved, classical): Trivial idempotents force direct finiteness.** -/
theorem directlyFinite_of_trivialIdempotents {R : Type*} [Ring R]
    (hidem : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (a b : R) (hab : a * b = 1) : b * a = 1 := by
  have he : (b * a) * (b * a) = b * a := by
    calc (b * a) * (b * a) = b * (a * b) * a := by simp [mul_assoc]
      _ = b * 1 * a := by rw [hab]
      _ = b * a := by simp
  rcases hidem (b * a) he with h0 | h1
  · have h10 : (1 : R) = 0 := by
      calc (1 : R) = (a * b) * (a * b) := by rw [hab, mul_one]
        _ = a * (b * a) * b := by simp [mul_assoc]
        _ = a * 0 * b := by rw [h0]
        _ = 0 := by simp
    rw [h0, h10]
  · exact h1

/-- **Theorem 2 (Proved): Unipotent unit collapse in reduced group rings.** -/
theorem unipotent_unit_trivial_of_isReduced {K G : Type*} [Ring K] [Group G]
    [IsReduced (MonoidAlgebra K G)]
    (u : (MonoidAlgebra K G)ˣ) (g : G) (c : K)
    (hnil : IsNilpotent ((u : MonoidAlgebra K G) - MonoidAlgebra.single g c)) :
    (u : MonoidAlgebra K G) = MonoidAlgebra.single g c ∧ IsUnit c := by
  have hsub : (u : MonoidAlgebra K G) - MonoidAlgebra.single g c = 0 := hnil.eq_zero
  have hu : (u : MonoidAlgebra K G) = MonoidAlgebra.single g c := sub_eq_zero.mp hsub
  have hmul₁ : c * ((u⁻¹ : (MonoidAlgebra K G)ˣ) : MonoidAlgebra K G).coeff g⁻¹ = 1 := by
    have h1 := congrArg (fun z : MonoidAlgebra K G => z.coeff 1) u.mul_inv
    rw [hu, coeff_single_mul_apply, mul_one, one_def, coeff_single, Finsupp.single_eq_same] at h1
    exact h1
  have hmul₂ : ((u⁻¹ : (MonoidAlgebra K G)ˣ) : MonoidAlgebra K G).coeff g⁻¹ * c = 1 := by
    have h1 := congrArg (fun z : MonoidAlgebra K G => z.coeff 1) u.inv_mul
    rw [hu, coeff_mul_single_apply, one_mul, one_def, coeff_single, Finsupp.single_eq_same] at h1
    exact h1
  exact ⟨hu, ⟨Units.mk c (((u⁻¹ : (MonoidAlgebra K G)ˣ) : MonoidAlgebra K G).coeff g⁻¹)
    hmul₁ hmul₂, rfl⟩⟩

/-- **Theorem 3 (Proved): Positive-weight self-paired root-exception rigidity.** -/
theorem positiveWeight_selfPaired_rootException_rigidity
    {V T : Type*} [Fintype V] [Fintype T] [DecidableEq T]
    (Γ : LabelledGraph V T) (c : T → ℝ) (r : V) (lam : ℝ)
    (hc_pos : ∀ t : T, 0 < c t)
    (hoff : ∀ x y : V, (x, y) ≠ (r, r) → Γ.weightedInter Γ c x y = lam)
    (hroot : Γ.weightedInter Γ c r r ≠ lam) :
    Fintype.card V = 1 := by
  classical
  -- If every vertex equals `r`, then `Fintype.card V = 1`.
  by_contra hcard_ne
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hex : ∃ x : V, x ≠ r := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ : Finset V) = {r} := by
      ext v; simp [hall v]
    have h1 : Fintype.card V = 1 := by
      rw [Fintype.card, huniv, Finset.card_singleton]
    exact hcard_ne h1
  obtain ⟨x₀, hx₀⟩ := hex
  -- For any non-root vertex `x ≠ r` and any `y : V`, `outLabels x ⊆ outLabels y`.
  have hsub : ∀ x y : V, x ≠ r → Γ.outLabels x ⊆ Γ.outLabels y := by
    intro x y hxr
    have hxx : Γ.weightedInter Γ c x x = lam := hoff x x (fun h => hxr (Prod.mk.inj h).1)
    have hxy : Γ.weightedInter Γ c x y = lam := hoff x y (fun h => hxr (Prod.mk.inj h).1)
    have hsum_eq : ∑ t ∈ Γ.outLabels x, c t = ∑ t ∈ Γ.outLabels x ∩ Γ.outLabels y, c t := by
      simpa [LabelledGraph.weightedInter] using hxx.trans hxy.symm
    have hsplit : ∑ t ∈ Γ.outLabels x \ Γ.outLabels y, c t +
        ∑ t ∈ Γ.outLabels x ∩ Γ.outLabels y, c t = ∑ t ∈ Γ.outLabels x, c t := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have hsdiff0 : ∑ t ∈ Γ.outLabels x \ Γ.outLabels y, c t = 0 := by linarith
    have hall0 : ∀ t ∈ Γ.outLabels x \ Γ.outLabels y, c t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => le_of_lt (hc_pos t))).mp hsdiff0
    intro t ht
    by_contra hnot
    have h0 := hall0 t (Finset.mem_sdiff.mpr ⟨ht, hnot⟩)
    linarith [hc_pos t]
  -- Every non-root vertex has the same outgoing label set `S₀ = outLabels x₀ ⊆ outLabels r`.
  have hnonroot_eq : ∀ y : V, y ≠ r → Γ.outLabels y = Γ.outLabels x₀ := by
    intro y hyr
    exact Finset.Subset.antisymm (hsub y x₀ hyr) (hsub x₀ y hx₀)
  -- Since `w_c(r, r) ≠ lam = w_c(x₀, x₀)`, `outLabels r ≠ outLabels x₀`, so some `t ∈ S_r \ S₀`.
  have hne_sets : Γ.outLabels r ≠ Γ.outLabels x₀ := by
    intro heq
    apply hroot
    calc Γ.weightedInter Γ c r r
        = ∑ t ∈ Γ.outLabels r, c t := by simp [LabelledGraph.weightedInter]
      _ = ∑ t ∈ Γ.outLabels x₀, c t := by rw [heq]
      _ = Γ.weightedInter Γ c x₀ x₀ := by simp [LabelledGraph.weightedInter]
      _ = lam := hoff x₀ x₀ (fun h => hx₀ (Prod.mk.inj h).1)
  have hex_t : ∃ t ∈ Γ.outLabels r, t ∉ Γ.outLabels x₀ := by
    by_contra hnot
    push Not at hnot
    exact hne_sets (Finset.Subset.antisymm hnot (hsub x₀ r hx₀))
  obtain ⟨t, htr, htx₀⟩ := hex_t
  -- Following `t` from `r` reaches a non-root vertex `y`, putting `Γ.inv t ∈ S_y = S₀ ⊆ S_z`.
  have hstep_r : (Γ.step r t).isSome = true := (Finset.mem_filter.mp htr).2
  cases hrt : Γ.step r t with
  | none => simp [hrt] at hstep_r
  | some y =>
    have hyr : y ≠ r := fun h => Γ.loopless r t (h ▸ hrt)
    have hy_inv : Γ.step y (Γ.inv t) = some r := (Γ.step_symm r t y).mp hrt
    have hinv_y : Γ.inv t ∈ Γ.outLabels y := by
      simp [LabelledGraph.outLabels, hy_inv]
    have hinv_x₀ : Γ.inv t ∈ Γ.outLabels x₀ := by
      rwa [hnonroot_eq y hyr] at hinv_y
    have hinv_all : ∀ z : V, (Γ.step z (Γ.inv t)).isSome = true := by
      intro z
      exact (Finset.mem_filter.mp (hsub x₀ z hx₀ hinv_x₀)).2
    -- `z ↦ z · (Γ.inv t)` is an injective self-map of finite `V`, hence surjective.
    let f : V → V := fun z => (Γ.step z (Γ.inv t)).get (hinv_all z)
    have hf_step : ∀ z : V, Γ.step z (Γ.inv t) = some (f z) := fun z =>
      (Option.some_get (hinv_all z)).symm
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ heq
      have h1 : Γ.step (f z₁) (Γ.inv (Γ.inv t)) = some z₁ :=
        (Γ.step_symm z₁ (Γ.inv t) (f z₁)).mp (hf_step z₁)
      have h2 : Γ.step (f z₂) (Γ.inv (Γ.inv t)) = some z₂ :=
        (Γ.step_symm z₂ (Γ.inv t) (f z₂)).mp (hf_step z₂)
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    obtain ⟨z, hz⟩ := hf_surj x₀
    have hstep_z : Γ.step z (Γ.inv t) = some x₀ := by rw [hf_step z, hz]
    have hstep_x₀ : Γ.step x₀ t = some z := by
      have h := (Γ.step_symm z (Γ.inv t) x₀).mp hstep_z
      rwa [Γ.inv_involutive t] at h
    have ht_in : t ∈ Γ.outLabels x₀ := by
      simp [LabelledGraph.outLabels, hstep_x₀]
    exact htx₀ ht_in

private lemma sum_eq_zero_of_neg_involution {α M : Type*} [AddCommGroup M]
    (h2 : ∀ m : M, m + m = 0 → m = 0)
    (S : Finset α) (σ : α → α) (f : α → M)
    (hmem : ∀ a ∈ S, σ a ∈ S)
    (hinv : ∀ a ∈ S, σ (σ a) = a)
    (hneg : ∀ a ∈ S, f (σ a) = -f a) :
    ∑ a ∈ S, f a = 0 := by
  have heq : ∑ a ∈ S, f a = ∑ a ∈ S, f (σ a) := by
    refine Finset.sum_bij (fun a _ => σ a) hmem ?_ ?_ (fun a ha => ?_)
    · intro a₁ ha₁ a₂ ha₂ h
      calc a₁ = σ (σ a₁) := (hinv a₁ ha₁).symm
        _ = σ (σ a₂) := congrArg σ h
        _ = a₂ := hinv a₂ ha₂
    · intro a ha
      exact ⟨σ a, hmem a ha, hinv a ha⟩
    · exact (congrArg f (hinv a ha)).symm
  have hneg_sum : ∑ a ∈ S, f a = -(∑ a ∈ S, f a) := by
    calc ∑ a ∈ S, f a = ∑ a ∈ S, f (σ a) := heq
      _ = ∑ a ∈ S, -f a := Finset.sum_congr rfl hneg
      _ = -(∑ a ∈ S, f a) := by simp [Finset.sum_neg_distrib]
  apply h2
  conv_lhs => rhs; rw [hneg_sum]
  exact add_neg_cancel _

private lemma single_sum_eq {K G ι : Type*} [CommRing K]
    (s : Finset ι) (a : G) (f : ι → K) :
    MonoidAlgebra.single a (∑ i ∈ s, f i) = ∑ i ∈ s, MonoidAlgebra.single a (f i) :=
  map_sum (MonoidAlgebra.singleAddHom a : K →+ MonoidAlgebra K G) f s

/-- **Theorem 4 (Proved): General bilinear self-paired signed-handshake identity in characteristic
`0`.** -/
theorem bilinear_selfPaired_signedHandshake_identity
    {V T G K : Type*} [Fintype V] [Fintype T] [DecidableEq T]
    [Group G] [CommRing K] [IsDomain K] [CharZero K]
    (Γ : LabelledGraph V T) (u v : V → K) (c : T → K) (lam : K)
    (g : V → G) (lbl : T → G)
    (hcancel : ∀ x y t x' y', Γ.step x t = some x' → Γ.step y t = some y' →
      u x' * v y' * c (Γ.inv t) = -(u x * v y * c t))
    (hoff : ∀ x y : V, x ≠ y → Γ.weightedInter Γ c x y = lam)
    (hg : ∀ x t x', Γ.step x t = some x' → g x' = g x * lbl t) :
    let c_diag : K := -∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam)
    let α : MonoidAlgebra K G := ∑ x : V, MonoidAlgebra.single (g x) (u x)
    let β : MonoidAlgebra K G := ∑ y : V, MonoidAlgebra.single (g y)⁻¹ (v y)
    c_diag = lam * ∑ x : V, u x * v x ∧
      lam * ((∑ x : V, u x) * (∑ y : V, v y) - ∑ x : V, u x * v x) = 0 ∧
      lam • (α * β) = MonoidAlgebra.single 1 c_diag := by
  classical
  dsimp only
  have h2K : ∀ k : K, k + k = 0 → k = 0 := by
    intro k hk
    have hmul : (2 : K) * k = 0 := by linear_combination hk
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have h2M : ∀ z : MonoidAlgebra K G, z + z = 0 → z = 0 := by
    intro z hz
    apply coeff_injective
    ext x
    have hx := congrArg (fun w : MonoidAlgebra K G => w.coeff x) hz
    simp only [coeff_add, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hx
    exact h2K (z.coeff x) hx
  -- Involution on edge-paired triples `(x, y, t)` with `t ∈ outLabels x ∩ outLabels y`.
  let P : Finset (V × V × T) :=
    Finset.univ.filter fun p => p.2.2 ∈ Γ.outLabels p.1 ∩ Γ.outLabels p.2.1
  let σ : V × V × T → V × V × T := fun p =>
    match Γ.step p.1 p.2.2, Γ.step p.2.1 p.2.2 with
    | some x', some y' => (x', y', Γ.inv p.2.2)
    | _, _ => p
  have hP_step : ∀ p ∈ P, ∃ x' y', Γ.step p.1 p.2.2 = some x' ∧ Γ.step p.2.1 p.2.2 = some y' := by
    intro ⟨x, y, t⟩ hp
    have ht := (Finset.mem_filter.mp hp).2
    have hx : (Γ.step x t).isSome = true := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).2
    have hy : (Γ.step y t).isSome = true := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2
    exact ⟨(Γ.step x t).get hx, (Γ.step y t).get hy,
      (Option.some_get hx).symm, (Option.some_get hy).symm⟩
  have hσ_mem : ∀ p ∈ P, σ p ∈ P := by
    intro p hp
    obtain ⟨x', y', hx', hy'⟩ := hP_step p hp
    have hσp : σ p = (x', y', Γ.inv p.2.2) := by simp [σ, hx', hy']
    rw [hσp]
    have hx_back : Γ.step x' (Γ.inv p.2.2) = some p.1 := (Γ.step_symm p.1 p.2.2 x').mp hx'
    have hy_back : Γ.step y' (Γ.inv p.2.2) = some p.2.1 := (Γ.step_symm p.2.1 p.2.2 y').mp hy'
    simp [P, LabelledGraph.outLabels, hx_back, hy_back]
  have hσ_inv : ∀ p ∈ P, σ (σ p) = p := by
    intro ⟨x, y, t⟩ hp
    obtain ⟨x', y', hx', hy'⟩ := hP_step (x, y, t) hp
    have hx_back : Γ.step x' (Γ.inv t) = some x := (Γ.step_symm x t x').mp hx'
    have hy_back : Γ.step y' (Γ.inv t) = some y := (Γ.step_symm y t y').mp hy'
    simp [σ, hx', hy', hx_back, hy_back, Γ.inv_involutive t]
  have hσ_diag : ∀ p ∈ P, (σ p).1 = (σ p).2.1 ↔ p.1 = p.2.1 := by
    intro ⟨x, y, t⟩ hp
    obtain ⟨x', y', hx', hy'⟩ := hP_step (x, y, t) hp
    have hσp : σ (x, y, t) = (x', y', Γ.inv t) := by simp [σ, hx', hy']
    rw [hσp]
    dsimp only
    constructor
    · intro hxy'
      subst hxy'
      have h1 : Γ.step x' (Γ.inv t) = some x := (Γ.step_symm x t x').mp hx'
      have h2 : Γ.step x' (Γ.inv t) = some y := (Γ.step_symm y t x').mp hy'
      exact Option.some.inj (h1.symm.trans h2)
    · intro hxy
      subst hxy
      exact Option.some.inj (hx'.symm.trans hy')
  have hσ_neg_coeff : ∀ p ∈ P,
      u (σ p).1 * v (σ p).2.1 * c (σ p).2.2 = -(u p.1 * v p.2.1 * c p.2.2) := by
    intro ⟨x, y, t⟩ hp
    obtain ⟨x', y', hx', hy'⟩ := hP_step (x, y, t) hp
    have hσp : σ (x, y, t) = (x', y', Γ.inv t) := by simp [σ, hx', hy']
    rw [hσp]
    exact hcancel x y t x' y' hx' hy'
  have hσ_g : ∀ p ∈ P, g (σ p).1 * (g (σ p).2.1)⁻¹ = g p.1 * (g p.2.1)⁻¹ := by
    intro ⟨x, y, t⟩ hp
    obtain ⟨x', y', hx', hy'⟩ := hP_step (x, y, t) hp
    have hσp : σ (x, y, t) = (x', y', Γ.inv t) := by simp [σ, hx', hy']
    rw [hσp]
    dsimp only
    rw [hg x t x' hx', hg y t y' hy']
    group
  -- 1. Diagonal sum vanishes: `∑ x, u x * v x * w_c(x, x) = 0`.
  let Pdiag : Finset (V × V × T) := P.filter fun p => p.1 = p.2.1
  have hPdiag0 : ∑ p ∈ Pdiag, u p.1 * v p.2.1 * c p.2.2 = 0 := by
    refine sum_eq_zero_of_neg_involution h2K Pdiag σ (fun p => u p.1 * v p.2.1 * c p.2.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hpeq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hσ_mem p hpP, (hσ_diag p hpP).mpr hpeq⟩
    · intro p hp
      exact hσ_inv p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact hσ_neg_coeff p (Finset.mem_filter.mp hp).1
  have hdiag_sum0 : ∑ x : V, u x * v x * Γ.weightedInter Γ c x x = 0 := by
    have heq : ∑ p ∈ Pdiag, u p.1 * v p.2.1 * c p.2.2 =
        ∑ x : V, u x * v x * Γ.weightedInter Γ c x x := by
      have hrew : ∑ p ∈ Pdiag, u p.1 * v p.2.1 * c p.2.2 =
          ∑ x : V, ∑ y : V, ∑ t : T,
            if t ∈ Γ.outLabels x ∩ Γ.outLabels y ∧ x = y then u x * v y * c t else 0 := by
        simp only [Pdiag, P, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : t ∈ Γ.outLabels x ∩ Γ.outLabels y <;> by_cases h2 : x = y <;> simp [h1, h2]
      rw [hrew]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [and_true, Finset.inter_self, LabelledGraph.weightedInter, Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t; simp
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    exact heq.symm.trans hPdiag0
  have hpart1 : -∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam) =
      lam * ∑ x : V, u x * v x := by
    have hsplit : ∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam) =
        (∑ x : V, u x * v x * Γ.weightedInter Γ c x x) - lam * ∑ x : V, u x * v x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hdiag_sum0]
    ring
  -- 2. Off-diagonal sum vanishes: `lam * ((∑ u) * (∑ v) - ∑ u * v) = 0`.
  let Poff : Finset (V × V × T) := P.filter fun p => p.1 ≠ p.2.1
  have hPoff0 : ∑ p ∈ Poff, u p.1 * v p.2.1 * c p.2.2 = 0 := by
    refine sum_eq_zero_of_neg_involution h2K Poff σ (fun p => u p.1 * v p.2.1 * c p.2.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hpne⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hσ_mem p hpP, mt (hσ_diag p hpP).mp hpne⟩
    · intro p hp
      exact hσ_inv p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact hσ_neg_coeff p (Finset.mem_filter.mp hp).1
  have hpart2 : lam * ((∑ x : V, u x) * (∑ y : V, v y) - ∑ x : V, u x * v x) = 0 := by
    have heq : ∑ p ∈ Poff, u p.1 * v p.2.1 * c p.2.2 =
        lam * ((∑ x : V, u x) * (∑ y : V, v y) - ∑ x : V, u x * v x) := by
      have hrew : ∑ p ∈ Poff, u p.1 * v p.2.1 * c p.2.2 =
          ∑ x : V, ∑ y : V, if x ≠ y then u x * v y * lam else 0 := by
        simp only [Poff, P, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x = y
        · subst hxy; simp
        · have hne : x ≠ y := hxy
          simp only [hne, ↓reduceIte, ne_eq, not_false_eq_true]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun t : T => t ∈ Γ.outLabels x ∩ Γ.outLabels y) =
              Γ.outLabels x ∩ Γ.outLabels y := by ext t; simp
          rw [hfilt, ← Finset.mul_sum]
          change u x * v y * Γ.weightedInter Γ c x y = u x * v y * lam
          rw [hoff x y hne]
      rw [hrew]
      have hpair : (∑ x : V, ∑ y : V, if x ≠ y then u x * v y * lam else 0) =
          (∑ x : V, ∑ y : V, u x * v y * lam) - ∑ x : V, u x * v x * lam := by
        have hstep : ∀ x : V, (∑ y : V, if x ≠ y then u x * v y * lam else 0) =
            (∑ y : V, u x * v y * lam) - u x * v x * lam := by
          intro x
          have hadd := Finset.add_sum_erase (s := (Finset.univ : Finset V))
            (f := fun y => u x * v y * lam) (Finset.mem_univ x)
          have hfilt : (∑ y : V, if x ≠ y then u x * v y * lam else 0) =
              ∑ y ∈ (Finset.univ : Finset V).erase x, u x * v y * lam := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext y; simp [ne_comm]
          rw [hfilt]
          linear_combination hadd
        simp_rw [hstep, Finset.sum_sub_distrib]
      rw [hpair, Finset.sum_mul_sum]
      have h1 : (∑ x : V, ∑ y : V, u x * v y * lam) =
          lam * ∑ x : V, ∑ y : V, u x * v y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have h2 : (∑ x : V, u x * v x * lam) = lam * ∑ x : V, u x * v x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h2, ← mul_sub]
    exact heq.symm.trans hPoff0
  -- 3. Group-ring equation: `lam • (α * β) = single 1 c_diag`.
  have hPalg0 : ∑ p ∈ P,
      MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (u p.1 * v p.2.1 * c p.2.2) = 0 := by
    refine sum_eq_zero_of_neg_involution h2M P σ
      (fun p => MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (u p.1 * v p.2.1 * c p.2.2))
      hσ_mem hσ_inv ?_
    intro p hp
    rw [hσ_g p hp, hσ_neg_coeff p hp, MonoidAlgebra.single_neg]
  have hpart3 : lam • ((∑ x : V, MonoidAlgebra.single (g x) (u x)) *
      (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (v y))) =
      MonoidAlgebra.single 1 (-∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam)) := by
    have hexpand : ∑ p ∈ P,
        MonoidAlgebra.single (g p.1 * (g p.2.1)⁻¹) (u p.1 * v p.2.1 * c p.2.2) =
        ∑ x : V, ∑ y : V,
          MonoidAlgebra.single (g x * (g y)⁻¹) (u x * v y * Γ.weightedInter Γ c x y) := by
      simp only [P, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun t : T => t ∈ Γ.outLabels x ∩ Γ.outLabels y) =
          Γ.outLabels x ∩ Γ.outLabels y := by ext t; simp
      rw [hfilt, ← single_sum_eq]
      simp [LabelledGraph.weightedInter, Finset.mul_sum]
    have hsplit_xy : ∑ x : V, ∑ y : V,
        MonoidAlgebra.single (g x * (g y)⁻¹) (u x * v y * Γ.weightedInter Γ c x y) =
        lam • ((∑ x : V, MonoidAlgebra.single (g x) (u x)) *
          (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (v y))) +
        MonoidAlgebra.single 1 (∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam)) := by
      have hmul : lam • ((∑ x : V, MonoidAlgebra.single (g x) (u x)) *
          (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (v y))) =
          ∑ x : V, ∑ y : V, MonoidAlgebra.single (g x * (g y)⁻¹) (u x * v y * lam) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single]
        congr 1; ring
      have hdiag : MonoidAlgebra.single 1
          (∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam)) =
          ∑ x : V, ∑ y : V,
            MonoidAlgebra.single (g x * (g y)⁻¹)
              (u x * v y * (Γ.weightedInter Γ c x y - lam)) := by
        rw [single_sum_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx
          rw [hoff x y (Ne.symm hyx), sub_self, mul_zero, MonoidAlgebra.single_zero]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [hmul, hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← MonoidAlgebra.single_add]
      congr 1; ring
    have h0 : lam • ((∑ x : V, MonoidAlgebra.single (g x) (u x)) *
        (∑ y : V, MonoidAlgebra.single (g y)⁻¹ (v y))) +
        MonoidAlgebra.single 1 (∑ x : V, u x * v x * (Γ.weightedInter Γ c x x - lam)) = 0 :=
      hsplit_xy.symm.trans (hexpand.symm.trans hPalg0)
    rw [MonoidAlgebra.single_neg]
    exact eq_neg_of_add_eq_zero_left h0
  exact ⟨hpart1, hpart2, hpart3⟩

end HypUnit.Proved
