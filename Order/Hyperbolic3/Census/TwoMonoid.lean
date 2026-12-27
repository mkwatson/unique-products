/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Data.Finset.Prod

/-!
# Two-Monoid and Endomorphism Non-`UniqueProds` Criteria

This module establishes two general group-theoretic criteria forcing `¬ UniqueProds G`:

* `Classify.Proof.not_uniqueProds_of_twoMonoid`: if `u ≠ 1` and `s ≠ 1` satisfy two oppositely
  weighted positive cyclic relations `∏ (u ^ pᵢ * s) = 1` (`pᵢ ≥ 1`) and `∏ (u⁻¹ ^ qⱼ * s) = 1`
  (`qⱼ ≥ 1`), then `G` fails `UniqueProds`.
* `Classify.Proof.not_uniqueProds_of_endomorphism`: if `τ : G →* G` is any group endomorphism
  with `τ u = u⁻¹` and `τ s = s`, then a single positive cyclic relation `∏ (u ^ pᵢ * s) = 1`
  (`pᵢ ≥ 1`) with `u ≠ 1` and `s ≠ 1` forces `¬ UniqueProds G`.
-/

@[expose] public section

namespace Classify.Proof

open Finset

section TwoMonoid

variable {G : Type*} [Group G]

private lemma prod_take_succ_mul {α : Type*} [Monoid α] (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.take i).prod * l[i] = (l.take (i + 1)).prod := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.prod_append,
    List.prod_singleton]

private lemma prod_drop_eq_mul {α : Type*} [Monoid α] (l : List α) {i : ℕ} (hi : i < l.length) :
    l[i] * (l.drop (i + 1)).prod = (l.drop i).prod := by
  rw [← List.cons_getElem_drop_succ (h := hi), List.prod_cons]

/-- **Two-Monoid Non-UP Theorem.** If `u, s ∈ G` are nontrivial and satisfy a positive cyclic
relation `∏ (u ^ pᵢ * s) = 1` (`pᵢ ≥ 1`) and a negative cyclic relation `∏ (u⁻¹ ^ qⱼ * s) = 1`
(`qⱼ ≥ 1`), then `G` fails `UniqueProds`. -/
theorem not_uniqueProds_of_twoMonoid {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    ¬ UniqueProds G := by
  classical
  have hm : 0 < ps.length := List.length_pos_of_ne_nil hps_ne
  have hk : 0 < qs.length := List.length_pos_of_ne_nil hqs_ne
  let m := ps.length
  let k := qs.length
  let Lpos : List G := ps.map fun p ↦ u ^ p * s
  let Lneg : List G := qs.map fun q ↦ u⁻¹ ^ q * s
  have hLpos_len : Lpos.length = m := List.length_map _
  have hLneg_len : Lneg.length = k := List.length_map _
  let x : Fin m → G := fun i ↦ (Lpos.take i.1).prod
  let y : Fin k → G := fun j ↦ (Lneg.drop j.1).prod
  let nextM : Fin m → Fin m := fun i ↦
    if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩ else ⟨0, hm⟩
  let prevM : Fin m → Fin m := fun i ↦
    if h : i.1 = 0 then ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ else ⟨i.1 - 1, by omega⟩
  let nextK : Fin k → Fin k := fun j ↦
    if h : j.1 + 1 < k then ⟨j.1 + 1, h⟩ else ⟨0, hk⟩
  let prevK : Fin k → Fin k := fun j ↦
    if h : j.1 = 0 then ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else ⟨j.1 - 1, by omega⟩
  have hx_step : ∀ i : Fin m, x i * (u ^ ps[i.1] * s) = x (nextM i) := by
    intro i
    have hi : i.1 < Lpos.length := by simp [hLpos_len]
    have hget : Lpos[i.1]'hi = u ^ ps[i.1] * s := by simp [Lpos]
    have h1 : x i * (u ^ ps[i.1] * s) = (Lpos.take (i.1 + 1)).prod := by
      rw [← hget]
      exact prod_take_succ_mul Lpos hi
    rw [h1]
    dsimp [x, nextM]
    split_ifs with h
    · rfl
    · have heq : i.1 + 1 = Lpos.length := by omega
      rw [heq, List.take_length, hpos, List.take_zero, List.prod_nil]
  have hx_prev : ∀ i : Fin m, x (prevM i) * (u ^ ps[(prevM i).1] * s) = x i := by
    intro i
    rw [hx_step (prevM i)]
    congr 1
    ext
    by_cases h0 : i.1 = 0
    · simp only [nextM, prevM, h0, ↓reduceDIte]
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp [hnot]
    · simp only [nextM, prevM, h0, ↓reduceDIte]
      have hlt : i.1 - 1 + 1 < m := by omega
      simp [hlt]
      omega
  have hy_step : ∀ j : Fin k, u ^ qs[j.1] * y j = s * y (nextK j) := by
    intro j
    have hj : j.1 < Lneg.length := by simp [hLneg_len]
    have hget : Lneg[j.1]'hj = u⁻¹ ^ qs[j.1] * s := by simp [Lneg]
    have h1 : (u⁻¹ ^ qs[j.1] * s) * (Lneg.drop (j.1 + 1)).prod = y j := by
      rw [← hget]
      exact prod_drop_eq_mul Lneg hj
    have hdrop : (Lneg.drop (j.1 + 1)).prod = y (nextK j) := by
      dsimp [y, nextK]
      split_ifs with h
      · rfl
      · have heq : j.1 + 1 = Lneg.length := by omega
        rw [heq, List.drop_length, List.prod_nil, List.drop_zero, hneg]
    rw [← h1, hdrop, ← mul_assoc, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hy_prev : ∀ j : Fin k, u ^ qs[(prevK j).1] * y (prevK j) = s * y j := by
    intro j
    rw [hy_step (prevK j)]
    congr 2
    ext
    by_cases h0 : j.1 = 0
    · simp only [nextK, prevK, h0, ↓reduceDIte]
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp [hnot]
    · simp only [nextK, prevK, h0, ↓reduceDIte]
      have hlt : j.1 - 1 + 1 < k := by omega
      simp [hlt]
      omega
  let A : Finset G :=
    Finset.univ.biUnion fun i : Fin m ↦
      (Finset.range (ps[i.1] + 1)).image fun r ↦ x i * u ^ r
  let B : Finset G :=
    Finset.univ.biUnion fun j : Fin k ↦
      (Finset.range (qs[j.1] + 1)).image fun t ↦ u ^ t * y j
  have hmemA : ∀ (i : Fin m) {r : ℕ}, r ≤ ps[i.1] → x i * u ^ r ∈ A := fun i r hr ↦
    mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩⟩
  have hmemB : ∀ (j : Fin k) {t : ℕ}, t ≤ qs[j.1] → u ^ t * y j ∈ B := fun j t ht ↦
    mem_biUnion.mpr ⟨j, mem_univ j, mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩⟩
  have hAne : A.Nonempty := ⟨x ⟨0, hm⟩ * u ^ 0, hmemA ⟨0, hm⟩ (Nat.zero_le _)⟩
  have hBne : B.Nonempty := ⟨u ^ 0 * y ⟨0, hk⟩, hmemB ⟨0, hk⟩ (Nat.zero_le _)⟩
  intro hUP
  obtain ⟨a, ha, b, hb, hunique⟩ := hUP.uniqueMul_of_nonempty hAne hBne
  obtain ⟨i, -, ha'⟩ := mem_biUnion.mp ha
  obtain ⟨r, hr, rfl⟩ := mem_image.mp ha'
  obtain ⟨j, -, hb'⟩ := mem_biUnion.mp hb
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hb'
  have hr_le : r ≤ ps[i.1] := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have ht_le : t ≤ qs[j.1] := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hpi : 1 ≤ ps[i.1] := hps ps[i.1] (List.getElem_mem i.2)
  have hqj : 1 ≤ qs[j.1] := hqs qs[j.1] (List.getElem_mem j.2)
  have contra (a' b' : G) (ha' : a' ∈ A) (hb' : b' ∈ B)
      (hprod : a' * b' = (x i * u ^ r) * (u ^ t * y j)) (hne : a' ≠ x i * u ^ r) : False :=
    hne (hunique ha' hb' hprod).1
  by_cases hr0 : r = 0
  · subst hr0
    by_cases ht0 : t = 0
    · subst ht0
      let i' := prevM i
      let j' := prevK j
      refine contra (x i' * u ^ ps[i'.1]) (u ^ qs[j'.1] * y j')
        (hmemA i' le_rfl) (hmemB j' le_rfl) ?_ ?_
      · rw [pow_zero, mul_one, one_mul, hy_prev j, ← mul_assoc, mul_assoc (x i'), hx_prev i]
      · intro heq
        have h1 : x i' * u ^ ps[i'.1] * s = x i' * u ^ ps[i'.1] := by
          rw [mul_assoc, hx_prev i]
          simpa using heq.symm
        exact hs (mul_left_cancel (h1.trans (mul_one _).symm))
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      refine contra (x i * u ^ 1) (u ^ (t - 1) * y j)
        (hmemA i hpi) (hmemB j (by omega)) ?_ ?_
      · rw [pow_zero, mul_one, mul_assoc, ← mul_assoc (u ^ 1), ← pow_add,
          show 1 + (t - 1) = t by omega]
      · intro heq
        have : u ^ 1 = u ^ 0 := mul_left_cancel heq
        exact hu (by simpa using this)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases htq : t < qs[j.1]
    · refine contra (x i * u ^ (r - 1)) (u ^ (t + 1) * y j)
        (hmemA i (by omega)) (hmemB j (by omega)) ?_ ?_
      · rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (r - 1)), ← mul_assoc (u ^ r),
          ← pow_add, ← pow_add, show r - 1 + (t + 1) = r + t by omega]
      · intro heq
        have h1 : u ^ (r - 1) = u ^ r := mul_left_cancel heq
        have h2 : u ^ (r - 1) * 1 = u ^ (r - 1) * u := by
          rw [mul_one, ← pow_succ, show r - 1 + 1 = r by omega]
          exact h1
        exact hu (mul_left_cancel h2).symm
    · have ht_eq : t = qs[j.1] := by omega
      by_cases hrp : r < ps[i.1]
      · refine contra (x i * u ^ (r + 1)) (u ^ (t - 1) * y j)
          (hmemA i (by omega)) (hmemB j (by omega)) ?_ ?_
        · rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (r + 1)), ← mul_assoc (u ^ r),
            ← pow_add, ← pow_add, show r + 1 + (t - 1) = r + t by omega]
        · intro heq
          have h1 : u ^ (r + 1) = u ^ r := mul_left_cancel heq
          have h2 : u ^ r * u = u ^ r * 1 := by simpa [pow_succ] using h1
          exact hu (mul_left_cancel h2)
      · have hr_eq : r = ps[i.1] := by omega
        refine contra (x (nextM i) * u ^ 0) (u ^ 0 * y (nextK j))
          (hmemA (nextM i) (Nat.zero_le _)) (hmemB (nextK j) (Nat.zero_le _)) ?_ ?_
        · rw [hr_eq, ht_eq, pow_zero, mul_one, one_mul, hy_step j, ← mul_assoc, mul_assoc (x i),
            hx_step i]
        · intro heq
          rw [hr_eq] at heq
          have h1 : x i * u ^ ps[i.1] * s = x i * u ^ ps[i.1] := by
            rw [mul_assoc, hx_step i]
            simpa using heq
          exact hs (mul_left_cancel (h1.trans (mul_one _).symm))

/-- **Endomorphism Inversion Non-UP Criterion.** Any group endomorphism `τ : G →* G` inverting
`u ≠ 1` and fixing `s ≠ 1` turns a single positive cyclic relation `∏ (u ^ pᵢ * s) = 1` (`pᵢ ≥ 1`)
into a two-monoid obstruction to `UniqueProds G`. -/
theorem not_uniqueProds_of_endomorphism
    (τ : G →* G) {u s : G} (hu : u ≠ 1) (hs : s ≠ 1)
    (hτu : τ u = u⁻¹) (hτs : τ s = s)
    (ps : List ℕ) (hps_ne : ps ≠ []) (hps : ∀ p ∈ ps, 1 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1) :
    ¬ UniqueProds G := by
  have hneg : (ps.map fun p ↦ u⁻¹ ^ p * s).prod = 1 := by
    have h1 := congrArg τ hpos
    rw [map_one, map_list_prod, List.map_map] at h1
    have h2 : (τ ∘ fun p ↦ u ^ p * s) = fun p ↦ u⁻¹ ^ p * s := by
      funext p
      simp [map_mul, map_pow, hτu, hτs]
    rwa [h2] at h1
  exact not_uniqueProds_of_twoMonoid hu hs ps ps hps_ne hps_ne hps hps hpos hneg

end TwoMonoid

end Classify.Proof
end
