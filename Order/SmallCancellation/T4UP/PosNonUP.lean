/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.T4UP.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Non-Unique Products and Abelianization of `PosT4Group m`

This module proves:
1. A self-contained two-component graph criterion `bipartite_graph_not_uniqueProds_aux` and its
   two-monoid specialization `twoMonoid_not_uniqueProds`, reusable for both `PosT4Group m` and
   `CommT4Group m`.
2. Exact abelianization of `PosT4Group m` for all `m ≥ 1` (`ℤ/m × ℤ/(m(m+2))` for odd `m`,
   `ℤ/(m/2) × ℤ/(2m(m+2))` for even `m`), cardinality `m²(m+2)`, pairwise non-isomorphism, and
   unconditional failure of `UniqueProds`, `Collision.Diffuse`, and `Collision.IsLeftOrderable`.
-/

public section

namespace T4UP.Proof

open Classify Finset

/-! ### Part 1: Self-contained two-component graph and two-monoid non-UP criteria -/

/-- Two-component graph criterion for failure of `UniqueProds`, `Collision.Diffuse`, and
`Collision.IsLeftOrderable`. -/
theorem bipartite_graph_not_uniqueProds_aux {G : Type*} [Group G]
    {VA VB : Type*} [Finite VA] [Finite VB] [Nonempty VA] [Nonempty VB]
    (φA : VA → G) (φB : VB → G)
    (hstep : ∀ (x : VA) (y : VB), ∃ (x' : VA) (y' : VB),
      (φA x)⁻¹ * φA x' = (φB y)⁻¹ * φB y' ∧ (φA x)⁻¹ * φA x' ≠ 1) :
    ¬ UniqueProds G ∧ ¬ Collision.Diffuse G ∧ ¬ Collision.IsLeftOrderable G := by
  classical
  have : Fintype VA := Fintype.ofFinite VA
  have : Fintype VB := Fintype.ofFinite VB
  have hnotUP : ¬ UniqueProds G := by
    intro hUP
    let A : Finset G := Finset.univ.image φA
    let B : Finset G := Finset.univ.image (fun y ↦ (φB y)⁻¹)
    obtain ⟨x₀⟩ := ‹Nonempty VA›
    obtain ⟨y₀⟩ := ‹Nonempty VB›
    have hAne : A.Nonempty := ⟨φA x₀, mem_image.mpr ⟨x₀, mem_univ x₀, rfl⟩⟩
    have hBne : B.Nonempty := ⟨(φB y₀)⁻¹, mem_image.mpr ⟨y₀, mem_univ y₀, rfl⟩⟩
    obtain ⟨a, ha, b, hb, hunique⟩ := hUP.uniqueMul_of_nonempty hAne hBne
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    obtain ⟨y, -, rfl⟩ := mem_image.mp hb
    obtain ⟨x', y', heq, hne⟩ := hstep x y
    have ha' : φA x' ∈ A := mem_image.mpr ⟨x', mem_univ x', rfl⟩
    have hb' : (φB y')⁻¹ ∈ B := mem_image.mpr ⟨y', mem_univ y', rfl⟩
    have hprod : φA x' * (φB y')⁻¹ = φA x * (φB y)⁻¹ := by
      have h1 := congrArg (fun g ↦ φA x * g * (φB y')⁻¹) heq
      simpa [mul_assoc] using h1
    have hx' : φA x' = φA x := (hunique ha' hb' hprod).1
    exact hne (by rw [hx', inv_mul_cancel])
  have hnotDiff : ¬ Collision.Diffuse G :=
    fun hD ↦ hnotUP (@Collision.Diffuse.toUniqueProds G _ hD)
  have hnotLO : ¬ Collision.IsLeftOrderable G := fun hLO ↦ hnotDiff hLO.diffuse
  exact ⟨hnotUP, hnotDiff, hnotLO⟩

/-- Boolean edge-type pattern for a cyclic product `∏ (x^{eᵢ} * y)`: `true` for `x`, `false` for
`y`. -/
@[expose] def monoidPattern (es : List ℕ) : List Bool :=
  es.flatMap fun e ↦ List.replicate e true ++ [false]

/-- Group word `∏ (x^{eᵢ} * y)` obtained by mapping `monoidPattern es`. -/
@[expose] def cycleWord {G : Type*} (x y : G) (es : List ℕ) : List G :=
  (monoidPattern es).map fun b ↦ if b then x else y

private lemma monoidPattern_ne_nil {es : List ℕ} (hne : es ≠ []) :
    monoidPattern es ≠ [] := by
  cases es with
  | nil => contradiction
  | cons e rest => simp [monoidPattern]

private lemma monoidPattern_head_true {es : List ℕ} (hne : es ≠ [])
    (hpos : ∀ e ∈ es, 1 ≤ e) :
    (monoidPattern es)[0]'(List.length_pos_of_ne_nil (monoidPattern_ne_nil hne)) = true := by
  cases es with
  | nil => contradiction
  | cons e rest =>
    have he : 1 ≤ e := hpos e (by simp)
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
    simp [monoidPattern, List.replicate_succ]

private lemma monoidPattern_no_adj_false {es : List ℕ} (hpos : ∀ e ∈ es, 1 ≤ e) :
    ∀ (i : ℕ) (hi : i + 1 < (monoidPattern es).length),
      ¬ ((monoidPattern es)[i]'(by omega) = false ∧ (monoidPattern es)[i + 1]'hi = false) := by
  induction es with
  | nil =>
    intro i hi
    simp [monoidPattern] at hi
  | cons e rest ih =>
    have he : 1 ≤ e := hpos e (by simp)
    have hrest : ∀ e' ∈ rest, 1 ≤ e' := fun e' he' ↦ hpos e' (by simp [he'])
    have hblk_len : (List.replicate e true ++ [false]).length = e + 1 := by simp
    intro i hi hboth
    have heq : monoidPattern (e :: rest) =
        (List.replicate e true ++ [false]) ++ monoidPattern rest := by
      simp [monoidPattern]
    simp only [heq] at hi hboth
    by_cases h1 : i < e
    · have hget : ((List.replicate e true ++ [false]) ++ monoidPattern rest)[i]'(by omega) =
          true := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      rw [hget] at hboth
      exact Bool.noConfusion hboth.1
    · by_cases h2 : i = e
      · have hlen_rest : 0 < (monoidPattern rest).length := by
          simp only [List.length_append, hblk_len] at hi
          omega
        have hrest_ne : rest ≠ [] := by
          intro hr
          subst hr
          simp [monoidPattern] at hlen_rest
        have hget : ((List.replicate e true ++ [false]) ++ monoidPattern rest)[i + 1]'hi =
            (monoidPattern rest)[0]'hlen_rest := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [h2]
        rw [hget, monoidPattern_head_true hrest_ne hrest] at hboth
        exact Bool.noConfusion hboth.2
      · have hgt : e + 1 ≤ i := by omega
        have hi' : (i - (e + 1)) + 1 < (monoidPattern rest).length := by
          simp only [List.length_append, hblk_len] at hi
          omega
        have hget1 : ((List.replicate e true ++ [false]) ++ monoidPattern rest)[i]'(by omega) =
            (monoidPattern rest)[i - (e + 1)]'(by omega) := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [hblk_len]
        have hget2 : ((List.replicate e true ++ [false]) ++ monoidPattern rest)[i + 1]'hi =
            (monoidPattern rest)[(i - (e + 1)) + 1]'hi' := by
          rw [List.getElem_append_right (by simp; omega)]
          have hsub : i + 1 - (e + 1) = i - (e + 1) + 1 := by omega
          simp [hblk_len, hsub]
        rw [hget1, hget2] at hboth
        exact ih hrest (i - (e + 1)) hi' hboth

private lemma monoidPattern_no_cyclic_false {es : List ℕ} (hne : es ≠ [])
    (hpos : ∀ e ∈ es, 1 ≤ e) (i : ℕ) (hi : i < (monoidPattern es).length) :
    ¬ ((monoidPattern es)[(i + (monoidPattern es).length - 1) % (monoidPattern es).length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = false ∧
      (monoidPattern es)[i]'hi = false) := by
  by_cases hi0 : i = 0
  · subst hi0
    intro hboth
    have h0 := monoidPattern_head_true hne hpos
    rw [h0] at hboth
    exact Bool.noConfusion hboth.2
  · have hmod : (i + (monoidPattern es).length - 1) % (monoidPattern es).length = i - 1 := by
      have h1 : i + (monoidPattern es).length - 1 = (i - 1) + (monoidPattern es).length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hidx : (i - 1) + 1 = i := by omega
    intro hboth
    have h1 := monoidPattern_no_adj_false hpos (i - 1) (by omega)
    apply h1
    refine ⟨?_, ?_⟩
    · simpa [hmod] using hboth.1
    · simpa [hidx] using hboth.2

private lemma take_prod_forward {G : Type*} [Group G] (W : List G) (hW : W.prod = 1)
    (i : ℕ) (hi : i < W.length) :
    ((W.take i).prod)⁻¹ * (W.take ((i + 1) % W.length)).prod = W[i]'hi := by
  by_cases hlt : i + 1 < W.length
  · rw [Nat.mod_eq_of_lt hlt, List.take_succ_eq_append_getElem hi, List.prod_append,
      List.prod_singleton, inv_mul_cancel_left]
  · have heq : i + 1 = W.length := by omega
    rw [heq, Nat.mod_self, List.take_zero, List.prod_nil, ← hW]
    have hfull : W = W.take i ++ [W[i]'hi] := by
      have h1 := List.take_succ_eq_append_getElem hi
      rw [heq, List.take_length] at h1
      exact h1
    conv_lhs => rhs; rw [hfull]
    rw [List.prod_append, List.prod_singleton, inv_mul_cancel_left]

private lemma take_prod_backward {G : Type*} [Group G] (W : List G) (hW : W.prod = 1)
    (i : ℕ) (hi : i < W.length) :
    ((W.take i).prod)⁻¹ * (W.take ((i + W.length - 1) % W.length)).prod =
      (W[(i + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))⁻¹ := by
  let j := (i + W.length - 1) % W.length
  have hj : j < W.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  have hj_next : (j + 1) % W.length = i := by
    by_cases hi0 : i = 0
    · subst hi0
      have hj' : j = W.length - 1 := by
        dsimp [j]
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hj', Nat.sub_add_cancel hi, Nat.mod_self]
    · have hj' : j = i - 1 := by
        dsimp [j]
        have h1 : i + W.length - 1 = (i - 1) + W.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hj', Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have hfwd := take_prod_forward W hW j hj
  rw [hj_next] at hfwd
  have hinv := congrArg Inv.inv hfwd
  simpa [mul_inv_rev] using hinv

/-- If nontrivial elements `u, s` in a group `G` satisfy a positive cyclic relation
`∏ (u^{pᵢ} * s) = 1` and a negative cyclic relation `∏ (u^{-qⱼ} * s) = 1`
with all `pᵢ, qⱼ ≥ 1`, then `G` fails `UniqueProds`, `Collision.Diffuse`, and
`Collision.IsLeftOrderable`. -/
theorem twoMonoid_not_uniqueProds {G : Type*} [Group G] (u s : G)
    (hu : u ≠ 1) (hs : s ≠ 1) (ps qs : List ℕ)
    (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps_pos : ∀ p ∈ ps, 1 ≤ p) (hqs_pos : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (cycleWord u s ps).prod = 1)
    (hneg : (cycleWord u⁻¹ s qs).prod = 1) :
    ¬ UniqueProds G ∧ ¬ Collision.Diffuse G ∧ ¬ Collision.IsLeftOrderable G := by
  let patA := monoidPattern ps
  let patB := monoidPattern qs
  let WA := cycleWord u s ps
  let WB := cycleWord u⁻¹ s qs
  have hLA : 0 < WA.length := by
    dsimp [WA, cycleWord]
    rw [List.length_map]
    exact List.length_pos_of_ne_nil (monoidPattern_ne_nil hps_ne)
  have hLB : 0 < WB.length := by
    dsimp [WB, cycleWord]
    rw [List.length_map]
    exact List.length_pos_of_ne_nil (monoidPattern_ne_nil hqs_ne)
  have : Nonempty (Fin WA.length) := ⟨⟨0, hLA⟩⟩
  have : Nonempty (Fin WB.length) := ⟨⟨0, hLB⟩⟩
  let φA : Fin WA.length → G := fun i ↦ (WA.take i.1).prod
  let φB : Fin WB.length → G := fun j ↦ (WB.take j.1).prod
  apply bipartite_graph_not_uniqueProds_aux φA φB
  intro x y
  have hx_pat : x.1 < patA.length := by simpa [WA, cycleWord, patA] using x.2
  have hy_pat : y.1 < patB.length := by simpa [WB, cycleWord, patB] using y.2
  have hlenA : WA.length = patA.length := by simp [WA, cycleWord, patA]
  have hlenB : WB.length = patB.length := by simp [WB, cycleWord, patB]
  let x_next : Fin WA.length := ⟨(x.1 + 1) % WA.length, Nat.mod_lt _ hLA⟩
  let x_prev : Fin WA.length := ⟨(x.1 + WA.length - 1) % WA.length, Nat.mod_lt _ hLA⟩
  let y_next : Fin WB.length := ⟨(y.1 + 1) % WB.length, Nat.mod_lt _ hLB⟩
  let y_prev : Fin WB.length := ⟨(y.1 + WB.length - 1) % WB.length, Nat.mod_lt _ hLB⟩
  have hA_fwd : (φA x)⁻¹ * φA x_next = if patA[x.1]'hx_pat then u else s := by
    simpa [φA, x_next, WA, cycleWord, patA] using take_prod_forward WA hpos x.1 x.2
  have hA_bwd : (φA x)⁻¹ * φA x_prev =
      (if patA[(x.1 + patA.length - 1) % patA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hx_pat))
        then u else s)⁻¹ := by
    have h1 := take_prod_backward WA hpos x.1 x.2
    simpa [φA, x_prev, WA, cycleWord, patA, hlenA] using h1
  have hB_fwd : (φB y)⁻¹ * φB y_next = if patB[y.1]'hy_pat then u⁻¹ else s := by
    simpa [φB, y_next, WB, cycleWord, patB] using take_prod_forward WB hneg y.1 y.2
  have hB_bwd : (φB y)⁻¹ * φB y_prev =
      (if patB[(y.1 + patB.length - 1) % patB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hy_pat))
        then u⁻¹ else s)⁻¹ := by
    have h1 := take_prod_backward WB hneg y.1 y.2
    simpa [φB, y_prev, WB, cycleWord, patB, hlenB] using h1
  have hA_no := monoidPattern_no_cyclic_false hps_ne hps_pos x.1 hx_pat
  have hB_no := monoidPattern_no_cyclic_false hqs_ne hqs_pos y.1 hy_pat
  have hu_inv : u⁻¹ ≠ 1 := inv_ne_one.mpr hu
  have hs_inv : s⁻¹ ≠ 1 := inv_ne_one.mpr hs
  cases hAp : patA[(x.1 + patA.length - 1) % patA.length]'(
      Nat.mod_lt _ (Nat.zero_lt_of_lt hx_pat)) <;>
    cases hAc : patA[x.1]'hx_pat <;>
    cases hBp : patB[(y.1 + patB.length - 1) % patB.length]'(
      Nat.mod_lt _ (Nat.zero_lt_of_lt hy_pat)) <;>
    cases hBc : patB[y.1]'hy_pat
  all_goals
    simp only [patA, patB] at hAp hAc hBp hBc hA_fwd hA_bwd hB_fwd hB_bwd
  all_goals
    simp only [hAp, hAc, hBp, hBc, Bool.false_eq_true, ↓reduceIte, inv_inv]
      at hA_fwd hA_bwd hB_fwd hB_bwd hA_no hB_no
  · exact (hA_no ⟨trivial, trivial⟩).elim
  · exact (hA_no ⟨trivial, trivial⟩).elim
  · exact (hA_no ⟨trivial, trivial⟩).elim
  · exact (hA_no ⟨trivial, trivial⟩).elim
  · exact (hB_no ⟨trivial, trivial⟩).elim
  · exact ⟨x_prev, y_prev, by rw [hA_bwd, hB_bwd], by rw [hA_bwd]; exact hs_inv⟩
  · exact ⟨x_next, y_prev, by rw [hA_fwd, hB_bwd], by rw [hA_fwd]; exact hu⟩
  · exact ⟨x_next, y_prev, by rw [hA_fwd, hB_bwd], by rw [hA_fwd]; exact hu⟩
  · exact (hB_no ⟨trivial, trivial⟩).elim
  · exact ⟨x_prev, y_next, by rw [hA_bwd, hB_fwd], by rw [hA_bwd]; exact hu_inv⟩
  · exact ⟨x_next, y_next, by rw [hA_fwd, hB_fwd], by rw [hA_fwd]; exact hs⟩
  · exact ⟨x_prev, y_next, by rw [hA_bwd, hB_fwd], by rw [hA_bwd]; exact hu_inv⟩
  · exact (hB_no ⟨trivial, trivial⟩).elim
  · exact ⟨x_prev, y_next, by rw [hA_bwd, hB_fwd], by rw [hA_bwd]; exact hu_inv⟩
  · exact ⟨x_next, y_prev, by rw [hA_fwd, hB_bwd], by rw [hA_fwd]; exact hu⟩
  · exact ⟨x_next, y_prev, by rw [hA_fwd, hB_bwd], by rw [hA_fwd]; exact hu⟩

/-! ### Part 2: Basic `FreeGroup` and `PresGroup` evaluation lemmas -/

lemma freeGroup_mk_nil {n : ℕ} : FreeGroup.mk ([] : Word n) = 1 := rfl

lemma freeGroup_mk_append {n : ℕ} (w₁ w₂ : Word n) :
    FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ := rfl

lemma evalWord_nil {n : ℕ} (R : List (Word n)) : evalWord R [] = 1 := by
  simp [evalWord, freeGroup_mk_nil]

lemma evalWord_append {n : ℕ} (R : List (Word n)) (w₁ w₂ : Word n) :
    evalWord R (w₁ ++ w₂) = evalWord R w₁ * evalWord R w₂ := by
  unfold evalWord
  rw [freeGroup_mk_append, map_mul]

lemma evalWord_rel_mem {n : ℕ} {R : List (Word n)} {r : Word n} (hr : r ∈ R) :
    evalWord R r = 1 := by
  unfold evalWord
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

lemma evalWord_repeatWord {n : ℕ} (R : List (Word n)) (w : Word n) (k : ℕ) :
    evalWord R (repeatWord w k) = (evalWord R w) ^ k := by
  induction k with
  | zero => simp [repeatWord, evalWord_nil]
  | succ k ih => rw [repeatWord, evalWord_append, ih, pow_succ']

lemma freeGroup_lift_append {n : ℕ} {A : Type*} [Group A]
    (f : Fin n → A) (w₁ w₂ : Word n) :
    FreeGroup.lift f (FreeGroup.mk (w₁ ++ w₂)) =
      FreeGroup.lift f (FreeGroup.mk w₁) * FreeGroup.lift f (FreeGroup.mk w₂) := by
  rw [freeGroup_mk_append, map_mul]

lemma freeGroup_lift_repeatWord {n : ℕ} {A : Type*} [Group A]
    (f : Fin n → A) (w : Word n) (k : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (repeatWord w k)) = (FreeGroup.lift f (FreeGroup.mk w)) ^ k := by
  induction k with
  | zero => simp [repeatWord, freeGroup_mk_nil]
  | succ k ih => rw [repeatWord, freeGroup_lift_append, ih, pow_succ']

lemma freeGroup_lift_g0 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [g0]) = f 0 := by
  change FreeGroup.lift f (FreeGroup.of (0 : Fin 2)) = f 0
  exact FreeGroup.lift_apply_of

lemma freeGroup_lift_g1 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [g1]) = f 1 := by
  change FreeGroup.lift f (FreeGroup.of (1 : Fin 2)) = f 1
  exact FreeGroup.lift_apply_of

lemma freeGroup_lift_G0 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [G0]) = (f 0)⁻¹ := by
  change FreeGroup.lift f ((FreeGroup.of (0 : Fin 2))⁻¹) = (f 0)⁻¹
  rw [map_inv, FreeGroup.lift_apply_of]

lemma freeGroup_lift_G1 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [G1]) = (f 1)⁻¹ := by
  change FreeGroup.lift f ((FreeGroup.of (1 : Fin 2))⁻¹) = (f 1)⁻¹
  rw [map_inv, FreeGroup.lift_apply_of]

/-! ### Part 3: Abelianization of `PosT4Group m` -/

private lemma freeGroup_lift_posT4Rel1 {A : Type*} [CommGroup A] (f : Fin 2 → A) (m : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (posT4Rel1 m)) =
      (f 0) ^ (m * (m + 1) / 2 + m) * (f 1) ^ (m * (m + 1) / 2) := by
  induction m with
  | zero => simp [posT4Rel1, freeGroup_mk_nil]
  | succ m ih =>
    have hstep : posT4Rel1 (m + 1) =
        posT4Rel1 m ++ (repeatWord [g0, g1] (m + 1) ++ [g0]) := by
      simp [posT4Rel1, List.range_succ]
    have hpair : FreeGroup.lift f (FreeGroup.mk [g0, g1]) = f 0 * f 1 := by
      rw [show ([g0, g1] : Word 2) = [g0] ++ [g1] from rfl, freeGroup_lift_append,
        freeGroup_lift_g0, freeGroup_lift_g1]
    rw [hstep, freeGroup_lift_append, freeGroup_lift_append, ih, freeGroup_lift_repeatWord,
      hpair, freeGroup_lift_g0, mul_pow]
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [htri]
    have h1 : m * (m + 1) / 2 + m + (m + 1) + 1 = m * (m + 1) / 2 + (m + 1) + (m + 1) := by omega
    calc
      (f 0) ^ (m * (m + 1) / 2 + m) * (f 1) ^ (m * (m + 1) / 2) *
          ((f 0) ^ (m + 1) * (f 1) ^ (m + 1) * f 0)
        = ((f 0) ^ (m * (m + 1) / 2 + m) * (f 0) ^ (m + 1) * f 0) *
          ((f 1) ^ (m * (m + 1) / 2) * (f 1) ^ (m + 1)) := by ac_rfl
      _ = (f 0) ^ (m * (m + 1) / 2 + m + (m + 1) + 1) *
          (f 1) ^ (m * (m + 1) / 2 + (m + 1)) := by rw [← pow_add, ← pow_succ, ← pow_add]
      _ = (f 0) ^ (m * (m + 1) / 2 + (m + 1) + (m + 1)) *
          (f 1) ^ (m * (m + 1) / 2 + (m + 1)) := by rw [h1]

private lemma freeGroup_lift_posT4Rel2 {A : Type*} [CommGroup A] (f : Fin 2 → A) (m : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (posT4Rel2 m)) =
      (f 0) ^ (m * (m + 1) / 2) * (f 1) ^ (m * (m + 1) / 2 + m) := by
  induction m with
  | zero => simp [posT4Rel2, freeGroup_mk_nil]
  | succ m ih =>
    have hstep : posT4Rel2 (m + 1) =
        posT4Rel2 m ++ ([g1] ++ repeatWord [g0, g1] (m + 1)) := by
      simp [posT4Rel2, List.range_succ]
    have hpair : FreeGroup.lift f (FreeGroup.mk [g0, g1]) = f 0 * f 1 := by
      rw [show ([g0, g1] : Word 2) = [g0] ++ [g1] from rfl, freeGroup_lift_append,
        freeGroup_lift_g0, freeGroup_lift_g1]
    rw [hstep, freeGroup_lift_append, freeGroup_lift_append, ih, freeGroup_lift_repeatWord,
      hpair, freeGroup_lift_g1, mul_pow]
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [htri]
    have h1 : m * (m + 1) / 2 + m + 1 + (m + 1) = m * (m + 1) / 2 + (m + 1) + (m + 1) := by omega
    calc
      (f 0) ^ (m * (m + 1) / 2) * (f 1) ^ (m * (m + 1) / 2 + m) *
          (f 1 * ((f 0) ^ (m + 1) * (f 1) ^ (m + 1)))
        = ((f 0) ^ (m * (m + 1) / 2) * (f 0) ^ (m + 1)) *
          ((f 1) ^ (m * (m + 1) / 2 + m) * f 1 * (f 1) ^ (m + 1)) := by ac_rfl
      _ = (f 0) ^ (m * (m + 1) / 2 + (m + 1)) *
          (f 1) ^ (m * (m + 1) / 2 + m + 1 + (m + 1)) := by
        rw [← pow_add, ← pow_succ, ← pow_add]
      _ = (f 0) ^ (m * (m + 1) / 2 + (m + 1)) *
          (f 1) ^ (m * (m + 1) / 2 + (m + 1) + (m + 1)) := by rw [h1]

private def posT4ToCommGroup {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (h1 : a ^ (m * (m + 1) / 2 + m) * b ^ (m * (m + 1) / 2) = 1)
    (h2 : a ^ (m * (m + 1) / 2) * b ^ (m * (m + 1) / 2 + m) = 1) :
    PosT4Group m →* A :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then a else b) fun r hr ↦ by
    rcases hr with ⟨w, hw, rfl⟩
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [freeGroup_lift_posT4Rel1]; simpa using h1
    · rw [freeGroup_lift_posT4Rel2]; simpa using h2

private lemma posT4ToCommGroup_of0 {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (h1 : a ^ (m * (m + 1) / 2 + m) * b ^ (m * (m + 1) / 2) = 1)
    (h2 : a ^ (m * (m + 1) / 2) * b ^ (m * (m + 1) / 2 + m) = 1) :
    posT4ToCommGroup m a b h1 h2 (PresentedGroup.of (0 : Fin 2)) = a := by
  simp [posT4ToCommGroup]

private lemma posT4ToCommGroup_of1 {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (h1 : a ^ (m * (m + 1) / 2 + m) * b ^ (m * (m + 1) / 2) = 1)
    (h2 : a ^ (m * (m + 1) / 2) * b ^ (m * (m + 1) / 2 + m) = 1) :
    posT4ToCommGroup m a b h1 h2 (PresentedGroup.of (1 : Fin 2)) = b := by
  simp [posT4ToCommGroup]

private lemma posT4Ab_rel1 (m : ℕ) :
    (Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (0 : Fin 2))) ^
        (m * (m + 1) / 2 + m) *
      (Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (1 : Fin 2))) ^
        (m * (m + 1) / 2) = 1 := by
  let φ : FreeGroup (Fin 2) →* Abelianization (PosT4Group m) :=
    (Abelianization.of).comp (PresentedGroup.mk (relSet (posT4Rels m)))
  have hφ : φ = FreeGroup.lift (fun i : Fin 2 ↦
      Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [φ, PresentedGroup.of]
  have h0 : φ (FreeGroup.mk (posT4Rel1 m)) = 1 := by
    change Abelianization.of (evalWord (posT4Rels m) (posT4Rel1 m)) = 1
    rw [evalWord_rel_mem (by simp [posT4Rels]), map_one]
  rw [hφ, freeGroup_lift_posT4Rel1] at h0
  exact h0

private lemma posT4Ab_rel2 (m : ℕ) :
    (Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (0 : Fin 2))) ^
        (m * (m + 1) / 2) *
      (Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (1 : Fin 2))) ^
        (m * (m + 1) / 2 + m) = 1 := by
  let φ : FreeGroup (Fin 2) →* Abelianization (PosT4Group m) :=
    (Abelianization.of).comp (PresentedGroup.mk (relSet (posT4Rels m)))
  have hφ : φ = FreeGroup.lift (fun i : Fin 2 ↦
      Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [φ, PresentedGroup.of]
  have h0 : φ (FreeGroup.mk (posT4Rel2 m)) = 1 := by
    change Abelianization.of (evalWord (posT4Rels m) (posT4Rel2 m)) = 1
    rw [evalWord_rel_mem (by simp [posT4Rels]), map_one]
  rw [hφ, freeGroup_lift_posT4Rel2] at h0
  exact h0

private lemma posT4Ab_ext {A : Type*} [CommGroup A] {m : ℕ}
    {f g : Abelianization (PosT4Group m) →* A}
    (h0 : f (Abelianization.of (PresentedGroup.of (0 : Fin 2))) =
      g (Abelianization.of (PresentedGroup.of (0 : Fin 2))))
    (h1 : f (Abelianization.of (PresentedGroup.of (1 : Fin 2))) =
      g (Abelianization.of (PresentedGroup.of (1 : Fin 2)))) :
    f = g := by
  apply Abelianization.hom_ext
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact h0
  · exact h1

private def zmodAddHom {A : Type*} [CommGroup A] (a : ℕ) (x : A) (hx : x ^ a = 1) :
    ZMod a →+ Additive A :=
  ZMod.lift a
    ⟨{ toFun := fun z : ℤ ↦ Additive.ofMul (x ^ z)
       map_zero' := by simp
       map_add' := fun z₁ z₂ ↦ by simp [zpow_add] },
     by
       change Additive.ofMul (x ^ (a : ℤ)) = Additive.ofMul (1 : A)
       rw [zpow_natCast, hx]⟩

private lemma zmodAddHom_coe {A : Type*} [CommGroup A] (a : ℕ) (x : A) (hx : x ^ a = 1)
    (c : ℤ) :
    Additive.toMul (zmodAddHom a x hx (c : ZMod a)) = x ^ c := by
  simp [zmodAddHom, ZMod.lift_coe]

private def zmodProdHom {A : Type*} [CommGroup A] (a b : ℕ) (x y : A)
    (hx : x ^ a = 1) (hy : y ^ b = 1) :
    Multiplicative (ZMod a × ZMod b) →* A where
  toFun p :=
    Additive.toMul (zmodAddHom a x hx (Multiplicative.toAdd p).1) *
      Additive.toMul (zmodAddHom b y hy (Multiplicative.toAdd p).2)
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, map_add, toMul_add]
    ac_rfl

private lemma zmodProdHom_apply_int {A : Type*} [CommGroup A] (a b : ℕ) (x y : A)
    (hx : x ^ a = 1) (hy : y ^ b = 1) (c d : ℤ) :
    zmodProdHom a b x y hx hy (Multiplicative.ofAdd ((c : ZMod a), (d : ZMod b))) =
      x ^ c * y ^ d := by
  simp only [zmodProdHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zmodAddHom_coe]

private def mulEquivOfHoms {G H : Type*} [Group G] [Group H]
    (toF : G →* H) (invF : H →* G)
    (hl : invF.comp toF = MonoidHom.id G) (hr : toF.comp invF = MonoidHom.id H) :
    G ≃* H where
  toFun := toF
  invFun := invF
  left_inv x := DFunLike.congr_fun hl x
  right_inv y := DFunLike.congr_fun hr y
  map_mul' := toF.map_mul

private def posT4AbEquivOdd (m : ℕ) (hm : Odd m) :
    Abelianization (PosT4Group m) ≃* Multiplicative (ZMod m × ZMod (m * (m + 2))) := by
  let k : ℕ := (m + 1) / 2
  have hk2 : 2 * k = m + 1 := by obtain ⟨t, rfl⟩ := hm; dsimp [k]; omega
  have hT : m * (m + 1) / 2 = m * k := by
    rw [← hk2, show m * (2 * k) = 2 * (m * k) by ring, Nat.mul_div_cancel_left _ (by decide)]
  let a : Multiplicative (ZMod m × ZMod (m * (m + 2))) :=
    Multiplicative.ofAdd ((-1 : ZMod m), ((k + 1 : ℕ) : ZMod (m * (m + 2))))
  let b : Multiplicative (ZMod m × ZMod (m * (m + 2))) :=
    Multiplicative.ofAdd ((1 : ZMod m), (-(k : ℤ) : ZMod (m * (m + 2))))
  have hrel1 : a ^ (m * (m + 1) / 2 + m) * b ^ (m * (m + 1) / 2) = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_add, Prod.smul_fst,
        Prod.fst_zero]
      simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add, Nat.cast_mul]
      have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
      rw [hm0]
      ring
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero]
      simp only [nsmul_eq_mul, Int.cast_natCast, mul_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hcast : ((m * (m + 2) : ℕ) : ZMod (m * (m + 2))) = 0 := ZMod.natCast_self _
      have hnat : (m * k + m) * (k + 1) = m * k * k + m * (m + 2) := by
        have h2 : 2 * k = m + 1 := hk2
        nlinarith
      have hZ : (((m * k + m) * (k + 1) : ℕ) : ZMod (m * (m + 2))) =
          ((m * k * k : ℕ) : ZMod (m * (m + 2))) := by
        rw [hnat, Nat.cast_add, hcast, add_zero]
      push_cast at hZ
      calc
        ((m : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2))) + (m : ZMod (m * (m + 2)))) *
            ((k : ZMod (m * (m + 2))) + 1) +
            -((m : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2))))
          = (m : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2))) +
            -((m : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2))) * (k : ZMod (m * (m + 2)))) := by
            rw [hZ]
        _ = 0 := by ring
  have hrel2 : a ^ (m * (m + 1) / 2) * b ^ (m * (m + 1) / 2 + m) = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_add, Prod.smul_fst,
        Prod.fst_zero]
      simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add, Nat.cast_mul]
      have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
      rw [hm0]
      ring
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero]
      simp only [nsmul_eq_mul, Int.cast_natCast, mul_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
  let toF : Abelianization (PosT4Group m) →* Multiplicative (ZMod m × ZMod (m * (m + 2))) :=
    Abelianization.lift (posT4ToCommGroup m a b hrel1 hrel2)
  let x0 := Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (0 : Fin 2))
  let x1 := Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (1 : Fin 2))
  have hr1 : x0 ^ (m * k + m) * x1 ^ (m * k) = 1 := by rw [← hT]; exact posT4Ab_rel1 m
  have hr2 : x0 ^ (m * k) * x1 ^ (m * k + m) = 1 := by rw [← hT]; exact posT4Ab_rel2 m
  let u := x0 * x1
  let c := u ^ k * x1
  have hu_ord : u ^ (m * (m + 2)) = 1 := by
    have hmul : (x0 ^ (m * k + m) * x1 ^ (m * k)) * (x0 ^ (m * k) * x1 ^ (m * k + m)) = 1 := by
      rw [hr1, hr2, mul_one]
    have hexp : m * k + m + m * k = m * (m + 2) := by
      have h2 : 2 * k = m + 1 := hk2
      nlinarith
    have hsimp : (x0 ^ (m * k + m) * x1 ^ (m * k)) * (x0 ^ (m * k) * x1 ^ (m * k + m)) =
        u ^ (m * (m + 2)) := by
      dsimp [u]
      rw [mul_pow, ← hexp]
      calc
        x0 ^ (m * k + m) * x1 ^ (m * k) * (x0 ^ (m * k) * x1 ^ (m * k + m))
          = (x0 ^ (m * k + m) * x0 ^ (m * k)) * (x1 ^ (m * k) * x1 ^ (m * k + m)) := by ac_rfl
        _ = x0 ^ (m * k + m + m * k) * x1 ^ (m * k + (m * k + m)) := by
          rw [← pow_add, ← pow_add]
        _ = x0 ^ (m * k + m + m * k) * x1 ^ (m * k + m + m * k) := by
          rw [show m * k + (m * k + m) = m * k + m + m * k by ring]
    rw [← hsimp]
    exact hmul
  have hc_ord : c ^ m = 1 := by
    dsimp [c, u]
    rw [mul_pow, ← pow_mul, mul_pow, mul_comm k m, mul_assoc, ← pow_add]
    exact hr2
  let invF : Multiplicative (ZMod m × ZMod (m * (m + 2))) →* Abelianization (PosT4Group m) :=
    zmodProdHom m (m * (m + 2)) c u hc_ord hu_ord
  refine mulEquivOfHoms toF invF ?_ ?_
  · apply posT4Ab_ext
    · change invF (toF x0) = x0
      have ht0 : toF x0 = a := by simp [toF, x0, posT4ToCommGroup_of0]
      rw [ht0]
      have ha_eq : a = Multiplicative.ofAdd
          (((-1 : ℤ) : ZMod m), (((k + 1 : ℕ) : ℤ) : ZMod (m * (m + 2)))) := by simp [a]
      rw [ha_eq]
      have h1 := zmodProdHom_apply_int m (m * (m + 2)) c u hc_ord hu_ord (-1) (k + 1 : ℕ)
      change invF _ = x0
      rw [show invF _ = c ^ (-1 : ℤ) * u ^ ((k + 1 : ℕ) : ℤ) from h1, zpow_neg_one,
        zpow_natCast]
      dsimp [c, u]
      rw [mul_inv, pow_succ]
      calc
        ((x0 * x1) ^ k)⁻¹ * x1⁻¹ * ((x0 * x1) ^ k * (x0 * x1))
          = (((x0 * x1) ^ k)⁻¹ * (x0 * x1) ^ k) * (x1⁻¹ * x1) * x0 := by ac_rfl
        _ = x0 := by rw [inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
    · change invF (toF x1) = x1
      have ht1 : toF x1 = b := by simp [toF, x1, posT4ToCommGroup_of1]
      rw [ht1]
      have h1 := zmodProdHom_apply_int m (m * (m + 2)) c u hc_ord hu_ord 1 (-(k : ℤ))
      have h2 : invF b = c ^ (1 : ℤ) * u ^ (-(k : ℤ)) := by
        simpa [b] using h1
      rw [h2, zpow_one, zpow_neg, zpow_natCast]
      dsimp [c]
      rw [mul_comm (u ^ k) x1, mul_assoc, mul_inv_cancel, mul_one]
  · apply MonoidHom.ext
    intro p
    rcases p with ⟨p1, p2⟩
    have : NeZero m := ⟨by obtain ⟨t, rfl⟩ := hm; omega⟩
    have : NeZero (m * (m + 2)) := ⟨by obtain ⟨t, rfl⟩ := hm; positivity⟩
    obtain ⟨n1, rfl⟩ := ZMod.intCast_surjective p1
    obtain ⟨n2, rfl⟩ := ZMod.intCast_surjective p2
    change toF (invF (Multiplicative.ofAdd ((n1 : ZMod m), (n2 : ZMod (m * (m + 2)))))) =
      Multiplicative.ofAdd ((n1 : ZMod m), (n2 : ZMod (m * (m + 2))))
    rw [show invF (Multiplicative.ofAdd ((n1 : ZMod m), (n2 : ZMod (m * (m + 2))))) =
        c ^ n1 * u ^ n2 from zmodProdHom_apply_int m (m * (m + 2)) c u hc_ord hu_ord n1 n2]
    have htu : toF u = Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod (m * (m + 2)))) := by
      dsimp [u]
      rw [map_mul, show toF x0 = a by simp [toF, x0, posT4ToCommGroup_of0],
        show toF x1 = b by simp [toF, x1, posT4ToCommGroup_of1]]
      apply Multiplicative.toAdd.injective
      apply Prod.ext <;> simp [a, b]
    have htc : toF c = Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod (m * (m + 2)))) := by
      dsimp [c]
      rw [map_mul, map_pow, htu, show toF x1 = b by simp [toF, x1, posT4ToCommGroup_of1]]
      apply Multiplicative.toAdd.injective
      apply Prod.ext <;> simp [b, nsmul_eq_mul]
    rw [map_mul, map_zpow, map_zpow, htc, htu]
    apply Multiplicative.toAdd.injective
    apply Prod.ext <;> simp [zsmul_eq_mul]

private def posT4AbEquivEven (m : ℕ) (hm1 : 1 ≤ m) (hm : Even m) :
    Abelianization (PosT4Group m) ≃* Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 2))) := by
  let r : ℕ := m / 2
  have hr2_eq : 2 * r = m := by obtain ⟨t, rfl⟩ := hm; dsimp [r]; omega
  have hr_pos : 1 ≤ r := by omega
  have hT : m * (m + 1) / 2 = r * (m + 1) := by
    rw [← hr2_eq, show 2 * r * (2 * r + 1) = 2 * (r * (2 * r + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  let a : Multiplicative (ZMod r × ZMod (2 * m * (m + 2))) :=
    Multiplicative.ofAdd ((1 : ZMod r), (-(m + 3 : ℤ) : ZMod (2 * m * (m + 2))))
  let b : Multiplicative (ZMod r × ZMod (2 * m * (m + 2))) :=
    Multiplicative.ofAdd ((0 : ZMod r), ((m + 1 : ℕ) : ZMod (2 * m * (m + 2))))
  have hrel1 : a ^ (m * (m + 1) / 2 + m) * b ^ (m * (m + 1) / 2) = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_add, Prod.smul_fst,
        Prod.fst_zero, smul_zero, add_zero]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hmul : r * (m + 1) + m = r * (m + 3) := by nlinarith [hr2_eq]
      have h0 : ((r * (m + 3) : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      have h1 : ((r * (m + 1) + m : ℕ) : ZMod r) = 0 := by rw [hmul]; exact h0
      push_cast at h1
      exact h1
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero]
      simp only [nsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one]
      have hcast : ((2 * m * (m + 2) : ℕ) : ZMod (2 * m * (m + 2))) = 0 := ZMod.natCast_self _
      have hnat : (r * (m + 1) + m) * (m + 3) =
          r * (m + 1) * (m + 1) + 2 * m * (m + 2) := by nlinarith [hr2_eq]
      have hZ : (((r * (m + 1) + m) * (m + 3) : ℕ) : ZMod (2 * m * (m + 2))) =
          ((r * (m + 1) * (m + 1) : ℕ) : ZMod (2 * m * (m + 2))) := by
        rw [hnat, Nat.cast_add, hcast, add_zero]
      push_cast at hZ
      calc
        ((r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) +
            (m : ZMod (2 * m * (m + 2)))) * -((m : ZMod (2 * m * (m + 2))) + 3) +
            (r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) *
              ((m : ZMod (2 * m * (m + 2))) + 1)
          = -(((r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) +
              (m : ZMod (2 * m * (m + 2)))) * ((m : ZMod (2 * m * (m + 2))) + 3)) +
            (r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) *
              ((m : ZMod (2 * m * (m + 2))) + 1) := by ring
        _ = 0 := by rw [hZ]; ring
  have hrel2 : a ^ (m * (m + 1) / 2) * b ^ (m * (m + 1) / 2 + m) = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_add, Prod.smul_fst,
        Prod.fst_zero, smul_zero, add_zero]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero]
      simp only [nsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one]
      have hnat : r * (m + 1) * (m + 3) = (r * (m + 1) + m) * (m + 1) := by nlinarith [hr2_eq]
      have hZ : ((r * (m + 1) * (m + 3) : ℕ) : ZMod (2 * m * (m + 2))) =
          (((r * (m + 1) + m) * (m + 1) : ℕ) : ZMod (2 * m * (m + 2))) := by rw [hnat]
      push_cast at hZ
      calc
        (r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) *
            -((m : ZMod (2 * m * (m + 2))) + 3) +
            ((r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) +
              (m : ZMod (2 * m * (m + 2)))) * ((m : ZMod (2 * m * (m + 2))) + 1)
          = -((r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) *
              ((m : ZMod (2 * m * (m + 2))) + 3)) +
            ((r : ZMod (2 * m * (m + 2))) * ((m : ZMod (2 * m * (m + 2))) + 1) +
              (m : ZMod (2 * m * (m + 2)))) * ((m : ZMod (2 * m * (m + 2))) + 1) := by ring
        _ = 0 := by rw [hZ]; ring
  let toF : Abelianization (PosT4Group m) →* Multiplicative (ZMod r × ZMod (2 * m * (m + 2))) :=
    Abelianization.lift (posT4ToCommGroup m a b hrel1 hrel2)
  let x0 := Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (0 : Fin 2))
  let x1 := Abelianization.of (PresentedGroup.of (rels := relSet (posT4Rels m)) (1 : Fin 2))
  have hr1 : x0 ^ (r * (m + 1) + m) * x1 ^ (r * (m + 1)) = 1 := by
    rw [← hT]; exact posT4Ab_rel1 m
  have hr2 : x0 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m) = 1 := by
    rw [← hT]; exact posT4Ab_rel2 m
  let u := x0 * x1
  let c := u ^ r * x1
  let w := u * c ^ 2
  have hu_ord : u ^ (m * (m + 2)) = 1 := by
    have hmul : (x0 ^ (r * (m + 1) + m) * x1 ^ (r * (m + 1))) *
        (x0 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m)) = 1 := by
      rw [hr1, hr2, mul_one]
    have hexp : r * (m + 1) + m + r * (m + 1) = m * (m + 2) := by nlinarith [hr2_eq]
    have hsimp : (x0 ^ (r * (m + 1) + m) * x1 ^ (r * (m + 1))) *
        (x0 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m)) = u ^ (m * (m + 2)) := by
      dsimp [u]
      rw [mul_pow, ← hexp]
      calc
        x0 ^ (r * (m + 1) + m) * x1 ^ (r * (m + 1)) *
            (x0 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m))
          = (x0 ^ (r * (m + 1) + m) * x0 ^ (r * (m + 1))) *
            (x1 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m)) := by ac_rfl
        _ = x0 ^ (r * (m + 1) + m + r * (m + 1)) *
            x1 ^ (r * (m + 1) + (r * (m + 1) + m)) := by rw [← pow_add, ← pow_add]
        _ = x0 ^ (r * (m + 1) + m + r * (m + 1)) *
            x1 ^ (r * (m + 1) + m + r * (m + 1)) := by
          rw [show r * (m + 1) + (r * (m + 1) + m) = r * (m + 1) + m + r * (m + 1) by ring]
    rw [← hsimp]
    exact hmul
  have hw_ord : w ^ r = 1 := by
    dsimp [w, c, u]
    have h1 : (x0 * x1 * ((x0 * x1) ^ r * x1) ^ 2) ^ r =
        x0 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m) := by
      simp only [mul_pow, ← pow_mul]
      have he1 : r + r * 2 * r = r * (m + 1) := by nlinarith [hr2_eq]
      have he2 : r + r * 2 * r + 2 * r = r * (m + 1) + m := by nlinarith [hr2_eq]
      calc
        x0 ^ r * x1 ^ r * (x0 ^ (r * 2 * r) * x1 ^ (r * 2 * r) * x1 ^ (2 * r))
          = (x0 ^ r * x0 ^ (r * 2 * r)) * (x1 ^ r * x1 ^ (r * 2 * r) * x1 ^ (2 * r)) := by ac_rfl
        _ = x0 ^ (r + r * 2 * r) * x1 ^ (r + r * 2 * r + 2 * r) := by
          rw [← pow_add, ← pow_add, ← pow_add]
        _ = x0 ^ (r * (m + 1)) * x1 ^ (r * (m + 1) + m) := by rw [he1, hr2_eq]
    rw [h1]
    exact hr2
  have hc_ord : c ^ (2 * m * (m + 2)) = 1 := by
    have hwm : w ^ (m * (m + 2)) = 1 := by
      rw [show m * (m + 2) = r * (2 * (m + 2)) by nlinarith [hr2_eq], pow_mul, hw_ord, one_pow]
    have hw_pow : w ^ (m * (m + 2)) = u ^ (m * (m + 2)) * c ^ (2 * m * (m + 2)) := by
      dsimp [w]
      rw [mul_pow, ← pow_mul, show 2 * (m * (m + 2)) = 2 * m * (m + 2) by ring]
    rw [hw_pow, hu_ord, one_mul] at hwm
    exact hwm
  let invF : Multiplicative (ZMod r × ZMod (2 * m * (m + 2))) →* Abelianization (PosT4Group m) :=
    zmodProdHom r (2 * m * (m + 2)) w c hw_ord hc_ord
  refine mulEquivOfHoms toF invF ?_ ?_
  · apply posT4Ab_ext
    · change invF (toF x0) = x0
      have ht0 : toF x0 = a := by simp [toF, x0, posT4ToCommGroup_of0]
      rw [ht0]
      have h1 := zmodProdHom_apply_int r (2 * m * (m + 2)) w c hw_ord hc_ord 1 (-(m + 3 : ℤ))
      have h2 : invF a = w ^ (1 : ℤ) * c ^ (-(m + 3 : ℤ)) := by simpa [a] using h1
      rw [h2, zpow_one, zpow_neg]
      have hcast : ((m + 3 : ℤ) : ℤ) = ((m + 3 : ℕ) : ℤ) := by norm_cast
      rw [hcast, zpow_natCast]
      have hu_eq : u = w * (c ^ 2)⁻¹ := by
        dsimp [w]
        rw [mul_inv_cancel_right]
      have hx1_eq : x1 = c ^ (m + 1) := by
        have hcr : u ^ r * x1 = c := rfl
        have hur : u ^ r = (c ^ m)⁻¹ := by
          rw [hu_eq, mul_pow, hw_ord, one_mul, inv_pow, ← pow_mul, hr2_eq]
        rw [hur] at hcr
        calc
          x1 = c ^ m * ((c ^ m)⁻¹ * x1) := by rw [mul_inv_cancel_left]
          _ = c ^ m * c := by rw [hcr]
          _ = c ^ (m + 1) := by rw [← pow_succ]
      have hx0_eq : x0 * x1 = u := rfl
      calc
        w * (c ^ (m + 3))⁻¹
          = w * (c ^ 2 * c ^ (m + 1))⁻¹ := by
            rw [← pow_add, show 2 + (m + 1) = m + 3 by omega]
        _ = (w * (c ^ 2)⁻¹) * (c ^ (m + 1))⁻¹ := by rw [mul_inv_rev]; ac_rfl
        _ = u * x1⁻¹ := by rw [← hu_eq, ← hx1_eq]
        _ = x0 := by rw [← hx0_eq, mul_inv_cancel_right]
    · change invF (toF x1) = x1
      have ht1 : toF x1 = b := by simp [toF, x1, posT4ToCommGroup_of1]
      rw [ht1]
      have h1 := zmodProdHom_apply_int r (2 * m * (m + 2)) w c hw_ord hc_ord 0 (m + 1 : ℕ)
      have h2 : invF b = w ^ (0 : ℤ) * c ^ ((m + 1 : ℕ) : ℤ) := by simpa [b] using h1
      rw [h2, zpow_zero, one_mul, zpow_natCast]
      have hu_eq : u = w * (c ^ 2)⁻¹ := by dsimp [w]; rw [mul_inv_cancel_right]
      have hur : u ^ r = (c ^ m)⁻¹ := by
        rw [hu_eq, mul_pow, hw_ord, one_mul, inv_pow, ← pow_mul, hr2_eq]
      have hcr : (c ^ m)⁻¹ * x1 = c := by rw [← hur]
      calc
        c ^ (m + 1) = c ^ m * c := pow_succ c m
        _ = c ^ m * ((c ^ m)⁻¹ * x1) := by rw [hcr]
        _ = x1 := by rw [mul_inv_cancel_left]
  · apply MonoidHom.ext
    intro p
    rcases p with ⟨p1, p2⟩
    have : NeZero r := ⟨by omega⟩
    have : NeZero (2 * m * (m + 2)) := ⟨by positivity⟩
    obtain ⟨n1, rfl⟩ := ZMod.intCast_surjective p1
    obtain ⟨n2, rfl⟩ := ZMod.intCast_surjective p2
    change toF (invF (Multiplicative.ofAdd ((n1 : ZMod r), (n2 : ZMod (2 * m * (m + 2)))))) =
      Multiplicative.ofAdd ((n1 : ZMod r), (n2 : ZMod (2 * m * (m + 2))))
    rw [show invF (Multiplicative.ofAdd ((n1 : ZMod r), (n2 : ZMod (2 * m * (m + 2))))) =
        w ^ n1 * c ^ n2 from zmodProdHom_apply_int r (2 * m * (m + 2)) w c hw_ord hc_ord n1 n2]
    have htu : toF u = Multiplicative.ofAdd ((1 : ZMod r), (-2 : ZMod (2 * m * (m + 2)))) := by
      dsimp [u]
      rw [map_mul, show toF x0 = a by simp [toF, x0, posT4ToCommGroup_of0],
        show toF x1 = b by simp [toF, x1, posT4ToCommGroup_of1]]
      apply Multiplicative.toAdd.injective
      apply Prod.ext
      · simp [a, b]
      · simp only [a, b, toAdd_mul, toAdd_ofAdd, Prod.snd_add, Int.cast_add, Int.cast_natCast,
          Nat.cast_add, Nat.cast_one]
        ring
    have htc : toF c = Multiplicative.ofAdd ((0 : ZMod r), (1 : ZMod (2 * m * (m + 2)))) := by
      dsimp [c]
      rw [map_mul, map_pow, htu, show toF x1 = b by simp [toF, x1, posT4ToCommGroup_of1]]
      apply Multiplicative.toAdd.injective
      apply Prod.ext
      · simp [b, nsmul_eq_mul]
      · simp only [b, toAdd_mul, toAdd_pow, toAdd_ofAdd, Prod.snd_add, Prod.smul_snd]
        simp only [nsmul_eq_mul, mul_neg, Nat.cast_add, Nat.cast_one]
        have hm_eq : (m : ZMod (2 * m * (m + 2))) = (r : ZMod (2 * m * (m + 2))) * 2 := by
          rw [← hr2_eq]
          push_cast
          ring
        rw [hm_eq]
        ring
    have htw : toF w = Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod (2 * m * (m + 2)))) := by
      dsimp [w]
      rw [map_mul, map_pow, htu, htc]
      apply Multiplicative.toAdd.injective
      apply Prod.ext <;> simp [nsmul_eq_mul]
    rw [map_mul, map_zpow, map_zpow, htw, htc]
    apply Multiplicative.toAdd.injective
    apply Prod.ext <;> simp [zsmul_eq_mul]

/-! ### Part 4: Non-`UniqueProds` for `PosT4Group m` (`m ≥ 1`) -/

private lemma evalWord_posT4Rel1_eq_cycleWord (m : ℕ) :
    let a : PosT4Group m := PresentedGroup.of (0 : Fin 2)
    let b : PosT4Group m := PresentedGroup.of (1 : Fin 2)
    evalWord (posT4Rels m) (posT4Rel1 m) =
      (cycleWord (a * b) b⁻¹ ((List.range m).map (· + 2))).prod := by
  intro a b
  have hgen : ∀ k : ℕ,
      evalWord (posT4Rels m)
          ((List.range k).flatMap fun i ↦ repeatWord [g0, g1] (i + 1) ++ [g0]) =
        (cycleWord (a * b) b⁻¹ ((List.range k).map (· + 2))).prod := by
    intro k
    induction k with
    | zero => simp [cycleWord, monoidPattern, evalWord_nil]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalWord_append, ih,
        List.map_append, List.map_singleton]
      simp only [cycleWord, monoidPattern, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.prod_append]
      congr 1
      have hpair : evalWord (posT4Rels m) [g0, g1] = a * b := by
        rw [show ([g0, g1] : Word 2) = [g0] ++ [g1] from rfl, evalWord_append]
        rfl
      have h0 : evalWord (posT4Rels m) [g0] = a := rfl
      rw [evalWord_append, evalWord_repeatWord, hpair, h0]
      simp only [List.map_replicate, List.map_singleton, List.prod_replicate, List.prod_singleton,
        ↓reduceIte, Bool.false_eq_true]
      rw [pow_succ (a * b) (k + 1), mul_assoc ((a * b) ^ (k + 1)), mul_assoc a b b⁻¹,
        mul_inv_cancel, mul_one]
  exact hgen m

private lemma evalWord_posT4Rel2_inv_eq_cycleWord (m : ℕ) :
    let a : PosT4Group m := PresentedGroup.of (0 : Fin 2)
    let b : PosT4Group m := PresentedGroup.of (1 : Fin 2)
    (evalWord (posT4Rels m) (posT4Rel2 m))⁻¹ =
      (cycleWord (a * b)⁻¹ b⁻¹ (((List.range m).map (· + 1)).reverse)).prod := by
  intro a b
  have hgen : ∀ k : ℕ,
      (evalWord (posT4Rels m)
          ((List.range k).flatMap fun i ↦ [g1] ++ repeatWord [g0, g1] (i + 1)))⁻¹ =
        (cycleWord (a * b)⁻¹ b⁻¹ (((List.range k).map (· + 1)).reverse)).prod := by
    intro k
    induction k with
    | zero => simp [cycleWord, monoidPattern, evalWord_nil]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalWord_append,
        mul_inv_rev, ih, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton]
      simp only [cycleWord, monoidPattern, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.prod_append]
      congr 1
      have hpair : evalWord (posT4Rels m) [g0, g1] = a * b := by
        rw [show ([g0, g1] : Word 2) = [g0] ++ [g1] from rfl, evalWord_append]
        rfl
      have h1 : evalWord (posT4Rels m) [g1] = b := rfl
      rw [evalWord_append, evalWord_repeatWord, hpair, h1, mul_inv_rev, ← inv_pow]
      simp [List.map_replicate, List.prod_replicate]
  exact hgen m

private lemma posT4_u_s_ne_one (m : ℕ) (hm : 1 ≤ m) :
    let a : PosT4Group m := PresentedGroup.of (0 : Fin 2)
    let b : PosT4Group m := PresentedGroup.of (1 : Fin 2)
    a * b ≠ 1 ∧ b⁻¹ ≠ 1 := by
  intro a b
  rcases Nat.even_or_odd m with heven | hodd
  · let e := posT4AbEquivEven m hm heven
    let f : PosT4Group m →* Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 2))) :=
      e.toMonoidHom.comp Abelianization.of
    have hfa : f a = Multiplicative.ofAdd
        ((1 : ZMod (m / 2)), (-(m + 3 : ℤ) : ZMod (2 * m * (m + 2)))) := by
      simp [f, e, posT4AbEquivEven, mulEquivOfHoms, a, posT4ToCommGroup_of0]
    have hfb : f b = Multiplicative.ofAdd
        ((0 : ZMod (m / 2)), ((m + 1 : ℕ) : ZMod (2 * m * (m + 2)))) := by
      simp [f, e, posT4AbEquivEven, mulEquivOfHoms, b, posT4ToCommGroup_of1]
    have hN : 2 * m * (m + 2) > m + 1 := by nlinarith
    have hN2 : 2 * m * (m + 2) > 2 := by nlinarith
    have : NeZero (2 * m * (m + 2)) := ⟨by omega⟩
    constructor
    · intro h1
      have h2 := congrArg (fun g ↦ (Multiplicative.toAdd (f g)).2) h1
      rw [map_mul, hfa, hfb, map_one] at h2
      simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.snd_zero, Int.cast_add,
        Int.cast_natCast, Nat.cast_add, Nat.cast_one] at h2
      have h3 : (2 : ZMod (2 * m * (m + 2))) = 0 := by
        linear_combination -h2
      have hval : ((2 : ℕ) : ZMod (2 * m * (m + 2))).val = 0 := by
        rw [show ((2 : ℕ) : ZMod (2 * m * (m + 2))) = 2 from rfl, h3, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hN2] at hval
      omega
    · intro h1
      have hb1 : b = 1 := inv_eq_one.mp h1
      have h2 := congrArg (fun g ↦ (Multiplicative.toAdd (f g)).2) hb1
      rw [hfb, map_one] at h2
      simp only [toAdd_ofAdd, toAdd_one, Prod.snd_zero] at h2
      have hval : ((m + 1 : ℕ) : ZMod (2 * m * (m + 2))).val = 0 := by
        rw [h2, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hN] at hval
      omega
  · let e := posT4AbEquivOdd m hodd
    let f : PosT4Group m →* Multiplicative (ZMod m × ZMod (m * (m + 2))) :=
      e.toMonoidHom.comp Abelianization.of
    let k : ℕ := (m + 1) / 2
    have hfa : f a = Multiplicative.ofAdd
        ((-1 : ZMod m), ((k + 1 : ℕ) : ZMod (m * (m + 2)))) := by
      simp [f, e, posT4AbEquivOdd, mulEquivOfHoms, a, k, posT4ToCommGroup_of0]
    have hfb : f b = Multiplicative.ofAdd
        ((1 : ZMod m), (-(k : ℤ) : ZMod (m * (m + 2)))) := by
      simp [f, e, posT4AbEquivOdd, mulEquivOfHoms, b, k, posT4ToCommGroup_of1]
    have hN1 : 1 < m * (m + 2) := by nlinarith
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    have hk2_le : 2 * k ≤ m + 1 := by dsimp [k]; omega
    have hk_lt : k < m * (m + 2) := by nlinarith
    have : NeZero (m * (m + 2)) := ⟨by omega⟩
    constructor
    · intro h1
      have h2 := congrArg (fun g ↦ (Multiplicative.toAdd (f g)).2) h1
      rw [map_mul, hfa, hfb, map_one] at h2
      simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.snd_zero, Int.cast_natCast,
        Nat.cast_add, Nat.cast_one] at h2
      have h3 : ((1 : ℕ) : ZMod (m * (m + 2))) = 0 := by
        simpa [add_neg_cancel_comm] using h2
      have hval : ((1 : ℕ) : ZMod (m * (m + 2))).val = 0 := by rw [h3, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hN1] at hval
      omega
    · intro h1
      have hb1 : b = 1 := inv_eq_one.mp h1
      have h2 := congrArg (fun g ↦ (Multiplicative.toAdd (f g)).2) hb1
      rw [hfb, map_one] at h2
      simp only [toAdd_ofAdd, toAdd_one, Prod.snd_zero, Int.cast_natCast, neg_eq_zero] at h2
      have hval : (k : ZMod (m * (m + 2))).val = 0 := by rw [h2, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt] at hval
      omega

private lemma posT4Group_not_up (m : ℕ) (hm : 1 ≤ m) :
    ¬ UniqueProds (PosT4Group m) ∧
    ¬ Collision.Diffuse (PosT4Group m) ∧
    ¬ Collision.IsLeftOrderable (PosT4Group m) := by
  let a : PosT4Group m := PresentedGroup.of (0 : Fin 2)
  let b : PosT4Group m := PresentedGroup.of (1 : Fin 2)
  have ⟨hu, hs⟩ := posT4_u_s_ne_one m hm
  have hpos : (cycleWord (a * b) b⁻¹ ((List.range m).map (· + 2))).prod = 1 := by
    rw [← evalWord_posT4Rel1_eq_cycleWord m]
    exact evalWord_rel_mem (by simp [posT4Rels])
  have hneg : (cycleWord (a * b)⁻¹ b⁻¹ (((List.range m).map (· + 1)).reverse)).prod = 1 := by
    rw [← evalWord_posT4Rel2_inv_eq_cycleWord m, evalWord_rel_mem (by simp [posT4Rels]), inv_one]
  refine twoMonoid_not_uniqueProds (a * b) b⁻¹ hu hs
    ((List.range m).map (· + 2)) (((List.range m).map (· + 1)).reverse) ?_ ?_ ?_ ?_ hpos hneg
  · simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)]
  · simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)]
  · intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, _, rfl⟩
    omega
  · intro q hq
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨i, _, rfl⟩
    omega

/-! ### Part 5: Headline theorem `posT4Group_not_uniqueProds_and_abelianization` -/

theorem posT4Group_not_uniqueProds_and_abelianization_proved :
    (∀ m : ℕ, 1 ≤ m →
      ¬ UniqueProds (PosT4Group m) ∧
      ¬ Collision.Diffuse (PosT4Group m) ∧
      ¬ Collision.IsLeftOrderable (PosT4Group m) ∧
      (Odd m →
        Nonempty (Abelianization (PosT4Group m) ≃*
          Multiplicative (ZMod m × ZMod (m * (m + 2))))) ∧
      (Even m →
        Nonempty (Abelianization (PosT4Group m) ≃*
          Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 2))))) ∧
      Finite (Abelianization (PosT4Group m)) ∧
      Nat.card (Abelianization (PosT4Group m)) = m ^ 2 * (m + 2)) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≠ m₂ →
      IsEmpty (PosT4Group m₁ ≃* PosT4Group m₂)) ∧
    Nonempty (Abelianization PosT4Group13 ≃* Multiplicative (ZMod 13 × ZMod 195)) ∧
    Nonempty (Abelianization PosT4Group21 ≃* Multiplicative (ZMod 21 × ZMod 483)) ∧
    Nonempty (Abelianization PosT4Group29 ≃* Multiplicative (ZMod 29 × ZMod 899)) := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      ¬ UniqueProds (PosT4Group m) ∧
      ¬ Collision.Diffuse (PosT4Group m) ∧
      ¬ Collision.IsLeftOrderable (PosT4Group m) ∧
      (Odd m →
        Nonempty (Abelianization (PosT4Group m) ≃*
          Multiplicative (ZMod m × ZMod (m * (m + 2))))) ∧
      (Even m →
        Nonempty (Abelianization (PosT4Group m) ≃*
          Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 2))))) ∧
      Finite (Abelianization (PosT4Group m)) ∧
      Nat.card (Abelianization (PosT4Group m)) = m ^ 2 * (m + 2) := by
    intro m hm
    obtain ⟨hUP, hD, hLO⟩ := posT4Group_not_up m hm
    have hfin_card : Finite (Abelianization (PosT4Group m)) ∧
        Nat.card (Abelianization (PosT4Group m)) = m ^ 2 * (m + 2) := by
      rcases Nat.even_or_odd m with heven | hodd
      · let e := posT4AbEquivEven m hm heven
        have hr : 2 * (m / 2) = m := by obtain ⟨t, rfl⟩ := heven; omega
        have : NeZero (m / 2) := ⟨by omega⟩
        have : NeZero (2 * m * (m + 2)) := ⟨by positivity⟩
        have hfin : Finite (Abelianization (PosT4Group m)) :=
          Finite.of_equiv _ e.toEquiv.symm
        have hcard : Nat.card (Abelianization (PosT4Group m)) = m ^ 2 * (m + 2) := by
          rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
            Nat.card_zmod, Nat.card_zmod]
          nlinarith [hr]
        exact ⟨hfin, hcard⟩
      · let e := posT4AbEquivOdd m hodd
        have : NeZero m := ⟨by omega⟩
        have : NeZero (m * (m + 2)) := ⟨by positivity⟩
        have hfin : Finite (Abelianization (PosT4Group m)) :=
          Finite.of_equiv _ e.toEquiv.symm
        have hcard : Nat.card (Abelianization (PosT4Group m)) = m ^ 2 * (m + 2) := by
          rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
            Nat.card_zmod, Nat.card_zmod]
          ring
        exact ⟨hfin, hcard⟩
    exact ⟨hUP, hD, hLO, fun h ↦ ⟨posT4AbEquivOdd m h⟩,
      fun h ↦ ⟨posT4AbEquivEven m hm h⟩, hfin_card.1, hfin_card.2⟩
  refine ⟨hmain, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ hm₁ hm₂ hne
    refine ⟨fun e ↦ hne ?_⟩
    let eAb : Abelianization (PosT4Group m₁) ≃* Abelianization (PosT4Group m₂) :=
      { toFun := Abelianization.map e.toMonoidHom
        invFun := Abelianization.map e.symm.toMonoidHom
        left_inv := fun x ↦ by
          have hcomp : (Abelianization.map e.symm.toMonoidHom).comp
              (Abelianization.map e.toMonoidHom) = MonoidHom.id _ := by
            apply Abelianization.hom_ext
            ext g
            simp
          exact DFunLike.congr_fun hcomp x
        right_inv := fun y ↦ by
          have hcomp : (Abelianization.map e.toMonoidHom).comp
              (Abelianization.map e.symm.toMonoidHom) = MonoidHom.id _ := by
            apply Abelianization.hom_ext
            ext g
            simp
          exact DFunLike.congr_fun hcomp y
        map_mul' := (Abelianization.map e.toMonoidHom).map_mul }
    have hcard := Nat.card_congr eAb.toEquiv
    rw [(hmain m₁ hm₁).2.2.2.2.2.2, (hmain m₂ hm₂).2.2.2.2.2.2] at hcard
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hsq : m₁ ^ 2 < m₂ ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      have : m₁ ^ 2 * (m₁ + 2) < m₂ ^ 2 * (m₂ + 2) := by nlinarith
      omega
    · have hsq : m₂ ^ 2 < m₁ ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
      have : m₂ ^ 2 * (m₂ + 2) < m₁ ^ 2 * (m₁ + 2) := by nlinarith
      omega
  · exact ⟨posT4AbEquivOdd 13 ⟨6, rfl⟩⟩
  · exact ⟨posT4AbEquivOdd 21 ⟨10, rfl⟩⟩
  · exact ⟨posT4AbEquivOdd 29 ⟨14, rfl⟩⟩

end T4UP.Proof
