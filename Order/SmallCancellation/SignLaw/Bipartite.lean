/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Bipartite Graph Non-Unique-Products Criterion and Greendlinger Consequences

This module proves:

* `SignLaw.Proof.bipartite_graph_not_uniqueProds`: the two-component graph criterion for failure
  of `UniqueProds`, `Collision.Diffuse`, and `Collision.IsLeftOrderable`.
* `SignLaw.Proof.bipartite_relator_links_not_uniqueProds_part1` and
  `SignLaw.Proof.bipartite_relator_links_not_uniqueProds_of_greendlinger`: specialization to
  relator cycle links and automatic generator nontriviality under `C'(1/6)`.
* `SignLaw.Proof.cPrime_evalWord_injective_on_signMonotone_of_greendlinger`: injectivity of
  `evalWord R` on `ε`-monotone words from a uniform monotone-subword bound under `C'(λ)`.
-/

@[expose] public section

namespace SignLaw.Proof

open Classify Ivanov Finset

/-! ### Basic `evalWord` and `wordInv` API -/

lemma freeGroup_mk_nil {n : ℕ} : FreeGroup.mk ([] : Word n) = 1 := rfl

lemma freeGroup_mk_append {n : ℕ} (w₁ w₂ : Word n) :
    FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ := rfl

lemma freeGroup_mk_cons {n : ℕ} (l : Fin n × Bool) (w : Word n) :
    FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := rfl

lemma freeGroup_mk_invLetter {n : ℕ} (l : Fin n × Bool) :
    FreeGroup.mk [invLetter l] = (FreeGroup.mk [l])⁻¹ := by
  rcases l with ⟨x, b⟩
  cases b <;> rfl

lemma freeGroup_mk_wordInv {n : ℕ} (w : Word n) :
    FreeGroup.mk (wordInv w) = (FreeGroup.mk w)⁻¹ := by
  induction w with
  | nil => simp [wordInv, freeGroup_mk_nil]
  | cons l rest ih =>
    have hinv : wordInv (l :: rest) = wordInv rest ++ [invLetter l] := by
      simp [wordInv, invLetter]
    rw [hinv, freeGroup_mk_append, freeGroup_mk_cons l rest, mul_inv_rev, ih,
      freeGroup_mk_invLetter]

lemma evalWord_nil {n : ℕ} (R : List (Word n)) : evalWord R [] = 1 := by
  rw [evalWord, freeGroup_mk_nil, map_one]

lemma evalWord_append {n : ℕ} (R : List (Word n)) (w₁ w₂ : Word n) :
    evalWord R (w₁ ++ w₂) = evalWord R w₁ * evalWord R w₂ := by
  rw [evalWord, evalWord, evalWord, freeGroup_mk_append, map_mul]

lemma evalWord_cons {n : ℕ} (R : List (Word n)) (l : Fin n × Bool) (w : Word n) :
    evalWord R (l :: w) = evalWord R [l] * evalWord R w := by
  rw [evalWord, evalWord, evalWord, freeGroup_mk_cons, map_mul]

lemma evalWord_wordInv {n : ℕ} (R : List (Word n)) (w : Word n) :
    evalWord R (wordInv w) = (evalWord R w)⁻¹ := by
  rw [evalWord, evalWord, freeGroup_mk_wordInv, map_inv]

lemma evalLetter_invLetter {n : ℕ} (R : List (Word n)) (l : Fin n × Bool) :
    evalLetter R (invLetter l) = (evalLetter R l)⁻¹ := by
  rw [evalLetter, evalLetter, evalWord, evalWord, freeGroup_mk_invLetter, map_inv]

lemma evalWord_rel_mem {n : ℕ} {R : List (Word n)} {r : Word n} (hr : r ∈ R) :
    evalWord R r = 1 :=
  (QuotientGroup.eq_one_iff (FreeGroup.mk r)).mpr
    (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

lemma rotateWord_length {n : ℕ} (w : Word n) (k : ℕ) :
    (rotateWord w k).length = w.length := by
  unfold rotateWord
  split_ifs with h
  · simp [List.isEmpty_iff.mp h]
  · simp only [List.length_append, List.length_drop, List.length_take]
    have hlt : k % w.length < w.length := Nat.mod_lt _ (List.length_pos_iff.mpr (by
      intro he; simp [he] at h))
    omega

lemma symmetrized_length_mem {n : ℕ} {R : List (Word n)} {r : Word n}
    (hr : r ∈ Symmetrized R) :
    ∃ r₀ ∈ R, r.length = r₀.length := by
  rcases hr with ⟨r₀, hr₀, k, rfl | rfl⟩
  · exact ⟨r₀, hr₀, rotateWord_length r₀ k⟩
  · refine ⟨r₀, hr₀, ?_⟩
    rw [rotateWord_length]
    simp [wordInv]

/-! ### Part 1: Bipartite graph non-`UniqueProds` criterion -/

/-- Two-component graph criterion for failure of `UniqueProds`, `Collision.Diffuse`, and
`Collision.IsLeftOrderable`. -/
theorem bipartite_graph_not_uniqueProds {G : Type*} [Group G]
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

/-! ### Part 2: Relator cycle-link specialization -/

private lemma cycle_step_of_mem_link {n : ℕ} (R : List (Word n)) {w : Word n}
    (hw_eval : evalWord R w = 1) {i : ℕ} (hi : i < w.length)
    {l : Fin n × Bool} (hl : l ∈ cycleLinkAt w i hi) :
    ∃ (j : Fin w.length),
      (evalWord R (w.take i))⁻¹ * evalWord R (w.take j.1) = evalLetter R l := by
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
  have hfwd : ∀ (k : ℕ) (hk : k < w.length),
      (evalWord R (w.take k))⁻¹ * evalWord R (w.take ((k + 1) % w.length)) =
        evalLetter R (w[k]'hk) := by
    intro k hk
    have htake : w.take (k + 1) = w.take k ++ [w[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
    by_cases hlt : k + 1 < w.length
    · rw [Nat.mod_eq_of_lt hlt, htake, evalWord_append, inv_mul_cancel_left]
      rfl
    · have heq : k + 1 = w.length := by omega
      rw [heq, Nat.mod_self, List.take_zero, evalWord_nil, mul_one]
      have hw : w.take k ++ [w[k]'hk] = w := by
        rw [← htake, heq, List.take_length]
      have hmul : evalWord R (w.take k) * evalLetter R (w[k]'hk) = 1 := by
        rw [evalLetter, ← evalWord_append, hw, hw_eval]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
  simp only [cycleLinkAt, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl
  · let p : ℕ := (i + w.length - 1) % w.length
    have hp : p < w.length := Nat.mod_lt _ hpos
    refine ⟨⟨p, hp⟩, ?_⟩
    have hp1 : (p + 1) % w.length = i := by
      have h1 : (p + 1) % w.length = (i + w.length - 1 + 1) % w.length := by
        dsimp [p]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show i + w.length - 1 + 1 = i + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hstep := hfwd p hp
    rw [hp1] at hstep
    rw [evalLetter_invLetter, ← hstep, mul_inv_rev, inv_inv]
  · refine ⟨⟨(i + 1) % w.length, Nat.mod_lt _ hpos⟩, ?_⟩
    exact hfwd i hi

/-- First part of `bipartite_relator_links_not_uniqueProds` (no Greendlinger's lemma). -/
lemma bipartite_relator_links_not_uniqueProds_part1 {n : ℕ} (R : List (Word n))
    (r₁ r₂ : Word n) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hne₁ : r₁ ≠ []) (hne₂ : r₂ ≠ [])
    (hlinks : ∀ σ ∈ cycleLinks r₁, ∀ τ ∈ cycleLinks r₂,
      ∃ l ∈ σ ∩ τ, evalLetter R l ≠ 1) :
    ¬ UniqueProds (PresGroup R) ∧
    ¬ Collision.Diffuse (PresGroup R) ∧
    ¬ Collision.IsLeftOrderable (PresGroup R) := by
  have : Nonempty (Fin r₁.length) := ⟨⟨0, List.length_pos_iff.mpr hne₁⟩⟩
  have : Nonempty (Fin r₂.length) := ⟨⟨0, List.length_pos_iff.mpr hne₂⟩⟩
  refine bipartite_graph_not_uniqueProds
    (fun i : Fin r₁.length ↦ evalWord R (r₁.take i.1))
    (fun j : Fin r₂.length ↦ evalWord R (r₂.take j.1)) ?_
  intro i j
  have hσ : cycleLinkAt r₁ i.1 i.2 ∈ cycleLinks r₁ := ⟨i.1, i.2, rfl⟩
  have hτ : cycleLinkAt r₂ j.1 j.2 ∈ cycleLinks r₂ := ⟨j.1, j.2, rfl⟩
  obtain ⟨l, hl, hne⟩ := hlinks _ hσ _ hτ
  rw [mem_inter] at hl
  obtain ⟨i', hi'⟩ := cycle_step_of_mem_link R (evalWord_rel_mem hr₁) i.2 hl.1
  obtain ⟨j', hj'⟩ := cycle_step_of_mem_link R (evalWord_rel_mem hr₂) j.2 hl.2
  exact ⟨i', j', by rw [hi', hj'], by rw [hi']; exact hne⟩

/-- Type of Greendlinger's lemma from `Ivanov.Statement`. -/
abbrev GreendlingerProp : Prop :=
  ∀ {n : ℕ} (R : List (Word n)) (lam : ℚ),
    lam ≤ 1 / 6 → SatisfiesCPrime R lam →
    ∀ (w : Word n), w ≠ [] → IsCyclicallyReduced w → evalWord R w = 1 →
      ∃ r ∈ Symmetrized R, ∃ k : ℕ, ∃ α : Word n,
        α <+: rotateWord w k ∧ α <+: r ∧ (1 - 3 * lam) * (r.length : ℚ) < (α.length : ℚ)

/-- Full `bipartite_relator_links_not_uniqueProds`, parameterized by Greendlinger's lemma. -/
lemma bipartite_relator_links_not_uniqueProds_of_greendlinger
    (hgreen : GreendlingerProp)
    {n : ℕ} (R : List (Word n))
    (r₁ r₂ : Word n) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hne₁ : r₁ ≠ []) (hne₂ : r₂ ≠ []) :
    ((∀ σ ∈ cycleLinks r₁, ∀ τ ∈ cycleLinks r₂,
        ∃ l ∈ σ ∩ τ, evalLetter R l ≠ 1) →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R)) ∧
    (∀ lam : ℚ, lam ≤ 1 / 6 → SatisfiesCPrime R lam → (∀ r ∈ R, 2 ≤ r.length) →
      LinksPairwiseIntersect r₁ r₂ →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R)) := by
  refine ⟨bipartite_relator_links_not_uniqueProds_part1
    R r₁ r₂ hr₁ hr₂ hne₁ hne₂, ?_⟩
  intro lam hlam hcp hlen2 hinter
  refine bipartite_relator_links_not_uniqueProds_part1
    R r₁ r₂ hr₁ hr₂ hne₁ hne₂ ?_
  intro σ hσ τ hτ
  obtain ⟨l, hl⟩ := hinter σ hσ τ hτ
  refine ⟨l, hl, fun h1 ↦ ?_⟩
  have hcr : IsCyclicallyReduced [l] := by
    intro idx hidx
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0
    simp [isInvLetter]
  obtain ⟨r, hr_mem, k, α, hα_w, -, hα_len⟩ :=
    hgreen R lam hlam hcp [l] (by simp) hcr h1
  obtain ⟨r₀, hr₀, hr_len⟩ := symmetrized_length_mem hr_mem
  have hr_ge2 : (2 : ℚ) ≤ (r.length : ℚ) := by
    rw [hr_len]; exact_mod_cast hlen2 r₀ hr₀
  have hα_le1 : (α.length : ℚ) ≤ 1 := by
    have hle : α.length ≤ (rotateWord [l] k).length := hα_w.length_le
    rw [rotateWord_length] at hle
    exact_mod_cast (by simpa using hle : α.length ≤ 1)
  nlinarith

/-! ### Part 3: Injectivity of `evalWord` on sign-monotone words -/

private lemma isSignMonotone_wordInv {n : ℕ} {ε : Fin n → Bool} {w : Word n}
    (hw : IsSignMonotone ε w) :
    IsSignMonotone (fun i ↦ !(ε i)) (wordInv w) := by
  intro l hl
  simp only [wordInv, List.mem_map, List.mem_reverse] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  have h := hw x hx
  simp [h]

private lemma isSignMonotone_sublist {n : ℕ} {ε : Fin n → Bool} {u w : Word n}
    (huw : ∀ l ∈ u, l ∈ w) (hw : IsSignMonotone ε w) :
    IsSignMonotone ε u :=
  fun l hl ↦ hw l (huw l hl)

private lemma isInvLetter_false_of_signMonotone {n : ℕ} {ε : Fin n → Bool}
    {x y : Fin n × Bool} (hx : x.2 = ε x.1) (hy : y.2 = ε y.1) :
    isInvLetter x y = false := by
  unfold isInvLetter
  rcases x with ⟨g₁, b₁⟩
  rcases y with ⟨g₂, b₂⟩
  dsimp only at hx hy ⊢
  by_cases h : g₁ = g₂
  · subst h
    simp [hx, hy]
  · simp [beq_eq_false_iff_ne.mpr h]

private lemma isSubword_of_prefix_append_three {n : ℕ} {α X Y Z r : Word n}
    (hαX : α <+: X ++ Y ++ Z) (hαr : α <+: r) :
    ∃ α₁ α₂ α₃ : Word n,
      α = α₁ ++ α₂ ++ α₃ ∧
      (∀ l ∈ α₁, l ∈ X) ∧ (∀ l ∈ α₂, l ∈ Y) ∧ (∀ l ∈ α₃, l ∈ Z) ∧
      IsSubword α₁ r ∧ IsSubword α₂ r ∧ IsSubword α₃ r := by
  rcases hαr with ⟨t, rfl⟩
  let a := min α.length X.length
  let b := min (α.length - a) Y.length
  let α₁ := α.take a
  let α₂ := (α.drop a).take b
  let α₃ := (α.drop a).drop b
  have hsplit : α = α₁ ++ α₂ ++ α₃ := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hα_get : ∀ (i : ℕ) (hi : i < α.length),
      α[i]'hi = (X ++ Y ++ Z)[i]'(lt_of_lt_of_le hi hαX.length_le) := by
    intro i hi
    rcases hαX with ⟨s, hs⟩
    have hlt : i < (α ++ s).length := by simp; omega
    have h1 : (α ++ s)[i]'hlt = α[i]'hi := List.getElem_append_left hi
    simpa [hs] using h1.symm
  have hmem₁ : ∀ l ∈ α₁, l ∈ X := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi_a : i < a := by
      have : α₁.length = a := by simp [α₁, a]
      omega
    have hi_α : i < α.length := lt_of_lt_of_le hi_a (Nat.min_le_left _ _)
    have hi_X : i < X.length := lt_of_lt_of_le hi_a (Nat.min_le_right _ _)
    have h1 : α₁[i]'hi = α[i]'hi_α := List.getElem_take
    rw [h1, hα_get i hi_α,
      List.getElem_append_left (by simp; omega : i < (X ++ Y).length),
      List.getElem_append_left hi_X]
    exact List.getElem_mem hi_X
  have hmem₂ : ∀ l ∈ α₂, l ∈ Y := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi_b : i < b := by
      have : α₂.length = b := by simp [α₂, b, a]
      omega
    have hi_rem : i < α.length - a := lt_of_lt_of_le hi_b (Nat.min_le_left _ _)
    have hi_Y : i < Y.length := lt_of_lt_of_le hi_b (Nat.min_le_right _ _)
    have ha_eq : a = X.length := by dsimp [a]; omega
    have hi_α : a + i < α.length := by omega
    have h1 : α₂[i]'hi = α[a + i]'hi_α := by
      simp [α₂]
    rw [h1, hα_get (a + i) hi_α,
      List.getElem_append_left (by simp; omega : a + i < (X ++ Y).length),
      List.getElem_append_right (by omega : X.length ≤ a + i)]
    exact List.getElem_mem _
  have hmem₃ : ∀ l ∈ α₃, l ∈ Z := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi_rem : i < α.length - a - b := by
      have : α₃.length = α.length - a - b := by simp [α₃]; omega
      omega
    have ha_eq : a = X.length := by dsimp [a]; omega
    have hb_eq : b = Y.length := by dsimp [b]; omega
    have hi_α : a + b + i < α.length := by omega
    have h1 : α₃[i]'hi = α[a + b + i]'hi_α := by
      simp [α₃, Nat.add_assoc]
    have hlen_XYZ : α.length ≤ (X ++ Y ++ Z).length := hαX.length_le
    rw [h1, hα_get (a + b + i) hi_α,
      List.getElem_append_right (by simp; omega : (X ++ Y).length ≤ a + b + i)]
    exact List.getElem_mem _
  refine ⟨α₁, α₂, α₃, hsplit, hmem₁, hmem₂, hmem₃, ?_, ?_, ?_⟩
  · exact ⟨[], α₂ ++ α₃ ++ t, by simp [hsplit, List.append_assoc]⟩
  · exact ⟨α₁, α₃ ++ t, by simp [hsplit, List.append_assoc]⟩
  · exact ⟨α₁ ++ α₂, t, by simp [hsplit, List.append_assoc]⟩

private lemma isCyclicallyReduced_signMonotone_append_inv {n : ℕ} {ε : Fin n → Bool}
    {w₁ w₂ : Word n} (h₁ : IsSignMonotone ε w₁) (h₂ : IsSignMonotone ε w₂)
    (hhead : ∀ (a : Fin n × Bool) (u₁ u₂ : Word n),
      w₁ = a :: u₁ → w₂ = a :: u₂ → False)
    (hlast : ∀ (a : Fin n × Bool) (u₁ u₂ : Word n),
      w₁ = u₁ ++ [a] → w₂ = u₂ ++ [a] → False) :
    IsCyclicallyReduced (w₁ ++ wordInv w₂) := by
  intro i hi
  let w := w₁ ++ wordInv w₂
  have hiw : i < w.length := hi
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hiw
  have hinv_len : (wordInv w₂).length = w₂.length := by simp [wordInv]
  have hw_len : w.length = w₁.length + w₂.length := by simp [w, hinv_len]
  have h2inv : IsSignMonotone (fun j ↦ !(ε j)) (wordInv w₂) := isSignMonotone_wordInv h₂
  set j := (i + 1) % w.length
  have hj : j < w.length := Nat.mod_lt _ hpos
  change isInvLetter (w[i]'hi) (w[j]'hj) = false
  by_cases hi1 : i < w₁.length
  · by_cases hj1 : j < w₁.length
    · have hx : (w[i]'hi).2 = ε (w[i]'hi).1 := by
        rw [show w[i]'hi = w₁[i]'hi1 from List.getElem_append_left hi1]
        exact h₁ _ (List.getElem_mem hi1)
      have hy : (w[j]'hj).2 = ε (w[j]'hj).1 := by
        rw [show w[j]'hj = w₁[j]'hj1 from List.getElem_append_left hj1]
        exact h₁ _ (List.getElem_mem hj1)
      exact isInvLetter_false_of_signMonotone hx hy
    · have hw₁_ne : w₁ ≠ [] := by intro h; simp [h] at hi1
      have hw₂_ne : w₂ ≠ [] := by
        intro h
        have : w.length = w₁.length := by simp [w, h, wordInv]
        omega
      have hi_eq : i + 1 = w₁.length := by
        by_contra hne
        have hlt : i + 1 < w₁.length := by omega
        have hltw : i + 1 < w.length := by omega
        have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hltw
        omega
      have hj_eq : j = w₁.length := by
        have hltw : i + 1 < w.length := by
          have : 0 < w₂.length := List.length_pos_iff.mpr hw₂_ne
          omega
        dsimp [j]; rw [Nat.mod_eq_of_lt hltw]; omega
      let u₁ := w₁.dropLast
      let a₁ := w₁.getLast hw₁_ne
      have hu₁ : w₁ = u₁ ++ [a₁] := (List.dropLast_append_getLast hw₁_ne).symm
      let u₂ := w₂.dropLast
      let a₂ := w₂.getLast hw₂_ne
      have hu₂ : w₂ = u₂ ++ [a₂] := (List.dropLast_append_getLast hw₂_ne).symm
      have hx : w[i]'hi = a₁ := by
        rw [show w[i]'hi = w₁[i]'hi1 from List.getElem_append_left hi1]
        have hlen1 : w₁.length = u₁.length + 1 := by simp [hu₁]
        have h1 : w₁[i]'hi1 = (u₁ ++ [a₁])[u₁.length]'(by simp) := by
          simp [hu₁, show i = u₁.length by omega]
        simpa using h1
      have hy : w[j]'hj = invLetter a₂ := by
        have hge : w₁.length ≤ j := by omega
        rw [show w[j]'hj = (wordInv w₂)[j - w₁.length]'(by omega) from
          List.getElem_append_right hge]
        have h0 : j - w₁.length = 0 := by omega
        have hwi : wordInv w₂ = invLetter a₂ :: wordInv u₂ := by
          simp [hu₂, wordInv, invLetter]
        simp [h0, hwi]
      rw [hx, hy]
      rcases a₁ with ⟨g₁, b₁⟩
      rcases a₂ with ⟨g₂, b₂⟩
      unfold isInvLetter invLetter
      dsimp only
      by_cases hne : (g₁, b₁) = (g₂, b₂)
      · exact False.elim (hlast (g₁, b₁) u₁ u₂ hu₁ (by rwa [hne]))
      · cases b₁ <;> cases b₂ <;> by_cases hg : g₁ = g₂ <;> simp_all
  · by_cases hj1 : j < w₁.length
    · have hw₁_ne : w₁ ≠ [] := by intro h; simp [h] at hj1
      have hw₂_ne : w₂ ≠ [] := by
        intro h
        have : w.length = w₁.length := by simp [w, h, wordInv]
        omega
      have hi_eq : i + 1 = w.length := by
        by_contra hne
        have hltw : i + 1 < w.length := by omega
        have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hltw
        omega
      have hj_eq : j = 0 := by dsimp [j]; rw [hi_eq, Nat.mod_self]
      obtain ⟨a₁, u₁, hu₁⟩ := List.exists_cons_of_ne_nil hw₁_ne
      obtain ⟨a₂, u₂, hu₂⟩ := List.exists_cons_of_ne_nil hw₂_ne
      have hy : w[j]'hj = a₁ := by
        rw [show w[j]'hj = w₁[j]'hj1 from List.getElem_append_left hj1]
        simp [hj_eq, hu₁]
      have hx : w[i]'hi = invLetter a₂ := by
        have hge : w₁.length ≤ i := by omega
        rw [show w[i]'hi = (wordInv w₂)[i - w₁.length]'(by omega) from
          List.getElem_append_right hge]
        have hwi : wordInv w₂ = wordInv u₂ ++ [invLetter a₂] := by
          simp [hu₂, wordInv, invLetter]
        have hidx : i - w₁.length = (wordInv u₂).length := by
          have hlenw : w.length = w₁.length + ((wordInv u₂).length + 1) := by
            simp [w, hwi]
          omega
        have h1 : (wordInv w₂)[i - w₁.length]'(by omega) =
            (wordInv u₂ ++ [invLetter a₂])[(wordInv u₂).length]'(by simp) := by
          simp [hwi, hidx]
        simpa using h1
      rw [hx, hy]
      rcases a₁ with ⟨g₁, b₁⟩
      rcases a₂ with ⟨g₂, b₂⟩
      unfold isInvLetter invLetter
      dsimp only
      by_cases hne : (g₁, b₁) = (g₂, b₂)
      · exact False.elim (hhead (g₁, b₁) u₁ u₂ hu₁ (by rwa [hne]))
      · cases b₁ <;> cases b₂ <;> by_cases hg : g₁ = g₂ <;> simp_all [ne_comm]
    · have hi2 : w₁.length ≤ i := by omega
      have hj2 : w₁.length ≤ j := by omega
      have hx : (w[i]'hi).2 = !(ε (w[i]'hi).1) := by
        rw [show w[i]'hi = (wordInv w₂)[i - w₁.length]'(by omega) from
          List.getElem_append_right hi2]
        exact h2inv _ (List.getElem_mem _)
      have hy : (w[j]'hj).2 = !(ε (w[j]'hj).1) := by
        rw [show w[j]'hj = (wordInv w₂)[j - w₁.length]'(by omega) from
          List.getElem_append_right hj2]
        exact h2inv _ (List.getElem_mem _)
      exact isInvLetter_false_of_signMonotone (ε := fun k ↦ !(ε k)) hx hy

/-- `cPrime_evalWord_injective_on_signMonotone`, parameterized by Greendlinger's lemma. -/
lemma cPrime_evalWord_injective_on_signMonotone_of_greendlinger
    (hgreen : GreendlingerProp)
    {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (ε : Fin n → Bool) (B : ℕ) (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam)
    (hsub : ∀ r ∈ Symmetrized R, ∀ u : Word n,
      IsSubword u r → (IsSignMonotone ε u ∨ IsSignMonotone (fun i ↦ !(ε i)) u) →
        u.length ≤ B)
    (hB : ∀ r ∈ R, (3 * B : ℚ) ≤ (1 - 3 * lam) * (r.length : ℚ)) :
    ∀ (w₁ w₂ : Word n), IsSignMonotone ε w₁ → IsSignMonotone ε w₂ →
      evalWord R w₁ = evalWord R w₂ → w₁ = w₂ := by
  suffices hmain : ∀ N : ℕ, ∀ w₁ w₂ : Word n, w₁.length + w₂.length ≤ N →
      IsSignMonotone ε w₁ → IsSignMonotone ε w₂ →
      evalWord R w₁ = evalWord R w₂ → w₁ = w₂ from
    fun w₁ w₂ h₁ h₂ heq ↦ hmain (w₁.length + w₂.length) w₁ w₂ le_rfl h₁ h₂ heq
  intro N
  induction N with
  | zero =>
    intro w₁ w₂ hlen _ _ _
    have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  | succ N ih =>
    intro w₁ w₂ hlen h₁ h₂ heq
    by_cases hboth : w₁ = [] ∧ w₂ = []
    · rw [hboth.1, hboth.2]
    by_cases hhead : ∃ (a : Fin n × Bool) (u₁ u₂ : Word n),
        w₁ = a :: u₁ ∧ w₂ = a :: u₂
    · obtain ⟨a, u₁, u₂, rfl, rfl⟩ := hhead
      have heq' : evalWord R u₁ = evalWord R u₂ := by
        rw [evalWord_cons, evalWord_cons] at heq
        exact mul_left_cancel heq
      have hu₁ : IsSignMonotone ε u₁ := fun l hl ↦ h₁ l (List.mem_cons_of_mem a hl)
      have hu₂ : IsSignMonotone ε u₂ := fun l hl ↦ h₂ l (List.mem_cons_of_mem a hl)
      have hlen' : u₁.length + u₂.length ≤ N := by simp at hlen; omega
      rw [ih u₁ u₂ hlen' hu₁ hu₂ heq']
    · by_cases hlast : ∃ (a : Fin n × Bool) (u₁ u₂ : Word n),
          w₁ = u₁ ++ [a] ∧ w₂ = u₂ ++ [a]
      · obtain ⟨a, u₁, u₂, rfl, rfl⟩ := hlast
        have heq' : evalWord R u₁ = evalWord R u₂ := by
          rw [evalWord_append, evalWord_append] at heq
          exact mul_right_cancel heq
        have hu₁ : IsSignMonotone ε u₁ := fun l hl ↦ h₁ l (List.mem_append_left [a] hl)
        have hu₂ : IsSignMonotone ε u₂ := fun l hl ↦ h₂ l (List.mem_append_left [a] hl)
        have hlen' : u₁.length + u₂.length ≤ N := by simp at hlen; omega
        rw [ih u₁ u₂ hlen' hu₁ hu₂ heq']
      · exfalso
        let w := w₁ ++ wordInv w₂
        have hw_ne : w ≠ [] := by
          intro hw
          have h1 : w₁ = [] := by
            rcases List.append_eq_nil_iff.mp hw with ⟨h, -⟩; exact h
          have h2 : w₂ = [] := by
            rcases List.append_eq_nil_iff.mp hw with ⟨-, h⟩
            have : (wordInv w₂).length = 0 := by simp [h]
            have : w₂.length = 0 := by simpa [wordInv] using this
            exact List.eq_nil_of_length_eq_zero this
          exact hboth ⟨h1, h2⟩
        have hw_eval : evalWord R w = 1 := by
          rw [evalWord_append, evalWord_wordInv, heq, mul_inv_cancel]
        have hw_cr : IsCyclicallyReduced w :=
          isCyclicallyReduced_signMonotone_append_inv h₁ h₂
            (fun a u₁ u₂ h₁' h₂' ↦ hhead ⟨a, u₁, u₂, h₁', h₂'⟩)
            (fun a u₁ u₂ h₁' h₂' ↦ hlast ⟨a, u₁, u₂, h₁', h₂'⟩)
        obtain ⟨r, hr_mem, k, α, hα_w, hα_r, hα_len⟩ :=
          hgreen R lam hlam hcp w hw_ne hw_cr hw_eval
        have h2inv : IsSignMonotone (fun i ↦ !(ε i)) (wordInv w₂) :=
          isSignMonotone_wordInv h₂
        -- Decompose rotateWord w k into three monotone blocks X ++ Y ++ Z
        have hdecomp : ∃ X Y Z : Word n,
            rotateWord w k = X ++ Y ++ Z ∧
            (IsSignMonotone ε X ∨ IsSignMonotone (fun i ↦ !(ε i)) X) ∧
            (IsSignMonotone ε Y ∨ IsSignMonotone (fun i ↦ !(ε i)) Y) ∧
            (IsSignMonotone ε Z ∨ IsSignMonotone (fun i ↦ !(ε i)) Z) := by
          have hw_notEmpty : w.isEmpty = false := by
            cases hw' : w with
            | nil => exact False.elim (hw_ne hw')
            | cons _ _ => rfl
          unfold rotateWord
          rw [hw_notEmpty]
          simp only [Bool.false_eq_true, ↓reduceIte]
          set k' := k % w.length
          by_cases hk : k' ≤ w₁.length
          · refine ⟨w₁.drop k', wordInv w₂, w₁.take k', ?_,
              Or.inl (isSignMonotone_sublist (fun _ hl ↦ List.mem_of_mem_drop hl) h₁),
              Or.inr h2inv,
              Or.inl (isSignMonotone_sublist (fun _ hl ↦ List.mem_of_mem_take hl) h₁)⟩
            dsimp [w]
            rw [List.drop_append_of_le_length hk, List.take_append_of_le_length hk]
          · have hk' : w₁.length ≤ k' := by omega
            refine ⟨(wordInv w₂).drop (k' - w₁.length), w₁,
              (wordInv w₂).take (k' - w₁.length), ?_,
              Or.inr (isSignMonotone_sublist (fun _ hl ↦ List.mem_of_mem_drop hl) h2inv),
              Or.inl h₁,
              Or.inr (isSignMonotone_sublist (fun _ hl ↦ List.mem_of_mem_take hl) h2inv)⟩
            dsimp [w]
            rw [List.drop_append, List.drop_eq_nil_of_le hk', List.nil_append,
              List.take_append, List.take_of_length_le hk', List.append_assoc]
        obtain ⟨X, Y, Z, hrot, hX, hY, hZ⟩ := hdecomp
        rw [hrot] at hα_w
        obtain ⟨α₁, α₂, α₃, hα_eq, hm₁, hm₂, hm₃, hs₁, hs₂, hs₃⟩ :=
          isSubword_of_prefix_append_three hα_w hα_r
        have hlen₁ : α₁.length ≤ B := hsub r hr_mem α₁ hs₁
          (hX.imp (isSignMonotone_sublist hm₁) (isSignMonotone_sublist hm₁))
        have hlen₂ : α₂.length ≤ B := hsub r hr_mem α₂ hs₂
          (hY.imp (isSignMonotone_sublist hm₂) (isSignMonotone_sublist hm₂))
        have hlen₃ : α₃.length ≤ B := hsub r hr_mem α₃ hs₃
          (hZ.imp (isSignMonotone_sublist hm₃) (isSignMonotone_sublist hm₃))
        have hα_le : α.length ≤ 3 * B := by
          have : α.length = α₁.length + α₂.length + α₃.length := by
            rw [hα_eq, List.length_append, List.length_append]
          omega
        obtain ⟨r₀, hr₀, hr_len⟩ := symmetrized_length_mem hr_mem
        have hB_r : (3 * B : ℚ) ≤ (1 - 3 * lam) * (r.length : ℚ) := by
          rw [hr_len]; exact hB r₀ hr₀
        have hα_le_q : (α.length : ℚ) ≤ (3 * B : ℚ) := by exact_mod_cast hα_le
        linarith

end SignLaw.Proof
end
