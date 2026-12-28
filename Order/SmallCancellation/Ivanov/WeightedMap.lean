/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.VKReduce

/-!
# Combinatorial Curvature and Greendlinger's Lemma

This file completes the proof of Greendlinger's Lemma (`Ivanov.Proof.greendlinger_lemma`,
Lyndon–Schupp Chapter V, Theorem 4.5) for finite `C'(λ)` presentations with `λ ≤ 1 / 6`:

1. `WeightedMap R`: a connected planar combinatorial map whose darts carry nonempty words
   (invariant under `α` via `wordInv`), with minimum vertex degree `≥ 2`, inner faces reading
   symmetrized relators, and the reducedness invariant `hred`.
2. `WeightedMap.contractAllDeg2`: contracts all non-base degree-2 vertices via `contractDeg2`,
   preserving `WeightedMap R`, `faceWord d₀` verbatim, bridge-freeness, and boundary simplicity.
3. `lyndon_curvature_identity`: on any bridge-free connected planar map,
   `∑ v, (6 - 2 deg(v)) + ∑_{f ≠ f_∞} (6 - 2 E_ext(f) - E_int(f)) = 6`.
4. `greendlinger_simple`: on a simple-boundary, bridge-free `WeightedMap R` under `C'(λ)`
   (`λ ≤ 1/6`), produces a contiguous subword `α` of `W.faceWord W.d₀` with `α <+: r`
   (`r ∈ Symmetrized R`) and `(1 - 3λ)|r| < |α|`.
5. `greendlinger_weightedMap`: strong induction on `|M.D|` reducing bridges (choosing a minimal
   enclosed boundary arc so vertex degree `≥ 2` is preserved) and cut-vertices (`splitVertexMap`).
6. `greendlinger_lemma`: lifts `VKDiagram.exists_reduced_vkDiagram` to `WeightedMap R`.
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv Classify Ivanov

/-! ### Section 1: Weighted Maps and Piece Bounds -/

/-- A connected planar combinatorial map whose darts carry nonempty words, modelling a reduced van
Kampen diagram after arbitrary degree-2 vertex contractions. -/
structure WeightedMap {n : ℕ} (R : List (Word n)) where
  /-- Underlying combinatorial map. -/
  M : CombMap
  hP : M.IsPlanar
  hC : M.numComps = 1
  /-- Distinguished dart on the outer face. -/
  d₀ : M.D
  /-- Nonempty word label on each dart. -/
  wlab : M.D → Word n
  hwlab_ne : ∀ d : M.D, wlab d ≠ []
  hwlab_α : ∀ d : M.D, wlab (M.α d) = wordInv (wlab d)
  hdeg2 : ∀ d : M.D, 2 ≤ orbitLen M.σ d
  hinner : ∀ d : M.D, ¬ M.φ.SameCycle d₀ d →
    ((orbitList M.φ d).map wlab).flatten ∈ Symmetrized R
  hred : ∀ e : M.D, ¬ M.φ.SameCycle d₀ e → ¬ M.φ.SameCycle d₀ (M.α e) →
    ((orbitList M.φ e).map wlab).flatten ≠
      wordInv (((orbitList M.φ (M.φ (M.α e))).map wlab).flatten)

namespace WeightedMap

/-- Word obtained by concatenating `wlab` around the face cycle starting at `d`. -/
noncomputable def faceWord {n : ℕ} {R : List (Word n)} (W : WeightedMap R) (d : W.M.D) : Word n :=
  ((orbitList W.M.φ d).map W.wlab).flatten

lemma faceWord_ne_nil {n : ℕ} {R : List (Word n)} (W : WeightedMap R) (d : W.M.D) :
    W.faceWord d ≠ [] := by
  unfold faceWord
  rcases h : orbitList W.M.φ d with _ | ⟨a, rest⟩
  · exact absurd h (orbitList_ne_nil _ _)
  · simp [W.hwlab_ne a]

lemma faceWord_sameCycle_rotate {n : ℕ} {R : List (Word n)} (W : WeightedMap R)
    {d₁ d₂ : W.M.D} (h : W.M.φ.SameCycle d₁ d₂) :
    ∃ k : ℕ, W.faceWord d₂ = rotateWord (W.faceWord d₁) k := by
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  have horb : orbitList W.M.φ d₂ = rotateList (orbitList W.M.φ d₁) m := by
    rw [← hm, orbitList_pow_eq_rotateList]
  set L := orbitList W.M.φ d₁
  have hneL : L.isEmpty = false := List.isEmpty_eq_false_iff.mpr (orbitList_ne_nil _ _)
  set t := m % L.length
  have hsplit : L = L.take t ++ L.drop t := (List.take_append_drop t L).symm
  have horb' : orbitList W.M.φ d₂ = L.drop t ++ L.take t := by
    rw [horb]; unfold rotateList; simp only [hneL, Bool.false_eq_true, ↓reduceIte]; rfl
  set u := ((L.take t).map W.wlab).flatten
  set v := ((L.drop t).map W.wlab).flatten
  have hf1 : W.faceWord d₁ = u ++ v := by
    unfold faceWord; conv_lhs => rw [show orbitList W.M.φ d₁ = L from rfl, hsplit]
    rw [List.map_append, List.flatten_append]
  have hf2 : W.faceWord d₂ = v ++ u := by
    unfold faceWord; rw [horb', List.map_append, List.flatten_append]
  refine ⟨u.length, ?_⟩
  rw [hf2, hf1, rotateWord_eq_rotateList]; unfold rotateList
  by_cases huv : (u ++ v) = []
  · rw [huv] at hf1; exact absurd hf1 (W.faceWord_ne_nil d₁)
  · have hne_uv : (u ++ v).isEmpty = false := List.isEmpty_eq_false_iff.mpr huv
    simp only [hne_uv, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : v = []
    · rw [hv]; simp [Nat.mod_self]
    · have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
      have hmod : u.length % (u ++ v).length = u.length :=
        Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
      simp only [hmod, List.drop_left, List.take_left]

lemma faceWord_sameCycle_length {n : ℕ} {R : List (Word n)} (W : WeightedMap R)
    {d₁ d₂ : W.M.D} (h : W.M.φ.SameCycle d₁ d₂) :
    (W.faceWord d₂).length = (W.faceWord d₁).length := by
  obtain ⟨k, hk⟩ := W.faceWord_sameCycle_rotate h
  rw [hk, rotateWord_eq_rotateList, rotateList_length]

lemma orbitList_cons_tail {D : Type*} [Finite D] (π : Perm D) (d : D) :
    orbitList π d = d :: (orbitList π d).tail := by
  rcases h : orbitList π d with _ | ⟨a, rest⟩
  · exact absurd h (orbitList_ne_nil π d)
  · have ha : a = d := by
      have := orbitList_getElem π d 0 (by rw [h]; simp)
      simpa [h] using this
    subst ha; rfl

lemma orbitList_apply_eq_tail_append {D : Type*} [Finite D] (π : Perm D) (d : D) :
    orbitList π (π d) = (orbitList π d).tail ++ [d] := by
  rw [orbitList_apply_eq_rotateList]
  have hcons := orbitList_cons_tail π d
  conv_lhs => rw [hcons]
  unfold rotateList
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  by_cases htail : (orbitList π d).tail = []
  · simp [htail]
  · have hm : 1 % ((orbitList π d).length - 1 + 1) = 1 :=
      Nat.mod_eq_of_lt (by
        have := List.length_pos_iff.mpr htail; rw [List.length_tail] at this; omega)
    simp [hm]

lemma wlab_prefix_faceWord {n : ℕ} {R : List (Word n)} (W : WeightedMap R) (d : W.M.D) :
    W.wlab d <+: W.faceWord d := by
  unfold faceWord
  conv_rhs => rw [orbitList_cons_tail W.M.φ d]
  simp only [List.map_cons, List.flatten_cons]
  exact List.prefix_append _ _

lemma wlab_prefix_wordInv_faceWord {n : ℕ} {R : List (Word n)} (W : WeightedMap R) (e : W.M.D) :
    W.wlab e <+: wordInv (W.faceWord (W.M.φ (W.M.α e))) := by
  unfold faceWord
  rw [orbitList_apply_eq_tail_append W.M.φ (W.M.α e), List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, wordInv_append, W.hwlab_α e, wordInv_wordInv]
  exact List.prefix_append _ _

/-- Every interior dart of a `WeightedMap R` carries a piece relative to `R`. -/
lemma interior_isPiece {n : ℕ} {R : List (Word n)} (W : WeightedMap R) {e : W.M.D}
    (he : ¬ W.M.φ.SameCycle W.d₀ e) (hαe : ¬ W.M.φ.SameCycle W.d₀ (W.M.α e)) :
    IsPiece R (W.wlab e) := by
  have hr1 : W.faceWord e ∈ Symmetrized R := W.hinner e he
  have hφαe : ¬ W.M.φ.SameCycle W.d₀ (W.M.φ (W.M.α e)) := fun h ↦
    hαe (h.trans (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))
  have hr2 : wordInv (W.faceWord (W.M.φ (W.M.α e))) ∈ Symmetrized R :=
    symmetrized_inv (W.hinner (W.M.φ (W.M.α e)) hφαe)
  exact ⟨W.faceWord e, hr1, wordInv (W.faceWord (W.M.φ (W.M.α e))), hr2,
    W.hred e he hαe, W.wlab_prefix_faceWord e, W.wlab_prefix_wordInv_faceWord e⟩

/-- Under `C'(λ)`, every interior dart `e` has `|wlab e| < λ |faceWord e|`. -/
lemma interior_len_lt {n : ℕ} {R : List (Word n)} {lam : ℚ} (hcp : SatisfiesCPrime R lam)
    (W : WeightedMap R) {e : W.M.D}
    (he : ¬ W.M.φ.SameCycle W.d₀ e) (hαe : ¬ W.M.φ.SameCycle W.d₀ (W.M.α e)) :
    ((W.wlab e).length : ℚ) < lam * ((W.faceWord e).length : ℚ) :=
  hcp.2.2 (W.faceWord e) (W.hinner e he) (W.wlab e) (W.interior_isPiece he hαe)
    (W.wlab_prefix_faceWord e)

/-- Lift a reduced `VKDiagram R` to a `WeightedMap R` with single-letter dart labels. -/
def ofReducedVK {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (hred : Δ.IsReduced) :
    WeightedMap R where
  M := Δ.M
  hP := Δ.hP
  hC := Δ.hC
  d₀ := Δ.d₀
  wlab := fun d ↦ [Δ.lab d]
  hwlab_ne := fun _ ↦ List.cons_ne_nil _ _
  hwlab_α := fun d ↦ by simp [wordInv, invLetter, Δ.hlab_α d]
  hdeg2 := hred.1
  hinner := fun d hd ↦ by
    have hfl : ∀ l : List Δ.M.D, (l.map (fun x ↦ [Δ.lab x])).flatten = l.map Δ.lab := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [hfl]
    exact Δ.hinner d hd
  hred := fun e he hαe ↦ by
    have hfl : ∀ l : List Δ.M.D, (l.map (fun x ↦ [Δ.lab x])).flatten = l.map Δ.lab := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [hfl, hfl]
    exact hred.2 e he hαe

lemma ofReducedVK_faceWord {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (hred : Δ.IsReduced)
    (d : Δ.M.D) : (ofReducedVK Δ hred).faceWord d = Δ.faceWord d := by
  unfold faceWord ofReducedVK VKDiagram.faceWord
  dsimp only
  have hfl : ∀ l : List Δ.M.D, (l.map (fun x ↦ [Δ.lab x])).flatten = l.map Δ.lab := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  exact hfl _

/-! ### Section 2: Contracting Non-Base Degree-2 Vertices -/

/-- No bridge on the outer face `f_∞`. -/
def NoOuterBridge {n : ℕ} {R : List (Word n)} (W : WeightedMap R) : Prop :=
  ∀ d : W.M.D, W.M.φ.SameCycle W.d₀ d → ¬ W.M.φ.SameCycle W.d₀ (W.M.α d)

/-- The outer face `f_∞` visits every vertex at most once (simple boundary). -/
def SimpleOuter {n : ℕ} {R : List (Word n)} (W : WeightedMap R) : Prop :=
  ∀ a b : W.M.D, W.M.φ.SameCycle W.d₀ a → W.M.φ.SameCycle W.d₀ b →
    W.M.σ.SameCycle a b → a = b

/-- Helper: contracting a list by absorbing `x` into its predecessor `p_x` and `y` into its
predecessor `p_y` preserves `flatten` whenever `x` is always preceded by `p_x` and `y` by `p_y`. -/
private lemma flatten_contract_pair {α : Type*} [DecidableEq α] {β : Type*}
    (x y px py : α) (_hxy : y ≠ x) (hpx_x : px ≠ x) (hpx_y : px ≠ y)
    (hpy_x : py ≠ x) (hpy_y : py ≠ y) (hpx_py : px ≠ py)
    (w : α → List β) :
    let w' : α → List β := fun a ↦
      if a = px then w px ++ w y else if a = py then w py ++ w x else w a
    ∀ (l : List α),
      (∀ i (hi : i < l.length), l[i]'hi = y →
        ∃ (hi' : 0 < i), l[i - 1]'(by omega) = px) →
      (∀ i (hi : i < l.length), l[i]'hi = x →
        ∃ (hi' : 0 < i), l[i - 1]'(by omega) = py) →
      (∀ i (hi : i < l.length), l[i]'hi = px →
        ∃ (hi' : i + 1 < l.length), l[i + 1]'hi' = y) →
      (∀ i (hi : i < l.length), l[i]'hi = py →
        ∃ (hi' : i + 1 < l.length), l[i + 1]'hi' = x) →
      ((l.filter (fun d ↦ d ≠ x ∧ d ≠ y)).map w').flatten = (l.map w).flatten := by
  intro w' l
  suffices ∀ (k : ℕ) (l : List α), l.length = k →
      (∀ i (hi : i < l.length), l[i]'hi = y →
        ∃ (hi' : 0 < i), l[i - 1]'(by omega) = px) →
      (∀ i (hi : i < l.length), l[i]'hi = x →
        ∃ (hi' : 0 < i), l[i - 1]'(by omega) = py) →
      (∀ i (hi : i < l.length), l[i]'hi = px →
        ∃ (hi' : i + 1 < l.length), l[i + 1]'hi' = y) →
      (∀ i (hi : i < l.length), l[i]'hi = py →
        ∃ (hi' : i + 1 < l.length), l[i + 1]'hi' = x) →
      ((l.filter (fun d ↦ d ≠ x ∧ d ≠ y)).map w').flatten = (l.map w).flatten from
    this l.length l rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih_len =>
    intro l hlen hy_prev hx_prev hpx_next hpy_next
    have ih : ∀ l' : List α, l'.length < l.length →
        (∀ i (hi : i < l'.length), l'[i]'hi = y →
          ∃ (hi' : 0 < i), l'[i - 1]'(by omega) = px) →
        (∀ i (hi : i < l'.length), l'[i]'hi = x →
          ∃ (hi' : 0 < i), l'[i - 1]'(by omega) = py) →
        (∀ i (hi : i < l'.length), l'[i]'hi = px →
          ∃ (hi' : i + 1 < l'.length), l'[i + 1]'hi' = y) →
        (∀ i (hi : i < l'.length), l'[i]'hi = py →
          ∃ (hi' : i + 1 < l'.length), l'[i + 1]'hi' = x) →
        ((l'.filter (fun d ↦ d ≠ x ∧ d ≠ y)).map w').flatten = (l'.map w).flatten :=
      fun l' hlt ↦ ih_len l'.length (hlen ▸ hlt) l' rfl
    rcases l with _ | ⟨a, rest⟩
    · simp
    · by_cases hax : a = x
      · exfalso
        obtain ⟨hpos, _⟩ := hx_prev 0 (by simp) hax
        omega
      · by_cases hay : a = y
        · exfalso
          obtain ⟨hpos, _⟩ := hy_prev 0 (by simp) hay
          omega
        · by_cases hapx : a = px
          · subst a
            obtain ⟨h1, hget1⟩ := hpx_next 0 (by simp) rfl
            rcases rest with _ | ⟨b, rest'⟩
            · simp at h1
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hget1
              subst b
              have hlen_lt : rest'.length < (px :: y :: rest').length := by simp
              have hsub := ih rest' hlen_lt
                (fun i hi hyi ↦ by
                  obtain ⟨hpos, hprev⟩ := hy_prev (i + 2) (by simp; omega) (by simpa using hyi)
                  by_cases hi0 : i = 0
                  · subst hi0; simp at hprev; exact absurd hprev.symm hpx_y
                  · exact ⟨by omega, by
                      have hidx : i + 2 - 1 = (i - 1) + 2 := by omega
                      simpa [hidx] using hprev⟩)
                (fun i hi hxi ↦ by
                  obtain ⟨hpos, hprev⟩ := hx_prev (i + 2) (by simp; omega) (by simpa using hxi)
                  by_cases hi0 : i = 0
                  · subst hi0; simp at hprev; exact absurd hprev.symm hpy_y
                  · exact ⟨by omega, by
                      have hidx : i + 2 - 1 = (i - 1) + 2 := by omega
                      simpa [hidx] using hprev⟩)
                (fun i hi hpxi ↦ by
                  obtain ⟨hpos, hnext⟩ := hpx_next (i + 2) (by simp; omega) (by simpa using hpxi)
                  exact ⟨by simp at hpos; omega, by simpa using hnext⟩)
                (fun i hi hpyi ↦ by
                  obtain ⟨hpos, hnext⟩ := hpy_next (i + 2) (by simp; omega) (by simpa using hpyi)
                  exact ⟨by simp at hpos; omega, by simpa using hnext⟩)
              simp only [List.filter_cons, decide_eq_true_iff, ne_eq, hpx_x, hpx_y,
                not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false, and_false,
                List.map_cons,
                List.flatten_cons, w', List.append_assoc, hsub]
          · by_cases hapy : a = py
            · subst a
              obtain ⟨h1, hget1⟩ := hpy_next 0 (by simp) rfl
              rcases rest with _ | ⟨b, rest'⟩
              · simp at h1
              · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hget1
                subst b
                have hlen_lt : rest'.length < (py :: x :: rest').length := by simp
                have hsub := ih rest' hlen_lt
                  (fun i hi hyi ↦ by
                    obtain ⟨hpos, hprev⟩ := hy_prev (i + 2) (by simp; omega) (by simpa using hyi)
                    by_cases hi0 : i = 0
                    · subst hi0; simp at hprev; exact absurd hprev.symm hpx_x
                    · exact ⟨by omega, by
                        have hidx : i + 2 - 1 = (i - 1) + 2 := by omega
                        simpa [hidx] using hprev⟩)
                  (fun i hi hxi ↦ by
                    obtain ⟨hpos, hprev⟩ := hx_prev (i + 2) (by simp; omega) (by simpa using hxi)
                    by_cases hi0 : i = 0
                    · subst hi0; simp at hprev; exact absurd hprev.symm hpy_x
                    · exact ⟨by omega, by
                        have hidx : i + 2 - 1 = (i - 1) + 2 := by omega
                        simpa [hidx] using hprev⟩)
                  (fun i hi hpxi ↦ by
                    obtain ⟨hpos, hnext⟩ := hpx_next (i + 2) (by simp; omega) (by simpa using hpxi)
                    exact ⟨by simp at hpos; omega, by simpa using hnext⟩)
                  (fun i hi hpyi ↦ by
                    obtain ⟨hpos, hnext⟩ := hpy_next (i + 2) (by simp; omega) (by simpa using hpyi)
                    exact ⟨by simp at hpos; omega, by simpa using hnext⟩)
                simp only [List.filter_cons, decide_eq_true_iff, ne_eq, hpy_x, hpy_y,
                  not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false, false_and,
                  List.map_cons, List.flatten_cons, w', hpx_py.symm, List.append_assoc, hsub]
            · have hlen_lt : rest.length < (a :: rest).length := by simp
              have hsub := ih rest hlen_lt
                (fun i hi hyi ↦ by
                  obtain ⟨hpos, hprev⟩ := hy_prev (i + 1) (by simp; omega) (by simpa using hyi)
                  by_cases hi0 : i = 0
                  · subst hi0; exact absurd (by simpa using hprev) hapx
                  · exact ⟨by omega, by
                      have hidx : i + 1 - 1 = (i - 1) + 1 := by omega
                      simpa [hidx] using hprev⟩)
                (fun i hi hxi ↦ by
                  obtain ⟨hpos, hprev⟩ := hx_prev (i + 1) (by simp; omega) (by simpa using hxi)
                  by_cases hi0 : i = 0
                  · subst hi0; exact absurd (by simpa using hprev) hapy
                  · exact ⟨by omega, by
                      have hidx : i + 1 - 1 = (i - 1) + 1 := by omega
                      simpa [hidx] using hprev⟩)
                (fun i hi hpxi ↦ by
                  obtain ⟨hpos, hnext⟩ := hpx_next (i + 1) (by simp; omega) (by simpa using hpxi)
                  exact ⟨by simp at hpos; omega, by simpa using hnext⟩)
                (fun i hi hpyi ↦ by
                  obtain ⟨hpos, hnext⟩ := hpy_next (i + 1) (by simp; omega) (by simpa using hpyi)
                  exact ⟨by simp at hpos; omega, by simpa using hnext⟩)
              simp only [List.filter_cons, decide_eq_true_iff, ne_eq, hax, hay, not_false_eq_true,
                and_self, ↓reduceIte, List.map_cons, List.flatten_cons, w', hapx, hapy, hsub]

/-- Contract one degree-2 vertex `{x, W.M.σ x}` disjoint from `W.d₀`'s vertex, preserving
`WeightedMap R`, `faceWord W.d₀` identically, `NoOuterBridge`, and `SimpleOuter`, while decreasing
`|M.D|` by `2`. -/
lemma contractDeg2_step {n : ℕ} {R : List (Word n)} (W : WeightedMap R)
    (hnb : W.NoOuterBridge) (hsimp : W.SimpleOuter)
    (x : W.M.D) (hdeg : orbitLen W.M.σ x = 2) (hnot_d0 : ¬ W.M.σ.SameCycle W.d₀ x) :
    ∃ W' : WeightedMap R,
      Fintype.card W'.M.D + 2 = Fintype.card W.M.D ∧
      W'.faceWord W'.d₀ = W.faceWord W.d₀ ∧
      W'.NoOuterBridge ∧ W'.SimpleOuter := by
  classical
  set y := W.M.σ x
  have h1 : W.M.σ x ≠ x := fun h ↦ by
    have := (orbitLen_eq_one_iff W.M.σ x).mpr h; omega
  have h2 : W.M.σ (W.M.σ x) = x := by
    have := pow_orbitLen_eq W.M.σ x
    rw [hdeg, pow_two, Perm.mul_apply] at this
    exact this
  have h3 : W.M.σ x ≠ W.M.α x := by
    intro hloop
    -- `{x, W.M.α x}` is closed under `α` and `σ`, so by connectivity `W.d₀ ∈ {x, W.M.α x}`,
    -- contradicting `¬ W.M.σ.SameCycle W.d₀ x`!
    have hσαx : W.M.σ (W.M.α x) = x := by rw [← hloop]; exact h2
    have hcomp_eq : ∀ a, W.M.SameComp x a → a = x ∨ a = W.M.α x := by
      intro a ha
      have hP : ∀ u v, W.M.SameComp u v →
          ((u = x ∨ u = W.M.α x) ↔ (v = x ∨ v = W.M.α x)) := by
        intro u v huv; induction huv with
        | rel p q hpq =>
          rcases hpq with rfl | rfl
          · constructor
            · rintro (rfl | rfl)
              · exact Or.inr rfl
              · exact Or.inl (W.M.α_invol x)
            · rintro (h | h)
              · exact Or.inr (W.M.α.injective (h.trans (W.M.α_invol x).symm))
              · exact Or.inl (W.M.α.injective h)
          · constructor
            · rintro (rfl | rfl)
              · exact Or.inr hloop
              · exact Or.inl hσαx
            · rintro (h | h)
              · exact Or.inr (W.M.σ.injective (h.trans hσαx.symm))
              · exact Or.inl (W.M.σ.injective (h.trans hloop.symm))
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hP x a ha).mp (Or.inl rfl)
    obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp W.hC
    have hsc0 : W.M.SameComp x W.d₀ := Quotient.exact ((hq0 _).trans (hq0 _).symm)
    rcases hcomp_eq W.d₀ hsc0 with h | h
    · exact hnot_d0 (h ▸ Perm.SameCycle.rfl)
    · exact hnot_d0 (h ▸ hloop ▸ (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).symm)
  set K := contractDeg2 W.M x h1 h2 h3
  obtain ⟨hKP, hKC, _, _, hK_orbφ, hK_orbσ⟩ := contractDeg2_props W.M W.hP W.hC x h1 h2 h3
  have hd0_ne_x : W.d₀ ≠ x := fun h ↦ hnot_d0 (h ▸ Perm.SameCycle.rfl)
  have hd0_ne_y : W.d₀ ≠ y := fun h ↦
    hnot_d0 (h ▸ (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).symm)
  let d₀' : K.D := ⟨⟨W.d₀, hd0_ne_x⟩, fun h ↦ hd0_ne_y (congrArg Subtype.val h)⟩
  let wlab' : K.D → Word n := fun z ↦
    if z.1.1 = W.M.α x then W.wlab (W.M.α x) ++ W.wlab y
    else if z.1.1 = W.M.α y then W.wlab (W.M.α y) ++ W.wlab x
    else W.wlab z.1.1
  have hαy_ne_x : W.M.α y ≠ x := fun h ↦ h3 (by
    have := congrArg W.M.α h; rw [W.M.α_invol] at this; exact this)
  have hαx_ne_αy : W.M.α x ≠ W.M.α y := fun h ↦ h1 (W.M.α.injective h).symm
  have hwlab'_ne : ∀ z : K.D, wlab' z ≠ [] := by
    intro z; dsimp only [wlab']; split_ifs
    · simp [W.hwlab_ne]
    · simp [W.hwlab_ne]
    · exact W.hwlab_ne z.1.1
  have hwlab'_α : ∀ z : K.D, wlab' (K.α z) = wordInv (wlab' z) := by
    intro z; dsimp only [wlab']
    rw [contractDeg2_α_val]
    by_cases hz1 : z.1.1 = W.M.α x
    · simp only [hz1, ↓reduceIte, hαx_ne_αy.symm, y]
      rw [wordInv_append, W.hwlab_α (W.M.σ x), W.hwlab_α x, wordInv_wordInv]
    · by_cases hz2 : z.1.1 = W.M.α y
      · simp only [hz2, hαx_ne_αy.symm, ↓reduceIte, y]
        rw [wordInv_append, W.hwlab_α x, W.hwlab_α (W.M.σ x), wordInv_wordInv]
      · have hαz1 : W.M.α z.1.1 ≠ W.M.α x := fun h ↦ z.1.2 (W.M.α.injective h)
        have hαz2 : W.M.α z.1.1 ≠ W.M.α y := fun h ↦ z.2 (Subtype.ext (W.M.α.injective h))
        simp only [hz1, hz2, hαz1, hαz2, ↓reduceIte, y]
        exact W.hwlab_α z.1.1
  have hφ_αx : W.M.φ (W.M.α x) = y := by simp [CombMap.φ, W.M.α_invol, y]
  have hφ_αy : W.M.φ (W.M.α y) = x := by simp [CombMap.φ, W.M.α_invol, y, h2]
  have hface_eq : ∀ z : K.D, ((orbitList K.φ z).map wlab').flatten = W.faceWord z.1.1 := by
    intro z
    let g : W.M.D → Word n := fun a ↦
      if a = W.M.α x then W.wlab (W.M.α x) ++ W.wlab y
      else if a = W.M.α y then W.wlab (W.M.α y) ++ W.wlab x
      else W.wlab a
    have hmap_eq : (orbitList K.φ z).map wlab' =
        ((orbitList K.φ z).map (fun t : K.D ↦ t.1.1)).map g := by
      rw [List.map_map]; rfl
    rw [hmap_eq, hK_orbφ z]
    set l := orbitList W.M.φ z.1.1
    have hflat := flatten_contract_pair x y (W.M.α x) (W.M.α y) h1 (W.M.α_ne x) h3.symm
      hαy_ne_x (W.M.α_ne y) hαx_ne_αy W.wlab l
      (fun i hi hyi ↦ by
        have hget := orbitList_getElem W.M.φ z.1.1 i hi
        have hne0 : i ≠ 0 := by
          intro hi0; subst hi0; simp only [pow_zero, Perm.coe_one, id_eq] at hget
          exact z.2 (Subtype.ext (hget.symm.trans hyi))
        refine ⟨by omega, ?_⟩
        rw [orbitList_getElem]
        apply W.M.φ.injective
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), ← hget, hyi, hφ_αx])
      (fun i hi hxi ↦ by
        have hget := orbitList_getElem W.M.φ z.1.1 i hi
        have hne0 : i ≠ 0 := by
          intro hi0; subst hi0; simp only [pow_zero, Perm.coe_one, id_eq] at hget
          exact z.1.2 (hget.symm.trans hxi)
        refine ⟨by omega, ?_⟩
        rw [orbitList_getElem]
        apply W.M.φ.injective
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), ← hget, hxi, hφ_αy])
      (fun i hi hpxi ↦ by
        have hget := orbitList_getElem W.M.φ z.1.1 i hi
        have hlt_len : i + 1 < l.length := by
          by_contra hge
          have heq_len : i + 1 = orbitLen W.M.φ z.1.1 := by
            rw [orbitList_length] at hi hge; omega
          have hpow1 : (W.M.φ ^ (i + 1)) z.1.1 = z.1.1 := by rw [heq_len, pow_orbitLen_eq]
          rw [pow_succ', Perm.mul_apply, ← hget, hpxi, hφ_αx] at hpow1
          exact z.2 (Subtype.ext hpow1.symm)
        refine ⟨hlt_len, ?_⟩
        rw [orbitList_getElem, pow_succ', Perm.mul_apply, ← hget, hpxi, hφ_αx])
      (fun i hi hpyi ↦ by
        have hget := orbitList_getElem W.M.φ z.1.1 i hi
        have hlt_len : i + 1 < l.length := by
          by_contra hge
          have heq_len : i + 1 = orbitLen W.M.φ z.1.1 := by
            rw [orbitList_length] at hi hge; omega
          have hpow1 : (W.M.φ ^ (i + 1)) z.1.1 = z.1.1 := by rw [heq_len, pow_orbitLen_eq]
          rw [pow_succ', Perm.mul_apply, ← hget, hpyi, hφ_αy] at hpow1
          exact z.1.2 hpow1.symm
        refine ⟨hlt_len, ?_⟩
        rw [orbitList_getElem, pow_succ', Perm.mul_apply, ← hget, hpyi, hφ_αy])
    exact hflat
  have hK_φ_sc : ∀ a b : K.D, K.φ.SameCycle a b ↔ W.M.φ.SameCycle a.1.1 b.1.1 := fun a b ↦ by
    rw [contractDeg2_φ_eq]
    exact (sameCycle_deletePerm (deletePerm W.M.φ x) ⟨y, h1⟩ a b).trans
      (sameCycle_deletePerm W.M.φ x a.1 b.1)
  have hK_σ_sc : ∀ a b : K.D, K.σ.SameCycle a b ↔ W.M.σ.SameCycle a.1.1 b.1.1 := fun a b ↦
    (sameCycle_deletePerm (deletePerm W.M.σ x) ⟨y, h1⟩ a b).trans
      (sameCycle_deletePerm W.M.σ x a.1 b.1)
  -- Key identity: `K.φ (K.α e)` has the same `M.φ`-orbit and same `faceWord` as `M.φ (M.α e)`!
  have hK_φα_val : ∀ e : K.D, (K.φ (K.α e)).1.1 = W.M.φ (W.M.α e.1.1) ∨
      (e.1.1 = W.M.α x ∧ (K.φ (K.α e)).1.1 = W.M.φ x) ∨
      (e.1.1 = W.M.α y ∧ (K.φ (K.α e)).1.1 = W.M.φ y) := by
    intro e
    have hstep : (K.φ (K.α e)).1.1 =
        (if W.M.φ (K.α e).1.1 = x then
          if W.M.φ x = y then W.M.φ y else W.M.φ x
        else if W.M.φ (K.α e).1.1 = y then
          if W.M.φ y = x then W.M.φ x else W.M.φ y
        else W.M.φ (K.α e).1.1) := by
      have hKφ : K.φ = deletePerm (deletePerm W.M.φ x) ⟨y, h1⟩ := contractDeg2_φ_eq W.M x h1 h2 h3
      rw [hKφ]
      exact deletePerm2_val W.M.φ h1 (K.α e)
    rw [hstep, contractDeg2_α_val]
    have hφx_ne_x : W.M.φ x ≠ x := fun h ↦ hαy_ne_x (W.M.φ.injective (hφ_αy.trans h.symm))
    have hφx_ne_y : W.M.φ x ≠ y := fun h ↦ (W.M.α_ne x) (W.M.φ.injective (hφ_αx.trans h.symm))
    have hφy_ne_x : W.M.φ y ≠ x := fun h ↦ (W.M.α_ne y) (W.M.φ.injective (hφ_αy.trans h.symm))
    have hφy_ne_y : W.M.φ y ≠ y := fun h ↦ h3 (W.M.φ.injective (h.trans hφ_αx.symm))
    by_cases he1 : e.1.1 = W.M.α x
    · right; left; refine ⟨he1, ?_⟩
      simp only [he1, ↓reduceIte, y, hφ_αy, hφx_ne_y]
    · by_cases he2 : e.1.1 = W.M.α y
      · right; right; refine ⟨he2, ?_⟩
        simp only [he2, hαx_ne_αy.symm, ↓reduceIte, y, hφ_αx, h1, hφy_ne_x]
      · left
        have hφαe_ne_x : W.M.φ (W.M.α e.1.1) ≠ x := fun h ↦ by
          have : W.M.α e.1.1 = W.M.α y := W.M.φ.injective (h.trans hφ_αy.symm)
          exact e.2 (Subtype.ext (W.M.α.injective this))
        have hφαe_ne_y : W.M.φ (W.M.α e.1.1) ≠ y := fun h ↦ by
          have : W.M.α e.1.1 = W.M.α x := W.M.φ.injective (h.trans hφ_αx.symm)
          exact e.1.2 (W.M.α.injective this)
        simp only [he1, he2, ↓reduceIte, y, hφαe_ne_x, hφαe_ne_y]
  have hK_α_in : ∀ e : K.D, ¬ K.φ.SameCycle d₀' (K.α e) → ¬ W.M.φ.SameCycle W.d₀ (W.M.α e.1.1) := by
    intro e hnot hsc
    apply hnot
    rw [hK_φ_sc, contractDeg2_α_val]
    by_cases he1 : e.1.1 = W.M.α x
    · simp only [he1, ↓reduceIte]
      rw [he1, W.M.α_invol] at hsc
      exact hsc.trans (Perm.SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]; exact hφ_αy⟩)
    · by_cases he2 : e.1.1 = W.M.α y
      · simp only [he2, hαx_ne_αy.symm, ↓reduceIte, y]
        rw [he2, W.M.α_invol] at hsc
        exact hsc.trans (Perm.SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]; exact hφ_αx⟩)
      · simp only [he1, he2, ↓reduceIte, y]
        exact hsc
  let W' : WeightedMap R :=
    { M := K
      hP := hKP
      hC := hKC
      d₀ := d₀'
      wlab := wlab'
      hwlab_ne := hwlab'_ne
      hwlab_α := hwlab'_α
      hdeg2 := fun z ↦ by rw [hK_orbσ z]; exact W.hdeg2 z.1.1
      hinner := fun z hz ↦ by
        rw [hface_eq z]
        exact W.hinner z.1.1 (fun h ↦ hz ((hK_φ_sc d₀' z).mpr h))
      hred := fun e he hαe ↦ by
        rw [hface_eq e, hface_eq (K.φ (K.α e))]
        have heM : ¬ W.M.φ.SameCycle W.d₀ e.1.1 := fun h ↦ he ((hK_φ_sc d₀' e).mpr h)
        have hαeM : ¬ W.M.φ.SameCycle W.d₀ (W.M.α e.1.1) := hK_α_in e hαe
        rcases hK_φα_val e with hval | ⟨he1, hval⟩ | ⟨he2, hval⟩
        · rw [hval]; exact W.hred e.1.1 heM hαeM
        · rw [hval]
          have h1' : W.M.φ (W.M.α e.1.1) = W.M.φ x := by rw [he1, W.M.α_invol]
          rw [← h1']; exact W.hred e.1.1 heM hαeM
        · rw [hval]
          have h2' : W.M.φ (W.M.α e.1.1) = W.M.φ y := by rw [he2, W.M.α_invol]
          rw [← h2']; exact W.hred e.1.1 heM hαeM }
  refine ⟨W', contractDeg2_card W.M x h1 h2 h3, hface_eq d₀', ?_, ?_⟩
  · -- `W'.NoOuterBridge`
    intro z hz hαz
    have hzM : W.M.φ.SameCycle W.d₀ z.1.1 := (hK_φ_sc d₀' z).mp hz
    have hαzM : W.M.φ.SameCycle W.d₀ (K.α z).1.1 := (hK_φ_sc d₀' (K.α z)).mp hαz
    rw [contractDeg2_α_val] at hαzM
    by_cases hz1 : z.1.1 = W.M.α x
    · simp only [hz1, ↓reduceIte] at hαzM
      have hx_out : W.M.φ.SameCycle W.d₀ x :=
        hαzM.trans ⟨(1 : ℤ), by rw [zpow_one]; exact hφ_αy⟩
      rw [hz1] at hzM
      exact hnb x hx_out hzM
    · by_cases hz2 : z.1.1 = W.M.α y
      · simp only [hz2, hαx_ne_αy.symm, ↓reduceIte, y] at hαzM
        have hy_out : W.M.φ.SameCycle W.d₀ y :=
          hαzM.trans ⟨(1 : ℤ), by rw [zpow_one]; exact hφ_αx⟩
        rw [hz2] at hzM
        exact hnb y hy_out hzM
      · simp only [hz1, hz2, ↓reduceIte, y] at hαzM
        exact hnb z.1.1 hzM hαzM
  · -- `W'.SimpleOuter`
    intro a b ha hb hσ
    apply Subtype.ext; apply Subtype.ext
    exact hsimp a.1.1 b.1.1 ((hK_φ_sc d₀' a).mp ha) ((hK_φ_sc d₀' b).mp hb)
      ((hK_σ_sc a b).mp hσ)

/-- Contract all degree-2 vertices disjoint from `W.d₀`'s vertex, yielding a map where every
non-base vertex has degree `≥ 3` and `faceWord d₀` is preserved identically. -/
theorem contractAllDeg2 {n : ℕ} {R : List (Word n)} :
    ∀ (m : ℕ) (W : WeightedMap R), Fintype.card W.M.D = m →
      W.NoOuterBridge → W.SimpleOuter →
      ∃ W' : WeightedMap R,
        W'.faceWord W'.d₀ = W.faceWord W.d₀ ∧
        W'.NoOuterBridge ∧ W'.SimpleOuter ∧
        (∀ z : W'.M.D, ¬ W'.M.σ.SameCycle W'.d₀ z → 3 ≤ orbitLen W'.M.σ z) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W hm hnb hsimp
    by_cases hex : ∃ x : W.M.D, orbitLen W.M.σ x = 2 ∧ ¬ W.M.σ.SameCycle W.d₀ x
    · obtain ⟨x, hdeg, hnot⟩ := hex
      obtain ⟨W₁, hcard, hfw, hnb1, hsimp1⟩ := W.contractDeg2_step hnb hsimp x hdeg hnot
      obtain ⟨W', hfw', hnb', hsimp', hdeg3⟩ :=
        ih (Fintype.card W₁.M.D) (by omega) W₁ rfl hnb1 hsimp1
      exact ⟨W', hfw'.trans hfw, hnb', hsimp', hdeg3⟩
    · push Not at hex
      refine ⟨W, rfl, hnb, hsimp, fun z hz ↦ ?_⟩
      have h2 := W.hdeg2 z
      have hne2 : orbitLen W.M.σ z ≠ 2 := fun h ↦ hz (hex z h)
      omega

/-! ### Section 3: Lyndon's Curvature Identity and Simple-Boundary Greendlinger -/

/-- Number of exterior darts on `d`'s face (darts `x` with `M.α x` on `d₀`'s face). -/
noncomputable def extCount (M : CombMap) (d₀ d : M.D) : ℕ := by
  classical exact ((orbitList M.φ d).filter (fun x ↦ decide (M.φ.SameCycle d₀ (M.α x)))).length

/-- Number of interior darts on `d`'s face (darts `x` with `M.α x` NOT on `d₀`'s face). -/
noncomputable def intCount (M : CombMap) (d₀ d : M.D) : ℕ := by
  classical exact ((orbitList M.φ d).filter (fun x ↦ decide (¬ M.φ.SameCycle d₀ (M.α x)))).length

lemma extCount_add_intCount (M : CombMap) (d₀ d : M.D) :
    extCount M d₀ d + intCount M d₀ d = orbitLen M.φ d := by
  classical
  unfold extCount intCount
  have hconv : (orbitList M.φ d).filter (fun x ↦ decide (¬ M.φ.SameCycle d₀ (M.α x))) =
      (orbitList M.φ d).filter (fun x ↦ !decide (M.φ.SameCycle d₀ (M.α x))) :=
    List.filter_congr fun x _ ↦ by simp
  rw [hconv]
  have hlen : ∀ (l : List M.D) (p : M.D → Bool),
      (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
    intro l p; induction l with
    | nil => rfl
    | cons a t ih =>
      cases hp : p a <;> simp [hp] <;> omega
  rw [hlen, orbitList_length]

lemma extCount_eq_card_filter (M : CombMap) (d₀ d : M.D) :
    extCount M d₀ d =
      @Finset.card M.D (Finset.univ.filter fun x ↦
        @Decidable.decide (M.φ.SameCycle d x ∧ M.φ.SameCycle d₀ (M.α x))
          (Classical.propDecidable _)) := by
  classical
  unfold extCount
  rw [← List.toFinset_card_of_nodup ((orbitList_nodup M.φ d).filter _)]
  congr 1
  ext x
  simp [mem_orbitList_iff_sameCycle]

lemma sum_extCount_inner (M : CombMap) (d₀ : M.D)
    (hnb : ∀ d : M.D, M.φ.SameCycle d₀ d → ¬ M.φ.SameCycle d₀ (M.α d))
    [Fintype (Quotient (Perm.SameCycle.setoid M.φ))]
    [DecidableEq (Quotient (Perm.SameCycle.setoid M.φ))] :
    ∑ f ∈ Finset.univ.erase (Quotient.mk (Perm.SameCycle.setoid M.φ) d₀),
        extCount M d₀ f.out = orbitLen M.φ d₀ := by
  classical
  set q₀ : Quotient (Perm.SameCycle.setoid M.φ) := Quotient.mk _ d₀
  have h1 : ∑ f ∈ Finset.univ.erase q₀, extCount M d₀ f.out =
      (Finset.univ.filter fun x : M.D ↦ M.φ.SameCycle d₀ (M.α x)).card := by
    have hdisj : ∀ f ∈ Finset.univ.erase q₀,
        extCount M d₀ f.out =
          (Finset.univ.filter fun x : M.D ↦
            Quotient.mk (Perm.SameCycle.setoid M.φ) x = f ∧ M.φ.SameCycle d₀ (M.α x)).card := by
      intro f _
      rw [extCount_eq_card_filter]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have hq : Quotient.mk (Perm.SameCycle.setoid M.φ) x =
            Quotient.mk (Perm.SameCycle.setoid M.φ) f.out := Quotient.sound h1.symm
        rwa [Quotient.out_eq] at hq
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have hq : Quotient.mk (Perm.SameCycle.setoid M.φ) f.out =
            Quotient.mk (Perm.SameCycle.setoid M.φ) x := by rw [Quotient.out_eq, h1]
        exact Quotient.exact hq
    rw [Finset.sum_congr rfl hdisj]
    have hbi : (Finset.univ.filter fun x : M.D ↦ M.φ.SameCycle d₀ (M.α x)) =
        (Finset.univ.erase q₀).biUnion (fun f ↦
          Finset.univ.filter fun x : M.D ↦
            Quotient.mk (Perm.SameCycle.setoid M.φ) x = f ∧ M.φ.SameCycle d₀ (M.α x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase]
      constructor
      · intro hx
        refine ⟨Quotient.mk _ x, ⟨fun hq ↦ hnb x (Quotient.exact hq.symm) hx, trivial⟩, rfl, hx⟩
      · rintro ⟨_, _, _, hx⟩; exact hx
    rw [hbi, Finset.card_biUnion]
    intro f₁ _ f₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.1.symm.trans hx₂.1)
  rw [h1, orbitLen_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ M.α x) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
  · intro a _ b _ h; exact M.α.injective h
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨M.α y, by simp [M.α_invol, hy], M.α_invol y⟩

/-- Lyndon's combinatorial curvature identity on a bridge-free connected planar map:
`∑ v, (6 - 2 deg(v)) + ∑_{f ≠ f_∞} (6 - 2 E_ext(f) - E_int(f)) = 6`. -/
theorem lyndon_curvature_identity (M : CombMap) (hP : M.IsPlanar) (hC : M.numComps = 1)
    (d₀ : M.D) (hnb : ∀ d : M.D, M.φ.SameCycle d₀ d → ¬ M.φ.SameCycle d₀ (M.α d))
    [Fintype (Quotient (Perm.SameCycle.setoid M.σ))]
    [Fintype (Quotient (Perm.SameCycle.setoid M.φ))]
    [DecidableEq (Quotient (Perm.SameCycle.setoid M.φ))] :
    (∑ v : Quotient (Perm.SameCycle.setoid M.σ), (6 - 2 * (orbitLen M.σ v.out : ℤ))) +
      ∑ f ∈ Finset.univ.erase (Quotient.mk (Perm.SameCycle.setoid M.φ) d₀),
        (6 - 2 * (extCount M d₀ f.out : ℤ) - (intCount M d₀ f.out : ℤ)) = 6 := by
  classical
  set q₀ : Quotient (Perm.SameCycle.setoid M.φ) := Quotient.mk _ d₀
  have hsumV : ∑ v : Quotient (Perm.SameCycle.setoid M.σ), (orbitLen M.σ v.out : ℤ) =
      (Fintype.card M.D : ℤ) := by
    exact_mod_cast sum_orbitLen_eq_card M.σ
  have hsumF : ∑ f : Quotient (Perm.SameCycle.setoid M.φ), (orbitLen M.φ f.out : ℤ) =
      (Fintype.card M.D : ℤ) := by
    exact_mod_cast sum_orbitLen_eq_card M.φ
  have hq0_len : orbitLen M.φ q₀.out = orbitLen M.φ d₀ :=
    orbitLen_eq_of_sameCycle M.φ (Quotient.exact (Quotient.out_eq q₀))
  have hsumF_split : (orbitLen M.φ d₀ : ℤ) +
      ∑ f ∈ Finset.univ.erase q₀, (orbitLen M.φ f.out : ℤ) = (Fintype.card M.D : ℤ) := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid M.φ)))
      (fun f ↦ (orbitLen M.φ f.out : ℤ)) (Finset.mem_univ q₀)
    rw [hq0_len, hsumF] at h
    exact h
  have hsumExt : ∑ f ∈ Finset.univ.erase q₀, (extCount M d₀ f.out : ℤ) =
      (orbitLen M.φ d₀ : ℤ) := by
    exact_mod_cast sum_extCount_inner M d₀ hnb
  have hsum_ei : ∑ f ∈ Finset.univ.erase q₀,
      ((extCount M d₀ f.out : ℤ) + (intCount M d₀ f.out : ℤ)) =
      ∑ f ∈ Finset.univ.erase q₀, (orbitLen M.φ f.out : ℤ) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact_mod_cast extCount_add_intCount M d₀ f.out
  have hcardV : Fintype.card (Quotient (Perm.SameCycle.setoid M.σ)) = M.numVerts := by
    unfold CombMap.numVerts numOrbits; congr 1; exact Subsingleton.elim _ _
  have hcardF : Fintype.card (Quotient (Perm.SameCycle.setoid M.φ)) = M.numFaces := by
    unfold CombMap.numFaces numOrbits; congr 1; exact Subsingleton.elim _ _
  have hV_term : ∑ v : Quotient (Perm.SameCycle.setoid M.σ), (6 - 2 * (orbitLen M.σ v.out : ℤ)) =
      6 * (M.numVerts : ℤ) - 2 * (Fintype.card M.D : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, hsumV,
      nsmul_eq_mul, hcardV, mul_comm _ (6 : ℤ)]
  have hcard_erase : ((Finset.univ.erase q₀).card : ℤ) = (M.numFaces : ℤ) - 1 := by
    have hpos : 0 < M.numFaces := hcardF ▸ Fintype.card_pos_iff.mpr ⟨q₀⟩
    have hc : (Finset.univ.erase q₀).card = M.numFaces - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, hcardF]
    omega
  have hF_term : ∑ f ∈ Finset.univ.erase q₀,
      (6 - 2 * (extCount M d₀ f.out : ℤ) - (intCount M d₀ f.out : ℤ)) =
      6 * ((M.numFaces : ℤ) - 1) - (Fintype.card M.D : ℤ) := by
    have hrew : ∀ f ∈ Finset.univ.erase q₀,
        (6 - 2 * (extCount M d₀ f.out : ℤ) - (intCount M d₀ f.out : ℤ)) =
        6 - (extCount M d₀ f.out : ℤ) - ((extCount M d₀ f.out : ℤ) + (intCount M d₀ f.out : ℤ)) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hsumExt, hsum_ei, nsmul_eq_mul, mul_comm _ (6 : ℤ), hcard_erase]
    linarith
  have hEul : 2 * (M.numVerts : ℤ) - (Fintype.card M.D : ℤ) + 2 * (M.numFaces : ℤ) = 4 := by
    unfold CombMap.IsPlanar CombMap.eulerChar at hP
    rw [hC] at hP
    simp only [Nat.cast_one, mul_one] at hP
    linarith
  rw [hV_term, hF_term]
  linarith

/-- Consecutive exterior dart lemma: in a simple-boundary `WeightedMap` where every non-base
vertex has degree `≥ 3`, any inner dart `d` such that both `d` and `M.φ d` are exterior must
equal `M.α W.d₀`. -/
lemma consecutive_ext_eq_alpha_d0 {n : ℕ} {R : List (Word n)} (W : WeightedMap R)
    (hsimp : W.SimpleOuter)
    (hdeg3 : ∀ z : W.M.D, ¬ W.M.σ.SameCycle W.d₀ z → 3 ≤ orbitLen W.M.σ z)
    {d : W.M.D} (h1 : W.M.φ.SameCycle W.d₀ (W.M.α d))
    (h2 : W.M.φ.SameCycle W.d₀ (W.M.α (W.M.φ d))) :
    d = W.M.α W.d₀ := by
  set a := W.M.α d
  set b := W.M.φ (W.M.α (W.M.φ d))
  have hb_out : W.M.φ.SameCycle W.d₀ b :=
    h2.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
  have hb_eq : b = W.M.σ (W.M.σ a) := by
    change W.M.σ (W.M.α (W.M.α (W.M.φ d))) = W.M.σ (W.M.σ (W.M.α d))
    rw [W.M.α_invol]; rfl
  have hσ_ab : W.M.σ.SameCycle a b := by
    rw [hb_eq]; exact ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩
  have hab : a = b := hsimp a b h1 hb_out hσ_ab
  have hlen_le2 : orbitLen W.M.σ a ≤ 2 :=
    orbitLen_le_of_pow_eq W.M.σ a (by decide) (by rw [pow_two, Perm.mul_apply, ← hb_eq, ← hab])
  have hsc_d0 : W.M.σ.SameCycle W.d₀ a := by
    by_contra hnot
    have := hdeg3 a hnot
    omega
  have ha_d0 : a = W.d₀ := hsimp a W.d₀ h1 Perm.SameCycle.rfl hsc_d0.symm
  have := congrArg W.M.α ha_d0
  rw [W.M.α_invol] at this
  exact this

/-- Simple-boundary Greendlinger theorem: every bridge-free, simple-boundary `WeightedMap R`
satisfying `C'(λ)` (`λ ≤ 1/6`) has a contiguous subword `α` of `W.faceWord W.d₀` with
`α <+: r ∈ Symmetrized R` and `(1 - 3λ)|r| < |α|`. -/
theorem greendlinger_simple {n : ℕ} {R : List (Word n)} {lam : ℚ}
    (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam)
    (W₀ : WeightedMap R) (hnb₀ : W₀.NoOuterBridge) (hsimp₀ : W₀.SimpleOuter) :
    ∃ r ∈ Symmetrized R, ∃ p α s : Word n,
      W₀.faceWord W₀.d₀ = p ++ α ++ s ∧ α <+: r ∧
      (1 - 3 * lam) * (r.length : ℚ) < (α.length : ℚ) := by
  classical
  -- First contract all non-base degree-2 vertices while preserving `faceWord d₀` identically.
  obtain ⟨W, hfw_eq, hnb, hsimp, hdeg3⟩ :=
    contractAllDeg2 (Fintype.card W₀.M.D) W₀ rfl hnb₀ hsimp₀
  rw [← hfw_eq]
  -- Case 1: some inner face has `intCount = 0` (the whole outer face is a single relator).
  by_cases hex0 : ∃ d : W.M.D, ¬ W.M.φ.SameCycle W.d₀ d ∧ intCount W.M W.d₀ d = 0
  · obtain ⟨d, hd_in, hint0⟩ := hex0
    have hall_ext : ∀ x ∈ orbitList W.M.φ d, W.M.φ.SameCycle W.d₀ (W.M.α x) := by
      intro x hx
      by_contra hnot
      have hmem : x ∈ (orbitList W.M.φ d).filter
          (fun t ↦ decide (¬ W.M.φ.SameCycle W.d₀ (W.M.α t))) := by
        rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hx, hnot⟩
      have hpos : 0 < intCount W.M W.d₀ d := List.length_pos_of_mem hmem
      omega
    have hd_ext : W.M.φ.SameCycle W.d₀ (W.M.α d) :=
      hall_ext d ((mem_orbitList_iff_sameCycle W.M.φ d d).mpr Perm.SameCycle.rfl)
    have hφd_ext : W.M.φ.SameCycle W.d₀ (W.M.α (W.M.φ d)) :=
      hall_ext (W.M.φ d) ((mem_orbitList_iff_sameCycle W.M.φ d (W.M.φ d)).mpr
        (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
    have hd_eq : d = W.M.α W.d₀ := consecutive_ext_eq_alpha_d0 W hsimp hdeg3 hd_ext hφd_ext
    have hφd_eq : W.M.φ d = W.M.α W.d₀ := by
      have hφ2_ext : W.M.φ.SameCycle W.d₀ (W.M.α (W.M.φ (W.M.φ d))) :=
        hall_ext (W.M.φ (W.M.φ d)) ((mem_orbitList_iff_sameCycle _ _ _).mpr
          ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩)
      exact consecutive_ext_eq_alpha_d0 W hsimp hdeg3 hφd_ext hφ2_ext
    have hφd_fix : W.M.φ d = d := hφd_eq.trans hd_eq.symm
    -- Also `W.M.φ W.d₀ = W.d₀` (from `M.σ (M.α d) = d` and `orbitLen M.σ d₀ = 2`).
    have hφ_d0_fix : W.M.φ W.d₀ = W.d₀ := by
      have hσ_d0 : W.M.σ W.d₀ = W.M.α W.d₀ := by
        have : W.M.σ (W.M.α (W.M.α W.d₀)) = W.M.α W.d₀ := hd_eq ▸ hφd_fix
        rwa [W.M.α_invol] at this
      have hlen_le2 : orbitLen W.M.σ W.d₀ ≤ 2 := by
        have h1' : W.M.φ.SameCycle W.d₀ (W.M.φ W.d₀) :=
          Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
        have hσ_sc : W.M.σ.SameCycle W.d₀ (W.M.φ W.d₀) := by
          change W.M.σ.SameCycle W.d₀ (W.M.σ (W.M.α W.d₀))
          rw [← hσ_d0]; exact ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩
        have hfeq : W.M.φ W.d₀ = W.d₀ := hsimp _ _ h1' Perm.SameCycle.rfl hσ_sc.symm
        exact orbitLen_le_of_pow_eq W.M.σ W.d₀ (by decide)
          (by rw [pow_two, Perm.mul_apply, hσ_d0]; exact hfeq)
      have hlen2 : orbitLen W.M.σ W.d₀ = 2 := by have := W.hdeg2 W.d₀; omega
      have hpow2 := pow_orbitLen_eq W.M.σ W.d₀
      rw [hlen2, pow_two, Perm.mul_apply, hσ_d0] at hpow2
      exact hpow2
    have horb_d : orbitList W.M.φ d = [d] := by
      have hl : orbitLen W.M.φ d = 1 := (orbitLen_eq_one_iff W.M.φ d).mpr hφd_fix
      simp [orbitList, hl]
    have horb_d0 : orbitList W.M.φ W.d₀ = [W.d₀] := by
      have hl : orbitLen W.M.φ W.d₀ = 1 := (orbitLen_eq_one_iff W.M.φ W.d₀).mpr hφ_d0_fix
      simp [orbitList, hl]
    have hfw_d0_mem : W.faceWord W.d₀ ∈ Symmetrized R := by
      have h1 : W.faceWord W.d₀ = wordInv (W.faceWord d) := by
        unfold faceWord; rw [horb_d0, horb_d]; simp [hd_eq, W.hwlab_α, wordInv_wordInv]
      rw [h1]
      exact symmetrized_inv (W.hinner d hd_in)
    refine ⟨W.faceWord W.d₀, hfw_d0_mem, [], W.faceWord W.d₀, [], by simp, List.prefix_refl _, ?_⟩
    have hpos : (0 : ℚ) < ((W.faceWord W.d₀).length : ℚ) := by
      exact_mod_cast List.length_pos_iff.mpr (W.faceWord_ne_nil W.d₀)
    have hlam_pos : (0 : ℚ) < lam := hcp.1
    nlinarith
  · -- Case 2: every inner face has `1 ≤ intCount`.
    push Not at hex0
    set q₀ : Quotient (Perm.SameCycle.setoid W.M.φ) := Quotient.mk _ W.d₀
    set v₀ : Quotient (Perm.SameCycle.setoid W.M.σ) := Quotient.mk _ W.d₀
    -- Sum of vertex curvatures is at most `2` (every `v ≠ v₀` has deg `≥ 3`, `v₀` has deg `≥ 2`).
    have hV_le : ∑ v : Quotient (Perm.SameCycle.setoid W.M.σ),
        (6 - 2 * (orbitLen W.M.σ v.out : ℤ)) ≤ 2 := by
      have hsplit := Finset.add_sum_erase
        (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid W.M.σ)))
        (fun v ↦ (6 - 2 * (orbitLen W.M.σ v.out : ℤ))) (Finset.mem_univ v₀)
      rw [← hsplit]
      have hv0_le : 6 - 2 * (orbitLen W.M.σ v₀.out : ℤ) ≤ 2 := by
        have := W.hdeg2 v₀.out; omega
      have hrest_le : ∑ v ∈ Finset.univ.erase v₀,
          (6 - 2 * (orbitLen W.M.σ v.out : ℤ)) ≤ 0 := by
        refine Finset.sum_nonpos fun v hv ↦ ?_
        have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        have hnot : ¬ W.M.σ.SameCycle W.d₀ v.out := fun hsc ↦
          hne (by rw [← Quotient.out_eq v]; exact Quotient.sound hsc.symm)
        have := hdeg3 v.out hnot
        omega
      linarith
    have hcurv := lyndon_curvature_identity W.M W.hP W.hC W.d₀ hnb
    have hF_ge4 : 4 ≤ ∑ f ∈ Finset.univ.erase q₀,
        (6 - 2 * (extCount W.M W.d₀ f.out : ℤ) - (intCount W.M W.d₀ f.out : ℤ)) := by
      linarith
    -- Every inner face `f` with `extCount = 0` has `intCount ≥ 7`, hence curvature `≤ -1`.
    have hzero_curv : ∀ f ∈ Finset.univ.erase q₀, extCount W.M W.d₀ f.out = 0 →
        6 - 2 * (extCount W.M W.d₀ f.out : ℤ) - (intCount W.M W.d₀ f.out : ℤ) ≤ -1 := by
      intro f hf hext0
      have hf_in : ¬ W.M.φ.SameCycle W.d₀ f.out := fun hsc ↦
        (Finset.mem_erase.mp hf).1 (by rw [← Quotient.out_eq f]; exact Quotient.sound hsc.symm)
      have hall_int : ∀ x ∈ orbitList W.M.φ f.out, ¬ W.M.φ.SameCycle W.d₀ (W.M.α x) := by
        intro x hx hα
        have hmem : x ∈ (orbitList W.M.φ f.out).filter
            (fun t ↦ decide (W.M.φ.SameCycle W.d₀ (W.M.α t))) := by
          rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hx, hα⟩
        have hpos : 0 < extCount W.M W.d₀ f.out := List.length_pos_of_mem hmem
        omega
      have hlen_sum : ((W.faceWord f.out).length : ℚ) =
          ((orbitList W.M.φ f.out).map (fun x ↦ ((W.wlab x).length : ℚ))).sum := by
        unfold faceWord
        have hfl : ∀ l : List W.M.D,
            ((l.map W.wlab).flatten.length : ℚ) =
              (l.map (fun x ↦ ((W.wlab x).length : ℚ))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
              List.sum_cons, Nat.cast_add, ih]
        exact hfl _
      have hlt_sum : ((orbitList W.M.φ f.out).map (fun x ↦ ((W.wlab x).length : ℚ))).sum <
          ((orbitList W.M.φ f.out).length : ℚ) * (lam * ((W.faceWord f.out).length : ℚ)) := by
        have hlist : ∀ l : List W.M.D, l ≠ [] →
            (∀ x ∈ l, ((W.wlab x).length : ℚ) < lam * ((W.faceWord f.out).length : ℚ)) →
            (l.map (fun x ↦ ((W.wlab x).length : ℚ))).sum <
              (l.length : ℚ) * (lam * ((W.faceWord f.out).length : ℚ)) := by
          intro l; induction l with
          | nil => intro h; exact absurd rfl h
          | cons a t ih =>
            intro _ hall
            have ha := hall a (List.mem_cons_self ..)
            rcases t with _ | ⟨b, t'⟩
            · simpa using ha
            · have ht := ih (List.cons_ne_nil _ _) (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                Nat.cast_one] at ht ⊢
              linarith
        apply hlist _ (orbitList_ne_nil _ _)
        intro x hx
        have hsc : W.M.φ.SameCycle f.out x := (mem_orbitList_iff_sameCycle _ _ _).mp hx
        have hx_in : ¬ W.M.φ.SameCycle W.d₀ x := fun h ↦ hf_in (h.trans hsc.symm)
        have hlt := W.interior_len_lt hcp hx_in (hall_int x hx)
        rwa [W.faceWord_sameCycle_length hsc] at hlt
      rw [← hlen_sum, orbitList_length] at hlt_sum
      have hlen_pos : (0 : ℚ) < ((W.faceWord f.out).length : ℚ) := by
        exact_mod_cast List.length_pos_iff.mpr (W.faceWord_ne_nil f.out)
      have h1 : (1 : ℚ) < ((orbitLen W.M.φ f.out : ℕ) : ℚ) * lam := by
        nlinarith
      have hge7 : 7 ≤ orbitLen W.M.φ f.out := by
        by_contra hlt7
        have hle6 : ((orbitLen W.M.φ f.out : ℕ) : ℚ) ≤ 6 := by
          exact_mod_cast (show orbitLen W.M.φ f.out ≤ 6 by omega)
        have hlam_pos : (0 : ℚ) < lam := hcp.1
        nlinarith
      have hadd := extCount_add_intCount W.M W.d₀ f.out
      omega
    -- Every inner face `f` with `extCount ≥ 2` has curvature `≤ 0`, except possibly `[M.α d₀]`
    -- which has curvature `≤ 1`!
    set f₀ : Quotient (Perm.SameCycle.setoid W.M.φ) := Quotient.mk _ (W.M.α W.d₀)
    have hge2_curv : ∀ f ∈ Finset.univ.erase q₀, 2 ≤ extCount W.M W.d₀ f.out →
        6 - 2 * (extCount W.M W.d₀ f.out : ℤ) - (intCount W.M W.d₀ f.out : ℤ) ≤
          if f = f₀ then 1 else 0 := by
      intro f hf hext2
      -- Map each exterior dart `x` on `f` (`x ≠ M.α d₀`) injectively via `M.φ` to an interior dart!
      let S_ext : Finset W.M.D := Finset.univ.filter fun x ↦
        W.M.φ.SameCycle f.out x ∧ W.M.φ.SameCycle W.d₀ (W.M.α x)
      let S_int : Finset W.M.D := Finset.univ.filter fun x ↦
        W.M.φ.SameCycle f.out x ∧ ¬ W.M.φ.SameCycle W.d₀ (W.M.α x)
      have hcard_ext : S_ext.card = extCount W.M W.d₀ f.out := by
        rw [extCount_eq_card_filter]; congr 1; ext x; simp [S_ext]
      have hcard_int : S_int.card = intCount W.M W.d₀ f.out := by
        unfold intCount
        rw [← List.toFinset_card_of_nodup ((orbitList_nodup W.M.φ f.out).filter _)]
        congr 1; ext x; simp [S_int, mem_orbitList_iff_sameCycle]
      have hinj : (S_ext.erase (W.M.α W.d₀)).card ≤ S_int.card := by
        refine Finset.card_le_card_of_injOn W.M.φ ?_ (fun a _ b _ h ↦ W.M.φ.injective h)
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_erase, S_ext, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx
        simp only [Finset.mem_coe, S_int, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hx.2.1.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl), fun hφx ↦ ?_⟩
        exact hx.1 (consecutive_ext_eq_alpha_d0 W hsimp hdeg3 hx.2.2 hφx)
      rw [← hcard_ext, ← hcard_int]
      by_cases hff0 : f = f₀
      · simp only [hff0, ↓reduceIte]
        have h1 : S_ext.card - 1 ≤ (S_ext.erase (W.M.α W.d₀)).card := Finset.pred_card_le_card_erase
        omega
      · simp only [hff0, ↓reduceIte]
        have hnotmem : W.M.α W.d₀ ∉ S_ext := by
          intro hmem
          simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          apply hff0
          have : Quotient.mk (Perm.SameCycle.setoid W.M.φ) f.out = f₀ := Quotient.sound hmem.1
          rwa [Quotient.out_eq] at this
        rw [Finset.erase_eq_of_notMem hnotmem] at hinj
        omega
    -- Deduce existence of an inner face `f ≠ q₀` with `extCount = 1` and `intCount ≤ 3`!
    have hex_good : ∃ f ∈ Finset.univ.erase q₀,
        extCount W.M W.d₀ f.out = 1 ∧ intCount W.M W.d₀ f.out ≤ 3 := by
      by_contra hno
      push Not at hno
      have hle_each : ∀ f ∈ Finset.univ.erase q₀,
          6 - 2 * (extCount W.M W.d₀ f.out : ℤ) - (intCount W.M W.d₀ f.out : ℤ) ≤
            if f = f₀ then 1 else 0 := by
        intro f hf
        by_cases h0 : extCount W.M W.d₀ f.out = 0
        · have := hzero_curv f hf h0; split_ifs <;> omega
        · by_cases h1 : extCount W.M W.d₀ f.out = 1
          · have := hno f hf h1; split_ifs <;> omega
          · exact hge2_curv f hf (by omega)
      have hsum_le1 : ∑ f ∈ Finset.univ.erase q₀,
          (6 - 2 * (extCount W.M W.d₀ f.out : ℤ) - (intCount W.M W.d₀ f.out : ℤ)) ≤ 1 := by
        calc ∑ f ∈ Finset.univ.erase q₀,
              (6 - 2 * (extCount W.M W.d₀ f.out : ℤ) - (intCount W.M W.d₀ f.out : ℤ))
            ≤ ∑ f ∈ Finset.univ.erase q₀, (if f = f₀ then (1 : ℤ) else 0) :=
              Finset.sum_le_sum hle_each
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> norm_num
      linarith
    obtain ⟨f, hf, hext1, hint3⟩ := hex_good
    have hf_in : ¬ W.M.φ.SameCycle W.d₀ f.out := fun hsc ↦
      (Finset.mem_erase.mp hf).1 (by rw [← Quotient.out_eq f]; exact Quotient.sound hsc.symm)
    -- Extract the unique exterior dart `d_in` of `f`!
    have hex_din : ∃ d_in ∈ orbitList W.M.φ f.out, W.M.φ.SameCycle W.d₀ (W.M.α d_in) := by
      have hne : ((orbitList W.M.φ f.out).filter
          (fun x ↦ decide (W.M.φ.SameCycle W.d₀ (W.M.α x)))) ≠ [] := by
        intro hnil
        have : extCount W.M W.d₀ f.out = 0 := by unfold extCount; rw [hnil]; rfl
        omega
      obtain ⟨d_in, hd_mem⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.mem_filter, decide_eq_true_iff] at hd_mem
      exact ⟨d_in, hd_mem.1, hd_mem.2⟩
    obtain ⟨d_in, hdin_mem, hdin_ext⟩ := hex_din
    have hdin_sc : W.M.φ.SameCycle f.out d_in := (mem_orbitList_iff_sameCycle _ _ _).mp hdin_mem
    have hdin_in : ¬ W.M.φ.SameCycle W.d₀ d_in := fun h ↦ hf_in (h.trans hdin_sc.symm)
    set d_ext := W.M.α d_in
    -- Every dart `e ∈ (orbitList W.M.φ d_in).tail` is interior!
    have htail_int : ∀ e ∈ (orbitList W.M.φ d_in).tail, ¬ W.M.φ.SameCycle W.d₀ (W.M.α e) := by
      intro e he_mem hαe
      have hnd := orbitList_nodup W.M.φ d_in
      rw [orbitList_cons_tail W.M.φ d_in, List.nodup_cons] at hnd
      have he_ne : e ≠ d_in := fun h ↦ hnd.1 (h ▸ he_mem)
      have he_orb : e ∈ orbitList W.M.φ f.out := by
        rw [mem_orbitList_iff_sameCycle]
        exact hdin_sc.trans ((mem_orbitList_iff_sameCycle W.M.φ d_in e).mp
          (by rw [orbitList_cons_tail]; exact List.mem_cons_of_mem _ he_mem))
      have hcard_ge2 : 2 ≤ extCount W.M W.d₀ f.out := by
        rw [extCount_eq_card_filter]
        refine Finset.one_lt_card.mpr ⟨e, ?_, d_in, ?_, he_ne⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨(mem_orbitList_iff_sameCycle _ _ _).mp he_orb, hαe⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨hdin_sc, hdin_ext⟩
      omega
    have htail_len : (orbitList W.M.φ d_in).tail.length = intCount W.M W.d₀ f.out := by
      have h1 : (orbitList W.M.φ d_in).length = orbitLen W.M.φ f.out := by
        rw [orbitList_length, orbitLen_eq_of_sameCycle W.M.φ hdin_sc.symm]
      have h2 := extCount_add_intCount W.M W.d₀ f.out
      rw [orbitList_cons_tail W.M.φ d_in, List.length_cons] at h1
      omega
    have htail_pos : 1 ≤ (orbitList W.M.φ d_in).tail.length := by
      rw [htail_len]
      have hne0 := hex0 f.out hf_in
      omega
    -- `W.wlab d_ext` is a contiguous subword of `W.faceWord W.d₀`!
    have hdext_mem : d_ext ∈ orbitList W.M.φ W.d₀ :=
      (mem_orbitList_iff_sameCycle W.M.φ W.d₀ d_ext).mpr hdin_ext
    obtain ⟨L₁, L₂, hsplit_d0⟩ := List.append_of_mem hdext_mem
    have hfw_split : W.faceWord W.d₀ =
        (L₁.map W.wlab).flatten ++ W.wlab d_ext ++ (L₂.map W.wlab).flatten := by
      unfold faceWord
      rw [hsplit_d0, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.append_assoc]
    -- `W.wlab d_ext <+: r := wordInv (W.faceWord (W.M.φ d_in)) ∈ Symmetrized R`!
    set r := wordInv (W.faceWord (W.M.φ d_in))
    have hφdin_in : ¬ W.M.φ.SameCycle W.d₀ (W.M.φ d_in) := fun h ↦
      hdin_in (h.trans (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))
    have hr_mem : r ∈ Symmetrized R := symmetrized_inv (W.hinner (W.M.φ d_in) hφdin_in)
    have hpref : W.wlab d_ext <+: r := by
      have h1 := W.wlab_prefix_wordInv_faceWord d_ext
      rwa [show W.M.α d_ext = d_in from W.M.α_invol d_in] at h1
    have hr_len : r.length = (W.faceWord d_in).length := by
      simp only [r, wordInv_length]
      exact W.faceWord_sameCycle_length (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
    -- Bound the sum of lengths of the `≤ 3` interior darts in `(orbitList W.M.φ d_in).tail`!
    have hsum_tail : (((orbitList W.M.φ d_in).tail.map W.wlab).flatten.length : ℚ) <
        3 * lam * (r.length : ℚ) := by
      have hfl : ∀ l : List W.M.D,
          ((l.map W.wlab).flatten.length : ℚ) = (l.map (fun x ↦ ((W.wlab x).length : ℚ))).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
            List.sum_cons, Nat.cast_add, ih]
      rw [hfl]
      have hlist : ∀ l : List W.M.D, l ≠ [] →
          (∀ x ∈ l, ((W.wlab x).length : ℚ) < lam * (r.length : ℚ)) →
          (l.map (fun x ↦ ((W.wlab x).length : ℚ))).sum <
            (l.length : ℚ) * (lam * (r.length : ℚ)) := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a t ih =>
          intro _ hall
          have ha := hall a (List.mem_cons_self ..)
          rcases t with _ | ⟨b, t'⟩
          · simpa using ha
          · have ht := ih (List.cons_ne_nil _ _) (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one] at ht ⊢
            linarith
      have hlt := hlist (orbitList W.M.φ d_in).tail
        (List.ne_nil_of_length_pos (by omega))
        (fun e he ↦ by
          have he_sc : W.M.φ.SameCycle d_in e :=
            (mem_orbitList_iff_sameCycle W.M.φ d_in e).mp
              (by rw [orbitList_cons_tail]; exact List.mem_cons_of_mem _ he)
          have he_in : ¬ W.M.φ.SameCycle W.d₀ e := fun h ↦ hdin_in (h.trans he_sc.symm)
          have hlt_e := W.interior_len_lt hcp he_in (htail_int e he)
          rw [hr_len, ← W.faceWord_sameCycle_length he_sc]
          exact hlt_e)
      have hle3 : (((orbitList W.M.φ d_in).tail.length : ℕ) : ℚ) ≤ 3 := by
        exact_mod_cast (show (orbitList W.M.φ d_in).tail.length ≤ 3 by omega)
      have hlam_pos : (0 : ℚ) < lam := hcp.1
      have hr_nonneg : (0 : ℚ) ≤ (r.length : ℚ) := Nat.cast_nonneg _
      have hlr : (0 : ℚ) ≤ lam * (r.length : ℚ) := mul_nonneg hlam_pos.le hr_nonneg
      have hmul : (((orbitList W.M.φ d_in).tail.length : ℕ) : ℚ) * (lam * (r.length : ℚ)) ≤
          3 * (lam * (r.length : ℚ)) := mul_le_mul_of_nonneg_right hle3 hlr
      linarith
    have hsplit_din : (r.length : ℚ) = ((W.wlab d_ext).length : ℚ) +
        (((orbitList W.M.φ d_in).tail.map W.wlab).flatten.length : ℚ) := by
      rw [hr_len]
      have h1 : W.faceWord d_in =
          W.wlab d_in ++ ((orbitList W.M.φ d_in).tail.map W.wlab).flatten := by
        unfold faceWord; conv_lhs => rw [orbitList_cons_tail W.M.φ d_in]
        simp only [List.map_cons, List.flatten_cons]
      have hlen_inv : (W.wlab d_in).length = (W.wlab d_ext).length := by
        have := congrArg List.length (W.hwlab_α d_in)
        simpa [d_ext, wordInv_length] using this.symm
      rw [h1, List.length_append, hlen_inv]; push_cast; ring
    refine ⟨r, hr_mem, (L₁.map W.wlab).flatten, W.wlab d_ext, (L₂.map W.wlab).flatten,
      hfw_split, hpref, by linarith⟩


end WeightedMap

end Ivanov.Proof
