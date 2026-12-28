/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.T4UP.Statement
import Mathlib.Tactic

/-!
# Star-Graph Sufficient Conditions for `T(4)`

This module proves `satisfiesT4_of_starGraph_bipartite`: if the simple Whitehead (star) graph
`StarAdj R` is `2`-colorable, then `SatisfiesT R 4` holds, and in particular every positive
presentation satisfies `SatisfiesT R 4`.
-/

public section

namespace T4UP.Proof

open Classify Ivanov SignLaw

lemma isInvLetter_eq_true_iff {n : ℕ} {a b : Fin n × Bool} :
    isInvLetter a b = true ↔ a = invLetter b := by
  rcases a with ⟨i, sa⟩
  rcases b with ⟨j, sb⟩
  simp [isInvLetter, invLetter, Prod.ext_iff]

lemma mem_of_mem_rotateWord {n : ℕ} {w : Word n} {k : ℕ} {l : Fin n × Bool}
    (hl : l ∈ rotateWord w k) : l ∈ w := by
  unfold rotateWord at hl
  split_ifs at hl with h
  · simp at hl
  · rcases List.mem_append.mp hl with hdrop | htake
    · exact List.mem_of_mem_drop hdrop
    · exact List.mem_of_mem_take htake

lemma cancelsBoundary_ne_nil {n : ℕ} {u v : Word n} (hc : CancelsBoundary u v) :
    u ≠ [] ∧ v ≠ [] := by
  rcases hc with ⟨a, b, u', v', rfl, rfl, _⟩
  exact ⟨by simp, by simp⟩

lemma starAdj_heads_of_cancelsBoundary {n : ℕ} {R : List (Word n)} {u v : Word n}
    (hu : u ∈ Symmetrized R) (hc : CancelsBoundary u v) (hu' : u ≠ []) (hv' : v ≠ []) :
    StarAdj R (u.head hu') (v.head hv') := by
  rcases hc with ⟨a, b, u', v', rfl, rfl, hinv⟩
  refine ⟨u' ++ [a], hu, hu', rfl, ?_⟩
  rw [List.getLast_append_singleton, List.head_cons]
  exact isInvLetter_eq_true_iff.mp hinv

/-- If `StarAdj R` is `2`-colorable, then `SatisfiesT R 4` holds. -/
theorem satisfiesT4_of_bipartite {n : ℕ} (R : List (Word n))
    (hcol : ∃ c : Fin n × Bool → Bool, ∀ x y, StarAdj R x y → c x ≠ c y) :
    SatisfiesT R 4 := by
  rcases hcol with ⟨c, hc⟩
  intro h h3 h4 w hw _
  have hh : h = 3 := by omega
  subst hh
  by_contra hall
  push Not at hall
  have h0 : CancelsBoundary (w 0) (w 1) := by simpa using hall 0
  have h1 : CancelsBoundary (w 1) (w 2) := by simpa using hall 1
  have h2 : CancelsBoundary (w 2) (w 0) := by simpa using hall 2
  have hne0 : w 0 ≠ [] := (cancelsBoundary_ne_nil h0).1
  have hne1 : w 1 ≠ [] := (cancelsBoundary_ne_nil h1).1
  have hne2 : w 2 ≠ [] := (cancelsBoundary_ne_nil h2).1
  have c01 : c ((w 0).head hne0) ≠ c ((w 1).head hne1) :=
    hc _ _ (starAdj_heads_of_cancelsBoundary (hw 0) h0 hne0 hne1)
  have c12 : c ((w 1).head hne1) ≠ c ((w 2).head hne2) :=
    hc _ _ (starAdj_heads_of_cancelsBoundary (hw 1) h1 hne1 hne2)
  have c20 : c ((w 2).head hne2) ≠ c ((w 0).head hne0) :=
    hc _ _ (starAdj_heads_of_cancelsBoundary (hw 2) h2 hne2 hne0)
  cases h_0 : c ((w 0).head hne0) <;>
    cases h_1 : c ((w 1).head hne1) <;>
    cases h_2 : c ((w 2).head hne2) <;>
    simp_all

/-- Every positive presentation has bipartite star graph (colored by letter sign), hence
satisfies `SatisfiesT R 4`. -/
theorem satisfiesT4_of_positive {n : ℕ} (R : List (Word n)) (hpos : IsPositiveRels R) :
    SatisfiesT R 4 := by
  apply satisfiesT4_of_bipartite R
  refine ⟨fun l ↦ l.2, fun x y hxy ↦ ?_⟩
  rcases hxy with ⟨r, ⟨r₀, hr₀, k, rfl | rfl⟩, hr, hx, hy⟩
  · have hx_mem : x ∈ r₀ := mem_of_mem_rotateWord (hx ▸ List.head_mem hr)
    have hy_mem : invLetter y ∈ r₀ := mem_of_mem_rotateWord (hy ▸ List.getLast_mem hr)
    have hx2 : x.2 = true := hpos r₀ hr₀ x hx_mem
    have hy2 : (invLetter y).2 = true := hpos r₀ hr₀ (invLetter y) hy_mem
    simp [invLetter] at hy2
    simp [hx2, hy2]
  · have hx_mem : x ∈ wordInv r₀ := mem_of_mem_rotateWord (hx ▸ List.head_mem hr)
    have hy_mem : invLetter y ∈ wordInv r₀ := mem_of_mem_rotateWord (hy ▸ List.getLast_mem hr)
    have hneg : ∀ l ∈ wordInv r₀, l.2 = false := by
      intro l hl
      unfold wordInv at hl
      rw [List.mem_reverse, List.mem_map] at hl
      rcases hl with ⟨l₀, hl₀, rfl⟩
      simp [hpos r₀ hr₀ l₀ hl₀]
    have hx2 : x.2 = false := hneg x hx_mem
    have hy2 : (invLetter y).2 = false := hneg (invLetter y) hy_mem
    simp [invLetter] at hy2
    simp [hx2, hy2]

/-- Supporting lemma from `T4UP.Statement`: bipartite and positive sufficient conditions for
`SatisfiesT R 4`. -/
lemma satisfiesT4_of_starGraph_bipartite_proved {n : ℕ} (R : List (Word n)) :
    ((∃ c : Fin n × Bool → Bool, ∀ x y, StarAdj R x y → c x ≠ c y) →
      SatisfiesT R 4) ∧
    (IsPositiveRels R → SatisfiesT R 4) :=
  ⟨satisfiesT4_of_bipartite R, satisfiesT4_of_positive R⟩

end T4UP.Proof
