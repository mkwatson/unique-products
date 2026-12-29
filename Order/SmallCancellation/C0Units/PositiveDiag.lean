/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.C0Units.WeightedGirth
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Positive Diagrammatic Unique Products, Trivial Units, Unique Geodesics, and Tree Balls

This module proves Headlines 2 and 3 of `C0Units2/Statement.lean`:

1. `weightedCPrime_ball_and_diameter_uniqueProds_and_trivialUnits`: under `C'_ω(λ)` (`λ ≤ 1/6`)
   with weighted girth `W`, any finite nonempty supports `A, B ⊆ PresGroup R` in the weighted
   ball regime (`2 * rA + 2 * rB < W`) or the weighted triangle-diameter regime
   (`(3 * dA < W ∧ 3 * dB < W) ∨ (3 * dA < W ∧ dA + 2 * dB < W) ∨
     (3 * dB < W ∧ 2 * dA + dB < W)`) lift collision-isomorphically to `FreeGroup (Fin n)`,
   hence have a unique product (and at least two when `3 ≤ |A| + |B|`) and support no zero
   divisor or nontrivial unit over any nontrivial semiring without zero divisors.
2. `cPrime_uniqueGeodesic_and_treeBall`: for classical `C'(λ)` (`λ ≤ 1/6`) of girth `L`,
   words of total length `< L` representing the same element of `PresGroup R` are equal in
   `FreeGroup (Fin n)`, and no simple Cayley-graph cycle of length `k ≥ 3` lies inside any
   ball of radius `r` with `2 * r + 2 < L`.
-/

@[expose] public section

namespace C0Units2.PositiveDiag

open C0Units2 C0Units2.VK Classify Ivanov Ivanov.Proof Finset MonoidAlgebra

/-! ### Section 1: `FreeGroup (Fin n)` is diffuse (and hence `UniqueProds` and `TwoUniqueProds`) -/

private lemma wordInv_getElem {n : ℕ} (w : Word n) (i : ℕ) (hi : i < (wordInv w).length) :
    (wordInv w)[i]'hi =
      ((w[w.length - 1 - i]'(by rw [wordInv_length] at hi; omega)).1,
       !(w[w.length - 1 - i]'(by rw [wordInv_length] at hi; omega)).2) := by
  simp only [wordInv, List.getElem_reverse, List.getElem_map, List.length_map]

private lemma isFreelyReduced_wordInv {n : ℕ} {w : Word n} (h : IsFreelyReduced w) :
    IsFreelyReduced (wordInv w) := by
  intro i hi
  rw [wordInv_length] at hi
  rw [wordInv_getElem, wordInv_getElem]
  have h1 : w.length - 1 - (i + 1) + 1 = w.length - 1 - i := by omega
  have hred := h (w.length - 1 - (i + 1)) (by omega)
  have helem : w[w.length - 1 - (i + 1) + 1]'(by omega) = w[w.length - 1 - i]'(by omega) := by
    congr 1
  simp only [isInvLetter, Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_not, helem] at hred ⊢
  rcases hred with hne | hne
  · left; exact Ne.symm hne
  · right
    intro heq
    apply hne
    cases hb : (w[w.length - 1 - i]'(by omega)).2 <;>
      cases ha : (w[w.length - 1 - (i + 1)]'(by omega)).2 <;> simp_all

private lemma isFreelyReduced_of_append_left {n : ℕ} {u v : Word n} (h : IsFreelyReduced (u ++ v)) :
    IsFreelyReduced u := by
  intro i hi
  have h1 := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at h1

private lemma isFreelyReduced_of_append_right {n : ℕ} {u v : Word n}
    (h : IsFreelyReduced (u ++ v)) : IsFreelyReduced v := by
  intro i hi
  have h1 := h (u.length + i) (by rw [List.length_append]; omega)
  have hge1 : u.length ≤ u.length + i := by omega
  have hge2 : u.length ≤ u.length + i + 1 := by omega
  rw [List.getElem_append_right hge1, List.getElem_append_right hge2] at h1
  simpa [Nat.add_sub_cancel_left, Nat.add_assoc] using h1

/-- Cancellation decomposition of the concatenation of two freely reduced words:
`u = p ++ c`, `v = wordInv c ++ s`, and `p ++ s` is freely reduced. -/
private lemma reduce_append_decomp {n : ℕ} (u v : Word n)
    (hu : IsFreelyReduced u) (hv : IsFreelyReduced v) :
    ∃ (p c s : Word n), u = p ++ c ∧ v = wordInv c ++ s ∧ IsFreelyReduced (p ++ s) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u v with
  | h len ih =>
    rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
    · exact ⟨[], [], v, rfl, by simp [wordInv], hv⟩
    · rw [List.concat_eq_append] at hu hn ⊢
      rcases v with _ | ⟨b, v'⟩
      · exact ⟨u' ++ [a], [], [], by simp, by simp [wordInv], by simpa using hu⟩
      · by_cases hinv : isInvLetter a b = true
        · have hu' : IsFreelyReduced u' := isFreelyReduced_of_append_left hu
          have hv' : IsFreelyReduced v' :=
            isFreelyReduced_of_append_right (u := [b]) (v := v') hv
          have hlen' : u'.length < len := by
            rw [← hn, List.length_append]; simp
          obtain ⟨p, c, s, h1, h2, hred⟩ := ih u'.length hlen' u' v' hu' hv' rfl
          have hb : b = (a.1, !a.2) := by
            simp only [isInvLetter, Bool.and_eq_true, beq_iff_eq] at hinv
            exact Prod.ext hinv.1.symm (by cases h : a.2 <;> cases h' : b.2 <;> simp_all)
          refine ⟨p, c ++ [a], s, ?_, ?_, hred⟩
          · rw [h1, List.append_assoc]
          · rw [wordInv_append, show wordInv [a] = [b] by simp [wordInv, hb],
              List.append_assoc, ← h2]
            rfl
        · have hfalse : isInvLetter a b = false := by
            cases h : isInvLetter a b <;> simp_all
          refine ⟨u' ++ [a], [], b :: v', by simp, by simp [wordInv], ?_⟩
          refine isFreelyReduced_append hu hv (fun hne1 hne2 ↦ ?_)
          have hlast : (u' ++ [a]).getLast hne1 = a := List.getLast_concat
          rw [hlast]
          exact hfalse

private lemma freeGroup_toWord_mul_decomp {n : ℕ} (y x : FreeGroup (Fin n)) :
    ∃ (p c s : Word n),
      FreeGroup.toWord y = p ++ c ∧
      FreeGroup.toWord x = wordInv c ++ s ∧
      FreeGroup.toWord (y * x) = p ++ s := by
  have hy := isFreelyReduced_of_freeGroup_toWord y
  have hx := isFreelyReduced_of_freeGroup_toWord x
  obtain ⟨p, c, s, h1, h2, hred⟩ := reduce_append_decomp (FreeGroup.toWord y) (FreeGroup.toWord x)
    hy hx
  refine ⟨p, c, s, h1, h2, ?_⟩
  have hmul : y * x = FreeGroup.mk (p ++ s) := by
    rw [← FreeGroup.mk_toWord (x := y), ← FreeGroup.mk_toWord (x := x), h1, h2]
    change FreeGroup.mk (p ++ c ++ (wordInv c ++ s)) = FreeGroup.mk (p ++ s)
    simp only [show ∀ a b : Word n, FreeGroup.mk (a ++ b) = FreeGroup.mk a * FreeGroup.mk b from
      fun _ _ ↦ rfl, freeGroup_mk_wordInv]
    group
  rw [hmul]
  exact freeGroup_toWord_mk_of_isFreelyReduced hred

private lemma freeGroup_toWord_inv {n : ℕ} (y : FreeGroup (Fin n)) :
    FreeGroup.toWord y⁻¹ = wordInv (FreeGroup.toWord y) := by
  have hred : IsFreelyReduced (wordInv (FreeGroup.toWord y)) :=
    isFreelyReduced_wordInv (isFreelyReduced_of_freeGroup_toWord y)
  have heq : y⁻¹ = FreeGroup.mk (wordInv (FreeGroup.toWord y)) := by
    rw [freeGroup_mk_wordInv, FreeGroup.mk_toWord]
  rw [heq]
  exact freeGroup_toWord_mk_of_isFreelyReduced hred

/-- In a free group, for any `y ≠ 1` and any `x`, either `y * x` or `y⁻¹ * x` has strictly
larger reduced word length than `x`. -/
private lemma freeGroup_toWord_length_lt_mul_or_inv_mul {n : ℕ} (y x : FreeGroup (Fin n))
    (hy : y ≠ 1) :
    (FreeGroup.toWord x).length < (FreeGroup.toWord (y * x)).length ∨
    (FreeGroup.toWord x).length < (FreeGroup.toWord (y⁻¹ * x)).length := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  set u := FreeGroup.toWord y
  set v := FreeGroup.toWord x
  have hu_red : IsFreelyReduced u := isFreelyReduced_of_freeGroup_toWord y
  have hu_ne : u ≠ [] := by
    intro hnil
    apply hy
    rw [← FreeGroup.mk_toWord (x := y), show FreeGroup.toWord y = [] from hnil]
    rfl
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu_ne
  obtain ⟨p₁, c₁, s₁, hp1, hv1, hm1⟩ := freeGroup_toWord_mul_decomp y x
  obtain ⟨p₂, c₂, s₂, hp2, hv2, hm2⟩ := freeGroup_toWord_mul_decomp y⁻¹ x
  rw [freeGroup_toWord_inv] at hp2
  have hlen_u1 : u.length = p₁.length + c₁.length := by
    have := congrArg List.length hp1; simpa [u] using this
  have hlen_u2 : u.length = p₂.length + c₂.length := by
    have := congrArg List.length hp2; simpa [u, wordInv_length] using this
  have hlen_v1 : v.length = c₁.length + s₁.length := by
    have := congrArg List.length hv1; simpa [v, wordInv_length] using this
  have hlen_v2 : v.length = c₂.length + s₂.length := by
    have := congrArg List.length hv2; simpa [v, wordInv_length] using this
  have hm1_len : (FreeGroup.toWord (y * x)).length = p₁.length + s₁.length := by
    rw [hm1, List.length_append]
  have hm2_len : (FreeGroup.toWord (y⁻¹ * x)).length = p₂.length + s₂.length := by
    rw [hm2, List.length_append]
  have hc1_ge : u.length ≤ 2 * c₁.length := by omega
  have hc2_ge : u.length ≤ 2 * c₂.length := by omega
  set i := (u.length - 1) / 2
  have hi_c1 : i < c₁.length := by omega
  have hi_c2 : i < c₂.length := by omega
  have hi_v : i < v.length := by omega
  -- Compute `v[i]` from `hv1`: `v[i] = (u[u.length - 1 - i].1, !u[u.length - 1 - i].2)`.
  have hvi1 : v[i]'hi_v =
      ((u[u.length - 1 - i]'(by omega)).1, !(u[u.length - 1 - i]'(by omega)).2) := by
    have hget := List.getElem_of_eq hv1 hi_v
    rw [List.getElem_append_left (by rw [wordInv_length]; exact hi_c1), wordInv_getElem] at hget
    rw [hget]
    have hidx : c₁[c₁.length - 1 - i]'(by omega) = u[u.length - 1 - i]'(by omega) := by
      have hge : p₁.length ≤ u.length - 1 - i := by omega
      have hget' := List.getElem_of_eq hp1 (by omega : u.length - 1 - i < u.length)
      rw [List.getElem_append_right hge] at hget'
      rw [hget']
      congr 1; omega
    rw [hidx]
  -- Compute `v[i]` from `hv2`: `v[i] = u[i]`.
  have hvi2 : v[i]'hi_v = u[i]'(by omega) := by
    have hget := List.getElem_of_eq hv2 hi_v
    rw [List.getElem_append_left (by rw [wordInv_length]; exact hi_c2), wordInv_getElem] at hget
    rw [hget]
    have hidx : c₂[c₂.length - 1 - i]'(by omega) =
        (wordInv u)[u.length - 1 - i]'(by rw [wordInv_length]; omega) := by
      have hge : p₂.length ≤ u.length - 1 - i := by omega
      have hget' := List.getElem_of_eq hp2
        (by rw [wordInv_length]; omega : u.length - 1 - i < (wordInv u).length)
      rw [List.getElem_append_right hge] at hget'
      rw [hget']
      congr 1; omega
    rw [hidx, wordInv_getElem]
    have hsub : u.length - 1 - (u.length - 1 - i) = i := by omega
    simp [hsub]
  have heq_u : u[i]'(by omega) =
      ((u[u.length - 1 - i]'(by omega)).1, !(u[u.length - 1 - i]'(by omega)).2) :=
    hvi2.symm.trans hvi1
  by_cases hodd : u.length % 2 = 1
  · have hsame : u.length - 1 - i = i := by omega
    have hbool := congrArg Prod.snd heq_u
    simp [hsame] at hbool
  · have hsucc : u.length - 1 - i = i + 1 := by omega
    have hred := hu_red i (by omega)
    have hinv : isInvLetter (u[i]'(by omega)) (u[i + 1]'(by omega)) = true := by
      simp only [isInvLetter, Bool.and_eq_true, beq_iff_eq]
      have helem : u[u.length - 1 - i]'(by omega) = u[i + 1]'(by omega) := by congr 1
      have h1' : (u[i]'(by omega)).1 = (u[i + 1]'(by omega)).1 := by
        simpa only [helem] using congrArg Prod.fst heq_u
      have h2' : (u[i]'(by omega)).2 = !(u[i + 1]'(by omega)).2 := by
        simpa only [helem] using congrArg Prod.snd heq_u
      exact ⟨h1', h2'⟩
    rw [hinv] at hred
    exact Bool.false_ne_true hred.symm

/-- Every finitely generated free group `FreeGroup (Fin n)` is diffuse. -/
theorem diffuse_freeGroup_fin (n : ℕ) : Collision.Diffuse (FreeGroup (Fin n)) := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨a, haA, hmax⟩ := Finset.exists_max_image A (fun x ↦ (FreeGroup.toWord x).length) hA
  refine ⟨a, haA, fun g hg ↦ ?_⟩
  rcases freeGroup_toWord_length_lt_mul_or_inv_mul g a hg with hlt | hlt
  · left
    intro hmem
    have := hmax (g * a) hmem
    omega
  · right
    intro hmem
    have := hmax (g⁻¹ * a) hmem
    omega

/-! ### Section 2: Weighted small-weight vanishing and collision-isomorphic lifting -/

lemma wordWeight_freeGroup_reduce_le {n : ℕ} (ω : Fin n → ℕ) (w : Word n) :
    wordWeight ω (FreeGroup.reduce w) ≤ wordWeight ω w := by
  induction w with
  | nil => simp [WeightedMap.wordWeight_nil]
  | cons l t ih =>
    rw [FreeGroup.reduce.cons]
    cases hr : FreeGroup.reduce t with
    | nil =>
      simp only [WeightedMap.wordWeight_cons, WeightedMap.wordWeight_nil, add_zero]
      omega
    | cons k rest =>
      rw [hr] at ih
      dsimp only
      split_ifs with h
      · simp only [WeightedMap.wordWeight_cons] at ih ⊢
        omega
      · simp only [WeightedMap.wordWeight_cons] at ih ⊢
        omega

/-- Under `C'_ω(λ)` (`λ ≤ 1/6`) with weighted girth `W`, any word `w` with `evalWord R w = 1`
and `wordWeight ω w < W` already equals `1` in `FreeGroup (Fin n)`. -/
theorem freeGroup_mk_eq_one_of_wordWeight_lt {n : ℕ} {ω : Fin n → ℕ} {R : List (Word n)}
    {lam : ℚ} (hlam : lam ≤ 1 / 6) (hcp : SatisfiesWeightedCPrime ω R lam)
    {W : ℕ} (hW : ∀ r ∈ R, W ≤ wordWeight ω r)
    {w : Word n} (htriv : evalWord R w = 1) (hlt : wordWeight ω w < W) :
    FreeGroup.mk w = 1 := by
  set u := FreeGroup.toWord (FreeGroup.mk w)
  have hu_red : IsFreelyReduced u := isFreelyReduced_of_freeGroup_toWord (FreeGroup.mk w)
  have hu_mk : FreeGroup.mk u = FreeGroup.mk w := FreeGroup.mk_toWord
  have hu_wt : wordWeight ω u ≤ wordWeight ω w := by
    change wordWeight ω (FreeGroup.toWord (FreeGroup.mk w)) ≤ wordWeight ω w
    rw [FreeGroup.toWord_mk]
    exact wordWeight_freeGroup_reduce_le ω w
  obtain ⟨c, v, huv, hv_cr⟩ := decompose_cyclicallyReduced_of_isFreelyReduced u hu_red
  have hv_triv : evalWord R v = 1 := by
    have hu_ev : evalWord R u = 1 := by
      unfold evalWord at htriv ⊢
      rw [hu_mk]
      exact htriv
    rw [huv, evalWord_append, evalWord_append, evalWord_wordInv] at hu_ev
    have : evalWord R c * evalWord R v = evalWord R c := by
      calc evalWord R c * evalWord R v
          = evalWord R c * evalWord R v * (evalWord R c)⁻¹ * evalWord R c := by group
        _ = 1 * evalWord R c := by rw [hu_ev]
        _ = evalWord R c := one_mul _
    exact mul_left_cancel (this.trans (mul_one _).symm)
  have hv_wt : wordWeight ω v < W := by
    rw [huv, WeightedMap.wordWeight_append, WeightedMap.wordWeight_append] at hu_wt
    omega
  have hv_nil : v = [] := by
    by_contra hne
    have hge := (C0Units2.VK.weightedCPrime_exact_girth ω R lam hlam hcp W hW).1 v hne hv_cr hv_triv
    omega
  rw [← hu_mk, huv, hv_nil, List.append_nil]
  change FreeGroup.mk c * FreeGroup.mk (wordInv c) = 1
  rw [freeGroup_mk_wordInv, mul_inv_cancel]

/-- Under `C'_ω(λ)` (`λ ≤ 1/6`) with weighted girth `W`, any two words `w₁, w₂` with
`wordWeight ω w₁ + wordWeight ω w₂ < W` evaluating to the same element of `PresGroup R`
are equal in `FreeGroup (Fin n)`. -/
theorem freeGroup_mk_eq_of_sum_wordWeight_lt {n : ℕ} {ω : Fin n → ℕ} {R : List (Word n)}
    {lam : ℚ} (hlam : lam ≤ 1 / 6) (hcp : SatisfiesWeightedCPrime ω R lam)
    {W : ℕ} (hW : ∀ r ∈ R, W ≤ wordWeight ω r)
    {w₁ w₂ : Word n} (heq : evalWord R w₁ = evalWord R w₂)
    (hlt : wordWeight ω w₁ + wordWeight ω w₂ < W) :
    FreeGroup.mk w₁ = FreeGroup.mk w₂ := by
  have htriv : evalWord R (w₁ ++ wordInv w₂) = 1 := by
    rw [evalWord_append, evalWord_wordInv, heq, mul_inv_cancel]
  have hwt : wordWeight ω (w₁ ++ wordInv w₂) < W := by
    rw [WeightedMap.wordWeight_append, WeightedMap.wordWeight_wordInv]
    exact hlt
  have h1 := freeGroup_mk_eq_one_of_wordWeight_lt hlam hcp hW htriv hwt
  change FreeGroup.mk w₁ * FreeGroup.mk (wordInv w₂) = 1 at h1
  rw [freeGroup_mk_wordInv] at h1
  exact mul_inv_eq_one.mp h1

/-! ### Section 3: Unique products and trivial units from collision-isomorphic lifts -/

private lemma exists_uniqueProducts_of_freeLift {G : Type*} [Group G] {n : ℕ}
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (fA : G → FreeGroup (Fin n)) (fB : G → FreeGroup (Fin n))
    (hinjA : Set.InjOn fA A) (hinjB : Set.InjOn fB B)
    (hcoll : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
      a₁ * b₁ = a₂ * b₂ ↔ fA a₁ * fB b₁ = fA a₂ * fB b₂) :
    (∃ a b, IsUniqueProduct A B a b) ∧
    (3 ≤ A.card + B.card →
      ∃ a₁ b₁ a₂ b₂, IsUniqueProduct A B a₁ b₁ ∧ IsUniqueProduct A B a₂ b₂ ∧
        a₁ * b₁ ≠ a₂ * b₂) := by
  classical
  have _ : Collision.Diffuse (FreeGroup (Fin n)) := diffuse_freeGroup_fin n
  have _ : UniqueProds (FreeGroup (Fin n)) := Collision.Diffuse.toUniqueProds
  have h2 : TwoUniqueProds (FreeGroup (Fin n)) := UniqueProds.toTwoUniqueProds_of_group
  set A' := A.image fA
  set B' := B.image fB
  have hA' : A'.Nonempty := hA.image fA
  have hB' : B'.Nonempty := hB.image fB
  have hcardA : A'.card = A.card := Finset.card_image_of_injOn hinjA
  have hcardB : B'.card = B.card := Finset.card_image_of_injOn hinjB
  have htransfer : ∀ a ∈ A, ∀ b ∈ B,
      UniqueMul A' B' (fA a) (fB b) → IsUniqueProduct A B a b := by
    intro a ha b hb hu
    refine ⟨ha, hb, fun a' ha' b' hb' heq ↦ ?_⟩
    have hf := (hcoll a' ha' b' hb' a ha b hb).mp heq
    obtain ⟨h1, h2⟩ := hu (Finset.mem_image_of_mem fA ha') (Finset.mem_image_of_mem fB hb') hf
    exact ⟨hinjA ha' ha h1, hinjB hb' hb h2⟩
  constructor
  · obtain ⟨x, hx, y, hy, hu⟩ := UniqueProds.uniqueMul_of_nonempty hA' hB'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a, b, htransfer a ha b hb hu⟩
  · intro h3
    have hcard' : 3 ≤ A'.card + B'.card := by omega
    have hbig : 1 < A'.card * B'.card := by
      rw [Nat.one_lt_mul_iff]
      have := hA'.card_pos; have := hB'.card_pos
      exact ⟨by omega, by omega, by omega⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hne, hu₁, hu₂⟩ := h2.uniqueMul_of_one_lt_card hbig
    obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp hp₂
    obtain ⟨a₁, ha₁, hfa₁⟩ := Finset.mem_image.mp hx₁
    obtain ⟨b₁, hb₁, hfb₁⟩ := Finset.mem_image.mp hy₁
    obtain ⟨a₂, ha₂, hfa₂⟩ := Finset.mem_image.mp hx₂
    obtain ⟨b₂, hb₂, hfb₂⟩ := Finset.mem_image.mp hy₂
    refine ⟨a₁, b₁, a₂, b₂,
      htransfer a₁ ha₁ b₁ hb₁ (hfa₁ ▸ hfb₁ ▸ hu₁),
      htransfer a₂ ha₂ b₂ hb₂ (hfa₂ ▸ hfb₂ ▸ hu₂), ?_⟩
    intro heq
    have hf := (hcoll a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂).mp heq
    rw [hfa₁, hfb₁, hfa₂, hfb₂] at hf
    obtain ⟨h1, h2⟩ := hu₂ hx₁ hy₁ hf
    exact hne (Prod.ext h1 h2)

private lemma coeff_mul_of_isUniqueProduct {R₀ G : Type*} [Semiring R₀] [Group G]
    {u v : MonoidAlgebra R₀ G} {a b : G}
    (hu : IsUniqueProduct u.coeff.support v.coeff.support a b) :
    (u * v).coeff (a * b) = u.coeff a * v.coeff b := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single a]
  · rw [Finsupp.sum, Finset.sum_eq_single b]
    · simp
    · intro b' hb' hne
      split_ifs with heq
      · exact absurd (hu.2.2 a hu.1 b' hb' heq).2 hne
      · rfl
    · intro hnot; exact absurd hu.2.1 hnot
  · intro a' ha' hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b' hb' ↦ ?_
    split_ifs with heq
    · exact absurd (hu.2.2 a' ha' b' hb' heq).1 hne
    · rfl
  · intro hnot; exact absurd hu.1 hnot

private lemma no_zd_and_trivialUnits_of_freeLift {G : Type*} [Group G] {n : ℕ}
    {A B : Finset G}
    (fA : G → FreeGroup (Fin n)) (fB : G → FreeGroup (Fin n))
    (hinjA : Set.InjOn fA A) (hinjB : Set.InjOn fB B)
    (hcoll : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
      a₁ * b₁ = a₂ * b₂ ↔ fA a₁ * fB b₁ = fA a₂ * fB b₂)
    (R₀ : Type*) [Semiring R₀] [Nontrivial R₀] [NoZeroDivisors R₀] :
    (∀ u v : MonoidAlgebra R₀ G,
      u ≠ 0 → v ≠ 0 → u.coeff.support ⊆ A → v.coeff.support ⊆ B → u * v ≠ 0) ∧
    (∀ u : (MonoidAlgebra R₀ G)ˣ,
      (u : MonoidAlgebra R₀ G).coeff.support ⊆ A →
      ((u⁻¹ : (MonoidAlgebra R₀ G)ˣ) : MonoidAlgebra R₀ G).coeff.support ⊆ B →
      ∃ (g : G) (r : R₀ˣ),
        (u : MonoidAlgebra R₀ G) = MonoidAlgebra.single g (r : R₀)) := by
  classical
  constructor
  · intro u v hu0 hv0 hsu hsv huv0
    have hAu : u.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hu0 (coeff_injective (h0.trans coeff_zero.symm))
    have hBv : v.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hv0 (coeff_injective (h0.trans coeff_zero.symm))
    obtain ⟨a, b, hup⟩ := (exists_uniqueProducts_of_freeLift hAu hBv fA fB
      (hinjA.mono hsu) (hinjB.mono hsv)
      (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ↦
        hcoll a₁ (hsu ha₁) b₁ (hsv hb₁) a₂ (hsu ha₂) b₂ (hsv hb₂))).1
    have hc := coeff_mul_of_isUniqueProduct hup
    rw [huv0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    have ha_ne : u.coeff a ≠ 0 := Finsupp.mem_support_iff.mp hup.1
    have hb_ne : v.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hup.2.1
    exact mul_ne_zero ha_ne hb_ne hc.symm
  · intro u hsu hsv
    let x : MonoidAlgebra R₀ G := u
    let y : MonoidAlgebra R₀ G := (u⁻¹ : (MonoidAlgebra R₀ G)ˣ)
    have hxy : x * y = 1 := u.mul_inv
    have hAu : x.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦
        u.ne_zero (coeff_injective (h0.trans coeff_zero.symm))
    have hBv : y.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦
        (u⁻¹ : (MonoidAlgebra R₀ G)ˣ).ne_zero (coeff_injective (h0.trans coeff_zero.symm))
    have hcard_le2 : x.coeff.support.card + y.coeff.support.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ x.coeff.support.card + y.coeff.support.card := by omega
      obtain ⟨a₁, b₁, a₂, b₂, hup₁, hup₂, hne⟩ :=
        (exists_uniqueProducts_of_freeLift hAu hBv fA fB
          (hinjA.mono hsu) (hinjB.mono hsv)
          (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ↦
            hcoll a₁ (hsu ha₁) b₁ (hsv hb₁) a₂ (hsu ha₂) b₂ (hsv hb₂))).2 h3
      have h1 : a₁ * b₁ = 1 := by
        have hc := coeff_mul_of_isUniqueProduct hup₁
        have hnz : (x * y).coeff (a₁ * b₁) ≠ 0 := by
          rw [hc]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp hup₁.1)
            (Finsupp.mem_support_iff.mp hup₁.2.1)
        rw [hxy, one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hnz
        by_contra hne1
        exact hnz (ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne1))
      have h2 : a₂ * b₂ = 1 := by
        have hc := coeff_mul_of_isUniqueProduct hup₂
        have hnz : (x * y).coeff (a₂ * b₂) ≠ 0 := by
          rw [hc]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp hup₂.1)
            (Finsupp.mem_support_iff.mp hup₂.2.1)
        rw [hxy, one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hnz
        by_contra hne2
        exact hnz (ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne2))
      exact hne (h1.trans h2.symm)
    have hcard1 : x.coeff.support.card = 1 := by
      have := hAu.card_pos; have := hBv.card_pos; omega
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
    have hcoeff : ∀ z : G, z ≠ g → x.coeff z = 0 := by
      intro z hz
      by_contra hnz
      have hmem : z ∈ x.coeff.support := Finsupp.mem_support_iff.mpr hnz
      rw [hg, Finset.mem_singleton] at hmem
      exact hz hmem
    have hx_eq : x = MonoidAlgebra.single g (x.coeff g) := by
      apply coeff_injective
      ext z
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hz : g = z
      · subst hz; simp
      · simp [hz, hcoeff z (Ne.symm hz)]
    have hmul₁ : x.coeff g * y.coeff g⁻¹ = 1 := by
      have h1 := congrArg (fun z : MonoidAlgebra R₀ G ↦ z.coeff 1) u.mul_inv
      change (x * y).coeff 1 = (1 : MonoidAlgebra R₀ G).coeff 1 at h1
      rw [hx_eq, MonoidAlgebra.coeff_single_mul_apply, mul_one, one_def,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
      exact h1
    have hmul₂ : y.coeff g⁻¹ * x.coeff g = 1 := by
      have h1 := congrArg (fun z : MonoidAlgebra R₀ G ↦ z.coeff 1) u.inv_mul
      change (y * x).coeff 1 = (1 : MonoidAlgebra R₀ G).coeff 1 at h1
      rw [hx_eq, MonoidAlgebra.coeff_mul_single_apply, one_mul, one_def,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
      exact h1
    exact ⟨g, Units.mk _ _ hmul₁ hmul₂, hx_eq⟩

/-! ### Section 4: Positive Diagrammatic Unique Products and Trivial Units -/

/-- Headline 2: weighted ball and triangle-diameter unique products, no zero divisors, and
trivial units for `C'_ω(λ)` (`λ ≤ 1/6`). -/
theorem weightedCPrime_ball_and_diameter_uniqueProds_and_trivialUnits
    {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n))
    (lam : ℚ) (hlam : lam ≤ 1 / 6) (hcp : SatisfiesWeightedCPrime ω R lam)
    (W : ℕ) (hW : ∀ r ∈ R, W ≤ wordWeight ω r)
    (A B : Finset (PresGroup R)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hreg :
      (∃ (g₀ h₀ : PresGroup R) (rA rB : ℕ),
        2 * rA + 2 * rB < W ∧
        (∀ a ∈ A, InWeightedBall ω R rA (g₀⁻¹ * a)) ∧
        (∀ b ∈ B, InWeightedBall ω R rB (b * h₀⁻¹))) ∨
      (∃ (dA dB : ℕ),
        HasLeftWeightedDiamLe ω R dA A ∧
        HasRightWeightedDiamLe ω R dB B ∧
        ((3 * dA < W ∧ 3 * dB < W) ∨
         (3 * dA < W ∧ dA + 2 * dB < W) ∨
         (3 * dB < W ∧ 2 * dA + dB < W)))) :
    (∃ a b, IsUniqueProduct A B a b) ∧
    (3 ≤ A.card + B.card →
      ∃ a₁ b₁ a₂ b₂, IsUniqueProduct A B a₁ b₁ ∧ IsUniqueProduct A B a₂ b₂ ∧
        a₁ * b₁ ≠ a₂ * b₂) ∧
    (∀ (R₀ : Type*) [Semiring R₀] [Nontrivial R₀] [NoZeroDivisors R₀],
      (∀ u v : MonoidAlgebra R₀ (PresGroup R),
        u ≠ 0 → v ≠ 0 → u.coeff.support ⊆ A → v.coeff.support ⊆ B → u * v ≠ 0) ∧
      (∀ u : (MonoidAlgebra R₀ (PresGroup R))ˣ,
        (u : MonoidAlgebra R₀ (PresGroup R)).coeff.support ⊆ A →
        ((u⁻¹ : (MonoidAlgebra R₀ (PresGroup R))ˣ) :
          MonoidAlgebra R₀ (PresGroup R)).coeff.support ⊆ B →
        ∃ (g : PresGroup R) (r : R₀ˣ),
          (u : MonoidAlgebra R₀ (PresGroup R)) = MonoidAlgebra.single g (r : R₀))) := by
  classical
  -- Construct a collision-isomorphic free-group lift `(fA, fB)` in both regimes.
  have hlift : ∃ (fA fB : PresGroup R → FreeGroup (Fin n)),
      Set.InjOn fA A ∧ Set.InjOn fB B ∧
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ * b₁ = a₂ * b₂ ↔ fA a₁ * fB b₁ = fA a₂ * fB b₂ := by
    rcases hreg with ⟨g₀, h₀, rA, rB, hlt, hballA, hballB⟩ | ⟨dA, dB, hdiamA, hdiamB, hcases⟩
    · let wA : PresGroup R → Word n := fun a ↦
        if ha : a ∈ A then (hballA a ha).choose else []
      let wB : PresGroup R → Word n := fun b ↦
        if hb : b ∈ B then (hballB b hb).choose else []
      have hwA_ev : ∀ a ∈ A, evalWord R (wA a) = g₀⁻¹ * a := fun a ha ↦ by
        dsimp only [wA]; split_ifs; exact (hballA a ha).choose_spec.1
      have hwA_wt : ∀ a ∈ A, wordWeight ω (wA a) ≤ rA := fun a ha ↦ by
        dsimp only [wA]; split_ifs; exact (hballA a ha).choose_spec.2
      have hwB_ev : ∀ b ∈ B, evalWord R (wB b) = b * h₀⁻¹ := fun b hb ↦ by
        dsimp only [wB]; split_ifs; exact (hballB b hb).choose_spec.1
      have hwB_wt : ∀ b ∈ B, wordWeight ω (wB b) ≤ rB := fun b hb ↦ by
        dsimp only [wB]; split_ifs; exact (hballB b hb).choose_spec.2
      refine ⟨fun a ↦ FreeGroup.mk (wA a), fun b ↦ FreeGroup.mk (wB b), ?_, ?_, ?_⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have hev : evalWord R (wA a₁) = evalWord R (wA a₂) := by
          unfold evalWord; rw [heq]
        rw [hwA_ev a₁ ha₁, hwA_ev a₂ ha₂] at hev
        exact mul_left_cancel hev
      · intro b₁ hb₁ b₂ hb₂ heq
        dsimp only at heq
        have hev : evalWord R (wB b₁) = evalWord R (wB b₂) := by
          unfold evalWord; rw [heq]
        rw [hwB_ev b₁ hb₁, hwB_ev b₂ hb₂] at hev
        exact mul_right_cancel hev
      · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
        constructor
        · intro heq
          have hev : evalWord R (wA a₁ ++ wB b₁) = evalWord R (wA a₂ ++ wB b₂) := by
            rw [evalWord_append, evalWord_append, hwA_ev a₁ ha₁, hwB_ev b₁ hb₁,
              hwA_ev a₂ ha₂, hwB_ev b₂ hb₂]
            calc g₀⁻¹ * a₁ * (b₁ * h₀⁻¹) = g₀⁻¹ * (a₁ * b₁) * h₀⁻¹ := by group
              _ = g₀⁻¹ * (a₂ * b₂) * h₀⁻¹ := by rw [heq]
              _ = g₀⁻¹ * a₂ * (b₂ * h₀⁻¹) := by group
          have hwt : wordWeight ω (wA a₁ ++ wB b₁) + wordWeight ω (wA a₂ ++ wB b₂) < W := by
            rw [WeightedMap.wordWeight_append, WeightedMap.wordWeight_append]
            have := hwA_wt a₁ ha₁; have := hwB_wt b₁ hb₁
            have := hwA_wt a₂ ha₂; have := hwB_wt b₂ hb₂
            omega
          exact freeGroup_mk_eq_of_sum_wordWeight_lt hlam hcp hW hev hwt
        · intro hf
          have hev : evalWord R (wA a₁ ++ wB b₁) = evalWord R (wA a₂ ++ wB b₂) := by
            unfold evalWord
            change QuotientGroup.mk (FreeGroup.mk (wA a₁) * FreeGroup.mk (wB b₁)) =
              QuotientGroup.mk (FreeGroup.mk (wA a₂) * FreeGroup.mk (wB b₂))
            rw [hf]
          rw [evalWord_append, evalWord_append, hwA_ev a₁ ha₁, hwB_ev b₁ hb₁,
            hwA_ev a₂ ha₂, hwB_ev b₂ hb₂] at hev
          have h1 : g₀⁻¹ * (a₁ * b₁) * h₀⁻¹ = g₀⁻¹ * (a₂ * b₂) * h₀⁻¹ := by
            simpa [mul_assoc] using hev
          exact mul_left_cancel (mul_right_cancel h1)
    · -- Weighted triangle-diameter regime: anchor at `a₀ ∈ A` and `b₀ ∈ B`.
      obtain ⟨a₀, ha₀⟩ := hA
      obtain ⟨b₀, hb₀⟩ := hB
      let wA : PresGroup R → Word n := fun a ↦
        if ha : a ∈ A then (hdiamA a₀ ha₀ a ha).choose else []
      let wB : PresGroup R → Word n := fun b ↦
        if hb : b ∈ B then (hdiamB b hb b₀ hb₀).choose else []
      have hwA_ev : ∀ a ∈ A, evalWord R (wA a) = a₀⁻¹ * a := fun a ha ↦ by
        dsimp only [wA]; split_ifs; exact (hdiamA a₀ ha₀ a ha).choose_spec.1
      have hwA_wt : ∀ a ∈ A, wordWeight ω (wA a) ≤ dA := fun a ha ↦ by
        dsimp only [wA]; split_ifs; exact (hdiamA a₀ ha₀ a ha).choose_spec.2
      have hwB_ev : ∀ b ∈ B, evalWord R (wB b) = b * b₀⁻¹ := fun b hb ↦ by
        dsimp only [wB]; split_ifs; exact (hdiamB b hb b₀ hb₀).choose_spec.1
      have hwB_wt : ∀ b ∈ B, wordWeight ω (wB b) ≤ dB := fun b hb ↦ by
        dsimp only [wB]; split_ifs; exact (hdiamB b hb b₀ hb₀).choose_spec.2
      refine ⟨fun a ↦ FreeGroup.mk (wA a), fun b ↦ FreeGroup.mk (wB b), ?_, ?_, ?_⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have hev : evalWord R (wA a₁) = evalWord R (wA a₂) := by unfold evalWord; rw [heq]
        rw [hwA_ev a₁ ha₁, hwA_ev a₂ ha₂] at hev
        exact mul_left_cancel hev
      · intro b₁ hb₁ b₂ hb₂ heq
        dsimp only at heq
        have hev : evalWord R (wB b₁) = evalWord R (wB b₂) := by unfold evalWord; rw [heq]
        rw [hwB_ev b₁ hb₁, hwB_ev b₂ hb₂] at hev
        exact mul_right_cancel hev
      · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
        constructor
        · intro heq
          obtain ⟨u, hu_ev, hu_wt⟩ := hdiamA a₂ ha₂ a₁ ha₁
          obtain ⟨v, hv_ev, hv_wt⟩ := hdiamB b₁ hb₁ b₂ hb₂
          have hrel_ab : (a₂⁻¹ * a₁) * (b₁ * b₂⁻¹) = 1 := by
            calc a₂⁻¹ * a₁ * (b₁ * b₂⁻¹) = a₂⁻¹ * (a₁ * b₁) * b₂⁻¹ := by group
              _ = a₂⁻¹ * (a₂ * b₂) * b₂⁻¹ := by rw [heq]
              _ = 1 := by group
          have htriA : 3 * dA < W →
              (FreeGroup.mk (wA a₂))⁻¹ * FreeGroup.mk (wA a₁) = FreeGroup.mk u := by
            intro h3A
            have htriv : evalWord R (wordInv (wA a₂) ++ wA a₁ ++ wordInv u) = 1 := by
              rw [evalWord_append, evalWord_append, evalWord_wordInv, evalWord_wordInv,
                hwA_ev a₂ ha₂, hwA_ev a₁ ha₁, hu_ev]
              group
            have hwt : wordWeight ω (wordInv (wA a₂) ++ wA a₁ ++ wordInv u) < W := by
              rw [WeightedMap.wordWeight_append, WeightedMap.wordWeight_append,
                WeightedMap.wordWeight_wordInv, WeightedMap.wordWeight_wordInv]
              have := hwA_wt a₂ ha₂; have := hwA_wt a₁ ha₁; omega
            have h1 := freeGroup_mk_eq_one_of_wordWeight_lt hlam hcp hW htriv hwt
            change (FreeGroup.mk (wordInv (wA a₂)) * FreeGroup.mk (wA a₁)) *
              FreeGroup.mk (wordInv u) = 1 at h1
            rw [freeGroup_mk_wordInv, freeGroup_mk_wordInv] at h1
            exact mul_inv_eq_one.mp h1
          have htriB : 3 * dB < W →
              FreeGroup.mk (wB b₁) * (FreeGroup.mk (wB b₂))⁻¹ = FreeGroup.mk v := by
            intro h3B
            have htriv : evalWord R (wB b₁ ++ wordInv (wB b₂) ++ wordInv v) = 1 := by
              rw [evalWord_append, evalWord_append, evalWord_wordInv, evalWord_wordInv,
                hwB_ev b₁ hb₁, hwB_ev b₂ hb₂, hv_ev]
              group
            have hwt : wordWeight ω (wB b₁ ++ wordInv (wB b₂) ++ wordInv v) < W := by
              rw [WeightedMap.wordWeight_append, WeightedMap.wordWeight_append,
                WeightedMap.wordWeight_wordInv, WeightedMap.wordWeight_wordInv]
              have := hwB_wt b₁ hb₁; have := hwB_wt b₂ hb₂; omega
            have h1 := freeGroup_mk_eq_one_of_wordWeight_lt hlam hcp hW htriv hwt
            change (FreeGroup.mk (wB b₁) * FreeGroup.mk (wordInv (wB b₂))) *
              FreeGroup.mk (wordInv v) = 1 at h1
            rw [freeGroup_mk_wordInv, freeGroup_mk_wordInv] at h1
            exact mul_inv_eq_one.mp h1
          have hprod1 : ((FreeGroup.mk (wA a₂))⁻¹ * FreeGroup.mk (wA a₁)) *
              (FreeGroup.mk (wB b₁) * (FreeGroup.mk (wB b₂))⁻¹) = 1 := by
            rcases hcases with ⟨h3A, h3B⟩ | ⟨h3A, hdAB⟩ | ⟨h3B, hdAB⟩
            · rw [htriA h3A, htriB h3B]
              have htriv : evalWord R (u ++ v) = 1 := by
                rw [evalWord_append, hu_ev, hv_ev, hrel_ab]
              have hwt : wordWeight ω (u ++ v) < W := by
                rw [WeightedMap.wordWeight_append]; omega
              exact freeGroup_mk_eq_one_of_wordWeight_lt hlam hcp hW htriv hwt
            · rw [htriA h3A]
              have htriv : evalWord R (u ++ wB b₁ ++ wordInv (wB b₂)) = 1 := by
                rw [evalWord_append, evalWord_append, evalWord_wordInv,
                  hu_ev, hwB_ev b₁ hb₁, hwB_ev b₂ hb₂]
                calc a₂⁻¹ * a₁ * (b₁ * b₀⁻¹) * (b₂ * b₀⁻¹)⁻¹
                    = a₂⁻¹ * a₁ * (b₁ * b₂⁻¹) := by group
                  _ = 1 := hrel_ab
              have hwt : wordWeight ω (u ++ wB b₁ ++ wordInv (wB b₂)) < W := by
                rw [WeightedMap.wordWeight_append, WeightedMap.wordWeight_append,
                  WeightedMap.wordWeight_wordInv]
                have := hwB_wt b₁ hb₁; have := hwB_wt b₂ hb₂; omega
              have h1 := freeGroup_mk_eq_one_of_wordWeight_lt hlam hcp hW htriv hwt
              change FreeGroup.mk u * FreeGroup.mk (wB b₁) *
                FreeGroup.mk (wordInv (wB b₂)) = 1 at h1
              rw [freeGroup_mk_wordInv, mul_assoc] at h1
              exact h1
            · rw [htriB h3B]
              have htriv : evalWord R (wordInv (wA a₂) ++ wA a₁ ++ v) = 1 := by
                rw [evalWord_append, evalWord_append, evalWord_wordInv,
                  hwA_ev a₂ ha₂, hwA_ev a₁ ha₁, hv_ev]
                calc (a₀⁻¹ * a₂)⁻¹ * (a₀⁻¹ * a₁) * (b₁ * b₂⁻¹)
                    = a₂⁻¹ * a₁ * (b₁ * b₂⁻¹) := by group
                  _ = 1 := hrel_ab
              have hwt : wordWeight ω (wordInv (wA a₂) ++ wA a₁ ++ v) < W := by
                rw [WeightedMap.wordWeight_append, WeightedMap.wordWeight_append,
                  WeightedMap.wordWeight_wordInv]
                have := hwA_wt a₂ ha₂; have := hwA_wt a₁ ha₁; omega
              have h1 := freeGroup_mk_eq_one_of_wordWeight_lt hlam hcp hW htriv hwt
              change (FreeGroup.mk (wordInv (wA a₂)) * FreeGroup.mk (wA a₁)) *
                FreeGroup.mk v = 1 at h1
              rw [freeGroup_mk_wordInv] at h1
              exact h1
          calc FreeGroup.mk (wA a₁) * FreeGroup.mk (wB b₁)
              = FreeGroup.mk (wA a₂) *
                  (((FreeGroup.mk (wA a₂))⁻¹ * FreeGroup.mk (wA a₁)) *
                    (FreeGroup.mk (wB b₁) * (FreeGroup.mk (wB b₂))⁻¹)) *
                  FreeGroup.mk (wB b₂) := by group
            _ = FreeGroup.mk (wA a₂) * 1 * FreeGroup.mk (wB b₂) := by rw [hprod1]
            _ = FreeGroup.mk (wA a₂) * FreeGroup.mk (wB b₂) := by group
        · intro hf
          have hev : evalWord R (wA a₁ ++ wB b₁) = evalWord R (wA a₂ ++ wB b₂) := by
            unfold evalWord
            change QuotientGroup.mk (FreeGroup.mk (wA a₁) * FreeGroup.mk (wB b₁)) =
              QuotientGroup.mk (FreeGroup.mk (wA a₂) * FreeGroup.mk (wB b₂))
            rw [hf]
          rw [evalWord_append, evalWord_append, hwA_ev a₁ ha₁, hwB_ev b₁ hb₁,
            hwA_ev a₂ ha₂, hwB_ev b₂ hb₂] at hev
          have h1 : a₀⁻¹ * (a₁ * b₁) * b₀⁻¹ = a₀⁻¹ * (a₂ * b₂) * b₀⁻¹ := by
            simpa [mul_assoc] using hev
          exact mul_left_cancel (mul_right_cancel h1)
  obtain ⟨fA, fB, hinjA, hinjB, hcoll⟩ := hlift
  obtain ⟨hup1, hup2⟩ := exists_uniqueProducts_of_freeLift hA hB fA fB hinjA hinjB hcoll
  exact ⟨hup1, hup2, fun R₀ _ _ _ ↦ no_zd_and_trivialUnits_of_freeLift fA fB hinjA hinjB hcoll R₀⟩

/-! ### Section 5: Unique Geodesics and Tree-Ball Injectivity Radius -/

/-- Headline 3: unique geodesics up to `< L/2` and no simple Cayley-graph cycle of length
`k ≥ 3` inside any ball `g₀ * B(r)` with `2 * r + 2 < L`. -/
theorem cPrime_uniqueGeodesic_and_treeBall
    {n : ℕ} (R : List (Word n)) (lam : ℚ) (hlam : lam ≤ 1 / 6)
    (hcp : SatisfiesWeightedCPrime (fun _ => 1) R lam)
    (L : ℕ) (hL : ∀ r ∈ R, L ≤ r.length) :
    (∀ w₁ w₂ : Word n, w₁.length + w₂.length < L →
      evalWord R w₁ = evalWord R w₂ → FreeGroup.mk w₁ = FreeGroup.mk w₂) ∧
    (∀ (g₀ : PresGroup R) (r : ℕ), 2 * r + 2 < L →
      ∀ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → PresGroup R),
        Function.Injective c →
        (∀ i : Fin k, InWeightedBall (fun _ => 1) R r (g₀⁻¹ * c i)) →
        (∀ i : Fin k, ∃ l : Fin n × Bool,
          (c i)⁻¹ * c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = evalWord R [l]) →
        False) := by
  classical
  have hW : ∀ r ∈ R, L ≤ wordWeight (fun _ => 1) r := fun r hr ↦ by
    rw [WeightedMap.wordWeight_one]; exact hL r hr
  have huniq : ∀ w₁ w₂ : Word n, w₁.length + w₂.length < L →
      evalWord R w₁ = evalWord R w₂ → FreeGroup.mk w₁ = FreeGroup.mk w₂ := by
    intro w₁ w₂ hlen heq
    exact freeGroup_mk_eq_of_sum_wordWeight_lt hlam hcp hW heq
      (by rw [WeightedMap.wordWeight_one, WeightedMap.wordWeight_one]; exact hlen)
  refine ⟨huniq, ?_⟩
  intro g₀ r hr k hk c hc_inj hball hedge
  -- Minimum word length of `g₀⁻¹ * c i` for each `i : Fin k`.
  have hex_len : ∀ i : Fin k, ∃ m : ℕ, ∃ w : Word n, evalWord R w = g₀⁻¹ * c i ∧ w.length = m := by
    intro i
    obtain ⟨w, hw, _⟩ := hball i
    exact ⟨w.length, w, hw, rfl⟩
  let dist : Fin k → ℕ := fun i ↦ Nat.find (hex_len i)
  have hdist_spec : ∀ i : Fin k, ∃ w : Word n, evalWord R w = g₀⁻¹ * c i ∧ w.length = dist i :=
    fun i ↦ Nat.find_spec (hex_len i)
  have hdist_min : ∀ (i : Fin k) (w : Word n), evalWord R w = g₀⁻¹ * c i → dist i ≤ w.length :=
    fun i w hw ↦ Nat.find_min' (hex_len i) ⟨w, hw, rfl⟩
  have hdist_le_r : ∀ i : Fin k, dist i ≤ r := by
    intro i
    obtain ⟨w, hw, hwt⟩ := hball i
    rw [WeightedMap.wordWeight_one] at hwt
    exact le_trans (hdist_min i w hw) hwt
  -- Pick `i : Fin k` maximizing `dist i`.
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) dist huniv_ne
  let i_prev : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  let i_next : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (⟨(i_prev.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
    apply Fin.ext
    change ((i.1 + k - 1) % k + 1) % k = i.1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + k - 1 + 1 = i.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hprev_ne_next : i_prev ≠ i_next := by
    intro heq
    have hv : (i.1 + k - 1) % k = (i.1 + 1) % k := congrArg Fin.val heq
    by_cases h0 : i.1 = 0
    · rw [h0] at hv
      have h1 : (0 + k - 1) % k = k - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv; omega
    · by_cases hlast : i.1 + 1 = k
      · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
          rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        rw [h1, h2] at hv; omega
      · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
          rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hv; omega
  obtain ⟨w_prev, hw_prev_ev, hw_prev_len⟩ := hdist_spec i_prev
  obtain ⟨w_next, hw_next_ev, hw_next_len⟩ := hdist_spec i_next
  obtain ⟨l₁, hl₁⟩ := hedge i_prev
  obtain ⟨l₂, hl₂⟩ := hedge i
  rw [hprev_succ] at hl₁
  change (c i)⁻¹ * c i_next = evalWord R [l₂] at hl₂
  -- Both `w_prev ++ [l₁]` and `w_next ++ wordInv [l₂]` evaluate to `g₀⁻¹ * c i` and are reduced.
  have hev1 : evalWord R (w_prev ++ [l₁]) = g₀⁻¹ * c i := by
    rw [evalWord_append, hw_prev_ev, ← hl₁]; group
  have hev2 : evalWord R (w_next ++ wordInv [l₂]) = g₀⁻¹ * c i := by
    rw [evalWord_append, evalWord_wordInv, hw_next_ev, ← hl₂]; group
  -- Any minimal-length word for `g₀⁻¹ * c j` is freely reduced.
  have hmin_red : ∀ (j : Fin k) (w : Word n), evalWord R w = g₀⁻¹ * c j → w.length = dist j →
      IsFreelyReduced w := by
    intro j w hw hlen
    by_contra hnot
    have hred_lt : (FreeGroup.toWord (FreeGroup.mk w)).length < w.length := by
      have hne_red : FreeGroup.reduce w ≠ w := fun heq ↦ by
        have h1 := isFreelyReduced_of_freeGroup_toWord (FreeGroup.mk w)
        rw [FreeGroup.toWord_mk, heq] at h1
        exact hnot h1
      rw [FreeGroup.toWord_mk]
      have hle := wordWeight_freeGroup_reduce_le (fun _ => 1) w
      rw [WeightedMap.wordWeight_one, WeightedMap.wordWeight_one] at hle
      have hlt_or_eq := lt_or_eq_of_le hle
      rcases hlt_or_eq with hlt | heq_len
      · exact hlt
      · -- If `FreeGroup.reduce w` has the same length as `w`, it equals `w`.
        exfalso
        apply hne_red
        clear hnot hne_red hle hw hlen
        induction w with
        | nil => rfl
        | cons a t ih =>
          rw [FreeGroup.reduce.cons] at heq_len ⊢
          have hle_t := wordWeight_freeGroup_reduce_le (fun _ => 1) t
          rw [WeightedMap.wordWeight_one, WeightedMap.wordWeight_one] at hle_t
          cases hr : FreeGroup.reduce t with
          | nil =>
            rw [hr] at heq_len hle_t
            simp only [List.length_cons, List.length_nil] at heq_len
            have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst ht0; rfl
          | cons b rest =>
            have hle_t' : (b :: rest).length ≤ t.length := hr ▸ hle_t
            rw [hr] at heq_len
            dsimp only at heq_len ⊢
            split_ifs at heq_len ⊢ with h
            · simp only [List.length_cons] at heq_len hle_t'; omega
            · simp only [List.length_cons] at heq_len hle_t'
              have hlen_t : (FreeGroup.reduce t).length = t.length := by
                rw [hr]; simp only [List.length_cons]; omega
              have hteq : FreeGroup.reduce t = t := ih hlen_t
              rw [← hr, hteq]
    have hev_red : evalWord R (FreeGroup.toWord (FreeGroup.mk w)) = g₀⁻¹ * c j := by
      unfold evalWord; rw [FreeGroup.mk_toWord]; exact hw
    have hge := hdist_min j (FreeGroup.toWord (FreeGroup.mk w)) hev_red
    omega
  -- Appending a single letter to a minimal word of length `≤ dist i` that lands at `g₀⁻¹ * c i`
  -- cannot cancel the last letter, hence stays freely reduced.
  have happend_red : ∀ (j : Fin k) (w : Word n) (l : Fin n × Bool),
      evalWord R w = g₀⁻¹ * c j → w.length = dist j →
      evalWord R (w ++ [l]) = g₀⁻¹ * c i → IsFreelyReduced (w ++ [l]) := by
    intro j w l hw hlen hwl
    have hw_red := hmin_red j w hw hlen
    refine isFreelyReduced_append hw_red (fun p hp ↦ by simp at hp) (fun hne _ ↦ ?_)
    by_contra htrue
    have hinv : isInvLetter (w.getLast hne) l = true := by
      cases h : isInvLetter (w.getLast hne) l <;> simp_all
    rcases List.eq_nil_or_concat w with rfl | ⟨w', a, rfl⟩
    · exact hne rfl
    · have hlast : (w'.concat a).getLast hne = a := by simp
      rw [hlast] at hinv
      rw [List.concat_eq_append] at hlen hwl
      have hpair : evalWord R [a, l] = 1 := by
        simp only [isInvLetter, Bool.and_eq_true, beq_iff_eq] at hinv
        have hl_eq : l = (a.1, !a.2) :=
          Prod.ext hinv.1.symm (by cases h1 : a.2 <;> cases h2 : l.2 <;> simp_all)
        rw [hl_eq]
        unfold evalWord
        have : FreeGroup.mk [a, (a.1, !a.2)] = 1 := by
          change FreeGroup.mk ([a] ++ wordInv [a]) = 1
          change FreeGroup.mk [a] * FreeGroup.mk (wordInv [a]) = 1
          rw [freeGroup_mk_wordInv, mul_inv_cancel]
        rw [this, map_one]
      have hev_w' : evalWord R w' = g₀⁻¹ * c i := by
        have hcat : w' ++ [a] ++ [l] = w' ++ [a, l] := by simp [List.append_assoc]
        rw [hcat, evalWord_append, hpair, mul_one] at hwl
        exact hwl
      have hge := hdist_min i w' hev_w'
      have hmax_j : dist j ≤ dist i := hi_max j (Finset.mem_univ j)
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  have hred1 : IsFreelyReduced (w_prev ++ [l₁]) :=
    happend_red i_prev w_prev l₁ hw_prev_ev hw_prev_len hev1
  have hred2 : IsFreelyReduced (w_next ++ [(l₂.1, !l₂.2)]) :=
    happend_red i_next w_next (l₂.1, !l₂.2) hw_next_ev hw_next_len
      (by simpa [wordInv] using hev2)
  have hlen_sum : (w_prev ++ [l₁]).length + (w_next ++ [(l₂.1, !l₂.2)]).length < L := by
    simp only [List.length_append, List.length_singleton, hw_prev_len, hw_next_len]
    have := hdist_le_r i_prev; have := hdist_le_r i_next; omega
  have hmk_eq : FreeGroup.mk (w_prev ++ [l₁]) = FreeGroup.mk (w_next ++ [(l₂.1, !l₂.2)]) :=
    huniq _ _ hlen_sum (hev1.trans (by simpa [wordInv] using hev2.symm))
  have hlist_eq : w_prev ++ [l₁] = w_next ++ [(l₂.1, !l₂.2)] := by
    have htw := congrArg FreeGroup.toWord hmk_eq
    rwa [freeGroup_toWord_mk_of_isFreelyReduced hred1,
      freeGroup_toWord_mk_of_isFreelyReduced hred2] at htw
  have hw_eq : w_prev = w_next :=
    List.append_inj_left' hlist_eq (by simp)
  have hc_eq : c i_prev = c i_next := by
    apply mul_left_cancel (a := g₀⁻¹)
    rw [← hw_prev_ev, ← hw_next_ev, hw_eq]
  exact hprev_ne_next (hc_inj hc_eq)

end C0Units2.PositiveDiag
