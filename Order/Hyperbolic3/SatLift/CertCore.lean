/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.BvsCNF
public import Order.Hyperbolic3.SatLift.Instances

/-!
# Mathlib-Free Sharded Kernel Soundness Core for `univ2` and `f2` SAT Certificates

Provides compact, kernel-reducible (`VTree` + GMP `Nat`, zero `Std.HashMap`, zero Mathlib imports)
verification primitives and composable shard predicates for both:
* all-domain peeled two-sided unit CNFs (`univ2`), and
* exact `𝔽₂` parity-chain two-sided unit CNFs (`f2`).

Every shard module imports only `BVS`, `SatLift.BvsCNF`, and `SatLift.CertCore`, keeping shard
compilation fast and memory-bounded while leaving zero semantic gap between the group-ring unit
problem and the `BVS`-verified CNF.
-/

@[expose] public section

namespace SatLift.CertCore

open BVS SatLift.BvsCNF SatLift.Instances

/-! ### Section 1: `Mat2 P` strict order and well-formedness -/

/-- Canonical reduced entries `< P` for `Mat2 P`. -/
def matWf {P : Nat} (M : Mat2 P) : Bool :=
  M.a00 < P && M.a01 < P && M.a10 < P && M.a11 < P

/-- Lexicographical strict order on `Mat2 P`. -/
def matLt {P : Nat} (x y : Mat2 P) : Bool :=
  if x.a00 != y.a00 then x.a00 < y.a00
  else if x.a01 != y.a01 then x.a01 < y.a01
  else if x.a10 != y.a10 then x.a10 < y.a10
  else x.a11 < y.a11

theorem matLt_irrefl {P : Nat} (x : Mat2 P) : matLt x x = false := by
  simp [matLt]

private theorem matLt_iff {P : Nat} (x y : Mat2 P) :
    matLt x y = true ↔
      x.a00 < y.a00 ∨
      (x.a00 = y.a00 ∧ (x.a01 < y.a01 ∨
        (x.a01 = y.a01 ∧ (x.a10 < y.a10 ∨ (x.a10 = y.a10 ∧ x.a11 < y.a11))))) := by
  unfold matLt
  by_cases h0 : (x.a00 != y.a00) = true
  · have h0' : x.a00 ≠ y.a00 := bne_iff_ne.mp h0
    rw [h0]; simp only [↓reduceIte, decide_eq_true_eq, h0', false_and, or_false]
  · have h0' : x.a00 = y.a00 := Classical.not_not.mp fun hn => h0 (bne_iff_ne.mpr hn)
    have h0f : (x.a00 != y.a00) = false := Bool.eq_false_iff.mpr h0
    rw [h0f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h0']
    simp only [Nat.lt_irrefl, false_or, true_and]
    by_cases h1 : (x.a01 != y.a01) = true
    · have h1' : x.a01 ≠ y.a01 := bne_iff_ne.mp h1
      rw [h1]; simp only [↓reduceIte, decide_eq_true_eq, h1', false_and, or_false]
    · have h1' : x.a01 = y.a01 := Classical.not_not.mp fun hn => h1 (bne_iff_ne.mpr hn)
      have h1f : (x.a01 != y.a01) = false := Bool.eq_false_iff.mpr h1
      rw [h1f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h1']
      simp only [Nat.lt_irrefl, false_or, true_and]
      by_cases h2 : (x.a10 != y.a10) = true
      · have h2' : x.a10 ≠ y.a10 := bne_iff_ne.mp h2
        rw [h2]; simp only [↓reduceIte, decide_eq_true_eq, h2', false_and, or_false]
      · have h2' : x.a10 = y.a10 := Classical.not_not.mp fun hn => h2 (bne_iff_ne.mpr hn)
        have h2f : (x.a10 != y.a10) = false := Bool.eq_false_iff.mpr h2
        rw [h2f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h2']
        simp only [Nat.lt_irrefl, false_or, true_and, decide_eq_true_eq]

theorem matLt_trans {P : Nat} {x y z : Mat2 P}
    (h1 : matLt x y = true) (h2 : matLt y z = true) : matLt x z = true := by
  rw [matLt_iff] at h1 h2 ⊢
  omega

theorem matLt_ne {P : Nat} {x y : Mat2 P} (h : matLt x y = true) : x ≠ y := by
  intro heq; subst heq; rw [matLt_irrefl] at h; cases h

/-! ### Section 2: Perfect binary lookup tree `VTree` -/

/-- Perfect binary tree indexed by `Nat` keys (same lookup pattern as `BVS.LTree`). -/
inductive VTree (α : Type) where
  | leaf : Option α → VTree α
  | node : VTree α → VTree α → VTree α

/-- O(depth) lookup in a `VTree` starting at half-width `H = 2^(D - 1)`. -/
def VTree.get {α : Type} : VTree α → Nat → Nat → Option α
  | .leaf o, _, _ => o
  | .node l r, H, k =>
    if Nat.ble H k then r.get (H / 2) (k - H) else l.get (H / 2) k

/-- Check that all nonempty leaves in `t` have strictly increasing `Mat2 P` keys from left to
right, returning `some none` if empty or `some (some (minKey, maxKey))` if nonempty. -/
def VTree.checkSorted {α : Type} {P : Nat} (key : α → Mat2 P) :
    VTree α → Option (Option (Mat2 P × Mat2 P))
  | .leaf none => some none
  | .leaf (some x) => some (some (key x, key x))
  | .node l r =>
    match l.checkSorted key, r.checkSorted key with
    | some none, some ro => some ro
    | some lo, some none => some lo
    | some (some (lMin, lMax)), some (some (rMin, rMax)) =>
      if matLt lMax rMin then some (some (lMin, rMax)) else none
    | _, _ => none

private theorem vtree_checkSorted_none {α : Type} {P : Nat} (key : α → Mat2 P) :
    ∀ (t : VTree α), t.checkSorted key = some none → ∀ H k, t.get H k = none := by
  intro t
  induction t with
  | leaf o =>
    cases o with
    | none => intro _ _ _; rfl
    | some x => intro h; cases h
  | node l r ihl ihr =>
    intro h H k
    unfold VTree.checkSorted at h
    cases hl : l.checkSorted key <;> cases hr : r.checkSorted key <;> simp [hl, hr] at h
    rename_i lo ro
    cases lo <;> cases ro <;> simp at h
    · unfold VTree.get
      by_cases hble : Nat.ble H k = true
      · simp only [hble, ↓reduceIte]; exact ihr hr _ _
      · simp only [hble, Bool.false_eq_true, ↓reduceIte]; exact ihl hl _ _

/-- Prove `lo ≤ hi` alongside bounds in one mutual induction. -/
private theorem vtree_checkSorted_full {α : Type} {P : Nat} (key : α → Mat2 P) :
    ∀ (t : VTree α) (lo hi : Mat2 P),
      t.checkSorted key = some (some (lo, hi)) →
      (lo = hi ∨ matLt lo hi = true) ∧
      ∀ H k x, t.get H k = some x →
        (lo = key x ∨ matLt lo (key x) = true) ∧ (key x = hi ∨ matLt (key x) hi = true) := by
  intro t
  induction t with
  | leaf o =>
    intro lo hi h
    cases o with
    | none => cases h
    | some y =>
      simp only [VTree.checkSorted, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Or.inl rfl, fun _ _ x hx => ?_⟩
      simp only [VTree.get, Option.some.injEq] at hx; subst hx
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  | node l r ihl ihr =>
    intro lo hi h
    unfold VTree.checkSorted at h
    cases hl : l.checkSorted key <;> cases hr : r.checkSorted key <;> simp [hl, hr] at h
    rename_i loOpt roOpt
    cases loOpt with
    | none =>
      cases roOpt with
      | none => simp at h
      | some rp =>
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ : rp.1 = lo ∧ rp.2 = hi := Prod.mk.inj h
        obtain ⟨hrord, hrbd⟩ := ihr rp.1 rp.2 hr
        refine ⟨hrord, fun H k x hx => ?_⟩
        unfold VTree.get at hx
        by_cases hble : Nat.ble H k = true
        · simp only [hble, ↓reduceIte] at hx; exact hrbd _ _ x hx
        · simp only [hble, Bool.false_eq_true, ↓reduceIte] at hx
          rw [vtree_checkSorted_none key l hl] at hx; cases hx
    | some lp =>
      cases roOpt with
      | none =>
        simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ : lp.1 = lo ∧ lp.2 = hi := Prod.mk.inj h
        obtain ⟨hlord, hlbd⟩ := ihl lp.1 lp.2 hl
        refine ⟨hlord, fun H k x hx => ?_⟩
        unfold VTree.get at hx
        by_cases hble : Nat.ble H k = true
        · simp only [hble, ↓reduceIte] at hx
          rw [vtree_checkSorted_none key r hr] at hx; cases hx
        · simp only [hble, Bool.false_eq_true, ↓reduceIte] at hx; exact hlbd _ _ x hx
      | some rp =>
        by_cases hlt : matLt lp.2 rp.1 = true
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hlord, hlbd⟩ := ihl lp.1 lp.2 hl
          obtain ⟨hrord, hrbd⟩ := ihr rp.1 rp.2 hr
          have hle_lt : ∀ a b c : Mat2 P,
              (a = b ∨ matLt a b = true) → matLt b c = true → matLt a c = true := by
            intro a b c hab hbc
            rcases hab with rfl | h1
            · exact hbc
            · exact matLt_trans h1 hbc
          have hlt_le : ∀ a b c : Mat2 P,
              matLt a b = true → (b = c ∨ matLt b c = true) → matLt a c = true := by
            intro a b c hab hbc
            rcases hbc with rfl | h2
            · exact hab
            · exact matLt_trans hab h2
          refine ⟨Or.inr (hlt_le lp.1 rp.1 rp.2 (hle_lt lp.1 lp.2 rp.1 hlord hlt) hrord),
            fun H k x hx => ?_⟩
          unfold VTree.get at hx
          by_cases hble : Nat.ble H k = true
          · simp only [hble, ↓reduceIte] at hx
            obtain ⟨h1, h2⟩ := hrbd _ _ x hx
            exact ⟨Or.inr (hlt_le lp.1 rp.1 (key x) (hle_lt lp.1 lp.2 rp.1 hlord hlt) h1), h2⟩
          · simp only [hble, Bool.false_eq_true, ↓reduceIte] at hx
            obtain ⟨h1, h2⟩ := hlbd _ _ x hx
            exact ⟨h1, Or.inr (hlt_le (key x) rp.1 rp.2 (hle_lt (key x) lp.2 rp.1 h2 hlt) hrord)⟩
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Strictly sorted `VTree` has unique entries per `Mat2 P` key (no `dimsOK` needed!). -/
theorem VTree.checkSorted_inj {α : Type} {P : Nat} (key : α → Mat2 P) :
    ∀ (t : VTree α), (t.checkSorted key).isSome = true →
      ∀ H k₁ k₂ x₁ x₂, t.get H k₁ = some x₁ → t.get H k₂ = some x₂ →
        key x₁ = key x₂ → x₁ = x₂ := by
  intro t
  induction t with
  | leaf o =>
    intro _ H k₁ k₂ x₁ x₂ h1 h2 _
    simp only [VTree.get] at h1 h2
    have : some x₁ = some x₂ := h1.symm.trans h2
    exact Option.some.inj this
  | node l r ihl ihr =>
    intro h H k₁ k₂ x₁ x₂ h1 h2 hkeq
    cases hcs : (VTree.node l r).checkSorted key with
    | none => simp [hcs] at h
    | some opt =>
      unfold VTree.checkSorted at hcs
      cases hl : l.checkSorted key <;> cases hr : r.checkSorted key <;> simp [hl, hr] at hcs
      rename_i loOpt roOpt
      unfold VTree.get at h1 h2
      by_cases hb1 : Nat.ble H k₁ = true <;> by_cases hb2 : Nat.ble H k₂ = true
      · simp only [hb1, hb2, ↓reduceIte] at h1 h2
        exact ihr (by simp [hr]) _ _ _ _ _ h1 h2 hkeq
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        -- x₁ in r, x₂ in l → key x₂ < key x₁, contradiction!
        cases loOpt with
        | none => rw [vtree_checkSorted_none key l hl] at h2; cases h2
        | some lp =>
          cases roOpt with
          | none => rw [vtree_checkSorted_none key r hr] at h1; cases h1
          | some rp =>
            by_cases hlt : matLt lp.2 rp.1 = true
            · obtain ⟨_, hlbd⟩ := vtree_checkSorted_full key l lp.1 lp.2 hl
              obtain ⟨_, hrbd⟩ := vtree_checkSorted_full key r rp.1 rp.2 hr
              have h2le := (hlbd _ _ x₂ h2).2
              have h1ge := (hrbd _ _ x₁ h1).1
              have hlt1 : matLt (key x₂) rp.1 = true := by
                rcases h2le with heq | h'
                · rw [heq]; exact hlt
                · exact matLt_trans h' hlt
              have hlt2 : matLt (key x₂) (key x₁) = true := by
                rcases h1ge with heq | h'
                · rw [← heq]; exact hlt1
                · exact matLt_trans hlt1 h'
              exact absurd hkeq.symm (matLt_ne hlt2)
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hcs; cases hcs
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        -- x₁ in l, x₂ in r → key x₁ < key x₂, contradiction!
        cases loOpt with
        | none => rw [vtree_checkSorted_none key l hl] at h1; cases h1
        | some lp =>
          cases roOpt with
          | none => rw [vtree_checkSorted_none key r hr] at h2; cases h2
          | some rp =>
            by_cases hlt : matLt lp.2 rp.1 = true
            · obtain ⟨_, hlbd⟩ := vtree_checkSorted_full key l lp.1 lp.2 hl
              obtain ⟨_, hrbd⟩ := vtree_checkSorted_full key r rp.1 rp.2 hr
              have h1le := (hlbd _ _ x₁ h1).2
              have h2ge := (hrbd _ _ x₂ h2).1
              have hlt1 : matLt (key x₁) rp.1 = true := by
                rcases h1le with heq | h'
                · rw [heq]; exact hlt
                · exact matLt_trans h' hlt
              have hlt2 : matLt (key x₁) (key x₂) = true := by
                rcases h2ge with heq | h'
                · rw [← heq]; exact hlt1
                · exact matLt_trans hlt1 h'
              exact absurd hkeq (matLt_ne hlt2)
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hcs; cases hcs
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact ihl (by simp [hl]) _ _ _ _ _ h1 h2 hkeq

/-! ### Section 3: Element-tree agreement check -/

/-- Check that `elemT.get H_n i == some elems[i]` for all `i` starting at `idx`. -/
def checkElemListAux {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat) :
    Nat → List (Mat2 P) → Bool
  | _, [] => true
  | idx, m :: ms => (elemT.get H_n idx == some m) && checkElemListAux elemT H_n (idx + 1) ms

/-- Check that `elemT` stores `elems` at indices `0 .. elems.length - 1`. -/
def checkElemList {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat) (elems : List (Mat2 P)) : Bool :=
  checkElemListAux elemT H_n 0 elems

theorem checkElemList_sound {P : Nat} {elemT : VTree (Mat2 P)} {H_n : Nat} {elems : List (Mat2 P)}
    (h : checkElemList elemT H_n elems = true) :
    ∀ (i : Nat) (hi : i < elems.length), elemT.get H_n i = some (elems[i]'hi) := by
  have hgen : ∀ (xs : List (Mat2 P)) (start : Nat),
      checkElemListAux elemT H_n start xs = true →
      ∀ (k : Nat) (hk : k < xs.length), elemT.get H_n (start + k) = some (xs[k]'hk) := by
    intro xs
    induction xs with
    | nil => intro _ _ k hk; cases hk
    | cons m ms ih =>
      intro start hc k hk
      simp only [checkElemListAux, Bool.and_eq_true, beq_iff_eq] at hc
      cases k with
      | zero => simpa using hc.1
      | succ k' =>
        have h' := ih (start + 1) hc.2 k' (Nat.lt_of_succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h'
  intro i hi
  simpa using hgen elems 0 h i hi

/-! ### Section 4: `univ2` sharded soundness checker -/

/-- Fibre entry for `univ2`: either peeled (with winning rank and pair) or surviving (with var list). -/
inductive Univ2Fib (P : Nat) where
  | peeled (h : Mat2 P) (winRank winI winJ : Nat) : Univ2Fib P
  | surv (h : Mat2 P) (vars : List Nat) : Univ2Fib P
  deriving DecidableEq

/-- Key matrix `h` of a `Univ2Fib P`. -/
def Univ2Fib.key {P : Nat} : Univ2Fib P → Mat2 P
  | .peeled h _ _ _ => h
  | .surv h _ => h

/-- Per-pair soundness properties for `univ2` on pair `(i, j)`. -/
def Univ2PairProp {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax i j : Nat) : Prop :=
  ∃ (gi gj : Mat2 P) (rank tag fidLR fidRL : Nat) (eLR eRL : Univ2Fib P),
    elemT.get H_n i = some gi ∧
    elemT.get H_n j = some gj ∧
    pairT.get H_p (i * n + j) = some (rank, tag) ∧
    fibLRT.get H_f fidLR = some eLR ∧ eLR.key = gi * gj ∧
    fibRLT.get H_f fidRL = some eRL ∧ eRL.key = gj * gi ∧
    (rank < Rmax →
      (tag = 0 ∧ gi * gj ≠ (1 : Mat2 P) ∧ eLR = .peeled (gi * gj) rank i j) ∨
      (tag = 1 ∧ gj * gi ≠ (1 : Mat2 P) ∧ eRL = .peeled (gj * gi) rank i j)) ∧
    (¬ (rank < Rmax) →
      rank = Rmax ∧ 2 * n ≤ tag ∧ varT.get H_v tag = some (i, j) ∧
      (∃ varsLR, eLR = .surv (gi * gj) varsLR ∧ tag ∈ varsLR) ∧
      (∃ varsRL, eRL = .surv (gj * gi) varsRL ∧ tag ∈ varsRL)) ∧
    (∀ winR winI winJ, eLR = .peeled (gi * gj) winR winI winJ →
      (i = winI ∧ j = winJ) ∨ rank < winR) ∧
    (∀ winR winI winJ, eRL = .peeled (gj * gi) winR winI winJ →
      (i = winI ∧ j = winJ) ∨ rank < winR)

/-- Composable row-slice invariant for `univ2` (`lo ≤ i < hi`, `j < n`). -/
def Univ2RowOK {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i < hi → j < n →
    Univ2PairProp elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i j

theorem Univ2RowOK.trans {P : Nat} {elemT : VTree (Mat2 P)} {H_n : Nat}
    {pairT : VTree (Nat × Nat)} {H_p : Nat}
    {varT : VTree (Nat × Nat)} {H_v : Nat}
    {fibLRT fibRLT : VTree (Univ2Fib P)} {H_f n Rmax lo mid hi : Nat}
    (h1 : Univ2RowOK elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax lo mid)
    (h2 : Univ2RowOK elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax mid hi) :
    Univ2RowOK elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax lo hi := by
  intro i j hlo hlt hj
  by_cases hm : i < mid
  · exact h1 i j hlo hm hj
  · exact h2 i j (Nat.le_of_not_lt hm) hlt hj

/-- Executable checker for one `(i, j)` pair of `univ2`. -/
def checkUniv2Pair {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax i j fidLR fidRL : Nat) : Bool :=
  match elemT.get H_n i, elemT.get H_n j, pairT.get H_p (i * n + j),
      fibLRT.get H_f fidLR, fibRLT.get H_f fidRL with
  | some gi, some gj, some (rank, tag), some eLR, some eRL =>
    let hLR := gi * gj
    let hRL := gj * gi
    if eLR.key == hLR && eRL.key == hRL then
      let peelOk :=
        if rank < Rmax then
          if tag == 0 then
            (hLR != (1 : Mat2 P)) && (eLR == .peeled hLR rank i j)
          else
            (tag == 1) && (hRL != (1 : Mat2 P)) && (eRL == .peeled hRL rank i j)
        else
          (rank == Rmax) && (2 * n ≤ tag) && (varT.get H_v tag == some (i, j)) &&
          (match eLR with | .surv _ varsLR => varsLR.contains tag | _ => false) &&
          (match eRL with | .surv _ varsRL => varsRL.contains tag | _ => false)
      let domLR := match eLR with
        | .peeled _ winR winI winJ => (i == winI && j == winJ) || (rank < winR)
        | .surv _ _ => true
      let domRL := match eRL with
        | .peeled _ winR winI winJ => (i == winI && j == winJ) || (rank < winR)
        | .surv _ _ => true
      peelOk && domLR && domRL
    else false
  | _, _, _, _, _ => false

private theorem checkUniv2Pair_sound {P : Nat} {elemT : VTree (Mat2 P)} {H_n : Nat}
    {pairT : VTree (Nat × Nat)} {H_p : Nat}
    {varT : VTree (Nat × Nat)} {H_v : Nat}
    {fibLRT fibRLT : VTree (Univ2Fib P)} {H_f n Rmax i j fidLR fidRL : Nat}
    (h : checkUniv2Pair elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i j fidLR fidRL = true) :
    Univ2PairProp elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i j := by
  unfold checkUniv2Pair at h
  cases hgi : elemT.get H_n i with
  | none => simp [hgi] at h
  | some gi =>
  cases hgj : elemT.get H_n j with
  | none => simp [hgi, hgj] at h
  | some gj =>
  cases hp : pairT.get H_p (i * n + j) with
  | none => simp [hgi, hgj, hp] at h
  | some rt =>
  cases heLR : fibLRT.get H_f fidLR with
  | none => simp [hgi, hgj, hp, heLR] at h
  | some eLR =>
  cases heRL : fibRLT.get H_f fidRL with
  | none => simp [hgi, hgj, hp, heLR, heRL] at h
  | some eRL =>
  simp only [hgi, hgj, hp, heLR, heRL] at h
  rcases rt with ⟨rank, tag⟩
  dsimp only at h
  by_cases hkeys : (eLR.key == gi * gj && eRL.key == gj * gi) = true
  · simp only [hkeys, ↓reduceIte, Bool.and_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hkeys
    obtain ⟨⟨hpeel, hdomLR⟩, hdomRL⟩ := h
    refine ⟨gi, gj, rank, tag, fidLR, fidRL, eLR, eRL, hgi, hgj, hp, heLR, hkeys.1, heRL, hkeys.2,
      ?_, ?_, ?_, ?_⟩
    · intro hlt
      simp only [hlt, ↓reduceIte] at hpeel
      by_cases ht0 : (tag == 0) = true
      · simp only [ht0, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpeel
        exact Or.inl ⟨beq_iff_eq.mp ht0, hpeel.1, hpeel.2⟩
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpeel
        exact Or.inr ⟨hpeel.1.1, hpeel.1.2, hpeel.2⟩
    · intro hnlt
      simp only [hnlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpeel
      obtain ⟨⟨⟨⟨hrEq, h2n⟩, hvar⟩, hlrS⟩, hrlS⟩ := hpeel
      refine ⟨hrEq, h2n, hvar, ?_, ?_⟩
      · cases eLR with
        | peeled _ _ _ _ => simp at hlrS
        | surv h' varsLR =>
          have hEq : h' = gi * gj := hkeys.1
          subst hEq
          exact ⟨varsLR, rfl, List.contains_iff_mem.mp hlrS⟩
      · cases eRL with
        | peeled _ _ _ _ => simp at hrlS
        | surv h' varsRL =>
          have hEq : h' = gj * gi := hkeys.2
          subst hEq
          exact ⟨varsRL, rfl, List.contains_iff_mem.mp hrlS⟩
    · intro winR winI winJ heq
      subst heq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdomLR
      exact hdomLR
    · intro winR winI winJ heq
      subst heq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdomRL
      exact hdomRL
  · simp only [hkeys, Bool.false_eq_true, ↓reduceIte] at h

/-- Check one row `i` across `j = 0 .. n - 1` given `rowData : List (Nat × Nat)`. -/
def checkUniv2RowAux {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax i : Nat) :
    Nat → List (Nat × Nat) → Bool
  | j, [] => j == n
  | j, (fidLR, fidRL) :: rest =>
    checkUniv2Pair elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i j fidLR fidRL &&
      checkUniv2RowAux elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i (j + 1) rest

/-- Check a contiguous slice of rows `lo .. hi - 1` for `univ2`. -/
def checkUniv2Rows {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax : Nat) :
    Nat → Nat → List (List (Nat × Nat)) → Bool
  | cur, hi, [] => cur == hi
  | cur, hi, row :: rest =>
    (cur < hi) &&
      checkUniv2RowAux elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax cur 0 row &&
      checkUniv2Rows elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax (cur + 1) hi rest

theorem checkUniv2Rows_sound {P : Nat} {elemT : VTree (Mat2 P)} {H_n : Nat}
    {pairT : VTree (Nat × Nat)} {H_p : Nat}
    {varT : VTree (Nat × Nat)} {H_v : Nat}
    {fibLRT fibRLT : VTree (Univ2Fib P)} {H_f n Rmax lo hi : Nat}
    {rows : List (List (Nat × Nat))}
    (h : checkUniv2Rows elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax lo hi rows = true) :
    Univ2RowOK elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax lo hi := by
  have hrow : ∀ (i : Nat) (xs : List (Nat × Nat)) (start : Nat),
      checkUniv2RowAux elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i start xs = true →
      ∀ j, start ≤ j → j < n →
        Univ2PairProp elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax i j := by
    intro i xs
    induction xs with
    | nil =>
      intro start hc j hle hlt
      simp only [checkUniv2RowAux, beq_iff_eq] at hc
      omega
    | cons p rest ih =>
      intro start hc j hle hlt
      rcases p with ⟨fidLR, fidRL⟩
      simp only [checkUniv2RowAux, Bool.and_eq_true] at hc
      by_cases hj : j = start
      · subst hj; exact checkUniv2Pair_sound hc.1
      · exact ih (start + 1) hc.2 j (by omega) hlt
  have hgen : ∀ (rs : List (List (Nat × Nat))) (cur : Nat),
      checkUniv2Rows elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax cur hi rs = true →
      Univ2RowOK elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax cur hi := by
    intro rs
    induction rs with
    | nil =>
      intro cur hc i j hlo hlt _
      simp only [checkUniv2Rows, beq_iff_eq] at hc
      omega
    | cons r rest ih =>
      intro cur hc i j hlo hlt hj
      simp only [checkUniv2Rows, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases hi_eq : i = cur
      · subst hi_eq; exact hrow i r 0 hc.1.2 j (Nat.zero_le j) hj
      · exact ih (cur + 1) hc.2 i j (by omega) hlt hj
  exact hgen rows lo h

/-- Clause validity hint for `univ2`. -/
inductive Univ2ClauseHint where
  | cardXAll
  | cardXOne (k : Nat)
  | cardYAll
  | cardYOne (k : Nat)
  | peeled (i j : Nat)
  | tseitin (v : Nat)
  | idFib (isLR : Bool) (fid : Nat)
  | nonIdFib (isLR : Bool) (fid vNeg : Nat)

/-- Check `c == [(base, true), ..., (base + n - 1, true)]`. -/
def checkAllPosRange (c : BVS.Clause) (base n : Nat) : Bool :=
  c == (List.range n).map fun k => (base + k, true)

/-- Check `c == (base + skip, false) :: ((List.range n).filter (· != skip)).map (fun k => (base + k, true))`. -/
def checkCardOne (c : BVS.Clause) (base n skip : Nat) : Bool :=
  c == (base + skip, false) ::
    ((List.range n).filter (· != skip)).map fun k => (base + k, true)

/-- Executable single-clause validator for `univ2`. -/
def checkUniv2Clause {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax : Nat)
    (c : BVS.Clause) (hint : Univ2ClauseHint) : Bool :=
  match hint with
  | .cardXAll => checkAllPosRange c 0 n
  | .cardXOne k => (k < n) && checkCardOne c 0 n k
  | .cardYAll => checkAllPosRange c n n
  | .cardYOne k => (k < n) && checkCardOne c n n k
  | .peeled i j =>
    (i < n) && (j < n) && (c == [(i, false), (n + j, false)]) &&
    match pairT.get H_p (i * n + j) with
    | some (r, _) => r < Rmax
    | none => false
  | .tseitin v =>
    (2 * n ≤ v) &&
    match varT.get H_v v with
    | some (i, j) =>
      (i < n) && (j < n) &&
      (c == [(i, false), (n + j, false), (v, true)] ||
       c == [(v, false), (i, true)] ||
       c == [(v, false), (n + j, true)])
    | none => false
  | .idFib isLR fid =>
    match (if isLR then fibLRT else fibRLT).get H_f fid with
    | some (.surv h vars) => (h == (1 : Mat2 P)) && (c == vars.map fun v => (v, true))
    | _ => false
  | .nonIdFib isLR fid vNeg =>
    match (if isLR then fibLRT else fibRLT).get H_f fid, varT.get H_v vNeg with
    | some (.surv h vars), some (iN, jN) =>
      if (h != (1 : Mat2 P)) && (2 * n ≤ vNeg) && (iN < n) && (jN < n) then
        match elemT.get H_n iN, elemT.get H_n jN with
        | some gi, some gj =>
          let prod := if isLR then gi * gj else gj * gi
          (prod == h) &&
          match vars with
          | [v0, v1] =>
            ((vNeg == v0) && (c == [(v0, false), (v1, true)])) ||
            ((vNeg == v1) && (c == [(v0, true), (v1, false)]))
          | _ => c == (vNeg, false) :: (vars.filter (· != vNeg)).map fun v => (v, true)
        | _, _ => false
      else false
    | _, _ => false

/-- Semantic validity predicate for one `univ2` clause (purely in terms of the static `VTree`s). -/
def Univ2ClauseValid {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax : Nat)
    (c : BVS.Clause) : Prop :=
  ∃ hint : Univ2ClauseHint,
    checkUniv2Clause elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax c hint = true

/-- Composable segment validity predicate for `univ2`. -/
def Univ2SegValid {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax : Nat)
    (seg : List BVS.Clause) : Prop :=
  ∀ c ∈ seg, Univ2ClauseValid elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax c

theorem Univ2SegValid.append {P : Nat} {elemT : VTree (Mat2 P)} {H_n : Nat}
    {pairT : VTree (Nat × Nat)} {H_p : Nat}
    {varT : VTree (Nat × Nat)} {H_v : Nat}
    {fibLRT fibRLT : VTree (Univ2Fib P)} {H_f n Rmax : Nat}
    {s₁ s₂ : List BVS.Clause}
    (h1 : Univ2SegValid elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax s₁)
    (h2 : Univ2SegValid elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax s₂) :
    Univ2SegValid elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax (s₁ ++ s₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

/-- Executable segment checker for `univ2`. -/
def checkUniv2Seg {P : Nat} (elemT : VTree (Mat2 P)) (H_n : Nat)
    (pairT : VTree (Nat × Nat)) (H_p : Nat)
    (varT : VTree (Nat × Nat)) (H_v : Nat)
    (fibLRT fibRLT : VTree (Univ2Fib P)) (H_f n Rmax : Nat) :
    List BVS.Clause → List Univ2ClauseHint → Bool
  | [], [] => true
  | c :: cs, h :: hs =>
    checkUniv2Clause elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax c h &&
      checkUniv2Seg elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax cs hs
  | _, _ => false

theorem checkUniv2Seg_sound {P : Nat} {elemT : VTree (Mat2 P)} {H_n : Nat}
    {pairT : VTree (Nat × Nat)} {H_p : Nat}
    {varT : VTree (Nat × Nat)} {H_v : Nat}
    {fibLRT fibRLT : VTree (Univ2Fib P)} {H_f n Rmax : Nat} :
    ∀ {seg : List BVS.Clause} {hints : List Univ2ClauseHint},
      checkUniv2Seg elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax seg hints = true →
      Univ2SegValid elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax seg := by
  intro seg
  induction seg with
  | nil => intro hints _ c hc; cases hc
  | cons c cs ih =>
    intro hints h
    cases hints with
    | nil => cases h
    | cons ht hts =>
      simp only [checkUniv2Seg, Bool.and_eq_true] at h
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl'
      · exact ⟨ht, h.1⟩
      · exact ih h.2 cl hcl'

/-- Complete Mathlib-free certificate bundle for a `univ2` instance. -/
structure Univ2CertBundle (P : Nat) (elems : List (Mat2 P)) (F : List BVS.Clause) where
  elemT : VTree (Mat2 P)
  H_n : Nat
  pairT : VTree (Nat × Nat)
  H_p : Nat
  varT : VTree (Nat × Nat)
  H_v : Nat
  fibLRT : VTree (Univ2Fib P)
  fibRLT : VTree (Univ2Fib P)
  H_f : Nat
  Rmax : Nat
  hElems : checkElemList elemT H_n elems = true
  hSortLR : (fibLRT.checkSorted Univ2Fib.key).isSome = true
  hSortRL : (fibRLT.checkSorted Univ2Fib.key).isSome = true
  hRows : Univ2RowOK elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f elems.length Rmax 0 elems.length
  hSegs : Univ2SegValid elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f elems.length Rmax F
  hUnsat : CnfUnsat F

/-! ### Section 5: `f2` sharded soundness checker -/

/-- Fibre entry for `f2`: product matrix `h` and strictly increasing list of pair variables `vars`. -/
structure F2Fib (P : Nat) where
  h : Mat2 P
  vars : List Nat
  deriving DecidableEq

/-- Check that a list of `Nat`s is strictly increasing (hence `Nodup`). -/
def checkStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && checkStrictlyInc (y :: rest)

theorem checkStrictlyInc_lt_all :
    ∀ (x : Nat) (xs : List Nat), checkStrictlyInc (x :: xs) = true → ∀ y ∈ xs, x < y := by
  intro x xs
  induction xs generalizing x with
  | nil => intro _ _ hy; cases hy
  | cons z rest ih =>
    intro h y hy
    simp only [checkStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih z h.2 y hy')

theorem checkStrictlyInc_nodup : ∀ (xs : List Nat), checkStrictlyInc xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x rest ih =>
    intro h
    have hrest : checkStrictlyInc rest = true := by
      cases rest with
      | nil => rfl
      | cons y ys => exact (Bool.and_eq_true _ _ |>.mp h).2
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    exact Nat.lt_irrefl x (checkStrictlyInc_lt_all x rest h x hmem)

/-- Check that every variable `v ∈ vars` is a valid pair variable `n1 + n2 + i * n2 + j`
whose product equals `h` (LR if `isLR = true`, RL if `isLR = false`). -/
def checkF2FibEntry {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r n1 n2 : Nat)
    (isLR : Bool) (e : F2Fib P) : Bool :=
  let base0 := n1 + n2
  let base1 := n1 + n2 + n1 * n2
  (n2 > 0) && checkStrictlyInc e.vars &&
  e.vars.all fun v =>
    if base0 ≤ v && v < base1 then
      let p := v - base0
      let i := p / n2
      let j := p % n2
      match elemLT.get H_l i, elemRT.get H_r j with
      | some gi, some gj => (if isLR then gi * gj else gj * gi) == e.h
      | _, _ => false
    else false

/-- Check `checkF2FibEntry` on every leaf of a `VTree (F2Fib P)`. -/
def checkF2FibTree {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r n1 n2 : Nat)
    (isLR : Bool) : VTree (F2Fib P) → Bool
  | .leaf none => true
  | .leaf (some e) => checkF2FibEntry elemLT elemRT H_l H_r n1 n2 isLR e
  | .node l r =>
    checkF2FibTree elemLT elemRT H_l H_r n1 n2 isLR l &&
    checkF2FibTree elemLT elemRT H_l H_r n1 n2 isLR r

/-- Composable subtree validity predicate for `f2` fibre entries. -/
def F2FibTreeOK {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r n1 n2 : Nat)
    (isLR : Bool) (t : VTree (F2Fib P)) : Prop :=
  ∀ H k e, t.get H k = some e → checkF2FibEntry elemLT elemRT H_l H_r n1 n2 isLR e = true

theorem F2FibTreeOK.node {P : Nat} {elemLT elemRT : VTree (Mat2 P)} {H_l H_r n1 n2 : Nat}
    {isLR : Bool} {l r : VTree (F2Fib P)}
    (hl : F2FibTreeOK elemLT elemRT H_l H_r n1 n2 isLR l)
    (hr : F2FibTreeOK elemLT elemRT H_l H_r n1 n2 isLR r) :
    F2FibTreeOK elemLT elemRT H_l H_r n1 n2 isLR (.node l r) := by
  intro H k e he
  unfold VTree.get at he
  by_cases hble : Nat.ble H k = true
  · simp only [hble, ↓reduceIte] at he; exact hr _ _ e he
  · simp only [hble, Bool.false_eq_true, ↓reduceIte] at he; exact hl _ _ e he

theorem checkF2FibTree_sound {P : Nat} {elemLT elemRT : VTree (Mat2 P)} {H_l H_r n1 n2 : Nat}
    {isLR : Bool} :
    ∀ {t : VTree (F2Fib P)},
      checkF2FibTree elemLT elemRT H_l H_r n1 n2 isLR t = true →
      F2FibTreeOK elemLT elemRT H_l H_r n1 n2 isLR t := by
  intro t
  induction t with
  | leaf o =>
    intro h H k e he
    cases o with
    | none => cases he
    | some x =>
      simp only [VTree.get, Option.some.injEq] at he; subst he
      exact h
  | node l r ihl ihr =>
    intro h
    simp only [checkF2FibTree, Bool.and_eq_true] at h
    exact F2FibTreeOK.node (ihl h.1) (ihr h.2)

/-- Per-pair coverage property for `f2` on `(i, j)`. -/
def F2PairProp {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r : Nat)
    (fibLRT fibRLT : VTree (F2Fib P)) (H_f n1 n2 i j : Nat) : Prop :=
  ∃ (gi gj : Mat2 P) (fidLR fidRL : Nat) (eLR eRL : F2Fib P),
    elemLT.get H_l i = some gi ∧
    elemRT.get H_r j = some gj ∧
    fibLRT.get H_f fidLR = some eLR ∧ eLR.h = gi * gj ∧ (n1 + n2 + i * n2 + j) ∈ eLR.vars ∧
    fibRLT.get H_f fidRL = some eRL ∧ eRL.h = gj * gi ∧ (n1 + n2 + i * n2 + j) ∈ eRL.vars

/-- Composable row-slice invariant for `f2` (`lo ≤ i < hi`, `j < n2`). -/
def F2RowOK {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r : Nat)
    (fibLRT fibRLT : VTree (F2Fib P)) (H_f n1 n2 lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i < hi → j < n2 →
    F2PairProp elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i j

theorem F2RowOK.trans {P : Nat} {elemLT elemRT : VTree (Mat2 P)} {H_l H_r : Nat}
    {fibLRT fibRLT : VTree (F2Fib P)} {H_f n1 n2 lo mid hi : Nat}
    (h1 : F2RowOK elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 lo mid)
    (h2 : F2RowOK elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 mid hi) :
    F2RowOK elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 lo hi := by
  intro i j hlo hlt hj
  by_cases hm : i < mid
  · exact h1 i j hlo hm hj
  · exact h2 i j (Nat.le_of_not_lt hm) hlt hj

/-- Executable pair checker for `f2`. -/
def checkF2Pair {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r : Nat)
    (fibLRT fibRLT : VTree (F2Fib P)) (H_f n1 n2 i j fidLR fidRL : Nat) : Bool :=
  let v := n1 + n2 + i * n2 + j
  match elemLT.get H_l i, elemRT.get H_r j, fibLRT.get H_f fidLR, fibRLT.get H_f fidRL with
  | some gi, some gj, some eLR, some eRL =>
    (eLR.h == gi * gj) && eLR.vars.contains v &&
    (eRL.h == gj * gi) && eRL.vars.contains v
  | _, _, _, _ => false

/-- Check one row `i` across `j = 0 .. n2 - 1` for `f2`. -/
def checkF2RowAux {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r : Nat)
    (fibLRT fibRLT : VTree (F2Fib P)) (H_f n1 n2 i : Nat) :
    Nat → List (Nat × Nat) → Bool
  | j, [] => j == n2
  | j, (fidLR, fidRL) :: rest =>
    checkF2Pair elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i j fidLR fidRL &&
      checkF2RowAux elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i (j + 1) rest

/-- Check a contiguous slice of rows `lo .. hi - 1` for `f2`. -/
def checkF2Rows {P : Nat} (elemLT elemRT : VTree (Mat2 P)) (H_l H_r : Nat)
    (fibLRT fibRLT : VTree (F2Fib P)) (H_f n1 n2 : Nat) :
    Nat → Nat → List (List (Nat × Nat)) → Bool
  | cur, hi, [] => cur == hi
  | cur, hi, row :: rest =>
    (cur < hi) &&
      checkF2RowAux elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 cur 0 row &&
      checkF2Rows elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 (cur + 1) hi rest

theorem checkF2Rows_sound {P : Nat} {elemLT elemRT : VTree (Mat2 P)} {H_l H_r : Nat}
    {fibLRT fibRLT : VTree (F2Fib P)} {H_f n1 n2 lo hi : Nat}
    {rows : List (List (Nat × Nat))}
    (h : checkF2Rows elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 lo hi rows = true) :
    F2RowOK elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 lo hi := by
  have hpair : ∀ i j fidLR fidRL,
      checkF2Pair elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i j fidLR fidRL = true →
      F2PairProp elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i j := by
    intro i j fidLR fidRL hp
    unfold checkF2Pair at hp
    cases hgi : elemLT.get H_l i with
    | none => simp [hgi] at hp
    | some gi =>
    cases hgj : elemRT.get H_r j with
    | none => simp [hgi, hgj] at hp
    | some gj =>
    cases heLR : fibLRT.get H_f fidLR with
    | none => simp [hgi, hgj, heLR] at hp
    | some eLR =>
    cases heRL : fibRLT.get H_f fidRL with
    | none => simp [hgi, hgj, heLR, heRL] at hp
    | some eRL =>
    simp only [hgi, hgj, heLR, heRL, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
    exact ⟨gi, gj, fidLR, fidRL, eLR, eRL, hgi, hgj, heLR, hp.1.1.1, hp.1.1.2, heRL, hp.1.2, hp.2⟩
  have hrow : ∀ (i : Nat) (xs : List (Nat × Nat)) (start : Nat),
      checkF2RowAux elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i start xs = true →
      ∀ j, start ≤ j → j < n2 →
        F2PairProp elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 i j := by
    intro i xs
    induction xs with
    | nil =>
      intro start hc j hle hlt
      simp only [checkF2RowAux, beq_iff_eq] at hc; omega
    | cons p rest ih =>
      intro start hc j hle hlt
      rcases p with ⟨fidLR, fidRL⟩
      simp only [checkF2RowAux, Bool.and_eq_true] at hc
      by_cases hj : j = start
      · subst hj; exact hpair i j fidLR fidRL hc.1
      · exact ih (start + 1) hc.2 j (by omega) hlt
  have hgen : ∀ (rs : List (List (Nat × Nat))) (cur : Nat),
      checkF2Rows elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 cur hi rs = true →
      F2RowOK elemLT elemRT H_l H_r fibLRT fibRLT H_f n1 n2 cur hi := by
    intro rs
    induction rs with
    | nil =>
      intro cur hc i j hlo hlt _
      simp only [checkF2Rows, beq_iff_eq] at hc; omega
    | cons r rest ih =>
      intro cur hc i j hlo hlt hj
      simp only [checkF2Rows, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases hi_eq : i = cur
      · subst hi_eq; exact hrow i r 0 hc.1.2 j (Nat.zero_le j) hj
      · exact ih (cur + 1) hc.2 i j (by omega) hlt hj
  exact hgen rows lo h

/-- Check that `cur` is the root of the XOR chain over `tail` (nonempty!) in `xorT`. -/
def checkXorChainLink (xorT : VTree (Nat × Nat)) (H_x base : Nat) :
    List Nat → Nat → Bool
  | [], _ => false
  | [v], cur => cur == v
  | v :: rest, cur =>
    if base ≤ cur then
      match xorT.get H_x cur with
      | some (prev, b) =>
        (b == v) && (prev < cur) && (b < cur) && checkXorChainLink xorT H_x base rest prev
      | none => false
    else false

/-- Check that `c` is one of the terminal clauses of `emitXorChain vars rhs`. -/
def checkXorTerminal (xorT : VTree (Nat × Nat)) (H_x base : Nat)
    (vars : List Nat) (rhs : Bool) (cur : Nat) (c : BVS.Clause) : Bool :=
  match vars with
  | [] => false
  | [v0] => c == [(v0, rhs)]
  | [v0, v1] =>
    if !rhs then
      (c == [(v0, false), (v1, true)]) || (c == [(v0, true), (v1, false)])
    else
      (c == [(v0, true), (v1, true)]) || (c == [(v0, false), (v1, false)])
  | v0 :: v1 :: rest =>
    checkXorChainLink xorT H_x base rest cur &&
    if rhs then
      (c == [(v0, true), (v1, true), (cur, true)]) ||
      (c == [(v0, true), (v1, false), (cur, false)]) ||
      (c == [(v0, false), (v1, true), (cur, false)]) ||
      (c == [(v0, false), (v1, false), (cur, true)])
    else
      (c == [(v0, true), (v1, true), (cur, false)]) ||
      (c == [(v0, true), (v1, false), (cur, true)]) ||
      (c == [(v0, false), (v1, true), (cur, true)]) ||
      (c == [(v0, false), (v1, false), (cur, false)])

/-- Clause validity hint for `f2`. -/
inductive F2ClauseHint where
  | cardXAll
  | cardXOne (k : Nat)
  | cardYAll
  | cardYOne (k : Nat)
  | tseitin (i j : Nat)
  | xorGate (v : Nat)
  | xorAugX (cur : Nat)
  | xorAugY (cur : Nat)
  | xorFib (isLR : Bool) (fid cur : Nat)

/-- Executable single-clause validator for `f2`. -/
def checkF2Clause {P : Nat} (fibLRT fibRLT : VTree (F2Fib P)) (H_f : Nat)
    (xorT : VTree (Nat × Nat)) (H_x n1 n2 : Nat)
    (c : BVS.Clause) (hint : F2ClauseHint) : Bool :=
  let base := n1 + n2 + n1 * n2
  match hint with
  | .cardXAll => checkAllPosRange c 0 n1
  | .cardXOne k => (k < n1) && checkCardOne c 0 n1 k
  | .cardYAll => checkAllPosRange c n1 n2
  | .cardYOne k => (k < n2) && checkCardOne c n1 n2 k
  | .tseitin i j =>
    let v := n1 + n2 + i * n2 + j
    (i < n1) && (j < n2) &&
    (c == [(i, false), (n1 + j, false), (v, true)] ||
     c == [(v, false), (i, true)] ||
     c == [(v, false), (n1 + j, true)])
  | .xorGate v =>
    (base ≤ v) &&
    match xorT.get H_x v with
    | some (a, b) =>
      (a < v) && (b < v) &&
      (c == [(a, false), (b, false), (v, false)] ||
       c == [(a, true), (b, true), (v, false)] ||
       c == [(a, false), (b, true), (v, true)] ||
       c == [(a, true), (b, false), (v, true)])
    | none => false
  | .xorAugX cur =>
    checkXorTerminal xorT H_x base (List.range n1) true cur c
  | .xorAugY cur =>
    checkXorTerminal xorT H_x base ((List.range n2).map (n1 + ·)) true cur c
  | .xorFib isLR fid cur =>
    match (if isLR then fibLRT else fibRLT).get H_f fid with
    | some e => checkXorTerminal xorT H_x base e.vars (e.h == (1 : Mat2 P)) cur c
    | none => false

/-- Semantic validity predicate for one `f2` clause. -/
def F2ClauseValid {P : Nat} (fibLRT fibRLT : VTree (F2Fib P)) (H_f : Nat)
    (xorT : VTree (Nat × Nat)) (H_x n1 n2 : Nat) (c : BVS.Clause) : Prop :=
  ∃ hint : F2ClauseHint, checkF2Clause fibLRT fibRLT H_f xorT H_x n1 n2 c hint = true

/-- Composable segment validity predicate for `f2`. -/
def F2SegValid {P : Nat} (fibLRT fibRLT : VTree (F2Fib P)) (H_f : Nat)
    (xorT : VTree (Nat × Nat)) (H_x n1 n2 : Nat) (seg : List BVS.Clause) : Prop :=
  ∀ c ∈ seg, F2ClauseValid fibLRT fibRLT H_f xorT H_x n1 n2 c

theorem F2SegValid.append {P : Nat} {fibLRT fibRLT : VTree (F2Fib P)} {H_f : Nat}
    {xorT : VTree (Nat × Nat)} {H_x n1 n2 : Nat} {s₁ s₂ : List BVS.Clause}
    (h1 : F2SegValid fibLRT fibRLT H_f xorT H_x n1 n2 s₁)
    (h2 : F2SegValid fibLRT fibRLT H_f xorT H_x n1 n2 s₂) :
    F2SegValid fibLRT fibRLT H_f xorT H_x n1 n2 (s₁ ++ s₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

/-- Executable segment checker for `f2`. -/
def checkF2Seg {P : Nat} (fibLRT fibRLT : VTree (F2Fib P)) (H_f : Nat)
    (xorT : VTree (Nat × Nat)) (H_x n1 n2 : Nat) :
    List BVS.Clause → List F2ClauseHint → Bool
  | [], [] => true
  | c :: cs, h :: hs =>
    checkF2Clause fibLRT fibRLT H_f xorT H_x n1 n2 c h &&
      checkF2Seg fibLRT fibRLT H_f xorT H_x n1 n2 cs hs
  | _, _ => false

theorem checkF2Seg_sound {P : Nat} {fibLRT fibRLT : VTree (F2Fib P)} {H_f : Nat}
    {xorT : VTree (Nat × Nat)} {H_x n1 n2 : Nat} :
    ∀ {seg : List BVS.Clause} {hints : List F2ClauseHint},
      checkF2Seg fibLRT fibRLT H_f xorT H_x n1 n2 seg hints = true →
      F2SegValid fibLRT fibRLT H_f xorT H_x n1 n2 seg := by
  intro seg
  induction seg with
  | nil => intro hints _ c hc; cases hc
  | cons c cs ih =>
    intro hints h
    cases hints with
    | nil => cases h
    | cons ht hts =>
      simp only [checkF2Seg, Bool.and_eq_true] at h
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl'
      · exact ⟨ht, h.1⟩
      · exact ih h.2 cl hcl'

/-- Complete Mathlib-free certificate bundle for an `f2` instance. -/
structure F2CertBundle (P : Nat) (elemsL elemsR : List (Mat2 P)) (F : List BVS.Clause) where
  elemLT : VTree (Mat2 P)
  H_l : Nat
  elemRT : VTree (Mat2 P)
  H_r : Nat
  fibLRT : VTree (F2Fib P)
  fibRLT : VTree (F2Fib P)
  H_f : Nat
  xorT : VTree (Nat × Nat)
  H_x : Nat
  hElemsL : checkElemList elemLT H_l elemsL = true
  hElemsR : checkElemList elemRT H_r elemsR = true
  hSortLR : (fibLRT.checkSorted F2Fib.h).isSome = true
  hSortRL : (fibRLT.checkSorted F2Fib.h).isSome = true
  hFibLR : F2FibTreeOK elemLT elemRT H_l H_r elemsL.length elemsR.length true fibLRT
  hFibRL : F2FibTreeOK elemLT elemRT H_l H_r elemsL.length elemsR.length false fibRLT
  hRows : F2RowOK elemLT elemRT H_l H_r fibLRT fibRLT H_f elemsL.length elemsR.length 0 elemsL.length
  hSegs : F2SegValid fibLRT fibRLT H_f xorT H_x elemsL.length elemsR.length F
  hUnsat : CnfUnsat F

end SatLift.CertCore
