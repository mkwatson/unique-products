/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement
public import Order.Hyperbolic3.HypUnit.DoubleFibre
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Verified Modular `SL₂(ℤ/mℤ)` and Double-Fibre Syzygy Checker on `HypUnit.PresGroup2`

This module provides kernel-checked reflection verifiers operating directly on `HypUnit.Word2`
and `HypUnit.PresGroup2`:

1. **Modular `SL₂(ℤ/mℤ)` homomorphisms** (`checkRep`, `checkRep_hom`), matching the representation
   schema of `IUPLaw.WitnessChecker` directly on `HypUnit.Letter2` without colliding with
   `UPMech`'s root `Statement` module.
2. **Meet-in-the-middle all-translate exclusion** (`MatMap`, `NatBST`, `checkTranslate`,
   `no_twoSided_unit_of_matMap`), certifying Theorem 11's `huniq` hypothesis in `O(|A| + |B|)`
   operations per translate using only the `(0, 0)` matrix entry and a binary search tree.
3. **Relator-rewriting scripts and double-fibre syzygy verification** (`checkTrivial`,
   `checkTrivial_sound`, `checkSyzygy`, `syzygy_forces_root_neg_one`), certifying Theorems 13 and
   14 from compact `idDict` + `EdgeCert` data.
-/

@[expose] public section

namespace HypUnit.WitnessChecker

open Finset Matrix HypUnit HypUnit.Proved

/-! ### Section 1: Modular `SL₂(ℤ/mℤ)` homomorphisms on `HypUnit.PresGroup2` -/

/-- A `2 × 2` matrix modulo `m` stored as four natural residues. -/
structure Mat2Mod where
  /-- Top-left entry. -/
  m00 : ℕ
  /-- Top-right entry. -/
  m01 : ℕ
  /-- Bottom-left entry. -/
  m10 : ℕ
  /-- Bottom-right entry. -/
  m11 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Identity matrix modulo `m`. -/
def idMat (m : ℕ) : Mat2Mod := ⟨1 % m, 0, 0, 1 % m⟩

/-- Matrix multiplication modulo `m`. -/
def matMulMod (m : ℕ) (M N : Mat2Mod) : Mat2Mod :=
  ⟨(M.m00 * N.m00 + M.m01 * N.m10) % m,
   (M.m00 * N.m01 + M.m01 * N.m11) % m,
   (M.m10 * N.m00 + M.m11 * N.m10) % m,
   (M.m10 * N.m01 + M.m11 * N.m11) % m⟩

/-- Top-left entry `(M * N)_{0,0} mod m`. -/
def mul00 (m : ℕ) (M N : Mat2Mod) : ℕ :=
  (M.m00 * N.m00 + M.m01 * N.m10) % m

/-- Inverse of a determinant-`1` matrix modulo `m`. -/
def matInvMod (m : ℕ) (M : Mat2Mod) : Mat2Mod :=
  ⟨M.m11 % m, (m - M.m01 % m) % m, (m - M.m10 % m) % m, M.m00 % m⟩

/-- Determinant-`1` check modulo `m`. -/
def isDetOne (m : ℕ) (M : Mat2Mod) : Bool :=
  (M.m00 * M.m11) % m == (M.m01 * M.m10 + 1) % m

/-- Strict lexicographic ordering on `Mat2Mod`. -/
def matLt (M N : Mat2Mod) : Bool :=
  if M.m00 != N.m00 then M.m00 < N.m00
  else if M.m01 != N.m01 then M.m01 < N.m01
  else if M.m10 != N.m10 then M.m10 < N.m10
  else M.m11 < N.m11

/-- Embed `Mat2Mod` into `Matrix (Fin 2) (Fin 2) (ZMod m)`. -/
def matToZMod (m : ℕ) (M : Mat2Mod) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![(M.m00 : ZMod m), (M.m01 : ZMod m); (M.m10 : ZMod m), (M.m11 : ZMod m)]

/-- Two-generator modular `SL₂(ℤ/mℤ)` representation. -/
structure SL2ModRep where
  /-- Modulus `m ≥ 2`. -/
  modulus : ℕ
  /-- Image of generator `a`. -/
  genA : Mat2Mod
  /-- Image of generator `b`. -/
  genB : Mat2Mod
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a single `Letter2` in `SL₂(ℤ/mℤ)`. -/
def evalLetter (rep : SL2ModRep) : Letter2 → Mat2Mod
  | .a => rep.genA
  | .A => matInvMod rep.modulus rep.genA
  | .b => rep.genB
  | .B => matInvMod rep.modulus rep.genB

/-- Evaluate a `Word2` in `SL₂(ℤ/mℤ)`. -/
def evalMat (rep : SL2ModRep) (w : Word2) : Mat2Mod :=
  w.foldl (fun acc l => matMulMod rep.modulus acc (evalLetter rep l)) (idMat rep.modulus)

/-- Verify that `rep` defines a homomorphism `PresGroup2 rels →* SL₂(ℤ/mℤ)`. -/
def checkRep (rels : List Word2) (rep : SL2ModRep) : Bool :=
  let m := rep.modulus
  decide (2 ≤ m) &&
  isDetOne m rep.genA &&
  isDetOne m rep.genB &&
  rels.all (fun r => evalMat rep r == idMat m)

private lemma matToZMod_idMat (m : ℕ) : matToZMod m (idMat m) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matToZMod, idMat]

private lemma matToZMod_mul (m : ℕ) (M N : Mat2Mod) :
    matToZMod m (matMulMod m M N) = matToZMod m M * matToZMod m N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matToZMod, matMulMod, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matToZMod_det_of_isDetOne {m : ℕ} {M : Mat2Mod} (h : isDetOne m M = true) :
    (matToZMod m M).det = 1 := by
  unfold isDetOne at h
  have hmod : (M.m00 * M.m11) % m = (M.m01 * M.m10 + 1) % m := beq_iff_eq.mp h
  have hz : ((M.m00 * M.m11 : ℕ) : ZMod m) = ((M.m01 * M.m10 + 1 : ℕ) : ZMod m) := by
    rw [← ZMod.natCast_mod, hmod, ZMod.natCast_mod]
  rw [Matrix.det_fin_two]
  simp only [matToZMod, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast at hz
  linear_combination hz

private lemma matToZMod_inv {m : ℕ} (hm : 0 < m) (M : Mat2Mod) (hd : (matToZMod m M).det = 1) :
    matToZMod m (matInvMod m M) * matToZMod m M = 1 := by
  rw [Matrix.det_fin_two] at hd
  simp only [matToZMod, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hd
  have hsub : ∀ k : ℕ, (((m - k % m) % m : ℕ) : ZMod m) = -(k : ZMod m) := by
    intro k
    rw [ZMod.natCast_mod]
    have hlt : k % m ≤ m := Nat.le_of_lt (Nat.mod_lt k hm)
    rw [Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matToZMod, matInvMod, Matrix.mul_apply, Fin.sum_univ_two, hsub]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

private lemma matToZMod_inv_eq {m : ℕ} (hm : 0 < m) (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod m))
    (M : Mat2Mod) (hM : X.1 = matToZMod m M) :
    (X⁻¹).1 = matToZMod m (matInvMod m M) := by
  have hd : (matToZMod m M).det = 1 := by rw [← hM]; exact X.2
  have hmul : matToZMod m (matInvMod m M) * X.1 = 1 := by
    rw [hM]; exact matToZMod_inv hm M hd
  have hright : X.1 * (X⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel X)
  calc (X⁻¹).1 = (matToZMod m (matInvMod m M) * X.1) * (X⁻¹).1 := by rw [hmul, Matrix.one_mul]
    _ = matToZMod m (matInvMod m M) * (X.1 * (X⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = matToZMod m (matInvMod m M) := by rw [hright, Matrix.mul_one]

/-- Every verified `SL2ModRep` induces a genuine group homomorphism
`PresGroup2 rels →* SL₂(ℤ/mℤ)` agreeing with `evalMat`. -/
theorem checkRep_hom (rels : List Word2) (rep : SL2ModRep) (h : checkRep rels rep = true) :
    ∃ φ : PresGroup2 rels →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus),
      ∀ w : Word2, (φ (evalPres2 rels w)).1 = matToZMod rep.modulus (evalMat rep w) := by
  simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hm2, hdetA⟩, hdetB⟩, hrels⟩
  have hm : 0 < rep.modulus := by omega
  let gA : Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus) :=
    ⟨matToZMod rep.modulus rep.genA, matToZMod_det_of_isDetOne hdetA⟩
  let gB : Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus) :=
    ⟨matToZMod rep.modulus rep.genB, matToZMod_det_of_isDetOne hdetB⟩
  let genFn : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus)
    | 0 => gA
    | 1 => gB
  have hof : ∀ i : Fin 2, FreeGroup.lift genFn (FreeGroup.of i) = genFn i := fun i => by simp
  have hlift : ∀ (w : Word2) (acc : Mat2Mod),
      matToZMod rep.modulus acc * (FreeGroup.lift genFn (evalFree2 w)).1 =
      matToZMod rep.modulus
        (w.foldl (fun acc l => matMulMod rep.modulus acc (evalLetter rep l)) acc) := by
    intro w
    induction w with
    | nil => intro acc; simp [evalFree2]
    | cons l rest ih =>
      intro acc
      cases l
      · simp only [evalFree2, map_mul, hof, Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.mul_assoc, List.foldl_cons, evalLetter]
        change (matToZMod rep.modulus acc * matToZMod rep.modulus rep.genA) * _ = _
        rw [← matToZMod_mul]
        exact ih _
      · simp only [evalFree2, map_mul, map_inv, hof,
          Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, List.foldl_cons, evalLetter]
        rw [matToZMod_inv_eq hm gA rep.genA rfl, ← matToZMod_mul]
        exact ih _
      · simp only [evalFree2, map_mul, hof, Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.mul_assoc, List.foldl_cons, evalLetter]
        change (matToZMod rep.modulus acc * matToZMod rep.modulus rep.genB) * _ = _
        rw [← matToZMod_mul]
        exact ih _
      · simp only [evalFree2, map_mul, map_inv, hof,
          Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, List.foldl_cons, evalLetter]
        rw [matToZMod_inv_eq hm gB rep.genB rfl, ← matToZMod_mul]
        exact ih _
  have hlift_word : ∀ w : Word2,
      (FreeGroup.lift genFn (evalFree2 w)).1 = matToZMod rep.modulus (evalMat rep w) := by
    intro w
    have h1 := hlift w (idMat rep.modulus)
    rw [matToZMod_idMat, Matrix.one_mul] at h1
    exact h1
  have hkill : ∀ g ∈ relSet2 rels, FreeGroup.lift genFn g = 1 := by
    rintro g ⟨r, hr, rfl⟩
    apply Subtype.ext
    rw [hlift_word r, hrels r hr, matToZMod_idMat]; rfl
  refine ⟨PresentedGroup.toGroup hkill, fun w => hlift_word w⟩

private lemma mul00_eq_zmod {m : ℕ} (M N : Mat2Mod) :
    ((mul00 m M N : ℕ) : ZMod m) = (matToZMod m M * matToZMod m N) 0 0 := by
  simp [mul00, matToZMod, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod]

private lemma eq_of_zmod_eq_lt {m x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have : NeZero m := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hx)⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv

private lemma mat2Mod_eq_of_matToZMod_eq {m : ℕ} {M N : Mat2Mod}
    (hM : M.m00 < m ∧ M.m01 < m ∧ M.m10 < m ∧ M.m11 < m)
    (hN : N.m00 < m ∧ N.m01 < m ∧ N.m10 < m ∧ N.m11 < m)
    (heq : matToZMod m M = matToZMod m N) : M = N := by
  have h00 := eq_of_zmod_eq_lt hM.1 hN.1 (congrArg (fun X => X 0 0) heq)
  have h01 := eq_of_zmod_eq_lt hM.2.1 hN.2.1 (congrArg (fun X => X 0 1) heq)
  have h10 := eq_of_zmod_eq_lt hM.2.2.1 hN.2.2.1 (congrArg (fun X => X 1 0) heq)
  have h11 := eq_of_zmod_eq_lt hM.2.2.2 hN.2.2.2 (congrArg (fun X => X 1 1) heq)
  rcases M with ⟨a00, a01, a10, a11⟩
  rcases N with ⟨b00, b01, b10, b11⟩
  simp only at h00 h01 h10 h11
  subst h00 h01 h10 h11
  rfl

private lemma isReduced_evalMat (rep : SL2ModRep) (hm : 0 < rep.modulus) (w : Word2) :
    (evalMat rep w).m00 < rep.modulus ∧ (evalMat rep w).m01 < rep.modulus ∧
    (evalMat rep w).m10 < rep.modulus ∧ (evalMat rep w).m11 < rep.modulus := by
  unfold evalMat
  suffices h : ∀ (l : Word2) (acc : Mat2Mod),
      acc.m00 < rep.modulus ∧ acc.m01 < rep.modulus ∧
      acc.m10 < rep.modulus ∧ acc.m11 < rep.modulus →
      let res := l.foldl (fun a x => matMulMod rep.modulus a (evalLetter rep x)) acc
      res.m00 < rep.modulus ∧ res.m01 < rep.modulus ∧
      res.m10 < rep.modulus ∧ res.m11 < rep.modulus from
    h w (idMat rep.modulus) ⟨Nat.mod_lt _ hm, hm, hm, Nat.mod_lt _ hm⟩
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons x rest ih =>
    intro acc _
    exact ih _ ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

/-! ### Section 2: Binary search trees for `O(log n)` kernel lookup -/

/-- Unbalanced binary search tree of natural numbers for fast kernel membership checks. -/
inductive NatBST where
  /-- Empty tree. -/
  | leaf
  /-- Internal node holding value `v` and left/right subtrees. -/
  | node (v : ℕ) (l r : NatBST)
  deriving DecidableEq, Repr

/-- Insert `y : ℕ` into a `NatBST`. -/
def NatBST.insert (y : ℕ) : NatBST → NatBST
  | .leaf => .node y .leaf .leaf
  | .node v l r =>
    if y == v then .node v l r
    else if y < v then .node v (l.insert y) r
    else .node v l (r.insert y)

/-- Membership query on a `NatBST`. -/
def NatBST.mem (x : ℕ) : NatBST → Bool
  | .leaf => false
  | .node v l r =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

/-- Build a `NatBST` from a list of natural numbers. -/
def NatBST.ofList (xs : List ℕ) : NatBST :=
  xs.foldl (fun acc x => acc.insert x) .leaf

private lemma NatBST.mem_insert_self (y : ℕ) (t : NatBST) : (t.insert y).mem y = true := by
  induction t with
  | leaf => simp [NatBST.insert, NatBST.mem]
  | node v l r ihl ihr =>
    simp only [NatBST.insert]
    split_ifs with h1 h2
    · simp [NatBST.mem, h1]
    · simp [NatBST.mem, h1, h2, ihl]
    · simp [NatBST.mem, h1, h2, ihr]

private lemma NatBST.mem_insert_of_mem (x y : ℕ) (t : NatBST) (h : t.mem x = true) :
    (t.insert y).mem x = true := by
  induction t with
  | leaf => simp [NatBST.mem] at h
  | node v l r ihl ihr =>
    simp only [NatBST.mem] at h
    simp only [NatBST.insert]
    by_cases hxv : x == v
    · split_ifs <;> simp [NatBST.mem, hxv]
    · by_cases hxlt : x < v
      · simp only [hxv, Bool.false_eq_true, ↓reduceIte, hxlt] at h
        split_ifs <;> simp [NatBST.mem, hxv, hxlt, h, ihl h]
      · simp only [hxv, Bool.false_eq_true, ↓reduceIte, hxlt] at h
        split_ifs <;> simp [NatBST.mem, hxv, hxlt, h, ihr h]

private lemma NatBST.mem_foldl_insert (xs : List ℕ) (t : NatBST) (x : ℕ)
    (h : t.mem x = true ∨ x ∈ xs) :
    (xs.foldl (fun acc y => acc.insert y) t).mem x = true := by
  induction xs generalizing t with
  | nil =>
    rcases h with ht | hx
    · exact ht
    · simp at hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with ht | hx
    · left; exact NatBST.mem_insert_of_mem x y t ht
    · rcases List.mem_cons.mp hx with rfl | hrest
      · left; exact NatBST.mem_insert_self x t
      · right; exact hrest

private lemma NatBST.mem_ofList {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    (NatBST.ofList xs).mem x = true :=
  NatBST.mem_foldl_insert xs .leaf x (Or.inr hx)

/-- Binary search tree mapping `Mat2Mod` keys to witness pairs `(i, j) : ℕ × ℕ`. -/
inductive MatMap where
  /-- Empty map. -/
  | leaf
  /-- Internal node holding key `k`, value `v`, and left/right subtrees. -/
  | node (k : Mat2Mod) (v : ℕ × ℕ) (l r : MatMap)
  deriving DecidableEq, Repr

/-- Lookup `q` in a `MatMap` using `matLt`. -/
def MatMap.find (q : Mat2Mod) : MatMap → Option (ℕ × ℕ)
  | .leaf => none
  | .node k v l r =>
    if q == k then some v
    else if matLt q k then l.find q
    else r.find q

/-- Build a balanced `MatMap` from a sorted list of `(key, val)` entries. -/
def MatMap.ofSortedAux : ℕ → List (Mat2Mod × ℕ × ℕ) → MatMap
  | 0, _ => .leaf
  | fuel + 1, xs =>
    if xs.isEmpty then .leaf
    else
      let mid := xs.length / 2
      match xs.drop mid with
      | [] => .leaf
      | (k, v) :: right =>
        .node k v (MatMap.ofSortedAux fuel (xs.take mid)) (MatMap.ofSortedAux fuel right)

/-- Build a balanced `MatMap` from a sorted list of `(key, val)` entries. -/
def MatMap.ofSorted (xs : List (Mat2Mod × ℕ × ℕ)) : MatMap :=
  MatMap.ofSortedAux xs.length xs

/-- Check a boolean predicate on every `(key, val)` pair stored in a `MatMap`. -/
def MatMap.all (P : Mat2Mod → ℕ × ℕ → Bool) : MatMap → Bool
  | .leaf => true
  | .node k v l r => P k v && l.all P && r.all P

private lemma MatMap.all_ofSortedAux (P : Mat2Mod → ℕ × ℕ → Bool) :
    ∀ (fuel : ℕ) (xs : List (Mat2Mod × ℕ × ℕ)),
      xs.all (fun p => P p.1 p.2) = true → (MatMap.ofSortedAux fuel xs).all P = true
  | 0, _, _ => rfl
  | fuel + 1, xs, hall => by
    unfold MatMap.ofSortedAux
    split_ifs
    · rfl
    · dsimp only
      cases hdrop : xs.drop (xs.length / 2) with
      | nil => rfl
      | cons hd right =>
        dsimp only
        simp only [MatMap.all, Bool.and_eq_true]
        have hmem_of_drop : ∀ p ∈ xs.drop (xs.length / 2), p ∈ xs :=
          fun p hp => List.mem_of_mem_drop hp
        have hmem_of_take : ∀ p ∈ xs.take (xs.length / 2), p ∈ xs :=
          fun p hp => List.mem_of_mem_take hp
        rw [List.all_eq_true] at hall
        refine ⟨⟨hall hd (hmem_of_drop hd (by rw [hdrop]; exact List.mem_cons_self ..)),
          MatMap.all_ofSortedAux P fuel (xs.take (xs.length / 2))
            (List.all_eq_true.mpr fun p hp => hall p (hmem_of_take p hp))⟩,
          MatMap.all_ofSortedAux P fuel right
            (List.all_eq_true.mpr fun p hp =>
              hall p (hmem_of_drop p (by rw [hdrop]; exact List.mem_cons_of_mem hd hp)))⟩

/-- Checking `P` on every element of `xs` certifies `(MatMap.ofSorted xs).all P = true`. -/
theorem MatMap.all_ofSorted (P : Mat2Mod → ℕ × ℕ → Bool) (xs : List (Mat2Mod × ℕ × ℕ))
    (hall : xs.all (fun p => P p.1 p.2) = true) : (MatMap.ofSorted xs).all P = true :=
  MatMap.all_ofSortedAux P xs.length xs hall

private lemma MatMap.all_of_find {P : Mat2Mod → ℕ × ℕ → Bool} {t : MatMap} {q : Mat2Mod}
    {v : ℕ × ℕ} (hall : t.all P = true) (hfind : t.find q = some v) : P q v = true := by
  induction t with
  | leaf => simp [MatMap.find] at hfind
  | node k w l r ihl ihr =>
    simp only [MatMap.all, Bool.and_eq_true] at hall
    simp only [MatMap.find] at hfind
    split_ifs at hfind with h1 h2
    · have hqk : q = k := beq_iff_eq.mp h1
      have hvw : w = v := Option.some.inj hfind
      rw [hqk, ← hvw]
      exact hall.1.1
    · exact ihl hall.1.2 hfind
    · exact ihr hall.2 hfind

/-! ### Section 3: Meet-in-the-middle all-translate exclusion (Theorem 12 engine) -/

/-- Build a `NatBST` of `mul00 m tgt ai` over all `i' ≠ skipIdx`. -/
def buildOtherR00 (m : ℕ) (tgt : Mat2Mod) (Ais : List Mat2Mod) (skipIdx : ℕ) : NatBST :=
  (Ais.zipIdx).foldl (fun acc (ai, i') =>
    if i' == skipIdx then acc else acc.insert (mul00 m tgt ai)) .leaf

private lemma buildOtherR00_mem (m : ℕ) (tgt : Mat2Mod) (Ais : List Mat2Mod) (skipIdx : ℕ)
    {i' : ℕ} (hi' : i' < Ais.length) (hne : i' ≠ skipIdx) :
    (buildOtherR00 m tgt Ais skipIdx).mem (mul00 m tgt Ais[i']) = true := by
  unfold buildOtherR00
  suffices h : ∀ (l : List (Mat2Mod × ℕ)) (acc : NatBST) (x : ℕ),
      (acc.mem x = true ∨ ∃ p ∈ l, p.2 ≠ skipIdx ∧ mul00 m tgt p.1 = x) →
      (l.foldl (fun a (ai, idx) => if idx == skipIdx then a else a.insert (mul00 m tgt ai))
        acc).mem x = true by
    apply h (Ais.zipIdx) .leaf (mul00 m tgt Ais[i'])
    right
    refine ⟨(Ais[i'], i'), ?_, hne, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i', by simp [hi'], by simp⟩
  intro l
  induction l with
  | nil =>
    intro acc x h
    rcases h with ha | ⟨_, hp, _⟩
    · exact ha
    · simp at hp
  | cons p rest ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    by_cases hskip : p.2 == skipIdx
    · simp only [hskip, ↓reduceIte]
      rcases h with ha | ⟨q, hq, hqne, hqval⟩
      · left; exact ha
      · rcases List.mem_cons.mp hq with rfl | hrest
        · exact (hqne (beq_iff_eq.mp hskip)).elim
        · right; exact ⟨q, hrest, hqne, hqval⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      rcases h with ha | ⟨q, hq, hqne, hqval⟩
      · left; exact NatBST.mem_insert_of_mem x _ acc ha
      · rcases List.mem_cons.mp hq with rfl | hrest
        · left; rw [← hqval]; exact NatBST.mem_insert_self _ acc
        · right; exact ⟨q, hrest, hqne, hqval⟩

/-- Check a single translate `q₀` with witness pair `(i, j)` using meet-in-the-middle on `.m00`. -/
def checkTranslate (m : ℕ) (As Ais Bs : List Mat2Mod) (q0 : Mat2Mod) (ij : ℕ × ℕ) : Bool :=
  match As[ij.1]?, Bs[ij.2]? with
  | some a, some b =>
    let qi := matInvMod m q0
    let bq := matMulMod m b qi
    let tgt := matMulMod m bq a
    let v := bq.m00
    let rTree := buildOtherR00 m tgt Ais ij.1
    (tgt != idMat m) &&
    !rTree.mem v &&
    (Bs.zipIdx).all fun (b', j') =>
      if j' == ij.2 then true
      else
        let w := mul00 m b' qi
        (w != v) && !rTree.mem w
  | _, _ => false

/-- Check that every product `a₀ * b₀` (`a₀ ∈ As, b₀ ∈ Bs`) is present in `q0Map`. -/
def checkAllProductsInMap (m : ℕ) (As Bs : List Mat2Mod) (q0Map : MatMap) : Bool :=
  As.all fun a0 => Bs.all fun b0 => (q0Map.find (matMulMod m a0 b0)).isSome

/-- Soundness of the meet-in-the-middle `MatMap` all-translate exclusion verifier. -/
theorem no_twoSided_unit_of_matMap
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (rels : List Word2) (rep : SL2ModRep) (wA wB : List Word2) (q0Map : MatMap)
    (hrep : checkRep rels rep = true)
    (hprod : checkAllProductsInMap rep.modulus (wA.map (evalMat rep)) (wB.map (evalMat rep))
      q0Map = true)
    (hmap : q0Map.all (checkTranslate rep.modulus
      (wA.map (evalMat rep)) ((wA.map (evalMat rep)).map (matInvMod rep.modulus))
      (wB.map (evalMat rep))) = true) :
    let A : Finset (PresGroup2 rels) := by
      classical exact (wA.map (evalPres2 rels)).toFinset
    let B : Finset (PresGroup2 rels) := by
      classical exact (wB.map (evalPres2 rels)).toFinset
    ∀ (g₀ : PresGroup2 rels) (u : (MonoidAlgebra R (PresGroup2 rels))ˣ),
      (u : MonoidAlgebra R (PresGroup2 rels)).coeff.support =
        A.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩ →
      ((u⁻¹ : (MonoidAlgebra R (PresGroup2 rels))ˣ) :
        MonoidAlgebra R (PresGroup2 rels)).coeff.support = B → False := by
  classical
  dsimp only
  obtain ⟨φ, hφ⟩ := checkRep_hom rels rep hrep
  have hm2 : 2 ≤ rep.modulus := by
    simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq] at hrep
    exact hrep.1.1.1
  have hm : 0 < rep.modulus := by omega
  let m := rep.modulus
  let As := wA.map (evalMat rep)
  let Ais := As.map (matInvMod m)
  let Bs := wB.map (evalMat rep)
  refine HypUnit.Proved.no_twoSided_unit_translate_of_hom_rightLeft_unique φ
    (wA.map (evalPres2 rels)).toFinset (wB.map (evalPres2 rels)).toFinset ?_
  intro a₀ ha₀ b₀ hb₀
  rw [List.mem_toFinset, List.mem_map] at ha₀ hb₀
  obtain ⟨wa₀, hwa₀, rfl⟩ := ha₀
  obtain ⟨wb₀, hwb₀, rfl⟩ := hb₀
  let q0 := matMulMod m (evalMat rep wa₀) (evalMat rep wb₀)
  have hfind_some : (q0Map.find q0).isSome = true := by
    unfold checkAllProductsInMap at hprod
    rw [List.all_eq_true] at hprod
    have h1 := hprod (evalMat rep wa₀) (List.mem_map.mpr ⟨wa₀, hwa₀, rfl⟩)
    rw [List.all_eq_true] at h1
    exact h1 (evalMat rep wb₀) (List.mem_map.mpr ⟨wb₀, hwb₀, rfl⟩)
  cases hfind : q0Map.find q0 with
  | none => simp [hfind] at hfind_some
  | some ij =>
    have htr : checkTranslate m As Ais Bs q0 ij = true :=
      MatMap.all_of_find hmap hfind
    unfold checkTranslate at htr
    cases hAi : As[ij.1]? with
    | none => simp [hAi] at htr
    | some aMat =>
      cases hBj : Bs[ij.2]? with
      | none => simp [hAi, hBj] at htr
      | some bMat =>
        simp only [hAi, hBj, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at htr
        rcases htr with ⟨⟨htgt_ne, hv_not⟩, hallB⟩
        have hi_lt : ij.1 < wA.length := by
          have : ij.1 < As.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hAi
            cases hAi
          simpa [As] using this
        have hj_lt : ij.2 < wB.length := by
          have : ij.2 < Bs.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hBj
            cases hBj
          simpa [Bs] using this
        have haMat_eq : aMat = evalMat rep wA[ij.1] := by
          have h1 : As[ij.1]? = some (evalMat rep wA[ij.1]) := by
            simp [As, hi_lt]
          exact Option.some.inj (hAi.symm.trans h1)
        have hbMat_eq : bMat = evalMat rep wB[ij.2] := by
          have h1 : Bs[ij.2]? = some (evalMat rep wB[ij.2]) := by
            simp [Bs, hj_lt]
          exact Option.some.inj (hBj.symm.trans h1)
        let qi := matInvMod m q0
        let bq := matMulMod m bMat qi
        let tgt := matMulMod m bq aMat
        let v := bq.m00
        let rTree := buildOtherR00 m tgt Ais ij.1
        have hq0_eq : (φ (evalPres2 rels wa₀) * φ (evalPres2 rels wb₀)).1 = matToZMod m q0 := by
          rw [Matrix.SpecialLinearGroup.coe_mul, hφ wa₀, hφ wb₀, ← matToZMod_mul]
        have hqi_eq : ((φ (evalPres2 rels wa₀) * φ (evalPres2 rels wb₀))⁻¹).1 =
            matToZMod m qi :=
          matToZMod_inv_eq hm _ q0 hq0_eq
        have hbq_eq : (φ (evalPres2 rels wB[ij.2]) *
            (φ (evalPres2 rels wa₀) * φ (evalPres2 rels wb₀))⁻¹).1 = matToZMod m bq := by
          rw [Matrix.SpecialLinearGroup.coe_mul, hφ wB[ij.2], hqi_eq, ← hbMat_eq, ← matToZMod_mul]
        have htgt_eq : (φ (evalPres2 rels wB[ij.2]) *
            (φ (evalPres2 rels wa₀) * φ (evalPres2 rels wb₀))⁻¹ *
            φ (evalPres2 rels wA[ij.1])).1 = matToZMod m tgt := by
          rw [Matrix.SpecialLinearGroup.coe_mul, hbq_eq, hφ wA[ij.1], ← haMat_eq, ← matToZMod_mul]
        refine ⟨evalPres2 rels wA[ij.1],
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨wA[ij.1], List.getElem_mem hi_lt, rfl⟩),
          evalPres2 rels wB[ij.2],
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨wB[ij.2], List.getElem_mem hj_lt, rfl⟩),
          ?_, ?_⟩
        · -- Non-identity check `tgt ≠ idMat m`.
          intro h1
          have h1' : matToZMod m tgt = matToZMod m (idMat m) := by
            rw [← htgt_eq, h1, Matrix.SpecialLinearGroup.coe_one, matToZMod_idMat]
          exact htgt_ne (mat2Mod_eq_of_matToZMod_eq
            ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩
            ⟨Nat.mod_lt _ hm, hm, hm, Nat.mod_lt _ hm⟩ h1')
        · -- Uniqueness check via meet-in-the-middle on `.m00`.
          intro a' ha' b' hb' hmul
          rw [List.mem_toFinset, List.mem_map] at ha' hb'
          obtain ⟨wa', hwa', rfl⟩ := ha'
          obtain ⟨wb', hwb', rfl⟩ := hb'
          obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hwa'
          obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hwb'
          have hi'_Ais : i' < Ais.length := by simpa [Ais, As] using hi'
          have hj'_Bs : j' < Bs.length := by simpa [Bs] using hj'
          -- Multiply `hmul` on the right by `(φ a')⁻¹`: `φ b' * q0⁻¹ = tgt * (φ a')⁻¹`.
          have hmitm : φ (evalPres2 rels wB[j']) *
              (φ (evalPres2 rels wa₀) * φ (evalPres2 rels wb₀))⁻¹ =
              (φ (evalPres2 rels wB[ij.2]) *
                (φ (evalPres2 rels wa₀) * φ (evalPres2 rels wb₀))⁻¹ *
                φ (evalPres2 rels wA[ij.1])) * (φ (evalPres2 rels wA[i']))⁻¹ := by
            rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
          have h00_zmod : ((mul00 m (evalMat rep wB[j']) qi : ℕ) : ZMod m) =
              ((mul00 m tgt (matInvMod m (evalMat rep wA[i'])) : ℕ) : ZMod m) := by
            rw [mul00_eq_zmod, mul00_eq_zmod]
            have hcoe := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) => X.1 0 0)
              hmitm
            rw [Matrix.SpecialLinearGroup.coe_mul, hφ wB[j'], hqi_eq] at hcoe
            rw [Matrix.SpecialLinearGroup.coe_mul, htgt_eq,
              matToZMod_inv_eq hm _ (evalMat rep wA[i']) (hφ wA[i'])] at hcoe
            exact hcoe
          have h00_eq : mul00 m (evalMat rep wB[j']) qi =
              mul00 m tgt (matInvMod m (evalMat rep wA[i'])) :=
            eq_of_zmod_eq_lt (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h00_zmod
          -- Also note `mul00 m tgt (matInvMod m aMat) = v` when `i' = ij.1`.
          have hv_eq_self : mul00 m tgt (matInvMod m aMat) = v := by
            apply eq_of_zmod_eq_lt (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
            have h1 : matToZMod m tgt * matToZMod m (matInvMod m aMat) = matToZMod m bq := by
              have hinv : matToZMod m aMat * matToZMod m (matInvMod m aMat) = 1 := by
                have ha_inv := matToZMod_inv_eq hm (φ (evalPres2 rels wA[ij.1])) aMat
                  (by rw [haMat_eq, hφ])
                have hmul1 : (φ (evalPres2 rels wA[ij.1])).1 *
                    ((φ (evalPres2 rels wA[ij.1]))⁻¹).1 = 1 :=
                  congrArg Subtype.val (mul_inv_cancel (φ (evalPres2 rels wA[ij.1])))
                rwa [hφ, ← haMat_eq, ha_inv] at hmul1
              calc matToZMod m tgt * matToZMod m (matInvMod m aMat)
                  = (matToZMod m bq * matToZMod m aMat) * matToZMod m (matInvMod m aMat) := by
                    rw [matToZMod_mul]
                _ = matToZMod m bq * (matToZMod m aMat * matToZMod m (matInvMod m aMat)) := by
                    rw [Matrix.mul_assoc]
                _ = matToZMod m bq := by rw [hinv, Matrix.mul_one]
            change ((mul00 m tgt (matInvMod m aMat) : ℕ) : ZMod m) = ((bq.m00 : ℕ) : ZMod m)
            rw [mul00_eq_zmod, h1]
            rfl
          have hi'_eq : i' = ij.1 := by
            by_contra hi'ne
            have hmemR : rTree.mem (mul00 m tgt Ais[i']) = true :=
              buildOtherR00_mem m tgt Ais ij.1 hi'_Ais hi'ne
            have hAis_eq : Ais[i'] = matInvMod m (evalMat rep wA[i']) := by
              simp [Ais, As]
            rw [hAis_eq, ← h00_eq] at hmemR
            by_cases hj'eq : j' = ij.2
            · have hwB : wB[j'] = wB[ij.2] := by congr 1
              have hwv : mul00 m (evalMat rep wB[j']) qi = v := by
                change mul00 m (evalMat rep wB[j']) qi = (matMulMod m bMat qi).m00
                rw [hbMat_eq, hwB]; rfl
              rw [hwv] at hmemR
              exact Bool.false_ne_true (hv_not.symm.trans hmemR)
            · rw [List.all_eq_true] at hallB
              have hp : (Bs[j'], j') ∈ Bs.zipIdx := by
                rw [List.mem_iff_getElem]
                exact ⟨j', by simp [hj'_Bs], by simp⟩
              have hcheck := hallB (Bs[j'], j') hp
              have hne_beq : (j' == ij.2) = false := beq_false_of_ne hj'eq
              simp only [hne_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
                Bool.not_eq_true'] at hcheck
              have hBs_eq : Bs[j'] = evalMat rep wB[j'] := by simp [Bs]
              rw [hBs_eq] at hcheck
              exact Bool.false_ne_true (hcheck.2.symm.trans hmemR)
          have hj'_eq : j' = ij.2 := by
            by_contra hj'ne
            rw [List.all_eq_true] at hallB
            have hp : (Bs[j'], j') ∈ Bs.zipIdx := by
              rw [List.mem_iff_getElem]
              exact ⟨j', by simp [hj'_Bs], by simp⟩
            have hcheck := hallB (Bs[j'], j') hp
            have hne_beq : (j' == ij.2) = false := beq_false_of_ne hj'ne
            simp only [hne_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
              Bool.not_eq_true'] at hcheck
            have hBs_eq : Bs[j'] = evalMat rep wB[j'] := by simp [Bs]
            rw [hBs_eq] at hcheck
            subst hi'_eq
            rw [← haMat_eq, hv_eq_self] at h00_eq
            exact hcheck.1 h00_eq
          subst hi'_eq; subst hj'_eq
          exact ⟨rfl, rfl⟩

/-! ### Section 4: Relator-rewriting scripts on `HypUnit.Word2` -/

/-- Inverse of a single `Letter2`. -/
def invLetter : Letter2 → Letter2
  | .a => .A
  | .A => .a
  | .b => .B
  | .B => .b

/-- Prepend one letter while canceling an adjacent inverse pair. -/
def freeReduceStep (l : Letter2) : Word2 → Word2
  | [] => [l]
  | k :: rest => if k == invLetter l then rest else l :: k :: rest

/-- Free reduction of a `Word2`. -/
def freeReduce : Word2 → Word2
  | [] => []
  | l :: rest => freeReduceStep l (freeReduce rest)

/-- Peel matching inverse letters from the two ends of a freely reduced `Word2`. -/
def cyclicReduceAux : ℕ → Word2 → Word2
  | 0, w => w
  | fuel + 1, w =>
    match w with
    | x :: rest =>
      match rest.reverse with
      | y :: midRev =>
        if y == invLetter x then cyclicReduceAux fuel midRev.reverse
        else w
      | [] => w
    | [] => []

/-- Free reduction followed by cyclic reduction. -/
def cyclicReduce (w : Word2) : Word2 :=
  let r := freeReduce w
  cyclicReduceAux r.length r

/-- Cyclic left rotation of a `Word2` by `k` positions. -/
def rotateWord (w : Word2) (k : ℕ) : Word2 :=
  if w.isEmpty then []
  else
    let k' := k % w.length
    w.drop k' ++ w.take k'

/-- One atomic relator-insertion step. -/
structure RewriteStep where
  /-- Insertion index. -/
  pos : ℕ
  /-- Index into `rels`. -/
  relIdx : ℕ
  /-- Cyclic rotation offset. -/
  rot : ℕ
  /-- Whether to invert the relator. -/
  inv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Uninverted relator insertion step. -/
def rf (pos relIdx rot : ℕ) : RewriteStep := ⟨pos, relIdx, rot, false⟩

/-- Inverted relator insertion step. -/
def ri (pos relIdx rot : ℕ) : RewriteStep := ⟨pos, relIdx, rot, true⟩

/-- Apply one relator-insertion step and freely reduce. -/
def applyStep (rels : List Word2) (cur : Word2) (st : RewriteStep) : Option Word2 :=
  match rels[st.relIdx]? with
  | none => none
  | some r =>
    if st.pos ≤ cur.length then
      let r' := rotateWord (if st.inv then invWord2 r else r) st.rot
      some (freeReduce (cur.take st.pos ++ r' ++ cur.drop st.pos))
    else none

/-- Check that applying `sc` to `freeReduce w` reaches `[]`. -/
def checkTrivial (rels : List Word2) (w : Word2) (sc : List RewriteStep) : Bool :=
  match sc.foldlM (applyStep rels) (freeReduce w) with
  | some [] => true
  | _ => false

/-- Evaluating `w₁ ++ w₂` in `PresGroup2 rels` equals the product of evaluations. -/
lemma evalPres2_append (rels : List Word2) (w₁ w₂ : Word2) :
    evalPres2 rels (w₁ ++ w₂) = evalPres2 rels w₁ * evalPres2 rels w₂ := by
  unfold evalPres2
  rw [← map_mul]
  congr 1
  induction w₁ with
  | nil => simp [evalFree2]
  | cons l rest ih =>
    cases l <;> simp [evalFree2, ih, mul_assoc]

/-- Evaluating `invWord2 w` in `PresGroup2 rels` equals `(evalPres2 rels w)⁻¹`. -/
lemma evalPres2_invWord2 (rels : List Word2) (w : Word2) :
    evalPres2 rels (invWord2 w) = (evalPres2 rels w)⁻¹ := by
  induction w with
  | nil => simp [invWord2, evalPres2, evalFree2]
  | cons l rest ih =>
    have hinv : invWord2 (l :: rest) = invWord2 rest ++ [invLetter l] := by
      cases l <;> simp [invWord2, invLetter]
    rw [hinv, evalPres2_append, ih]
    cases l <;> simp [evalPres2, evalFree2, invLetter, mul_inv_rev]

private lemma evalPres2_freeReduceStep (rels : List Word2) (l : Letter2) (w : Word2) :
    evalPres2 rels (freeReduceStep l w) = evalPres2 rels [l] * evalPres2 rels w := by
  cases w with
  | nil => simp [freeReduceStep, evalPres2, evalFree2]
  | cons k rest =>
    simp only [freeReduceStep]
    split_ifs with h
    · have hk : k = invLetter l := beq_iff_eq.mp h
      subst hk
      cases l <;> simp [evalPres2, evalFree2, invLetter]
    · cases l <;> simp [evalPres2, evalFree2]

private lemma evalPres2_freeReduce (rels : List Word2) (w : Word2) :
    evalPres2 rels (freeReduce w) = evalPres2 rels w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    rw [freeReduce, evalPres2_freeReduceStep, ih]
    cases l <;> simp [evalPres2, evalFree2]

private lemma evalPres2_rotateWord_eq_one (rels : List Word2) (w : Word2) (k : ℕ)
    (hw : evalPres2 rels w = 1) : evalPres2 rels (rotateWord w k) = 1 := by
  unfold rotateWord
  split_ifs
  · simp [evalPres2, evalFree2]
  · set k' := k % w.length
    have hsplit : evalPres2 rels (w.take k') * evalPres2 rels (w.drop k') = 1 := by
      rw [← evalPres2_append, List.take_append_drop, hw]
    rw [evalPres2_append]
    calc evalPres2 rels (w.drop k') * evalPres2 rels (w.take k')
        = (evalPres2 rels (w.take k'))⁻¹ *
          (evalPres2 rels (w.take k') * evalPres2 rels (w.drop k')) *
          evalPres2 rels (w.take k') := by group
      _ = 1 := by rw [hsplit]; group

private lemma evalPres2_cyclicReduceAux_eq_one (rels : List Word2) :
    ∀ (fuel : ℕ) (w : Word2),
      evalPres2 rels (cyclicReduceAux fuel w) = 1 → evalPres2 rels w = 1
  | 0, _, h => h
  | fuel + 1, w, h => by
    cases w with
    | nil => exact h
    | cons x rest =>
      dsimp only [cyclicReduceAux] at h
      cases hrev : rest.reverse with
      | nil => rw [hrev] at h; exact h
      | cons y midRev =>
        rw [hrev] at h
        dsimp only at h
        have hrest : rest = midRev.reverse ++ [y] := by
          have := congrArg List.reverse hrev
          simpa using this
        by_cases hinv : (y == invLetter x) = true
        · rw [ite_eq_left hinv] at h
          have hy : y = invLetter x := beq_iff_eq.mp hinv
          have hmid := evalPres2_cyclicReduceAux_eq_one rels fuel midRev.reverse h
          have hxcons : x :: rest = [x] ++ midRev.reverse ++ [y] := by
            rw [hrest]; simp
          rw [hxcons, evalPres2_append, evalPres2_append, hmid, mul_one, hy]
          cases x <;> simp [evalPres2, evalFree2, invLetter]
        · rw [ite_eq_right hinv] at h
          exact h

/-- If `cyclicReduce w` evaluates to `1` in `PresGroup2 rels`, then `w` evaluates to `1`. -/
lemma evalPres2_eq_one_of_cyclicReduce (rels : List Word2) (w : Word2)
    (h : evalPres2 rels (cyclicReduce w) = 1) : evalPres2 rels w = 1 := by
  have hr := evalPres2_cyclicReduceAux_eq_one rels (freeReduce w).length (freeReduce w) h
  rwa [evalPres2_freeReduce] at hr

private lemma evalPres2_rel_eq_one (rels : List Word2) {r : Word2} (hr : r ∈ rels) :
    evalPres2 rels r = 1 := by
  unfold evalPres2
  exact (QuotientGroup.eq_one_iff (evalFree2 r)).mpr (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

private lemma evalPres2_applyStep (rels : List Word2) (cur next : Word2) (st : RewriteStep)
    (h : applyStep rels cur st = some next) :
    evalPres2 rels next = evalPres2 rels cur := by
  unfold applyStep at h
  cases hr : rels[st.relIdx]? with
  | none => simp [hr] at h
  | some r =>
    rw [hr] at h
    dsimp only at h
    by_cases hpos : st.pos ≤ cur.length
    · rw [ite_eq_left hpos] at h
      have hnext := Option.some.inj h
      rw [← hnext, evalPres2_freeReduce, evalPres2_append, evalPres2_append]
      have hrmem : r ∈ rels := by
        have hlt : st.relIdx < rels.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr
          cases hr
        have h1 : rels[st.relIdx]? = some rels[st.relIdx] := List.getElem?_eq_getElem hlt
        have heq := Option.some.inj (hr.symm.trans h1)
        rw [heq]
        exact List.getElem_mem hlt
      have hr1 : evalPres2 rels r = 1 := evalPres2_rel_eq_one rels hrmem
      have hr'1 : evalPres2 rels (rotateWord (if st.inv then invWord2 r else r) st.rot) = 1 := by
        apply evalPres2_rotateWord_eq_one
        cases st.inv
        · simpa using hr1
        · simp [evalPres2_invWord2, hr1]
      rw [hr'1, mul_one, ← evalPres2_append, List.take_append_drop]
    · rw [ite_eq_right hpos] at h
      cases h

/-- Soundness of relator-rewriting scripts in `PresGroup2 rels`. -/
theorem checkTrivial_sound (rels : List Word2) (w : Word2) (sc : List RewriteStep)
    (h : checkTrivial rels w sc = true) : evalPres2 rels w = 1 := by
  unfold checkTrivial at h
  cases hf : sc.foldlM (applyStep rels) (freeReduce w) with
  | none => simp [hf] at h
  | some res =>
    rw [hf] at h
    cases res with
    | nil =>
      suffices hfold : ∀ (steps : List RewriteStep) (cur next : Word2),
          steps.foldlM (applyStep rels) cur = some next →
          evalPres2 rels next = evalPres2 rels cur by
        have heq := hfold sc (freeReduce w) [] hf
        rw [evalPres2_freeReduce] at heq
        have hnil : evalPres2 rels [] = 1 := by simp [evalPres2, evalFree2]
        exact (heq.symm.trans hnil)
      intro steps
      induction steps with
      | nil =>
        intro cur next hs
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hs
        rw [hs]
      | cons st rest ih =>
        intro cur next hs
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨mid, hmid, hrest⟩ := hs
        rw [ih mid next hrest, evalPres2_applyStep rels cur mid st hmid]
    | cons _ _ => simp at h

/-! ### Section 5: Double-fibre syzygy verifier (Theorems 13 and 14 engine) -/

/-- Certified double-fibre edge with integer syzygy weight. -/
structure EdgeCert where
  /-- First `A`-index. -/
  i₁ : ℕ
  /-- First `B`-index. -/
  j₁ : ℕ
  /-- Second `A`-index. -/
  i₂ : ℕ
  /-- Second `B`-index. -/
  j₂ : ℕ
  /-- Dictionary index certifying `A[i₁] * B[j₁] * B[j₂]⁻¹ * A[i₂]⁻¹ = 1`. -/
  dictIdx : ℕ
  /-- Cyclic rotation offset in the dictionary word. -/
  rot : ℕ
  /-- Whether to invert the dictionary word before rotating. -/
  inv : Bool
  /-- Integer syzygy weight `z_e`. -/
  wt : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Check pairwise distinctness of a list of matrices via `O(n²)` check (used on small `|A|, |B|`).
-/
def checkAllDistinct (ms : List Mat2Mod) : Bool :=
  match ms with
  | [] => true
  | x :: rest => rest.all (fun y => x != y) && checkAllDistinct rest

private lemma nodup_of_checkAllDistinct (ms : List Mat2Mod) (h : checkAllDistinct ms = true) :
    ms.Nodup := by
  induction ms with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [checkAllDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, ih h.2⟩

/-- Check that a single `EdgeCert` certifies a valid left-right (`side = false`) double fibre. -/
def checkEdgeCert (m : ℕ) (wA wB : List Word2) (As Bs Bis : List Mat2Mod) (as00Tree : NatBST)
    (idDict : List (Word2 × List RewriteStep)) (c : EdgeCert) : Bool :=
  (c.i₁ != c.i₂) && (c.j₁ != c.j₂) &&
  match wA[c.i₁]?, wA[c.i₂]?, wB[c.j₁]?, wB[c.j₂]?, As[c.i₁]?, Bs[c.j₁]?, idDict[c.dictIdx]? with
  | some wa₁, some wa₂, some wb₁, some wb₂, some a₁M, some b₁M, some (dw, _) =>
    let cw := cyclicReduce (wa₁ ++ wb₁ ++ invWord2 wb₂ ++ invWord2 wa₂)
    let tgtWord := rotateWord (if c.inv then invWord2 dw else dw) c.rot
    let prodM := matMulMod m a₁M b₁M
    (cw == tgtWord) &&
    (Bis.zipIdx).all fun (bi, j') =>
      let r00 := mul00 m prodM bi
      if j' == c.j₁ then
        (As.zipIdx).all fun (a', i') =>
          (i' == c.i₁) || (a'.m00 != r00) || (a' != matMulMod m prodM bi)
      else if j' == c.j₂ then
        (As.zipIdx).all fun (a', i') =>
          (i' == c.i₂) || (a'.m00 != r00) || (a' != matMulMod m prodM bi)
      else
        !as00Tree.mem r00 ||
          (As.zipIdx).all fun (a', _) => a' != matMulMod m prodM bi
  | _, _, _, _, _, _, _ => false

/-- Check signed incidence degree divisibility by `divMod : ℕ` on `A` and `B` plus odd weight sum.
-/
def checkSyzygyDegrees (nA nB divMod : ℕ) (certs : List EdgeCert) : Bool :=
  let degAOK := (List.range nA).all fun k =>
    let d : ℤ := (certs.map fun c =>
      (if c.i₁ == k then c.wt else 0) - (if c.i₂ == k then c.wt else 0)).sum
    if divMod == 0 then d == 0 else d % (divMod : ℤ) == 0
  let degBOK := (List.range nB).all fun k =>
    let d : ℤ := (certs.map fun c =>
      (if c.j₁ == k then c.wt else 0) - (if c.j₂ == k then c.wt else 0)).sum
    if divMod == 0 then d == 0 else d % (divMod : ℤ) == 0
  let wsum : ℤ := (certs.map fun c => c.wt).sum
  degAOK && degBOK && (wsum % 2 != 0)

/-- Full boolean verification of a double-fibre syzygy certificate. -/
def checkSyzygy (rels : List Word2) (rep : SL2ModRep) (wA wB : List Word2)
    (idDict : List (Word2 × List RewriteStep)) (divMod : ℕ) (certs : List EdgeCert) : Bool :=
  let m := rep.modulus
  let As := wA.map (evalMat rep)
  let Bs := wB.map (evalMat rep)
  let Bis := Bs.map (matInvMod m)
  let as00Tree := NatBST.ofList (As.map (·.m00))
  checkRep rels rep &&
  checkAllDistinct As &&
  checkAllDistinct Bs &&
  idDict.all (fun entry => checkTrivial rels entry.1 entry.2) &&
  certs.all (checkEdgeCert m wA wB As Bs Bis as00Tree idDict) &&
  checkSyzygyDegrees wA.length wB.length divMod certs

/-- Convert an `EdgeCert` to a `DoubleFibreEdge (PresGroup2 rels) × ℤ`. -/
def edgeCertToEdge (rels : List Word2) (wA wB : List Word2) (c : EdgeCert) :
    DoubleFibreEdge (PresGroup2 rels) × ℤ :=
  (⟨evalPres2 rels (wA.getD c.i₁ []), evalPres2 rels (wA.getD c.i₂ []),
    evalPres2 rels (wB.getD c.j₁ []), evalPres2 rels (wB.getD c.j₂ []), false⟩, c.wt)

private lemma idx_eq_of_evalPres2_eq {rels : List Word2} {rep : SL2ModRep}
    {φ : PresGroup2 rels →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus)}
    (hφ : ∀ w : Word2, (φ (evalPres2 rels w)).1 = matToZMod rep.modulus (evalMat rep w))
    (hm : 0 < rep.modulus) {ws : List Word2} (hdist : (ws.map (evalMat rep)).Nodup)
    {i j : ℕ} (hi : i < ws.length) (hj : j < ws.length)
    (heq : evalPres2 rels ws[i] = evalPres2 rels ws[j]) : i = j := by
  have hmat_zmod : matToZMod rep.modulus (evalMat rep ws[i]) =
      matToZMod rep.modulus (evalMat rep ws[j]) := by
    rw [← hφ ws[i], ← hφ ws[j], heq]
  have hmat_eq : evalMat rep ws[i] = evalMat rep ws[j] :=
    mat2Mod_eq_of_matToZMod_eq (isReduced_evalMat rep hm ws[i]) (isReduced_evalMat rep hm ws[j])
      hmat_zmod
  have hget : (ws.map (evalMat rep))[i]'(by simp [hi]) =
      (ws.map (evalMat rep))[j]'(by simp [hj]) := by
    simpa using hmat_eq
  exact (List.Nodup.getElem_inj_iff hdist).mp hget

/-- Soundness of `checkSyzygy`: every certified syzygy yields a list of valid left-right
double-fibre edges satisfying the hypotheses of Theorem 7 (and Theorem 6 when `divMod = 0`). -/
theorem checkSyzygy_sound (rels : List Word2) (rep : SL2ModRep) (wA wB : List Word2)
    (idDict : List (Word2 × List RewriteStep)) (divMod : ℕ) (certs : List EdgeCert)
    (hcheck : checkSyzygy rels rep wA wB idDict divMod certs = true) :
    letI : DecidableEq (PresGroup2 rels) := Classical.decEq _
    let A : Finset (PresGroup2 rels) := (wA.map (evalPres2 rels)).toFinset
    let B : Finset (PresGroup2 rels) := (wB.map (evalPres2 rels)).toFinset
    let edges := certs.map (edgeCertToEdge rels wA wB)
    (∀ p ∈ edges, p.1.ValidAt A B ∧ p.1.side = false) ∧
    (∀ a ∈ A, (divMod : ℤ) ∣ doubleFibreDegA edges a) ∧
    (∀ b ∈ B, (divMod : ℤ) ∣ doubleFibreDegB edges b) ∧
    Odd (doubleFibreWeightSum edges) ∧
    (∀ p ∈ edges, ∃ c ∈ certs, p = edgeCertToEdge rels wA wB c ∧
      c.i₁ < wA.length ∧ c.j₁ < wB.length) := by
  classical
  dsimp only
  unfold checkSyzygy at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hrep, hdistA⟩, hdistB⟩, hdict⟩, hedges⟩, hdegs⟩
  obtain ⟨φ, hφ⟩ := checkRep_hom rels rep hrep
  have hm2 : 2 ≤ rep.modulus := by
    simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq] at hrep
    exact hrep.1.1.1
  have hm : 0 < rep.modulus := by omega
  let m := rep.modulus
  let As := wA.map (evalMat rep)
  let Bs := wB.map (evalMat rep)
  let Bis := Bs.map (matInvMod m)
  let as00Tree := NatBST.ofList (As.map (·.m00))
  have hnodupA : As.Nodup := nodup_of_checkAllDistinct As hdistA
  have hnodupB : Bs.Nodup := nodup_of_checkAllDistinct Bs hdistB
  have hdict_sound : ∀ entry ∈ idDict, evalPres2 rels entry.1 = 1 :=
    fun entry hent => checkTrivial_sound rels entry.1 entry.2 (hdict entry hent)
  -- Per-edge validity + bounds.
  have hedge_info : ∀ c ∈ certs,
      c.i₁ < wA.length ∧ c.i₂ < wA.length ∧ c.j₁ < wB.length ∧ c.j₂ < wB.length ∧
      (edgeCertToEdge rels wA wB c).1.ValidAt
        (wA.map (evalPres2 rels)).toFinset (wB.map (evalPres2 rels)).toFinset := by
    intro c hc
    have hce : checkEdgeCert m wA wB As Bs Bis as00Tree idDict c = true := hedges c hc
    unfold checkEdgeCert at hce
    simp only [Bool.and_eq_true, bne_iff_ne] at hce
    rcases hce with ⟨⟨hi12, hj12⟩, hmatch⟩
    cases hwa1 : wA[c.i₁]? with
    | none => rw [hwa1] at hmatch; simp at hmatch
    | some wa₁ =>
      cases hwa2 : wA[c.i₂]? with
      | none => rw [hwa1, hwa2] at hmatch; simp at hmatch
      | some wa₂ =>
        cases hwb1 : wB[c.j₁]? with
        | none => rw [hwa1, hwa2, hwb1] at hmatch; simp at hmatch
        | some wb₁ =>
          cases hwb2 : wB[c.j₂]? with
          | none => rw [hwa1, hwa2, hwb1, hwb2] at hmatch; simp at hmatch
          | some wb₂ =>
            cases ha1M : As[c.i₁]? with
            | none => rw [hwa1, hwa2, hwb1, hwb2, ha1M] at hmatch; simp at hmatch
            | some a₁M =>
              cases hb1M : Bs[c.j₁]? with
              | none => rw [hwa1, hwa2, hwb1, hwb2, ha1M, hb1M] at hmatch; simp at hmatch
              | some b₁M =>
                cases hdw : idDict[c.dictIdx]? with
                | none => rw [hwa1, hwa2, hwb1, hwb2, ha1M, hb1M, hdw] at hmatch; simp at hmatch
                | some dentry =>
                  rw [hwa1, hwa2, hwb1, hwb2, ha1M, hb1M, hdw] at hmatch
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmatch
                  rcases hmatch with ⟨hcw, hfib⟩
                  have hi₁ : c.i₁ < wA.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hwa1; cases hwa1
                  have hi₂ : c.i₂ < wA.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hwa2; cases hwa2
                  have hj₁ : c.j₁ < wB.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hwb1; cases hwb1
                  have hj₂ : c.j₂ < wB.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hwb2; cases hwb2
                  have hwa1_eq : wa₁ = wA[c.i₁] :=
                    Option.some.inj (hwa1.symm.trans (List.getElem?_eq_getElem hi₁))
                  have hwa2_eq : wa₂ = wA[c.i₂] :=
                    Option.some.inj (hwa2.symm.trans (List.getElem?_eq_getElem hi₂))
                  have hwb1_eq : wb₁ = wB[c.j₁] :=
                    Option.some.inj (hwb1.symm.trans (List.getElem?_eq_getElem hj₁))
                  have hwb2_eq : wb₂ = wB[c.j₂] :=
                    Option.some.inj (hwb2.symm.trans (List.getElem?_eq_getElem hj₂))
                  have hgetD_a1 : wA.getD c.i₁ [] = wA[c.i₁] := by
                    simp [List.getD_eq_getElem?_getD, hi₁]
                  have hgetD_a2 : wA.getD c.i₂ [] = wA[c.i₂] := by
                    simp [List.getD_eq_getElem?_getD, hi₂]
                  have hgetD_b1 : wB.getD c.j₁ [] = wB[c.j₁] := by
                    simp [List.getD_eq_getElem?_getD, hj₁]
                  have hgetD_b2 : wB.getD c.j₂ [] = wB[c.j₂] := by
                    simp [List.getD_eq_getElem?_getD, hj₂]
                  have ha1M_eq : a₁M = evalMat rep wA[c.i₁] :=
                    Option.some.inj (ha1M.symm.trans (by simp [As, hi₁]))
                  have hb1M_eq : b₁M = evalMat rep wB[c.j₁] :=
                    Option.some.inj (hb1M.symm.trans (by simp [Bs, hj₁]))
                  have hdw_mem : dentry ∈ idDict := by
                    have hlt : c.dictIdx < idDict.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hdw; cases hdw
                    have heq := Option.some.inj (hdw.symm.trans (List.getElem?_eq_getElem hlt))
                    rw [heq]; exact List.getElem_mem hlt
                  have hprod_eq : evalPres2 rels wA[c.i₁] * evalPres2 rels wB[c.j₁] =
                      evalPres2 rels wA[c.i₂] * evalPres2 rels wB[c.j₂] := by
                    have h1 : evalPres2 rels (wa₁ ++ wb₁ ++ invWord2 wb₂ ++ invWord2 wa₂) = 1 := by
                      apply evalPres2_eq_one_of_cyclicReduce
                      rw [hcw]
                      apply evalPres2_rotateWord_eq_one
                      split_ifs
                      · rw [evalPres2_invWord2, hdict_sound dentry hdw_mem, inv_one]
                      · exact hdict_sound dentry hdw_mem
                    rw [hwa1_eq, hwa2_eq, hwb1_eq, hwb2_eq] at h1
                    simp only [evalPres2_append, evalPres2_invWord2] at h1
                    calc evalPres2 rels wA[c.i₁] * evalPres2 rels wB[c.j₁]
                        = (evalPres2 rels wA[c.i₁] * evalPres2 rels wB[c.j₁] *
                            (evalPres2 rels wB[c.j₂])⁻¹ * (evalPres2 rels wA[c.i₂])⁻¹) *
                          (evalPres2 rels wA[c.i₂] * evalPres2 rels wB[c.j₂]) := by group
                      _ = evalPres2 rels wA[c.i₂] * evalPres2 rels wB[c.j₂] := by
                          rw [h1, one_mul]
                  refine ⟨hi₁, hi₂, hj₁, hj₂, ?_⟩
                  simp only [edgeCertToEdge, DoubleFibreEdge.ValidAt, hgetD_a1, hgetD_a2,
                    hgetD_b1, hgetD_b2, Bool.not_false, ↓reduceIte]
                  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hi₁, rfl⟩),
                    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hi₂, rfl⟩),
                    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hj₁, rfl⟩),
                    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hj₂, rfl⟩),
                    ?_, hprod_eq, ?_⟩
                  · intro hpair
                    have haeq := (Prod.mk.inj hpair).1
                    exact hi12 (idx_eq_of_evalPres2_eq hφ hm hnodupA hi₁ hi₂ haeq)
                  · intro a ha b hb hab
                    rw [List.mem_toFinset, List.mem_map] at ha hb
                    obtain ⟨wa, hwa, rfl⟩ := ha
                    obtain ⟨wb, hwb, rfl⟩ := hb
                    obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hwa
                    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hwb
                    -- `φ(a) = (φ(a₁) * φ(b₁)) * φ(b)⁻¹`; compare `(0, 0)` entry mod `m`.
                    have hmitm : φ (evalPres2 rels wA[i']) =
                        (φ (evalPres2 rels wA[c.i₁]) * φ (evalPres2 rels wB[c.j₁])) *
                        (φ (evalPres2 rels wB[j']))⁻¹ := by
                      have hφab : φ (evalPres2 rels wA[i']) * φ (evalPres2 rels wB[j']) =
                          φ (evalPres2 rels wA[c.i₁]) * φ (evalPres2 rels wB[c.j₁]) := by
                        rw [← map_mul, ← map_mul, hab]
                      rw [← hφab, mul_assoc, mul_inv_cancel, mul_one]
                    have hprodM_eq : (φ (evalPres2 rels wA[c.i₁]) *
                        φ (evalPres2 rels wB[c.j₁])).1 = matToZMod m (matMulMod m a₁M b₁M) := by
                      rw [Matrix.SpecialLinearGroup.coe_mul, hφ, hφ, ← ha1M_eq, ← hb1M_eq,
                        ← matToZMod_mul]
                    have hmat_eq : evalMat rep wA[i'] =
                        matMulMod m (matMulMod m a₁M b₁M) (matInvMod m (evalMat rep wB[j'])) := by
                      apply mat2Mod_eq_of_matToZMod_eq (isReduced_evalMat rep hm wA[i'])
                        ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩
                      have hcoe := congrArg
                        (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) => X.1) hmitm
                      rw [hφ wA[i'], Matrix.SpecialLinearGroup.coe_mul, hprodM_eq,
                        matToZMod_inv_eq hm _ (evalMat rep wB[j']) (hφ wB[j']),
                        ← matToZMod_mul] at hcoe
                      exact hcoe
                    have h00_eq : (evalMat rep wA[i']).m00 =
                        mul00 m (matMulMod m a₁M b₁M) (matInvMod m (evalMat rep wB[j'])) := by
                      rw [hmat_eq]; rfl
                    have hj'_Bis : j' < Bis.length := by simpa [Bis, Bs] using hj'
                    have hp_j' : (Bis[j']'hj'_Bis, j') ∈ Bis.zipIdx := by
                      rw [List.mem_iff_getElem]
                      exact ⟨j', by simp [hj'_Bis], by simp⟩
                    have hfj := hfib (Bis[j']'hj'_Bis, j') hp_j'
                    have hBis_eq : Bis[j']'hj'_Bis =
                        matInvMod m (evalMat rep wB[j']) := by
                      simp [Bis, Bs]
                    rw [hBis_eq] at hfj
                    have hi'_As : i' < As.length := by simpa [As] using hi'
                    by_cases hj1 : j' = c.j₁
                    · subst hj1
                      simp only [↓reduceIte, List.all_eq_true] at hfj
                      have hp_i' : (As[i']'hi'_As, i') ∈ As.zipIdx := by
                        rw [List.mem_iff_getElem]
                        exact ⟨i', by simp [hi'_As], by simp⟩
                      have hfi := hfj (As[i']'hi'_As, i') hp_i'
                      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hfi
                      have hAs_eq : As[i']'hi'_As = evalMat rep wA[i'] := by
                        simp [As]
                      rw [hAs_eq] at hfi
                      have hi1 : i' = c.i₁ :=
                        (hfi.resolve_right (fun hne => hne hmat_eq)).resolve_right
                          (fun hne => hne h00_eq)
                      subst hi1
                      exact Or.inl rfl
                    · by_cases hj2 : j' = c.j₂
                      · rw [ite_eq_right hj1, ite_eq_left hj2] at hfj
                        rw [List.all_eq_true] at hfj
                        have hp_i' : (As[i']'hi'_As, i') ∈ As.zipIdx := by
                          rw [List.mem_iff_getElem]
                          exact ⟨i', by simp [hi'_As], by simp⟩
                        have hfi := hfj (As[i']'hi'_As, i') hp_i'
                        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hfi
                        have hAs_eq : As[i']'hi'_As = evalMat rep wA[i'] := by
                          simp [As]
                        rw [hAs_eq] at hfi
                        have hi2 : i' = c.i₂ :=
                          (hfi.resolve_right (fun hne => hne hmat_eq)).resolve_right
                            (fun hne => hne h00_eq)
                        subst hi2; subst hj2
                        exact Or.inr rfl
                      · rw [ite_eq_right hj1, ite_eq_right hj2] at hfj
                        simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
                          bne_iff_ne] at hfj
                        rcases hfj with hnot00 | hallA
                        · have hmemA00 : as00Tree.mem (evalMat rep wA[i']).m00 = true :=
                            NatBST.mem_ofList (List.mem_map.mpr
                              ⟨evalMat rep wA[i'], List.mem_map.mpr ⟨wA[i'], List.getElem_mem hi',
                                rfl⟩, rfl⟩)
                          rw [h00_eq] at hmemA00
                          exact (Bool.false_ne_true (hnot00.symm.trans hmemA00)).elim
                        · have hp_i' : (As[i']'hi'_As, i') ∈ As.zipIdx := by
                            rw [List.mem_iff_getElem]
                            exact ⟨i', by simp [hi'_As], by simp⟩
                          have hne := hallA (As[i']'hi'_As, i') hp_i'
                          have hAs_eq : As[i']'hi'_As = evalMat rep wA[i'] := by
                            simp [As]
                          rw [hAs_eq] at hne
                          exact (hne hmat_eq).elim
  -- Degree divisibility and odd weight sum.
  unfold checkSyzygyDegrees at hdegs
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hdegs
  rcases hdegs with ⟨⟨hdegA_bool, hdegB_bool⟩, hwsum_odd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hedge_info c hc).2.2.2.2, rfl⟩
  · intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    obtain ⟨wa, hwa, rfl⟩ := ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwa
    have hdeg_eq : doubleFibreDegA (certs.map (edgeCertToEdge rels wA wB))
        (evalPres2 rels wA[k]) =
        (certs.map fun c =>
          (if c.i₁ == k then c.wt else 0) - (if c.i₂ == k then c.wt else 0)).sum := by
      unfold doubleFibreDegA
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      have hi := hedge_info c hc
      have hg1 : wA.getD c.i₁ [] = wA[c.i₁] := by simp [List.getD_eq_getElem?_getD, hi.1]
      have hg2 : wA.getD c.i₂ [] = wA[c.i₂] := by simp [List.getD_eq_getElem?_getD, hi.2.1]
      simp only [Function.comp_apply, edgeCertToEdge, hg1, hg2]
      have hiff1 : evalPres2 rels wA[c.i₁] = evalPres2 rels wA[k] ↔ c.i₁ = k :=
        ⟨fun h => idx_eq_of_evalPres2_eq hφ hm hnodupA hi.1 hk h, fun h => by subst h; rfl⟩
      have hiff2 : evalPres2 rels wA[c.i₂] = evalPres2 rels wA[k] ↔ c.i₂ = k :=
        ⟨fun h => idx_eq_of_evalPres2_eq hφ hm hnodupA hi.2.1 hk h, fun h => by subst h; rfl⟩
      simp [hiff1, hiff2]
    rw [hdeg_eq]
    have hchk := hdegA_bool k (List.mem_range.mpr hk)
    by_cases hdm : divMod = 0
    · subst hdm
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
      simp [hchk]
    · have hne : (divMod == 0) = false := beq_false_of_ne hdm
      rw [ite_eq_right (by simp [hne])] at hchk
      exact Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hchk)
  · intro b hb
    rw [List.mem_toFinset, List.mem_map] at hb
    obtain ⟨wb, hwb, rfl⟩ := hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwb
    have hdeg_eq : doubleFibreDegB (certs.map (edgeCertToEdge rels wA wB))
        (evalPres2 rels wB[k]) =
        (certs.map fun c =>
          (if c.j₁ == k then c.wt else 0) - (if c.j₂ == k then c.wt else 0)).sum := by
      unfold doubleFibreDegB
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      have hi := hedge_info c hc
      have hg1 : wB.getD c.j₁ [] = wB[c.j₁] := by simp [List.getD_eq_getElem?_getD, hi.2.2.1]
      have hg2 : wB.getD c.j₂ [] = wB[c.j₂] := by simp [List.getD_eq_getElem?_getD, hi.2.2.2.1]
      simp only [Function.comp_apply, edgeCertToEdge, hg1, hg2]
      have hiff1 : evalPres2 rels wB[c.j₁] = evalPres2 rels wB[k] ↔ c.j₁ = k :=
        ⟨fun h => idx_eq_of_evalPres2_eq hφ hm hnodupB hi.2.2.1 hk h, fun h => by subst h; rfl⟩
      have hiff2 : evalPres2 rels wB[c.j₂] = evalPres2 rels wB[k] ↔ c.j₂ = k :=
        ⟨fun h => idx_eq_of_evalPres2_eq hφ hm hnodupB hi.2.2.2.1 hk h, fun h => by subst h; rfl⟩
      simp [hiff1, hiff2]
    rw [hdeg_eq]
    have hchk := hdegB_bool k (List.mem_range.mpr hk)
    by_cases hdm : divMod = 0
    · subst hdm
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
      simp [hchk]
    · have hne : (divMod == 0) = false := beq_false_of_ne hdm
      rw [ite_eq_right (by simp [hne])] at hchk
      exact Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hchk)
  · unfold doubleFibreWeightSum
    rw [List.map_map]
    have heq : (List.map (Prod.snd ∘ edgeCertToEdge rels wA wB) certs).sum =
        (certs.map fun c => c.wt).sum := rfl
    rw [heq]
    exact Int.odd_iff.mpr (by omega)
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hi := hedge_info c hc
    exact ⟨c, hc, rfl, hi.1, hi.2.2.1⟩

/-- Check that a list of syzygy certificate families has empty common intersection of
`matMulMod rep.modulus (evalMat rep wA[c.i₁]) (evalMat rep wB[c.j₁])`, so every `g₀` is avoided
by at least one syzygy in the family. -/
def checkEmptyIntersection (rep : SL2ModRep) (wA wB : List Word2)
    (families : List (List EdgeCert)) : Bool :=
  let m := rep.modulus
  let prodOf (c : EdgeCert) : Mat2Mod :=
    matMulMod m (evalMat rep (wA.getD c.i₁ [])) (evalMat rep (wB.getD c.j₁ []))
  match families with
  | [] => false
  | first :: rest =>
    first.all fun c =>
      let target := prodOf c
      rest.any fun fam => fam.all fun c' => prodOf c' != target

/-- If `checkEmptyIntersection` succeeds, then for every `g₀ : PresGroup2 rels`, some syzygy in
`families` avoids `g₀` on every edge product. -/
theorem exists_avoiding_syzygy (rels : List Word2) (rep : SL2ModRep) (wA wB : List Word2)
    (families : List (List EdgeCert))
    (hrep : checkRep rels rep = true)
    (hempty : checkEmptyIntersection rep wA wB families = true)
    (g₀ : PresGroup2 rels) :
    ∃ certs ∈ families,
      ∀ p ∈ certs.map (edgeCertToEdge rels wA wB), p.1.prod ≠ g₀ := by
  obtain ⟨φ, hφ⟩ := checkRep_hom rels rep hrep
  have hm2 : 2 ≤ rep.modulus := by
    simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq] at hrep
    exact hrep.1.1.1
  have hm : 0 < rep.modulus := by omega
  cases families with
  | nil => simp [checkEmptyIntersection] at hempty
  | cons first rest =>
    by_cases h1 : ∀ p ∈ first.map (edgeCertToEdge rels wA wB), p.1.prod ≠ g₀
    · exact ⟨first, List.mem_cons_self .., h1⟩
    · push Not at h1
      obtain ⟨p, hp, hpg⟩ := h1
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      simp only [checkEmptyIntersection, List.all_eq_true, List.any_eq_true, bne_iff_ne] at hempty
      obtain ⟨fam, hfam, hfam_ne⟩ := hempty c hc
      refine ⟨fam, List.mem_cons_of_mem first hfam, fun p' hp' heq => ?_⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hp'
      have hprod_eq : (edgeCertToEdge rels wA wB c').1.prod =
          (edgeCertToEdge rels wA wB c).1.prod := heq.trans hpg.symm
      have hφeq := congrArg (fun x => (φ x).1) hprod_eq
      simp only [edgeCertToEdge, DoubleFibreEdge.prod, Bool.not_false, ↓reduceIte,
        map_mul, Matrix.SpecialLinearGroup.coe_mul, hφ, ← matToZMod_mul] at hφeq
      have hne_mat := hfam_ne c' hc'
      apply hne_mat
      exact mat2Mod_eq_of_matToZMod_eq
        ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩
        ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩ hφeq

end HypUnit.WitnessChecker
