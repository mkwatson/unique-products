/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.M159Deps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Certified Non-UP Witness for `IUPLaw.M159MatGroup` (`m159(2, 3)`)

Verifies `¬ UniqueProds IUPLaw.M159MatGroup` via the exact modular ring homomorphism
`M159R0 → M₂(ZMod 500000041)` and the `34 × 57` witness table for `m159(2, 3)`.
-/

@[expose] public section

namespace IUPLaw.WitnessChecker

open Classify Matrix

/-! ### Compact 2-generator word operations and codec -/

/-- Generator `a`. -/
def a : Fin 2 × Bool := g0
/-- Inverse generator `a⁻¹`. -/
def A : Fin 2 × Bool := G0
/-- Generator `b`. -/
def b : Fin 2 × Bool := g1
/-- Inverse generator `b⁻¹`. -/
def B : Fin 2 × Bool := G1

/-- Formal inverse of a `Word 2`. -/
def wordInv2 (w : Word 2) : Word 2 :=
  (w.map fun l ↦ (l.1, !l.2)).reverse

/-- Prepend one letter while canceling an adjacent inverse pair. -/
def freeReduceStep2 (l : Fin 2 × Bool) : Word 2 → Word 2
  | [] => [l]
  | k :: rest => if k.1 == l.1 && k.2 == !l.2 then rest else l :: k :: rest

/-- Free reduction of a `Word 2`. -/
def freeReduce2 : Word 2 → Word 2
  | [] => []
  | l :: rest => freeReduceStep2 l (freeReduce2 rest)

/-- Peel matching inverse letters from the ends of a freely reduced word. -/
def cyclicReduceAux2 : ℕ → Word 2 → Word 2
  | 0, w => w
  | fuel + 1, w =>
    match w with
    | x :: rest =>
      match rest.reverse with
      | y :: midRev =>
        if x.1 == y.1 && x.2 == !y.2 then
          cyclicReduceAux2 fuel midRev.reverse
        else w
      | [] => w
    | [] => []

/-- Free reduction followed by cyclic reduction. -/
def cyclicReduce2 (w : Word 2) : Word 2 :=
  let r := freeReduce2 w
  cyclicReduceAux2 r.length r

/-- Cyclic left rotation of a `Word 2` by `k` positions. -/
def rotateWord2 (w : Word 2) (k : ℕ) : Word 2 :=
  if w.isEmpty then []
  else
    let k' := k % w.length
    w.drop k' ++ w.take k'

/-! ### Relator-rewriting script verifier -/

/-- One atomic relator insertion step. -/
structure RewriteStep2 where
  /-- Insertion index (`0 ≤ pos ≤ cur.length`). -/
  pos : ℕ
  /-- Index into the relator list `R`. -/
  relIdx : ℕ
  /-- Cyclic left-rotation offset applied to the (possibly inverted) relator. -/
  rot : ℕ
  /-- If `true`, invert the relator before rotating and inserting. -/
  inv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Uninverted relator insertion step. -/
def rf (pos relIdx rot : ℕ) : RewriteStep2 := ⟨pos, relIdx, rot, false⟩

/-- Inverted relator insertion step. -/
def ri (pos relIdx rot : ℕ) : RewriteStep2 := ⟨pos, relIdx, rot, true⟩

/-- Apply one relator-insertion step and freely reduce. -/
def applyStep2 (R : List (Word 2)) (cur : Word 2) (st : RewriteStep2) : Option (Word 2) :=
  match R[st.relIdx]? with
  | none => none
  | some r =>
    if st.pos ≤ cur.length then
      let r' := rotateWord2 (if st.inv then wordInv2 r else r) st.rot
      some (freeReduce2 (cur.take st.pos ++ r' ++ cur.drop st.pos))
    else none

/-- Check that applying `sc` to `freeReduce2 w` reaches `[]`. -/
def checkTrivial2 (R : List (Word 2)) (w : Word 2) (sc : List RewriteStep2) : Bool :=
  match sc.foldlM (applyStep2 R) (freeReduce2 w) with
  | some [] => true
  | _ => false

/-! ### Modular `SL₂(ℤ/mℤ)` distinctness verifier -/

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
structure SL2ModRep2 where
  /-- Modulus `m ≥ 2`. -/
  modulus : ℕ
  /-- Image of generator `a`. -/
  g0 : Mat2Mod
  /-- Image of generator `b`. -/
  g1 : Mat2Mod
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `Word 2` in `SL₂(ℤ/mℤ)`. -/
def evalMat2 (rep : SL2ModRep2) (w : Word 2) : Mat2Mod :=
  let m := rep.modulus
  w.foldl (fun acc l ↦
    let g := if l.1.1 == 0 then rep.g0 else rep.g1
    matMulMod m acc (if l.2 then g else matInvMod m g)) (idMat m)

/-- Verify that `rep` defines a homomorphism `PresGroup R →* SL₂(ℤ/mℤ)`. -/
def checkRep2 (R : List (Word 2)) (rep : SL2ModRep2) : Bool :=
  let m := rep.modulus
  decide (2 ≤ m) &&
  isDetOne m rep.g0 &&
  isDetOne m rep.g1 &&
  R.all (fun r ↦ evalMat2 rep r == idMat m)

/-- Check strict lexicographic monotonicity of a list of modular matrices. -/
def isStrictlySortedList : List Mat2Mod → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => matLt x y && isStrictlySortedList (y :: rest)

/-- Verify that `ws` maps to strictly increasing matrices under `evalMat2 rep`. -/
def isStrictlySortedMat2 (rep : SL2ModRep2) (ws : List (Word 2)) : Bool :=
  isStrictlySortedList (ws.map (evalMat2 rep))

/-! ### Witness-table partner entries and chunked checker -/

/-- One partner cell entry. -/
structure PartnerEntry2 where
  /-- Partner row index `i'`. -/
  row : ℕ
  /-- Partner column index `j'`. -/
  col : ℕ
  /-- Index into `idDict`. -/
  dictIdx : ℕ
  /-- Cyclic rotation offset. -/
  rot : ℕ
  /-- Whether to invert the dictionary word before rotating. -/
  inv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Trivial free-group partner entry. -/
def z (row col : ℕ) : PartnerEntry2 := ⟨row, col, 0, 0, false⟩
/-- Uninverted dictionary partner entry. -/
def p (row col dictIdx rot : ℕ) : PartnerEntry2 := ⟨row, col, dictIdx, rot, false⟩
/-- Inverted dictionary partner entry. -/
def q (row col dictIdx rot : ℕ) : PartnerEntry2 := ⟨row, col, dictIdx, rot, true⟩

/-- Check a single witness-table cell `(i, j)`. -/
def checkPartnerCell2 (A B : List (Word 2)) (idDict : List (Word 2 × List RewriteStep2))
    (i : ℕ) (ai : Word 2) (j : ℕ) (bj : Word 2) (pe : PartnerEntry2) : Bool :=
  (pe.row != i || pe.col != j) &&
  match A[pe.row]?, B[pe.col]?, idDict[pe.dictIdx]? with
  | some ai', some bj', some (dw, _) =>
    let cw := cyclicReduce2 (ai ++ bj ++ wordInv2 bj' ++ wordInv2 ai')
    let target := rotateWord2 (if pe.inv then wordInv2 dw else dw) pe.rot
    cw == target
  | _, _, _ => false

/-- Check one row of a witness table. -/
def checkWitnessRow2 (A B : List (Word 2)) (idDict : List (Word 2 × List RewriteStep2))
    (i : ℕ) (ai : Word 2) (rowEntries : List PartnerEntry2) : Bool :=
  (rowEntries.length == B.length) &&
  (B.zipIdx.zip rowEntries).all fun ((bj, j), pe) ↦
    checkPartnerCell2 A B idDict i ai j bj pe

/-- Check a contiguous slice of witness-table rows starting at `offset`. -/
def checkWitnessRows2 (A B : List (Word 2)) (idDict : List (Word 2 × List RewriteStep2))
    (offset : ℕ) (aSlice : List (Word 2)) (pSlice : List (List PartnerEntry2)) : Bool :=
  ((aSlice.zipIdx offset).zip pSlice).all fun ((ai, i), rowEntries) ↦
    checkWitnessRow2 A B idDict i ai rowEntries

/-- Check witness-table core invariants (rep, nonempty sorted supports, dictionary scripts). -/
def checkWitnessCore2 (R : List (Word 2)) (rep : SL2ModRep2)
    (A B : List (Word 2)) (idDict : List (Word 2 × List RewriteStep2)) : Bool :=
  checkRep2 R rep &&
  !A.isEmpty &&
  !B.isEmpty &&
  isStrictlySortedMat2 rep A &&
  isStrictlySortedMat2 rep B &&
  idDict.all (fun entry ↦ checkTrivial2 R entry.1 entry.2)

/-- Combine two adjacent checked row slices. -/
lemma checkWitnessRows2_append (A B : List (Word 2))
    (idDict : List (Word 2 × List RewriteStep2)) (offset : ℕ)
    (a₁ a₂ : List (Word 2)) (p₁ p₂ : List (List PartnerEntry2))
    (hlen : a₁.length = p₁.length)
    (h₁ : checkWitnessRows2 A B idDict offset a₁ p₁ = true)
    (h₂ : checkWitnessRows2 A B idDict (offset + a₁.length) a₂ p₂ = true) :
    checkWitnessRows2 A B idDict offset (a₁ ++ a₂) (p₁ ++ p₂) = true := by
  unfold checkWitnessRows2 at h₁ h₂ ⊢
  rw [List.zipIdx_append, List.zip_append (by simp [hlen]), List.all_append, h₁, h₂]
  rfl

/-- Replace the checked slice argument of `checkWitnessRows2` without touching the ambient `A`. -/
lemma checkWitnessRows2_congr_slice (A B : List (Word 2))
    (idDict : List (Word 2 × List RewriteStep2)) (offset : ℕ)
    {a₁ a₂ : List (Word 2)} (p : List (List PartnerEntry2))
    (heq : a₁ = a₂) (h : checkWitnessRows2 A B idDict offset a₁ p = true) :
    checkWitnessRows2 A B idDict offset a₂ p = true :=
  heq ▸ h

/-- Replace the starting offset of `checkWitnessRows2`. -/
lemma checkWitnessRows2_congr_offset (A B : List (Word 2))
    (idDict : List (Word 2 × List RewriteStep2)) {o₁ o₂ : ℕ}
    (aSlice : List (Word 2)) (p : List (List PartnerEntry2))
    (heq : o₁ = o₂) (h : checkWitnessRows2 A B idDict o₁ aSlice p = true) :
    checkWitnessRows2 A B idDict o₂ aSlice p = true :=
  heq ▸ h

/-! ### Soundness proofs -/

private lemma freeGroup_mk_nil : FreeGroup.mk ([] : Word 2) = 1 := rfl

private lemma freeGroup_mk_append (w₁ w₂ : Word 2) :
    FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ := rfl

private lemma freeGroup_mk_singleton (l : Fin 2 × Bool) :
    FreeGroup.mk [l] = if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹ := by
  rcases l with ⟨x, b⟩; cases b <;> rfl

private lemma freeGroup_mk_cons (l : Fin 2 × Bool) (w : Word 2) :
    FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := rfl

private lemma freeGroup_mk_wordInv2 (w : Word 2) :
    FreeGroup.mk (wordInv2 w) = (FreeGroup.mk w)⁻¹ := by
  induction w with
  | nil => simp [wordInv2, freeGroup_mk_nil]
  | cons l rest ih =>
    have hinv : wordInv2 (l :: rest) = wordInv2 rest ++ [(l.1, !l.2)] := by simp [wordInv2]
    rw [hinv, freeGroup_mk_append, freeGroup_mk_cons l rest, _root_.mul_inv_rev, ih]
    rcases l with ⟨x, b⟩; cases b <;> simp [freeGroup_mk_singleton]

private lemma freeGroup_mk_cancel (l : Fin 2 × Bool) :
    FreeGroup.mk [l, (l.1, !l.2)] = 1 := by
  rw [freeGroup_mk_cons]
  rcases l with ⟨x, b⟩; cases b <;> simp [freeGroup_mk_singleton]

/-- Evaluation of `[]` is `1`. -/
lemma evalWord2_nil (R : List (Word 2)) : evalWord R [] = 1 := by
  rw [evalWord, freeGroup_mk_nil, map_one]

/-- Evaluation respects word concatenation. -/
lemma evalWord2_append (R : List (Word 2)) (w₁ w₂ : Word 2) :
    evalWord R (w₁ ++ w₂) = evalWord R w₁ * evalWord R w₂ := by
  rw [evalWord, evalWord, evalWord, freeGroup_mk_append, map_mul]

/-- Evaluation respects cons. -/
lemma evalWord2_cons (R : List (Word 2)) (l : Fin 2 × Bool) (w : Word 2) :
    evalWord R (l :: w) = evalWord R [l] * evalWord R w := by
  rw [evalWord, evalWord, evalWord, freeGroup_mk_cons, map_mul]

/-- Evaluation respects formal inversion. -/
lemma evalWord2_wordInv2 (R : List (Word 2)) (w : Word 2) :
    evalWord R (wordInv2 w) = (evalWord R w)⁻¹ := by
  rw [evalWord, evalWord, freeGroup_mk_wordInv2, map_inv]

private lemma evalWord2_rel_mem {R : List (Word 2)} {r : Word 2} (hr : r ∈ R) :
    evalWord R r = 1 :=
  (QuotientGroup.eq_one_iff (FreeGroup.mk r)).mpr
    (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

private lemma evalWord2_freeReduceStep2 (R : List (Word 2)) (l : Fin 2 × Bool) (w : Word 2) :
    evalWord R (freeReduceStep2 l w) = evalWord R (l :: w) := by
  cases w with
  | nil => rfl
  | cons k rest =>
    dsimp [freeReduceStep2]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hk : k = (l.1, !l.2) := Prod.ext h.1 h.2
      subst hk
      have hpair : evalWord R [l, (l.1, !l.2)] = 1 := by
        rw [evalWord, freeGroup_mk_cancel, map_one]
      have hcat : l :: (l.1, !l.2) :: rest = [l, (l.1, !l.2)] ++ rest := rfl
      rw [hcat, evalWord2_append, hpair, one_mul]
    · rfl

private lemma evalWord2_freeReduce2 (R : List (Word 2)) (w : Word 2) :
    evalWord R (freeReduce2 w) = evalWord R w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    simp only [freeReduce2]
    rw [evalWord2_freeReduceStep2, evalWord2_cons, ih, ← evalWord2_cons]

private lemma evalWord2_rotateWord2_eq_one_iff (R : List (Word 2)) (w : Word 2) (k : ℕ) :
    evalWord R (rotateWord2 w k) = 1 ↔ evalWord R w = 1 := by
  unfold rotateWord2
  split_ifs with h
  · have hw : w = [] := List.isEmpty_iff.mp h
    subst hw; simp [evalWord2_nil]
  · set k' := k % w.length
    have hsplit : w = w.take k' ++ w.drop k' := (List.take_append_drop k' w).symm
    constructor
    · intro hrot
      rw [hsplit, evalWord2_append]
      rw [evalWord2_append] at hrot
      have hmul : evalWord R (w.drop k') = (evalWord R (w.take k'))⁻¹ :=
        eq_inv_of_mul_eq_one_left hrot
      rw [hmul, mul_inv_cancel]
    · intro hw1
      rw [hsplit, evalWord2_append] at hw1
      rw [evalWord2_append]
      have hmul : evalWord R (w.drop k') = (evalWord R (w.take k'))⁻¹ :=
        eq_inv_of_mul_eq_one_right hw1
      rw [hmul, inv_mul_cancel]

private lemma evalWord2_cyclicReduceAux2_eq_one (R : List (Word 2)) :
    ∀ (fuel : ℕ) (w : Word 2), evalWord R (cyclicReduceAux2 fuel w) = 1 → evalWord R w = 1
  | 0, _, h => h
  | fuel + 1, w, h => by
    cases w with
    | nil => exact evalWord2_nil R
    | cons x rest =>
      dsimp only [cyclicReduceAux2] at h
      cases hrev : rest.reverse with
      | nil =>
        rw [hrev] at h; exact h
      | cons y midRev =>
        rw [hrev] at h
        dsimp only at h
        split_ifs at h with hcan
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcan
          have hy : y = (x.1, !x.2) := Prod.ext hcan.1.symm (by rw [hcan.2, Bool.not_not])
          subst hy
          have hmid1 : evalWord R midRev.reverse = 1 :=
            evalWord2_cyclicReduceAux2_eq_one R fuel midRev.reverse h
          have hrest : rest = midRev.reverse ++ [(x.1, !x.2)] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hcat : x :: rest = [x] ++ midRev.reverse ++ [(x.1, !x.2)] := by
            rw [hrest]; simp
          rw [hcat, evalWord2_append, evalWord2_append, hmid1, mul_one, ← evalWord2_append]
          change evalWord R [x, (x.1, !x.2)] = 1
          rw [evalWord, freeGroup_mk_cancel, map_one]
        · exact h

private lemma evalWord2_of_cyclicReduce2_eq_one (R : List (Word 2)) (w : Word 2)
    (h : evalWord R (cyclicReduce2 w) = 1) : evalWord R w = 1 := by
  have hfr := evalWord2_cyclicReduceAux2_eq_one R (freeReduce2 w).length (freeReduce2 w) h
  rwa [evalWord2_freeReduce2] at hfr

private lemma evalWord2_applyStep2 (R : List (Word 2)) (cur next : Word 2) (st : RewriteStep2)
    (h : applyStep2 R cur st = some next) :
    evalWord R next = evalWord R cur := by
  unfold applyStep2 at h
  cases hr : R[st.relIdx]? with
  | none => simp [hr] at h
  | some r =>
    rw [hr] at h
    dsimp only at h
    by_cases hpos : st.pos ≤ cur.length
    · simp only [hpos, ↓reduceIte] at h
      have hnext : next = freeReduce2
          (cur.take st.pos ++ rotateWord2 (if st.inv then wordInv2 r else r) st.rot ++
            cur.drop st.pos) := Option.some.inj h.symm
      have hr1 : evalWord R r = 1 := evalWord2_rel_mem (List.mem_of_getElem? hr)
      have hr_inv : evalWord R (if st.inv then wordInv2 r else r) = 1 := by
        cases st.inv
        · exact hr1
        · simp [evalWord2_wordInv2, hr1]
      have hrot : evalWord R (rotateWord2 (if st.inv then wordInv2 r else r) st.rot) = 1 :=
        (evalWord2_rotateWord2_eq_one_iff R _ st.rot).mpr hr_inv
      rw [hnext, evalWord2_freeReduce2, evalWord2_append, evalWord2_append, hrot, mul_one,
        ← evalWord2_append, List.take_append_drop]
    · simp only [hpos, ↓reduceIte, reduceCtorEq] at h

private lemma evalWord2_foldlM_applyStep2 (R : List (Word 2)) (sc : List RewriteStep2) :
    ∀ cur next : Word 2, sc.foldlM (applyStep2 R) cur = some next →
      evalWord R next = evalWord R cur := by
  induction sc with
  | nil =>
    intro cur next h
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    rw [h]
  | cons st rest ih =>
    intro cur next h
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, hmid, hrest⟩ := h
    rw [ih mid next hrest, evalWord2_applyStep2 R cur mid st hmid]

/-- Soundness of relator-rewriting scripts in `PresGroup R`. -/
theorem checkTrivial2_sound (R : List (Word 2)) (w : Word 2) (sc : List RewriteStep2)
    (h : checkTrivial2 R w sc = true) :
    evalWord R w = 1 := by
  unfold checkTrivial2 at h
  cases hf : sc.foldlM (applyStep2 R) (freeReduce2 w) with
  | none => simp [hf] at h
  | some res =>
    rw [hf] at h
    cases res with
    | nil =>
      have heq := evalWord2_foldlM_applyStep2 R sc (freeReduce2 w) [] hf
      rw [evalWord2_nil, evalWord2_freeReduce2] at heq
      exact heq.symm
    | cons _ _ => simp at h

/-! ### Modular matrix distinctness soundness -/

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

private lemma matToZMod_inv {m : ℕ} (hm : 0 < m) (M : Mat2Mod) (hdet : isDetOne m M = true) :
    matToZMod m (matInvMod m M) * matToZMod m M = 1 := by
  have hd := matToZMod_det_of_isDetOne hdet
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

private def isReduced (m : ℕ) (M : Mat2Mod) : Prop :=
  M.m00 < m ∧ M.m01 < m ∧ M.m10 < m ∧ M.m11 < m

private lemma matMulMod_reduced {m : ℕ} (hm : 0 < m) (M N : Mat2Mod) :
    isReduced m (matMulMod m M N) :=
  ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

private lemma idMat_reduced {m : ℕ} (hm : 0 < m) : isReduced m (idMat m) :=
  ⟨Nat.mod_lt _ hm, hm, hm, Nat.mod_lt _ hm⟩

private lemma evalMat2_reduced (rep : SL2ModRep2) (hm : 0 < rep.modulus) (w : Word 2) :
    isReduced rep.modulus (evalMat2 rep w) := by
  unfold evalMat2
  suffices h : ∀ (l : Word 2) (acc : Mat2Mod), isReduced rep.modulus acc →
      isReduced rep.modulus (l.foldl (fun acc x ↦
        let g := if x.1.1 == 0 then rep.g0 else rep.g1
        matMulMod rep.modulus acc (if x.2 then g else matInvMod rep.modulus g)) acc) from
    h w (idMat rep.modulus) (idMat_reduced hm)
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons x rest ih =>
    intro acc _
    exact ih _ (matMulMod_reduced hm _ _)

private lemma matToZMod_inj_of_reduced {m : ℕ} {M N : Mat2Mod}
    (hM : isReduced m M) (hN : isReduced m N)
    (heq : matToZMod m M = matToZMod m N) : M = N := by
  have hm_ne : NeZero m := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hM.1)⟩
  have h00 : (M.m00 : ZMod m) = (N.m00 : ZMod m) := congrArg (fun X ↦ X 0 0) heq
  have h01 : (M.m01 : ZMod m) = (N.m01 : ZMod m) := congrArg (fun X ↦ X 0 1) heq
  have h10 : (M.m10 : ZMod m) = (N.m10 : ZMod m) := congrArg (fun X ↦ X 1 0) heq
  have h11 : (M.m11 : ZMod m) = (N.m11 : ZMod m) := congrArg (fun X ↦ X 1 1) heq
  have inj : ∀ {x y : ℕ}, x < m → y < m → (x : ZMod m) = (y : ZMod m) → x = y := by
    intro x y hx hy h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
  cases M; cases N
  congr 1
  · exact inj hM.1 hN.1 h00
  · exact inj hM.2.1 hN.2.1 h01
  · exact inj hM.2.2.1 hN.2.2.1 h10
  · exact inj hM.2.2.2 hN.2.2.2 h11

private lemma matLt_irrefl (M : Mat2Mod) : matLt M M = false := by
  simp [matLt]

private lemma matLt_trans {A B C : Mat2Mod} (h1 : matLt A B = true) (h2 : matLt B C = true) :
    matLt A C = true := by
  unfold matLt at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> simp_all <;> omega

private lemma isStrictlySortedList_pairwise :
    ∀ l : List Mat2Mod, isStrictlySortedList l = true → l.Pairwise (fun x y ↦ matLt x y = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [isStrictlySortedList, Bool.and_eq_true] at h
    have ih := isStrictlySortedList_pairwise (y :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact matLt_trans h.1 (List.rel_of_pairwise_cons ih hz')

/-- Every verified `SL2ModRep2` induces a homomorphism `PresGroup R →* SL₂(ℤ/mℤ)` agreeing with
`evalMat2`. -/
theorem checkRep2_hom (R : List (Word 2)) (rep : SL2ModRep2) (h : checkRep2 R rep = true) :
    ∃ φ : PresGroup R →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus),
      ∀ w : Word 2, (φ (evalWord R w)).1 = matToZMod rep.modulus (evalMat2 rep w) := by
  simp only [checkRep2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hm2, hdetA⟩, hdetB⟩, hrels⟩
  let gA : Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus) :=
    ⟨matToZMod rep.modulus rep.g0, matToZMod_det_of_isDetOne hdetA⟩
  let gB : Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus) :=
    ⟨matToZMod rep.modulus rep.g1, matToZMod_det_of_isDetOne hdetB⟩
  let genFn : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus)
    | 0 => gA
    | 1 => gB
  have hinv_coe : ∀ i : Fin 2, ((genFn i)⁻¹).1 =
      matToZMod rep.modulus (matInvMod rep.modulus (if i.1 == 0 then rep.g0 else rep.g1)) := by
    intro i
    have hmul : matToZMod rep.modulus (matInvMod rep.modulus
        (if i.1 == 0 then rep.g0 else rep.g1)) * (genFn i).1 = 1 := by
      fin_cases i
      · exact matToZMod_inv (by omega) rep.g0 hdetA
      · exact matToZMod_inv (by omega) rep.g1 hdetB
    have hright : (genFn i).1 * ((genFn i)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (genFn i))
    calc ((genFn i)⁻¹).1
        = (matToZMod rep.modulus (matInvMod rep.modulus
            (if i.1 == 0 then rep.g0 else rep.g1)) * (genFn i).1) * ((genFn i)⁻¹).1 := by
          rw [hmul, Matrix.one_mul]
      _ = matToZMod rep.modulus (matInvMod rep.modulus
            (if i.1 == 0 then rep.g0 else rep.g1)) * ((genFn i).1 * ((genFn i)⁻¹).1) := by
          rw [Matrix.mul_assoc]
      _ = _ := by rw [hright, Matrix.mul_one]
  have hlift : ∀ (w : Word 2) (acc : Mat2Mod),
      matToZMod rep.modulus acc * (FreeGroup.lift genFn (FreeGroup.mk w)).1 =
      matToZMod rep.modulus (w.foldl (fun acc l ↦
        let g := if l.1.1 == 0 then rep.g0 else rep.g1
        matMulMod rep.modulus acc (if l.2 then g else matInvMod rep.modulus g)) acc) := by
    intro w
    induction w with
    | nil => intro acc; simp [freeGroup_mk_nil]
    | cons l rest ih =>
      intro acc
      rw [freeGroup_mk_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc,
        List.foldl_cons, ← ih]
      congr 1
      rw [matToZMod_mul]
      congr 1
      rcases l with ⟨i, b⟩
      cases b
      · have hof : FreeGroup.lift genFn (FreeGroup.of i) = genFn i := by simp
        simp only [freeGroup_mk_singleton, Bool.false_eq_true, ↓reduceIte, map_inv, hof]
        exact hinv_coe i
      · have hof : FreeGroup.lift genFn (FreeGroup.of i) = genFn i := by simp
        simp only [freeGroup_mk_singleton, ↓reduceIte, hof]
        fin_cases i <;> rfl
  have hlift_word : ∀ w : Word 2,
      (FreeGroup.lift genFn (FreeGroup.mk w)).1 = matToZMod rep.modulus (evalMat2 rep w) := by
    intro w
    have h1 := hlift w (idMat rep.modulus)
    rw [matToZMod_idMat, Matrix.one_mul] at h1
    exact h1
  have hkill : ∀ g ∈ relSet R, FreeGroup.lift genFn g = 1 := by
    rintro g ⟨r, hr, rfl⟩
    apply Subtype.ext
    rw [hlift_word r, hrels r hr, matToZMod_idMat]; rfl
  refine ⟨PresentedGroup.toGroup hkill, fun w ↦ hlift_word w⟩

/-- **General Homomorphic Witness-Table Soundness**: if `ψ : PresGroup R →* H` and
`φ : H →* SL₂(ℤ/mℤ)` factors `evalMat2 rep` on `Word 2`, then any verified witness table refutes
`UniqueProds H`. -/
theorem not_uniqueProds_of_hom {R : List (Word 2)} {H : Type*} [Group H]
    (rep : SL2ModRep2) (A B : List (Word 2))
    (idDict : List (Word 2 × List RewriteStep2)) (partners : List (List PartnerEntry2))
    (ψ : PresGroup R →* H)
    (φ : H →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus))
    (hfactor : ∀ w : Word 2,
      (φ (ψ (evalWord R w))).1 = matToZMod rep.modulus (evalMat2 rep w))
    (hcore : checkWitnessCore2 R rep A B idDict = true)
    (hlen : partners.length = A.length)
    (hrows : checkWitnessRows2 A B idDict 0 A partners = true) :
    ¬ UniqueProds H := by
  classical
  simp only [checkWitnessCore2, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hcore
  rcases hcore with ⟨⟨⟨⟨⟨hrep, hAne⟩, hBne⟩, hsortA⟩, hsortB⟩, hdict⟩
  have hm_pos : 0 < rep.modulus := by
    simp only [checkRep2, Bool.and_eq_true, decide_eq_true_eq] at hrep
    omega
  have hnodup_of : ∀ ws : List (Word 2), isStrictlySortedMat2 rep ws = true →
      (ws.map (fun w ↦ ψ (evalWord R w))).Nodup := by
    intro ws hsort
    have hpw := List.pairwise_map.mp (isStrictlySortedList_pairwise _ hsort)
    refine List.pairwise_map.mpr (hpw.imp fun {w₁ w₂} hlt heq ↦ ?_)
    have hz : matToZMod rep.modulus (evalMat2 rep w₁) =
        matToZMod rep.modulus (evalMat2 rep w₂) := by
      rw [← hfactor w₁, ← hfactor w₂, heq]
    have hmat := matToZMod_inj_of_reduced
      (evalMat2_reduced rep hm_pos w₁) (evalMat2_reduced rep hm_pos w₂) hz
    rw [hmat, matLt_irrefl] at hlt
    exact Bool.false_ne_true hlt
  have hNodupA := hnodup_of A hsortA
  have hNodupB := hnodup_of B hsortB
  let ev : Word 2 → H := fun w ↦ ψ (evalWord R w)
  let Af : Finset H := (A.map ev).toFinset
  let Bf : Finset H := (B.map ev).toFinset
  have hAf_ne : Af.Nonempty := by
    cases hA : A with
    | nil => exact (hAne hA).elim
    | cons a0 _ => exact ⟨ev a0, List.mem_toFinset.mpr (by simp [hA])⟩
  have hBf_ne : Bf.Nonempty := by
    cases hB : B with
    | nil => exact (hBne hB).elim
    | cons b0 _ => exact ⟨ev b0, List.mem_toFinset.mpr (by simp [hB])⟩
  intro hUP
  obtain ⟨x, hx, y, hy, hunique⟩ := hUP.uniqueMul_of_nonempty hAf_ne hBf_ne
  obtain ⟨ai, hai_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨bj, hbj_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hai_mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbj_mem
  unfold checkWitnessRows2 at hrows
  have hrows' := List.all_eq_true.mp hrows
  have hi_zip : i < ((A.zipIdx 0).zip partners).length := by
    rw [List.length_zip, List.length_zipIdx, hlen, min_self]; exact hi
  have hrow_mem : ((A[i], i), partners[i]'(hlen.symm ▸ hi)) ∈ (A.zipIdx 0).zip partners := by
    have hm := List.getElem_mem hi_zip
    simpa [List.getElem_zip, List.getElem_zipIdx] using hm
  have hrow := hrows' _ hrow_mem
  unfold checkWitnessRow2 at hrow
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
  rcases hrow with ⟨hrlen, hcells⟩
  have hj_zip : j < (B.zipIdx.zip (partners[i]'(hlen.symm ▸ hi))).length := by
    rw [List.length_zip, List.length_zipIdx, hrlen, min_self]; exact hj
  let pe : PartnerEntry2 := (partners[i]'(hlen.symm ▸ hi))[j]'(hrlen.symm ▸ hj)
  have hcell_mem : ((B[j], j), pe) ∈ B.zipIdx.zip (partners[i]'(hlen.symm ▸ hi)) := by
    have hm := List.getElem_mem hj_zip
    simpa [List.getElem_zip, List.getElem_zipIdx, pe] using hm
  have hcell := hcells _ hcell_mem
  unfold checkPartnerCell2 at hcell
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcell
  rcases hcell with ⟨hne_idx, hmatch⟩
  cases hA' : A[pe.row]? with
  | none => simp [hA'] at hmatch
  | some ai' =>
    cases hB' : B[pe.col]? with
    | none => simp [hA', hB'] at hmatch
    | some bj' =>
      cases hD : idDict[pe.dictIdx]? with
      | none => simp [hA', hB', hD] at hmatch
      | some dentry =>
        rcases dentry with ⟨dw, sc⟩
        simp only [hA', hB', hD, beq_iff_eq] at hmatch
        have hdw1 : evalWord R dw = 1 :=
          checkTrivial2_sound R dw sc (hdict (dw, sc) (List.mem_of_getElem? hD))
        have hdw_inv : evalWord R (if pe.inv then wordInv2 dw else dw) = 1 := by
          cases pe.inv
          · exact hdw1
          · simp [evalWord2_wordInv2, hdw1]
        have htarget :
            evalWord R (rotateWord2 (if pe.inv then wordInv2 dw else dw) pe.rot) = 1 :=
          (evalWord2_rotateWord2_eq_one_iff R _ pe.rot).mpr hdw_inv
        have hcw1 : evalWord R (A[i] ++ B[j] ++ wordInv2 bj' ++ wordInv2 ai') = 1 :=
          evalWord2_of_cyclicReduce2_eq_one R _ (hmatch.symm ▸ htarget)
        have hprod_pres :
            evalWord R ai' * evalWord R bj' = evalWord R A[i] * evalWord R B[j] := by
          simp only [evalWord2_append, evalWord2_wordInv2] at hcw1
          have h1 : evalWord R A[i] * evalWord R B[j] * (evalWord R bj')⁻¹ = evalWord R ai' :=
            eq_of_mul_inv_eq_one hcw1
          have h2 : evalWord R A[i] * evalWord R B[j] = evalWord R ai' * evalWord R bj' := by
            rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
          exact h2.symm
        have hprod : ev ai' * ev bj' = ev A[i] * ev B[j] := by
          dsimp only [ev]; rw [← map_mul, ← map_mul, hprod_pres]
        have hai'_mem : ev ai' ∈ Af :=
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_getElem? hA'))
        have hbj'_mem : ev bj' ∈ Bf :=
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_getElem? hB'))
        obtain ⟨heqA, heqB⟩ := hunique hai'_mem hbj'_mem hprod
        have hrow_lt : pe.row < A.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hA'; simp at hA'
        have hcol_lt : pe.col < B.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hB'; simp at hB'
        have hai'_eq : ai' = A[pe.row] :=
          Option.some.inj (hA'.symm.trans (List.getElem?_eq_getElem hrow_lt))
        have hbj'_eq : bj' = B[pe.col] :=
          Option.some.inj (hB'.symm.trans (List.getElem?_eq_getElem hcol_lt))
        rw [hai'_eq] at heqA
        rw [hbj'_eq] at heqB
        have hrow_eq : pe.row = i :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNodupA)
            (a₁ := ⟨pe.row, by simpa using hrow_lt⟩) (a₂ := ⟨i, by simpa using hi⟩)
            (by simpa [ev] using heqA))
        have hcol_eq : pe.col = j :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNodupB)
            (a₁ := ⟨pe.col, by simpa using hcol_lt⟩) (a₂ := ⟨j, by simpa using hj⟩)
            (by simpa [ev] using heqB))
        rcases hne_idx with hne | hne
        · exact hne hrow_eq
        · exact hne hcol_eq

/-- Soundness on the presented group `PresGroup R` itself. -/
theorem not_uniqueProds_of_cert {R : List (Word 2)}
    (rep : SL2ModRep2) (A B : List (Word 2))
    (idDict : List (Word 2 × List RewriteStep2)) (partners : List (List PartnerEntry2))
    (hcore : checkWitnessCore2 R rep A B idDict = true)
    (hlen : partners.length = A.length)
    (hrows : checkWitnessRows2 A B idDict 0 A partners = true) :
    ¬ UniqueProds (PresGroup R) := by
  have hrep : checkRep2 R rep = true := by
    simp only [checkWitnessCore2, Bool.and_eq_true] at hcore
    exact hcore.1.1.1.1.1
  obtain ⟨φ, hφ⟩ := checkRep2_hom R rep hrep
  exact not_uniqueProds_of_hom rep A B idDict partners (MonoidHom.id _) φ hφ hcore hlen hrows

end IUPLaw.WitnessChecker

namespace IUPLaw.Data.M275


open Classify IUPLaw IUPLaw.WitnessChecker

/-- Modular `SL₂(ℤ/500000041ℤ)` distinctness representation for ID 275 `m159(2, 3)`. -/
def rep : SL2ModRep2 :=
  ⟨500000041, ⟨0, 500000040, 1, 101638501⟩,
    ⟨0, 294967312, 410273849, 101638501⟩⟩

private def supportA : List (Word 2) := [
  [A, A, B, A, A, A, B, A], [B, B, a, b, a], [B, B, a], [B, B, B, a, b, a], [B, B],
  [B, A, B, A], [b, A, A, B, A, A, A, B, A], [B, a, b, a, a, a, b, a], [B, B, B, A, B, A],
  [B], [B, B, B, A, B, A, A, A, B, A], [B, B, B, A, A, B, A], [B, B, A, A, A, B, A],
  [B, B, B, A], [a, b, b, b, a, a], [B, B, A, B, A], [B, A, A, B, A], [B, a],
  [B, B, a, a, a, b, a], [B, B, a, a, b, a], [B, B, a, b, a, a, a, b, a],
  [B, B, B, a, a, b, a], [B, B, A, B, A, A, A, B, A], [B, B, A, A, B, A, A, A, B, A],
  [B, A, A, B, A, A, A, B, A], [B, B, B, A, A, B, A, A, A, B, A], [B, B, B], [B, a, a, b, a],
  [B, a, b, a], [B, A, B, A, A, A, B, A], [B, B, B, a, b, a, a, a, b, a], [B, B, A, A, B, A],
  [B, B, A], [B, a, a, a, b, a]
]

private def supportBPart0 : List (Word 2) := [
  [a, B, a], [a], [a, B, B, a], [A, b, b, a, b, A, A], [A, B, A, A, A, B, A, A, A, A],
  [A, b, A], [a, b, a, a, a, b, a, a], [A, A], [a, b, a, a, a, b, a, a, B, A], [a, B, B, A],
  [A, b, b, a], [a, b, a, a, a, b, a, a, B, a], [A, b, b, a, b, A], [A, b, a],
  [a, b, a, a, a, b, a, a, a], [A, b, A, A], [a, B, a, a], [a, B, B], [a, B, A], [A],
  [A, B, A, A, A, B, A, A, A, B, a, a], [A, B, A, A, A, B, A, A],
  [a, b, a, a, a, b, a, a, B, a, a], [a, B, A, A], [A, b, a, a],
  [a, b, a, a, a, b, a, a, a, a], [a, b, a, a, a, b, a, a, B], [A, b, b, a, a],
  [A, B, A, A, A, B, A], [A, b, b, a, b], [a, B, B, A, B], [A, B, A, A, A, B, A, A, A, B, A],
  [a, b, a, a, a, b, a, a, a, b, a, a], [a, b, a, a, a, b, a, a, a, b, A, A],
  [A, b, b, a, b, a], [A, B, A, A, A, B, A, A, A, B], [a, b, a, a, a, b, a, a, a, b],
  [a, b, a, a, a, b, a], [a, B, B, A, A], [a, b, a, a, a, b, a, a, a, b, A],
  [A, B, A, A, A, B, A, A, A, B, A, A], [a, B, B, A, B, a], [A, b, b, a, b, a, a],
  [a, B, B, A, B, a, a], [A, B, A, A, A, B, A, A, A, B, a], [A, B, A, A, A, B, A, A, A],
  [a, B, B, A, B, A, A], [a, a, a], [A, A, A], [a, B]
]
private def supportBPart1 : List (Word 2) := [
  [A, b], [A, b, b, A], [a, B, B, A, B, A], [A, b, b], [a, b, a, a, a, b, a, a, a, b, a],
  [a, b, a, a, a, b, a, a, B, A, A], [a, a]
]
private def supportB : List (Word 2) := supportBPart0 ++ supportBPart1

private def idDict : List (Word 2 × List RewriteStep2) := [
  ([], []),
  ([A, A, A, B, A, A, A, B, B, B, A, B, B, B], [rf 0 0 3]),
  ([A, A, A, B, A, A, b, b, b, a, a, a, b, a, a, B, B, B], [ri 6 0 7, rf 0 0 3]),
  ([A, A, A, B, A, A, b, b, a, b, b, b, a, b, b, A, A, B], [ri 6 0 10, rf 0 1 13]),
  ([A, A, A, B, A, A, B, A, A, A, B, A, A, b, b, A, A, B], [rf 0 1 13]),
  ([A, A, A, B, A, A, b, b, A, A, b, b, a, b, b, b, a, B], [rf 0 1 6, ri 1 0 3]),
  ([A, A, A, B, B, B, A, B, B, a, a, a, b, b, b, a, b, b], [rf 0 0 13, ri 0 0 5])
]

private def r0 : List PartnerEntry2 := [
  p 14 13 1 1, p 14 53 1 1, q 2 28 2 3, p 15 23 3 15, p 2 48 4 15, p 15 52 3 15, z 2 53,
  p 15 39 4 15, z 2 5, p 14 7 1 1, p 15 17 3 15, z 2 13, p 15 18 3 15, p 15 41 3 15, z 2 10,
  p 15 46 3 15, p 14 24 1 1, p 14 19 1 1, p 14 5 1 1, p 15 36 4 15, p 15 47 4 15, p 2 19 4 15,
  z 2 24, p 14 15 1 1, p 15 43 3 15, z 2 27, z 2 50, p 15 2 3 15, p 4 1 4 15, p 15 49 3 15,
  q 2 35 2 3, p 19 28 4 15, z 2 42, z 2 3, p 15 0 3 15, p 15 1 4 15, z 2 29, z 2 51,
  p 14 48 1 1, z 2 12, p 15 19 4 15, q 2 44 2 3, p 15 16 3 15, q 2 20 2 3, p 15 56 4 15,
  p 2 7 4 15, q 2 40 2 3, p 14 27 1 1, p 15 33 4 15, p 14 50 1 1, p 15 30 3 15, p 15 38 3 15,
  q 2 31 2 3, p 15 9 3 15, z 2 34, z 2 15, p 14 10 1 1
]
private def r1 : List PartnerEntry2 := [
  z 31 11, z 23 32, q 31 28 4 17, q 23 23 1 13, z 31 48, q 23 52 1 13, q 31 53 4 10, z 23 39,
  q 31 5 4 10, q 31 45 4 17, q 23 17 1 13, q 31 13 4 10, q 23 18 1 13, q 23 41 1 13,
  q 31 10 4 10, q 23 46 1 13, z 31 22, q 31 21 4 17, z 31 8, z 23 36, z 23 47, z 20 40,
  q 31 24 4 10, z 31 55, q 23 43 1 13, q 31 27 4 10, q 31 50 4 10, q 23 2 1 13, z 20 31,
  q 23 49 1 13, q 31 35 4 17, z 32 28, q 31 42 4 10, q 31 3 4 10, q 23 0 1 13, z 23 1,
  q 31 29 4 10, q 31 51 4 10, q 31 4 4 17, q 31 12 4 10, z 23 19, q 31 44 4 17, q 23 16 1 13,
  q 31 20 4 17, z 23 56, z 31 7, q 31 40 4 17, z 31 25, z 23 33, z 31 26, q 23 30 1 13,
  q 23 38 1 13, q 31 31 4 17, q 23 9 1 13, q 31 34 4 10, q 31 15 4 10, z 31 14
]
private def r2 : List PartnerEntry2 := [
  p 14 11 1 11, z 4 56, q 14 28 5 6, z 0 33, p 14 48 1 11, z 0 8, z 15 32, z 4 19, q 0 18 4 3,
  q 14 45 5 6, z 0 14, q 0 0 4 3, z 0 39, z 0 11, q 0 56 4 3, z 0 55, p 14 22 1 11,
  q 14 21 5 6, p 14 8 1 11, z 20 28, p 0 43 2 15, z 18 40, q 0 16 4 3, p 14 55 1 11, z 0 22,
  q 0 47 4 3, q 0 49 4 3, z 0 25, z 18 31, z 0 36, q 14 35 5 6, p 0 52 2 15, q 14 42 3 10,
  q 14 3 3 10, z 0 54, p 0 30 2 15, q 14 29 3 10, z 15 54, q 14 4 5 6, q 14 12 3 10,
  p 0 46 2 15, q 14 44 5 6, z 0 32, q 14 20 5 6, p 0 41 2 15, p 14 7 1 11, q 14 40 5 6,
  p 14 25 1 11, z 4 7, p 14 26 1 11, z 0 26, z 0 37, q 14 31 5 6, z 0 6, q 14 34 3 10,
  q 0 23 4 3, z 4 47
]
private def r3 : List PartnerEntry2 := [
  z 11 11, z 11 6, q 11 28 4 17, q 25 23 1 13, z 11 48, q 25 52 1 13, q 11 53 4 10, z 25 39,
  q 11 5 4 10, q 11 45 4 17, q 25 17 1 13, q 11 13 4 10, q 25 18 1 13, q 25 41 1 13,
  q 11 10 4 10, q 25 46 1 13, z 11 22, q 11 21 4 17, z 11 8, z 25 36, z 25 47, z 11 19,
  q 11 24 4 10, z 11 55, q 25 43 1 13, q 11 27 4 10, q 11 50 4 10, q 25 2 1 13, z 30 31,
  q 25 49 1 13, q 11 35 4 17, z 13 28, q 11 42 4 10, q 11 3 4 10, q 25 0 1 13, z 25 1,
  q 11 29 4 10, q 11 51 4 10, q 11 4 4 17, q 11 12 4 10, z 13 21, q 11 44 4 17, q 25 16 1 13,
  q 11 20 4 17, z 25 56, z 11 7, q 11 40 4 17, z 11 25, z 25 33, z 11 26, q 25 30 1 13,
  q 25 38 1 13, q 11 31 4 17, q 25 9 1 13, q 11 34 4 10, q 11 15 4 10, z 11 14
]
private def r4 : List PartnerEntry2 := [
  z 22 11, z 22 6, q 22 28 4 2, p 20 33 4 12, z 22 48, p 20 8 4 12, z 20 1, z 2 48, z 20 18,
  q 22 45 4 2, p 20 14 4 12, z 20 0, p 20 39 4 12, p 20 11 4 12, z 20 56, p 20 55 4 12,
  z 22 22, q 22 21 4 2, z 22 8, z 2 7, p 20 43 4 5, z 19 40, z 20 16, z 22 55, p 20 22 4 12,
  z 20 47, z 20 49, p 20 25 4 12, z 19 31, p 20 36 4 12, q 22 35 4 2, p 20 52 4 5,
  q 22 42 4 13, q 22 3 4 13, p 20 54 4 12, p 20 30 4 5, q 22 29 4 13, z 31 54, q 22 4 4 2,
  q 22 12 4 13, p 20 46 4 5, q 22 44 4 2, p 20 32 4 12, q 22 20 4 2, p 20 41 4 5, z 22 7,
  q 22 40 4 2, z 2 56, z 20 4, z 22 26, p 20 26 4 12, p 20 37 4 12, q 22 31 4 2, p 20 6 4 12,
  q 22 34 4 13, z 20 23, z 2 1
]
private def r5 : List PartnerEntry2 := [
  q 6 34 3 4, q 6 35 4 4, q 6 27 3 4, p 27 33 4 9, p 27 38 4 2, p 27 8 4 9, z 27 1, z 27 45,
  z 27 18, q 6 53 3 4, p 27 14 4 9, z 27 0, p 27 39 4 9, p 27 11 4 9, z 27 56, p 27 55 4 9,
  q 6 42 3 4, q 6 10 3 4, q 6 12 3 4, z 27 21, p 27 43 4 2, p 27 17 4 2, z 27 16, q 6 3 3 4,
  p 27 22 4 9, z 27 47, z 27 49, p 27 25 4 9, p 27 2 4 2, p 27 36 4 9, q 6 50 3 4,
  p 27 52 4 2, z 17 6, q 6 48 4 4, p 27 54 4 9, p 27 30 4 2, q 6 19 4 4, z 29 54, q 6 51 3 4,
  q 6 7 4 4, p 27 46 4 2, q 6 13 3 4, p 27 32 4 9, q 6 24 3 4, p 27 41 4 2, p 27 9 4 2,
  q 6 15 3 4, q 6 20 4 4, z 27 4, q 6 29 3 4, p 27 26 4 9, p 27 37 4 9, q 6 5 3 4, p 27 6 4 9,
  z 17 37, z 27 23, q 6 44 4 4
]
private def r6 : List PartnerEntry2 := [
  q 12 13 2 2, p 5 32 4 14, q 17 28 2 2, p 5 23 3 14, p 0 55 4 14, p 5 52 3 14, z 17 53,
  p 5 39 4 14, z 0 37, q 12 7 2 2, p 5 17 3 14, z 0 14, p 5 18 3 14, p 5 41 3 14, z 17 10,
  p 5 46 3 14, q 12 24 2 2, q 12 19 2 2, q 12 5 2 2, p 5 36 4 14, p 5 47 4 14, p 0 26 4 14,
  z 0 25, q 12 15 2 2, p 5 43 3 14, z 17 27, z 0 6, p 5 2 3 14, p 0 11 4 14, p 5 49 3 14,
  q 17 35 2 2, p 27 28 4 14, z 17 42, z 17 3, p 5 0 3 14, p 5 1 4 14, z 17 29, z 17 51,
  q 12 48 2 2, z 17 12, p 5 19 4 14, q 17 44 2 2, p 5 16 3 14, q 17 20 2 2, p 5 56 4 14,
  p 0 8 4 14, q 17 40 2 2, q 12 27 2 2, p 5 33 4 14, q 12 50 2 2, p 5 30 3 14, p 5 38 3 14,
  q 17 31 2 2, p 5 9 3 14, z 17 34, z 17 15, q 12 10 2 2
]
private def r7 : List PartnerEntry2 := [
  z 9 11, z 9 6, q 9 28 4 13, q 16 23 1 9, z 9 48, q 16 52 1 9, q 9 53 4 6, z 16 39,
  q 9 5 4 6, q 9 45 4 13, q 16 17 1 9, q 9 13 4 6, q 16 18 1 9, q 16 41 1 9, q 9 10 4 6,
  q 16 46 1 9, z 9 22, q 9 21 4 13, z 9 8, z 16 36, z 16 47, z 0 8, q 9 24 4 6, z 9 55,
  q 16 43 1 9, q 9 27 4 6, q 9 50 4 6, q 16 2 1 9, z 0 26, q 16 49 1 9, q 9 35 4 13, z 28 28,
  q 9 42 4 6, q 9 3 4 6, q 16 0 1 9, z 16 1, q 9 29 4 6, q 9 51 4 6, q 9 4 4 13, q 9 12 4 6,
  z 16 19, q 9 44 4 13, q 16 16 1 9, q 9 20 4 13, z 16 56, z 0 55, q 9 40 4 13, z 9 25,
  z 16 33, z 9 26, q 16 30 1 9, q 16 38 1 9, q 9 31 4 13, q 16 9 1 9, q 9 34 4 6, q 9 15 4 6,
  z 9 14
]
private def r8 : List PartnerEntry2 := [
  q 24 34 3 3, q 24 35 4 3, q 24 27 3 3, p 21 33 4 9, p 21 38 4 2, p 21 8 4 9, z 10 32,
  z 21 45, z 21 18, q 24 53 3 3, p 21 14 4 9, z 21 0, p 21 39 4 9, p 21 11 4 9, z 21 56,
  p 21 55 4 9, q 24 42 3 3, q 24 10 3 3, q 24 12 3 3, z 21 21, p 21 43 4 2, p 21 17 4 2,
  z 21 16, q 24 3 3 3, p 21 22 4 9, z 21 47, z 21 49, p 21 25 4 9, p 21 2 4 2, p 21 36 4 9,
  q 24 50 3 3, p 21 52 4 2, q 24 1 4 3, q 24 48 4 3, p 21 54 4 9, p 21 30 4 2, q 24 19 4 3,
  z 10 54, q 24 51 3 3, q 24 7 4 3, p 21 46 4 2, q 24 13 3 3, p 21 32 4 9, q 24 24 3 3,
  p 21 41 4 2, p 21 9 4 2, q 24 15 3 3, q 24 20 4 3, z 21 4, q 24 29 3 3, p 21 26 4 9,
  p 21 37 4 9, q 24 5 3 3, p 21 6 4 9, q 28 31 4 3, z 21 23, q 24 44 4 3
]
private def r9 : List PartnerEntry2 := [
  z 29 11, z 0 11, q 29 28 4 2, p 7 33 4 12, z 29 48, p 7 8 4 12, z 7 1, z 0 55, z 7 18,
  q 29 45 4 2, p 7 14 4 12, z 7 0, p 7 39 4 12, p 7 11 4 12, z 7 56, p 7 55 4 12, z 29 22,
  q 29 21 4 2, z 29 8, z 0 8, p 7 43 4 5, z 27 40, z 7 16, z 29 55, p 7 22 4 12, z 7 47,
  z 7 49, p 7 25 4 12, z 27 31, p 7 36 4 12, q 29 35 4 2, p 7 52 4 5, q 29 42 4 13,
  q 29 3 4 13, p 7 54 4 12, p 7 30 4 5, q 29 29 4 13, z 16 54, q 29 4 4 2, q 29 12 4 13,
  p 7 46 4 5, q 29 44 4 2, p 7 32 4 12, q 29 20 4 2, p 7 41 4 5, z 29 7, q 29 40 4 2, z 12 14,
  z 7 4, z 29 26, p 7 26 4 12, p 7 37 4 12, q 29 31 4 2, p 7 6 4 12, q 29 34 4 13, z 7 23,
  z 0 22
]
private def r10 : List PartnerEntry2 := [
  p 21 34 1 2, z 21 35, p 21 27 1 2, p 26 33 4 5, p 26 38 4 16, p 26 8 4 5, z 13 56, z 26 45,
  z 26 18, p 21 53 1 2, p 26 14 4 5, z 26 0, p 26 39 4 5, p 26 11 4 5, z 13 47, p 26 55 4 5,
  p 21 42 1 2, p 21 10 1 2, p 21 12 1 2, z 21 40, p 26 43 4 16, p 26 17 4 16, z 26 16,
  p 21 3 1 2, p 26 22 4 5, z 26 47, z 26 49, p 26 25 4 5, p 26 2 4 16, p 26 36 4 5,
  p 21 50 1 2, p 26 52 4 16, z 8 6, z 21 48, p 26 54 4 5, p 26 30 4 16, z 21 19, z 13 1,
  p 21 51 1 2, z 21 7, p 26 46 4 16, p 21 13 1 2, p 26 32 4 5, p 21 24 1 2, p 26 41 4 16,
  p 26 9 4 16, p 21 15 1 2, z 21 20, z 26 4, p 21 29 1 2, p 26 26 4 5, p 11 54 4 5,
  p 21 5 1 2, p 11 32 4 5, z 8 37, z 26 23, z 21 44
]
private def r11 : List PartnerEntry2 := [
  p 30 34 1 5, z 30 35, p 30 27 1 5, p 3 33 4 8, p 3 38 4 1, p 3 8 4 8, z 3 1, z 3 45, z 3 18,
  p 30 53 1 5, p 3 14 4 8, z 3 0, p 3 39 4 8, p 3 11 4 8, z 3 56, p 3 55 4 8, p 30 42 1 5,
  p 30 10 1 5, p 30 12 1 5, z 3 21, p 3 43 4 1, p 3 17 4 1, z 3 16, p 30 3 1 5, p 3 22 4 8,
  z 3 47, z 3 49, p 3 25 4 8, p 3 2 4 1, p 3 36 4 8, p 30 50 1 5, p 3 52 4 1, z 26 6, z 30 48,
  p 3 54 4 8, p 3 30 4 1, z 30 19, z 25 54, p 30 51 1 5, z 30 7, p 3 46 4 1, p 30 13 1 5,
  p 3 32 4 8, p 30 24 1 5, p 3 41 4 1, p 3 9 4 1, p 30 15 1 5, z 30 20, z 3 4, p 30 29 1 5,
  p 3 26 4 8, p 3 37 4 8, p 30 5 1 5, p 3 6 4 8, z 26 37, z 3 23, z 30 44
]
private def r12 : List PartnerEntry2 := [
  p 33 34 1 3, z 33 35, p 33 27 1 3, p 17 33 4 6, p 17 38 4 17, p 6 18 2 16, z 0 22, z 17 45,
  z 17 18, p 33 53 1 3, p 6 56 2 16, z 17 0, p 17 39 4 6, p 6 0 2 16, z 9 47, p 6 23 2 16,
  p 33 42 1 3, p 33 10 1 3, p 33 12 1 3, z 17 21, p 17 43 4 17, p 17 17 4 17, z 17 16,
  p 33 3 1 3, p 6 16 2 16, z 17 47, z 17 49, p 6 47 2 16, p 17 2 4 17, p 17 36 4 6,
  p 33 50 1 3, p 17 52 4 17, z 32 6, z 33 48, p 17 54 4 6, p 17 30 4 17, z 33 19, z 0 11,
  p 33 51 1 3, z 33 7, p 17 46 4 17, p 33 13 1 3, p 17 32 4 6, p 33 24 1 3, p 17 41 4 17,
  p 17 9 4 17, p 33 15 1 3, z 33 20, z 17 4, p 33 29 1 3, p 6 49 2 16, p 5 54 4 6, p 33 5 1 3,
  p 5 32 4 6, z 32 37, z 17 23, z 33 44
]
private def r13 : List PartnerEntry2 := [
  z 25 11, z 10 37, q 25 28 4 3, p 18 33 4 10, z 25 48, p 18 8 4 10, z 18 1, z 18 45, z 18 18,
  q 25 45 4 3, p 18 14 4 10, z 18 0, p 18 39 4 10, p 18 11 4 10, z 18 56, p 18 55 4 10,
  z 25 22, q 25 21 4 3, z 25 8, z 18 21, p 18 43 4 3, z 3 40, z 18 16, z 25 55, p 18 22 4 10,
  z 18 47, z 18 49, p 18 25 4 10, z 3 31, p 18 36 4 10, q 25 35 4 3, p 18 52 4 3,
  q 25 42 4 15, q 25 3 4 15, p 18 54 4 10, p 18 30 4 3, q 25 29 4 15, p 14 54 1 11,
  q 25 4 4 3, q 25 12 4 15, p 18 46 4 3, q 25 44 4 3, p 18 32 4 10, q 25 20 4 3, p 18 41 4 3,
  z 25 7, q 25 40 4 3, z 10 14, z 18 4, z 25 26, p 18 26 4 10, p 18 37 4 10, q 25 31 4 3,
  p 18 6 4 10, q 25 34 4 15, z 18 23, z 10 6
]
private def r14 : List PartnerEntry2 := [
  q 18 34 6 11, q 18 35 1 3, q 18 27 6 11, p 2 33 3 8, p 2 38 5 12, q 0 18 1 13, q 2 1 1 3,
  q 0 9 1 13, q 2 18 1 3, q 18 53 6 11, q 0 56 1 13, q 2 0 1 3, p 2 39 3 8, q 0 0 1 13,
  q 2 56 1 3, q 0 23 1 13, q 18 42 6 11, q 18 10 6 11, q 18 12 6 11, q 0 17 1 13, p 2 43 5 12,
  p 2 17 5 12, q 2 16 1 3, q 18 3 6 11, q 0 16 1 13, q 2 47 1 3, q 2 49 1 3, q 0 47 1 13,
  p 2 2 5 12, p 2 36 3 8, q 18 50 6 11, p 2 52 5 12, q 13 6 1 3, q 18 48 1 3, p 2 54 3 8,
  p 2 30 5 12, q 18 19 1 3, q 4 1 1 3, q 18 51 6 11, q 18 7 1 3, p 2 46 5 12, q 18 13 6 11,
  p 2 32 3 8, q 18 24 6 11, p 2 41 5 12, p 2 9 5 12, q 18 15 6 11, q 18 20 1 3, q 0 38 1 13,
  q 18 29 6 11, q 0 49 1 13, p 2 37 3 8, q 18 5 6 11, q 0 1 1 13, q 13 37 1 3, q 2 23 1 3,
  q 18 44 1 3
]
private def r15 : List PartnerEntry2 := [
  q 0 34 3 3, q 0 35 4 3, q 0 27 3 3, p 19 33 4 9, p 19 38 4 2, p 19 8 4 9, z 19 1, z 19 45,
  z 19 18, q 0 53 3 3, p 19 14 4 9, z 19 0, p 19 39 4 9, p 19 11 4 9, z 19 56, p 19 55 4 9,
  q 0 42 3 3, q 0 10 3 3, q 0 12 3 3, z 19 21, p 19 43 4 2, p 19 17 4 2, z 19 16, q 0 3 3 3,
  p 19 22 4 9, z 19 47, z 19 49, p 19 25 4 9, p 19 2 4 2, p 19 36 4 9, q 0 50 3 3,
  p 19 52 4 2, z 2 6, q 0 48 4 3, p 19 54 4 9, p 19 30 4 2, q 0 19 4 3, z 22 54, q 0 51 3 3,
  q 0 7 4 3, p 19 46 4 2, q 0 13 3 3, p 19 32 4 9, q 0 24 3 3, p 19 41 4 2, p 19 9 4 2,
  q 0 15 3 3, q 0 20 4 3, z 19 4, q 0 29 3 3, p 19 26 4 9, p 19 37 4 9, q 0 5 3 3, p 19 6 4 9,
  z 2 37, z 19 23, q 0 44 4 3
]
private def r16 : List PartnerEntry2 := [
  p 7 34 1 5, z 7 35, p 7 27 1 5, p 28 33 4 8, p 28 38 4 1, p 28 8 4 8, z 24 32, z 28 45,
  z 28 18, p 7 53 1 5, p 28 14 4 8, z 28 0, p 28 39 4 8, p 28 11 4 8, z 28 56, p 28 55 4 8,
  p 7 42 1 5, p 7 10 1 5, p 7 12 1 5, z 7 40, p 28 43 4 1, p 28 17 4 1, z 28 16, p 7 3 1 5,
  p 28 22 4 8, z 28 47, z 28 49, p 28 25 4 8, p 28 2 4 1, p 28 36 4 8, p 7 50 1 5,
  p 28 52 4 1, z 7 1, z 7 48, p 28 54 4 8, p 28 30 4 1, z 7 19, z 24 54, p 7 51 1 5, z 7 7,
  p 28 46 4 1, p 7 13 1 5, p 28 32 4 8, p 7 24 1 5, p 28 41 4 1, p 28 9 4 1, p 7 15 1 5,
  z 7 20, z 28 4, p 7 29 1 5, p 28 26 4 8, p 28 37 4 8, p 7 5 1 5, p 28 6 4 8, z 9 37,
  z 28 23, z 7 44
]
private def r17 : List PartnerEntry2 := [
  z 12 11, z 0 22, q 12 28 4 1, z 6 33, z 12 48, z 0 37, z 5 32, z 0 8, q 6 18 4 4,
  q 12 45 4 1, z 6 14, q 6 0 4 4, z 6 39, z 0 14, q 6 56 4 4, z 6 55, z 12 22, q 12 21 4 1,
  z 12 8, z 0 26, p 6 43 2 16, z 12 19, q 6 16 4 4, z 12 55, z 0 25, q 6 47 4 4, q 6 49 4 4,
  z 6 25, z 33 31, z 6 36, q 12 35 4 1, p 6 52 2 16, q 12 42 4 12, q 12 3 4 12, z 6 54,
  p 6 30 2 16, q 12 29 4 12, z 5 54, q 12 4 4 1, q 12 12 4 12, p 6 46 2 16, q 12 44 4 1,
  z 6 32, q 12 20 4 1, p 6 41 2 16, z 12 7, q 12 40 4 1, z 12 25, z 0 55, z 12 26, z 0 6,
  z 6 37, q 12 31 4 1, z 6 6, q 12 34 4 12, q 6 23 4 4, z 9 47
]
private def r18 : List PartnerEntry2 := [
  z 13 11, z 13 6, q 3 31 4 15, p 14 23 6 7, z 13 48, p 14 52 6 7, q 13 53 4 8, p 14 39 1 11,
  q 13 5 4 8, q 13 45 4 15, p 14 17 6 7, q 13 13 4 8, p 14 18 6 7, p 14 41 6 7, q 13 10 4 8,
  p 14 46 6 7, z 13 22, q 3 40 4 15, z 13 8, p 14 36 1 11, p 14 47 1 11, z 13 19, q 13 24 4 8,
  z 13 55, p 14 43 6 7, q 13 27 4 8, q 13 50 4 8, p 14 2 6 7, z 23 8, p 14 49 6 7,
  q 13 35 4 15, z 2 28, q 13 42 4 8, q 13 3 4 8, p 14 0 6 7, p 14 1 1 11, q 13 29 4 8,
  q 13 51 4 8, q 13 4 4 15, q 13 12 4 8, z 2 21, q 13 44 4 15, p 14 16 6 7, q 13 20 4 15,
  p 14 56 1 11, z 13 7, q 13 40 4 15, z 13 25, p 14 33 1 11, z 13 26, p 14 30 6 7,
  p 14 38 6 7, q 13 31 4 15, p 14 9 6 7, q 13 34 4 8, q 13 15 4 8, z 13 14
]
private def r19 : List PartnerEntry2 := [
  z 15 11, z 15 6, q 15 28 4 16, q 22 23 1 12, z 15 48, q 22 52 1 12, q 15 53 4 9, z 22 39,
  q 15 5 4 9, q 15 45 4 16, q 22 17 1 12, q 15 13 4 9, q 22 18 1 12, q 22 41 1 12,
  q 15 10 4 9, q 22 46 1 12, z 15 22, q 15 21 4 16, z 15 8, z 22 36, z 22 47, z 15 19,
  q 15 24 4 9, z 15 55, q 22 43 1 12, q 15 27 4 9, q 15 50 4 9, q 22 2 1 12, q 0 31 4 3,
  q 22 49 1 12, q 15 35 4 16, z 4 28, q 15 42 4 9, q 15 3 4 9, q 22 0 1 12, z 22 1,
  q 15 29 4 9, q 15 51 4 9, q 15 4 4 16, q 15 12 4 9, z 4 21, q 15 44 4 16, q 22 16 1 12,
  q 15 20 4 16, z 22 56, z 15 7, q 15 40 4 16, z 15 25, z 22 33, z 15 26, q 22 30 1 12,
  q 22 38 1 12, q 15 31 4 16, q 22 9 1 12, q 15 34 4 9, q 15 15 4 9, z 15 14
]
private def r20 : List PartnerEntry2 := [
  z 4 11, z 4 6, q 4 28 4 13, q 31 23 1 9, z 4 48, q 31 52 1 9, q 4 53 4 6, z 31 39,
  q 4 5 4 6, q 4 45 4 13, q 31 17 1 9, q 4 13 4 6, q 31 18 1 9, q 31 41 1 9, q 4 10 4 6,
  q 31 46 1 9, z 4 22, q 4 21 4 13, z 4 8, z 31 36, z 31 47, z 2 7, q 4 24 4 6, z 4 55,
  q 31 43 1 9, q 4 27 4 6, q 4 50 4 6, q 31 2 1 9, z 2 19, q 31 49 1 9, q 4 35 4 13, z 1 28,
  q 4 42 4 6, q 4 3 4 6, q 31 0 1 9, z 31 1, q 4 29 4 6, q 4 51 4 6, q 4 4 4 13, q 4 12 4 6,
  z 1 21, q 4 44 4 13, q 31 16 1 9, q 4 20 4 13, z 31 56, z 2 48, q 4 40 4 13, z 4 25,
  z 31 33, z 4 26, q 31 30 1 9, q 31 38 1 9, q 4 31 4 13, q 31 9 1 9, q 4 34 4 6, q 4 15 4 6,
  z 4 14
]
private def r21 : List PartnerEntry2 := [
  z 8 11, z 8 6, q 8 28 4 16, q 10 23 1 12, z 8 48, q 10 52 1 12, q 8 53 4 9, z 10 39,
  q 8 5 4 9, q 8 45 4 16, q 10 17 1 12, q 8 13 4 9, q 10 18 1 12, q 10 41 1 12, q 8 10 4 9,
  q 10 46 1 12, z 8 22, q 8 21 4 16, z 8 8, z 10 36, z 10 47, z 8 19, q 8 24 4 9, z 8 55,
  q 10 43 1 12, q 8 27 4 9, q 8 50 4 9, q 10 2 1 12, q 24 31 4 3, q 10 49 1 12, q 8 35 4 16,
  z 26 28, q 8 42 4 9, q 8 3 4 9, q 10 0 1 12, z 10 1, q 8 29 4 9, q 8 51 4 9, q 8 4 4 16,
  q 8 12 4 9, z 10 19, q 8 44 4 16, q 10 16 1 12, q 8 20 4 16, z 10 56, z 8 7, q 8 40 4 16,
  z 8 25, z 10 33, z 8 26, q 10 30 1 12, q 10 38 1 12, q 8 31 4 16, q 10 9 1 12, q 8 34 4 9,
  q 8 15 4 9, z 8 14
]
private def r22 : List PartnerEntry2 := [
  p 19 34 1 2, z 19 35, p 19 27 1 2, p 4 33 4 5, p 4 38 4 16, p 4 8 4 5, z 4 1, z 4 45,
  z 4 18, p 19 53 1 2, p 4 14 4 5, z 4 0, p 4 39 4 5, p 4 11 4 5, z 2 1, p 4 55 4 5,
  p 19 42 1 2, p 19 10 1 2, p 19 12 1 2, z 4 21, p 4 43 4 16, p 4 17 4 16, z 4 16, p 19 3 1 2,
  p 4 22 4 5, z 2 56, z 4 49, p 4 25 4 5, p 4 2 4 16, p 4 36 4 5, p 19 50 1 2, p 4 52 4 16,
  z 15 6, z 19 48, p 4 54 4 5, p 4 30 4 16, z 19 19, z 2 19, p 19 51 1 2, z 19 7, p 4 46 4 16,
  p 19 13 1 2, p 4 32 4 5, p 19 24 1 2, p 4 41 4 16, p 4 9 4 16, p 19 15 1 2, z 19 20, z 4 4,
  p 19 29 1 2, p 4 26 4 5, p 4 37 4 5, p 19 5 1 2, p 4 6 4 5, z 15 37, z 4 23, z 19 44
]
private def r23 : List PartnerEntry2 := [
  p 1 34 1 1, z 1 35, p 1 27 1 1, p 32 33 4 3, p 13 23 4 15, p 32 8 4 3, z 2 19, z 32 45,
  z 18 28, p 1 53 1 1, p 32 14 4 3, z 10 6, p 32 39 4 3, p 32 11 4 3, z 4 1, p 32 55 4 3,
  p 1 42 1 1, p 1 10 1 1, p 1 12 1 1, z 1 40, p 32 43 4 15, p 13 49 4 15, z 10 14, p 1 3 1 1,
  p 32 22 4 3, z 2 1, z 10 37, p 32 25 4 3, p 13 0 4 15, p 32 36 4 3, p 1 50 1 1,
  p 32 52 4 15, z 1 1, z 1 48, p 32 54 4 3, p 32 30 4 15, z 1 19, z 2 7, p 1 51 1 1, z 1 7,
  p 32 46 4 15, p 1 13 1 1, p 32 32 4 3, p 1 24 1 1, p 32 41 4 15, p 13 18 4 15, p 1 15 1 1,
  z 1 20, z 32 4, p 1 29 1 1, p 32 26 4 3, p 12 54 4 3, p 1 5 1 1, p 12 32 4 3, z 31 37,
  z 13 19, z 1 44
]
private def r24 : List PartnerEntry2 := [
  p 28 34 1 1, z 28 35, p 28 27 1 1, p 8 23 3 15, p 13 19 4 15, p 8 52 3 15, z 0 26,
  p 8 39 4 15, z 2 7, p 28 53 1 1, p 8 17 3 15, z 4 1, p 8 18 3 15, p 8 41 3 15, z 0 11,
  p 8 46 3 15, p 28 42 1 1, p 28 10 1 1, p 28 12 1 1, z 28 40, p 8 47 4 15, p 10 37 4 15,
  z 2 1, p 28 3 1 1, p 8 43 3 15, z 0 22, z 2 19, p 8 2 3 15, p 10 6 4 15, p 8 49 3 15,
  p 28 50 1 1, p 21 28 4 15, z 16 6, z 28 48, p 8 0 3 15, p 8 1 4 15, z 28 19, z 0 8,
  p 28 51 1 1, z 28 7, p 8 19 4 15, p 28 13 1 1, p 8 16 3 15, p 28 24 1 1, p 8 56 4 15,
  p 18 28 4 15, p 28 15 1 1, z 28 20, p 8 33 4 15, p 28 29 1 1, p 8 30 3 15, p 8 38 3 15,
  p 28 5 1 1, p 8 9 3 15, z 16 37, z 2 48, z 28 44
]
private def r25 : List PartnerEntry2 := [
  p 3 34 1 1, z 3 35, p 3 27 1 1, p 13 33 4 3, p 13 38 4 15, p 13 8 4 3, z 10 37, z 13 45,
  z 13 18, p 3 53 1 1, p 13 14 4 3, z 13 0, p 13 39 4 3, p 13 11 4 3, z 10 6, p 13 55 4 3,
  p 3 42 1 1, p 3 10 1 1, p 3 12 1 1, z 3 40, p 13 43 4 15, p 13 17 4 15, z 13 16, p 3 3 1 1,
  p 13 22 4 3, z 10 14, z 13 49, p 13 25 4 3, p 13 2 4 15, p 13 36 4 3, p 3 50 1 1,
  p 13 52 4 15, z 3 1, z 3 48, p 13 54 4 3, p 13 30 4 15, z 3 19, z 18 28, p 3 51 1 1, z 3 7,
  p 13 46 4 15, p 3 13 1 1, p 13 32 4 3, p 3 24 1 1, p 13 41 4 15, p 13 9 4 15, p 3 15 1 1,
  z 3 20, z 13 4, p 3 29 1 1, p 13 26 4 3, p 13 37 4 3, p 3 5 1 1, p 13 6 4 3, z 11 37,
  z 13 23, z 3 44
]
private def r26 : List PartnerEntry2 := [
  z 10 11, z 10 6, q 10 28 4 2, p 30 33 4 12, z 10 48, p 30 8 4 12, z 11 32, z 13 19, z 30 18,
  q 10 45 4 2, p 30 14 4 12, z 30 0, p 30 39 4 12, p 30 11 4 12, z 30 56, p 30 55 4 12,
  z 10 22, q 10 21 4 2, z 10 8, z 18 28, p 30 43 4 5, z 10 19, z 30 16, z 10 55, p 30 22 4 12,
  z 30 47, z 30 49, p 30 25 4 12, z 21 31, p 30 36 4 12, q 10 35 4 2, p 30 52 4 5,
  q 10 42 4 13, q 10 3 4 13, p 30 54 4 12, p 30 30 4 5, q 10 29 4 13, z 11 54, q 10 4 4 2,
  q 10 12 4 13, p 30 46 4 5, q 10 44 4 2, p 30 32 4 12, q 10 20 4 2, p 30 41 4 5, z 10 7,
  q 10 40 4 2, z 10 25, z 13 7, z 10 26, p 30 26 4 12, p 30 37 4 12, q 10 31 4 2, p 30 6 4 12,
  q 10 34 4 13, z 30 23, z 10 14
]
private def r27 : List PartnerEntry2 := [
  z 5 11, z 5 6, q 5 28 4 16, q 29 23 1 12, z 5 48, q 29 52 1 12, q 5 53 4 9, z 29 39,
  q 5 5 4 9, q 5 45 4 16, q 29 17 1 12, q 5 13 4 9, q 29 18 1 12, q 29 41 1 12, q 5 10 4 9,
  q 29 46 1 12, z 5 22, q 5 21 4 16, z 5 8, z 29 36, z 29 47, z 5 19, q 5 24 4 9, z 5 55,
  q 29 43 1 12, q 5 27 4 9, q 5 50 4 9, q 29 2 1 12, q 6 31 4 4, q 29 49 1 12, q 5 35 4 16,
  z 9 28, q 5 42 4 9, q 5 3 4 9, q 29 0 1 12, z 29 1, q 5 29 4 9, q 5 51 4 9, q 5 4 4 16,
  q 5 12 4 9, z 9 21, q 5 44 4 16, q 29 16 1 12, q 5 20 4 16, z 29 56, z 5 7, q 5 40 4 16,
  z 5 25, z 29 33, z 5 26, q 29 30 1 12, q 29 38 1 12, q 5 31 4 16, q 29 9 1 12, q 5 34 4 9,
  q 5 15 4 9, z 5 14
]
private def r28 : List PartnerEntry2 := [
  z 16 11, z 16 6, q 16 28 4 17, q 24 23 1 13, z 16 48, q 24 52 1 13, q 16 53 4 10, z 24 39,
  q 16 5 4 10, q 16 45 4 17, q 24 17 1 13, q 16 13 4 10, q 24 18 1 13, q 24 41 1 13,
  q 16 10 4 10, q 24 46 1 13, z 16 22, q 16 21 4 17, z 16 8, z 24 36, z 24 47, z 7 40,
  q 16 24 4 10, z 16 55, q 24 43 1 13, q 16 27 4 10, q 16 50 4 10, q 24 2 1 13, z 7 31,
  q 24 49 1 13, q 16 35 4 17, p 8 54 4 15, q 16 42 4 10, q 16 3 4 10, q 24 0 1 13, z 24 1,
  q 16 29 4 10, q 16 51 4 10, q 16 4 4 17, q 16 12 4 10, z 24 19, q 16 44 4 17, q 24 16 1 13,
  q 16 20 4 17, z 24 56, z 16 7, q 16 40 4 17, z 16 25, z 24 33, z 16 26, q 24 30 1 13,
  q 24 38 1 13, q 16 31 4 17, q 24 9 1 13, q 16 34 4 10, q 16 15 4 10, z 16 14
]
private def r29 : List PartnerEntry2 := [
  p 27 34 1 2, z 27 35, p 27 27 1 2, p 9 33 4 5, p 9 38 4 16, p 7 18 4 5, z 0 11, z 9 45,
  z 9 18, p 27 53 1 2, p 7 56 4 5, z 9 0, p 9 39 4 5, p 7 0 4 5, z 0 22, p 7 23 4 5,
  p 27 42 1 2, p 27 10 1 2, p 27 12 1 2, z 9 21, p 9 43 4 16, p 9 17 4 16, z 9 16, p 27 3 1 2,
  p 7 16 4 5, z 9 47, z 9 49, p 7 47 4 5, p 9 2 4 16, p 9 36 4 5, p 27 50 1 2, p 9 52 4 16,
  z 5 6, z 27 48, p 9 54 4 5, p 9 30 4 16, z 27 19, z 0 26, p 27 51 1 2, z 27 7, p 9 46 4 16,
  p 27 13 1 2, p 9 32 4 5, p 27 24 1 2, p 9 41 4 16, p 9 9 4 16, p 27 15 1 2, z 27 20, z 9 4,
  p 27 29 1 2, p 7 49 4 5, p 9 37 4 5, p 27 5 1 2, p 7 1 4 5, z 5 37, z 9 23, z 27 44
]
private def r30 : List PartnerEntry2 := [
  z 26 11, z 11 32, q 21 31 4 13, q 11 23 1 9, z 13 7, q 11 52 1 9, q 26 53 4 6, z 11 39,
  q 26 5 4 6, q 10 7 4 13, q 11 17 1 9, q 26 13 4 6, q 11 18 1 9, q 11 41 1 9, q 26 10 4 6,
  q 11 46 1 9, z 26 22, q 10 19 4 13, z 26 8, z 11 36, z 11 47, z 18 28, q 26 24 4 6, z 26 55,
  q 11 43 1 9, q 26 27 4 6, q 26 50 4 6, q 11 2 1 9, z 10 37, q 11 49 1 9, q 26 35 4 13,
  z 3 28, q 26 42 4 6, q 26 3 4 6, q 11 0 1 9, z 11 1, q 26 29 4 6, q 26 51 4 6, q 10 48 4 13,
  q 26 12 4 6, z 3 21, q 26 44 4 13, q 11 16 1 9, q 26 20 4 13, z 11 56, z 13 19,
  q 26 40 4 13, z 26 25, z 11 33, z 26 26, q 11 30 1 9, q 11 38 1 9, q 26 31 4 13, q 11 9 1 9,
  q 26 34 4 6, q 26 15 4 6, z 26 14
]
private def r31 : List PartnerEntry2 := [
  p 20 34 1 5, z 20 35, p 20 27 1 5, p 1 33 4 8, p 1 38 4 1, p 1 8 4 8, z 1 1, z 1 45, z 1 18,
  p 20 53 1 5, p 1 14 4 8, z 1 0, p 1 39 4 8, p 1 11 4 8, z 1 56, p 1 55 4 8, p 20 42 1 5,
  p 20 10 1 5, p 20 12 1 5, z 1 21, p 1 43 4 1, p 1 17 4 1, z 1 16, p 20 3 1 5, p 1 22 4 8,
  z 1 47, z 1 49, p 1 25 4 8, p 1 2 4 1, p 1 36 4 8, p 20 50 1 5, p 1 52 4 1, z 4 6, z 20 48,
  p 1 54 4 8, p 1 30 4 1, z 20 19, z 23 54, p 20 51 1 5, z 20 7, p 1 46 4 1, p 20 13 1 5,
  p 1 32 4 8, p 20 24 1 5, p 1 41 4 1, p 1 9 4 1, p 20 15 1 5, z 20 20, z 1 4, p 20 29 1 5,
  p 1 26 4 8, p 1 37 4 8, p 20 5 1 5, p 1 6 4 8, z 4 37, z 1 23, z 20 44
]
private def r32 : List PartnerEntry2 := [
  z 10 6, z 2 19, z 13 0, p 33 33 4 10, z 23 48, p 33 8 4 10, z 12 32, z 4 48, z 33 18,
  z 13 18, p 33 14 4 10, z 33 0, p 33 39 4 10, p 33 11 4 10, z 33 56, p 33 55 4 10, z 10 14,
  z 13 49, z 18 28, z 2 48, p 33 43 4 3, z 1 40, z 33 16, z 13 19, p 33 22 4 10, z 33 47,
  z 33 49, p 33 25 4 10, z 1 31, p 33 36 4 10, q 23 35 4 3, p 33 52 4 3, q 23 42 4 15,
  q 23 3 4 15, p 33 54 4 10, p 33 30 4 3, q 23 29 4 15, z 12 54, z 13 23, q 23 12 4 15,
  p 33 46 4 3, q 23 44 4 3, p 33 32 4 10, q 23 20 4 3, p 33 41 4 3, z 23 7, q 23 40 4 3,
  z 2 1, z 33 4, z 10 37, p 33 26 4 10, p 33 37 4 10, q 23 31 4 3, p 33 6 4 10, q 23 34 4 15,
  z 33 23, z 4 1
]
private def r33 : List PartnerEntry2 := [
  z 32 11, z 12 32, q 1 31 4 15, q 12 23 1 11, z 32 48, q 12 52 1 11, q 32 53 4 8, z 12 39,
  q 32 5 4 8, q 23 7 4 15, q 12 17 1 11, q 32 13 4 8, q 12 18 1 11, q 12 41 1 11, q 32 10 4 8,
  q 12 46 1 11, z 32 22, q 1 40 4 15, z 32 8, z 12 36, z 12 47, z 2 48, q 32 24 4 8, z 32 55,
  q 12 43 1 11, q 32 27 4 8, q 32 50 4 8, q 12 2 1 11, z 2 7, q 12 49 1 11, q 32 35 4 15,
  z 17 28, q 32 42 4 8, q 32 3 4 8, q 12 0 1 11, z 12 1, q 32 29 4 8, q 32 51 4 8,
  q 23 48 4 15, q 32 12 4 8, z 12 19, q 32 44 4 15, q 12 16 1 11, q 32 20 4 15, z 12 56,
  z 4 48, q 32 40 4 15, z 32 25, z 12 33, z 32 26, q 12 30 1 11, q 12 38 1 11, q 32 31 4 15,
  q 12 9 1 11, q 32 34 4 8, q 32 15 4 8, z 32 14
]

private def pChunk0 : List (List PartnerEntry2) := [
  r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19
]
private def aChunk0 : List (Word 2) := [
  [A, A, B, A, A, A, B, A], [B, B, a, b, a], [B, B, a], [B, B, B, a, b, a], [B, B],
  [B, A, B, A], [b, A, A, B, A, A, A, B, A], [B, a, b, a, a, a, b, a], [B, B, B, A, B, A],
  [B], [B, B, B, A, B, A, A, A, B, A], [B, B, B, A, A, B, A], [B, B, A, A, A, B, A],
  [B, B, B, A], [a, b, b, b, a, a], [B, B, A, B, A], [B, A, A, B, A], [B, a],
  [B, B, a, a, a, b, a], [B, B, a, a, b, a]
]
private lemma hChunk0 :
    checkWitnessRows2 supportA supportB idDict 0
      aChunk0 pChunk0 = true := by
  decide +kernel

private def pChunk1 : List (List PartnerEntry2) := [
  r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33
]
private def aChunk1 : List (Word 2) := [
  [B, B, a, b, a, a, a, b, a], [B, B, B, a, a, b, a], [B, B, A, B, A, A, A, B, A],
  [B, B, A, A, B, A, A, A, B, A], [B, A, A, B, A, A, A, B, A],
  [B, B, B, A, A, B, A, A, A, B, A], [B, B, B], [B, a, a, b, a], [B, a, b, a],
  [B, A, B, A, A, A, B, A], [B, B, B, a, b, a, a, a, b, a], [B, B, A, A, B, A], [B, B, A],
  [B, a, a, a, b, a]
]
private lemma hChunk1 :
    checkWitnessRows2 supportA supportB idDict 20
      aChunk1 pChunk1 = true := by
  decide +kernel

private def partnersAll : List (List PartnerEntry2) :=
  pChunk0 ++ pChunk1

private lemma hCore :
    checkWitnessCore2 relsM159 rep supportA supportB idDict = true := by
  decide +kernel

private lemma hLen : partnersAll.length = supportA.length := by decide

private lemma hRows :
    checkWitnessRows2 supportA supportB idDict 0 supportA partnersAll = true := by
  have h0 : checkWitnessRows2 supportA supportB idDict 0
      aChunk0 pChunk0 = true := hChunk0
  have h1 : checkWitnessRows2 supportA supportB idDict 0
      (aChunk0 ++ aChunk1) (pChunk0 ++ pChunk1) = true :=
    checkWitnessRows2_append supportA supportB idDict 0
      aChunk0 aChunk1 pChunk0 pChunk1 (by decide) h0
      (checkWitnessRows2_congr_offset supportA supportB idDict
        aChunk1 pChunk1 (by decide) hChunk1)
  have hAeq : (aChunk0 ++ aChunk1) = supportA := by decide
  have hPeq : (pChunk0 ++ pChunk1) = partnersAll := by decide
  rw [← hPeq]
  exact checkWitnessRows2_congr_slice supportA supportB idDict 0
    (pChunk0 ++ pChunk1) hAeq h1

/-- Any group receiving a homomorphism from `M159Pres` through which `rep`
factors fails `UniqueProds`. -/
theorem not_uniqueProds_of_hom {H : Type*} [Group H]
    (ψ : M159Pres →* H)
    (φ : H →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus))
    (hfactor : ∀ w : Word 2,
      (φ (ψ (evalWord relsM159 w))).1 =
        matToZMod rep.modulus (evalMat2 rep w)) :
    ¬ UniqueProds H :=
  WitnessChecker.not_uniqueProds_of_hom rep supportA supportB idDict partnersAll
    ψ φ hfactor hCore hLen hRows

/-- `M159Pres` (ID 275 `m159(2, 3)`) fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds (M159Pres) :=
  not_uniqueProds_of_cert rep supportA supportB idDict partnersAll hCore hLen hRows

end IUPLaw.Data.M275

namespace IUPLaw.M159NonUP

open Complex Matrix UPMech IUPLaw IUPLaw.M159 IUPLaw.WitnessChecker

abbrev P159 : ℕ := 500000041

/-- Ring homomorphism `ZZ12 →+* ZMod 500000041` sending `ζ₁₂ ↦ 101638501`. -/
def zz12ModP159Fun (x : ZZ12) : ZMod P159 :=
  (x.c0 : ZMod P159) + (101638501 : ZMod P159) * (x.c1 : ZMod P159) +
    (101638501 : ZMod P159) ^ 2 * (x.c2 : ZMod P159) +
    (101638501 : ZMod P159) ^ 3 * (x.c3 : ZMod P159)

private lemma z0_poly_P159 :
    ((101638501 : ZMod P159) ^ 4 - (101638501 : ZMod P159) ^ 2 + 1) = 0 := by
  decide

/-- Ring homomorphism `ZZ12 →+* ZMod 500000041`. -/
def zz12ModP159 : ZZ12 →+* ZMod P159 where
  toFun := zz12ModP159Fun
  map_one' := by simp [zz12ModP159Fun]
  map_mul' x y := by
    simp only [zz12ModP159Fun, ZZ12.mul_c0, ZZ12.mul_c1, ZZ12.mul_c2, ZZ12.mul_c3,
      Int.cast_add, Int.cast_sub, Int.cast_mul]
    linear_combination
      -((x.c1 : ZMod P159) * (y.c3 : ZMod P159) + (x.c2 : ZMod P159) * (y.c2 : ZMod P159) +
        (x.c3 : ZMod P159) * (y.c1 : ZMod P159) +
        ((x.c2 : ZMod P159) * (y.c3 : ZMod P159) + (x.c3 : ZMod P159) * (y.c2 : ZMod P159)) *
          (101638501 : ZMod P159) +
        (x.c3 : ZMod P159) * (y.c3 : ZMod P159) * ((101638501 : ZMod P159) ^ 2 + 1)) *
        z0_poly_P159
  map_zero' := by simp [zz12ModP159Fun]
  map_add' x y := by
    simp only [zz12ModP159Fun, ZZ12.add_c0, ZZ12.add_c1, ZZ12.add_c2, ZZ12.add_c3, Int.cast_add]
    ring

private lemma zz12ModP159_eq (x : ZZ12) : zz12ModP159 x = zz12ModP159Fun x := rfl

/-- Generator `A` modulo `P159 = 500000041` from `IUPLaw.Data.M275.rep`. -/
def genAP159 : Matrix (Fin 2) (Fin 2) (ZMod P159) :=
  matToZMod P159 IUPLaw.Data.M275.rep.g0

/-- Generator `B` modulo `P159 = 500000041` from `IUPLaw.Data.M275.rep`. -/
def genBP159 : Matrix (Fin 2) (Fin 2) (ZMod P159) :=
  matToZMod P159 IUPLaw.Data.M275.rep.g1

/-- Algebra homomorphism `M159R0 → M₂(ZMod 500000041)` matching `IUPLaw.Data.M275.rep`. -/
def m159R0ToMatP (x : M159R0) : Matrix (Fin 2) (Fin 2) (ZMod P159) :=
  zz12ModP159 x.c0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod P159)) +
  zz12ModP159 x.c1 • genAP159 +
  zz12ModP159 x.c2 • genBP159 +
  zz12ModP159 x.c3 • (genAP159 * genBP159)

private lemma genAP159_sq :
    genAP159 * genAP159 = zz12ModP159 ZZ12.trA • genAP159 - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [genAP159, IUPLaw.Data.M275.rep, matToZMod, zz12ModP159_eq, zz12ModP159Fun,
      ZZ12.trA, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]; decide)

private lemma genBP159_sq :
    genBP159 * genBP159 = zz12ModP159 ZZ12.trB • genBP159 - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [genBP159, IUPLaw.Data.M275.rep, matToZMod, zz12ModP159_eq, zz12ModP159Fun,
      ZZ12.trB, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]; decide)

private lemma genBP159_mul_A :
    genBP159 * genAP159 =
      zz12ModP159 ZZ12.cBA • 1 + zz12ModP159 ZZ12.trB • genAP159 +
      zz12ModP159 ZZ12.trA • genBP159 - genAP159 * genBP159 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [genAP159, genBP159, IUPLaw.Data.M275.rep, matToZMod, zz12ModP159_eq,
      zz12ModP159Fun, ZZ12.trA, ZZ12.trB, ZZ12.cBA, Matrix.mul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]; decide)

private lemma m159R0ToMatP_one : m159R0ToMatP m159One = 1 := by
  simp [m159R0ToMatP, m159One]

private lemma m159R0ToMatP_mul (x y : M159R0) :
    m159R0ToMatP (m159Mul x y) = m159R0ToMatP x * m159R0ToMatP y := by
  have hA2 := genAP159_sq
  have hB2 := genBP159_sq
  have hBA := genBP159_mul_A
  have hAB_sum : zz12ModP159 ZZ12.cBA + zz12ModP159 ZZ12.trA * zz12ModP159 ZZ12.trB =
      zz12ModP159 ZZ12.trAB := by
    rw [← map_mul, ← map_add]; congr 1
  have hB_AB : genBP159 * (genAP159 * genBP159) =
      -(zz12ModP159 ZZ12.trA • 1) + genAP159 + zz12ModP159 ZZ12.trAB • genBP159 := by
    calc genBP159 * (genAP159 * genBP159)
        = (genBP159 * genAP159) * genBP159 := by rw [Matrix.mul_assoc]
      _ = (zz12ModP159 ZZ12.cBA • 1 + zz12ModP159 ZZ12.trB • genAP159 +
            zz12ModP159 ZZ12.trA • genBP159 - genAP159 * genBP159) * genBP159 := by rw [hBA]
      _ = zz12ModP159 ZZ12.cBA • genBP159 + zz12ModP159 ZZ12.trB • (genAP159 * genBP159) +
            zz12ModP159 ZZ12.trA • (genBP159 * genBP159) -
            genAP159 * (genBP159 * genBP159) := by
          simp [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
      _ = zz12ModP159 ZZ12.cBA • genBP159 + zz12ModP159 ZZ12.trB • (genAP159 * genBP159) +
            zz12ModP159 ZZ12.trA • (zz12ModP159 ZZ12.trB • genBP159 - 1) -
            genAP159 * (zz12ModP159 ZZ12.trB • genBP159 - 1) := by rw [hB2]
      _ = -(zz12ModP159 ZZ12.trA • 1) + genAP159 +
            (zz12ModP159 ZZ12.cBA + zz12ModP159 ZZ12.trA * zz12ModP159 ZZ12.trB) • genBP159 := by
          simp only [smul_sub, Matrix.mul_sub, Matrix.mul_smul, smul_smul, Matrix.mul_one,
            add_smul]
          abel
      _ = _ := by rw [hAB_sum]
  have hAB_A : (genAP159 * genBP159) * genAP159 =
      -(zz12ModP159 ZZ12.trB • 1) + zz12ModP159 ZZ12.trAB • genAP159 + genBP159 := by
    calc (genAP159 * genBP159) * genAP159
        = genAP159 * (genBP159 * genAP159) := by rw [Matrix.mul_assoc]
      _ = genAP159 * (zz12ModP159 ZZ12.cBA • 1 + zz12ModP159 ZZ12.trB • genAP159 +
            zz12ModP159 ZZ12.trA • genBP159 - genAP159 * genBP159) := by rw [hBA]
      _ = zz12ModP159 ZZ12.cBA • genAP159 + zz12ModP159 ZZ12.trB • (genAP159 * genAP159) +
            zz12ModP159 ZZ12.trA • (genAP159 * genBP159) -
            (genAP159 * genAP159) * genBP159 := by
          simp [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
      _ = zz12ModP159 ZZ12.cBA • genAP159 +
            zz12ModP159 ZZ12.trB • (zz12ModP159 ZZ12.trA • genAP159 - 1) +
            zz12ModP159 ZZ12.trA • (genAP159 * genBP159) -
            (zz12ModP159 ZZ12.trA • genAP159 - 1) * genBP159 := by rw [hA2]
      _ = -(zz12ModP159 ZZ12.trB • 1) +
            (zz12ModP159 ZZ12.cBA + zz12ModP159 ZZ12.trA * zz12ModP159 ZZ12.trB) • genAP159 +
            genBP159 := by
          simp only [smul_sub, Matrix.sub_mul, Matrix.smul_mul, smul_smul, Matrix.one_mul,
            add_smul, mul_comm (zz12ModP159 ZZ12.trB)]
          abel
      _ = _ := by rw [hAB_sum]
  have hAB_sq : (genAP159 * genBP159) * (genAP159 * genBP159) =
      zz12ModP159 ZZ12.trAB • (genAP159 * genBP159) - 1 := by
    calc (genAP159 * genBP159) * (genAP159 * genBP159)
        = ((genAP159 * genBP159) * genAP159) * genBP159 := by simp only [Matrix.mul_assoc]
      _ = (-(zz12ModP159 ZZ12.trB • 1) + zz12ModP159 ZZ12.trAB • genAP159 + genBP159) *
            genBP159 := by rw [hAB_A]
      _ = -(zz12ModP159 ZZ12.trB • genBP159) +
            zz12ModP159 ZZ12.trAB • (genAP159 * genBP159) + (genBP159 * genBP159) := by
          simp [Matrix.add_mul]
      _ = -(zz12ModP159 ZZ12.trB • genBP159) +
            zz12ModP159 ZZ12.trAB • (genAP159 * genBP159) +
            (zz12ModP159 ZZ12.trB • genBP159 - 1) := by rw [hB2]
      _ = _ := by abel
  have hA_AB : genAP159 * (genAP159 * genBP159) =
      zz12ModP159 ZZ12.trA • (genAP159 * genBP159) - genBP159 := by
    rw [← Matrix.mul_assoc, hA2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hAB_B : (genAP159 * genBP159) * genBP159 =
      zz12ModP159 ZZ12.trB • (genAP159 * genBP159) - genAP159 := by
    rw [Matrix.mul_assoc, hB2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simp only [m159R0ToMatP, m159Mul, map_add, map_sub, map_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hA2, hB2, hBA, hA_AB, hB_AB, hAB_A, hAB_B, hAB_sq]
  simp only [smul_add, smul_sub, smul_neg, add_smul, sub_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every matrix in `M159MatGroup` lifts to a norm-1 element of `M159R0` modulo `P159`. -/
lemma m159MatGroup_exists_r0 (g : M159MatGroup) :
    ∃ x : M159R0, m159ToMat x = g.1.1 ∧ (m159R0ToMatP x).det = 1 := by
  obtain ⟨w, hw⟩ := g.2
  rw [← hw]
  clear hw
  induction w using QuotientGroup.induction_on with
  | H f =>
    change ∃ x : M159R0, m159ToMat x = (FreeGroup.lift m159GenMap f).1 ∧
      (m159R0ToMatP x).det = 1
    have hdetA : (m159R0ToMatP m159A).det = 1 := by
      have hA : m159R0ToMatP m159A = genAP159 := by simp [m159R0ToMatP, m159A]
      rw [hA, Matrix.det_fin_two]
      simp only [genAP159, IUPLaw.Data.M275.rep, matToZMod, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      decide
    have hdetB : (m159R0ToMatP m159B).det = 1 := by
      have hB : m159R0ToMatP m159B = genBP159 := by simp [m159R0ToMatP, m159B]
      rw [hB, Matrix.det_fin_two]
      simp only [genBP159, IUPLaw.Data.M275.rep, matToZMod, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      decide
    have hdetAi : (m159R0ToMatP (m159Conj m159A)).det = 1 := by
      have hmul : m159R0ToMatP (m159Conj m159A) * m159R0ToMatP m159A = 1 := by
        rw [← m159R0ToMatP_mul, show m159Mul (m159Conj m159A) m159A = m159One by decide,
          m159R0ToMatP_one]
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one, hdetA, mul_one] at hd
      exact hd
    have hdetBi : (m159R0ToMatP (m159Conj m159B)).det = 1 := by
      have hmul : m159R0ToMatP (m159Conj m159B) * m159R0ToMatP m159B = 1 := by
        rw [← m159R0ToMatP_mul, show m159Mul (m159Conj m159B) m159B = m159One by decide,
          m159R0ToMatP_one]
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one, hdetB, mul_one] at hd
      exact hd
    have hA_val : m159ToMat m159A = m159GenA.1 := by simp [m159ToMat, m159A]
    have hB_val : m159ToMat m159B = m159GenB.1 := by simp [m159ToMat, m159B]
    have hAi_val : m159ToMat (m159Conj m159A) = (m159GenA⁻¹ : SL2C).1 := by
      have hm : m159ToMat (m159Conj m159A) * m159GenA.1 = 1 := by
        rw [← hA_val, ← m159ToMat_mul, show m159Mul (m159Conj m159A) m159A = m159One by decide,
          m159ToMat_one]
      have hi : m159GenA.1 * (m159GenA⁻¹ : SL2C).1 = 1 :=
        congrArg Subtype.val (mul_inv_cancel m159GenA)
      calc m159ToMat (m159Conj m159A)
          = m159ToMat (m159Conj m159A) * (m159GenA.1 * (m159GenA⁻¹ : SL2C).1) := by
            rw [hi, Matrix.mul_one]
        _ = (m159ToMat (m159Conj m159A) * m159GenA.1) * (m159GenA⁻¹ : SL2C).1 := by
            rw [Matrix.mul_assoc]
        _ = (m159GenA⁻¹ : SL2C).1 := by rw [hm, Matrix.one_mul]
    have hBi_val : m159ToMat (m159Conj m159B) = (m159GenB⁻¹ : SL2C).1 := by
      have hm : m159ToMat (m159Conj m159B) * m159GenB.1 = 1 := by
        rw [← hB_val, ← m159ToMat_mul, show m159Mul (m159Conj m159B) m159B = m159One by decide,
          m159ToMat_one]
      have hi : m159GenB.1 * (m159GenB⁻¹ : SL2C).1 = 1 :=
        congrArg Subtype.val (mul_inv_cancel m159GenB)
      calc m159ToMat (m159Conj m159B)
          = m159ToMat (m159Conj m159B) * (m159GenB.1 * (m159GenB⁻¹ : SL2C).1) := by
            rw [hi, Matrix.mul_one]
        _ = (m159ToMat (m159Conj m159B) * m159GenB.1) * (m159GenB⁻¹ : SL2C).1 := by
            rw [Matrix.mul_assoc]
        _ = (m159GenB⁻¹ : SL2C).1 := by rw [hm, Matrix.one_mul]
    induction f using FreeGroup.induction_on with
    | one => exact ⟨m159One, by rw [m159ToMat_one]; rfl, by rw [m159R0ToMatP_one, Matrix.det_one]⟩
    | of i =>
      have hof : FreeGroup.lift m159GenMap (FreeGroup.of i) = m159GenMap i := by simp
      rw [hof]
      fin_cases i
      · exact ⟨m159A, hA_val, hdetA⟩
      · exact ⟨m159B, hB_val, hdetB⟩
    | inv_of i =>
      have hof : FreeGroup.lift m159GenMap (FreeGroup.of i)⁻¹ = (m159GenMap i)⁻¹ := by simp
      rw [hof]
      fin_cases i
      · exact ⟨m159Conj m159A, hAi_val, hdetAi⟩
      · exact ⟨m159Conj m159B, hBi_val, hdetBi⟩
    | mul u v ihu ihv =>
      obtain ⟨xu, hxu, hdu⟩ := ihu
      obtain ⟨xv, hxv, hdv⟩ := ihv
      refine ⟨m159Mul xu xv, ?_, ?_⟩
      · rw [m159ToMat_mul, hxu, hxv, map_mul, Matrix.SpecialLinearGroup.coe_mul]
      · rw [m159R0ToMatP_mul, Matrix.det_mul, hdu, hdv, mul_one]

/-- Direct modular homomorphism `M159MatGroup →* SL₂(ℤ/500000041ℤ)` factoring through `M159R0`. -/
noncomputable def m159MatToSL2P :
    M159MatGroup →* Matrix.SpecialLinearGroup (Fin 2) (ZMod P159) where
  toFun g := ⟨m159R0ToMatP (Classical.choose (m159MatGroup_exists_r0 g)),
    (Classical.choose_spec (m159MatGroup_exists_r0 g)).2⟩
  map_one' := by
    apply Subtype.ext
    have hx : Classical.choose (m159MatGroup_exists_r0 1) = m159One :=
      m159ToMat_injective
        ((Classical.choose_spec (m159MatGroup_exists_r0 1)).1.trans m159ToMat_one.symm)
    change m159R0ToMatP (Classical.choose (m159MatGroup_exists_r0 1)) = 1
    rw [hx, m159R0ToMatP_one]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have h1 := (Classical.choose_spec (m159MatGroup_exists_r0 g₁)).1
    have h2 := (Classical.choose_spec (m159MatGroup_exists_r0 g₂)).1
    have h12 := (Classical.choose_spec (m159MatGroup_exists_r0 (g₁ * g₂))).1
    have hx : Classical.choose (m159MatGroup_exists_r0 (g₁ * g₂)) =
        m159Mul (Classical.choose (m159MatGroup_exists_r0 g₁))
                (Classical.choose (m159MatGroup_exists_r0 g₂)) :=
      m159ToMat_injective (by
        rw [h12, m159ToMat_mul, h1, h2]; rfl)
    change m159R0ToMatP (Classical.choose (m159MatGroup_exists_r0 (g₁ * g₂))) =
      m159R0ToMatP (Classical.choose (m159MatGroup_exists_r0 g₁)) *
      m159R0ToMatP (Classical.choose (m159MatGroup_exists_r0 g₂))
    rw [hx, m159R0ToMatP_mul]


/-- `IUPLaw.M159MatGroup` fails `UniqueProds`, certified directly on the matrix image via
`m159MatToSL2P`. -/
theorem m159MatGroup_not_uniqueProds : ¬ UniqueProds M159MatGroup := by
    have hrep_ok : checkRep2 relsM159 IUPLaw.Data.M275.rep = true := by decide
    obtain ⟨φ₀, hφ₀⟩ := checkRep2_hom relsM159 IUPLaw.Data.M275.rep hrep_ok
    have hcomp_eq : m159MatToSL2P.comp m159Hom.rangeRestrict = φ₀ := by
      have hgen0 :
          (m159MatToSL2P.comp m159Hom.rangeRestrict) (PresentedGroup.of (0 : Fin 2)) =
          φ₀ (PresentedGroup.of 0) := by
        apply Subtype.ext
        have hspec := (Classical.choose_spec (m159MatGroup_exists_r0
          (m159Hom.rangeRestrict (PresentedGroup.of 0)))).1
        have hrhs := hφ₀ [(0, true)]
        have hev : Classify.evalWord relsM159 [(0, true)] = PresentedGroup.of 0 := rfl
        rw [hev] at hrhs
        have hx : Classical.choose (m159MatGroup_exists_r0
            (m159Hom.rangeRestrict (PresentedGroup.of 0))) = m159A :=
          m159ToMat_injective (by
            rw [hspec]
            have h0 : (m159Hom.rangeRestrict (PresentedGroup.of 0)).1 = m159GenA := by
              change m159Hom (PresentedGroup.of 0) = m159GenA
              simp [m159Hom, m159GenMap]
            rw [h0]
            simp [m159ToMat, m159A])
        change m159R0ToMatP (Classical.choose _) = (φ₀ (PresentedGroup.of 0)).1
        rw [hx, hrhs]
        have hA : m159R0ToMatP m159A = genAP159 := by simp [m159R0ToMatP, m159A]
        rw [hA]
        ext r c; fin_cases r <;> fin_cases c <;>
          (simp only [genAP159, evalMat2, IUPLaw.Data.M275.rep, matToZMod, idMat, matMulMod,
            List.foldl_cons, List.foldl_nil]; decide)
      have hgen1 :
          (m159MatToSL2P.comp m159Hom.rangeRestrict) (PresentedGroup.of (1 : Fin 2)) =
          φ₀ (PresentedGroup.of 1) := by
        apply Subtype.ext
        have hspec := (Classical.choose_spec (m159MatGroup_exists_r0
          (m159Hom.rangeRestrict (PresentedGroup.of 1)))).1
        have hrhs := hφ₀ [(1, true)]
        have hev : Classify.evalWord relsM159 [(1, true)] = PresentedGroup.of 1 := rfl
        rw [hev] at hrhs
        have hx : Classical.choose (m159MatGroup_exists_r0
            (m159Hom.rangeRestrict (PresentedGroup.of 1))) = m159B :=
          m159ToMat_injective (by
            rw [hspec]
            have h1 : (m159Hom.rangeRestrict (PresentedGroup.of 1)).1 = m159GenB := by
              change m159Hom (PresentedGroup.of 1) = m159GenB
              simp [m159Hom, m159GenMap]
            rw [h1]
            simp [m159ToMat, m159B])
        change m159R0ToMatP (Classical.choose _) = (φ₀ (PresentedGroup.of 1)).1
        rw [hx, hrhs]
        have hB : m159R0ToMatP m159B = genBP159 := by simp [m159R0ToMatP, m159B]
        rw [hB]
        ext r c; fin_cases r <;> fin_cases c <;>
          (simp only [genBP159, evalMat2, IUPLaw.Data.M275.rep, matToZMod, idMat, matMulMod,
            List.foldl_cons, List.foldl_nil]; decide)
      ext1 i
      fin_cases i
      · exact hgen0
      · exact hgen1
    refine IUPLaw.Data.M275.not_uniqueProds_of_hom m159Hom.rangeRestrict m159MatToSL2P fun w ↦ ?_
    have h1 := DFunLike.congr_fun hcomp_eq (Classify.evalWord relsM159 w)
    exact (congrArg Subtype.val h1).trans (hφ₀ w)

end IUPLaw.M159NonUP
