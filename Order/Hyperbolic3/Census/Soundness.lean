/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.TwoMonoid
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup

/-!
# Soundness of the Reusable `PresentedGroup` Non-UP Certificate Checker

This module proves all eight soundness headline theorems from Section 5 of `Statement.lean`:
`checkTrivial_sound`, `checkRep_hom`, `isStrictlySortedMat_nodup`,
`NonUPCert.sound_involution`, `NonUPCert.sound_twoMonoid`, `NonUPCert.sound_witnessTable`,
`NonUPCert.sound`, and `NonUPCert.not_diffuse`.
-/

@[expose] public section

namespace Classify.Proof

open Classify Matrix

/-! ### Section 1: Word evaluation and relator-rewriting soundness -/

private lemma freeGroup_mk_nil {n : ℕ} : FreeGroup.mk ([] : Word n) = 1 := rfl

private lemma freeGroup_mk_append {n : ℕ} (w₁ w₂ : Word n) :
    FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ := rfl

private lemma freeGroup_mk_singleton {n : ℕ} (l : Fin n × Bool) :
    FreeGroup.mk [l] = if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹ := by
  rcases l with ⟨x, b⟩
  cases b <;> rfl

private lemma freeGroup_mk_cons {n : ℕ} (l : Fin n × Bool) (w : Word n) :
    FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := rfl

private lemma freeGroup_mk_wordInv {n : ℕ} (w : Word n) :
    FreeGroup.mk (wordInv w) = (FreeGroup.mk w)⁻¹ := by
  induction w with
  | nil => simp [wordInv, freeGroup_mk_nil]
  | cons l rest ih =>
    have hinv : wordInv (l :: rest) = wordInv rest ++ [(l.1, !l.2)] := by
      simp [wordInv]
    rw [hinv, freeGroup_mk_append, freeGroup_mk_cons l rest, mul_inv_rev, ih]
    rcases l with ⟨x, b⟩
    cases b <;> simp [freeGroup_mk_singleton]

private lemma freeGroup_mk_cancel {n : ℕ} (l : Fin n × Bool) :
    FreeGroup.mk [l, (l.1, !l.2)] = 1 := by
  rw [freeGroup_mk_cons]
  rcases l with ⟨x, b⟩
  cases b <;> simp [freeGroup_mk_singleton]

private lemma evalWord_nil {n : ℕ} (R : List (Word n)) :
    evalWord R [] = 1 := by
  rw [evalWord, freeGroup_mk_nil, map_one]

private lemma evalWord_append {n : ℕ} (R : List (Word n)) (w₁ w₂ : Word n) :
    evalWord R (w₁ ++ w₂) = evalWord R w₁ * evalWord R w₂ := by
  rw [evalWord, evalWord, evalWord, freeGroup_mk_append, map_mul]

private lemma evalWord_cons {n : ℕ} (R : List (Word n)) (l : Fin n × Bool) (w : Word n) :
    evalWord R (l :: w) = evalWord R [l] * evalWord R w := by
  rw [evalWord, evalWord, evalWord, freeGroup_mk_cons, map_mul]

private lemma evalWord_wordInv {n : ℕ} (R : List (Word n)) (w : Word n) :
    evalWord R (wordInv w) = (evalWord R w)⁻¹ := by
  rw [evalWord, evalWord, freeGroup_mk_wordInv, map_inv]

private lemma evalWord_rel_mem {n : ℕ} {R : List (Word n)} {r : Word n} (hr : r ∈ R) :
    evalWord R r = 1 :=
  (QuotientGroup.eq_one_iff (FreeGroup.mk r)).mpr
    (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

private lemma evalWord_freeReduceStep {n : ℕ} (R : List (Word n)) (l : Fin n × Bool) (w : Word n) :
    evalWord R (freeReduceStep l w) = evalWord R (l :: w) := by
  cases w with
  | nil => rfl
  | cons k rest =>
    dsimp [freeReduceStep]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨h1, h2⟩
      have hk : k = (l.1, !l.2) := Prod.ext h1 h2
      subst hk
      have hpair : evalWord R [l, (l.1, !l.2)] = 1 := by
        rw [evalWord, freeGroup_mk_cancel, map_one]
      have hcat : l :: (l.1, !l.2) :: rest = [l, (l.1, !l.2)] ++ rest := rfl
      rw [hcat, evalWord_append, hpair, one_mul]
    · rfl

private lemma evalWord_freeReduce {n : ℕ} (R : List (Word n)) (w : Word n) :
    evalWord R (freeReduce w) = evalWord R w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    simp only [freeReduce]
    rw [evalWord_freeReduceStep, evalWord_cons, ih, ← evalWord_cons]

private lemma evalWord_rotateWord_eq_one_iff {n : ℕ} (R : List (Word n)) (w : Word n) (k : ℕ) :
    evalWord R (rotateWord w k) = 1 ↔ evalWord R w = 1 := by
  unfold rotateWord
  split_ifs with h
  · have hw : w = [] := List.isEmpty_iff.mp h
    subst hw
    simp [evalWord_nil]
  · set k' := k % w.length
    have hsplit : w = w.take k' ++ w.drop k' := (List.take_append_drop k' w).symm
    constructor
    · intro hrot
      rw [hsplit, evalWord_append]
      rw [evalWord_append] at hrot
      have hmul : evalWord R (w.drop k') = (evalWord R (w.take k'))⁻¹ :=
        eq_inv_of_mul_eq_one_left hrot
      rw [hmul, mul_inv_cancel]
    · intro hw1
      rw [hsplit, evalWord_append] at hw1
      rw [evalWord_append]
      have hmul : evalWord R (w.drop k') = (evalWord R (w.take k'))⁻¹ :=
        eq_inv_of_mul_eq_one_right hw1
      rw [hmul, inv_mul_cancel]

private lemma evalWord_cyclicReduceAux_eq_one {n : ℕ} (R : List (Word n)) :
    ∀ (fuel : ℕ) (w : Word n), evalWord R (cyclicReduceAux fuel w) = 1 → evalWord R w = 1
  | 0, _, h => h
  | fuel + 1, [], _ => evalWord_nil R
  | fuel + 1, a :: rest, h => by
    cases hrev : rest.reverse with
    | nil =>
      simp only [cyclicReduceAux, hrev] at h
      exact h
    | cons b midRev =>
      simp only [cyclicReduceAux, hrev] at h
      split_ifs at h with hcancel
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcancel
        have hmid : evalWord R midRev.reverse = 1 :=
          evalWord_cyclicReduceAux_eq_one R fuel midRev.reverse h
        have hrest : rest = midRev.reverse ++ [b] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hba : evalWord R [b] = (evalWord R [a])⁻¹ := by
          have hb : b = (a.1, !a.2) := Prod.ext hcancel.1.symm (by rw [hcancel.2]; simp)
          subst hb
          apply eq_inv_of_mul_eq_one_right
          have hpair : evalWord R [a, (a.1, !a.2)] = 1 := by
            rw [evalWord, freeGroup_mk_cancel, map_one]
          rw [← evalWord_append]
          exact hpair
        rw [evalWord_cons, hrest, evalWord_append, hmid, one_mul, hba, mul_inv_cancel]
      · exact h

private lemma evalWord_of_cyclicReduce_eq_one {n : ℕ} (R : List (Word n)) (w : Word n)
    (h : evalWord R (cyclicReduce w) = 1) : evalWord R w = 1 := by
  rw [← evalWord_freeReduce R w]
  exact evalWord_cyclicReduceAux_eq_one R (freeReduce w).length (freeReduce w) h

private lemma evalWord_applyStep {n : ℕ} (R : List (Word n)) (cur next : Word n)
    (st : RewriteStep) (h : applyStep R cur st = some next) :
    evalWord R next = evalWord R cur := by
  unfold applyStep at h
  cases hget : R[st.relIdx]? with
  | none => simp [hget] at h
  | some r =>
    simp only [hget] at h
    by_cases hpos : st.pos ≤ cur.length
    · simp only [hpos, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      have hr_mem : r ∈ R := List.mem_of_getElem? hget
      have hr1 : evalWord R r = 1 := evalWord_rel_mem hr_mem
      have hrinv : evalWord R (if st.inv then wordInv r else r) = 1 := by
        cases st.inv
        · exact hr1
        · simp [evalWord_wordInv, hr1]
      have hr' : evalWord R (rotateWord (if st.inv then wordInv r else r) st.rot) = 1 :=
        (evalWord_rotateWord_eq_one_iff R _ st.rot).mpr hrinv
      rw [evalWord_freeReduce, evalWord_append, evalWord_append, hr', mul_one,
        ← evalWord_append, List.take_append_drop]
    · simp [hpos] at h

private lemma evalWord_foldlM_applyStep {n : ℕ} (R : List (Word n)) (sc : RewriteScript) :
    ∀ (cur fin : Word n), sc.foldlM (applyStep R) cur = some fin →
      evalWord R fin = evalWord R cur := by
  induction sc with
  | nil =>
    intro cur fin h
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    rw [h]
  | cons st rest ih =>
    intro cur fin h
    simp only [List.foldlM_cons, bind] at h
    cases hstep : applyStep R cur st with
    | none => simp [hstep] at h
    | some mid =>
      simp only [hstep] at h
      exact (ih mid fin h).trans (evalWord_applyStep R cur mid st hstep)

/-- Soundness of relator-rewriting scripts in `PresGroup R`. -/
theorem checkTrivial_sound {n : ℕ} (R : List (Word n)) (w : Word n) (sc : RewriteScript)
    (h : checkTrivial R w sc = true) :
    evalWord R w = 1 := by
  unfold checkTrivial at h
  split at h
  · rename_i hfold
    have heq := evalWord_foldlM_applyStep R sc (freeReduce w) [] hfold
    rw [evalWord_nil, evalWord_freeReduce] at heq
    exact heq.symm
  · simp at h

/-! ### Section 2: Modular `SL₂(ℤ/mℤ)` representation soundness and sorted distinctness -/

private def isReduced (m : ℕ) (M : Mat2Mod) : Prop :=
  M.a < m ∧ M.b < m ∧ M.c < m ∧ M.d < m

private lemma idMat_reduced {m : ℕ} (hm : 0 < m) : isReduced m (idMat m) :=
  ⟨Nat.mod_lt _ hm, hm, hm, Nat.mod_lt _ hm⟩

private lemma matMulMod_reduced {m : ℕ} (hm : 0 < m) (M N : Mat2Mod) :
    isReduced m (matMulMod m M N) :=
  ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

private lemma evalMat_foldl_reduced {n : ℕ} (rep : SL2ModRep n) (hm : 0 < rep.modulus)
    (w : Word n) :
    ∀ acc : Mat2Mod, isReduced rep.modulus acc →
      isReduced rep.modulus (w.foldl (fun acc l ↦
        let g := rep.gens.getD l.1.1 (idMat rep.modulus)
        matMulMod rep.modulus acc (if l.2 then g else matInvMod rep.modulus g)) acc) := by
  induction w with
  | nil => intro acc hacc; exact hacc
  | cons l rest ih =>
    intro acc _
    exact ih _ (matMulMod_reduced hm _ _)

private lemma evalMat_reduced {n : ℕ} (rep : SL2ModRep n) (hm : 0 < rep.modulus) (w : Word n) :
    isReduced rep.modulus (evalMat rep w) :=
  evalMat_foldl_reduced rep hm w (idMat rep.modulus) (idMat_reduced hm)

private lemma nat_eq_of_zmod_eq {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have : NeZero m := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hval

private lemma matToZMod_inj_of_reduced {m : ℕ} {M N : Mat2Mod}
    (hM : isReduced m M) (hN : isReduced m N)
    (h : matToZMod m M = matToZMod m N) : M = N := by
  have ha : (M.a : ZMod m) = (N.a : ZMod m) := by simpa [matToZMod] using congrFun (congrFun h 0) 0
  have hb : (M.b : ZMod m) = (N.b : ZMod m) := by simpa [matToZMod] using congrFun (congrFun h 0) 1
  have hc : (M.c : ZMod m) = (N.c : ZMod m) := by simpa [matToZMod] using congrFun (congrFun h 1) 0
  have hd : (M.d : ZMod m) = (N.d : ZMod m) := by simpa [matToZMod] using congrFun (congrFun h 1) 1
  cases M; cases N
  congr
  · exact nat_eq_of_zmod_eq hM.1 hN.1 ha
  · exact nat_eq_of_zmod_eq hM.2.1 hN.2.1 hb
  · exact nat_eq_of_zmod_eq hM.2.2.1 hN.2.2.1 hc
  · exact nat_eq_of_zmod_eq hM.2.2.2 hN.2.2.2 hd

private lemma matToZMod_idMat (m : ℕ) :
    matToZMod m (idMat m) = (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matToZMod, idMat, ZMod.natCast_mod]

private lemma matToZMod_matMulMod (m : ℕ) (M N : Mat2Mod) :
    matToZMod m (matMulMod m M N) = matToZMod m M * matToZMod m N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matToZMod, matMulMod, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod]

private lemma zmod_neg_natCast {m x : ℕ} (hm : 0 < m) :
    (((m - x % m) % m : ℕ) : ZMod m) = -(x : ZMod m) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt x hm)),
    ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

private lemma matToZMod_det_of_isDetOne {m : ℕ} {M : Mat2Mod} (h : isDetOne m M = true) :
    (matToZMod m M).det = 1 := by
  simp only [isDetOne, beq_iff_eq] at h
  have hcast : ((M.a * M.d : ℕ) : ZMod m) = ((M.b * M.c + 1 : ℕ) : ZMod m) := by
    rw [← ZMod.natCast_mod (M.a * M.d), h, ZMod.natCast_mod]
  push_cast at hcast
  rw [Matrix.det_fin_two]
  simp only [matToZMod, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hcast]
  ring

private lemma matToZMod_matInvMod {m : ℕ} (hm : 0 < m) (M : Mat2Mod) (h : isDetOne m M = true) :
    matToZMod m (matInvMod m M) =
      (((⟨matToZMod m M, matToZMod_det_of_isDetOne h⟩ :
        Matrix.SpecialLinearGroup (Fin 2) (ZMod m))⁻¹ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod m)) : Matrix (Fin 2) (Fin 2) (ZMod m)) := by
  let S : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) :=
    ⟨matToZMod m M, matToZMod_det_of_isDetOne h⟩
  change matToZMod m (matInvMod m M) = (S⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod m)).1
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, matToZMod, matInvMod, Matrix.adjugate_fin_two, ZMod.natCast_mod, zmod_neg_natCast hm]

private lemma evalMat_foldl_eq {n : ℕ} (rep : SL2ModRep n) (hm : 0 < rep.modulus)
    (hdet : ∀ i : Fin n, isDetOne rep.modulus (rep.gens.getD i.1 (idMat rep.modulus)) = true)
    (w : Word n) :
    let genSL : Fin n → Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus) :=
      fun i ↦ ⟨matToZMod rep.modulus (rep.gens.getD i.1 (idMat rep.modulus)),
        matToZMod_det_of_isDetOne (hdet i)⟩
    ∀ acc : Mat2Mod,
      matToZMod rep.modulus (w.foldl (fun acc l ↦
        let g := rep.gens.getD l.1.1 (idMat rep.modulus)
        matMulMod rep.modulus acc (if l.2 then g else matInvMod rep.modulus g)) acc) =
      matToZMod rep.modulus acc * (FreeGroup.lift genSL (FreeGroup.mk w)).1 := by
  intro genSL
  induction w with
  | nil =>
    intro acc
    simp [freeGroup_mk_nil]
  | cons l rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, matToZMod_matMulMod, freeGroup_mk_cons, map_mul,
      Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
    congr 2
    rcases l with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, freeGroup_mk_singleton, map_inv,
        FreeGroup.lift_apply_of]
      exact matToZMod_matInvMod hm _ (hdet i)
    · simp only [↓reduceIte, freeGroup_mk_singleton, FreeGroup.lift_apply_of]
      rfl

/-- Every verified `SL2ModRep` induces a genuine Mathlib group homomorphism
`PresGroup R →* SL₂(ℤ/mℤ)` agreeing with `evalMat`. -/
theorem checkRep_hom {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (h : checkRep R rep = true) :
    ∃ φ : PresGroup R →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus),
      ∀ w : Word n, (φ (evalWord R w)).1 = matToZMod rep.modulus (evalMat rep w) := by
  simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hm, hlen⟩, hgens⟩, hrels⟩
  have hm_pos : 0 < rep.modulus := by omega
  have hdet : ∀ i : Fin n,
      isDetOne rep.modulus (rep.gens.getD i.1 (idMat rep.modulus)) = true := by
    intro i
    have hi : i.1 < rep.gens.length := by rw [hlen]; exact i.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hgens _ (List.getElem_mem hi)
  let genSL : Fin n → Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus) :=
    fun i ↦ ⟨matToZMod rep.modulus (rep.gens.getD i.1 (idMat rep.modulus)),
      matToZMod_det_of_isDetOne (hdet i)⟩
  have heval : ∀ w : Word n,
      (FreeGroup.lift genSL (FreeGroup.mk w)).1 = matToZMod rep.modulus (evalMat rep w) := by
    intro w
    have h1 := evalMat_foldl_eq rep hm_pos hdet w (idMat rep.modulus)
    rw [matToZMod_idMat, one_mul] at h1
    exact h1.symm
  have hrel_kill : ∀ g ∈ relSet R, FreeGroup.lift genSL g = 1 := by
    rintro g ⟨r, hr, rfl⟩
    apply Subtype.ext
    rw [heval r, hrels r hr, matToZMod_idMat]
    rfl
  refine ⟨PresentedGroup.toGroup hrel_kill, fun w ↦ ?_⟩
  change (PresentedGroup.toGroup hrel_kill (PresentedGroup.mk (relSet R) (FreeGroup.mk w))).1 = _
  have hcomp : PresentedGroup.toGroup hrel_kill (PresentedGroup.mk (relSet R) (FreeGroup.mk w)) =
      FreeGroup.lift genSL (FreeGroup.mk w) := by
    change QuotientGroup.lift (Subgroup.normalClosure (relSet R)) (FreeGroup.lift genSL) _
      (QuotientGroup.mk (FreeGroup.mk w)) = _
    rfl
  rw [hcomp, heval w]

private lemma matLt_irrefl (M : Mat2Mod) : matLt M M = false := by
  simp [matLt]

private lemma matLt_iff (M N : Mat2Mod) :
    matLt M N = true ↔
      M.a < N.a ∨ (M.a = N.a ∧ (M.b < N.b ∨
        (M.b = N.b ∧ (M.c < N.c ∨ (M.c = N.c ∧ M.d < N.d))))) := by
  unfold matLt
  split_ifs <;> simp_all

private lemma matLt_trans {M N K : Mat2Mod}
    (h1 : matLt M N = true) (h2 : matLt N K = true) : matLt M K = true := by
  rw [matLt_iff] at h1 h2 ⊢
  omega

private lemma pairwise_of_isStrictlySortedList :
    ∀ l : List Mat2Mod, isStrictlySortedList l = true →
      l.Pairwise (fun x y ↦ matLt x y = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [isStrictlySortedList, Bool.and_eq_true] at h
    have htail := pairwise_of_isStrictlySortedList (y :: rest) h.2
    rw [List.pairwise_cons]
    refine ⟨?_, htail⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact matLt_trans h.1 ((List.pairwise_cons.mp htail).1 z hz')

/-- Strictly sorted modular images guarantee pairwise distinctness in `PresGroup R`. -/
theorem isStrictlySortedMat_nodup {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (ws : List (Word n)) (hrep : checkRep R rep = true)
    (hsort : isStrictlySortedMat rep ws = true) :
    (ws.map (evalWord R)).Nodup := by
  obtain ⟨φ, hφ⟩ := checkRep_hom R rep hrep
  have hm_pos : 0 < rep.modulus := by
    simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq] at hrep
    omega
  have hpw : (ws.map (evalMat rep)).Pairwise (fun x y ↦ matLt x y = true) :=
    pairwise_of_isStrictlySortedList _ hsort
  have hpw_ws : ws.Pairwise (fun w₁ w₂ ↦ matLt (evalMat rep w₁) (evalMat rep w₂) = true) :=
    List.pairwise_map.mp hpw
  have hpw_ne : ws.Pairwise (fun w₁ w₂ ↦ evalWord R w₁ ≠ evalWord R w₂) := by
    refine hpw_ws.imp fun {w₁ w₂} hlt heq ↦ ?_
    have hz : matToZMod rep.modulus (evalMat rep w₁) = matToZMod rep.modulus (evalMat rep w₂) := by
      rw [← hφ w₁, ← hφ w₂, heq]
    have hmat : evalMat rep w₁ = evalMat rep w₂ :=
      matToZMod_inj_of_reduced (evalMat_reduced rep hm_pos w₁) (evalMat_reduced rep hm_pos w₂) hz
    rw [hmat, matLt_irrefl] at hlt
    exact Bool.false_ne_true hlt
  exact List.pairwise_map.mpr hpw_ne

/-! ### Section 3: Stratum N1a, N1b, and N2 soundness -/

private lemma evalWord_ne_one_of_evalMat_ne {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (w : Word n) (hrep : checkRep R rep = true)
    (hne : (evalMat rep w != idMat rep.modulus) = true) :
    evalWord R w ≠ 1 := by
  obtain ⟨φ, hφ⟩ := checkRep_hom R rep hrep
  have hm_pos : 0 < rep.modulus := by
    simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq] at hrep
    omega
  intro hw1
  have hz : matToZMod rep.modulus (evalMat rep w) = matToZMod rep.modulus (idMat rep.modulus) := by
    rw [← hφ w, hw1, map_one, matToZMod_idMat]
    rfl
  have hmat : evalMat rep w = idMat rep.modulus :=
    matToZMod_inj_of_reduced (evalMat_reduced rep hm_pos w) (idMat_reduced hm_pos) hz
  simp [hmat] at hne

private lemma evalWord_repeatWord {n : ℕ} (R : List (Word n)) (w : Word n) (p : ℕ) :
    evalWord R (repeatWord w p) = (evalWord R w) ^ p := by
  induction p with
  | zero => simp [repeatWord, evalWord_nil]
  | succ p ih =>
    rw [repeatWord, evalWord_append, ih, pow_succ']

private lemma evalWord_posRelWord {n : ℕ} (R : List (Word n)) (u s : Word n) (ps : List ℕ) :
    evalWord R (posRelWord u s ps) =
      (ps.map fun p ↦ (evalWord R u) ^ p * evalWord R s).prod := by
  induction ps with
  | nil => simp [posRelWord, evalWord_nil]
  | cons p rest ih =>
    have hcons : posRelWord u s (p :: rest) = (repeatWord u p ++ s) ++ posRelWord u s rest := rfl
    rw [hcons, evalWord_append, evalWord_append, evalWord_repeatWord, ih, List.map_cons,
      List.prod_cons]

private lemma evalWord_negRelWord {n : ℕ} (R : List (Word n)) (u s : Word n) (qs : List ℕ) :
    evalWord R (negRelWord u s qs) =
      (qs.map fun q ↦ (evalWord R u)⁻¹ ^ q * evalWord R s).prod := by
  induction qs with
  | nil => simp [negRelWord, evalWord_nil]
  | cons q rest ih =>
    have hcons : negRelWord u s (q :: rest) =
        (repeatWord (wordInv u) q ++ s) ++ negRelWord u s rest := rfl
    rw [hcons, evalWord_append, evalWord_append, evalWord_repeatWord, evalWord_wordInv, ih,
      List.map_cons, List.prod_cons]

private lemma freeGroup_lift_substWord {n : ℕ} (R : List (Word n)) (imgs : List (Word n))
    (w : Word n) :
    FreeGroup.lift (fun i : Fin n ↦ evalWord R (imgs.getD i.1 [])) (FreeGroup.mk w) =
      evalWord R (substWord imgs w) := by
  induction w with
  | nil => simp [substWord, freeGroup_mk_nil, evalWord_nil]
  | cons l rest ih =>
    have hcons : substWord imgs (l :: rest) =
        (if l.2 then imgs.getD l.1.1 [] else wordInv (imgs.getD l.1.1 [])) ++
          substWord imgs rest := rfl
    rw [freeGroup_mk_cons, map_mul, ih, hcons, evalWord_append]
    congr 1
    rcases l with ⟨i, b⟩
    cases b
    · simp [freeGroup_mk_singleton, evalWord_wordInv]
    · simp [freeGroup_mk_singleton]

/-- Soundness of Stratum N1a (`NonUPCert.involution`). -/
theorem NonUPCert.sound_involution {n : ℕ} (R : List (Word n))
    (rep : SL2ModRep n) (u s : Word n) (tauImgs : List (Word n))
    (tauRelScripts : List RewriteScript) (tauUScript tauSScript : RewriteScript)
    (ps : List ℕ) (posScript : RewriteScript)
    (h : (NonUPCert.involution rep u s tauImgs tauRelScripts tauUScript tauSScript
      ps posScript).check R = true) :
    ¬ UniqueProds (PresGroup R) := by
  simp only [NonUPCert.check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrep, hu_ne⟩, hs_ne⟩, _⟩, hlen⟩, htauRels⟩, htauU⟩, htauS⟩, hps_ne⟩,
    hps_ge⟩, hpos_chk⟩
  have hu : evalWord R u ≠ 1 := evalWord_ne_one_of_evalMat_ne R rep u hrep hu_ne
  have hs : evalWord R s ≠ 1 := evalWord_ne_one_of_evalMat_ne R rep s hrep hs_ne
  let f : Fin n → PresGroup R := fun i ↦ evalWord R (tauImgs.getD i.1 [])
  have hrel_kill : ∀ g ∈ relSet R, FreeGroup.lift f g = 1 := by
    rintro g ⟨r, hr, rfl⟩
    rw [freeGroup_lift_substWord]
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hk' : k < (R.zip tauRelScripts).length := by
      rw [List.length_zip, hlen, min_self]
      exact hk
    have hmem : (R[k], tauRelScripts[k]'(by omega)) ∈ R.zip tauRelScripts := by
      have := List.getElem_mem hk'
      rwa [List.getElem_zip] at this
    exact checkTrivial_sound R _ _ (htauRels _ hmem)
  let τ : PresGroup R →* PresGroup R := PresentedGroup.toGroup hrel_kill
  have hτ_eval : ∀ w : Word n, τ (evalWord R w) = evalWord R (substWord tauImgs w) := by
    intro w
    change QuotientGroup.lift (Subgroup.normalClosure (relSet R)) (FreeGroup.lift f) _
      (QuotientGroup.mk (FreeGroup.mk w)) = _
    exact freeGroup_lift_substWord R tauImgs w
  have hτu : τ (evalWord R u) = (evalWord R u)⁻¹ := by
    have h1 := checkTrivial_sound R _ _ htauU
    rw [evalWord_append, ← hτ_eval u] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hτs : τ (evalWord R s) = evalWord R s := by
    have h1 := checkTrivial_sound R _ _ htauS
    rw [evalWord_append, evalWord_wordInv, ← hτ_eval s] at h1
    exact eq_of_mul_inv_eq_one h1
  have hpos : (ps.map fun p ↦ (evalWord R u) ^ p * evalWord R s).prod = 1 := by
    rw [← evalWord_posRelWord]
    exact checkTrivial_sound R _ _ hpos_chk
  exact not_uniqueProds_of_endomorphism τ hu hs hτu hτs ps hps_ne hps_ge hpos

/-- Soundness of Stratum N1b (`NonUPCert.twoMonoid`). -/
theorem NonUPCert.sound_twoMonoid {n : ℕ} (R : List (Word n))
    (rep : SL2ModRep n) (u s : Word n) (ps qs : List ℕ)
    (posScript negScript : RewriteScript)
    (h : (NonUPCert.twoMonoid rep u s ps qs posScript negScript).check R = true) :
    ¬ UniqueProds (PresGroup R) := by
  simp only [NonUPCert.check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hrep, hu_ne⟩, hs_ne⟩, hps_ne⟩, hqs_ne⟩, hps_ge⟩, hqs_ge⟩, hpos_chk⟩,
    hneg_chk⟩
  have hu : evalWord R u ≠ 1 := evalWord_ne_one_of_evalMat_ne R rep u hrep hu_ne
  have hs : evalWord R s ≠ 1 := evalWord_ne_one_of_evalMat_ne R rep s hrep hs_ne
  have hpos : (ps.map fun p ↦ (evalWord R u) ^ p * evalWord R s).prod = 1 := by
    rw [← evalWord_posRelWord]
    exact checkTrivial_sound R _ _ hpos_chk
  have hneg : (qs.map fun q ↦ (evalWord R u)⁻¹ ^ q * evalWord R s).prod = 1 := by
    rw [← evalWord_negRelWord]
    exact checkTrivial_sound R _ _ hneg_chk
  exact not_uniqueProds_of_twoMonoid hu hs ps qs hps_ne hqs_ne hps_ge hqs_ge hpos hneg

/-- Soundness of Stratum N2 (`NonUPCert.witnessTable`). -/
theorem NonUPCert.sound_witnessTable {n : ℕ} (R : List (Word n))
    (rep : SL2ModRep n) (A B : List (Word n))
    (idDict : List (Word n × RewriteScript)) (partners : List (List PartnerEntry))
    (h : (NonUPCert.witnessTable rep A B idDict partners).check R = true) :
    ¬ UniqueProds (PresGroup R) := by
  classical
  simp only [NonUPCert.check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hrep, hAne⟩, hBne⟩, hsortA⟩, hsortB⟩, hdict⟩, hplen⟩, hrows⟩
  have hNodupA : (A.map (evalWord R)).Nodup := isStrictlySortedMat_nodup R rep A hrep hsortA
  have hNodupB : (B.map (evalWord R)).Nodup := isStrictlySortedMat_nodup R rep B hrep hsortB
  let Af : Finset (PresGroup R) := (A.map (evalWord R)).toFinset
  let Bf : Finset (PresGroup R) := (B.map (evalWord R)).toFinset
  have hAf_ne : Af.Nonempty := by
    cases hA : A with
    | nil => exact (hAne hA).elim
    | cons a0 _ => exact ⟨evalWord R a0, List.mem_toFinset.mpr (by simp [hA])⟩
  have hBf_ne : Bf.Nonempty := by
    cases hB : B with
    | nil => exact (hBne hB).elim
    | cons b0 _ => exact ⟨evalWord R b0, List.mem_toFinset.mpr (by simp [hB])⟩
  intro hUP
  obtain ⟨a, ha, b, hb, hunique⟩ := hUP.uniqueMul_of_nonempty hAf_ne hBf_ne
  obtain ⟨ai, hai_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨bj, hbj_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hai_mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbj_mem
  have hi_zip : i < (A.zipIdx.zip partners).length := by
    rw [List.length_zip, List.length_zipIdx, hplen, min_self]
    exact hi
  have hrow_mem : ((A[i], i), partners[i]'(hplen.symm ▸ hi)) ∈ A.zipIdx.zip partners := by
    have hm := List.getElem_mem hi_zip
    simpa [List.getElem_zip, List.getElem_zipIdx] using hm
  rcases hrows _ hrow_mem with ⟨hrlen, hcells⟩
  have hj_zip : j < (B.zipIdx.zip (partners[i]'(hplen.symm ▸ hi))).length := by
    rw [List.length_zip, List.length_zipIdx, hrlen, min_self]
    exact hj
  let pe : PartnerEntry := (partners[i]'(hplen.symm ▸ hi))[j]'(hrlen.symm ▸ hj)
  have hcell_mem : ((B[j], j), pe) ∈ B.zipIdx.zip (partners[i]'(hplen.symm ▸ hi)) := by
    have hm := List.getElem_mem hj_zip
    simpa [List.getElem_zip, List.getElem_zipIdx, pe] using hm
  have hcell := hcells _ hcell_mem
  unfold checkPartnerCell at hcell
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
          checkTrivial_sound R dw sc (hdict (dw, sc) (List.mem_of_getElem? hD))
        have hdw_inv : evalWord R (if pe.inv then wordInv dw else dw) = 1 := by
          cases pe.inv
          · exact hdw1
          · simp [evalWord_wordInv, hdw1]
        have htarget :
            evalWord R (rotateWord (if pe.inv then wordInv dw else dw) pe.rot) = 1 :=
          (evalWord_rotateWord_eq_one_iff R _ pe.rot).mpr hdw_inv
        have hcw1 : evalWord R (A[i] ++ B[j] ++ wordInv bj' ++ wordInv ai') = 1 :=
          evalWord_of_cyclicReduce_eq_one R _ (hmatch.symm ▸ htarget)
        have hprod : evalWord R ai' * evalWord R bj' = evalWord R A[i] * evalWord R B[j] := by
          simp only [evalWord_append, evalWord_wordInv] at hcw1
          have h1 : evalWord R A[i] * evalWord R B[j] * (evalWord R bj')⁻¹ = evalWord R ai' :=
            eq_of_mul_inv_eq_one hcw1
          have h2 : evalWord R A[i] * evalWord R B[j] = evalWord R ai' * evalWord R bj' := by
            rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
          exact h2.symm
        have hai'_mem : evalWord R ai' ∈ Af :=
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_getElem? hA'))
        have hbj'_mem : evalWord R bj' ∈ Bf :=
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_getElem? hB'))
        obtain ⟨heqA, heqB⟩ := hunique hai'_mem hbj'_mem hprod
        have hrow_lt : pe.row < A.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hA'
          simp at hA'
        have hcol_lt : pe.col < B.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hB'
          simp at hB'
        have hai'_eq : ai' = A[pe.row] :=
          Option.some.inj (hA'.symm.trans (List.getElem?_eq_getElem hrow_lt))
        have hbj'_eq : bj' = B[pe.col] :=
          Option.some.inj (hB'.symm.trans (List.getElem?_eq_getElem hcol_lt))
        rw [hai'_eq] at heqA
        rw [hbj'_eq] at heqB
        have hrow_eq : pe.row = i :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNodupA)
            (a₁ := ⟨pe.row, by simpa using hrow_lt⟩) (a₂ := ⟨i, by simpa using hi⟩)
            (by simpa using heqA))
        have hcol_eq : pe.col = j :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNodupB)
            (a₁ := ⟨pe.col, by simpa using hcol_lt⟩) (a₂ := ⟨j, by simpa using hj⟩)
            (by simpa using heqB))
        rcases hne_idx with hne | hne
        · exact hne hrow_eq
        · exact hne hcol_eq

/-- **Master Soundness Theorem**: any certificate accepted by `NonUPCert.check R` proves
`¬ UniqueProds (PresentedGroup (relSet R))`. -/
theorem NonUPCert.sound {n : ℕ} (R : List (Word n)) (c : NonUPCert n)
    (h : c.check R = true) :
    ¬ UniqueProds (PresGroup R) := by
  cases c with
  | involution rep u s tauImgs tauRelScripts tauUScript tauSScript ps posScript =>
    exact NonUPCert.sound_involution R rep u s tauImgs tauRelScripts tauUScript tauSScript
      ps posScript h
  | twoMonoid rep u s ps qs posScript negScript =>
    exact NonUPCert.sound_twoMonoid R rep u s ps qs posScript negScript h
  | witnessTable rep A B idDict partners =>
    exact NonUPCert.sound_witnessTable R rep A B idDict partners h

/-- Corollary via `Collision.Diffuse.toUniqueProds`: any accepted certificate also refutes
diffuseness (`Collision.Diffuse`). -/
theorem NonUPCert.not_diffuse {n : ℕ} (R : List (Word n)) (c : NonUPCert n)
    (h : c.check R = true) :
    ¬ Collision.Diffuse (PresGroup R) :=
  fun hd ↦ NonUPCert.sound R c h hd.toUniqueProds

end Classify.Proof
end
