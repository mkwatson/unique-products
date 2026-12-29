/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson

Raw-CNF soundness bridge for the verbatim `BVS` kernel LRAT checker from
`tejasvi/native-trust` (`addons/bvs`, Apache-2.0).
-/
module

public import Order.Hyperbolic3.SatLift.BVS.SplitBase
public import Order.Hyperbolic3.SatLift.BVS.Unsat
public import Std.Sat.CNF.Sat

@[expose] public section

/-!
# Raw-CNF Soundness Bridge for `native-trust/addons/bvs`

Connects the verbatim kernel LRAT checker of `tejasvi/native-trust` (`addons/bvs`, Apache-2.0:
`BVS.LTree`, `BVS.look4`, `BVS.agreeSeg`, `BVS.chkUR`, `BVS.ChainL`, `BVS.stepEmpty4`) directly
to unsatisfiability of an arbitrary raw CNF formula `F : List BVS.Clause` (and `Std.Sat.CNF Nat`),
with zero new checker code.
-/

namespace SatLift.BvsCNF

open BVS LratBits

/-- Every clause of `F` holds under Boolean assignment `a : Nat → Bool`. -/
def CnfSat (a : Nat → Bool) (F : List BVS.Clause) : Prop :=
  ∀ c ∈ F, ClauseTrue a c

/-- A raw CNF `F : List BVS.Clause` is unsatisfiable. -/
def CnfUnsat (F : List BVS.Clause) : Prop :=
  ∀ a : Nat → Bool, ¬ CnfSat a F

/-- Convert a literal list to a `Std.Sat.CNF.Clause Nat`. -/
def clauseOfList : List (Nat × Bool) → Std.Sat.CNF.Clause Nat
  | [] => .empty
  | (v, b) :: ls => (clauseOfList ls).add v b

/-- `clauseOfList` preserves satisfaction under every assignment `a`. -/
theorem clauseOfList_sat (a : Nat → Bool) (c : List (Nat × Bool)) :
    Std.Sat.CNF.Clause.Sat a (clauseOfList c) ↔ ClauseTrue a c := by
  induction c with
  | nil => simp [clauseOfList, ClauseTrue, Std.Sat.CNF.Clause.sat_def]
  | cons l ls ih =>
    rcases l with ⟨v, b⟩
    simp only [clauseOfList, Std.Sat.CNF.Clause.sat_add, ih, ClauseTrue, List.any_cons,
      Bool.or_eq_true, beq_iff_eq]

/-- Convert a list of clauses to `Std.Sat.CNF Nat`. -/
def toStdCNF : List BVS.Clause → Std.Sat.CNF Nat
  | [] => .empty
  | c :: cs => (toStdCNF cs).add (clauseOfList c)

/-- `toStdCNF` preserves satisfaction under every assignment `a`. -/
theorem toStdCNF_sat (a : Nat → Bool) (F : List BVS.Clause) :
    Std.Sat.CNF.Sat a (toStdCNF F) ↔ CnfSat a F := by
  induction F with
  | nil => simp [toStdCNF, CnfSat]
  | cons c cs ih =>
    simp only [toStdCNF, Std.Sat.CNF.sat_add, clauseOfList_sat, ih, CnfSat, List.mem_cons,
      forall_eq_or_imp]

/-- `CnfUnsat F` implies `Std.Sat.CNF.Unsat (toStdCNF F)`. -/
theorem stdCNF_unsat_of_cnfUnsat {F : List BVS.Clause} (h : CnfUnsat F) :
    Std.Sat.CNF.Unsat (toStdCNF F) := by
  rw [Std.Sat.CNF.unsat_iff_not_sat]
  intro a hsat
  exact h a ((toStdCNF_sat a F).mp hsat)

/-- Every tree slot in `[lo, hi)` is either `none` or holds a clause of `F`. -/
def BaseOK (T : LTree) (H : Nat) (F : List BVS.Clause) (lo hi : Nat) : Prop :=
  ∀ k c, lo ≤ k → k < hi → look4 T H k = some c → c ∈ F

/-- A verified `BVS.agreeSeg` check on a clause segment yields `BaseOK`. -/
theorem baseOK_of_agreeSeg {T : LTree} {D H lo hi : Nat} {seg : List BVS.Clause}
    (hH : dimsOK D H = true)
    (hhi : Nat.beq hi (lo + seg.length) = true)
    (hag : agreeSeg T D lo (seg.map Leaf.cl) = true) :
    BaseOK T H seg lo hi := by
  have hH' : H = 2 ^ D / 2 := Nat.eq_of_beq_eq_true hH
  have hhi' : hi = lo + seg.length := Nat.eq_of_beq_eq_true hhi
  have hagr := agreeSeg_sound hag
  intro k c hlo hlt hlook
  have hi_idx : k - lo < seg.length := by omega
  have hget : T.get (2 ^ D / 2) (lo + (k - lo)) = some (Leaf.cl seg[k - lo]) := by
    apply hagr (k - lo) (Leaf.cl seg[k - lo])
    rw [List.getElem?_map, List.getElem?_eq_getElem hi_idx]
    rfl
  rw [show lo + (k - lo) = k by omega, ← hH'] at hget
  rw [look4_eq, hget] at hlook
  simp only [Option.map_some, Option.some.injEq, Leaf.clause] at hlook
  subst hlook
  exact List.getElem_mem hi_idx

/-- Combine adjacent `BaseOK` segments without reducing `(F₁ ++ F₂).length` in the kernel. -/
theorem baseOK_append {T : LTree} {H lo mid hi : Nat} {F₁ F₂ : List BVS.Clause}
    (h₁ : BaseOK T H F₁ lo mid) (h₂ : BaseOK T H F₂ mid hi) :
    BaseOK T H (F₁ ++ F₂) lo hi := by
  intro k c hlo hlt hlook
  by_cases hkm : k < mid
  · exact List.mem_append_left F₂ (h₁ k c hlo hkm hlook)
  · exact List.mem_append_right F₁ (h₂ k c (Nat.le_of_not_lt hkm) hlt hlook)

/-- End-to-end unsatisfiability for an arbitrary CNF from `BaseOK`, `BVS.ChainL`, and
`BVS.stepEmpty4`. -/
theorem unsat_of_bvs (F : List BVS.Clause) (T : LTree) (D H L N : Nat)
    (hbase : BaseOK T H F 1 (L + 1))
    (hch : ChainL (look4 T H) (L + 1) (N + 1))
    (he : stepEmpty4 T D H N = true) :
    CnfUnsat F := by
  simp only [stepEmpty4, Bool.and_eq_true] at he
  obtain ⟨⟨hN1, _⟩, hN⟩ := he
  have hN' : look4 T H N = some [] := by
    rw [look4_eq]
    revert hN
    cases T.get H N with
    | none => simp
    | some lf =>
      cases lf with
      | gt _ _ _ _ => simp
      | cl c => cases c <;> simp [Leaf.clause]
  intro a hsat
  have h0 : SatBelowL a (look4 T H) (L + 1) := by
    intro k c hk1 hk2 hlook
    exact hsat c (hbase k c hk1 hk2 hlook)
  have hempty := hch a h0 N [] (Nat.le_of_ble_eq_true hN1) (Nat.lt_succ_self N) hN'
  simp [ClauseTrue] at hempty

/-- End-to-end `Std.Sat.CNF.Unsat` from `BVS` kernel proofs. -/
theorem stdCNF_unsat_of_bvs (F : List BVS.Clause) (T : LTree) (D H L N : Nat)
    (hbase : BaseOK T H F 1 (L + 1))
    (hch : ChainL (look4 T H) (L + 1) (N + 1))
    (he : stepEmpty4 T D H N = true) :
    Std.Sat.CNF.Unsat (toStdCNF F) :=
  stdCNF_unsat_of_cnfUnsat (unsat_of_bvs F T D H L N hbase hch he)

end SatLift.BvsCNF
