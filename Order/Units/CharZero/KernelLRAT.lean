/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Std.Sat.CNF
public import Std.Tactic.BVDecide.LRAT.Actions

/-!
# Kernel-Reducible Verified LRAT (RUP) Checker

Lean 4's `Std.Tactic.BVDecide.LRAT.check` uses private well-founded recursion inside `Std`,
so Lean's kernel does not reduce it under `decide +kernel`. To obtain pure kernel-checked proofs
depending only on the three standard axioms `[propext, Classical.choice, Quot.sound]`, we provide
a structurally recursive binary-trie RUP checker `checkProof` and prove its soundness directly
against `Std.Sat.CNF.Unsat`.
-/

@[expose] public section

namespace Units0.Proved.KernelLRAT

open Std.Sat Std.Tactic.BVDecide.LRAT

/-- Binary trie indexed by `Nat` bits, with pure structural recursion on `fuel`. -/
inductive PTrie.{u} (α : Type u) where
  | leaf : PTrie α
  | node : Option α → PTrie α → PTrie α → PTrie α

/-- Look up key `k` in `t` using at most `fuel` bit steps. -/
def PTrie.get.{u} {α : Type u} : Nat → PTrie α → Nat → Option α
  | _, .leaf, _ => none
  | 0, .node v _ _, _ => v
  | fuel + 1, .node v l r, k =>
    if k == 0 then v
    else if k % 2 == 1 then PTrie.get fuel l (k / 2)
    else PTrie.get fuel r (k / 2)

/-- Update key `k` in `t` to `val` using at most `fuel` bit steps. -/
def PTrie.set.{u} {α : Type u} : Nat → PTrie α → Nat → Option α → PTrie α
  | 0, .leaf, _, val => .node val .leaf .leaf
  | 0, .node _ l r, _, val => .node val l r
  | fuel + 1, .leaf, k, val =>
    if k == 0 then .node val .leaf .leaf
    else if k % 2 == 1 then .node none (PTrie.set fuel .leaf (k / 2) val) .leaf
    else .node none .leaf (PTrie.set fuel .leaf (k / 2) val)
  | fuel + 1, .node v l r, k, val =>
    if k == 0 then .node val l r
    else if k % 2 == 1 then .node v (PTrie.set fuel l (k / 2) val) r
    else .node v l (PTrie.set fuel r (k / 2) val)

theorem PTrie.get_leaf.{u} {α : Type u} (fuel k : Nat) :
    (PTrie.leaf : PTrie α).get fuel k = none := by
  cases fuel <;> rfl

/-- Core invariant of `PTrie.set`: every lookup returns either the newly written value or the
previous value in `t`. -/
theorem PTrie.get_set_cases.{u} {α : Type u} :
    ∀ (fuel : Nat) (t : PTrie α) (k' k : Nat) (v' : Option α),
      (t.set fuel k' v').get fuel k = v' ∨ (t.set fuel k' v').get fuel k = t.get fuel k
  | 0, .leaf, _, _, _ => Or.inl rfl
  | 0, .node _ _ _, _, _, _ => Or.inl rfl
  | fuel + 1, .leaf, k', k, v' => by
    simp only [PTrie.set]
    by_cases hk'0 : k' == 0
    · simp only [hk'0, ↓reduceIte, PTrie.get]
      by_cases hk0 : k == 0
      · simp [hk0]
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : k % 2 == 1
        · simp [hk1]
        · simp [hk1]
    · simp only [hk'0, Bool.false_eq_true, ↓reduceIte]
      by_cases hk'1 : k' % 2 == 1
      · simp only [hk'1, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp only [hk1, ↓reduceIte]
            rcases PTrie.get_set_cases fuel .leaf (k' / 2) (k / 2) v' with h | h
            · exact Or.inl h
            · exact Or.inr (h.trans (PTrie.get_leaf _ _))
          · simp [hk1]
      · simp only [hk'1, Bool.false_eq_true, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp [hk1]
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
            rcases PTrie.get_set_cases fuel .leaf (k' / 2) (k / 2) v' with h | h
            · exact Or.inl h
            · exact Or.inr (h.trans (PTrie.get_leaf _ _))
  | fuel + 1, .node v l r, k', k, v' => by
    simp only [PTrie.set]
    by_cases hk'0 : k' == 0
    · simp only [hk'0, ↓reduceIte, PTrie.get]
      by_cases hk0 : k == 0
      · simp [hk0]
      · simp [hk0]
    · simp only [hk'0, Bool.false_eq_true, ↓reduceIte]
      by_cases hk'1 : k' % 2 == 1
      · simp only [hk'1, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp only [hk1, ↓reduceIte]
            exact PTrie.get_set_cases fuel l (k' / 2) (k / 2) v'
          · simp [hk1]
      · simp only [hk'1, Bool.false_eq_true, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp [hk1]
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
            exact PTrie.get_set_cases fuel r (k' / 2) (k / 2) v'

/-- Decode a 1-indexed signed DIMACS/LRAT integer literal into a 0-indexed `(var, polarity)`
pair. -/
@[inline] def decodeLit (i : Int) : Nat × Bool :=
  if i > 0 then (i.toNat - 1, true) else ((-i).toNat - 1, false)

/-- Evaluate a literal list clause under assignment `σ`. -/
def evalLits (σ : Nat → Bool) : List (Nat × Bool) → Bool
  | [] => false
  | (v, b) :: rest => (σ v == b) || evalLits σ rest

theorem evalLits_eq_true_iff (σ : Nat → Bool) :
    ∀ l : List (Nat × Bool), evalLits σ l = true ↔ ∃ p ∈ l, σ p.1 = p.2
  | [] => by simp [evalLits]
  | (v, b) :: rest => by
    simp only [evalLits, Bool.or_eq_true, beq_iff_eq, evalLits_eq_true_iff σ rest,
      List.mem_cons, exists_eq_or_imp]

theorem evalLits_of_clause_eval (σ : Nat → Bool) (c : CNF.Clause Nat)
    (h : CNF.Clause.eval σ c = true) : evalLits σ c.literals = true := by
  rw [← CNF.Clause.sat_def, CNF.Clause.sat_iff_exists_mem_eq] at h
  obtain ⟨l, hl, hσ⟩ := h
  rw [evalLits_eq_true_iff]
  exact ⟨l, CNF.Clause.mem_literals_iff.mpr hl, hσ⟩

/-- Result of reducing a hint clause against the current list of falsified literals. -/
inductive RedRes where
  | conflict : RedRes
  | unit : Nat × Bool → RedRes
  | nonUnit : RedRes

/-- Reduce a clause `c` against `falsified`. -/
def reduceClause (falsified : List (Nat × Bool)) :
    List (Nat × Bool) → Option (Nat × Bool) → RedRes
  | [], none => .conflict
  | [], some u => .unit u
  | l :: rest, acc =>
    if falsified.contains l then
      reduceClause falsified rest acc
    else
      match acc with
      | none => reduceClause falsified rest (some l)
      | some u =>
        if u == l then reduceClause falsified rest (some u)
        else .nonUnit

private theorem reduceClause_sound (σ : Nat → Bool) (falsified : List (Nat × Bool))
    (hfals : ∀ p ∈ falsified, σ p.1 = !p.2) :
    ∀ (c : List (Nat × Bool)) (acc : Option (Nat × Bool)),
      (evalLits σ c = true ∨ ∃ u, acc = some u ∧ σ u.1 = u.2) →
      match reduceClause falsified c acc with
      | .conflict => False
      | .unit u => σ u.1 = u.2
      | .nonUnit => True
  | [], none, h => by
    rcases h with h | ⟨_, h, _⟩
    · simp [evalLits] at h
    · cases h
  | [], some u, h => by
    rcases h with h | ⟨u', hu, hσ⟩
    · simp [evalLits] at h
    · cases hu; exact hσ
  | l :: rest, acc, h => by
    simp only [reduceClause]
    by_cases hmem : falsified.contains l
    · simp only [hmem, ↓reduceIte]
      have hl_mem : l ∈ falsified := by simpa using hmem
      have hl_false : σ l.1 = !l.2 := hfals l hl_mem
      have h' : evalLits σ rest = true ∨ ∃ u, acc = some u ∧ σ u.1 = u.2 := by
        rcases h with h | h
        · simp only [evalLits, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with heq | hrest
          · rw [hl_false] at heq; cases hl2 : l.2 <;> simp [hl2] at heq
          · exact Or.inl hrest
        · exact Or.inr h
      exact reduceClause_sound σ falsified hfals rest acc h'
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
      cases acc with
      | none =>
        have h' : evalLits σ rest = true ∨ ∃ u, some l = some u ∧ σ u.1 = u.2 := by
          rcases h with h | ⟨_, h, _⟩
          · simp only [evalLits, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with heq | hrest
            · exact Or.inr ⟨l, rfl, heq⟩
            · exact Or.inl hrest
          · cases h
        exact reduceClause_sound σ falsified hfals rest (some l) h'
      | some u =>
        by_cases hul : u == l
        · simp only [hul, ↓reduceIte]
          have huleq : u = l := beq_iff_eq.mp hul
          have h' : evalLits σ rest = true ∨ ∃ u', some u = some u' ∧ σ u'.1 = u'.2 := by
            rcases h with h | h
            · simp only [evalLits, Bool.or_eq_true, beq_iff_eq] at h
              rcases h with heq | hrest
              · exact Or.inr ⟨u, rfl, huleq ▸ heq⟩
              · exact Or.inl hrest
            · exact Or.inr h
          exact reduceClause_sound σ falsified hfals rest (some u) h'
        · simp [hul]

/-- Trie depth (`2^16 = 65536` clause IDs). -/
def trieFuel : Nat := 16

/-- Check a single RUP derivation of a clause from hint IDs against clause database `db`. -/
def checkHints (db : PTrie (List (Nat × Bool))) :
    List (Nat × Bool) → List Nat → Bool
  | _, [] => false
  | falsified, h :: hs =>
    match db.get trieFuel h with
    | none => false
    | some hc =>
      match reduceClause falsified hc none with
      | .conflict => true
      | .unit (v, b) => checkHints db ((v, !b) :: falsified) hs
      | .nonUnit => false

private theorem checkHints_sound (σ : Nat → Bool) (db : PTrie (List (Nat × Bool)))
    (hdb : ∀ k c, db.get trieFuel k = some c → evalLits σ c = true) :
    ∀ (hints : List Nat) (falsified : List (Nat × Bool)),
      (∀ p ∈ falsified, σ p.1 = !p.2) →
      checkHints db falsified hints = true → False
  | [], _, _, h => by simp [checkHints] at h
  | hid :: hs, falsified, hfals, h => by
    simp only [checkHints] at h
    cases hget : db.get trieFuel hid with
    | none => simp [hget] at h
    | some hc =>
      simp only [hget] at h
      have hcsat : evalLits σ hc = true := hdb hid hc hget
      have hred := reduceClause_sound σ falsified hfals hc none (Or.inl hcsat)
      cases hr : reduceClause falsified hc none with
      | conflict =>
        rw [hr] at hred; exact hred
      | unit u =>
        rw [hr] at hred h
        rcases u with ⟨v, b⟩
        have hfals' : ∀ p ∈ (v, !b) :: falsified, σ p.1 = !p.2 := by
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | htail
          · simp [hred]
          · exact hfals p htail
        exact checkHints_sound σ db hdb hs ((v, !b) :: falsified) hfals' h
      | nonUnit =>
        simp [hr] at h

/-- Insert initial CNF clauses `arr[lo..hi)` at 1-indexed IDs `lo + 1 .. hi` by binary
divide-and-conquer (kernel recursion depth `≤ fuel`). -/
def initDbRange (arr : Array (CNF.Clause Nat)) :
    Nat → PTrie (List (Nat × Bool)) → Nat → Nat → PTrie (List (Nat × Bool))
  | 0, db, _, _ => db
  | fuel + 1, db, lo, hi =>
    if hi ≤ lo then db
    else if hi == lo + 1 then
      match arr[lo]? with
      | some c => db.set trieFuel (lo + 1) (some c.literals)
      | none => db
    else
      let mid := (lo + hi) / 2
      let db₁ := initDbRange arr fuel db lo mid
      initDbRange arr fuel db₁ mid hi

/-- Initialize the clause database from a `CNF Nat` with logarithmic kernel recursion depth. -/
def initDb (cnf : CNF Nat) : PTrie (List (Nat × Bool)) :=
  initDbRange cnf.clauses 16 .leaf 0 cnf.clauses.size

private theorem initDbRange_sound (σ : Nat → Bool) (arr : Array (CNF.Clause Nat))
    (harr : ∀ (i : Nat) (c : CNF.Clause Nat), arr[i]? = some c → CNF.Clause.eval σ c = true) :
    ∀ (fuel : Nat) (db : PTrie (List (Nat × Bool))) (lo hi : Nat),
      (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
      ∀ k c, (initDbRange arr fuel db lo hi).get trieFuel k = some c → evalLits σ c = true
  | 0, db, _, _, hdb, k, c, hget => hdb k c hget
  | fuel + 1, db, lo, hi, hdb, k, c, hget => by
    simp only [initDbRange] at hget
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceIte] at hget
      exact hdb k c hget
    · simp only [hle, ↓reduceIte] at hget
      by_cases h1 : (hi == lo + 1) = true
      · simp only [h1, ↓reduceIte] at hget
        cases hopt : arr[lo]? with
        | none =>
          rw [hopt] at hget
          exact hdb k c hget
        | some c₀ =>
          rw [hopt] at hget
          rcases PTrie.get_set_cases trieFuel db (lo + 1) k (some c₀.literals) with heq | heq
          · rw [heq] at hget
            injection hget with hceq
            subst hceq
            exact evalLits_of_clause_eval σ c₀ (harr lo c₀ hopt)
          · rw [heq] at hget
            exact hdb k c hget
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hget
        have hdb₁ := initDbRange_sound σ arr harr fuel db lo ((lo + hi) / 2) hdb
        exact initDbRange_sound σ arr harr fuel _ ((lo + hi) / 2) hi hdb₁ k c hget

/-- Delete a list of clause IDs from `db`. -/
def delIds (db : PTrie (List (Nat × Bool))) : List Nat → PTrie (List (Nat × Bool))
  | [] => db
  | id :: ids => delIds (db.set trieFuel id none) ids

private theorem delIds_sound (σ : Nat → Bool) :
    ∀ (ids : List Nat) (db : PTrie (List (Nat × Bool))),
      (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
      ∀ k c, (delIds db ids).get trieFuel k = some c → evalLits σ c = true
  | [], db, hdb, k, c, hget => hdb k c hget
  | id :: ids, db, hdb, k, c, hget => by
    apply delIds_sound σ ids (db.set trieFuel id none) _ k c hget
    intro k' c' hget'
    rcases PTrie.get_set_cases trieFuel db id k' none with heq | heq
    · rw [heq] at hget'; cases hget'
    · rw [heq] at hget'; exact hdb k' c' hget'

/-- Outcome of checking a contiguous slice of LRAT actions. -/
inductive StepResult where
  /-- An empty clause was derived and verified. -/
  | refuted
  /-- All actions in the slice succeeded with updated clause database `db`. -/
  | ok (db : PTrie (List (Nat × Bool)))
  /-- Verification failed. -/
  | failed

/-- Execute LRAT actions `arr[lo..hi)` by binary divide-and-conquer (depth `≤ fuel`). -/
def checkActionsRange (arr : Array IntAction) :
    Nat → PTrie (List (Nat × Bool)) → Nat → Nat → StepResult
  | 0, _, _, _ => .failed
  | fuel + 1, db, lo, hi =>
    if hi ≤ lo then .ok db
    else if hi == lo + 1 then
      match arr[lo]? with
      | none => .ok db
      | some (.addEmpty _ hints) =>
        if checkHints db [] hints.toList then .refuted else .failed
      | some (.addRup id clause hints) =>
        let lits := clause.toList.map decodeLit
        if checkHints db lits hints.toList then
          .ok (db.set trieFuel id (some lits))
        else .failed
      | some (.del ids) =>
        .ok (delIds db ids.toList)
      | some (.addRat _ _ _ _ _) => .failed
    else
      let mid := (lo + hi) / 2
      match checkActionsRange arr fuel db lo mid with
      | .refuted => .refuted
      | .failed => .failed
      | .ok db₁ => checkActionsRange arr fuel db₁ mid hi

/-- Kernel-reducible LRAT RUP proof checker for `Std.Sat.CNF Nat`. -/
def checkProof (proof : Array IntAction) (cnf : CNF Nat) : Bool :=
  match checkActionsRange proof 16 (initDb cnf) 0 proof.size with
  | .refuted => true
  | _ => false

private theorem checkActionsRange_sound (σ : Nat → Bool) (arr : Array IntAction) :
    ∀ (fuel : Nat) (db : PTrie (List (Nat × Bool))) (lo hi : Nat),
      (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
      match checkActionsRange arr fuel db lo hi with
      | .refuted => False
      | .ok db' => ∀ k c, db'.get trieFuel k = some c → evalLits σ c = true
      | .failed => True
  | 0, _, _, _, _ => trivial
  | fuel + 1, db, lo, hi, hdb => by
    simp only [checkActionsRange]
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceIte]; exact hdb
    · simp only [hle, ↓reduceIte]
      by_cases h1 : (hi == lo + 1) = true
      · simp only [h1, ↓reduceIte]
        cases hopt : arr[lo]? with
        | none => exact hdb
        | some act =>
          cases act with
          | addEmpty id hints =>
            dsimp only
            by_cases hr : checkHints db [] hints.toList = true
            · simp only [hr, ↓reduceIte]
              exact checkHints_sound σ db hdb hints.toList [] (by simp) hr
            · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          | addRup id clause hints =>
            dsimp only
            by_cases hrup : checkHints db (clause.toList.map decodeLit) hints.toList = true
            · simp only [hrup, ↓reduceIte]
              have hcsat : evalLits σ (clause.toList.map decodeLit) = true := by
                cases hev : evalLits σ (clause.toList.map decodeLit)
                · exfalso
                  have hfals : ∀ p ∈ clause.toList.map decodeLit, σ p.1 = !p.2 := by
                    intro p hp
                    cases h1' : σ p.1 <;> cases h2' : p.2
                    · exfalso
                      have ht : evalLits σ (clause.toList.map decodeLit) = true :=
                        (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
                      rw [ht] at hev; cases hev
                    · rfl
                    · rfl
                    · exfalso
                      have ht : evalLits σ (clause.toList.map decodeLit) = true :=
                        (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
                      rw [ht] at hev; cases hev
                  exact checkHints_sound σ db hdb hints.toList
                    (clause.toList.map decodeLit) hfals hrup
                · rfl
              intro k' c' hget'
              rcases PTrie.get_set_cases trieFuel db id k' (some (clause.toList.map decodeLit)) with
                heq | heq
              · rw [heq] at hget'; injection hget' with hceq; subst hceq; exact hcsat
              · rw [heq] at hget'; exact hdb k' c' hget'
            · simp only [hrup, Bool.false_eq_true, ↓reduceIte]
          | del ids =>
            exact delIds_sound σ ids.toList db hdb
          | addRat _ _ _ _ _ =>
            trivial
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hleft := checkActionsRange_sound σ arr fuel db lo ((lo + hi) / 2) hdb
        cases hres : checkActionsRange arr fuel db lo ((lo + hi) / 2) with
        | refuted => rw [hres] at hleft; exact hleft
        | failed => trivial
        | ok db₁ =>
          rw [hres] at hleft
          exact checkActionsRange_sound σ arr fuel db₁ ((lo + hi) / 2) hi hleft

/-- **Soundness of `KernelLRAT.checkProof`**: if `checkProof proof cnf = true`, then `cnf.Unsat`. -/
theorem checkProof_sound (proof : Array IntAction) (cnf : CNF Nat)
    (hcheck : checkProof proof cnf = true) : cnf.Unsat := by
  intro σ
  cases heval : CNF.eval σ cnf
  · rfl
  · exfalso
    have harr : ∀ (i : Nat) (c : CNF.Clause Nat),
        cnf.clauses[i]? = some c → CNF.Clause.eval σ c = true := by
      intro i c hopt
      rw [CNF.eval, Array.all_eq_true] at heval
      by_cases hi : i < cnf.clauses.size
      · rw [Array.getElem?_eq_getElem hi] at hopt
        injection hopt with heq
        subst heq
        exact heval i hi
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at hopt
        cases hopt
    have hdb : ∀ k c, (initDb cnf).get trieFuel k = some c → evalLits σ c = true :=
      initDbRange_sound σ cnf.clauses harr 16 .leaf 0 cnf.clauses.size
        (fun k _ h => by simp [PTrie.get_leaf] at h)
    have hrun := checkActionsRange_sound σ proof 16 (initDb cnf) 0 proof.size hdb
    dsimp only [checkProof] at hcheck
    cases hres : checkActionsRange proof 16 (initDb cnf) 0 proof.size with
    | refuted => rw [hres] at hrun; exact hrun
    | ok _ => rw [hres] at hcheck; cases hcheck
    | failed => rw [hres] at hcheck; cases hcheck

/-- Balanced binary tree for logarithmic-depth kernel reduction (avoiding `List` stack depth). -/
inductive BinTree.{u} (α : Type u) where
  /-- Empty tree. -/
  | empty
  /-- Single element. -/
  | leaf (x : α)
  /-- Internal node combining two subtrees. -/
  | node (l r : BinTree α)

/-- In-order insertion of clauses from a `BinTree` into a `PTrie` at consecutive IDs starting
from `nextId`. Kernel recursion depth equals tree height. -/
def initDbTree (db : PTrie (List (Nat × Bool))) (nextId : Nat) :
    BinTree (List (Nat × Bool)) → PTrie (List (Nat × Bool)) × Nat
  | .empty => (db, nextId)
  | .leaf c => (db.set trieFuel nextId (some c), nextId + 1)
  | .node l r =>
    let (db₁, id₁) := initDbTree db nextId l
    initDbTree db₁ id₁ r

/-- Check a single LRAT action against `db`. -/
def checkOneAction (db : PTrie (List (Nat × Bool))) : IntAction → StepResult
  | .addEmpty _ hints =>
    if checkHints db [] hints.toList then .refuted else .failed
  | .addRup id clause hints =>
    let lits := clause.toList.map decodeLit
    if checkHints db lits hints.toList then
      .ok (db.set trieFuel id (some lits))
    else .failed
  | .del ids =>
    .ok (delIds db ids.toList)
  | .addRat _ _ _ _ _ => .failed

private theorem checkOneAction_sound (σ : Nat → Bool) (db : PTrie (List (Nat × Bool)))
    (hdb : ∀ k c, db.get trieFuel k = some c → evalLits σ c = true) (act : IntAction) :
    match checkOneAction db act with
    | .refuted => False
    | .ok db' => ∀ k c, db'.get trieFuel k = some c → evalLits σ c = true
    | .failed => True := by
  cases act with
  | addEmpty id hints =>
    dsimp only [checkOneAction]
    by_cases hr : checkHints db [] hints.toList = true
    · simp only [hr, ↓reduceIte]
      exact checkHints_sound σ db hdb hints.toList [] (by simp) hr
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
  | addRup id clause hints =>
    dsimp only [checkOneAction]
    by_cases hrup : checkHints db (clause.toList.map decodeLit) hints.toList = true
    · simp only [hrup, ↓reduceIte]
      have hcsat : evalLits σ (clause.toList.map decodeLit) = true := by
        cases hev : evalLits σ (clause.toList.map decodeLit)
        · exfalso
          have hfals : ∀ p ∈ clause.toList.map decodeLit, σ p.1 = !p.2 := by
            intro p hp
            cases h1' : σ p.1 <;> cases h2' : p.2
            · exfalso
              have ht : evalLits σ (clause.toList.map decodeLit) = true :=
                (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
              rw [ht] at hev; cases hev
            · rfl
            · rfl
            · exfalso
              have ht : evalLits σ (clause.toList.map decodeLit) = true :=
                (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
              rw [ht] at hev; cases hev
          exact checkHints_sound σ db hdb hints.toList (clause.toList.map decodeLit) hfals hrup
        · rfl
      intro k' c' hget'
      rcases PTrie.get_set_cases trieFuel db id k' (some (clause.toList.map decodeLit)) with
        heq | heq
      · rw [heq] at hget'; injection hget' with hceq; subst hceq; exact hcsat
      · rw [heq] at hget'; exact hdb k' c' hget'
    · simp only [hrup, Bool.false_eq_true, ↓reduceIte]
  | del ids =>
    exact delIds_sound σ ids.toList db hdb
  | addRat _ _ _ _ _ =>
    trivial

/-- Execute a `BinTree` of LRAT actions in-order against `db` (kernel recursion depth equals
tree height). -/
def checkActionsTree (db : PTrie (List (Nat × Bool))) : BinTree IntAction → StepResult
  | .empty => .ok db
  | .leaf act => checkOneAction db act
  | .node l r =>
    match checkActionsTree db l with
    | .refuted => .refuted
    | .failed => .failed
    | .ok db₁ => checkActionsTree db₁ r

private theorem checkActionsTree_sound (σ : Nat → Bool) :
    ∀ (t : BinTree IntAction) (db : PTrie (List (Nat × Bool))),
      (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
      match checkActionsTree db t with
      | .refuted => False
      | .ok db' => ∀ k c, db'.get trieFuel k = some c → evalLits σ c = true
      | .failed => True
  | .empty, _, hdb => hdb
  | .leaf act, db, hdb => checkOneAction_sound σ db hdb act
  | .node l r, db, hdb => by
    dsimp only [checkActionsTree]
    have hleft := checkActionsTree_sound σ l db hdb
    cases hres : checkActionsTree db l with
    | refuted => rw [hres] at hleft; exact hleft
    | failed => trivial
    | ok db₁ =>
      rw [hres] at hleft
      exact checkActionsTree_sound σ r db₁ hleft

/-- Predicate holding when every leaf of a `BinTree` satisfies `P`. -/
def BinTree.All.{u} {α : Type u} (P : α → Prop) : BinTree α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => l.All P ∧ r.All P

/-- Kernel-reducible LRAT RUP checker on balanced `BinTree` clauses and proof steps. -/
def checkProofTree (proof : BinTree IntAction) (clauses : BinTree (List (Nat × Bool))) : Bool :=
  match checkActionsTree (initDbTree .leaf 1 clauses).1 proof with
  | .refuted => true
  | _ => false

/-- **Soundness of `checkProofTree`**: if every leaf clause of `clauses` evaluates to `true` under
`σ`, then `checkProofTree proof clauses` cannot return `true`. -/
theorem checkProofTree_sound (proof : BinTree IntAction) (clauses : BinTree (List (Nat × Bool)))
    (hcheck : checkProofTree proof clauses = true) (σ : Nat → Bool)
    (hsat : clauses.All (fun c => evalLits σ c = true)) : False := by
  have hdb : ∀ k c, (initDbTree .leaf 1 clauses).1.get trieFuel k = some c →
      evalLits σ c = true := by
    have hrec : ∀ (t : BinTree (List (Nat × Bool))) (db : PTrie (List (Nat × Bool))) (nid : Nat),
        (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
        t.All (fun c => evalLits σ c = true) →
        ∀ k c, (initDbTree db nid t).1.get trieFuel k = some c → evalLits σ c = true := by
      intro t
      induction t with
      | empty => intro db nid hdb _ k c hget; exact hdb k c hget
      | leaf c₀ =>
        intro db nid hdb hc₀ k c hget
        simp only [initDbTree] at hget
        rcases PTrie.get_set_cases trieFuel db nid k (some c₀) with heq | heq
        · rw [heq] at hget; injection hget with hceq; subst hceq; exact hc₀
        · rw [heq] at hget; exact hdb k c hget
      | node l r ihl ihr =>
        intro db nid hdb hlr k c hget
        simp only [initDbTree] at hget
        have hdb₁ := ihl db nid hdb hlr.1
        exact ihr _ _ hdb₁ hlr.2 k c hget
    exact hrec clauses .leaf 1 (fun _ _ h => by simp [PTrie.get_leaf] at h) hsat
  have hrun := checkActionsTree_sound σ proof (initDbTree .leaf 1 clauses).1 hdb
  dsimp only [checkProofTree] at hcheck
  cases hres : checkActionsTree (initDbTree .leaf 1 clauses).1 proof with
  | refuted => rw [hres] at hrun; exact hrun
  | ok _ => rw [hres] at hcheck; cases hcheck
  | failed => rw [hres] at hcheck; cases hcheck

/-- Assignment-trie depth (`2^12 = 4096` variables). -/
def assignFuel : Nat := 12

/-- Reduce a clause `c` against partial assignment `assign : PTrie (Nat × Bool)` (where
`assign.get assignFuel v = some (v', b)` implies `σ v' = b`). Kernel depth `≤ c.length + 12`. -/
def reduceClauseTrie (assign : PTrie (Nat × Bool)) :
    List (Nat × Bool) → Option (Nat × Bool) → RedRes
  | [], none => .conflict
  | [], some u => .unit u
  | (v, b) :: rest, acc =>
    match assign.get assignFuel v with
    | some (v', val) =>
      if v' == v && val == !b then reduceClauseTrie assign rest acc
      else
        match acc with
        | none => reduceClauseTrie assign rest (some (v, b))
        | some u =>
          if u == (v, b) then reduceClauseTrie assign rest (some u)
          else .nonUnit
    | none =>
      match acc with
      | none => reduceClauseTrie assign rest (some (v, b))
      | some u =>
        if u == (v, b) then reduceClauseTrie assign rest (some u)
        else .nonUnit

private theorem reduceClauseTrie_sound (σ : Nat → Bool) (assign : PTrie (Nat × Bool))
    (hassign : ∀ k v b, assign.get assignFuel k = some (v, b) → σ v = b) :
    ∀ (c : List (Nat × Bool)) (acc : Option (Nat × Bool)),
      (evalLits σ c = true ∨ ∃ u, acc = some u ∧ σ u.1 = u.2) →
      match reduceClauseTrie assign c acc with
      | .conflict => False
      | .unit u => σ u.1 = u.2
      | .nonUnit => True
  | [], none, h => by
    rcases h with h | ⟨_, h, _⟩
    · simp [evalLits] at h
    · cases h
  | [], some u, h => by
    rcases h with h | ⟨u', hu, hσ⟩
    · simp [evalLits] at h
    · cases hu; exact hσ
  | (v, b) :: rest, acc, h => by
    have hstep_keep :
        match (match acc with
          | none => reduceClauseTrie assign rest (some (v, b))
          | some u => if u == (v, b) then reduceClauseTrie assign rest (some u) else .nonUnit) with
        | .conflict => False
        | .unit u => σ u.1 = u.2
        | .nonUnit => True := by
      cases acc with
      | none =>
        have h' : evalLits σ rest = true ∨ ∃ u, some (v, b) = some u ∧ σ u.1 = u.2 := by
          rcases h with h | ⟨_, h, _⟩
          · simp only [evalLits, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with heq | hrest
            · exact Or.inr ⟨(v, b), rfl, heq⟩
            · exact Or.inl hrest
          · cases h
        exact reduceClauseTrie_sound σ assign hassign rest (some (v, b)) h'
      | some u =>
        by_cases hul : u == (v, b)
        · simp only [hul, ↓reduceIte]
          have huleq : u = (v, b) := beq_iff_eq.mp hul
          have h' : evalLits σ rest = true ∨ ∃ u', some u = some u' ∧ σ u'.1 = u'.2 := by
            rcases h with h | h
            · simp only [evalLits, Bool.or_eq_true, beq_iff_eq] at h
              rcases h with heq | hrest
              · exact Or.inr ⟨u, rfl, huleq ▸ heq⟩
              · exact Or.inl hrest
            · exact Or.inr h
          exact reduceClauseTrie_sound σ assign hassign rest (some u) h'
        · simp [hul]
    simp only [reduceClauseTrie]
    cases hget : assign.get assignFuel v with
    | none => exact hstep_keep
    | some p =>
      rcases p with ⟨v', val⟩
      dsimp only
      by_cases hf : (v' == v && val == !b) = true
      · simp only [hf, ↓reduceIte]
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hf
        have hval : σ v = !b := hf.1 ▸ (hassign v v' val hget).trans hf.2
        have h' : evalLits σ rest = true ∨ ∃ u, acc = some u ∧ σ u.1 = u.2 := by
          rcases h with h | h
          · simp only [evalLits, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with heq | hrest
            · rw [hval] at heq; cases b <;> simp at heq
            · exact Or.inl hrest
          · exact Or.inr h
        exact reduceClauseTrie_sound σ assign hassign rest acc h'
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact hstep_keep

/-- Seed an assignment trie with the negations of all literals in a clause `c`. -/
def seedAssign : PTrie (Nat × Bool) → List (Nat × Bool) → PTrie (Nat × Bool)
  | t, [] => t
  | t, (v, b) :: rest => seedAssign (t.set assignFuel v (some (v, !b))) rest

private theorem seedAssign_sound (σ : Nat → Bool) :
    ∀ (c : List (Nat × Bool)) (t : PTrie (Nat × Bool)),
      (∀ k v b, t.get assignFuel k = some (v, b) → σ v = b) →
      (∀ p ∈ c, σ p.1 = !p.2) →
      ∀ k v b, (seedAssign t c).get assignFuel k = some (v, b) → σ v = b
  | [], t, ht, _, k, v, b, hget => ht k v b hget
  | (v₀, b₀) :: rest, t, ht, hc, k, v, b, hget => by
    apply seedAssign_sound σ rest (t.set assignFuel v₀ (some (v₀, !b₀))) _
      (fun p hp => hc p (List.mem_cons_of_mem _ hp)) k v b hget
    intro k' v' b' hget'
    rcases PTrie.get_set_cases assignFuel t v₀ k' (some (v₀, !b₀)) with heq | heq
    · rw [heq] at hget'
      injection hget' with hpair
      have h1 := (Prod.mk.inj hpair).1
      have h2 := (Prod.mk.inj hpair).2
      subst h1; subst h2
      exact hc (v₀, b₀) List.mem_cons_self
    · rw [heq] at hget'; exact ht k' v' b' hget'

/-- Outcome of running a `BinTree Nat` of RUP hints against `assign`. -/
inductive HintRes where
  /-- Conflict reached (clause proved RUP). -/
  | conflict
  /-- Unit propagations succeeded with updated assignment trie. -/
  | cont (assign : PTrie (Nat × Bool))
  /-- Hint verification failed. -/
  | failed

/-- Verify a balanced `BinTree Nat` of RUP hints in logarithmic kernel recursion depth. -/
def checkHintsTree (db : PTrie (List (Nat × Bool))) (assign : PTrie (Nat × Bool)) :
    BinTree Nat → HintRes
  | .empty => .cont assign
  | .leaf hid =>
    match db.get trieFuel hid with
    | none => .failed
    | some hc =>
      match reduceClauseTrie assign hc none with
      | .conflict => .conflict
      | .unit (v, b) => .cont (assign.set assignFuel v (some (v, b)))
      | .nonUnit => .failed
  | .node l r =>
    match checkHintsTree db assign l with
    | .conflict => .conflict
    | .failed => .failed
    | .cont assign₁ => checkHintsTree db assign₁ r

private theorem checkHintsTree_sound (σ : Nat → Bool) (db : PTrie (List (Nat × Bool)))
    (hdb : ∀ k c, db.get trieFuel k = some c → evalLits σ c = true) :
    ∀ (t : BinTree Nat) (assign : PTrie (Nat × Bool)),
      (∀ k v b, assign.get assignFuel k = some (v, b) → σ v = b) →
      match checkHintsTree db assign t with
      | .conflict => False
      | .cont assign' => ∀ k v b, assign'.get assignFuel k = some (v, b) → σ v = b
      | .failed => True
  | .empty, _, hassign => hassign
  | .leaf hid, assign, hassign => by
    dsimp only [checkHintsTree]
    cases hget : db.get trieFuel hid with
    | none => trivial
    | some hc =>
      dsimp only
      have hcsat := hdb hid hc hget
      have hred := reduceClauseTrie_sound σ assign hassign hc none (Or.inl hcsat)
      cases hr : reduceClauseTrie assign hc none with
      | conflict => rw [hr] at hred; exact hred
      | nonUnit => trivial
      | unit u =>
        rw [hr] at hred
        rcases u with ⟨v₀, b₀⟩
        dsimp only
        intro k' v' b' hget'
        rcases PTrie.get_set_cases assignFuel assign v₀ k' (some (v₀, b₀)) with heq | heq
        · rw [heq] at hget'
          injection hget' with hpair
          have h1 := (Prod.mk.inj hpair).1
          have h2 := (Prod.mk.inj hpair).2
          subst h1; subst h2; exact hred
        · rw [heq] at hget'; exact hassign k' v' b' hget'
  | .node l r, assign, hassign => by
    dsimp only [checkHintsTree]
    have hleft := checkHintsTree_sound σ db hdb l assign hassign
    cases hres : checkHintsTree db assign l with
    | conflict => rw [hres] at hleft; exact hleft
    | failed => trivial
    | cont assign₁ =>
      rw [hres] at hleft
      exact checkHintsTree_sound σ db hdb r assign₁ hleft

/-- Pure-RUP LRAT action with pre-decoded literals and balanced `BinTree Nat` hints for
logarithmic-depth kernel verification. -/
inductive TreeAction where
  /-- Derive the empty clause using balanced hint tree `hints`. -/
  | addEmpty (hints : BinTree Nat)
  /-- Derive RUP clause `clause` with ID `id` using balanced hint tree `hints`. -/
  | addRup (id : Nat) (clause : List (Nat × Bool)) (hints : BinTree Nat)

/-- Check one `TreeAction` against `db`. -/
def checkOneTreeAction (db : PTrie (List (Nat × Bool))) : TreeAction → StepResult
  | .addEmpty hints =>
    match checkHintsTree db .leaf hints with
    | .conflict => .refuted
    | _ => .failed
  | .addRup id lits hints =>
    match checkHintsTree db (seedAssign .leaf lits) hints with
    | .conflict => .ok (db.set trieFuel id (some lits))
    | _ => .failed

private theorem checkOneTreeAction_sound (σ : Nat → Bool) (db : PTrie (List (Nat × Bool)))
    (hdb : ∀ k c, db.get trieFuel k = some c → evalLits σ c = true) (act : TreeAction) :
    match checkOneTreeAction db act with
    | .refuted => False
    | .ok db' => ∀ k c, db'.get trieFuel k = some c → evalLits σ c = true
    | .failed => True := by
  cases act with
  | addEmpty hints =>
    dsimp only [checkOneTreeAction]
    have hrun := checkHintsTree_sound σ db hdb hints .leaf
      (fun _ _ _ h => by simp [PTrie.get_leaf] at h)
    cases hres : checkHintsTree db .leaf hints with
    | conflict => rw [hres] at hrun; exact hrun
    | cont _ => trivial
    | failed => trivial
  | addRup id lits hints =>
    dsimp only [checkOneTreeAction]
    cases hres : checkHintsTree db (seedAssign .leaf lits) hints with
    | cont _ => trivial
    | failed => trivial
    | conflict =>
      have hcsat : evalLits σ lits = true := by
        cases hev : evalLits σ lits
        · exfalso
          have hfals : ∀ p ∈ lits, σ p.1 = !p.2 := by
            intro p hp
            cases h1' : σ p.1 <;> cases h2' : p.2
            · exfalso
              have ht : evalLits σ lits = true :=
                (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
              rw [ht] at hev; cases hev
            · rfl
            · rfl
            · exfalso
              have ht : evalLits σ lits = true :=
                (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
              rw [ht] at hev; cases hev
          have hassign := seedAssign_sound σ lits .leaf
            (fun _ _ _ h => by simp [PTrie.get_leaf] at h) hfals
          have hrun := checkHintsTree_sound σ db hdb hints (seedAssign .leaf lits) hassign
          rw [hres] at hrun; exact hrun
        · rfl
      intro k' c' hget'
      rcases PTrie.get_set_cases trieFuel db id k' (some lits) with heq | heq
      · rw [heq] at hget'; injection hget' with hceq; subst hceq; exact hcsat
      · rw [heq] at hget'; exact hdb k' c' hget'

/-- Execute a `BinTree TreeAction` in-order (logarithmic depth). -/
def checkTreeActionsFast (db : PTrie (List (Nat × Bool))) : BinTree TreeAction → StepResult
  | .empty => .ok db
  | .leaf act => checkOneTreeAction db act
  | .node l r =>
    match checkTreeActionsFast db l with
    | .refuted => .refuted
    | .failed => .failed
    | .ok db₁ => checkTreeActionsFast db₁ r

private theorem checkTreeActionsFast_sound (σ : Nat → Bool) :
    ∀ (t : BinTree TreeAction) (db : PTrie (List (Nat × Bool))),
      (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
      match checkTreeActionsFast db t with
      | .refuted => False
      | .ok db' => ∀ k c, db'.get trieFuel k = some c → evalLits σ c = true
      | .failed => True
  | .empty, _, hdb => hdb
  | .leaf act, db, hdb => checkOneTreeAction_sound σ db hdb act
  | .node l r, db, hdb => by
    dsimp only [checkTreeActionsFast]
    have hleft := checkTreeActionsFast_sound σ l db hdb
    cases hres : checkTreeActionsFast db l with
    | refuted => rw [hres] at hleft; exact hleft
    | failed => trivial
    | ok db₁ =>
      rw [hres] at hleft
      exact checkTreeActionsFast_sound σ r db₁ hleft

/-- Fully logarithmic-depth kernel LRAT RUP checker on balanced `BinTree` clauses and
`TreeAction` proofs (no linear list scans in hints or assignments). -/
def checkProofFast (proof : BinTree TreeAction) (clauses : BinTree (List (Nat × Bool))) : Bool :=
  match checkTreeActionsFast (initDbTree .leaf 1 clauses).1 proof with
  | .refuted => true
  | _ => false

/-- **Soundness of `checkProofFast`**: if every leaf clause of `clauses` evaluates to `true` under
`σ`, then `checkProofFast proof clauses` cannot return `true`. -/
theorem checkProofFast_sound (proof : BinTree TreeAction) (clauses : BinTree (List (Nat × Bool)))
    (hcheck : checkProofFast proof clauses = true) (σ : Nat → Bool)
    (hsat : clauses.All (fun c => evalLits σ c = true)) : False := by
  have hdb : ∀ k c, (initDbTree .leaf 1 clauses).1.get trieFuel k = some c →
      evalLits σ c = true := by
    have hrec : ∀ (t : BinTree (List (Nat × Bool))) (db : PTrie (List (Nat × Bool))) (nid : Nat),
        (∀ k c, db.get trieFuel k = some c → evalLits σ c = true) →
        t.All (fun c => evalLits σ c = true) →
        ∀ k c, (initDbTree db nid t).1.get trieFuel k = some c → evalLits σ c = true := by
      intro t
      induction t with
      | empty => intro db nid hdb _ k c hget; exact hdb k c hget
      | leaf c₀ =>
        intro db nid hdb hc₀ k c hget
        simp only [initDbTree] at hget
        rcases PTrie.get_set_cases trieFuel db nid k (some c₀) with heq | heq
        · rw [heq] at hget; injection hget with hceq; subst hceq; exact hc₀
        · rw [heq] at hget; exact hdb k c hget
      | node l r ihl ihr =>
        intro db nid hdb hlr k c hget
        simp only [initDbTree] at hget
        have hdb₁ := ihl db nid hdb hlr.1
        exact ihr _ _ hdb₁ hlr.2 k c hget
    exact hrec clauses .leaf 1 (fun _ _ h => by simp [PTrie.get_leaf] at h) hsat
  have hrun := checkTreeActionsFast_sound σ proof (initDbTree .leaf 1 clauses).1 hdb
  dsimp only [checkProofFast] at hcheck
  cases hres : checkTreeActionsFast (initDbTree .leaf 1 clauses).1 proof with
  | refuted => rw [hres] at hrun; exact hrun
  | ok _ => rw [hres] at hcheck; cases hcheck
  | failed => rw [hres] at hcheck; cases hcheck

/-- Merge two `PTrie`s (left-biased on colliding keys) for logarithmic kernel thunk depth. -/
def PTrie.merge.{u} {α : Type u} : PTrie α → PTrie α → PTrie α
  | .leaf, t => t
  | t, .leaf => t
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂ =>
    .node (v₁.or v₂) (PTrie.merge l₁ l₂) (PTrie.merge r₁ r₂)

/-- Every lookup in `PTrie.merge t₁ t₂` returns either the lookup in `t₁` or the lookup in `t₂`. -/
theorem PTrie.get_merge_cases.{u} {α : Type u} :
    ∀ (fuel : Nat) (t₁ t₂ : PTrie α) (k : Nat),
      (t₁.merge t₂).get fuel k = t₁.get fuel k ∨
      (t₁.merge t₂).get fuel k = t₂.get fuel k
  | _, .leaf, _, _ => Or.inr rfl
  | _, .node _ _ _, .leaf, _ => Or.inl rfl
  | 0, .node v₁ _ _, .node v₂ _ _, _ => by
    cases v₁ <;> simp [PTrie.merge, PTrie.get]
  | fuel + 1, .node v₁ l₁ r₁, .node v₂ l₂ r₂, k => by
    simp only [PTrie.merge, PTrie.get]
    by_cases hk0 : k == 0
    · simp only [hk0, ↓reduceIte]
      cases v₁ <;> simp
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hk1 : k % 2 == 1
      · simp only [hk1, ↓reduceIte]
        exact PTrie.get_merge_cases fuel l₁ l₂ (k / 2)
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
        exact PTrie.get_merge_cases fuel r₁ r₂ (k / 2)

/-- Number of leaves in a `BinTree`. -/
def BinTree.size.{u} {α : Type u} : BinTree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node l r => l.size + r.size

/-- Build the initial clause `PTrie` using `PTrie.merge` at each internal node, keeping kernel
thunk depth bounded by the height of the `BinTree` (`≤ 13` for `4179` clauses). -/
def initDbMerge (startId : Nat) : BinTree (List (Nat × Bool)) → PTrie (List (Nat × Bool))
  | .empty => .leaf
  | .leaf c => PTrie.leaf.set trieFuel startId (some c)
  | .node l r => PTrie.merge (initDbMerge startId l) (initDbMerge (startId + l.size) r)

private theorem initDbMerge_sound (σ : Nat → Bool) :
    ∀ (t : BinTree (List (Nat × Bool))) (startId : Nat),
      t.All (fun c => evalLits σ c = true) →
      ∀ k c, (initDbMerge startId t).get trieFuel k = some c → evalLits σ c = true
  | .empty, _, _, k, _, hget => by simp [initDbMerge, PTrie.get_leaf] at hget
  | .leaf c₀, startId, hc₀, k, c, hget => by
    simp only [initDbMerge] at hget
    rcases PTrie.get_set_cases trieFuel .leaf startId k (some c₀) with heq | heq
    · rw [heq] at hget; injection hget with hceq; subst hceq; exact hc₀
    · rw [heq, PTrie.get_leaf] at hget; cases hget
  | .node l r, startId, hlr, k, c, hget => by
    simp only [initDbMerge] at hget
    rcases PTrie.get_merge_cases trieFuel (initDbMerge startId l)
        (initDbMerge (startId + l.size) r) k with heq | heq
    · rw [heq] at hget; exact initDbMerge_sound σ l startId hlr.1 k c hget
    · rw [heq] at hget; exact initDbMerge_sound σ r (startId + l.size) hlr.2 k c hget

/-- Layered clause database: a short list of independent `PTrie`s (one base + one per proof
shard) so no single `PTrie` accumulates more than ~160 sequential `PTrie.set` thunks. -/
def lookupLayers (layers : List (PTrie (List (Nat × Bool)))) (hid : Nat) :
    Option (List (Nat × Bool)) :=
  match layers with
  | [] => none
  | t :: rest =>
    match t.get trieFuel hid with
    | some c => some c
    | none => lookupLayers rest hid

private theorem lookupLayers_sound (σ : Nat → Bool) :
    ∀ (layers : List (PTrie (List (Nat × Bool)))),
      (∀ t ∈ layers, ∀ k c, t.get trieFuel k = some c → evalLits σ c = true) →
      ∀ hid c, lookupLayers layers hid = some c → evalLits σ c = true
  | [], _, _, _, h => by simp [lookupLayers] at h
  | t :: rest, hlayers, hid, c, h => by
    simp only [lookupLayers] at h
    cases hget : t.get trieFuel hid with
    | some c' =>
      rw [hget] at h; injection h with heq; subst heq
      exact hlayers t List.mem_cons_self hid c' hget
    | none =>
      rw [hget] at h
      exact lookupLayers_sound σ rest (fun u hu => hlayers u (List.mem_cons_of_mem _ hu)) hid c h

/-- Verify a balanced `BinTree Nat` of RUP hints against a layered clause database. -/
def checkHintsLayered (layers : List (PTrie (List (Nat × Bool))))
    (assign : PTrie (Nat × Bool)) : BinTree Nat → HintRes
  | .empty => .cont assign
  | .leaf hid =>
    match lookupLayers layers hid with
    | none => .failed
    | some hc =>
      match reduceClauseTrie assign hc none with
      | .conflict => .conflict
      | .unit (v, b) => .cont (assign.set assignFuel v (some (v, b)))
      | .nonUnit => .failed
  | .node l r =>
    match checkHintsLayered layers assign l with
    | .conflict => .conflict
    | .failed => .failed
    | .cont assign₁ => checkHintsLayered layers assign₁ r

private theorem checkHintsLayered_sound (σ : Nat → Bool)
    (layers : List (PTrie (List (Nat × Bool))))
    (hlayers : ∀ t ∈ layers, ∀ k c, t.get trieFuel k = some c → evalLits σ c = true) :
    ∀ (t : BinTree Nat) (assign : PTrie (Nat × Bool)),
      (∀ k v b, assign.get assignFuel k = some (v, b) → σ v = b) →
      match checkHintsLayered layers assign t with
      | .conflict => False
      | .cont assign' => ∀ k v b, assign'.get assignFuel k = some (v, b) → σ v = b
      | .failed => True
  | .empty, _, hassign => hassign
  | .leaf hid, assign, hassign => by
    dsimp only [checkHintsLayered]
    cases hget : lookupLayers layers hid with
    | none => trivial
    | some hc =>
      dsimp only
      have hcsat := lookupLayers_sound σ layers hlayers hid hc hget
      have hred := reduceClauseTrie_sound σ assign hassign hc none (Or.inl hcsat)
      cases hr : reduceClauseTrie assign hc none with
      | conflict => rw [hr] at hred; exact hred
      | nonUnit => trivial
      | unit u =>
        rw [hr] at hred
        rcases u with ⟨v₀, b₀⟩
        dsimp only
        intro k' v' b' hget'
        rcases PTrie.get_set_cases assignFuel assign v₀ k' (some (v₀, b₀)) with heq | heq
        · rw [heq] at hget'
          injection hget' with hpair
          have h1 := (Prod.mk.inj hpair).1
          have h2 := (Prod.mk.inj hpair).2
          subst h1; subst h2; exact hred
        · rw [heq] at hget'; exact hassign k' v' b' hget'
  | .node l r, assign, hassign => by
    dsimp only [checkHintsLayered]
    have hleft := checkHintsLayered_sound σ layers hlayers l assign hassign
    cases hres : checkHintsLayered layers assign l with
    | conflict => rw [hres] at hleft; exact hleft
    | failed => trivial
    | cont assign₁ =>
      rw [hres] at hleft
      exact checkHintsLayered_sound σ layers hlayers r assign₁ hleft

/-- Execute one shard of `TreeAction`s, reading from `cur :: baseLayers` and writing only to
`cur`. -/
def checkShard (baseLayers : List (PTrie (List (Nat × Bool))))
    (cur : PTrie (List (Nat × Bool))) : BinTree TreeAction → StepResult
  | .empty => .ok cur
  | .leaf (.addEmpty hints) =>
    match checkHintsLayered (cur :: baseLayers) .leaf hints with
    | .conflict => .refuted
    | _ => .failed
  | .leaf (.addRup id lits hints) =>
    match checkHintsLayered (cur :: baseLayers) (seedAssign .leaf lits) hints with
    | .conflict => .ok (cur.set trieFuel id (some lits))
    | _ => .failed
  | .node l r =>
    match checkShard baseLayers cur l with
    | .refuted => .refuted
    | .failed => .failed
    | .ok cur₁ => checkShard baseLayers cur₁ r

private theorem checkShard_sound (σ : Nat → Bool)
    (baseLayers : List (PTrie (List (Nat × Bool))))
    (hbase : ∀ t ∈ baseLayers, ∀ k c, t.get trieFuel k = some c → evalLits σ c = true) :
    ∀ (t : BinTree TreeAction) (cur : PTrie (List (Nat × Bool))),
      (∀ k c, cur.get trieFuel k = some c → evalLits σ c = true) →
      match checkShard baseLayers cur t with
      | .refuted => False
      | .ok cur' => ∀ k c, cur'.get trieFuel k = some c → evalLits σ c = true
      | .failed => True
  | .empty, _, hcur => hcur
  | .leaf (.addEmpty hints), cur, hcur => by
    dsimp only [checkShard]
    have hlayers :
        ∀ t ∈ cur :: baseLayers, ∀ k c, t.get trieFuel k = some c → evalLits σ c = true := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hcur
      · exact hbase t ht'
    have hrun := checkHintsLayered_sound σ (cur :: baseLayers) hlayers hints .leaf
      (fun _ _ _ h => by simp [PTrie.get_leaf] at h)
    cases hres : checkHintsLayered (cur :: baseLayers) .leaf hints with
    | conflict => rw [hres] at hrun; exact hrun
    | cont _ => trivial
    | failed => trivial
  | .leaf (.addRup id lits hints), cur, hcur => by
    dsimp only [checkShard]
    have hlayers :
        ∀ t ∈ cur :: baseLayers, ∀ k c, t.get trieFuel k = some c → evalLits σ c = true := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hcur
      · exact hbase t ht'
    cases hres : checkHintsLayered (cur :: baseLayers) (seedAssign .leaf lits) hints with
    | cont _ => trivial
    | failed => trivial
    | conflict =>
      have hcsat : evalLits σ lits = true := by
        cases hev : evalLits σ lits
        · exfalso
          have hfals : ∀ p ∈ lits, σ p.1 = !p.2 := by
            intro p hp
            cases h1' : σ p.1 <;> cases h2' : p.2
            · exfalso
              have ht : evalLits σ lits = true :=
                (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
              rw [ht] at hev; cases hev
            · rfl
            · rfl
            · exfalso
              have ht : evalLits σ lits = true :=
                (evalLits_eq_true_iff σ _).mpr ⟨p, hp, by rw [h1', h2']⟩
              rw [ht] at hev; cases hev
          have hassign := seedAssign_sound σ lits .leaf
            (fun _ _ _ h => by simp [PTrie.get_leaf] at h) hfals
          have hrun := checkHintsLayered_sound σ (cur :: baseLayers) hlayers hints
            (seedAssign .leaf lits) hassign
          rw [hres] at hrun; exact hrun
        · rfl
      intro k' c' hget'
      rcases PTrie.get_set_cases trieFuel cur id k' (some lits) with heq | heq
      · rw [heq] at hget'; injection hget' with hceq; subst hceq; exact hcsat
      · rw [heq] at hget'; exact hcur k' c' hget'
  | .node l r, cur, hcur => by
    dsimp only [checkShard]
    have hleft := checkShard_sound σ baseLayers hbase l cur hcur
    cases hres : checkShard baseLayers cur l with
    | refuted => rw [hres] at hleft; exact hleft
    | failed => trivial
    | ok cur₁ =>
      rw [hres] at hleft
      exact checkShard_sound σ baseLayers hbase r cur₁ hleft

/-- Execute a list of proof shards sequentially, opening a fresh `PTrie` layer per shard. -/
def checkShards (layers : List (PTrie (List (Nat × Bool)))) :
    List (BinTree TreeAction) → Bool
  | [] => false
  | s :: rest =>
    match checkShard layers .leaf s with
    | .refuted => true
    | .failed => false
    | .ok cur => checkShards (cur :: layers) rest

private theorem checkShards_sound (σ : Nat → Bool) :
    ∀ (shards : List (BinTree TreeAction)) (layers : List (PTrie (List (Nat × Bool)))),
      (∀ t ∈ layers, ∀ k c, t.get trieFuel k = some c → evalLits σ c = true) →
      checkShards layers shards = true → False
  | [], _, _, h => by simp [checkShards] at h
  | s :: rest, layers, hlayers, h => by
    simp only [checkShards] at h
    have hrun := checkShard_sound σ layers hlayers s .leaf
      (fun _ _ h0 => by simp [PTrie.get_leaf] at h0)
    cases hres : checkShard layers .leaf s with
    | refuted => rw [hres] at hrun; exact hrun
    | failed => rw [hres] at h; cases h
    | ok cur =>
      rw [hres] at hrun h
      refine checkShards_sound σ rest (cur :: layers) ?_ h
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hrun
      · exact hlayers t ht'

/-- Layered shallow-thunk kernel LRAT checker: builds the base database with `initDbMerge`
(depth `≤ 13`) and runs each shard in its own fresh `PTrie` layer (depth `≤ 160`). -/
def checkProofShards (shards : List (BinTree TreeAction))
    (clauses : BinTree (List (Nat × Bool))) : Bool :=
  checkShards [initDbMerge 1 clauses] shards

/-- **Soundness of `checkProofShards`**. -/
theorem checkProofShards_sound (shards : List (BinTree TreeAction))
    (clauses : BinTree (List (Nat × Bool)))
    (hcheck : checkProofShards shards clauses = true) (σ : Nat → Bool)
    (hsat : clauses.All (fun c => evalLits σ c = true)) : False :=
  checkShards_sound σ shards [initDbMerge 1 clauses]
    (fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht
      exact initDbMerge_sound σ clauses 1 hsat)
    hcheck

end Units0.Proved.KernelLRAT
