/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.Fibres
import Collision.Units
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic-Zero Ternary Signed-Unit SAT/LRAT and Positive-Witness Soundness

This module proves the two soundness theorems for the characteristic-zero ternary signed-unit
SAT/LRAT pipeline frozen in `Statement.lean`:

* `Units0.Proved.no_signedUnit_of_lrat`: if `Std.Tactic.BVDecide.LRAT.check` accepts an LRAT proof
  for `encodeSignedUnitCNF 1 (· * ·) le S T`, then over every commutative ring `R` of
  characteristic `0`, no nontrivial ternary unit in `R[G]` has supports inside `S` and `T`.
* `Units0.Proved.checkSignedUnit_sound`: any sparse integral unit witness accepted by
  `checkSignedUnit` refutes `Collision.HasTrivialUnits R G` over every nontrivial ring `R` of
  characteristic `0`.

We also include the universal two-sided unit-support CNF encoder `encodeUniv2CNF` and its LRAT
soundness theorem `no_unit_of_lrat_univ2` (reusing `Units0.computeFibres`) for certifying
all-domain unit-freedom of `H4.h4Ball 2`.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra Std.Sat Units0

/-! ### Exact unary cardinality counter `exactCountCNF` soundness -/

/-- Number of literals in `lits` satisfied by `σ`. -/
private def countTrue (σ : Nat → Bool) (lits : List (Nat × Bool)) : Nat :=
  (lits.filter fun l => σ l.1 == l.2).length

private lemma countTrue_cons (σ : Nat → Bool) (l : Nat × Bool) (rest : List (Nat × Bool)) :
    countTrue σ (l :: rest) = (if σ l.1 = l.2 then 1 else 0) + countTrue σ rest := by
  dsimp only [countTrue]
  rw [List.filter_cons]
  by_cases h : σ l.1 = l.2
  · simp [h, Nat.add_comm]
  · simp [h]

private lemma countTrue_congr {σ₁ σ₂ : Nat → Bool} {lits : List (Nat × Bool)}
    (h : ∀ l ∈ lits, σ₁ l.1 = σ₂ l.1) : countTrue σ₁ lits = countTrue σ₂ lits := by
  dsimp only [countTrue]
  congr 1
  refine List.filter_congr fun l hl => ?_
  rw [h l hl]

private lemma lookup_cons_lt {k j v : Nat} {row : List (Nat × Nat)}
    (h : k ≠ j) : ((j, v) :: row).lookup k = row.lookup k := by
  simp [List.lookup, beq_false_of_ne h]

/-- Specification of a DP row `row` recording `≥ k` for `1 ≤ k ≤ bound` on a prefix with `cnt`
true literals. -/
private def RowSpec (σ : Nat → Bool) (nv bound cnt : Nat) (row : List (Nat × Nat)) : Prop :=
  (∀ k, 1 ≤ k → k ≤ bound →
    ∃ v, row.lookup k = some v ∧ v < nv ∧ σ v = decide (k ≤ cnt)) ∧
  (∀ k, bound < k → row.lookup k = none)

private lemma rowSpec_mono {σ σ' : Nat → Bool} {nv nv' bound cnt : Nat} {row : List (Nat × Nat)}
    (hnv : nv ≤ nv') (hagree : ∀ v < nv, σ' v = σ v)
    (h : RowSpec σ nv bound cnt row) : RowSpec σ' nv' bound cnt row := by
  refine ⟨fun k hk1 hkb => ?_, h.2⟩
  obtain ⟨v, hlk, hlt, hval⟩ := h.1 k hk1 hkb
  exact ⟨v, hlk, Nat.lt_of_lt_of_le hlt hnv, (hagree v hlt).trans hval⟩

private lemma exactCountRow_spec (lvar : Nat) (lpol : Bool) (prev : List (Nat × Nat))
    (hi prevBound cPrev : Nat) (hcPrev_le : prevBound < hi → cPrev ≤ prevBound)
    (hhi : hi ≤ prevBound + 1)
    (j nv : Nat) (hj1 : 1 ≤ j) (curr : List (Nat × Nat)) (acc : List (CNF.Clause Nat))
    (σ : Nat → Bool) (hlvar : lvar < nv)
    (hprev : RowSpec σ nv prevBound cPrev prev)
    (hcurr : RowSpec σ nv (j - 1) (cPrev + if σ lvar = lpol then 1 else 0) curr)
    (hacc_vars : ∀ c ∈ acc, ClauseVarsLt nv c)
    (hacc_sat : ∀ c ∈ acc, CNF.Clause.eval σ c = true) :
    let res := exactCountRow lvar lpol prev hi j nv curr acc
    nv ≤ res.1 ∧
    (∀ c ∈ res.2.2, ClauseVarsLt res.1 c) ∧
    ∃ σ' : Nat → Bool,
      (∀ v < nv, σ' v = σ v) ∧
      RowSpec σ' res.1 (Nat.max (j - 1) hi) (cPrev + if σ lvar = lpol then 1 else 0) res.2.1 ∧
      (∀ c ∈ res.2.2, CNF.Clause.eval σ' c = true) := by
  -- Induction on `d = hi + 1 - j`
  generalize hd : hi + 1 - j = d
  induction d generalizing j nv curr acc σ with
  | zero =>
    have hgt : j > hi := by omega
    simp only [exactCountRow, hgt, ↓reduceIte]
    have hmax : Nat.max (j - 1) hi = j - 1 := Nat.max_eq_left (by omega)
    rw [hmax]
    exact ⟨le_rfl, hacc_vars, σ, fun _ _ => rfl, hcurr, hacc_sat⟩
  | succ d ih =>
    have hle : ¬ (j > hi) := by omega
    have hjle : j ≤ hi := by omega
    set b : Nat := if σ lvar = lpol then 1 else 0
    set cNext : Nat := cPrev + b
    set σ₁ : Nat → Bool := Function.update σ nv (decide (j ≤ cNext))
    have hagree1 : ∀ v < nv, σ₁ v = σ v := fun v hv =>
      Function.update_of_ne (Nat.ne_of_lt hv) _ _
    have hσ₁_v : σ₁ nv = decide (j ≤ cNext) := Function.update_self nv _ σ
    have hσ₁_l : σ₁ lvar = σ lvar := hagree1 lvar hlvar
    -- Check the new clauses emitted at column `j`
    let prevJ := prev.lookup j
    let prevJm1 := prev.lookup (j - 1)
    let newClauses : List (CNF.Clause Nat) :=
      if j == 1 then
        match prevJ with
        | some pj =>
          [ mkClause [(pj, false), (nv, true)],
            mkClause [(lvar, !lpol), (nv, true)],
            mkClause [(nv, false), (pj, true), (lvar, lpol)] ]
        | none =>
          [ mkClause [(lvar, !lpol), (nv, true)],
            mkClause [(nv, false), (lvar, lpol)] ]
      else
        match prevJ, prevJm1 with
        | some pj, some pjm =>
          [ mkClause [(pj, false), (nv, true)],
            mkClause [(pjm, false), (lvar, !lpol), (nv, true)],
            mkClause [(nv, false), (pj, true), (pjm, true)],
            mkClause [(nv, false), (pj, true), (lvar, lpol)] ]
        | none, some pjm =>
          [ mkClause [(pjm, false), (lvar, !lpol), (nv, true)],
            mkClause [(nv, false), (pjm, true)],
            mkClause [(nv, false), (lvar, lpol)] ]
        | _, none => []
    have hnew_vars : ∀ c ∈ newClauses, ClauseVarsLt (nv + 1) c := by
      dsimp only [newClauses]
      by_cases hj_eq1 : j = 1
      · simp only [hj_eq1, beq_self_eq_true, ↓reduceIte]
        cases hpj : prev.lookup 1 with
        | none =>
          intro c hc
          simp only [prevJ, hj_eq1, hpj, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> apply clauseVarsLt_mkClause <;> intro l hl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl <;> omega
        | some pj =>
          have hpj_lt : pj < nv := by
            by_cases hb1 : 1 ≤ prevBound
            · obtain ⟨v, hlk, hlt, _⟩ := hprev.1 1 le_rfl hb1
              rw [hpj] at hlk; cases hlk; exact hlt
            · have hnone := hprev.2 1 (by omega)
              rw [hnone] at hpj; cases hpj
          intro c hc
          simp only [prevJ, hj_eq1, hpj, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> apply clauseVarsLt_mkClause <;> intro l hl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;> omega
      · have hj_gt1 : 1 < j := by omega
        have hbeq : (j == 1) = false := beq_false_of_ne hj_eq1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hjm1_le : j - 1 ≤ prevBound := by omega
        obtain ⟨pjm, hpjm_lk, hpjm_lt, _⟩ := hprev.1 (j - 1) (by omega) hjm1_le
        cases hpj : prev.lookup j with
        | none =>
          intro c hc
          simp only [prevJ, prevJm1, hpj, hpjm_lk, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> apply clauseVarsLt_mkClause <;> intro l hl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;> omega
        | some pj =>
          have hpj_lt : pj < nv := by
            by_cases hjb : j ≤ prevBound
            · obtain ⟨v, hlk, hlt, _⟩ := hprev.1 j hj1 hjb
              rw [hpj] at hlk; cases hlk; exact hlt
            · have hnone := hprev.2 j (by omega)
              rw [hnone] at hpj; cases hpj
          intro c hc
          simp only [prevJ, prevJm1, hpj, hpjm_lk, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> apply clauseVarsLt_mkClause <;> intro l hl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;> omega
    have hnew_sat : ∀ c ∈ newClauses, CNF.Clause.eval σ₁ c = true := by
      dsimp only [newClauses]
      by_cases hj_eq1 : j = 1
      · simp only [hj_eq1, beq_self_eq_true, ↓reduceIte]
        cases hpj : prev.lookup 1 with
        | none =>
          have hcPrev0 : cPrev = 0 := by
            by_cases hb1 : 1 ≤ prevBound
            · obtain ⟨v, hlk, _, _⟩ := hprev.1 1 le_rfl hb1
              rw [hpj] at hlk; cases hlk
            · have := hcPrev_le (by omega)
              omega
          intro c hc
          simp only [prevJ, hj_eq1, hpj, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rw [eval_mkClause]
          · by_cases hl : σ lvar = lpol
            · refine ⟨(nv, true), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b, hl, hj_eq1]
            · refine ⟨(lvar, !lpol), by simp, ?_⟩
              rw [hσ₁_l]; cases h1 : σ lvar <;> cases lpol <;> simp_all
          · by_cases hl : σ lvar = lpol
            · refine ⟨(lvar, lpol), by simp, hσ₁_l.trans hl⟩
            · refine ⟨(nv, false), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b, hl, hcPrev0, hj_eq1]
        | some pj =>
          have hpj_spec : pj < nv ∧ σ pj = decide (1 ≤ cPrev) := by
            by_cases hb1 : 1 ≤ prevBound
            · obtain ⟨v, hlk, hlt, hval⟩ := hprev.1 1 le_rfl hb1
              rw [hpj] at hlk; cases hlk; exact ⟨hlt, hval⟩
            · have hnone := hprev.2 1 (by omega)
              rw [hnone] at hpj; cases hpj
          have hσ₁_pj : σ₁ pj = decide (1 ≤ cPrev) := (hagree1 pj hpj_spec.1).trans hpj_spec.2
          intro c hc
          simp only [prevJ, hj_eq1, hpj, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> rw [eval_mkClause]
          · by_cases h1 : 1 ≤ cPrev
            · refine ⟨(nv, true), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b, hj_eq1]; omega
            · refine ⟨(pj, false), by simp, ?_⟩
              rw [hσ₁_pj]; simp [h1]
          · by_cases hl : σ lvar = lpol
            · refine ⟨(nv, true), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b, hl, hj_eq1]
            · refine ⟨(lvar, !lpol), by simp, ?_⟩
              rw [hσ₁_l]; cases h1 : σ lvar <;> cases lpol <;> simp_all
          · by_cases h1 : 1 ≤ cPrev
            · refine ⟨(pj, true), by simp, ?_⟩
              rw [hσ₁_pj]; simp [h1]
            · by_cases hl : σ lvar = lpol
              · refine ⟨(lvar, lpol), by simp, hσ₁_l.trans hl⟩
              · refine ⟨(nv, false), by simp, ?_⟩
                rw [hσ₁_v]; simp [cNext, b, hl, hj_eq1]; omega
      · have hj_gt1 : 1 < j := by omega
        have hbeq : (j == 1) = false := beq_false_of_ne hj_eq1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hjm1_le : j - 1 ≤ prevBound := by omega
        obtain ⟨pjm, hpjm_lk, hpjm_lt, hpjm_val⟩ := hprev.1 (j - 1) (by omega) hjm1_le
        have hσ₁_pjm : σ₁ pjm = decide (j - 1 ≤ cPrev) := (hagree1 pjm hpjm_lt).trans hpjm_val
        cases hpj : prev.lookup j with
        | none =>
          have hcPrev_lt : cPrev < j := by
            by_cases hjb : j ≤ prevBound
            · obtain ⟨v, hlk, _, _⟩ := hprev.1 j hj1 hjb
              rw [hpj] at hlk; cases hlk
            · have := hcPrev_le (by omega)
              omega
          intro c hc
          simp only [prevJ, prevJm1, hpj, hpjm_lk, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> rw [eval_mkClause]
          · by_cases h1 : j - 1 ≤ cPrev
            · by_cases hl : σ lvar = lpol
              · refine ⟨(nv, true), by simp, ?_⟩
                rw [hσ₁_v]; simp [cNext, b, hl]; omega
              · refine ⟨(lvar, !lpol), by simp, ?_⟩
                rw [hσ₁_l]; cases h2 : σ lvar <;> cases lpol <;> simp_all
            · refine ⟨(pjm, false), by simp, ?_⟩
              rw [hσ₁_pjm]; simp [h1]
          · by_cases h1 : j - 1 ≤ cPrev
            · refine ⟨(pjm, true), by simp, ?_⟩
              rw [hσ₁_pjm]; simp [h1]
            · refine ⟨(nv, false), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b]; split_ifs <;> omega
          · by_cases hl : σ lvar = lpol
            · refine ⟨(lvar, lpol), by simp, hσ₁_l.trans hl⟩
            · refine ⟨(nv, false), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b, hl]; omega
        | some pj =>
          have hpj_spec : pj < nv ∧ σ pj = decide (j ≤ cPrev) := by
            by_cases hjb : j ≤ prevBound
            · obtain ⟨v, hlk, hlt, hval⟩ := hprev.1 j hj1 hjb
              rw [hpj] at hlk; cases hlk; exact ⟨hlt, hval⟩
            · have hnone := hprev.2 j (by omega)
              rw [hnone] at hpj; cases hpj
          have hσ₁_pj : σ₁ pj = decide (j ≤ cPrev) := (hagree1 pj hpj_spec.1).trans hpj_spec.2
          intro c hc
          simp only [prevJ, prevJm1, hpj, hpjm_lk, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> rw [eval_mkClause]
          · by_cases h1 : j ≤ cPrev
            · refine ⟨(nv, true), by simp, ?_⟩
              rw [hσ₁_v]; simp [cNext, b]; omega
            · refine ⟨(pj, false), by simp, ?_⟩
              rw [hσ₁_pj]; simp [h1]
          · by_cases h1 : j - 1 ≤ cPrev
            · by_cases hl : σ lvar = lpol
              · refine ⟨(nv, true), by simp, ?_⟩
                rw [hσ₁_v]; simp [cNext, b, hl]; omega
              · refine ⟨(lvar, !lpol), by simp, ?_⟩
                rw [hσ₁_l]; cases h2 : σ lvar <;> cases lpol <;> simp_all
            · refine ⟨(pjm, false), by simp, ?_⟩
              rw [hσ₁_pjm]; simp [h1]
          · by_cases h1 : j ≤ cPrev
            · refine ⟨(pj, true), by simp, ?_⟩
              rw [hσ₁_pj]; simp [h1]
            · by_cases h2 : j - 1 ≤ cPrev
              · refine ⟨(pjm, true), by simp, ?_⟩
                rw [hσ₁_pjm]; simp [h2]
              · refine ⟨(nv, false), by simp, ?_⟩
                rw [hσ₁_v]; simp [cNext, b]; split_ifs <;> omega
          · by_cases h1 : j ≤ cPrev
            · refine ⟨(pj, true), by simp, ?_⟩
              rw [hσ₁_pj]; simp [h1]
            · by_cases hl : σ lvar = lpol
              · refine ⟨(lvar, lpol), by simp, hσ₁_l.trans hl⟩
              · refine ⟨(nv, false), by simp, ?_⟩
                rw [hσ₁_v]; simp [cNext, b, hl]; omega
    -- Verify `RowSpec` for `(j, nv) :: curr` under `σ₁`.
    have hcurr1 : RowSpec σ₁ (nv + 1) j cNext ((j, nv) :: curr) := by
      constructor
      · intro k hk1 hkj
        by_cases hkeq : k = j
        · subst hkeq
          exact ⟨nv, by simp [List.lookup], Nat.lt_succ_self nv, hσ₁_v⟩
        · rw [lookup_cons_lt hkeq]
          obtain ⟨v, hlk, hlt, hval⟩ := hcurr.1 k hk1 (by omega)
          exact ⟨v, hlk, Nat.lt_succ_of_lt hlt, (hagree1 v hlt).trans hval⟩
      · intro k hkj
        rw [lookup_cons_lt (by omega)]
        exact hcurr.2 k (by omega)
    have hprev1 : RowSpec σ₁ (nv + 1) prevBound cPrev prev :=
      rowSpec_mono (Nat.le_succ nv) hagree1 hprev
    have hacc1_vars : ∀ c ∈ newClauses ++ acc, ClauseVarsLt (nv + 1) c := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hnew_vars c h1
      · exact clauseVarsLt_mono (Nat.le_succ nv) (hacc_vars c h2)
    have hacc1_sat : ∀ c ∈ newClauses ++ acc, CNF.Clause.eval σ₁ c = true := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hnew_sat c h1
      · rw [eval_clause_congr_lt hagree1 (hacc_vars c h2)]
        exact hacc_sat c h2
    -- Apply induction hypothesis for `j + 1`.
    have hih := ih (j + 1) (nv + 1) (by omega) ((j, nv) :: curr) (newClauses ++ acc) σ₁
      (Nat.lt_succ_of_lt hlvar) hprev1 (by simpa [hσ₁_l] using hcurr1) hacc1_vars
      hacc1_sat (by omega)
    -- Unfold one step of `exactCountRow`.
    have hunfold : exactCountRow lvar lpol prev hi j nv curr acc =
        exactCountRow lvar lpol prev hi (j + 1) (nv + 1) ((j, nv) :: curr) (newClauses ++ acc) := by
      conv_lhs => unfold exactCountRow
      simp only [hle, ↓reduceIte]
      rfl
    rw [hunfold]
    rcases hih with ⟨hnv_le, hvars, σ', hagree', hrow', hsat'⟩
    have hmax_eq : Nat.max (j - 1) hi = Nat.max j hi := by
      change max (j - 1) hi = max j hi
      rw [max_eq_right (by omega), max_eq_right (by omega)]
    rw [hmax_eq]
    refine ⟨Nat.le_trans (Nat.le_succ nv) hnv_le, hvars, σ',
      fun v hv => (hagree' v (Nat.lt_succ_of_lt hv)).trans (hagree1 v hv),
      by simpa [hσ₁_l] using hrow', hsat'⟩

private lemma exactCountStep_spec (target : Nat) (lits : List (Nat × Bool)) :
    ∀ (idx : Nat) (prev : List (Nat × Nat)) (nv : Nat) (acc : List (CNF.Clause Nat))
      (cPrev : Nat) (σ : Nat → Bool),
      cPrev ≤ idx →
      (∀ l ∈ lits, l.1 < nv) →
      RowSpec σ nv (Nat.min idx (target + 1)) cPrev prev →
      (∀ c ∈ acc, ClauseVarsLt nv c) →
      (∀ c ∈ acc, CNF.Clause.eval σ c = true) →
      let res := exactCountStep target idx prev nv acc lits
      nv ≤ res.1 ∧
      (∀ c ∈ res.2.2, ClauseVarsLt res.1 c) ∧
      ∃ σ' : Nat → Bool,
        (∀ v < nv, σ' v = σ v) ∧
        RowSpec σ' res.1 (Nat.min (idx + lits.length) (target + 1)) (cPrev + countTrue σ lits)
          res.2.1 ∧
        (∀ c ∈ res.2.2, CNF.Clause.eval σ' c = true) := by
  induction lits with
  | nil =>
    intro idx prev nv acc cPrev σ _ _ hprev hvars hsat
    simp only [exactCountStep, List.length_nil, add_zero, countTrue, List.filter_nil]
    exact ⟨le_rfl, hvars, σ, fun _ _ => rfl, hprev, hsat⟩
  | cons hd rest ih =>
    rcases hd with ⟨lvar, lpol⟩
    intro idx prev nv acc cPrev σ hcPrev hlits hprev hvars hsat
    simp only [exactCountStep]
    have hlvar : lvar < nv := hlits (lvar, lpol) List.mem_cons_self
    set hi := Nat.min (idx + 1) (target + 1)
    have hrow := exactCountRow_spec lvar lpol prev hi (Nat.min idx (target + 1)) cPrev
      (fun hlt => by
        simp only [hi, Nat.min_def] at hlt ⊢
        split_ifs at hlt ⊢ <;> omega)
      (by simp only [hi, Nat.min_def]; split_ifs <;> omega) 1 nv le_rfl [] acc σ hlvar hprev
      ⟨fun k hk1 hk0 => by omega, fun _ _ => rfl⟩ hvars hsat
    set r1 := exactCountRow lvar lpol prev hi 1 nv [] acc
    rcases hrow with ⟨hnv1, hvars1, σ₁, hagree1, hrow1, hsat1⟩
    have hmax1 : Nat.max (1 - 1) hi = hi := Nat.max_eq_right (Nat.zero_le hi)
    rw [hmax1] at hrow1
    have hrest_lt : ∀ l ∈ rest, l.1 < r1.1 := fun l hl =>
      Nat.lt_of_lt_of_le (hlits l (List.mem_cons_of_mem _ hl)) hnv1
    have hih := ih (idx + 1) r1.2.1 r1.1 r1.2.2 (cPrev + if σ lvar = lpol then 1 else 0) σ₁
      (by split_ifs <;> omega) hrest_lt hrow1 hvars1 hsat1
    rcases hih with ⟨hnv2, hvars2, σ₂, hagree2, hrow2, hsat2⟩
    refine ⟨Nat.le_trans hnv1 hnv2, hvars2, σ₂,
      fun v hv => (hagree2 v (Nat.lt_of_lt_of_le hv hnv1)).trans (hagree1 v hv), ?_, hsat2⟩
    have hct_rest : countTrue σ₁ rest = countTrue σ rest :=
      countTrue_congr fun l hl => hagree1 l.1 (hlits l (List.mem_cons_of_mem _ hl))
    have hlen : idx + 1 + rest.length = idx + ((lvar, lpol) :: rest).length := by simp; omega
    have hcnt : cPrev + (if σ lvar = lpol then 1 else 0) + countTrue σ₁ rest =
        cPrev + countTrue σ ((lvar, lpol) :: rest) := by
      rw [hct_rest, countTrue_cons]
      split_ifs <;> omega
    rw [hlen, hcnt] at hrow2
    exact hrow2

private lemma exactCountCNF_spec (nextVar : Nat) (lits : List (Nat × Bool)) (target : Nat)
    (σ : Nat → Bool)
    (hlits : ∀ l ∈ lits, l.1 < nextVar)
    (hcnt : countTrue σ lits = target) :
    let res := exactCountCNF nextVar lits target
    nextVar ≤ res.1 ∧
    (∀ c ∈ res.2, ClauseVarsLt res.1 c) ∧
    ∃ σ' : Nat → Bool,
      (∀ v < nextVar, σ' v = σ v) ∧
      (∀ c ∈ res.2, CNF.Clause.eval σ' c = true) := by
  have hle_len : target ≤ lits.length := by
    rw [← hcnt]; exact List.length_filter_le _ _
  have hnotgt : ¬ (target > lits.length) := by omega
  dsimp only [exactCountCNF]
  rw [ite_eq_right hnotgt]
  have hstep := exactCountStep_spec target lits 0 [] nextVar [] 0 σ le_rfl hlits
    ⟨fun k hk1 hk0 => by simp at hk0; omega, fun _ _ => rfl⟩
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  set res := exactCountStep target 0 [] nextVar [] lits
  rcases hstep with ⟨hnv, hvars, σ', hagree, hrow, hsat⟩
  simp only [Nat.zero_add] at hrow
  rw [hcnt] at hrow
  refine ⟨hnv, ?_, σ', hagree, ?_⟩
  · -- ClauseVarsLt
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · cases htarget : target with
      | zero => simp [htarget] at hc
      | succ t =>
        have ht_le : t + 1 ≤ Nat.min lits.length (target + 1) := by
          rw [htarget]
          change t + 1 ≤ min lits.length (t + 1 + 1)
          rw [min_def]; split_ifs <;> omega
        obtain ⟨vt, hlk, hlt, _⟩ := hrow.1 (t + 1) (by omega) ht_le
        simp only [htarget, hlk, List.mem_singleton] at hc
        subst hc
        exact clauseVarsLt_mkClause fun l hl => by
          simp only [List.mem_singleton] at hl; subst hl; exact hlt
    · cases hlk : res.2.1.lookup (target + 1) with
      | none => simp [hlk] at hc
      | some vt1 =>
        have hlt : vt1 < res.1 := by
          by_cases hle1 : target + 1 ≤ Nat.min lits.length (target + 1)
          · obtain ⟨v, hlk', hv, _⟩ := hrow.1 (target + 1) (by omega) hle1
            rw [hlk] at hlk'; cases hlk'; exact hv
          · have hnone := hrow.2 (target + 1) (by omega)
            rw [hnone] at hlk; cases hlk
        simp only [hlk, List.mem_singleton] at hc
        subst hc
        exact clauseVarsLt_mkClause fun l hl => by
          simp only [List.mem_singleton] at hl; subst hl; exact hlt
    · exact hvars c hc
  · -- Satisfaction
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · cases htarget : target with
      | zero => simp [htarget] at hc
      | succ t =>
        have ht_le : t + 1 ≤ Nat.min lits.length (target + 1) := by
          rw [htarget]
          change t + 1 ≤ min lits.length (t + 1 + 1)
          rw [min_def]; split_ifs <;> omega
        obtain ⟨vt, hlk, _, hval⟩ := hrow.1 (t + 1) (by omega) ht_le
        simp only [htarget, hlk, List.mem_singleton] at hc
        subst hc
        rw [eval_mkClause]
        refine ⟨(vt, true), List.mem_singleton.mpr rfl, ?_⟩
        rw [hval, htarget]; simp
    · cases hlk : res.2.1.lookup (target + 1) with
      | none => simp [hlk] at hc
      | some vt1 =>
        have hval : σ' vt1 = false := by
          by_cases hle1 : target + 1 ≤ Nat.min lits.length (target + 1)
          · obtain ⟨v, hlk', _, hv⟩ := hrow.1 (target + 1) (by omega) hle1
            rw [hlk] at hlk'; cases hlk'; simpa using hv
          · have hnone := hrow.2 (target + 1) (by omega)
            rw [hnone] at hlk; cases hlk
        simp only [hlk, List.mem_singleton] at hc
        subst hc
        rw [eval_mkClause]
        exact ⟨(vt1, false), List.mem_singleton.mpr rfl, hval⟩
    · exact hsat c hc

/-! ### Helper for folding `exactCountCNF` over fibres -/

private lemma foldl_encodeFibres_spec {G : Type*} [DecidableEq G] (one : G) (n m : Nat)
    (fibs : List (G × List (Nat × Nat)))
    (nv0 : Nat) (acc0 : List (CNF.Clause Nat)) (σ0 : Nat → Bool)
    (hnv0 : 3 * n + 2 * m + 2 * n * m ≤ nv0)
    (hacc0_vars : ∀ c ∈ acc0, ClauseVarsLt nv0 c)
    (hacc0_sat : ∀ c ∈ acc0, CNF.Clause.eval σ0 c = true)
    (hfibs_bounds : ∀ g pairs, (g, pairs) ∈ fibs → ∀ p ∈ pairs, p.1 < n ∧ p.2 < m)
    (hfibs_cnt : ∀ g pairs, (g, pairs) ∈ fibs →
      countTrue σ0 (pairs.flatMap fun p =>
        [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
         (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) =
      pairs.length + (if g = one then 1 else 0)) :
    let res := fibs.foldl (fun (nv, acc) (g, pairs) =>
      let target := if g = one then 1 else 0
      let k := pairs.length
      let lits := pairs.flatMap fun (i, j) =>
        [(3 * n + 2 * m + 2 * (i * m + j), true),
         (3 * n + 2 * m + 2 * (i * m + j) + 1, false)]
      let (nv', cls) := exactCountCNF nv lits (k + target)
      (nv', cls ++ acc)) (nv0, acc0)
    nv0 ≤ res.1 ∧
    (∀ c ∈ res.2, ClauseVarsLt res.1 c) ∧
    ∃ σ' : Nat → Bool,
      (∀ v < nv0, σ' v = σ0 v) ∧
      (∀ c ∈ res.2, CNF.Clause.eval σ' c = true) := by
  induction fibs generalizing nv0 acc0 σ0 with
  | nil =>
    exact ⟨le_rfl, hacc0_vars, σ0, fun _ _ => rfl, hacc0_sat⟩
  | cons hd tl ih =>
    rcases hd with ⟨g, pairs⟩
    simp only [List.foldl_cons]
    let lits := pairs.flatMap fun (i, j) =>
      [(3 * n + 2 * m + 2 * (i * m + j), true),
       (3 * n + 2 * m + 2 * (i * m + j) + 1, false)]
    have hlits_lt : ∀ l ∈ lits, l.1 < nv0 := by
      intro l hl
      simp only [lits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ⟨⟨i, j⟩, hij, rfl | rfl⟩
      · obtain ⟨hi, hj⟩ := hfibs_bounds g pairs List.mem_cons_self (i, j) hij
        have hmul : i * m + j < n * m := by
          calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
            _ = (i + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right m hi
        have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
          have h2 : 2 * (n * m) = 2 * n * m := by ring
          linarith
        dsimp only
        omega
      · obtain ⟨hi, hj⟩ := hfibs_bounds g pairs List.mem_cons_self (i, j) hij
        have hmul : i * m + j < n * m := by
          calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
            _ = (i + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right m hi
        have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
          have h2 : 2 * (n * m) = 2 * n * m := by ring
          linarith
        dsimp only
        omega
    have hec := exactCountCNF_spec nv0 lits (pairs.length + (if g = one then 1 else 0)) σ0
      hlits_lt (hfibs_cnt g pairs List.mem_cons_self)
    set r1 := exactCountCNF nv0 lits (pairs.length + (if g = one then 1 else 0))
    rcases hec with ⟨hnv1, hcls1_vars, σ₁, hagree1, hcls1_sat⟩
    have hacc1_vars : ∀ c ∈ r1.2 ++ acc0, ClauseVarsLt r1.1 c := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcls1_vars c h1
      · exact clauseVarsLt_mono hnv1 (hacc0_vars c h2)
    have hacc1_sat : ∀ c ∈ r1.2 ++ acc0, CNF.Clause.eval σ₁ c = true := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcls1_sat c h1
      · rw [eval_clause_congr_lt hagree1 (hacc0_vars c h2)]
        exact hacc0_sat c h2
    have htl_cnt : ∀ g' pairs', (g', pairs') ∈ tl →
        countTrue σ₁ (pairs'.flatMap fun p =>
          [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
           (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) =
        pairs'.length + (if g' = one then 1 else 0) := by
      intro g' pairs' hmem
      have hcongr : countTrue σ₁ (pairs'.flatMap fun p =>
          [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
           (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) =
        countTrue σ0 (pairs'.flatMap fun p =>
          [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
           (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) := by
        apply countTrue_congr
        intro l hl
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with ⟨⟨i, j⟩, hij, rfl | rfl⟩
        · obtain ⟨hi, hj⟩ := hfibs_bounds g' pairs' (List.mem_cons_of_mem _ hmem) (i, j) hij
          have hmul : i * m + j < n * m := by
            calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
              _ = (i + 1) * m := by ring
              _ ≤ n * m := Nat.mul_le_mul_right m hi
          have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
            have h2 : 2 * (n * m) = 2 * n * m := by ring
            linarith
          exact hagree1 _ (by dsimp only; omega)
        · obtain ⟨hi, hj⟩ := hfibs_bounds g' pairs' (List.mem_cons_of_mem _ hmem) (i, j) hij
          have hmul : i * m + j < n * m := by
            calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
              _ = (i + 1) * m := by ring
              _ ≤ n * m := Nat.mul_le_mul_right m hi
          have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
            have h2 : 2 * (n * m) = 2 * n * m := by ring
            linarith
          exact hagree1 _ (by dsimp only; omega)
      rw [hcongr]
      exact hfibs_cnt g' pairs' (List.mem_cons_of_mem _ hmem)
    have hih := ih r1.1 (r1.2 ++ acc0) σ₁ (Nat.le_trans hnv0 hnv1) hacc1_vars hacc1_sat
      (fun g' pairs' hm => hfibs_bounds g' pairs' (List.mem_cons_of_mem _ hm)) htl_cnt
    rcases hih with ⟨hnv2, hvars2, σ₂, hagree2, hsat2⟩
    exact ⟨Nat.le_trans hnv1 hnv2, hvars2, σ₂,
      fun v hv => (hagree2 v (Nat.lt_of_lt_of_le hv hnv1)).trans (hagree1 v hv), hsat2⟩

/-! ### Headline theorem 14: Characteristic-zero ternary signed-unit LRAT soundness -/

/-- First occurrence indicator: true iff `i` is the smallest index where `L[i]` appears in `L`. -/
private def isFirstOcc {G : Type*} [DecidableEq G] (L : List G) (i : Nat) : Bool :=
  match L[i]? with
  | some g => decide (L.idxOf g = i)
  | none => false

private lemma isFirstOcc_unique {G : Type*} [DecidableEq G] (L : List G)
    {i₁ i₂ : Nat} (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length)
    (hf₁ : isFirstOcc L i₁ = true) (hf₂ : isFirstOcc L i₂ = true)
    (heq : L[i₁]'hi₁ = L[i₂]'hi₂) : i₁ = i₂ := by
  simp only [isFirstOcc, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    decide_eq_true_eq] at hf₁ hf₂
  rw [← hf₁, ← hf₂, heq]

private lemma exists_firstOcc {G : Type*} [DecidableEq G] (L : List G) {g : G} (hg : g ∈ L) :
    ∃ i : Nat, ∃ hi : i < L.length, L[i]'hi = g ∧ isFirstOcc L i = true := by
  refine ⟨L.idxOf g, List.idxOf_lt_length_of_mem hg, List.getElem_idxOf _, ?_⟩
  simp [isFirstOcc, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hg), List.getElem_idxOf]

/-- Integer value `{-1, 0, 1}` extracted from a ternary ring coefficient. -/
private noncomputable def ternaryVal {R : Type*} [CommRing R] (r : R) : ℤ :=
  open Classical in
  if r = 1 then 1 else if r = -1 then -1 else 0

private lemma ternaryVal_cast {R : Type*} [CommRing R] [CharZero R] {r : R}
    (h : r = 0 ∨ r = 1 ∨ r = -1) : (ternaryVal r : R) = r := by
  dsimp only [ternaryVal]
  have h1ne : (1 : R) ≠ -1 := by
    intro heq
    have h2 : (2 : R) = 0 := by linear_combination heq
    exact (by norm_num : (2 : R) ≠ 0) h2
  rcases h with rfl | rfl | rfl
  · have h01 : (0 : R) ≠ 1 := zero_ne_one
    have h0m1 : (0 : R) ≠ -1 := by intro heq; exact one_ne_zero (neg_eq_zero.mp heq.symm)
    simp [h01, h0m1]
  · simp
  · simp [Ne.symm h1ne]

/-- **Characteristic-zero ternary signed-unit LRAT soundness.** -/
theorem no_signedUnit_of_lrat {R G : Type*} [CommRing R] [CharZero R]
    [Group G] [DecidableEq G]
    (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (S T : List G)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hcheck : Std.Tactic.BVDecide.LRAT.check proof
      (encodeSignedUnitCNF (1 : G) (· * ·) le S T) = true) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      HasTernaryCoeffs (u : MonoidAlgebra R G) →
      HasTernaryCoeffs ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) →
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ T) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 := by
  classical
  have hunsat : (encodeSignedUnitCNF (1 : G) (· * ·) le S T).Unsat :=
    Std.Tactic.BVDecide.LRAT.check_sound proof _ hcheck
  intro u hternA hternB hsuppA hsuppB
  let α : MonoidAlgebra R G := u
  let β : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  have hα0 : α ≠ 0 := u.ne_zero
  have hcard_pos : 0 < α.coeff.support.card :=
    Finset.card_pos.mpr <| Finsupp.support_nonempty_iff.mpr fun h0 =>
      hα0 (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
  by_contra hne1
  have hcard_ge2 : 2 ≤ α.coeff.support.card := by
    have : α.coeff.support.card ≠ 1 := hne1
    omega
  set n := S.length
  set m := T.length
  let sArr := S.toArray
  let tArr := T.toArray
  have hsArr_getD : ∀ i (hi : i < n), sArr.getD i 1 = S[i]'hi := fun i hi => by
    simp [sArr, Array.getD, show i < S.length from hi]
  have htArr_getD : ∀ j (hj : j < m), tArr.getD j 1 = T[j]'hj := fun j hj => by
    simp [tArr, Array.getD, show j < T.length from hj]
  -- Assign integer values `valA i ∈ {-1, 0, 1}` (nonzero only at first occurrence in `S`)
  let valA : Nat → ℤ := fun i =>
    if hi : i < n then
      if isFirstOcc S i then ternaryVal (α.coeff (S[i]'hi)) else 0
    else 0
  let valB : Nat → ℤ := fun j =>
    if hj : j < m then
      if isFirstOcc T j then ternaryVal (β.coeff (T[j]'hj)) else 0
    else 0
  have hvalA_range : ∀ i, valA i = 0 ∨ valA i = 1 ∨ valA i = -1 := by
    intro i; dsimp only [valA, ternaryVal]; split_ifs <;> simp
  have hvalB_range : ∀ j, valB j = 0 ∨ valB j = 1 ∨ valB j = -1 := by
    intro j; dsimp only [valB, ternaryVal]; split_ifs <;> simp
  -- Check that `α = ∑ i ∈ range n, single S[i] (valA i : R)` and similarly for `β`.
  have hα_eq : α = ∑ i ∈ Finset.range n, MonoidAlgebra.single (sArr.getD i 1) (valA i : R) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : g ∈ S
    · obtain ⟨i₀, hi₀, hSi₀, hf₀⟩ := exists_firstOcc S hg
      rw [Finset.sum_eq_single i₀]
      · rw [hsArr_getD i₀ hi₀, hSi₀, ite_eq_left rfl]
        dsimp only [valA]
        rw [dite_eq_left hi₀, ite_eq_left hf₀, hSi₀, ternaryVal_cast (hternA g)]
      · intro i hi hne
        have hi' : i < n := Finset.mem_range.mp hi
        rw [hsArr_getD i hi']
        by_cases hSi : S[i]'hi' = g
        · rw [ite_eq_left hSi]
          have hnf : isFirstOcc S i = false := by
            by_contra htf
            have htf' : isFirstOcc S i = true := by cases h : isFirstOcc S i <;> simp_all
            exact hne (isFirstOcc_unique S hi' hi₀ htf' hf₀ (hSi.trans hSi₀.symm))
          simp [valA, hi', hnf]
        · rw [ite_eq_right hSi]
      · intro h; exact (h (Finset.mem_range.mpr hi₀)).elim
    · have hzero : α.coeff g = 0 := by
        by_contra hnz
        exact hg (hsuppA g (Finsupp.mem_support_iff.mpr hnz))
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hne : S[i]'hi' ≠ g := fun heq => hg (heq ▸ List.getElem_mem hi')
      rw [hsArr_getD i hi', ite_eq_right hne]
  have hβ_eq : β = ∑ j ∈ Finset.range m, MonoidAlgebra.single (tArr.getD j 1) (valB j : R) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : g ∈ T
    · obtain ⟨j₀, hj₀, hTj₀, hf₀⟩ := exists_firstOcc T hg
      rw [Finset.sum_eq_single j₀]
      · rw [htArr_getD j₀ hj₀, hTj₀, ite_eq_left rfl]
        dsimp only [valB]
        rw [dite_eq_left hj₀, ite_eq_left hf₀, hTj₀, ternaryVal_cast (hternB g)]
      · intro j hj hne
        have hj' : j < m := Finset.mem_range.mp hj
        rw [htArr_getD j hj']
        by_cases hTj : T[j]'hj' = g
        · rw [ite_eq_left hTj]
          have hnf : isFirstOcc T j = false := by
            by_contra htf
            have htf' : isFirstOcc T j = true := by cases h : isFirstOcc T j <;> simp_all
            exact hne (isFirstOcc_unique T hj' hj₀ htf' hf₀ (hTj.trans hTj₀.symm))
          simp [valB, hj', hnf]
        · rw [ite_eq_right hTj]
      · intro h; exact (h (Finset.mem_range.mpr hj₀)).elim
    · have hzero : β.coeff g = 0 := by
        by_contra hnz
        exact hg (hsuppB g (Finsupp.mem_support_iff.mpr hnz))
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j < m := Finset.mem_range.mp hj
      have hne : T[j]'hj' ≠ g := fun heq => hg (heq ▸ List.getElem_mem hj')
      rw [htArr_getD j hj', ite_eq_right hne]
  -- Check `0 < m` (needed for div/mod indexing of `pPos`/`pNeg`).
  have hm_pos : 0 < m := by
    have hβ0 : β ≠ 0 := (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr fun h0 =>
      hβ0 (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
    have hbT : b ∈ T := hsuppB b hb
    exact List.length_pos_of_mem hbT
  -- Construct base Boolean assignment `σ₀` for variables `< nvStart = 3*n + 2*m + 2*n*m`.
  let nvStart := 3 * n + 2 * m + 2 * n * m
  let σ₀ : Nat → Bool := fun v =>
    if v < 2 * n then
      if v % 2 = 0 then decide (valA (v / 2) = 1)
      else decide (valA (v / 2) = -1)
    else if v < 2 * n + 2 * m then
      let w := v - 2 * n
      if w % 2 = 0 then decide (valB (w / 2) = 1)
      else decide (valB (w / 2) = -1)
    else if v < 3 * n + 2 * m then
      decide (valA (v - (2 * n + 2 * m)) ≠ 0)
    else if v < nvStart then
      let w := v - (3 * n + 2 * m)
      let idx := w / 2
      let i := idx / m
      let j := idx % m
      if w % 2 = 0 then decide (valA i * valB j = 1)
      else decide (valA i * valB j = -1)
    else false
  have hσ₀_aPos : ∀ i < n, σ₀ (2 * i) = decide (valA i = 1) := fun i hi => by
    simp only [σ₀, show 2 * i < 2 * n by omega, ↓reduceIte,
      show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega]
  have hσ₀_aNeg : ∀ i < n, σ₀ (2 * i + 1) = decide (valA i = -1) := fun i hi => by
    simp only [σ₀, show 2 * i + 1 < 2 * n by omega, ↓reduceIte,
      show ¬ ((2 * i + 1) % 2 = 0) by omega, show (2 * i + 1) / 2 = i by omega]
  have hσ₀_bPos : ∀ j < m, σ₀ (2 * n + 2 * j) = decide (valB j = 1) := fun j hj => by
    simp only [σ₀, show ¬ (2 * n + 2 * j < 2 * n) by omega,
      show 2 * n + 2 * j < 2 * n + 2 * m by omega, ↓reduceIte,
      show (2 * n + 2 * j - 2 * n) % 2 = 0 by omega,
      show (2 * n + 2 * j - 2 * n) / 2 = j by omega]
  have hσ₀_bNeg : ∀ j < m, σ₀ (2 * n + 2 * j + 1) = decide (valB j = -1) := fun j hj => by
    simp only [σ₀, show ¬ (2 * n + 2 * j + 1 < 2 * n) by omega,
      show 2 * n + 2 * j + 1 < 2 * n + 2 * m by omega, ↓reduceIte,
      show ¬ ((2 * n + 2 * j + 1 - 2 * n) % 2 = 0) by omega,
      show (2 * n + 2 * j + 1 - 2 * n) / 2 = j by omega]
  have hσ₀_aNz : ∀ i < n, σ₀ (2 * n + 2 * m + i) = decide (valA i ≠ 0) := fun i hi => by
    simp only [σ₀, show ¬ (2 * n + 2 * m + i < 2 * n) by omega,
      show ¬ (2 * n + 2 * m + i < 2 * n + 2 * m) by omega,
      show 2 * n + 2 * m + i < 3 * n + 2 * m by omega, ↓reduceIte,
      show 2 * n + 2 * m + i - (2 * n + 2 * m) = i by omega]
  have hmul_lt : ∀ i < n, ∀ j < m, i * m + j < n * m := fun i hi j hj => by
    calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
      _ = (i + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m hi
  have hσ₀_pPos : ∀ i < n, ∀ j < m,
      σ₀ (3 * n + 2 * m + 2 * (i * m + j)) = decide (valA i * valB j = 1) := by
    intro i hi j hj
    have hlt := hmul_lt i hi j hj
    have hsub : 3 * n + 2 * m + 2 * (i * m + j) - (3 * n + 2 * m) = 2 * (i * m + j) := by omega
    have hdiv2 : (2 * (i * m + j)) / 2 = i * m + j := by omega
    have hdivm : (i * m + j) / m = i := by
      rw [Nat.mul_comm i m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmodm : (i * m + j) % m = j := by
      rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hlt2 : 3 * n + 2 * m + 2 * (i * m + j) < 3 * n + 2 * m + 2 * n * m := by
      have : 2 * (i * m + j) < 2 * (n * m) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      have hmul2 : 2 * (n * m) = 2 * n * m := by ring
      omega
    simp only [σ₀, nvStart, show ¬ (3 * n + 2 * m + 2 * (i * m + j) < 2 * n) by omega,
      show ¬ (3 * n + 2 * m + 2 * (i * m + j) < 2 * n + 2 * m) by omega,
      show ¬ (3 * n + 2 * m + 2 * (i * m + j) < 3 * n + 2 * m) by omega,
      hlt2, ↓reduceIte, hsub, hdiv2, hdivm, hmodm, show (2 * (i * m + j)) % 2 = 0 by omega]
  have hσ₀_pNeg : ∀ i < n, ∀ j < m,
      σ₀ (3 * n + 2 * m + 2 * (i * m + j) + 1) = decide (valA i * valB j = -1) := by
    intro i hi j hj
    have hlt := hmul_lt i hi j hj
    have hsub : 3 * n + 2 * m + 2 * (i * m + j) + 1 - (3 * n + 2 * m) = 2 * (i * m + j) + 1 := by
      omega
    have hdiv2 : (2 * (i * m + j) + 1) / 2 = i * m + j := by omega
    have hdivm : (i * m + j) / m = i := by
      rw [Nat.mul_comm i m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmodm : (i * m + j) % m = j := by
      rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hlt2 : 3 * n + 2 * m + 2 * (i * m + j) + 1 < 3 * n + 2 * m + 2 * n * m := by
      have : 2 * (i * m + j) + 1 < 2 * (n * m) := by omega
      have hmul2 : 2 * (n * m) = 2 * n * m := by ring
      omega
    simp only [σ₀, nvStart, show ¬ (3 * n + 2 * m + 2 * (i * m + j) + 1 < 2 * n) by omega,
      show ¬ (3 * n + 2 * m + 2 * (i * m + j) + 1 < 2 * n + 2 * m) by omega,
      show ¬ (3 * n + 2 * m + 2 * (i * m + j) + 1 < 3 * n + 2 * m) by omega,
      hlt2, ↓reduceIte, hsub, hdiv2, hdivm, hmodm, show ¬ ((2 * (i * m + j) + 1) % 2 = 0) by omega]
  -- Fibre sum lemma: for any bucket of `(i, j)` with `mul_ij = g`, `countTrue = k + δ_{g,1}`.
  have hfibre_sum : ∀ (f : Nat → Nat → G)
      (hprod_eq : ∀ g : G,
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
          if f i j = g then valA i * valB j else 0 : ℤ) = (if g = 1 then 1 else 0))
      (g : G) (pairs : List (Nat × Nat)),
      (g, pairs) ∈ computeFibres le n m f →
      countTrue σ₀ (pairs.flatMap fun p =>
        [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
         (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) =
      pairs.length + (if g = 1 then 1 else 0) := by
    intro f hprod_eq g pairs hgp
    have hcomp := computeFibres_complete le htotal htrans hanti n m f
    have hnd := (hcomp.2.2.2 g pairs hgp).1
    -- Relate `countTrue` on `pairs.flatMap ...` to
    -- `pairs.length + ∑ p ∈ pairs, valA p.1 * valB p.2`.
    have hct_int : ∀ (ps : List (Nat × Nat)),
        (∀ p ∈ ps, p.1 < n ∧ p.2 < m) →
        ((countTrue σ₀ (ps.flatMap fun p =>
          [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
           (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) : ℕ) : ℤ) =
        (ps.length : ℤ) + (ps.map fun p => valA p.1 * valB p.2).sum := by
      intro ps hps
      induction ps with
      | nil => simp [countTrue]
      | cons p tl ih =>
        obtain ⟨hi, hj⟩ := hps p List.mem_cons_self
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
          List.map_cons, List.sum_cons]
        rw [countTrue_cons, countTrue_cons, hσ₀_pPos p.1 hi p.2 hj, hσ₀_pNeg p.1 hi p.2 hj]
        have hih := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
        have hpair :
            ((if decide (valA p.1 * valB p.2 = 1) = true then 1 else 0 : ℕ) : ℤ) +
            ((if decide (valA p.1 * valB p.2 = -1) = false then 1 else 0 : ℕ) : ℤ) =
            1 + valA p.1 * valB p.2 := by
          rcases hvalA_range p.1 with ha | ha | ha <;> rcases hvalB_range p.2 with hb | hb | hb <;>
            simp [ha, hb]
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
    have hpairs_b : ∀ p ∈ pairs, p.1 < n ∧ p.2 < m := fun p hp => by
      obtain ⟨hi, hj, _⟩ := hcomp.2.1 g pairs p.1 p.2 hgp hp
      exact ⟨hi, hj⟩
    have hct := hct_int pairs hpairs_b
    -- Show `(pairs.map ...).sum = ∑ i < n, ∑ j < m, if f i j = g then valA i * valB j else 0`.
    have hsum_eq : (pairs.map fun p => valA p.1 * valB p.2).sum =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, if f i j = g then valA i * valB j else 0 := by
      have hlist_finset : (pairs.map fun p => valA p.1 * valB p.2).sum =
          ∑ p ∈ pairs.toFinset, valA p.1 * valB p.2 := (List.sum_toFinset _ hnd).symm
      rw [hlist_finset, ← Finset.sum_product']
      have hset : pairs.toFinset =
          ((Finset.range n) ×ˢ (Finset.range m)).filter (fun p => f p.1 p.2 = g) := by
        ext ⟨i, j⟩
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · intro hij
          obtain ⟨hi, hj, hfg⟩ := hcomp.2.1 g pairs i j hgp hij
          exact ⟨⟨hi, hj⟩, hfg⟩
        · rintro ⟨⟨hi, hj⟩, hfg⟩
          obtain ⟨bkt, hbkt, hij⟩ := hcomp.1 i hi j hj
          rw [hfg] at hbkt
          have heq := nodup_map_fst_eq hcomp.2.2.1 hbkt hgp
          exact heq ▸ hij
      rw [hset, Finset.sum_filter]
    rw [hsum_eq, hprod_eq g] at hct
    have hcast : ((countTrue σ₀ (pairs.flatMap fun p =>
        [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
         (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) : ℕ) : ℤ) =
        ((pairs.length + (if g = 1 then 1 else 0) : ℕ) : ℤ) := by
      rw [hct]; split_ifs <;> push_cast <;> ring
    exact Int.ofNat.inj hcast
  -- Check the two convolution identities in `ℤ` (from `u * u⁻¹ = 1` and `u⁻¹ * u = 1`).
  have hconvAB : ∀ g : G,
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        if sArr.getD i 1 * tArr.getD j 1 = g then valA i * valB j else 0 : ℤ) =
      (if g = 1 then 1 else 0) := by
    intro g
    apply Int.cast_injective (α := R)
    have h1 := congrArg (fun z : MonoidAlgebra R G => z.coeff g) u.mul_inv
    change (α * β).coeff g = (1 : MonoidAlgebra R G).coeff g at h1
    rw [hα_eq, hβ_eq, Finset.sum_mul] at h1
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single] at h1
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
    simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
    push_cast
    have h1' : (∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range m,
        if sArr.getD x 1 * tArr.getD x_1 1 = g then (valA x : R) * (valB x_1 : R) else 0) =
        if g = 1 then 1 else 0 := by
      simpa [eq_comm] using h1
    rw [← h1']
  have hconvBA : ∀ g : G,
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        if tArr.getD j 1 * sArr.getD i 1 = g then valA i * valB j else 0 : ℤ) =
      (if g = 1 then 1 else 0) := by
    intro g
    apply Int.cast_injective (α := R)
    have h1 := congrArg (fun z : MonoidAlgebra R G => z.coeff g) u.inv_mul
    change (β * α).coeff g = (1 : MonoidAlgebra R G).coeff g at h1
    rw [hα_eq, hβ_eq, Finset.sum_mul] at h1
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single] at h1
    rw [Finset.sum_comm, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
    simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
    push_cast
    have h1' : (∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range m,
        if tArr.getD x_1 1 * sArr.getD x 1 = g then (valB x_1 : R) * (valA x : R) else 0) =
        if g = 1 then 1 else 0 := by
      simpa [eq_comm] using h1
    rw [← h1']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_comm]
  -- Check that `1` appears as a key in both `fibresAB` and `fibresBA`.
  have hone_in_AB : (computeFibres le n m fun i j => sArr.getD i 1 * tArr.getD j 1).any
      (fun fb => decide (fb.1 = (1 : G))) = true := by
    have h1 := hconvAB 1
    simp only [↓reduceIte] at h1
    by_contra hnone
    have h0 : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        if sArr.getD i 1 * tArr.getD j 1 = 1 then valA i * valB j else 0 : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with heq
      · exfalso
        have hcomp := computeFibres_complete le htotal htrans hanti n m
          (fun i j => sArr.getD i 1 * tArr.getD j 1)
        obtain ⟨bkt, hbkt, _⟩ := hcomp.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        rw [heq] at hbkt
        have hany : (computeFibres le n m fun i j => sArr.getD i 1 * tArr.getD j 1).any
            (fun fb => decide (fb.1 = (1 : G))) = true :=
          List.any_eq_true.mpr ⟨(1, bkt), hbkt, by simp⟩
        exact hnone hany
      · rfl
    omega
  have hone_in_BA : (computeFibres le n m fun i j => tArr.getD j 1 * sArr.getD i 1).any
      (fun fb => decide (fb.1 = (1 : G))) = true := by
    have h1 := hconvBA 1
    simp only [↓reduceIte] at h1
    by_contra hnone
    have h0 : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        if tArr.getD j 1 * sArr.getD i 1 = 1 then valA i * valB j else 0 : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with heq
      · exfalso
        have hcomp := computeFibres_complete le htotal htrans hanti n m
          (fun i j => tArr.getD j 1 * sArr.getD i 1)
        obtain ⟨bkt, hbkt, _⟩ := hcomp.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        rw [heq] at hbkt
        have hany : (computeFibres le n m fun i j => tArr.getD j 1 * sArr.getD i 1).any
            (fun fb => decide (fb.1 = (1 : G))) = true :=
          List.any_eq_true.mpr ⟨(1, bkt), hbkt, by simp⟩
        exact hnone hany
      · rfl
    omega
  -- Now extend `σ₀` through `fibresAB` and `fibresBA`.
  let fibresAB := computeFibres le n m fun i j => sArr.getD i 1 * tArr.getD j 1
  let fibresBA := computeFibres le n m fun i j => tArr.getD j 1 * sArr.getD i 1
  have hcompAB := computeFibres_complete le htotal htrans hanti n m
    (fun i j => sArr.getD i 1 * tArr.getD j 1)
  have hcompBA := computeFibres_complete le htotal htrans hanti n m
    (fun i j => tArr.getD j 1 * sArr.getD i 1)
  let fibStep : (Nat × List (CNF.Clause Nat)) → (G × List (Nat × Nat)) →
      Nat × List (CNF.Clause Nat) :=
    fun (nv, acc) (g, pairs) =>
      let target := if g = (1 : G) then 1 else 0
      let k := pairs.length
      let lits := pairs.flatMap fun (i, j) =>
        [(3 * n + 2 * m + 2 * (i * m + j), true),
         (3 * n + 2 * m + 2 * (i * m + j) + 1, false)]
      let (nv', cls) := exactCountCNF nv lits (k + target)
      (nv', cls ++ acc)
  have hAB := foldl_encodeFibres_spec (1 : G) n m fibresAB nvStart [] σ₀ le_rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun g ps hgp p hp =>
      ⟨(hcompAB.2.1 g ps p.1 p.2 hgp hp).1, (hcompAB.2.1 g ps p.1 p.2 hgp hp).2.1⟩)
    (fun g ps hgp => hfibre_sum _ hconvAB g ps hgp)
  set rAB := fibresAB.foldl fibStep (nvStart, [])
  rcases hAB with ⟨hnv1, hvars1, σ₁, hagree1, hsat1⟩
  have hBA_cnt : ∀ g pairs, (g, pairs) ∈ fibresBA →
      countTrue σ₁ (pairs.flatMap fun p =>
        [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
         (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) =
      pairs.length + (if g = 1 then 1 else 0) := by
    intro g pairs hgp
    have hcongr : countTrue σ₁ (pairs.flatMap fun p =>
        [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
         (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) =
      countTrue σ₀ (pairs.flatMap fun p =>
        [(3 * n + 2 * m + 2 * (p.1 * m + p.2), true),
         (3 * n + 2 * m + 2 * (p.1 * m + p.2) + 1, false)]) := by
      apply countTrue_congr
      intro l hl
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ⟨⟨i, j⟩, hij, rfl | rfl⟩
      · obtain ⟨hi, hj, _⟩ := hcompBA.2.1 g pairs i j hgp hij
        have hlt := hmul_lt i hi j hj
        have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
          have h2 : 2 * (n * m) = 2 * n * m := by ring
          linarith
        exact hagree1 _ (by dsimp only [nvStart]; omega)
      · obtain ⟨hi, hj, _⟩ := hcompBA.2.1 g pairs i j hgp hij
        have hlt := hmul_lt i hi j hj
        have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
          have h2 : 2 * (n * m) = 2 * n * m := by ring
          linarith
        exact hagree1 _ (by dsimp only [nvStart]; omega)
    rw [hcongr]
    exact hfibre_sum _ hconvBA g pairs hgp
  have hBA := foldl_encodeFibres_spec (1 : G) n m fibresBA rAB.1 [] σ₁ hnv1
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun g ps hgp p hp =>
      ⟨(hcompBA.2.1 g ps p.1 p.2 hgp hp).1, (hcompBA.2.1 g ps p.1 p.2 hgp hp).2.1⟩)
    hBA_cnt
  rcases hBA with ⟨hnv2, _, σ₂, hagree2, hsat2⟩
  have hagree02 : ∀ v < 3 * n + 2 * m + 2 * n * m, σ₂ v = σ₀ v := fun v hv =>
    (hagree2 v (Nat.lt_of_lt_of_le hv hnv1)).trans (hagree1 v hv)
  -- Show `σ₂` satisfies `encodeSignedUnitCNF 1 (· * ·) le S T`.
  have hsat_all : CNF.eval σ₂ (encodeSignedUnitCNF (1 : G) (· * ·) le S T) = true := by
    unfold encodeSignedUnitCNF
    dsimp only
    dsimp only [n, m] at hagree02 hσ₀_aPos hσ₀_aNeg hσ₀_bPos hσ₀_bNeg hσ₀_aNz hσ₀_pPos hσ₀_pNeg
    dsimp only [n, m] at hmul_lt hnv1 hnv2
    rw [sat_cnf_iff]
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (((((hc | hc) | hc) | hc) | hc) | hc) | hc
    · -- exclA
      simp only [List.mem_map, List.mem_range] at hc
      rcases hc with ⟨i, hi, rfl⟩
      rw [eval_mkClause]
      by_cases h1 : valA i = 1
      · refine ⟨(2 * i + 1, false), by simp, ?_⟩
        rw [hagree02 _ (by omega), hσ₀_aNeg i hi]; exact decide_eq_false (by omega)
      · refine ⟨(2 * i, false), by simp, ?_⟩
        rw [hagree02 _ (by omega), hσ₀_aPos i hi]; exact decide_eq_false h1
    · -- exclB
      simp only [List.mem_map, List.mem_range] at hc
      rcases hc with ⟨j, hj, rfl⟩
      rw [eval_mkClause]
      by_cases h1 : valB j = 1
      · refine ⟨(2 * n + 2 * j + 1, false), by simp [n], ?_⟩
        rw [hagree02 _ (by omega), hσ₀_bNeg j hj]; exact decide_eq_false (by omega)
      · refine ⟨(2 * n + 2 * j, false), by simp [n], ?_⟩
        rw [hagree02 _ (by omega), hσ₀_bPos j hj]; exact decide_eq_false h1
    · -- defNz
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨i, hi, rfl | rfl | rfl⟩ <;> rw [eval_mkClause]
      · rcases hvalA_range i with h | h | h
        · exact ⟨(2 * i, false), by simp, by
            rw [hagree02 _ (by omega), hσ₀_aPos i hi]; exact decide_eq_false (by omega)⟩
        · exact ⟨(2 * n + 2 * m + i, true), by simp [n, m], by
            rw [hagree02 _ (by omega), hσ₀_aNz i hi]; exact decide_eq_true (by omega)⟩
        · exact ⟨(2 * i, false), by simp, by
            rw [hagree02 _ (by omega), hσ₀_aPos i hi]; exact decide_eq_false (by omega)⟩
      · rcases hvalA_range i with h | h | h
        · exact ⟨(2 * i + 1, false), by simp, by
            rw [hagree02 _ (by omega), hσ₀_aNeg i hi]; exact decide_eq_false (by omega)⟩
        · exact ⟨(2 * i + 1, false), by simp, by
            rw [hagree02 _ (by omega), hσ₀_aNeg i hi]; exact decide_eq_false (by omega)⟩
        · exact ⟨(2 * n + 2 * m + i, true), by simp [n, m], by
            rw [hagree02 _ (by omega), hσ₀_aNz i hi]; exact decide_eq_true (by omega)⟩
      · rcases hvalA_range i with h | h | h
        · exact ⟨(2 * n + 2 * m + i, false), by simp [n, m], by
            rw [hagree02 _ (by omega), hσ₀_aNz i hi]; exact decide_eq_false (by omega)⟩
        · exact ⟨(2 * i, true), by simp, by
            rw [hagree02 _ (by omega), hσ₀_aPos i hi]; exact decide_eq_true h⟩
        · exact ⟨(2 * i + 1, true), by simp, by
            rw [hagree02 _ (by omega), hσ₀_aNeg i hi]; exact decide_eq_true h⟩
    · -- nontriv: two distinct support elements give two distinct indices `i₁ ≠ i₂` with `valA ≠ 0`
      obtain ⟨g₁, hg₁, g₂, hg₂, hgne⟩ := Finset.one_lt_card.mp (by omega : 1 < α.coeff.support.card)
      obtain ⟨i₁, hi₁, hSi₁, hf₁⟩ := exists_firstOcc S (hsuppA g₁ hg₁)
      obtain ⟨i₂, hi₂, hSi₂, hf₂⟩ := exists_firstOcc S (hsuppA g₂ hg₂)
      have hine : i₁ ≠ i₂ := fun heq => hgne (by rw [← hSi₁, ← hSi₂]; congr 1)
      have hv1 : valA i₁ ≠ 0 := by
        intro h0
        have hc := ternaryVal_cast (hternA g₁)
        have hv : valA i₁ = ternaryVal (α.coeff g₁) := by
          dsimp only [valA]; rw [dite_eq_left hi₁, ite_eq_left hf₁, hSi₁]
        rw [← hv, h0, Int.cast_zero] at hc
        exact Finsupp.mem_support_iff.mp hg₁ hc.symm
      have hv2 : valA i₂ ≠ 0 := by
        intro h0
        have hc := ternaryVal_cast (hternA g₂)
        have hv : valA i₂ = ternaryVal (α.coeff g₂) := by
          dsimp only [valA]; rw [dite_eq_left hi₂, ite_eq_left hf₂, hSi₂]
        rw [← hv, h0, Int.cast_zero] at hc
        exact Finsupp.mem_support_iff.mp hg₂ hc.symm
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
      rcases hc with rfl | ⟨v, ⟨k, hk, rfl⟩, rfl⟩
      · rw [eval_mkClause]
        refine ⟨(2 * n + 2 * m + i₁, true), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨2 * n + 2 * m + i₁,
            List.mem_map.mpr ⟨i₁, List.mem_range.mpr hi₁, rfl⟩, rfl⟩
        · rw [hagree02 _ (by omega), hσ₀_aNz i₁ hi₁]; exact decide_eq_true hv1
      · rw [eval_mkClause]
        by_cases hk1 : k = i₁
        · refine ⟨(2 * n + 2 * m + i₂, true), List.mem_cons_of_mem _ ?_, ?_⟩
          · refine List.mem_map.mpr ⟨2 * n + 2 * m + i₂, List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨i₂, List.mem_range.mpr hi₂, rfl⟩, ?_⟩, rfl⟩
            exact bne_iff_ne.mpr (by omega)
          · rw [hagree02 _ (by omega), hσ₀_aNz i₂ hi₂]; exact decide_eq_true hv2
        · refine ⟨(2 * n + 2 * m + i₁, true), List.mem_cons_of_mem _ ?_, ?_⟩
          · refine List.mem_map.mpr ⟨2 * n + 2 * m + i₁, List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨i₁, List.mem_range.mpr hi₁, rfl⟩, ?_⟩, rfl⟩
            exact bne_iff_ne.mpr (by omega)
          · rw [hagree02 _ (by omega), hσ₀_aNz i₁ hi₁]; exact decide_eq_true hv1
    · -- prodDefs
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨i, hi, j, hj, hcl⟩
      have hlt := hmul_lt i hi j hj
      have hmul2 : 2 * (i * m + j) + 1 < 2 * n * m := by
        have h2 : 2 * (n * m) = 2 * n * m := by ring
        linarith
      have haP := (hagree02 _ (by omega)).trans (hσ₀_aPos i hi)
      have haN := (hagree02 _ (by omega)).trans (hσ₀_aNeg i hi)
      have hbP := (hagree02 _ (by omega)).trans (hσ₀_bPos j hj)
      have hbN := (hagree02 _ (by omega)).trans (hσ₀_bNeg j hj)
      have hpP := (hagree02 _ (by linarith)).trans (hσ₀_pPos i hi j hj)
      have hpN := (hagree02 _ (by linarith)).trans (hσ₀_pNeg i hi j hj)
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [eval_mkClause] <;>
        rcases hvalA_range i with ha | ha | ha <;>
        rcases hvalB_range j with hb | hb | hb <;>
        simp [haP, haN, hbP, hbN, hpP, hpN, ha, hb]
    · -- clsAB
      have hAB_mem : c ∈ rAB.2 := by
        change c ∈ (fibresAB.foldl fibStep
          (nvStart,
            if fibresAB.any (fun fb => decide (fb.1 = (1 : G))) then [] else [mkClause []])).2 at hc
        rw [ite_eq_left hone_in_AB] at hc
        exact hc
      rw [eval_clause_congr_lt hagree2 (hvars1 c hAB_mem)]
      exact hsat1 c hAB_mem
    · -- clsBA
      have hBA_mem : c ∈ (fibresBA.foldl fibStep (rAB.1, [])).2 := by
        change c ∈ (fibresBA.foldl fibStep
          ((fibresAB.foldl fibStep
            (nvStart,
              if fibresAB.any (fun fb => decide (fb.1 = (1 : G))) then [] else [mkClause []])).1,
            if fibresBA.any (fun fb => decide (fb.1 = (1 : G))) then [] else [mkClause []])).2 at hc
        rw [ite_eq_left hone_in_AB, ite_eq_left hone_in_BA] at hc
        exact hc
      exact hsat2 c hBA_mem
  have hfalse : CNF.eval σ₂ (encodeSignedUnitCNF (1 : G) (· * ·) le S T) = false := hunsat σ₂
  rw [hsat_all] at hfalse
  exact Bool.noConfusion hfalse

/-! ### Headline theorem 15: Positive witness soundness -/

/-- Interpret a sparse integer association list as an element of `MonoidAlgebra R G`. -/
private noncomputable def ofSparseInt {R G : Type*} [Ring R] (l : List (G × ℤ)) :
    MonoidAlgebra R G :=
  (l.map fun p => MonoidAlgebra.single p.1 (p.2 : R)).sum

private lemma coeff_ofSparseInt {R G : Type*} [Ring R] [DecidableEq G]
    (l : List (G × ℤ)) (g : G) :
    (ofSparseInt (R := R) l).coeff g =
      (((l.filter fun p => decide (p.1 = g)).foldl (fun acc p => acc + p.2) 0 : ℤ) : R) := by
  have hfold : ∀ (xs : List (G × ℤ)) (init : ℤ),
      xs.foldl (fun acc p => acc + p.2) init = init + (xs.map Prod.snd).sum := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + hd.2)]
      ring
  rw [hfold, zero_add]
  induction l with
  | nil => simp [ofSparseInt]
  | cons hd tl ih =>
    simp only [ofSparseInt, List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, List.filter_cons]
    dsimp only [ofSparseInt] at ih
    by_cases h : hd.1 = g
    · simp only [h, ↓reduceIte, decide_true, List.map_cons, List.sum_cons, Int.cast_add, ih]
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, zero_add, ih]

private lemma ofSparseInt_mul {R G : Type*} [Ring R] [Group G] [DecidableEq G]
    (u v : List (G × ℤ)) :
    ofSparseInt (R := R) u * ofSparseInt (R := R) v =
      ofSparseInt (R := R) (sparseMulInt (· * ·) u v) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  -- Left-hand side: expand `ofSparseInt u * ofSparseInt v` via `raw`
  let raw := u.flatMap fun (a, ca) => v.map fun (b, cb) => (a * b, ca * cb)
  have hlhs : (ofSparseInt (R := R) u * ofSparseInt (R := R) v).coeff g =
      (ofSparseInt (R := R) raw).coeff g := by
    have hsingle_mul : ∀ (a : G) (ca : ℤ) (v' : List (G × ℤ)),
        (MonoidAlgebra.single a (ca : R) * ofSparseInt (R := R) v').coeff g =
        (ofSparseInt (R := R) (v'.map fun (b, cb) => (a * b, ca * cb))).coeff g := by
      intro a ca v'
      induction v' with
      | nil => simp [ofSparseInt]
      | cons hdv tlv ihv =>
        rcases hdv with ⟨b, cb⟩
        simp only [ofSparseInt, List.map_cons, List.sum_cons, mul_add,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, Finsupp.add_apply,
          Int.cast_mul] at ihv ⊢
        rw [ihv]
    have haux : ∀ (u' : List (G × ℤ)),
        (ofSparseInt (R := R) u' * ofSparseInt (R := R) v).coeff g =
        (ofSparseInt (R := R)
          (u'.flatMap fun (a, ca) => v.map fun (b, cb) => (a * b, ca * cb))).coeff g := by
      intro u'
      induction u' with
      | nil => simp [ofSparseInt]
      | cons hd tl ih =>
        rcases hd with ⟨a, ca⟩
        simp only [ofSparseInt, List.map_cons, List.sum_cons, add_mul, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
        rw [ih]
        congr 1
        simpa only [ofSparseInt] using hsingle_mul a ca v
    exact haux u
  rw [hlhs, coeff_ofSparseInt]
  -- Right-hand side: `sparseMulInt` groups `raw` by deduplicated keys and drops zeros.
  set keys := (raw.map Prod.fst).eraseDups
  set s : G → ℤ := fun k => (raw.filter fun p => decide (p.1 = k)).foldl (fun acc p => acc + p.2) 0
  have hnd_keys : keys.Nodup := by
    have haux : ∀ (l : List G), l.eraseDups.Nodup := by
      intro l
      have hpw : ∀ (as seen : List G), seen.Nodup →
          (List.eraseDupsBy.loop (· == ·) as seen).Nodup := by
        intro as
        induction as with
        | nil => intro seen hs; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hs
        | cons a tl ih =>
          intro seen hs
          simp only [List.eraseDupsBy.loop]
          cases hmem : seen.any (fun x2 => a == x2)
          · apply ih (a :: seen)
            rw [List.nodup_cons]
            refine ⟨?_, hs⟩
            intro ha
            have ht : seen.any (fun x2 => a == x2) = true :=
              List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
            rw [ht] at hmem
            cases hmem
          · exact ih seen hs
      exact hpw l [] List.nodup_nil
    exact haux (raw.map Prod.fst)
  have hcoeff_sm :
      (ofSparseInt (R := R)
        (keys.filterMap fun k => if s k == 0 then none else some (k, s k))).coeff g =
      (s g : R) := by
    have haux : ∀ (ks : List G), ks.Nodup →
        (ofSparseInt (R := R)
          (ks.filterMap fun k => if s k == 0 then none else some (k, s k))).coeff g =
        if g ∈ ks then (s g : R) else 0 := by
      intro ks
      induction ks with
      | nil => intro _; simp [ofSparseInt]
      | cons k rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.filterMap_cons]
        by_cases hsk : s k = 0
        · simp only [hsk, beq_self_eq_true, ↓reduceIte]
          rw [ih hnd.2]
          by_cases hgk : g = k
          · subst hgk; simp [hnd.1, hsk]
          · simp [hgk]
        · simp only [beq_false_of_ne hsk, Bool.false_eq_true, ↓reduceIte]
          simp only [ofSparseInt, List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add,
            Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
          have hih := ih hnd.2
          dsimp only [ofSparseInt] at hih
          rw [hih]
          by_cases hgk : g = k
          · subst hgk; simp [hnd.1]
          · simp [hgk, Ne.symm hgk]
    rw [haux keys hnd_keys]
    by_cases hmem : g ∈ keys
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      have hnot_raw : ∀ p ∈ raw, p.1 ≠ g := by
        intro p hp heq
        apply hmem
        exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p, hp, heq⟩)
      have hfilt : raw.filter (fun p => decide (p.1 = g)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp [hnot_raw p hp]
      simp [s, hfilt]
  exact hcoeff_sm.symm

/-- **Positive witness soundness**: any sparse integral unit pair accepted by `checkSignedUnit`
refutes `Collision.HasTrivialUnits R G` over every nontrivial ring `R` of characteristic `0`. -/
theorem checkSignedUnit_sound {R G : Type*} [Ring R] [Nontrivial R] [CharZero R]
    [Group G] [DecidableEq G]
    (uList vList : List (G × ℤ))
    (h : checkSignedUnit (1 : G) (· * ·) uList vList = true) :
    ¬ Collision.HasTrivialUnits R G := by
  dsimp only [checkSignedUnit] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnd, hlen⟩, huv⟩, hvu⟩
  set uClean := uList.filter fun p => p.2 != 0
  set vClean := vList.filter fun p => p.2 != 0
  let α : MonoidAlgebra R G := ofSparseInt uClean
  let β : MonoidAlgebra R G := ofSparseInt vClean
  have hαβ : α * β = 1 := by
    dsimp only [α, β]
    rw [ofSparseInt_mul, huv]
    simp [ofSparseInt, MonoidAlgebra.one_def]
  have hβα : β * α = 1 := by
    dsimp only [α, β]
    rw [ofSparseInt_mul, hvu]
    simp [ofSparseInt, MonoidAlgebra.one_def]
  let u : (MonoidAlgebra R G)ˣ := Units.mk α β hαβ hβα
  -- Compute `(u : MonoidAlgebra R G).coeff g` for `g ∈ uClean.map Prod.fst`.
  have hcoeff_mem : ∀ p ∈ uClean, α.coeff p.1 = (p.2 : R) := by
    have haux : ∀ (l : List (G × ℤ)), (l.map Prod.fst).Nodup →
        ∀ p ∈ l, (ofSparseInt (R := R) l).coeff p.1 = (p.2 : R) := by
      intro l
      induction l with
      | nil => intro _ p hp; simp at hp
      | cons hd tl ih =>
        intro hnd' p hp
        simp only [List.map_cons, List.nodup_cons] at hnd'
        simp only [ofSparseInt, List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        rcases List.mem_cons.mp hp with rfl | htl
        · rw [ite_eq_left rfl]
          have hzero : (ofSparseInt (R := R) tl).coeff p.1 = 0 := by
            rw [coeff_ofSparseInt]
            have hfilt : tl.filter (fun q => decide (q.1 = p.1)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq
              have hne : q.1 ≠ p.1 := fun heq => hnd'.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
              simp [hne]
            simp [hfilt]
          dsimp only [ofSparseInt] at hzero
          rw [hzero, add_zero]
        · have hne : hd.1 ≠ p.1 := fun heq => hnd'.1 (List.mem_map.mpr ⟨p, htl, heq.symm⟩)
          rw [ite_eq_right hne, zero_add]
          exact ih hnd'.2 p htl
    exact haux uClean hnd
  -- Extract two distinct elements from `uClean` (since `2 ≤ uClean.length` and keys are `Nodup`).
  have hex2 : ∃ p₁ p₂, p₁ ∈ uClean ∧ p₂ ∈ uClean ∧ p₁.1 ≠ p₂.1 := by
    cases huc : uClean with
    | nil => rw [huc] at hlen; simp at hlen
    | cons p₁ t₁ =>
      cases t₁ with
      | nil => rw [huc] at hlen; simp at hlen
      | cons p₂ rest =>
        refine ⟨p₁, p₂, by simp, by simp, ?_⟩
        rw [huc] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun heq => hnd.1 (Or.inl heq)
  obtain ⟨p₁, p₂, hp₁_mem, hp₂_mem, hpne⟩ := hex2
  have hp₁_nz : p₁.2 ≠ 0 := by
    have := (List.mem_filter.mp hp₁_mem).2
    simpa using this
  have hp₂_nz : p₂.2 ≠ 0 := by
    have := (List.mem_filter.mp hp₂_mem).2
    simpa using this
  have hm1 : p₁.1 ∈ (u : MonoidAlgebra R G).coeff.support := by
    rw [Finsupp.mem_support_iff]
    change α.coeff p₁.1 ≠ 0
    rw [hcoeff_mem p₁ hp₁_mem]
    exact Int.cast_ne_zero.mpr hp₁_nz
  have hm2 : p₂.1 ∈ (u : MonoidAlgebra R G).coeff.support := by
    rw [Finsupp.mem_support_iff]
    change α.coeff p₂.1 ≠ 0
    rw [hcoeff_mem p₂ hp₂_mem]
    exact Int.cast_ne_zero.mpr hp₂_nz
  intro htriv
  have hcard1 := (Collision.hasTrivialUnits_iff_support_card_eq_one.mp htriv) u
  have hcard2 : 1 < (u : MonoidAlgebra R G).coeff.support.card :=
    Finset.one_lt_card.mpr ⟨p₁.1, hm1, p₂.1, hm2, hpne⟩
  omega

end Units0.Proved
