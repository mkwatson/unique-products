/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.SoundnessBase
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Soundness of `SatLift.Encode.encodeF2CNF` (Theorem 2)

Proves `encodeF2CNF_sound`: over `ZMod 2`, for any group homomorphism `φ : G →* Q` injective on
`W₁` and `W₂` and any nontrivial two-sided unit `u` with `supp u ⊆ W₁` and `supp u⁻¹ ⊆ W₂`, the
exact `𝔽₂` parity-chain CNF `encodeF2CNF (W₁.map φ) (W₂.map φ)` is satisfiable.
-/

@[expose] public section

namespace SatLift.Soundness

open BVS LratBits SatLift.BvsCNF SatLift.Encode

/-- Fold of boolean XOR over a list of variables under assignment `a`. -/
private def xorList (a : Nat → Bool) (vs : List Nat) : Bool :=
  vs.foldl (fun acc v => acc ^^ a v) false

private lemma xorList_cons (a : Nat → Bool) (v : Nat) (vs : List Nat) :
    xorList a (v :: vs) = (a v ^^ xorList a vs) := by
  unfold xorList
  have hgen : ∀ (xs : List Nat) (b : Bool),
      xs.foldl (fun acc w => acc ^^ a w) b = (b ^^ xs.foldl (fun acc w => acc ^^ a w) false) := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (b ^^ a x), ih (a x), Bool.xor_assoc]
  simpa [List.foldl_cons] using hgen vs (a v)

private lemma xorList_append (a : Nat → Bool) (xs ys : List Nat) :
    xorList a (xs ++ ys) = (xorList a xs ^^ xorList a ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs ih => simp [xorList_cons, ih, Bool.xor_assoc]

/-- `emitXorChain` preserves existing satisfied clauses on variables `< nv` and extends `a` to
satisfy all newly emitted XOR-chain clauses, with all new variables `< nv'`. -/
private lemma emitXorChain_sound (vs : Array Nat) (rhs : Bool) (nv : Nat)
    (acc : Array BVS.Clause) (a : Nat → Bool)
    (hvs_lt : ∀ v ∈ vs.toList, v < nv)
    (hacc_lt : ∀ c ∈ acc.toList, ∀ l ∈ c, l.1 < nv)
    (hacc_sat : ∀ c ∈ acc.toList, ClauseTrue a c)
    (hxor : xorList a vs.toList = rhs) :
    let res := emitXorChain vs rhs nv acc
    nv ≤ res.1 ∧
    (∀ c ∈ res.2.toList, ∀ l ∈ c, l.1 < res.1) ∧
    ∃ a' : Nat → Bool,
      (∀ v < nv, a' v = a v) ∧
      (∀ c ∈ res.2.toList, ClauseTrue a' c) := by
  unfold emitXorChain
  dsimp only [Id.run, pure, bind]
  by_cases h0 : (vs.size == 0) = true
  · simp only [h0, ↓reduceIte]
    have hnil : vs.toList = [] := by
      have : vs.size = 0 := beq_iff_eq.mp h0
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    rw [hnil, xorList, List.foldl_nil] at hxor
    have hrhs : rhs = false := hxor.symm
    subst hrhs
    exact ⟨le_rfl, hacc_lt, a, fun _ _ => rfl, hacc_sat⟩
  · by_cases h1 : (vs.size == 1) = true
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      have hsz1 : vs.size = 1 := beq_iff_eq.mp h1
      have hlt0 : 0 < vs.size := by omega
      have hlist : vs.toList = [vs[0]'hlt0] := by
        cases hvs : vs.toList with
        | nil =>
          have : vs.size = 0 := by rw [← Array.length_toList, hvs]; rfl
          omega
        | cons x xs =>
          cases xs with
          | nil =>
            have hx : vs[0]'hlt0 = x := by rw [← Array.getElem_toList hlt0]; simp [hvs]
            rw [hx]
          | cons y ys =>
            have : vs.size ≥ 2 := by rw [← Array.length_toList, hvs]; simp
            omega
      rw [hlist, xorList_cons, xorList, List.foldl_nil, Bool.xor_false] at hxor
      refine ⟨le_rfl, ?_, a, fun _ _ => rfl, ?_⟩
      · intro c hc l hl
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hacc_lt c hc l hl
        · simp only [List.mem_singleton] at hl; subst hl
          rw [getElem!_pos vs 0 hlt0]
          exact hvs_lt _ (Array.getElem_mem_toList hlt0)
      · intro c hc
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hacc_sat c hc
        · exact clauseTrue_of_mem (v := vs[0]!) (b := rhs) (by simp)
            (by rw [getElem!_pos vs 0 hlt0]; exact hxor)
    · by_cases h2 : (vs.size == 2) = true
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hsz2 : vs.size = 2 := beq_iff_eq.mp h2
        have hlt0 : 0 < vs.size := by omega
        have hlt1 : 1 < vs.size := by omega
        have hlist : vs.toList = [vs[0]'hlt0, vs[1]'hlt1] := by
          cases hvs : vs.toList with
          | nil =>
            have : vs.size = 0 := by rw [← Array.length_toList, hvs]; rfl
            omega
          | cons x xs =>
            cases xs with
            | nil =>
              have : vs.size = 1 := by rw [← Array.length_toList, hvs]; rfl
              omega
            | cons y ys =>
              cases ys with
              | nil =>
                have hx : vs[0]'hlt0 = x := by rw [← Array.getElem_toList hlt0]; simp [hvs]
                have hy : vs[1]'hlt1 = y := by rw [← Array.getElem_toList hlt1]; simp [hvs]
                rw [hx, hy]
              | cons z zs =>
                have : vs.size ≥ 3 := by rw [← Array.length_toList, hvs]; simp
                omega
        rw [hlist, xorList_cons, xorList_cons, xorList, List.foldl_nil, Bool.xor_false] at hxor
        have hv0_lt : vs[0]! < nv := by
          rw [getElem!_pos vs 0 hlt0]; exact hvs_lt _ (Array.getElem_mem_toList hlt0)
        have hv1_lt : vs[1]! < nv := by
          rw [getElem!_pos vs 1 hlt1]; exact hvs_lt _ (Array.getElem_mem_toList hlt1)
        have hxor' : (a vs[0]! ^^ a vs[1]!) = rhs := by
          rwa [getElem!_pos vs 0 hlt0, getElem!_pos vs 1 hlt1]
        cases rhs
        · simp only [Bool.not_false, ↓reduceIte]
          refine ⟨le_rfl, ?_, a, fun _ _ => rfl, ?_⟩
          · intro c hc l hl
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (hc | rfl) | rfl
            · exact hacc_lt c hc l hl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption
          · intro c hc
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (hc | rfl) | rfl
            · exact hacc_sat c hc
            · cases hA0 : a vs[0]! <;> cases hA1 : a vs[1]! <;> simp_all [ClauseTrue]
            · cases hA0 : a vs[0]! <;> cases hA1 : a vs[1]! <;> simp_all [ClauseTrue]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨le_rfl, ?_, a, fun _ _ => rfl, ?_⟩
          · intro c hc l hl
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (hc | rfl) | rfl
            · exact hacc_lt c hc l hl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption
          · intro c hc
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (hc | rfl) | rfl
            · exact hacc_sat c hc
            · cases hA0 : a vs[0]! <;> cases hA1 : a vs[1]! <;> simp_all [ClauseTrue]
            · cases hA0 : a vs[0]! <;> cases hA1 : a vs[1]! <;> simp_all [ClauseTrue]
      · -- `vs.size ≥ 3`
        simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hsz3 : vs.size ≥ 3 := by
          have hn0 : vs.size ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
          have hn1 : vs.size ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
          have hn2 : vs.size ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
          omega
        let steps := vs.size - 3
        -- Match the exact `do`-block tuple order `(curNv, out, cur)`!
        let loopBody : Nat → (Nat × Array BVS.Clause × Nat) → (Nat × Array BVS.Clause × Nat) :=
          fun t (curNv, out, cur) =>
            let k := vs.size - 2 - t
            let b := vs[k]!
            let c := curNv
            let out1 := (((out.push [(cur, false), (b, false), (c, false)]).push
              [(cur, true), (b, true), (c, false)]).push
              [(cur, false), (b, true), (c, true)]).push
              [(cur, true), (b, false), (c, true)]
            (curNv + 1, out1, c)
        have hloop := forIn_range_inv steps (nv, acc, vs[vs.size - 1]!) loopBody
          (fun t (curNv, out, cur) =>
            curNv = nv + t ∧
            cur < curNv ∧
            (∀ c ∈ out.toList, ∀ l ∈ c, l.1 < curNv) ∧
            ∃ a' : Nat → Bool,
              (∀ v < nv, a' v = a v) ∧
              (∀ c ∈ out.toList, ClauseTrue a' c) ∧
              a' cur = xorList a (vs.toList.drop (vs.size - 1 - t)))
          (by
            have hlast_lt : vs.size - 1 < vs.size := by omega
            have hdrop : vs.toList.drop (vs.size - 1) = [vs[vs.size - 1]'hlast_lt] := by
              have hlen : (vs.toList.drop (vs.size - 1)).length = 1 := by simp; omega
              cases hd : vs.toList.drop (vs.size - 1) with
              | nil => rw [hd] at hlen; simp at hlen
              | cons x xs =>
                cases xs with
                | nil =>
                  have hge : (vs.toList.drop (vs.size - 1))[0]'(by rw [hd]; simp) =
                      vs.toList[vs.size - 1 + 0]'(by simp; omega) := List.getElem_drop
                  simp only [hd, List.getElem_cons_zero, add_zero, Array.getElem_toList] at hge
                  rw [hge]
                | cons y ys => rw [hd] at hlen; simp at hlen
            refine ⟨by omega, ?_, hacc_lt, a, fun _ _ => rfl, hacc_sat, ?_⟩
            · rw [getElem!_pos vs (vs.size - 1) hlast_lt]
              exact hvs_lt _ (Array.getElem_mem_toList hlast_lt)
            · rw [Nat.sub_zero, getElem!_pos vs (vs.size - 1) hlast_lt, hdrop, xorList_cons,
                xorList, List.foldl_nil, Bool.xor_false])
          (fun t ht (curNv, out, cur) ⟨hcnv, hcur_lt, hout_lt, a', hagree, hout_sat, hacur⟩ => by
            dsimp only [loopBody]
            set k := vs.size - 2 - t
            have hk_lt : k < vs.size := by omega
            have hb_lt : vs[k]! < curNv := by
              rw [getElem!_pos vs k hk_lt]
              exact lt_of_lt_of_le (hvs_lt _ (Array.getElem_mem_toList hk_lt)) (by omega)
            let a'' : Nat → Bool := fun v => if v = curNv then (a' cur ^^ a' vs[k]!) else a' v
            have ha''_lt : ∀ v < curNv, a'' v = a' v := fun v hv => by
              simp [a'', Nat.ne_of_lt hv]
            have ha''_cur : a'' cur = a' cur := ha''_lt cur hcur_lt
            have ha''_b : a'' vs[k]! = a' vs[k]! := ha''_lt vs[k]! hb_lt
            have ha''_c : a'' curNv = (a' cur ^^ a' vs[k]!) := by simp [a'']
            have hdrop_step : vs.toList.drop (vs.size - 1 - (t + 1)) =
                vs[k]! :: vs.toList.drop (vs.size - 1 - t) := by
              have heq1 : vs.size - 1 - (t + 1) = k := by omega
              have heq2 : vs.size - 1 - t = k + 1 := by omega
              rw [heq1, heq2, getElem!_pos vs k hk_lt, ← Array.getElem_toList hk_lt]
              exact (List.cons_getElem_drop_succ (h := by simp; omega)).symm
            refine ⟨by omega, by omega, ?_, a'', ?_, ?_, ?_⟩
            · intro c hc l hl
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with (((hc | rfl) | rfl) | rfl) | rfl
              · exact Nat.lt_succ_of_lt (hout_lt c hc l hl)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
            · intro v hv; rw [ha''_lt v (by omega), hagree v hv]
            · intro c hc
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with (((hc | rfl) | rfl) | rfl) | rfl
              · exact clauseTrue_of_agree ha''_lt (hout_lt c hc) (hout_sat c hc)
              · cases h1 : a' cur <;> cases h2 : a' vs[k]! <;>
                  simp [ClauseTrue, ha''_cur, ha''_b, ha''_c, h1, h2]
              · cases h1 : a' cur <;> cases h2 : a' vs[k]! <;>
                  simp [ClauseTrue, ha''_cur, ha''_b, ha''_c, h1, h2]
              · cases h1 : a' cur <;> cases h2 : a' vs[k]! <;>
                  simp [ClauseTrue, ha''_cur, ha''_b, ha''_c, h1, h2]
              · cases h1 : a' cur <;> cases h2 : a' vs[k]! <;>
                  simp [ClauseTrue, ha''_cur, ha''_b, ha''_c, h1, h2]
            · rw [ha''_c, hdrop_step, xorList_cons, hacur]
              have hbv_lt : vs[k]! < nv := by
                rw [getElem!_pos vs k hk_lt]; exact hvs_lt _ (Array.getElem_mem_toList hk_lt)
              rw [hagree vs[k]! hbv_lt, Bool.xor_comm])
        set fin := Id.run ([:steps].forIn' (nv, acc, vs[vs.size - 1]!)
          (fun t _ st => pure (ForInStep.yield (loopBody t st))))
        have hcnv : fin.1 = nv + steps := hloop.1
        have hcur_lt : fin.2.2 < fin.1 := hloop.2.1
        have hout_lt : ∀ c ∈ fin.2.1.toList, ∀ l ∈ c, l.1 < fin.1 := hloop.2.2.1
        obtain ⟨a', hagree, hout_sat, hacur⟩ := hloop.2.2.2
        have hlt0 : 0 < vs.size := by omega
        have hlt1 : 1 < vs.size := by omega
        have hv0_lt : vs[0]! < nv := by
          rw [getElem!_pos vs 0 hlt0]; exact hvs_lt _ (Array.getElem_mem_toList hlt0)
        have hv1_lt : vs[1]! < nv := by
          rw [getElem!_pos vs 1 hlt1]; exact hvs_lt _ (Array.getElem_mem_toList hlt1)
        have hsplit2 : vs.toList = vs[0]! :: vs[1]! :: vs.toList.drop 2 := by
          have h0e : vs[0]! = vs.toList[0]'(by simp; omega) := by
            rw [getElem!_pos vs 0 hlt0, Array.getElem_toList]
          have h1e : vs[1]! = vs.toList[1]'(by simp; omega) := by
            rw [getElem!_pos vs 1 hlt1, Array.getElem_toList]
          rw [h0e, h1e]
          have hd1 := (List.cons_getElem_drop_succ (l := vs.toList) (n := 1) (h := by simp; omega)).symm
          have hd0 := (List.cons_getElem_drop_succ (l := vs.toList) (n := 0) (h := by simp; omega)).symm
          rw [← hd1, ← hd0]; simp
        have hstep_idx : vs.size - 1 - steps = 2 := by omega
        rw [hstep_idx] at hacur
        have hfinal_xor : (a' vs[0]! ^^ a' vs[1]! ^^ a' fin.2.2) = rhs := by
          have hacur' : a' fin.2.2 = xorList a (vs.toList.drop 2) := hacur
          rw [hagree vs[0]! hv0_lt, hagree vs[1]! hv1_lt, hacur', ← hxor, hsplit2,
            xorList_cons, xorList_cons, ← Bool.xor_assoc]
          rfl
        cases rhs
        · change nv ≤ fin.1 ∧
            (∀ c ∈ ((((fin.2.1.push [(vs[0]!, true), (vs[1]!, true), (fin.2.2, false)]).push
                [(vs[0]!, true), (vs[1]!, false), (fin.2.2, true)]).push
                [(vs[0]!, false), (vs[1]!, true), (fin.2.2, true)]).push
                [(vs[0]!, false), (vs[1]!, false), (fin.2.2, false)]).toList, ∀ l ∈ c, l.1 < fin.1) ∧
            ∃ aOut : Nat → Bool, (∀ v < nv, aOut v = a v) ∧
              ∀ c ∈ ((((fin.2.1.push [(vs[0]!, true), (vs[1]!, true), (fin.2.2, false)]).push
                [(vs[0]!, true), (vs[1]!, false), (fin.2.2, true)]).push
                [(vs[0]!, false), (vs[1]!, true), (fin.2.2, true)]).push
                [(vs[0]!, false), (vs[1]!, false), (fin.2.2, false)]).toList, ClauseTrue aOut c
          refine ⟨by omega, ?_, a', hagree, ?_⟩
          · intro c hc l hl
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (((hc | rfl) | rfl) | rfl) | rfl
            · exact hout_lt c hc l hl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
          · intro c hc
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (((hc | rfl) | rfl) | rfl) | rfl
            · exact hout_sat c hc
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
        · change nv ≤ fin.1 ∧
            (∀ c ∈ ((((fin.2.1.push [(vs[0]!, true), (vs[1]!, true), (fin.2.2, true)]).push
                [(vs[0]!, true), (vs[1]!, false), (fin.2.2, false)]).push
                [(vs[0]!, false), (vs[1]!, true), (fin.2.2, false)]).push
                [(vs[0]!, false), (vs[1]!, false), (fin.2.2, true)]).toList, ∀ l ∈ c, l.1 < fin.1) ∧
            ∃ aOut : Nat → Bool, (∀ v < nv, aOut v = a v) ∧
              ∀ c ∈ ((((fin.2.1.push [(vs[0]!, true), (vs[1]!, true), (fin.2.2, true)]).push
                [(vs[0]!, true), (vs[1]!, false), (fin.2.2, false)]).push
                [(vs[0]!, false), (vs[1]!, true), (fin.2.2, false)]).push
                [(vs[0]!, false), (vs[1]!, false), (fin.2.2, true)]).toList, ClauseTrue aOut c
          refine ⟨by omega, ?_, a', hagree, ?_⟩
          · intro c hc l hl
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (((hc | rfl) | rfl) | rfl) | rfl
            · exact hout_lt c hc l hl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> omega
          · intro c hc
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with (((hc | rfl) | rfl) | rfl) | rfl
            · exact hout_sat c hc
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]
            · cases ha0 : a' vs[0]! <;> cases ha1 : a' vs[1]! <;> cases hac : a' fin.2.2 <;>
                rw [ha0, ha1, hac] at hfinal_xor <;>
                  first | exact absurd hfinal_xor (by decide) | simp [ClauseTrue, ha0, ha1, hac]

private lemma zmod2_sum_eq_xorList {ι : Type*} (f : ι → Bool) (xs : List ι) :
    (xs.map fun x => if f x then (1 : ZMod 2) else 0).sum =
      if xs.foldl (fun acc x => acc ^^ f x) false then 1 else 0 := by
  have hgen : ∀ (l : List ι) (b : Bool),
      (if b then (1 : ZMod 2) else 0) + (l.map fun x => if f x then (1 : ZMod 2) else 0).sum =
        if l.foldl (fun acc x => acc ^^ f x) b then 1 else 0 := by
    intro l
    induction l with
    | nil => intro b; simp only [List.map_nil, List.sum_nil, List.foldl_nil, add_zero]; rfl
    | cons x l ih =>
      intro b
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      rw [← add_assoc]
      have hstep : (if b then (1 : ZMod 2) else 0) + (if f x then (1 : ZMod 2) else 0) =
          if (b ^^ f x) then (1 : ZMod 2) else 0 := by
        cases b <;> cases f x <;> decide
      rw [hstep]
      exact ih (b ^^ f x)
  have h0 := hgen xs false
  simpa using h0

/-- **Theorem 2 (Proved):** Soundness of the `𝔽₂` parity-chain unit CNF encoder
`SatLift.Encode.encodeF2CNF`. -/
theorem encodeF2CNF_sound
    {G Q : Type*} [Group G] [Group Q] [DecidableEq Q] [Hashable Q]
    (φ : G →* Q) (W₁ W₂ : List G)
    (hnodup₁ : (W₁.map φ).Nodup) (hnodup₂ : (W₂.map φ).Nodup)
    (u : (MonoidAlgebra (ZMod 2) G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra (ZMod 2) G).coeff.support, g ∈ W₁)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support,
      g ∈ W₂)
    (hnontriv : ¬ ∃ (g : G) (r : (ZMod 2)ˣ),
      (u : MonoidAlgebra (ZMod 2) G) = MonoidAlgebra.single g (r : ZMod 2)) :
    ∃ a : Nat → Bool,
      SatLift.BvsCNF.CnfSat a (SatLift.Encode.encodeF2CNF (W₁.map φ) (W₂.map φ)).2 := by
  set elemsL := W₁.map φ
  set elemsR := W₂.map φ
  set arrL := elemsL.toArray
  set arrR := elemsR.toArray
  set n1 := arrL.size
  set n2 := arrR.size
  have hn1 : n1 = W₁.length := by simp [n1, arrL, elemsL]
  have hn2 : n2 = W₂.length := by simp [n2, arrR, elemsR]
  have harrL_get : ∀ (i : Nat) (hi : i < n1), arrL[i]'hi = φ (W₁[i]'(hn1 ▸ hi)) := by
    intro i hi; simp [arrL, elemsL]
  have harrR_get : ∀ (j : Nat) (hj : j < n2), arrR[j]'hj = φ (W₂[j]'(hn2 ▸ hj)) := by
    intro j hj; simp [arrR, elemsR]
  let cA : (i : Nat) → i < n1 → ZMod 2 := fun i hi =>
    (u : MonoidAlgebra (ZMod 2) G).coeff (W₁[i]'(hn1 ▸ hi))
  let cB : (j : Nat) → j < n2 → ZMod 2 := fun j hj =>
    ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff (W₂[j]'(hn2 ▸ hj))
  let xBit : Nat → Bool := fun i => if hi : i < n1 then decide (cA i hi ≠ 0) else false
  let yBit : Nat → Bool := fun j => if hj : j < n2 then decide (cB j hj ≠ 0) else false
  have hcA_eq : ∀ i (hi : i < n1), cA i hi = if xBit i then 1 else 0 := by
    intro i hi
    simp only [xBit, hi, ↓reduceDIte]
    generalize cA i hi = z
    fin_cases z
    · change (0 : ZMod 2) = if decide ((0 : ZMod 2) ≠ 0) then 1 else 0; decide
    · change (1 : ZMod 2) = if decide ((1 : ZMod 2) ≠ 0) then 1 else 0; decide
  have hcB_eq : ∀ j (hj : j < n2), cB j hj = if yBit j then 1 else 0 := by
    intro j hj
    simp only [yBit, hj, ↓reduceDIte]
    generalize cB j hj = z
    fin_cases z
    · change (0 : ZMod 2) = if decide ((0 : ZMod 2) ≠ 0) then 1 else 0; decide
    · change (1 : ZMod 2) = if decide ((1 : ZMod 2) ≠ 0) then 1 else 0; decide
  let a0 : Nat → Bool := fun v =>
    if v < n1 then xBit v
    else if v < n1 + n2 then yBit (v - n1)
    else
      let p := v - (n1 + n2)
      xBit (p / n2) && yBit (p % n2)
  have ha0_x : ∀ i < n1, a0 i = xBit i := fun i hi => by simp [a0, hi]
  have ha0_y : ∀ j < n2, a0 (n1 + j) = yBit j := fun j hj => by
    have h1 : ¬ (n1 + j < n1) := by omega
    have h2 : n1 + j < n1 + n2 := by omega
    simp [a0, h1, h2]
  have ha0_p : ∀ i j, i < n1 → j < n2 →
      a0 (n1 + n2 + i * n2 + j) = (xBit i && yBit j) := by
    intro i j hi hj
    have hn2_pos : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    have h1 : ¬ (n1 + n2 + i * n2 + j < n1) := by omega
    have h2 : ¬ (n1 + n2 + i * n2 + j < n1 + n2) := by omega
    have hsub : n1 + n2 + i * n2 + j - (n1 + n2) = i * n2 + j := by omega
    simp only [a0, h1, h2, ↓reduceIte, hsub]
    rw [Nat.mul_comm i n2, Nat.mul_add_div hn2_pos, Nat.div_eq_of_lt hj, add_zero,
      Nat.mul_comm n2 i, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  obtain ⟨⟨g₁, g₂, hgne, hg₁, hg₂⟩, ⟨h₁, h₂, hhne, hh₁, hh₂⟩⟩ := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact nontrivial_unit_two_elems u hnontriv
  let xs := Array.ofFn (n := n1) fun i => i.1
  let ys := Array.ofFn (n := n2) fun j => n1 + j.1
  have hxs_spec := atLeastTwoClauses_sound a0 xs (by
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp (hA g₁ hg₁)
    obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp (hA g₂ hg₂)
    have hi₁n : i₁.1 < n1 := hn1.symm ▸ i₁.isLt
    have hi₂n : i₂.1 < n1 := hn1.symm ▸ i₂.isLt
    refine ⟨i₁.1, i₂.1, by simp [xs, hi₁n], by simp [xs, hi₂n], fun heq => hgne (by
      rw [← hi₁, ← hi₂]; congr 1; exact Fin.ext heq), ?_, ?_⟩
    · simp only [xs, Array.getElem_ofFn, ha0_x i₁.1 hi₁n, xBit, hi₁n, ↓reduceDIte,
        decide_eq_true_eq, cA]
      have hW : W₁[i₁.1] = g₁ := hi₁
      rw [hW]; exact Finsupp.mem_support_iff.mp hg₁
    · simp only [xs, Array.getElem_ofFn, ha0_x i₂.1 hi₂n, xBit, hi₂n, ↓reduceDIte,
        decide_eq_true_eq, cA]
      have hW : W₁[i₂.1] = g₂ := hi₂
      rw [hW]; exact Finsupp.mem_support_iff.mp hg₂)
  have hys_spec := atLeastTwoClauses_sound a0 ys (by
    obtain ⟨j₁, hj₁⟩ := List.mem_iff_get.mp (hB h₁ hh₁)
    obtain ⟨j₂, hj₂⟩ := List.mem_iff_get.mp (hB h₂ hh₂)
    have hj₁n : j₁.1 < n2 := hn2.symm ▸ j₁.isLt
    have hj₂n : j₂.1 < n2 := hn2.symm ▸ j₂.isLt
    refine ⟨j₁.1, j₂.1, by simp [ys, hj₁n], by simp [ys, hj₂n], fun heq => hhne (by
      rw [← hj₁, ← hj₂]; congr 1; exact Fin.ext heq), ?_, ?_⟩
    · simp only [ys, Array.getElem_ofFn, ha0_y j₁.1 hj₁n, yBit, hj₁n, ↓reduceDIte,
        decide_eq_true_eq, cB]
      have hW : W₂[j₁.1] = h₁ := hj₁
      rw [hW]; exact Finsupp.mem_support_iff.mp hh₁
    · simp only [ys, Array.getElem_ofFn, ha0_y j₂.1 hj₂n, yBit, hj₂n, ↓reduceDIte,
        decide_eq_true_eq, cB]
      have hW : W₂[j₂.1] = h₂ := hj₂
      rw [hW]; exact Finsupp.mem_support_iff.mp hh₂)
  let initCls := atLeastTwoClauses xs ++ atLeastTwoClauses ys
  let baseFold := Nat.fold n1 (init := (initCls, n1 + n2, OrderedGroups.empty, OrderedGroups.empty))
    fun i hi st =>
      let gi := arrL[i]'hi
      Nat.fold n2 (init := st) fun j hj (clsAcc, nvAcc, lrAcc, rlAcc) =>
        let gj := arrR[j]'hj
        let v := nvAcc
        let cls' := (((clsAcc.push [(i, false), (n1 + j, false), (v, true)]).push
          [(v, false), (i, true)]).push [(v, false), (n1 + j, true)])
        (cls', nvAcc + 1, lrAcc.push (gi * gj) v, rlAcc.push (gj * gi) v)
  have hbase_inv :
      baseFold.2.1 = n1 + n2 + n1 * n2 ∧
      OGWF baseFold.2.2.1 ∧ OGWF baseFold.2.2.2 ∧
      (∀ c ∈ baseFold.1.toList, ClauseTrue a0 c) ∧
      (∀ c ∈ baseFold.1.toList, ∀ l ∈ c, l.1 < baseFold.2.1) ∧
      (∀ h v, v ∈ ogVals baseFold.2.2.1 h → v < baseFold.2.1) ∧
      (∀ h v, v ∈ ogVals baseFold.2.2.2 h → v < baseFold.2.1) ∧
      (∀ h, (if xorList a0 (ogVals baseFold.2.2.1 h) then (1 : ZMod 2) else 0) =
        ∑ i : Fin n1, ∑ j : Fin n2,
          if arrL[i.1]'i.isLt * arrR[j.1]'j.isLt = h then cA i.1 i.isLt * cB j.1 j.isLt else 0) ∧
      (∀ h, (if xorList a0 (ogVals baseFold.2.2.2 h) then (1 : ZMod 2) else 0) =
        ∑ i : Fin n1, ∑ j : Fin n2,
          if arrR[j.1]'j.isLt * arrL[i.1]'i.isLt = h then cB j.1 j.isLt * cA i.1 i.isLt else 0) := by
    let POut (m1 : Nat) (st : Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat) :
        Prop :=
      st.2.1 = n1 + n2 + m1 * n2 ∧ OGWF st.2.2.1 ∧ OGWF st.2.2.2 ∧
      (∀ c ∈ st.1.toList, ClauseTrue a0 c) ∧
      (∀ c ∈ st.1.toList, ∀ l ∈ c, l.1 < st.2.1) ∧
      (∀ h v, v ∈ ogVals st.2.2.1 h → v < st.2.1) ∧
      (∀ h v, v ∈ ogVals st.2.2.2 h → v < st.2.1) ∧
      (∀ h, (if xorList a0 (ogVals st.2.2.1 h) then (1 : ZMod 2) else 0) =
        ∑ i : Fin n1, if i.1 < m1 then ∑ j : Fin n2,
          if arrL[i.1]'i.isLt * arrR[j.1]'j.isLt = h then cA i.1 i.isLt * cB j.1 j.isLt else 0
        else 0) ∧
      (∀ h, (if xorList a0 (ogVals st.2.2.2 h) then (1 : ZMod 2) else 0) =
        ∑ i : Fin n1, if i.1 < m1 then ∑ j : Fin n2,
          if arrR[j.1]'j.isLt * arrL[i.1]'i.isLt = h then cB j.1 j.isLt * cA i.1 i.isLt else 0
        else 0)
    have hmain : POut n1 baseFold := by
      apply nat_fold_ind n1 (initCls, n1 + n2, OrderedGroups.empty, OrderedGroups.empty)
        (fun i hi st =>
          let gi := arrL[i]'hi
          Nat.fold n2 (init := st) fun j hj (clsAcc, nvAcc, lrAcc, rlAcc) =>
            let gj := arrR[j]'hj
            let v := nvAcc
            let cls' := (((clsAcc.push [(i, false), (n1 + j, false), (v, true)]).push
              [(v, false), (i, true)]).push [(v, false), (n1 + j, true)])
            (cls', nvAcc + 1, lrAcc.push (gi * gj) v, rlAcc.push (gj * gi) v))
        POut
      · refine ⟨by simp, ogwf_empty, ogwf_empty, ?_, ?_,
          fun _ _ hv => by simp [ogVals_empty] at hv,
          fun _ _ hv => by simp [ogVals_empty] at hv,
          fun h => by simp [ogVals_empty, xorList],
          fun h => by simp [ogVals_empty, xorList]⟩
        · intro c hc
          simp only [initCls, Array.toList_append, List.mem_append] at hc
          rcases hc with hc | hc
          · exact hxs_spec.1 c hc
          · exact hys_spec.1 c hc
        · intro c hc l hl
          simp only [initCls, Array.toList_append, List.mem_append] at hc
          rcases hc with hc | hc
          · obtain ⟨i, hi, hli⟩ := hxs_spec.2 c hc l hl
            have hi' : i < n1 := by simpa [xs] using hi
            rw [hli]; simp only [xs, Array.getElem_ofFn]; omega
          · obtain ⟨j, hj, hlj⟩ := hys_spec.2 c hc l hl
            have hj' : j < n2 := by simpa [ys] using hj
            rw [hlj]; simp only [ys, Array.getElem_ofFn]; omega
      · intro i hi st hst
        let PIn (m2 : Nat) (acc : Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat) :
            Prop :=
          acc.2.1 = n1 + n2 + i * n2 + m2 ∧ OGWF acc.2.2.1 ∧ OGWF acc.2.2.2 ∧
          (∀ c ∈ acc.1.toList, ClauseTrue a0 c) ∧
          (∀ c ∈ acc.1.toList, ∀ l ∈ c, l.1 < acc.2.1) ∧
          (∀ h v, v ∈ ogVals acc.2.2.1 h → v < acc.2.1) ∧
          (∀ h v, v ∈ ogVals acc.2.2.2 h → v < acc.2.1) ∧
          (∀ h, (if xorList a0 (ogVals acc.2.2.1 h) then (1 : ZMod 2) else 0) =
            (∑ i' : Fin n1, if i'.1 < i then ∑ j : Fin n2,
              if arrL[i'.1]'i'.isLt * arrR[j.1]'j.isLt = h then
                cA i'.1 i'.isLt * cB j.1 j.isLt else 0
            else 0) +
            (∑ j : Fin n2, if j.1 < m2 then
              if arrL[i]'hi * arrR[j.1]'j.isLt = h then cA i hi * cB j.1 j.isLt else 0
            else 0)) ∧
          (∀ h, (if xorList a0 (ogVals acc.2.2.2 h) then (1 : ZMod 2) else 0) =
            (∑ i' : Fin n1, if i'.1 < i then ∑ j : Fin n2,
              if arrR[j.1]'j.isLt * arrL[i'.1]'i'.isLt = h then
                cB j.1 j.isLt * cA i'.1 i'.isLt else 0
            else 0) +
            (∑ j : Fin n2, if j.1 < m2 then
              if arrR[j.1]'j.isLt * arrL[i]'hi = h then cB j.1 j.isLt * cA i hi else 0
            else 0))
        have hinner : PIn n2 (Nat.fold n2 (init := st) fun j hj (clsAcc, nvAcc, lrAcc, rlAcc) =>
            let v := nvAcc
            let cls' := (((clsAcc.push [(i, false), (n1 + j, false), (v, true)]).push
              [(v, false), (i, true)]).push [(v, false), (n1 + j, true)])
            (cls', nvAcc + 1, lrAcc.push (arrL[i]'hi * arrR[j]'hj) v,
              rlAcc.push (arrR[j]'hj * arrL[i]'hi) v)) := by
          apply nat_fold_ind n2 st _ PIn
          · refine ⟨by omega, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
              hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro h; rw [hst.2.2.2.2.2.2.2.1 h]; simp
            · intro h; rw [hst.2.2.2.2.2.2.2.2 h]; simp
          · intro j hj ⟨cls, nv, lr, rl⟩ hacc
            obtain ⟨hnv, hlr, hrl, hsat, hclt, hlrv, hrlv, hsum1, hsum2⟩ := hacc
            dsimp only at hnv hlr hrl hsat hclt hlrv hrlv hsum1 hsum2
            have ha0v : a0 nv = (xBit i && yBit j) := by rw [hnv, ha0_p i j hi hj]
            have hprod_z2 : (if a0 nv then (1 : ZMod 2) else 0) = cA i hi * cB j hj := by
              rw [ha0v, hcA_eq i hi, hcB_eq j hj]
              cases xBit i <;> cases yBit j <;> decide
            have hprod_z2' : (if a0 nv then (1 : ZMod 2) else 0) = cB j hj * cA i hi := by
              rw [hprod_z2, mul_comm]
            dsimp only [PIn]
            refine ⟨by omega, ogwf_push hlr _ _, ogwf_push hrl _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro c hc
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with ((hc | rfl) | rfl) | rfl
              · exact hsat c hc
              · cases hxi : xBit i <;> cases hyj : yBit j <;>
                  simp [ClauseTrue, ha0_x i hi, ha0_y j hj, ha0v, hxi, hyj]
              · cases hxi : xBit i <;> cases hyj : yBit j <;>
                  simp [ClauseTrue, ha0_x i hi, ha0v, hxi, hyj]
              · cases hxi : xBit i <;> cases hyj : yBit j <;>
                  simp [ClauseTrue, ha0_y j hj, ha0v, hxi, hyj]
            · intro c hc l hl
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with ((hc | rfl) | rfl) | rfl
              · exact Nat.lt_succ_of_lt (hclt c hc l hl)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> omega
            · intro h v hv
              rw [ogVals_push hlr] at hv
              split_ifs at hv
              · rcases List.mem_append.mp hv with hv' | hv'
                · exact Nat.lt_succ_of_lt (hlrv h v hv')
                · simp only [List.mem_singleton] at hv'; omega
              · exact Nat.lt_succ_of_lt (hlrv h v hv)
            · intro h v hv
              rw [ogVals_push hrl] at hv
              split_ifs at hv
              · rcases List.mem_append.mp hv with hv' | hv'
                · exact Nat.lt_succ_of_lt (hrlv h v hv')
                · simp only [List.mem_singleton] at hv'; omega
              · exact Nat.lt_succ_of_lt (hrlv h v hv)
            · intro h
              rw [ogVals_push hlr]
              have hstep_sum : (∑ j' : Fin n2, if j'.1 < j + 1 then
                  if arrL[i]'hi * arrR[j'.1]'j'.isLt = h then cA i hi * cB j'.1 j'.isLt else 0
                else 0) =
                (∑ j' : Fin n2, if j'.1 < j then
                  if arrL[i]'hi * arrR[j'.1]'j'.isLt = h then cA i hi * cB j'.1 j'.isLt else 0
                else 0) +
                (if arrL[i]'hi * arrR[j]'hj = h then cA i hi * cB j hj else 0) := by
                have hsplit : ∀ j' : Fin n2,
                    (if j'.1 < j + 1 then
                      if arrL[i]'hi * arrR[j'.1]'j'.isLt = h then cA i hi * cB j'.1 j'.isLt else 0
                    else 0) =
                    (if j'.1 < j then
                      if arrL[i]'hi * arrR[j'.1]'j'.isLt = h then cA i hi * cB j'.1 j'.isLt else 0
                    else 0) +
                    (if j' = ⟨j, hj⟩ then
                      if arrL[i]'hi * arrR[j]'hj = h then cA i hi * cB j hj else 0
                    else 0) := by
                  intro j'
                  by_cases hjeq : j'.1 = j
                  · have hf : j' = ⟨j, hj⟩ := Fin.ext hjeq; subst hf; simp
                  · have hne : j' ≠ ⟨j, hj⟩ := fun heq => hjeq (congrArg Fin.val heq)
                    have hlt_iff : j'.1 < j + 1 ↔ j'.1 < j := by omega
                    simp [hne, hlt_iff]
                simp_rw [hsplit]
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp
              rw [hstep_sum, ← add_assoc, ← hsum1 h]
              by_cases hEq : h = arrL[i]'hi * arrR[j]'hj
              · subst hEq
                have hnilx : xorList a0 [] = false := rfl
                rw [if_pos rfl, if_pos rfl, xorList_append, xorList_cons, hnilx,
                  Bool.xor_false, ← hprod_z2]
                cases xorList a0 (ogVals lr (arrL[i]'hi * arrR[j]'hj)) <;> cases a0 nv <;> decide
              · have hne' : arrL[i]'hi * arrR[j]'hj ≠ h := Ne.symm hEq
                simp [hEq, hne']
            · intro h
              rw [ogVals_push hrl]
              have hstep_sum : (∑ j' : Fin n2, if j'.1 < j + 1 then
                  if arrR[j'.1]'j'.isLt * arrL[i]'hi = h then cB j'.1 j'.isLt * cA i hi else 0
                else 0) =
                (∑ j' : Fin n2, if j'.1 < j then
                  if arrR[j'.1]'j'.isLt * arrL[i]'hi = h then cB j'.1 j'.isLt * cA i hi else 0
                else 0) +
                (if arrR[j]'hj * arrL[i]'hi = h then cB j hj * cA i hi else 0) := by
                have hsplit : ∀ j' : Fin n2,
                    (if j'.1 < j + 1 then
                      if arrR[j'.1]'j'.isLt * arrL[i]'hi = h then cB j'.1 j'.isLt * cA i hi else 0
                    else 0) =
                    (if j'.1 < j then
                      if arrR[j'.1]'j'.isLt * arrL[i]'hi = h then cB j'.1 j'.isLt * cA i hi else 0
                    else 0) +
                    (if j' = ⟨j, hj⟩ then
                      if arrR[j]'hj * arrL[i]'hi = h then cB j hj * cA i hi else 0
                    else 0) := by
                  intro j'
                  by_cases hjeq : j'.1 = j
                  · have hf : j' = ⟨j, hj⟩ := Fin.ext hjeq; subst hf; simp
                  · have hne : j' ≠ ⟨j, hj⟩ := fun heq => hjeq (congrArg Fin.val heq)
                    have hlt_iff : j'.1 < j + 1 ↔ j'.1 < j := by omega
                    simp [hne, hlt_iff]
                simp_rw [hsplit]
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp
              rw [hstep_sum, ← add_assoc, ← hsum2 h]
              by_cases hEq : h = arrR[j]'hj * arrL[i]'hi
              · subst hEq
                have hnilx : xorList a0 [] = false := rfl
                rw [if_pos rfl, if_pos rfl, xorList_append, xorList_cons, hnilx,
                  Bool.xor_false, ← hprod_z2']
                cases xorList a0 (ogVals rl (arrR[j]'hj * arrL[i]'hi)) <;> cases a0 nv <;> decide
              · have hne' : arrR[j]'hj * arrL[i]'hi ≠ h := Ne.symm hEq
                simp [hEq, hne']
        refine ⟨by rw [hinner.1]; ring, hinner.2.1, hinner.2.2.1, hinner.2.2.2.1, hinner.2.2.2.2.1,
          hinner.2.2.2.2.2.1, hinner.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro h
          rw [hinner.2.2.2.2.2.2.2.1 h]
          have hsplit : ∀ i' : Fin n1,
              (if i'.1 < i + 1 then ∑ j : Fin n2,
                if arrL[i'.1]'i'.isLt * arrR[j.1]'j.isLt = h then
                  cA i'.1 i'.isLt * cB j.1 j.isLt else 0
              else 0) =
              (if i'.1 < i then ∑ j : Fin n2,
                if arrL[i'.1]'i'.isLt * arrR[j.1]'j.isLt = h then
                  cA i'.1 i'.isLt * cB j.1 j.isLt else 0
              else 0) +
              (if i' = ⟨i, hi⟩ then ∑ j : Fin n2,
                if arrL[i]'hi * arrR[j.1]'j.isLt = h then cA i hi * cB j.1 j.isLt else 0
              else 0) := by
            intro i'
            by_cases hieq : i'.1 = i
            · have hf : i' = ⟨i, hi⟩ := Fin.ext hieq; subst hf; simp
            · have hne : i' ≠ ⟨i, hi⟩ := fun heq => hieq (congrArg Fin.val heq)
              have hlt_iff : i'.1 < i + 1 ↔ i'.1 < i := by omega
              simp [hne, hlt_iff]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          congr 1; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
        · intro h
          rw [hinner.2.2.2.2.2.2.2.2 h]
          have hsplit : ∀ i' : Fin n1,
              (if i'.1 < i + 1 then ∑ j : Fin n2,
                if arrR[j.1]'j.isLt * arrL[i'.1]'i'.isLt = h then
                  cB j.1 j.isLt * cA i'.1 i'.isLt else 0
              else 0) =
              (if i'.1 < i then ∑ j : Fin n2,
                if arrR[j.1]'j.isLt * arrL[i'.1]'i'.isLt = h then
                  cB j.1 j.isLt * cA i'.1 i'.isLt else 0
              else 0) +
              (if i' = ⟨i, hi⟩ then ∑ j : Fin n2,
                if arrR[j.1]'j.isLt * arrL[i]'hi = h then cB j.1 j.isLt * cA i hi else 0
              else 0) := by
            intro i'
            by_cases hieq : i'.1 = i
            · have hf : i' = ⟨i, hi⟩ := Fin.ext hieq; subst hf; simp
            · have hne : i' ≠ ⟨i, hi⟩ := fun heq => hieq (congrArg Fin.val heq)
              have hlt_iff : i'.1 < i + 1 ↔ i'.1 < i := by omega
              simp [hne, hlt_iff]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          congr 1; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
    refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
      hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro h; rw [hmain.2.2.2.2.2.2.2.1 h]; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    · intro h; rw [hmain.2.2.2.2.2.2.2.2 h]; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  obtain ⟨hnv0, hlr_wf, hrl_wf, hcls0_sat, hcls0_lt, hlr_vlt, hrl_vlt, hlr_sum, hrl_sum⟩ :=
    hbase_inv
  obtain ⟨haugL, haugR⟩ := unit_zmod2_odd_aug W₁ W₂ (List.Nodup.of_map φ hnodup₁)
    (List.Nodup.of_map φ hnodup₂) u hA hB
  obtain ⟨hsumLR_W, hsumRL_W⟩ := projected_fibre_sums φ W₁ W₂ hnodup₁ hnodup₂ u hA hB
  have hxor_xs : xorList a0 xs.toList = true := by
    have hsum : (∑ i : Fin n1, cA i.1 i.isLt) = 1 := by
      rw [← haugL]; refine Fintype.sum_equiv (finCongr hn1) _ _ fun _ => rfl
    have h1 : (xs.toList.map fun v => if a0 v then (1 : ZMod 2) else 0).sum =
        ∑ i : Fin n1, cA i.1 i.isLt := by
      have hlist_eq : xs.toList = (List.finRange n1).map fun i => i.1 := by
        apply List.ext_getElem
        · simp [xs]
        · intro k hk1 hk2; simp [xs]
      rw [hlist_eq, List.map_map, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [Function.comp_apply]
      rw [ha0_x i.1 i.isLt, hcA_eq i.1 i.isLt]
    rw [hsum, zmod2_sum_eq_xorList a0 xs.toList] at h1
    change (if xorList a0 xs.toList then (1 : ZMod 2) else 0) = 1 at h1
    cases hb : xorList a0 xs.toList
    · rw [hb] at h1; exact absurd h1 (by decide)
    · rfl
  have hxor_ys : xorList a0 ys.toList = true := by
    have hsum : (∑ j : Fin n2, cB j.1 j.isLt) = 1 := by
      rw [← haugR]; refine Fintype.sum_equiv (finCongr hn2) _ _ fun _ => rfl
    have h1 : (ys.toList.map fun v => if a0 v then (1 : ZMod 2) else 0).sum =
        ∑ j : Fin n2, cB j.1 j.isLt := by
      have hlist_eq : ys.toList = (List.finRange n2).map fun j => n1 + j.1 := by
        apply List.ext_getElem
        · simp [ys]
        · intro k hk1 hk2; simp [ys]
      rw [hlist_eq, List.map_map, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [Function.comp_apply]
      rw [ha0_y j.1 j.isLt, hcB_eq j.1 j.isLt]
    rw [hsum, zmod2_sum_eq_xorList a0 ys.toList] at h1
    change (if xorList a0 ys.toList then (1 : ZMod 2) else 0) = 1 at h1
    cases hb : xorList a0 ys.toList
    · rw [hb] at h1; exact absurd h1 (by decide)
    · rfl
  have hxs_vlt : ∀ v ∈ xs.toList, v < baseFold.2.1 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (by simpa using hv)
    have hi' : i < n1 := by simpa [xs] using hi
    rw [hnv0]; simp only [xs, Array.getElem_ofFn]; omega
  have hys_vlt : ∀ v ∈ ys.toList, v < baseFold.2.1 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (by simpa using hv)
    have hj' : j < n2 := by simpa [ys] using hj
    rw [hnv0]; simp only [ys, Array.getElem_ofFn]; omega
  obtain ⟨hnv01, hcls1_lt, a1, ha1_ag, hcls1_sat⟩ :=
    emitXorChain_sound xs true baseFold.2.1 baseFold.1 a0 hxs_vlt hcls0_lt hcls0_sat hxor_xs
  have hxor_ys1 : xorList a1 ys.toList = true := by
    have hcongr : ∀ (l : List Nat), (∀ v ∈ l, v < baseFold.2.1) → xorList a1 l = xorList a0 l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons v l ih =>
        rw [xorList_cons, xorList_cons, ha1_ag v (hl v (List.mem_cons_self ..)),
          ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))]
    rw [hcongr ys.toList hys_vlt, hxor_ys]
  let st1 := emitXorChain xs true baseFold.2.1 baseFold.1
  let st2 := emitXorChain ys true st1.1 st1.2
  obtain ⟨hnv12, hcls2_lt, a2, ha2_ag, hcls2_sat⟩ :=
    emitXorChain_sound ys true st1.1 st1.2 a1
      (fun v hv => lt_of_lt_of_le (hys_vlt v hv) hnv01) hcls1_lt hcls1_sat hxor_ys1
  have hfold_xor : ∀ (bs : List (Q × Array Nat)) (nvIn : Nat) (clsIn : Array BVS.Clause)
      (aIn : Nat → Bool),
      baseFold.2.1 ≤ nvIn →
      (∀ v < baseFold.2.1, aIn v = a0 v) →
      (∀ c ∈ clsIn.toList, ∀ l ∈ c, l.1 < nvIn) →
      (∀ c ∈ clsIn.toList, ClauseTrue aIn c) →
      (∀ b ∈ bs, ∀ v ∈ b.2.toList, v < baseFold.2.1) →
      (∀ b ∈ bs, xorList a0 b.2.toList = decide (b.1 = (1 : Q))) →
      let out := bs.foldl (fun (curNv, curCls) (h, vs) =>
        emitXorChain vs (decide (h = (1 : Q))) curNv curCls) (nvIn, clsIn)
      baseFold.2.1 ≤ out.1 ∧
      (∀ c ∈ out.2.toList, ∀ l ∈ c, l.1 < out.1) ∧
      ∃ aOut : Nat → Bool,
        (∀ v < baseFold.2.1, aOut v = a0 v) ∧
        (∀ c ∈ out.2.toList, ClauseTrue aOut c) := by
    intro bs
    induction bs with
    | nil =>
      intro nvIn clsIn aIn hle hag hlt hsat _ _
      exact ⟨hle, hlt, aIn, hag, hsat⟩
    | cons b bs ih =>
      intro nvIn clsIn aIn hle hag hlt hsat hblt hbxor
      rcases b with ⟨h, vs⟩
      have hvs_lt' : ∀ v ∈ vs.toList, v < nvIn :=
        fun v hv => lt_of_lt_of_le (hblt (h, vs) (List.mem_cons_self ..) v hv) hle
      have hxor_cur : xorList aIn vs.toList = decide (h = (1 : Q)) := by
        have hcongr : ∀ (l : List Nat), (∀ v ∈ l, v < baseFold.2.1) →
            xorList aIn l = xorList a0 l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons v l ih' =>
            rw [xorList_cons, xorList_cons, hag v (hl v (List.mem_cons_self ..)),
              ih' (fun w hw => hl w (List.mem_cons_of_mem _ hw))]
        rw [hcongr vs.toList (hblt (h, vs) (List.mem_cons_self ..)),
          hbxor (h, vs) (List.mem_cons_self ..)]
      obtain ⟨hnv_step, hcls_step_lt, aMid, haMid_ag, hcls_step_sat⟩ :=
        emitXorChain_sound vs (decide (h = (1 : Q))) nvIn clsIn aIn hvs_lt' hlt hsat hxor_cur
      exact ih _ _ aMid (le_trans hle hnv_step)
        (fun v hv => by rw [haMid_ag v (lt_of_lt_of_le hv hle), hag v hv])
        hcls_step_lt hcls_step_sat
        (fun x hx => hblt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbxor x (List.mem_cons_of_mem _ hx))
  have hlr_xor : ∀ b ∈ baseFold.2.2.1.buckets.toList,
      xorList a0 b.2.toList = decide (b.1 = (1 : Q)) := by
    intro ⟨h, vs⟩ hmem
    rw [ogwf_mem_buckets_eq_vals hlr_wf hmem]
    have hs := hlr_sum h
    have heqS : (∑ i : Fin n1, ∑ j : Fin n2,
        if arrL[i.1]'i.isLt * arrR[j.1]'j.isLt = h then cA i.1 i.isLt * cB j.1 j.isLt else 0) =
        if h = 1 then (1 : ZMod 2) else 0 := by
      rw [← hsumLR_W h]
      refine Fintype.sum_equiv (finCongr hn1) _ _ fun i => ?_
      refine Fintype.sum_equiv (finCongr hn2) _ _ fun j => ?_
      have h1 : arrL[i.1]'i.isLt = φ (W₁[(finCongr hn1 i).1]'(finCongr hn1 i).isLt) :=
        harrL_get i.1 i.isLt
      have h2 : arrR[j.1]'j.isLt = φ (W₂[(finCongr hn2 j).1]'(finCongr hn2 j).isLt) :=
        harrR_get j.1 j.isLt
      rw [h1, h2]; rfl
    rw [heqS] at hs
    by_cases hh : h = 1
    · subst hh; simp only [↓reduceIte, decide_true] at hs ⊢
      cases hx : xorList a0 (ogVals baseFold.2.2.1 1)
      · rw [hx] at hs; exact absurd hs (by decide)
      · rfl
    · simp only [hh, ↓reduceIte, decide_false] at hs ⊢
      cases hx : xorList a0 (ogVals baseFold.2.2.1 h)
      · rfl
      · rw [hx] at hs; exact absurd hs (by decide)
  have hrl_xor : ∀ b ∈ baseFold.2.2.2.buckets.toList,
      xorList a0 b.2.toList = decide (b.1 = (1 : Q)) := by
    intro ⟨h, vs⟩ hmem
    rw [ogwf_mem_buckets_eq_vals hrl_wf hmem]
    have hs := hrl_sum h
    have heqS : (∑ i : Fin n1, ∑ j : Fin n2,
        if arrR[j.1]'j.isLt * arrL[i.1]'i.isLt = h then cB j.1 j.isLt * cA i.1 i.isLt else 0) =
        if h = 1 then (1 : ZMod 2) else 0 := by
      rw [← hsumRL_W h]
      refine Fintype.sum_equiv (finCongr hn1) _ _ fun i => ?_
      refine Fintype.sum_equiv (finCongr hn2) _ _ fun j => ?_
      have h1 : arrL[i.1]'i.isLt = φ (W₁[(finCongr hn1 i).1]'(finCongr hn1 i).isLt) :=
        harrL_get i.1 i.isLt
      have h2 : arrR[j.1]'j.isLt = φ (W₂[(finCongr hn2 j).1]'(finCongr hn2 j).isLt) :=
        harrR_get j.1 j.isLt
      rw [h1, h2]; rfl
    rw [heqS] at hs
    by_cases hh : h = 1
    · subst hh; simp only [↓reduceIte, decide_true] at hs ⊢
      cases hx : xorList a0 (ogVals baseFold.2.2.2 1)
      · rw [hx] at hs; exact absurd hs (by decide)
      · rfl
    · simp only [hh, ↓reduceIte, decide_false] at hs ⊢
      cases hx : xorList a0 (ogVals baseFold.2.2.2 h)
      · rfl
      · rw [hx] at hs; exact absurd hs (by decide)
  obtain ⟨hnv23, hcls3_lt, a3, ha3_ag, hcls3_sat⟩ :=
    hfold_xor baseFold.2.2.1.buckets.toList st2.1 st2.2 a2 (le_trans hnv01 hnv12)
      (fun v hv => by rw [ha2_ag v (lt_of_lt_of_le hv hnv01), ha1_ag v hv])
      hcls2_lt hcls2_sat
      (fun ⟨h, vs⟩ hmem v hv =>
        hlr_vlt h v ((ogwf_mem_buckets_eq_vals hlr_wf hmem) ▸ hv))
      hlr_xor
  let st3 := baseFold.2.2.1.buckets.toList.foldl (fun (curNv, curCls) (h, vs) =>
    emitXorChain vs (decide (h = (1 : Q))) curNv curCls) (st2.1, st2.2)
  obtain ⟨_, _, a4, _, hcls4_sat⟩ :=
    hfold_xor baseFold.2.2.2.buckets.toList st3.1 st3.2 a3 hnv23 ha3_ag hcls3_lt hcls3_sat
      (fun ⟨h, vs⟩ hmem v hv =>
        hrl_vlt h v ((ogwf_mem_buckets_eq_vals hrl_wf hmem) ▸ hv))
      hrl_xor
  refine ⟨a4, ?_⟩
  unfold encodeF2CNF CnfSat
  change ∀ c ∈ (baseFold.2.2.2.buckets.foldl (fun (curNv, curCls) (h, vs) =>
    emitXorChain vs (decide (h = (1 : Q))) curNv curCls)
    (baseFold.2.2.1.buckets.foldl (fun (curNv, curCls) (h, vs) =>
      emitXorChain vs (decide (h = (1 : Q))) curNv curCls) st2)).2.toList, ClauseTrue a4 c
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hcls4_sat

end SatLift.Soundness
