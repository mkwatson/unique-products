/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.Fibres
public import Order.Units.CharZero.KernelLRAT
import Collision.Units
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Ring

/-!
# Universal Two-Sided Unit-Support CNF Encoder and LRAT Soundness

This module isolates the universal all-domain two-sided unit-support CNF encoder
`Units0.Proved.encodeUniv2CNF` and its kernel-verified LRAT soundness theorem
`Units0.Proved.no_unit_of_lrat_univ2`, used to certify `H4.h4Ball 2` unit-freedom over every
nontrivial semiring without zero divisors.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra Std.Sat Units0

/-- Variable index for `S[i] ∈ supp(a)` (`0 ≤ i < n`). -/
@[inline] def univXVar (i : Nat) : Nat := i

/-- Variable index for `T[j] ∈ supp(b)` (`0 ≤ j < m`). -/
@[inline] def univYVar (n j : Nat) : Nat := n + j

/-- Variable index for `x_i ∧ y_j` (`0 ≤ i < n`, `0 ≤ j < m`). -/
@[inline] def univPVar (n m i j : Nat) : Nat := n + m + i * m + j

/-- Clauses asserting that at least two variables in `vars` are `true`. -/
def atLeastTwoClauses (vars : List Nat) : List (CNF.Clause Nat) :=
  mkClause (vars.map (·, true)) ::
    vars.map fun v => mkClause ((v, false) :: (vars.filter (· != v)).map (·, true))

/-- Tseitin clauses defining `p ↔ (x ∧ y)`. -/
def andClauses (p x y : Nat) : List (CNF.Clause Nat) :=
  [ mkClause [(p, false), (x, true)],
    mkClause [(p, false), (y, true)],
    mkClause [(x, false), (y, false), (p, true)] ]

/-- Fibre clauses for universal unit-support (`1 ∈ AB` and no unique non-identity product). -/
def univFibreClauses {G : Type _} [DecidableEq G] (one : G) (n m : Nat)
    (fibres : List (G × List (Nat × Nat))) : List (CNF.Clause Nat) :=
  let oneClause : CNF.Clause Nat :=
    match fibres.find? (fun b => decide (b.1 = one)) with
    | some (_, bucket) => mkClause (bucket.map fun (i, j) => (univPVar n m i j, true))
    | none => mkClause []
  let nonOneClauses : List (CNF.Clause Nat) :=
    fibres.flatMap fun (g, bucket) =>
      if g = one then []
      else
        bucket.map fun (i, j) =>
          let others := bucket.filter (fun p => decide (p ≠ (i, j)))
          mkClause ((univPVar n m i j, false) ::
            others.map fun (i', j') => (univPVar n m i' j', true))
  oneClause :: nonOneClauses

/-- Universal two-sided unit-support CNF encoder (`encodeUniv2CNF`). -/
def encodeUniv2CNF {G : Type _} [DecidableEq G] (one : G) (mul : G → G → G) (le : G → G → Bool)
    (S T : List G) : CNF Nat :=
  let n := S.length
  let m := T.length
  let sArr := S.toArray
  let tArr := T.toArray
  let xVars := (List.range n).map univXVar
  let yVars := (List.range m).map (univYVar n)
  let cardClauses := atLeastTwoClauses xVars ++ atLeastTwoClauses yVars
  let tseitinClauses :=
    (List.range n).flatMap fun i =>
      (List.range m).flatMap fun j =>
        andClauses (univPVar n m i j) (univXVar i) (univYVar n j)
  let abFibres := computeFibres le n m (fun i j => mul (sArr.getD i one) (tArr.getD j one))
  let baFibres := computeFibres le n m (fun i j => mul (tArr.getD j one) (sArr.getD i one))
  let abClauses := univFibreClauses one n m abFibres
  let baClauses := univFibreClauses one n m baFibres
  ⟨(cardClauses ++ tseitinClauses ++ abClauses ++ baClauses).toArray⟩

private lemma sat_atLeastTwoClauses (σ : Nat → Bool) (vars : List Nat)
    (h2 : ∃ v₁ ∈ vars, ∃ v₂ ∈ vars, v₁ ≠ v₂ ∧ σ v₁ = true ∧ σ v₂ = true) :
    ∀ c ∈ atLeastTwoClauses vars, CNF.Clause.eval σ c = true := by
  rcases h2 with ⟨v₁, hv₁, v₂, hv₂, hne, hσ₁, hσ₂⟩
  intro c hc
  simp only [atLeastTwoClauses, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨v, _, rfl⟩
  · rw [eval_mkClause]
    exact ⟨(v₁, true), List.mem_map.mpr ⟨v₁, hv₁, rfl⟩, hσ₁⟩
  · rw [eval_mkClause]
    by_cases hv : σ v = false
    · exact ⟨(v, false), List.mem_cons_self, hv⟩
    · by_cases hvv₁ : v = v₁
      · refine ⟨(v₂, true), List.mem_cons_of_mem _ ?_, hσ₂⟩
        refine List.mem_map.mpr ⟨v₂, List.mem_filter.mpr ⟨hv₂, ?_⟩, rfl⟩
        simp [hvv₁, Ne.symm hne]
      · refine ⟨(v₁, true), List.mem_cons_of_mem _ ?_, hσ₁⟩
        refine List.mem_map.mpr ⟨v₁, List.mem_filter.mpr ⟨hv₁, ?_⟩, rfl⟩
        simp [Ne.symm hvv₁]

private lemma sat_andClauses (σ : Nat → Bool) (p x y : Nat) (hp : σ p = (σ x && σ y)) :
    ∀ c ∈ andClauses p x y, CNF.Clause.eval σ c = true := by
  intro c hc
  simp only [andClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rw [eval_mkClause] <;>
    cases hx : σ x <;> cases hy : σ y <;> simp [hp, hx, hy]

private lemma exists_mul_eq_one_of_prod_eq_one {R G : Type*} [Semiring R] [Nontrivial R]
    [Group G] {α β : MonoidAlgebra R G} (h : α * β = 1) :
    ∃ a ∈ α.coeff.support, ∃ b ∈ β.coeff.support, a * b = 1 := by
  classical
  have h1 : (α * β).coeff 1 = (1 : R) := by
    rw [h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hne : (α * β).coeff 1 ≠ 0 := h1.symm ▸ one_ne_zero
  rw [MonoidAlgebra.mul_def] at hne
  simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  obtain ⟨a, ha, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, hb, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  by_cases hab : a * b = 1
  · exact ⟨a, ha, b, hb, hab⟩
  · simp [hab] at hnz

private lemma exists_other_pair_of_prod_eq_one {R G : Type*} [Semiring R] [NoZeroDivisors R]
    [Group G] {α β : MonoidAlgebra R G} (h : α * β = 1)
    {a b g : G} (ha : a ∈ α.coeff.support) (hb : b ∈ β.coeff.support)
    (hab : a * b = g) (hg : g ≠ 1) :
    ∃ a' ∈ α.coeff.support, ∃ b' ∈ β.coeff.support, (a', b') ≠ (a, b) ∧ a' * b' = g := by
  classical
  by_contra hnone
  push Not at hnone
  have huniq : UniqueMul α.coeff.support β.coeff.support a b := by
    intro a' b' ha' hb' hprod
    by_contra hne
    have hpne : (a', b') ≠ (a, b) := fun heq =>
      hne ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    exact hnone a' ha' b' hb' hpne (hprod.trans hab)
  have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  have hnz : α.coeff a * β.coeff b ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  rw [hab, h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (Ne.symm hg)] at hcoeff
  exact hnz hcoeff.symm

/-- Unsatisfiability of `encodeUniv2CNF` implies every unit supported in `(S, T)` has singleton
support over any nontrivial semiring without zero divisors. -/
theorem no_unit_of_encodeUniv2CNF_unsat {R G : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [DecidableEq G]
    (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (S T : List G)
    (hunsat : (encodeUniv2CNF (1 : G) (· * ·) le S T).Unsat) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ T) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 := by
  classical
  intro u hsuppA hsuppB
  let α : MonoidAlgebra R G := u
  let β : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  have hcardA_pos : 0 < α.coeff.support.card :=
    Finset.card_pos.mpr <| Finsupp.support_nonempty_iff.mpr fun h0 =>
      u.ne_zero (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
  by_contra hne1
  have hcardA : 2 ≤ α.coeff.support.card := by
    have : α.coeff.support.card ≠ 1 := hne1
    omega
  have hcardB : 2 ≤ β.coeff.support.card := by
    by_contra hlt
    have hle1 : β.coeff.support.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hβ0 : β = 0 := MonoidAlgebra.coeff_injective
        ((Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)).trans
          MonoidAlgebra.coeff_zero.symm)
      have h10 : (1 : MonoidAlgebra R G) = 0 := by
        rw [← u.mul_inv]; change α * β = 0; rw [hβ0, mul_zero]
      exact zero_ne_one h10.symm
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hsub : α.coeff.support ⊆ {b⁻¹} := by
        intro a ha
        have hbmem : b ∈ β.coeff.support := by rw [hb]; exact Finset.mem_singleton_self b
        by_contra hne
        have hne1' : a * b ≠ 1 := fun h =>
          hne (Finset.mem_singleton.mpr (eq_inv_of_mul_eq_one_left h))
        obtain ⟨a', _, b', hb', hpne, heq⟩ :=
          exists_other_pair_of_prod_eq_one u.mul_inv ha hbmem rfl hne1'
        have hb'eq : b' = b := Finset.mem_singleton.mp (hb ▸ hb')
        subst hb'eq
        exact hpne (Prod.ext (mul_right_cancel heq) rfl)
      have hleA : α.coeff.support.card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
  let n := S.length
  let m := T.length
  let sArr := S.toArray
  let tArr := T.toArray
  have hm_pos : 0 < m := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < β.coeff.support.card)
    exact List.length_pos_of_mem (hsuppB b hb)
  let σ : Nat → Bool := fun v =>
    if v < n then decide (α.coeff (sArr.getD v 1) ≠ 0)
    else if v < n + m then decide (β.coeff (tArr.getD (v - n) 1) ≠ 0)
    else if v < n + m + n * m then
      let idx := v - (n + m)
      decide (α.coeff (sArr.getD (idx / m) 1) ≠ 0) &&
        decide (β.coeff (tArr.getD (idx % m) 1) ≠ 0)
    else false
  have hσ_x : ∀ i < n, σ (univXVar i) = decide (α.coeff (sArr.getD i 1) ≠ 0) := fun i hi => by
    simp [σ, univXVar, hi]
  have hσ_y : ∀ j < m, σ (univYVar n j) = decide (β.coeff (tArr.getD j 1) ≠ 0) := fun j hj => by
    simp [σ, univYVar, show ¬ (n + j < n) by omega, show n + j < n + m by omega]
  have hσ_p : ∀ i < n, ∀ j < m, σ (univPVar n m i j) =
      (decide (α.coeff (sArr.getD i 1) ≠ 0) && decide (β.coeff (tArr.getD j 1) ≠ 0)) := by
    intro i hi j hj
    have hlt : i * m + j < n * m := by
      calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
        _ = (i + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m hi
    have hsub : univPVar n m i j - (n + m) = i * m + j := by simp only [univPVar]; omega
    have hdiv : (univPVar n m i j - (n + m)) / m = i := by
      rw [hsub, Nat.mul_comm i m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (univPVar n m i j - (n + m)) % m = j := by
      rw [hsub, Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [σ, univPVar, show ¬ (n + m + i * m + j < n) by omega,
      show ¬ (n + m + i * m + j < n + m) by omega,
      show n + m + i * m + j < n + m + n * m by omega, ↓reduceIte]
    change (decide (α.coeff (sArr.getD ((univPVar n m i j - (n + m)) / m) 1) ≠ 0) &&
        decide (β.coeff (tArr.getD ((univPVar n m i j - (n + m)) % m) 1) ≠ 0)) = _
    rw [hdiv, hmod]
  have hsuppA' : ∀ a ∈ α.coeff.support, ∃ i < n, sArr.getD i 1 = a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hsuppA a ha)
    exact ⟨i, hi, by simp [sArr, Array.getD, show i < S.length from hi]⟩
  have hsuppB' : ∀ b ∈ β.coeff.support, ∃ j < m, tArr.getD j 1 = b := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hsuppB b hb)
    exact ⟨j, hj, by simp [tArr, Array.getD, show j < T.length from hj]⟩
  have hsat : CNF.eval σ (encodeUniv2CNF (1 : G) (· * ·) le S T) = true := by
    unfold encodeUniv2CNF
    rw [sat_cnf_iff]
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · rcases hc with hc | hc
      · apply sat_atLeastTwoClauses σ ((List.range n).map univXVar) _ c hc
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < α.coeff.support.card)
        obtain ⟨i₁, hi₁, h1⟩ := hsuppA' a₁ ha₁
        obtain ⟨i₂, hi₂, h2⟩ := hsuppA' a₂ ha₂
        refine ⟨univXVar i₁, List.mem_map.mpr ⟨i₁, List.mem_range.mpr hi₁, rfl⟩,
          univXVar i₂, List.mem_map.mpr ⟨i₂, List.mem_range.mpr hi₂, rfl⟩, ?_, ?_, ?_⟩
        · intro heq; apply hne; rw [← h1, ← h2]; exact congrArg (fun k => sArr.getD k 1) heq
        · rw [hσ_x i₁ hi₁, h1, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp ha₁
        · rw [hσ_x i₂ hi₂, h2, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp ha₂
      · apply sat_atLeastTwoClauses σ ((List.range m).map (univYVar n)) _ c hc
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < β.coeff.support.card)
        obtain ⟨j₁, hj₁, h1⟩ := hsuppB' b₁ hb₁
        obtain ⟨j₂, hj₂, h2⟩ := hsuppB' b₂ hb₂
        refine ⟨univYVar n j₁, List.mem_map.mpr ⟨j₁, List.mem_range.mpr hj₁, rfl⟩,
          univYVar n j₂, List.mem_map.mpr ⟨j₂, List.mem_range.mpr hj₂, rfl⟩, ?_, ?_, ?_⟩
        · intro heq; apply hne; rw [← h1, ← h2, show j₁ = j₂ by simp only [univYVar] at heq; omega]
        · rw [hσ_y j₁ hj₁, h1, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp hb₁
        · rw [hσ_y j₂ hj₂, h2, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp hb₂
    · simp only [List.mem_flatMap, List.mem_range] at hc
      rcases hc with ⟨i, hi, j, hj, hcin⟩
      exact sat_andClauses σ (univPVar n m i j) (univXVar i) (univYVar n j)
        (by rw [hσ_p i hi j hj, hσ_x i hi, hσ_y j hj]) c hcin
    · -- abClauses
      set fibresAB := computeFibres le n m (fun i j => sArr.getD i 1 * tArr.getD j 1)
      have hcomp := computeFibres_complete le htotal htrans hanti n m
        (fun i j => sArr.getD i 1 * tArr.getD j 1)
      simp only [univFibreClauses, List.mem_cons, List.mem_flatMap] at hc
      rcases hc with rfl | ⟨⟨g, bucket⟩, hgb, hcb⟩
      · obtain ⟨a, ha, b, hb, hab1⟩ := exists_mul_eq_one_of_prod_eq_one u.mul_inv
        obtain ⟨i, hi, hsi⟩ := hsuppA' a ha
        obtain ⟨j, hj, htj⟩ := hsuppB' b hb
        obtain ⟨bkt, hbkt_mem, hij_mem⟩ := hcomp.1 i hi j hj
        rw [hsi, htj, hab1] at hbkt_mem
        have hex : ∃ x ∈ fibresAB, decide (x.1 = (1 : G)) = true := ⟨(1, bkt), hbkt_mem, by simp⟩
        obtain ⟨⟨g', bkt'⟩, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        have hg' : g' = 1 :=
          of_decide_eq_true
            (List.find?_some (p := fun b : G × List (Nat × Nat) =>
              decide (b.1 = (1 : G))) hfind_eq)
        subst hg'
        have hbkt_eq := nodup_map_fst_eq hcomp.2.2.1 (List.mem_of_find?_eq_some hfind_eq) hbkt_mem
        subst hbkt_eq
        rw [hfind_eq, eval_mkClause]
        refine ⟨(univPVar n m i j, true), List.mem_map.mpr ⟨(i, j), hij_mem, rfl⟩, ?_⟩
        rw [hσ_p i hi j hj, hsi, htj]
        exact Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha),
           decide_eq_true (Finsupp.mem_support_iff.mp hb)⟩
      · by_cases hg1 : g = 1
        · simp [hg1] at hcb
        · simp only [hg1, ↓reduceIte, List.mem_map] at hcb
          rcases hcb with ⟨⟨i, j⟩, hij, rfl⟩
          rw [eval_mkClause]
          by_cases hp : σ (univPVar n m i j) = false
          · exact ⟨(univPVar n m i j, false), List.mem_cons_self, hp⟩
          · have hpt : σ (univPVar n m i j) = true := by
              cases h : σ (univPVar n m i j) <;> simp_all
            obtain ⟨hi, hj, hprod⟩ := hcomp.2.1 g bucket i j hgb hij
            rw [hσ_p i hi j hj, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hpt
            have ha : sArr.getD i 1 ∈ α.coeff.support := Finsupp.mem_support_iff.mpr hpt.1
            have hb : tArr.getD j 1 ∈ β.coeff.support := Finsupp.mem_support_iff.mpr hpt.2
            obtain ⟨a', ha', b', hb', hpne, hprod'⟩ :=
              exists_other_pair_of_prod_eq_one u.mul_inv ha hb hprod hg1
            obtain ⟨i', hi', hsi'⟩ := hsuppA' a' ha'
            obtain ⟨j', hj', htj'⟩ := hsuppB' b' hb'
            obtain ⟨bkt', hbkt'_mem, hij'_mem⟩ := hcomp.1 i' hi' j' hj'
            rw [hsi', htj', hprod'] at hbkt'_mem
            have hbkt_eq := nodup_map_fst_eq hcomp.2.2.1 hbkt'_mem hgb
            subst hbkt_eq
            have hij_ne : (i', j') ≠ (i, j) := fun heq => by
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hpne (Prod.ext hsi'.symm htj'.symm)
            refine ⟨(univPVar n m i' j', true), List.mem_cons_of_mem _ ?_, ?_⟩
            · refine List.mem_map.mpr ⟨(i', j'), List.mem_filter.mpr ⟨hij'_mem, ?_⟩, rfl⟩
              exact decide_eq_true hij_ne
            · rw [hσ_p i' hi' j' hj', hsi', htj']
              exact Bool.and_eq_true_iff.mpr
                ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha'),
                 decide_eq_true (Finsupp.mem_support_iff.mp hb')⟩
    · -- baClauses
      set fibresBA := computeFibres le n m (fun i j => tArr.getD j 1 * sArr.getD i 1)
      have hcomp := computeFibres_complete le htotal htrans hanti n m
        (fun i j => tArr.getD j 1 * sArr.getD i 1)
      simp only [univFibreClauses, List.mem_cons, List.mem_flatMap] at hc
      rcases hc with rfl | ⟨⟨g, bucket⟩, hgb, hcb⟩
      · obtain ⟨b, hb, a, ha, hba1⟩ := exists_mul_eq_one_of_prod_eq_one u.inv_mul
        obtain ⟨i, hi, hsi⟩ := hsuppA' a ha
        obtain ⟨j, hj, htj⟩ := hsuppB' b hb
        obtain ⟨bkt, hbkt_mem, hij_mem⟩ := hcomp.1 i hi j hj
        rw [htj, hsi, hba1] at hbkt_mem
        have hex : ∃ x ∈ fibresBA, decide (x.1 = (1 : G)) = true := ⟨(1, bkt), hbkt_mem, by simp⟩
        obtain ⟨⟨g', bkt'⟩, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        have hg' : g' = 1 :=
          of_decide_eq_true
            (List.find?_some (p := fun b : G × List (Nat × Nat) =>
              decide (b.1 = (1 : G))) hfind_eq)
        subst hg'
        have hbkt_eq := nodup_map_fst_eq hcomp.2.2.1 (List.mem_of_find?_eq_some hfind_eq) hbkt_mem
        subst hbkt_eq
        rw [hfind_eq, eval_mkClause]
        refine ⟨(univPVar n m i j, true), List.mem_map.mpr ⟨(i, j), hij_mem, rfl⟩, ?_⟩
        rw [hσ_p i hi j hj, hsi, htj]
        exact Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha),
           decide_eq_true (Finsupp.mem_support_iff.mp hb)⟩
      · by_cases hg1 : g = 1
        · simp [hg1] at hcb
        · simp only [hg1, ↓reduceIte, List.mem_map] at hcb
          rcases hcb with ⟨⟨i, j⟩, hij, rfl⟩
          rw [eval_mkClause]
          by_cases hp : σ (univPVar n m i j) = false
          · exact ⟨(univPVar n m i j, false), List.mem_cons_self, hp⟩
          · have hpt : σ (univPVar n m i j) = true := by
              cases h : σ (univPVar n m i j) <;> simp_all
            obtain ⟨hi, hj, hprod⟩ := hcomp.2.1 g bucket i j hgb hij
            rw [hσ_p i hi j hj, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hpt
            have ha : sArr.getD i 1 ∈ α.coeff.support := Finsupp.mem_support_iff.mpr hpt.1
            have hb : tArr.getD j 1 ∈ β.coeff.support := Finsupp.mem_support_iff.mpr hpt.2
            obtain ⟨b', hb', a', ha', hpne, hprod'⟩ :=
              exists_other_pair_of_prod_eq_one u.inv_mul hb ha hprod hg1
            obtain ⟨i', hi', hsi'⟩ := hsuppA' a' ha'
            obtain ⟨j', hj', htj'⟩ := hsuppB' b' hb'
            obtain ⟨bkt', hbkt'_mem, hij'_mem⟩ := hcomp.1 i' hi' j' hj'
            rw [htj', hsi', hprod'] at hbkt'_mem
            have hbkt_eq := nodup_map_fst_eq hcomp.2.2.1 hbkt'_mem hgb
            subst hbkt_eq
            have hij_ne : (i', j') ≠ (i, j) := fun heq => by
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hpne (Prod.ext htj'.symm hsi'.symm)
            refine ⟨(univPVar n m i' j', true), List.mem_cons_of_mem _ ?_, ?_⟩
            · refine List.mem_map.mpr ⟨(i', j'), List.mem_filter.mpr ⟨hij'_mem, ?_⟩, rfl⟩
              exact decide_eq_true hij_ne
            · rw [hσ_p i' hi' j' hj', hsi', htj']
              exact Bool.and_eq_true_iff.mpr
                ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha'),
                 decide_eq_true (Finsupp.mem_support_iff.mp hb')⟩
  have hfalse := hunsat σ
  rw [hsat] at hfalse
  exact Bool.noConfusion hfalse

/-- End-to-end kernel-verified LRAT soundness for `encodeUniv2CNF` (all-domain unit exclusion). -/
theorem no_unit_of_lrat_univ2 {R G : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [DecidableEq G]
    (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (S T : List G)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hcheck : Std.Tactic.BVDecide.LRAT.check proof
      (encodeUniv2CNF (1 : G) (· * ·) le S T) = true) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ T) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 :=
  no_unit_of_encodeUniv2CNF_unsat le htotal htrans hanti S T
    (Std.Tactic.BVDecide.LRAT.check_sound proof _ hcheck)

/-! ### Low-depth balanced `BinTree` universal encoder for kernel LRAT checking -/

open Units0.Proved.KernelLRAT

/-- Convert a short list to a right-leaning `BinTree` (depth `≤ l.length`). -/
def listToTree {α : Type*} : List α → BinTree α
  | [] => .empty
  | [x] => .leaf x
  | x :: xs => .node (.leaf x) (listToTree xs)

private lemma listToTree_all {α : Type*} {P : α → Prop} (l : List α)
    (h : ∀ x ∈ l, P x) : (listToTree l).All P := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact h x List.mem_cons_self
    | cons y ys =>
      exact ⟨h x List.mem_cons_self, ih fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- Convert a list of subtrees to a `BinTree` (depth `≤ l.length`). -/
def joinTrees {α : Type*} : List (BinTree α) → BinTree α
  | [] => .empty
  | [t] => t
  | t :: ts => .node t (joinTrees ts)

private lemma joinTrees_all {α : Type*} {P : α → Prop} (ts : List (BinTree α))
    (h : ∀ t ∈ ts, t.All P) : (joinTrees ts).All P := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    cases ts with
    | nil => exact h t List.mem_cons_self
    | cons t' ts' =>
      exact ⟨h t List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- Collect all pair variable indices `univPVar n m i j` with `op S[i] T[j] = g` by direct
list traversal (recursion depth `≤ S.length + T.length`, no sorting). -/
def collectFibreRow {G : Type*} [DecidableEq G] (op : G → G → G) (n m : Nat) (g : G)
    (i : Nat) (a : G) : Nat → List G → List Nat
  | _, [] => []
  | j, b :: bs =>
    let rest := collectFibreRow op n m g i a (j + 1) bs
    if op a b = g then univPVar n m i j :: rest else rest

/-- Outer loop of `collectFibre`. -/
def collectFibreAux {G : Type*} [DecidableEq G] (op : G → G → G) (n m : Nat) (g : G)
    (T : List G) : Nat → List G → List Nat
  | _, [] => []
  | i, a :: as =>
    collectFibreRow op n m g i a 0 T ++ collectFibreAux op n m g T (i + 1) as

private lemma mem_collectFibreRow_iff {G : Type*} [DecidableEq G] (op : G → G → G) (n m : Nat)
    (g : G) (i : Nat) (a : G) :
    ∀ (j₀ : Nat) (bs : List G) (v : Nat),
      v ∈ collectFibreRow op n m g i a j₀ bs ↔
      ∃ k, ∃ hk : k < bs.length, op a (bs[k]'hk) = g ∧ v = univPVar n m i (j₀ + k)
  | j₀, [], v => by simp [collectFibreRow]
  | j₀, b :: bs, v => by
    simp only [collectFibreRow]
    by_cases heq : op a b = g
    · simp only [heq, ↓reduceIte, List.mem_cons, mem_collectFibreRow_iff]
      constructor
      · rintro (rfl | ⟨k, hk, hop, rfl⟩)
        · exact ⟨0, Nat.zero_lt_succ _, heq, rfl⟩
        · exact ⟨k + 1, Nat.succ_lt_succ hk, hop, by congr 1; omega⟩
      · rintro ⟨k, hk, hop, rfl⟩
        cases k with
        | zero => exact Or.inl rfl
        | succ k' =>
          exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, hop, by congr 1; omega⟩
    · simp only [heq, ↓reduceIte, mem_collectFibreRow_iff]
      constructor
      · rintro ⟨k, hk, hop, rfl⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, hop, by congr 1; omega⟩
      · rintro ⟨k, hk, hop, rfl⟩
        cases k with
        | zero => exact (heq hop).elim
        | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, hop, by congr 1; omega⟩

private lemma mem_collectFibreAux_iff {G : Type*} [DecidableEq G] (op : G → G → G) (n m : Nat)
    (g : G) (T : List G) :
    ∀ (i₀ : Nat) (as : List G) (v : Nat),
      v ∈ collectFibreAux op n m g T i₀ as ↔
      ∃ k, ∃ hk : k < as.length, ∃ j, ∃ hj : j < T.length,
        op (as[k]'hk) (T[j]'hj) = g ∧ v = univPVar n m (i₀ + k) j
  | i₀, [], v => by simp [collectFibreAux]
  | i₀, a :: as, v => by
    simp only [collectFibreAux, List.mem_append, mem_collectFibreRow_iff, mem_collectFibreAux_iff]
    constructor
    · rintro (⟨j, hj, hop, rfl⟩ | ⟨k, hk, j, hj, hop, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, j, hj, hop, by simp⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, j, hj, hop, by congr 1; omega⟩
    · rintro ⟨k, hk, j, hj, hop, rfl⟩
      cases k with
      | zero => exact Or.inl ⟨j, hj, hop, by simp⟩
      | succ k' =>
        exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, j, hj, hop, by congr 1; omega⟩

/-- Fibre clauses for a `BinTree G` of candidate group products. -/
def fibresUniv2Tree {G : Type*} [DecidableEq G] (one : G) (op : G → G → G)
    (S T : List G) : BinTree G → BinTree (List (Nat × Bool))
  | .empty => .empty
  | .leaf g =>
    let pvs := collectFibreAux op S.length T.length g T 0 S
    if g = one then
      .leaf (pvs.map (·, true))
    else
      listToTree (pvs.map fun pv => (pv, false) :: (pvs.filter (· != pv)).map (·, true))
  | .node l r => .node (fibresUniv2Tree one op S T l) (fibresUniv2Tree one op S T r)

/-- Low-depth balanced `BinTree` universal two-sided unit-support CNF encoder. -/
def encodeUniv2Tree {G : Type*} [DecidableEq G] (one : G) (mul : G → G → G)
    (S T : List G) (gs : BinTree G) : BinTree (List (Nat × Bool)) :=
  let n := S.length
  let m := T.length
  let xs := List.range n
  let nontriv : BinTree (List (Nat × Bool)) :=
    .node (.leaf (xs.map (·, true)))
      (listToTree (xs.map fun v => (v, false) :: (xs.filter (· != v)).map (·, true)))
  let prodDefs : BinTree (List (Nat × Bool)) :=
    joinTrees <| (List.range n).map fun i =>
      joinTrees <| (List.range m).map fun j =>
        let p := univPVar n m i j
        let x := univXVar i
        let y := univYVar n j
        .node (.node (.leaf [(p, false), (x, true)]) (.leaf [(p, false), (y, true)]))
          (.leaf [(p, true), (x, false), (y, false)])
  let clsAB := fibresUniv2Tree one mul S T gs
  let clsBA := fibresUniv2Tree one (fun a b => mul b a) S T gs
  .node (.node (.node nontriv prodDefs) clsAB) clsBA

/-- **Kernel-verified balanced-tree LRAT soundness for all-domain unit exclusion.** -/
theorem no_unit_of_checkProofTree_univ2 {R G : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [DecidableEq G]
    (S T : List G) (gs : BinTree G) (proof : BinTree Std.Tactic.BVDecide.LRAT.IntAction)
    (hcheck : checkProofTree proof (encodeUniv2Tree (1 : G) (· * ·) S T gs) = true) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ T) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 := by
  classical
  intro u hsuppA hsuppB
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
  let n := S.length
  let m := T.length
  have hfirstA : ∀ g ∈ α.coeff.support, ∃ i, ∃ hi : i < n, S[i]'hi = g ∧ S.idxOf g = i := by
    intro g hg
    have hmem : g ∈ S := hsuppA g hg
    refine ⟨S.idxOf g, List.idxOf_lt_length_iff.mpr hmem, List.getElem_idxOf _, rfl⟩
  have hfirstB : ∀ g ∈ β.coeff.support, ∃ j, ∃ hj : j < m, T[j]'hj = g ∧ T.idxOf g = j := by
    intro g hg
    have hmem : g ∈ T := hsuppB g hg
    refine ⟨T.idxOf g, List.idxOf_lt_length_iff.mpr hmem, List.getElem_idxOf _, rfl⟩
  let inA : Nat → Bool := fun i =>
    if hi : i < n then decide (S.idxOf (S[i]'hi) = i ∧ α.coeff (S[i]'hi) ≠ 0) else false
  let inB : Nat → Bool := fun j =>
    if hj : j < m then decide (T.idxOf (T[j]'hj) = j ∧ β.coeff (T[j]'hj) ≠ 0) else false
  let σ : Nat → Bool := fun v =>
    if v < n then inA v
    else if v < n + m then inB (v - n)
    else if hlt : v < n + m + n * m then
      let idx := v - (n + m)
      inA (idx / m) && inB (idx % m)
    else false
  have hm_pos : 0 < m := by
    have hβ0 : β ≠ 0 := (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr fun h0 =>
      hβ0 (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
    exact List.length_pos_of_mem (hsuppB b hb)
  have hσ_x : ∀ i < n, σ (univXVar i) = inA i := fun i hi => by
    simp only [σ, univXVar, hi, ↓reduceIte]
  have hσ_y : ∀ j < m, σ (univYVar n j) = inB j := fun j hj => by
    simp only [σ, univYVar, show ¬ (n + j < n) by omega, show n + j < n + m by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  have hσ_p : ∀ i < n, ∀ j < m, σ (univPVar n m i j) = (inA i && inB j) := fun i hi j hj => by
    have hmul : i * m + j < n * m := by
      calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
        _ = (i + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m hi
    simp only [σ, univPVar, show ¬ (n + m + i * m + j < n) by omega,
      show ¬ (n + m + i * m + j < n + m) by omega,
      show n + m + i * m + j < n + m + n * m by omega, ↓reduceIte, ↓reduceDIte]
    have hsub : n + m + i * m + j - (n + m) = i * m + j := by omega
    rw [hsub, show (i * m + j) / m = i by
          rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, Nat.add_zero],
        show (i * m + j) % m = j by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]]
  have hsat_nontriv : (BinTree.node (.leaf ((List.range n).map (·, true)))
      (listToTree ((List.range n).map fun v =>
        (v, false) :: ((List.range n).filter (· != v)).map (·, true)))).All
      (fun c => evalLits σ c = true) := by
    obtain ⟨g₁, hg₁, g₂, hg₂, hgne⟩ := Finset.one_lt_card.mp (by omega : 1 < α.coeff.support.card)
    obtain ⟨i₁, hi₁, hS₁, hidx₁⟩ := hfirstA g₁ hg₁
    obtain ⟨i₂, hi₂, hS₂, hidx₂⟩ := hfirstA g₂ hg₂
    have hine : i₁ ≠ i₂ := fun heq => hgne (by rw [← hS₁, ← hS₂]; congr 1)
    have hσ1 : σ i₁ = true := by
      rw [show i₁ = univXVar i₁ from rfl, hσ_x i₁ hi₁]
      dsimp only [inA]; rw [dite_eq_left hi₁]
      exact decide_eq_true ⟨hS₁.symm ▸ hidx₁, hS₁.symm ▸ Finsupp.mem_support_iff.mp hg₁⟩
    have hσ2 : σ i₂ = true := by
      rw [show i₂ = univXVar i₂ from rfl, hσ_x i₂ hi₂]
      dsimp only [inA]; rw [dite_eq_left hi₂]
      exact decide_eq_true ⟨hS₂.symm ▸ hidx₂, hS₂.symm ▸ Finsupp.mem_support_iff.mp hg₂⟩
    refine ⟨?_, listToTree_all _ fun c hc => ?_⟩
    · dsimp only [BinTree.All]
      rw [evalLits_eq_true_iff]
      exact ⟨(i₁, true), List.mem_map.mpr ⟨i₁, List.mem_range.mpr hi₁, rfl⟩, hσ1⟩
    · rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
      rw [evalLits_eq_true_iff]
      by_cases hv : v = i₁
      · refine ⟨(i₂, true), List.mem_cons_of_mem _ ?_, hσ2⟩
        exact List.mem_map.mpr ⟨i₂, List.mem_filter.mpr
          ⟨List.mem_range.mpr hi₂, bne_iff_ne.mpr (by omega)⟩, rfl⟩
      · refine ⟨(i₁, true), List.mem_cons_of_mem _ ?_, hσ1⟩
        exact List.mem_map.mpr ⟨i₁, List.mem_filter.mpr
          ⟨List.mem_range.mpr hi₁, bne_iff_ne.mpr (by omega)⟩, rfl⟩
  have hsat_prodDefs : (joinTrees <| (List.range n).map fun i =>
      joinTrees <| (List.range m).map fun j =>
        let p := univPVar n m i j; let x := univXVar i; let y := univYVar n j
        BinTree.node (.node (.leaf [(p, false), (x, true)]) (.leaf [(p, false), (y, true)]))
          (.leaf [(p, true), (x, false), (y, false)])).All (fun c => evalLits σ c = true) := by
    refine joinTrees_all _ fun t ht => ?_
    rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
    have hi' : i < n := List.mem_range.mp hi
    refine joinTrees_all _ fun t' ht' => ?_
    rcases List.mem_map.mp ht' with ⟨j, hj, rfl⟩
    have hj' : j < m := List.mem_range.mp hj
    have hx := hσ_x i hi'
    have hy := hσ_y j hj'
    have hp := hσ_p i hi' j hj'
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp only [BinTree.All] <;> rw [evalLits_eq_true_iff]
    · cases ha : inA i <;> cases hb : inB j
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univXVar i, true), by simp, by simp [hx, ha]⟩
      · exact ⟨(univXVar i, true), by simp, by simp [hx, ha]⟩
    · cases ha : inA i <;> cases hb : inB j
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univYVar n j, true), by simp, by simp [hy, hb]⟩
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univYVar n j, true), by simp, by simp [hy, hb]⟩
    · cases ha : inA i <;> cases hb : inB j
      · exact ⟨(univXVar i, false), by simp, by simp [hx, ha]⟩
      · exact ⟨(univXVar i, false), by simp, by simp [hx, ha]⟩
      · exact ⟨(univYVar n j, false), by simp, by simp [hy, hb]⟩
      · exact ⟨(univPVar n m i j, true), by simp, by simp [hp, ha, hb]⟩
  have hsat_fib : ∀ (op : G → G → G)
      (hop_one : ∃ a ∈ α.coeff.support, ∃ b ∈ β.coeff.support, op a b = 1)
      (hop_other : ∀ {a b g}, a ∈ α.coeff.support → b ∈ β.coeff.support → op a b = g → g ≠ 1 →
        ∃ a' ∈ α.coeff.support, ∃ b' ∈ β.coeff.support, (a', b') ≠ (a, b) ∧ op a' b' = g)
      (t : BinTree G), (fibresUniv2Tree (1 : G) op S T t).All (fun c => evalLits σ c = true) := by
    intro op hop_one hop_other t
    induction t with
    | empty => trivial
    | node l r ihl ihr => exact ⟨ihl, ihr⟩
    | leaf g =>
      dsimp only [fibresUniv2Tree]
      set pvs := collectFibreAux op n m g T 0 S
      by_cases hg1 : g = 1
      · simp only [hg1, ↓reduceIte]
        dsimp only [BinTree.All]
        rw [evalLits_eq_true_iff]
        obtain ⟨a, ha, b, hb, hab⟩ := hop_one
        obtain ⟨i, hi, hSi, hidxA⟩ := hfirstA a ha
        obtain ⟨j, hj, hTj, hidxB⟩ := hfirstB b hb
        have hmem : univPVar n m i j ∈ pvs := by
          rw [mem_collectFibreAux_iff]
          exact ⟨i, hi, j, hj, by rw [hSi, hTj, hab, hg1], by simp⟩
        refine ⟨(univPVar n m i j, true), List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
        rw [hσ_p i hi j hj]
        have haT : inA i = true := by
          dsimp only [inA]; rw [dite_eq_left hi]
          exact decide_eq_true ⟨hSi.symm ▸ hidxA, hSi.symm ▸ Finsupp.mem_support_iff.mp ha⟩
        have hbT : inB j = true := by
          dsimp only [inB]; rw [dite_eq_left hj]
          exact decide_eq_true ⟨hTj.symm ▸ hidxB, hTj.symm ▸ Finsupp.mem_support_iff.mp hb⟩
        rw [haT, hbT]; rfl
      · simp only [hg1, ↓reduceIte]
        refine listToTree_all _ fun c hc => ?_
        rcases List.mem_map.mp hc with ⟨pv, hpv, rfl⟩
        rw [evalLits_eq_true_iff]
        by_cases hp : σ pv = false
        · exact ⟨(pv, false), List.mem_cons_self, hp⟩
        · have hpt : σ pv = true := by cases h : σ pv <;> simp_all
          obtain ⟨i, hi, j, hj, hprod, rfl⟩ := (mem_collectFibreAux_iff op n m g T 0 S pv).mp hpv
          simp only [Nat.zero_add] at hpt ⊢
          rw [hσ_p i hi j hj, Bool.and_eq_true] at hpt
          dsimp only [inA, inB] at hpt
          rw [dite_eq_left hi, dite_eq_left hj, decide_eq_true_eq, decide_eq_true_eq] at hpt
          have ha : S[i]'hi ∈ α.coeff.support := Finsupp.mem_support_iff.mpr hpt.1.2
          have hb : T[j]'hj ∈ β.coeff.support := Finsupp.mem_support_iff.mpr hpt.2.2
          obtain ⟨a', ha', b', hb', hpne, hprod'⟩ := hop_other ha hb hprod hg1
          obtain ⟨i', hi', hSi', hidxA'⟩ := hfirstA a' ha'
          obtain ⟨j', hj', hTj', hidxB'⟩ := hfirstB b' hb'
          have hmem' : univPVar n m i' j' ∈ pvs := by
            rw [mem_collectFibreAux_iff]
            exact ⟨i', hi', j', hj', by rw [hSi', hTj', hprod'], by simp⟩
          have hpv_ne : univPVar n m i' j' ≠ univPVar n m i j := by
            intro heq
            have h1 : i' * m + j' = i * m + j := by dsimp only [univPVar] at heq; omega
            have hi_eq : i' = i := by
              have hdiv := congrArg (· / m) h1
              rw [Nat.mul_comm i' m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj',
                Nat.add_zero, Nat.mul_comm i m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj,
                Nat.add_zero] at hdiv
              exact hdiv
            have hj_eq : j' = j := by
              have hmod := congrArg (· % m) h1
              rw [Nat.mul_comm i' m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj',
                  Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
              exact hmod
            subst hi_eq; subst hj_eq
            exact hpne (Prod.ext hSi'.symm hTj'.symm)
          refine ⟨(univPVar n m i' j', true), List.mem_cons_of_mem _ ?_, ?_⟩
          · exact List.mem_map.mpr ⟨univPVar n m i' j', List.mem_filter.mpr
              ⟨hmem', bne_iff_ne.mpr hpv_ne⟩, rfl⟩
          · rw [hσ_p i' hi' j' hj']
            have haT : inA i' = true := by
              dsimp only [inA]; rw [dite_eq_left hi']
              exact decide_eq_true ⟨hSi'.symm ▸ hidxA', hSi'.symm ▸ Finsupp.mem_support_iff.mp ha'⟩
            have hbT : inB j' = true := by
              dsimp only [inB]; rw [dite_eq_left hj']
              exact decide_eq_true ⟨hTj'.symm ▸ hidxB', hTj'.symm ▸ Finsupp.mem_support_iff.mp hb'⟩
            rw [haT, hbT]; rfl
  have hsat_AB := hsat_fib (· * ·)
    (exists_mul_eq_one_of_prod_eq_one u.mul_inv)
    (fun ha hb hprod hg1 => exists_other_pair_of_prod_eq_one u.mul_inv ha hb hprod hg1) gs
  have hsat_BA := hsat_fib (fun a b => b * a)
    (by
      obtain ⟨b, hb, a, ha, hba⟩ := exists_mul_eq_one_of_prod_eq_one u.inv_mul
      exact ⟨a, ha, b, hb, hba⟩)
    (by
      intro a b g ha hb hba hg1
      obtain ⟨b', hb', a', ha', hpne, hprod'⟩ :=
        exists_other_pair_of_prod_eq_one u.inv_mul hb ha hba hg1
      exact ⟨a', ha', b', hb',
        fun h => hpne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1), hprod'⟩)
    gs
  exact checkProofTree_sound proof _ hcheck σ ⟨⟨⟨hsat_nontriv, hsat_prodDefs⟩, hsat_AB⟩, hsat_BA⟩

/-! ### Single-pass `PTrie`-grouped universal encoder + `checkProofFast` soundness -/

/-- Insert all pairs `(i, j)` for a fixed `i, a` into a `PTrie` keyed by `key (op a b)`. -/
def groupFibresRow {G : Type*} (op : G → G → G) (key : G → Nat) (n m : Nat)
    (i : Nat) (a : G) : Nat → List G → PTrie (List (G × Nat)) → PTrie (List (G × Nat))
  | _, [], t => t
  | j, b :: bs, t =>
    let g := op a b
    let k := key g
    let cur := (t.get trieFuel k).getD []
    let t' := t.set trieFuel k (some ((g, univPVar n m i j) :: cur))
    groupFibresRow op key n m i a (j + 1) bs t'

private lemma ptrie_get_set_same {α : Type*} :
    ∀ (fuel : Nat) (t : PTrie α) (k : Nat) (v : Option α),
      k < 2 ^ fuel → (t.set fuel k v).get fuel k = v
  | 0, .leaf, _, _, _ => rfl
  | 0, .node _ _ _, _, _, _ => rfl
  | fuel + 1, .leaf, k, v, hk => by
    simp only [PTrie.set]
    by_cases hk0 : k == 0
    · simp [hk0, PTrie.get]
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      by_cases hk1 : k % 2 == 1
      · simp only [hk1, ↓reduceIte, PTrie.get, hk0, Bool.false_eq_true]
        exact ptrie_get_set_same fuel .leaf (k / 2) v hhalf
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte, PTrie.get, hk0]
        exact ptrie_get_set_same fuel .leaf (k / 2) v hhalf
  | fuel + 1, .node val l r, k, v, hk => by
    simp only [PTrie.set]
    by_cases hk0 : k == 0
    · simp [hk0, PTrie.get]
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      by_cases hk1 : k % 2 == 1
      · simp only [hk1, ↓reduceIte, PTrie.get, hk0, Bool.false_eq_true]
        exact ptrie_get_set_same fuel l (k / 2) v hhalf
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte, PTrie.get, hk0]
        exact ptrie_get_set_same fuel r (k / 2) v hhalf

private lemma ptrie_get_set_ne {α : Type*} :
    ∀ (fuel : Nat) (t : PTrie α) (k' k : Nat) (v : Option α),
      k' < 2 ^ fuel → k < 2 ^ fuel → k' ≠ k →
      (t.set fuel k' v).get fuel k = t.get fuel k
  | 0, _, k', k, _, hk', hk, hne => by simp only [pow_zero] at hk' hk; omega
  | fuel + 1, .leaf, k', k, v, hk', hk, hne => by
    simp only [PTrie.set]
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
    by_cases hk'0 : k' == 0
    · have hk'eq : k' = 0 := beq_iff_eq.mp hk'0
      have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
      simp only [hk'0, ↓reduceIte, PTrie.get, hk0, Bool.false_eq_true]
      by_cases hk1 : k % 2 == 1 <;> simp [hk1]
    · simp only [hk'0, Bool.false_eq_true, ↓reduceIte]
      have hk'ne : k' ≠ 0 := fun h => by simp [h] at hk'0
      by_cases hk'1 : k' % 2 == 1
      · simp only [hk'1, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp only [hk1, ↓reduceIte]
            have h1 : k' % 2 = 1 := beq_iff_eq.mp hk'1
            have h2 : k % 2 = 1 := beq_iff_eq.mp hk1
            exact (ptrie_get_set_ne fuel .leaf (k' / 2) (k / 2) v (by omega) (by omega)
              (by omega)).trans (by simp [PTrie.get_leaf])
          · simp [hk1]
      · simp only [hk'1, Bool.false_eq_true, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp [hk1]
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
            have h1 : k' % 2 ≠ 1 := fun h => by simp [h] at hk'1
            have h2 : k % 2 ≠ 1 := fun h => by simp [h] at hk1
            exact (ptrie_get_set_ne fuel .leaf (k' / 2) (k / 2) v (by omega) (by omega)
              (by omega)).trans (by simp [PTrie.get_leaf])
  | fuel + 1, .node val l r, k', k, v, hk', hk, hne => by
    simp only [PTrie.set]
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
    by_cases hk'0 : k' == 0
    · have hk'eq : k' = 0 := beq_iff_eq.mp hk'0
      have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
      simp only [hk'0, ↓reduceIte, PTrie.get, hk0, Bool.false_eq_true]
    · simp only [hk'0, Bool.false_eq_true, ↓reduceIte]
      by_cases hk'1 : k' % 2 == 1
      · simp only [hk'1, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp only [hk1, ↓reduceIte]
            have h1 : k' % 2 = 1 := beq_iff_eq.mp hk'1
            have h2 : k % 2 = 1 := beq_iff_eq.mp hk1
            exact ptrie_get_set_ne fuel l (k' / 2) (k / 2) v (by omega) (by omega) (by omega)
          · simp [hk1]
      · simp only [hk'1, Bool.false_eq_true, ↓reduceIte, PTrie.get]
        by_cases hk0 : k == 0
        · simp [hk0]
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk1 : k % 2 == 1
          · simp [hk1]
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
            have h1 : k' % 2 ≠ 1 := fun h => by simp [h] at hk'1
            have h2 : k % 2 ≠ 1 := fun h => by simp [h] at hk1
            exact ptrie_get_set_ne fuel r (k' / 2) (k / 2) v (by omega) (by omega) (by omega)

private lemma groupFibresRow_spec {G : Type*} (op : G → G → G) (key : G → Nat)
    (hkey : ∀ g, key g < 2 ^ trieFuel) (n m : Nat) (i : Nat) (a : G) :
    ∀ (j₀ : Nat) (bs : List G) (t : PTrie (List (G × Nat))) (k : Nat),
      k < 2 ^ trieFuel →
      ∀ (g : G) (v : Nat),
        (g, v) ∈ ((groupFibresRow op key n m i a j₀ bs t).get trieFuel k).getD [] ↔
        ((g, v) ∈ (t.get trieFuel k).getD [] ∨
          ∃ j, ∃ hj : j < bs.length,
            op a (bs[j]'hj) = g ∧ key g = k ∧ v = univPVar n m i (j₀ + j))
  | j₀, [], t, k, _, g, v => by simp [groupFibresRow]
  | j₀, b :: bs, t, k, hk, g, v => by
    simp only [groupFibresRow]
    rw [groupFibresRow_spec op key hkey n m i a (j₀ + 1) bs _ k hk g v]
    have hset : (g, v) ∈ ((t.set trieFuel (key (op a b))
          (some ((op a b, univPVar n m i j₀) :: (t.get trieFuel (key (op a b))).getD []))).get
          trieFuel k).getD [] ↔
        ((g, v) ∈ (t.get trieFuel k).getD [] ∨
          (op a b = g ∧ key g = k ∧ v = univPVar n m i j₀)) := by
      by_cases hkk : key (op a b) = k
      · rw [hkk, ptrie_get_set_same trieFuel t k _ hk]
        simp only [Option.getD_some, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | hmem)
          · exact Or.inr ⟨rfl, hkk, rfl⟩
          · exact Or.inl hmem
        · rintro (hmem | ⟨rfl, _, rfl⟩)
          · exact Or.inr hmem
          · exact Or.inl ⟨rfl, rfl⟩
      · rw [ptrie_get_set_ne trieFuel t (key (op a b)) k _ (hkey _) hk hkk]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨rfl, hkk', _⟩)
          · exact h
          · exact (hkk hkk').elim
    rw [hset]
    constructor
    · rintro ((h | ⟨hop, hkk, hv⟩) | ⟨j, hj, hop, hkk, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, Nat.zero_lt_succ _, hop, hkk, by simpa using hv⟩
      · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hop, hkk, by rw [hv]; congr 1; omega⟩
    · rintro (h | ⟨j, hj, hop, hkk, hv⟩)
      · exact Or.inl (Or.inl h)
      · cases j with
        | zero => exact Or.inl (Or.inr ⟨hop, hkk, by simpa using hv⟩)
        | succ j' =>
          exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hop, hkk, by rw [hv]; congr 1; omega⟩

/-- Shallow-thunk fibre lookup across a list of per-row `PTrie`s (each row has only `T.length`
sequential `PTrie.set`s, avoiding `S.length * T.length > 512` kernel thunk chains). -/
def groupFibresRows {G : Type*} (op : G → G → G) (key : G → Nat) (n m : Nat) (T : List G) :
    Nat → List G → List (PTrie (List (G × Nat)))
  | _, [] => []
  | i, a :: as =>
    groupFibresRow op key n m i a 0 T .leaf :: groupFibresRows op key n m T (i + 1) as

/-- Collect all `(g, pv)` entries matching `g` from a list of per-row `PTrie`s. -/
def collectFromRows {G : Type*} [DecidableEq G] (key : G → Nat) (g : G) :
    List (PTrie (List (G × Nat))) → List Nat
  | [] => []
  | t :: ts =>
    (((t.get trieFuel (key g)).getD []).filterMap fun p =>
      if p.1 = g then some p.2 else none) ++ collectFromRows key g ts

private lemma mem_collectFromRows_iff {G : Type*} [DecidableEq G] (op : G → G → G) (key : G → Nat)
    (hkey : ∀ g, key g < 2 ^ trieFuel) (n m : Nat) (T : List G) (g : G) :
    ∀ (i₀ : Nat) (as : List G) (pv : Nat),
      pv ∈ collectFromRows key g (groupFibresRows op key n m T i₀ as) ↔
      ∃ i, ∃ hi : i < as.length, ∃ j, ∃ hj : j < T.length,
        op (as[i]'hi) (T[j]'hj) = g ∧ pv = univPVar n m (i₀ + i) j
  | i₀, [], pv => by simp [groupFibresRows, collectFromRows]
  | i₀, a :: as, pv => by
    simp only [groupFibresRows, collectFromRows, List.mem_append, List.mem_filterMap,
      mem_collectFromRows_iff op key hkey n m T g (i₀ + 1) as pv]
    have hrow : (∃ p ∈ ((groupFibresRow op key n m i₀ a 0 T .leaf).get trieFuel (key g)).getD [],
          (if p.1 = g then some p.2 else none) = some pv) ↔
        ∃ j, ∃ hj : j < T.length, op a (T[j]'hj) = g ∧ pv = univPVar n m i₀ j := by
      constructor
      · rintro ⟨⟨g', v'⟩, hmem, hopt⟩
        by_cases hgg : g' = g
        · subst hgg
          simp only [↓reduceIte, Option.some.injEq] at hopt; subst hopt
          have hsp := (groupFibresRow_spec op key hkey n m i₀ a 0 T .leaf (key g') (hkey g')
            g' v').mp hmem
          rcases hsp with hleaf | ⟨j, hj, hop, _, hv⟩
          · simp [PTrie.get_leaf] at hleaf
          · exact ⟨j, hj, hop, by simpa using hv⟩
        · simp [hgg] at hopt
      · rintro ⟨j, hj, hop, rfl⟩
        refine ⟨(g, univPVar n m i₀ j), ?_, by simp⟩
        rw [groupFibresRow_spec op key hkey n m i₀ a 0 T .leaf (key g) (hkey g) g _]
        exact Or.inr ⟨j, hj, hop, rfl, by simp⟩
    rw [hrow]
    constructor
    · rintro (⟨j, hj, hop, hv⟩ | ⟨i, hi, j, hj, hop, hv⟩)
      · exact ⟨0, Nat.zero_lt_succ _, j, hj, hop, by simpa using hv⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, j, hj, hop, by rw [hv]; congr 1; omega⟩
    · rintro ⟨i, hi, j, hj, hop, hv⟩
      cases i with
      | zero => exact Or.inl ⟨j, hj, hop, by simpa using hv⟩
      | succ i' =>
        exact Or.inr ⟨i', Nat.lt_of_succ_lt_succ hi, j, hj, hop, by rw [hv]; congr 1; omega⟩

/-- Emit fibre clauses from per-row `PTrie`s (max thunk depth `≤ T.length = 29`). -/
def fibresFromRows {G : Type*} [DecidableEq G] (one : G) (key : G → Nat)
    (rows : List (PTrie (List (G × Nat)))) : BinTree G → BinTree (List (Nat × Bool))
  | .empty => .empty
  | .leaf g =>
    let pvs := collectFromRows key g rows
    if g = one then
      .leaf (pvs.map (·, true))
    else
      listToTree (pvs.map fun pv => (pv, false) :: (pvs.filter (· != pv)).map (·, true))
  | .node l r => .node (fibresFromRows one key rows l) (fibresFromRows one key rows r)

/-- Shallow-thunk single-pass universal two-sided unit-support CNF tree encoder. -/
def encodeUniv2Shallow {G : Type*} [DecidableEq G] (one : G) (mul : G → G → G) (key : G → Nat)
    (S T : List G) (gs : BinTree G) : BinTree (List (Nat × Bool)) :=
  let n := S.length
  let m := T.length
  let xs := List.range n
  let nontriv : BinTree (List (Nat × Bool)) :=
    .node (.leaf (xs.map (·, true)))
      (listToTree (xs.map fun v => (v, false) :: (xs.filter (· != v)).map (·, true)))
  let prodDefs : BinTree (List (Nat × Bool)) :=
    joinTrees <| (List.range n).map fun i =>
      joinTrees <| (List.range m).map fun j =>
        let p := univPVar n m i j
        let x := univXVar i
        let y := univYVar n j
        .node (.node (.leaf [(p, false), (x, true)]) (.leaf [(p, false), (y, true)]))
          (.leaf [(p, true), (x, false), (y, false)])
  let rowsAB := groupFibresRows mul key n m T 0 S
  let rowsBA := groupFibresRows (fun a b => mul b a) key n m T 0 S
  let clsAB := fibresFromRows one key rowsAB gs
  let clsBA := fibresFromRows one key rowsBA gs
  .node (.node (.node nontriv prodDefs) clsAB) clsBA

/-- **Shallow-thunk layered kernel LRAT soundness for all-domain unit exclusion.** -/
theorem no_unit_of_checkProofShards_univ2 {R G : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [DecidableEq G]
    (key : G → Nat) (hkey : ∀ g, key g < 2 ^ trieFuel)
    (S T : List G) (gs : BinTree G) (shards : List (BinTree TreeAction))
    (hcheck : checkProofShards shards (encodeUniv2Shallow (1 : G) (· * ·) key S T gs) = true) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ T) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 := by
  classical
  intro u hsuppA hsuppB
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
  let n := S.length
  let m := T.length
  have hfirstA : ∀ g ∈ α.coeff.support, ∃ i, ∃ hi : i < n, S[i]'hi = g ∧ S.idxOf g = i := by
    intro g hg
    refine ⟨S.idxOf g, List.idxOf_lt_length_iff.mpr (hsuppA g hg), List.getElem_idxOf _, rfl⟩
  have hfirstB : ∀ g ∈ β.coeff.support, ∃ j, ∃ hj : j < m, T[j]'hj = g ∧ T.idxOf g = j := by
    intro g hg
    refine ⟨T.idxOf g, List.idxOf_lt_length_iff.mpr (hsuppB g hg), List.getElem_idxOf _, rfl⟩
  let inA : Nat → Bool := fun i =>
    if hi : i < n then decide (S.idxOf (S[i]'hi) = i ∧ α.coeff (S[i]'hi) ≠ 0) else false
  let inB : Nat → Bool := fun j =>
    if hj : j < m then decide (T.idxOf (T[j]'hj) = j ∧ β.coeff (T[j]'hj) ≠ 0) else false
  let σ : Nat → Bool := fun v =>
    if v < n then inA v
    else if v < n + m then inB (v - n)
    else if v < n + m + n * m then
      let idx := v - (n + m)
      inA (idx / m) && inB (idx % m)
    else false
  have hm_pos : 0 < m := by
    have hβ0 : β ≠ 0 := (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr fun h0 =>
      hβ0 (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
    exact List.length_pos_of_mem (hsuppB b hb)
  have hσ_x : ∀ i < n, σ (univXVar i) = inA i := fun i hi => by
    simp only [σ, univXVar, hi, ↓reduceIte]
  have hσ_y : ∀ j < m, σ (univYVar n j) = inB j := fun j hj => by
    simp only [σ, univYVar, show ¬ (n + j < n) by omega, show n + j < n + m by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  have hσ_p : ∀ i < n, ∀ j < m, σ (univPVar n m i j) = (inA i && inB j) := fun i hi j hj => by
    have hmul : i * m + j < n * m := by
      calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
        _ = (i + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m hi
    simp only [σ, univPVar, show ¬ (n + m + i * m + j < n) by omega,
      show ¬ (n + m + i * m + j < n + m) by omega,
      show n + m + i * m + j < n + m + n * m by omega, ↓reduceIte]
    have hsub : n + m + i * m + j - (n + m) = i * m + j := by omega
    rw [hsub, show (i * m + j) / m = i by
          rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, Nat.add_zero],
        show (i * m + j) % m = j by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]]
  have hsat_nontriv : (BinTree.node (.leaf ((List.range n).map (·, true)))
      (listToTree ((List.range n).map fun v =>
        (v, false) :: ((List.range n).filter (· != v)).map (·, true)))).All
      (fun c => evalLits σ c = true) := by
    obtain ⟨g₁, hg₁, g₂, hg₂, hgne⟩ := Finset.one_lt_card.mp (by omega : 1 < α.coeff.support.card)
    obtain ⟨i₁, hi₁, hS₁, hidx₁⟩ := hfirstA g₁ hg₁
    obtain ⟨i₂, hi₂, hS₂, hidx₂⟩ := hfirstA g₂ hg₂
    have hine : i₁ ≠ i₂ := fun heq => hgne (by rw [← hS₁, ← hS₂]; congr 1)
    have hσ1 : σ i₁ = true := by
      rw [show i₁ = univXVar i₁ from rfl, hσ_x i₁ hi₁]
      dsimp only [inA]; rw [dite_eq_left hi₁]
      exact decide_eq_true ⟨hS₁.symm ▸ hidx₁, hS₁.symm ▸ Finsupp.mem_support_iff.mp hg₁⟩
    have hσ2 : σ i₂ = true := by
      rw [show i₂ = univXVar i₂ from rfl, hσ_x i₂ hi₂]
      dsimp only [inA]; rw [dite_eq_left hi₂]
      exact decide_eq_true ⟨hS₂.symm ▸ hidx₂, hS₂.symm ▸ Finsupp.mem_support_iff.mp hg₂⟩
    refine ⟨?_, listToTree_all _ fun c hc => ?_⟩
    · dsimp only [BinTree.All]
      rw [evalLits_eq_true_iff]
      exact ⟨(i₁, true), List.mem_map.mpr ⟨i₁, List.mem_range.mpr hi₁, rfl⟩, hσ1⟩
    · rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
      rw [evalLits_eq_true_iff]
      by_cases hv : v = i₁
      · refine ⟨(i₂, true), List.mem_cons_of_mem _ ?_, hσ2⟩
        exact List.mem_map.mpr ⟨i₂, List.mem_filter.mpr
          ⟨List.mem_range.mpr hi₂, bne_iff_ne.mpr (by omega)⟩, rfl⟩
      · refine ⟨(i₁, true), List.mem_cons_of_mem _ ?_, hσ1⟩
        exact List.mem_map.mpr ⟨i₁, List.mem_filter.mpr
          ⟨List.mem_range.mpr hi₁, bne_iff_ne.mpr (by omega)⟩, rfl⟩
  have hsat_prodDefs : (joinTrees <| (List.range n).map fun i =>
      joinTrees <| (List.range m).map fun j =>
        let p := univPVar n m i j; let x := univXVar i; let y := univYVar n j
        BinTree.node (.node (.leaf [(p, false), (x, true)]) (.leaf [(p, false), (y, true)]))
          (.leaf [(p, true), (x, false), (y, false)])).All (fun c => evalLits σ c = true) := by
    refine joinTrees_all _ fun t ht => ?_
    rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
    have hi' : i < n := List.mem_range.mp hi
    refine joinTrees_all _ fun t' ht' => ?_
    rcases List.mem_map.mp ht' with ⟨j, hj, rfl⟩
    have hj' : j < m := List.mem_range.mp hj
    have hx := hσ_x i hi'; have hy := hσ_y j hj'; have hp := hσ_p i hi' j hj'
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp only [BinTree.All] <;> rw [evalLits_eq_true_iff]
    · cases ha : inA i <;> cases hb : inB j
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univXVar i, true), by simp, by simp [hx, ha]⟩
      · exact ⟨(univXVar i, true), by simp, by simp [hx, ha]⟩
    · cases ha : inA i <;> cases hb : inB j
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univYVar n j, true), by simp, by simp [hy, hb]⟩
      · exact ⟨(univPVar n m i j, false), by simp, by simp [hp, ha, hb]⟩
      · exact ⟨(univYVar n j, true), by simp, by simp [hy, hb]⟩
    · cases ha : inA i <;> cases hb : inB j
      · exact ⟨(univXVar i, false), by simp, by simp [hx, ha]⟩
      · exact ⟨(univXVar i, false), by simp, by simp [hx, ha]⟩
      · exact ⟨(univYVar n j, false), by simp, by simp [hy, hb]⟩
      · exact ⟨(univPVar n m i j, true), by simp, by simp [hp, ha, hb]⟩
  have hsat_fib : ∀ (op : G → G → G)
      (hop_one : ∃ a ∈ α.coeff.support, ∃ b ∈ β.coeff.support, op a b = 1)
      (hop_other : ∀ {a b g}, a ∈ α.coeff.support → b ∈ β.coeff.support → op a b = g → g ≠ 1 →
        ∃ a' ∈ α.coeff.support, ∃ b' ∈ β.coeff.support, (a', b') ≠ (a, b) ∧ op a' b' = g)
      (t : BinTree G),
      (fibresFromRows (1 : G) key (groupFibresRows op key n m T 0 S) t).All
        (fun c => evalLits σ c = true) := by
    intro op hop_one hop_other t
    set rows := groupFibresRows op key n m T 0 S
    have hpvs_iff : ∀ (g : G) (pv : Nat),
        pv ∈ collectFromRows key g rows ↔
        ∃ i, ∃ hi : i < n, ∃ j, ∃ hj : j < m,
          op (S[i]'hi) (T[j]'hj) = g ∧ pv = univPVar n m i j := fun g pv => by
      simpa using mem_collectFromRows_iff op key hkey n m T g 0 S pv
    induction t with
    | empty => trivial
    | node l r ihl ihr => exact ⟨ihl, ihr⟩
    | leaf g =>
      dsimp only [fibresFromRows]
      set pvs := collectFromRows key g rows
      by_cases hg1 : g = 1
      · simp only [hg1, ↓reduceIte]
        dsimp only [BinTree.All]
        rw [evalLits_eq_true_iff]
        obtain ⟨a, ha, b, hb, hab⟩ := hop_one
        obtain ⟨i, hi, hSi, hidxA⟩ := hfirstA a ha
        obtain ⟨j, hj, hTj, hidxB⟩ := hfirstB b hb
        have hmem : univPVar n m i j ∈ pvs :=
          (hpvs_iff g _).mpr ⟨i, hi, j, hj, by rw [hSi, hTj, hab, hg1], rfl⟩
        refine ⟨(univPVar n m i j, true), List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
        rw [hσ_p i hi j hj]
        have haT : inA i = true := by
          dsimp only [inA]; rw [dite_eq_left hi]
          exact decide_eq_true ⟨hSi.symm ▸ hidxA, hSi.symm ▸ Finsupp.mem_support_iff.mp ha⟩
        have hbT : inB j = true := by
          dsimp only [inB]; rw [dite_eq_left hj]
          exact decide_eq_true ⟨hTj.symm ▸ hidxB, hTj.symm ▸ Finsupp.mem_support_iff.mp hb⟩
        rw [haT, hbT]; rfl
      · simp only [hg1, ↓reduceIte]
        refine listToTree_all _ fun c hc => ?_
        rcases List.mem_map.mp hc with ⟨pv, hpv, rfl⟩
        rw [evalLits_eq_true_iff]
        by_cases hp : σ pv = false
        · exact ⟨(pv, false), List.mem_cons_self, hp⟩
        · have hpt : σ pv = true := by cases h : σ pv <;> simp_all
          obtain ⟨i, hi, j, hj, hprod, rfl⟩ := (hpvs_iff g pv).mp hpv
          rw [hσ_p i hi j hj, Bool.and_eq_true] at hpt
          dsimp only [inA, inB] at hpt
          rw [dite_eq_left hi, dite_eq_left hj, decide_eq_true_eq, decide_eq_true_eq] at hpt
          have ha : S[i]'hi ∈ α.coeff.support := Finsupp.mem_support_iff.mpr hpt.1.2
          have hb : T[j]'hj ∈ β.coeff.support := Finsupp.mem_support_iff.mpr hpt.2.2
          obtain ⟨a', ha', b', hb', hpne, hprod'⟩ := hop_other ha hb hprod hg1
          obtain ⟨i', hi', hSi', hidxA'⟩ := hfirstA a' ha'
          obtain ⟨j', hj', hTj', hidxB'⟩ := hfirstB b' hb'
          have hmem' : univPVar n m i' j' ∈ pvs :=
            (hpvs_iff g _).mpr ⟨i', hi', j', hj', by rw [hSi', hTj', hprod'], rfl⟩
          have hpv_ne : univPVar n m i' j' ≠ univPVar n m i j := by
            intro heq
            have h1 : i' * m + j' = i * m + j := by dsimp only [univPVar] at heq; omega
            have hi_eq : i' = i := by
              have hdiv := congrArg (· / m) h1
              rw [Nat.mul_comm i' m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj',
                Nat.add_zero, Nat.mul_comm i m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj,
                Nat.add_zero] at hdiv
              exact hdiv
            have hj_eq : j' = j := by
              have hmod := congrArg (· % m) h1
              rw [Nat.mul_comm i' m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj',
                  Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
              exact hmod
            subst hi_eq; subst hj_eq
            exact hpne (Prod.ext hSi'.symm hTj'.symm)
          refine ⟨(univPVar n m i' j', true), List.mem_cons_of_mem _ ?_, ?_⟩
          · exact List.mem_map.mpr ⟨univPVar n m i' j', List.mem_filter.mpr
              ⟨hmem', bne_iff_ne.mpr hpv_ne⟩, rfl⟩
          · rw [hσ_p i' hi' j' hj']
            have haT : inA i' = true := by
              dsimp only [inA]; rw [dite_eq_left hi']
              exact decide_eq_true ⟨hSi'.symm ▸ hidxA', hSi'.symm ▸ Finsupp.mem_support_iff.mp ha'⟩
            have hbT : inB j' = true := by
              dsimp only [inB]; rw [dite_eq_left hj']
              exact decide_eq_true ⟨hTj'.symm ▸ hidxB', hTj'.symm ▸ Finsupp.mem_support_iff.mp hb'⟩
            rw [haT, hbT]; rfl
  have hsat_AB := hsat_fib (· * ·)
    (exists_mul_eq_one_of_prod_eq_one u.mul_inv)
    (fun ha hb hprod hg1 => exists_other_pair_of_prod_eq_one u.mul_inv ha hb hprod hg1) gs
  have hsat_BA := hsat_fib (fun a b => b * a)
    (by
      obtain ⟨b, hb, a, ha, hba⟩ := exists_mul_eq_one_of_prod_eq_one u.inv_mul
      exact ⟨a, ha, b, hb, hba⟩)
    (by
      intro a b g ha hb hba hg1
      obtain ⟨b', hb', a', ha', hpne, hprod'⟩ :=
        exists_other_pair_of_prod_eq_one u.inv_mul hb ha hba hg1
      exact ⟨a', ha', b', hb',
        fun h => hpne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1), hprod'⟩)
    gs
  exact checkProofShards_sound shards _ hcheck σ ⟨⟨⟨hsat_nontriv, hsat_prodDefs⟩, hsat_AB⟩, hsat_BA⟩

end Units0.Proved
