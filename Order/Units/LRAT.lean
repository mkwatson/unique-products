/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Units
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Std.Sat.CNF
public import Std.Tactic.BVDecide.LRAT.Checker
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Kernel-Verified LRAT Unit-Exclusion Soundness

We isolate the universal two-sided unit-support CNF encoder `Units.encodeUniv2CNF` and prove
`Units.no_unit_of_lrat_univ2`: if `Std.Tactic.BVDecide.LRAT.check` accepts an LRAT proof for
`encodeUniv2CNF 1 (· * ·) le S T`, then no nontrivial unit `u : (MonoidAlgebra R G)ˣ` over any
nontrivial semiring `R` without zero divisors can have supports inside `S` and `T`.
-/

@[expose] public section

namespace Units

open Std.Sat MonoidAlgebra

/-! ### Universal two-sided unit-support CNF encoder -/

/-- Build a `CNF.Clause Nat` from a list of `(var, polarity)` literals. -/
def mkClause (lits : List (Nat × Bool)) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals lits

/-- Variable index for `S[i] ∈ supp(a)` (`0 ≤ i < n`). -/
@[inline] def xVar (i : Nat) : Nat := i

/-- Variable index for `T[j] ∈ supp(b)` (`0 ≤ j < m`). -/
@[inline] def yVar (n j : Nat) : Nat := n + j

/-- Variable index for the product indicator `x_i ∧ y_j` (`0 ≤ i < n`, `0 ≤ j < m`). -/
@[inline] def pVar (n m i j : Nat) : Nat := n + m + i * m + j

/-- Clauses asserting that at least two variables in `vars` are `true`. -/
def atLeastTwoClauses (vars : List Nat) : List (CNF.Clause Nat) :=
  mkClause (vars.map (·, true)) ::
    vars.map fun v =>
      mkClause ((v, false) :: (vars.filter (· != v)).map (·, true))

/-- Tseitin clauses defining `p ↔ (x ∧ y)`. -/
def andClauses (p x y : Nat) : List (CNF.Clause Nat) :=
  [ mkClause [(p, false), (x, true)],
    mkClause [(p, false), (y, true)],
    mkClause [(x, false), (y, false), (p, true)] ]

/-- Group a sorted list of `(key, val)` pairs into buckets of adjacent equal keys. -/
def groupSorted {G α : Type _} [DecidableEq G] : List (G × α) → List (G × List α)
  | [] => []
  | (g, a) :: rest =>
    match groupSorted rest with
    | [] => [(g, [a])]
    | (g', bs) :: tail =>
      if g = g' then (g', a :: bs) :: tail
      else (g, [a]) :: (g', bs) :: tail

/-- Kernel-reducible stable merge of two sorted lists (pure structural recursion on `fuel`). -/
def smergeFuel {α : Type _} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: smergeFuel le fuel xs (y :: ys)
    else y :: smergeFuel le fuel (x :: xs) ys

/-- Stable merge of two sorted lists with exact fuel `xs.length + ys.length`. -/
def smerge {α : Type _} (le : α → α → Bool) (xs ys : List α) : List α :=
  smergeFuel le (xs.length + ys.length) xs ys

/-- One bottom-up pass merging adjacent sorted runs. -/
def mergePairs {α : Type _} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => smerge le xs ys :: mergePairs le rest

/-- Repeat `mergePairs` for at most `fuel` passes. -/
def mergeAll {α : Type _} (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeAll le fuel (mergePairs le runs)

/-- Pure structural-recursion `O(N log N)` stable merge sort. -/
def ksort {α : Type _} (le : α → α → Bool) (l : List α) : List α :=
  mergeAll le l.length (l.map fun x => [x])

/-- Compute product fibres for `f : Nat → Nat → G` over `[0, n) × [0, m)`. -/
def computeFibres {G : Type _} [DecidableEq G] (le : G → G → Bool) (n m : Nat) (f : Nat → Nat → G) :
    List (G × List (Nat × Nat)) :=
  let pairs : List (G × (Nat × Nat)) :=
    (List.range n).flatMap fun i =>
      (List.range m).map fun j => (f i j, (i, j))
  let sorted := ksort (fun p q => le p.1 q.1) pairs
  groupSorted sorted

/-- Fibre clauses for universal unit-support (`1 ∈ AB` and no unique non-identity product). -/
def univFibreClauses {G : Type _} [DecidableEq G] (one : G) (n m : Nat)
    (fibres : List (G × List (Nat × Nat))) : List (CNF.Clause Nat) :=
  let oneClause : CNF.Clause Nat :=
    match fibres.find? (fun b => decide (b.1 = one)) with
    | some (_, bucket) => mkClause (bucket.map fun (i, j) => (pVar n m i j, true))
    | none => mkClause []
  let nonOneClauses : List (CNF.Clause Nat) :=
    fibres.flatMap fun (g, bucket) =>
      if g = one then []
      else
        bucket.map fun (i, j) =>
          let others := bucket.filter (fun p => decide (p ≠ (i, j)))
          mkClause ((pVar n m i j, false) :: others.map fun (i', j') => (pVar n m i' j', true))
  oneClause :: nonOneClauses

/-- **Universal two-sided unit-support CNF** (`encodeUniv2CNF`).
Unsatisfiability certifies that no nontrivial unit `u : (MonoidAlgebra R G)ˣ` over any integral
domain `R` can satisfy `supp(u) ⊆ S` and `supp(u⁻¹) ⊆ T`. -/
def encodeUniv2CNF {G : Type _} [DecidableEq G] (one : G) (mul : G → G → G) (le : G → G → Bool)
    (S T : List G) : CNF Nat :=
  let n := S.length
  let m := T.length
  let sArr := S.toArray
  let tArr := T.toArray
  let xVars := (List.range n).map xVar
  let yVars := (List.range m).map (yVar n)
  let cardClauses := atLeastTwoClauses xVars ++ atLeastTwoClauses yVars
  let tseitinClauses :=
    (List.range n).flatMap fun i =>
      (List.range m).flatMap fun j =>
        andClauses (pVar n m i j) (xVar i) (yVar n j)
  let abFibres := computeFibres le n m (fun i j => mul (sArr.getD i one) (tArr.getD j one))
  let baFibres := computeFibres le n m (fun i j => mul (tArr.getD j one) (sArr.getD i one))
  let abClauses := univFibreClauses one n m abFibres
  let baClauses := univFibreClauses one n m baFibres
  ⟨(cardClauses ++ tseitinClauses ++ abClauses ++ baClauses).toArray⟩

/-! ### Soundness proofs -/

private lemma eval_mkClause (σ : Nat → Bool) (lits : List (Nat × Bool)) :
    CNF.Clause.eval σ (mkClause lits) = true ↔ ∃ l ∈ lits, σ l.1 = l.2 := by
  rw [← CNF.Clause.sat_def, CNF.Clause.sat_iff_exists_mem_eq]
  simp [mkClause, ← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]

private lemma sat_cnf_iff (σ : Nat → Bool) (cs : List (CNF.Clause Nat)) :
    CNF.eval σ ⟨cs.toArray⟩ = true ↔ ∀ c ∈ cs, CNF.Clause.eval σ c = true := by
  rw [CNF.eval, Array.all_eq_true]
  simp only [List.size_toArray, List.getElem_toArray]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact h i hi
  · intro h i hi
    exact h (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩)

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

private lemma nodup_map_fst_eq {α β : Type*} {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup)
    {a : α} {b₁ b₂ : β} (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => simp at h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with h₂ | h₂
    · exact congrArg Prod.snd h₂.symm
    · exact (hnd.1 (List.mem_map.mpr ⟨(a, b₂), h₂, rfl⟩)).elim
    · cases h₂; exact (hnd.1 (List.mem_map.mpr ⟨(a, b₁), h₁, rfl⟩)).elim
    · exact ih hnd.2 h₁ h₂

private lemma groupSorted_bucket_ne_nil {G α : Type*} [DecidableEq G] :
    ∀ (xs : List (G × α)) (k : G) (b : List α), (k, b) ∈ groupSorted xs → b ≠ []
  | [], _, _, h => by simp [groupSorted] at h
  | (g₀, a₀) :: tl, k, b, h => by
    simp only [groupSorted] at h
    cases hgs : groupSorted tl with
    | nil =>
      rw [hgs] at h; simp only [List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨_, rfl⟩; simp
    | cons hd' tail =>
      rcases hd' with ⟨g', bs⟩
      rw [hgs] at h
      by_cases hgg : g₀ = g'
      · simp only [hgg, ↓reduceIte, List.mem_cons] at h
        rcases h with h | h
        · rcases Prod.mk.inj h with ⟨_, rfl⟩; simp
        · exact groupSorted_bucket_ne_nil tl k b (by rw [hgs]; exact List.mem_cons_of_mem _ h)
      · simp only [hgg, ↓reduceIte, List.mem_cons] at h
        rcases h with h | h
        · rcases Prod.mk.inj h with ⟨_, rfl⟩; simp
        · exact groupSorted_bucket_ne_nil tl k b (by rw [hgs]; exact List.mem_cons.mpr h)

private lemma groupSorted_mem_iff {G α : Type*} [DecidableEq G] (l : List (G × α)) :
    (∀ g a, (g, a) ∈ l → ∃ bucket, (g, bucket) ∈ groupSorted l ∧ a ∈ bucket) ∧
    (∀ g bucket a, (g, bucket) ∈ groupSorted l → a ∈ bucket → (g, a) ∈ l) := by
  induction l with
  | nil => simp [groupSorted]
  | cons hd tl ih =>
    rcases hd with ⟨g₀, a₀⟩
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · intro g a hmem
      simp only [List.mem_cons] at hmem
      simp only [groupSorted]
      cases hgs : groupSorted tl with
      | nil =>
        rcases hmem with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨[a], by simp, by simp⟩
        · obtain ⟨bkt, hb, _⟩ := ih1 g a htl
          rw [hgs] at hb; simp at hb
      | cons hd' tail =>
        rcases hd' with ⟨g', bs⟩
        by_cases hgg : g₀ = g'
        · simp only [hgg, ↓reduceIte]
          rcases hmem with heq | htl
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨a :: bs, by simp [hgg], by simp⟩
          · obtain ⟨bkt, hb, hab⟩ := ih1 g a htl
            rw [hgs] at hb
            simp only [List.mem_cons] at hb
            rcases hb with hb | hb
            · rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
              exact ⟨a₀ :: bkt, by simp, by simp [hab]⟩
            · exact ⟨bkt, List.mem_cons_of_mem _ hb, hab⟩
        · simp only [hgg, ↓reduceIte]
          rcases hmem with heq | htl
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨[a], by simp, by simp⟩
          · obtain ⟨bkt, hb, hab⟩ := ih1 g a htl
            rw [hgs] at hb
            exact ⟨bkt, List.mem_cons_of_mem _ hb, hab⟩
    · intro g bucket a hgb ha
      simp only [groupSorted] at hgb
      cases hgs : groupSorted tl with
      | nil =>
        rw [hgs] at hgb; simp only [List.mem_singleton] at hgb
        rcases Prod.mk.inj hgb with ⟨rfl, rfl⟩
        simp only [List.mem_singleton] at ha; subst ha
        exact List.mem_cons_self
      | cons hd' tail =>
        rcases hd' with ⟨g', bs⟩
        rw [hgs] at hgb
        by_cases hgg : g₀ = g'
        · simp only [hgg, ↓reduceIte, List.mem_cons] at hgb
          rcases hgb with hgb | hgb
          · rcases Prod.mk.inj hgb with ⟨rfl, rfl⟩
            simp only [List.mem_cons] at ha
            rcases ha with rfl | ha
            · exact hgg ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih2 g bs a (by rw [hgs]; exact List.mem_cons_self) ha)
          · exact List.mem_cons_of_mem _
              (ih2 g bucket a (by rw [hgs]; exact List.mem_cons_of_mem _ hgb) ha)
        · dsimp only at hgb
          rw [ite_eq_right hgg, List.mem_cons] at hgb
          rcases hgb with hgb | hgb
          · rcases Prod.mk.inj hgb with ⟨rfl, rfl⟩
            simp only [List.mem_singleton] at ha; subst ha
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih2 g bucket a (by rw [hgs]; exact hgb) ha)

private lemma groupSorted_head_eq {G α : Type*} [DecidableEq G] :
    ∀ (xs : List (G × α)) (k : G) (b : List α) (ys : List (G × List α)),
      groupSorted xs = (k, b) :: ys → ∃ a' xs', xs = (k, a') :: xs'
  | [], _, _, _, h => by simp [groupSorted] at h
  | (g₀, a₀) :: tl, k, b, ys, h => by
    simp only [groupSorted] at h
    cases hgs : groupSorted tl with
    | nil =>
      rw [hgs] at h
      have h1 := (List.cons.inj h).1
      rcases Prod.mk.inj h1 with ⟨rfl, _⟩
      exact ⟨a₀, tl, rfl⟩
    | cons hd' tail =>
      rcases hd' with ⟨g', bs⟩
      rw [hgs] at h
      by_cases hgg : g₀ = g'
      · simp only [hgg, ↓reduceIte] at h
        have h1 := (List.cons.inj h).1
        rcases Prod.mk.inj h1 with ⟨rfl, _⟩
        exact ⟨a₀, tl, by rw [hgg]⟩
      · simp only [hgg, ↓reduceIte] at h
        have h1 := (List.cons.inj h).1
        rcases Prod.mk.inj h1 with ⟨rfl, _⟩
        exact ⟨a₀, tl, rfl⟩

private lemma groupSorted_unique_keys_of_chain {G α : Type*} [DecidableEq G] (le : G → G → Bool)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (l : List (G × α))
    (hsorted : l.Pairwise (fun p q => le p.1 q.1 = true)) :
    ((groupSorted l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [groupSorted]
  | cons hd tl ih =>
    rcases hd with ⟨g₀, a₀⟩
    rw [List.pairwise_cons] at hsorted
    have ihtl := ih hsorted.2
    simp only [groupSorted]
    cases hgs : groupSorted tl with
    | nil => simp
    | cons hd' tail =>
      rcases hd' with ⟨g', bs⟩
      rw [hgs] at ihtl
      by_cases hgg : g₀ = g'
      · simp only [hgg, ↓reduceIte]
        simpa [List.map_cons] using ihtl
      · simp only [hgg, ↓reduceIte, List.map_cons, List.nodup_cons] at ihtl ⊢
        refine ⟨?_, ihtl⟩
        intro hmem
        obtain ⟨a₁, tl', rfl⟩ := groupSorted_head_eq tl g' bs tail hgs
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact hgg rfl
        · obtain ⟨⟨g'', b''⟩, hg''_mem, hg''_eq⟩ := List.mem_map.mp htail
          dsimp at hg''_eq
          have hmem_gs : (g₀, b'') ∈ groupSorted ((g', a₁) :: tl') := by
            rw [hgs, ← hg''_eq]; exact List.mem_cons_of_mem _ hg''_mem
          obtain ⟨a'', ha''⟩ :=
            List.exists_mem_of_ne_nil b'' (groupSorted_bucket_ne_nil _ g₀ b'' hmem_gs)
          have hin : (g₀, a'') ∈ (g', a₁) :: tl' :=
            (groupSorted_mem_iff _).2 g₀ b'' a'' hmem_gs ha''
          simp only [List.mem_cons] at hin
          rcases hin with heq | hin'
          · exact hgg (congrArg Prod.fst heq)
          · have h1 : le g₀ g' = true := hsorted.1 (g', a₁) List.mem_cons_self
            have h2 : le g' g₀ = true := (List.pairwise_cons.mp hsorted.2).1 (g₀, a'') hin'
            exact hgg (hanti g₀ g' h1 h2)

private lemma smergeFuel_perm {α : Type*} (le : α → α → Bool) :
    ∀ (fuel : Nat) (xs ys : List α), (smergeFuel le fuel xs ys).Perm (xs ++ ys)
  | 0, xs, ys => List.Perm.refl _
  | _ + 1, [], ys => by simp [smergeFuel]
  | _ + 1, x :: xs, [] => by simp [smergeFuel]
  | fuel + 1, x :: xs, y :: ys => by
    simp only [smergeFuel]
    split_ifs
    · exact (smergeFuel_perm le fuel xs (y :: ys)).cons x
    · have ih := smergeFuel_perm le fuel (x :: xs) ys
      exact (ih.cons y).trans (List.perm_middle.symm)

private lemma smerge_perm {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (smerge le xs ys).Perm (xs ++ ys) :=
  smergeFuel_perm le (xs.length + ys.length) xs ys

private lemma mergePairs_perm {α : Type*} (le : α → α → Bool) :
    ∀ runs : List (List α), (mergePairs le runs).flatten.Perm runs.flatten
  | [] => by simp [mergePairs]
  | [xs] => by simp [mergePairs]
  | xs :: ys :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (smerge_perm le xs ys).append (mergePairs_perm le rest)

private lemma mergeAll_perm {α : Type*} (le : α → α → Bool) :
    ∀ (fuel : Nat) (runs : List (List α)), (mergeAll le fuel runs).Perm runs.flatten
  | _, [] => by simp [mergeAll]
  | _, [xs] => by simp [mergeAll]
  | 0, runs => by
    cases runs with
    | nil => simp [mergeAll]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons b rest' => exact List.Perm.refl _
  | fuel + 1, runs => by
    cases runs with
    | nil => simp [mergeAll]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons b rest' =>
        change (mergeAll le fuel (mergePairs le (a :: b :: rest'))).Perm _
        exact (mergeAll_perm le fuel _).trans (mergePairs_perm le (a :: b :: rest'))

private lemma ksort_perm {α : Type*} (le : α → α → Bool) (l : List α) : (ksort le l).Perm l := by
  have hflat : (l.map fun x => [x]).flatten = l := by
    induction l with
    | nil => rfl
    | cons a tl ih => simp [ih]
  have h := mergeAll_perm le l.length (l.map fun x => [x])
  rw [hflat] at h
  exact h

private lemma smergeFuel_pairwise {α : Type*} (le : α → α → Bool)
    (htotal : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : Nat) (xs ys : List α),
      xs.length + ys.length ≤ fuel →
      xs.Pairwise (fun a b => le a b = true) →
      ys.Pairwise (fun a b => le a b = true) →
      (smergeFuel le fuel xs ys).Pairwise (fun a b => le a b = true)
  | 0, xs, ys, hlen, _, _ => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp [smergeFuel]
  | _ + 1, [], ys, _, _, hys => by simpa [smergeFuel] using hys
  | _ + 1, x :: xs, [], _, hxs, _ => by simpa [smergeFuel] using hxs
  | fuel + 1, x :: xs, y :: ys, hlen, hxs, hys => by
    simp only [smergeFuel]
    rw [List.pairwise_cons] at hxs hys
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, smergeFuel_pairwise le htotal htrans fuel xs (y :: ys)
        (by simp at hlen ⊢; omega) hxs.2 (List.pairwise_cons.mpr hys)⟩
      have hmem := (smergeFuel_perm le fuel xs (y :: ys)).mem_iff.mp hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hx | rfl | hy
      · exact hxs.1 z hx
      · exact hxy
      · exact htrans x y z hxy (hys.1 z hy)
    · have hyx : le y x = true := by
        rcases htotal x y with h | h
        · exact absurd h hxy
        · exact h
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, smergeFuel_pairwise le htotal htrans fuel (x :: xs) ys
        (by simp at hlen ⊢; omega) (List.pairwise_cons.mpr hxs) hys.2⟩
      have hmem := (smergeFuel_perm le fuel (x :: xs) ys).mem_iff.mp hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hx) | hy
      · exact hyx
      · exact htrans y x z hyx (hxs.1 z hx)
      · exact hys.1 z hy

private lemma smerge_pairwise {α : Type*} (le : α → α → Bool)
    (htotal : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    (xs ys : List α)
    (hxs : xs.Pairwise (fun a b => le a b = true))
    (hys : ys.Pairwise (fun a b => le a b = true)) :
    (smerge le xs ys).Pairwise (fun a b => le a b = true) :=
  smergeFuel_pairwise le htotal htrans (xs.length + ys.length) xs ys le_rfl hxs hys

private lemma mergePairs_pairwise {α : Type*} (le : α → α → Bool)
    (htotal : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true) :
    ∀ runs : List (List α),
      (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      ∀ r ∈ mergePairs le runs, r.Pairwise (fun a b => le a b = true)
  | [], _, _, hr => by simp [mergePairs] at hr
  | [xs], h, r, hr => by
    simp only [mergePairs, List.mem_singleton] at hr; subst hr
    exact h _ List.mem_cons_self
  | xs :: ys :: rest, h, r, hr => by
    simp only [mergePairs, List.mem_cons] at hr
    rcases hr with rfl | hrest
    · exact smerge_pairwise le htotal htrans xs ys
        (h xs List.mem_cons_self) (h ys (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact mergePairs_pairwise le htotal htrans rest
        (fun t ht => h t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) r hrest

private lemma mergePairs_length_lt {α : Type*} (le : α → α → Bool) :
    ∀ runs : List (List α), 2 ≤ runs.length → (mergePairs le runs).length < runs.length
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], _ => by simp [mergePairs]
  | [_, _, _], _ => by simp [mergePairs]
  | _ :: _ :: c :: d :: rest, _ => by
    have ih := mergePairs_length_lt le (c :: d :: rest) (by simp)
    simp only [mergePairs, List.length_cons] at ih ⊢
    omega

private lemma mergeAll_pairwise {α : Type*} (le : α → α → Bool)
    (htotal : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : Nat) (runs : List (List α)),
      runs.length ≤ fuel + 1 →
      (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      (mergeAll le fuel runs).Pairwise (fun a b => le a b = true)
  | _, [], _, _ => by simp [mergeAll]
  | _, [xs], _, h => by simpa [mergeAll] using h xs List.mem_cons_self
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, a :: b :: rest, hlen, h => by
    change (mergeAll le fuel (mergePairs le (a :: b :: rest))).Pairwise _
    have hlt := mergePairs_length_lt le (a :: b :: rest) (by simp)
    exact mergeAll_pairwise le htotal htrans fuel _ (by omega)
      (mergePairs_pairwise le htotal htrans _ h)

private lemma ksort_pairwise {α : Type*} (le : α → α → Bool)
    (htotal : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    (l : List α) : (ksort le l).Pairwise (fun a b => le a b = true) := by
  apply mergeAll_pairwise le htotal htrans l.length (l.map fun x => [x]) (by simp)
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
  simp

private lemma computeFibres_complete {G : Type*} [DecidableEq G] (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (n m : Nat) (f : Nat → Nat → G) :
    (∀ i < n, ∀ j < m,
      ∃ bucket, (f i j, bucket) ∈ computeFibres le n m f ∧ (i, j) ∈ bucket) ∧
    (∀ g bucket i j, (g, bucket) ∈ computeFibres le n m f → (i, j) ∈ bucket →
      i < n ∧ j < m ∧ f i j = g) ∧
    ((computeFibres le n m f).map Prod.fst).Nodup := by
  unfold computeFibres
  set pairs : List (G × (Nat × Nat)) :=
    (List.range n).flatMap fun i => (List.range m).map fun j => (f i j, (i, j))
  set sorted := ksort (fun p q => le p.1 q.1) pairs
  have hperm : sorted.Perm pairs := ksort_perm _ pairs
  have hpw : sorted.Pairwise (fun p q => le p.1 q.1 = true) :=
    ksort_pairwise (fun p q : G × (Nat × Nat) => le p.1 q.1)
      (fun a b => htotal a.1 b.1)
      (fun a b c => htrans a.1 b.1 c.1) pairs
  have hgs := groupSorted_mem_iff sorted
  refine ⟨?_, ?_, groupSorted_unique_keys_of_chain le hanti sorted hpw⟩
  · intro i hi j hj
    have hmem : (f i j, (i, j)) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨i, hi, j, hj, rfl⟩
    exact hgs.1 (f i j) (i, j) (hperm.mem_iff.mpr hmem)
  · intro g bucket i j hgb hij
    have hmem : (g, (i, j)) ∈ pairs := hperm.mem_iff.mp (hgs.2 g bucket (i, j) hgb hij)
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    rcases hmem with ⟨i', hi', j', hj', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, hij'⟩
    rcases Prod.mk.inj hij' with ⟨rfl, rfl⟩
    exact ⟨hi', hj', rfl⟩

private lemma nontrivial_unit_support_cards {R G : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] (u : (MonoidAlgebra R G)ˣ)
    (hnt : 2 ≤ (u : MonoidAlgebra R G).coeff.support.card) :
    2 ≤ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support.card := by
  classical
  set α : MonoidAlgebra R G := (u : MonoidAlgebra R G)
  set β : MonoidAlgebra R G := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  have hαβ : α * β = 1 := u.mul_inv
  by_contra hlt
  have hle1 : β.coeff.support.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hβ0 : β = 0 :=
      coeff_injective
        ((Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)).trans coeff_zero.symm)
    rw [hβ0, mul_zero] at hαβ
    exact zero_ne_one hαβ
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
    have hβ_eq : β = single b (β.coeff b) := by
      apply coeff_injective
      ext x
      rw [coeff_single, Finsupp.single_apply]
      by_cases hxb : b = x
      · subst hxb; simp
      · have hnot : x ∉ β.coeff.support := by rw [hb, Finset.mem_singleton]; exact Ne.symm hxb
        simp [hxb, Finsupp.notMem_support_iff.mp hnot]
    have hsub : α.coeff.support ⊆ {b⁻¹} := by
      intro a ha
      have hnz_a : α.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
      have hnz_b : β.coeff b ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [hb]; exact Finset.mem_singleton_self b)
      have hc : (α * β).coeff (a * b) = α.coeff a * β.coeff b := by
        rw [hβ_eq, coeff_mul_single_apply, _root_.mul_inv_cancel_right, coeff_single,
          Finsupp.single_eq_same]
      have hne0 : (α * β).coeff (a * b) ≠ 0 := by rw [hc]; exact mul_ne_zero hnz_a hnz_b
      rw [hαβ, one_def, coeff_single, Finsupp.single_apply] at hne0
      have hab : a * b = 1 := by
        by_contra h
        simp [Ne.symm h] at hne0
      exact Finset.mem_singleton.mpr (eq_inv_of_mul_eq_one_left hab)
    have hle : α.coeff.support.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega

private lemma exists_mul_eq_one_of_prod_eq_one {R G : Type*} [Semiring R] [Nontrivial R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 1) :
    ∃ a ∈ α.coeff.support, ∃ b ∈ β.coeff.support, a * b = 1 := by
  classical
  have h1ne : (α * β).coeff (1 : G) ≠ 0 := by rw [hαβ]; simp [one_def]
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum] at h1ne
  obtain ⟨a, ha, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1ne
  rw [Finsupp.sum] at hne1
  obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  have hab : a * b = 1 := by
    by_contra hne; apply hne2; simp [hne]
  exact ⟨a, ha, b, hb, hab⟩

private lemma exists_other_pair_of_prod_eq_one {R G : Type*} [Semiring R]
    [NoZeroDivisors R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 1)
    {a b g : G} (ha : a ∈ α.coeff.support) (hb : b ∈ β.coeff.support)
    (hab : a * b = g) (hg1 : g ≠ 1) :
    ∃ a' ∈ α.coeff.support, ∃ b' ∈ β.coeff.support, (a', b') ≠ (a, b) ∧ a' * b' = g := by
  classical
  have hzero : (α * β).coeff g = 0 := by
    rw [hαβ, one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hg1)]
  have hnz : α.coeff a * β.coeff b ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  by_contra hno
  push Not at hno
  have huniq : UniqueMul α.coeff.support β.coeff.support a b := by
    intro a' b' ha' hb' hprod
    by_contra hne
    have hpne : (a', b') ≠ (a, b) := by
      intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hne ⟨rfl, rfl⟩
    exact hno a' ha' b' hb' hpne (hprod.trans hab)
  have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  rw [hab, hzero] at hcoeff
  exact hnz hcoeff.symm

private lemma sat_univFibreClauses {R G : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [DecidableEq R] [Group G] [DecidableEq G]
    (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (n m : Nat) (sFn : Nat → G) (tFn : Nat → G)
    (α β : MonoidAlgebra R G) (hαβ : α * β = 1)
    (hsuppA : ∀ a ∈ α.coeff.support, ∃ i < n, sFn i = a)
    (hsuppB : ∀ b ∈ β.coeff.support, ∃ j < m, tFn j = b)
    (σ : Nat → Bool) (f : Nat → Nat → G)
    (hf : ∀ i < n, ∀ j < m, f i j = sFn i * tFn j)
    (hσp : ∀ i < n, ∀ j < m,
      σ (pVar n m i j) = (decide (α.coeff (sFn i) ≠ 0) && decide (β.coeff (tFn j) ≠ 0))) :
    ∀ c ∈ univFibreClauses (1 : G) n m (computeFibres le n m f), CNF.Clause.eval σ c = true := by
  classical
  set fibres := computeFibres le n m f
  have hcomp := computeFibres_complete le htotal htrans hanti n m f
  intro c hc
  simp only [univFibreClauses, List.mem_cons, List.mem_flatMap] at hc
  rcases hc with rfl | ⟨⟨g, bucket⟩, hgb, hcb⟩
  · obtain ⟨a, ha, b, hb, hab1⟩ := exists_mul_eq_one_of_prod_eq_one hαβ
    obtain ⟨i, hi, rfl⟩ := hsuppA a ha
    obtain ⟨j, hj, rfl⟩ := hsuppB b hb
    have hprod : f i j = 1 := (hf i hi j hj).trans hab1
    obtain ⟨bkt, hbkt_mem, hij_mem⟩ := hcomp.1 i hi j hj
    rw [hprod] at hbkt_mem
    have hex : ∃ x ∈ fibres, decide (x.1 = (1 : G)) = true := ⟨(1, bkt), hbkt_mem, by simp⟩
    obtain ⟨⟨g', bkt'⟩, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hmem' := List.mem_of_find?_eq_some hfind_eq
    have hg' : g' = 1 :=
      of_decide_eq_true
        (List.find?_some (p := fun b : G × List (Nat × Nat) => decide (b.1 = (1 : G))) hfind_eq)
    subst hg'
    have hbkt_eq : bkt' = bkt := nodup_map_fst_eq hcomp.2.2 hmem' hbkt_mem
    subst hbkt_eq
    rw [hfind_eq, eval_mkClause]
    refine ⟨(pVar n m i j, true), List.mem_map.mpr ⟨(i, j), hij_mem, rfl⟩, ?_⟩
    rw [hσp i hi j hj]
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha),
       decide_eq_true (Finsupp.mem_support_iff.mp hb)⟩
  · by_cases hg1 : g = 1
    · simp [hg1] at hcb
    · simp only [hg1, ↓reduceIte, List.mem_map] at hcb
      rcases hcb with ⟨⟨i, j⟩, hij, rfl⟩
      rw [eval_mkClause]
      by_cases hp : σ (pVar n m i j) = false
      · exact ⟨(pVar n m i j, false), List.mem_cons_self, hp⟩
      · have hpt : σ (pVar n m i j) = true := by cases h : σ (pVar n m i j) <;> simp_all
        obtain ⟨hi, hj, hprod⟩ := hcomp.2.1 g bucket i j hgb hij
        rw [hσp i hi j hj, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hpt
        have ha : sFn i ∈ α.coeff.support := Finsupp.mem_support_iff.mpr hpt.1
        have hb : tFn j ∈ β.coeff.support := Finsupp.mem_support_iff.mpr hpt.2
        have hmul : sFn i * tFn j = g := (hf i hi j hj).symm.trans hprod
        obtain ⟨a', ha', b', hb', hpne, hprod'⟩ :=
          exists_other_pair_of_prod_eq_one hαβ ha hb hmul hg1
        obtain ⟨i', hi', rfl⟩ := hsuppA a' ha'
        obtain ⟨j', hj', rfl⟩ := hsuppB b' hb'
        have hf' : f i' j' = g := (hf i' hi' j' hj').trans hprod'
        obtain ⟨bkt', hbkt'_mem, hij'_mem⟩ := hcomp.1 i' hi' j' hj'
        rw [hf'] at hbkt'_mem
        have hbkt_eq : bkt' = bucket := nodup_map_fst_eq hcomp.2.2 hbkt'_mem hgb
        subst hbkt_eq
        have hij_ne : (i', j') ≠ (i, j) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hpne rfl
        refine ⟨(pVar n m i' j', true), List.mem_cons_of_mem _ ?_, ?_⟩
        · refine List.mem_map.mpr ⟨(i', j'), List.mem_filter.mpr ⟨hij'_mem, ?_⟩, rfl⟩
          exact decide_eq_true hij_ne
        · rw [hσp i' hi' j' hj']
          simp [Finsupp.mem_support_iff.mp ha', Finsupp.mem_support_iff.mp hb']

private lemma no_unit_of_encodeUniv2CNF_unsat {R G : Type*} [Semiring R] [Nontrivial R]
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
  set α : MonoidAlgebra R G := (u : MonoidAlgebra R G)
  set β : MonoidAlgebra R G := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  have hα_ne : α ≠ 0 := u.ne_zero
  have hα_pos : 0 < α.coeff.support.card :=
    Finset.card_pos.mpr <| Finsupp.support_nonempty_iff.mpr fun h0 =>
      hα_ne (coeff_injective (h0.trans coeff_zero.symm))
  by_contra hne1
  have hA2 : 2 ≤ α.coeff.support.card := by omega
  have hB2 : 2 ≤ β.coeff.support.card := nontrivial_unit_support_cards u hA2
  let n := S.length
  let m := T.length
  let sArr := S.toArray
  let tArr := T.toArray
  have hm_pos : 0 < m := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < β.coeff.support.card)
    exact List.length_pos_of_mem (hsuppB b hb)
  let σ : Nat → Bool := fun v =>
    if v < n then
      decide (α.coeff (sArr.getD v 1) ≠ 0)
    else if v < n + m then
      decide (β.coeff (tArr.getD (v - n) 1) ≠ 0)
    else if v < n + m + n * m then
      let idx := v - (n + m)
      decide (α.coeff (sArr.getD (idx / m) 1) ≠ 0) &&
        decide (β.coeff (tArr.getD (idx % m) 1) ≠ 0)
    else false
  have hσ_x : ∀ i < n, σ (xVar i) = decide (α.coeff (sArr.getD i 1) ≠ 0) := by
    intro i hi; simp [σ, xVar, hi]
  have hσ_y : ∀ j < m, σ (yVar n j) = decide (β.coeff (tArr.getD j 1) ≠ 0) := by
    intro j hj
    have h1 : ¬ (n + j < n) := by omega
    have h2 : n + j < n + m := by omega
    simp [σ, yVar, h1, h2]
  have hσ_p : ∀ i < n, ∀ j < m,
      σ (pVar n m i j) = (decide (α.coeff (sArr.getD i 1) ≠ 0) &&
        decide (β.coeff (tArr.getD j 1) ≠ 0)) := by
    intro i hi j hj
    have h1 : ¬ (pVar n m i j < n) := by simp [pVar]; omega
    have h2 : ¬ (pVar n m i j < n + m) := by simp [pVar]; omega
    have h3 : pVar n m i j < n + m + n * m := by
      simp only [pVar]
      have : i * m + j < n * m := by
        calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
          _ = (i + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hi
      omega
    have hsub : pVar n m i j - (n + m) = i * m + j := by simp only [pVar]; omega
    have hdiv : (pVar n m i j - (n + m)) / m = i := by
      rw [hsub, Nat.mul_comm i m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (pVar n m i j - (n + m)) % m = j := by
      rw [hsub, Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [σ, h1, h2, h3, ↓reduceIte, hdiv, hmod]
  have hsArr_getD : ∀ i (hi : i < n), sArr.getD i 1 = S[i]'hi := by
    intro i hi; simp [sArr, Array.getD, show i < S.length from hi]
  have htArr_getD : ∀ j (hj : j < m), tArr.getD j 1 = T[j]'hj := by
    intro j hj; simp [tArr, Array.getD, show j < T.length from hj]
  have hsuppA' : ∀ a ∈ α.coeff.support, ∃ i < n, sArr.getD i 1 = a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hsuppA a ha)
    exact ⟨i, hi, hsArr_getD i hi⟩
  have hsuppB' : ∀ b ∈ β.coeff.support, ∃ j < m, tArr.getD j 1 = b := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hsuppB b hb)
    exact ⟨j, hj, htArr_getD j hj⟩
  have hsat : CNF.eval σ (encodeUniv2CNF (1 : G) (· * ·) le S T) = true := by
    unfold encodeUniv2CNF
    rw [sat_cnf_iff]
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · rcases hc with hc | hc
      · apply sat_atLeastTwoClauses σ ((List.range n).map xVar) _ c hc
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < α.coeff.support.card)
        obtain ⟨i₁, hi₁, h1⟩ := hsuppA' a₁ ha₁
        obtain ⟨i₂, hi₂, h2⟩ := hsuppA' a₂ ha₂
        refine ⟨xVar i₁, List.mem_map.mpr ⟨i₁, List.mem_range.mpr hi₁, rfl⟩,
          xVar i₂, List.mem_map.mpr ⟨i₂, List.mem_range.mpr hi₂, rfl⟩, ?_, ?_, ?_⟩
        · intro heq; apply hne; rw [← h1, ← h2]; exact congrArg (fun k => sArr.getD k 1) heq
        · rw [hσ_x i₁ hi₁, h1, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp ha₁
        · rw [hσ_x i₂ hi₂, h2, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp ha₂
      · apply sat_atLeastTwoClauses σ ((List.range m).map (yVar n)) _ c hc
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < β.coeff.support.card)
        obtain ⟨j₁, hj₁, h1⟩ := hsuppB' b₁ hb₁
        obtain ⟨j₂, hj₂, h2⟩ := hsuppB' b₂ hb₂
        refine ⟨yVar n j₁, List.mem_map.mpr ⟨j₁, List.mem_range.mpr hj₁, rfl⟩,
          yVar n j₂, List.mem_map.mpr ⟨j₂, List.mem_range.mpr hj₂, rfl⟩, ?_, ?_, ?_⟩
        · intro heq
          have hj : j₁ = j₂ := by simp only [yVar] at heq; omega
          apply hne; rw [← h1, ← h2, hj]
        · rw [hσ_y j₁ hj₁, h1, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp hb₁
        · rw [hσ_y j₂ hj₂, h2, decide_eq_true_iff]; exact Finsupp.mem_support_iff.mp hb₂
    · simp only [List.mem_flatMap, List.mem_range] at hc
      rcases hc with ⟨i, hi, j, hj, hcin⟩
      exact sat_andClauses σ (pVar n m i j) (xVar i) (yVar n j)
        (by rw [hσ_p i hi j hj, hσ_x i hi, hσ_y j hj]) c hcin
    · exact sat_univFibreClauses le htotal htrans hanti n m
        (fun i => sArr.getD i 1) (fun j => tArr.getD j 1)
        α β u.mul_inv hsuppA' hsuppB' σ
        (fun i j => sArr.getD i 1 * tArr.getD j 1) (fun _ _ _ _ => rfl)
        hσ_p c hc
    · set fibresBA := computeFibres le n m (fun i j => tArr.getD j 1 * sArr.getD i 1)
      have hcomp := computeFibres_complete le htotal htrans hanti n m
        (fun i j => tArr.getD j 1 * sArr.getD i 1)
      simp only [univFibreClauses, List.mem_cons, List.mem_flatMap] at hc
      rcases hc with rfl | ⟨⟨g, bucket⟩, hgb, hcb⟩
      · obtain ⟨b, hb, a, ha, hba1⟩ := exists_mul_eq_one_of_prod_eq_one u.inv_mul
        obtain ⟨i, hi, hsi⟩ := hsuppA' a ha
        obtain ⟨j, hj, htj⟩ := hsuppB' b hb
        have hprod : tArr.getD j 1 * sArr.getD i 1 = 1 := by rw [htj, hsi, hba1]
        obtain ⟨bkt, hbkt_mem, hij_mem⟩ := hcomp.1 i hi j hj
        rw [hprod] at hbkt_mem
        have hex : ∃ x ∈ fibresBA, decide (x.1 = (1 : G)) = true := ⟨(1, bkt), hbkt_mem, by simp⟩
        obtain ⟨⟨g', bkt'⟩, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        have hmem' := List.mem_of_find?_eq_some hfind_eq
        have hg' : g' = 1 :=
          of_decide_eq_true
            (List.find?_some (p := fun b : G × List (Nat × Nat) =>
              decide (b.1 = (1 : G))) hfind_eq)
        subst hg'
        have hbkt_eq : bkt' = bkt := nodup_map_fst_eq hcomp.2.2 hmem' hbkt_mem
        subst hbkt_eq
        rw [hfind_eq, eval_mkClause]
        refine ⟨(pVar n m i j, true), List.mem_map.mpr ⟨(i, j), hij_mem, rfl⟩, ?_⟩
        rw [hσ_p i hi j hj, hsi, htj]
        exact Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha),
           decide_eq_true (Finsupp.mem_support_iff.mp hb)⟩
      · by_cases hg1 : g = 1
        · simp [hg1] at hcb
        · simp only [hg1, ↓reduceIte, List.mem_map] at hcb
          rcases hcb with ⟨⟨i, j⟩, hij, rfl⟩
          rw [eval_mkClause]
          by_cases hp : σ (pVar n m i j) = false
          · exact ⟨(pVar n m i j, false), List.mem_cons_self, hp⟩
          · have hpt : σ (pVar n m i j) = true := by cases h : σ (pVar n m i j) <;> simp_all
            obtain ⟨hi, hj, hprod⟩ := hcomp.2.1 g bucket i j hgb hij
            rw [hσ_p i hi j hj, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hpt
            have ha : sArr.getD i 1 ∈ α.coeff.support := Finsupp.mem_support_iff.mpr hpt.1
            have hb : tArr.getD j 1 ∈ β.coeff.support := Finsupp.mem_support_iff.mpr hpt.2
            obtain ⟨b', hb', a', ha', hpne, hprod'⟩ :=
              exists_other_pair_of_prod_eq_one u.inv_mul hb ha hprod hg1
            obtain ⟨i', hi', hsi'⟩ := hsuppA' a' ha'
            obtain ⟨j', hj', htj'⟩ := hsuppB' b' hb'
            have hf' : tArr.getD j' 1 * sArr.getD i' 1 = g := by rw [htj', hsi', hprod']
            obtain ⟨bkt', hbkt'_mem, hij'_mem⟩ := hcomp.1 i' hi' j' hj'
            rw [hf'] at hbkt'_mem
            have hbkt_eq : bkt' = bucket := nodup_map_fst_eq hcomp.2.2 hbkt'_mem hgb
            subst hbkt_eq
            have hij_ne : (i', j') ≠ (i, j) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hpne (Prod.ext htj'.symm hsi'.symm)
            refine ⟨(pVar n m i' j', true), List.mem_cons_of_mem _ ?_, ?_⟩
            · refine List.mem_map.mpr ⟨(i', j'), List.mem_filter.mpr ⟨hij'_mem, ?_⟩, rfl⟩
              exact decide_eq_true hij_ne
            · rw [hσ_p i' hi' j' hj', hsi', htj']
              exact Bool.and_eq_true_iff.mpr
                ⟨decide_eq_true (Finsupp.mem_support_iff.mp ha'),
                 decide_eq_true (Finsupp.mem_support_iff.mp hb')⟩
  have hfalse : CNF.eval σ (encodeUniv2CNF (1 : G) (· * ·) le S T) = false := hunsat σ
  rw [hsat] at hfalse
  exact Bool.noConfusion hfalse

/-- **End-to-End Kernel-Verified LRAT Unit-Exclusion Soundness.**
If `Std.Tactic.BVDecide.LRAT.check` accepts an LRAT proof for `encodeUniv2CNF 1 (· * ·) le S T`,
then no nontrivial unit over any nontrivial semiring `R` without zero divisors can have supports
inside `S` and `T`. -/
theorem no_unit_of_lrat_univ2 {R G : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [DecidableEq G]
    (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (S T : List G)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hcheck : Std.Tactic.BVDecide.LRAT.check proof (encodeUniv2CNF (1 : G) (· * ·) le S T) = true) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ T) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 :=
  no_unit_of_encodeUniv2CNF_unsat le htotal htrans hanti S T
    (Std.Tactic.BVDecide.LRAT.check_sound proof _ hcheck)

end Units
