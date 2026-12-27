/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clause Evaluation and Fibre-Grouping Lemmas

Shared specifications for `Units0.mkClause`, `Units0.ksort`, `Units0.groupSorted`, and
`Units0.computeFibres`, used by both `Units0.SignedUnitLRAT` and `Units0.Univ2LRAT`.
-/

@[expose] public section

namespace Units0.Proved

open Std.Sat Units0

/-! ### Basic CNF clause evaluation and variable-bound lemmas -/

lemma eval_mkClause (σ : Nat → Bool) (lits : List (Nat × Bool)) :
    CNF.Clause.eval σ (mkClause lits) = true ↔ ∃ l ∈ lits, σ l.1 = l.2 := by
  rw [← CNF.Clause.sat_def, CNF.Clause.sat_iff_exists_mem_eq]
  simp [mkClause, ← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]

lemma sat_cnf_iff (σ : Nat → Bool) (cs : List (CNF.Clause Nat)) :
    CNF.eval σ ⟨cs.toArray⟩ = true ↔ ∀ c ∈ cs, CNF.Clause.eval σ c = true := by
  rw [CNF.eval, Array.all_eq_true]
  simp only [List.size_toArray, List.getElem_toArray]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact h i hi
  · intro h i hi
    exact h (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩)

/-- Every variable appearing in a clause is strictly below `bound`. -/
def ClauseVarsLt (bound : Nat) (c : CNF.Clause Nat) : Prop :=
  ∀ l ∈ c, l.1 < bound

lemma clauseVarsLt_mkClause {bound : Nat} {lits : List (Nat × Bool)}
    (h : ∀ l ∈ lits, l.1 < bound) : ClauseVarsLt bound (mkClause lits) := by
  intro l hl
  have hmem : l ∈ lits := by
    simpa [mkClause, ← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals] using hl
  exact h l hmem

lemma clauseVarsLt_mono {b₁ b₂ : Nat} {c : CNF.Clause Nat}
    (hb : b₁ ≤ b₂) (hc : ClauseVarsLt b₁ c) : ClauseVarsLt b₂ c :=
  fun l hl => Nat.lt_of_lt_of_le (hc l hl) hb

lemma eval_clause_congr_lt {bound : Nat} {σ₁ σ₂ : Nat → Bool}
    (hagree : ∀ v < bound, σ₁ v = σ₂ v) {c : CNF.Clause Nat} (hc : ClauseVarsLt bound c) :
    CNF.Clause.eval σ₁ c = CNF.Clause.eval σ₂ c := by
  have heq : CNF.Clause.eval σ₁ c = true ↔ CNF.Clause.eval σ₂ c = true := by
    rw [← CNF.Clause.sat_def, ← CNF.Clause.sat_def,
      CNF.Clause.sat_iff_exists_mem_eq, CNF.Clause.sat_iff_exists_mem_eq]
    constructor <;> rintro ⟨l, hl, hval⟩
    · exact ⟨l, hl, (hagree l.1 (hc l hl)).symm.trans hval⟩
    · exact ⟨l, hl, (hagree l.1 (hc l hl)).trans hval⟩
  cases h1 : CNF.Clause.eval σ₁ c <;> cases h2 : CNF.Clause.eval σ₂ c <;> simp_all

/-! ### Properties of `ksort`, `groupSorted`, and `computeFibres` -/

lemma nodup_map_fst_eq {α β : Type*} {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup)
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

private lemma groupSorted_flatten_snd {G α : Type*} [DecidableEq G] (l : List (G × α)) :
    ((groupSorted l).map Prod.snd).flatten = l.map Prod.snd := by
  induction l with
  | nil => simp [groupSorted]
  | cons hd tl ih =>
    rcases hd with ⟨g₀, a₀⟩
    simp only [groupSorted, List.map_cons]
    cases hgs : groupSorted tl with
    | nil =>
      rw [hgs] at ih
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at ih ⊢
      exact congrArg (List.cons a₀) ih
    | cons hd' tail =>
      rcases hd' with ⟨g', bs⟩
      rw [hgs] at ih
      by_cases hgg : g₀ = g'
      · simp only [hgg, ↓reduceIte, List.map_cons, List.flatten_cons, List.cons_append]
        simpa [List.map_cons, List.flatten_cons] using congrArg (List.cons a₀) ih
      · simp only [hgg, ↓reduceIte, List.map_cons, List.flatten_cons, List.singleton_append]
        simpa [List.map_cons, List.flatten_cons] using congrArg (List.cons a₀) ih

private lemma groupSorted_bucket_nodup {G α : Type*} [DecidableEq G] (l : List (G × α))
    (hnd : (l.map Prod.snd).Nodup) :
    ∀ g bucket, (g, bucket) ∈ groupSorted l → bucket.Nodup := by
  intro g bucket hmem
  have hflat_nd : (((groupSorted l).map Prod.snd).flatten).Nodup := by
    rw [groupSorted_flatten_snd]
    exact hnd
  have hb_mem : bucket ∈ (groupSorted l).map Prod.snd :=
    List.mem_map.mpr ⟨(g, bucket), hmem, rfl⟩
  exact (List.nodup_flatten.mp hflat_nd).1 bucket hb_mem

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

private lemma mergePairs_perm {α : Type*} (le : α → α → Bool) :
    ∀ runs : List (List α), (mergePairs le runs).flatten.Perm runs.flatten
  | [] => by simp [mergePairs]
  | [xs] => by simp [mergePairs]
  | xs :: ys :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (smergeFuel_perm le (xs.length + ys.length) xs ys).append (mergePairs_perm le rest)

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
    · exact smergeFuel_pairwise le htotal htrans (xs.length + ys.length) xs ys le_rfl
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

lemma computeFibres_complete {G : Type*} [DecidableEq G] (le : G → G → Bool)
    (htotal : ∀ a b : G, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : G, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b : G, le a b = true → le b a = true → a = b)
    (n m : Nat) (f : Nat → Nat → G) :
    (∀ i < n, ∀ j < m,
      ∃ bucket, (f i j, bucket) ∈ computeFibres le n m f ∧ (i, j) ∈ bucket) ∧
    (∀ g bucket i j, (g, bucket) ∈ computeFibres le n m f → (i, j) ∈ bucket →
      i < n ∧ j < m ∧ f i j = g) ∧
    ((computeFibres le n m f).map Prod.fst).Nodup ∧
    (∀ g bucket, (g, bucket) ∈ computeFibres le n m f → bucket.Nodup ∧ bucket ≠ []) := by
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
  have hpairs_snd_nd : (pairs.map Prod.snd).Nodup := by
    have hmap : pairs.map Prod.snd =
        (List.range n).flatMap fun i => (List.range m).map fun j => (i, j) := by
      simp [pairs, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · exact (List.nodup_range).map (fun j₁ j₂ h => (Prod.mk.inj h).2)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab p hp1 hp2
      simp only [List.getElem_range, List.mem_map, List.mem_range] at hp1 hp2
      rcases hp1 with ⟨j₁, _, rfl⟩
      rcases hp2 with ⟨j₂, _, heq⟩
      have := (Prod.mk.inj heq).1
      omega
  have hsorted_snd_nd : (sorted.map Prod.snd).Nodup :=
    (hperm.map Prod.snd).nodup_iff.mpr hpairs_snd_nd
  refine ⟨?_, ?_, groupSorted_unique_keys_of_chain le hanti sorted hpw, ?_⟩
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
  · intro g bucket hgb
    exact ⟨groupSorted_bucket_nodup sorted hsorted_snd_nd g bucket hgb,
      groupSorted_bucket_ne_nil sorted g bucket hgb⟩

end Units0.Proved
