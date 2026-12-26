module

public import Collision
public import Order.UnitGen.Statement
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Reduced words, balls, diffuseness, and non-solvability for universal Coxeter groups

This file develops the reduced-word combinatorics of `UniversalCoxeter ι = *_{i : ι} C₂`:

* `UnitGen.RedWord ι`: reduced lists over `ι` (`List.IsChain (· ≠ ·)`) with the explicit
  bijection `UnitGen.redWordEquiv : UniversalCoxeter ι ≃ RedWord ι`.
* `UnitGen.exists_mul_cancel`: exact prefix-suffix cancellation decomposition for products
  in `UniversalCoxeter ι`, yielding length bounds, parity conservation, zero-cancellation
  concatenation, and prefix preservation.
* `UnitGen.coxeterBall`: duplicate-free enumeration of the word ball `{w | wordLen w ≤ N}`.
* `UnitGen.evenSubgroup`: index-2 even-length subgroup of `UniversalCoxeter ι`, proved
  `Collision.Diffuse` via the non-palindromicity of nonempty even reduced words.
* `UnitGen.exists_conj_universalGen_of_pow_eq_one`: every nontrivial torsion element of
  `UniversalCoxeter ι` is conjugate to a generator `universalGen i`.
* `UnitGen.not_isSolvable_universalCoxeter_fin3`: `UniversalCoxeter (Fin 3)` surjects onto
  `alternatingGroup (Fin 5)` and is therefore non-solvable.
* `UnitGen.dihedralEquivUniversalCoxeter`: explicit group isomorphism
  `DihedralGroup 0 ≃* UniversalCoxeter (Fin 2)`.
-/

@[expose] public section

namespace UnitGen

open Finset

/-! ### Reduced words and bijection with `UniversalCoxeter ι` -/

/-- A reduced word over `ι`: a list with no adjacent equal entries. -/
abbrev RedWord (ι : Type*) := { l : List ι // l.IsChain (· ≠ ·) }

section RedWords

variable {ι : Type*}

/-- The empty reduced word. -/
def nilRed : RedWord ι := ⟨[], List.isChain_nil⟩

/-- A singleton reduced word `[i]`. -/
def singleRed (i : ι) : RedWord ι := ⟨[i], List.isChain_singleton i⟩

/-- Prepend a letter `i` to a reduced word, cancelling if it equals the head. -/
def consRed [DecidableEq ι] (i : ι) : RedWord ι → RedWord ι
  | ⟨[], _⟩ => singleRed i
  | ⟨j :: t, h⟩ =>
    if hij : i = j then
      ⟨t, (List.isChain_cons.mp h).2⟩
    else
      ⟨i :: j :: t, List.isChain_cons_cons.mpr ⟨hij, h⟩⟩

/-- `consRed i` is an involution on `RedWord ι`. -/
theorem consRed_involutive [DecidableEq ι] (i : ι) (w : RedWord ι) :
    consRed i (consRed i w) = w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    simp [consRed, singleRed]
  | cons j t =>
    by_cases hij : i = j
    · subst hij
      simp only [consRed, ↓reduceDIte]
      cases t with
      | nil => rfl
      | cons k t' =>
        have hik : i ≠ k := (List.isChain_cons_cons.mp hl).1
        simp [hik]
    · simp [consRed, hij]

/-- Evaluate a reduced word as an element of `UniversalCoxeter ι`. -/
def evalRed (w : RedWord ι) : UniversalCoxeter ι :=
  (w.1.map universalGen).prod

@[simp]
theorem evalRed_nil : evalRed (nilRed (ι := ι)) = 1 := rfl

@[simp]
theorem evalRed_single (i : ι) : evalRed (singleRed i) = universalGen i := by
  simp [evalRed, singleRed]

/-- Evaluating `consRed i w` multiplies `evalRed w` on the left by `universalGen i`. -/
theorem evalRed_consRed [DecidableEq ι] (i : ι) (w : RedWord ι) :
    evalRed (consRed i w) = universalGen i * evalRed w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [consRed, evalRed, singleRed]
  | cons j t =>
    by_cases hij : i = j
    · subst hij
      simp only [consRed, ↓reduceDIte, evalRed, List.map_cons, List.prod_cons, ← mul_assoc]
      have hsq : universalGen i * universalGen i = 1 := by
        simpa [sq] using universalGen_sq i
      rw [hsq, one_mul]
    · simp [consRed, hij, evalRed]

/-- Involution permutation on `RedWord ι` given by `consRed i`. -/
def consRedPerm [DecidableEq ι] (i : ι) : Equiv.Perm (RedWord ι) where
  toFun := consRed i
  invFun := consRed i
  left_inv := consRed_involutive i
  right_inv := consRed_involutive i

/-- Left action of `Multiplicative (ZMod 2)` on `RedWord ι` via `consRed i`. -/
def zmod2Perm [DecidableEq ι] (i : ι) :
    Multiplicative (ZMod 2) →* Equiv.Perm (RedWord ι) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else consRedPerm i
  map_one' := by simp
  map_mul' a b := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases hz (Multiplicative.toAdd a) with ha | ha <;>
      rcases hz (Multiplicative.toAdd b) with hb | hb
    · ext w; simp [ha, hb, toAdd_mul]
    · ext w; simp [ha, hb, toAdd_mul, h10]
    · ext w; simp [ha, hb, toAdd_mul, h10]
    · refine Equiv.ext fun w ↦ ?_
      simp only [ha, hb, toAdd_mul, h11, h10, ↓reduceIte, Equiv.Perm.coe_one, id_eq,
        Equiv.Perm.coe_mul, Function.comp_apply]
      exact (consRed_involutive i w).symm

/-- Left action of `UniversalCoxeter ι` on `RedWord ι`. -/
def coxeterAction [DecidableEq ι] :
    UniversalCoxeter ι →* Equiv.Perm (RedWord ι) :=
  Monoid.CoprodI.lift (zmod2Perm (ι := ι))

theorem coxeterAction_gen [DecidableEq ι] (i : ι) (w : RedWord ι) :
    coxeterAction (universalGen i) w = consRed i w := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [coxeterAction, universalGen, zmod2Perm, h10, consRedPerm]

theorem coxeterAction_evalRed [DecidableEq ι] (w : RedWord ι) :
    coxeterAction (evalRed w) nilRed = w := by
  rcases w with ⟨l, hl⟩
  induction l with
  | nil =>
    change coxeterAction 1 nilRed = nilRed
    simp
  | cons i t ih =>
    have ht : t.IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
    have hcons : consRed i ⟨t, ht⟩ = ⟨i :: t, hl⟩ := by
      cases t with
      | nil => rfl
      | cons j t' =>
        have hij : i ≠ j := (List.isChain_cons_cons.mp hl).1
        simp [consRed, hij]
    calc coxeterAction (evalRed ⟨i :: t, hl⟩) nilRed
        = coxeterAction (universalGen i * evalRed ⟨t, ht⟩) nilRed := by
            simp [evalRed]
      _ = coxeterAction (universalGen i) (coxeterAction (evalRed ⟨t, ht⟩) nilRed) := by
            rw [map_mul]; rfl
      _ = consRed i ⟨t, ht⟩ := by rw [ih ht, coxeterAction_gen]
      _ = ⟨i :: t, hl⟩ := hcons

theorem evalRed_coxeterAction [DecidableEq ι] (x : UniversalCoxeter ι) :
    evalRed (coxeterAction x nilRed) = x := by
  have hstep : ∀ (a : UniversalCoxeter ι) (w : RedWord ι),
      evalRed (coxeterAction a w) = a * evalRed w := by
    intro a
    induction a using Monoid.CoprodI.induction_on with
    | one => intro w; simp
    | of i g =>
      intro w
      have hz : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      rcases hz (Multiplicative.toAdd g) with h0 | h1
      · have hg : g = 1 := Multiplicative.toAdd.injective h0
        subst hg
        simp
      · have hg : g = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
        subst hg
        change evalRed (coxeterAction (universalGen i) w) = universalGen i * evalRed w
        rw [coxeterAction_gen, evalRed_consRed]
    | mul a b iha ihb =>
      intro w
      rw [map_mul]
      change evalRed (coxeterAction a (coxeterAction b w)) = a * b * evalRed w
      rw [iha, ihb, mul_assoc]
  simpa using hstep x nilRed

/-- Canonical bijection between `UniversalCoxeter ι` and reduced words `RedWord ι`. -/
def redWordEquiv [DecidableEq ι] : UniversalCoxeter ι ≃ RedWord ι where
  toFun x := coxeterAction x nilRed
  invFun := evalRed
  left_inv := evalRed_coxeterAction
  right_inv := coxeterAction_evalRed

/-- Underlying reduced list of an element `w : UniversalCoxeter ι`. -/
def wordList [DecidableEq ι] (w : UniversalCoxeter ι) : List ι :=
  (redWordEquiv w).1

/-- Reduced word length of `w : UniversalCoxeter ι`. -/
def wordLen [DecidableEq ι] (w : UniversalCoxeter ι) : ℕ :=
  (wordList w).length

/-- Whether the reduced word of `w` starts with letter `i`. -/
def startsWith [DecidableEq ι] (i : ι) (w : UniversalCoxeter ι) : Bool :=
  (wordList w).head? == some i

section DecidableWord

variable [DecidableEq ι]

theorem wordList_isChain (w : UniversalCoxeter ι) : (wordList w).IsChain (· ≠ ·) :=
  (redWordEquiv w).2

theorem wordList_injective : Function.Injective (wordList (ι := ι)) :=
  Subtype.val_injective.comp redWordEquiv.injective

@[simp]
theorem wordList_one : wordList (1 : UniversalCoxeter ι) = [] := by
  simp [wordList, redWordEquiv, nilRed]

@[simp]
theorem wordLen_one : wordLen (1 : UniversalCoxeter ι) = 0 := by
  simp [wordLen]

theorem eq_one_of_wordLen_eq_zero {w : UniversalCoxeter ι} (h : wordLen w = 0) : w = 1 :=
  wordList_injective (by rw [wordList_one]; exact List.eq_nil_of_length_eq_zero h)

@[simp]
theorem wordList_gen (i : ι) : wordList (universalGen i) = [i] := by
  change (coxeterAction (universalGen i) nilRed).1 = [i]
  rw [coxeterAction_gen]
  rfl

@[simp]
theorem wordLen_gen (i : ι) : wordLen (universalGen i) = 1 := by
  simp [wordLen]

theorem evalRed_redWordEquiv (w : UniversalCoxeter ι) :
    evalRed (redWordEquiv w) = w :=
  redWordEquiv.symm_apply_apply w

theorem redWordEquiv_gen_mul (i : ι) (w : UniversalCoxeter ι) :
    redWordEquiv (universalGen i * w) = consRed i (redWordEquiv w) := by
  change coxeterAction (universalGen i * w) nilRed = consRed i (coxeterAction w nilRed)
  rw [map_mul]
  exact coxeterAction_gen i _

theorem wordList_gen_mul_of_head {i : ι} {w : UniversalCoxeter ι} {t : List ι}
    (hw : wordList w = i :: t) : wordList (universalGen i * w) = t := by
  unfold wordList at hw ⊢
  rw [redWordEquiv_gen_mul]
  rcases h : redWordEquiv w with ⟨l, hl⟩
  rw [h] at hw
  dsimp at hw
  subst hw
  simp [consRed]

theorem wordList_gen_mul_of_head_ne {i : ι} {w : UniversalCoxeter ι}
    (hhead : (wordList w).head? ≠ some i) :
    wordList (universalGen i * w) = i :: wordList w := by
  unfold wordList at hhead ⊢
  rw [redWordEquiv_gen_mul]
  rcases h : redWordEquiv w with ⟨l, hl⟩
  rw [h] at hhead
  cases l with
  | nil => simp [consRed, singleRed]
  | cons j t =>
    have hij : i ≠ j := fun heq ↦ by subst heq; simp at hhead
    simp [consRed, hij]

/-- Reversing a reduced word yields the inverse in `UniversalCoxeter ι`. -/
theorem wordList_inv (w : UniversalCoxeter ι) : wordList w⁻¹ = (wordList w).reverse := by
  have hrev_chain : (wordList w).reverse.IsChain (· ≠ ·) := by
    rw [List.isChain_reverse]
    exact (wordList_isChain w).imp fun _ _ h ↦ h.symm
  have hmul : evalRed ⟨(wordList w).reverse, hrev_chain⟩ * w = 1 := by
    have haux : ∀ (l : List ι) (hl : l.IsChain (· ≠ ·)) (hr : l.reverse.IsChain (· ≠ ·)),
        evalRed ⟨l.reverse, hr⟩ * evalRed ⟨l, hl⟩ = 1 := by
      intro l
      induction l with
      | nil => intro _ _; simp [evalRed]
      | cons i t ih =>
        intro hl hr
        have ht : t.IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
        have htrev : t.reverse.IsChain (· ≠ ·) := by
          rw [List.isChain_reverse]
          exact ht.imp fun _ _ h ↦ h.symm
        have hsq : universalGen i * universalGen i = 1 := by
          simpa [sq] using universalGen_sq i
        simp only [evalRed, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        calc (t.reverse.map universalGen).prod * universalGen i *
              (universalGen i * (t.map universalGen).prod)
            = (t.reverse.map universalGen).prod *
              ((universalGen i * universalGen i) * (t.map universalGen).prod) := by group
          _ = (t.reverse.map universalGen).prod * (t.map universalGen).prod := by
              rw [hsq, one_mul]
          _ = 1 := ih ht htrev
    have heq := haux (wordList w) (wordList_isChain w) hrev_chain
    rwa [show evalRed ⟨wordList w, wordList_isChain w⟩ = w from evalRed_redWordEquiv w] at heq
  have hinv : w⁻¹ = evalRed ⟨(wordList w).reverse, hrev_chain⟩ :=
    inv_eq_of_mul_eq_one_left hmul
  rw [hinv]
  exact congrArg Subtype.val (redWordEquiv.apply_symm_apply _)

@[simp]
theorem wordLen_inv (w : UniversalCoxeter ι) : wordLen w⁻¹ = wordLen w := by
  simp [wordLen, wordList_inv]

/-- Right multiplication by `universalGen i` removes trailing `i` or appends `i`. -/
theorem wordList_mul_gen_of_last {i : ι} {w : UniversalCoxeter ι} {p : List ι}
    (hw : wordList w = p ++ [i]) : wordList (w * universalGen i) = p := by
  have hinv : (w * universalGen i)⁻¹ = universalGen i * w⁻¹ := by
    rw [mul_inv_rev]
    have hsq : (universalGen i)⁻¹ = universalGen i :=
      inv_eq_of_mul_eq_one_left (by simpa [sq] using universalGen_sq i)
    rw [hsq]
  have hw' : wordList w⁻¹ = i :: p.reverse := by
    rw [wordList_inv, hw, List.reverse_append]
    rfl
  have h1 := wordList_gen_mul_of_head hw'
  rw [← hinv, wordList_inv] at h1
  simpa using congrArg List.reverse h1

theorem wordList_mul_gen_of_last_ne {i : ι} {w : UniversalCoxeter ι}
    (hlast : (wordList w).getLast? ≠ some i) :
    wordList (w * universalGen i) = wordList w ++ [i] := by
  have hinv : (w * universalGen i)⁻¹ = universalGen i * w⁻¹ := by
    rw [mul_inv_rev]
    have hsq : (universalGen i)⁻¹ = universalGen i :=
      inv_eq_of_mul_eq_one_left (by simpa [sq] using universalGen_sq i)
    rw [hsq]
  have hhead : (wordList w⁻¹).head? ≠ some i := by
    rw [wordList_inv, List.head?_reverse]
    exact hlast
  have h1 := wordList_gen_mul_of_head_ne hhead
  rw [← hinv, wordList_inv, wordList_inv] at h1
  have h2 := congrArg List.reverse h1
  simpa [List.reverse_cons] using h2

/-! ### Exact cancellation decomposition and consequences -/

/-- Exact cancellation decomposition for multiplication in `UniversalCoxeter ι`:
`wordList u = p ++ c.reverse`, `wordList v = c ++ q`, and `wordList (u * v) = p ++ q`. -/
theorem exists_mul_cancel (u v : UniversalCoxeter ι) :
    ∃ p c q : List ι,
      wordList u = p ++ c.reverse ∧
      wordList v = c ++ q ∧
      wordList (u * v) = p ++ q := by
  suffices ∀ n (u v : UniversalCoxeter ι), wordLen u = n →
      ∃ p c q : List ι,
        wordList u = p ++ c.reverse ∧ wordList v = c ++ q ∧ wordList (u * v) = p ++ q from
    this (wordLen u) u v rfl
  intro n
  induction n with
  | zero =>
    intro u v hu
    obtain rfl : u = 1 := eq_one_of_wordLen_eq_zero hu
    exact ⟨[], [], wordList v, by simp, by simp, by simp⟩
  | succ n ih =>
    intro u v hu
    have hne : wordList u ≠ [] := fun h0 ↦ by simp [wordLen, h0] at hu
    let u₀ := (wordList u).dropLast
    let i := (wordList u).getLast hne
    have hu_eq : wordList u = u₀ ++ [i] := (List.dropLast_append_getLast hne).symm
    have hu₀_chain : u₀.IsChain (· ≠ ·) := by
      have h := wordList_isChain u
      rw [hu_eq] at h
      exact (List.isChain_append.mp h).1
    let u' : UniversalCoxeter ι := evalRed ⟨u₀, hu₀_chain⟩
    have hu'_list : wordList u' = u₀ := congrArg Subtype.val (redWordEquiv.apply_symm_apply _)
    have hu_mul : u = u' * universalGen i := by
      apply wordList_injective
      have hlast : (wordList u').getLast? ≠ some i := by
        rw [hu'_list]
        have h := wordList_isChain u
        rw [hu_eq] at h
        intro hsome
        have hrel := (List.isChain_append.mp h).2.2
        rcases List.getLast?_eq_some_iff.mp hsome with ⟨t, ht⟩
        have := hrel i (by rw [ht]; exact List.getLast?_concat) i (by simp)
        exact this rfl
      rw [wordList_mul_gen_of_last_ne hlast, hu'_list, hu_eq]
    have hu'_len : wordLen u' = n := by
      have := congrArg List.length hu_eq
      simp [wordLen, hu'_list] at hu this ⊢
      omega
    cases hv : wordList v with
    | nil =>
      obtain rfl : v = 1 := wordList_injective (by rw [hv, wordList_one])
      exact ⟨wordList u, [], [], by simp, by simp, by simp⟩
    | cons j t =>
      by_cases hij : i = j
      · subst hij
        obtain ⟨p, c, q, hp, hc, hpq⟩ := ih u' (universalGen i * v) hu'_len
        have hv' : wordList (universalGen i * v) = t := wordList_gen_mul_of_head hv
        rw [hv'] at hc
        refine ⟨p, i :: c, q, ?_, ?_, ?_⟩
        · rw [hu_eq, ← hu'_list, hp, List.reverse_cons, List.append_assoc]
        · rw [hc]; rfl
        · rw [hu_mul, mul_assoc, hpq]
      · have hchain : (wordList u ++ wordList v).IsChain (· ≠ ·) := by
          refine List.isChain_append.mpr ⟨wordList_isChain u, wordList_isChain v, ?_⟩
          intro x hx y hy
          rw [hu_eq, List.getLast?_concat] at hx
          rw [hv] at hy
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
          subst hx; subst hy
          exact hij
        have heval : evalRed ⟨wordList u ++ wordList v, hchain⟩ = u * v := by
          simp only [evalRed, List.map_append, List.prod_append]
          exact congrArg₂ (· * ·) (evalRed_redWordEquiv u) (evalRed_redWordEquiv v)
        refine ⟨wordList u, [], wordList v, by simp, by simp [hv], ?_⟩
        rw [← heval]
        exact congrArg Subtype.val (redWordEquiv.apply_symm_apply _)

/-- Length triangle inequality in `UniversalCoxeter ι`. -/
theorem wordLen_mul_le (u v : UniversalCoxeter ι) :
    wordLen (u * v) ≤ wordLen u + wordLen v := by
  obtain ⟨p, c, q, hu, hv, huv⟩ := exists_mul_cancel u v
  simp only [wordLen, hu, hv, huv, List.length_append, List.length_reverse]
  omega

/-- Length parity conservation in `UniversalCoxeter ι`. -/
theorem wordLen_mul_parity (u v : UniversalCoxeter ι) :
    wordLen (u * v) % 2 = (wordLen u + wordLen v) % 2 := by
  obtain ⟨p, c, q, hu, hv, huv⟩ := exists_mul_cancel u v
  simp only [wordLen, hu, hv, huv, List.length_append, List.length_reverse]
  omega

/-- Exact zero-cancellation criterion: if lengths add, reduced lists concatenate directly. -/
theorem wordList_mul_of_wordLen_add {u v : UniversalCoxeter ι}
    (h : wordLen (u * v) = wordLen u + wordLen v) :
    wordList (u * v) = wordList u ++ wordList v := by
  obtain ⟨p, c, q, hu, hv, huv⟩ := exists_mul_cancel u v
  simp only [wordLen, hu, hv, huv, List.length_append, List.length_reverse] at h
  have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hc0
  simpa [hu, hv] using huv

/-- Reverse triangle inequality for word length. -/
theorem wordLen_sub_le_mul (u v : UniversalCoxeter ι) :
    wordLen u - wordLen v ≤ wordLen (u * v) := by
  obtain ⟨p, c, q, hu, hv, huv⟩ := exists_mul_cancel u v
  simp only [wordLen, hu, hv, huv, List.length_append, List.length_reverse]
  omega

/-- Multiplying on the right by a strictly shorter word preserves the leading letter. -/
theorem head?_mul_of_wordLen_lt {u v : UniversalCoxeter ι} (h : wordLen v < wordLen u) :
    (wordList (u * v)).head? = (wordList u).head? := by
  obtain ⟨p, c, q, hu, hv, huv⟩ := exists_mul_cancel u v
  simp only [wordLen, hu, hv, List.length_append, List.length_reverse] at h
  have hp_ne : p ≠ [] := fun h0 ↦ by simp [h0] at h
  rw [huv, hu, List.head?_append_of_ne_nil _ hp_ne, List.head?_append_of_ne_nil _ hp_ne]

/-- Right multiplication by `universalGen i` preserves `startsWith k` for every `k ≠ i`. -/
theorem startsWith_mul_gen_of_ne {i k : ι} (hki : k ≠ i) (w : UniversalCoxeter ι) :
    startsWith k (w * universalGen i) = startsWith k w := by
  unfold startsWith
  by_cases hgt : 1 < wordLen w
  · rw [head?_mul_of_wordLen_lt (by simpa [wordLen_gen] using hgt)]
  · cases hw : wordList w with
    | nil =>
      obtain rfl : w = 1 := wordList_injective (by rw [hw, wordList_one])
      simp [one_mul, wordList_gen, hki.symm]
    | cons j t =>
      have ht : t = [] := by
        have : (j :: t).length ≤ 1 := by simpa [wordLen, hw] using Nat.le_of_not_lt hgt
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      subst ht
      have hlast : (wordList w).getLast? = some j := by simp [hw]
      by_cases hji : j = i
      · subst hji
        have hmul : wordList (w * universalGen j) = [] :=
          wordList_mul_gen_of_last (p := []) (by simpa using hw)
        simp [hmul, hki.symm]
      · have hne : (wordList w).getLast? ≠ some i := by simp [hlast, hji]
        rw [wordList_mul_gen_of_last_ne hne, hw]
        simp

/-- Right multiplication by `universalGen i` preserves `startsWith i w ∨ w = 1`. -/
theorem startsWith_or_one_mul_gen (i : ι) (w : UniversalCoxeter ι) :
    (startsWith i (w * universalGen i) || decide (w * universalGen i = 1)) =
      (startsWith i w || decide (w = 1)) := by
  by_cases hw1 : w = 1
  · subst hw1
    have hne : universalGen i ≠ 1 := fun h ↦ by
      have := congrArg wordLen h; simp at this
    simp [startsWith, hne]
  · by_cases hwi : w = universalGen i
    · subst hwi
      have hsq : universalGen i * universalGen i = 1 := by
        simpa [sq] using universalGen_sq i
      simp [startsWith, hsq]
    · have hgt : 1 < wordLen w ∨ (wordLen w = 1 ∧ startsWith i w = false) := by
        cases hlist : wordList w with
        | nil => exact (hw1 (wordList_injective (by rw [hlist, wordList_one]))).elim
        | cons j t =>
          cases t with
          | nil =>
            have hji : j ≠ i := fun heq ↦ by
              subst heq
              exact hwi (wordList_injective (by rw [hlist, wordList_gen]))
            right
            exact ⟨by simp [wordLen, hlist], by simp [startsWith, hlist, hji]⟩
          | cons k t' =>
            left
            simp [wordLen, hlist]
      rcases hgt with hgt | ⟨hlen1, hnoti⟩
      · have hmul1 : w * universalGen i ≠ 1 := fun h ↦ by
          have := wordLen_sub_le_mul w (universalGen i)
          rw [h, wordLen_one, wordLen_gen] at this
          omega
        simp only [hw1, hmul1, decide_false, Bool.or_false, startsWith]
        rw [head?_mul_of_wordLen_lt (by simpa [wordLen_gen] using hgt)]
      · have hmul1 : w * universalGen i ≠ 1 := fun h ↦ by
          have : w = universalGen i := by
            calc w = w * universalGen i * universalGen i := by
                  rw [mul_assoc, show universalGen i * universalGen i = 1 by
                    simpa [sq] using universalGen_sq i, mul_one]
              _ = universalGen i := by rw [h, one_mul]
          exact hwi this
        cases hlist : wordList w with
        | nil => exact (hw1 (wordList_injective (by rw [hlist, wordList_one]))).elim
        | cons j t =>
          have ht : t = [] := List.eq_nil_of_length_eq_zero
            (by rw [wordLen, hlist, List.length_cons] at hlen1; omega)
          subst ht
          have hji : j ≠ i := fun heq ↦ by subst heq; simp [startsWith, hlist] at hnoti
          have hlast : (wordList w).getLast? ≠ some i := by simp [hlist, hji]
          have hmul : wordList (w * universalGen i) = [j, i] := by
            rw [wordList_mul_gen_of_last_ne hlast, hlist]; rfl
          simp [hw1, hmul1, startsWith, hmul, hlist]

/-! ### Finite word balls in `UniversalCoxeter ι` -/

/-- Duplicate-free list of reduced words of exact length `k`. -/
noncomputable def wordsOfLen [Fintype ι] : ℕ → List (RedWord ι)
  | 0 => [nilRed]
  | k + 1 =>
    (wordsOfLen k).flatMap fun w ↦
      ((Finset.univ : Finset ι).toList.filter fun i ↦ w.1.head? ≠ some i).map fun i ↦
        consRed i w

theorem mem_wordsOfLen_iff [Fintype ι] (k : ℕ) (w : RedWord ι) :
    w ∈ wordsOfLen k ↔ w.1.length = k := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro h; exact Subtype.ext (List.eq_nil_of_length_eq_zero h)
  | succ k ih =>
    simp only [wordsOfLen, List.mem_flatMap, List.mem_map, List.mem_filter,
      Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨w', hw', i, hne, rfl⟩
      have hlen : w'.1.length = k := (ih w').mp hw'
      rcases w' with ⟨l, hl⟩
      cases l with
      | nil => simp [consRed, singleRed] at hlen ⊢; omega
      | cons j t =>
        have hij : i ≠ j := fun heq ↦ by subst heq; simp at hne
        simp [consRed, hij] at hlen ⊢; omega
    · intro hlen
      rcases w with ⟨l, hl⟩
      cases l with
      | nil => simp at hlen
      | cons i t =>
        have ht : t.IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
        have hne : t.head? ≠ some i := by
          cases t with
          | nil => simp
          | cons j t' =>
            have hij : i ≠ j := (List.isChain_cons_cons.mp hl).1
            simp [hij.symm]
        refine ⟨⟨t, ht⟩, (ih ⟨t, ht⟩).mpr (by simpa using hlen), i, hne, ?_⟩
        cases t with
        | nil => rfl
        | cons j t' =>
          have hij : i ≠ j := (List.isChain_cons_cons.mp hl).1
          simp [consRed, hij]

theorem wordsOfLen_nodup [Fintype ι] (k : ℕ) : (wordsOfLen (ι := ι) k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    rw [wordsOfLen, List.nodup_flatMap]
    refine ⟨fun w _ ↦ ?_, ?_⟩
    · refine ((Finset.nodup_toList _).filter _).map_on fun a ha b hb hab ↦ ?_
      simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
        decide_eq_true_eq] at ha hb
      have hval := congrArg Subtype.val hab
      rcases w with ⟨l, hl⟩
      cases l with
      | nil =>
        simp only [consRed, singleRed, List.cons.injEq, and_true] at hval
        exact hval
      | cons j t =>
        have haj : a ≠ j := fun h ↦ by subst h; simp at ha
        have hbj : b ≠ j := fun h ↦ by subst h; simp at hb
        simp only [consRed, haj, hbj, ↓reduceDIte, List.cons.injEq, and_true] at hval
        exact hval
    · refine ih.imp_of_mem fun {w₁ w₂} _ _ hne x hx₁ hx₂ ↦ ?_
      simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq] at hx₁ hx₂
      rcases hx₁ with ⟨i₁, hi₁, rfl⟩
      rcases hx₂ with ⟨i₂, hi₂, heq⟩
      have hval := congrArg Subtype.val heq
      have h1 : (consRed i₁ w₁).1 = i₁ :: w₁.1 := by
        rcases w₁ with ⟨l, hl⟩
        cases l with
        | nil => rfl
        | cons j t =>
          have hij : i₁ ≠ j := fun h ↦ by subst h; simp at hi₁
          simp [consRed, hij]
      have h2 : (consRed i₂ w₂).1 = i₂ :: w₂.1 := by
        rcases w₂ with ⟨l, hl⟩
        cases l with
        | nil => rfl
        | cons j t =>
          have hij : i₂ ≠ j := fun h ↦ by subst h; simp at hi₂
          simp [consRed, hij]
      rw [h1, h2] at hval
      exact hne (Subtype.ext (List.cons.inj hval).2.symm)

/-- Duplicate-free list of all elements of `UniversalCoxeter ι` of word length at most `N`. -/
noncomputable def coxeterBall (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    List (UniversalCoxeter ι) :=
  ((List.range (N + 1)).flatMap (wordsOfLen (ι := ι))).map evalRed

theorem mem_coxeterBall_iff [Fintype ι] (N : ℕ) (w : UniversalCoxeter ι) :
    w ∈ coxeterBall ι N ↔ wordLen w ≤ N := by
  simp only [coxeterBall, List.mem_map, List.mem_flatMap, List.mem_range, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨rw_w, ⟨k, hk, hlen⟩, rfl⟩
    have : wordList (evalRed rw_w) = rw_w.1 :=
      congrArg Subtype.val (redWordEquiv.apply_symm_apply rw_w)
    rw [wordLen, this, hlen]
    omega
  · intro hle
    refine ⟨redWordEquiv w, ⟨wordLen w, by omega, rfl⟩, evalRed_redWordEquiv w⟩

theorem coxeterBall_nodup [Fintype ι] (N : ℕ) : (coxeterBall ι N).Nodup := by
  refine List.Nodup.map (fun _ _ h ↦ redWordEquiv.symm.injective h) ?_
  rw [List.nodup_flatMap]
  refine ⟨fun k _ ↦ wordsOfLen_nodup (ι := ι) k, ?_⟩
  refine (List.nodup_range).imp_of_mem fun {k₁ k₂} _ _ hne w hw₁ hw₂ ↦ ?_
  rw [mem_wordsOfLen_iff] at hw₁ hw₂
  exact hne (hw₁.symm.trans hw₂)

end DecidableWord

/-! ### Even-length subgroup: index 2 and diffuseness -/

/-- Parity homomorphism `UniversalCoxeter ι →* Multiplicative (ZMod 2)` sending every
canonical involution generator to `ofAdd 1`. -/
def parityHom (ι : Type*) : UniversalCoxeter ι →* Multiplicative (ZMod 2) :=
  Monoid.CoprodI.lift fun _ ↦ MonoidHom.id (Multiplicative (ZMod 2))

@[simp]
theorem parityHom_gen (i : ι) :
    parityHom ι (universalGen i) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [parityHom, universalGen]

/-- The index-2 subgroup of even-length elements in `UniversalCoxeter ι`. -/
def evenSubgroup (ι : Type*) : Subgroup (UniversalCoxeter ι) :=
  (parityHom ι).ker

theorem mem_evenSubgroup_iff [DecidableEq ι] (w : UniversalCoxeter ι) :
    w ∈ evenSubgroup ι ↔ wordLen w % 2 = 0 := by
  have hpar : ∀ x : UniversalCoxeter ι,
      Multiplicative.toAdd (parityHom ι x) = (wordLen x : ZMod 2) := by
    intro x
    have haux : ∀ (l : List ι) (hl : l.IsChain (· ≠ ·)),
        Multiplicative.toAdd (parityHom ι (evalRed ⟨l, hl⟩)) = (l.length : ZMod 2) := by
      intro l
      induction l with
      | nil => intro _; simp [evalRed]
      | cons i t ih =>
        intro hl
        have ht : t.IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
        simp only [evalRed, List.map_cons, List.prod_cons, map_mul, parityHom_gen, toAdd_mul,
          toAdd_ofAdd, List.length_cons, Nat.cast_add, Nat.cast_one]
        change (1 : ZMod 2) + Multiplicative.toAdd (parityHom ι (evalRed ⟨t, ht⟩)) = _
        rw [ih ht, add_comm]
    simpa [wordLen, wordList, evalRed_redWordEquiv] using
      haux (wordList x) (wordList_isChain x)
  change parityHom ι w = 1 ↔ wordLen w % 2 = 0
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, hpar, ZMod.natCast_eq_zero_iff]
  omega

/-- Whenever `ι` is nonempty, `evenSubgroup ι` has index `2` in `UniversalCoxeter ι`. -/
theorem evenSubgroup_index [Nonempty ι] : (evenSubgroup ι).index = 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsurj : Function.Surjective (parityHom ι) := by
    intro y
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz (Multiplicative.toAdd y) with h0 | h1
    · exact ⟨1, Multiplicative.toAdd.injective (by simpa using h0.symm)⟩
    · exact ⟨universalGen i₀, Multiplicative.toAdd.injective (by simp [h1])⟩
  have heq : UniversalCoxeter ι ⧸ (parityHom ι).ker ≃* Multiplicative (ZMod 2) :=
    QuotientGroup.quotientKerEquivOfSurjective (parityHom ι) hsurj
  have hcard : Nat.card (UniversalCoxeter ι ⧸ (parityHom ι).ker) = Nat.card (ZMod 2) :=
    Nat.card_congr (heq.toEquiv.trans Multiplicative.toAdd)
  simpa [evenSubgroup, Subgroup.index, Nat.card_zmod] using hcard

/-- Every nonempty reduced word of even length fails to be a palindrome, so any element of
maximum word length in a finite subset of `evenSubgroup ι` is extremal; hence `evenSubgroup ι`
is diffuse. -/
theorem diffuse_evenSubgroup : Collision.Diffuse (evenSubgroup ι) := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun x : evenSubgroup ι ↦ wordLen x.1) hA
  refine ⟨a, (Collision.isExtremal_iff).mpr ⟨ha, fun g hg1 hg2 ↦ ?_⟩⟩
  by_contra hne
  have hne' : g.1 ≠ 1 := fun h ↦ hne (Subtype.ext h)
  have heven : wordLen g.1 % 2 = 0 := (mem_evenSubgroup_iff g.1).mp g.2
  have hpos : 0 < wordLen g.1 := by
    by_contra h0
    exact hne' (eq_one_of_wordLen_eq_zero (by omega))
  set k := wordLen g.1 / 2
  have h2k : wordLen g.1 = 2 * k := by omega
  have hg_len : (wordList g.1).length = 2 * k := h2k
  have hk_pos : 0 < k := by omega
  -- Cancellation in `g * a`
  obtain ⟨p₁, c₁, q₁, hg₁, ha₁, hga₁⟩ := exists_mul_cancel g.1 a.1
  have hle1 : wordLen (g.1 * a.1) ≤ wordLen a.1 := hmax (g * a) hg1
  have hc1_ge : k ≤ c₁.length := by
    simp only [wordLen, hg₁, ha₁, hga₁, List.length_append, List.length_reverse] at hle1 h2k
    omega
  have hp1_len : p₁.length + c₁.length = 2 * k := by
    have := congrArg List.length hg₁
    simp only [hg_len, List.length_append, List.length_reverse] at this
    omega
  -- Cancellation in `g⁻¹ * a`
  obtain ⟨p₂, c₂, q₂, hg₂, ha₂, hga₂⟩ := exists_mul_cancel g.1⁻¹ a.1
  have hle2 : wordLen (g.1⁻¹ * a.1) ≤ wordLen a.1 := hmax (g⁻¹ * a) hg2
  have hinv_len : (wordList g.1⁻¹).length = 2 * k := by
    rw [wordList_inv, List.length_reverse, hg_len]
  have hc2_ge : k ≤ c₂.length := by
    have hinv_wlen : wordLen g.1⁻¹ = 2 * k := hinv_len
    simp only [wordLen, hg₂, ha₂, hga₂, List.length_append, List.length_reverse] at hle2 hinv_wlen
    omega
  have hp2_len : p₂.length + c₂.length = 2 * k := by
    have := congrArg List.length hg₂
    simp only [hinv_len, List.length_append, List.length_reverse] at this
    omega
  -- Compare index `k - 1` of `wordList a.1` from both decompositions.
  have ha_len : k - 1 < (wordList a.1).length := by
    rw [ha₁, List.length_append]; omega
  have hidx1 : (wordList a.1)[k - 1] = (wordList g.1)[k]'(by omega) := by
    have h1 : (wordList a.1)[k - 1] = c₁[k - 1]'(by omega) := by
      simp [ha₁, List.getElem_append_left (by omega : k - 1 < c₁.length)]
    have h2 : (wordList g.1)[k]'(by omega) =
        c₁.reverse[k - p₁.length]'(by rw [List.length_reverse]; omega) := by
      simp only [hg₁]
      rw [List.getElem_append_right (by omega)]
    rw [h1, h2, List.getElem_reverse]
    congr 1
    omega
  have hidx2 : (wordList a.1)[k - 1] = (wordList g.1)[k - 1]'(by omega) := by
    have h1 : (wordList a.1)[k - 1] = c₂[k - 1]'(by omega) := by
      simp [ha₂, List.getElem_append_left (by omega : k - 1 < c₂.length)]
    have h2 : (wordList g.1⁻¹)[k]'(by omega) =
        c₂.reverse[k - p₂.length]'(by rw [List.length_reverse]; omega) := by
      simp only [hg₂]
      rw [List.getElem_append_right (by omega)]
    have h3 : (wordList g.1⁻¹)[k]'(by omega) = (wordList g.1)[k - 1]'(by omega) := by
      simp only [wordList_inv, List.getElem_reverse]
      congr 1
      omega
    rw [h1, ← h3, h2, List.getElem_reverse]
    congr 1
    omega
  have hchain := List.isChain_iff_getElem.mp (wordList_isChain g.1) (k - 1) (by omega)
  have heq : (wordList g.1)[k - 1]'(by omega) = (wordList g.1)[k]'(by omega) :=
    hidx2.symm.trans hidx1
  exact hchain (by convert heq using 2; omega)

/-! ### Torsion elements in `UniversalCoxeter ι` -/

/-- If `wordList w` has distinct first and last letters, then `wordLen (w ^ m) = m * wordLen w`. -/
private theorem wordLen_pow_of_cyclically_reduced [DecidableEq ι] {w : UniversalCoxeter ι}
    (hhead_ne_last : (wordList w).head? ≠ (wordList w).getLast?) (m : ℕ) :
    wordLen (w ^ m) = m * wordLen w ∧
      (m ≠ 0 → (wordList (w ^ m)).getLast? = (wordList w).getLast?) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [pow_succ]
      have hlast_m : (wordList (w ^ m)).getLast? = (wordList w).getLast? := ih.2 hm0
      have hchain : (wordList (w ^ m) ++ wordList w).IsChain (· ≠ ·) := by
        refine List.isChain_append.mpr ⟨wordList_isChain _, wordList_isChain _, ?_⟩
        intro x hx y hy
        rw [hlast_m] at hx
        intro hxy
        subst hxy
        exact hhead_ne_last (by rw [Option.mem_def] at hx hy; rw [hy, hx])
      have heval : evalRed ⟨wordList (w ^ m) ++ wordList w, hchain⟩ = w ^ m * w := by
        simp only [evalRed, List.map_append, List.prod_append]
        exact congrArg₂ (· * ·) (evalRed_redWordEquiv _) (evalRed_redWordEquiv _)
      have hlist : wordList (w ^ m * w) = wordList (w ^ m) ++ wordList w := by
        rw [← heval]
        exact congrArg Subtype.val (redWordEquiv.apply_symm_apply _)
      have hw_ne : wordList w ≠ [] := fun h0 ↦ by simp [h0] at hhead_ne_last
      refine ⟨?_, fun _ ↦ ?_⟩
      · rw [wordLen, hlist, List.length_append, ← wordLen, ← wordLen, ih.1]
        ring
      · rw [hlist, List.getLast?_append_of_ne_nil _ hw_ne]

/-- Every nontrivial finite-order element of `UniversalCoxeter ι` is conjugate to some
canonical generator `universalGen i`. -/
theorem exists_conj_universalGen_of_pow_eq_one {w : UniversalCoxeter ι} (hw : w ≠ 1)
    {m : ℕ} (hm : 0 < m) (hpow : w ^ m = 1) :
    ∃ h : UniversalCoxeter ι, ∃ i : ι, h * w * h⁻¹ = universalGen i := by
  classical
  suffices ∀ n (w : UniversalCoxeter ι), wordLen w ≤ n → w ≠ 1 → w ^ m = 1 →
      ∃ h i, h * w * h⁻¹ = universalGen i from this (wordLen w) w le_rfl hw hpow
  intro n
  induction n with
  | zero =>
    intro w hle hw _
    exact (hw (eq_one_of_wordLen_eq_zero (Nat.eq_zero_of_le_zero hle))).elim
  | succ n ih =>
    intro w hle hw hpow
    cases hl : wordList w with
    | nil => exact (hw (wordList_injective (by rw [hl, wordList_one]))).elim
    | cons i t =>
      cases t with
      | nil =>
        refine ⟨1, i, ?_⟩
        rw [one_mul, inv_one, mul_one]
        exact wordList_injective (by simp [hl])
      | cons j t' =>
        by_cases hcyc : (wordList w).head? = (wordList w).getLast?
        · have hlast_i : (wordList w).getLast? = some i := by
            rw [← hcyc, hl]; rfl
          have hmul1 : wordList (universalGen i * w) = j :: t' :=
            wordList_gen_mul_of_head hl
          have hlast_t : (j :: t').getLast? = some i := by
            have : (i :: j :: t').getLast? = (j :: t').getLast? := by simp
            rw [← this, ← hl, hlast_i]
          obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hlast_t
          have hinv_gen : (universalGen i)⁻¹ = universalGen i :=
            inv_eq_of_mul_eq_one_left (by simpa [sq] using universalGen_sq i)
          have hconj_list : wordList (universalGen i * w * (universalGen i)⁻¹) = p := by
            rw [hinv_gen]
            exact wordList_mul_gen_of_last (hmul1.trans hp)
          have hconj_len : wordLen (universalGen i * w * (universalGen i)⁻¹) ≤ n := by
            have h1 : (wordList w).length = p.length + 2 := by
              rw [hl, List.length_cons, hp, List.length_append, List.length_singleton]
            rw [wordLen, hconj_list]
            rw [wordLen] at hle
            omega
          have hconj_ne : universalGen i * w * (universalGen i)⁻¹ ≠ 1 := by
            intro h1
            apply hw
            calc w = (universalGen i)⁻¹ * (universalGen i * w * (universalGen i)⁻¹) *
                  universalGen i := by group
              _ = 1 := by rw [h1]; group
          have hconj_pow : (universalGen i * w * (universalGen i)⁻¹) ^ m = 1 := by
            rw [conj_pow, hpow, mul_one, mul_inv_cancel]
          obtain ⟨h, k, hk⟩ := ih _ hconj_len hconj_ne hconj_pow
          refine ⟨h * universalGen i, k, ?_⟩
          calc h * universalGen i * w * (h * universalGen i)⁻¹
              = h * (universalGen i * w * (universalGen i)⁻¹) * h⁻¹ := by group
            _ = universalGen k := hk
        · have hlen_pow := (wordLen_pow_of_cyclically_reduced hcyc m).1
          rw [hpow, wordLen_one] at hlen_pow
          have hw_pos : 0 < wordLen w := by simp [wordLen, hl]
          have : 0 < m * wordLen w := Nat.mul_pos hm hw_pos
          omega

end RedWords

/-! ### Non-solvability of `UniversalCoxeter (Fin 3)` via `alternatingGroup (Fin 5)` -/

section NonSolvableCoxeter

private def a5Gen0 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def a5Gen1 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 2 4

private def a5Gen2 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

private theorem mem_a5_double_swap {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap hcd]
  rfl

private def a5Gen : Fin 3 → alternatingGroup (Fin 5)
  | 0 => ⟨a5Gen0, mem_a5_double_swap (by decide) (by decide)⟩
  | 1 => ⟨a5Gen1, mem_a5_double_swap (by decide) (by decide)⟩
  | 2 => ⟨a5Gen2, mem_a5_double_swap (by decide) (by decide)⟩

private theorem a5Gen_sq (i : Fin 3) : a5Gen i * a5Gen i = 1 := by
  fin_cases i <;> exact Subtype.ext (by decide)

private def toA5 : UniversalCoxeter (Fin 3) →* alternatingGroup (Fin 5) :=
  Monoid.CoprodI.lift fun i ↦
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else a5Gen i
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz (Multiplicative.toAdd b) with hb | hb
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h11, h10, a5Gen_sq] }

private theorem toA5_gen (i : Fin 3) : toA5 (universalGen i) = a5Gen i := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [toA5, universalGen, h10]

/-- A subgroup of index at most `2` of a group whose subgroup is solvable forces the ambient
group to be solvable. -/
private theorem isSolvable_of_index_le_two {G : Type*} [Group G] {H : Subgroup G}
    [Group.IsSolvable H] (hidx : H.index = 1 ∨ H.index = 2) : Group.IsSolvable G := by
  rcases hidx with h1 | h2
  · have htop : H = ⊤ := Subgroup.index_eq_one.mp h1
    have e : H ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  · have : H.Normal := Subgroup.normal_of_index_eq_two h2
    have hcard2 : Nat.card (G ⧸ H) = 2 := by simpa [Subgroup.index] using h2
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hcard2
    have hcomm : ∀ x y : G ⧸ H, x * y = y * x :=
      (IsCyclic.commGroup (α := G ⧸ H)).mul_comm
    have : IsMulCommutative (G ⧸ H) := ⟨⟨hcomm⟩⟩
    exact Group.isSolvable_of_ker_le_range H.subtype (QuotientGroup.mk' H)
      (by simp [QuotientGroup.ker_mk'])

/-- `UniversalCoxeter (Fin 3)` is not solvable (it maps onto a subgroup of index at most `2` in
`alternatingGroup (Fin 5)`, which in turn has index `2` in the non-solvable group `S₅`). -/
theorem not_isSolvable_universalCoxeter_fin3 :
    ¬ Group.IsSolvable (UniversalCoxeter (Fin 3)) := by
  intro hsolv
  set H := toA5.range
  have : Group.IsSolvable H := Group.isSolvable_of_surjective toA5.rangeRestrict_surjective
  have hmem : ∀ i : Fin 3, a5Gen i ∈ H := fun i ↦ ⟨universalGen i, toA5_gen i⟩
  have hord2 : orderOf (⟨a5Gen 0, hmem 0⟩ : H) = 2 := by
    refine orderOf_eq_prime (Subtype.ext (a5Gen_sq 0)) ?_
    intro h
    have h' : a5Gen0 = 1 := congrArg (fun x : H ↦ x.1.1) h
    exact absurd h' (by decide)
  have hord3 : orderOf (⟨a5Gen 0 * a5Gen 1, H.mul_mem (hmem 0) (hmem 1)⟩ : H) = 3 := by
    have hp3 : (a5Gen0 * a5Gen1) ^ 3 = 1 := by decide
    refine orderOf_eq_prime (Subtype.ext (Subtype.ext hp3)) ?_
    intro h
    have h' : a5Gen0 * a5Gen1 = 1 := congrArg (fun x : H ↦ x.1.1) h
    exact absurd h' (by decide)
  have hord5 : orderOf (⟨a5Gen 1 * a5Gen 2, H.mul_mem (hmem 1) (hmem 2)⟩ : H) = 5 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hp5 : (a5Gen1 * a5Gen2) ^ 5 = 1 := by decide
    refine orderOf_eq_prime (Subtype.ext (Subtype.ext hp5)) ?_
    intro h
    have h' : a5Gen1 * a5Gen2 = 1 := congrArg (fun x : H ↦ x.1.1) h
    exact absurd h' (by decide)
  have hd2 : 2 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨a5Gen 0, hmem 0⟩ : H)
    rwa [hord2] at h
  have hd3 : 3 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨a5Gen 0 * a5Gen 1, H.mul_mem (hmem 0) (hmem 1)⟩ : H)
    rwa [hord3] at h
  have hd5 : 5 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨a5Gen 1 * a5Gen 2, H.mul_mem (hmem 1) (hmem 2)⟩ : H)
    rwa [hord5] at h
  have hd30 : 30 ∣ Nat.card H := by
    have hd6 : 6 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd2 hd3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd6 hd5
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin] at h
    have hfac : Nat.factorial 5 = 120 := by decide
    omega
  have hmul : H.index * Nat.card H = 60 := by
    rw [← hcardA5]
    exact Subgroup.index_mul_card H
  have hidx_le : H.index = 1 ∨ H.index = 2 := by
    obtain ⟨m, hm⟩ := hd30
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hm_pos : 0 < m := by omega
    have h60 : H.index * (30 * m) = 60 := by rwa [hm] at hmul
    have hprod2 : H.index * m = 2 := by
      have h30 : 30 * (H.index * m) = 30 * 2 := by
        calc 30 * (H.index * m) = H.index * (30 * m) := by ring
          _ = 60 := h60
          _ = 30 * 2 := by decide
      exact Nat.eq_of_mul_eq_mul_left (by decide) h30
    have hle2 : H.index ≤ 2 := by
      calc H.index = H.index * 1 := (mul_one _).symm
        _ ≤ H.index * m := Nat.mul_le_mul_left _ hm_pos
        _ = 2 := hprod2
    have hpos_idx : 0 < H.index := by
      by_contra h0
      have h0' : H.index = 0 := by omega
      rw [h0', zero_mul] at hprod2
      omega
    omega
  have : Group.IsSolvable (alternatingGroup (Fin 5)) := isSolvable_of_index_le_two hidx_le
  have : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
    isSolvable_of_index_le_two (H := alternatingGroup (Fin 5))
      (.inr (alternatingGroup.index_eq_two (α := Fin 5)))
  exact Equiv.Perm.not_isSolvable_fin_5 inferInstance

end NonSolvableCoxeter

/-! ### Isomorphism `DihedralGroup 0 ≃* UniversalCoxeter (Fin 2)` -/

section DihedralIso

def zMod0ToInt (x : ZMod 0) : ℤ := x

def intToZMod0 (x : ℤ) : ZMod 0 := x

private theorem zpow_mul_gen0 (k : ℤ) :
    (universalGen (0 : Fin 2) * universalGen 1) ^ k * universalGen 0 =
      universalGen 0 * (universalGen (0 : Fin 2) * universalGen 1) ^ (-k) := by
  set s0 : UniversalCoxeter (Fin 2) := universalGen 0
  set s1 : UniversalCoxeter (Fin 2) := universalGen 1
  have h0 : s0 * s0 = 1 := by simpa [sq] using universalGen_sq (0 : Fin 2)
  have h1 : s1 * s1 = 1 := by simpa [sq] using universalGen_sq (1 : Fin 2)
  have hinv0 : s0⁻¹ = s0 := inv_eq_of_mul_eq_one_left h0
  have hconj : s0 * (s0 * s1) * s0 = (s0 * s1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc s0 * (s0 * s1) * s0 * (s0 * s1)
        = (s0 * s0) * s1 * (s0 * s0) * s1 := by group
      _ = 1 := by rw [h0, one_mul, mul_one, h1]
  have hconj_pow : s0 * (s0 * s1) ^ k * s0 = (s0 * s1) ^ (-k) := by
    have hc : (s0 * (s0 * s1) * s0⁻¹) ^ k = s0 * (s0 * s1) ^ k * s0⁻¹ := conj_zpow
    rw [hinv0, hconj, inv_zpow, ← zpow_neg] at hc
    exact hc.symm
  calc (s0 * s1) ^ k * s0
      = (s0 * s0) * ((s0 * s1) ^ k * s0) := by rw [h0, one_mul]
    _ = s0 * (s0 * (s0 * s1) ^ k * s0) := by group
    _ = s0 * (s0 * s1) ^ (-k) := by rw [hconj_pow]

def dihedralToCoxeter : DihedralGroup 0 →* UniversalCoxeter (Fin 2) where
  toFun
    | DihedralGroup.r k => (universalGen (0 : Fin 2) * universalGen 1) ^ (zMod0ToInt k)
    | DihedralGroup.sr k =>
        universalGen 0 * (universalGen (0 : Fin 2) * universalGen 1) ^ (zMod0ToInt k)
  map_one' := by
    change (universalGen (0 : Fin 2) * universalGen 1) ^ (0 : ℤ) = 1
    simp
  map_mul' x y := by
    set s0 : UniversalCoxeter (Fin 2) := universalGen 0
    set s1 : UniversalCoxeter (Fin 2) := universalGen 1
    have h0 : s0 * s0 = 1 := by simpa [sq] using universalGen_sq (0 : Fin 2)
    cases x with
    | r a =>
      cases y with
      | r b =>
        change (s0 * s1) ^ (zMod0ToInt a + zMod0ToInt b) =
          (s0 * s1) ^ zMod0ToInt a * (s0 * s1) ^ zMod0ToInt b
        rw [zpow_add]
      | sr b =>
        change s0 * (s0 * s1) ^ (zMod0ToInt b - zMod0ToInt a) =
          (s0 * s1) ^ zMod0ToInt a * (s0 * (s0 * s1) ^ zMod0ToInt b)
        rw [← mul_assoc, zpow_mul_gen0, mul_assoc, ← zpow_add, neg_add_eq_sub]
    | sr a =>
      cases y with
      | r b =>
        change s0 * (s0 * s1) ^ (zMod0ToInt a + zMod0ToInt b) =
          s0 * (s0 * s1) ^ zMod0ToInt a * (s0 * s1) ^ zMod0ToInt b
        rw [mul_assoc, ← zpow_add]
      | sr b =>
        change (s0 * s1) ^ (zMod0ToInt b - zMod0ToInt a) =
          s0 * (s0 * s1) ^ zMod0ToInt a * (s0 * (s0 * s1) ^ zMod0ToInt b)
        calc (s0 * s1) ^ (zMod0ToInt b - zMod0ToInt a)
            = (s0 * s0) * (s0 * s1) ^ (-zMod0ToInt a + zMod0ToInt b) := by
                rw [h0, one_mul, neg_add_eq_sub]
          _ = s0 * ((s0 * (s0 * s1) ^ (-zMod0ToInt a)) * (s0 * s1) ^ zMod0ToInt b) := by
                rw [zpow_add]; group
          _ = s0 * (((s0 * s1) ^ zMod0ToInt a * s0) * (s0 * s1) ^ zMod0ToInt b) := by
                rw [zpow_mul_gen0]
          _ = s0 * (s0 * s1) ^ zMod0ToInt a * (s0 * (s0 * s1) ^ zMod0ToInt b) := by group

def coxeterToDihedral : UniversalCoxeter (Fin 2) →* DihedralGroup 0 :=
  Monoid.CoprodI.lift fun i ↦
    { toFun := fun g ↦
        if Multiplicative.toAdd g = 0 then 1
        else if i = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz (Multiplicative.toAdd b) with hb | hb <;>
          fin_cases i
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h11, h10]
        · simp [ha, hb, toAdd_mul, h11, h10] }

/-- Explicit group isomorphism `DihedralGroup 0 ≃* UniversalCoxeter (Fin 2)` sending
`sr 0 ↦ universalGen 0` and `sr 1 ↦ universalGen 1`. -/
def dihedralEquivUniversalCoxeter : DihedralGroup 0 ≃* UniversalCoxeter (Fin 2) where
  toFun := dihedralToCoxeter
  invFun := coxeterToDihedral
  left_inv x := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hsr0 : coxeterToDihedral (universalGen 0) = DihedralGroup.sr 0 := by
      simp [coxeterToDihedral, universalGen, h10]
    have hsr1 : coxeterToDihedral (universalGen 1) = DihedralGroup.sr 1 := by
      simp [coxeterToDihedral, universalGen, h10]
    have hrot : coxeterToDihedral (universalGen 0 * universalGen 1) = DihedralGroup.r 1 := by
      rw [map_mul, hsr0, hsr1]; rfl
    have hrot_zpow : ∀ k : ℤ,
        coxeterToDihedral ((universalGen 0 * universalGen 1) ^ k) =
          DihedralGroup.r (intToZMod0 k) := by
      intro k
      rw [map_zpow, hrot]
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [zpow_add, zpow_one, ih]
        rfl
      | pred n ih =>
        rw [zpow_sub, zpow_one, ih]
        rfl
    cases x with
    | r k =>
      change coxeterToDihedral ((universalGen 0 * universalGen 1) ^ zMod0ToInt k) =
        DihedralGroup.r k
      exact hrot_zpow (zMod0ToInt k)
    | sr k =>
      change coxeterToDihedral
          (universalGen 0 * (universalGen 0 * universalGen 1) ^ zMod0ToInt k) =
        DihedralGroup.sr k
      rw [map_mul, hsr0, hrot_zpow]
      change DihedralGroup.sr (0 + k) = DihedralGroup.sr k
      simp
  right_inv y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h0 : universalGen (0 : Fin 2) * universalGen 0 = 1 := by
      simpa [sq] using universalGen_sq (0 : Fin 2)
    induction y using Monoid.CoprodI.induction_on with
    | one => simp
    | of i g =>
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz (Multiplicative.toAdd g) with h0g | h1g
      · have hg : g = (1 : Multiplicative (ZMod 2)) := Multiplicative.toAdd.injective h0g
        subst hg; simp
      · have hg : g = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1g
        subst hg
        fin_cases i
        · change dihedralToCoxeter (coxeterToDihedral (universalGen 0)) = universalGen 0
          have h0' : coxeterToDihedral (universalGen 0) = DihedralGroup.sr 0 := by
            simp [coxeterToDihedral, universalGen, h10]
          rw [h0']
          change universalGen (0 : Fin 2) * (universalGen 0 * universalGen 1) ^ (0 : ℤ) =
            universalGen 0
          simp
        · change dihedralToCoxeter (coxeterToDihedral (universalGen 1)) = universalGen 1
          have h1 : coxeterToDihedral (universalGen 1) = DihedralGroup.sr 1 := by
            simp [coxeterToDihedral, universalGen, h10]
          rw [h1]
          change universalGen (0 : Fin 2) * (universalGen 0 * universalGen 1) ^ (1 : ℤ) =
            universalGen 1
          rw [zpow_one, ← mul_assoc, h0, one_mul]
    | mul a b iha ihb =>
      rw [map_mul, map_mul, iha, ihb]
  map_mul' := dihedralToCoxeter.map_mul'

@[simp]
theorem dihedralEquivUniversalCoxeter_sr0 :
    dihedralEquivUniversalCoxeter (DihedralGroup.sr 0) = universalGen 0 := by
  change universalGen (0 : Fin 2) * (universalGen 0 * universalGen 1) ^ (0 : ℤ) = universalGen 0
  simp

@[simp]
theorem dihedralEquivUniversalCoxeter_sr1 :
    dihedralEquivUniversalCoxeter (DihedralGroup.sr 1) = universalGen 1 := by
  change universalGen (0 : Fin 2) * (universalGen 0 * universalGen 1) ^ (1 : ℤ) = universalGen 1
  rw [zpow_one, ← mul_assoc, show universalGen (0 : Fin 2) * universalGen 0 = 1 by
    simpa [sq] using universalGen_sq (0 : Fin 2), one_mul]

end DihedralIso

end UnitGen
