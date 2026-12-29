/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Ring

/-!
# Definitions for Characteristic-Zero Unit Obstructions on Hyperbolic 3-Manifold Groups

This file defines the labelled graphs, double-fibre syzygy incidence functions, and five
2-generator, 2-relator presentations (`M159Pres`, `M220Pres`, `S297Pres`, `M46Pres`, `M22Pres`)
used in `Order.Hyperbolic3.HypUnit.Proved`. The identifications of these five presentations with
the fundamental groups of the closed orientable hyperbolic 3-manifolds `m159(2,3)`, `m100(2,3)`,
`s297(-1,3)`, `m016(-2,3)`, and `m010(-2,3)` come from SnapPy 3.3.2 and Regina 7.4 outside Lean;
their abelianization invariants `(det, gcd)` are checked in the Lean kernel by
`rels_abelianization_verified`.
-/

@[expose] public section

namespace HypUnit

open Finset MonoidAlgebra

/-! ### 1. Labelled graphs -/

/-- A finite immersed loopless `T`-labelled graph on vertex set `V` with a fixed-point-free
letter-inversion involution `inv : T → T`. -/
structure LabelledGraph (V T : Type*) where
  /-- Letter inversion `t ↦ t̄`. -/
  inv : T → T
  /-- `inv` is an involution. -/
  inv_involutive : Function.Involutive inv
  /-- `inv` has no fixed points. -/
  inv_ne_self : ∀ t : T, inv t ≠ t
  /-- Outgoing edge transition `v · t`. -/
  step : V → T → Option V
  /-- Reversing an edge flips its label by `inv`. -/
  step_symm : ∀ v t v', step v t = some v' ↔ step v' (inv t) = some v
  /-- No self-loops. -/
  loopless : ∀ v t, step v t ≠ some v

namespace LabelledGraph

/-- The set `S_v` of labels of outgoing edges at vertex `v`. -/
def outLabels {V T : Type*} [Fintype T]
    (Γ : LabelledGraph V T) (v : V) : Finset T :=
  Finset.univ.filter fun t => (Γ.step v t).isSome

/-- Weighted intersection `∑_{t ∈ S_x ∩ S_y} c(t)` of two outgoing label sets. -/
def weightedInter {V₁ V₂ T K : Type*} [Fintype T] [DecidableEq T] [AddCommMonoid K]
    (Γ₁ : LabelledGraph V₁ T) (Γ₂ : LabelledGraph V₂ T) (c : T → K) (x : V₁) (y : V₂) : K :=
  ∑ t ∈ Γ₁.outLabels x ∩ Γ₂.outLabels y, c t

end LabelledGraph

/-! ### 2. Double-fibre edges and incidence degrees -/

/-- A double-fibre edge on `(A, B)`: two distinct pairs `(a₁, b₁) ≠ (a₂, b₂)` in `A × B` forming a
size-2 product fibre in `A * B` (`side = false`) or `B * A` (`side = true`). -/
structure DoubleFibreEdge (G : Type*) where
  /-- First `A`-element of the double fibre. -/
  a₁ : G
  /-- Second `A`-element of the double fibre. -/
  a₂ : G
  /-- First `B`-element of the double fibre. -/
  b₁ : G
  /-- Second `B`-element of the double fibre. -/
  b₂ : G
  /-- Product order: `false` for `a * b` in `A * B`, `true` for `b * a` in `B * A`. -/
  side : Bool
  deriving DecidableEq, Repr

namespace DoubleFibreEdge

/-- The common group element realized by the two pairs of a double-fibre edge. -/
def prod {G : Type*} [Mul G] (e : DoubleFibreEdge G) : G :=
  if !e.side then e.a₁ * e.b₁ else e.b₁ * e.a₁

/-- Validity of a double-fibre edge `e` for finite supports `A, B ⊆ G`: `(a₁, b₁)` and `(a₂, b₂)`
are the exact two elements of the fibre of `e.prod` in `A × B` (or `B × A`). -/
def ValidAt {G : Type*} [Mul G] (A B : Finset G) (e : DoubleFibreEdge G) : Prop :=
  e.a₁ ∈ A ∧ e.a₂ ∈ A ∧ e.b₁ ∈ B ∧ e.b₂ ∈ B ∧
  (e.a₁, e.b₁) ≠ (e.a₂, e.b₂) ∧
  if !e.side then
    e.a₁ * e.b₁ = e.a₂ * e.b₂ ∧
    ∀ a ∈ A, ∀ b ∈ B, a * b = e.a₁ * e.b₁ → (a, b) = (e.a₁, e.b₁) ∨ (a, b) = (e.a₂, e.b₂)
  else
    e.b₁ * e.a₁ = e.b₂ * e.a₂ ∧
    ∀ a ∈ A, ∀ b ∈ B, b * a = e.b₁ * e.a₁ → (a, b) = (e.a₁, e.b₁) ∨ (a, b) = (e.a₂, e.b₂)

end DoubleFibreEdge

/-- Signed `A`-incidence degree of an integer-weighted list of double-fibre edges at `a ∈ G`. -/
def doubleFibreDegA {G : Type*} [DecidableEq G]
    (edges : List (DoubleFibreEdge G × ℤ)) (a : G) : ℤ :=
  (edges.map fun p => (if p.1.a₁ = a then p.2 else 0) - (if p.1.a₂ = a then p.2 else 0)).sum

/-- Signed `B`-incidence degree of an integer-weighted list of double-fibre edges at `b ∈ G`. -/
def doubleFibreDegB {G : Type*} [DecidableEq G]
    (edges : List (DoubleFibreEdge G × ℤ)) (b : G) : ℤ :=
  (edges.map fun p => (if p.1.b₁ = b then p.2 else 0) - (if p.1.b₂ = b then p.2 else 0)).sum

/-- Total integer weight `∑ z_e` of an integer-weighted list of double-fibre edges. -/
def doubleFibreWeightSum {G : Type*} (edges : List (DoubleFibreEdge G × ℤ)) : ℤ :=
  (edges.map Prod.snd).sum

/-! ### 3. Two-generator presentations and witness finsets -/

/-- Signed generator letter in the 2-generator free group `F₂ = ⟨a, b⟩`. -/
inductive Letter2 where
  /-- Generator `a`. -/
  | a
  /-- Inverse generator `a⁻¹`. -/
  | A
  /-- Generator `b`. -/
  | b
  /-- Inverse generator `b⁻¹`. -/
  | B
  deriving DecidableEq, Repr

/-- A word in `{a, a⁻¹, b, b⁻¹}^*`. -/
abbrev Word2 := List Letter2

/-- Parse a word string over `{a, A, b, B}` into `Word2`. -/
def parseWord2 (s : String) : Word2 :=
  s.toList.filterMap fun c =>
    match c with
    | 'a' => some Letter2.a
    | 'A' => some Letter2.A
    | 'b' => some Letter2.b
    | 'B' => some Letter2.B
    | _ => none

/-- Invert a `Word2`. -/
def invWord2 (w : Word2) : Word2 :=
  w.reverse.map fun l =>
    match l with
    | Letter2.a => Letter2.A
    | Letter2.A => Letter2.a
    | Letter2.b => Letter2.B
    | Letter2.B => Letter2.b

/-- Repeat a `Word2` `n` times. -/
def powWord2 (w : Word2) : ℕ → Word2
  | 0 => []
  | n + 1 => w ++ powWord2 w n

/-- Evaluation of a `Word2` in `FreeGroup (Fin 2)`. -/
def evalFree2 : Word2 → FreeGroup (Fin 2)
  | [] => 1
  | Letter2.a :: rest => FreeGroup.of 0 * evalFree2 rest
  | Letter2.A :: rest => (FreeGroup.of 0)⁻¹ * evalFree2 rest
  | Letter2.b :: rest => FreeGroup.of 1 * evalFree2 rest
  | Letter2.B :: rest => (FreeGroup.of 1)⁻¹ * evalFree2 rest

/-- Relator subset of `FreeGroup (Fin 2)` generated by a finite list of `Word2` relators. -/
def relSet2 (rels : List Word2) : Set (FreeGroup (Fin 2)) :=
  { w | ∃ r ∈ rels, evalFree2 r = w }

/-- Two-generator presented group `⟨a, b | rels⟩` built on Mathlib's `PresentedGroup`. -/
abbrev PresGroup2 (rels : List Word2) := PresentedGroup (relSet2 rels)

/-- Evaluation of a `Word2` in `PresGroup2 rels`. -/
def evalPres2 (rels : List Word2) (w : Word2) : PresGroup2 rels :=
  PresentedGroup.mk (relSet2 rels) (evalFree2 w)

/-- Exponent sum of generator `a` in a `Word2`. -/
def expA (w : Word2) : ℤ :=
  (w.map fun l => match l with | Letter2.a => (1 : ℤ) | Letter2.A => -1 | _ => 0).sum

/-- Exponent sum of generator `b` in a `Word2`. -/
def expB (w : Word2) : ℤ :=
  (w.map fun l => match l with | Letter2.b => (1 : ℤ) | Letter2.B => -1 | _ => 0).sum

/-- Abelianization determinant and elementary divisor gcd for a 2-relator presentation. -/
def abelInvariants2 (r₁ r₂ : Word2) : ℕ × ℕ :=
  let a₁ := expA r₁
  let b₁ := expB r₁
  let a₂ := expA r₂
  let b₂ := expB r₂
  let det := (a₁ * b₂ - b₁ * a₂).natAbs
  let g := Nat.gcd (Nat.gcd a₁.natAbs b₁.natAbs) (Nat.gcd a₂.natAbs b₂.natAbs)
  (det, g)

/-- Two-relator list matching SnapPy 3.3.2 for `m159(2, 3)` (`H₁ = ℤ/70`, external). -/
def relsM159 : List Word2 :=
  [parseWord2 "aaabbbabbbaaab", parseWord2 "aabaaabaabaaabaaBB"]

/-- Two-relator list matching SnapPy 3.3.2 for `m100(2, 3)` (`H₁ = ℤ/85`, external). -/
def relsM220 : List Word2 :=
  [parseWord2 "aabbbAbbbaab", parseWord2 "aabaaabaabaaaBBaaab"]

/-- Two-relator list matching SnapPy 3.3.2 for `s297(-1, 3)` (`H₁ = ℤ/2 ⊕ ℤ/48`, external). -/
def relsS297 : List Word2 :=
  [parseWord2 "abbAAbAAAbAAbb", parseWord2 "ababbabaaaBaaababb"]

/-- Two-relator list matching SnapPy 3.3.2 for `m016(-2, 3)` (`H₁ = ℤ/56`, external). -/
def relsM46 : List Word2 :=
  [parseWord2 "abbAAbAAbb", parseWord2 "abbabaaababbab"]

/-- Two-relator list matching SnapPy 3.3.2 for `m010(-2, 3)` (`H₁ = ℤ/2 ⊕ ℤ/12`, external). -/
def relsM22 : List Word2 :=
  [parseWord2 "abaBaaaBab", parseWord2 "abbAAbbaBabbaB"]

/-- Presented group on `relsM159` (matches `π₁(m159(2, 3))` in SnapPy 3.3.2 / Regina 7.4). -/
abbrev M159Pres := PresGroup2 relsM159

/-- Presented group on `relsM220` (matches `π₁(m100(2, 3))` in SnapPy 3.3.2 / Regina 7.4). -/
abbrev M220Pres := PresGroup2 relsM220

/-- Presented group on `relsS297` (matches `π₁(s297(-1, 3))` in SnapPy 3.3.2 / Regina 7.4). -/
abbrev S297Pres := PresGroup2 relsS297

/-- Presented group on `relsM46` (matches `π₁(m016(-2, 3))` in SnapPy 3.3.2 / Regina 7.4). -/
abbrev M46Pres := PresGroup2 relsM46

/-- Presented group on `relsM22` (matches `π₁(m010(-2, 3))` in SnapPy 3.3.2 / Regina 7.4). -/
abbrev M22Pres := PresGroup2 relsM22

/-- Abelianization invariants `(det, gcd)` for the five presentations `relsM159`, `relsM220`,
`relsS297`, `relsM46`, and `relsM22`. -/
theorem rels_abelianization_verified :
    abelInvariants2 (parseWord2 "aaabbbabbbaaab") (parseWord2 "aabaaabaabaaabaaBB") = (70, 1) ∧
    abelInvariants2 (parseWord2 "aabbbAbbbaab") (parseWord2 "aabaaabaabaaaBBaaab") = (85, 1) ∧
    abelInvariants2 (parseWord2 "abbAAbAAAbAAbb") (parseWord2 "ababbabaaaBaaababb") = (96, 2) ∧
    abelInvariants2 (parseWord2 "abbAAbAAbb") (parseWord2 "abbabaaababbab") = (56, 1) ∧
    abelInvariants2 (parseWord2 "abaBaaaBab") (parseWord2 "abbAAbbaBabbaB") = (24, 2) := by
  decide

private lemma lift_evalFree2_zmod (k : ℕ) (xa xb : ZMod k) (w : Word2) :
    FreeGroup.lift (fun i : Fin 2 =>
      Multiplicative.ofAdd (if i = 0 then xa else xb)) (evalFree2 w) =
      Multiplicative.ofAdd ((expA w : ZMod k) * xa + (expB w : ZMod k) * xb) := by
  let f : FreeGroup (Fin 2) →* Multiplicative (ZMod k) :=
    FreeGroup.lift fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then xa else xb)
  have hf0 : f (FreeGroup.of 0) = Multiplicative.ofAdd xa := by
    change FreeGroup.lift _ (FreeGroup.of 0) = _
    simp
  have hf1 : f (FreeGroup.of 1) = Multiplicative.ofAdd xb := by
    change FreeGroup.lift _ (FreeGroup.of 1) = _
    simp
  change f (evalFree2 w) = _
  induction w with
  | nil => simp [evalFree2, expA, expB]
  | cons l rest ih =>
    cases l
    · rw [evalFree2, map_mul, hf0, ih, ← ofAdd_add]
      congr 1
      simp only [expA, expB, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_one,
        Int.cast_zero]
      ring
    · rw [evalFree2, map_mul, map_inv, hf0, ih, ← ofAdd_neg, ← ofAdd_add]
      congr 1
      simp only [expA, expB, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_neg,
        Int.cast_one, Int.cast_zero]
      ring
    · rw [evalFree2, map_mul, hf1, ih, ← ofAdd_add]
      congr 1
      simp only [expA, expB, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_one,
        Int.cast_zero]
      ring
    · rw [evalFree2, map_mul, map_inv, hf1, ih, ← ofAdd_neg, ← ofAdd_add]
      congr 1
      simp only [expA, expB, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_neg,
        Int.cast_one, Int.cast_zero]
      ring

/-- Construct a homomorphism `PresGroup2 rels →* Multiplicative (ZMod k)` from generator images
`(xa, xb)` annihilating every relator's exponent sum mod `k`. -/
def mkModHom2 (rels : List Word2) (k : ℕ) (xa xb : ZMod k)
    (hrels : ∀ r ∈ rels, (expA r : ZMod k) * xa + (expB r : ZMod k) * xb = 0) :
    PresGroup2 rels →* Multiplicative (ZMod k) :=
  PresentedGroup.toGroup (f := fun i : Fin 2 =>
    Multiplicative.ofAdd (if i = 0 then xa else xb)) <| by
    intro w hw
    rcases hw with ⟨r, hr, rfl⟩
    rw [lift_evalFree2_zmod, hrels r hr]
    rfl

/-- Homomorphism `M159Pres →* Multiplicative (ZMod 5)` sending `a ↦ 1, b ↦ 4`. -/
def m159Mod5Hom : M159Pres →* Multiplicative (ZMod 5) :=
  mkModHom2 relsM159 5 1 4 (by decide)

/-- Homomorphism `M220Pres →* Multiplicative (ZMod 5)` sending `a ↦ 1, b ↦ 1`. -/
def m220Mod5Hom : M220Pres →* Multiplicative (ZMod 5) :=
  mkModHom2 relsM220 5 1 1 (by decide)

/-- Homomorphism `S297Pres →* Multiplicative (ZMod 4)` sending `a ↦ 1, b ↦ 1`. -/
def s297Mod4Hom : S297Pres →* Multiplicative (ZMod 4) :=
  mkModHom2 relsS297 4 1 1 (by decide)

/-- Recursive builder for the left factor of a two-monoid word list. -/
def m46WitnessAGo (u s pref : Word2) : List ℕ → List Word2
  | [] => []
  | p :: rest =>
    ((List.range (p + 1)).map fun r => pref ++ powWord2 u r) ++
      m46WitnessAGo u s (pref ++ powWord2 u p ++ s) rest

/-- Explicit 19-word left list for `M46Pres` (`u = AbA`, `s = AbAA`, `ps = [2, 1, 4, 1, 2, 1, 1]`).
-/
def m46WitnessAWords : List Word2 :=
  m46WitnessAGo (parseWord2 "AbA") (parseWord2 "AbAA") [] [2, 1, 4, 1, 2, 1, 1]

/-- Suffix product helper for the right factor of a two-monoid word list. -/
def m46TailProd (ui s : Word2) : List ℕ → Word2
  | [] => []
  | q :: rest => powWord2 ui q ++ s ++ m46TailProd ui s rest

/-- Recursive builder for the right factor of a two-monoid word list. -/
def m46WitnessBGo (u ui s : Word2) : List ℕ → List Word2
  | [] => []
  | q :: rest =>
    let y := m46TailProd ui s (q :: rest)
    ((List.range (q + 1)).map fun t => powWord2 u t ++ y) ++ m46WitnessBGo u ui s rest

/-- Explicit 19-word right list for `M46Pres` (`u = AbA`, `s = AbAA`, `qs = [2, 1, 4, 1, 2, 1, 1]`).
-/
def m46WitnessBWords : List Word2 :=
  let u := parseWord2 "AbA"
  m46WitnessBGo u (invWord2 u) (parseWord2 "AbAA") [2, 1, 4, 1, 2, 1, 1]

/-- Explicit 34-word left list for `M159Pres`. -/
def m159WitnessAWords : List Word2 :=
  ([
    "AABAAABA", "BBaba", "BBa", "BBBaba", "BB", "BABA", "bAABAAABA", "Babaaaba", "BBBABA", "B",
    "BBBABAAABA", "BBBAABA", "BBAAABA", "BBBA", "abbbaa", "BBABA", "BAABA", "Ba", "BBaaaba",
    "BBaaba", "BBabaaaba", "BBBaaba", "BBABAAABA", "BBAABAAABA", "BAABAAABA", "BBBAABAAABA",
    "BBB", "Baaba", "Baba", "BABAAABA", "BBBabaaaba", "BBAABA", "BBA", "Baaaba"
  ]).map parseWord2

/-- Explicit 57-word right list for `M159Pres`. -/
def m159WitnessBWords : List Word2 :=
  ([
    "aBa", "a", "aBBa", "AbbabAA", "ABAAABAAAA", "AbA", "abaaabaa", "AA", "abaaabaaBA", "aBBA",
    "Abba", "abaaabaaBa", "AbbabA", "Aba", "abaaabaaa", "AbAA", "aBaa", "aBB", "aBA", "A",
    "ABAAABAAABaa", "ABAAABAA", "abaaabaaBaa", "aBAA", "Abaa", "abaaabaaaa", "abaaabaaB",
    "Abbaa", "ABAAABA", "Abbab", "aBBAB", "ABAAABAAABA", "abaaabaaabaa", "abaaabaaabAA",
    "Abbaba", "ABAAABAAAB", "abaaabaaab", "abaaaba", "aBBAA", "abaaabaaabA", "ABAAABAAABAA",
    "aBBABa", "Abbabaa", "aBBABaa", "ABAAABAAABa", "ABAAABAAA", "aBBABAA", "aaa", "AAA", "aB",
    "Ab", "AbbA", "aBBABA", "Abb", "abaaabaaaba", "abaaabaaBAA", "aa"
  ]).map parseWord2

/-- Explicit 72-word left list for `M22Pres`. -/
def m22WitnessAWords : List Word2 :=
  ([
    "a", "ABABBAbAB", "ABBa", "BBab", "Ab", "BA", "ABBAbAB", "aBabbAB", "bA", "ABAbAB",
    "ABBaBBAbAB", "ABBaaBa", "BABBAbAB", "BaBBAbAB", "BaaBaBAbAB", "aBabbAb", "BaaBa", "BaaB",
    "baBab", "ABBaBAbAB", "bAAbA", "BaB", "aBabbAbbAAb", "AAbbAAb", "B", "BBaBBAbAB", "BBaaBa",
    "baBabbAb", "AAAbA", "baBaba", "ABBab", "BBaB", "bABAbAB", "BaaBab", "Baba", "ab",
    "baBabbAB", "BBaaBab", "BabbABAbAB", "BabbAB", "BabbAb", "Ba", "Bab", "A", "bAbbAAb", "bAB",
    "bAAbAbAAb", "ABBaaBab", "BAB", "BAbAB", "bAb", "aBaaB", "aBabbABAbAB", "baBabbABAbAB",
    "BabbAbbAAb", "BBaBAbAB", "ABBaB", "baBabbA", "aBAbAB", "AAbA", "AAb", "ABAB", "aBabbA",
    "AbbAAb", "BabbA", "abbAAb", "AAAbAbAAb", "AAbAbAAb", "BBa", "ABA", "BaBAbAB", "aBaba"
  ]).map parseWord2

/-- Explicit 53-word right list for `M22Pres`. -/
def m22WitnessBWords : List Word2 :=
  ([
    "BBAbAAbb", "BAb", "Babb", "BaaBaaa", "baBabbABBaa", "Baaa", "Ab", "AbaBabb", "bAAbAb",
    "BAbABAb", "ABBAbAB", "ABAbAB", "AB", "BaBBAbAB", "baBabbABaa", "BaaBaBAbAB", "BaaBa",
    "bAAbA", "BaB", "baBabb", "BAbABBBAbAAbb", "baBabbAb", "ba", "baBaba", "bAbb", "BAbABA",
    "BAbABAAAb", "BabAAb", "baBabbAB", "Baa", "Ba", "AAAb", "Bab", "A", "bAbbAAb", "bAAbba",
    "bAAbAbAAb", "bAbaba", "BaBBaa", "ABBaa", "baBabbAbAAb", "BAbAB", "baBabbABAbAB", "AbAAb",
    "baBabbAbb", "baBabbA", "ABaa", "baBabba", "baBBAbA", "baBabaaa", "BaBaa", "BaaBaBaa",
    "BaBAbAB"
  ]).map parseWord2

/-- Left witness finset in `M46Pres`. -/
noncomputable def m46WitnessA : Finset M46Pres := by
  classical exact (m46WitnessAWords.map (evalPres2 relsM46)).toFinset

/-- Right witness finset in `M46Pres`. -/
noncomputable def m46WitnessB : Finset M46Pres := by
  classical exact (m46WitnessBWords.map (evalPres2 relsM46)).toFinset

/-- Left witness finset in `M159Pres`. -/
noncomputable def m159WitnessA : Finset M159Pres := by
  classical exact (m159WitnessAWords.map (evalPres2 relsM159)).toFinset

/-- Right witness finset in `M159Pres`. -/
noncomputable def m159WitnessB : Finset M159Pres := by
  classical exact (m159WitnessBWords.map (evalPres2 relsM159)).toFinset

/-- Left witness finset in `M22Pres`. -/
noncomputable def m22WitnessA : Finset M22Pres := by
  classical exact (m22WitnessAWords.map (evalPres2 relsM22)).toFinset

/-- Right witness finset in `M22Pres`. -/
noncomputable def m22WitnessB : Finset M22Pres := by
  classical exact (m22WitnessBWords.map (evalPres2 relsM22)).toFinset

end HypUnit
