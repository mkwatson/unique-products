/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.HypUnit.Statement
public import Order.Hyperbolic3.SatLift.BvsCNF
public import Order.Hyperbolic3.SatLift.Encode
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Definitions for Lifted SAT Unit Exclusions on Hyperbolic 3-Manifold Groups

This file defines the Cayley balls, symmetric witness closures, difference sets, and witness word
lists on `HypUnit.M159Pres`, `HypUnit.M220Pres`, `HypUnit.S297Pres`, `HypUnit.M46Pres`,
`Classify.CensusGroup3`, and `Classify.CensusGroup96` used in `Order.Hyperbolic3.SatLift.Proved`.
The identifications of these six presented groups with `π₁` of `m159(2,3)`, `m100(2,3)`,
`s297(-1,3)`, `m016(-2,3)`, `m003(-4,3)`, and `m017(-4,3)` come from SnapPy 3.3.2 / Regina 7.4
outside Lean.
-/

@[expose] public section

namespace SatLift

open MonoidAlgebra

/-! ### Support sets on `PresentedGroup` and witness sets -/

/-- The Cayley ball of radius `r` in `PresentedGroup R`: all group elements expressible as a word
of length at most `r` in the generators `{PresentedGroup.of x | x : α}` and their inverses. -/
def cayleyBall {α : Type*} (R : Set (FreeGroup α)) (r : ℕ) : Set (PresentedGroup R) :=
  { g | ∃ w : List (α × Bool), w.length ≤ r ∧ PresentedGroup.mk R (FreeGroup.mk w) = g }

/-- Symmetric closure `A ∪ B ∪ A⁻¹ ∪ B⁻¹` of a pair of subsets `(A, B)` in a group `G`. -/
def symClosure {G : Type*} [Group G] (A B : Set G) : Set G :=
  { g | g ∈ A ∨ g ∈ B ∨ g⁻¹ ∈ A ∨ g⁻¹ ∈ B }

/-- Left difference set `A⁻¹ * A = {a₁⁻¹ * a₂ | a₁, a₂ ∈ A}` in a group `G`. -/
def leftDiffSet {G : Type*} [Group G] (A : Set G) : Set G :=
  { g | ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁⁻¹ * a₂ = g }

/-- Right difference set `B * B⁻¹ = {b₁ * b₂⁻¹ | b₁, b₂ ∈ B}` in a group `G`. -/
def rightDiffSet {G : Type*} [Group G] (B : Set G) : Set G :=
  { g | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ * b₂⁻¹ = g }

/-- Parse a string in `{a, A, b, B}` into a 2-generator `Classify.Word 2`. -/
def parseClassifyWord2 (s : String) : Classify.Word 2 :=
  s.toList.filterMap fun c =>
    match c with
    | 'a' => some Classify.g0
    | 'A' => some Classify.G0
    | 'b' => some Classify.g1
    | 'B' => some Classify.G1
    | _ => none

/-- Explicit 126-word left list for `HypUnit.S297Pres`. -/
def s297WitnessAWords : List HypUnit.Word2 :=
  ([
    "", "BBAABBaab", "BaBABBaab", "BaBaab", "BBaBABBaab", "Bababaaab", "ABBaab", "BBaaaab",
    "Abaaab", "Baaaab", "aaab", "Baab", "bbabaaab", "AAbabaaab", "AAbbabaaab", "BABaab",
    "BBAAbbabaaab", "BAbaaab", "Bab", "BAbabbabaaab", "BAbbabaaab", "BBAbbabaaab", "BBBaaab",
    "BBababaaab", "BBAAbabbabaaab", "BBabaaab", "BBBaBaab", "BaBBaab", "BBababbabaaab",
    "AABABBaab", "BBBBABBaab", "BBaaabaaab", "BBBababaaab", "AABaab", "BBabbabaaab", "b",
    "BAAABBaab", "AAbabbabaaab", "baaab", "BBAAABABBaab", "BBBaababbabaaab", "Ababbabaaab",
    "BBBaaBaab", "AAABABBaab", "Baaaaab", "BBBaaaaab", "babaaab", "BBaaab", "BABBaab",
    "BBBaBBaab", "BBaaabbabaaab", "BaaBaab", "babaaaBaaabaaab", "BBBBaab", "Babbabaaab",
    "BAbabaaab", "BBAAbaaab", "BAAbabbabaaab", "BBAABABBaab", "BAAbbabaaab", "BBBabbabaaab",
    "BBAAbabaaab", "Baababaaab", "BAAbabaaab", "AABBaab", "abaaab", "BBBababbabaaab",
    "BBAbabaaab", "babbabaaab", "BAABaab", "AAbaaab", "abbabaaab", "BBaababbabaaab",
    "BAAABABBaab", "BBaaaaab", "Baababbabaaab", "BaaBBaab", "BBAABaab", "BBBABBaab", "Baaab",
    "Baaabbabaaab", "BBBaababaaab", "BBaaBBaab", "BBBaaabbabaaab", "Baabaaab",
    "abaaaBaaabaaab", "BBBaabbabaaab", "BBaaBABBaab", "BBaababaaab", "ABaab", "BBBabaaab",
    "Ababaaab", "BBBaab", "BBABBaab", "BBaBaab", "Babaaab", "BBaab", "BBaaBaab", "BAABBaab",
    "AAABBaab", "BBab", "BBABaab", "BBBBBaab", "B", "BBaabbabaaab", "aab", "BAAbaaab",
    "ABABBaab", "BBBaBABBaab", "Baabbabaaab", "ab", "Abbabaaab", "BBAbaaab", "BBaBBaab",
    "BBBaaaab", "Bababbabaaab", "BBBaaBABBaab", "BAABABBaab", "BBAbabbabaaab", "BBBaaabaaab",
    "BBBaabaaab", "BaaBABBaab", "BBBaaBBaab", "Baaabaaab", "BBaabaaab", "BBAAABBaab"
  ]).map HypUnit.parseWord2

/-- Explicit 94-word right list for `HypUnit.S297Pres`. -/
def s297WitnessBWords : List HypUnit.Word2 :=
  ([
    "", "BAAABAAAbAA", "BAA", "BAAABAbb", "BAAABAAAbAAA", "BAAABAAAbAbb", "BAAABAAAbAAAbb",
    "BAAABAAAb", "BAAABAAAbb", "BAAABAAAbAAABAb", "BAAbbabaaaB", "BBaa", "BAAABABBABAA",
    "BAAABABBABAbbb", "BAAABAAAbAAAbAb", "BAAbbabbAb", "BAAbbabaa", "BAAABAAAbAAAb", "BBabb",
    "BAAbbabaaabbb", "BBaaa", "BAAABABBAB", "BAAABAAAbAAAbbbb", "BAAABA", "b",
    "BAAABABBABAAbbb", "BBa", "BAAABABBAb", "BAAb", "BAAbbabaaabb", "BAAbbabbbbb",
    "BAAbbabaabb", "BAAbb", "BBaaab", "bb", "BAAbbabbAbb", "BAAABABBA", "BAAbbabbA",
    "BAAbbabb", "BAAABAAAbAAABA", "BB", "BAAABAAAbAAAbAbb", "BAAbbabbbb", "BAAABABBABAAbb",
    "BAAbbabaaab", "BAAABAA", "BAAbbabaab", "BA", "BAAABAb", "BAAABAAAbbbb", "BAAbbaba",
    "BAAABAAAbAbbb", "BAAABBaaBBA", "BBaaabb", "BAAbbabbb", "BAAABABBABAbb", "BAAABAAAbAb",
    "BBabbb", "BAAABBaaBBAb", "BAAAb", "BAAABBaaBBAB", "BAAABABBABA", "BAAA", "BAbb",
    "BAAABABBAbb", "BBaaabbb", "BBaabb", "BAAbbb", "BAAABAAA", "BAAABABBABB",
    "BAAABAAAbAAAbbb", "BAAABAAbb", "BBaab", "BAAABABBABAb", "BBab", "B", "BAAbbabaabbb",
    "BBaaaB", "BAb", "BAbbb", "BAAABAAAbbb", "BAAABAAbbb", "BAAABAAAbAAAbAbbb", "BAAABAAb",
    "BAAbbabbAbbb", "BAAABABBABAAb", "BAAABAbbb", "BAAbbabaaa", "BAAbbab", "BAAABAAAbA",
    "BAAABAAAbAAAbA", "BAAABAAAbAAABAB", "BBaabbb", "BAAAbb"
  ]).map HypUnit.parseWord2

/-- Left witness finset in `HypUnit.S297Pres`. -/
noncomputable def s297WitnessA : Finset HypUnit.S297Pres := by
  classical exact (s297WitnessAWords.map (HypUnit.evalPres2 HypUnit.relsS297)).toFinset

/-- Right witness finset in `HypUnit.S297Pres`. -/
noncomputable def s297WitnessB : Finset HypUnit.S297Pres := by
  classical exact (s297WitnessBWords.map (HypUnit.evalPres2 HypUnit.relsS297)).toFinset

/-- Explicit 15-word left list for `Classify.CensusGroup3`. -/
def m3WitnessAWords : List (Classify.Word 2) :=
  ([
    "b", "AAbaBa", "AAbABaBA", "ABaBa", "ABBa", "ABAABaBA", "bAbAABaBA", "bAABaBaaBa",
    "AAbaaBa", "AAABaBaaBa", "bAbA", "A", "bAbaBa", "bAbABaBA", "ABA"
  ]).map parseClassifyWord2

/-- Explicit 21-word right list for `Classify.CensusGroup3`. -/
def m3WitnessBWords : List (Classify.Word 2) :=
  ([
    "abAbaBA", "AbAABaBa", "BA", "AABaBa", "AbAABaBAAA", "abAbaB", "B", "AbAba", "BABaa",
    "AbAb", "Ab", "BAbAbaaBa", "abAb", "A", "Aba", "AbAABaBA", "AA", "BABa", "abAbA",
    "BAbAbaaBA", "AABaBA"
  ]).map parseClassifyWord2

/-- Left witness finset in `Classify.CensusGroup3`. -/
noncomputable def m3WitnessA : Finset Classify.CensusGroup3 := by
  classical exact (m3WitnessAWords.map (Classify.evalWord Classify.relsM3)).toFinset

/-- Right witness finset in `Classify.CensusGroup3`. -/
noncomputable def m3WitnessB : Finset Classify.CensusGroup3 := by
  classical exact (m3WitnessBWords.map (Classify.evalWord Classify.relsM3)).toFinset

/-- Recursive builder for the left factor of the involution witness of `Classify.CensusGroup96`. -/
def m96WitnessAGo (u s pref : Classify.Word 2) : List ℕ → List (Classify.Word 2)
  | [] => []
  | p :: rest =>
    ((List.range (p + 1)).map fun r => pref ++ Classify.repeatWord u r) ++
      m96WitnessAGo u s (pref ++ Classify.repeatWord u p ++ s) rest

/-- Explicit 22-word left list for `Classify.CensusGroup96`. -/
def m96WitnessAWords : List (Classify.Word 2) :=
  m96WitnessAGo (parseClassifyWord2 "ABBAABBBa") (parseClassifyWord2 "Abbbaabbbbbaabbaa") []
    [2, 5, 2, 1, 2, 2, 1]

/-- Explicit 22-word right list `τ(A)` for `Classify.CensusGroup96`. -/
def m96WitnessBWords : List (Classify.Word 2) :=
  let imgs := [parseClassifyWord2 "Aba", parseClassifyWord2 "AbaBa"]
  m96WitnessAWords.map (Classify.substWord imgs)

/-- Left witness finset in `Classify.CensusGroup96`. -/
noncomputable def m96WitnessA : Finset Classify.CensusGroup96 := by
  classical exact (m96WitnessAWords.map (Classify.evalWord Classify.relsM96)).toFinset

/-- Right witness finset in `Classify.CensusGroup96`. -/
noncomputable def m96WitnessB : Finset Classify.CensusGroup96 := by
  classical exact (m96WitnessBWords.map (Classify.evalWord Classify.relsM96)).toFinset

end SatLift
