/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.Encode

@[expose] public section

/-!
# Concrete `SL₂(ℤ/Pℤ)` Representations and Support Word Lists for Lifted SAT Certificates

Provides the exact modular `SL₂(ℤ/Pℤ)` representations and explicit word lists for all ten
lifted SAT certificate instances (`m159`, `m100`, `s297`, `m016`, `m003`, and `m017`).
-/

namespace SatLift.Instances

/-- Fast `2 × 2` matrix modulo `P` (entries in `[0, P)`). -/
structure Mat2 (P : Nat) where
  /-- Top-left entry mod `P`. -/
  a00 : Nat
  /-- Top-right entry mod `P`. -/
  a01 : Nat
  /-- Bottom-left entry mod `P`. -/
  a10 : Nat
  /-- Bottom-right entry mod `P`. -/
  a11 : Nat
  deriving DecidableEq, Repr, Hashable

/-- Identity matrix in `Mat2 P`. -/
instance {P : Nat} : One (Mat2 P) where
  one := ⟨1 % P, 0, 0, 1 % P⟩

/-- Matrix multiplication in `Mat2 P`. -/
instance {P : Nat} : Mul (Mat2 P) where
  mul x y :=
    ⟨(x.a00 * y.a00 + x.a01 * y.a10) % P,
     (x.a00 * y.a01 + x.a01 * y.a11) % P,
     (x.a10 * y.a00 + x.a11 * y.a10) % P,
     (x.a10 * y.a01 + x.a11 * y.a11) % P⟩

/-- Adjugate inverse of a unit-determinant matrix in `Mat2 P`. -/
def Mat2.inv {P : Nat} (x : Mat2 P) : Mat2 P :=
  ⟨x.a11 % P, (P - x.a01 % P) % P, (P - x.a10 % P) % P, x.a00 % P⟩

/-- Evaluate a string word in `{a, A, b, B}` in `Mat2 P` given generator matrices `gA, gB`. -/
def evalStrMat {P : Nat} (gA gB : Mat2 P) (w : String) : Mat2 P :=
  let gAi := gA.inv
  let gBi := gB.inv
  w.toList.foldl (fun acc ch =>
    match ch with
    | 'a' => acc * gA
    | 'A' => acc * gAi
    | 'b' => acc * gB
    | 'B' => acc * gBi
    | _ => acc) (1 : Mat2 P)

/-- Helper for BFS enumeration of freely reduced words in `{a, A, b, B}`. -/
def freeBallStrGo : Nat → List String → List String → List String
  | 0, acc, _ => acc
  | k + 1, acc, frontier =>
    let invCh : Char → Char
      | 'a' => 'A' | 'A' => 'a' | 'b' => 'B' | 'B' => 'b' | c => c
    let nf := frontier.flatMap fun w =>
      ['a', 'A', 'b', 'B'].filterMap fun ch =>
        match w.toList.getLast? with
        | some last => if last == invCh ch then none else some (w.push ch)
        | none => some (w.push ch)
    freeBallStrGo k (acc ++ nf) nf

/-- All freely reduced words of length at most `r` in `{a, A, b, B}` in BFS order
(`161` words at `r = 4`). -/
def freeBallStr (r : Nat) : List String :=
  freeBallStrGo r [""] [""]

/-- `SL₂(ℤ/500000041ℤ)` modulus for `m159(2, 3)` (`M275_m159.json`). -/
def repM159P : Nat := 500000041
/-- Generator `a` of `repM159`. -/
def repM159A : Mat2 repM159P := ⟨0, 500000040, 1, 101638501⟩
/-- Generator `b` of `repM159`. -/
def repM159B : Mat2 repM159P := ⟨0, 294967312, 410273849, 101638501⟩

/-- `SL₂(ℤ/37ℤ)` modulus for `m100(2, 3)` (`M220_m100.json`). -/
def repM220P : Nat := 37
/-- Generator `a` of `repM220`. -/
def repM220A : Mat2 repM220P := ⟨0, 36, 1, 4⟩
/-- Generator `b` of `repM220`. -/
def repM220B : Mat2 repM220P := ⟨0, 4, 9, 18⟩

/-- `SL₂(ℤ/500000009ℤ)` modulus for `s297(-1, 3)` (`M744_s297.json`). -/
def repS297P : Nat := 500000009
/-- Generator `a` of `repS297`. -/
def repS297A : Mat2 repS297P := ⟨291689846, 255697420, 314930978, 174166325⟩
/-- Generator `b` of `repS297`. -/
def repS297B : Mat2 repS297P := ⟨119103889, 408993024, 400797528, 402243271⟩

/-- `SL₂(ℤ/500000041ℤ)` modulus for `m016(-2, 3)` (`M46.json`). -/
def repM46P : Nat := 500000041
/-- Generator `a` of `repM46`. -/
def repM46A : Mat2 repM46P := ⟨0, 500000040, 1, 4512257⟩
/-- Generator `b` of `repM46`. -/
def repM46B : Mat2 repM46P := ⟨1, 302607997, 374966765, 393849282⟩

/-- `SL₂(ℤ/500000003ℤ)` modulus for `m003(-4, 3)` (`M3.json`). -/
def repM3P : Nat := 500000003
/-- Generator `a` of `repM3`. -/
def repM3A : Mat2 repM3P := ⟨0, 500000002, 1, 396619265⟩
/-- Generator `b` of `repM3`. -/
def repM3B : Mat2 repM3P := ⟨6, 334233665, 351137352, 145530591⟩

/-- `SL₂(ℤ/500000101ℤ)` modulus for `m017(-4, 3)` (`M96.json`). -/
def repM96P : Nat := 500000101
/-- Generator `a` of `repM96`. -/
def repM96A : Mat2 repM96P := ⟨0, 500000100, 1, 6205728⟩
/-- Generator `b` of `repM96`. -/
def repM96B : Mat2 repM96P := ⟨3, 123671001, 857194, 6205725⟩

/-- Ordered 63-word list of `m016(-2, 3)` symmetric witness closure `U` matching
`m46_u63_univ2.cnf`. -/
def wordsM46U63 : List String := [
    "AbAAbA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbA", "AbA", "aabaBa", "aBBAA", "aabaaBa",
    "aBaaaBaaBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aBAA", "BAA",
    "aBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "AbAAbAAbAA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAA", "aBaaBBAA",
    "aaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "BaaBaaBBAA", "AbABAA", "aabbAAbAAb", "aBa",
    "aBaaBaaBaaaBaaBaaaBaaBaaBa", "AbAAAA", "a", "AbAAbAAbAAAbAAbAAAbA", "AbAAbAAbAAAbA",
    "AbAAA", "aaaBa", "aBaaaBaaBaaaBaaBaaBa", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAA",
    "aBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "AbAAbAAbAAAbAAbAA",
    "aaBaaBaaaBaaBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aabbA", "aabbAAbAAbA",
    "aBaaBaaBBAA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA", "aBaaaBaaBaaBa",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA", "aBaaBaaaBaaBaaaBaaBaaBa", "A",
    "aaBaaBaaBa", "AbAA", "aab", "aabbAAbA", "aBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa",
    "aabA", "aBaaBa", "aaa", "aBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aabbAAbAAbaBa",
    "aaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aaBaaBaaaBaaBaaBa",
    "aaBaaBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "", "AbAAbAAbAAAbAAbAAAbAAbA",
    "AbABaaBaaBBAA", "aaaaBa", "AbAABAA", "AAA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbA"
  ]

/-- Ordered 160-word list of `m159(2, 3)` symmetric witness closure `U` matching
`m159_u160_univ2.cnf`. -/
def wordsM159U160 : List String := [
    "abaaabab", "ABAAABAAABAA", "BBaba", "abaaabb", "ABAAABAb", "bAABAAABA", "AAABAAABA",
    "bbb", "ABAAAb", "BBBAABAAABA", "ABAAABAbb", "ABAAABAAAA", "AA", "aBBABaa", "AbbabAA",
    "BAABAAABA", "abaaabaaaa", "abaaaba", "abaaabaabbb", "BBA", "aBaa", "AbabbA", "BBBAABA",
    "aa", "AAbA", "bA", "abaaabaaBa", "abaaababb", "AbAA", "ABAAABAAABA", "aaBAAABAAABA",
    "Abbaa", "ABAAABAbbb", "aBa", "BAAABAAABA", "AABBa", "ABAb", "BBaaaba", "BBBabaaaba",
    "abaaabaaab", "aBBABA", "ABAbb", "abab", "aaBABBa", "abbb", "bbA", "aabbA", "ABAAABA",
    "BBaaba", "Ab", "aaaabaaaba", "a", "aabA", "abaaabaaaba", "Abb", "BBABA", "baaabaaaba",
    "AABABBa", "abaaabaaabaa", "abbA", "Babaaaba", "BBBABAAABA", "AAbaaabaaaba", "abaaabaaBaa",
    "ABBa", "AbbabA", "AbAABAAABA", "AAAABAAABA", "aBA", "abaaabaaBAA", "abaaabaaabA",
    "aBBABa", "abaaababbb", "aabaaaba", "ababb", "BBBaba", "ABAAABAAABaa", "AABBBA", "aBB",
    "abb", "abaabbb", "aBBABAA", "abaabb", "ababbA", "BBBA", "BABA", "AABAAABA", "Abbaba",
    "BBBABA", "ABAAbbb", "BBBaaba", "BBAABA", "Baba", "abaaabaaBA", "bb", "aBBa",
    "aBAAABAAABA", "BBABAAABA", "abaab", "ABAAAbb", "ABAAABAA", "aabaaabaaaba", "aaabaaaba",
    "BBB", "aB", "abA", "aBBAB", "aBBAA", "aBAA", "b", "BBAAABA", "B", "aababbA",
    "aabAABAAABA", "babbA", "abaaabaaabAA", "aaa", "Abba", "AbA", "AAbAABAAABA", "Abbab", "A",
    "BBabaaaba", "Baaaba", "aaBa", "ABABBa", "abaaabaaB", "aBABBa", "ABa", "Baaba",
    "ABAAABAAABa", "AAA", "Aba", "Abaaabaaaba", "AbbA", "BBAABAAABA", "ABAAbb", "BABAAABA",
    "BAABA", "aBBA", "abaaabaaa", "ABAAABAAA", "abAABAAABA", "AABAAABAAABA", "Abbabaa", "BBa",
    "Ba", "ababbb", "AABa", "abaaabaa", "abaaabaab", "ABAAb", "abaaabaabb", "BABBa", "BB",
    "abbbaa", "ABAbbb", "Abaa", "AAbabbA", "ABAAABAAAB"
  ]

/-- Ordered 335-word list of `s297(-1, 3)` symmetric witness closure `U` matching
`s297_u335_univ2.cnf`. -/
def wordsS297U335 : List String := [
    "AABaab", "BBBabaaab", "abbabaaab", "BAAABAAAbAAAbAbb", "BAAbbaa", "BBababbabaaab",
    "BAAABABBAAAb", "bAAAbb", "BBAABABBaab", "BBaaabaaab", "BAAbbabbAbb", "BBBAbb",
    "BAAbabbabaaab", "BAAbbb", "BAAABABBABaabb", "BBAbaaab", "BAbbb", "BBBAAAbb",
    "BAAABBaaBBA", "BAAABAbbb", "BAAABABBABaab", "Abaaab", "BABBaab", "BAAbaaab",
    "BBAbabbabaaab", "BAAbbabbA", "BBAABBaab", "BAAbbAAbbb", "bb", "BBBaaab", "BAABBaab",
    "BBababaaab", "BAAABABBaab", "Baaabaaab", "BAAbbabAAbbb", "BBAAAbb", "BAbabaaab",
    "BAAABABBA", "BABaab", "BAAABabb", "BAAbbbbb", "ABaab", "BBBaab", "BAAAAbb", "BBBaBABBaab",
    "BBBaaaBaaabaaab", "BAAABAAAbAAA", "aBBABBaab", "BBBBaaabaaab", "BAAABABBABAAbb", "BaBaab",
    "BabaaaBaaabaaab", "AAbb", "BAAbbabaabb", "BBAbb", "BAAAbbb", "BBABaab", "AAABABBaab",
    "babbabaaab", "BAAbbabaabbb", "BAAbbaabb", "BAAABAAAbA", "BB", "BAAABab", "BAAABABBAAbbb",
    "BBaabbabaaab", "ababbabaaab", "BAAABABBAbbb", "BAAABaa", "BAAABABAb", "BAAABABAbb",
    "BAAba", "", "BAABaab", "BAAABABaabb", "BBAAbb", "BBBaababbabaaab", "BBaBaaabaaab",
    "BAAABABBABAbbb", "BAAABAAAbAAABAb", "BAbb", "BAAABABBa", "BBBababbabaaab", "BBAbabaaab",
    "BBaababbabaaab", "BAAABAAAbAAAbAb", "BBabbb", "BAAbba", "BBBAABABBaab", "BAAbaa", "BAAbb",
    "BAb", "BBBaaBABBaab", "BAAbAbb", "BAAbbAAbb", "BBaaabbb", "BAAABABaa", "BAAbbabaaabbb",
    "BBaBaab", "BBAAABABBaab", "BAAABABBABA", "BAAABABBaa", "BAbaaab", "BBAAbaaab",
    "AAbbabaaab", "BBaabbb", "Baaaab", "BBBaBaab", "BBAABaab", "BAAABAAAbAbbb", "BAAA",
    "BBAbbabaaab", "BAAABABAAb", "aaaBaaabaaab", "BAAbbabbbb", "BBBaBaaabaaab", "BAAbAbbb",
    "BAAABABBABAAb", "BBBBaaaBaaabaaab", "babaaaBaaabaaab", "Babbabaaab", "BBaBaaaBaaabaaab",
    "BAAABAAb", "BAAABAAbbb", "BAAbAAb", "BAAABaab", "abaaab", "BBaaab", "bbabbabaaab",
    "BBBaBBaab", "Baababaaab", "ABABBaab", "BAAbbabbAbbb", "abaaaBaaabaaab", "BBaBBaab",
    "BAAABAAAbb", "Baaab", "BAAABaabb", "BAAABABabb", "BAAbbaaa", "Baabbabaaab", "BBaabaaab",
    "BAAABAAAbAb", "BAAABABBAAbb", "BAAABABBAAb", "BAAb", "BAAbbaaab", "BAAABBaaBBAB",
    "BAAABAAAbAAABAB", "BAAAB", "Bababbabaaab", "Bab", "BAAABABBAAAbb", "BAAbabb", "ab",
    "BAAABAAbb", "b", "BAAbbabaa", "Abb", "AABABBaab", "AAbaaab", "BAAABa", "BAAABABBABabb",
    "AABBaab", "BBBBABBaab", "BAAABABB", "BBBaaBaab", "BBaaabb", "BAAABABAAbb", "babaaab",
    "BBBBBaab", "BBabb", "BAAABAAAbAAAbbb", "BAAABAAAbAAAbbbb", "BAAAAAb", "BBaaaB", "BBBBaab",
    "BAAABABBabb", "BBBAAABABBaab", "BAAbbAbbb", "BAAbbbb", "BBaaaab", "BAAbbabbbbb",
    "BAAABBaaBBAb", "baaab", "bAAABABBaab", "BAbbabaaab", "BAAABAAAbbb", "BAAbbabaaa",
    "BAAbbabaaabb", "aaab", "BAAABAAAbbbb", "BBaBABBaab", "BBaa", "Baaabbabaaab", "BaBBABBaab",
    "BAAABABBABaa", "aBaaaBaaabaaab", "BBAAbabaaab", "Baababbabaaab", "BaaaBaaabaaab", "AAAbb",
    "BAAbbabbb", "Ababaaab", "aaBaaabaaab", "BAAABABBAbb", "BAAbabaaab", "BAAbbabaaab",
    "BAAbbabaaaB", "BAAbbAbb", "BAAABAAAbAbb", "BAAABAAA", "aab", "BAAABABBABAbb",
    "BBaaBABBaab", "BAAABAbb", "bbabaaab", "BAAABABBABAA", "BAAbbab", "BBBaaaab", "BAAABABBab",
    "BBabbabaaab", "BBBaBaaaBaaabaaab", "Baab", "BBAAbbabaaab", "Ababbabaaab", "aabaaab",
    "BBBaBBABBaab", "BAAbAAbbb", "ABBaab", "BBaab", "BAAABAAAb", "BAAbbabAbb", "BBBab",
    "BBaabb", "BAAABABBABAb", "BAAbaab", "BBaaaBaaabaaab", "BaaBaab", "BBabaaab", "BBBABBaab",
    "BA", "BAAABABBABab", "BabbAAbbaaab", "BAAABABab", "BAAABAAAbAAAbb", "BBaaa",
    "BBaBBABBaab", "BAAbab", "BAAABAA", "BBBaabaaab", "BBBaaBBaab", "AAABBaab", "abbAAbbaaab",
    "BaaBABBaab", "BAAbbabb", "BBBaaabaaab", "BAA", "BaBaaabaaab", "Baaaaab", "BAAbbAAb",
    "BAAABABBAAAbbb", "BAAABABBABB", "BAAAbb", "BAAABABAbbb", "BAAABAAAbAAAbAbbb", "BaBABBaab",
    "BAAbbabAb", "BAAABABBaabb", "BBAAABBaab", "BAAbbabAAbb", "aBaaabaaab", "BAAABBaab",
    "BAAAAAbbb", "Bababaaab", "BAAABABaab", "BAAAAbbb", "BBaaBBaab", "BBaababaaab", "BAAbAAbb",
    "BBBabbabaaab", "BAAbbaab", "aababbabaaab", "BBBaababaaab", "BAAABABBAB", "BAAbbaba",
    "BAAbbAb", "AAbabaaab", "BBaaBaab", "BAAAAb", "BAAbbabaab", "BaBaaaBaaabaaab", "BAAABABa",
    "Abbabaaab", "BAAABABBABa", "BBBBBABBaab", "BAbabbabaaab", "BBaaaaab", "BBaaabbabaaab",
    "Baabaaab", "BaBBaab", "BBBababaaab", "BAAABAAAbAAAbA", "BAAbbabAAb", "BBBaabbabaaab",
    "BBAAbabbabaaab", "BAAAAAbb", "AAbabbabaaab", "BaaBBaab", "BAAABAB", "BBab",
    "BAAABAAAbAAABA", "BBBaaaaab", "BAAABABBAb", "Babaaab", "BAAABAAAbAAAb", "BAAABABBABAAbbb",
    "BAAbaabb", "BAAABABAAbbb", "BBABBaab", "BAABABBaab", "babbAAbbaaab", "BBa",
    "BBBaaabbabaaab", "BAAAb", "BAAbbabAbbb", "BAAABAb", "aaabaaab", "BAAABAAAbAA",
    "BAAbbaaabb", "BAAbAb", "BAAbbabbAb", "BBBAAbb", "BAAABA", "B"
  ]

/-- Ordered 173-word list of `A⁻¹A` for `m016(-2, 3)` matching `m46_diff173_f2.cnf`. -/
def wordsM46DiffL : List String := [
    "AbAAbAAbAAAbAAbAA", "AbAAAbAAbAAbAAAbA", "aBa", "AbAAbAAAbAAbAAAbAAbAAbAA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAA", "AbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA",
    "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbA", "AbAAbAAAbAAbAAbAAAbAAbAA", "aBaaBaaBaaBaaaBa",
    "aBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "AbAAbAAAbAAbAA", "aBaaBaaBaaaBaaBaaaBa",
    "aBaaaBaaBaaBaaBaaBaaaBaaBaaaBa", "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAbAAAbAAbAAAbAAbAAbAAAbA", "aBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa",
    "AbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAAbAAbAAAbAAbA",
    "aaBaaBaaBaaBaaBa", "AbAAbAAbAAbAAbAAAbAAbAAAbAAbA", "aaBaaBaaaBaaBaaBa",
    "aaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBa", "aBaaBaaBaaaBaaBaaaBaaBaaBa",
    "aBaaaBaaBaaaBaaBaaBaaBa", "aaBaaBaaaBaaBaaBaaBaaBa", "AbAAAbAAbAAAbA", "AbAAbAAAbAAbA",
    "AbAAbAAbAAbAAAbAAbAA", "aBaaaBaaBaaBaaBaaBa", "AbAAbAAbAAbAAbAAAbAAbAAAbA",
    "aaBaaBaaBaaBaaBaaaBaaBaaaBaaBa", "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA",
    "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAA", "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbA",
    "aaBaaBaaaBaaBaaBaaBaaBaaaBa", "aBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBa",
    "AbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA", "AbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "aaBaaBaaBaaBaaBaaaBa", "AbAAAbAAbAAAbAAbAAbAAbAAbAA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAA",
    "aBaaBa", "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbA", "AbAAbAAAbAAbAAAbAAbAAbAAbA",
    "aBaaBaaBaaBaaaBaaBaaaBaaBa", "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbA", "aaBaaBaaaBaaBaaBaaBa",
    "aBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBa", "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAA", "aBaaaBaaBaaBa",
    "aBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBa", "aBaaaBaaBaaBaaBa",
    "AbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "aBaaaBaaBaaBaaBaaBaaaBaaBa", "AbA",
    "AbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAbAAbAAAbAAbAAAbAAbA", "AbAAAbAAbAAAbAAbAAbA",
    "aaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aBaaBaaBa", "aBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBa",
    "aBaaBaaaBaaBaaaBaaBaaBaaBa", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAA", "AbAAbAA",
    "AbAAbAAAbAAbAAAbAAbAAbA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbA",
    "AbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAbAAbA", "AbAAbAAAbA",
    "aBaaaBaaBaaaBaaBaaBa", "AbAAbAAbAAbAAAbA", "aaBaaBaaBaaaBaaBaaaBaaBaaBa",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbA", "AbAAAbAAbAAAbAAbA", "",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA", "AbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA",
    "aaBaaBaaaBaaBaaBaaBaaBaaaBaaBa", "AbAAAbA", "AbAAAbAAbAAbAAbAAbAAAbA",
    "aaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa",
    "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAA", "aBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBa",
    "aBaaaBaaBaaBaaBaaBaaaBa", "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAbAAbAAbAAbAA", "AbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA",
    "aBaaBaaBaaBaaaBaaBaaaBaaBaaBa", "aBaaaBaaBaaaBaaBaaBaaBaaBa", "AbAAAbAAbAAbAA",
    "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAAbAAbAAbAA", "aBaaBaaBaaaBa",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbA", "AbAAAbAAbAAAbAAbAAbAAAbA",
    "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA", "AbAAAbAAbAAAbAAbAAbAA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAbAAbAA",
    "AbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA", "AbAAbAAbAAbAAbAAAbA",
    "aBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBa", "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA",
    "AbAAbAAbAAAbA", "AbAAbAAAbAAbAAbAAbAAbAA", "AbAAbAAbAAbAAbAAAbAAbAA",
    "AbAAbAAbAAbAAAbAAbAAAbA", "AbAAAbAAbAAbAAbAAbAA", "AbAAbAAbAA", "AbAAAbAAbAA",
    "aaBaaBaaBaaBa", "AbAAAbAAbAAbAAbAAbAAAbAAbAAAbA", "AbAAAbAAbA",
    "aBaaaBaaBaaaBaaBaaBaaBaaBaaaBa", "AbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAAbAAbAAbAAAbAAbAAAbA", "AbAAbAAAbAAbAAbAAAbA",
    "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbA", "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAA",
    "AbAAAbAAbAAbAAbAAbAAAbAAbAA", "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbA", "AbAAbAAbA",
    "AbAAbA", "aBaaBaaBaaBa", "AbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "aaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBa", "aBaaBaaaBaaBaaaBaaBaaBaaBaaBa",
    "AbAAbAAAbAAbAAAbA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAAbA",
    "AbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA", "aaBaaBaaBaaBaaBaaaBaaBaaaBa", "AbAA",
    "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAbAAAbAAbAAAbA",
    "AbAAAbAAbAAbAAbA", "AbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbA",
    "AbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA", "AbAAbAAbAAAbAAbAAAbAAbAAbA",
    "AbAAbAAAbAAbAAbA", "AbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbA", "aaBaaBaaaBaaBaaBaaaBaaBaaaBaaBaaBa",
    "aBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBa", "aaBaaBaaBa",
    "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAA",
    "AbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA",
    "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA", "aBaaBaaBaaaBaaBaaaBaaBa",
    "AbAAAbAAbAAAbAAbAAbAAbA", "aBaaaBaaBaaBaaaBaaBaaaBaaBaaBa", "AbAAAbAAbAAbA",
    "AbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAA", "AbAAbAAAbAAbAAbAAbAAbAAAbA",
    "AbAAbAAbAAAbAAbAAAbAAbA", "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "aBaaBaaBaaaBaaBa", "aBaaBaaBaaBaaaBaaBa", "aBaaaBaaBaaaBaaBaaBaaaBaaBaaaBaaBaaBa",
    "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbA", "AbAAbAAAbAAbAAbAAbA", "aaBaaBaaBaaBaaBaaaBaaBa",
    "AbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA", "AbAAAbAAbAAbAAAbAAbAA",
    "AbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbA",
    "AbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbA", "aBaaBaaaBaaBaaaBaaBaaBa",
    "AbAAbAAbAAbAAAbAAbAAAbAAbAAbAA", "aBaaBaaBaaBaaaBaaBaaaBa",
    "aBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBa"
  ]

/-- Ordered 173-word list of `BB⁻¹` for `m016(-2, 3)` matching `m46_diff173_f2.cnf`. -/
def wordsM46DiffR : List String := [
    "ABaaBaaBa", "aBa", "bA", "abAAbAAbbA", "AbbAAbAAbbA", "aBaaBB", "aBBaaBaaBa", "abAAbA",
    "BaaBaaBa", "ABaaBaaBBa", "AbABaaBa", "aBB", "AbAABaaBaaBBBa", "AbAbbA", "aBBaaBaaBBaaBa",
    "AbABa", "aBBA", "abAAbAAba", "aBBa", "aBaaBaaB", "AbbAAbAAbaaBa", "bAAbAAb",
    "AbAAbAAbAAbaBa", "aBBaaBaaBB", "AbAAbAAba", "BaaBaaB", "BaaBaaBaaBa", "AbAABaaBaaBBaBa",
    "aBaaBaBa", "aBaaBBaaBa", "AbAAbAAbAAbbA", "AbAABaaBaaBa", "AbbAAbAAb", "BaaBaaBaBa", "aB",
    "AbAABaaBaaBA", "aBBaaBaaBaaBa", "AbAABBa", "AbABaaBaaBB", "aBaaBaaBBaaBa", "Ba", "aBaaBa",
    "AbABaaBaaBaaBa", "AbABaaBaaBBaBa", "abAAbAAbA", "AbbAAbAAbA", "BA", "ABBa",
    "AbAAbAAbaaBa", "AbABBa", "aBaaBaaBBBa", "AbA", "AbAABa", "BBa", "aBaaBA", "AbABaaBaaBaBa",
    "aBaaBaaBa", "AbAbAAbAAbbA", "ABaaBaaBBaBa", "abAAbAAbaaBa", "AbAbAAbAAbaBa", "AbAABaBa",
    "AbABaaBaaB", "BaaBaaBB", "abbA", "aBA", "abAAbAAb", "AbAAbAAbaBa", "bbA", "aBBaaBaaBBA",
    "bAAbAAbbA", "AbAAbAAbAAbA", "bAAbAAbaBa", "AbAABaaBaaBB", "aBBaaBaaBBa", "AbAAbAAbAAba",
    "BaaBaaBBA", "ABaBa", "AbAbA", "aBaaBBa", "", "ABaaBaaBBA", "AbAAbAAbbA", "aBaaBaaBBaBa",
    "AbAB", "AbABA", "AbAAbAAbAAbaaBa", "AbAAbbAAbAAb", "aBaBa", "AbAAbbAAbAAbA",
    "AbAbAAbAAbaaBa", "AB", "AbAABaaBaaBaaBa", "AbAbAAbAAba", "AbbAAbAAba", "AbAbAAbA",
    "BaaBaaBBaaBa", "AbABaaBaaBBa", "bAAbA", "bAAbAAbaaBa", "AbbA", "aBBaaBaaBBaBa",
    "AbAAbAAb", "ABaaBaaBA", "ABaaBaaBaBa", "AbAbAAbAAb", "AbAAbbA", "AbAbAAbAAbA", "aBaaBBA",
    "BaaBaaBBa", "AbAAbAAbAAb", "AbABaaBaaBBA", "AbAABaaBa", "AbAABA", "bAAbAAba",
    "AbAABaaBaaB", "AbAAbbAAbAAbaBa", "ABaaBaaB", "AbAAbbAAbAAbaaBa", "aBBBa", "bAAbAAbA",
    "AbABaaBaaBA", "aBaaBBBa", "AbAAbAAbA", "AbAAB", "aBaaBaaBB", "AbAAbA", "AbABaBa",
    "aBaaBaaBaaBa", "ABaaBaaBBaaBa", "aBaaBaaBaBa", "aBBaaBa", "AbbAAbAAbaBa", "abAAbAAbaBa",
    "AbAABaaBaaBBaaBa", "AbABaaBaaBBaaBa", "aBaaBaaBBa", "AbAA", "ABaaBa", "aBaaBaaBA",
    "AbABaaBaaBBBa", "aBaaBaaBBA", "AA", "ABA", "AbAABaaBaaBaBa", "AbAAA", "aBBaaBaaBA",
    "AbbAAbA", "B", "abA", "aBaaB", "ABaaBaaBaaBa", "aBBaBa", "AbAABaaBaaBBa", "ABa",
    "BaaBaaBBBa", "ABaaBaaBBBa", "aBBaaBaaBBBa", "BaBa", "AbABaaBaaBa", "A", "aBBaaBaaB",
    "AbAAbbAAbAAba", "AbAABaaBaaBBA", "BaaBaaBBaBa", "AbAAbbAAbA", "BaaBaaBA", "aBaaBBaBa",
    "ABaaBaaBB", "BaaBa", "AbAAbbAAbAAbbA", "aBBaaBaaBaBa", "AbbbA"
  ]

/-- Ordered 101-word list of `A⁻¹A` for `m003(-4, 3)` matching `m3_diff101x277_f2.cnf`. -/
def wordsM3DiffL : List String := [
    "BABAABaBA", "AbAAbAbaaBAAbABaBA", "AABaBaaBa", "AbAbabAbaBa", "abAbAABaBA",
    "AbABaabAbaBa", "AbAbabAABaBaaBa", "aBABaBaaBa", "AbAA", "abab", "AbABaBBa", "ab",
    "AbABaBABA", "AbA", "aBa", "AbABaBAAbaBa", "aBaBAAABaBaaBa", "BABA", "abAbaBaabAbABaBA",
    "aaBa", "abAbaBa", "AbAbAbaBa", "ababAbABaBA", "AbAABaab", "abAbaaaBa", "ababAABaBaaBa",
    "abAbaBaBAAbaBa", "BaBa", "AbAAbAbaaabAbABaBA", "AbABaabAbAABaBA", "BA",
    "AbABaBAAABaBaaBa", "AbAABaabAbaBa", "abAbaBABaBaaBa", "AbAAbAbaaab", "BAAbABaBA",
    "abAbaBaBAABaBA", "abAbaabAbaBa", "BAAABaBaaBa", "AbAbAbaaBa", "BABaBa", "AbABaBAAbABaBA",
    "", "AbAbabAbABaBA", "Abb", "AbAABa", "abAbaBaabAABaBaaBa", "BABBa", "AbABaabAbABaBA",
    "abAbaBaabAbAABaBA", "abAbaBaBABA", "ababAbaBa", "abAbaab", "abAbaBaBaBa", "AbaBa",
    "AbABaabAbA", "AbAAABaBA", "aBaBAAbABaBA", "BaBA", "AbAAbAbaaBAAbaBa", "aBaBAAbaBa",
    "aBaBABA", "abAbaBaab", "AbAAbAbaaabAbaBa", "abAbaabAbABaBA", "abAbaabAABaBaaBa", "AbABa",
    "AbAAbAbaaBABA", "AbABaabAABaBaaBa", "aBaBABAABaBA", "AbABaab", "abAbaBaabAbA", "abAbaaBa",
    "AbAbAABaBaaBa", "AbAAbAbaaBAAABaBaaBa", "AbAbAbABaBA", "abAbaaBaBAAbABaBA", "AbAABaBA",
    "AbABaBA", "BBa", "aBaBAAbaaBa", "AbABaBaBa", "aBaBA", "BAABaBA", "AbAABaabAbABaBA",
    "abAbaBaBAAABaBaaBa", "abAbaBaBBa", "AbAAbAbaaabAABaBaaBa", "abAbaBaBA",
    "AbAABaabAABaBaaBa", "abAbA", "abAbaaBaBA", "abAbaBaBAAbABaBA", "abAbaaBaBABA", "BAAbaBa",
    "AbAb", "abAbaBaabAbaBa", "BAAbaaBa", "abAbaaBaBAAbaBa", "abAbaaBaBAAABaBaaBa", "AbaaBa"
  ]

/-- Ordered 277-word list of `BB⁻¹` for `m003(-4, 3)` matching `m3_diff101x277_f2.cnf`. -/
def wordsM3DiffR : List String := [
    "AbAABaBAAAb", "AbAABBaBA", "BAbAABaBab", "AbAABaBAAAABaBa", "abAbaBAABaBa", "BabABaBA",
    "AbAbaaa", "BAbAbaaBAb", "AbabAbaaBa", "BBaBa", "abAbAAAbab", "abAbaBabAbaaBa", "bAbaa",
    "AbAABaBaBa", "BAbAbaaBAbABaBA", "AbAAbab", "BabAbaaBa", "AbAABaBaabAbaaBa", "a",
    "abAbbaa", "BBaBA", "BaBaBA", "AbAABaBaaaabAbaaBa", "AbAbABa", "aabAbaaBa",
    "AABaBaabABaBA", "AbAABaBAAABaBa", "abAbaBabAbaa", "BABaaaaabAbaaBa", "AbAbbABaBA",
    "AbAABaBabABaBA", "Abbab", "AABaBAAbAbaa", "AABaBabABaBA", "abAbaBAAbAbaa", "AbAbabAbaaBa",
    "BABBaBa", "AABaBaaBaBA", "ab", "ABaBa", "AbAABaBaBaBa", "abAbaBAAbAbaaBa", "abAbAbAbaa",
    "abAbaBab", "AABaBA", "BABaaab", "aa", "abAbAbABaBA", "AABaBAAbAABaBab", "AABaBaBa",
    "abAbAAbAbaaBa", "BAbAbaaBaa", "AbAABaBAAAAbab", "abAbaBBa", "AbAbAbAbaa", "BAbab",
    "AAbABaBA", "AABaBaBaBA", "AbaaaabAbaaBa", "abAbaB", "AbAbb", "AbAbbab",
    "AbAABaBaabAABaBab", "AABaBaaa", "AbAbaabABaBA", "abAbaBabABaBA", "AbAABaBa", "BAAAbab",
    "Abaab", "AbAABaBABaBa", "BAbAbaaBAAAbab", "abAbaBa", "AABaBab", "BAbAbaaBAABaBa",
    "AbaaBa", "abAbAbAbaaBa", "AbaabAbaa", "B", "AbAABaab", "AABaBaaaabAbaaBa", "BAb",
    "abAbaBAAAbab", "AbAbAAbab", "abAbaa", "abAbAbab", "bAABaBab", "AbAbaaBaBA",
    "AbAABaBAAAAAbab", "BAbAbaa", "AbAbaabAbaa", "abAbbAbaaBa", "AbAABaBab", "BABabABaBA",
    "BAABaBa", "BABaaaa", "BA", "AbAABaBAAbab", "AABaBAbABaBA", "abAbaBaa", "BaabAbaaBa",
    "AbAABaBBa", "AABaBaab", "AbAbaaaabAbaaBa", "BAbAbaaBaabAABaBab", "AbAbaabAABaBab",
    "AbAABaB", "AbAbaBa", "AAABaBa", "BAAABaBab", "abAbaaabAbaaBa", "AABaBaBaBa", "abAbaBAABa",
    "AbAbaabAbaaBa", "AbAbAABaBab", "AbAABaBAABaBa", "AbAABaBABa", "abAbAbAABaBab",
    "BAAbAbaaBa", "BAAbab", "AbAba", "abAbAABa", "AbAbAbaaBa", "BAbAbaaBaaBaBA",
    "abAbaBaabAbaaBa", "abAba", "AABaBaabAABaBab", "AbaabABaBA", "AAAbAbaaBa", "BAbAbaaBABaBA",
    "AbAABaBAAbAbaaBa", "", "abAbaBAb", "AbAABaBaa", "AbAABaBABaBA", "AABaBABaBA", "AbAbAbaa",
    "AbAbbAABaBab", "Abb", "AbAABa", "AbAABaBAAAAbAbaaBa", "BABAbab", "BABaaabABaBA", "BABBa",
    "BAABa", "AABaBAABaBa", "BABaaabAbaa", "abAbaBaaabAbaaBa", "BABabab", "abAbAAbAABaBab",
    "abAbaBabAABaBab", "AbAABaBaabABaBA", "AAbab", "abAbaBABa", "BAbAbaaBaabAbaa",
    "AABaBAAbAbaaBa", "AbAABaBaaBaBA", "AAbAABaBab", "BAAbAABaBab", "AbAbAbAABaBab", "Abaaa",
    "BAbAbaaBaabABaBA", "AABaBAAAbab", "AbAABaBAAAAbAbaa", "AbAABaBBaBa", "AbAbbAbaaBa", "AA",
    "AABaB", "abAbaBAAbab", "AbAABaBAABa", "BAbAbaaBaBa", "BaaabAbaaBa", "AbAbABaBa",
    "bAbaaBa", "AAb", "AAbAbaaBa", "Baa", "AbaBa", "AAAbAABaBab", "AbAABaBAAABa", "BaBA",
    "AbAbAbAbaaBa", "AbAABaBAAAAbAABaBab", "abAbaBABaBA", "abAb", "abAbabAbaa",
    "AbAABaBAAABaBA", "BABaaBa", "AbABa", "abAbABaBA", "BAbAbaaab", "BAbABaBA", "AbAABaBAbab",
    "AbaBaBa", "abAbaBABaBa", "AABaBaa", "AbAABABaBab", "AbAABaBaaa", "abAbbaaBa",
    "BAbAbaaBAAbAbaaBa", "BABab", "BBa", "Aba", "abAbabAbaaBa", "AbAABaBAAAABa", "Bab",
    "AAAbAbaa", "AbAbaBaBa", "BabAABaBab", "abAbabABaBA", "Ab", "AbAABaBAAAbab", "ABa",
    "abAbab", "AbAbaaBa", "BABaa", "AbaabAbaaBa", "BAbAbaaBaBaBA", "BabAbaa", "AbAABaBaab",
    "BAAbaa", "BAAbAbaa", "BAbAbaaBaab", "AABaBaabAbaa", "BAbAbaaBaaa", "A", "abAbAb",
    "abAbaBaBA", "abAbabAABaBab", "BAbAbaaBabABaBA", "BABaBA", "AbaaBaBA", "AABaab",
    "BAbAbaaBaBaBa", "bABaBA", "abAbaBBaBA", "AAbAbaa", "BABa", "AbAABaBaabAbaa", "abAbaBAbab",
    "AbAbaab", "AbAABaBAbABaBA", "AbABaBa", "AbAABaBAb", "BABaabAbaaBa", "abAbAAbAbaa",
    "BAbAbaaBaaaabAbaaBa", "AbAABaBAA", "BABaaabAABaBab", "BABaaBaBa", "abAbaBAbABaBA",
    "AbbABaBA", "BABaaaBaBA", "AbAABaBBaBA", "BABaBaBA", "BABaaabAbaaBa", "b",
    "BAbAbaaBAAbAbaa", "BAbAbaaBAAbAABaBab", "BAbAbaaB", "BAAbaaBa", "abAbAABaBa", "AABaBAb",
    "AbAABaBaBaBA", "Ba", "AbAbbAbaa", "abAbaBAAbAABaBab", "BAbAbaaBAABa", "BAbAbaaBa",
    "abAbaBBaBa", "AbaabAABaBab", "AAAAbab", "AAABa", "AABaBAABa", "abAbaBaBaBA", "abAbABaBab",
    "AbAABaBAAAbABaBA", "Abaa"
  ]

/-- Ordered 79-word list of `m017(-4, 3)` symmetric witness closure `U`. -/
def wordsM96U79 : List String := [
    "", "ABBAABBBa", "ABBAABBBBBAABBBa", "a", "BBAABBBa", "BBAABBBBBAABBBa",
    "BBAABBBBBAABBBBBAABBBa", "BBAABBBBBAABBBBBAABBBBBAABBBa",
    "BBAABBBBBAABBBBBAABBBBBAABBBBBAABBBa", "BBAABBBBBAABBBBBAABBBaa",
    "BBAABBBBBAABBBBBAABBBaBBAABBBa", "BBAABBBBBAABBBBBAABBBaBBAABBBBBAABBBa",
    "BBAABBBBBAABBBBBAABBBaaa", "BBAABBBBBAABBBBBAABBBaaBBAABBBa",
    "BBAABBBBBAABBBBBAABBBaabbbaabbaa", "BBAABBBBBAABBBBBAABBBaabbbaabbaBBAABBBa",
    "BBAABBBBBAABBBBBAABBBaabbbaabbaBBAABBBBBAABBBa", "BBAABBBBBAABBBBBAABBBaabbbaabbaaa",
    "BBAABBBBBAABBBBBAABBBaabbbaabbaaBBAABBBa",
    "BBAABBBBBAABBBBBAABBBaabbbaabbaaBBAABBBBBAABBBa", "BBAABBBBBAABBBBBAABBBaabbbaabbaaaa",
    "BBAABBBBBAABBBBBAABBBaabbbaabbaaaBBAABBBa", "AAABBAA", "AAABBAAAAABBAA", "Aba",
    "AbAABBAA", "AbAABBAAAAABBAA", "AbAABBAAAAABBAAAAABBAA", "AbAABBAAAAABBAAAAABBAAAAABBAA",
    "AbAABBAAAAABBAAAAABBAAAAABBAAAAABBAA", "AbAABBAAAAABBAAAAABBAAAba",
    "AbAABBAAAAABBAAAAABBAAAbAABBAA", "AbAABBAAAAABBAAAAABBAAAbAABBAAAAABBAA",
    "AbAABBAAAAABBAAAAABBAAAbba", "AbAABBAAAAABBAAAAABBAAAbbAABBAA",
    "AbAABBAAAAABBAAAAABBAAAbbaaabbaaba", "AbAABBAAAAABBAAAAABBAAAbbaaabbaabAABBAA",
    "AbAABBAAAAABBAAAAABBAAAbbaaabbaabAABBAAAAABBAA", "AbAABBAAAAABBAAAAABBAAAbbaaabbaabba",
    "AbAABBAAAAABBAAAAABBAAAbbaaabbaabbAABBAA",
    "AbAABBAAAAABBAAAAABBAAAbbaaabbaabbAABBAAAAABBAA", "AbAABBAAAAABBAAAAABBAAAbbaaabbaabbba",
    "A", "Abbbaabb", "Abbbaabbbbbaabb", "Abbbaabbbbbaabbbbbaabb",
    "Abbbaabbbbbaabbbbbaabbbbbaabb", "Abbbaabbbbbaabbbbbaabbbbbaabbbbbaabb",
    "AAbbbaabbbbbaabbbbbaabb", "AbbbaabbAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbbbbaabbAbbbaabbbbbaabbbbbaabb", "AAAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbAAbbbaabbbbbaabbbbbaabb", "AABBAABBBAAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbABBAABBBAAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbbbbaabbABBAABBBAAbbbaabbbbbaabbbbbaabb", "AAABBAABBBAAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbAABBAABBBAAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbbbbaabbAABBAABBBAAbbbaabbbbbaabbbbbaabb", "AAAABBAABBBAAbbbaabbbbbaabbbbbaabb",
    "AbbbaabbAAABBAABBBAAbbbaabbbbbaabbbbbaabb", "ABa", "aabbaaBa", "aabbaaaaabbaaBa",
    "aabbaaaaabbaaaaabbaaBa", "aabbaaaaabbaaaaabbaaaaabbaaBa",
    "aabbaaaaabbaaaaabbaaaaabbaaaaabbaaBa", "ABaaabbaaaaabbaaaaabbaaBa",
    "aabbaaBaaabbaaaaabbaaaaabbaaBa", "aabbaaaaabbaaBaaabbaaaaabbaaaaabbaaBa",
    "ABBaaabbaaaaabbaaaaabbaaBa", "aabbaaBBaaabbaaaaabbaaaaabbaaBa",
    "ABAABBAAABBaaabbaaaaabbaaaaabbaaBa", "aabbaaBAABBAAABBaaabbaaaaabbaaaaabbaaBa",
    "aabbaaaaabbaaBAABBAAABBaaabbaaaaabbaaaaabbaaBa", "ABBAABBAAABBaaabbaaaaabbaaaaabbaaBa",
    "aabbaaBBAABBAAABBaaabbaaaaabbaaaaabbaaBa",
    "aabbaaaaabbaaBBAABBAAABBaaabbaaaaabbaaaaabbaaBa", "ABBBAABBAAABBaaabbaaaaabbaaaaabbaaBa"
  ]

end SatLift.Instances
