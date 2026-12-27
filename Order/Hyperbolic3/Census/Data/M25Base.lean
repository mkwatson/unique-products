/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec

/-!
# Shared Witness-Table Header for Census ID 25 `m006(1,3)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M25`.
-/

@[expose] public section

namespace Classify.Data.M25Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M25`. -/
def rep : SL2ModRep 2 :=
  ⟨500000009, [⟨0, 500000008, 1, 8560365⟩,
    ⟨1, 372446248, 372446248, 152385815⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..39`). -/
def aSlice0 : List (Word 2) :=
  [[a, a, a, b, a, a, a], [A, A, B, A, A], [], [b], [B, a, a, a, b, b], [a, b, a, a, a, B],
   [B, A], [b, A, b, b], [B, A, A, A, b], [A, B, A, A], [A, b, b], [A, B, B, a],
   [a, a, a, b, a], [A, A, A, B, A], [b, a, a, a], [B, B, a], [a, b, b], [a, b, a, a, a],
   [A, B, A, A, A], [b, b, a, a, a, B], [B, A, A, A], [a, b], [B], [b, b],
   [A, b, A, A, A, B, A], [b, A, A, A, B, A], [A, A, A, B, B], [A, A, B, A, A, A],
   [a, b, a, a, a, B, a], [a, a, b, a, a, a], [B, a, B, B, a], [b, b, a, a, a, B, a],
   [a, a, b, a, a], [b, b, a, a, a], [a, b, a, a], [A, A, B, B], [a, a, b], [B, a, a, a, b],
   [B, B, a, B], [b, a, a]]
/-- Row-slice 1 of `supportA` (rows `40..78`). -/
def aSlice1 : List (Word 2) :=
  [[a, b, b, A], [b, a, a, a, B, a], [a, a, b, b], [B, A, A, A, b, A], [b, b, A], [A, B],
   [b, b, A, b], [A, B, A], [b, A, b, b, A, b], [a, B, B, a, B], [b, A, A, A, B],
   [A, A, B, A], [b, A, b, b, A], [A, B, A, A, A, b], [B, B], [a, b, a], [a, B, B, a],
   [B, a, a, a, b, a], [b, a], [B, B, A, A], [A, A, B], [a, a, a, b], [b, A, A, A, B, B],
   [B, a, B, B, a, B], [a, B, B], [A, B, A, A, A, b, A], [A, B, B], [A, A, A, B], [B, A, A],
   [A, b, b, a], [a, B, a, a, a, b], [b, b, a, a], [A, b, A, A, A, B], [B, B, A, A, A],
   [a, a, a, b, a, a], [A, A, A, B, A, A], [b, A, A, A, B, A, A], [a, a, a, b, b], [a, a, b, a]]
/-- Row-slice 2 of `supportA` (rows `79..85`). -/
def aSlice2 : List (Word 2) :=
  [[A, b, b, A], [B, B, A, A, A, b, A], [A, b, b, A, b], [B, B, A, A, A, b], [b, a, a, a, B],
   [B, a, B, B], [A, A, A, B, A, A, A]]

/-- Sorted left support `A` (`86` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1 ++ aSlice2

/-- Chunk 0 of `supportB`. -/
def supportBPart0 : List (Word 2) :=
  [[a, a, a, b, a, a, a], [A, A, B, A, A], [a], [], [b], [a, a, b, b, a, a],
   [a, a, b, a, a, a, b], [A], [b, A, b], [A, A, b, A], [A, B, A, A, A, B],
   [a, b, a, a, a, B], [B, A], [B, A, A, A, b], [A, B, A, A], [B, A, A, A, B, A],
   [A, A, B, A, A, B], [A, A, A, b, A, b], [A, B, B, a], [A, B, B, A, A], [a, a, a, b, a],
   [b, A, b, A], [A, A, A, B, A], [a, b, a, a, b], [b, a, a, a], [a, b, b, a, a], [B, B, a],
   [a, b, b], [A, A, A, b, A], [a, b, a, a, a], [A, b, A, b], [A, A, b], [a, a, B],
   [A, B, A, A, A], [a, a, a, B, a, B], [B, A, A, A], [B, a], [a, b], [b, A], [A, b, A, b, A],
   [B], [b, b], [a, b, b, a], [B, a, B], [a, a, a, B, a, B, a], [B, A, A, A, B],
   [A, A, B, A, A, A], [a, b, a, a, a, B, a], [a, a, b, a, a, a], [a, a, b, a, a]]

/-- Chunk 1 of `supportB`. -/
def supportBPart1 : List (Word 2) :=
  [[A, b, A], [B, B, A], [a, b, a, a], [b, a, a, a, b], [a, B, a, B, a, a, a], [A, A, B, B],
   [b, A, b, A, A, A], [B, a, B, a], [a, a, b], [B, B, a, B], [b, a, a], [a, B, a, B],
   [a, b, b, A], [b, a, a, a, B, a], [a, a, b, a, a, b], [a, a, b, b], [B, A, A, A, b, A],
   [B, a, B, a, a, a], [b, b, A], [A, A, b, A, b], [A, A, B, B, A], [A, B], [b, b, A, b],
   [a, a, B, a, B], [a, a, b, b, a], [A, B, A], [b, a, a, b], [A, A, A], [A, A, B, A],
   [a, b, a, a, a, b, a], [b, A, b, A, A], [A, B, A, A, A, b], [B, B], [A, A], [B, A, A, B],
   [a, b, a], [A, A, B, B, A, A], [B, a, B, a, a], [a, a, B, a, B, a, a], [a, a, B, a],
   [b, a], [a, B], [A, b], [B, B, A, A], [a, B, a, B, a, a], [a, b, a, a, a, b], [A, A, B],
   [a, a, a, b], [b, b, a], [a, a, b, a, a, a, B]]

/-- Chunk 2 of `supportB`. -/
def supportBPart2 : List (Word 2) :=
  [[A, B, B], [A, B, A, A, B], [A, A, A, b], [A, A, A, B], [a, a, a, B, a],
   [a, a, B, a, B, a], [b, a, a, a, b, a], [B, A, A], [b, b, a, a], [A, b, A, b, A, A],
   [a, a, a, B], [a, a, a, b, a, a], [A, A, A, B, A, A], [a, a, a, b, a, a, b], [a, a, b, a],
   [A, A, A, b, A, b, A], [A, A, b, A, b, A], [A, A, A, B, A, A, B], [b, a, a, a, B],
   [a, a, a], [a, B, a, B, a], [A, A, A, B, A, A, A], [A, B, B, A], [a, B, a], [a, a]]

/-- Sorted right support `B` (`125` words). -/
def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1 ++ supportBPart2

/-- Chunk 0 of `idDict`. -/
def idDictPart0 : List (Word 2 × RewriteScript) :=
[
  ([], []),
  (
    [A, A, A, A, A, A, B, A, A, A, B, A, A, A, b, A, A, A, A, b, A, b, A, A, A, B],
    [rf 3 1 11, rf 0 1 7]),
  ([A, A, A, A, A, B, A, A, A, B, A, A, A, b, A, B, a, B, a, B, B], [rf 2 1 11, rf 0 0 2]),
  ([A, A, A, B, A, A, A, B, A, A, A, b, A, b], [rf 0 1 11]),
  ([A, A, A, B, A, A, A, B, A, A, A, b, A, A, A, B, B, a, B, a, B], [rf 0 1 11, rf 0 0 3]),
  (
    [A, A, A, A, A, A, B, A, A, A, B, A, A, A, b, A, A, A, A, B, A, A, A, b, A, b],
    [rf 3 1 11, rf 0 1 11]),
  ([A, A, B, B, a, B, a, B, B], [rf 0 0 2]),
  (
    [A, A, A, A, A, A, B, A, A, A, B, A, A, A, b, A, A, A, A, B, A, A, B, B, A, A, B],
    [rf 3 1 11, rf 0 1 11, rf 0 0 8]),
  ([A, A, A, B, A, A, A, B, A, A, B, B, A, A, B], [rf 0 1 11, rf 0 0 8]),
  ([A, A, A, B, A, B, B, A, A, B, B, a, B, A, B, A, A, A, b, A, b], [rf 5 0 4, rf 0 1 11]),
  ([A, A, A, B, A, A, A, b, A, b, A, B, B, A, A, B, B, a, B, A, B], [rf 0 1 7, rf 2 0 5]),
  ([A, A, B, B, a, B, B, B, a, B, a, B, B, A, B, B], [rf 6 0 0, rf 0 0 2]),
  ([A, A, B, B, a, B, A, B, B, a, B, a, B, B, B, B], [rf 6 0 1, rf 0 0 2]),
  ([A, A, A, B, A, A, A, B, A, B, B, A, A, B, B, a, B, A, b, A, b], [rf 9 0 4, rf 0 1 11]),
  ([A, A, A, B, A, A, A, b, A, b, A, A, B, B, A, A, B, B, a, B, B], [rf 0 1 7, rf 1 0 5]),
  ([A, A, A, B, A, A, B, B, A, A, B, B, a, B, B, A, A, A, b, A, b], [rf 6 0 4, rf 0 1 11]),
  ([A, A, A, A, b, A, b, A, A, A, B, A, A, A, A, b, b, a, a, b, b], [rf 1 1 3, ri 0 0 5]),
  ([A, A, A, b, b, a, a, b, b, A, B, a, B, a, B, B], [ri 2 0 3, rf 0 0 2]),
  ([A, A, A, B, B, a, B, a, B, A, b, b, a, a, b, b], [rf 1 0 2, ri 0 0 5]),
  ([A, A, A, A, B, A, A, A, b, A, b, A, A, A, A, b, b, a, a, b, b], [rf 1 1 7, ri 0 0 5]),
  (
    [A, A, A, A, B, A, A, B, B, A, A, B, A, A, A, A, b, b, a, a, b, b],
    [ri 15 0 3, rf 7 0 4, rf 1 1 7]),
  ([A, A, A, B, A, A, A, b, A, b, A, B, a, B, B, A, A, B, B, A, B], [rf 0 1 7, rf 2 0 7]),
  ([A, A, A, B, A, A, A, b, A, b, A, A, B, a, B, B, A, A, B, B, B], [rf 0 1 7, rf 1 0 7]),
  ([A, A, B, B, A, B, B, a, B, a, B, B, B, a, B, B], [rf 4 0 1, rf 0 0 2]),
  ([A, A, A, B, A, A, A, B, A, A, B, a, B, B, A, A, B, A, b], [rf 0 1 11, rf 2 0 8]),
  ([A, A, B, B, B, B, a, B, a, B, B, A, B, a, B, B], [rf 4 0 0, rf 0 0 2]),
  ([A, A, A, B, A, A, B, a, B, B, A, A, B, B, B, A, A, A, b, A, b], [rf 6 0 6, rf 0 1 11]),
  ([A, A, A, B, A, B, a, B, B, A, A, B, B, A, B, A, A, A, b, A, b], [rf 5 0 6, rf 0 1 11]),
  ([A, A, A, B, A, A, A, B, A, B, a, B, B, A, A, B, B, A, b, A, b], [rf 9 0 6, rf 0 1 11]),
  (
    [A, A, A, A, A, A, b, A, b, A, A, A, B, A, A, A, A, b, A, A, A, B, A, A, A, B],
    [rf 3 1 3, rf 0 1 3]),
  ([A, A, A, A, A, B, B, a, B, a, B, A, b, A, A, A, B, A, A, A, B], [rf 3 0 2, rf 0 1 3]),
  ([A, A, A, B, A, A, A, B, A, A, A, B, a, B, a, B, B, A, A, A, b], [rf 0 1 11, rf 2 0 0]),
  (
    [A, A, A, A, A, A, B, A, A, A, b, A, b, A, A, A, A, b, A, A, A, B, A, A, A, B],
    [rf 3 1 7, rf 0 1 3]),
  (
    [A, A, A, A, A, A, B, A, A, B, B, A, A, B, A, A, A, A, b, A, A, A, B, A, A, A, B],
    [rf 17 1 13, rf 9 0 4, rf 3 1 7]),
  (
    [A, A, A, A, b, A, A, A, B, B, a, B, a, a, a, b, A, A, A, b, A, b, A, A, A, B],
    [rf 16 1 3, rf 6 0 2, ri 3 0 5]),
  ([A, A, A, A, b, A, b, b, a, a, a, B, a, a, a, b, b, A, b], [ri 3 0 5, rf 1 0 2, ri 0 0 3]),
  ([A, A, A, B, B, a, B, a, a, a, b, b, A, b], [rf 1 0 2, ri 0 0 3]),
  (
    [A, A, A, B, B, a, B, a, a, a, b, A, A, B, B, a, B, a, B, A, b],
    [rf 11 0 2, rf 1 0 2, ri 0 0 3]),
  (
    [A, A, A, A, b, A, A, A, B, B, a, B, a, a, a, b, A, A, A, B, A, A, A, b, A, b],
    [rf 16 1 7, rf 6 0 2, ri 3 0 5]),
  (
    [A, A, A, A, b, A, A, A, B, B, a, B, a, a, a, b, A, A, A, B, A, A, B, B, A, A, B],
    [rf 6 0 2, ri 3 0 5, rf 0 1 11, rf 0 0 8]),
  ([A, A, A, B, A, A, b, b, A, b, A, b, b, a, B, A, A, A, b, A, b], [ri 6 0 7, rf 0 1 11]),
  (
    [A, A, A, A, b, A, b, A, A, A, B, A, A, A, b, a, a, a, B, a, B, B, A, A, A, b],
    [rf 1 1 3, rf 5 0 7, ri 0 0 3]),
  (
    [A, A, A, B, a, a, b, b, A, b, A, b, a, B, a, a, a, b, b, A, b],
    [ri 4 0 0, rf 1 0 2, ri 0 0 3]),
  (
    [A, A, A, A, B, A, A, A, b, A, b, A, A, A, b, a, a, a, B, a, B, B, A, A, A, b],
    [rf 1 1 7, rf 5 0 7, ri 0 0 3]),
  (
    [A, A, A, A, B, A, A, B, B, A, A, B, A, A, A, b, a, a, a, B, a, B, B, A, A, A, b],
    [rf 18 0 7, ri 15 0 1, rf 7 0 4, rf 1 1 7])
]

/-- Chunk 1 of `idDict`. -/
def idDictPart1 : List (Word 2 × RewriteScript) :=
[
  ([A, A, A, B, A, A, A, b, A, b, b, b, A, b, A, b, b, A, B], [rf 0 1 7, ri 2 0 0]),
  ([A, A, A, B, A, A, A, B, A, b, b, A, b, A, b, b, b, A, b], [ri 9 0 7, rf 0 1 11]),
  (
    [A, A, A, B, A, A, A, B, A, b, a, a, a, B, a, B, a, a, a, b, a, b, A, b],
    [ri 9 1 7, rf 0 1 11]),
  (
    [A, A, A, B, A, A, A, b, A, b, A, b, a, a, a, B, a, B, a, a, a, b, a, B],
    [ri 11 1 7, rf 0 1 7]),
  (
    [A, A, A, B, A, b, a, a, a, B, a, B, a, a, a, b, a, B, A, A, A, b, A, b],
    [ri 5 1 7, rf 0 1 11]),
  (
    [A, A, A, B, A, A, A, b, A, b, a, b, a, a, a, B, a, B, a, a, a, b, A, B],
    [ri 10 1 8, rf 0 1 7]),
  (
    [A, A, A, B, A, A, A, B, a, b, a, a, a, B, a, B, a, a, a, b, A, b, A, b],
    [ri 8 1 8, rf 0 1 11]),
  ([A, B, B, a, B, a, B, B, a, b, b, A, b, A, b, b], [ri 8 0 8, rf 0 0 1]),
  ([A, A, A, B, A, A, A, b, A, b, A, A, b, b, A, b, A, b, b, a, B], [rf 0 1 7, ri 1 0 8]),
  ([A, A, A, B, A, A, A, B, A, A, b, b, A, b, A, b, b, a, b, A, b], [ri 10 0 7, rf 0 1 11]),
  ([A, A, B, A, b, b, a, a, b, a, B, B], [ri 3 0 3, rf 0 0 2]),
  ([A, A, A, B, A, A, B, B, a, b, a, a, a, B, a, B, B], [rf 3 0 3, ri 2 0 5, rf 0 0 2])
]

/-- Canonical deduplicated identity-word dictionary (`57` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
  idDictPart0 ++ idDictPart1

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM25 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M25Base
end
