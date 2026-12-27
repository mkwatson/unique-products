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
# Shared Witness-Table Header for Census ID 50 `m010(4,1)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M50`.
-/

@[expose] public section

namespace Classify.Data.M50Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M50`. -/
def rep : SL2ModRep 2 :=
  ⟨500000071, [⟨0, 500000070, 1, 118661969⟩,
    ⟨3, 253038716, 278390911, 387503164⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..40`). -/
def aSlice0 : List (Word 2) :=
  [[a], [], [b], [A, A, b, A, b, b], [a, B, a, b, a], [A, A, B, A], [B, A, b, A, b, b, A],
   [b, a, a], [A, b, b], [B, B, a, b], [A, B, A, A], [B, B, A, A, A, A], [A, A, B, A, A],
   [b, a, a, a], [A, B, B, A], [a, b, A, B, A, A], [b, A, B, A], [B, B, a, B, B, A, A],
   [A, B, a, b, a], [B, B, B, A, A, A], [B, A, b, b, a, a], [b, b, a, a], [b, A, B, a, b],
   [b, A], [a, b, a], [b, A, b, b], [A], [B, B, A], [A, B, A, A, A], [A, A, b, A, B, A],
   [B, a, b], [A, B], [A, b], [B, a, b, A, B, A, A], [B, A, B, A, A, A], [A, b, A, b, b, A],
   [b, A, b, b, a], [B, B, B, A, A, A, A], [B, A, b, A, B, A, A], [B, A, A, A],
   [A, B, B, A, A, A]]
/-- Row-slice 1 of `supportA` (rows `41..80`). -/
def aSlice1 : List (Word 2) :=
  [[B, a, B, B], [b, A, b, A, B, A], [B, A], [B, A, A, A, A], [A, B, A], [b, b],
   [B, B, a, B, B], [B, A, B, A, A], [B, a, B, a, b, a], [B, B, B, A], [A, A, b, A, b, b, A],
   [A, b, b, a], [A, b, A, B, A], [a, b], [A, b, A], [B, A, b, b, a, a, a], [B, A, b, b, A],
   [B, A, A], [b, b, A, B, A], [A, B, a, B, B, A, A], [b, A, B], [A, B, B, A, A],
   [a, B, a, B, B, A], [a, B, B, A, A], [B, A, B], [A, b, b, a, a], [B, a, B, a, b], [b, a],
   [B, A, B, a, b], [A, B, a, B, B], [B, a, b, A, B, A], [b, b, A], [A, A, B],
   [b, A, B, a, b, a], [a, B], [B, a, b, a], [A, b, A, B, A, A], [a, B, a, b],
   [A, A, b, b, a, a, a], [a, B, B, A]]
/-- Row-slice 2 of `supportA` (rows `81..120`). -/
def aSlice2 : List (Word 2) :=
  [[a, B, B, A, A, A], [A, b, b, a, a, a], [B, B, B, A, A], [A, A, b, A, B, A, A],
   [A, B, B, A, A, A, A], [b, A, b, A], [A, B, B, a, b], [B, A, b, b], [a, B, B],
   [B, B, B, a, b], [A, B, B], [B, B, A, A, A], [A, A, b, b, a], [A, b, a, a, a],
   [a, b, a, a], [A, A, b, A], [B, A, b, b, a], [a, a, a], [B, A, B, A], [b, A, b, b, A], [B],
   [A, b, b, A], [A, A], [B, B, B], [A, B, a, B, B, A], [B, A, B, a, b, a],
   [B, A, b, A, b, b], [B, B, a, B, B, A], [A, b, a], [b, b, a], [B, A, b, A, B, A],
   [b, A, b, A, B, A, A], [A, b, A, b, b], [A, A, B, A, A, A], [A, A, b, b], [B, B, A, A],
   [a, b, A], [B, A, b, A], [A, b, a, a], [A, A, b, b, a, a]]
/-- Row-slice 3 of `supportA` (rows `121..135`). -/
def aSlice3 : List (Word 2) :=
  [[B, B], [b, A, B, A, A], [A, B, a, b], [A, A, B, a, b, a], [B, a, b, A], [a, B, a, B, B],
   [B, a, B, B, A], [A, A, B, a, b], [a, b, A, B, A], [B, a, B], [B, a, B, B, A, A],
   [b, b, a, a, a], [a, B, B, A, A, A, A], [A, A, b, b, A], [a, a]]

/-- Sorted left support `A` (`136` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1 ++ aSlice2 ++ aSlice3

/-- Chunk 0 of `supportB`. -/
def supportBPart0 : List (Word 2) :=
  [[a], [], [b], [a, B, a, b, a], [a, a, B, a, B, B], [b, a, a], [A, B, A, A, A, B],
   [b, a, b], [A, b, b], [A, b, A, b, b, a, b], [A, b, b, a, B], [A, b, A, b, A, b],
   [a, a, b, a, B], [a, B, B, A, A, b], [a, b, b, a, b], [A, B, A, A], [A, b, A, b, b, A, B],
   [a, b, b, a], [b, a, a, a], [a, a, B, B, A, A, b], [a, b, A, B, A, A], [b, A, B, A],
   [a, B, B, A, A, B], [b, b, a, a], [b, A, b, b, a, b], [A, b, b, A, B], [B, B, a],
   [a, b, A, b, b], [a, b, a], [b, A, b, b], [B, B, A], [b, A, b, b, a, B], [A, B, A, A, A],
   [A, B], [A, b], [a, a, B, a, B, B, A], [b, A, b, b, a], [a, b, b, a, a], [B, A, A, b],
   [a, b, b], [b, A, b], [B, A, A, A], [B, a, B, B], [B, A], [a, b, a, B], [b, b, a, b],
   [A, B, A], [b, b], [b, A, b, A, b], [b, b, A, B]]

/-- Chunk 1 of `supportB`. -/
def supportBPart1 : List (Word 2) :=
  [[B, A, A, B], [b, b, a, B], [a, a, B, a, B, B, a], [a, b, b, a, B], [A, b, b, a],
   [a, a, B, B], [a, a, B, B, A, A], [b, A, b, b, A, B], [B, B, A, A, b], [a, b], [B, A, A],
   [a, b, a, a, a], [a, a, B, B, a], [b, A, B], [a, B, a, B, B, A], [a, B, B, A, A],
   [A, b, b, a, a], [B, a], [b, a], [B, a, B, B, a], [a, B, A, A], [a, B, A, A, A], [a, B],
   [a, b, A, b, b, a, b], [A, b, A, b, b, a, B], [B, a, b, a], [a, B, B, A],
   [a, B, B, A, A, A], [B, a, b, a, B], [A, b, b, a, a, a], [a, B, B, a], [a, a, b, a, a],
   [a, b, A, B], [a, a, b, a], [a, b, b, A, B], [B, B, A, A, B], [a, a, B, B, A, A, B],
   [a, B, B], [B, A, A, A, B], [B, B, A, A, A], [a, b, A, b, b, A, B], [a, a, B, B, A, A, A],
   [a, b, a, a], [A, b, A, b], [a, b, A, b, b, a], [b, a, B], [B], [a, b, a, b],
   [a, B, A, A, B], [b, b, a]]

/-- Chunk 2 of `supportB`. -/
def supportBPart2 : List (Word 2) :=
  [[a, B, a, b, a, B], [A, b, A, b, b], [a, B, a, B, B, a], [B, B, A, A],
   [a, b, A, b, b, a, B], [B, B], [b, A, B, A, A], [a, b, A, b], [a, B, A], [a, B, a, B, B],
   [B, a, B, B, A], [a, b, A, b, A, b], [a, B, A, A, b], [a, b, A, B, A], [a, b, b, a, a, a],
   [A, b, A, b, b, a], [a, a, B, B, A], [b, b, a, a, a], [A, b, b, a, b], [a, a, b, a, a, a],
   [a, B, A, A, A, B], [a, B, a], [a, a]]

/-- Sorted right support `B` (`123` words). -/
def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1 ++ supportBPart2

/-- Canonical deduplicated identity-word dictionary (`16` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, A, A, B, B, a, B, a, B, a, B, B], [rf 0 1 3]),
  ([A, A, A, A, B, A, b, b, A, B], [rf 0 0 6]),
  ([A, A, A, A, B, A, b, A, A, A, A, B, A, b, b, A, A, B], [rf 7 0 6, rf 0 0 6]),
  ([A, A, A, A, A, B, A, b, b, A, A, b, A, b, b, a, a, a, b, b], [ri 10 1 5, rf 1 0 6]),
  ([A, A, A, A, B, A, b, b, A, A, b, A, b, A, b, b, a, a, a, b], [ri 9 1 7, rf 0 0 6]),
  (
    [A, A, A, A, A, B, A, b, b, A, A, b, A, b, b, A, B, A, b, b, A, b],
    [rf 1 0 6, rf 7 0 3, ri 0 1 7]),
  ([A, A, A, A, A, B, A, b, b, A, b, A, B, A, A, A, A, B], [rf 1 0 6, rf 0 0 1]),
  ([A, A, A, A, A, B, A, b, b, A, A, b, b, a, a, a, b, b, A, b], [ri 10 1 3, rf 1 0 6]),
  ([A, B, A, b, b, A, b, A, b, A, b, A, b, b], [ri 3 1 9, rf 0 0 8]),
  ([A, A, A, A, A, B, A, A, A, A, B, A, b, A, b, b, A, B], [rf 4 0 8, rf 0 0 6]),
  ([A, A, A, A, A, b, A, b, b, a, a, a, b, b, A, A, b, b, A, B], [ri 4 1 5, rf 0 0 6]),
  ([A, A, A, A, A, b, A, b, A, b, b, a, a, a, b, A, b, b, A, B], [ri 4 1 7, rf 0 0 6]),
  (
    [A, A, A, A, A, b, A, b, b, A, B, A, b, b, A, b, A, A, b, b, A, B],
    [rf 9 0 3, ri 4 1 5, rf 0 0 6]),
  ([A, A, A, A, B, A, A, b, b, A, B, A, A, A, A, b, A, B], [rf 6 0 1, rf 0 0 6]),
  ([A, A, A, A, A, b, b, a, a, a, b, b, A, b, A, A, b, b, A, B], [ri 4 1 3, rf 0 0 6])
]

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM50 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M50Base
end
