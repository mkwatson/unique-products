/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M8Dict0
public import Order.Hyperbolic3.Census.Data.M8Dict1

/-!
# Shared Witness-Table Header for Census ID 8 `m003(-4,1)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M8`.
-/

@[expose] public section

namespace Classify.Data.M8Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M8`. -/
def rep : SL2ModRep 2 :=
  ⟨500000003, [⟨0, 500000002, 1, 328770604⟩,
    ⟨2, 466757529, 137986925, 380434858⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..16`). -/
def aSlice0 : List (Word 2) :=
  [[a], [B, a, B, A, A, A], [a, a, B, a, a, a, B, a, a], [b, A, A, B, a, B, a, B, a, a],
   [B, a, a, B, a, B, A, A, A], [a, a, B, A, b, A, A], [a, a, a, b, A, b, A, A, b],
   [b, A, b, a, a, a], [b, A, A, B, a, B, a], [a, a, B, a, a, B, A, b, A, A],
   [a, B, a, a, B, a, a], [B, a, B, A, A, A, B, a, B], [a, a, B, a, b, A, A, B, a, B],
   [a, a, B, a, a, a], [A, A, b, A, A, b, A, B, a, a], [A, A, b, A, B, a, a, B, a, a],
   [B, a, a, b, A, A, B, a, B, a, a, B]]
/-- Row-slice 1 of `supportA` (rows `17..34`). -/
def aSlice1 : List (Word 2) :=
  [[B, a, B, A, A, A, B, a, B, a, a, B], [a, b, A, A], [b, A, A, b, A, b, a, a, a],
   [a, a, B, a, a, a, b, A, b, A, A, b], [A, A, b, A, A, A], [a, a, B, A], [a, a, a],
   [b, A, A, b, A, b, a, a, a, b, A, b], [A, A, b, A, A, b, a, B, a, a],
   [a, a, B, a, b, A, b, a, a, B], [a, b, A, A, B, a, B], [a, a, B, a, a, B, A], [A, A, A],
   [a, a, B, a, a, B, a], [a, B, a, a], [b, A, b, a, a, a, b, A, b],
   [b, A, A, b, A, b, a, a, B, A, A, b], [A, A, b, A, A, A, B, a, B]]
/-- Row-slice 2 of `supportA` (rows `35..51`). -/
def aSlice2 : List (Word 2) :=
  [[a, a, B, a, b, A, A, b, A, A], [A, B, a, a, B, a, a], [a, a, a, B, a, a],
   [a, a, B, a, a, a, b, A, b], [A, b, A, A], [A, A, A, b, A, A], [a, a, B, a, B, a, a],
   [b, A, b, a, a, B, A, b, A, A], [a, a, B, a, b, A, A], [b, A, b, a, a, B, A],
   [a, b, A, b, a, a, B], [a, a, B, a], [B, a, B, A, A, A, b, A, A], [A],
   [A, A, b, A, b, A, A], [A, A, b, A, A, b, a], [A, A, b, a, B, a, a]]
/-- Row-slice 3 of `supportA` (rows `52..68`). -/
def aSlice3 : List (Word 2) :=
  [[b, A, b, a, a, a, B, a, a], [B, a, a, B, a, B, A, A, A, B, a, B], [A, A, b, A],
   [A, B, a, a], [A, A, b, A, A, A, b, A, A], [A, A, b, A, b, A, b, a, a, B],
   [a, b, A, A, b, A, A], [a, a, B, a, a, B, a, b, A, A], [A, b, A, b, a, a, B],
   [A, A, b, A, A, b, A], [A, A, A, B, a, B], [A, A, b, a, B, a, a, B, a, a],
   [A, A, A, B, a, B, a, a, B], [A, A, b, A, A, A, B, a, B, a, a, B], [A, A, b, a],
   [b, A, b, a, a, a, b, A, b, A, A, b], [A, A, b, A, B, a, a]]
/-- Row-slice 4 of `supportA` (rows `69..69`). -/
def aSlice4 : List (Word 2) :=
  [[a, a, a, b, A, b]]

/-- Sorted left support `A` (`70` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1 ++ aSlice2 ++ aSlice3 ++ aSlice4

/-- Chunk 0 of `supportB`. -/
def supportBPart0 : List (Word 2) :=
  [[], [b], [b, A, A, B, a, B, A, b, a], [b, A, A], [b, A, b, A], [A, A, B, a, a],
   [B, a, B, a, B, a], [b, a, a, a], [B, a, B, A, b], [B, a, B, A, A, A],
   [B, A, b, A, A, B, a], [b, A, b, a, B], [b, A, A, B, a, B, A, b, A, B],
   [B, a, B, A, b, b, A], [a, b, A, b, A], [b, A, b, a, a, b, A, b, A],
   [b, A, b, A, B, a, B, a, B], [B, A, A], [b, b, a, B, a, B, A], [B, a],
   [b, A, b, a, a, b, a, b, a], [B, a, a, a], [b, A, b, a, B, a, B],
   [b, A, b, a, a, B, A, b, A, b, a], [B, A, A, B], [b, A, b, b, b, A, b], [b, a, B, a],
   [b, A, B, a, B, A, A, A], [b, A, b, b, a, b, A, A], [a, a, b, a, b, a],
   [B, a, B, A, A, A, B, A, B], [b, b, A, b, A, B], [B, a, B, A, A, B, A, B],
   [A, b, a, b, A, A], [b, A, A, B, A, B], [A, B, A, B, A, b, A, A, b],
   [b, A, A, B, a, B, A, b, a, a], [B, a, B, A, A, B, A, A], [A, A, B, A, A],
   [b, a, B, a, a, b], [B, a, B, a, a], [B, a, b, A], [a, B, A, B, a],
   [B, a, B, A, b, A, b, A], [B, a, B, a, a, b, a, b, a], [B, A, B, A, A], [A, A, A, B],
   [b, A, b, A, A, A], [B, a, a, b, a, b, a], [A, b, A, b, A, B]]

/-- Chunk 1 of `supportB`. -/
def supportBPart1 : List (Word 2) :=
  [[a, a, b, A, b, A], [b, A, b, A, b, a, a], [b, A, b, A, b, A, b, a],
   [b, A, b, a, B, a, B, a], [a, a, a, a], [a, a, b], [b, A, A, B, a, B, a], [B, a, a, a, a],
   [b, A, b, a, a, a, b, A, A], [b, A, b, a, a, a, B, a, a, a], [b, A, b, A, A, A, B],
   [B, A, b, A, A, b, A, A], [B, B, a, B, a, b], [b, A, b, a, a, a, b, a, b, a], [b, b, A, b],
   [a, b, a, b, a, B, a], [A, b, A, B], [a, b, a], [b, A, b, a, a, b, A, A],
   [a, b, A, b, A, A, b], [A, b, a, a], [a, a, B, a, a, a], [B, a, b, A, b, a], [B, a, B, B],
   [B, a, B, a, a, b, A], [B, a, B, A, b, a, b, A, A], [a, B], [b, A, b, a, B, a, B, a, b],
   [B, A, b, A, A, b, A, B], [b, a, B, a, a, B, a, a, a, B], [A, A, b, b, A, A],
   [B, a, a, a, b], [A, A, b, A, A, b, A, B, a, a], [B, B, A, b, A, b, a], [a, b, A, A],
   [B, a, B, a, B, A], [B, a, a, B, a, a, a], [B, a, B, a, a, b, A, A], [B, a, b, A, b, A],
   [b, A, b, A, A, B, A, A], [B, a, B, a, b, A, b, a, B], [b, A, b, A, A, B, a, a],
   [B, a, a, b, a], [b, A, b, a, a, a, B, a, a, b], [B, a, a, B, a],
   [b, A, b, A, b, A, b, a, a], [a, b, a, b], [B, a, B, a, b], [B, a, B, a, a, b],
   [B, a, B, A, b, a, B, a, B, A]]

/-- Chunk 2 of `supportB`. -/
def supportBPart2 : List (Word 2) :=
  [[B, a, B, A, b, A, b], [A, b, A, b, a, a], [b, A, b, A, A, B, A], [A, A, B, A, B],
   [b, A, b, a, B, a, B, a, a], [B, a, B, a], [b, A, b, A, A, B], [A, b, a], [a, b, a, a, a],
   [a, a, B, a, a, B, B, A], [A, A, A], [B, a, B, a, B, a, B], [b, A, A, B, a, B, A],
   [b, A, b, a, a, a, a, b], [b, A, b, A, B, A, A], [b, A, b, a, B, a, a, B, a],
   [a, b, a, b, a, a], [a, a, a, b], [B, a, B, a, B, A, b, A, b, a],
   [b, A, b, a, a, a, b, A, b], [a, b, A, b, a, a], [b, A, b, b], [B, a, b, A, b, a, a],
   [B, a, B, A, A, B, a], [a, b, A, b, a, B], [A, A, b, A, A, b, A, B, a], [b, A, A, B, a, a],
   [B, a, B, a, B, a, B, a, a], [b, A, A, A, B], [B, a, B, A, A, A, B, A],
   [b, A, b, A, b, A, b, A, B], [a, B, B, a, a], [b, A, b, a, B, a], [b, A, b, b, a, a],
   [A, A, B, A], [b, A, b, a, B, a, a, a], [B, a, B, A, A, A, A, B], [b, b],
   [B, a, B, a, a, a, a], [b, A, b, A, b, A, B], [a, a, b, A, b, a, B], [b, a, b, A],
   [B, A, b, A, A, b, A, A, A], [b, b, A, b, A], [a, B, a, B, a, b], [A, B, a, B],
   [a, B, a, B, a, a], [a, B, a, a, a], [B, a, B, A, A, A, B], [B, a, B, A, b, A]]

/-- Chunk 3 of `supportB`. -/
def supportBPart3 : List (Word 2) :=
  [[A, A, b, A, A, B, a], [b, A, b, a, a, a, B, a], [B, A, b, A, b, a], [B, B, a, a],
   [B, a, B, a, B, a, a, a], [B, a, B, A, A, B, a, B, a, B], [b, A, b, a, a, B, A],
   [B, a, a, B, a, a], [b, A, b, a, B, a, B, A, A, A], [B, a, B, a, B], [b, A, b, b, b, A],
   [a, a, B, a], [A, A, B], [B, a, a], [b, a, a], [b, a, B, a, a, a],
   [B, a, B, A, b, A, b, a, a], [A, B, a, B, A], [B, a, B, a, B, a, b], [b, A, A, B, A, A],
   [a, B, A, b, A, b, a], [B, a, B, A, A, B, a, a], [a, B, A, B], [B, a, B, A, A, B],
   [B, a, B, a, b, A, b, A], [a, a, b, A], [b, A, b, A, A, B, A, B], [b, A, B, a, a],
   [b, a, a, b], [a, B, a, b], [B, a, B, a, b, A, A], [B, a, B, a, a, a, b],
   [A, A, b, A, A, b, a], [b, a, B, a, a], [a, b, a, a], [a, B, a, B, a],
   [B, a, B, B, A, b, A, b, a], [B, a, B, A, b, A, b, A, B], [B, a, B, a, B, a, B, a, b],
   [b, A, b, a, a, a, B, a, a], [A, B, A, A], [B, a, B, a, b, A, b, a, a], [A, B, a, B, a, B],
   [b, a, b, A, A], [a, b, A, b, A, A, b, a], [B, B, a], [A, A, b, A], [A, B, a, a],
   [b, A, A, B], [b, A, b, a, a, a, b, A]]

/-- Chunk 4 of `supportB`. -/
def supportBPart4 : List (Word 2) :=
  [[B, a, B, A, b, A, A, b], [B, a, b, A, b], [B, a, a, b, A], [B],
   [b, A, b, a, a, b, A, b, a, B], [A, B, A, B, A, b], [a, b, a, B, a, a],
   [b, A, b, a, a, a, b], [A, A, B, a, B, a, B], [b, A, b, a, B, a, a], [a, a, b, A, b],
   [b, A, b, a, a, a, b, A, b, A], [B, a, B, A, b, a, a], [A, B, A, A, B], [A, b, A, A, b],
   [B, a, b], [A, B, A, b, A], [b, A, A, B, A], [A, A, b, A, A, b, A], [a, B, a, B],
   [a, B, A], [B, a, B, a, B, a, B, a], [B, a, B, A, A, A, B, A, A],
   [B, a, B, A, b, A, A, B, A], [a, a, B, a, a, b], [b, A, b, A, B, a], [B, a, B, a, a, B, a],
   [b, A, b, A, B, a, a], [b, A, A, B, a, B, a, B], [A, b, b, A], [A, b, A, b, a],
   [B, a, a, b, A, A], [b, a, B, a, B, A], [A, b, A, A, B, A], [B, a, B, B, A, B],
   [b, A, b, a, a, a, a, a], [b, A, b, A, b, A, A, b], [B, a, B, B, A], [B, A, B, A],
   [b, A, b, a, B, A, b, A, b, a], [b, A, b, a, a, a, b, A, b, a, B], [b, b, A],
   [a, B, a, a, B, a], [b, A, b, a, B, A, B], [b, A, B, a], [b, A, b, a, B, A],
   [b, A, b, b, a, B, a, B, A], [b, A, b, A, b, A, A, B, A], [B, a, B, A, A, A, B, a, a],
   [B, a, B, A, A, A, A]]

/-- Chunk 5 of `supportB`. -/
def supportBPart5 : List (Word 2) :=
  [[B, a, B, A, A, A, B, a, B, a, B], [A, A, b, A, A, b, A, B, a, b], [B, a, B],
   [B, A, B, a, a], [B, a, B, B, A, B, A], [B, a, B, a, B, a, a, B, a], [b, A, b, A, B],
   [a, b, a, a, b], [b, A, b, A, b, a], [a, a, b, A, A], [B, a, B, A], [A, B, A], [a, B, a]]

/-- Sorted right support `B` (`263` words). -/
def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1 ++ supportBPart2 ++ supportBPart3 ++ supportBPart4 ++
  supportBPart5

/-- Canonical deduplicated identity-word dictionary (`461` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
  M8Dict0.entries ++ M8Dict1.entries

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM8 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M8Base
end
