/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M31Dict0

/-!
# Shared Witness-Table Header for Census ID 31 `m017(-3,2)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M31`.
-/

@[expose] public section

namespace Classify.Data.M31Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M31`. -/
def rep : SL2ModRep 2 :=
  ⟨500000009, [⟨0, 500000008, 1, 91881636⟩,
    ⟨2, 398087693, 30561148, 91881634⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..27`). -/
def aSlice0 : List (Word 2) :=
  [[A, b, b, a, a, a], [a, b, b, a, a, a, a, a, B, B, A, A, B, B],
   [A, A, A, A, A, A, B, B, A, A], [A, A, A, B, B, A, A, A, A, A, A, A, A, B, B, A, A],
   [a, B, A, A, B, B, A, b], [A, A, A, A, B, B, A, A, b, a, a, B, A, A, B, B],
   [a, b, b, a, B, B, A, A, b, b, a, a, b, A, A, B, B], [a, a, b, b, a, a, B, A, A, B, B],
   [a, b, b, A, B, B, A, A], [A, A, A, B, B, A, A, A, A, A],
   [A, A, A, B, B, A, A, A, A, A, A, B, B, A, A], [a, b, b, a, a, a, a, a, a],
   [A, A, A, B, B, a], [A], [A, B, B, A, A],
   [A, A, A, B, B, A, A, A, b, b, a, a, B, A, A, B, B], [A, b, b, a, a, b],
   [A, B, B, A, A, B], [b, b, a, a, b, A, A, B, B], [a, B, A, A, B, B, A, B, A, A, B, B],
   [A, A, A, B, B, A, A, A, b, b, a, a, b, b], [a, b, b, A, B, B, A, A, B],
   [a, a, b, b, a, a, B, A, A, B], [A, A, A, B, B, A, A, A], [A, A, A, B, B, A],
   [A, A, A, B, B, A, b, b, a, a, B, A, A, B, B], [a, b, A, A, B, B, A, A, A, b],
   [a, a, b, b, a, a, b, a, a, b]]
/-- Row-slice 1 of `supportA` (rows `28..55`). -/
def aSlice1 : List (Word 2) :=
  [[A, A, A, B, B, A, b, b, a, a, b, b], [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B],
   [A, A, A, B, B, A, A, A, A, B, B, A, A], [a, a, b, b, a, a, B, A, A],
   [A, A, A, A, B, B, A, A, b, a, a, b, b], [A, b, b, a, a, b, b], [a, b, b],
   [a, b, b, a, a, a, a, a, b], [a, b, b, a, a, a, B, B, A, A, B],
   [a, b, b, a, B, B, A, A, B, B], [a, b, b, a, B, B, A, A],
   [A, A, A, B, a, a, b, b, a, a, a], [a, a, b, b, a, a, B, A, A, B, a, a, b, b, a, a, a],
   [a, a, b, b, a, a, b], [A, A, A, B, B, A, b, b, a, a, b],
   [A, b, b, a, a, b, b, A, A, A, A, A, B, B, A, A], [A, A, A, B],
   [A, A, A, B, B, A, A, A, b, b, a, a, a], [a, B, A, A, B, B],
   [a, b, b, a, a, a, B, B, A, A, B, B], [a, b, b, a, a, a, a],
   [a, b, b, a, a, a, a, b, b, a, a, B, A, A, B, B], [A, A, A],
   [a, b, b, a, a, a, B, B, A, A], [A, A, A, A, B, B, A, A, b, a, a, a],
   [A, A, A, A, B, B, A, A, b, a, a, b], [b, b, a, a, b, A, A, B], [b, b, a, a, b, A, A]]
/-- Row-slice 2 of `supportA` (rows `56..65`). -/
def aSlice2 : List (Word 2) :=
  [[A, b, b, a, a, B, A, A, B, B], [a, b, b, a, B, B, A, A, B],
   [a, a, b, b, a, a, b, a, a, B, B, A, A, B, B], [a, B, B, A, A, B, B], [a, b],
   [A, b, b, a, a, b, b, A, A], [a, a, b, b, a, a, b, a, a, a],
   [A, A, A, B, B, A, A, A, b, b, a, a, b], [a, b, b, a, a], [a, a]]

/-- Sorted left support `A` (`66` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1 ++ aSlice2

/-- Chunk 0 of `supportB`. -/
def supportBPart0 : List (Word 2) :=
  [[a, a, b, b, a, B, B, a], [B, a, a, a, b, b, a, a, B, A], [a, b, b, a, a, b, a, a],
   [B, a, a, a, b, b, a, a, B, B, B, a], [B, a, a, a, b, b, a, a, B, a, a],
   [a, a, b, b, a, a, a, a, a, a], [A, A, B, B, A, A, B], [A, A, B, B, A],
   [b, b, a, a, b, b, A, b, a], [B, B, B, A, A, B, a, a, b, b, a, a],
   [B, A, A, B, B, A, A, b, b, A, B, B, A], [A, A, A, B, B, A, A, b], [A, B, B, a],
   [B, a, a, a, b, b, a, a, B], [B, a, a], [B, B, B, a, b, b, a, a, a],
   [B, A, A, B, B, A, b, a], [A, B, B, B, a], [A, A, B, B, a], [a, a, b, b, a, a, B, B, a],
   [B, B, A], [B, a, a, a, b, b, a, a, B, B], [B], [A, A, A, B, B],
   [a, a, b, b, a, B, B, a, a], [B, a], [a, b, b, a, a, b], [a, b, b, A, B, B, A],
   [a, a, b, b, a, B, B, A, A, B, a, a], [B, A, A, B, B, a], [A, B, B, A, A, B, B, A],
   [b, b, a, a, b, b, A, B, B, A, A, B], [b, b, A, B, B, A, A, B], [a, a, a, a],
   [B, a, a, a, b, b, a, a, a], [a, a, b, b, a, b, a, a, b, b, a, B, B, A],
   [a, a, b, b, a, B, B, A], [A, A, A, B, B, A, A], [A, B, B, A, A, B],
   [a, a, b, b, a, a, a, a, b, b, a, a, B, a], [a, a, b, b, a, a, a, a, b, b, a, a],
   [B, B, B], [a, B, A, A, B, B, A], [A, B, a], [B, B, B, A, A, b, a], [B, B, B, A, A, B, a],
   [a, a, b, b, a, B, B, A, A, B, B, a, a], [a, a, b, b, a, B, B, A, A, B, B, A],
   [a, a, b, b, a, a, a, a, b, b, b, a], [a, a, b, b, a, B, B, A, A, B, B]]

/-- Chunk 1 of `supportB`. -/
def supportBPart1 : List (Word 2) :=
  [[B, B, B, A, A], [A, A, A, B, B, A, A, A], [A, A, A, B, B, A], [B, B, a, a],
   [b, b, A, B, B, A, A, B, A, B, B, A], [a, a, b, b, a, a, B, B, B, a],
   [B, A, A, B, B, A, A, b, a], [a, a, b, b, a, B, B, A, A, B], [b, b], [A, A, B, B, B, a],
   [b, b, a, a, b, b, A, A, b, a], [b, b, a, a, b, b, A, B, B, B, a], [B, B],
   [a, a, b, b, a, a, a, a, a, B, a], [B, a, B, A, A, B, B, A, A],
   [a, a, b, b, a, a, a, a, a, a, a], [a, a, b, b, a, a, a, a, b, b, A, B, B, A],
   [a, a, b, b, a, a], [a, a, B, a], [A, B, B, a, a], [b, b, a, a, B, A, A, B, B, A, b],
   [b, b, a, a, b, b, A, A], [A, B, B, A, A, B, B, a], [B, A, A, B, B, A, A, b, b, b, a],
   [a, b, b, a, a, b, A, A, B, a], [b, b, b, a], [A, A, A, B, B, A, A, A, A, B, a],
   [B, B, B, B, a], [a, a, b, b, b, a], [a, b, b, a, a, B, a], [B, B, A, A, B, a],
   [b, b, a, a, B, A, A, B, B, A, b, A, A, B, a], [b, b, a, a, b, b, A, B, a],
   [b, b, a, a, B, A, A, B, B, A, b, a, a], [b, b, a, a, B, A, A, B, B, A, b, A, A, B, B, A],
   [A, B, B, A, A, B, B, a, a], [b, b, a, a, b, b, A], [a, b, b], [A, B, B, A],
   [b, b, a, a, b, b], [a, a, b, b, a, a, B, a], [a, a, b, b, a, a, a, a, a],
   [B, A, A, B, B, A, B, a], [b, b, a, a, b, b, A, A, B, a], [B, A, A, B, B, A, A, b, b],
   [b, b, a, a, b, b, A, B, B, A], [A, A, A, B, B, A, A, A, A, B, B, A],
   [B, a, a, b, b, b, a], [b, b, a], [A, B, B, A, A, B, B]]

/-- Chunk 2 of `supportB`. -/
def supportBPart2 : List (Word 2) :=
  [[B, B, A, A, B, B, A], [B, A, A, B, B], [a, a, b, b, a, a, B, B, a, a],
   [a, a, b, b, a, a, a, a, b, a], [a, b, b, b, a], [A, b, a, a, b, b, a, B, a],
   [a, a, b, b, a, b, a, a, b, b, a, B, a], [a, a, b, b, a, a, B, B, A],
   [a, a, b, b, A, B, B, A], [a, b, b, a, a, b, A], [a, a, b, b, a, a, a, a, b, b],
   [b, b, a, a, B, A, A, B, B, A, b, A], [A, A], [a, a, B, A, A, B, B, A],
   [b, b, a, a, B, A, A, B, B, A, B, a], [b, b, a, a, b, a], [b, a],
   [B, A, A, B, B, A, B, A, A, B, B, A], [B, a, a, a, b, b, a, a, a, a], [a, a, b, a],
   [B, a, a, a, b, b, a, a], [a, a, a], [a, b, a], [b, b, a, a, a, a], [a, a, b, b, a],
   [b, b, a, a, b, b, A, B, B, a], [a, b, b, a, a, b, A, A, B, B, A], [a, a, b, b, a, B, a],
   [A, A, b, a], [b, b, a, a, a], [A, b, a, a, b, b, a, B, B, A], [A, b, a], [a, a, b, b],
   [b, b, a, a, b, b, A, A, A, B, B, A], [b, b, a, a], [b, b, a, a, B, A, A, B, B, A],
   [A, A, B, a], [a, a, b, b, a, b, a], [b, b, a, a, B, a], [b, b, a, a, b, b, A, B, B, a, a],
   [B, a, a, a, b, b, a, a, B, A, A, B, a], [a, b, b, a, a], [A, A, A, B, B, A, A, b, a, a],
   [b, b, A, B, B, A], [a, a, b, b, a, a, a, a, B, a], [A, A, B, B, a, a], [a, B, a], [a, a]]

/-- Sorted right support `B` (`148` words). -/
def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1 ++ supportBPart2

/-- Canonical deduplicated identity-word dictionary (`272` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
  M31Dict0.entries

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM31 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M31Base
end
