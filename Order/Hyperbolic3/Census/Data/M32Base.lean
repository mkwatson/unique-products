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
# Shared Witness-Table Header for Census ID 32 `m006(3,2)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M32`.
-/

@[expose] public section

namespace Classify.Data.M32Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M32`. -/
def rep : SL2ModRep 2 :=
  ⟨500000003, [⟨0, 500000002, 1, 492057084⟩,
    ⟨2, 480965205, 488908124, 87469327⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..96`). -/
def aSlice0 : List (Word 2) :=
  [[a], [b], [b, a, a, b, A, B, A], [b, A], [a, a, a], [a, b], [b, a, b, A, b, a],
   [B, A, B, a, b, a], [A, b, b, A, b, a], [a, b, b, A, A], [B, A, B, B, a, a], [B, a],
   [B, a, b, b, A, A], [B, A, A, A, B, A], [A, B, a, a], [a, B, a, a], [A, A, A, A, A],
   [b, a, a, b, a, b, a], [A, B, A, b, a], [b, A, B, A, A], [B, a, a, a], [B, a, b, A, B, A],
   [B, A, A, B, A], [A, b, a, b, a], [B, A, b, b, a], [b, A, A, A], [B, A, A, B, a, b, a],
   [A, b, a, B, A], [b, a, a, b, a, a], [B, a, a], [b, a, a, a, B, A], [B, a, B, A],
   [b, a, b, A, A], [B, a, a, b], [a, b, b, A, B, A], [b, a, a, b, A, b, a],
   [b, a, b, a, B, B, A], [B], [B, B, B, a, a], [B, A, B, A], [b, a, a, a, a],
   [b, A, B, A, b, a], [A, A, A, A, b, b, a], [A, b, b, A, A], [A, B, A, A],
   [A, A, A, B, A, b, a], [a, a, a, a, a], [b, A, B, B, a, a], [B, A, A, A, b, a],
   [b, a, a, b], [A, A, A, B, A, A], [A, A, A, A, B, A], [a, a, B, A], [a, b, A, B, A],
   [A, A, B, A], [a, a, a, b, a, B, A], [A, A, A, B], [B, a, a, b, a, a], [a, a, a, b],
   [a, B, A, b, b, a], [a, a, a, a, B, A], [B, A, b, a], [b, a, a, B, B, A], [A, B, A, B, A],
   [A, b, A, A], [B, B, A, b, a], [B, A, A, B, A, A], [B, a, b, a, B, A], [B, B, A, b, b, a],
   [B, a, b, A, b, a], [a, a, B, B, A], [B, a, a, b, a, B, A], [B, A], [b, A, A, b, a],
   [B, A, B, A, b, a], [B, B, a, B, A], [a, b, a, b, a], [A, A, A, B, a, B, A],
   [B, A, A, A, b, b, a], [a, a, a, b, a, b, a], [B, a, a, a, B, A], [A, B, B, a, a],
   [a, B, A, b, a], [B, a, a, b, a], [A, B], [B, A, A, A], [b, a, b, a, B, A],
   [b, a, b, A, B, A], [B, a, a, B, B, A], [B, A, A, b, b, a], [b, a, B, A], [b, a, a, a],
   [a, a, a, a, b, a], [a, b, a, a], [b, a, b, b, A, A], [B, A, A, b, a], [B, a, b]]
/-- Row-slice 1 of `supportA` (rows `97..183`). -/
def aSlice1 : List (Word 2) :=
  [[b, a, a, b, a], [a, b, A, b, a], [B, A, B, A, A], [b, A, B, a, a], [B, A, B],
   [a, B, a, b, a], [B, B, B, a, B, A], [A, A, A, B, a, b, a], [B, a, b, a, B, B, A],
   [B, a, a, B, A], [a, B, B, a, a], [B, a, b, a, b, a], [B, A, A, A, A], [a, a, b, a],
   [B, B], [b, a, a, a, b, a], [B, A, B, a, B, A], [b, a, a, b, A, A], [b, a, a, a, B, B, A],
   [B, a, a, b, A, b, a], [B, A, A, B, a, B, A], [b, A, A, b, b, a], [b, a, b, a, a],
   [A, b, A, B, A], [B, a, b, a], [a, B, a, B, A], [a, B, A, A], [a, a, a, b, A, A],
   [a, B, B, a, b, a], [B, a, a, a, B, B, A], [B, B, A, A], [b, a, a, b, a, B, A], [b, a, a],
   [a, b, a, B, A], [a, B, B, a, B, A], [a, b, A, A], [a, B, A, B, A], [b, a, b, a],
   [a, a, a, b, A, B, A], [b, A, B, A, B, A], [B, a, a, a, b, a], [b, A, B, a, b, a],
   [A, A, A], [a, a, a, b, a, a], [b, a, b, b, A, B, A], [A, A, A, A, b, a],
   [B, A, A, B, a, a], [B, a, a, b, A, A], [B, a, a, a, a], [B, B, A, B, A],
   [a, a, a, a, B, B, A], [b, A, B, a, B, A], [a, b, a, B, B, A], [b, a, a, B, A],
   [B, A, A, B], [b, a, b, a, b, a], [B, a, a, b, a, b, a], [A, b, b, A, B, A], [b, A, B],
   [B, A, A, B, A, B, A], [B, A, A], [B, a, a, b, A, B, A], [b, a, b], [B, a, b, A, A],
   [B, a, b, b, A, B, A], [a, a, a, b, A, b, a], [B, B, B, a, b, a], [A, b, A, b, a],
   [A, B, a, B, A], [A, b, a, B, B, A], [B, B, a, b, a], [B, A, B, a, a], [A, B, a, b, a],
   [A, A, b, a], [B, a, b, a, a], [b, A, A, B, A], [A, b], [A, b, a, a],
   [b, A, B, A, A, B, a], [A, A, A, B, a, a], [B, B, a, a], [b, a], [A, A, b, b, a],
   [B, A, B, A, B, A], [A, A, A, B, A, B, A], [a, B], [A]]

/-- Sorted left support `A` (`184` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1

/-- Sorted right support `B` (`45` words). -/
def supportB : List (Word 2) :=
  [[a], [], [b], [a, b], [a, B, a, B, a], [A, b, A, b, A, A, b], [a, b, b, b],
   [A, B, B, A, b], [B], [A, B, A, A, B], [a, b, b, a, B], [a, b, b, A], [A, b, A, b, A],
   [a, B, a, B, a, a], [a, b, b, a], [a, b, b], [A, B, B], [a, B, a, B, a, b],
   [a, b, b, a, a, B, a], [A, B], [a, b, b, a, a, B], [A, B, B, A, B], [a, b, b, a, a],
   [A, b, A, b], [A, b, A, b, A, A, B], [A, B, B, A], [A, B, B, A, A, b], [A, b, A, b, A, B],
   [a, b, a, a, b], [A, b, A], [a, B, a, B, a, a, a], [a, B, a, B, a, a, B],
   [a, B, a, B, a, a, b], [A, B, B, B], [A, B, B, A, A, b, A], [a, B, a, B], [A, B, B, A, A],
   [A, B, B, a], [A, b, A, b, A, A, A], [A, b], [A, b, A, b, A, A], [a, B], [A],
   [a, b, b, a, b], [a, B, a]]

/-- Canonical deduplicated identity-word dictionary (`26` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, A, B, B, a, B, a, B, B], [rf 0 0 2]),
  ([A, A, B, A, A, B, B, A, A, b, A, b, A, A, B, B], [rf 3 1 6, rf 0 0 2]),
  ([A, A, A, b, A, b, A, A, B, B, A, B, B, A, A, B], [rf 0 1 12, rf 0 0 8]),
  ([A, A, A, b, A, b, A, A, B, B, A, A, b, A, b], [rf 0 1 12]),
  ([A, A, A, b, b, a, a, b, b, A, B, a, B, a, B, B], [ri 2 0 3, rf 0 0 2]),
  ([A, A, A, b, A, b, A, A, A, b, A, b, b, b, A, b], [rf 1 1 2, ri 0 0 3]),
  ([A, A, A, B, B, a, B, a, B, A, b, b, a, a, b, b], [rf 1 0 2, ri 0 0 5]),
  ([A, A, A, B, A, A, B, B, A, A, b, A, b, b, b, A, b], [rf 4 1 6, rf 1 0 2, ri 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, A, b, A, A, B, B, A, A, A, b, b, a, a, b, b],
    [rf 5 1 11, rf 1 0 2, ri 0 0 5]),
  ([A, A, A, b, A, b, A, A, A, b, b, a, a, b, b, A, B, A, A, b, A, b], [ri 8 0 3, rf 0 1 12]),
  (
    [A, A, A, b, b, a, a, b, b, A, B, A, A, b, A, b, A, A, B, B, A, A, B],
    [rf 11 1 11, ri 2 0 3, rf 0 0 2]),
  (
    [A, A, A, b, b, a, a, b, b, A, B, A, A, B, A, A, B, B, A, A, b, A, b],
    [ri 2 0 3, rf 7 1 6, rf 2 0 4]),
  ([A, A, A, b, A, b, b, b, A, b, A, A, B, B, A, A, B], [rf 7 1 9, ri 2 0 5, rf 0 0 2]),
  ([A, A, A, b, A, b, A, A, A, b, A, b, b, a, B, B, A, A, B], [rf 1 1 2, rf 6 0 5, ri 0 0 3]),
  (
    [A, A, A, B, A, A, B, B, A, A, b, A, b, b, a, B, B, A, A, B],
    [rf 14 0 5, rf 4 1 6, rf 1 0 2, ri 0 0 3]),
  ([A, A, B, A, b, b, a, a, b, a, B, B], [ri 3 0 3, rf 0 0 2]),
  ([A, A, A, B, A, A, B, B, a, b, b, A, b, A, A, A, b, A, b], [ri 8 0 8, rf 8 1 5, rf 3 0 3]),
  (
    [A, A, A, B, A, A, B, B, a, b, b, A, b, A, A, B, B, A, A, B],
    [ri 8 0 8, rf 12 0 4, rf 8 1 5, rf 3 0 3]),
  ([A, A, B, A, B, a, B, a, B, B, A, A, b, a, a, b, a, B, B], [rf 4 0 8, ri 3 0 3, rf 0 0 2]),
  ([A, A, A, B, B, a, B, a, a, a, b, a, B, B, A, A, B], [rf 1 0 2, rf 6 0 5, ri 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, A, b, A, A, B, B, A, A, b, a, a, b, a, B, B, A, A, B],
    [rf 5 1 11, rf 1 0 2, rf 6 0 5, ri 0 0 3]),
  ([A, A, A, B, A, A, B, B, A, B, B, A, A, b, A, b], [rf 8 1 5, rf 3 0 3]),
  (
    [A, A, A, b, A, b, A, A, b, a, a, b, a, B, B, A, A, B, A, B, A, A, b, A, b],
    [rf 12 0 5, ri 8 0 1, rf 0 1 12]),
  (
    [A, A, B, A, A, B, B, A, A, b, A, b, A, A, b, a, a, b, a, B, B, A, A, B, A, B],
    [rf 3 1 6, rf 0 0 2, rf 6 0 5, ri 1 0 2]),
  (
    [A, A, B, A, A, b, a, a, b, a, B, B, A, A, B, A, B, A, A, b, A, b, A, A, B, B],
    [rf 17 1 11, rf 9 0 5, ri 5 0 1, rf 2 0 3])
]

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM32 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M32Base
end
