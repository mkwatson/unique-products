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
# Shared Witness-Table Header for Census ID 104 `m149(1,2)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M104`.
-/

@[expose] public section

namespace Classify.Data.M104Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M104`. -/
def rep : SL2ModRep 2 :=
  ⟨500000041, [⟨0, 500000040, 1, 190058517⟩,
    ⟨1, 465746752, 465746752, 211107947⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..49`). -/
def aSlice0 : List (Word 2) :=
  [[B, A, b, A, B], [], [b], [A, b, A, A, B, A, b, A, B, a],
   [b, A, A, b, b, A, b, A, A, b, b, A], [B, a, b, A, b, A, B, a],
   [A, B, a, a, B, B, a, B, a], [A, b, a, B, a, b], [A, b, A, B, A, A, b, A, B, a],
   [A, b, A, B, A, b, A, b], [A, b, a, B, a, b, b, a, B, a, b], [B, A, b, A, b],
   [B, A, b, A, B, a], [B, A, b, A, B, B, a], [A, b, a, a, B, a, b],
   [B, A, b, A, B, B, A, b, A, B, a], [A, b, a, B, A, b, A, B, a],
   [B, A, b, A, A, B, A, b, A, B, a], [B, a], [A, b, a, B, a, a, b, A, A, b, b, A],
   [A, b, a, B, a], [B, a, b, a, B, a, a, b], [A, b, a, B, a, b, A, b, A, B, a], [a, B, a, b],
   [B, A, b, A, B, a, B, a, b], [B, A, b], [A, b, b], [B, a, b, A, B, a],
   [A, b, a, B, a, a, b], [A, b, A, b, A, B, a], [A, B, a, B, A, b, A, B], [B, a, b],
   [A, b, a, B, a, B, a], [A, b, A, B], [B, A, b, A, b, a, B, a, b],
   [B, A, b, A, A, b, A, B, a], [A, b, A, b], [A, b, A, B, a],
   [a, B, B, a, a, B, A, A, b, A, B, a], [A, b, a, B, a, B, A, b, A, B, a], [A, b],
   [B, a, B, A, b, A, B, a], [A, b, a, B, a, b, A, B, a], [A, b, A, B, a, b],
   [A, b, a, B, a, b, a, a, B, a, b], [B, a, a, b], [B, a, B, a, b], [B, a, b, a, a, B, a, b],
   [A, b, A, B, A, b, A, b, a, B, a, b], [B]]
/-- Row-slice 1 of `supportA` (rows `50..95`). -/
def aSlice1 : List (Word 2) :=
  [[B, A, b, A, b, A, A, b, b, A], [B, A, b, A, B, a, b], [A, b, A, b, A, A, b, b, A],
   [A, b, a, B, a, a, b, a, B, a, b], [B, a, a, b, A, A, b, b, A], [A, b, b, a, B, a, b],
   [A, b, A, B, A, b], [A, b, A, B, a, B, a, b], [A, b, a, B, a, a, B, a, b],
   [B, a, b, a, B, a, a, B, a, b], [A, b, A, B, A, b, A, A, B, a], [B, A, A, b, A, B, a],
   [B, a, B, a], [A, B, a], [A, B, a, a, B, B, a, B, A, b, A, B, a], [B, a, b, a, B, a],
   [A, b, A, B, B, a], [A, b, a, B, a, b, b], [B, a, a, b, a, B, a, b], [B, a, b, a],
   [B, a, b, a, B, a, B, A, b, A, B, a], [B, A, b, A, A, B, a],
   [A, b, A, B, B, A, b, A, B, a], [B, a, a, B, a, b], [B, a, b, a, B, A, b, A, B, a],
   [A, b, A, A, B, a], [A, A, b, A, B, a], [B, a, b, b, a, B, a, b],
   [b, A, A, b, b, A, b, a, B, a, b], [b, A, A, b, b, A], [A, b, A, A, b, A, B, a],
   [b, a, B, a, b], [A, b, a], [A, b, a, B, a, b, a], [A, b, A, B, A, b, a, B, a, b],
   [B, B, A, b, A, B, a], [B, B, a], [A, b, A, b, a, B, a, b],
   [A, b, A, B, A, b, A, A, b, A, B, a], [B, A, b, A, B, A, A, b, A, B, a],
   [B, A, b, a, B, a, b], [b, A, A, b, b, A, b], [A, B, A, b, A, B, a],
   [a, B, B, a, a, B, a, B, a, b], [a, B, B, a, a, B], [B, a, b, b]]

/-- Sorted left support `A` (`96` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1

/-- Chunk 0 of `supportB`. -/
def supportBPart0 : List (Word 2) :=
  [[a], [], [a, B, B, a, a, B, A, A], [a, B, B, a, a, B, A], [A, A, b, b],
   [a, B, a, B, B, a, a, B], [a, B, B, a, b, A, A, b, a], [A, B, a, a], [a, B, B],
   [a, B, B, B, a, a, B], [A, A, b, A, b, a], [A, A, b, A, b, b, A, A, b, a], [B, a, a],
   [a, B, A, A, b, b, A], [a, b, A, A, b, a], [a, a, B, a, b, a, B, a], [A, A, b, A, b, b, A],
   [A, A, b, b, A], [a, B, B, a, a, B, A, A, A, b, a], [a, B, B, a, a, b, A], [A, A, b],
   [A, A, b, a, a, B], [A, A, b, a], [a, B, B, a, a, B, a, B], [A, A, b, b, A, b, A],
   [a, B, B, a, a, a, b, A, A, b, b, A], [A, A, A, b, A, B, A, b], [A], [A, A, B, a, a, B],
   [A, A, b, A], [a, B, a, B, B, a, a], [A, b, A], [a, B, A, b, b, A], [a, B, a, B],
   [a, B, A], [b, A], [a, B, B, a, B, a, a, B], [A, A, b, a, a, B, B, a, a], [b, A, A, b, a],
   [A, A, b, a, B], [a, a, b, A, A, b, b, A], [A, A, b, b, a], [a, B, B, a, B, a, a],
   [A, b, a, B, a, b, a, a], [a, B, B, a, a, B, a, B, B, a, a],
   [A, A, b, b, A, A, B, a, a, B], [a, B, B, a, a, a, B, a, b, a, B, a],
   [A, A, b, a, B, B, a, a], [B, A, b, A, B, A, B, a, a], [A, A, b, b, A, A]]

/-- Chunk 1 of `supportB`. -/
def supportBPart1 : List (Word 2) :=
  [[a, B, B, a], [A, B, a, a, B], [a, B, A, A, b, a], [A, A, B, a, a],
   [a, B, B, a, a, B, a, a], [A, b, a, B, a, b, a, b, A], [a, B, a, a],
   [a, B, B, a, a, b, A, A, b, b, A], [a, B, a, a, B], [a, B, A, B, A, b, A, B, a],
   [a, B, B, a, a, B, a, a, B], [a, B, B, a, a, b, A, A, b, a],
   [a, B, B, a, a, B, A, A, b, b, A], [A, A, b, b, A, B, a, a, B],
   [a, B, B, a, a, B, A, A, A, b, b, A], [A, b, A, A, b, a], [a, B, A, b, a],
   [A, A, b, b, A, b, A, A, b, a], [A, A, b, a, a], [a, b, A, A, b, b, A],
   [A, A, b, a, b, a, B, a, b], [A, A, b, b, A, B, a, a], [b, A, A, b, b, A], [a, B, B, a, a],
   [B, a, a, B], [A, A], [a, B, B, a, a, B, A, A, b, a], [A, A, b, b, A, b, A, A, b, b, A],
   [a, B, B, a, a, B, a], [A, A, b, b, b, A, A, b, a], [a, B, B, B, a, a],
   [A, A, b, A, A, b, b, A], [A, A, b, A, A, b, a], [a, B],
   [a, B, B, a, a, B, a, B, B, a, a, B], [A, A, b, b, b, A], [B, A, b, A, B, A, B, a, a, B],
   [a, B, B, a, b, A], [B, A, b, A, B, A], [a, B, B, a, a, B], [a, B, B, a, a, a],
   [A, A, b, b, A, A, B, a, a], [a, b, A], [A, b, A, A, b, b, A], [a, a], [a, B, a]]

/-- Sorted right support `B` (`96` words). -/
def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1

/-- Chunk 0 of `idDict`. -/
def idDictPart0 : List (Word 2 × RewriteScript) :=
[
  ([], []),
  (
    [A, A, b, b, A, B, A, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b, A, b],
    [rf 0 1 5, rf 2 0 8, rf 1 1 9]),
  (
    [A, A, b, b, A, A, b, b, A, B, A, b, A, b, A, A, b, b, A, B, A, b, A, B],
    [rf 1 1 8, rf 0 1 8]),
  ([A, B, A, b, A, B, a, B, A, b, A, B, A, b, A, b], [rf 7 1 0, rf 6 0 8, rf 0 1 1]),
  ([A, A, b, b, A, B, A, b, A, B, A, b, b], [rf 0 1 5]),
  (
    [A, A, b, A, b, A, B, A, b, A, B, a, B, A, b, A, b, A, A, b, b, A, B, A, b, A, B],
    [rf 16 1 6, rf 4 1 2, rf 5 0 8, rf 1 1 12]),
  (
    [A, A, A, b, b, A, B, A, b, A, b, A, A, b, b, A, B, A, b, A, B, A, A, b, A, b, b, A, A,
     b, b, A, B, A, b],
    [rf 10 1 6, rf 1 1 5, rf 0 1 10]),
  ([A, A, b, a, B, a, b, a, B, a, b, A, A, b, b], [ri 2 1 5, ri 0 0 8]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, a, B, B, a, a, B, A, b, A, B, A, b],
    [rf 5 0 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, A, b, b, A, A, B, a, b, a, B, a, b, a, B, B, a, a, a, b, A, A, b, b],
    [ri 7 1 7, ri 0 0 8]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, b, A, B, A, b, A, b, A, A, b, b,
     A, B, A, b, A, B],
    [rf 2 1 12, rf 1 1 8, rf 0 1 8]),
  (
    [A, A, A, b, b, A, A, B, a, a, b, a, B, a, b, a, B, B, a, a, B, a, B, a, b, a, B, B, a,
     a, a, b, A, A, b, b],
    [ri 9 1 6, ri 7 1 7, ri 0 0 8]),
  (
    [A, A, b, b, A, B, A, b, A, B, A, B, a, b, a, B, a, b, a, B, B, a, a, b],
    [ri 11 1 7, rf 0 1 5]),
  (
    [A, A, b, a, B, a, b, a, b, A, B, A, b, A, B, A, b, b, A, b, A, A, b, b],
    [rf 8 1 2, ri 2 1 5, ri 0 0 8]),
  (
    [A, A, b, a, b, a, B, a, b, a, B, B, a, a, B, A, A, b, b, A, B, A, b, A, b, A, A, b, b,
     A, B, A, b, A, B],
    [ri 3 1 6, rf 1 1 8, rf 0 1 8]),
  (
    [A, A, b, a, B, a, b, a, b, A, B, A, b, A, b, A, A, b, b, A, B, A, b, A, B, A, A, b, b,
     A, b, A, A, b, b],
    [rf 14 1 6, rf 8 1 2, ri 2 1 5, ri 0 0 8]),
  (
    [A, A, A, b, b, A, B, A, b, A, B, A, b, A, b, b, A, A, b, b, A, B, A, b],
    [rf 1 1 5, rf 0 1 10]),
  (
    [A, A, A, b, b, A, A, b, a, B, a, b, a, b, A, A, b, b, A, B, A, b],
    [rf 13 1 6, ri 0 0 8, ri 0 1 12]),
  (
    [A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, b, A, B, A, b, A, B],
    [rf 1 1 12, rf 0 1 8]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, A, b, a, B, a, b, a, a, b, A, A, b, b],
    [ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  ([A, A, A, b, b, A, A, b, a, b, A, A, b, b], [ri 0 0 8]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, a, B, a, b, a, B, a, b],
    [rf 2 1 12, ri 0 0 7, ri 0 1 0]),
  (
    [A, A, A, b, a, B, a, b, a, B, a, b, A, A, b, A, b, b, A, A, b, b, A, B, A, b],
    [rf 15 1 8, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, A, b, a, B, a, b, a, B, a, b, A, A, b, a, a, B, B, a, a, a, B, B, a, a, B],
    [rf 15 0 13, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, b, a, B, a, b, a, B, a, b, A, b, A, A, b, b, A, A, b, a, B, a, b, a, b],
    [ri 13 0 7, ri 12 1 1, ri 2 1 5, ri 0 0 8]),
  (
    [A, A, A, b, b, A, A, b, A, b, b, A, A, b, a, b, A, A, b, b, A, b, A, A, b, b],
    [ri 8 0 6, ri 0 0 8]),
  (
    [A, A, A, b, A, b, b, A, A, b, a, b, A, A, b, b, A, b, A, A, b, b, A, A, A, b, A, b, b,
     A, A, b, b, A, B, A, b],
    [ri 4 0 6, ri 1 0 3, rf 0 1 10]),
  (
    [A, A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, A, b, b, A, A, b, a, b, A, A,
     b, b, A, b, A, A, b, b],
    [ri 19 0 6, rf 3 1 12, ri 0 0 8]),
  (
    [A, A, A, b, A, b, b, A, A, b, a, b, A, A, b, b, A, b, A, A, b, b, A, A, A, b, a, a, B,
     B, a, a, a, B, B, a, a, B],
    [ri 4 0 6, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, A, b, a, b, a, B, a, b, a, B, B, a, a, B, A, A, b, A, b, b, A, A, b, a, b, A, A,
     b, b, A, b, A, A, b, b],
    [ri 19 0 6, ri 4 1 6, ri 0 0 8]),
  (
    [A, A, b, a, B, a, b, a, B, a, b, A, A, b, a, b, a, B, a, b, a, B, B, a, a, B],
    [ri 14 1 6, ri 2 1 5, ri 0 0 8]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, a, a, B, B, a, a, B, A, b, A, B],
    [rf 15 0 8, rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, b, A, A, b, b, A, B],
    [rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, A, b, A, B, A, b, A, B, a, B],
    [rf 2 1 2, rf 1 0 1, rf 7 1 2, rf 6 0 1, rf 0 1 12]),
  (
    [A, A, A, b, b, A, B, A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, A, b, b, A, A,
     b, b, A, B, A, b],
    [rf 24 1 8, rf 9 1 2, rf 8 0 1, rf 1 1 5]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, A, b, A, B, A, b, b, A, A, b, b, A, b,
     A, A, b, b, A, B],
    [rf 16 1 12, rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, A, b, b, A, A, B, a, b, A, b, b, A, A, b, a, B, a, b, a, B, a, a, b, a, B, B, a,
     a, a, b, A, A, b, b],
    [ri 15 1 5, ri 10 0 11, ri 7 1 7, ri 0 0 8]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, A, b, A, b, b, A, A, b, a, B, a, b, a, B, a, a, b,
     a, a, b, A, A, b, b],
    [ri 19 1 5, ri 14 0 11, ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, A, b, b, A, A, b, A, b, b, A, A, b, a, B, a, b, a, B, a, a, b, a, b, A, A, b, b,
     A, B, A, b],
    [rf 24 1 6, ri 0 0 8, ri 5 0 7, ri 5 1 0, ri 0 1 12]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, a, B, A, b, A, B, A, b, A, b, A, B],
    [rf 2 1 2, rf 1 0 1, rf 5 1 0, rf 4 0 8, rf 0 1 12]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, a, b, a, B, a, b, a, B, B, a, a, B,
     A, A, b, b, A, B],
    [ri 17 1 6, rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, b, A, b, A, A, b, b, A, A, b, a, B,
     a, b, a, b, A, B],
    [ri 20 0 7, ri 19 1 1, rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, B, A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, a, a, B, B, a, a, B, a, B, B, a,
     a, B, A, b, A, B, A, b],
    [rf 5 1 2, rf 4 0 1, rf 5 0 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, B, A, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b, A, b, A, A, b, A, b, b, A, A,
     b, b, A, B, A, b],
    [rf 24 1 8, rf 12 1 0, rf 7 0 12, rf 1 1 1]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, B, A, b, A, B, a, B, B, a, a, B, A, b,
     A, B, A, b, A, b],
    [rf 2 1 12, rf 0 1 5, rf 2 0 8, rf 1 1 9])
]

/-- Chunk 1 of `idDict`. -/
def idDictPart1 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, b, b, A, A, B, a, a, B, a, B, a, b, a, B, a, b, A, A, b, b, A, b, a, B, a, b,
     a, a, b, A, A, b, b],
    [ri 12 1 7, ri 11 0 0, ri 7 1 11, ri 0 0 8]),
  (
    [A, A, b, a, B, a, b, a, b, A, B, A, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b, A, b,
     A, b, A, A, b, b],
    [rf 8 1 2, ri 10 1 0, ri 2 1 5, ri 0 0 8, rf 11 1 0, rf 10 0 8, rf 5 1 0]),
  (
    [A, A, A, b, A, b, b, A, A, b, b, A, B, A, b, A, A, A, b, a, b, A, A, b, b],
    [rf 4 1 8, ri 0 0 8]),
  (
    [A, A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, a, b, A, A, b, b],
    [rf 3 1 12, ri 0 0 8]),
  (
    [A, A, A, b, a, a, B, B, a, a, a, B, B, a, a, B, A, A, A, b, a, b, A, A, b, b],
    [rf 4 0 13, ri 0 0 8]),
  (
    [A, A, A, b, a, b, a, B, a, b, a, B, B, a, a, B, A, A, b, a, b, A, A, b, b],
    [ri 4 1 6, ri 0 0 8]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, A, B, a, a, B, B, a, a, B],
    [rf 17 0 1, rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, A, b, a, B, a, b, A, b, b, A, A, b, a, B, a, b, a, B, a, a, b, A, A, b, A, b, b,
     A, A, b, b, A, B, A, b],
    [rf 26 1 8, ri 13 1 5, ri 8 0 11, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, a, B, a, b, A, b, b, A, A, b, a,
     B, a, b, a, B, a, a, b],
    [rf 2 1 12, ri 0 0 7, ri 0 1 0, ri 3 0 7, ri 2 1 1]),
  (
    [A, A, A, b, a, B, a, b, A, b, b, A, A, b, a, B, a, b, a, B, a, a, b, A, A, b, a, a, B,
     B, a, a, a, B, B, a, a, B],
    [rf 26 0 13, ri 13 1 5, ri 8 0 11, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, b, A, B, A, b, A, B, a, a, B, B, a, B, A, b, A, B, a, a, B, A, B, A, b, A, B, a,
     a, B, B, a, a, B, a, B],
    [rf 26 0 1, rf 22 1 10, rf 17 0 1, rf 14 1 9, rf 7 0 1, rf 1 1 12]),
  (
    [A, A, B, A, b, A, B, A, b, b, A, A, b, A, b, b, A, A, b, b, A, B, A, b],
    [rf 1 1 1, rf 0 1 10]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, B, A, b, A, B, A, b, b],
    [rf 2 1 12, rf 0 1 5]),
  (
    [A, A, A, b, b, A, A, B, a, a, B, B, a, b, a, B, a, b, a, a, b, A, A, b, b],
    [ri 7 1 11, ri 0 0 8]),
  ([A, B, A, b, A, B, a, B, B, a, b, a, B, a, b, A, b, b], [ri 6 1 9, rf 0 1 1]),
  (
    [A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b],
    [rf 2 1 2, rf 3 0 8, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, b, A, A, b, b, A, B, A, b],
    [rf 16 1 8, rf 2 1 2, rf 3 0 8, rf 1 1 10]),
  (
    [A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, b, a, B, a, b, a, B, B, a, B, A, b, A, B],
    [rf 1 1 12, ri 4 1 5, rf 0 1 8]),
  (
    [A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, A, b, A, B, A, b, A, B, a, B, A, b],
    [rf 2 1 2, rf 3 0 8, rf 1 1 10, rf 5 1 2, rf 6 0 8, rf 0 1 1]),
  (
    [A, A, A, b, b, A, B, A, b, A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, A, b,
     b, A, A, b, b, A, B, A, b],
    [rf 27 1 8, rf 1 1 5, rf 6 1 2, rf 7 0 8, rf 4 1 11]),
  (
    [A, A, b, a, B, a, b, a, B, B, a, B, A, b, A, B, A, b, A, b, b, A, A, b, b, A, B, A, b],
    [rf 18 1 8, ri 2 1 5, rf 1 1 5]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, b, A, B, A, b, A, A, b, A, B, A,
     b, A, B, a, B, A, b, A, B],
    [rf 2 1 12, rf 1 1 8, rf 3 1 2, rf 4 0 8, rf 0 1 12]),
  (
    [A, A, A, b, b, A, A, B, a, a, b, a, B, a, b, A, b, a, B, a, b, a, B, a, a, B, a, b, a,
     B, B, a, a, a, b, A, A, b, b],
    [ri 24 1 4, ri 16 1 5, ri 13 0 0, ri 9 1 2, ri 0 0 8]),
  (
    [A, A, A, b, b, A, A, B, a, b, a, B, a, b, A, b, b, A, B, A, b, A, B, a, a, b, A, A, b, b],
    [rf 14 1 4, ri 7 1 7, ri 0 0 8]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, b, a, B, a, b, A, b, a, B, a, b, a, B, a, a, B, a,
     b, a, a, b, A, A, b, b],
    [ri 18 1 5, ri 15 0 0, ri 12 1 1, ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, A, b, b, A, b, a, B, a, b, A, b, a, B, a, b, a, B, a, a, B, a, b, a, b, A, A, b,
     b, A, B, A, b],
    [rf 25 1 6, ri 21 1 7, ri 12 1 5, ri 9 0 0, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, B, A, b, A, B, A, b, A, b, A, B, A, b],
    [rf 2 1 2, rf 3 0 8, rf 1 1 10, rf 3 1 0, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, b, b, A, B, A, b, A, B, A, B, a, b, a, B, a, b, A, b, b, A, B, A, b, A, B, a, b],
    [rf 0 1 5, rf 9 1 4, ri 1 1 8]),
  (
    [A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, a, b, a, B, a, b, a, B, B, a, a,
     B, A, A, b, b, A, B, A, b],
    [ri 18 1 6, rf 16 1 8, rf 2 1 2, rf 3 0 8, rf 1 1 10]),
  (
    [A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, b, A, b, A, A, b, b, A, A, b, a,
     B, a, b, a, b, A, B, A, b],
    [ri 21 0 7, ri 20 1 1, rf 16 1 8, rf 2 1 2, rf 3 0 8, rf 1 1 10]),
  (
    [A, A, B, A, b, A, A, b, A, B, A, b, A, B, a, B, A, b, A, B, a, B, B, a, a, B, a, B, B,
     a, a, B, A, b, A, B, A, b],
    [rf 7 1 2, rf 8 0 8, rf 6 1 10, rf 5 0 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, a, a, B, B, a, a, B, A, b],
    [rf 7 0 8, rf 1 1 1, rf 6 0 8, rf 0 1 1]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, a, B, a, a, b, A, A, b, b, A, A,
     b, a, B, a, b, a, a, B, a, b],
    [rf 2 1 12, ri 10 0 0, ri 10 1 11, ri 0 0 7, ri 0 1 0]),
  (
    [A, A, A, b, a, B, a, a, b, A, A, b, b, A, A, b, a, B, a, b, a, a, B, a, b, A, A, b, A,
     b, b, A, A, b, b, A, B, A, b],
    [rf 28 1 8, ri 7 0 0, ri 7 1 11, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, A, b, b, A, A, b, b],
    [rf 15 1 12, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, b, A, A, b, b, A, B, A, b],
    [rf 15 1 8, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, A, b, b, A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, A, b, a, a, B,
     B, a, a, a, B, B, a, a, B],
    [rf 26 0 13, rf 12 0 8, rf 6 1 1, rf 1 1 5]),
  (
    [A, A, A, b, a, B, a, a, b, A, A, b, b, A, A, b, a, B, a, b, a, a, B, a, b, A, A, b, a,
     a, B, B, a, a, a, B, B, a, a, B],
    [rf 28 0 13, ri 7 0 0, ri 7 1 11, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, a, a, B, B, a, a, B, a, B,
     B, a, a, a, B, B, a, a, B],
    [rf 27 0 12, rf 8 0 8, rf 2 1 1, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, A, b, b, A, A, b, a, B, a, a, b, A, A, b, b, A, A, b, a, B, a, b, a, a, b, A, A,
     b, b, A, B, A, b],
    [rf 26 1 6, ri 0 0 8, ri 7 0 0, ri 7 1 11, ri 0 1 12]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, a, B, A, b, A, B, A, b, A, b],
    [rf 7 0 8, rf 1 1 1, rf 7 1 0, rf 6 0 8, rf 0 1 1]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, a, a, B, A, B, A, b, A, B, a,
     a, B, B, a, a, B, a, B, A, b],
    [rf 7 0 8, rf 1 1 1, rf 13 0 1, rf 9 1 10, rf 6 0 8, rf 0 1 1]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, a, a, b, A, A, b, b, A, B, A,
     b, A, B, A, B, a, a, B, A, b],
    [rf 21 1 6, rf 7 0 8, rf 1 1 1, rf 6 0 8, rf 0 1 1]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, A, b, a, b, a, B, a, b, a, B,
     B, a, a, B, A, A, b, b],
    [ri 21 1 6, rf 15 1 12, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, A, b, b, A, b, A, A, b, b, A,
     A, b, a, B, a, b, a, b],
    [rf 15 1 12, rf 7 0 8, rf 1 1 1, ri 2 0 0, ri 1 1 12])
]

/-- Chunk 2 of `idDict`. -/
def idDictPart2 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, a, a, B, B, a, a, B, a, B,
     B, a, a, B, A, b, A, B, A, b],
    [rf 8 0 8, rf 2 1 1, rf 5 0 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, A, b, b, A, A, B, a, a, b, A, A, b, b, A, A, b, a, B, a, b, a, a, B, a, b, a, B,
     B, a, a, a, b, A, A, b, b],
    [ri 23 1 4, ri 9 0 0, ri 9 1 11, ri 0 0 8]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, b, A, B, A, b, A, B, a, B, A, b],
    [rf 7 0 8, rf 1 1 1, rf 5 1 2, rf 6 0 8, rf 0 1 1]),
  (
    [A, A, A, b, b, A, B, A, b, A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, b, b,
     A, A, b, b, A, B, A, b],
    [rf 26 1 8, rf 1 1 5, rf 11 0 8, rf 4 1 2]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, a, b, a, B, a, b, a, B, B, a, a, B,
     A, A, b, b, A, B, A, b],
    [ri 17 1 6, rf 15 1 8, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, b, A, b, A, A, b, b, A, A, b, a, B,
     a, b, a, b, A, B, A, b],
    [rf 7 0 8, rf 1 1 1, ri 7 0 7, ri 6 1 1, rf 0 1 10]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, b, A, B, A, b, A, A, B, A, b, A,
     B, a, a, B, B, a, a, B],
    [rf 2 1 12, rf 1 1 8, rf 6 0 1, rf 0 1 12]),
  (
    [A, A, B, a, a, B, B, a, a, B, A, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b],
    [rf 3 0 8, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, B, A, b, b, A, A, b, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b],
    [rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, a, a, B, a, b, a, B, a, b, A, A,
     b, b, A, b, a, B, a, b],
    [rf 2 1 12, ri 0 0 7, ri 7 1 7, ri 6 0 0, ri 0 1 0]),
  (
    [A, A, B, A, b, A, b, A, B, A, b, A, B, a, B, a, B, B, a, a, B, A, b, A, B, A, b],
    [rf 6 1 2, rf 5 0 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, A, b, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b, A, A, B, A, b, A, b, b, A, A,
     b, b, A, B, A, b],
    [rf 24 1 8, rf 12 1 0, rf 7 0 12, rf 1 1 5]),
  (
    [A, A, A, b, a, a, B, a, b, a, B, a, b, A, A, b, b, A, b, a, B, a, b, A, A, b, A, b, b,
     A, A, b, b, A, B, A, b],
    [rf 26 1 8, ri 6 1 7, ri 5 0 0, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, B, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, b, A, B, a, B, B, a, a, B,
     A, b, A, B, A, b],
    [rf 4 1 12, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, A, b, b, A, A, B, a, b, a, a, B, a, b, a, B, a, b, A, A, b, b, A, b, a, B, B, a,
     a, a, b, A, A, b, b],
    [ri 12 1 7, ri 11 0 0, ri 7 1 7, ri 0 0 8]),
  (
    [A, A, A, b, a, a, B, a, b, a, B, a, b, A, A, b, b, A, b, a, B, a, b, A, A, b, a, a, B,
     B, a, a, a, B, B, a, a, B],
    [rf 26 0 13, ri 6 1 7, ri 5 0 0, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, A, b, a, a, B, a, b, a, B, a, b, A, A, b, b, A, b,
     a, a, b, A, A, b, b],
    [ri 7 0 7, ri 6 1 1, ri 0 0 8, ri 9 1 5, ri 8 0 7]),
  (
    [A, A, A, b, b, A, A, b, a, a, B, a, b, a, B, a, b, A, A, b, b, A, b, a, b, A, A, b, b,
     A, B, A, b],
    [rf 24 1 6, ri 0 0 8, ri 6 1 7, ri 5 0 0, ri 0 1 12]),
  (
    [A, A, B, a, B, A, b, A, B, A, b, A, b, A, B, a, B, B, a, a, B, A, b, A, B, A, b],
    [rf 20 1 0, rf 15 0 12, rf 4 1 0, rf 3 0 8, rf 1 1 10]),
  (
    [A, A, B, a, a, b, A, A, b, b, A, B, A, b, A, B, A, B, a, a, B, A, b, A, B, a, B, B, a,
     a, B, A, b, A, B, A, b],
    [rf 5 1 6, rf 3 0 8, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, B, A, b, a, b, a, B, a, b, a, B, B, a, a, B, A, A, b, b, A, B, a, B, B, a, a, B,
     A, b, A, B, A, b],
    [ri 5 1 6, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, B, A, b, b, A, b, A, A, b, b, A, A, b, a, B, a, b, a, b, A, B, a, B, B, a, a, B,
     A, b, A, B, A, b],
    [ri 8 0 7, ri 7 1 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, B, a, B, B, a, a, B, A, b, A, B, A, b, A, A, B, a, a, B, B, a, a, B, a, B, B, a,
     a, B, A, b, A, B, A, b],
    [rf 16 0 1, rf 16 1 6, rf 21 0 8, rf 20 1 9, rf 10 1 2, rf 3 0 7]),
  (
    [A, A, b, A, B, a, a, B, B, a, a, B, A, b, A, b, A, A, b, b, A, B, A, b, A, B],
    [rf 15 1 6, rf 5 0 8, rf 1 1 12]),
  (
    [A, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, a, B, a, a, b, a, B, a, b, a, B,
     B, a, a, B, a, B, a, b],
    [ri 21 1 6, rf 2 1 12, ri 0 0 7, ri 0 1 0]),
  (
    [A, A, A, b, a, B, a, a, b, a, B, a, b, a, B, B, a, a, B, a, B, a, b, A, A, b, A, b, b,
     A, A, b, b, A, B, A, b],
    [ri 7 1 6, rf 15 1 8, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, A, b, b, A, A, B, a, b, a, B, a, a, b, a, B, a, b, a, B, B, a, a, B, a, B, B, a,
     a, a, b, A, A, b, b],
    [ri 13 1 6, ri 7 1 7, ri 0 0 8]),
  (
    [A, A, A, b, a, B, a, a, b, a, B, a, b, a, B, B, a, a, B, a, B, a, b, A, A, b, a, a, B,
     B, a, a, a, B, B, a, a, B],
    [ri 7 1 6, rf 15 0 13, ri 3 1 5, ri 1 0 8]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, A, b, a, B, a, a, b, a, B, a, b, a, B, B, a, a, B,
     a, a, b, A, A, b, b],
    [ri 17 1 6, ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, A, b, b, A, A, b, a, B, a, a, b, a, B, a, b, a, B, B, a, a, B, a, b, A, A, b, b,
     A, B, A, b],
    [ri 11 1 6, rf 13 1 6, ri 0 0 8, ri 0 1 12]),
  (
    [A, A, b, A, B, a, B, A, b, A, B, A, b, A, b, A, b, A, A, b, b, A, B, A, b, A, B],
    [rf 16 1 6, rf 6 1 0, rf 5 0 8, rf 1 1 12]),
  (
    [A, A, b, A, B, a, a, B, A, B, A, b, A, B, a, a, B, B, a, a, B, a, B, A, b, A, b, A, A,
     b, b, A, B, A, b, A, B],
    [rf 26 1 6, rf 12 0 1, rf 8 1 10, rf 5 0 8, rf 1 1 12]),
  (
    [A, A, b, A, B, a, a, b, A, A, b, b, A, B, A, b, A, B, A, B, a, a, B, A, b, A, b, A, A,
     b, b, A, B, A, b, A, B],
    [rf 7 1 6, rf 15 1 6, rf 5 0 8, rf 1 1 12]),
  (
    [A, A, b, A, B, A, b, a, b, a, B, a, b, a, B, B, a, a, B, A, A, b, b, A, b, A, A, b, b,
     A, B, A, b, A, B],
    [ri 7 1 6, rf 1 1 12, rf 0 1 8]),
  (
    [A, A, b, A, B, A, b, b, A, b, A, A, b, b, A, A, b, a, B, a, b, a, b, A, b, A, A, b, b,
     A, B, A, b, A, B],
    [rf 24 1 6, rf 1 1 12, ri 5 0 0, ri 4 1 12]),
  (
    [A, A, b, A, A, b, b, A, B, A, b, A, B, A, A, b, A, B, a, a, B, B, a, a, B, a, B, B, a,
     a, B, A, b, A, B, A, b],
    [rf 2 1 6, rf 5 0 1, rf 1 1 10, rf 2 0 8, rf 0 1 10]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, b, a, B, a, b, a, B, B, a, a, B, a, B, a, b, a, a,
     b, A, A, b, b],
    [ri 12 1 5, ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, b, b, A, B, A, b, A, B, B, A, b, A, B, A, b, A, b, A, B, A, b, A, b],
    [rf 0 1 5, rf 3 1 0, rf 2 0 8, rf 1 1 9]),
  (
    [A, A, B, A, b, A, b, A, A, b, b, A, B, A, b, A, B, B, A, b, A, B, A, A, b, A, B, A, b,
     A, b, A, B, A, b],
    [rf 6 1 6, rf 20 1 12, rf 14 1 12, rf 15 0 12, rf 8 1 0, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, A, b, b, A, A, b, a, B, a, b, a, b, A, A, b, A, b, b, A, A, b, a, b, A, A, b, b,
     A, b, a, B, B, a, a, B],
    [ri 17 0 6, ri 0 0 8, ri 0 1 12, ri 8 1 2, rf 0 1 10]),
  ([A, A, b, a, b, a, B, B, a, a, B, A, B, A, b, b], [ri 3 1 2, rf 0 1 5]),
  (
    [A, A, A, b, b, A, A, b, a, B, a, b, a, b, A, A, b, a, b, a, B, B, a, a, B],
    [ri 0 0 8, ri 0 1 12, ri 8 1 2, rf 0 1 10]),
  (
    [A, A, b, b, A, B, a, B, a, b, a, B, a, b, A, A, b, b, A, b, a, B, a, b, A, b, a, b],
    [ri 7 1 7, ri 6 0 0, ri 5 1 8, ri 0 0 12]),
  (
    [A, A, A, b, b, A, A, b, a, b, A, A, b, a, b, a, B, a, b, a, B, B, a, a, B],
    [ri 0 0 8, ri 0 1 7]),
  (
    [A, A, b, A, B, A, b, A, b, A, B, A, b, A, B, B, A, b, A, B, a, a, B, B, a, a, B],
    [rf 18 0 1, rf 15 1 9, rf 8 1 2, rf 7 0 1, rf 1 1 12])
]

/-- Chunk 3 of `idDict`. -/
def idDictPart3 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, A, b, A, B, B, A, b, A, B, a, a, B, B, a, a, B, A, A, b, A, B, A, A, b, A, B,
     A, b, A, b, A, B, A, b],
    [rf 12 0 8, rf 7 1 0, rf 20 1 12, rf 14 1 12, rf 15 0 12, rf 8 1 0, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, A, b, b, A, A, b, a, B, a, b, a, b, A, b, a, B, a, b, a, B, B, a, B, A, b],
    [ri 15 1 5, rf 13 1 6, ri 0 0 8, ri 0 1 12]),
  (
    [A, A, A, b, b, A, b, a, B, a, b, A, b, a, B, a, b, a, B, a, a, b, A, A, b, a, b, a, B,
     a, b, a, B, B, a, a, B],
    [ri 25 1 6, ri 12 1 5, ri 9 0 0, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, A, B, A, b, A, b, A, B, A, b],
    [rf 20 1 12, rf 14 1 12, rf 15 0 12, rf 8 1 0, rf 7 0 8, rf 1 1 1]),
  (
    [A, A, A, b, b, A, b, A, A, b, b, A, A, b, a, B, a, b, a, a, B, a, b, a, b, A, A, b, b,
     A, B, A, b],
    [rf 24 1 6, ri 20 1 7, ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, B, A, b, A, A, B, A, b, A, B, a, B, A, b, A, B, A, A, b, A, B, A, A, b, A, B, A,
     b, A, b, A, B, A, b],
    [rf 30 1 12, rf 24 1 12, rf 25 0 12, rf 19 1 12, rf 13 1 0, rf 10 0 1, rf 6 1 10,
     rf 7 0 8, rf 1 1 1]),
  (
    [A, A, b, A, B, A, A, b, A, B, A, b, b, A, A, b, b, A, b, A, A, b, b, A, b, A, A, b, b,
     A, B, A, b, A, B],
    [rf 6 1 12, rf 1 1 12, rf 0 1 8]),
  (
    [A, A, A, b, b, A, B, a, b, a, B, a, a, b, a, B, a, b, A, b, a, B, a, b, a, a, B, a, b,
     a, a, b, A, A, b, b],
    [ri 19 1 5, ri 16 0 0, ri 12 1 2, ri 6 1 7, ri 7 0 7, ri 6 1 1, ri 0 0 8]),
  (
    [A, A, A, b, b, A, b, a, B, a, b, a, B, B, a, a, B, a, b, A, A, b, b],
    [ri 6 1 5, ri 0 0 8])
]

/-- Canonical deduplicated identity-word dictionary (`144` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
  idDictPart0 ++ idDictPart1 ++ idDictPart2 ++ idDictPart3

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM104 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M104Base
end
