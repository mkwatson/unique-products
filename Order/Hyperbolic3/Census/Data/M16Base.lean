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
# Shared Witness-Table Header for Census ID 16 `m006(3,1)`

Exports the modular representation, sorted supports `supportA` and `supportB`, and canonical
identity dictionary `idDict` for the parallel row-chunk modules of `M16`.
-/

@[expose] public section

namespace Classify.Data.M16Base

open Classify Classify.Codec

/-- Modular `SL₂(ℤ/Pℤ)` distinctness representation for `M16`. -/
def rep : SL2ModRep 2 :=
  ⟨500000069, [⟨0, 500000068, 1, 173584175⟩,
    ⟨1, 131338593, 163268369, 406670857⟩]⟩

/-- Row-slice 0 of `supportA` (rows `0..55`). -/
def aSlice0 : List (Word 2) :=
  [[a], [b], [B, A, B, A, B, A, B], [a, b, a, B, a, b], [a, b, a, B, A, B, A, B, A, b],
   [B, B, A, B, A, B, A], [a, a, b, a, B, A, B, A, b, a, b, a], [A, B, A, B, A, B, B],
   [a, a, b, a, B, a], [B, a, b, a, b, a, b], [a, b, a, b, a], [A, B, A, A],
   [a, b, a, b, A, B, A, A, B, A, B, A], [b, A, B, A, A, b, a, a, b, a, B],
   [a, b, a, b, A, B, A, B, A, b], [a, b, a, B, A, b], [a, b, a, b, b, a, a, b, a, B],
   [A, B, A, B, a, b, a, b, a, b], [A, B, A, A, b], [a, b, a, B, B, A, b], [B, a, b, a, B, B],
   [A, B, A, B, a, B], [A, B, A, B, A, B, A, B, A, b], [a, b, a, b, a, b], [A, B, A, B, a],
   [B, B, a], [a, b, a, b, A, B, A, A, B, A, B, A, B], [a, b, a, b, b, a, b],
   [a, b, a, B, B, A], [B, A, B, A, B, A], [A, B, A, A, B, A, B, A, b], [B, A],
   [A, B, A, B, A, B], [a, a, b, a, B, a, B], [B, B, B, A, B], [a, b, a, b, A, B],
   [a, a, b, a, B, A, B, A, b, a, b, a, b], [a, b, a, b, A], [A, B, A, B, B, A, b], [b, a],
   [B, B, B, A, b], [B, B, a, B], [b, A, B, A, A, b, a], [A, B, A, b, a, B],
   [B, a, b, a, b, a, B], [A, B, A, b, A, B, A, B, A, B], [a, B], [b, A, B, A, A, b, a, B],
   [a, b, a, b, a, b, a, b, a, B], [a, b, a, B, a, B], [A, B, A, b, a, b], [b, a, B], [A],
   [A, B, A, b, A, B], [a, a, b, a, B, a, a, b, a, B], [a, b, a, B, B, A, B]]
/-- Row-slice 1 of `supportA` (rows `56..111`). -/
def aSlice1 : List (Word 2) :=
  [[a, b, a, b, A, B, B], [a, b, a, a, b], [B, B, A, b], [B, a, b], [a, b, a, a],
   [b, A, B, A, A, b, a, b], [A, B, A, b, A, b], [a, b, a, B, A, B, A, B, A, B], [B, B, A, B],
   [A, B, A, A, B, A, B, A, B], [a, b, a, b, A, B, A, B, A], [a, b, a, a, b, a, b, a, B],
   [a, b, a, B, A, B, A, B, A], [A, B, A, b, a, b, a, b, a, b],
   [A, B, A, B, a, b, a, b, a, a, b, a, B], [B, a, b, b], [a, b, a, a, b, a, b, a, b],
   [a, b, a, b, a, b, b], [A, B, A, b, a, b, b], [A, B, A, A, B, B], [A, B, A, B, B, A, B],
   [b, a, b], [b, a, a, b, a, B], [B, B, a, b], [a, b, a, b, b, a], [B, B, A],
   [A, B, A, b, A], [A, B], [B, B, A, B, B], [A, B, B], [a, b, a, b, A, B, A, B, A, B],
   [B, B, B, A], [a, b, a, b, a, b, a, b, a, a, b, a, B], [B, B, A, B, A, B, A, b],
   [a, b, a, a, B], [a, b, a, B, A], [a, b, a, b, b, a, B], [a, b], [A, b], [B, B, a, b, b],
   [a, b, a, b, a, b, a, b, a, b], [A, B, A, B, A, B, A, B, A, B], [a, b, a, b, A, b],
   [A, B, A, B, A, b], [a, b, a, B, A, B, B], [A, B, A, b, a, b, a, b, a, a, b, a, B],
   [a, b, a, a, b, b], [B, a], [B, a, B], [A, B, A, b], [A, B, A, B, a, b, a, b, a, B],
   [a, b, a, a, b, a, b, a], [B, B, A, B, A, B, A, B], [a, b, a, B, A, B], [A, B, A, B, A],
   [B, A, B, A, B, A, b]]
/-- Row-slice 2 of `supportA` (rows `112..143`). -/
def aSlice2 : List (Word 2) :=
  [[a, b, a, B, a, b, a, b, a, a, b, a, B], [A, B, A, b, A, B, A, B, A], [B],
   [A, B, A, B, A, B, A, B, A], [A, B, A, b, a], [A, B, A, b, A, B, A, A, B, B],
   [a, b, a, b, a, B], [B, A, B, B], [A, B, A, B, B, A], [A, B, A, b, a, b, a, b, a, B],
   [A, B, A, B, a, b, b], [B, a, b, a, b, a], [a, b, a, B], [a, b, a, b, A, B, A, A, B, B],
   [A, B, A, b, a, b, a, b, a], [a, b, a, B, a, b, a, b, a, B], [a, b, b],
   [A, B, A, b, A, B, B], [B, a, b, a, b, a, a, b, a, B], [A, B, A, A, B, A, B, A],
   [A, B, A, B, a, b], [a, b, a, B, a, b, a, b, a], [a, b, a, B, a, b, a, b, a, b],
   [a, b, a, B, a, b, b], [B, A, b], [a, b, a, b, A, B, A, A, B, A, B, A, b],
   [A, B, A, B, a, b, a, b, a], [A, B, A, b, A, B, A, B, A, b], [a, a, b, a, B, a, b],
   [a, a, b, a, B, A, B, A, b, a, b, a, B], [a, b, a, b, a, b, a, b, a], [a, b, a, B, a]]

/-- Sorted left support `A` (`144` words). -/
def supportA : List (Word 2) :=
  aSlice0 ++ aSlice1 ++ aSlice2

/-- Chunk 0 of `supportB`. -/
def supportBPart0 : List (Word 2) :=
  [[], [B, a, b, a, B, a, b, a, b, A, B, A], [B, a, b, a, B, a, b, a],
   [b, A, B, A, A, B, A, A, B, A, B], [B, a, b, a, B, A, B, A, b, A, B, A],
   [b, b, A, B, A, b, A, B, A, b], [a, b, a, a, b, A, B, A, b],
   [b, b, A, B, A, b, A, B, A, B, A, A, B, A], [a, b, a, b], [A, B, A, B, a, b, a],
   [a, b, a, a, b, A, B, A], [A, B, A, A, B, A, B, A, b, a, a, b, a, B],
   [b, A, B, A, b, a, a, b, a], [B, a, b, a, B, a, b, a, B], [A, B, A, B],
   [b, A, B, A, A, B, a, b, a, b, a, a, b, a], [b, b, A, B, A, b, a, a, b, a, b],
   [b, A, B, A, b, A, B, A, B, a, b, a], [A, B, A, A, B, A, B, A, b], [a, b, a],
   [b, A, B, A, A, B, a, b, a, b], [B, a, b, a, B, a, b, a, b, a, a, b, a, B],
   [A, B, A, A, B, a, b, a, B], [a, b, a, a, b, A, B, A, B],
   [b, b, A, B, A, b, A, B, A, B, a, b, a], [B, a, b, a, B, A, B, A, b, a, a, b, a],
   [A, B, A, b, a, a, b, a], [B, a, b, a, B, A, A, B, A], [b, A, B, A, b, A, B, A],
   [b, A, B, A, A, B, a, b, a, b, a, a, b, a, B], [A, B, A, A, B, a, b, a, b, a, a, b, a],
   [b, A, B, A, b, A, B, A, B], [b, b, A, B, A, b, A, B, A, B], [b, A, B, A, b, A, B, A, b],
   [b, A, B, A, A, B, A, B, A, B], [B, a, b, a, B, A, B, A, B, A, A, B, A],
   [a, b, a, b, a, a, b, a], [b, A, B, A, A, B, A, B, A, b], [A, B, A, A, B, A, A, B, A],
   [a, b, a, B, a, b, a], [B, a, b, a, B, A, B, A, B, a, b, a],
   [b, A, B, A, A, B, a, b, a, B], [A, B, A, A, B, A, A, B, A, B],
   [A, B, A, b, a, a, b, a, b], [A, B, A, A, B, a, b, a, b, A, B, A],
   [a, b, a, B, a, b, a, B], [A, B, A, A, B, A, B, A, B], [B, a, b, a, B, A, B, A, B],
   [A, B, A, A, B, a, b, a, b], [A, B, A, A, B, a, b, a, B, B]]

/-- Chunk 1 of `supportB`. -/
def supportBPart1 : List (Word 2) :=
  [[b, A, B, A, b, a, a, b, a, B], [a, b, a, a, b, A, B, A, B, A, A, B, A],
   [B, a, b, a, B, A, B, A, b], [A, B, A, A, B, A, B, A, b, a, a, b, a],
   [b, A, B, A, A, B, A, B, A, b, a, a, b, a, B], [A, B, A, B, A, A, B, A],
   [a, b, a, a, b, a, a, b, a, B], [A, B, A, A, B, a, b, a],
   [A, B, A, A, B, A, B, A, B, A, A, B, A], [b, A, B, A, A, B, a, b, a, b, A, B, A],
   [B, a, b, a, B, A, B, A, b, a, a, b, a, B], [b, A, B, A, A, B, a, b, a, B, B], [A, B, A],
   [A, B, A, A, B, A, B, A, B, a, b, a], [b, A, B, A, A, B, A, B, A, b, a, a, b, a],
   [A, B, A, A, B, A, B, A, b, A, B, A], [b, b, A, B, A, b, A, B, A],
   [a, b, a, a, b, a, a, b, a, b], [b, A, B, A, A, B, A, B, A, b, A, B, A],
   [A, B, A, b, A, B, A, b], [a, b, a, B, A, A, B, A, B],
   [b, A, B, A, b, A, B, A, B, A, A, B, A], [b, b, A, B, A, b, a, a, b, a, B],
   [A, B, A, b, a, a, b, a, B], [A, B, A, b], [b, A, B, A, A, B, a, b, a],
   [b, A, B, A, b, a, a, b, a, b], [B, a, b, a, B, A, B, A], [a, b, a, B, A, A, B, A],
   [B, a, b, a, B, a, b, a, b, a, a, b, a], [b, A, B, A, A, B, A, B, A, B, a, b, a],
   [a, b, a, b, A, B, A], [a, b, a, a, b, a, a, b, a], [a, b, a, b, a, a, b, a, B],
   [a, b, a, B, a, b, a, B, B], [B, a, b, a, B, a, b, a, B, B],
   [B, a, b, a, B, A, A, B, A, B], [b, A, B, A, A, B, A, A, B, A], [a, b, a, B],
   [b, A, B, A, A, B, A, B, A], [a, b, a, a, b, A, B, A, B, a, b, a],
   [A, B, A, A, B, A, B, A], [A, B, A, A, B, a, b, a, b, a, a, b, a, B],
   [b, b, A, B, A, b, a, a, b, a], [b, A, B, A, A, B, A, B, A, B, A, A, B, A],
   [B, a, b, a, B, a, b, a, b], [A, B, A, b, A, B, A]]

/-- Sorted right support `B` (`97` words). -/
def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1

/-- Chunk 0 of `idDict`. -/
def idDictPart0 : List (Word 2 × RewriteScript) :=
[
  ([], []),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B],
    [rf 0 0 4, ri 1 1 3]),
  ([A, A, B, A, B, A, A, B, A, B, a, b, a, B, A, B], [rf 0 0 9]),
  ([A, A, A, B, A, b, b, b, A, B], [rf 0 1 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B, a, b, a, B, A, B],
    [ri 6 0 10, rf 0 0 9]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B],
    [ri 12 0 5, rf 0 0 4]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B],
    [ri 12 0 10, rf 0 0 4]),
  ([A, A, B, A, B, A, A, B, A, B, A, A, B, A, b, b, A, B], [rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, A, B, A, B, A, A, B, A, b, A, B],
    [rf 11 0 12, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, A, B, a, b, a, b, a, a, b, a, b, A, B, A,
     b, A, B, A, b, A, B],
    [ri 17 0 13, rf 11 0 12, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B,
     A, A, B, A, b, A, B],
    [ri 15 0 10, rf 11 0 12, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, A, B, a, b, a, b, A, B, A, b, a, b, a, a,
     b, A, B, A, b, A, B],
    [ri 17 0 8, rf 11 0 12, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B, A, A,
     B, A, b, A, B],
    [ri 17 1 2, rf 11 0 12, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B,
     A, A, B, A, b, A, B],
    [ri 15 0 5, rf 11 0 12, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, b, b, A, B],
    [ri 11 0 5, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, A, B, A, A, B, A, B, a, b, a, b, A, B],
    [rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, B, B, a, b, a, B, A, B, A, A, B, A, B, a, b, a, b, A, B],
    [rf 6 0 0, ri 5 1 7, rf 0 1 9]),
  ([A, A, A, B, A, B, a, b, a, a, a, b, a, b, A, B], [ri 5 1 7, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, b, a, a, b, a, b, A, B, A, b, A, B, A, B, a, b, a, B, A, B,
     A, A, b, A, B],
    [ri 6 0 13, rf 6 0 6, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, b, a, a, b, a, b, A, B, A, b, a, b, a, b, b, A, B],
    [ri 6 0 13, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, b, a, a, b, a, b, A, B, A, b, A, B, A, b, b, A, B, A, A, B,
     A, B, A, A, b, A, B],
    [ri 6 0 13, rf 12 1 3, rf 6 0 6, rf 0 1 9]),
  (
    [A, A, B, A, b, b, A, B, A, A, B, a, a, b, a, B, B, B, A, B, A, B],
    [ri 11 1 3, rf 6 0 11, rf 0 1 8]),
  (
    [A, A, B, A, B, A, A, b, b, A, B, A, A, b, a, a, b, a, b, A, B, A, b, A, B, A, b, b, A, B],
    [ri 13 0 10, rf 7 1 3, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, b, A, B, A, A, B, a, a, b, a, B, B, B, A, B, A, B, A, B, A, B, A, A, B, a,
     b, a, B, B, B, a, b, a, B],
    [ri 28 1 2, ri 10 1 3, rf 5 0 11, rf 6 0 11, rf 0 1 8]),
  (
    [A, A, B, A, B, A, A, B, A, b, A, B, A, A, B, a, a, b, a, B, B, B, A, B, A, B, A, B, A, B],
    [ri 15 1 3, rf 10 0 11, rf 9 1 3, rf 0 0 9]),
  ([A, A, B, a, a, b, a, B, B, B, A, B, A, B, a, b, a, B, A, B], [ri 3 1 3, rf 0 0 9]),
  ([A, A, B, A, B, a, b, a, B, A, B, a, b, a, B, B, B, B], [rf 0 0 4, ri 1 1 6]),
  (
    [A, A, B, a, a, b, a, B, B, a, a, b, a, b, A, B, A, b, a, b, a, B, a, b, a, B, A, B],
    [ri 9 0 9, ri 3 1 3, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, b, a, b, a, b, a, b, b, b, A, B, A, A, b, a, a, b, a,
     B, a, b, a, B, a, b, a, B, A, B],
    [rf 17 1 4, ri 13 0 1, ri 6 0 15, ri 8 1 2, rf 0 0 9]),
  (
    [A, A, B, A, B, a, b, a, B, a, b, a, b, a, b, a, b, a, b, b, b, A, B, A, A, b, a, a, b,
     a, B, a, b, a, a, b, A, B, A, B],
    [rf 18 1 4, ri 14 0 1, ri 13 1 3, ri 9 0 8, rf 0 0 4]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, b, a, b, a, b, a, b, b, b, A, B, A,
     A, b, a, a, b, a, B, a, b, a, B],
    [rf 0 0 4, rf 15 1 4, ri 11 0 1, ri 2 0 1, ri 1 1 3]),
  (
    [A, A, B, A, B, a, a, b, a, B, B, B, a, b, A, B, A, B, a, b, a, B, A, B],
    [ri 5 1 3, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, a, b, b, b, A, B, A, A, b, a, a, b, a, B, B, a, b, a, B, a, b, a,
     B, A, B],
    [rf 8 1 4, ri 6 0 15, ri 8 1 2, rf 0 0 9]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, b, b, b, A, B, A, A, b, a, a, b, a, B, B, a,
     b, a, B],
    [rf 0 0 4, rf 6 1 4, ri 2 0 1, ri 1 1 3]),
  (
    [A, A, B, A, b, A, B, A, A, B, a, a, b, a, B, B, B, A, B, A, B, A, B, A, B, A, b, a, a,
     b, a, b, A, B, A, b, a, b, a, B],
    [ri 26 0 10, ri 10 1 3, rf 5 0 11, rf 6 0 11, rf 0 1 8]),
  ([A, A, B, B, B, B, a, b, a, B, A, B, a, b, a, B, A, B], [ri 3 1 9, rf 0 0 9]),
  (
    [A, A, B, A, b, b, A, B, A, A, B, B, B, B, a, b, a, B, A, B],
    [rf 4 1 3, ri 5 1 2, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, A, B, A, b, b, b, b, a, a, b, a, B, B, a, b, a, B, a, b, a, B, A, B],
    [ri 14 1 3, rf 11 1 4, ri 6 0 5, rf 0 0 9]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, A, B, A, b, b, b, b, a, a, b, a, B, B, a, b, a, B],
    [rf 0 0 4, ri 12 1 3, rf 9 1 4, ri 1 0 8]),
  (
    [A, A, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B, A, A, B, A, b, b, A, B],
    [ri 8 1 2, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, A, B, A, B, A, A, B, A, B, a, b, a, B, B, A, B],
    [rf 10 0 8, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, b, b, A, B, A, b, a, b, a, a, b, a, b, a, b, a, b, a,
     B, a, b, a, B, A, B],
    [ri 12 0 5, ri 6 0 10, rf 0 0 9]),
  (
    [A, A, B, A, B, A, B, A, B, A, A, B, A, B, a, b, a, B, B, A, B, A, b, a, a, b, a, b, A,
     B, A, b, a, b, a, B],
    [ri 22 0 10, rf 5 0 8, rf 0 0 4]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, b, b, A, B, A, b, a, b, a, a, b, a,
     b, a, b, a, b, a, B],
    [ri 18 0 5, ri 12 0 10, rf 0 0 4]),
  (
    [A, A, B, A, B, A, A, B, a, b, a, b, a, a, b, a, b, A, B, A, b, A, B, A, b, b, A, B],
    [ri 8 0 13, rf 2 0 12, rf 0 1 9])
]

/-- Chunk 1 of `idDict`. -/
def idDictPart1 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, A, B, A, B, A, B, A, A, B, A, B, a, b, a, B, B, A, B, A, A, B, a, b, a, B, B,
     B, a, b, a, B],
    [rf 5 0 8, rf 0 0 4, ri 1 1 3]),
  (
    [A, A, B, A, B, A, B, A, B, A, A, B, A, B, a, b, a, B, B, A, B, A, b, A, B, A, b, a, b,
     a, a, b, a, b, a, B],
    [ri 22 0 5, rf 5 0 8, rf 0 0 4]),
  (
    [A, A, B, A, B, A, A, B, a, b, a, b, A, B, A, b, a, b, a, a, b, A, B, A, b, b, A, B],
    [ri 8 0 8, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B, A, A, B, A, b, b, A, B],
    [ri 6 0 10, rf 2 0 12, rf 0 1 9]),
  ([A, A, B, A, b, b, b, a, a, b, a, B, B, B], [ri 7 1 3, rf 0 1 8]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, A, b, b, A, B, A, A, B, B, B, a, b, a, B],
    [rf 0 0 4, rf 2 1 4, ri 1 1 3]),
  (
    [A, A, B, A, B, A, A, b, b, A, B, A, A, B, B, B, a, b, a, B, a, b, a, B, A, B],
    [rf 7 1 3, ri 8 1 2, rf 0 0 9]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, a, b, a, b, a, a, b, a, b, A, b, A, B],
    [ri 6 0 2, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, B, a, b, a, B, A, B, A, A, B, A, B, A, b, a, a, b, a,
     b, A, b, A, B],
    [rf 11 0 0, ri 6 0 2, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, a, b, A, B, A, B, a, b, a, B, A, B, A, A, B, a, b, a,
     b, A, b, A, B],
    [rf 13 0 3, ri 6 0 2, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, B, A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a,
     b, A, b, A, B],
    [rf 11 0 5, ri 6 0 2, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, a, b, A, B, A, b, b, b, A, B, A, b, a, a, b, a, b, A,
     b, A, B],
    [rf 13 1 7, ri 6 0 2, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, a, b, A, B, A, B, A, A, B, A, B, a, b, a, B, a, b, a,
     b, A, b, A, B],
    [rf 13 0 8, ri 6 0 2, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B, A, A,
     B, A, B, A, B, A, B, a, b, a, b, A, B],
    [ri 17 1 2, rf 11 0 12, rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, B, A, B, A, A, B, A, B, A, A, B, A, B, A, B, A, B, a,
     b, a, b, A, B],
    [rf 11 0 12, rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, B, A, B, A, A, B, a, b, a, b, a, a, b, a, b, A, B, A,
     b, A, B, A, B, A, B, A, B, a, b, a, b, A, B],
    [ri 17 0 13, rf 11 0 12, rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B,
     A, A, B, A, B, A, B, A, B, a, b, a, b, A, B],
    [ri 15 0 5, rf 11 0 12, rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, B, A, B, A, A, B, a, b, a, b, A, B, A, b, a, b, a, a,
     b, A, B, A, B, A, B, A, B, a, b, a, b, A, B],
    [ri 17 0 8, rf 11 0 12, rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B,
     A, A, B, A, B, A, B, A, B, a, b, a, b, A, B],
    [ri 15 0 10, rf 11 0 12, rf 6 0 11, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, B, a, b, a, B, A, B, A, A, B, a, a, b, a, B, A, B],
    [rf 6 0 3, ri 6 1 6, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, B, B, A, b, b, b, A, B, A, A, b, a, B, A, B],
    [rf 10 1 6, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, b, A, B, a, a, b, a, B, B, B, a, b, b, a, b, a, B, a,
     b, a, B, A, B],
    [ri 14 1 3, ri 6 0 10, rf 0 0 9]),
  (
    [A, A, B, A, B, B, A, b, b, b, A, B, A, A, b, a, B, A, B, A, b, a, a, b, a, b, A, B, A,
     b, a, b, a, B],
    [ri 20 0 10, rf 5 1 6, rf 0 0 4]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, b, A, B, a, a, b, a, B, B, B, a, b,
     b, a, b, a, B],
    [ri 20 1 3, ri 12 0 10, rf 0 0 4]),
  (
    [A, A, B, A, B, B, A, b, b, b, A, B, A, A, b, a, B, A, B, A, A, B, a, b, a, B, B, B, a,
     b, a, B],
    [ri 22 1 2, rf 5 1 6, rf 0 0 4]),
  (
    [A, A, B, A, B, B, A, b, b, b, A, B, A, A, b, a, B, A, B, A, b, A, B, A, b, a, b, a, a,
     b, a, b, a, B],
    [ri 20 0 5, rf 5 1 6, rf 0 0 4]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B, a, b, a, B, A, B, A, A,
     b, A, B],
    [ri 11 1 2, rf 6 0 6, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B, A, A, B, A,
     b, A, B],
    [ri 15 1 2, rf 6 0 15, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B, a, b, a, B, A, B,
     A, A, b, A, B],
    [ri 9 0 5, rf 6 0 6, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, B, A, B, A, A, B, A, B, A, A, B, A, b, A, B],
    [rf 6 0 15, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, A, B, a, b, a, B, A, B, A, A, b, A, B],
    [rf 6 0 6, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B, a, b, a, B, A, B,
     A, A, b, A, B],
    [ri 9 0 10, rf 6 0 6, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, A, B, A, A, B, A, b, b, A, B, A, A, b, A, B],
    [rf 6 0 11, rf 7 1 7, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, B, A, B, A, A, B, a, b, a, b, a, a, b, a, b, A, B, A, b, A,
     B, A, b, A, B],
    [ri 15 0 13, rf 6 0 15, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B, A, A,
     B, A, b, A, B],
    [ri 13 0 5, rf 6 0 15, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, B, A, B, A, A, B, a, b, a, b, A, B, A, b, a, b, a, a, b, A,
     B, A, b, A, B],
    [ri 15 0 8, rf 6 0 15, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, A, B, A, B, a, b, a, B, A, B, A, A, B, A, b, A, B],
    [rf 6 0 4, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, a, b, a, b, a, a, b, a, b, A, B, A, b, A, B, A, b, b,
     A, B, A, A, b, A, B],
    [ri 11 0 13, rf 6 0 11, rf 7 1 7, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, A, B, a, b, a, b, A, B, A, b, a, b, a, a, b, A, B, A, b, b,
     A, B, A, A, b, A, B],
    [ri 11 0 8, rf 6 0 11, rf 7 1 7, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a, b, a, B, A, A,
     B, A, b, A, B],
    [ri 13 0 10, rf 6 0 15, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, A, b, b, a, a, b, a, B, B, B, A, B, A, B],
    [ri 11 1 3, rf 9 1 3, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, b, a, b, b, b, A, B, A, A, B, B, a, b, a, B, a, b, a,
     B, A, B],
    [rf 13 1 4, ri 6 0 15, ri 8 1 2, rf 0 0 9]),
  (
    [A, A, B, A, b, b, a, a, b, a, B, B, B, A, B, A, B, A, b, a, a, b, a, b, A, B, A, b, a,
     b, a, B],
    [ri 18 0 10, ri 6 1 3, rf 6 0 11, rf 0 1 8]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, b, a, b, b, b, A, B, A, A, B, B, a,
     b, a, B],
    [rf 0 0 4, rf 11 1 4, ri 2 0 1, ri 1 1 3]),
  (
    [A, A, B, A, b, b, a, a, b, a, B, B, B, A, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B],
    [ri 20 1 2, ri 6 1 3, rf 6 0 11, rf 0 1 8])
]

/-- Chunk 2 of `idDict`. -/
def idDictPart2 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, A, B, a, b, a, B, a, b, a, b, a, b, b, b, A, B, A, A, B, B, a, b, a, a, b, A,
     B, A, B],
    [rf 14 1 4, ri 13 1 3, ri 9 0 8, rf 0 0 4]),
  (
    [A, A, A, B, A, b, A, B, A, b, b, A, B, A, A, B, A, B, A, A, B, A, B, A, b, b, A, B],
    [rf 11 0 11, rf 6 1 7, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, B, a, b, a, B, A, B, A, A, B, A, B, A, b, b, A, B],
    [rf 6 0 3, rf 0 1 9]),
  (
    [A, A, B, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B, a, b, a, B, A, B],
    [ri 8 1 2, rf 0 0 9]),
  (
    [A, A, B, A, B, A, b, a, a, b, a, B, B, a, b, a, a, b, a, b, a, B, a, b, a, B, A, B],
    [ri 7 1 3, ri 6 0 5, rf 0 0 9]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, B, B, a, b, a, a, b, a, b, a, B],
    [rf 0 0 4, ri 5 1 3, ri 1 0 8]),
  (
    [A, A, A, B, A, b, A, B, a, b, a, B, A, B, A, A, B, A, B, A, A, b, A, B],
    [rf 6 0 1, rf 0 1 9]),
  (
    [A, A, A, B, A, b, A, B, A, b, b, A, B, A, A, B, A, B, A, A, B, a, a, b, a, B, A, B],
    [rf 11 0 11, rf 6 1 7, ri 6 1 6, rf 0 1 9]),
  (
    [A, A, B, A, B, a, b, a, B, A, B, a, a, b, a, B, B, B, a, b, A, B, A, B],
    [ri 11 1 3, rf 0 0 4]),
  ([A, B, A, b, a, B, B, B, a, b, a, B, A, b, b, b], [ri 3 1 1, rf 0 1 1]),
  (
    [A, A, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B, A, A, B, A, b, b, A, B],
    [ri 6 0 5, rf 2 0 12, rf 0 1 9]),
  (
    [A, A, B, A, B, A, b, A, B, A, b, a, b, a, a, b, a, b, a, B, a, b, a, B, A, B],
    [ri 6 0 5, rf 0 0 9]),
  (
    [A, A, A, B, A, b, A, A, B, A, B, A, A, B, A, B, a, b, a, B, A, b, A, B],
    [rf 6 0 9, rf 0 1 9]),
  ([A, A, A, B, A, b, A, A, B, A, b, b, b, A, B, A, b, b, A, B], [rf 6 1 8, rf 0 1 9]),
  (
    [A, A, A, B, A, b, a, b, a, b, a, a, b, a, b, A, B, A, b, A, B, A, B, A, A, B, A, B, a,
     b, a, b, A, B],
    [ri 6 0 13, rf 6 0 11, rf 0 1 9]),
  ([A, A, B, A, B, A, A, B, a, a, b, a, B, B, B, a, a, b, a, B, A, B], [ri 8 1 3, rf 0 0 9]),
  (
    [A, A, B, A, B, a, b, a, b, b, A, B, A, A, b, a, a, b, a, b, A, B, A, b, A, B, A, B],
    [ri 14 0 10, rf 8 1 3, rf 0 0 4]),
  (
    [A, A, B, B, B, B, a, b, a, B, a, b, a, B, B, B, a, b, a, B, a, b, a, B, A, B],
    [ri 10 1 2, ri 3 1 9, rf 0 0 9]),
  (
    [A, A, B, A, B, A, A, B, A, b, b, A, B, A, A, B, a, b, a, B, B, B, a, b, a, B],
    [ri 16 1 2, rf 9 1 3, rf 0 0 9]),
  (
    [A, A, B, A, B, A, A, B, a, b, a, b, a, a, b, a, b, A, B, A, b, a, a, b, a, B, A, B],
    [ri 8 0 13, rf 0 0 9]),
  (
    [A, A, B, A, A, B, A, B, a, b, a, B, A, B, A, b, a, a, b, a, b, a, a, b, a, b, A, B],
    [rf 1 0 6, ri 0 0 2])
]

/-- Canonical deduplicated identity-word dictionary (`111` entries). -/
def idDict : List (Word 2 × RewriteScript) :=
  idDictPart0 ++ idDictPart1 ++ idDictPart2

/-- Core invariants of the witness table (modular hom, sorted supports, dictionary scripts). -/
theorem check_core :
    checkWitnessCore relsM16 rep supportA supportB idDict = true := by
  decide +kernel

end Classify.Data.M16Base
end
