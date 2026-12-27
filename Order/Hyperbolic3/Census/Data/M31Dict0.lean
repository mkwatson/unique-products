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
# Identity Dictionary Chunk 0 for Census ID 31 `m017(-3,2)`
-/

@[expose] public section

namespace Classify.Data.M31Dict0

open Classify Classify.Codec

/-- Chunk 0 of `entries`. -/
def entriesPart0 : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, A, A, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B], [ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, b, b, a, a, b, b, A, A, B, B, A, A, A, b],
    [ri 9 1 2, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  ([A, A, A, B, B, A, A, B, B, B, A, A, B, B], [rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, b, a, a, b,
     b, b],
    [rf 14 0 2, ri 9 1 9, ri 8 0 5, rf 0 0 12]),
  ([A, A, A, B, B, A, A, B, a, a, a, b, b, a, a, b], [ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, B, A, A, B, B, A, b, b, b],
    [ri 1 1 15, rf 8 0 6, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, A, A, B, B, A, A, B, A, A, B, B, A, B, A, A, B, B, A, A, A, b, a, a, b, b, A,
     B, B],
    [rf 15 0 3, ri 15 0 2, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  ([A, A, A, B, B, A, A, B, a, a, b, b, b, a, a, b, b, a, B, B], [ri 8 0 0, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, A, A, A, B, B, A, A, B, a, B, A, A, B, B],
    [rf 11 0 12, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, A, b, A, A, A, B, B, A, A, B, A,
     B, B],
    [rf 20 0 12, ri 3 1 15, rf 0 0 12, rf 4 0 5, ri 3 0 5]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, A, A, A, B, B, A, A, A, A, B, B],
    [rf 13 0 3, ri 3 1 15, rf 0 0 12]),
  ([A, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, b], [ri 8 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, A, b, b, b, a, a, b, b, A, B, B],
    [ri 3 1 15, rf 0 0 12, rf 4 0 5, ri 3 0 5]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, B, A, A, B, B],
    [rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, B, a, a, a, b, b, a, a, b, A, b],
    [ri 10 0 5, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, A, A, A, A, B, B],
    [rf 11 0 10, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B],
    [rf 8 0 10, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, b, a, a, b, b, a, a, a, B, a, b, b, a, a, b, A, A, B, B],
    [ri 9 0 10, rf 8 0 10, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, A, A, b],
    [rf 16 0 10, ri 8 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b],
    [ri 13 0 9, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b],
    [ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, A, b],
    [rf 14 0 3, ri 8 1 15, rf 0 0 12]),
  (
    [A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, a, B, B, A, A, B, B, B],
    [ri 5 0 2, rf 0 0 2]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, b],
    [ri 1 1 15, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, B, B, B, A, A, B, B, a, B, A, A, B, B],
    [rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, B, B, B, A, A, B, B, a, b, b, a, a, b],
    [rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  ([A, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, b, b], [ri 0 1 15]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, b, b, a, a, b, b, b, A, A, A, B, B],
    [ri 10 0 3, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, b, b, a, a, b, b, b],
    [ri 7 0 6, ri 8 1 15, rf 0 0 12]),
  ([A, A, B, B, A, b, b, b, a, a, b, b, a, B, B, B], [ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, A, B, B, A, A, B, A, A, B, B],
    [ri 8 0 2, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, a, B, A, A, B, B],
    [rf 3 0 2, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, B, A, A, B, B, A, A, A, b, a, a, b, b, A, B, B, A, A, B, A, A,
     B, B],
    [rf 8 0 3, ri 8 0 2, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, B, B, B, A, A, B, B, A, b, b, A, A, B, B],
    [rf 9 0 7, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, b, b, a, a, b, A, A, A, B, B, A, A, B, A, B, B, A, A, B, A, A,
     B, B],
    [rf 13 0 12, ri 8 0 2, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, B, A, A, B, B, A, A, A, B, B, A, A, b, a, a, b, b, A, A,
     B, B],
    [rf 9 0 4, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, a, a, b, b, a, a, a, a, a, b, b, a, a, a, B, A, A, B, B],
    [ri 10 0 10, rf 3 0 2, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, B, A, A, B, B, A, A, A, B, a, a, b, b, a, a, a, B, A, A, B, B],
    [rf 3 0 7, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, b, a, a, b, b, a, B, A, A, B, B],
    [ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, b, b, b, a, a, b, b, a, b, b, a, a, b, b, A, A, B, B],
    [ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  ([A, A, A, b, b, b, a, a, b, b, A, A, B, B, A, A, B, A, A, B, B], [ri 3 1 3, rf 0 0 12]),
  (
    [A, A, A, B, A, A, B, B, A, A, A, B, B, A, A, b, a, a, b, b, a, b, b, a, a, b, b, A, A,
     B, B],
    [rf 3 0 3, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, a, B, a, a, a, b, b, a, a, B, B, A, A, B, B, A, b],
    [rf 16 1 10, ri 1 1 15, ri 10 0 3, rf 9 0 3, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, b, A, A, B, B, B, A, A, B, B, A, b, b, a, b, b, a, a, b, b, A, A, B, B],
    [rf 4 0 7, ri 3 0 12, ri 3 1 15, rf 0 0 12])
]

/-- Chunk 1 of `entries`. -/
def entriesPart1 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, b, a, B, A, A, B, B, A, A, A, b, a, a, b, b, A, B, B, A, A, B, a, b, b, a, a,
     b, b, A, A, B, B],
    [rf 5 0 3, ri 4 0 3, rf 4 0 12, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, B, a, b, b, a, a, b, b, A, A, B, B, A, A, A, b,
     a, b, b, a, a, b],
    [ri 15 1 2, rf 15 0 5, ri 14 0 5, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, b, a, b, b, a, a, b, b, b, a, a, b, b, A, B, B, A, A, B, a, b, b, a, a, b, b,
     A, A, B, B],
    [ri 4 0 3, rf 4 0 12, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, b, a, a, b, b, a, a, B, B, A, A, B, B, B, a, b, b, a, a, b, b, A, A, B, B],
    [rf 4 1 10, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, b, A, b, b, b, a, a, b, b, a, B, a, b, b, a, a, b, b, A, A, B, B],
    [ri 5 0 12, rf 4 0 12, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, B, a, a, a, b, b, a, a, B, B, A, A, B, B, A, b, A, A,
     A, B, B],
    [rf 13 1 10, ri 12 0 3, rf 11 0 3, ri 10 0 3, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  ([A, A, A, B, B, A, A, B, a, B, B, B, A, A, B, B, A, b], [rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, b, a, a, b, b, a, b, b, a, a, b, A, A, B, B],
    [ri 7 1 8, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, B, a, a, a, b, b, a, a, B, B, A,
     A, B, B, A, b],
    [rf 20 1 10, ri 7 0 6, ri 15 0 3, rf 14 0 3, ri 8 1 15, rf 0 0 12]),
  ([A, A, A, b, A, B, B, A, A, B, B, B, a, B, A, A, B, B], [rf 4 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, B, B, A, b, b, b, b, b, a, a, b, b, b, b, b, a, a, b, b, A, B, B, B],
    [ri 8 1 9, ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, B, A, A, B, B],
    [ri 13 1 2, rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, B, A, A, B, B,
     A, b],
    [ri 8 1 14, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, B, A, A, B, B, A, A, A, B, B],
    [ri 2 1 15, rf 0 0 7]),
  (
    [A, A, B, B, A, b, b, b, a, a, b, b, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, B],
    [ri 12 1 14, ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, b, b, b, b, A, B, B, A, A, B, B, B],
    [ri 2 1 15, rf 0 0 2]),
  (
    [A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, A, A, b, b, b, a, a, b, b],
    [rf 8 0 10, ri 0 1 15]),
  (
    [A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, b, a, a, b, b],
    [rf 10 1 15, ri 0 1 15]),
  (
    [A, A, A, b, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, B, B, a, b, b, a,
     a, b, b, A, A, B, B],
    [rf 8 1 15, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, a, b, b, a, a, b, b, b, a, a, b, b, A, B,
     B, A, A, b, a, a, b, b],
    [ri 15 0 3, rf 11 0 2, ri 0 1 15]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B],
    [ri 7 1 1, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B,
     B, A, A, B, B, a, b, b, a, a, b, A, A, B, B],
    [rf 17 1 15, ri 7 1 8, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, B, A, A, B, B],
    [ri 3 1 2, rf 0 0 12]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, B, B, B, a, b, b, a, a, b, b, b, a, B, B,
     A, A, B, a, a, b, b],
    [ri 18 0 3, rf 11 1 2, rf 13 0 2, ri 0 1 15]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B,
     B, A, A, B, B, A, A, B, B, A, B, A, A, B, B],
    [rf 17 1 15, ri 13 1 2, rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a,
     B, B, A, A, B],
    [rf 18 1 15, ri 1 1 15, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b],
    [ri 12 1 2, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A,
     A, B, B, a, B, A, A, B, B],
    [rf 15 1 15, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B,
     B, A, A, b, a, a, B, A, A, B, B, A, b],
    [rf 17 1 15, ri 8 1 14, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, b, a,
     a, B, A, A, B, B, A, A, A, B, B],
    [rf 12 1 15, ri 2 1 15, rf 0 0 7]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b,
     A, A, B, B, a, B, A, A, B, B],
    [ri 13 1 1, rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, B, B, A, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, B, A, A, B, B, a, a, b,
     b, a, a, B, B],
    [ri 4 1 15, rf 0 1 2]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, a, a, b, b, a, B, B, A, A, B, B, B, a, b,
     b, a, a, b, A, A, B, a, a, b, b],
    [ri 0 1 15, rf 4 1 18, rf 9 0 10, ri 7 0 11]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, b, A,
     B, B, A, A, B, B, B],
    [rf 12 1 15, ri 2 1 15, rf 0 0 2]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, B, B, A, A,
     B, B],
    [rf 14 0 2, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, B, B, A, A, B, B, B, A, A, B, B, A, b, b, b, b, a, a, b, b, A, A, B, B, A, A, b,
     b, a, a, b],
    [ri 14 1 4, rf 0 0 11]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, B,
     B, A, A, B, B],
    [rf 13 1 15, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, b, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, B, a, B,
     A, A, B, B],
    [ri 5 1 2, rf 4 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b,
     A, A, B, B, a, b, b, a, a, b],
    [ri 13 1 1, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, B, B, A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, A, A, b, b, b, a, a, B, A,
     A, B, B, a, a, b, b, a, a, B, B],
    [rf 27 1 15, rf 12 0 10, ri 4 1 15]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b,
     A, A, B, B, B, B, A, A, B, B],
    [ri 10 1 4, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A,
     A, B, A, A, A, B, B],
    [rf 15 1 15, ri 10 0 3, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, b, b, a, a, B, A, A, B, B, a, a,
     b, b, a, a, B, B, A, A, B],
    [rf 22 1 15, ri 7 0 6, ri 8 1 15, rf 0 0 12]),
  (
    [A, A, A, b, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, B, B, A, A, B, B,
     A, A, B, A, A, B, B],
    [rf 8 1 15, ri 3 1 3, rf 0 0 12]),
  (
    [A, A, B, A, B, B, A, A, B, B, B, a, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B],
    [rf 16 1 15, ri 11 0 3, rf 3 0 10])
]

/-- Chunk 2 of `entries`. -/
def entriesPart2 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, A, B, B, B, A, A, B, B, A, b, b, b, b, b, a, a, b,
     A, A, B, B],
    [rf 12 0 6, ri 13 1 9, ri 7 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, A, A, B, B, A, B, A, A, B, B, A, A, A, b, a, a, b, b, A, B,
     B, A, A, b, b, a, a, b, A, A, B, B],
    [rf 0 0 12, rf 10 0 3, ri 10 0 2, ri 12 1 15, rf 5 0 2]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, B, B,
     a, B, A, A, B, B],
    [rf 16 0 2, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A,
     b, a, a, B, A, A, B, B, A, b],
    [rf 18 0 2, ri 8 1 14, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, b, a, a, B, A,
     A, B, B, A, A, A, B, B],
    [rf 13 0 2, ri 2 1 15, rf 0 0 7]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, a, b, b, a, a, b, b, b, a, a, b, A, A, B, B],
    [ri 9 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, A, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, b, A, A,
     B, B],
    [ri 9 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, B, A, A, B, B, A, b, b, b, a, a, b, b, A, B, B, A, A, b,
     b, a, a, b, A, A, B, B],
    [ri 23 1 14, ri 16 0 12, rf 10 0 3, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, b, A, B, B, A,
     A, B, B, B],
    [rf 13 0 2, ri 2 1 15, rf 0 0 2]),
  (
    [A, A, A, B, B, A, A, B, B, A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, A, A, b, b,
     b, a, a, b, A, A, B, B],
    [rf 17 0 10, ri 9 1 15, rf 0 0 12]),
  (
    [A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, A, B, B, A, A, b, b, a, a, b, b],
    [ri 5 0 2, ri 7 1 15, rf 0 0 2]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, B, B],
    [ri 9 0 9, rf 0 0 12]),
  (
    [A, A, A, A, B, B, B, A, A, B, B, A, b, b, b, b, b, a, a, b, b, A, A, B, B],
    [ri 12 1 5, rf 2 0 7]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, b, b, a, a, b],
    [ri 13 1 2, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, a, a, b, b, a, a, B, B, A, A, B, B, A, A, A, B, B],
    [rf 17 0 4, ri 10 0 5, rf 2 0 12]),
  (
    [A, A, A, B, B, a, a, a, b, b, a, a, B, B, A, A, B, B, a, a, B, A, A, B, B],
    [rf 6 1 10, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, B, a, a, a, b, b, a, a, B, B, A, A, B, B, A, b, a, a, B, A, A, B, B],
    [rf 8 1 10, ri 7 0 3, rf 6 0 3, ri 5 0 3, rf 0 0 12]),
  ([A, A, A, B, B, a, b, b, a, a, b, b, b, a, a, B, A, A, B, B], [ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, A, b, b, a, a, a, b, b, a, a, b, A, A, B, a, b,
     b, a, a, b, A, A, B, B],
    [ri 14 0 7, rf 13 0 12, ri 7 1 8, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, a, B, A, A, B, B, A, A, A, b, a, a, B, A, A, B, B],
    [rf 6 0 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, B, B, B, a, b, b, a, a, b, b, b, a, B, B, A, A, B, B, a, a, B, A, A,
     B, B],
    [ri 9 0 3, rf 6 0 5, rf 6 1 10, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, a, a, b, b, a, B, B, A, A, B, a, a, a, b, b, a, a, b, a, b, b, a, a,
     b, a, a, B, A, A, B, B],
    [ri 16 0 5, rf 11 0 9, ri 12 0 5, rf 6 1 10, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, A, B, B, A, A, B, B, B, A, A, b, a, a, B, A, A, B, B],
    [rf 8 0 10, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, A, b, b, a, a, a, b, b, a, a, b, A, A, B, a, B, A, A,
     B, B],
    [ri 12 0 7, rf 11 0 12, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, b, A, A, b, b, a,
     a, B, A, A, B, B, A, b],
    [ri 14 0 7, rf 0 0 12, ri 12 1 15, rf 6 0 1, rf 7 0 5, ri 0 0 11]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, b, b, b, b, a, a, a, b, b, a, a, b],
    [ri 3 1 15, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, b, A, A, b, b, a, a, B, A, A, B,
     B, A, A, A, B, B],
    [ri 9 0 7, rf 19 0 3, ri 9 1 15, rf 2 0 2]),
  (
    [A, A, A, B, B, a, B, B, B, A, A, B, B, a, a, b, b, a, a, b, a, a, B, A, A, B, B],
    [rf 6 1 17, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, a, a, b, b, a, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B, a,
     a, B, A, A, B, B],
    [rf 11 0 9, ri 12 0 9, rf 6 1 10, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, b, A, A, B, A, A, B, B],
    [ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, a, B, a, B, A, A, B, B, A, A, A, b, A, b, a, a, B, A, A, B, B],
    [rf 8 0 3, ri 7 0 3, rf 6 0 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, b, A, A, b, b, A, B, B, A, A, B,
     B, B],
    [ri 9 0 7, rf 17 0 10, ri 9 1 15, rf 2 0 2]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, A, b, b, b, a, a, b, b, a, b, a, a, B, A,
     A, B, B],
    [ri 16 0 12, rf 10 0 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b, a, a, B, A,
     A, B, B, A, b],
    [rf 12 0 3, ri 9 0 10, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, a, B, a, a, b, b, b, a, a, b, b, a, B, B, a, a, b, b, a, a, b, a, a, B,
     A, A, B, B],
    [ri 7 0 0, rf 6 1 17, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, a, a, B, A, A, B, B, A, A, A, B, B, a, B, B, A,
     A, B, B],
    [rf 15 0 3, ri 7 0 1, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, A, b, b, a, a, a, b, b, a,
     a, b],
    [ri 21 0 7, ri 9 0 6, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, a, B, a, a, a, b, b, a, a, b, a, a, b, b, a, a, b, a, a, B, A, A, B, B],
    [ri 7 0 5, rf 6 1 17, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B, B, A, A, B, B],
    [rf 1 0 12, ri 1 0 7, rf 0 0 12]),
  (
    [A, A, A, A, b, a, a, b, b, a, a, a, B, a, b, b, a, a, b, A, A, B, B, B, A, A, B, B],
    [rf 19 0 7, ri 13 0 3, ri 4 0 10, rf 1 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, a, a, a, b, b, a, a, B, B, A, A, B, B,
     A, b, b, a, a, B, A, A, B, B],
    [rf 17 1 10, ri 16 0 3, rf 10 0 8, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, a, a, a, b, b, a, a, b, a, a, b, b, a,
     a, b, b, a, a, B, A, A, B, B],
    [ri 16 0 5, rf 10 1 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, A, A, B, B, B, A, A, B, B, A, b, b, b, b, b, a, a, B, A, A, B,
     B, A, A, A, B, B],
    [rf 25 0 3, rf 8 0 7, ri 2 1 15]),
  (
    [A, A, A, A, B, B, A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, a, b, b, a, a, B, A, A,
     B, B, A, A, A, B, B],
    [rf 2 0 2, ri 2 0 10, rf 0 0 7]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, A, A, B, B, A, A, A, b, b, a, a, B, A,
     A, B, B],
    [rf 10 0 8, ri 5 0 3, rf 0 0 12])
]

/-- Chunk 3 of `entries`. -/
def entriesPart3 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, A, B, B, A, B, A, A, B, B, A, A, A, b, a, a, b, b, A, B, B, A, A, b, b, a, a,
     B, A, A, B, B, A, A, A, B, B],
    [rf 29 0 3, ri 20 1 14, rf 7 0 3, ri 7 0 2, rf 2 0 2]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, B, A, A, B, B, A, b, b, b, a, a, b, b, a, b, b, a, a,
     B, A, A, B, B],
    [rf 5 1 9, ri 14 0 12, ri 14 1 15, rf 13 0 10, ri 6 0 2, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, b, b, a, a, b, A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a,
     B, A, A, B, B, A, A, A, B, B],
    [rf 29 0 3, ri 20 1 14, rf 12 0 12, ri 7 0 2, rf 2 0 2]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b, b, a,
     a, b, A, A, B, B, a, B, A, A, B, B],
    [ri 21 0 7, rf 16 0 2, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, A, B, B, A, A, b, b, a, a, B, A,
     A, B, B, A, A, A, B, B],
    [ri 7 0 2, rf 19 0 3, ri 9 1 15, rf 2 0 2]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b, b, a, a, b,
     A, A, B, B, A, A, B, B],
    [ri 19 0 7, rf 14 0 2, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, A, b, b, b, a, a, b, b, a, b, b, a, a, B, A, A, B, B, A, A, A,
     B, B],
    [rf 21 0 3, ri 9 0 12, ri 9 1 15, rf 2 0 2]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, a, a, b, b, a, a, a, a, b, b, a, a, a, b, b, a, a, b,
     A, A, B, B, A, A, A, B, B],
    [ri 17 0 9, rf 17 0 4, ri 10 0 5, rf 2 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, b, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b, a, a, B,
     B, A, A, B, B, A, b],
    [rf 13 0 3, ri 9 0 11, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, A, b, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b,
     a, a, B],
    [rf 0 0 12, rf 6 0 3, ri 1 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b,
     b, a, a, b, A, A, B, B, a, b, b, a, a, b, A, A, B, B],
    [ri 23 0 7, rf 18 0 2, ri 7 1 8, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, a, B, A, A, B, B, A, A, A, b, A, b, b,
     a, a, B, A, A, B, B],
    [rf 17 0 3, ri 16 0 3, rf 10 0 8, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B, A, A, b, a, a, b, b],
    [ri 0 1 15, ri 8 0 3, rf 5 0 5]),
  (
    [A, A, B, B, A, B, A, A, B, B, a, b, b, a, a, b, b, b, a, a, b, b, A, B, B, A, A, b, a,
     a, b, b, a, B, B, B],
    [ri 10 0 3, rf 5 0 3, ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, a, B, B, B, A, A, B, B, A, B, A, A, B, B],
    [rf 13 0 5, ri 7 0 10, rf 0 0 12]),
  (
    [A, A, A, b, b, a, a, b, b, a, B, B, B, A, A, B, B, A, B, A, A, B, B, B, A, A, B, B],
    [rf 18 0 8, rf 10 0 5, ri 3 0 11]),
  (
    [A, A, B, B, A, B, A, A, B, B, B, B, B, a, b, b, a, a, b, b, b, a, B, B, A, A, B, a, a,
     b, b, a, B, B, B],
    [ri 13 0 3, rf 5 1 3, rf 6 0 2, ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B,
     A, A, B, B, A, A, B, B, A, B, A, A, B, B],
    [ri 18 0 3, rf 18 0 2, ri 13 1 2, rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B,
     B, A, A, B],
    [ri 1 1 15, ri 14 0 3, rf 14 0 2, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B, A, A,
     B, B, a, B, A, A, B, B],
    [ri 16 0 3, rf 16 0 2, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B,
     A, A, b, a, a, B, A, A, B, B, A, b],
    [ri 18 0 3, rf 18 0 2, ri 8 1 14, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B, A, A, b, a, a,
     B, A, A, B, B, A, A, A, B, B],
    [rf 29 0 3, ri 2 1 15, rf 0 0 11, ri 6 0 3, rf 5 0 3, ri 0 0 3]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, b, a, a, b, b, a, B, B, B, A, A, B, B, A, B, A,
     A, B, B, a, B, A, A, B, B],
    [rf 19 0 5, ri 13 0 10, rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, B, B, A, A, B, B, A, A, b, b, a, a, b, b, b, b, b, a, a, b, a, b, b, a, a, b, b,
     b, A, B, B],
    [ri 4 1 15, ri 5 0 3, rf 0 0 7]),
  (
    [A, A, B, B, A, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, B, B, a, b, b, a, a, b, A,
     A, B, a, a, b, b, a, B, B, B],
    [rf 5 1 15, rf 13 0 10, ri 11 0 11, ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B, A, A, b, A, B,
     B, A, A, B, B, B],
    [ri 2 1 15, rf 0 0 11, ri 6 0 3, rf 5 0 3, ri 0 0 3, rf 0 0 2]),
  (
    [A, A, A, B, B, A, A, B, B, A, A, B, B, A, A, B, B, B, A, A, B, B, A, B, A, A, B, B],
    [rf 9 0 11, rf 0 0 12]),
  (
    [A, A, B, B, A, A, B, B, B, A, A, B, B, A, b, b, b, b, a, a, b, b, a, B, B, B, A, A, B,
     B, A, B],
    [rf 0 0 11, ri 1 0 12, rf 1 0 11]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, a, a, b, b, a, B, B, B, A, A, B, B, A, B, A,
     A, B, B, a, b, b, a, a, b],
    [rf 19 0 5, ri 13 0 10, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B, A, A, B, B,
     A, A, B, B],
    [ri 3 1 15, rf 0 0 12, ri 5 0 3, rf 4 0 3]),
  (
    [A, A, B, B, A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, A, A, b, b, b, a, a, b, a,
     b, b, a, a, b, b, b, A, B, B],
    [rf 12 0 10, ri 4 1 15, ri 5 0 3, rf 0 0 7]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, a, a, b, b, a, B, B, B, A, A, B, B, A, B, A,
     A, B, B, B, B, A, A, B, B],
    [ri 11 0 12, rf 11 0 11, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B, A, A,
     B, A, A, A, B, B],
    [ri 16 0 3, rf 16 0 2, ri 10 0 3, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, b, b, a, a, b, a, b, b, a, a, b,
     b, b, A, B, B, A, A, B],
    [ri 7 0 6, ri 8 1 15, rf 0 0 12, ri 2 0 3, rf 0 0 4]),
  (
    [A, A, B, A, B, B, A, A, B, B, B, a, b, b, a, a, b, a, b, b, a, a, b, b, b, A, B, B],
    [ri 17 0 3, rf 17 0 2, ri 11 0 3, rf 3 0 10]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, B, a, a, a, b, b, a, a, B, B, A, A, B, B,
     A, B, A, A, B, A, A, B, B],
    [rf 17 1 10, ri 16 0 3, rf 15 0 3, ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, B, a, a, a, b, b, a, a, b, a, a, b, b, a,
     a, B, A, A, B, A, A, B, B],
    [ri 16 0 5, rf 15 1 17, ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, B, A, A, B, B, A, A, A, B, A, A, B, A, A,
     B, B],
    [rf 15 0 3, ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, B, A, A, B, B, A, b, b, b, a,
     a, b, b, a, B, A, A, B, A, A, B, B],
    [ri 10 0 7, ri 21 0 12, rf 13 0 5, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, A, A, A, B, B, a, a, a, b, b, a, a, a, a, a, b, b, a,
     a, b, a, a, b, a, B, A, A, B, B],
    [ri 23 0 5, rf 17 1 10, ri 16 0 3, rf 11 0 12, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, a, a, a, b, b, a, a, a, a, a, b, b, a, a, b,
     a, a, b, A, A, B, B],
    [ri 21 0 5, rf 15 1 10, ri 14 0 3, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, B, A, A, B, B, A, b, A, A, A,
     B, B, A, A, B, a, B, A, A, B, A, A, B, B],
    [ri 10 0 7, rf 22 0 12, ri 21 0 12, rf 13 0 5, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, A, B, B, A, A, B, B, B, A, A, B, A,
     A, B, A, A, B, B],
    [rf 17 0 10, ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, B, B, B, A, A, B, a, a, b, b, a, a, a, b,
     b, a, a, B, A, A, B, B, A, B, A, A, B, A, A, B, B],
    [ri 21 0 9, rf 16 1 4, rf 15 0 3, ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, B, a, B, A, A, B, B, A, A, A, b, A, B, A,
     A, B, A, A, B, B],
    [rf 17 0 3, ri 16 0 3, rf 15 0 3, ri 10 0 7, rf 9 0 12, ri 3 1 15, rf 0 0 12])
]

/-- Chunk 4 of `entries`. -/
def entriesPart4 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, B, a, a, B,
     A, A, B, B],
    [rf 10 1 15, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, a, b, b, a, a, b, b, b, a, a, b, b, A, B,
     B, A, A, b, a, a, B, A, A, B, B],
    [ri 15 0 3, rf 10 0 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b, a, a, B, A, A, B, B],
    [rf 10 0 3, ri 7 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, B, B, a, b, b, a, a, b, b, b, a, B, B,
     A, A, B, a, a, B, A, A, B, B],
    [ri 18 0 3, rf 10 1 3, rf 11 0 2, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, a, a, a, b,
     b, a, a, b, a, b, b, a, a, b, b, a, a, B, A, A, B, B],
    [ri 25 0 5, rf 20 0 9, ri 21 0 5, rf 10 1 15, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a,
     b, b, a, a, b, A, A, B],
    [ri 24 0 7, rf 19 0 2, ri 1 1 15, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b,
     b, a, a, b, A, A, b, a, a, B, A, A, B, B, A, b],
    [ri 23 0 7, rf 18 0 2, ri 8 1 14, rf 9 0 5, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b, b, a, a, b, A,
     A, b, a, a, B, A, A, B, B, A, A, A, B, B],
    [ri 18 0 7, rf 13 0 2, ri 2 1 15, rf 0 0 7]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, a, B, A, A, B, B, A, A, A, b, a, a, b, b,
     A, B, B, A, A, b, a, a, B, A, A, B, B],
    [rf 16 0 3, ri 15 0 3, rf 10 0 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, B, B, A, A, B, B, a, a, b, b, a, a, b,
     b, a, a, B, A, A, B, B],
    [rf 10 1 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, B, B, a, b,
     b, a, a, b, A, A, B, a, a, B, A, A, B, B],
    [rf 10 1 15, ri 5 0 3, rf 0 0 12, rf 12 0 10, ri 10 0 11]),
  (
    [A, A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b, b, a, a, b, A,
     A, b, A, B, B, A, A, B, B, B],
    [ri 18 0 7, rf 13 0 2, ri 2 1 15, rf 0 0 2]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, A, A, B, B, B, A, A, B, B, A, b, b, b, b,
     a, a, B, A, A, B, B],
    [rf 11 0 11, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b,
     a, a, B, A, A, B, B, a, b, b, a, a, b],
    [rf 16 0 3, ri 13 0 10, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, a, b, b, a, a, B, A, A, B, B, B, a, a, b, b, b, a, a, b, b, a, B, B, a,
     a, b, b, a, a, b, b, a, a, B, A, A, B, B],
    [ri 16 0 0, rf 10 1 3, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b,
     a, a, B, A, A, B, B, B, B, A, A, B, B],
    [rf 16 0 3, ri 11 0 12, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, b, b, a, a, b, A, A, B, B, A, b, b, a, a, a, b, b, a,
     a, b, A, A, B, A, A, A, B, B],
    [ri 21 0 7, rf 16 0 2, ri 10 0 3, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, b, b, a, a, b, A, A, B, B, A, b,
     b, a, a, a, b, b, a, a, b, A, A, B],
    [ri 28 0 7, rf 23 0 2, ri 7 0 6, ri 8 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, B, a, a, a, b, b, a, a, B,
     B, A, A, B, B, A, B],
    [rf 22 1 10, ri 21 0 3, rf 20 0 3, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, B, a, a, a, b, b, a, a, b,
     a, a, b, b, a, a, B],
    [ri 21 0 5, rf 20 1 17, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, B, A, A, B, B, A, A, A, B],
    [rf 20 0 3, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, B, A, A, B, B,
     A, b, b, b, a, a, b, b, a, B],
    [ri 16 0 6, ri 28 0 12, rf 20 0 5, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, B, a, a, a, b, b, a, a, a,
     a, a, b, b, a, a, b, A, B],
    [ri 28 0 5, rf 22 1 10, ri 21 0 3, rf 20 0 3, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, a, a, b, b, a, a, a, a, a,
     b, b, a, a, B],
    [ri 19 0 5, rf 16 1 7, ri 19 0 11, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, B, A, A, B, B,
     A, b, A, A, A, B, B, A, A, B, a, B],
    [ri 16 0 6, rf 29 0 12, ri 28 0 12, rf 20 0 5, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, A, B, B, A, A, B, B,
     B, A, A, B],
    [rf 22 0 10, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, B, B, B, A, A, B, a, a, b,
     b, a, a, a, b, b, a, a, B, A, A, B, B, A, B],
    [ri 26 0 9, rf 21 1 4, rf 20 0 3, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, b, a, a, a, B, a, B, A, A, B, B, A, A,
     A, b, A, B],
    [rf 22 0 3, ri 21 0 3, rf 20 0 3, ri 16 0 6, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, a, b, b, a, a, b, b, A, A, B, B, A, A, A, b, b, b, a, a, b,
     A, A, B, B],
    [ri 10 1 2, rf 0 0 12, rf 6 0 5, ri 4 0 6]),
  (
    [A, A, A, B, B, A, A, B, B, A, A, B, B, A, A, B, A, A, B, B, A, A, A, b, b, b, a, a, b,
     A, A, B, B],
    [rf 0 0 12, rf 11 0 3, ri 4 1 16]),
  (
    [A, A, A, B, B, A, A, B, B, A, B, B, A, A, B, B, B, a, b, b, a, a, b, b, A, A, B, B],
    [rf 0 0 12, rf 5 0 10, ri 4 0 10]),
  (
    [A, A, A, B, B, A, A, B, B, A, b, a, a, b, b, a, a, a, B, a, b, b, a, a, b, b, A, A, B, B],
    [rf 0 0 12, ri 6 0 10, rf 5 0 10, ri 4 0 10]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, A, b, b, a, a, b, b, a, a, a, b, b, a, a, B],
    [ri 12 0 11, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, a, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, b, a, a,
     b, b, b, b, b, a, a, b, A, A, B, B],
    [rf 15 0 2, ri 10 1 9, ri 9 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, a, B, a, a, a, b, b, a, a, b, A, b, b, b, a, a, b, A, A, B, B],
    [rf 0 0 12, ri 7 0 5, rf 6 0 5, ri 4 0 6]),
  (
    [A, A, A, A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, A, B, B, A, A, B, A, A, B, a,
     a, b, b, a, a, a, b, b, a, a, b, b],
    [ri 28 0 9, ri 8 0 2, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, B, A, A, B, A, A, B, a, a, b, b, a, a, a, b, b,
     a, a, b, b],
    [ri 20 0 9, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, A, A, B, B, A, A, A, A, A, B, a, a, b, b, a, a, a, b, b,
     a, a, b, b],
    [ri 20 0 9, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, a, B, A, A, B, a, a,
     b, b, a, a, a, b, b, a, a, b, b],
    [ri 27 0 9, rf 3 0 2, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, B, A, A, B, B, A, A, A, b, a, a, b, b, A, B, B, A, A, B, A, A,
     B, a, a, b, b, a, a, a, b, b, a, a, b, b],
    [ri 30 0 9, rf 8 0 3, ri 8 0 2, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, a, a, b, b, a, a, a, b, b, a, a,
     b, b],
    [ri 18 0 9, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, B, B, B, A, A, B, B, A, b, b, A, A, B, a, a, b, b, a,
     a, a, b, b, a, a, b, b],
    [ri 24 0 9, rf 9 0 7, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, b, b, a, a, b, A, A, A, B, B, A, A, B, A, B, B, A, A, B, A, A,
     B, a, a, b, b, a, a, a, b, b, a, a, b, b],
    [ri 30 0 9, rf 13 0 12, ri 8 0 2, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, B, A, A, B, B, A, A, A, B, B, A, A, b, a, a, b, b, A, A,
     B, a, a, b, b, a, a, a, b, b, a, a, b, b],
    [ri 30 0 9, rf 9 0 4, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, a, a, b, b, a, a, a, a, a, b, b, a, a, a, B, A, A, B,
     a, a, b, b, a, a, a, b, b, a, a, b, b],
    [ri 29 0 9, ri 10 0 10, rf 3 0 2, ri 3 0 10, rf 0 0 12])
]

/-- Chunk 5 of `entries`. -/
def entriesPart5 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, A, A, B, B, B, A, A, B, B, A, A, A, B, a, a, b, b, a, a, a, B, A, A, B, a, a,
     b, b, a, a, a, b, b, a, a, b, b],
    [ri 27 0 9, rf 3 0 7, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, b, a, a, b, b, a, B, A, A, B, a, a, b, b, a, a, a,
     b, b, a, a, b, b],
    [ri 22 0 9, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, a, b, b, a, B, B, A, A, B, B, B, A, A, B, B, A, b, b, a, a,
     b, A, A, B, B],
    [rf 13 0 9, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, A, A, B, B],
    [ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, A, A,
     B, B],
    [ri 9 1 15, rf 8 0 10, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, a, a, b, b, a, B, B, A, A, B, a, a, a, b, b, a, a, b, A, b, b,
     a, a, b, A, A, B, B],
    [ri 18 0 5, rf 13 0 9, ri 8 0 9, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, B, B, a, b, b, a, a, b, b, b, a, a, b, b, a, a, b, A, A, B, B],
    [ri 11 0 3, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, b, a, a, b, b, a, a, a, b, b, a, a, B, A, A, B,
     B, a, b, b, a, a, b],
    [ri 13 0 10, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, B, B, B, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, b, b,
     a, a, b, A, A, B, B],
    [ri 14 0 9, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, B, a, b, b, a, a, b, A, A, B, B, A, A, A, B, B, A, A, B, A,
     A, A, B, B],
    [rf 16 0 2, ri 10 0 3, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, b, b, a,
     a, b, A, A, B, B],
    [ri 15 0 6, rf 7 0 13, ri 7 1 1, rf 0 0 12]),
  (
    [A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, b, b, a, a, b, b, A, A,
     B, B],
    [ri 6 0 9, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, B, A, A, B, B, A, A, A, b, a, a, B, B, A, A, B, B],
    [rf 11 0 3, ri 7 0 6, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, B, B, B, a, b, b, a, a, b, b, b, a, B, B, A, A, B, B,
     a, a, B, B, A, A, B, B],
    [ri 14 0 3, rf 11 0 5, rf 11 1 10, ri 7 0 6, rf 0 0 12]),
  (
    [A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, B, A, A, B, B, A, B, A,
     A, B, B, A, A, A, b, a, a, b, b, A, B, B],
    [ri 6 0 9, rf 15 0 3, ri 15 0 2, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A,
     A, B, a, B, A, A, B, B],
    [ri 15 0 9, rf 11 0 12, ri 10 0 12, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, b, b, a, a, B, A, A, B,
     B, A, b, A, A, A, B, B, A, A, B, A, B, B],
    [ri 6 0 9, rf 20 0 12, ri 3 1 15, rf 0 0 12, rf 4 0 5, ri 3 0 5]),
  (
    [A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, b, b, a, a, B, A, A, B,
     B, A, A, A, B, B, A, A, A, A, B, B],
    [ri 6 0 9, rf 13 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, B, B, B, A, A, B, B, a, a, b, b, a, a, b, a, a, B, B,
     A, A, B, B],
    [rf 11 1 17, ri 7 0 6, rf 0 0 12]),
  (
    [A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, b, b, a, a, B, A, A, B,
     B, A, b, b, b, a, a, b, b, A, B, B],
    [ri 6 0 9, ri 3 1 15, rf 0 0 12, rf 4 0 5, ri 3 0 5]),
  (
    [A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, b, b, A, B, B, A, A, B,
     B, B, A, A, A, A, B, B],
    [ri 6 0 9, rf 11 0 10, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, B,
     A, A, B, B],
    [ri 13 0 9, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, B, a, a, b, b, b, a, a, b, b, a, B, B, a, a, b, b, a,
     a, b, a, a, B, B, A, A, B, B],
    [ri 12 0 0, rf 11 1 17, ri 7 0 6, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, a, B, B, A, A, B, B, A, A, A, B, B, A, A, b, a, a, b, b,
     b, a, a, B, B, A, A, B, B],
    [rf 11 0 4, ri 7 0 6, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, A, A, A, A, A, B, a, a, b, b, a,
     a, a, b, b, a, a, b, b],
    [ri 24 0 9, ri 9 0 6, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, b, a, a, a, b, b, a, a, b, b, b, b, a, a, b, b, a, a, a, b,
     b, A, A, A, B, B],
    [ri 18 0 12, ri 9 0 6, rf 9 0 3, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, B, B, A, b, b, b, A, B, B, A, A, B, B, B, A, B, B, B],
    [rf 8 0 10, ri 5 0 12, rf 0 0 2]),
  (
    [A, A, A, B, B, A, B, B, B, A, A, B, B, A, b, b, b, a, a, B, A, A, B, B],
    [rf 5 0 6, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, A, A, B, B, B, A, A, B, B, A, B, A, A, B, B],
    [rf 9 0 9, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, B, a, a, a, b, b, a, a, b, a, b, b, a, a, b],
    [ri 14 0 5, rf 8 0 10, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, B, a, a, a, b, b, a, a, b, a, B, A, A, B, B],
    [ri 14 0 5, rf 8 0 10, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, a, a, b, b, a, a, b, b, b, a, a, b, b, A, B, B, B, A, A, B, B],
    [ri 5 0 4, rf 0 0 12]),
  (
    [A, A, A, B, B, a, a, B, A, A, B, B, A, A, A, b, a, a, b, b, A, B, B, B, A, A, B, B],
    [rf 20 0 6, rf 7 0 3, ri 5 0 4]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, B, A, A, B, B, A, A, A, B, B, a, a, b, b, a, a, b],
    [rf 8 0 6, ri 8 0 5, rf 0 0 12]),
  (
    [A, A, A, b, b, b, A, B, B, A, A, B, B, B, A, b, b, a, a, b, b, A, A, B, B],
    [rf 6 0 10, ri 3 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, b, b, a, a, b, b, A, A, B, B, A, A, A, b, b, b, a, a, B, A, A, B, B],
    [ri 6 1 2, rf 5 0 6, ri 5 0 3, rf 0 0 12]),
  (
    [A, A, A, A, A, B, B, A, A, A, b, b, a, a, a, b, b, a, a, b, b, b, b, a, a, b, b, a, a,
     a, b, A, A, B, B],
    [ri 10 0 7, ri 12 0 10, rf 9 0 12, ri 3 1 15, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, a, B, A, A, B, B, A, A, A, b, b, b, a, a, b, A, A,
     B, B],
    [rf 13 0 3, ri 13 1 9, ri 7 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, a, b, b, a, a, b, b, b, b, b, a, a, b, A, A, B, B],
    [ri 13 1 9, ri 7 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, A, B, B, A, A, B, B, B, a, B, B, A, A, B, B],
    [rf 13 0 10, ri 7 0 1, rf 0 0 12]),
  (
    [A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, b, b, a, B, B, A, A, B, B, B, A,
     A, B, B],
    [ri 5 0 9, rf 0 0 12]),
  (
    [A, A, A, A, B, a, a, b, b, a, a, a, b, b, a, a, b, b, b, b, a, b, a, a, b, b, a, a, a,
     B, A, A, B, B],
    [ri 5 0 9, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, A, A, A, B, B, A, A, B, a, a, a, B, A, A, B, B],
    [rf 3 0 13, ri 3 0 10, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, b, a, a, b, b, A, A, B, B, A, A, B, B, A, A,
     B, B],
    [ri 7 1 8, rf 0 0 12]),
  (
    [A, A, A, B, B, A, A, B, A, A, b, a, a, b, b, a, B, B, A, A, A, B, B, A, A, b, a, a, b,
     b, b],
    [rf 16 0 0, ri 10 0 10, ri 8 1 15, rf 0 0 12])
]

/-- Chunk 6 of `entries`. -/
def entriesPart6 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, a, B, A, A, B, B, A, A, A, b],
    [ri 1 1 15, rf 9 0 3, ri 8 0 3, rf 0 0 10]),
  (
    [A, A, A, B, B, A, A, b, a, a, b, b, b, b, b, a, a, B, A, A, B, B, A, A, A, B, B, A, b,
     b, a, a, b, A, A, B, B],
    [rf 17 0 3, ri 7 1 8, ri 8 0 9, rf 0 0 12])
]

/-- Identity dictionary entries `0..271` for `M31`. -/
def entries : List (Word 2 × RewriteScript) :=
  entriesPart0 ++ entriesPart1 ++ entriesPart2 ++ entriesPart3 ++ entriesPart4 ++
  entriesPart5 ++ entriesPart6

end Classify.Data.M31Dict0
end
