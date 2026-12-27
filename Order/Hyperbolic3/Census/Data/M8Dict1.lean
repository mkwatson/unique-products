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
# Identity Dictionary Chunk 1 for Census ID 8 `m003(-4,1)`
-/

@[expose] public section

namespace Classify.Data.M8Dict1

open Classify Classify.Codec

/-- Chunk 0 of `entries`. -/
def entriesPart0 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, b, A, b, a, a, B, a, a, B, a, b],
    [ri 12 1 6, rf 0 1 2]),
  (
    [A, A, A, B, a, B, a, a, B, a, b, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, A, b,
     A, A, b, A, A, B, a, B],
    [rf 10 1 3, ri 4 1 13, rf 9 1 7, rf 2 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, B, a, B, a, b, a, b, A, b, A, B, a, b,
     A, b, a, a, B, a, b],
    [rf 0 1 2, ri 9 0 0, rf 6 0 0, ri 1 1 10]),
  (
    [A, A, A, B, a, B, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A, B, B, a, B,
     A, B],
    [ri 9 1 10, rf 1 1 2, rf 0 0 1]),
  (
    [A, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A, A, b, A, b, a, B, a, B, A, B],
    [ri 4 1 10, rf 1 1 11, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, A, B, a, B, a, a, B, a, b, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, a, b, A,
     b, A, A, b, A, A, b],
    [rf 10 1 3, ri 4 1 13, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, A, b, a, B, a, a, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, a, b, A, b, A,
     A, b, A, A, b],
    [ri 5 1 13, rf 5 0 3, ri 3 0 5, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, B, A, A, b, a, B, a, a, B, a, a, B, a, a, b, A, A,
     B, a, B, a, a, B],
    [ri 16 1 13, rf 0 1 2, rf 6 0 3, ri 4 0 5, rf 0 0 6]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b],
    [ri 15 1 10, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A, A, b, A, b, A, b, A, A,
     b, A, A, b],
    [ri 5 1 10, rf 2 1 11, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, B, a, B, B, a, B, A, b, A, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, A, B,
     a, a, b],
    [rf 16 1 13, rf 1 0 1, ri 5 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, A, B, a, B, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A, A, A, B, a,
     B, B, a, B],
    [ri 9 1 10, rf 1 1 2, rf 0 0 3]),
  (
    [A, A, A, b, a, B, a, a, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, B, a, a, b, a, b,
     A, b, b],
    [ri 4 1 13, ri 15 0 0, rf 4 0 3, ri 2 0 5, rf 1 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, b, A, b, a, a, B, B, a, B, B, a, a, B,
     a, B],
    [rf 1 1 2, ri 2 1 7, rf 5 0 1, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, a, B, A, b, A, b, a, b, a, B, a, B,
     B, a, a, B, a, B],
    [rf 1 1 2, ri 10 0 3, rf 8 0 2, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, a, B, a, B, a, b, a, b, A, b, A, B,
     B, a, a, B, a, B],
    [rf 1 1 2, ri 11 0 0, rf 8 0 0, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, A, b, A, A, b, A, A, b, A, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b],
    [rf 16 1 13, rf 1 1 11, ri 1 0 6]),
  (
    [A, A, A, B, A, B, A, b, A, A, b, A, A, B, a, B, A, b, A, b, A, A, b, a, B, a, a, B, a,
     a, b, A, b, a, a, B, A, b],
    [ri 23 1 10, rf 6 1 7, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A, A, b, A, b, a, a, b, a, b,
     A, b, A, B],
    [ri 4 1 10, rf 1 1 11, ri 1 0 3, ri 4 0 0, rf 0 0 1]),
  (
    [A, A, A, A, b, b, A, b, a, a, B, a, b, A, b, A, A, b, a, B, a, a, B, a, a, b, A, b, a,
     a, B, A, b],
    [ri 18 1 10, ri 3 0 5, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, A, b, a, B, a, a, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, B, A, b, A, A,
     B, a, B, A, A, b],
    [ri 5 1 13, rf 15 1 4, rf 5 0 3, ri 3 0 5, rf 2 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, a, b, A, A, B, a, B, A, A, b, A, A,
     b, A, B, a, a, B, a, B],
    [rf 18 1 3, rf 1 1 2, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, a, B, B, A, B, A, B, a, B, B, B, a, B,
     a, a, B, a, b],
    [rf 0 1 2, rf 8 0 4, rf 7 0 2, ri 1 1 10]),
  (
    [A, A, B, a, B, a, b, a, b, A, b, a, B, a, a, B, a, a, B, a, a, b],
    [ri 11 1 13, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b],
    [ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, b, a, B, a, B, A, B],
    [rf 8 1 13, ri 4 0 3, rf 1 0 3, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, B, a, B, a, b, b, b, A, b, a, b, a, b, b, A, b, a, B, a, a, B, a, a, B, a, a, b],
    [ri 18 1 13, ri 7 0 4, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, B, a, B, A, b, A, b, a, B, a, a, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, A,
     B, A, B, A, b, A, A, b],
    [ri 9 1 13, rf 16 0 5, rf 9 0 3, ri 6 0 6, rf 0 1 2]),
  (
    [A, A, A, B, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, b, A, b, A, A, b, A, A, b],
    [rf 9 1 13, ri 5 0 3, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, B, a, B, a, b, a, B, a, B, A, B, B, a, a, B, a, a, B, a, a, b],
    [ri 13 1 12, rf 8 0 6, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, B, a, B, B, a, a, b, A, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, A, B, a,
     B, A, b],
    [rf 15 1 13, ri 11 0 3, rf 10 0 1, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, a, a, B, A, A, b, A, A, b, A, A, b, A, b, A, b, a, B, a, a, B, a, a, B,
     a, a, b],
    [rf 6 1 13, ri 11 1 13, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, A, B, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, A, B, A, b, A, A, B, a, B,
     A, A, b],
    [rf 9 1 13, rf 12 1 4, ri 5 0 3, rf 2 0 3]),
  (
    [A, A, A, B, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, A, B, A, b, A, A, b, A, A,
     B, a, B],
    [rf 9 1 13, rf 12 1 7, ri 5 0 3, rf 2 0 3]),
  (
    [A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, B, A, b, A, b, a, b, a, B, a, B, a,
     B, a, a, B, a, b],
    [ri 19 0 3, rf 17 0 2, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, a, a, B, A, B, A, B, a, B, a, b, A, b, a, B, a, a, B, a, a, B, a, a, b],
    [ri 18 1 13, rf 6 0 5, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, B, A, B, a, B, a, b, a, b, A, A, b, A, b, a, a, B, A, A, b, A, A, b, A, A, b, A,
     B, a, B],
    [rf 17 1 13, ri 13 0 3, rf 12 0 1, ri 7 0 0, rf 1 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, B, A, b, A, b, a, b, a, B, a, B, a, B, a, a, B, A, b, A, A,
     b, A, A, B, a, B],
    [rf 25 1 7, ri 11 0 3, rf 9 0 2, ri 4 1 13, rf 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, a, b, A, b, A, A, b, b, A, b, b, A, A, B, a, B],
    [ri 4 1 13, rf 2 0 3, ri 2 0 3, rf 0 1 2, ri 2 0 7, rf 0 0 6]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, a, b, A, b, A, A, b, b, A, b, A, B, A, B, a,
     B, a, b, A, b],
    [ri 4 1 13, rf 18 0 3, ri 15 0 6, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, a, b, A, b, A, A, b, b, a, B, a, B, A, B, A,
     b, A, b, A, b],
    [ri 4 1 13, rf 17 0 6, ri 15 0 8, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, a, B, a, b, a, b, A, b, A, B],
    [ri 4 1 13, rf 2 0 3, ri 4 0 0, rf 0 0 1]),
  ([A, A, b, a, b, a, b, A, b, a, B, B, a, B, A, B], [ri 1 0 2, rf 0 0 1]),
  ([A, B, A, B, B, a, B, a, b, a, b, A, b, A, B, B, B, a, B], [ri 7 0 0, rf 4 0 0, rf 0 0 3]),
  ([A, B, A, B, B, A, b, A, b, a, b, a, B, a, B, B, B, a, B], [ri 6 0 3, rf 4 0 2, rf 0 0 3])
]

/-- Chunk 1 of `entries`. -/
def entriesPart1 : List (Word 2 × RewriteScript) :=
[
  ([A, B, A, B, a, B, A, b, a, b, a, b, A, b, a, B], [ri 6 0 2, rf 0 0 3]),
  ([A, A, A, b, A, A, B, a, B, A, A, b, A, B, B, a, B, A, B], [rf 1 1 5, rf 0 0 1]),
  ([A, A, B, A, B, a, B, B, a, a, b, a, b, A, b, b], [rf 1 0 3, ri 0 0 2]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, A, B, a, B, B, a, B],
    [rf 18 0 2, ri 4 1 13, rf 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, a, b, a, B, a, B, A, B, A, A, B, a, B,
     B, a, B],
    [ri 6 1 0, rf 15 0 1, rf 9 0 6, rf 2 0 1, ri 1 0 2]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, B, A, B, A, B, a, B, B, B, a,
     B, B, a, B],
    [rf 19 0 4, rf 18 0 2, ri 4 1 13, rf 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, a, b, A, b, a, a, B, a, a, B,
     a, b, a, b, a, B, a, B],
    [ri 19 1 4, ri 4 1 13, rf 2 0 3, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, a, b, A, b,
     A, A, b, A, A, b],
    [ri 15 1 0, rf 10 1 2, rf 2 0 1]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, a, b, a, b, A, b, A, B, a, B, B, a, B],
    [ri 6 1 0, rf 12 0 1, rf 2 0 1, ri 1 0 2]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, A, b, A, A, B, a, B, B, a, a,
     B, a, B],
    [ri 4 1 13, rf 2 0 3, rf 5 0 1, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, a, B, a, a, B, a, a, B, a, a,
     B, a, B],
    [ri 4 1 13, rf 2 0 3, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, A, b, A,
     A, B, a, B, A, A, b],
    [rf 2 0 1, ri 6 1 13, rf 4 0 3, rf 0 1 8]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, A, b, A,
     A, b, A, A, B, a, B],
    [rf 2 0 1, ri 6 1 13, rf 4 0 3, rf 0 1 11]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, A, b, A, b, a, b, a, B, a, B],
    [ri 4 1 13, rf 2 0 3, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, a, B, A, A, B, A, B, a, B, a, b, a,
     B, a, B],
    [ri 4 1 13, rf 2 0 3, rf 3 0 3, ri 3 0 3, rf 0 0 3]),
  ([A, A, b, A, B, A, B, a, B, a, a, B, B, a, B], [rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, b, A, B, A, B, a, B, a, a, B, B, B, a, B, a, b, a, b, A, b, A, B, B],
    [ri 16 0 0, rf 13 0 0, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, b, A, B, A, B, a, B, a, a, B, A, b, a, b, a, b, A, b, a, B],
    [ri 12 0 2, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, b, A, B, A, B, a, B, a, a, B, B, B, A, b, A, b, a, b, a, B, a, B, B],
    [ri 15 0 3, rf 13 0 2, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, A, B, a, B, B, a, b, A, A, b, A, b, a, b, a, B, a, a, b],
    [rf 1 0 3, ri 5 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, B, a, B, A, A, b, A, B, A, A, b, A, B, A, B, a, B, a, a, B, A, A, b],
    [rf 0 1 2, rf 9 0 3, ri 7 0 5, rf 3 0 6]),
  (
    [A, A, A, b, A, B, A, B, a, B, a, a, B, B, a, b, A, b, a, b, a, b],
    [ri 15 0 3, rf 4 0 3, ri 2 0 5, rf 1 0 3]),
  (
    [A, A, A, A, b, A, B, A, B, a, B, a, a, B, B, A, b, A, A, b, A, A, B, a, B],
    [rf 15 1 7, rf 5 0 3, ri 3 0 5, rf 2 0 3]),
  (
    [A, A, A, A, b, A, B, A, B, a, B, a, a, B, a, b, A, b, A, A, b, A, A, b],
    [rf 5 0 3, ri 3 0 5, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, B, A, A, b, A, B, A, B, a, B, a, a, B],
    [rf 0 1 2, rf 6 0 3, ri 4 0 5, rf 0 0 6]),
  (
    [A, A, B, a, B, B, a, B, A, b, A, A, b, A, b, a, b, a, B, a, a, b],
    [rf 1 0 1, ri 5 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, A, b, A, B, A, B, a, B, a, a, B, B, a, a, b, a, b, A, b, b],
    [ri 15 0 0, rf 4 0 3, ri 2 0 5, rf 1 0 3]),
  (
    [A, A, A, B, a, a, B, a, B, A, B, A, b, A, b, A, b, A, A, b, A, B, a, a, B, a, a, B, a,
     a, B, a, B],
    [ri 22 1 0, rf 21 0 7, rf 6 0 6, ri 5 0 7, rf 1 1 2]),
  (
    [A, A, A, A, b, A, B, A, B, a, B, a, a, B, B, A, b, A, A, B, a, B, A, A, b],
    [rf 15 1 4, rf 5 0 3, ri 3 0 5, rf 2 0 3]),
  (
    [A, A, A, A, b, b, A, b, a, a, B, B, A, b, A, A, B, a, B, A, A, b],
    [rf 12 1 4, ri 3 0 5, rf 2 0 3]),
  ([A, A, B, a, B, B, a, a, b, A, B, a, B, A, B, A, B, a, b], [rf 10 0 6, rf 1 0 1, ri 0 0 2]),
  ([A, A, A, b, b, A, b, a, a, B, B, a, a, b, a, b, A, b, b], [ri 12 0 0, ri 2 0 5, rf 1 0 3]),
  (
    [A, A, A, A, b, b, A, b, a, a, B, B, A, b, A, A, b, A, A, B, a, B],
    [rf 12 1 7, ri 3 0 5, rf 2 0 3]),
  (
    [A, A, B, a, B, B, a, a, b, b, a, B, a, B, A, B, A, b, A, b, b, b],
    [rf 11 0 6, ri 9 0 8, rf 1 0 1, ri 0 0 2]),
  ([A, A, A, b, b, A, b, a, a, B, B, a, b, A, b, a, b, a, b], [ri 12 0 3, ri 2 0 5, rf 1 0 3]),
  (
    [A, A, B, a, B, B, a, a, b, b, A, b, A, B, A, B, a, B, a, b, b, b],
    [rf 12 0 3, ri 9 0 6, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, A, A, b, A, B, A, A, b, b, A, b, a, a, B, A, A, b],
    [rf 0 1 2, ri 7 0 5, rf 3 0 6]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, B, A, A, b, b, A, b, a, a, B],
    [rf 0 1 2, ri 4 0 5, rf 0 0 6]),
  ([A, A, B, A, B, a, B, B, a, b, A, A, B, a, B, B, a, a, b], [rf 1 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, b, a, b, a, b],
    [ri 3 1 13, rf 1 0 3, ri 0 0 5]),
  (
    [A, A, B, a, B, A, b, A, A, b, A, A, b, A, A, b, A, b, a, a, B, A, A, b, a, b, a, B, a,
     B, A, B],
    [rf 7 1 11, ri 5 0 5, rf 1 0 1, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, b, a, B, a, B, A, B, A, B, a, a, b],
    [rf 19 0 6, ri 3 1 13, rf 1 0 3, ri 0 0 5]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, b, b, b, A, b, a, b, a, b, b, a, b],
    [ri 18 0 4, ri 3 1 13, rf 1 0 3, ri 0 0 5]),
  (
    [A, A, B, a, B, B, a, B, a, B, A, b, A, A, b, A, A, b, A, A, b, A, b, a, a, B, A, A, b, b],
    [rf 12 1 11, ri 10 0 5, rf 7 0 0, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, A, b, A, A, b, A, A, b, A, A, b, A, b, a, a,
     B, A, B],
    [rf 1 1 2, rf 6 1 11, ri 4 0 5, rf 0 0 1])
]

/-- Chunk 2 of `entries`. -/
def entriesPart2 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, A, b, A, A, b, A, A, b, A, b, a, b],
    [ri 3 1 13, rf 1 0 3, rf 2 1 11, ri 0 0 5]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, B, A, B, a, B, a, b, a, b],
    [ri 3 1 13, rf 1 0 3, rf 2 0 3, ri 0 0 5]),
  (
    [A, A, B, A, B, a, B, a, b, b, A, A, b, A, A, b, A, A, b, A, b, a, a, B, A, B],
    [rf 10 1 11, ri 9 0 4, rf 1 0 3, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, b, A, b, A, A, b, A, A, b, A, A, B,
     a, a, b],
    [rf 18 1 10, ri 3 1 13, rf 1 0 3, ri 0 0 5]),
  (
    [A, A, B, B, a, B, a, b, a, b, A, b, A, B, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a,
     B, a, a, B, a, b],
    [ri 22 1 13, rf 20 0 3, ri 6 0 0, rf 3 0 0, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, b, a, b, a, b, A, b, a, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a, B, a, a,
     B, a, b],
    [ri 2 0 2, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, B, A, b, A, b, a, b, a, B, a, B, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a,
     B, a, a, B, a, b],
    [ri 22 1 13, rf 20 0 3, ri 5 0 3, rf 3 0 2, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, b, b, A, b, a, b, a, a, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a, B, a, a,
     B, a, b],
    [ri 2 0 5, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, A, b, A, A, B, a, B, A, A, b, A, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a,
     B, a, a, B, a, b],
    [rf 2 1 5, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, A, B, a, b, A, b, a, b, a, b, A, B,
     a, a, b],
    [ri 20 0 3, ri 3 1 13, rf 1 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, B, A, b, A, A, b, A, A, B, a, B, A, A, B, a, a, b, A, A, B, a, B, a, a, B, a, a,
     B, a, a, B, a, b],
    [rf 3 1 7, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, A, B, a, B, A, A, b, A, A, b, A, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a,
     B, a, a, B, a, b],
    [rf 2 1 2, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, A, B, a, a, b, a, b, A, b, b, A, B,
     a, a, b],
    [ri 20 0 0, ri 3 1 13, rf 1 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, b, A, A, b, A, b, a, b, a, B, a, a, b],
    [ri 3 1 13, rf 1 0 3, ri 5 0 3, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, B, A, b, A, A, B, a, B, A, A, b, A, A, B, a, a, b, A, A, B, a, B, a, a, B, a, a,
     B, a, a, B, a, b],
    [rf 3 1 4, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  ([A, A, B, A, B, a, B, B, a, b, A, b, a, b, a, b], [rf 1 0 3, ri 0 0 5]),
  ([A, B, A, B, a, B, B, B, A, b, A, b, a, b, a, B, a, B, B], [rf 0 0 3, ri 4 0 3, rf 1 0 3]),
  (
    [A, A, A, A, b, A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, A, b, A, A, B, a, B, A,
     A, b],
    [rf 7 0 1, rf 2 1 11, rf 0 1 8]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, A, b, a, b, a, b, A, b, a, B, A, A, b],
    [ri 15 0 2, rf 10 1 5, rf 2 0 1]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, a, a, b, a, b, A, b, b, A, A, A, b],
    [ri 17 0 0, rf 10 1 5, rf 2 0 1]),
  (
    [A, A, A, A, b, A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, A, b, A, A, b, A, A, B,
     a, B],
    [rf 7 0 1, rf 2 1 11, rf 0 1 11]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, B, a, B, a, b, a, b, A, b, A, B, B, A,
     A, b],
    [rf 2 0 1, rf 0 1 8, ri 8 0 0, rf 4 0 1]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, a, b, A, b, a, b, a, b, A, A, A, b],
    [ri 17 0 3, rf 10 1 5, rf 2 0 1]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, B, A, b, A, b, a, b, a, B, a, B, B, A,
     A, b],
    [rf 2 0 1, rf 0 1 8, ri 7 0 3, rf 4 0 3]),
  (
    [A, A, A, A, b, A, A, B, a, B, A, A, b, A, B, A, A, b, A, A, A, B, a, B, B, a, B, A, A,
     A, b],
    [rf 2 1 5, rf 10 0 1, rf 0 1 2]),
  (
    [A, A, A, A, B, a, B, A, A, b, A, A, b, A, B, A, A, b, A, A, A, B, a, B, B, a, B, A, A,
     A, b],
    [rf 2 1 2, rf 10 0 1, rf 0 1 2]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, A, b, b, A, b, a, b, a, a, B, A, A, b],
    [ri 15 0 5, rf 10 1 5, rf 2 0 1]),
  (
    [A, A, b, A, b, A, b, A, B, A, B, a, B, a, b, b, A, A, b, A, b, a, b, A, b],
    [rf 7 0 3, ri 4 0 6, rf 0 1 11, ri 0 0 3]),
  (
    [A, A, b, A, A, b, A, A, b, A, b, A, b, A, B, A, B, a, B, a, a, B],
    [rf 0 1 11, rf 7 0 3, ri 2 0 8]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, B, A, b, A, A, B, a, B, A, A, b],
    [rf 12 1 4, ri 5 0 3, rf 2 0 3]),
  (
    [A, A, B, A, B, a, B, a, b, a, b, A, A, b, A, b, a, b, a, B, a, B],
    [ri 13 0 3, rf 12 0 1, ri 7 0 0, rf 1 0 3]),
  (
    [A, A, A, B, A, b, A, b, a, b, a, B, A, b, A, A, b, A, A, B, a, B],
    [rf 12 1 7, ri 5 0 3, rf 2 0 3]),
  (
    [A, A, b, A, b, a, b, a, B, B, a, B, a, b, a, b, A, b, A, B, a, b, A, b, b],
    [ri 2 0 3, ri 9 0 0, rf 6 0 0, rf 1 0 1, ri 0 0 2]),
  ([A, A, A, B, a, B, A, B, A, B, a, B, a, a, B, a, B, B, a, B, A, B], [rf 3 0 6, rf 0 0 1]),
  ([A, A, b, A, b, a, b, a, B, a, B, A, b, A, b, a, b, a, b], [ri 12 0 3, ri 2 0 3, rf 1 0 1]),
  ([A, A, A, B, a, B, A, B, A, B, a, B, a, a, B, A, B, a, B, B, a, B], [rf 3 0 6, rf 0 0 3]),
  (
    [A, A, B, a, B, A, b, A, b, A, B, A, B, a, B, a, a, B, A, B, A, B, A, b, A, A, b],
    [rf 16 0 5, rf 9 0 3, ri 6 0 6, rf 0 1 2]),
  (
    [A, A, B, a, B, B, a, a, b, A, A, b, A, b, a, b, a, B, a, B, A, b],
    [ri 11 0 3, rf 10 0 1, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, A, A, b, A, b, a, b, a, B, a, B],
    [rf 1 1 2, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, B, A, B, a, B, B, a, B, a, B, a, B, a, a, B, a, a, B, a, a, B, a, B],
    [rf 2 0 3, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, a, B, a, a, B, a, a, B, a, a, a, B, a, a, B, a, a, B, a, a,
     B, a, B],
    [ri 18 1 0, rf 2 0 1, ri 1 1 2, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, B, a, B, a, B, a, a, B, a, a, B, a, a, B, a, B],
    [rf 2 0 1, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, B, A, B, a, B, a, b, a, a, B, a, a, B, a, a, B, a, a,
     B, a, B],
    [ri 17 1 1, rf 2 0 1, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, a, b, a, b, A, b, A, B, a, B, a, B, a, a, B, a, a, B, a, a, B, a, B],
    [ri 16 1 13, rf 15 0 2, ri 6 0 0, rf 2 0 1]),
  (
    [A, A, A, B, a, B, B, a, B, A, b, A, b, a, b, a, a, B, a, a, B, a, a, B, a, a, B, a, B],
    [ri 14 1 1, rf 2 0 1, ri 1 0 5, rf 0 0 3])
]

/-- Chunk 3 of `entries`. -/
def entriesPart3 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, a, B, a, b, a, B, a, B, A, B, A, A, B, a, B, a, B, a, a, B, a, a, B, a, a,
     B, a, B],
    [ri 19 1 13, rf 18 0 2, rf 9 0 6, ri 6 0 0, rf 2 0 1]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, A, A,
     A, B, a, B, B, a, B],
    [rf 1 1 2, ri 4 1 13, rf 3 0 2, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, B, A, B, A, B, a, B, B, B, a, B, a, B, a, a, B, a, a, B, a,
     a, B, a, B],
    [rf 9 0 4, rf 2 0 1, ri 2 1 13, rf 0 0 3]),
  ([A, A, B, A, B, a, B, B, a, B, a, b, A, b, a, b, a, b, A, b], [rf 1 0 3, ri 0 0 3]),
  (
    [A, A, B, A, B, a, B, B, B, A, b, A, b, a, b, a, a, b, a, b],
    [rf 1 0 3, ri 5 0 3, rf 2 0 3, ri 0 0 5]),
  ([A, A, b, a, b, a, b, A, b, A, B, a, B, B, a, B], [ri 1 0 2, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, b, b, A, b, a, b, a, a, B, A, b, A, b, a, a, B, B, a, B],
    [ri 6 0 5, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, b, a, b, a, b, A, b, a, B, A, b, A, b, a, a, B, B, a, B],
    [ri 6 0 2, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, b, A, B, A, b, A, b, a, a, B, B, a, B],
    [rf 6 1 2, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, a, B, A, b, A, b, A, B, A, B, a, B, a, b, b, A, A, b, A, A, b],
    [rf 9 0 3, ri 6 0 6, rf 0 1 2]),
  (
    [A, A, B, a, B, B, A, B, A, b, A, b, a, b, a, B, A, b, A, A, b, A, A, b],
    [ri 9 0 3, rf 5 0 4, rf 0 1 2]),
  (
    [A, A, A, B, a, B, B, a, B, a, B, a, a, B, a, a, B, a, B, a, B, B, a, B],
    [rf 2 0 1, ri 1 1 2, rf 0 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, B, a, B, a, b, a, b, A, b, A, B, B, a, a, B, A, b, A, A,
     b, A, A, B, a, B],
    [rf 25 1 7, ri 13 0 0, rf 10 0 0, ri 4 1 13, rf 2 0 3]),
  (
    [A, A, B, a, B, B, a, B, a, B, a, a, B, B, A, b, A, b, a, b, a, B, a, B, a, B, a, a, b],
    [rf 1 0 1, ri 10 0 3, rf 8 0 2, ri 0 1 2]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, b, A, b, a, a, B, a, a, B, a, a, B, a, b, A,
     A, B, a, B],
    [ri 14 1 3, rf 10 1 8, rf 2 0 1]),
  (
    [A, A, B, a, B, A, A, b, A, b, A, b, b, A, b, a, a, B, A, A, b, b, A, b, b],
    [ri 9 0 6, rf 5 1 5, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, A, B, a, B, B, A, b, A, b, A, b, a, a, B, a, a, B, a, a, B, a, b, A, A, B,
     a, B],
    [ri 12 1 3, rf 9 1 7, rf 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, B, A, b, A, b, a, b, a, B, a, B, B, a, a, B, A, b, A, A,
     b, A, A, B, a, B],
    [rf 25 1 7, ri 12 0 3, rf 10 0 2, ri 4 1 13, rf 2 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, b, A, b, b, A, A, b, A, b, a, a, a, B, a, a, B, a, a, B, a, B],
    [ri 19 1 0, rf 1 1 2, ri 1 1 9, rf 1 1 11, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, A, B, a, B, a, a, B, a, B, a, B, a, b, a, b, A, b, A, B, B, a, a, a, b, A, b, A,
     A, b, A, A, b],
    [ri 13 0 0, rf 10 0 0, ri 4 1 13, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, B, A, B, a, B, B, A, b, A, B, a, a, B, a, a, B, a, a, B, a, B, A, A, A, B, a, B],
    [ri 13 1 0, rf 12 0 7, rf 9 1 7, rf 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, B, A, b, A, b, a, b, a, B, a, B, B, a, a, a, b, A, b, A,
     A, b, A, A, b],
    [ri 12 0 3, rf 10 0 2, ri 4 1 13, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, B, a, B, a, b, a, b, A, b, A, B, B, a, B, a, a, B, a, a, B, a, a, B, a, B],
    [ri 14 1 13, rf 13 0 2, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, A, B, a, B, A, b, A, b, A, B, A, B, a, B, a, b, b, A, A, b, A, B, a, a, B, a, a,
     B, a, a, B, a, B],
    [ri 24 1 0, rf 23 0 7, rf 10 0 3, ri 7 0 6, rf 1 1 2]),
  (
    [A, A, A, B, a, B, A, A, A, B, a, B, B, a, B, A, A, A, b, A, B, a, a, B, a, a, B, a, a,
     B, a, B],
    [rf 8 0 1, rf 1 1 2, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, b, b, A, b, b],
    [rf 5 1 5, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, b, a, B, a, B, A, B, A, b, A, b, A, b],
    [rf 0 1 2, rf 5 0 6, ri 2 0 0]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, b, A, b, A, B, A, B, a, B, a, b, A, b],
    [rf 0 1 2, rf 6 0 3, ri 2 0 7]),
  (
    [A, A, B, a, B, B, a, b, A, b, a, b, a, B, a, B, A, A, b, b],
    [ri 7 0 3, rf 7 0 0, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, a, B, A, A, A, B, a, B, B, a, B],
    [rf 3 0 1, rf 1 1 8, rf 0 0 3]),
  ([A, A, B, a, B, A, A, B, a, B, A, B, A, B, A, b, A, A, b], [rf 7 0 6, rf 0 1 2]),
  (
    [A, A, A, B, A, B, a, B, B, A, A, B, a, B, B, a, B, A, A, A, b, A, A, B, a, B],
    [rf 10 0 1, rf 9 1 7, rf 2 0 3]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, b, a, B, a, B, A, B, A, b, A, b, A, b, A, A, b],
    [rf 14 0 6, ri 12 0 8, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, A, b, A, A, b, b, a, B, a, B, A, B, A, b,
     A, b, A, B, a, B],
    [ri 4 1 13, rf 2 0 3, rf 0 1 11, rf 7 0 6, ri 4 0 0]),
  (
    [A, A, A, B, A, B, a, B, B, A, A, B, a, B, a, a, B, a, a, B, a, a, B, A, b, A, A, B, a, B],
    [ri 12 1 13, rf 10 0 3, rf 9 1 7, rf 2 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, A, b, A, A, b, b, A, b, A, B, A, B, a, B,
     a, b, A, B, a, B],
    [ri 4 1 13, rf 2 0 3, rf 0 1 11, rf 8 0 3, ri 4 0 7]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, a, b, A, b, A, A, b, A, b, A, b, A, B, A, B,
     a, B, a, b, b],
    [ri 4 1 13, rf 19 0 3, ri 16 0 6, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, A, b, A, A, B, a, B, A, A, A, B, a, B,
     B, a, B],
    [ri 5 1 13, rf 19 0 1, rf 10 1 4, rf 3 0 3]),
  (
    [A, A, B, a, a, b, A, b, A, B, A, B, a, B, A, b, A, A, b, A, A, b],
    [rf 8 0 3, ri 4 0 7, rf 0 1 2]),
  (
    [A, A, B, a, B, A, B, A, B, A, b, A, A, b, A, b, a, b, A, b],
    [rf 2 0 6, rf 0 1 11, ri 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, a, a, B, a, a, B, B, a, B, B, a, B],
    [ri 13 1 13, rf 11 0 3, rf 12 0 1, rf 2 0 1, ri 1 0 2]),
  (
    [A, A, A, B, a, B, B, a, B, A, B, a, b, A, b, a, b, a, B, a, B, A, B],
    [rf 2 0 1, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, a, B, a, B, a, b, a, b, A, b, A, B,
     B, a, a, B, a, b],
    [ri 21 0 0, rf 18 0 0, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, B, a, a, B, B, A, b, A, b, a, b, a, B, a, B, a,
     B, a, a, B, a, B],
    [rf 1 1 2, ri 9 0 3, rf 7 0 2, ri 2 1 13, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A,
     A, B, a, B],
    [ri 13 1 10, rf 10 1 8, rf 2 0 1])
]

/-- Chunk 4 of `entries`. -/
def entriesPart4 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, A, B, a, B, B, A, b, a, B, a, a, B, a, a, b, A, b, a, a, B, A, b, A, A, B,
     a, B],
    [ri 11 1 10, rf 9 1 7, rf 2 0 3]),
  (
    [A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, a, B, A, b, A, b, a, b, a, B, a, B,
     B, a, a, B, a, b],
    [ri 20 0 3, rf 18 0 2, ri 12 1 13, rf 10 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, A, B, a, B, A, b, b, A, b, a, a, a, b, A, b, A, A, b, b, A, b, a, a, B, A,
     b, A, A, b],
    [ri 20 0 5, rf 19 0 3, ri 15 0 7, ri 8 0 5, rf 9 1 1, rf 2 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, a, B, a, b, a, b, A, b, A, A, b, a, B, a, a, B, a, a, B, a,
     a, B, a, B],
    [ri 20 1 13, rf 20 0 1, rf 2 0 1, ri 6 0 0, rf 4 0 8, ri 1 0 2]),
  (
    [A, A, A, B, A, B, a, B, A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, B, a, B],
    [rf 9 0 1, ri 8 0 2, rf 2 0 3, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, B, A, b, A, b, a, b, a, B, a, B, A, A, b, A, b, a, a, B, B,
     a, B],
    [rf 2 0 1, ri 6 0 3, rf 4 0 2, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, a, b, A, b, a, b, a, b, A, b, A, A, b, A, b, a, a, B, B, a, B],
    [ri 10 0 3, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, A, B, A, b, A, A, b, A, b, a, b, A, b, A, A, b, A, b, a, a, B, A, A, b, A, A,
     b, A, A, b],
    [rf 22 1 13, ri 18 0 3, ri 9 0 3, rf 5 1 4, rf 1 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, a, a, b, a, b, A, b, b, A, b, A, A, b, A, b, a, a, B, B, a, B],
    [ri 10 0 0, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, a, B, a, b, A, b, A, A, b, A, A, b, A, B, a, a, B, a, a, B, a, a, b],
    [ri 16 1 12, rf 7 1 10, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, A, B, a, B, B, A, b, A, A, b, A, A, b, A, b, a, b, A, A, b, A, b, a, a, B, B, a, B],
    [rf 7 1 10, ri 8 0 3, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, a, B, a, a, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, A, B, a, B,
     B, a, B],
    [ri 6 1 13, rf 3 0 6, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, b, a, B, a,
     B, A, B],
    [rf 2 0 1, rf 4 0 1, ri 2 0 3, rf 1 0 3, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, A, B, a, B, B, B, A, b, A, b, a, b, a, a, b, a, b, A, A, b, A, b, a, a, B, B, a, B],
    [ri 9 0 3, ri 12 0 0, rf 7 0 2, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, B, a, B, B, a, a, B, a, a, B, a, B],
    [rf 2 0 1, ri 1 0 2, ri 13 1 12, rf 8 0 8, ri 7 0 0, rf 2 0 2, rf 0 0 1]),
  (
    [A, A, A, B, a, B, B, a, B, B, a, a, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, B, a, B],
    [ri 9 1 12, rf 2 0 1, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, a, a, B, B, a, B, B, a, a, B, a, a, b, A, A, B, a, B, a, a, B, B, a, B],
    [ri 12 1 9, rf 16 0 3, rf 7 0 8, ri 6 0 0, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, a, B, a, a, B, a, a, B, a, a, B, a, B, B, A, b, A, b, a, b, a, B, a, B],
    [ri 3 1 13, rf 1 0 3, ri 3 0 3, rf 0 0 3]),
  ([A, A, B, a, B, A, A, b, A, A, b, A, B, A, B, A, B, a, B], [rf 0 1 2, rf 0 0 6]),
  (
    [A, A, B, A, B, a, a, b, a, b, A, b, b, b, a, B, a, B, A, B],
    [ri 6 0 0, rf 1 0 3, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, A, B, a, B, a, a, B, a, a, B, a, a, B, B, A, B, A, b, A, A, b, A, b, a, b, A, B,
     a, B],
    [ri 4 1 13, rf 2 0 3, ri 11 0 3, rf 7 1 4, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, b, A, A, b, A, A, b, A, A, b, A, b, a, a, a, b, A, b, A, B, a, B,
     B, a, B],
    [rf 8 1 11, ri 6 0 5, rf 12 0 1, rf 2 0 1, ri 1 0 2]),
  (
    [A, A, b, A, A, b, A, B, B, a, B, A, B, A, A, b, a, b, A, b],
    [rf 7 0 7, rf 0 1 11, ri 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, b, A, A, b, A, b, a, a, B, B, a, B, A, B],
    [rf 2 0 1, rf 0 1 11, ri 0 0 6, rf 0 0 1]),
  (
    [A, A, B, a, B, a, b, a, b, A, b, A, B, B, a, B, B, a, B, A, B],
    [rf 13 0 0, ri 5 0 0, rf 1 0 1]),
  (
    [A, A, B, a, B, A, A, b, A, A, b, A, b, a, B, a, B, A, B, A, b, A, b, b],
    [rf 0 1 2, rf 4 0 6, ri 1 0 0]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, b, A, b, A, b, A, B, A, B, a, B, a, a, B],
    [rf 2 0 1, rf 0 1 11, rf 7 0 3, ri 2 0 8]),
  ([A, A, B, a, B, A, A, b, A, A, B, a, B, A, B, A, B, A, b], [rf 0 1 2, rf 2 0 8]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, A, b, A, b, A, B, A, B, a, B, a, b, b, A, A, b],
    [rf 16 0 3, ri 13 0 6, rf 2 0 3, rf 7 1 10, ri 2 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, b, A, b, a, a, a, b, A, b, A, A, b, A, A, b, A, A, b, A,
     B, a, B],
    [rf 2 0 1, rf 12 1 11, ri 8 0 7, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, b, b, a, B, a, B, A, B, A, b, A, b, A, B,
     a, B],
    [rf 2 0 1, rf 0 1 11, rf 7 0 6, ri 4 0 0]),
  (
    [A, A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, a, B, B, a, B, A, b, a, B, a, B, A, B,
     A, A, B],
    [rf 24 0 6, rf 16 0 8, rf 2 0 1, ri 1 0 2, ri 11 0 8, ri 7 0 0, rf 2 0 2, rf 0 0 1]),
  (
    [A, A, A, B, A, B, a, B, a, b, a, B, a, a, b, A, b, b],
    [rf 2 0 3, ri 2 0 3, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, a, B, B, a, B, A, A, A, b, A, A, b, b, A, b, A, B, A, B, a, B, a, b, A, B,
     a, B],
    [rf 2 0 1, rf 0 1 11, rf 8 0 3, ri 4 0 7]),
  (
    [A, A, B, a, B, B, a, b, A, A, b, A, A, b, A, A, b, A, b, a, a, B, A, B, A, b],
    [rf 8 1 11, ri 7 0 4, rf 8 0 6, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, a, B, B, a, B, A, b, a, B, a, B, A, B, A, b, A, A, B, a, B, a, a, B, B, a, B],
    [rf 2 0 1, rf 5 0 6, ri 3 0 8, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, a, b, A, A, B, a, B, a, b, a, b, A, B, a, B, A, B],
    [rf 2 0 1, ri 1 0 2, ri 7 0 0, rf 2 0 2, rf 0 0 1]),
  (
    [A, A, b, A, A, b, A, A, b, b, a, B, a, B, A, B, A, b, A, b, A, B, a, B],
    [rf 0 1 11, rf 7 0 6, ri 4 0 0]),
  (
    [A, A, A, b, A, A, b, A, A, b, A, b, a, a, b, a, B, a, B, A, B, A, A, B],
    [rf 1 1 11, ri 1 0 3, rf 7 0 6, ri 4 0 0, rf 0 0 1]),
  (
    [A, A, b, A, A, b, A, A, b, b, A, b, A, B, A, B, a, B, a, b, A, B, a, B],
    [rf 0 1 11, rf 8 0 3, ri 4 0 7]),
  (
    [A, A, B, A, B, A, b, A, b, a, b, a, B, a, b, A, A, B, a, B, A, A, b, A, A, b],
    [rf 14 1 3, ri 6 0 3, rf 2 0 4]),
  (
    [A, A, A, B, a, B, B, a, B, A, b, A, b, a, b, b, A, A, B, a, B, B, a, a, B, a, B],
    [rf 2 0 1, ri 1 0 5, rf 5 0 1, ri 3 0 3, rf 0 0 3]),
  (
    [A, B, A, b, A, b, a, B, A, B, a, B, B, a, B, A, b, a, B, a, B],
    [rf 7 0 2, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, b, A, A, B, a, B, B, a, b, A, A, B, a, B, B, a, a, B, a, B],
    [rf 2 0 1, rf 13 0 1, ri 11 0 3, rf 5 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, a, B, B, a, B, a, B, a, a, b, A, b, a, b, a, b, a, B, a, a, b],
    [ri 12 0 3, ri 8 1 13, rf 1 0 1])
]

/-- Chunk 5 of `entries`. -/
def entriesPart5 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, a, B, A, b, a, b, A, b, A, A, b, A, B, A, B, A, b],
    [ri 6 0 8, rf 5 1 2, rf 8 0 6, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, b, A, B, A, B, A, b, A, A, b, A, b, a, b, b, a, b, A, b],
    [ri 11 0 3, rf 7 1 4, ri 12 0 0, rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, B, A, B, A, b, A, A, b, A, b, a, a, a, B, a, a, B, a, a, B, a, B],
    [ri 18 1 0, rf 3 0 6, rf 1 1 11, ri 1 0 3, rf 0 0 1]),
  ([A, A, A, B, a, B, B, a, a, b, A, b, A, B, a, B, B, a, B], [rf 12 0 1, rf 2 0 1, ri 1 0 2]),
  (
    [A, A, B, a, B, A, b, A, b, b, A, b, a, a, B, A, A, b, A, B, A, B, A, b],
    [ri 6 0 6, rf 5 1 2, rf 8 0 6, rf 1 0 1, ri 0 0 2])
]

/-- Identity dictionary entries `231..460` for `M8`. -/
def entries : List (Word 2 × RewriteScript) :=
  entriesPart0 ++ entriesPart1 ++ entriesPart2 ++ entriesPart3 ++ entriesPart4 ++ entriesPart5

end Classify.Data.M8Dict1
end
