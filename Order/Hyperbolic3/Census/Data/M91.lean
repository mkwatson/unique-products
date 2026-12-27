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
# Certified Non-UP Data for Census ID 91 `m017(-5,1)` (Stratum N2)

Witness table (64 × 66, 109 canonical scripts, 399 steps).
-/

public section

namespace Classify.Data.M91

open Classify Classify.Codec

private def rep : SL2ModRep 2 :=
  ⟨500000003, [⟨0, 500000002, 1, 297804028⟩,
    ⟨2, 413705121, 337943148, 297804026⟩]⟩

private def aChunk0 : List (Word 2) :=
  [[a], [b], [A, A, B, B, A, A, b, b, a, a], [a, b, b, a, a, b, b, a, B, A, A, B, B],
   [a, b, b, a, a, b, b, a, b, b, a, a, b, b, a], [b, a, a, b, b, a, B, B, A, A, B, B],
   [b, A, B, B], [a, B, a, a], [a, b, b, a, a, b, b, A, A, B, B, A, b, b, a, a, b],
   [B, B, A, A, B, B, a], [a, B, a, B, A, A, B, B, A], [a, a, a, b, b, a, a, a], [A, B, B],
   [a, b, b, a, a, b, b, A, A, B, B, A], [a, a, b, b, a, a, b], [a, B, B],
   [b, a, a, b, b, a, a, B, B], [a, b, b, a, a, b, b, a, b, b, a, a],
   [a, b, b, a, a, b, b, a], [b, a, a, b, b, a, a, b],
   [b, a, a, b, b, a, a, b, a, a, b, b, a, B, B, A, A, B, B], [a, a, a, b, b, a, B, B],
   [a, b, b, a, a, b, b, A, A, B, B, A, A], [b, b, b, a, a], [A, A, B, B],
   [a, B, a, b, b, a, a], [b, a, b, b, a, a, b]]

private def aChunk1 : List (Word 2) :=
  [[b, a, a, b, b, a, a, b, a, a, b, b, a, B, B], [b, a, a], [a, a, a],
   [a, a, a, b, b, a, a, B, B], [a, b, b, a, a, b, b, a, b, b, a, a, b, b, A, B, B],
   [a, b, b, a, a, b, b, a, B, A, A, B, B, A], [a, B, A, B, B],
   [B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, B],
   [a, b, b, a, a, b, b, a, B, a, b, b, a, a, b], [a, a, a, b, b, a, a, a, a],
   [b, a, a, b, b, a, B, B], [B], [a, b, b, a, a, b, b, a, b, b, a, a, B, A, A, B, B, A, b],
   [A, A, B, B, A, b, b, a, a, b], [a, a, a, b, b, a, a, B, B, A, A, B, B],
   [a, B, a, a, b, b, a, a, b], [A, A, B, B, A], [A, A, B, B, A, A, A, A, B, B],
   [a, b, b, a, a, b, b, a, B, a], [b, a, a, b, b, a, a, B, B, A, A, B, B, a],
   [B, B, A, A, B, B, a, a, b, b, a, B, B], [A, A, B, B, A, A, b, b, a, a, b, b, A, B, B],
   [b, A, A, B, B], [A, A, B, B, A, A], [b, a], [B, B],
   [B, B, A, A, B, B, a, a, b, b, a, a, B, B]]

private def aChunk2 : List (Word 2) :=
  [[b, a, a, b, b, a, a, B, B, A, A, B, B], [a, a, a, b, b, a, a, B, B, A, A, B, B, a],
   [a, a, a, b, b, a, B, B, A, A, B, B], [a, B, B, B], [a, b, b, a, a, b, b, a, B, A, B, B],
   [a, B, a, b, b, a, a, B, A, A, B, B, A, b], [a, b, b, a, a, b],
   [b, a, a, b, b, a, a, b, a, a, b, b, a, a, B, B], [a, B, a], [a, a]]

private def supportA : List (Word 2) :=
  aChunk0 ++ aChunk1 ++ aChunk2

private def supportBPart0 : List (Word 2) :=
  [[], [b], [A, A, b, b, a, a, b], [b, b, a, a, b, A, A, B, B, A, A, b, b, a, a, b, b, A],
   [B, A, A, B, B, a], [b, b, a, a, b, b], [B, A, A, B, B, A],
   [A, A, B, B, A, A, b, b, a, a, b], [b, A, A, B, B, A, A, b, b, a, a, b, b, A],
   [b, A, A, B, B, A], [b, b, a, a, b, A, A, B, B, A], [A, A],
   [b, b, a, a, B, B, A, A, B, B, a], [b, b, a, a, b, a, a, b, b, a], [B, B, A, A, B, B, a],
   [A, A, A, A], [b, b], [A, A, B, B, A, A, B, A, A, B, B, A], [A, A, A, B],
   [b, b, a, a, B, A, A, B, B, A, B], [b, b, a, a, b, a, a],
   [b, b, a, a, b, A, A, B, B, A, A, B, A, A, B, B, A], [b, b, A, A], [b, a, a, b, b, a],
   [b, A, A, B, B, A, A, B, A, A, B, B, A], [B, B, A, A, B, B, A, B, B, A, A, B, B, A, B],
   [b, b, a, a, b, b, A, A], [b, a, a], [b, b, b, b, a, a, b],
   [b, b, a, a, B, B, A, A, B, B, A, B], [B, A, A, B, B, A, B, B, A, A, B, B, A, B],
   [b, A, A, B, B, A, A, A, A], [b, b, a, a, b, A, A, B, B, A, A, b, b, a, a, b],
   [A, A, A, B, B, A, A, b, a, a, b], [A, A, b, b, a, a, b, b, A, A, B, B, A, A, B, A],
   [A, A, B, B, A, A, A, A], [A, A, B, B, A, A, b, b, a, a, b, b, A],
   [b, A, A, B, B, A, A, b, b, a, a, b], [B], [A], [b, b, A, B, B, A, A, B, a],
   [B, A, A, B, B, A, B], [b, b, b, a, a, b], [b, A, B, B, A, A, B, B, a, a, b, b, a],
   [A, A, B, B, A], [b, b, a, a], [B, B, A, A, B, B, A, B, B, A, A, B, B, a], [b, b, a, a, B],
   [b, b, a, a, a, a], [B, B, A, A, B, B, A, B]]

private def supportBPart1 : List (Word 2) :=
  [[b, b, a, a, B, A, A, B, B, A, b, a, a, b, b, a], [B, A, A, B, B, A, A], [b, A, A],
   [b, b, a, a, B, A, A, B, B, A, B, B, A, A, B, B, a], [A, A, b, b, a, a, b, b, A],
   [B, A, A, B, B, A, b, a, a, b, b, a], [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A],
   [A, A, B, A, A, B, B, A], [b, b, a, a, B, A, A, B, B, A, B, B, A, A, B, B, A, B],
   [b, b, a, a, b], [A, A, B, A, A, B, B, A, A, b, b, a, a, b],
   [b, b, a, a, B, A, A, B, B, a], [B, A, A, B, B, A, B, B, A, A, B, B, a],
   [b, b, a, a, b, A, A, B, B, A, A, A, A], [b, b, a, a, b, A, A], [a, a]]

private def supportB : List (Word 2) :=
  supportBPart0 ++ supportBPart1

private def idDictPart0 : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, A, A, B, B, A, A, B, B, B, A, A, B, B], [rf 0 0 3]),
  ([A, A, B, B, A, b, b, b, a, a, b, b, a, B, B, B], [ri 5 0 7, rf 0 0 7]),
  ([A, A, A, B, B, A, A, B, a, a, a, b, b, a, a, b], [ri 8 0 0, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A, A, B, B],
    [ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, A, B, B, A, A, B, B, B, a, b, b, a, a, B, B, A, A, B, B],
    [rf 9 0 1, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, A, A, B, a, a, a, b, b, a, a, b, a, b,
     b, a, a, B, B, A, A, B, B],
    [ri 19 0 0, rf 13 0 1, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, B, B, A, A, B, B, A, B, B, A, A, B, B, A, B, B, A, A, B, B, a, a, b, b,
     a, a, b, a, a, B, A, A, B, B],
    [rf 4 0 10, rf 16 0 1, ri 4 1 12, rf 0 0 3]),
  (
    [A, A, A, B, A, B, B, A, A, B, B, a, a, b, b, a, a, b, a, a, b, b, a, a, B, B, A, A, B,
     B, a, a, B, A, A, B, B],
    [ri 11 1 19, rf 4 0 1, rf 0 0 3]),
  (
    [A, A, A, B, B, B, B, A, A, B, B, A, B, B, A, A, B, B, a, a, b, b, a, a, b, a, a, b, b,
     a, a, b, a, a, B, A, A, B, B],
    [ri 12 1 6, rf 4 0 10, rf 0 0 3]),
  (
    [A, A, A, B, B, B, A, A, B, B, A, A, A, b, a, a, b, b, a, B, B, B, A, A, B, B],
    [rf 1 0 12, ri 1 0 7, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b,
     A, A, B, B],
    [ri 9 0 6, rf 0 1 16, ri 4 0 5]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b,
     a, a, b, b],
    [ri 6 0 6, rf 0 1 13, ri 7 0 5, ri 0 0 5]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, A, B, B, A, A, B, B, A, B, B, A, A, B, B, A, B, B, A,
     A, B, B, a, a, b, b, a, a, B, B, B, A, A, B, B],
    [rf 25 0 1, ri 19 1 6, rf 12 0 9, rf 9 0 5, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, a, B, B, A, A, B, B, B],
    [ri 5 0 11, rf 0 0 7]),
  (
    [A, A, B, B, B, A, A, B, B, a, b, b, A, B, B, A, A, B, B, B, A, A, b, a, a, b, b, A, B, B],
    [rf 12 0 1, ri 9 0 12, rf 0 0 12]),
  (
    [A, A, A, b, a, a, b, b, A, B, B, A, A, B, B, B, A, A, B, B, a, B, A, A, B, B],
    [rf 8 0 1, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, B, A, A, B, B, A, A, b, b, a, a, b, b,
     A, A, B, B],
    [rf 16 1 7, ri 9 0 6]),
  (
    [A, A, B, A, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B, A, b, b, a, a, b, b, b,
     a, a, b, b, a, B, B],
    [ri 22 0 11, rf 17 0 7, ri 11 0 12, rf 3 0 1]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b,
     A, A, B, B],
    [rf 0 1 16, ri 4 0 5]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, A, A, B, B, B, A, A, B, B, a, b, b, a,
     a, B, B, A, A, B, B],
    [rf 13 0 1, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, a, B, B, A, A, B, B, a, a, b, b, a, a, a, b, b, a, a, b, b, A,
     A, B, B, A, b, b, a, a, b],
    [ri 15 0 4, rf 9 0 0, ri 8 0 0, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, A, B, B, A, A, B, B, a, a, b, b, a, a, b,
     a, a, b, b, a, a, B, B, A, A, B, B, a, a, B, A, A, B, B, a, b, b, a, a, B, B, A, A, B, B],
    [ri 22 1 19, rf 15 0 1, rf 13 0 1, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, B, B, A, A, B, B, A, B, B, A, A, B, B,
     a, a, b, b, a, a, b, a, a, b, b, a, a, b, a, a, B, A, A, B, B, a, b, b, a, a, B, B, A,
     A, B, B],
    [ri 23 1 6, rf 15 0 10, rf 13 0 1, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, B, B, A, A, B, B, A, B, B, A, A, B, B,
     A, B, B, A, A, B, B, a, a, b, b, a, a, b, a, a, B, A, A, B, B, a, b, b, a, a, B, B, A,
     A, B, B],
    [rf 15 0 10, rf 27 0 1, ri 15 1 12, rf 13 0 1, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, b, b, a, a, b, b, b, a, a, b, b, a, a, B, B],
    [ri 11 0 11, rf 0 0 3]),
  ([A, A, A, B, B, a, b, b, a, a, b, b, b, a, a, B, A, A, B, B], [ri 5 0 12, rf 0 0 3]),
  (
    [A, A, A, B, B, a, b, b, a, a, b, A, A, B, B, B, A, A, B, B, A, B, A, A, B, B],
    [rf 11 0 12, ri 5 0 12, rf 0 0 3]),
  (
    [A, A, A, A, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B, B, A, A, B, B],
    [rf 1 0 3, ri 1 0 2, rf 0 0 3]),
  (
    [A, A, B, B, A, b, b, A, B, B, A, A, B, B, B, A, A, B, B, a, b, b, a, a, b, A, A, B, B, B],
    [rf 7 0 1, ri 5 0 2, rf 0 0 7]),
  (
    [A, A, B, B, A, b, b, A, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B, a, b, b, a,
     a, b, b, b, a, a, B],
    [ri 25 0 12, rf 21 0 2, rf 7 0 1, ri 5 0 6]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, A, A, B, B, B, A, A, B, B, A, B, A, A, B, B],
    [rf 9 0 0, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, A, A, A, B, B, A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, B, a, b, b, a, a,
     b, b, A, A, B, B],
    [rf 3 1 27, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, B, a, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b,
     A, A, B, B],
    [ri 10 0 12, rf 0 1 23]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, a, a, b, b, a, a, B, B, A, A, B, B, A, b, a, a, b, b,
     a, a, b, a, a, b, b, a, a, B, B, B, A, A, B, B],
    [ri 31 0 5, rf 37 0 11, rf 17 0 9, ri 11 1 26, rf 9 0 10, ri 3 0 5]),
  (
    [A, A, A, B, B, A, A, B, B, B, a, a, b, b, a, a, B, B, A, A, B, B, A, A, A, B, B, A, A,
     b, b, a, a, b, b, A, B, B],
    [rf 16 0 9, ri 10 0 13, rf 0 0 3]),
  ([A, A, A, B, B, A, A, B, a, a, b, b, b, a, a, b, b, a, B, B], [ri 8 0 9, rf 0 0 3]),
  (
    [A, A, A, B, A, A, A, B, B, A, A, B, a, a, a, B, A, A, B, B],
    [rf 3 0 4, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b,
     b, b, a, B, B, B, A, A, B, B, A, b],
    [ri 22 0 12, rf 30 0 10, ri 28 0 1, rf 16 1 0, ri 9 0 6]),
  ([A, A, A, B, B, A, A, B, a, B, B, B, A, A, B, B, A, b], [rf 9 0 10, ri 8 0 0, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, a, B, B, B, A, A, B, B, A, b, A, A,
     b, b, a, a, b, b, A, A, B, B],
    [rf 18 0 10, ri 16 0 1, rf 16 1 7, ri 9 0 6]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b,
     b, b, a, B, B, B, A, A, B, B, A, b],
    [rf 0 1 16, ri 4 0 5, rf 7 0 10, ri 0 0 6]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, B, B, A, A, B, B, A, b, b, a,
     a, b, b, A, A, B, B],
    [rf 14 0 0, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, a, a, b, b, b, a, a, b, b, a,
     B, B, A, b, b, a, a, b, b, A, A, B, B],
    [ri 19 0 9, rf 14 0 0, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, a, a, a, b, b, a, a, b, A, b,
     b, a, a, b, b, A, A, B, B],
    [rf 0 0 3, ri 15 0 0, rf 10 0 0, ri 4 0 5])
]

private def idDictPart1 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, A, B, B, A, A, B, B, B, a, b,
     b, a, a, b, A, A, B, B, A, b, b, a, a, b, b, A, A, B, B],
    [rf 0 0 3, rf 15 0 1, ri 15 0 4, rf 10 0 0, ri 4 0 5]),
  (
    [A, A, A, B, B, A, A, B, A, B, B, A, A, B, B, B, a, b, b, a, a, b, A, A, B, B],
    [rf 8 0 1, ri 8 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, A, B, B, A, A, B, a, a, b, b, A,
     A, B, B],
    [rf 14 0 5, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, b, b, a, a, b, b, A, A, B, B, A, A, A, B, B, A, A, B,
     B, a, a, b, b, a, a, B, B],
    [rf 17 0 7, ri 11 0 11, rf 0 0 3]),
  (
    [A, A, B, B, A, b, b, b, a, a, b, b, a, B, A, B, B, A, A, B, B, B, a, b, b, a, a, b],
    [ri 5 0 7, rf 0 0 7, rf 2 0 1, ri 0 0 6]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b,
     b, b, a, b, A, B, B, A, A, B, B, B, a, b, b, a, a, B, A, A, B, B, A, b],
    [ri 22 0 12, rf 31 0 1, ri 30 0 5, rf 30 0 10, ri 28 0 1, rf 16 1 0, ri 9 0 6]),
  (
    [A, A, A, B, B, A, A, B, a, b, A, B, B, A, A, B, B, B, a, b, b, a, a, B, A, A, B, B, A, b],
    [rf 10 0 1, ri 9 0 5, rf 9 0 10, ri 8 0 0, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, a, b, A, B, B, A, A, B, B, B, a, b,
     b, a, a, B, A, A, B, B, A, b, A, A, b, b, a, a, b, b, A, A, B, B],
    [rf 19 0 1, ri 18 0 5, rf 18 0 10, ri 16 0 1, rf 16 1 7, ri 9 0 6]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b,
     b, b, a, b, A, B, B, A, A, B, B, B, a, b, b, a, a, B, A, A, B, B, A, b],
    [rf 0 1 16, ri 4 0 5, rf 8 0 1, ri 7 0 5, rf 7 0 10, ri 0 0 6]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, B, a, b, b, a, a, b, A, A, B, B, A, b, b, b, a, a, b,
     b, a, B, A, B, B, B, A, A, B, B],
    [ri 23 0 7, rf 18 0 7, ri 12 0 12, rf 9 0 10, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, B, A, A, B, B, B, A, A, B, B, a, a, b, b, a, a, b, b, b, a, a, b, b],
    [ri 13 0 13, rf 0 0 2]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, B, a, b, b,
     a, a, b, b],
    [rf 0 1 6, ri 8 0 13, ri 0 0 5]),
  (
    [A, A, A, b, b, a, a, b, b, A, A, B, B, A, A, B, B, B, A, A, B, B, a, a, b, b, a, a, B,
     A, A, B, B, B, A, A, B, B],
    [rf 9 0 2, ri 3 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, a, b, b, a, a, b, b, b, a, a, b, A, A, B, B],
    [ri 9 0 0, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, B, A, A, B, B, A, A, A, B, B, a, b, b, a, a, B, B, A,
     A, B, B],
    [rf 11 0 8, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, A, A, B, B, A, A, b, b, a, a, b, b, b, a, a, b, b,
     a, a, B, B, A, A, B, B, a, a, a, b, b, a, a, B, B, A, A, B, B],
    [ri 18 0 11, rf 12 0 7, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, a, b, b, a, a, B, B, A, A, B, B, A, A, A, B, B, A, A,
     b, b, a, a, b, A, A, B, B],
    [rf 16 0 9, ri 9 0 0, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, B, A, A, B, B, A, A, b, b, a, a, b, b, b,
     a, a, b, b, a, a, B, B, A, A, B, B, a, b, b, a, a, b, b, A, A, B, B],
    [ri 22 0 11, rf 15 0 8, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, B, B, B, A, A, B, B, A, A, A, B, B, A, b,
     b, a, a, b, b, A, A, B, B],
    [rf 15 0 10, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, B, A, A, B, B, A, b, b, A, A, B, B],
    [rf 0 0 3, rf 10 0 10, ri 4 0 5]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, B, A, B, B,
     B, A, A, B, B, A, b, b],
    [rf 26 0 11, rf 0 1 6, ri 8 0 13, ri 0 0 5]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, B, A, A, B, B, A, A, A, B, B, A, A, B, B,
     a, b, b, a, a, b, b, A, A, B, B],
    [rf 15 0 8, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a,
     b, b, a, B],
    [rf 0 1 6, ri 8 0 13, ri 1 0 13]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B,
     B, A, A, B, a, b, b, a, a, b, A, A, B, B],
    [rf 9 1 11, ri 11 0 5, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, b, a, a, b, b,
     a, B, A, A, B, B],
    [ri 15 0 12, rf 0 1 9, ri 5 0 13]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b,
     a, a, b, b, a, b, b, a, a, b, A, A, B, B],
    [rf 9 1 18, ri 11 0 5, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, b,
     a, a, b, b, a, B],
    [ri 19 0 12, ri 6 0 6, rf 0 1 13, ri 1 0 13]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b,
     a, a, b, b, a, b, b, a, a, b, A, A, B, B],
    [rf 9 1 11, ri 18 0 5, ri 11 0 5, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, a, a, a, b, b, A, B, B, A, A, B, B, B, A, A, B],
    [rf 13 0 1, ri 8 0 0, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, b, b, b, a, a, b, b, a, B, A, A, B, B],
    [ri 9 0 13, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A,
     A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, B, a, a, b, b, a, a, B, B, A, A, B, B],
    [rf 13 1 5, ri 15 0 13, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, b, b, a, a, b, b, b, a, a, b, b, a, a, B, B, B, A, A, B, B],
    [ri 6 0 11, rf 0 0 3]),
  (
    [A, A, B, B, A, A, B, B, B, A, A, B, B, A, b, b, a, a, b, b, A, A, B, B, A, A, B, B, B,
     A, A, B, B, a, a, b, b, a, a, b],
    [rf 0 0 2, rf 6 0 2, ri 0 0 6]),
  (
    [A, A, A, B, B, A, A, B, B, a, b, b, a, a, b, b, b, a, a, b, b, a, a, B, A, A, B, B],
    [ri 9 0 12, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, b,
     a, a, b, b, b, a, a, b, b, a, B, B],
    [rf 0 1 9, ri 5 0 13, ri 2 0 13]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b,
     b, b, a, a, b, b, b, a, a, b, b, a, B, B],
    [rf 0 1 16, ri 4 0 5, ri 2 0 13]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b,
     b, b, a, a, b, b, b, a, a, b, b, a, B, B],
    [ri 29 0 11, ri 9 0 6, rf 0 1 16, ri 4 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, B, B, B, A, A, B,
     B, A, b, b, A, A, B, B],
    [rf 0 1 16, rf 10 0 10, ri 4 0 5]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a,
     b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, b, a, a, b, b, A, A, B, B],
    [rf 14 1 11, ri 17 0 13, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, A, A, B, B, A, A, B, A, A, B,
     B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, a, a, b, b, A, A, B, B],
    [rf 14 1 18, ri 16 0 5, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a,
     b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, a, a, b, b, A, A, B, B],
    [rf 0 0 3, ri 34 0 12, rf 10 1 11, ri 19 0 5, ri 4 0 5]),
  (
    [A, A, A, B, B, A, A, B, a, a, b, A, B, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, B,
     B, a, a, b, b, a, a, B],
    [ri 18 1 12, rf 11 0 1, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, B, A, A, b, b, a, a, b, b, a, a, a, b, b, a, a, B],
    [ri 12 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, A, B, B, A, A, B, B, B, a, b, b, a, a, B, A, A, B, B],
    [rf 8 0 1, ri 7 0 5, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, b, A, B, B, A, A, B, B, B, a, b, b, a, a, B,
     A, A, B, B, A, b, b, A, A, B, B],
    [rf 0 0 3, rf 11 0 1, ri 10 0 5, rf 10 0 10, ri 4 0 5])
]

private def idDictPart2 : List (Word 2 × RewriteScript) :=
[
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, B, A, b, A,
     B, B, A, A, B, B, B, a, b, b, a, a, B, A, A, B, B, A, b, b],
    [rf 0 1 6, ri 8 0 13, rf 7 0 1, ri 6 0 5, rf 6 0 10, ri 0 0 5]),
  (
    [A, A, A, B, B, A, A, b, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a,
     a, b, b, a, B, a, b, b, a, a, B, B, A, A, B, B],
    [rf 8 1 6, ri 16 0 13, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b,
     b, a, a, b, b, a, b, b, a, a, B, B, A, A, B, B],
    [rf 8 1 13, ri 15 0 5, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, b, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b,
     b, a, a, b, b, a, b, b, a, a, B, B, A, A, B, B],
    [ri 14 0 6, rf 8 1 13, ri 15 0 5, ri 7 0 6, rf 0 0 3]),
  (
    [A, A, A, B, B, A, A, B, B, a, a, b, b, a, a, B, B, A, A, b, b, a, a, b, b, A, A, B, B,
     A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, B, A, b, b, a, a, b, b, A, A, B, B],
    [rf 15 1 4, ri 18 0 13, ri 9 0 4, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, A, b, b, a, a, b, b,
     A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, A, A, B, B],
    [ri 9 0 6, rf 0 1 16, ri 9 0 12, rf 9 1 13, ri 16 0 5, ri 4 0 10]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, A, A, B, B, A, A, b, b, a, a, b, b,
     a, b, b, a, a, b, b, a, b, b, a, a, b, b, A, b, b, a, a, b, b, A, A, B, B],
    [ri 9 0 6, rf 0 1 16, rf 11 1 11, ri 20 0 5, ri 13 0 5, ri 4 0 5]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, A, A, B, B, A, A, b, b,
     a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, A, b, b, a, a, b, b],
    [ri 6 0 6, rf 0 1 13, ri 7 0 5, rf 7 1 11, ri 16 0 5, ri 9 0 5, ri 0 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, A, A, B, B, A,
     A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, A, B, A, A, B, B],
    [ri 15 0 12, rf 0 1 9, ri 5 0 13, rf 5 1 12, ri 13 0 5, ri 6 0 5]),
  (
    [A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, A, B, A,
     A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b],
    [ri 47 0 12, ri 6 0 6, rf 0 1 13, ri 7 0 5, ri 13 0 6, rf 6 1 14, ri 0 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, B, A, A, B, B, A,
     A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, b, A, A, B, B],
    [rf 0 1 16, rf 10 1 7, ri 17 0 13, ri 4 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, B, A, A, B, B, A,
     A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, A, A, B, B],
    [rf 0 1 16, rf 10 1 14, ri 16 0 5, ri 4 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, B, A, A, B, B, A,
     A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b, b, b, A, A, B, B],
    [rf 0 1 16, ri 30 0 12, ri 17 0 6, rf 10 1 14, ri 4 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, B, a, b, b, a, a, b, b, A, A, B, B, A, b, b, a, a, b, b, b,
     A, B, B, A, A, B, a, a, b, b, A, A, B, B],
    [ri 10 0 12, rf 0 1 23, ri 10 0 12, rf 8 0 9]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b, a, b, b, a, a, b, b,
     A, b, b, a, a, b, b, b, a, a, b, b, a, a, B, B],
    [ri 30 0 11, ri 9 0 6, rf 0 1 16, ri 4 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, b, b, a, a, b, b, a, B,
     A, b, b, a, a, b, b, b, a, a, b, b, a, a, B, B],
    [ri 30 0 11, rf 0 1 9, ri 5 0 13]),
  (
    [A, A, B, A, A, B, B, A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, b, b, a, a, b, b,
     A, b, b, a, a, b, b, b, a, a, b, b, a, a, B, B],
    [ri 30 0 11, rf 0 1 16, ri 4 0 5]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, a, B, A, b, b, a, a, b, b, b, a, a, b, b,
     a, a, B, B, A, A, b, b, a, a, b, b, A, A, B, B],
    [ri 18 0 11, rf 16 1 7, ri 9 0 6]),
  (
    [A, A, A, b, a, a, b, b, a, B, B, B, a, b, b, a, a, b, b, b, A, B, B, B, A, A, B, B],
    [ri 12 0 12, rf 9 0 10, ri 3 0 5, rf 0 0 3]),
  (
    [A, A, B, A, A, B, B, A, A, b, b, a, a, b, b, A, A, B, B, A, A, B, a, b, b, a, a, b, b,
     A, A, B, B],
    [rf 0 1 9, ri 4 0 5])
]

private def idDict : List (Word 2 × RewriteScript) :=
  idDictPart0 ++ idDictPart1 ++ idDictPart2

private def r0 : List PartnerEntry :=
  [z 12 45, z 12 59, z 12 28, z 60 36, z 12 61, z 17 44, z 15 9, z 12 2, z 12 3, z 12 10,
   z 60 44, z 12 16, q 12 62 1 8, q 12 55 1 8, z 12 12, z 12 22, z 12 5, z 12 57, z 24 1,
   z 60 49, z 60 65, z 60 17, z 12 26, z 12 13, z 12 21, q 12 60 11 3, z 60 52, z 12 20,
   q 12 33 1 3, q 12 30 1 8, z 12 58, z 12 63, z 60 7, p 60 42 1 1, p 12 8 55 20, z 12 15,
   z 12 54, z 12 32, z 7 11, z 1 38, p 60 23 1 2, z 12 19, q 12 18 1 3, q 12 34 17 15,
   z 12 39, z 60 38, q 12 56 19 3, q 12 41 1 8, q 12 4 1 8, z 12 29, p 60 43 2 15, p 3 59 1 9,
   z 12 64, z 60 46, q 12 31 1 5, z 12 50, z 12 24, z 12 9, z 60 25, z 15 28, z 12 37,
   z 60 14, z 12 53, z 60 35, z 60 11, z 12 48]
private def r1 : List PartnerEntry :=
  [z 19 51, z 24 5, z 23 7, z 23 8, z 43 65, z 23 16, z 24 39, z 24 32, z 49 3, z 23 57,
   z 23 9, z 24 64, z 23 14, z 23 23, z 24 61, z 23 35, z 23 11, z 24 21, p 23 42 1 0,
   z 23 41, z 23 27, z 23 24, z 23 15, z 26 55, z 23 56, z 24 58, z 23 22, z 49 20, z 23 2,
   z 23 49, z 43 49, z 49 63, z 23 37, p 23 28 1 0, p 49 8 55 20, z 24 63, z 24 3, z 23 60,
   z 0 39, z 6 16, p 23 51 3 2, z 43 38, q 24 33 1 4, q 24 50 2 1, z 24 10, z 23 0, z 24 53,
   z 23 38, z 23 65, z 24 19, z 23 55, z 24 11, z 24 26, z 23 62, z 23 36, z 43 23, z 49 24,
   z 23 17, z 23 30, z 23 1, z 49 37, z 23 4, z 43 14, z 23 31, z 23 52, z 24 20]
private def r2 : List PartnerEntry :=
  [z 50 45, z 24 2, z 50 28, q 13 8 4 11, z 50 61, q 13 16 4 11, p 8 38 59 1, z 44 28, z 50 3,
   z 50 10, q 13 9 4 11, z 44 5, q 44 53 1 5, q 44 50 1 5, z 50 12, z 44 26, z 50 5, z 44 9,
   p 13 42 5 1, q 13 41 4 11, q 13 27 4 11, q 13 24 4 11, z 50 26, z 50 13, z 50 21,
   q 44 37 11 0, q 13 22 4 11, z 50 20, q 50 33 1 0, q 44 58 1 5, z 50 58, z 50 63,
   q 13 37 4 11, p 13 28 5 1, p 44 3 55 19, z 44 22, z 50 54, z 50 32, z 50 47, q 44 51 1 9,
   p 13 51 6 1, z 50 19, q 50 18 1 0, q 50 34 17 12, z 40 51, q 24 57 1 5, q 44 24 19 0,
   q 44 19 1 5, q 44 61 1 5, z 50 29, q 13 55 4 11, q 50 40 3 14, z 50 64, q 13 62 4 11,
   q 44 63 1 4, z 50 50, z 44 21, z 44 10, q 13 30 4 11, q 13 1 4 11, z 44 32, q 13 4 4 11,
   z 50 53, q 13 31 4 11, q 13 52 4 11, z 50 48]
private def r3 : List PartnerEntry :=
  [p 4 65 1 9, z 45 18, p 4 59 1 9, z 18 36, p 35 61 1 1, z 18 1, p 18 27 1 4, p 35 2 1 1,
   p 35 3 1 1, p 35 10 1 1, z 18 44, z 18 51, z 35 62, z 35 55, p 35 12 1 1, p 4 11 1 9,
   p 35 5 1 1, p 35 57 1 1, p 17 1 1 9, z 18 49, z 18 65, z 18 17, p 35 26 1 1, p 35 13 1 1,
   p 35 21 1 1, p 35 60 7 1, z 18 52, p 35 20 1 1, q 35 33 3 6, z 35 30, p 35 58 1 1,
   p 35 63 1 1, z 18 7, p 18 42 1 9, p 11 11 17 9, p 35 15 1 1, p 35 54 1 1, p 35 32 1 1,
   p 35 47 1 1, z 18 6, p 18 23 1 13, p 35 19 1 1, q 35 18 3 6, p 35 34 8 1, p 35 39 1 1,
   z 18 38, p 35 56 9 1, z 35 41, z 35 4, p 35 29 1 1, p 18 43 2 14, p 35 40 10 1,
   p 35 64 1 1, z 18 46, q 35 31 4 11, p 35 50 1 1, p 35 24 1 1, p 4 6 1 9, z 18 25, z 18 0,
   p 35 37 1 1, z 18 14, p 35 53 1 1, z 18 35, z 18 11, p 35 48 1 1]
private def r4 : List PartnerEntry :=
  [z 31 45, z 31 59, z 31 28, p 53 8 12 12, z 31 61, p 30 44 12 6, q 3 57 1 5, z 31 2, z 31 3,
   z 31 10, p 53 9 12 12, z 31 16, q 31 62 1 8, q 31 55 1 8, z 31 12, z 31 22, z 31 5,
   z 31 57, p 53 42 11 15, p 53 41 12 12, p 53 27 12 12, p 53 24 12 12, z 31 26, z 31 13,
   z 31 21, q 31 60 11 3, p 53 22 12 12, z 31 20, q 31 33 1 3, q 31 30 1 8, z 31 58, z 31 63,
   p 53 37 12 12, p 53 28 11 15, p 31 8 55 20, z 31 15, z 31 54, z 31 32, z 31 47, z 17 16,
   q 53 51 13 19, z 31 19, q 31 18 1 3, q 31 34 17 15, z 31 39, q 31 6 1 8, q 31 56 19 3,
   q 31 41 1 8, q 31 4 1 8, z 31 29, p 53 55 12 12, q 31 40 3 15, z 31 64, p 53 62 12 12,
   q 31 31 1 5, z 31 50, z 31 24, z 31 9, p 53 30 12 12, q 3 2 1 5, z 31 37, p 53 4 12 12,
   z 31 53, p 53 31 12 12, p 53 52 12 12, z 31 48]
private def r5 : List PartnerEntry :=
  [p 9 59 14 11, p 9 5 14 11, z 37 7, z 37 8, p 37 48 1 3, z 24 13, p 27 40 1 3, p 9 32 14 11,
   q 37 34 55 6, z 37 57, z 37 9, p 9 64 14 11, z 37 14, z 37 23, p 9 61 14 11, z 37 35,
   z 37 11, p 9 21 14 11, p 37 42 1 8, z 37 41, z 37 27, z 37 24, z 37 15, q 9 40 15 27,
   z 37 56, p 9 58 14 11, z 37 22, q 9 6 16 12, z 37 2, z 37 49, p 37 29 1 3, p 37 54 1 9,
   z 37 37, p 37 28 1 8, p 37 43 17 16, p 9 63 14 11, p 9 3 14 11, z 37 60, q 16 6 2 4,
   z 37 44, p 37 51 3 0, p 37 47 1 3, q 9 33 1 6, p 9 50 18 28, p 9 10 14 11, z 37 0,
   p 9 53 14 11, z 37 38, z 37 65, p 9 19 14 11, z 37 55, p 16 16 1 3, p 9 26 14 11, z 37 62,
   z 37 36, p 37 13 1 3, p 37 46 19 29, z 37 17, z 37 30, z 37 1, p 37 25 11 29, z 37 4,
   p 37 12 1 3, z 37 31, z 37 52, p 9 20 14 11]
private def r6 : List PartnerEntry :=
  [p 19 45 1 2, z 28 18, z 51 7, z 51 8, p 19 61 1 2, z 51 16, p 26 38 1 6, p 19 2 1 2,
   p 19 3 1 2, z 51 57, z 51 9, p 19 16 1 2, z 19 62, z 19 55, p 19 12 1 2, z 51 35, z 1 39,
   p 19 57 1 2, p 51 42 1 11, z 51 41, z 51 27, z 51 24, z 51 15, p 19 13 1 2, z 51 56,
   p 19 60 7 2, z 51 22, p 19 20 1 2, z 51 2, z 19 30, p 19 58 1 2, p 19 63 1 2, z 51 37,
   p 51 28 1 11, p 51 43 17 18, p 19 15 1 2, p 19 54 1 2, z 51 60, p 19 47 1 2, z 51 44,
   p 51 51 3 1, p 19 19 1 2, q 19 18 3 7, p 19 34 8 2, p 19 39 1 2, z 19 6, p 19 56 9 2,
   z 19 41, z 19 4, p 19 29 1 2, z 51 55, p 19 40 10 2, p 19 64 1 2, z 51 62, z 51 36,
   p 19 50 1 2, p 19 24 1 2, z 51 17, z 51 30, z 51 1, p 19 37 1 2, z 51 4, p 19 53 1 2,
   z 51 31, z 51 52, p 19 48 1 2]
private def r7 : List PartnerEntry :=
  [z 15 27, z 57 59, z 11 33, z 42 36, z 57 61, z 42 1, p 42 27 1 9, z 57 2, z 57 3, z 57 10,
   z 42 44, z 0 38, q 15 46 1 7, q 15 43 1 12, z 57 12, z 15 52, z 57 5, z 57 57, z 33 1,
   z 42 49, z 42 65, z 42 17, z 57 26, z 57 13, z 57 21, q 57 60 11 2, z 42 52, z 57 20,
   q 57 33 1 2, q 15 25 1 7, z 57 58, z 57 63, z 42 7, p 42 42 1 2, p 15 36 55 21, z 57 15,
   z 57 54, z 57 32, z 57 47, z 21 40, p 42 23 1 2, z 57 19, q 57 18 1 2, q 57 34 17 14,
   z 57 39, z 42 38, q 57 56 19 2, q 15 49 1 7, q 15 14 1 7, z 57 29, p 42 43 2 15,
   q 57 40 3 14, z 57 64, z 42 46, q 15 35 1 6, z 57 50, z 15 17, z 15 44, z 42 25, z 42 0,
   z 15 7, z 42 14, z 57 53, z 42 35, z 42 11, z 57 48]
private def r8 : List PartnerEntry :=
  [z 13 59, z 13 5, q 48 7 20 35, q 48 8 20 35, z 22 65, q 22 11 1 0, z 13 39, z 13 32,
   p 22 43 56 27, q 22 17 1 0, q 22 57 1 0, z 13 64, q 48 14 20 35, q 48 23 20 35, z 13 61,
   q 48 35 20 35, q 48 11 20 35, z 13 21, p 48 42 21 21, p 22 47 26 6, q 48 27 20 35,
   q 22 56 1 0, q 22 35 1 0, q 13 40 1 12, p 22 46 11 23, z 13 58, q 22 15 1 0, q 13 6 1 5,
   q 22 7 1 0, q 48 49 20 35, z 22 49, p 22 36 4 16, q 22 60 1 0, p 22 2 3 11, q 48 43 22 58,
   z 13 63, z 13 3, p 22 25 12 27, z 13 45, q 48 44 20 35, p 61 39 103 10, z 22 38,
   q 13 33 1 0, q 13 50 2 1, z 13 10, q 48 0 20 35, z 13 53, q 48 38 20 35, q 48 65 20 35,
   z 13 19, p 22 13 26 6, z 13 11, z 13 26, p 22 12 26 6, q 48 36 20 35, z 22 23,
   q 48 46 23 60, q 48 17 20 35, p 22 29 26 6, q 13 18 1 0, q 48 25 24 60, p 22 48 26 6,
   z 22 14, p 22 54 58 12, q 48 52 20 35, z 13 20]
private def r9 : List PartnerEntry :=
  [z 24 12, p 16 59 1 8, p 16 28 1 8, q 5 36 14 13, p 16 61 1 8, q 5 1 14 13, p 5 27 16 14,
   p 16 2 1 8, p 16 3 1 8, p 16 10 1 8, q 5 44 14 13, z 38 6, q 16 62 76 14, q 16 55 76 14,
   p 16 12 1 8, p 16 22 1 8, p 16 5 1 8, p 16 57 1 8, p 5 59 1 8, q 5 49 14 13, q 5 65 14 13,
   q 5 17 14 13, p 16 26 1 8, p 16 13 1 8, p 16 21 1 8, q 16 60 104 9, q 5 52 14 13,
   p 16 20 1 8, q 16 33 25 9, q 16 30 76 14, p 16 58 1 8, p 16 63 1 8, q 5 7 14 13,
   p 5 42 1 8, p 16 8 77 7, p 16 15 1 8, p 16 54 1 8, p 16 32 1 8, p 16 47 1 8, p 27 40 1 8,
   p 5 23 15 3, p 16 19 1 8, q 16 18 25 9, q 54 8 105 9, p 16 39 1 8, q 5 38 14 13,
   q 16 56 106 9, q 16 41 76 14, q 16 4 76 14, p 16 29 1 8, q 5 43 18 8, p 16 40 16 14,
   p 16 64 1 8, q 5 46 14 13, q 16 31 78 12, p 16 50 1 8, p 16 24 1 8, p 16 9 1 8,
   q 5 25 14 13, q 5 0 14 13, p 16 37 1 8, q 5 14 14 13, p 16 53 1 8, q 5 35 14 13,
   q 5 11 14 13, p 16 48 1 8]
private def r10 : List PartnerEntry :=
  [z 62 6, p 25 59 1 9, p 25 28 1 9, q 59 36 26 9, p 25 61 1 9, q 59 1 26 9, p 59 27 27 15,
   p 25 2 1 9, p 25 3 1 9, p 25 10 1 9, q 59 44 26 9, p 25 16 1 9, q 25 62 26 9, q 25 55 26 9,
   z 33 53, p 25 22 1 9, p 25 5 1 9, p 25 57 1 9, p 59 59 28 21, q 59 49 26 9, q 59 65 26 9,
   q 59 17 26 9, p 25 26 1 9, z 33 50, p 25 21 1 9, q 25 60 12 1, q 59 52 26 9, p 25 20 1 9,
   p 25 33 2 15, q 25 30 26 9, p 25 58 1 9, p 25 63 1 9, q 59 7 26 9, p 59 42 28 21,
   p 25 8 57 33, p 25 15 1 9, p 25 54 1 9, p 25 32 1 9, z 33 19, z 62 51, p 59 23 29 29,
   p 25 19 1 9, p 25 18 2 15, q 33 3 56 1, p 25 39 1 9, q 25 6 26 9, q 25 56 11 5,
   q 25 41 26 9, q 25 4 26 9, z 33 58, q 59 43 30 5, p 25 40 31 15, p 25 64 1 9, q 59 46 26 9,
   q 25 31 58 9, p 25 50 1 9, p 25 24 1 9, p 25 9 1 9, q 59 25 26 9, q 59 0 26 9, p 25 37 1 9,
   q 59 14 26 9, p 25 53 1 9, q 59 35 26 9, q 59 11 26 9, z 33 61]
private def r11 : List PartnerEntry :=
  [z 21 45, z 21 59, z 21 28, q 15 36 1 7, z 21 61, q 0 38 1 7, q 7 0 3 9, z 21 2, z 21 3,
   z 21 10, q 7 57 1 7, z 21 16, q 21 62 1 7, q 21 55 1 7, z 21 12, z 21 22, z 21 5, z 21 57,
   z 15 59, q 15 49 1 7, q 15 65 1 7, q 7 56 1 7, z 21 26, z 21 13, z 21 21, q 21 60 11 2,
   q 7 15 1 7, z 21 20, q 7 7 1 7, q 21 30 1 7, z 21 58, z 21 63, q 7 60 1 7, z 7 2,
   p 21 8 55 20, z 21 15, z 21 54, z 21 32, z 21 47, z 29 45, q 15 23 36 13, z 21 19,
   q 21 18 1 2, q 21 34 17 14, z 21 39, q 15 38 1 7, q 21 56 19 2, q 21 41 1 7, q 21 4 1 7,
   z 21 29, q 57 55 1 7, q 7 39 3 9, z 21 64, q 15 46 1 7, q 21 31 1 5, z 21 50, z 21 24,
   z 21 9, q 15 25 1 7, q 15 0 1 7, z 21 37, q 15 14 1 7, z 21 53, q 15 35 1 7, q 15 11 1 7,
   z 21 48]
private def r12 : List PartnerEntry :=
  [p 14 45 1 2, z 63 18, z 0 7, z 0 8, p 0 48 1 6, z 0 16, p 0 45 1 6, p 14 2 1 2, p 14 3 1 2,
   z 0 57, z 0 9, p 14 16 1 2, z 0 14, z 0 23, p 14 12 1 2, z 0 35, z 0 11, p 14 57 1 2,
   p 0 42 1 11, z 0 41, z 0 27, z 0 24, z 0 15, p 14 13 1 2, z 0 56, p 14 60 7 2, z 0 22,
   p 14 20 1 2, z 0 2, z 0 49, p 0 29 1 6, p 0 54 1 9, z 0 37, p 0 28 1 11, p 0 43 17 18,
   p 14 15 1 2, p 14 54 1 2, z 0 60, p 14 47 1 2, z 0 44, p 3 59 1 1, p 0 47 1 6, q 14 18 3 7,
   p 14 34 8 2, p 14 39 1 2, z 0 0, p 14 56 9 2, z 0 38, z 0 65, p 14 29 1 2, z 0 55,
   p 14 40 10 2, p 14 64 1 2, z 0 62, z 0 36, p 0 13 1 6, p 14 24 1 2, z 0 17, z 0 30, z 0 1,
   p 14 37 1 2, z 0 4, p 0 12 1 6, z 0 31, z 0 52, p 14 48 1 2]
private def r13 : List PartnerEntry :=
  [z 60 9, p 2 59 4 15, p 2 28 4 15, z 8 36, p 2 61 4 15, z 8 1, p 8 27 1 9, p 2 2 4 15,
   p 2 3 4 15, p 2 10 4 15, z 8 44, z 8 51, q 2 62 59 31, q 2 55 59 31, q 44 53 1 13,
   p 2 22 4 15, p 2 5 4 15, p 2 57 4 15, p 8 59 1 0, z 8 49, z 8 65, z 8 17, p 2 26 4 15,
   q 44 50 1 13, p 2 21 4 15, q 2 60 93 44, z 8 52, p 2 20 4 15, q 2 33 5 27, q 2 30 59 31,
   p 2 58 4 15, p 2 63 4 15, z 8 7, p 8 42 1 0, q 2 8 60 49, p 2 15 4 15, p 2 54 4 15,
   p 2 32 4 15, q 44 19 1 13, z 8 6, p 8 23 1 2, p 2 19 4 15, q 2 18 5 27, q 44 3 91 44,
   p 2 39 4 15, z 8 38, q 2 56 92 44, q 2 41 59 31, q 2 4 59 31, q 44 58 1 13, p 8 43 2 15,
   q 2 40 6 37, p 2 64 4 15, z 8 46, q 2 31 61 15, p 2 50 4 15, p 2 24 4 15, p 2 9 4 15,
   z 8 25, z 8 0, p 2 37 4 15, z 8 14, p 2 53 4 15, z 8 35, z 8 11, q 44 61 1 13]
private def r14 : List PartnerEntry :=
  [z 63 59, z 63 5, q 12 7 1 12, q 12 8 1 12, z 0 65, q 0 11 1 12, z 0 0, z 63 32,
   p 0 43 56 26, q 0 17 1 12, q 0 57 1 12, z 63 64, q 12 14 1 12, q 12 23 1 12, z 63 61,
   q 12 35 1 12, q 12 11 1 12, z 63 21, p 12 42 3 9, q 12 41 1 12, q 12 27 1 12, q 0 56 1 12,
   q 0 35 1 12, q 63 40 1 12, q 12 56 1 12, z 63 58, q 0 15 1 12, q 63 6 1 5, q 0 7 1 12,
   q 12 49 1 12, z 0 49, p 0 36 4 14, q 0 60 1 12, p 0 2 3 9, q 12 43 8 35, z 63 63, z 63 3,
   q 12 60 1 12, z 63 45, q 12 44 1 12, q 12 51 10 24, z 0 38, q 63 33 1 12, q 63 50 2 1,
   z 63 10, q 12 0 1 12, z 63 53, q 12 38 1 12, q 12 65 1 12, z 63 19, q 12 55 1 12, z 0 39,
   z 63 26, q 12 62 1 12, q 12 36 1 12, z 0 23, q 12 46 9 37, q 12 17 1 12, q 12 30 1 12,
   q 12 1 1 12, q 12 25 7 37, q 12 4 1 12, z 0 14, q 12 31 1 12, q 12 52 1 12, z 63 20]
private def r15 : List PartnerEntry :=
  [z 57 1, z 0 38, z 29 7, z 29 8, p 29 48 1 7, z 29 16, z 57 44, z 7 60, p 4 11 1 9, z 0 6,
   z 29 9, z 57 52, z 29 14, z 29 23, z 57 4, z 29 35, z 0 0, z 7 56, p 29 42 1 12, z 29 41,
   z 29 27, z 29 24, z 0 11, q 57 51 1 7, z 29 56, z 57 30, z 29 22, z 7 0, z 0 59, z 29 49,
   p 29 29 1 7, p 3 64 1 9, z 29 37, p 29 28 1 12, p 29 43 17 19, z 57 31, z 57 8, z 29 60,
   z 57 0, z 29 44, p 29 51 3 3, p 29 47 1 7, z 7 2, p 7 13 1 2, z 7 57, z 0 65, z 57 62,
   z 29 38, z 29 65, z 57 41, z 29 55, p 11 11 1 7, z 7 15, z 29 62, z 29 36, p 29 13 1 7,
   p 29 46 19 31, z 29 17, z 29 30, z 11 18, p 29 25 11 31, z 29 4, p 29 12 1 7, z 29 31,
   z 29 52, z 57 27]
private def r16 : List PartnerEntry :=
  [z 54 45, z 28 47, z 54 28, q 9 8 1 6, z 54 61, q 9 16 1 6, p 5 38 2 12, z 54 2, z 54 3,
   z 54 10, q 9 9 1 6, z 54 16, q 9 14 1 6, q 9 23 1 6, z 54 12, z 54 22, z 19 38, z 54 57,
   p 9 42 25 17, q 9 41 1 6, q 9 27 1 6, q 9 24 1 6, z 28 16, z 54 13, z 54 21, q 54 60 11 4,
   q 9 22 1 6, z 54 20, q 9 2 1 6, q 9 49 1 6, z 54 58, z 54 63, q 9 37 1 6, p 9 28 25 17,
   p 54 8 55 20, z 54 15, z 54 54, z 54 32, z 54 47, q 9 44 1 6, q 9 51 16 12, z 54 19,
   q 54 18 1 6, q 54 34 17 17, z 46 11, z 28 48, q 54 56 19 4, q 9 38 1 6, q 9 65 1 6,
   z 54 29, q 9 55 1 6, q 54 40 3 0, z 54 64, q 9 62 1 6, q 9 36 1 6, z 54 50, z 54 24,
   z 54 9, q 9 30 1 6, q 9 1 1 6, z 54 37, q 9 4 1 6, z 54 53, q 9 31 1 6, q 9 52 1 6, z 54 48]
private def r17 : List PartnerEntry :=
  [z 18 45, z 18 59, z 18 28, q 32 8 1 5, z 18 61, q 32 16 1 5, z 39 38, z 18 2, z 18 3,
   z 18 10, q 32 9 1 5, z 18 16, q 18 62 1 5, q 18 55 1 5, z 18 12, z 18 22, z 4 39, z 18 57,
   q 32 42 2 1, q 32 41 1 5, q 32 27 1 5, q 32 24 1 5, z 18 26, z 18 13, z 18 21,
   q 18 60 11 32, q 32 22 1 5, z 18 20, q 18 33 1 13, q 18 30 1 5, z 18 58, z 18 63,
   q 32 37 1 5, q 32 28 2 1, p 18 8 55 19, z 18 15, z 18 54, z 18 32, z 18 47, q 32 44 1 5,
   q 32 51 31 11, z 18 19, q 18 18 1 13, q 18 34 17 11, z 0 5, q 3 39 1 5, q 18 56 19 32,
   q 18 41 1 5, q 18 4 1 5, z 18 29, q 32 55 1 5, q 18 40 3 14, z 18 64, q 32 62 1 5,
   q 18 31 1 4, z 18 50, z 18 24, z 18 9, q 32 30 1 5, q 32 1 1 5, z 18 37, q 32 4 1 5,
   z 18 53, q 32 31 1 5, q 32 52 1 5, z 18 48]
private def r18 : List PartnerEntry :=
  [z 3 59, z 3 5, z 17 7, z 17 8, z 32 65, z 4 39, z 3 39, z 3 32, q 17 34 55 7, z 17 57,
   z 17 9, z 3 64, z 17 14, z 17 23, z 3 61, z 17 35, z 17 11, z 3 21, p 17 42 1 1, z 17 41,
   z 17 27, z 17 24, z 17 15, q 3 40 1 1, z 17 56, z 3 58, z 17 22, q 3 6 1 10, z 17 2,
   z 17 49, z 32 49, p 17 54 1 10, z 17 37, p 17 28 1 1, p 17 43 17 22, z 3 63, z 3 3,
   z 17 60, z 3 45, z 0 5, p 17 51 3 2, z 32 38, q 3 33 1 5, q 3 50 2 2, z 3 10, z 17 0,
   z 3 53, z 17 38, z 17 65, z 3 19, z 17 55, z 3 11, z 3 26, z 17 62, z 17 36, z 32 23,
   p 17 46 19 1, z 17 17, z 17 30, z 17 1, p 17 25 11 1, z 17 4, z 32 14, z 17 31, z 17 52,
   z 3 20]
private def r19 : List PartnerEntry :=
  [z 28 59, z 28 5, q 6 7 1 12, q 6 8 1 12, z 6 48, q 1 39 1 12, z 6 45, z 28 32,
   p 51 43 56 26, q 6 57 1 12, q 6 9 1 12, z 28 64, q 6 14 1 12, q 6 23 1 12, z 28 61,
   q 6 35 1 12, q 6 11 1 12, z 28 21, p 6 42 3 9, q 6 41 1 12, q 6 27 1 12, q 6 24 1 12,
   q 6 15 1 12, q 28 40 1 12, q 6 56 1 12, z 28 58, q 6 22 1 12, q 28 6 1 5, q 6 2 1 12,
   q 6 49 1 12, z 6 29, p 6 54 4 14, q 6 37 1 12, p 6 28 3 9, q 6 43 8 35, z 28 63, z 28 3,
   q 6 60 1 12, z 16 16, q 6 44 1 12, q 6 51 10 24, z 6 47, q 28 33 1 12, q 28 50 2 1,
   z 28 10, q 6 0 1 12, z 28 53, q 6 38 1 12, q 6 65 1 12, z 28 19, q 6 55 1 12, z 1 0,
   z 28 26, q 6 62 1 12, q 6 36 1 12, z 6 13, q 6 46 9 37, q 6 17 1 12, q 6 30 1 12,
   q 6 1 1 12, q 6 25 7 37, q 6 4 1 12, z 6 12, q 6 31 1 12, q 6 52 1 12, z 28 20]
private def r20 : List PartnerEntry :=
  [p 46 59 14 11, p 46 5 14 11, z 27 7, z 27 8, p 27 48 1 3, z 27 16, p 27 45 1 3,
   p 46 32 14 11, q 27 34 55 6, z 27 57, z 27 9, p 46 64 14 11, z 27 14, z 27 23,
   p 46 61 14 11, z 27 35, z 27 11, p 46 21 14 11, p 27 42 1 8, z 27 41, z 27 27, z 27 24,
   z 27 15, q 46 40 15 27, z 27 56, p 46 58 14 11, z 27 22, q 46 6 16 12, z 27 2, z 27 49,
   p 27 29 1 3, p 27 54 1 9, z 27 37, p 27 28 1 8, p 27 43 17 16, p 46 63 14 11, p 46 3 14 11,
   z 27 60, q 61 6 2 4, z 27 44, p 27 51 3 0, p 27 47 1 3, q 46 33 1 6, p 46 50 18 28,
   p 46 10 14 11, z 27 0, p 46 53 14 11, z 27 38, z 27 65, p 46 19 14 11, z 27 55,
   p 61 16 1 3, p 46 26 14 11, z 27 62, z 27 36, p 27 13 1 3, p 27 46 19 29, z 27 17, z 27 30,
   z 27 1, p 27 25 11 29, z 27 4, p 27 12 1 3, z 27 31, z 27 52, p 46 20 14 11]
private def r21 : List PartnerEntry :=
  [z 56 45, z 36 18, z 11 7, z 11 8, z 56 61, z 11 16, p 11 45 1 7, z 56 2, z 56 3, z 11 57,
   z 11 9, z 56 16, z 11 14, z 11 23, z 56 12, z 11 35, z 11 11, z 56 57, p 11 42 1 12,
   z 11 41, z 11 27, z 11 24, z 11 15, z 56 13, z 11 56, q 56 60 11 4, z 11 22, z 56 20,
   z 11 2, z 11 49, z 56 58, z 56 63, z 11 37, p 11 28 1 12, p 56 8 55 20, z 56 15, z 56 54,
   z 11 60, z 56 47, z 11 44, z 7 39, z 56 19, q 56 18 1 6, q 56 34 17 17, z 56 39, z 11 0,
   q 56 56 19 4, z 11 38, z 11 65, z 56 29, z 11 55, q 56 40 3 0, z 56 64, z 11 62, z 11 36,
   z 56 50, z 56 24, z 11 17, z 11 30, z 11 1, z 56 37, z 11 4, z 56 53, z 11 31, z 11 52,
   z 56 48]
private def r22 : List PartnerEntry :=
  [z 8 6, p 48 59 4 15, q 8 33 3 5, p 61 8 33 10, p 48 61 4 15, p 61 16 33 10, z 60 24,
   p 8 28 1 0, p 48 3 4 15, p 48 10 4 15, p 61 9 33 10, z 60 31, q 8 53 26 14, q 8 50 26 14,
   z 8 62, p 8 26 1 0, p 48 5 4 15, p 8 9 1 0, p 61 42 32 24, p 61 41 33 10, p 61 27 33 10,
   p 61 24 33 10, p 48 26 4 15, z 8 55, p 48 21 4 15, q 8 37 12 6, p 61 22 33 10,
   p 48 20 4 15, p 61 2 33 10, q 8 58 26 14, p 48 58 4 15, p 48 63 4 15, p 61 37 33 10,
   p 61 28 32 24, p 8 3 57 0, p 8 22 1 0, q 8 31 4 10, p 48 32 4 15, z 8 41, z 8 51,
   q 61 51 34 21, p 48 19 4 15, q 48 18 35 15, q 8 8 56 6, p 48 39 4 15, p 61 0 33 10,
   q 8 24 11 10, q 8 19 26 14, q 8 61 26 14, z 8 30, p 61 55 33 10, p 46 39 109 22,
   p 48 64 4 15, p 61 62 33 10, q 8 63 58 14, p 48 50 4 15, p 8 21 1 0, p 8 10 1 0,
   p 61 30 33 10, z 60 37, p 8 32 1 0, p 61 4 33 10, p 48 53 4 15, p 61 31 33 10,
   p 61 52 33 10, z 8 4]
private def r23 : List PartnerEntry :=
  [z 1 45, z 1 59, z 1 28, q 43 8 1 4, z 1 61, q 43 16 1 4, p 40 38 26 10, z 1 2, z 1 3,
   z 1 10, q 43 9 1 4, z 1 16, q 1 62 1 4, q 1 55 1 4, z 1 12, z 1 22, z 1 5, z 1 57,
   q 43 42 2 0, q 43 41 1 4, q 43 27 1 4, q 43 24 1 4, z 1 26, z 1 13, z 1 21, q 1 60 11 0,
   q 43 22 1 4, z 1 20, q 1 33 1 0, q 1 30 1 4, z 1 58, z 1 63, q 43 37 1 4, q 43 28 2 0,
   p 1 8 55 19, z 1 15, z 1 54, z 1 32, z 1 47, q 43 44 1 4, q 43 51 31 10, z 1 19,
   q 1 18 1 0, q 1 34 17 12, z 1 39, q 1 6 1 4, q 1 56 19 0, q 1 41 1 4, q 1 4 1 4, z 1 29,
   q 43 55 1 4, q 1 40 3 14, z 1 64, q 43 62 1 4, q 1 31 1 4, z 1 50, z 1 24, z 1 9,
   q 43 30 1 4, q 43 1 1 4, z 1 37, q 43 4 1 4, z 1 53, q 43 31 1 4, q 43 52 1 4, z 1 48]
private def r24 : List PartnerEntry :=
  [z 40 4, z 0 18, z 2 1, z 1 36, p 60 61 1 1, z 1 1, p 1 27 1 5, p 60 2 1 1, p 60 3 1 1,
   p 60 10 1 1, z 1 44, z 1 51, z 9 0, z 5 5, p 60 12 1 1, z 38 31, z 38 52, p 60 57 1 1,
   p 1 59 1 10, z 1 49, z 1 65, z 1 17, p 60 26 1 1, p 60 13 1 1, p 60 21 1 1, p 60 60 7 1,
   z 1 52, p 60 20 1 1, q 60 33 3 6, z 38 41, p 60 58 1 1, p 60 63 1 1, z 1 7, p 1 42 1 10,
   p 38 55 33 17, p 60 15 1 1, p 60 54 1 1, p 60 32 1 1, p 60 47 1 1, z 1 6, p 1 23 1 0,
   p 60 19 1 1, q 60 18 3 6, p 60 34 8 1, p 60 39 1 1, z 0 39, p 60 56 9 1, z 29 18, z 29 39,
   p 60 29 1 1, p 1 43 2 15, p 60 40 10 1, p 60 64 1 1, z 1 46, z 38 8, p 60 50 1 1,
   p 22 6 1 1, z 28 56, z 1 25, z 1 0, p 22 59 1 1, z 1 14, p 60 53 1 1, z 1 35, z 1 11,
   p 60 48 1 1]
private def r25 : List PartnerEntry :=
  [z 62 45, z 62 59, z 62 28, q 10 8 1 5, z 62 61, q 10 16 1 5, z 59 38, z 33 28, z 62 3,
   z 62 10, q 10 9 1 5, z 33 5, q 10 14 1 5, q 10 23 1 5, z 62 12, z 33 26, z 62 5, z 33 9,
   q 10 42 2 1, q 10 41 1 5, q 10 27 1 5, q 10 24 1 5, z 62 26, z 62 13, z 62 21,
   q 33 37 11 32, q 10 22 1 5, z 62 20, q 10 2 1 5, q 10 49 1 5, z 62 58, z 62 63,
   q 10 37 1 5, q 10 28 2 1, p 33 3 55 19, z 33 22, z 62 54, z 62 32, z 62 47, q 10 44 1 5,
   q 10 51 31 11, z 62 19, q 62 18 1 13, q 62 34 17 11, z 0 38, q 10 0 1 5, q 33 24 19 32,
   q 10 38 1 5, q 10 65 1 5, z 62 29, q 10 55 1 5, q 62 40 3 14, z 62 64, q 10 62 1 5,
   q 10 36 1 5, z 62 50, z 33 21, z 33 10, q 10 30 1 5, q 10 1 1 5, z 33 32, q 10 4 1 5,
   z 62 53, q 10 31 1 5, q 10 52 1 5, z 62 48]
private def r26 : List PartnerEntry :=
  [z 51 59, z 51 5, q 49 7 1 13, q 49 8 1 13, z 1 65, q 1 11 1 13, z 1 0, z 51 32,
   p 1 43 56 26, q 1 17 1 13, q 1 57 1 13, z 51 64, q 49 14 1 13, q 49 23 1 13, z 51 61,
   q 49 35 1 13, q 49 11 1 13, z 51 21, p 49 42 3 10, q 49 41 1 13, q 49 27 1 13, q 1 56 1 13,
   q 1 35 1 13, q 51 40 1 12, q 49 56 1 13, z 51 58, q 1 15 1 13, q 51 6 1 5, q 1 7 1 13,
   q 49 49 1 13, z 1 49, p 1 36 4 15, q 1 60 1 13, p 1 2 3 10, q 49 43 8 36, z 51 63, z 51 3,
   q 49 60 1 13, z 51 45, q 49 44 1 13, q 23 39 2 11, z 0 39, q 51 33 1 13, q 51 50 2 1,
   z 51 10, q 49 0 1 13, z 51 53, q 49 38 1 13, q 49 65 1 13, z 51 19, q 49 55 1 13, z 1 39,
   z 51 26, q 49 62 1 13, q 49 36 1 13, z 1 23, q 49 46 9 38, q 49 17 1 13, q 49 30 1 13,
   q 49 1 1 13, q 49 25 7 38, q 49 4 1 13, z 1 14, q 49 31 1 13, q 49 52 1 13, z 51 20]
private def r27 : List PartnerEntry :=
  [z 20 45, z 20 59, z 20 28, q 54 8 1 6, z 20 61, q 16 11 1 6, p 16 0 2 7, z 20 2, z 20 3,
   z 20 10, q 16 57 1 6, z 20 16, q 20 62 1 11, q 20 55 1 11, z 20 12, z 20 22, z 20 5,
   z 20 57, p 54 42 36 12, q 54 41 1 6, q 54 27 1 6, q 16 56 1 6, z 20 26, z 20 13, z 20 21,
   q 20 60 11 4, q 16 15 1 6, z 20 20, q 16 7 1 6, q 20 30 1 11, z 20 58, z 20 63,
   q 16 60 1 6, p 16 2 36 12, p 20 8 55 20, z 20 15, z 20 54, z 20 32, z 20 47, q 54 44 1 6,
   z 37 45, z 20 19, q 20 18 1 6, q 20 34 17 17, z 20 39, q 20 6 1 11, q 20 56 19 4,
   q 20 41 1 11, q 20 4 1 11, z 20 29, q 54 55 1 6, q 20 40 3 0, z 20 64, q 54 62 1 6,
   q 20 31 1 5, z 20 50, z 20 24, z 20 9, q 54 30 1 6, q 54 1 1 6, z 20 37, q 54 4 1 6,
   z 20 53, q 54 31 1 6, q 54 52 1 6, z 20 48]
private def r28 : List PartnerEntry :=
  [z 1 65, z 38 59, z 1 59, z 19 36, z 38 61, z 19 1, p 19 27 1 9, z 38 2, z 38 3, z 38 10,
   z 19 44, z 1 0, z 46 0, z 20 5, z 38 12, z 1 11, z 16 22, z 38 57, z 6 1, z 19 49, z 19 65,
   z 19 17, z 38 26, z 38 13, z 38 21, q 38 60 11 1, z 19 52, z 38 20, q 38 33 1 1,
   q 38 30 1 6, z 38 58, z 38 63, z 19 7, p 19 42 1 2, p 24 54 55 19, z 38 15, z 38 54,
   z 38 32, z 38 47, z 6 45, p 19 23 1 2, z 38 19, q 38 18 1 1, q 38 34 17 13, z 38 39,
   z 16 16, q 38 56 19 1, z 16 1, z 16 45, z 38 29, p 19 43 2 15, q 38 40 3 14, z 38 64,
   z 19 46, q 24 15 1 4, z 38 50, z 24 57, z 1 6, z 19 25, z 19 0, z 2 1, z 19 14, z 38 53,
   z 19 35, z 19 11, z 38 48]
private def r29 : List PartnerEntry :=
  [z 0 65, z 11 18, z 0 59, p 37 54 3 8, z 15 61, p 37 59 3 8, p 37 20 37 12, z 15 2, z 15 3,
   z 15 10, p 37 39 3 8, z 0 0, z 55 0, q 15 55 1 7, z 15 12, z 0 11, z 15 5, z 15 57,
   z 24 47, p 37 29 3 8, p 37 48 3 8, p 5 9 3 8, z 15 26, z 15 13, z 15 21, q 15 60 11 2,
   p 37 64 3 8, z 15 20, q 15 33 1 2, q 15 30 1 7, z 15 58, z 15 63, p 5 28 3 8, q 37 18 36 8,
   p 4 11 1 1, z 15 15, z 15 54, z 15 32, z 15 47, z 24 48, p 37 13 73 8, z 15 19,
   q 15 18 1 2, q 15 34 17 14, z 15 39, z 11 39, q 15 56 19 2, z 30 1, z 30 45, z 15 29,
   q 5 8 68 40, q 15 40 3 13, z 15 64, q 5 24 70 40, z 3 64, z 15 50, z 15 24, z 0 6,
   q 5 37 72 40, q 9 39 1 11, z 15 37, p 37 12 3 8, z 15 53, p 5 22 3 8, q 38 51 1 11, z 15 48]
private def r30 : List PartnerEntry :=
  [z 41 45, z 29 47, z 36 7, z 36 8, z 41 61, z 36 16, p 36 45 1 7, z 41 2, z 41 3, z 36 57,
   z 36 9, z 41 16, z 36 14, z 36 23, z 41 12, z 36 35, z 11 39, z 41 57, p 36 42 1 12,
   z 36 41, z 36 27, z 36 24, z 15 5, z 41 13, z 36 56, q 41 60 11 4, z 36 22, z 41 20,
   z 36 2, z 36 49, z 41 58, z 41 63, z 36 37, p 36 28 1 12, p 41 8 55 20, z 41 15, z 41 54,
   z 36 60, z 41 47, z 36 44, p 36 51 3 3, z 41 19, q 41 18 1 6, q 41 34 17 17, z 41 39,
   z 29 48, q 41 56 19 4, z 36 38, z 36 65, z 41 29, z 36 55, q 41 40 3 0, z 41 64, z 36 62,
   z 36 36, z 41 50, z 41 24, z 36 17, z 36 30, z 36 1, z 41 37, z 36 4, z 41 53, z 36 31,
   z 36 52, z 41 48]
private def r31 : List PartnerEntry :=
  [q 39 45 2 1, q 32 18 1 5, z 4 7, z 4 8, p 4 48 1 6, z 4 16, p 4 45 1 6, q 39 2 2 1,
   q 39 3 2 1, z 4 57, z 4 9, q 39 16 2 1, z 4 14, z 4 23, q 39 12 2 1, z 4 35, z 4 11,
   q 39 57 2 1, p 4 42 1 11, z 4 41, z 4 27, z 4 24, z 4 15, q 39 13 2 1, z 4 56,
   q 39 60 38 7, z 4 22, q 39 20 2 1, z 4 2, z 4 49, p 4 29 1 6, p 4 54 1 9, z 4 37,
   p 4 28 1 11, p 4 43 17 18, q 39 15 2 1, q 39 54 2 1, z 4 60, q 39 47 2 1, z 4 44,
   p 4 51 3 1, p 4 47 1 6, q 39 18 39 7, q 39 34 40 19, q 39 39 2 1, z 4 0, q 39 56 41 7,
   z 4 38, z 4 65, q 39 29 2 1, z 4 55, p 39 40 108 18, q 39 64 2 1, z 4 62, z 4 36,
   p 4 13 1 6, q 39 24 2 1, z 4 17, z 4 30, z 4 1, q 39 37 2 1, z 4 4, p 4 12 1 6, z 4 31,
   z 4 52, q 39 48 2 1]
private def r32 : List PartnerEntry :=
  [z 3 39, p 17 59 1 9, p 17 28 1 9, q 39 36 26 9, p 17 61 1 9, q 39 1 26 9, p 39 27 27 15,
   p 17 2 1 9, p 17 3 1 9, p 17 10 1 9, q 39 44 26 9, p 4 39 1 9, q 17 62 26 9, q 17 55 26 9,
   z 18 62, p 17 22 1 9, p 17 5 1 9, p 17 57 1 9, p 31 1 1 9, q 39 49 26 9, q 39 65 26 9,
   q 39 17 26 9, p 17 26 1 9, z 18 55, p 17 21 1 9, q 17 60 12 1, q 39 52 26 9, p 17 20 1 9,
   p 17 33 2 15, q 17 30 26 9, p 17 58 1 9, p 17 63 1 9, q 39 7 26 9, p 39 42 28 21,
   p 17 8 57 33, p 17 15 1 9, p 17 54 1 9, p 17 32 1 9, z 18 41, z 3 11, p 39 23 29 29,
   p 17 19 1 9, p 17 18 2 15, q 18 8 56 1, p 17 39 1 9, q 17 6 26 9, q 17 56 11 5,
   q 17 41 26 9, q 17 4 26 9, z 18 30, q 39 43 30 5, p 17 40 31 15, p 17 64 1 9, q 39 46 26 9,
   q 17 31 58 9, p 17 50 1 9, p 17 24 1 9, p 17 9 1 9, q 39 25 26 9, q 39 0 26 9, p 17 37 1 9,
   q 39 14 26 9, p 17 53 1 9, q 39 35 26 9, q 39 11 26 9, z 18 4]
private def r33 : List PartnerEntry :=
  [p 42 45 1 2, z 7 18, z 62 7, z 62 8, p 25 65 1 6, z 25 11, p 25 0 1 6, p 42 2 1 2,
   p 42 3 1 2, z 25 17, z 25 57, p 42 16 1 2, z 42 62, z 42 55, p 42 12 1 2, z 62 35, z 62 11,
   p 42 57 1 2, p 62 42 1 11, z 10 38, z 62 27, z 25 56, z 25 35, p 42 13 1 2, z 62 56,
   p 42 60 7 2, z 25 15, p 42 20 1 2, z 25 7, z 42 30, p 25 49 1 6, p 25 36 1 9, z 25 60,
   p 25 2 1 11, p 62 43 17 18, p 42 15 1 2, p 42 54 1 2, z 62 60, p 42 47 1 2, z 62 44,
   p 45 0 1 9, p 25 38 1 6, q 42 18 3 7, p 42 34 8 2, p 42 39 1 2, z 7 39, p 42 56 9 2,
   z 42 41, z 42 4, p 42 29 1 2, z 10 23, p 25 39 1 6, p 42 64 1 2, z 10 14, z 62 36,
   p 25 23 1 6, p 42 24 1 2, z 62 17, z 10 49, z 62 1, p 42 37 1 2, z 10 65, p 25 14 1 6,
   z 62 31, z 62 52, p 42 48 1 2]
private def r34 : List PartnerEntry :=
  [p 55 59 42 3, p 55 5 42 3, z 47 7, z 47 8, p 47 48 1 3, z 47 16, p 47 45 1 3, p 55 32 42 3,
   q 47 34 55 6, z 47 57, z 47 9, p 55 64 42 3, z 47 14, z 47 23, p 55 61 42 3, z 47 35,
   z 47 11, p 55 21 42 3, p 47 42 1 8, z 47 41, z 47 27, z 47 24, z 47 15, p 55 40 43 3,
   z 47 56, p 55 58 42 3, z 47 22, p 55 6 44 3, z 47 2, z 47 49, p 47 29 1 3, p 47 54 1 9,
   z 47 37, p 47 28 1 8, p 47 43 17 16, p 55 63 42 3, p 55 3 42 3, z 47 60, q 53 6 2 4,
   z 47 44, p 47 51 3 0, p 47 47 1 3, p 55 33 4 3, p 55 50 45 3, p 55 10 42 3, z 47 0,
   p 55 53 42 3, z 47 38, z 47 65, p 55 19 42 3, z 47 55, p 53 16 1 3, p 55 26 42 3, z 47 62,
   z 47 36, p 47 13 1 3, p 47 46 19 29, z 47 17, z 47 30, z 47 1, p 47 25 11 29, z 47 4,
   p 47 12 1 3, z 47 31, z 47 52, p 55 20 42 3]
private def r35 : List PartnerEntry :=
  [z 45 59, z 45 5, q 3 7 1 13, q 3 8 1 13, z 3 48, q 3 16 1 13, z 3 45, z 45 32,
   p 11 11 56 18, q 3 57 1 13, q 3 9 1 13, z 45 64, q 3 14 1 13, q 3 23 1 13, z 45 61,
   q 3 35 1 13, q 3 11 1 13, z 45 21, p 3 42 3 10, q 3 41 1 13, q 3 27 1 13, q 3 24 1 13,
   q 3 15 1 13, q 45 40 1 12, q 3 56 1 13, z 45 58, q 3 22 1 13, q 45 6 1 5, q 3 2 1 13,
   q 3 49 1 13, z 3 29, p 3 54 4 15, q 3 37 1 13, p 3 28 3 10, q 3 43 8 36, z 45 63, z 45 3,
   q 3 60 1 13, z 45 45, q 3 44 1 13, q 3 51 10 25, z 3 47, q 45 33 1 13, q 45 50 2 1,
   z 45 10, q 3 0 1 13, z 45 53, q 3 38 1 13, q 3 65 1 13, z 45 19, q 3 55 1 13, z 45 11,
   z 45 26, q 3 62 1 13, q 3 36 1 13, z 3 13, q 3 46 9 38, q 3 17 1 13, q 3 30 1 13,
   q 3 1 1 13, q 3 25 7 38, q 3 4 1 13, z 3 12, q 3 31 1 13, q 3 52 1 13, z 45 20]
private def r36 : List PartnerEntry :=
  [z 29 48, z 30 59, z 30 28, q 56 36 1 11, z 30 61, q 56 1 1 11, q 56 27 3 13, z 30 2,
   z 30 3, z 30 10, q 56 44 1 11, z 11 39, q 30 62 1 7, q 30 55 1 7, z 30 12, z 15 5, z 30 5,
   z 30 57, z 21 1, q 56 49 1 11, q 56 65 1 11, q 56 17 1 11, z 30 26, z 30 13, z 30 21,
   q 30 60 11 2, q 56 52 1 11, z 30 20, q 30 33 1 2, q 30 30 1 7, z 30 58, z 30 63,
   q 56 7 1 11, z 56 42, p 30 8 55 20, z 30 15, z 30 54, z 30 32, z 30 47, z 11 0,
   q 56 23 36 17, z 30 19, q 30 18 1 2, q 30 34 17 14, z 30 39, q 30 6 1 7, q 30 56 19 2,
   q 30 41 1 7, q 30 4 1 7, z 30 29, q 56 43 46 23, q 30 40 3 13, z 30 64, q 56 46 1 11,
   q 30 31 1 5, z 30 50, z 30 24, z 30 9, q 56 25 1 11, q 56 0 1 11, z 30 37, q 56 14 1 11,
   z 30 53, q 56 35 1 11, q 56 11 1 11, z 30 48]
private def r37 : List PartnerEntry :=
  [z 5 45, z 5 59, z 5 28, q 63 43 86 29, z 5 61, q 52 11 1 6, p 38 38 2 7, z 5 2, z 5 3,
   z 5 10, q 52 57 1 6, z 5 16, q 5 62 1 11, q 5 55 1 11, z 5 12, z 5 22, z 5 5, z 5 57,
   p 29 33 36 12, q 52 47 3 8, q 29 6 37 8, q 52 56 1 6, z 5 26, z 5 13, z 5 21, q 5 60 11 4,
   q 52 15 1 6, z 5 20, q 5 33 1 6, q 5 30 1 11, z 5 58, z 5 63, q 52 60 1 6, p 52 2 36 12,
   p 5 8 55 20, z 5 15, z 5 54, z 5 32, z 5 47, q 29 10 3 8, z 0 0, z 5 19, q 5 18 1 6,
   q 5 34 17 17, z 5 39, z 27 40, q 5 56 19 4, q 5 41 1 11, q 5 4 1 11, z 5 29, q 52 13 3 8,
   q 5 40 3 0, z 5 64, q 52 12 3 8, q 5 31 1 5, z 5 50, z 5 24, z 5 9, q 52 29 3 8,
   q 29 5 3 8, z 5 37, q 52 48 3 8, z 5 53, q 52 54 87 18, q 29 26 3 8, z 5 48]
private def r38 : List PartnerEntry :=
  [z 24 47, z 0 39, z 28 7, z 28 8, z 9 0, z 16 22, z 9 11, z 52 37, z 24 54, z 1 6, z 28 9,
   z 52 52, z 28 14, z 28 23, z 52 4, z 28 35, z 1 0, z 52 24, p 28 42 1 13, z 28 41, z 28 27,
   z 28 24, z 1 11, q 52 51 1 7, z 24 57, z 52 30, z 28 22, z 24 48, z 1 59, z 28 49,
   p 28 29 1 8, z 24 15, z 28 37, p 28 28 1 13, p 28 43 17 20, z 52 31, z 52 8, z 2 1, z 52 0,
   z 28 44, p 28 51 3 2, z 24 29, z 52 28, p 63 13 1 2, z 52 9, z 1 65, z 52 62, z 28 38,
   z 28 65, z 52 41, z 28 55, p 5 5 1 8, z 24 16, z 28 62, z 28 36, p 20 5 1 8, p 28 46 19 32,
   z 28 17, z 28 30, z 28 1, p 28 25 11 32, z 28 4, p 28 12 1 8, z 28 31, z 28 52, z 52 27]
private def r39 : List PartnerEntry :=
  [p 32 59 26 11, p 32 5 26 11, p 31 7 2 15, p 31 8 2 15, p 4 65 1 9, p 4 11 2 15, p 4 0 1 9,
   p 32 32 26 11, p 4 43 65 29, p 4 17 2 15, p 4 57 2 15, p 32 64 26 11, p 31 14 2 15,
   p 31 23 2 15, p 32 61 26 11, p 31 35 2 15, p 31 11 2 15, p 32 21 26 11, p 31 42 39 11,
   p 31 41 2 15, p 31 27 2 15, p 4 56 2 15, p 4 35 2 15, q 32 40 29 1, p 31 56 2 15,
   p 32 58 26 11, p 4 15 2 15, q 32 6 27 11, p 4 7 2 15, p 31 49 2 15, p 4 49 1 9,
   p 4 36 64 16, p 4 60 2 15, p 4 2 39 11, p 31 43 40 20, p 32 63 26 11, p 32 3 26 11,
   p 31 60 2 15, z 17 6, p 31 44 2 15, q 31 51 108 10, p 4 38 1 9, q 32 33 28 5,
   p 32 50 30 31, p 32 10 26 11, p 31 0 2 15, p 32 53 26 11, p 31 38 2 15, p 31 65 2 15,
   p 32 19 26 11, p 31 55 2 15, p 4 39 1 9, p 32 26 26 11, p 31 62 2 15, p 31 36 2 15,
   p 4 23 1 9, p 31 46 41 34, p 31 17 2 15, p 31 30 2 15, p 31 1 2 15, p 31 25 38 34,
   p 31 4 2 15, p 4 14 1 9, p 31 31 2 15, p 31 52 2 15, p 32 20 26 11]
private def r40 : List PartnerEntry :=
  [z 43 59, z 43 5, q 44 7 1 0, q 44 8 1 0, z 24 0, q 24 15 1 0, z 1 51, z 43 32,
   p 50 43 56 27, q 44 57 1 0, q 2 17 1 0, z 43 64, q 44 14 1 0, q 44 23 1 0, z 43 61,
   q 44 35 1 0, q 44 11 1 0, z 43 21, p 44 42 3 11, q 44 41 1 0, q 44 27 1 0, q 44 24 1 0,
   q 44 15 1 0, q 43 40 1 12, q 44 56 1 0, z 43 58, q 2 35 1 0, q 43 6 1 5, q 44 2 1 0,
   q 44 49 1 0, z 44 29, p 44 54 4 16, q 44 37 1 0, p 2 7 3 11, q 44 43 8 0, z 43 63, z 43 3,
   q 44 60 1 0, z 43 45, q 44 44 1 0, q 2 39 2 12, z 44 47, q 43 33 1 0, q 43 50 2 1, z 43 10,
   q 44 0 1 0, z 43 53, q 44 38 1 0, q 44 65 1 0, z 43 19, q 44 55 1 0, z 2 44, z 43 26,
   q 44 62 1 0, q 44 36 1 0, z 44 13, q 44 46 9 0, q 44 17 1 0, q 44 30 1 0, q 43 18 1 0,
   q 44 25 7 0, q 44 4 1 0, z 44 12, q 44 31 1 0, q 44 52 1 0, z 43 20]
private def r41 : List PartnerEntry :=
  [z 55 39, q 47 59 4 23, z 30 7, z 30 8, p 30 48 1 3, z 11 39, p 29 48 1 3, q 34 28 4 23,
   q 47 3 4 23, z 30 57, z 30 9, p 29 13 1 8, z 30 14, z 30 23, q 47 12 4 23, z 30 35,
   z 30 11, q 34 9 4 23, p 30 42 1 8, z 30 41, z 30 27, z 30 24, z 30 15, q 47 13 4 23,
   z 30 56, q 34 37 85 52, z 15 5, q 47 20 4 23, z 30 2, z 30 49, p 30 29 1 3, p 30 54 1 9,
   z 30 37, p 30 28 1 8, p 30 43 17 16, q 34 22 4 23, q 47 54 4 23, z 30 60, q 47 47 4 23,
   z 30 44, p 30 51 3 0, p 30 47 1 3, q 47 18 47 29, q 34 8 83 50, q 47 39 4 23, z 30 0,
   q 34 24 84 52, z 30 38, z 30 65, q 47 29 4 23, z 30 55, p 11 0 1 3, q 47 64 4 23, z 30 62,
   z 30 36, p 30 13 1 3, q 34 21 4 23, z 30 17, z 30 30, z 29 47, q 34 32 4 23, z 30 4,
   p 30 12 1 3, z 30 31, z 30 52, q 47 48 4 23]
private def r42 : List PartnerEntry :=
  [z 7 59, z 7 5, q 33 7 1 12, q 33 8 1 12, z 33 48, q 33 16 1 12, z 7 39, z 7 32,
   p 62 43 56 26, q 33 57 1 12, q 25 17 1 12, z 7 64, q 33 14 1 12, q 33 23 1 12, z 7 61,
   q 33 35 1 12, q 33 11 1 12, z 7 21, p 33 42 3 9, q 33 41 1 12, q 33 27 1 12, q 33 24 1 12,
   q 33 15 1 12, q 7 40 1 12, q 33 56 1 12, z 7 58, q 25 35 1 12, q 7 6 1 5, q 33 2 1 12,
   q 33 49 1 12, z 33 29, p 33 54 4 14, q 33 37 1 12, p 25 7 3 9, q 33 43 8 35, z 7 63, z 7 3,
   q 33 60 1 12, z 7 45, q 33 44 1 12, q 25 39 2 11, z 33 47, q 7 33 1 12, q 7 50 2 1, z 7 10,
   q 33 0 1 12, z 7 53, q 33 38 1 12, q 33 65 1 12, z 7 19, q 33 55 1 12, z 0 38, z 7 26,
   q 33 62 1 12, q 33 36 1 12, z 33 13, q 33 46 9 37, q 33 17 1 12, q 33 30 1 12, q 7 18 1 12,
   q 33 25 7 37, q 33 4 1 12, z 33 12, q 33 31 1 12, q 33 52 1 12, z 7 20]
private def r43 : List PartnerEntry :=
  [z 1 6, p 23 59 1 10, p 23 28 1 10, z 40 36, p 23 61 1 10, z 40 1, p 40 27 1 9, p 1 28 1 10,
   p 23 3 1 10, p 23 10 1 10, z 40 44, z 2 44, q 1 53 26 10, q 1 50 26 10, z 1 62,
   p 1 26 1 10, p 23 5 1 10, p 1 9 1 10, z 44 1, z 40 49, z 40 65, z 40 17, p 23 26 1 10,
   z 1 55, p 23 21 1 10, q 1 37 12 2, z 40 52, p 23 20 1 10, p 23 33 2 0, q 1 58 26 10,
   p 23 58 1 10, p 23 63 1 10, z 40 7, p 40 42 1 0, p 1 3 57 34, p 1 22 1 10, p 23 54 1 10,
   p 23 32 1 10, z 1 41, z 1 51, p 40 23 1 2, p 23 19 1 10, p 23 18 2 0, q 1 8 56 2,
   p 23 39 1 10, z 40 38, q 1 24 11 6, q 1 19 26 10, q 1 61 26 10, z 1 30, p 40 43 2 15,
   p 23 40 31 16, p 23 64 1 10, z 40 46, q 1 63 58 10, p 23 50 1 10, p 1 21 1 10, p 1 10 1 10,
   z 40 25, z 40 0, p 1 32 1 10, z 40 14, p 23 53 1 10, z 40 35, z 40 11, z 1 4]
private def r44 : List PartnerEntry :=
  [p 40 45 1 0, z 43 18, z 50 7, z 50 8, p 2 65 1 5, z 2 11, p 2 0 1 5, p 40 2 1 0,
   p 40 3 1 0, z 2 17, z 2 57, p 40 16 1 0, z 40 62, z 40 55, p 40 12 1 0, z 50 35, z 24 15,
   p 40 57 1 0, p 50 42 1 10, z 50 41, z 50 27, z 2 56, z 2 35, p 40 13 1 0, z 50 56,
   p 40 60 7 0, z 2 15, p 40 20 1 0, z 2 7, z 40 30, p 2 49 1 5, p 2 36 1 9, z 2 60,
   p 2 2 1 10, p 50 43 17 17, p 40 15 1 0, p 40 54 1 0, z 50 60, p 40 47 1 0, z 50 44,
   p 48 45 1 0, p 2 38 1 5, q 40 18 3 5, p 40 34 8 0, p 40 39 1 0, z 1 51, p 40 56 9 0,
   z 40 41, z 24 0, p 40 29 1 0, z 50 55, p 2 39 1 5, p 40 64 1 0, z 50 62, z 50 36,
   p 2 23 1 5, p 40 24 1 0, z 50 17, z 50 30, z 50 1, p 40 37 1 0, z 50 4, p 2 14 1 5,
   z 50 31, z 50 52, p 40 48 1 0]
private def r45 : List PartnerEntry :=
  [z 58 45, z 58 59, z 58 28, z 35 36, z 58 61, z 35 1, p 35 27 1 9, z 58 2, z 58 3, z 58 10,
   z 35 44, z 35 51, q 58 62 1 8, q 58 55 1 8, z 58 12, z 58 22, z 58 5, z 58 57, z 3 1,
   z 35 49, z 35 65, z 35 17, z 58 26, z 58 13, z 58 21, q 58 60 11 3, z 35 52, z 58 20,
   q 58 33 1 3, q 58 30 1 8, z 58 58, z 58 63, z 35 7, p 35 42 1 1, p 58 8 55 20, z 58 15,
   z 58 54, z 58 32, z 58 47, z 3 45, p 35 23 1 2, z 58 19, q 58 18 1 3, q 58 34 17 15,
   z 58 39, z 35 38, q 58 56 19 3, q 58 41 1 8, q 58 4 1 8, z 58 29, p 35 43 2 15,
   q 58 40 3 15, z 58 64, z 35 46, q 58 31 1 5, z 58 50, z 58 24, z 58 9, z 35 25, z 35 0,
   z 58 37, z 35 14, z 58 53, z 35 35, z 35 11, z 58 48]
private def r46 : List PartnerEntry :=
  [z 28 12, p 61 59 1 8, p 61 28 1 8, q 20 36 14 13, p 61 61 1 8, q 20 1 14 13, p 20 27 16 14,
   p 61 2 1 8, p 61 3 1 8, p 61 10 1 8, q 20 44 14 13, z 16 44, q 61 62 76 14, q 61 55 76 14,
   p 61 12 1 8, p 61 22 1 8, p 61 5 1 8, p 61 57 1 8, p 20 59 1 8, q 20 49 14 13,
   q 20 65 14 13, q 20 17 14 13, p 61 26 1 8, p 61 13 1 8, p 61 21 1 8, q 61 60 104 9,
   q 20 52 14 13, p 61 20 1 8, q 61 33 25 9, q 61 30 76 14, p 61 58 1 8, p 61 63 1 8,
   q 20 7 14 13, p 20 42 1 8, p 61 8 77 7, p 61 15 1 8, p 61 54 1 8, p 61 32 1 8, p 61 47 1 8,
   z 54 0, p 20 23 15 3, p 61 19 1 8, q 61 18 25 9, q 61 34 107 21, p 61 39 1 8,
   q 20 38 14 13, q 61 56 106 9, q 61 41 76 14, q 61 4 76 14, p 61 29 1 8, q 20 43 18 8,
   p 61 40 16 14, p 61 64 1 8, q 20 46 14 13, q 61 31 78 12, p 61 50 1 8, p 61 24 1 8,
   p 61 9 1 8, q 20 25 14 13, q 20 0 14 13, p 61 37 1 8, q 20 14 14 13, p 61 53 1 8,
   q 20 35 14 13, q 20 11 14 13, p 61 48 1 8]
private def r47 : List PartnerEntry :=
  [z 34 45, z 34 59, z 34 28, p 41 8 4 3, z 34 61, p 30 11 4 3, p 30 0 64 3, z 34 2, z 34 3,
   z 34 10, p 30 57 4 3, z 34 16, q 34 62 1 11, q 34 55 1 11, z 34 12, z 34 22, z 34 5,
   z 34 57, p 41 42 47 3, p 41 41 4 3, p 41 27 4 3, p 30 56 4 3, z 34 26, z 34 13, z 34 21,
   q 34 60 11 4, p 30 15 4 3, z 34 20, q 34 33 1 6, q 34 30 1 11, z 34 58, z 34 63,
   p 30 60 4 3, p 30 2 47 3, p 34 8 55 20, z 34 15, z 34 54, z 34 32, z 34 47, p 41 44 4 3,
   p 11 0 1 3, z 34 19, q 34 18 1 6, q 34 34 17 17, z 34 39, q 34 6 1 11, q 34 56 19 4,
   q 34 41 1 11, q 34 4 1 11, z 34 29, p 41 55 4 3, q 34 40 3 0, z 34 64, p 41 62 4 3,
   q 34 31 1 5, z 34 50, z 34 24, z 34 9, p 41 30 4 3, p 41 1 4 3, z 34 37, p 41 4 4 3,
   z 34 53, p 41 31 4 3, p 41 52 4 3, z 34 48]
private def r48 : List PartnerEntry :=
  [p 8 45 20 1, q 13 18 4 11, q 22 7 4 11, q 22 8 4 11, p 8 61 20 1, q 22 16 4 11,
   p 61 0 82 10, p 8 2 20 1, p 8 3 20 1, q 22 57 4 11, q 22 9 4 11, p 8 16 20 1, q 8 62 4 11,
   q 8 55 4 11, p 8 12 20 1, q 22 35 4 11, z 24 54, p 8 57 20 1, p 22 42 35 23, q 22 41 4 11,
   q 22 27 4 11, q 22 24 4 11, q 22 15 4 11, p 8 13 20 1, q 22 56 4 11, p 8 60 24 1,
   q 22 22 4 11, p 8 20 20 1, q 22 2 4 11, q 8 30 4 11, p 8 58 20 1, p 8 63 20 1,
   q 22 37 4 11, p 22 28 35 23, p 22 43 75 1, p 8 15 20 1, p 8 54 20 1, q 22 60 4 11,
   p 8 47 20 1, q 22 44 4 11, p 46 39 109 3, p 8 19 20 1, q 8 18 21 17, p 8 34 22 1,
   p 8 39 20 1, q 44 40 1 0, p 8 56 23 1, q 8 41 4 11, q 8 4 4 11, p 8 29 20 1, q 22 55 4 11,
   p 61 39 82 10, p 8 64 20 1, q 22 62 4 11, q 22 36 4 11, p 8 50 20 1, p 8 24 20 1,
   q 22 17 4 11, q 22 30 4 11, q 22 1 4 11, p 8 37 20 1, q 22 4 4 11, p 8 53 20 1,
   q 22 31 4 11, q 22 52 4 11, p 8 48 20 1]
private def r49 : List PartnerEntry :=
  [p 26 45 1 1, z 51 18, z 1 7, z 1 8, p 1 48 1 5, z 1 16, p 1 45 1 5, p 26 2 1 1, p 26 3 1 1,
   z 1 57, z 1 9, p 26 16 1 1, z 1 14, z 1 23, p 26 12 1 1, z 1 35, z 1 11, p 26 57 1 1,
   p 1 42 1 10, z 1 41, z 1 27, z 1 24, z 1 15, p 26 13 1 1, z 1 56, p 26 60 7 1, z 1 22,
   p 26 20 1 1, z 1 2, z 1 49, p 1 29 1 5, p 1 54 1 9, z 1 37, p 1 28 1 10, p 24 50 33 16,
   p 26 15 1 1, p 26 54 1 1, z 1 60, p 26 47 1 1, z 1 44, p 1 51 3 15, p 1 47 1 5,
   q 26 18 3 6, p 26 34 8 1, p 26 39 1 1, z 1 0, p 26 56 9 1, z 0 39, z 1 65, p 26 29 1 1,
   z 1 55, p 23 39 1 5, p 26 64 1 1, z 1 62, z 1 36, p 1 13 1 5, p 26 24 1 1, z 1 17, z 1 30,
   z 1 1, p 26 37 1 1, z 1 4, p 1 12 1 5, z 1 31, z 1 52, p 26 48 1 1]
private def r50 : List PartnerEntry :=
  [z 1 51, z 44 59, z 2 7, z 2 8, z 44 61, z 2 16, z 24 57, z 44 2, z 44 3, z 2 57, z 2 9,
   z 24 15, z 2 14, z 2 23, z 40 62, z 2 35, z 2 11, z 44 57, p 2 42 1 0, z 2 41, z 2 27,
   z 2 24, z 2 15, z 40 55, z 2 56, q 44 60 11 4, z 2 22, z 44 20, z 2 2, z 2 49, z 44 58,
   z 44 63, z 2 37, p 2 28 1 0, p 44 8 55 20, z 44 15, z 44 54, z 2 60, z 40 41, z 2 44,
   p 2 51 3 2, z 44 19, q 44 18 1 4, q 44 34 17 16, z 44 39, z 2 0, q 44 56 19 4, z 2 38,
   z 2 65, z 40 30, z 2 55, p 8 6 1 1, z 44 64, z 2 62, z 2 36, z 44 50, z 44 24, z 2 17,
   z 2 30, z 2 1, z 44 37, z 2 4, z 44 53, z 2 31, z 2 52, z 24 0]
private def r51 : List PartnerEntry :=
  [z 6 45, z 6 59, z 6 28, z 26 36, z 6 61, z 26 1, p 26 27 1 9, z 6 2, z 6 3, z 6 10,
   z 26 44, z 1 39, q 6 62 1 8, q 6 55 1 8, z 6 12, z 6 22, z 6 5, z 6 57, z 49 1, z 26 49,
   z 26 65, z 26 17, z 6 26, z 6 13, z 6 21, q 6 60 11 3, z 26 52, z 6 20, q 6 33 1 3,
   q 6 30 1 8, z 6 58, z 6 63, z 26 7, p 26 42 1 1, p 6 8 55 20, z 6 15, z 6 54, z 6 32,
   z 6 47, z 1 0, p 26 23 1 2, z 6 19, q 6 18 1 3, q 6 34 17 15, z 6 39, z 26 38, q 6 56 19 3,
   q 6 41 1 8, q 6 4 1 8, z 6 29, p 26 43 2 15, q 6 40 3 15, z 6 64, z 26 46, q 6 31 1 5,
   z 6 50, z 6 24, z 6 9, z 26 25, z 26 0, z 6 37, z 26 14, z 6 53, z 26 35, z 26 11, z 6 48]
private def r52 : List PartnerEntry :=
  [z 38 38, z 24 47, z 63 7, z 63 8, z 38 14, z 63 16, p 14 38 1 7, p 37 28 1 8, z 38 36,
   z 38 44, z 63 9, p 37 5 1 8, z 63 14, z 63 23, q 5 53 2 9, z 63 35, z 0 39, p 5 10 1 8,
   p 63 42 1 12, z 63 41, z 63 27, z 63 24, z 24 16, q 5 50 2 9, z 38 17, q 5 32 71 7,
   z 63 22, z 38 65, z 38 42, z 63 49, z 38 25, z 38 35, z 63 37, p 63 28 1 12, p 63 43 17 19,
   p 5 26 1 8, q 5 63 74 11, z 38 7, q 5 19 2 9, z 63 44, p 63 51 3 2, z 38 49, z 28 1,
   q 5 3 67 7, z 9 11, z 24 48, q 5 21 69 11, z 63 38, z 63 65, q 5 58 2 9, z 63 55,
   p 38 23 1 7, z 38 11, z 63 62, z 63 36, p 63 13 1 7, p 37 21 1 8, z 63 17, z 63 30, z 63 1,
   p 37 32 1 8, z 63 4, z 38 46, z 63 31, z 63 52, q 5 61 2 9]
private def r53 : List PartnerEntry :=
  [q 4 45 12 21, p 29 29 4 3, p 55 7 4 3, p 55 8 4 3, q 4 61 12 21, p 55 16 4 3, p 34 38 2 12,
   q 4 2 12 21, q 4 3 12 21, p 55 57 4 3, p 55 9 4 3, q 4 16 12 21, p 55 14 4 3, p 55 23 4 3,
   q 4 12 12 21, p 55 35 4 3, q 34 51 1 11, q 4 57 12 21, p 55 42 48 24, p 55 41 4 3,
   p 55 27 4 3, p 55 24 4 3, p 55 15 4 3, q 4 13 12 21, p 55 56 4 3, q 4 60 99 44,
   p 55 22 4 3, q 4 20 12 21, p 55 2 4 3, p 55 49 4 3, q 4 58 12 21, q 4 63 12 21,
   p 55 37 4 3, p 55 28 48 24, p 55 43 94 3, q 4 15 12 21, q 4 54 12 21, p 55 60 4 3,
   q 4 47 12 21, p 55 44 4 3, p 55 51 44 3, q 4 19 12 21, q 4 18 11 18, q 4 34 96 25,
   q 48 47 56 21, p 29 12 4 3, q 4 56 98 20, p 55 38 4 3, p 55 65 4 3, q 4 29 12 21,
   p 55 55 4 3, p 4 40 13 26, q 4 64 12 21, p 55 62 4 3, p 55 36 4 3, q 4 50 12 21,
   q 4 24 12 21, p 55 17 4 3, p 55 30 4 3, p 55 1 4 3, q 4 37 12 21, p 55 4 4 3, q 4 53 12 21,
   p 55 31 4 3, p 55 52 4 3, q 4 48 12 21]
private def r54 : List PartnerEntry :=
  [z 46 39, p 27 59 1 8, z 16 7, z 16 8, p 16 48 1 3, z 16 16, p 16 45 1 3, p 20 28 1 8,
   p 27 3 1 8, z 16 57, z 16 9, p 20 5 1 8, z 16 14, z 16 23, p 27 12 1 8, z 16 35, z 16 11,
   p 20 9 1 8, p 16 42 1 8, z 16 41, z 16 27, z 16 24, z 16 15, p 27 13 1 8, z 16 56,
   q 20 37 81 8, z 16 22, p 27 20 1 8, z 16 2, z 16 49, p 16 29 1 3, p 16 54 1 9, z 16 37,
   p 16 28 1 8, p 16 43 17 16, p 20 22 1 8, p 27 54 1 8, z 16 60, p 27 47 1 8, z 16 44,
   p 16 51 3 0, p 16 47 1 3, q 27 18 36 8, q 20 8 79 8, p 27 39 1 8, z 16 0, q 20 24 80 8,
   z 16 38, z 16 65, p 27 29 1 8, z 16 55, p 27 40 1 3, p 27 64 1 8, z 16 62, z 16 36,
   p 16 13 1 3, p 20 21 1 8, z 16 17, z 16 30, z 16 1, p 20 32 1 8, z 16 4, p 16 12 1 3,
   z 16 31, z 16 52, p 27 48 1 8]
private def r55 : List PartnerEntry :=
  [z 29 12, q 53 59 4 23, q 53 28 4 23, q 34 36 42 33, q 53 61 4 23, q 34 1 42 33,
   q 34 27 44 35, q 53 2 4 23, q 53 3 4 23, q 53 10 4 23, q 34 44 42 33, z 30 44,
   q 53 62 63 35, q 53 55 63 35, q 53 12 4 23, q 53 22 4 23, q 53 5 4 23, q 53 57 4 23,
   q 34 59 4 23, q 34 49 42 33, q 34 65 42 33, q 34 17 42 33, q 53 26 4 23, q 53 13 4 23,
   q 53 21 4 23, q 4 37 97 48, q 34 52 42 33, q 53 20 4 23, q 53 33 48 14, q 53 30 63 35,
   q 53 58 4 23, q 53 63 4 23, q 34 7 42 33, q 34 42 4 23, q 53 8 62 49, q 53 15 4 23,
   q 53 54 4 23, q 53 32 4 23, q 53 47 4 23, z 41 0, q 34 23 43 39, q 53 19 4 23,
   q 53 18 48 14, q 53 34 94 54, q 53 39 4 23, q 34 38 42 33, q 4 24 95 19, q 53 41 63 35,
   q 53 4 63 35, q 53 29 4 23, q 34 43 45 45, q 53 40 44 35, q 53 64 4 23, q 34 46 42 33,
   q 53 31 66 37, q 53 50 4 23, q 53 24 4 23, q 53 9 4 23, q 34 25 42 33, q 34 0 42 33,
   q 53 37 4 23, q 34 14 42 33, q 53 53 4 23, q 34 35 42 33, q 34 11 42 33, q 53 48 4 23]
private def r56 : List PartnerEntry :=
  [p 36 59 1 3, p 36 5 1 3, z 21 7, z 21 8, p 11 65 1 3, z 11 11, p 11 0 1 3, p 36 32 1 3,
   q 21 34 55 6, z 11 17, z 11 57, p 36 64 1 3, z 21 14, z 21 23, p 36 61 1 3, z 21 35,
   z 21 11, p 36 21 1 3, p 21 42 1 8, z 21 41, z 21 27, z 11 56, z 11 35, p 36 40 36 3,
   z 21 56, p 36 58 1 3, z 11 15, p 36 6 3 3, z 11 7, z 21 49, p 11 49 1 3, p 11 36 1 9,
   z 11 60, p 11 2 1 8, p 21 43 17 16, p 36 63 1 3, p 36 3 1 3, z 21 60, p 36 45 1 3, z 21 44,
   p 21 51 3 0, p 11 38 1 3, z 36 33, p 36 50 46 3, p 36 10 1 3, z 21 0, p 36 53 1 3, z 21 38,
   z 21 65, p 36 19 1 3, z 21 55, p 11 39 1 3, p 36 26 1 3, z 21 62, z 21 36, p 11 23 1 3,
   p 21 46 19 29, z 21 17, z 21 30, z 21 1, p 21 25 11 29, z 21 4, p 11 14 1 3, z 21 31,
   z 21 52, p 36 20 1 3]
private def r57 : List PartnerEntry :=
  [z 15 38, z 15 0, z 7 7, z 7 8, z 15 14, z 7 16, p 7 45 1 7, p 11 2 1 7, z 15 36, z 7 57,
   z 7 9, p 11 16 1 7, z 7 14, z 7 23, p 11 12 1 7, z 7 35, z 0 38, p 11 57 1 7, p 7 42 1 12,
   z 7 41, z 7 27, z 7 24, z 7 15, p 11 13 1 7, z 7 56, q 11 60 71 6, z 7 22, z 15 65, z 7 2,
   z 7 49, z 15 25, z 15 35, z 7 37, p 7 28 1 12, p 7 43 17 19, p 11 15 1 7, p 11 54 1 7,
   z 7 60, p 11 47 1 7, z 7 44, p 7 51 3 2, z 15 49, z 11 18, q 11 34 11 15, z 15 6, z 7 0,
   q 11 56 69 10, z 7 38, z 7 65, p 11 29 1 7, z 7 55, p 15 23 1 7, z 15 11, z 7 62, z 7 36,
   p 7 13 1 7, p 11 24 1 7, z 7 17, z 7 30, z 7 1, p 11 37 1 7, z 7 4, z 15 46, z 7 31,
   z 7 52, p 11 48 1 7]
private def r58 : List PartnerEntry :=
  [p 59 45 49 6, p 59 59 49 6, z 45 7, z 45 8, p 45 48 1 6, z 45 16, p 35 38 1 6, p 59 2 49 6,
   q 45 34 55 6, z 45 57, z 45 9, p 59 16 49 6, z 45 14, z 45 23, p 59 12 49 6, z 45 35,
   z 35 51, p 59 57 49 6, p 45 42 1 11, z 45 41, z 45 27, z 45 24, z 45 15, p 59 13 49 6,
   z 45 56, q 59 60 50 13, z 45 22, p 59 20 49 6, z 45 2, z 45 49, p 45 29 1 6, p 45 54 1 9,
   z 45 37, p 45 28 1 11, p 45 43 17 18, p 59 15 49 6, p 59 54 49 6, z 45 60, p 59 47 49 6,
   z 45 44, p 45 51 3 1, p 45 47 1 6, q 59 18 51 13, q 59 34 52 25, p 59 39 49 6, z 45 0,
   q 59 56 53 13, z 45 38, z 45 65, p 59 29 49 6, z 45 55, p 59 40 54 24, p 59 64 49 6,
   z 45 62, z 45 36, p 45 13 1 6, p 59 24 49 6, z 45 17, z 45 30, z 45 1, p 59 37 49 6,
   z 45 4, p 45 12 1 6, z 45 31, z 45 52, p 59 48 49 6]
private def r59 : List PartnerEntry :=
  [p 10 59 26 11, p 10 5 26 11, q 58 7 49 22, q 58 8 49 22, p 45 65 88 15, q 35 51 49 22,
   p 10 39 26 11, p 10 32 26 11, p 45 43 90 35, q 45 17 49 22, q 45 57 49 22, p 10 64 26 11,
   q 58 14 49 22, q 58 23 49 22, p 10 61 26 11, q 58 35 49 22, q 58 11 49 22, p 10 21 26 11,
   p 58 42 51 17, q 58 41 49 22, q 58 27 49 22, q 45 56 49 22, q 45 35 49 22, q 10 40 29 1,
   q 58 56 49 22, p 10 58 26 11, q 45 15 49 22, q 10 6 27 11, q 45 7 49 22, q 58 49 49 22,
   p 45 49 88 15, p 45 36 89 22, q 45 60 49 22, p 45 2 51 17, p 58 43 52 26, p 10 63 26 11,
   p 10 3 26 11, q 58 60 49 22, z 25 6, q 58 44 49 22, q 58 51 54 16, p 45 38 88 15,
   q 10 33 28 5, p 10 50 30 31, p 10 10 26 11, q 58 0 49 22, p 10 53 26 11, q 58 38 49 22,
   q 58 65 49 22, p 10 19 26 11, q 58 55 49 22, p 25 16 1 9, p 10 26 26 11, q 58 62 49 22,
   q 58 36 49 22, p 45 23 88 15, p 58 46 53 40, q 58 17 49 22, q 58 30 49 22, q 10 18 28 5,
   p 58 25 50 40, q 58 4 49 22, p 45 14 88 15, q 58 31 49 22, q 58 52 49 22, p 10 20 26 11]
private def r60 : List PartnerEntry :=
  [z 0 59, z 0 5, q 24 7 1 13, q 24 8 1 13, z 24 48, q 24 16 1 13, z 0 39, z 0 32,
   p 20 5 33 10, z 13 0, q 24 9 1 13, z 0 64, q 24 14 1 13, q 24 23 1 13, z 0 61,
   q 24 35 1 13, q 1 51 1 13, z 0 21, p 24 42 3 10, q 24 41 1 13, q 24 27 1 13, q 24 24 1 13,
   q 24 15 1 13, q 0 40 1 12, z 22 6, z 0 58, q 24 22 1 13, q 0 6 1 5, q 2 1 1 13,
   q 24 49 1 13, z 24 29, z 22 11, q 24 37 1 13, p 24 28 3 10, q 24 43 8 36, z 0 63, z 0 3,
   z 22 59, z 0 45, q 24 44 1 13, q 24 51 10 25, z 24 47, q 0 33 1 13, q 0 50 2 1, z 0 10,
   q 24 0 1 13, z 0 53, q 24 38 1 13, q 24 65 1 13, z 0 19, q 24 55 1 13, z 0 11, z 0 26,
   q 24 62 1 13, q 24 36 1 13, z 5 5, q 24 46 9 38, q 24 17 1 13, q 24 30 1 13, q 0 18 1 13,
   q 24 25 7 38, q 24 4 1 13, z 9 0, q 24 31 1 13, q 24 52 1 13, z 0 20]
private def r61 : List PartnerEntry :=
  [q 22 45 33 23, q 28 29 1 6, q 46 7 1 6, q 46 8 1 6, p 46 48 76 12, q 46 16 1 6,
   p 20 38 2 12, q 48 28 19 23, q 22 3 33 23, q 46 57 1 6, q 46 9 1 6, q 48 5 19 23,
   q 46 14 1 6, q 46 23 1 6, q 22 12 33 23, q 46 35 1 6, q 16 44 1 6, q 48 9 19 23,
   p 46 42 25 17, q 46 41 1 6, q 46 27 1 6, q 46 24 1 6, q 46 15 1 6, q 22 13 33 23,
   q 46 56 1 6, q 48 37 102 46, q 46 22 1 6, q 22 20 33 23, q 46 2 1 6, q 46 49 1 6,
   p 46 29 76 12, p 46 54 78 16, q 46 37 1 6, p 46 28 25 17, p 46 43 107 24, q 48 22 19 23,
   q 22 54 33 23, q 46 60 1 6, q 22 47 33 23, q 46 44 1 6, q 46 51 16 12, p 46 47 76 12,
   q 22 18 32 11, q 48 8 100 44, q 2 16 19 23, q 28 12 1 6, q 48 24 101 46, q 46 38 1 6,
   q 46 65 1 6, q 22 29 33 23, q 46 55 1 6, p 22 40 34 24, q 22 64 33 23, q 46 62 1 6,
   q 46 36 1 6, p 46 13 76 12, q 48 21 19 23, q 46 17 1 6, q 46 30 1 6, q 46 1 1 6,
   q 48 32 19 23, q 46 4 1 6, p 46 12 76 12, q 46 31 1 6, q 46 52 1 6, q 22 48 33 23]
private def r62 : List PartnerEntry :=
  [z 7 39, z 33 59, z 25 7, z 25 8, z 10 65, z 25 16, z 10 0, z 33 2, z 33 3, z 25 57, z 25 9,
   z 33 16, z 25 14, z 25 23, z 33 12, z 25 35, z 25 11, z 33 57, p 25 42 1 1, z 25 41,
   z 25 27, z 25 24, z 25 15, z 33 13, z 25 56, q 33 60 11 3, z 25 22, z 33 20, z 25 2,
   z 25 49, z 10 49, z 33 63, z 25 37, p 25 28 1 1, p 33 8 55 20, z 33 15, z 33 54, z 25 60,
   z 33 47, z 0 38, p 25 51 3 2, z 10 38, q 33 18 1 3, q 33 34 17 15, z 33 39, z 25 0,
   q 33 56 19 3, z 25 38, z 25 65, z 33 29, z 25 55, z 10 39, z 33 64, z 25 62, z 25 36,
   z 10 23, z 33 24, z 25 17, z 25 30, z 25 1, z 33 37, z 25 4, z 10 14, z 25 31, z 25 52,
   z 33 48]
private def r63 : List PartnerEntry :=
  [z 24 48, z 52 59, z 38 42, z 14 36, z 52 61, z 14 1, p 14 27 1 9, z 52 2, z 52 3, z 52 10,
   z 14 44, z 0 39, q 38 46 1 7, q 38 43 1 12, z 52 12, z 24 16, z 52 5, z 52 57, z 12 1,
   z 14 49, z 14 65, z 14 17, z 52 26, z 52 13, z 52 21, q 52 60 11 2, z 14 52, z 52 20,
   q 52 33 1 2, q 38 25 1 7, z 52 58, z 52 63, z 14 7, p 14 42 1 2, p 38 36 55 20, z 52 15,
   z 52 54, z 52 32, z 52 47, z 0 0, p 14 23 1 2, z 52 19, q 52 18 1 2, q 52 34 17 14,
   z 52 39, z 14 38, q 52 56 19 2, q 38 49 1 7, q 38 14 1 7, z 52 29, p 14 43 2 15,
   q 52 40 3 14, z 52 64, z 14 46, q 38 35 1 5, z 52 50, z 38 17, z 38 44, z 14 25, z 14 0,
   z 38 7, z 14 14, z 52 53, z 14 35, z 14 11, z 52 48]

private def pChunk0 : List (List PartnerEntry) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
   r20, r21, r22, r23, r24, r25, r26]

private theorem check_chunk0 :
    checkWitnessRows supportA supportB idDict 0 aChunk0 pChunk0 = true := by
  decide +kernel

private def pChunk1 : List (List PartnerEntry) :=
  [r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44,
   r45, r46, r47, r48, r49, r50, r51, r52, r53]

private theorem check_chunk1 :
    checkWitnessRows supportA supportB idDict 27 aChunk1 pChunk1 = true := by
  decide +kernel

private def pChunk2 : List (List PartnerEntry) :=
  [r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

private theorem check_chunk2 :
    checkWitnessRows supportA supportB idDict 54 aChunk2 pChunk2 = true := by
  decide +kernel

private def partners : List (List PartnerEntry) :=
  pChunk0 ++ pChunk1 ++ pChunk2

private theorem check_core :
    checkWitnessCore relsM91 rep supportA supportB idDict = true := by
  decide +kernel

private theorem check_rows :
    checkWitnessRows supportA supportB idDict 0 supportA partners = true := by
  let aAcc0 := aChunk0
  let pAcc0 := pChunk0
  have h0 : checkWitnessRows supportA supportB idDict 0 aAcc0 pAcc0 = true :=
    check_chunk0
  have h1 := checkWitnessRows_append supportA supportB idDict 0
    aAcc0 aChunk1 pAcc0 pChunk1 rfl h0 check_chunk1
  let aAcc1 := aAcc0 ++ aChunk1
  let pAcc1 := pAcc0 ++ pChunk1
  have h2 := checkWitnessRows_append supportA supportB idDict 0
    aAcc1 aChunk2 pAcc1 pChunk2 rfl h1 check_chunk2
  let aAcc2 := aAcc1 ++ aChunk2
  let pAcc2 := pAcc1 ++ pChunk2
  exact h2

private def cert : NonUPCert 2 :=
  .witnessTable rep supportA supportB idDict partners

private theorem cert_check : cert.check relsM91 = true :=
  check_witnessTable_of_parts relsM91 rep supportA supportB idDict partners
    check_core rfl check_rows

/-- Census entry ID 91 `m017(-5,1)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup91 :=
  Proof.NonUPCert.sound relsM91 cert cert_check

end Classify.Data.M91
end
