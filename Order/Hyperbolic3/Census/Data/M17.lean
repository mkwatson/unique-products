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
# Certified Non-UP Data for Census ID 17 `m003(-5,4)` (Stratum N2)

Witness table (19 × 44, 31 canonical scripts, 96 steps).
-/

public section

namespace Classify.Data.M17

open Classify Classify.Codec

private def rep : SL2ModRep 2 :=
  ⟨500000003, [⟨0, 500000002, 1, 5479426⟩,
    ⟨1, 121465394, 121465394, 351052188⟩]⟩

private def supportA : List (Word 2) :=
  [[], [A], [A, A, b, A, b, a, a, B], [b, A, b, a, a, b, A, b, a],
   [b, A, b, a, a, b, A, b, a, B, a, B], [A, A, B, a, B], [b, A, b, a],
   [A, A, B, a, B, A, A, B, a, B], [A, A, B, a, B, A], [b, A, A, B, a, B, a],
   [b, A, b, a, a, b, A, b, a, a], [A, B, a, B], [b, A, b, a, a, b, A, A, B, a, B, a],
   [b, A, b, a, B, a, B], [A, A, b, A, A, B, a, B, A], [A, b, A, b, a],
   [A, A, b, A, A, B, a, B, A, b, a], [b, A, b, a, a], [A, A, b, A, b, a, a, B, A, B]]

private def supportB : List (Word 2) :=
  [[b, A, A, B, a, B, A, A, B, a, B], [a], [], [b], [A], [b, A, b], [b, A, A, B, a, B, A],
   [a, a, b, A, b, a, a], [b, A, A, B, a, B, A, A], [b, A, b, A, A, B, a, B, A],
   [A, b, A, b, a, a, B, a], [A, B, a, b, A, b, a, a, B, a, a],
   [b, A, b, A, A, B, a, B, A, A], [A, A, A, B, a, B, A, A], [A, A, A, B, a, B, A],
   [A, B, a, b, A, b, a, a, B], [b, A, b, A, A], [A, B, a, B, a], [a, a, b, A, b],
   [A, b, A, b, a, a, B, a, a], [A, A], [b, a], [A, A, A, B, a, B, A, A, B, a, B],
   [A, B, a, a], [A, B, a, b, A, b, a, a, B, a], [A, A, A, B, a, B, A, A, B, a, B, A],
   [a, a, b, A, b, a, a, b, A, b], [A, B, a, B], [A, b, A, b, a, a, B], [A, A, A, B, a, B],
   [A, B], [A, B, a], [b, A], [a, a, b, A, b, a, a, b, A, b, a],
   [A, b, A, b, a, a, b, A, b, a, a, B], [A, B, a, B, a, a], [b, A, b, A], [b, A, A],
   [a, a, b, A, b, a], [b, A, b, A, A, B, a, B], [b, A, A, B, a, B], [A, A, A], [A, B, A],
   [a, a]]

private def idDict : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, B, A, B, a, B, B, a, B], [rf 0 0 3]),
  (
    [A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, a, b, A, b],
    [rf 0 1 7, ri 0 0 3]),
  ([A, A, B, a, B, B, a, a, b, A, b, b], [rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, b, A, b, a, b, A, b],
    [rf 0 1 12, ri 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, a, b, A, A, B, a, B, B,
     a, B],
    [rf 1 1 7, ri 1 0 3, rf 0 0 3]),
  ([A, A, B, a, B, B, a, B, A, b, A, b, a, b, a, b], [rf 1 0 1, ri 0 0 5]),
  ([A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, b], [rf 0 1 17]),
  (
    [A, A, B, a, B, A, A, B, a, B, B, a, a, b, A, b, a, a, b, A, b, b],
    [rf 6 0 1, ri 5 0 2, rf 1 0 1, ri 0 0 2]),
  ([A, A, A, B, A, B, a, B, B, a, b, A, b, a, a, B, B, a, B], [rf 2 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B],
    [rf 10 1 19, ri 8 0 0, rf 2 0 3]),
  ([A, B, A, B, a, B, a, b, a, b, A, b], [ri 6 0 0, rf 0 0 3]),
  (
    [A, A, A, b, A, b, a, b, a, B, a, B, A, b, A, b, a, a, B, B, a, B],
    [ri 3 0 3, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, A, b, A, b, a, b,
     a, B, a, B],
    [rf 1 1 17, ri 3 0 3, rf 0 0 3]),
  (
    [A, A, A, b, A, b, a, b, a, B, a, B, A, b, A, b, a, a, b, A, b, a, a, B, B, a, B, A, A,
     B, a, B],
    [ri 3 0 3, rf 2 0 1, rf 12 0 8, ri 8 0 3, ri 1 0 5, rf 0 0 3]),
  ([A, A, B, a, B, A, B, A, B, a, b, A, b, a, a, B, B, a, B], [rf 2 0 6, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, b, A, b, a, a, B, B, a, B, A, A, B, a, B, A, b, A, b, a, a, B, B, a, B],
    [rf 9 0 8, ri 5 0 3, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, A, B, a, b, A, b,
     a, a, B, B, a, B, A, A, B, a, B],
    [rf 1 1 17, rf 9 0 8, ri 5 0 3, rf 0 0 3]),
  (
    [A, A, A, B, a, b, A, b, a, a, B, B, a, B, A, A, B, a, B, A, b, A, b, a, a, b, A, b, a,
     a, B, B, a, B, A, A, B, a, B],
    [rf 29 0 8, ri 25 0 3, rf 9 0 8, ri 5 0 3, rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  ([A, A, B, a, B, B, a, B, A, b, A, A, B, a, B, B, a, a, b], [rf 1 0 1, rf 4 0 1, ri 0 0 5]),
  (
    [A, A, B, a, B, A, b, a, b, a, b, A, A, B, a, B, B, a, B, a, b, A, b, b],
    [rf 12 0 1, ri 5 0 2, rf 1 0 1, ri 0 0 2]),
  (
    [A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, b, A, b, b, A, b, a, a, B, A, A, b],
    [rf 0 1 17, ri 5 0 8]),
  (
    [A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, A, b, b, A, b, a, a, B],
    [rf 0 1 7, ri 2 0 8]),
  (
    [A, A, A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, B, a, b, A, b, a, a,
     B, B, a, B],
    [rf 2 1 7, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, A, b, A, A, B, a, B,
     A, A, B, a, B, A, A, B, a, B],
    [rf 2 1 7, rf 7 1 19, ri 2 0 3]),
  ([A, A, A, B, a, B, B, a, B, A, b, A, b, a, a, B, B, a, B], [rf 2 0 1, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, A, B, a, B, B, a, B],
    [rf 1 1 17, rf 0 0 3]),
  (
    [A, A, A, B, a, B, B, a, B, A, b, A, b, a, a, b, A, b, a, a, B, B, a, B, A, A, B, a, B],
    [rf 2 0 1, rf 12 0 8, ri 8 0 3, ri 1 0 5, rf 0 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, b, A, b, a, b, A, B, a, B],
    [rf 0 1 2, ri 4 0 7]),
  (
    [A, A, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, b, A, b, A, B, a, B, A, A, B,
     a, B, A, A, b, A, A, B, a, B],
    [rf 2 1 12, rf 7 1 6, ri 2 0 3]),
  ([A, A, B, A, B, a, B, a, b, a, b, A, A, B, a, B, B, a, B], [rf 12 0 1, ri 7 0 0, rf 1 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, b, A, b, a, a, b, A, b, b, A, b,
     a, a, B, A, B],
    [rf 1 1 12, ri 7 0 7, ri 1 0 3, rf 0 0 1])
]

private def r0 : List PartnerEntry :=
  [z 9 29, z 1 43, z 1 1, z 6 31, z 1 2, z 6 4, z 9 20, p 6 11 3 6, z 9 41, z 6 14,
   q 11 17 1 3, q 11 7 3 7, z 6 13, z 11 12, z 11 9, p 6 34 1 0, z 6 41, z 11 1, p 6 15 3 6,
   q 11 35 1 3, z 1 4, z 6 23, p 11 11 2 0, z 11 21, q 11 38 3 7, p 11 24 2 0, q 9 13 7 1,
   z 11 2, q 11 27 1 3, z 11 39, z 11 32, z 11 3, z 6 30, q 9 14 7 1, q 11 15 1 3, z 11 43,
   z 6 20, z 6 42, p 6 24 3 6, z 6 29, z 9 4, z 1 20, z 11 37, z 6 35]
private def r1 : List PartnerEntry :=
  [p 15 39 1 2, z 0 2, z 0 4, z 15 31, z 0 20, z 15 4, p 15 36 1 2, p 15 11 3 7, p 15 16 1 2,
   z 15 14, z 2 1, q 5 7 3 7, z 15 13, z 5 12, z 5 9, p 15 34 1 0, z 15 41, z 5 1,
   p 15 15 3 7, z 2 43, z 0 41, z 15 23, p 2 7 7 5, z 5 21, q 5 38 3 7, p 2 38 7 5,
   q 15 12 4 8, z 5 2, z 2 2, z 2 0, z 5 32, z 5 3, z 15 30, q 15 9 4 8, q 5 15 1 3, z 5 43,
   z 15 20, z 15 42, p 15 24 3 7, z 15 29, p 15 5 1 2, z 2 8, z 5 37, z 0 1]
private def r2 : List PartnerEntry :=
  [z 1 29, z 1 10, z 1 28, q 5 31 1 3, z 18 3, q 5 4 1 3, z 0 41, q 1 22 7 18, z 1 41,
   q 5 14 1 3, q 18 38 3 7, q 5 22 5 3, q 5 13 1 3, z 18 8, z 18 6, q 5 34 6 11, q 5 41 1 3,
   q 5 10 6 11, p 1 34 3 5, q 18 7 3 7, z 18 32, q 5 23 1 3, z 18 0, z 18 43, q 5 25 5 3,
   p 18 33 7 0, q 1 13 7 18, q 5 28 6 11, q 18 18 3 7, z 18 40, z 18 2, z 18 1, q 5 30 1 3,
   q 1 14 7 18, q 18 26 8 12, q 5 19 6 11, q 5 20 1 3, q 5 42 1 3, q 1 25 7 18, q 5 29 1 3,
   z 0 20, z 18 37, z 18 4, z 1 19]
private def r3 : List PartnerEntry :=
  [p 12 39 6 13, z 10 2, z 4 5, q 12 31 1 7, z 4 36, q 4 42 1 3, p 12 36 6 13, q 12 11 9 15,
   p 12 16 6 13, q 12 14 1 7, q 13 1 1 8, q 17 7 3 6, q 12 13 1 7, z 17 12, z 17 9, z 12 34,
   q 12 41 1 7, z 6 43, q 12 15 9 15, q 13 43 1 8, z 4 16, q 12 23 1 7, p 13 7 4 20, z 17 21,
   q 17 38 3 6, p 13 38 4 20, q 12 12 10 23, z 6 1, q 13 2 1 8, z 17 39, z 17 32, z 17 3,
   q 12 30 1 7, q 12 9 10 23, q 17 15 1 8, z 12 19, q 12 20 1 7, q 12 42 1 7, q 12 24 9 15,
   q 12 29 1 7, p 12 5 6 13, z 17 16, z 17 37, z 10 1]
private def r4 : List PartnerEntry :=
  [p 10 39 1 1, z 10 17, z 10 27, z 10 31, q 12 3 11 10, z 3 2, p 10 36 1 1, p 10 11 3 5,
   p 10 16 1 1, z 10 14, p 12 38 12 7, q 10 22 2 23, z 10 13, q 12 8 11 10, q 12 6 11 10,
   p 10 34 1 6, z 3 20, p 10 10 1 6, p 10 15 3 5, p 12 7 12 7, q 12 32 11 10, z 10 23,
   q 12 0 11 10, q 12 43 11 10, q 10 25 2 23, p 12 33 13 28, q 10 12 4 4, p 10 28 1 6,
   p 12 18 12 7, q 12 40 11 10, q 12 2 11 10, q 12 1 11 10, z 10 30, q 10 9 4 4, p 12 26 14 7,
   p 10 19 1 6, z 3 4, z 10 42, p 10 24 3 5, z 10 29, p 10 5 1 1, q 12 37 11 10, p 3 5 1 6,
   z 10 35]
private def r5 : List PartnerEntry :=
  [p 1 39 1 0, z 1 17, z 1 27, z 1 31, z 8 2, z 0 20, p 1 36 1 0, p 1 11 3 5, p 1 16 1 0,
   z 1 14, p 2 17 6 5, q 1 22 2 0, z 1 13, p 2 12 1 6, p 2 9 1 6, p 1 34 1 6, z 1 41,
   p 1 10 1 6, p 1 15 3 5, p 2 35 6 5, z 7 5, z 1 23, p 2 11 5 28, p 2 21 1 6, q 1 25 2 0,
   p 2 24 5 28, q 1 12 4 3, p 1 28 1 6, p 2 27 6 5, p 2 39 1 6, p 2 32 1 6, p 2 3 1 6, z 1 30,
   q 1 9 4 3, p 2 15 6 5, p 1 19 1 6, z 0 41, z 1 42, p 1 24 3 5, z 1 29, p 1 5 1 0, z 7 36,
   p 2 37 1 6, z 1 35]
private def r6 : List PartnerEntry :=
  [p 9 39 6 13, z 3 27, z 13 5, q 9 31 1 7, z 0 5, q 0 40 1 7, p 9 36 6 13, q 9 11 9 15,
   p 9 16 6 13, q 9 14 1 7, q 0 17 1 0, q 0 7 3 6, q 9 13 1 7, z 0 12, z 0 9, z 9 34,
   q 0 8 1 7, z 0 1, q 9 15 9 15, q 0 35 1 0, z 0 36, q 9 23 1 7, p 11 7 4 21, z 0 21,
   q 0 38 3 6, p 11 38 4 21, q 9 12 10 23, z 0 2, q 0 27 1 0, z 0 39, z 0 32, z 0 3,
   q 9 30 1 7, q 9 9 10 23, q 0 15 1 0, z 0 43, q 0 6 1 7, q 9 42 1 7, q 9 24 9 15, q 0 0 1 7,
   p 9 5 6 13, z 0 16, z 0 37, z 3 17]
private def r7 : List PartnerEntry :=
  [p 8 39 1 0, z 8 17, z 8 27, z 8 31, p 16 3 15 16, z 5 20, p 8 36 1 0, p 8 11 3 5,
   p 8 16 1 0, z 8 14, p 16 38 16 11, q 8 22 2 0, z 8 13, p 16 8 15 16, p 16 6 15 16,
   p 8 34 1 6, z 8 41, p 8 10 1 6, p 8 15 3 5, p 16 7 16 11, p 16 32 15 16, z 8 23,
   p 16 0 15 16, p 16 43 15 16, q 8 25 2 0, p 16 33 17 32, q 8 12 4 3, p 8 28 1 6,
   p 16 18 16 11, p 16 40 15 16, p 14 21 15 16, p 16 1 15 16, z 8 30, q 8 9 4 3,
   p 16 26 18 11, p 8 19 1 6, z 5 41, z 8 42, p 8 24 3 5, z 8 29, p 8 5 1 0, p 16 37 15 16,
   p 14 3 15 16, z 8 35]
private def r8 : List PartnerEntry :=
  [p 18 39 19 5, z 1 27, z 5 4, p 18 31 6 5, z 5 20, q 7 40 1 0, p 18 36 19 5, p 18 11 20 16,
   p 18 16 19 5, p 18 14 6 5, q 7 17 1 3, q 7 7 3 7, p 18 13 6 5, z 7 12, z 7 9, q 7 18 3 7,
   q 7 8 1 0, z 7 1, p 18 15 20 16, q 7 35 1 3, z 5 41, p 18 23 6 5, p 7 11 2 0, z 7 21,
   q 7 38 3 7, p 7 24 2 0, q 18 12 21 9, z 7 2, q 7 27 1 3, z 7 39, z 7 32, z 7 3,
   p 18 30 6 5, q 18 9 21 9, q 7 15 1 3, z 7 43, q 7 6 1 0, p 18 42 6 5, p 18 24 20 16,
   q 7 0 1 0, p 18 5 19 5, z 7 16, z 7 37, z 1 17]
private def r9 : List PartnerEntry :=
  [p 13 22 11 2, p 13 31 11 2, p 13 30 11 2, p 13 4 11 2, z 0 40, q 6 40 6 3, p 13 14 11 2,
   q 13 19 12 15, p 13 13 11 2, p 6 33 10 4, z 0 1, p 6 7 9 4, p 6 26 10 4, p 6 12 1 2,
   p 6 9 1 2, p 6 18 9 4, q 6 8 6 3, p 3 27 1 2, q 13 28 12 15, z 0 43, z 0 6, p 13 2 11 2,
   p 0 7 7 22, p 6 21 1 2, p 6 38 9 4, p 0 38 7 22, q 13 34 14 25, p 6 2 1 2, z 0 2, z 0 0,
   p 6 32 1 2, p 6 3 1 2, p 13 20 11 2, q 13 25 13 5, z 6 15, p 3 17 1 2, q 6 6 6 3,
   p 13 41 11 2, q 13 10 12 15, q 6 0 6 3, p 13 29 11 2, z 0 8, p 6 37 1 2, p 13 23 11 2]
private def r10 : List PartnerEntry :=
  [q 14 39 22 18, z 3 43, z 3 1, q 14 31 7 3, z 3 2, q 4 40 1 8, q 14 36 22 18, q 14 11 23 21,
   q 14 16 22 18, q 14 14 7 3, q 4 17 1 3, q 4 7 3 7, q 14 13 7 3, z 4 12, z 4 9, q 4 18 3 7,
   q 4 8 1 8, z 4 1, q 14 15 23 21, q 4 35 1 3, z 3 4, q 14 23 7 3, p 4 11 2 1, z 4 21,
   q 4 38 3 7, p 4 24 2 1, q 14 12 24 27, z 4 2, q 4 27 1 3, z 4 39, z 4 32, z 4 3,
   q 14 30 7 3, q 14 9 24 27, q 4 15 1 3, z 4 43, q 4 6 1 8, q 14 42 7 3, q 14 24 23 21,
   q 4 0 1 8, q 14 5 22 18, z 3 20, z 4 37, q 14 35 7 3]
private def r11 : List PartnerEntry :=
  [p 0 39 1 0, z 0 17, z 0 27, z 0 31, p 15 3 1 6, z 0 4, p 0 36 1 0, p 0 11 3 5, p 0 16 1 0,
   z 0 14, p 15 38 25 6, q 0 22 2 0, z 0 13, p 15 8 1 6, p 15 6 1 6, p 0 34 1 6, z 0 41,
   p 0 10 1 6, p 0 15 3 5, p 15 7 25 6, p 15 32 1 6, z 0 23, p 15 0 1 6, p 15 43 1 6,
   q 0 25 2 0, p 15 33 26 27, q 0 12 4 3, p 0 28 1 6, p 15 18 25 6, p 15 40 1 6, p 15 2 1 6,
   p 15 1 1 6, z 0 30, q 0 9 4 3, p 15 26 27 6, p 0 19 1 6, z 0 20, z 0 42, p 0 24 3 5,
   z 0 29, p 0 5 1 0, p 15 37 1 6, p 1 5 1 6, z 0 35]
private def r12 : List PartnerEntry :=
  [p 4 22 11 2, p 4 31 11 2, p 4 30 11 2, p 4 4 11 2, z 17 40, q 3 40 6 3, p 4 14 11 2,
   q 4 19 12 15, p 4 13 11 2, p 3 33 10 4, z 3 17, p 3 7 9 4, p 3 26 10 4, p 3 12 1 2,
   p 3 9 1 2, p 3 18 9 4, q 3 8 6 3, p 3 1 1 2, q 4 28 12 15, z 3 35, z 17 6, p 4 2 11 2,
   p 3 11 7 5, p 3 21 1 2, p 3 38 9 4, p 3 24 7 5, q 4 34 14 25, p 3 2 1 2, z 3 27, z 17 0,
   p 3 32 1 2, p 3 3 1 2, p 4 20 11 2, q 4 25 13 5, z 3 15, p 3 43 1 2, q 3 6 6 3,
   p 4 41 11 2, q 4 10 12 15, q 3 0 6 3, p 4 29 11 2, z 17 8, p 3 37 1 2, p 4 23 11 2]
private def r13 : List PartnerEntry :=
  [p 3 29 1 1, z 17 17, z 17 27, z 17 31, q 9 3 11 10, z 6 2, p 3 20 1 1, p 17 11 3 5,
   p 3 41 1 1, z 17 14, p 9 38 12 7, q 17 22 2 23, z 17 13, q 9 8 11 10, q 9 6 11 10,
   p 17 34 1 6, z 0 36, p 17 10 1 6, p 17 15 3 5, p 9 7 12 7, q 9 32 11 10, z 17 23,
   q 9 0 11 10, q 9 43 11 10, q 17 25 2 23, p 9 33 13 28, q 3 13 4 4, p 17 28 1 6,
   p 9 18 12 7, q 9 40 11 10, q 9 2 11 10, q 9 1 11 10, z 17 30, q 3 14 4 4, p 9 26 14 7,
   p 17 19 1 6, z 0 5, z 17 42, p 17 24 3 5, z 17 29, p 3 4 1 1, q 9 37 11 10, p 6 5 1 6,
   z 17 35]
private def r14 : List PartnerEntry :=
  [z 16 22, z 16 31, z 16 30, z 16 4, z 16 42, p 10 40 22 10, z 16 14, p 16 19 3 7, z 16 13,
   p 10 33 24 12, p 4 1 28 5, p 10 7 23 12, p 10 26 24 12, p 10 12 7 20, p 10 9 7 20,
   p 10 18 23 12, p 10 8 22 10, p 3 43 7 20, p 16 28 3 7, p 4 43 28 5, p 10 36 7 20, z 16 2,
   p 4 7 29 31, p 10 21 7 20, p 10 38 23 12, p 4 38 29 31, p 16 34 8 12, p 16 5 1 2,
   p 4 2 28 5, p 10 39 7 20, p 10 32 7 20, p 10 3 7 20, z 16 20, q 16 25 7 2, p 10 15 28 5,
   p 10 43 7 20, p 10 6 22 10, z 16 41, p 16 10 3 7, p 10 0 22 10, z 16 29, p 10 16 7 20,
   p 10 37 7 20, z 16 23]
private def r15 : List PartnerEntry :=
  [q 11 22 1 3, q 11 31 1 3, q 11 30 1 3, q 11 4 1 3, z 1 5, q 1 40 1 7, q 11 14 1 3,
   q 11 19 25 13, q 11 13 1 3, p 1 33 4 16, q 1 17 1 0, q 1 7 3 5, p 1 26 4 16, z 1 12, z 1 9,
   q 1 18 3 5, q 1 8 1 7, z 0 2, q 11 28 25 13, q 1 35 1 0, z 1 36, q 0 27 1 3, p 5 7 4 21,
   z 1 21, q 1 38 3 5, p 5 38 4 21, q 11 34 27 23, z 0 4, q 1 27 1 0, z 1 39, z 1 32, z 1 3,
   q 11 20 1 3, q 11 25 26 3, q 1 15 1 0, z 0 1, q 1 6 1 7, q 11 41 1 3, q 11 10 25 13,
   q 1 0 1 7, q 11 29 1 3, z 1 16, z 1 37, q 11 23 1 3]
private def r16 : List PartnerEntry :=
  [q 7 22 15 3, q 7 31 15 3, z 14 21, q 7 4 15 3, z 14 3, q 14 27 1 7, q 7 14 15 3,
   q 7 19 16 18, q 7 13 15 3, p 6 2 2 10, q 14 38 3 5, z 0 2, p 0 5 2 10, z 14 8, z 14 6,
   z 0 20, p 3 4 2 10, p 2 5 1 2, q 7 28 16 18, q 14 7 3 5, z 14 32, q 7 2 15 3, z 14 0,
   z 14 43, z 0 4, p 14 33 7 21, q 7 34 18 28, p 2 36 1 2, q 14 18 3 5, z 14 40, z 14 2,
   z 14 1, q 7 20 15 3, q 7 25 17 8, q 14 26 8 10, p 1 27 3 11, p 3 2 2 10, q 7 41 15 3,
   q 7 10 16 18, p 3 27 2 10, q 7 29 15 3, z 14 37, z 14 4, q 7 23 15 3]
private def r17 : List PartnerEntry :=
  [z 12 29, z 3 17, z 3 27, z 3 31, z 6 2, z 3 4, z 12 20, p 3 11 3 6, z 12 41, z 3 14,
   q 13 17 1 3, q 13 7 3 7, z 3 13, z 13 12, z 13 9, p 3 34 1 1, z 3 41, z 13 1, p 3 15 3 6,
   q 13 35 1 3, z 0 5, z 3 23, p 13 11 2 1, z 13 21, q 13 38 3 7, p 13 24 2 1, q 12 13 7 1,
   z 13 2, q 13 27 1 3, z 13 39, z 13 32, z 13 3, z 3 30, q 12 14 7 1, q 13 15 1 3, z 13 43,
   z 3 20, z 3 42, p 3 24 3 6, z 3 29, z 12 4, z 0 36, z 13 37, z 3 35]
private def r18 : List PartnerEntry :=
  [z 2 22, z 2 31, z 2 30, z 2 4, z 2 42, q 8 40 19 14, z 2 14, p 2 19 3 5, z 2 13,
   p 8 33 21 19, q 7 1 30 3, q 8 7 20 8, p 8 26 21 19, q 8 12 6 11, q 8 9 6 11, q 8 18 20 8,
   q 8 8 19 14, q 1 27 6 11, p 2 28 3 5, q 7 43 30 3, q 8 36 6 11, z 1 28, p 7 7 31 26,
   q 8 21 6 11, q 8 38 20 8, p 7 38 31 26, p 2 34 8 10, p 2 5 1 7, q 7 2 30 3, q 8 39 6 11,
   q 8 32 6 11, q 8 3 6 11, z 2 20, q 2 25 7 0, q 8 15 30 3, q 1 17 6 11, q 8 6 19 14, z 2 41,
   p 2 10 3 5, q 8 0 19 14, z 2 29, q 8 16 6 11, q 8 37 6 11, z 2 23]

private def partners : List (List PartnerEntry) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18]

private def cert : NonUPCert 2 :=
  .witnessTable rep supportA supportB idDict partners

private theorem cert_check : cert.check relsM17 = true := by
  decide +kernel

/-- Census entry ID 17 `m003(-5,4)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup17 :=
  Proof.NonUPCert.sound relsM17 cert cert_check

end Classify.Data.M17
end
