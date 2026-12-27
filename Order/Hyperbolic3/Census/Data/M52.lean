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
# Certified Non-UP Data for Census ID 52 `m010(3,2)` (Stratum N2)

Witness table (45 × 23, 7 canonical scripts, 13 steps).
-/

public section

namespace Classify.Data.M52

open Classify Classify.Codec

private def rep : SL2ModRep 2 :=
  ⟨500000009, [⟨0, 500000008, 1, 131261381⟩,
    ⟨1, 499527988, 351294714, 20787740⟩]⟩

private def supportA : List (Word 2) :=
  [[a], [], [b], [B, a], [B], [B, A, A, B, B, B, A], [b, b, b, a, a], [b, a, b, b, b, a, a],
   [b, b, A, B, A], [b, A, B, B, B, A], [A, B, B, a, B, B, A], [A, A, B, B, B, A],
   [B, a, b, b, b, a, a], [B, a, a], [a, a, b, b, A, B, A], [B, a, a, a], [A], [B, B, A],
   [B, a, B, B, a, B, B, A], [a, b, b, b, a, a], [A, A, A, B, B, B, A], [A, b, b, a, a],
   [B, a, a, b, b, A, B, A], [b, A, B, A], [B, a, b, b, A, B, A], [b, A, A, B, B, B, A],
   [b, A, B, B, a, B, B, A], [B, a, B, B, A], [B, A, B, B, a, B, B, A], [b, a, b, b, A, B, A],
   [B, B, B, a, B, B, A], [b, a, a, a], [B, B, B, B, A], [b, a, B, B, a, B, B, A],
   [B, B, a, B, B, A], [a, b, b, A, B, A], [b, A, A, A, B, B, B, A], [B, A, B, B, B, A],
   [A, B, B, B, A], [b, A, b, b, a, a], [b, a, a, b, b, A, B, A], [b, b, b, A, B, A],
   [B, B, A, b, b, a, a], [b, a], [a, a]]

private def supportB : List (Word 2) :=
  [[], [a, b, b, a, a], [A, A, B, a, a], [A, A, B, B, A], [a, b, A], [A, A, B, B, a],
   [A, A, B, B, a, B, a, a], [a, b, b], [A, A, B, B, a, a, a], [A, A, B, A], [a, b],
   [A, A, B, a], [a, b, b, b, a, a], [A, A, B, B, a, B, A], [A, A, B, B, a, a],
   [A, A, B, B, a, B, a], [a, b, b, a], [A, A, B, B, a, B], [a, b, a, a], [A, A, B],
   [A, A, B, B], [a, b, a], [a, b, b, A]]

private def idDict : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, A, A, B, B, B, A, A, A, B, B, a, B, B], [rf 0 1 9]),
  ([A, A, A, A, B, A, b, b, A, B], [rf 0 0 6]),
  ([A, A, A, B, B, A, A, A, B, B, B, A, A, A, B, B, B, A, b, b, A, B], [rf 3 1 11, rf 0 0 6]),
  ([A, A, A, A, b, b, a, a, a, b, b, A, b, b, a, a, b, b, A, B], [ri 4 1 10, rf 0 0 6]),
  ([A, A, A, B, A, b, b, a, a, b, b, A, B, A, A, A, B, B], [rf 9 0 0, ri 7 0 7, rf 0 0 5]),
  ([A, A, A, B, A, b, b, a, a, a, b, a, B, B], [ri 7 0 7, rf 0 0 5]),
  ([A, A, A, B, B, a, B, B, a, b, a, B, B, a, B, B], [ri 5 0 3, rf 0 1 9])
]

private def r0 : List PartnerEntry :=
  [z 17 16, q 10 2 1 6, z 38 1, z 38 4, q 10 3 1 6, z 10 7, z 10 18, z 14 21, z 10 1, z 38 22,
   q 10 20 1 6, z 38 16, q 10 0 1 6, z 10 4, z 10 16, z 10 21, z 14 18, z 10 10, q 10 14 1 6,
   z 38 7, z 10 22, q 10 5 1 6, z 14 10]
private def r1 : List PartnerEntry :=
  [z 11 12, z 19 2, z 11 1, z 11 4, z 19 3, z 11 21, p 19 18 1 7, z 19 19, p 19 1 1 7,
   z 11 22, z 19 20, z 11 16, z 19 0, p 19 4 1 7, z 11 18, p 19 21 1 7, z 19 11, p 19 10 1 7,
   z 19 14, z 11 7, z 11 10, z 19 5, z 19 9]
private def r2 : List PartnerEntry :=
  [z 6 20, z 7 2, z 25 1, z 25 4, z 7 3, z 25 21, p 7 18 1 7, z 7 19, p 7 1 1 7, z 25 22,
   z 7 20, z 25 16, z 7 0, p 7 4 1 7, z 25 18, p 7 21 1 7, z 7 11, p 7 10 1 7, z 7 14, z 25 7,
   z 25 10, z 7 5, z 7 9]
private def r3 : List PartnerEntry :=
  [z 17 21, q 28 2 1 6, z 37 1, z 37 4, q 28 3 1 6, z 28 7, z 28 18, z 22 21, z 28 1, z 37 22,
   q 28 20 1 6, z 37 16, q 28 0 1 6, z 28 4, z 28 16, z 28 21, z 22 18, z 28 10, q 28 14 1 6,
   z 37 7, z 28 22, q 28 5 1 6, z 22 10]
private def r4 : List PartnerEntry :=
  [z 5 12, z 12 2, z 5 1, z 5 4, z 12 3, z 5 21, p 12 18 1 7, z 12 19, p 12 1 1 7, z 5 22,
   z 12 20, z 5 16, z 12 0, p 12 4 1 7, z 5 18, p 12 21 1 7, z 12 11, p 12 10 1 7, z 12 14,
   z 5 7, z 5 10, z 12 5, z 12 9]
private def r5 : List PartnerEntry :=
  [p 24 12 1 1, z 4 2, p 24 1 1 1, p 24 4 1 1, z 4 3, p 4 7 1 1, p 4 18 1 1, z 4 19,
   p 4 1 1 1, p 24 22 1 1, z 4 20, p 24 16 1 1, z 4 0, p 4 4 1 1, p 4 16 1 1, p 4 21 1 1,
   z 4 11, p 4 10 1 1, z 4 14, p 24 7 1 1, p 4 22 1 1, z 4 5, z 4 9]
private def r6 : List PartnerEntry :=
  [z 16 12, q 16 8 1 8, z 16 1, z 16 4, q 16 13 1 8, z 9 12, z 31 2, q 16 5 1 8, z 31 0,
   z 8 10, q 16 17 1 8, z 8 18, q 31 3 1 3, z 31 9, z 16 18, z 31 11, q 16 14 1 8, z 31 19,
   q 16 6 1 8, z 8 21, z 2 0, q 16 15 1 8, q 16 20 1 8]
private def r7 : List PartnerEntry :=
  [z 2 12, q 2 8 1 7, z 2 1, z 2 4, q 2 13 1 7, z 2 21, q 41 2 2 4, q 2 5 1 7, q 41 0 2 4,
   z 2 22, q 2 17 1 7, z 2 16, q 41 3 3 4, q 41 9 2 4, z 2 18, q 41 11 2 4, q 2 14 1 7,
   q 41 19 2 4, q 2 6 1 7, z 2 7, z 2 10, q 2 15 1 7, q 2 20 1 7]
private def r8 : List PartnerEntry :=
  [p 19 8 2 6, q 20 2 1 0, p 19 6 2 6, p 19 12 3 18, q 20 3 1 0, q 16 19 6 0, q 16 14 6 0,
   q 20 19 1 0, q 16 2 6 0, p 19 13 2 6, z 6 9, p 19 15 2 6, q 20 0 1 0, q 16 3 6 0,
   q 16 11 6 0, q 16 5 6 0, q 20 11 1 0, q 16 20 6 0, z 6 11, p 19 17 2 6, q 16 9 6 0, z 6 19,
   q 20 9 1 0]
private def r9 : List PartnerEntry :=
  [p 40 12 1 2, z 43 2, p 40 1 1 2, p 40 4 1 2, z 43 3, q 26 19 6 3, q 26 14 6 3, z 43 19,
   q 26 2 6 3, p 40 22 1 2, z 26 22, p 40 16 1 2, z 6 5, q 26 3 6 3, q 26 11 6 3, q 26 5 6 3,
   z 43 11, q 26 20 6 3, z 26 16, p 40 7 1 2, q 26 9 6 3, z 26 7, z 23 0]
private def r10 : List PartnerEntry :=
  [p 0 12 1 8, z 0 8, p 38 8 6 11, p 38 13 6 11, z 0 13, p 38 15 6 11, q 35 2 4 5, z 0 5,
   q 35 0 4 5, p 38 20 6 11, z 0 17, p 38 14 6 11, q 35 3 5 10, q 35 9 4 5, p 38 6 6 11,
   q 35 11 4 5, z 0 14, q 35 19 4 5, z 0 6, p 38 5 6 11, p 38 17 6 11, z 0 15, z 0 20]
private def r11 : List PartnerEntry :=
  [p 35 12 1 1, z 1 2, p 35 1 1 1, p 35 4 1 1, z 1 3, p 1 7 1 1, p 1 18 1 1, z 1 19,
   p 1 1 1 1, p 35 22 1 1, z 1 20, p 35 16 1 1, z 1 0, p 1 4 1 1, p 1 16 1 1, p 1 21 1 1,
   z 1 11, p 1 10 1 1, z 1 14, p 35 7 1 1, p 1 22 1 1, z 1 5, z 1 9]
private def r12 : List PartnerEntry :=
  [z 4 12, q 4 8 1 7, z 4 1, z 4 4, q 4 13 1 7, z 4 21, q 23 2 2 3, q 4 5 1 7, q 9 22 2 3,
   z 4 22, q 4 17 1 7, z 4 16, q 23 3 3 3, q 23 9 2 3, z 4 18, q 23 11 2 3, q 4 14 1 7,
   q 23 19 2 3, q 4 6 1 7, z 4 7, z 4 10, q 4 15 1 7, q 4 20 1 7]
private def r13 : List PartnerEntry :=
  [z 17 18, q 30 2 1 5, z 32 1, z 32 4, q 30 3 1 5, z 30 7, z 30 18, q 42 21 6 11, z 30 1,
   z 17 0, q 30 20 1 5, z 32 16, q 30 0 1 5, z 30 4, z 30 16, z 30 21, q 42 18 6 11, z 30 10,
   q 30 14 1 5, z 32 7, z 30 22, q 30 5 1 5, q 42 10 6 11]
private def r14 : List PartnerEntry :=
  [p 34 8 4 14, q 38 2 1 12, p 34 6 4 14, p 34 12 5 7, q 38 3 1 12, q 0 19 6 12, q 0 14 6 12,
   q 38 19 1 12, q 0 2 6 12, p 34 13 4 14, z 0 22, p 34 15 4 14, q 38 0 1 12, q 0 3 6 12,
   q 0 11 6 12, q 0 5 6 12, q 38 11 1 12, q 0 20 6 12, z 0 16, p 34 17 4 14, q 0 9 6 12,
   z 0 7, q 38 9 1 12]
private def r15 : List PartnerEntry :=
  [z 27 1, q 18 2 1 5, z 27 18, z 27 0, q 18 3 1 5, z 18 7, z 18 18, q 18 19 1 5, z 18 1,
   z 27 4, q 18 20 1 5, z 27 21, q 18 0 1 5, z 18 4, z 18 16, z 18 21, q 18 11 1 5, z 18 10,
   q 18 14 1 5, z 27 10, z 18 22, q 18 5 1 5, q 18 9 1 5]
private def r16 : List PartnerEntry :=
  [z 17 22, z 6 2, z 20 1, z 20 4, z 6 3, z 20 21, p 6 18 1 6, z 6 19, p 6 1 1 6, z 20 22,
   z 2 0, z 20 16, z 6 0, p 6 4 1 6, z 20 18, p 6 21 1 6, z 6 11, p 6 10 1 6, z 6 14, z 20 7,
   z 20 10, z 6 5, z 6 9]
private def r17 : List PartnerEntry :=
  [z 13 9, z 21 8, p 21 1 1 12, p 21 4 1 12, z 21 13, q 27 19 6 3, q 27 14 6 3, z 1 0,
   q 27 2 6 3, p 21 22 1 12, z 4 0, p 21 16 1 12, z 6 14, q 27 3 6 3, q 27 11 6 3, q 27 5 6 3,
   z 0 0, q 27 20 6 3, z 13 0, p 21 7 1 12, q 27 9 6 3, z 3 0, z 16 0]
private def r18 : List PartnerEntry :=
  [p 15 12 1 9, z 15 8, p 15 1 1 9, p 15 4 1 9, z 15 13, p 15 21 1 9, p 42 2 7 10, z 15 5,
   p 42 0 7 10, p 15 22 1 9, z 15 17, p 15 16 1 9, q 42 3 2 1, p 42 9 7 10, p 15 18 1 9,
   p 42 11 7 10, z 15 14, p 42 19 7 10, z 15 6, p 15 7 1 9, p 15 10 1 9, z 15 15, z 15 20]
private def r19 : List PartnerEntry :=
  [z 1 12, q 1 8 1 7, z 1 1, z 1 4, q 1 13 1 7, z 1 21, q 8 2 2 4, q 1 5 1 7, q 8 0 2 4,
   z 1 22, q 1 17 1 7, z 1 16, q 8 3 3 4, q 8 9 2 4, z 1 18, q 8 11 2 4, q 1 14 1 7,
   q 8 19 2 4, q 1 6 1 7, z 1 7, z 1 10, q 1 15 1 7, q 1 20 1 7]
private def r20 : List PartnerEntry :=
  [p 8 12 1 0, z 16 2, p 8 1 1 0, p 8 4 1 0, z 16 3, p 6 19 1 0, p 6 14 1 0, z 16 19,
   p 6 2 1 0, p 8 22 1 0, z 16 20, p 8 16 1 0, z 16 0, p 6 3 1 0, p 6 11 1 0, p 6 5 1 0,
   z 16 11, p 2 0 1 0, z 16 14, p 8 7 1 0, p 6 9 1 0, z 16 5, z 16 9]
private def r21 : List PartnerEntry :=
  [q 33 8 7 7, q 17 2 1 2, q 33 6 7 7, p 33 12 2 0, q 17 3 1 2, z 1 0, z 13 0, q 17 19 1 2,
   z 17 1, q 33 13 7 7, q 17 20 1 2, q 33 15 7 7, q 13 9 1 2, z 17 4, z 0 0, z 3 0,
   q 17 11 1 2, z 4 0, q 17 14 1 2, q 33 17 7 7, z 16 0, q 17 5 1 2, q 17 9 1 2]
private def r22 : List PartnerEntry :=
  [p 30 8 4 14, q 37 2 1 12, p 30 6 4 14, p 30 12 5 7, q 37 3 1 12, q 3 19 6 12, q 3 14 6 12,
   q 37 19 1 12, q 3 2 6 12, p 30 13 4 14, z 3 22, p 30 15 4 14, q 37 0 1 12, q 3 3 6 12,
   q 3 11 6 12, q 3 5 6 12, q 37 11 1 12, q 3 20 6 12, z 3 16, p 30 17 4 14, q 3 9 6 12,
   z 3 7, q 37 9 1 12]
private def r23 : List PartnerEntry :=
  [z 9 22, z 39 2, p 12 6 2 7, p 12 12 3 19, z 39 3, p 39 7 1 5, p 39 18 1 5, z 39 19,
   p 39 1 1 5, p 12 13 2 7, z 6 3, p 12 15 2 7, z 39 0, p 39 4 1 5, p 39 16 1 5, p 39 21 1 5,
   z 39 11, p 39 10 1 5, z 6 5, p 12 17 2 7, p 39 22 1 5, z 2 0, z 39 9]
private def r24 : List PartnerEntry :=
  [p 28 8 4 15, q 5 2 1 13, p 28 6 4 15, p 28 12 5 8, q 5 3 1 13, q 4 19 6 13, q 4 14 6 13,
   q 5 19 1 13, q 4 2 6 13, p 28 13 4 15, z 4 22, p 28 15 4 15, q 5 0 1 13, q 4 3 6 13,
   q 4 11 6 13, q 4 5 6 13, q 5 11 1 13, q 4 20 6 13, z 4 16, p 28 17 4 15, q 4 9 6 13, z 4 7,
   q 5 9 1 13]
private def r25 : List PartnerEntry :=
  [p 29 12 1 1, z 2 2, p 29 1 1 1, p 29 4 1 1, z 2 3, p 2 7 1 1, p 2 18 1 1, z 2 19,
   p 2 1 1 1, p 29 22 1 1, z 2 20, p 29 16 1 1, z 2 0, p 2 4 1 1, p 2 16 1 1, p 2 21 1 1,
   z 2 11, p 2 10 1 1, z 2 14, p 29 7 1 1, p 2 22 1 1, z 2 5, z 2 9]
private def r26 : List PartnerEntry :=
  [p 43 12 1 8, z 43 8, p 9 8 6 11, p 9 13 6 11, z 43 13, p 9 15 6 11, q 29 2 4 5, z 9 21,
   q 29 0 4 5, p 9 20 6 11, z 43 17, p 9 14 6 11, q 29 3 5 10, q 29 9 4 5, p 9 6 6 11,
   q 29 11 4 5, z 9 18, q 29 19 4 5, z 43 6, p 9 5 6 11, p 9 17 6 11, z 43 15, z 9 10]
private def r27 : List PartnerEntry :=
  [z 15 3, z 15 0, p 17 8 6 11, p 17 13 6 11, z 15 9, p 17 15 6 11, q 40 2 4 7, z 3 0,
   q 40 0 4 7, p 17 20 6 11, z 15 19, p 17 14 6 11, z 4 18, q 40 9 4 7, p 17 6 6 11,
   q 40 11 4 7, z 13 0, q 40 19 4 7, z 15 2, p 17 5 6 11, p 17 17 6 11, z 15 11, z 4 0]
private def r28 : List PartnerEntry :=
  [p 3 12 1 8, z 3 8, p 37 8 6 11, p 37 13 6 11, z 3 13, p 37 15 6 11, q 24 2 4 5, z 3 5,
   q 24 0 4 5, p 37 20 6 11, z 3 17, p 37 14 6 11, q 24 3 5 10, q 24 9 4 5, p 37 6 6 11,
   q 24 11 4 5, z 3 14, q 24 19 4 5, z 3 6, p 37 5 6 11, p 37 17 6 11, z 3 15, z 3 20]
private def r29 : List PartnerEntry :=
  [p 26 8 4 15, q 25 2 1 13, p 26 6 4 15, p 26 12 5 8, q 25 3 1 13, q 2 19 6 13, q 2 14 6 13,
   q 25 19 1 13, q 2 2 6 13, p 26 13 4 15, z 2 22, p 26 15 4 15, q 25 0 1 13, q 2 3 6 13,
   q 2 11 6 13, q 2 5 6 13, q 25 11 1 13, q 2 20 6 13, z 2 16, p 26 17 4 15, q 2 9 6 13,
   z 2 7, q 25 9 1 13]
private def r30 : List PartnerEntry :=
  [p 13 12 1 9, z 13 8, p 32 8 6 11, p 32 13 6 11, z 13 13, p 32 15 6 11, q 22 2 4 6, z 13 5,
   q 22 0 4 6, p 32 20 6 11, z 13 17, p 32 14 6 11, q 22 3 5 11, q 22 9 4 6, p 32 6 6 11,
   q 22 11 4 6, z 13 14, q 22 19 4 6, z 13 6, p 32 5 6 11, p 32 17 6 11, z 13 15, z 13 20]
private def r31 : List PartnerEntry :=
  [z 6 8, q 33 2 1 5, z 6 6, p 6 12 1 11, q 33 3 1 5, z 33 7, z 33 18, q 33 19 1 5, z 33 1,
   z 6 13, q 33 20 1 5, z 6 15, q 33 0 1 5, z 33 4, z 33 16, z 33 21, q 33 11 1 5, z 33 10,
   q 33 14 1 5, z 6 17, z 33 22, q 33 5 1 5, q 33 9 1 5]
private def r32 : List PartnerEntry :=
  [p 42 12 1 12, z 13 2, p 42 1 1 12, p 42 4 1 12, z 13 3, q 30 19 6 3, q 30 14 6 3, z 13 19,
   q 30 2 6 3, p 42 22 1 12, z 13 20, p 42 16 1 12, z 13 0, q 30 3 6 3, q 30 11 6 3,
   q 30 5 6 3, z 13 11, q 30 20 6 3, z 13 14, p 42 7 1 12, q 30 9 6 3, z 13 5, z 13 9]
private def r33 : List PartnerEntry :=
  [p 31 12 1 9, z 31 8, p 31 1 1 9, p 31 4 1 9, z 31 13, p 31 21 1 9, p 21 2 7 9, z 31 5,
   p 21 0 7 9, p 31 22 1 9, z 31 17, p 31 16 1 9, q 21 3 2 0, p 21 9 7 9, p 31 18 1 9,
   p 21 11 7 9, z 31 14, p 21 19 7 9, z 31 6, p 31 7 1 9, p 31 10 1 9, z 31 15, z 31 20]
private def r34 : List PartnerEntry :=
  [p 44 12 1 9, z 44 8, p 44 1 1 9, p 44 4 1 9, z 44 13, p 44 21 1 9, q 14 2 4 6, z 13 11,
   q 14 0 4 6, p 44 22 1 9, z 44 17, p 44 16 1 9, q 14 3 5 11, q 14 9 4 6, p 44 18 1 9,
   q 14 11 4 6, z 13 2, q 14 19 4 6, z 44 6, p 44 7 1 9, p 44 10 1 9, z 44 15, z 13 19]
private def r35 : List PartnerEntry :=
  [p 10 8 4 15, q 11 2 1 13, p 10 6 4 15, p 10 12 5 8, q 11 3 1 13, q 1 19 6 13, q 1 14 6 13,
   q 11 19 1 13, q 1 2 6 13, p 10 13 4 15, z 1 22, p 10 15 4 15, q 11 0 1 13, q 1 3 6 13,
   q 1 11 6 13, q 1 5 6 13, q 11 11 1 13, q 1 20 6 13, z 1 16, p 10 17 4 15, q 1 9 6 13,
   z 1 7, q 11 9 1 13]
private def r36 : List PartnerEntry :=
  [p 41 12 1 0, p 41 8 6 0, p 41 1 1 0, p 41 4 1 0, p 41 13 6 0, p 41 21 1 0, p 6 2 1 0,
   p 41 5 6 0, p 6 0 1 0, p 41 22 1 0, p 41 17 6 0, p 41 16 1 0, z 6 3, p 6 9 1 0,
   p 41 18 1 0, p 6 11 1 0, p 41 14 6 0, p 6 19 1 0, p 41 6 6 0, p 41 7 1 0, p 41 10 1 0,
   p 41 15 6 0, p 41 20 6 0]
private def r37 : List PartnerEntry :=
  [p 22 12 1 2, z 3 2, p 22 1 1 2, p 22 4 1 2, z 3 3, q 28 19 6 3, q 28 14 6 3, z 3 19,
   q 28 2 6 3, p 22 22 1 2, z 3 20, p 22 16 1 2, z 3 0, q 28 3 6 3, q 28 11 6 3, q 28 5 6 3,
   z 3 11, q 28 20 6 3, z 3 14, p 22 7 1 2, q 28 9 6 3, z 3 5, z 3 9]
private def r38 : List PartnerEntry :=
  [p 14 12 1 2, z 0 2, p 14 1 1 2, p 14 4 1 2, z 0 3, q 10 19 6 3, q 10 14 6 3, z 0 19,
   q 10 2 6 3, p 14 22 1 2, z 0 20, p 14 16 1 2, z 0 0, q 10 3 6 3, q 10 11 6 3, q 10 5 6 3,
   z 0 11, q 10 20 6 3, z 0 14, p 14 7 1 2, q 10 9 6 3, z 0 5, z 0 9]
private def r39 : List PartnerEntry :=
  [z 23 12, q 23 8 1 9, z 23 1, z 23 4, q 23 13 1 9, z 2 0, z 17 1, q 23 5 1 9, z 6 14,
   z 23 22, q 23 17 1 9, z 23 16, q 17 4 1 1, z 16 0, z 6 5, z 0 0, q 23 14 1 9, z 1 0,
   q 23 6 1 9, z 23 7, z 6 3, q 23 15 1 9, q 23 20 1 9]
private def r40 : List PartnerEntry :=
  [p 27 8 4 13, q 9 2 1 12, p 27 6 4 13, p 4 18 5 6, q 9 3 1 12, q 9 7 6 12, q 9 18 6 12,
   q 9 19 1 12, q 9 1 6 12, p 27 13 4 13, z 43 22, p 27 15 4 13, q 9 0 1 12, q 9 4 6 12,
   q 9 16 6 12, q 9 21 6 12, q 9 11 1 12, q 9 10 6 12, z 43 16, p 27 17 4 13, q 9 22 6 12,
   z 43 7, q 9 9 1 12]
private def r41 : List PartnerEntry :=
  [p 7 8 2 6, q 36 2 1 0, p 7 6 2 6, p 7 12 3 18, q 36 3 1 0, q 36 7 6 0, q 36 18 6 0,
   q 36 19 1 0, q 36 1 6 0, p 7 13 2 6, q 36 20 1 0, p 7 15 2 6, q 36 0 1 0, q 36 4 6 0,
   q 36 16 6 0, q 36 21 6 0, q 36 11 1 0, q 36 10 6 0, q 36 14 1 0, p 7 17 2 6, q 36 22 6 0,
   q 36 5 1 0, q 36 9 1 0]
private def r42 : List PartnerEntry :=
  [q 18 8 7 6, q 32 2 1 2, q 18 6 7 6, p 18 12 2 9, q 32 3 1 2, z 13 19, z 13 14, q 32 19 1 2,
   z 13 2, q 18 13 7 6, p 13 22 6 3, q 18 15 7 6, q 32 0 1 2, z 13 3, z 13 11, z 13 5,
   q 32 11 1 2, z 13 20, p 13 16 6 3, q 18 17 7 6, z 13 9, p 13 7 6 3, q 32 9 1 2]
private def r43 : List PartnerEntry :=
  [z 6 5, q 9 8 1 12, z 9 1, z 9 4, q 9 13 1 12, z 9 21, z 26 18, z 40 21, z 26 1, z 9 22,
   q 9 17 1 12, z 9 16, q 26 0 1 6, z 26 4, z 9 18, z 26 21, z 40 18, z 26 10, q 9 6 1 12,
   z 9 7, z 9 10, q 9 15 1 12, z 40 10]
private def r44 : List PartnerEntry :=
  [z 17 1, q 34 2 1 5, z 13 0, z 13 9, q 34 3 1 5, z 13 11, z 34 18, q 34 19 1 5, z 34 1,
   z 17 4, q 34 20 1 5, z 3 0, q 34 0 1 5, z 34 4, z 13 2, z 34 21, q 34 11 1 5, z 34 10,
   q 34 14 1 5, z 4 0, z 13 19, q 34 5 1 5, q 34 9 1 5]

private def partners : List (List PartnerEntry) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
   r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37,
   r38, r39, r40, r41, r42, r43, r44]

private def cert : NonUPCert 2 :=
  .witnessTable rep supportA supportB idDict partners

private theorem cert_check : cert.check relsM52 = true := by
  decide +kernel

/-- Census entry ID 52 `m010(3,2)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup52 :=
  Proof.NonUPCert.sound relsM52 cert cert_check

end Classify.Data.M52
end
