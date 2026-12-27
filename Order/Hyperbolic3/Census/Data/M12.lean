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
# Certified Non-UP Data for Census ID 12 `m003(-5,3)` (Stratum N2)

Witness table (33 × 18, 18 canonical scripts, 40 steps).
-/

public section

namespace Classify.Data.M12

open Classify Classify.Codec

private def rep : SL2ModRep 2 :=
  ⟨500000003, [⟨0, 500000002, 1, 68265992⟩,
    ⟨1, 345077867, 345077867, 78797289⟩]⟩

private def supportA : List (Word 2) :=
  [[a], [], [b], [a, b, A, A, B, a, B, A], [A], [b, A, A, B, a, B, A], [a, B, a, B, A],
   [b, A, b, a, a], [B, a, B, A], [A, A], [B, a], [a, b], [a, a, a, b, A, b, a, a, B, a],
   [a, B, a, B, A, A, A, B, a, B, A], [a, b, A, b, a, a, B, a], [A, b, A, b, a, a],
   [B, a, B, a], [A, B, a], [a, b, A, b, A, A, B, a, B, A], [A, A, A, B, a, B, A],
   [A, B, a, B, A, A, A, B, a, B, A], [A, B, a, B, A], [b, A, b, A, A, B, a, B, A],
   [b, A, b, A], [B, a, B, A, A, A, B, a, B, A], [a, b, A, b, a, a], [A, B, a, B, a],
   [a, a, b, A, b, a, a, B, a], [A, A, B, a, B, A], [A, b, A, b, a, a, B, a], [a, b, A, b, A],
   [b, A, b, a, a, B, a], [a, a]]

private def supportB : List (Word 2) :=
  [[], [a, b, A, b, a], [A], [b, A, b], [A, b, A, A, B, a, B, A, A], [A, b, A, A, B, a, B, A],
   [A, b, A, A, B, a, B, A, b, A, b], [A, b, A, A, b, A, b, a, a, B, A], [B, a, B, A],
   [a, b, A, b, a, a, B, a], [a, b, A, A, B, a, B], [a, b, A, b], [A, b, A, A],
   [A, B, a, B, A], [a, b, A, b, a, a, b, A, b], [a, b, A, b, a, B, a, B, A],
   [a, b, A, b, a, a, B, a, B, A], [A, b, A, b]]

private def idDict : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, b], [rf 0 1 7]),
  (
    [A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, A, b, b, A, b, a, a, B, A, A, b],
    [rf 0 1 15, ri 5 0 8]),
  ([A, A, B, a, B, A, A, b, A, A, b, A, b, a, b, A, B, a, B, A, A, b], [ri 10 0 3, rf 0 1 15]),
  ([A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, b, A, b, a, b, A, b], [rf 0 1 2, ri 0 0 3]),
  ([A, B, A, B, a, B, B, a, B], [rf 0 0 3]),
  ([A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, b, A, b, a, b, A, b], [rf 0 1 7, ri 2 0 7]),
  ([A, A, B, a, B, B, a, a, b, A, b, b], [rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, B, a, B, A, A, A, B, a, B, B, a, B],
    [rf 1 1 15, rf 0 0 3]),
  ([A, A, A, B, a, B, A, B, A, B, a, B, a, a, B, A, B, a, B, B, a, B], [rf 3 0 6, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, B, a, B, A, A, b, A, A, B, a, B, A, A, A, B, a, B, B, a, B],
    [rf 1 1 7, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, A, b, b, A, b, a, a, B, A, A, A, B, a,
     B, B, a, B],
    [rf 1 1 15, ri 6 0 8, rf 0 0 3]),
  (
    [A, A, A, B, a, B, A, A, b, A, A, b, A, b, a, b, A, B, a, B, A, A, A, B, a, B, B, a, B],
    [rf 22 0 1, ri 11 0 3, rf 1 1 15]),
  (
    [A, A, A, B, a, B, A, A, b, A, b, a, b, A, b, A, A, B, a, B, A, A, A, B, a, B, B, a, B],
    [rf 22 0 1, ri 8 0 3, rf 1 1 7]),
  ([A, A, B, a, B, A, A, B, a, B, A, A, b, A, b, a, b, A, b, A, A, b], [rf 0 1 7, ri 3 0 3]),
  (
    [A, A, B, a, B, A, b, A, b, b, A, b, a, a, B, A, A, b, A, b, a, b, A, b, A, A, b],
    [ri 6 0 6, rf 0 1 7, ri 3 0 3]),
  (
    [A, A, b, A, A, b, A, b, a, b, A, B, a, B, A, A, b, A, b, a, b, A, b],
    [ri 5 0 3, rf 0 1 10, ri 0 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, b, a, b, A, b, A, A, b, A, b, a, b, A, b],
    [ri 7 0 3, rf 0 1 7, ri 2 0 7]),
  ([A, B, A, B, a, B, a, b, a, b, A, b], [ri 6 0 0, rf 0 0 3])
]

private def r0 : List PartnerEntry :=
  [z 5 9, q 5 5 1 9, z 1 0, z 1 11, z 5 2, z 5 0, z 5 3, q 5 8 5 3, z 6 0, z 27 0, q 5 6 2 1,
   z 8 14, z 5 11, z 1 8, q 5 12 1 9, q 5 7 3 1, q 5 17 4 15, z 1 3]
private def r1 : List PartnerEntry :=
  [z 0 2, z 25 2, z 4 0, z 0 17, p 21 12 7 11, p 14 1 1 19, p 14 10 2 6, p 14 15 3 6, z 0 13,
   z 14 0, p 25 17 5 2, z 0 3, p 14 14 1 19, z 4 8, z 25 3, z 25 13, z 25 8, z 4 3]
private def r2 : List PartnerEntry :=
  [z 22 9, q 26 0 5 7, z 5 1, z 5 14, z 22 2, z 22 0, z 22 3, q 22 8 5 3, z 5 16, q 22 13 1 2,
   q 22 6 2 2, q 26 2 5 7, z 22 11, z 5 15, q 26 11 5 7, q 26 8 5 7, q 22 17 4 16, q 5 10 5 0]
private def r3 : List PartnerEntry :=
  [z 32 5, z 11 2, z 32 4, z 32 6, p 6 14 1 12, p 32 1 1 12, p 32 10 2 25, p 32 15 3 21,
   p 32 7 5 6, z 6 1, p 11 17 5 0, z 32 12, p 32 14 1 12, p 6 5 7 11, z 11 3, z 11 13, z 11 8,
   p 32 16 4 7]
private def r4 : List PartnerEntry :=
  [z 1 2, z 7 2, z 9 0, z 1 17, p 28 12 7 11, p 31 1 1 18, p 31 10 2 5, p 31 15 3 5, z 1 13,
   z 31 0, p 7 17 5 2, z 0 17, p 31 14 1 18, z 9 8, z 7 3, z 7 13, z 7 8, z 9 3]
private def r5 : List PartnerEntry :=
  [z 0 5, z 2 2, z 0 4, z 0 6, p 0 11 1 12, p 0 1 1 12, p 0 10 2 25, p 0 15 3 21, p 0 7 5 6,
   z 0 0, p 2 17 5 0, z 0 12, p 0 14 1 12, p 8 5 7 11, z 2 3, z 2 13, z 2 8, p 0 16 4 7]
private def r6 : List PartnerEntry :=
  [z 0 8, z 3 9, z 13 1, z 13 14, p 12 2 1 7, q 3 13 7 1, p 12 3 1 7, p 12 8 6 7, z 13 16,
   p 12 13 7 5, p 0 11 5 1, z 0 0, q 3 2 7 1, z 13 15, z 12 12, z 8 16, p 12 17 5 6,
   q 13 10 5 0]
private def r7 : List PartnerEntry :=
  [q 24 9 5 3, q 24 5 8 3, z 4 1, z 4 14, q 24 2 5 3, q 24 0 5 3, q 24 3 5 3, q 24 8 9 3,
   z 4 16, q 24 13 10 3, q 24 6 11 3, q 24 4 8 3, q 24 11 5 3, z 4 15, q 24 12 8 3,
   q 24 7 12 3, q 24 17 13 3, q 4 10 5 7]
private def r8 : List PartnerEntry :=
  [z 0 13, z 0 0, z 24 1, z 24 14, p 27 2 1 7, q 5 13 7 1, p 27 3 1 7, p 27 8 6 7, z 24 16,
   p 27 13 7 5, p 0 3 5 1, z 0 2, q 0 4 7 1, z 24 15, z 0 11, z 0 8, z 6 15, q 24 10 5 0]
private def r9 : List PartnerEntry :=
  [z 4 2, z 15 2, z 17 12, z 4 17, p 19 12 7 11, p 29 1 1 18, p 29 10 2 5, p 29 15 3 5,
   z 4 13, z 29 0, p 15 17 5 2, z 1 17, p 29 14 1 18, z 17 5, z 15 3, z 15 13, z 15 8,
   p 29 16 4 13]
private def r10 : List PartnerEntry :=
  [z 28 9, p 4 9 7 5, p 30 1 5 1, p 30 14 5 1, z 28 2, z 4 13, z 28 3, q 28 8 5 3,
   p 30 16 5 1, q 28 13 1 0, q 28 6 2 0, p 31 2 7 5, z 4 2, p 30 15 5 1, p 31 11 7 5,
   p 31 8 7 5, q 28 17 4 14, q 30 10 7 5]
private def r11 : List PartnerEntry :=
  [z 18 9, q 16 0 5 6, z 3 1, z 3 14, z 18 2, z 18 0, z 18 3, q 18 8 5 3, z 3 16, q 18 13 1 2,
   q 18 6 2 2, q 16 2 5 6, z 18 11, z 3 15, q 16 11 5 6, q 16 8 5 6, q 18 17 4 16, q 3 10 5 0]
private def r12 : List PartnerEntry :=
  [z 32 9, q 3 0 1 1, q 6 4 1 14, q 6 6 1 14, z 0 0, z 3 9, z 0 11, q 6 15 5 8, q 6 7 6 15,
   q 0 8 1 14, q 3 3 2 19, q 3 2 1 1, z 6 14, q 6 9 7 7, q 3 11 1 1, q 3 8 1 1, q 0 3 4 7,
   q 6 16 5 3]
private def r13 : List PartnerEntry :=
  [p 25 5 5 6, z 6 2, p 25 4 5 6, p 25 6 5 6, p 25 11 8 25, p 25 1 8 25, p 25 10 11 30,
   p 25 15 12 26, p 25 7 9 19, p 25 0 5 6, p 6 17 5 0, p 25 12 5 6, p 25 14 8 25,
   p 25 9 10 25, z 6 3, z 6 13, z 6 8, p 25 16 13 26]
private def r14 : List PartnerEntry :=
  [z 1 9, q 1 5 1 2, q 21 4 1 15, q 21 6 1 15, z 1 2, z 0 2, z 0 17, q 0 13 5 8, q 21 7 6 16,
   q 1 13 1 15, q 1 6 2 20, q 1 4 1 2, z 0 3, q 21 9 7 7, q 1 12 1 2, q 1 7 3 16, q 1 17 4 8,
   q 0 8 5 3]
private def r15 : List PartnerEntry :=
  [q 20 9 5 3, q 20 5 8 3, z 9 1, z 9 14, q 20 2 5 3, q 20 0 5 3, q 20 3 5 3, q 20 8 9 3,
   z 9 16, q 20 13 10 3, q 20 6 11 3, q 20 4 8 3, q 20 11 5 3, z 9 15, q 20 12 8 3,
   q 20 7 12 3, q 20 17 13 3, q 9 10 5 7]
private def r16 : List PartnerEntry :=
  [p 11 1 5 3, q 30 5 14 7, p 11 11 5 3, q 18 6 4 4, p 11 12 5 1, p 18 1 5 1, p 30 3 5 1,
   q 18 15 18 4, p 11 15 5 3, q 11 5 4 4, q 30 6 15 7, p 11 14 5 3, p 18 14 5 1, p 11 0 5 3,
   q 30 12 14 7, q 30 7 16 4, q 30 17 17 13, z 0 2]
private def r17 : List PartnerEntry :=
  [z 19 9, p 9 9 7 5, p 23 1 5 0, p 23 14 5 0, z 19 2, z 9 13, z 19 3, q 19 8 5 3,
   p 23 16 5 0, q 19 13 1 0, q 19 6 2 0, p 29 2 7 5, z 9 2, p 23 15 5 0, p 29 11 7 5,
   p 29 8 7 5, q 19 17 4 14, q 23 10 7 4]
private def r18 : List PartnerEntry :=
  [z 11 5, z 30 0, z 11 4, z 11 6, p 11 11 1 11, p 11 1 1 11, p 16 3 4 18, p 11 15 3 20,
   p 11 7 5 6, z 11 0, p 30 3 5 0, z 11 12, q 30 4 7 1, p 11 9 1 19, z 30 11, z 30 8, z 0 2,
   p 11 16 4 6]
private def r19 : List PartnerEntry :=
  [z 9 13, z 4 2, z 17 4, z 17 6, p 17 11 1 13, p 9 9 1 5, p 29 3 1 5, p 29 8 6 5, p 17 7 5 6,
   z 17 0, p 4 17 5 0, z 9 2, q 9 4 7 1, p 17 9 1 0, z 1 17, z 4 13, z 1 13, p 17 16 4 8]
private def r20 : List PartnerEntry :=
  [p 15 5 5 6, z 21 2, p 15 4 5 6, p 15 6 5 6, p 15 11 8 25, p 15 1 8 25, p 15 10 11 30,
   p 15 15 12 26, p 15 7 9 19, p 15 0 5 6, p 21 17 5 0, p 15 12 5 6, p 15 14 8 25,
   p 15 9 10 25, z 21 3, z 21 13, z 21 8, p 15 16 13 26]
private def r21 : List PartnerEntry :=
  [z 1 13, z 0 2, z 20 1, z 20 14, p 14 2 1 6, p 1 9 1 6, p 14 3 1 6, p 14 8 6 6, z 20 16,
   p 14 13 7 5, p 0 17 5 0, z 1 2, q 1 4 7 1, z 20 15, z 0 3, z 0 13, z 0 8, q 20 10 5 0]
private def r22 : List PartnerEntry :=
  [z 2 5, z 23 0, z 2 4, z 2 6, p 2 11 1 11, p 2 1 1 11, p 26 3 4 19, p 2 15 3 20, p 2 7 5 6,
   z 2 0, p 23 3 5 0, z 2 12, q 23 4 7 1, p 2 9 1 19, z 23 11, z 23 8, z 1 2, p 2 16 4 6]
private def r23 : List PartnerEntry :=
  [z 22 1, q 17 2 5 0, z 2 12, q 22 10 5 0, p 22 12 7 11, p 26 1 14 16, p 26 10 15 21,
   p 26 15 16 20, z 22 15, q 26 0 5 0, p 17 17 7 8, z 22 14, p 26 14 14 16, z 2 5, q 17 3 5 0,
   q 17 13 5 0, q 17 8 5 0, p 26 16 17 11]
private def r24 : List PartnerEntry :=
  [p 7 5 5 6, z 8 2, p 7 4 5 6, p 7 6 5 6, p 7 11 8 25, p 7 1 8 25, p 7 10 11 30,
   p 7 15 12 26, p 7 7 9 19, p 7 0 5 6, p 8 17 5 0, p 7 12 5 6, p 7 14 8 25, p 7 9 10 25,
   z 8 3, z 8 13, z 8 8, p 7 16 13 26]
private def r25 : List PartnerEntry :=
  [q 13 9 5 3, q 13 5 8 3, z 1 1, z 1 14, q 13 2 5 3, q 13 0 5 3, q 13 3 5 3, q 13 8 9 3,
   z 1 16, q 13 13 10 3, q 13 6 11 3, q 13 4 8 3, q 13 11 5 3, z 1 15, q 13 12 8 3,
   q 13 7 12 3, q 13 17 13 3, q 1 10 5 7]
private def r26 : List PartnerEntry :=
  [p 2 1 5 2, q 23 5 14 6, p 2 11 5 2, q 22 6 4 3, p 2 12 5 0, p 22 1 5 0, p 23 3 5 0,
   q 22 15 18 3, p 2 15 5 2, q 2 5 4 3, q 23 6 15 6, p 2 14 5 2, p 22 14 5 0, p 2 0 5 2,
   q 23 12 14 6, q 23 7 16 3, q 23 17 17 12, z 1 2]
private def r27 : List PartnerEntry :=
  [z 0 9, q 0 5 1 1, q 8 4 1 14, q 8 6 1 14, z 0 2, z 0 0, z 0 3, q 0 8 5 8, q 8 7 6 15,
   q 0 13 1 14, q 0 6 2 19, q 0 4 1 1, z 0 11, q 8 9 7 7, q 0 12 1 1, q 5 8 1 1, q 0 17 4 7,
   q 6 15 5 3]
private def r28 : List PartnerEntry :=
  [z 4 13, z 1 2, z 10 4, z 10 6, p 10 11 1 13, p 4 9 1 5, p 31 3 1 5, p 31 8 6 5, p 10 7 5 6,
   z 10 0, p 1 17 5 0, z 4 2, q 4 4 7 1, p 10 9 1 0, z 0 17, z 1 13, z 0 13, p 10 16 4 8]
private def r29 : List PartnerEntry :=
  [z 9 9, q 9 5 1 3, q 17 11 7 7, q 19 6 1 16, z 9 2, z 4 2, z 4 17, q 4 13 5 0, q 17 15 7 7,
   q 9 13 1 16, q 9 6 2 21, q 17 14 7 7, z 1 17, q 17 0 7 7, q 9 12 1 3, q 9 7 3 17,
   q 9 17 4 9, q 1 13 5 3]
private def r30 : List PartnerEntry :=
  [z 18 1, q 10 2 5 8, z 11 12, q 16 6 5 8, p 18 12 7 11, p 16 1 14 15, p 16 10 15 20,
   p 16 15 16 19, z 18 15, q 16 0 5 8, p 10 17 7 7, z 18 14, p 16 14 14 15, z 11 5,
   q 10 3 5 8, q 10 13 5 8, q 10 8 5 8, p 16 16 17 10]
private def r31 : List PartnerEntry :=
  [z 4 9, q 4 5 1 3, q 10 11 7 7, q 28 6 1 16, z 4 2, z 1 2, z 1 17, q 1 13 5 0, q 10 15 7 7,
   q 4 13 1 16, q 4 6 2 21, q 10 14 7 7, z 0 17, q 10 0 7 7, q 4 12 1 3, q 4 7 3 17,
   q 4 17 4 9, q 0 13 5 3]
private def r32 : List PartnerEntry :=
  [z 3 9, q 3 5 1 9, z 0 0, z 0 11, z 3 2, z 3 0, z 3 3, q 3 8 5 3, z 6 15, z 12 0, q 3 6 2 1,
   z 6 14, z 3 11, z 0 8, q 3 12 1 9, q 3 7 3 1, q 3 17 4 15, z 0 3]

private def partners : List (List PartnerEntry) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
   r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32]

private def cert : NonUPCert 2 :=
  .witnessTable rep supportA supportB idDict partners

private theorem cert_check : cert.check relsM12 = true := by
  decide +kernel

/-- Census entry ID 12 `m003(-5,3)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup12 :=
  Proof.NonUPCert.sound relsM12 cert cert_check

end Classify.Data.M12
end
