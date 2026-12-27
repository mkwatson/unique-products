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
# Certified Non-UP Data for Census ID 3 `m003(-4,3)` (Stratum N2)

Witness table (15 × 21, 18 canonical scripts, 45 steps).
-/

public section

namespace Classify.Data.M3

open Classify Classify.Codec

private def rep : SL2ModRep 2 :=
  ⟨500000003, [⟨0, 500000002, 1, 396619265⟩,
    ⟨6, 334233665, 351137352, 145530591⟩]⟩

private def supportA : List (Word 2) :=
  [[b], [A, A, b, a, B, a], [A, A, b, A, B, a, B, A], [A, B, a, B, a], [A, B, B, a],
   [A, B, A, A, B, a, B, A], [b, A, b, A, A, B, a, B, A], [b, A, A, B, a, B, a, a, B, a],
   [A, A, b, a, a, B, a], [A, A, A, B, a, B, a, a, B, a], [b, A, b, A], [A],
   [b, A, b, a, B, a], [b, A, b, A, B, a, B, A], [A, B, A]]

private def supportB : List (Word 2) :=
  [[a, b, A, b, a, B, A], [A, b, A, A, B, a, B, a], [B, A], [A, A, B, a, B, a],
   [A, b, A, A, B, a, B, A, A, A], [a, b, A, b, a, B], [B], [A, b, A, b, a], [B, A, B, a, a],
   [A, b, A, b], [A, b], [B, A, b, A, b, a, a, B, a], [a, b, A, b], [A], [A, b, a],
   [A, b, A, A, B, a, B, A], [A, A], [B, A, B, a], [a, b, A, b, A],
   [B, A, b, A, b, a, a, B, A], [A, A, B, a, B, A]]

private def idDict : List (Word 2 × RewriteScript) :=
[
  ([], []),
  ([A, B, A, B, a, B, a, b, a, b, A, b], [ri 6 0 0, rf 0 0 3]),
  ([A, A, B, a, B, A, A, b, A, b, a, b, A, B, a, B, A, A, b], [ri 7 0 3, rf 0 1 17]),
  ([A, B, A, B, a, B, B, a, B], [rf 0 0 3]),
  ([A, A, b, A, b, a, b, a, B, a, B, A, b, A, b, a, b, a, b], [ri 12 0 3, ri 2 0 3, rf 1 0 1]),
  ([A, A, b, A, B, A, B, a, B, a, a, B, B, a, B], [rf 3 0 3, ri 1 0 5, rf 0 0 3]),
  ([A, A, B, a, B, A, A, b, A, A, b, A, b, a, b, A, B, a, B], [rf 0 1 7, ri 4 0 7]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, A, A, b, A, b, a, b, A, B, a, B],
    [rf 2 0 3, ri 2 0 3, rf 0 1 7, ri 4 0 7]),
  (
    [A, A, b, A, b, a, b, A, B, a, B, A, A, b, A, b, a, b, A, b],
    [ri 2 0 3, rf 0 1 12, ri 0 0 3]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, A, b, a, b, A, b, A, A, B, a, B],
    [rf 2 0 3, ri 2 0 3, ri 7 0 3, rf 0 1 12]),
  ([A, A, B, a, B, A, A, B, a, B, A, A, b, A, b, a, b, A, b], [rf 0 1 12, ri 0 0 3]),
  (
    [A, A, B, a, B, A, A, b, A, b, a, b, A, b, A, b, a, b, A, b],
    [ri 7 0 3, rf 0 1 12, ri 0 0 3]),
  ([A, A, B, A, B, a, B, a, b, a, B, a, B, A, B], [rf 1 0 3, ri 1 0 3, rf 0 0 1]),
  (
    [A, A, B, a, B, A, A, b, A, b, a, b, b, a, b, A, b, A, A, b],
    [ri 7 0 3, rf 0 1 17, ri 3 0 3]),
  ([A, A, B, a, B, B, a, B, A, b, A, b, a, b, a, b], [rf 1 0 1, ri 0 0 5]),
  ([A, A, B, a, B, B, a, a, b, A, b, b], [rf 1 0 1, ri 0 0 2]),
  (
    [A, A, A, B, A, B, a, B, a, b, A, b, A, A, B, a, B, A, A, B, a, B],
    [rf 10 1 1, ri 8 0 0, rf 2 0 3]),
  ([A, A, B, a, B, A, A, B, a, B, A, A, B, a, B, A, A, b], [rf 0 1 17]),
  ([A, A, B, a, B, A, A, b, A, A, B, a, B, A, b, a, b, A, b], [rf 0 1 7, ri 0 0 3])
]

private def r0 : List PartnerEntry :=
  [q 3 2 3 7, p 13 11 1 0, z 3 9, q 13 15 2 8, z 6 16, q 3 6 3 7, z 3 7, q 13 8 3 3, z 3 14,
   q 13 17 3 3, z 11 12, q 3 3 3 3, q 3 13 3 7, z 13 5, z 12 10, p 13 19 1 0, z 13 0, z 3 10,
   q 3 16 3 7, q 3 20 3 3, q 13 4 2 8]
private def r1 : List PartnerEntry :=
  [q 9 2 5 10, p 14 11 1 10, q 9 9 1 10, q 14 15 2 4, z 2 16, q 9 6 5 10, q 9 7 1 10,
   q 14 8 3 1, q 9 14 1 10, q 14 17 3 1, z 11 14, p 9 3 4 6, q 9 13 5 10, z 14 5, z 8 10,
   p 14 19 1 10, z 14 0, q 9 10 1 10, q 9 16 5 10, p 9 20 4 6, q 14 4 2 4]
private def r2 : List PartnerEntry :=
  [z 11 16, p 1 8 18 1, p 9 0 6 14, p 9 11 7 18, p 11 20 2 11, z 11 13, p 9 5 6 14, p 1 5 2 1,
   p 11 7 3 6, p 1 0 2 1, p 9 17 8 6, q 11 1 1 0, z 14 18, p 9 12 6 14, p 9 8 8 6,
   p 11 3 2 11, z 1 4, p 11 9 3 6, q 9 4 3 7, q 11 15 1 0, p 9 19 7 18]
private def r3 : List PartnerEntry :=
  [q 6 2 10 3, p 0 14 3 0, p 0 0 3 2, p 0 11 3 6, p 6 18 3 0, q 6 6 10 3, p 0 5 3 2, z 0 6,
   q 6 14 11 3, z 0 2, z 0 17, q 6 3 9 8, q 6 13 10 3, p 0 12 3 2, z 0 8, p 11 18 3 0,
   p 0 18 3 2, q 6 10 11 3, q 0 4 10 3, q 6 20 9 8, p 0 19 3 6]
private def r4 : List PartnerEntry :=
  [p 8 2 15 4, p 10 11 12 13, p 8 9 3 5, q 10 15 13 6, z 5 16, p 8 6 15 4, p 8 7 3 5,
   q 10 8 1 3, p 8 14 3 5, q 10 17 1 3, z 11 6, p 8 3 14 4, p 8 13 15 4, p 10 5 3 0, z 0 17,
   p 10 19 12 13, p 10 0 3 0, p 1 14 3 5, p 8 16 15 4, p 8 20 14 4, q 10 4 13 6]
private def r5 : List PartnerEntry :=
  [z 14 2, p 8 14 17 9, p 14 9 3 6, p 8 11 16 16, p 2 12 17 9, z 14 6, p 14 7 3 6, p 8 6 10 4,
   p 14 14 3 6, p 8 2 10 4, p 8 17 10 4, q 14 3 1 0, z 14 13, p 8 12 17 4, q 14 1 15 1,
   p 1 10 17 9, z 4 4, p 14 10 3 6, z 8 4, q 14 20 1 0, p 8 19 16 16]
private def r6 : List PartnerEntry :=
  [z 10 2, p 0 8 18 16, p 10 9 3 6, p 3 11 9 15, p 10 18 17 10, z 10 6, p 10 7 3 6,
   p 0 5 2 17, p 10 14 3 6, p 0 0 2 17, p 3 17 11 17, q 10 3 1 0, z 10 13, p 3 12 10 16,
   q 10 1 15 1, p 4 10 18 16, z 0 4, p 10 10 3 6, z 10 16, q 10 20 1 0, p 3 19 9 15]
private def r7 : List PartnerEntry :=
  [q 13 2 6 5, p 12 14 3 2, p 12 0 5 5, q 12 11 4 13, p 6 12 3 2, q 13 6 6 5, p 12 5 5 5,
   p 12 6 1 2, q 13 14 8 14, p 12 2 1 2, p 12 17 1 2, q 13 3 7 5, q 13 13 6 5, p 12 12 5 5,
   p 12 8 1 2, p 0 10 3 2, p 12 18 5 5, q 13 10 8 14, q 12 4 6 5, q 13 20 7 5, q 12 19 4 13]
private def r8 : List PartnerEntry :=
  [q 5 2 17 14, z 0 17, q 4 0 15 8, q 4 11 14 12, z 5 18, q 5 6 17 14, q 4 5 15 8, q 4 6 3 4,
   q 5 14 10 15, q 4 2 3 4, z 1 14, q 5 3 16 6, q 5 13 17 14, q 4 12 15 8, q 4 8 3 4, z 11 2,
   q 4 18 15 8, q 5 10 10 15, q 4 4 17 14, q 5 20 16 6, q 4 19 14 12]
private def r9 : List PartnerEntry :=
  [q 2 2 6 5, p 1 14 3 2, p 1 0 5 5, q 1 11 4 13, p 2 18 3 2, q 2 6 6 5, p 1 5 5 5, p 1 6 1 2,
   q 2 14 8 14, p 1 2 1 2, p 1 17 1 2, q 2 3 7 5, q 2 13 6 5, p 1 12 5 5, p 1 8 1 2,
   p 11 10 3 2, p 1 18 5 5, q 2 10 8 14, q 1 4 6 5, q 2 20 7 5, q 1 19 4 13]
private def r10 : List PartnerEntry :=
  [q 4 16 3 0, p 6 14 15 11, z 6 0, p 6 11 1 0, p 4 20 13 14, q 4 13 3 0, z 6 5, q 6 6 3 3,
   p 4 7 1 9, q 6 2 3 3, q 6 17 3 3, q 4 1 12 2, q 8 15 3 0, z 6 12, q 6 8 3 3, p 4 3 13 14,
   z 6 18, p 4 9 1 9, q 5 12 3 0, q 4 15 12 2, p 6 19 1 0]
private def r11 : List PartnerEntry :=
  [z 12 16, p 2 11 1 0, z 8 15, q 2 15 2 8, p 12 20 2 16, z 12 13, z 4 10, q 2 8 3 3,
   p 12 7 3 0, q 2 17 3 3, z 14 12, q 12 1 1 3, z 0 10, z 2 5, z 1 10, p 2 19 1 0, z 2 0,
   p 12 9 3 0, z 13 12, q 12 15 1 3, q 2 4 2 8]
private def r12 : List PartnerEntry :=
  [q 7 2 5 10, p 11 11 1 9, q 7 9 1 10, q 11 15 2 3, z 13 16, q 7 6 5 10, q 7 7 1 10,
   q 11 8 3 0, q 7 14 1 10, q 11 17 3 0, z 0 14, p 7 3 4 6, q 7 13 5 10, z 11 5, q 7 1 3 7,
   p 11 19 1 9, z 11 0, q 7 10 1 10, q 7 16 5 10, p 7 20 4 6, q 11 4 2 3]
private def r13 : List PartnerEntry :=
  [z 0 16, p 12 8 18 1, p 7 0 6 14, p 7 11 7 18, p 0 20 2 11, z 0 13, p 7 5 6 14, p 12 5 2 1,
   p 0 7 3 6, p 12 0 2 1, p 7 17 8 6, q 0 1 1 0, z 11 18, p 7 12 6 14, p 7 8 8 6, p 0 3 2 11,
   z 12 4, p 0 9 3 6, z 6 12, q 0 15 1 0, p 7 19 7 18]
private def r14 : List PartnerEntry :=
  [z 1 16, p 5 14 15 11, z 5 0, p 5 11 1 0, p 1 20 2 15, z 1 13, z 5 5, q 5 6 3 3, p 1 7 3 8,
   q 5 2 3 3, q 5 17 3 3, q 1 1 1 2, z 11 10, z 5 12, q 5 8 3 3, p 1 3 2 15, z 5 18,
   p 1 9 3 8, z 2 12, q 1 15 1 2, p 5 19 1 0]

private def partners : List (List PartnerEntry) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]

private def cert : NonUPCert 2 :=
  .witnessTable rep supportA supportB idDict partners

private theorem cert_check : cert.check relsM3 = true := by
  decide +kernel

/-- Census entry ID 3 `m003(-4,3)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup3 :=
  Proof.NonUPCert.sound relsM3 cert cert_check

end Classify.Data.M3
end
