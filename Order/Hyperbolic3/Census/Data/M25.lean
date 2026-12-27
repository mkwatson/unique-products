/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M25Base
public import Order.Hyperbolic3.Census.Data.M25Rows0
public import Order.Hyperbolic3.Census.Data.M25Rows1
public import Order.Hyperbolic3.Census.Data.M25Rows2

/-!
# Certified Non-UP Assembly for Census ID 25 `m006(1,3)` (Stratum N2)

Combines the 3 parallel row-chunk certificates (86 × 125,
56 canonical scripts, 125 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M25

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M25Rows0.pRows ++ M25Rows1.pRows ++ M25Rows2.pRows

private theorem partners_length : partners.length = M25Base.supportA.length := by
  simp
    [partners, M25Base.supportA, M25Base.aSlice0, M25Base.aSlice1, M25Base.aSlice2,
     M25Rows0.pRows_length, M25Rows1.pRows_length, M25Rows2.pRows_length]

private theorem check_rows :
    checkWitnessRows M25Base.supportA M25Base.supportB M25Base.idDict
      0 M25Base.supportA partners = true := by
  let aAcc0 := M25Base.aSlice0
  let pAcc0 := M25Rows0.pRows
  have h0 : checkWitnessRows M25Base.supportA M25Base.supportB
      M25Base.idDict 0 aAcc0 pAcc0 = true := M25Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp
      [aAcc0, pAcc0, M25Base.aSlice0, M25Rows0.pRows_length]
  have h1 := checkWitnessRows_append M25Base.supportA M25Base.supportB
    M25Base.idDict 0 aAcc0 M25Base.aSlice1 pAcc0
    M25Rows1.pRows hlen1 h0 M25Rows1.check_rows
  let aAcc1 := aAcc0 ++ M25Base.aSlice1
  let pAcc1 := pAcc0 ++ M25Rows1.pRows
  have hlen2 : aAcc1.length = pAcc1.length := by
    simp
      [aAcc0, aAcc1, pAcc0, pAcc1, M25Base.aSlice0, M25Base.aSlice1, M25Rows0.pRows_length,
       M25Rows1.pRows_length]
  have h2 := checkWitnessRows_append M25Base.supportA M25Base.supportB
    M25Base.idDict 0 aAcc1 M25Base.aSlice2 pAcc1
    M25Rows2.pRows hlen2 h1 M25Rows2.check_rows
  let aAcc2 := aAcc1 ++ M25Base.aSlice2
  let pAcc2 := pAcc1 ++ M25Rows2.pRows
  exact h2

private def cert : NonUPCert 2 :=
  .witnessTable M25Base.rep M25Base.supportA M25Base.supportB M25Base.idDict partners

private theorem cert_check : cert.check relsM25 = true :=
  check_witnessTable_of_parts relsM25 M25Base.rep M25Base.supportA M25Base.supportB
    M25Base.idDict partners M25Base.check_core partners_length check_rows

/-- Census entry ID 25 `m006(1,3)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup25 :=
  Proof.NonUPCert.sound relsM25 cert cert_check

end Classify.Data.M25
end
