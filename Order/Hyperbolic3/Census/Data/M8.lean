/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M8Base
public import Order.Hyperbolic3.Census.Data.M8Rows0
public import Order.Hyperbolic3.Census.Data.M8Rows1
public import Order.Hyperbolic3.Census.Data.M8Rows2
public import Order.Hyperbolic3.Census.Data.M8Rows3
public import Order.Hyperbolic3.Census.Data.M8Rows4

/-!
# Certified Non-UP Assembly for Census ID 8 `m003(-4,1)` (Stratum N2)

Combines the 5 parallel row-chunk certificates (70 × 263,
460 canonical scripts, 1905 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M8

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M8Rows0.pRows ++ M8Rows1.pRows ++ M8Rows2.pRows ++ M8Rows3.pRows ++ M8Rows4.pRows

private theorem partners_length : partners.length = M8Base.supportA.length := by
  simp
    [partners, M8Base.supportA, M8Base.aSlice0, M8Base.aSlice1, M8Base.aSlice2,
     M8Base.aSlice3, M8Base.aSlice4, M8Rows0.pRows_length, M8Rows1.pRows_length,
     M8Rows2.pRows_length, M8Rows3.pRows_length, M8Rows4.pRows_length]

private theorem check_rows :
    checkWitnessRows M8Base.supportA M8Base.supportB M8Base.idDict
      0 M8Base.supportA partners = true := by
  let aAcc0 := M8Base.aSlice0
  let pAcc0 := M8Rows0.pRows
  have h0 : checkWitnessRows M8Base.supportA M8Base.supportB
      M8Base.idDict 0 aAcc0 pAcc0 = true := M8Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp
      [aAcc0, pAcc0, M8Base.aSlice0, M8Rows0.pRows_length]
  have h1 := checkWitnessRows_append M8Base.supportA M8Base.supportB
    M8Base.idDict 0 aAcc0 M8Base.aSlice1 pAcc0
    M8Rows1.pRows hlen1 h0 M8Rows1.check_rows
  let aAcc1 := aAcc0 ++ M8Base.aSlice1
  let pAcc1 := pAcc0 ++ M8Rows1.pRows
  have hlen2 : aAcc1.length = pAcc1.length := by
    simp
      [aAcc0, aAcc1, pAcc0, pAcc1, M8Base.aSlice0, M8Base.aSlice1, M8Rows0.pRows_length,
       M8Rows1.pRows_length]
  have h2 := checkWitnessRows_append M8Base.supportA M8Base.supportB
    M8Base.idDict 0 aAcc1 M8Base.aSlice2 pAcc1
    M8Rows2.pRows hlen2 h1 M8Rows2.check_rows
  let aAcc2 := aAcc1 ++ M8Base.aSlice2
  let pAcc2 := pAcc1 ++ M8Rows2.pRows
  have hlen3 : aAcc2.length = pAcc2.length := by
    simp
      [aAcc0, aAcc1, aAcc2, pAcc0, pAcc1, pAcc2, M8Base.aSlice0, M8Base.aSlice1,
       M8Base.aSlice2, M8Rows0.pRows_length, M8Rows1.pRows_length, M8Rows2.pRows_length]
  have h3 := checkWitnessRows_append M8Base.supportA M8Base.supportB
    M8Base.idDict 0 aAcc2 M8Base.aSlice3 pAcc2
    M8Rows3.pRows hlen3 h2 M8Rows3.check_rows
  let aAcc3 := aAcc2 ++ M8Base.aSlice3
  let pAcc3 := pAcc2 ++ M8Rows3.pRows
  have hlen4 : aAcc3.length = pAcc3.length := by
    simp
      [aAcc0, aAcc1, aAcc2, aAcc3, pAcc0, pAcc1, pAcc2, pAcc3, M8Base.aSlice0,
       M8Base.aSlice1, M8Base.aSlice2, M8Base.aSlice3, M8Rows0.pRows_length,
       M8Rows1.pRows_length, M8Rows2.pRows_length, M8Rows3.pRows_length]
  have h4 := checkWitnessRows_append M8Base.supportA M8Base.supportB
    M8Base.idDict 0 aAcc3 M8Base.aSlice4 pAcc3
    M8Rows4.pRows hlen4 h3 M8Rows4.check_rows
  let aAcc4 := aAcc3 ++ M8Base.aSlice4
  let pAcc4 := pAcc3 ++ M8Rows4.pRows
  exact h4

private def cert : NonUPCert 2 :=
  .witnessTable M8Base.rep M8Base.supportA M8Base.supportB M8Base.idDict partners

private theorem cert_check : cert.check relsM8 = true :=
  check_witnessTable_of_parts relsM8 M8Base.rep M8Base.supportA M8Base.supportB
    M8Base.idDict partners M8Base.check_core partners_length check_rows

/-- Census entry ID 8 `m003(-4,1)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup8 :=
  Proof.NonUPCert.sound relsM8 cert cert_check

end Classify.Data.M8
end
