/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M31Base
public import Order.Hyperbolic3.Census.Data.M31Rows0
public import Order.Hyperbolic3.Census.Data.M31Rows1
public import Order.Hyperbolic3.Census.Data.M31Rows2

/-!
# Certified Non-UP Assembly for Census ID 31 `m017(-3,2)` (Stratum N2)

Combines the 3 parallel row-chunk certificates (66 × 148,
271 canonical scripts, 1089 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M31

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M31Rows0.pRows ++ M31Rows1.pRows ++ M31Rows2.pRows

private theorem partners_length : partners.length = M31Base.supportA.length := by
  simp
    [partners, M31Base.supportA, M31Base.aSlice0, M31Base.aSlice1, M31Base.aSlice2,
     M31Rows0.pRows_length, M31Rows1.pRows_length, M31Rows2.pRows_length]

private theorem check_rows :
    checkWitnessRows M31Base.supportA M31Base.supportB M31Base.idDict
      0 M31Base.supportA partners = true := by
  let aAcc0 := M31Base.aSlice0
  let pAcc0 := M31Rows0.pRows
  have h0 : checkWitnessRows M31Base.supportA M31Base.supportB
      M31Base.idDict 0 aAcc0 pAcc0 = true := M31Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp
      [aAcc0, pAcc0, M31Base.aSlice0, M31Rows0.pRows_length]
  have h1 := checkWitnessRows_append M31Base.supportA M31Base.supportB
    M31Base.idDict 0 aAcc0 M31Base.aSlice1 pAcc0
    M31Rows1.pRows hlen1 h0 M31Rows1.check_rows
  let aAcc1 := aAcc0 ++ M31Base.aSlice1
  let pAcc1 := pAcc0 ++ M31Rows1.pRows
  have hlen2 : aAcc1.length = pAcc1.length := by
    simp
      [aAcc0, aAcc1, pAcc0, pAcc1, M31Base.aSlice0, M31Base.aSlice1, M31Rows0.pRows_length,
       M31Rows1.pRows_length]
  have h2 := checkWitnessRows_append M31Base.supportA M31Base.supportB
    M31Base.idDict 0 aAcc1 M31Base.aSlice2 pAcc1
    M31Rows2.pRows hlen2 h1 M31Rows2.check_rows
  let aAcc2 := aAcc1 ++ M31Base.aSlice2
  let pAcc2 := pAcc1 ++ M31Rows2.pRows
  exact h2

private def cert : NonUPCert 2 :=
  .witnessTable M31Base.rep M31Base.supportA M31Base.supportB M31Base.idDict partners

private theorem cert_check : cert.check relsM31 = true :=
  check_witnessTable_of_parts relsM31 M31Base.rep M31Base.supportA M31Base.supportB
    M31Base.idDict partners M31Base.check_core partners_length check_rows

/-- Census entry ID 31 `m017(-3,2)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup31 :=
  Proof.NonUPCert.sound relsM31 cert cert_check

end Classify.Data.M31
end
