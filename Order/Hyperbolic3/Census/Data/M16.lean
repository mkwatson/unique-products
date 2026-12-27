/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M16Base
public import Order.Hyperbolic3.Census.Data.M16Rows0
public import Order.Hyperbolic3.Census.Data.M16Rows1
public import Order.Hyperbolic3.Census.Data.M16Rows2

/-!
# Certified Non-UP Assembly for Census ID 16 `m006(3,1)` (Stratum N2)

Combines the 3 parallel row-chunk certificates (144 × 97,
110 canonical scripts, 331 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M16

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M16Rows0.pRows ++ M16Rows1.pRows ++ M16Rows2.pRows

private theorem partners_length : partners.length = M16Base.supportA.length := by
  simp
    [partners, M16Base.supportA, M16Base.aSlice0, M16Base.aSlice1, M16Base.aSlice2,
     M16Rows0.pRows_length, M16Rows1.pRows_length, M16Rows2.pRows_length]

private theorem check_rows :
    checkWitnessRows M16Base.supportA M16Base.supportB M16Base.idDict
      0 M16Base.supportA partners = true := by
  let aAcc0 := M16Base.aSlice0
  let pAcc0 := M16Rows0.pRows
  have h0 : checkWitnessRows M16Base.supportA M16Base.supportB
      M16Base.idDict 0 aAcc0 pAcc0 = true := M16Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp
      [aAcc0, pAcc0, M16Base.aSlice0, M16Rows0.pRows_length]
  have h1 := checkWitnessRows_append M16Base.supportA M16Base.supportB
    M16Base.idDict 0 aAcc0 M16Base.aSlice1 pAcc0
    M16Rows1.pRows hlen1 h0 M16Rows1.check_rows
  let aAcc1 := aAcc0 ++ M16Base.aSlice1
  let pAcc1 := pAcc0 ++ M16Rows1.pRows
  have hlen2 : aAcc1.length = pAcc1.length := by
    simp
      [aAcc0, aAcc1, pAcc0, pAcc1, M16Base.aSlice0, M16Base.aSlice1, M16Rows0.pRows_length,
       M16Rows1.pRows_length]
  have h2 := checkWitnessRows_append M16Base.supportA M16Base.supportB
    M16Base.idDict 0 aAcc1 M16Base.aSlice2 pAcc1
    M16Rows2.pRows hlen2 h1 M16Rows2.check_rows
  let aAcc2 := aAcc1 ++ M16Base.aSlice2
  let pAcc2 := pAcc1 ++ M16Rows2.pRows
  exact h2

private def cert : NonUPCert 2 :=
  .witnessTable M16Base.rep M16Base.supportA M16Base.supportB M16Base.idDict partners

private theorem cert_check : cert.check relsM16 = true :=
  check_witnessTable_of_parts relsM16 M16Base.rep M16Base.supportA M16Base.supportB
    M16Base.idDict partners M16Base.check_core partners_length check_rows

/-- Census entry ID 16 `m006(3,1)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup16 :=
  Proof.NonUPCert.sound relsM16 cert cert_check

end Classify.Data.M16
end
