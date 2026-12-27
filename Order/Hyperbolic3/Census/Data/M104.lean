/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M104Base
public import Order.Hyperbolic3.Census.Data.M104Rows0
public import Order.Hyperbolic3.Census.Data.M104Rows1

/-!
# Certified Non-UP Assembly for Census ID 104 `m149(1,2)` (Stratum N2)

Combines the 2 parallel row-chunk certificates (96 × 96,
143 canonical scripts, 582 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M104

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M104Rows0.pRows ++ M104Rows1.pRows

private theorem partners_length : partners.length = M104Base.supportA.length := by
  simp
    [partners, M104Base.supportA, M104Base.aSlice0, M104Base.aSlice1, M104Rows0.pRows_length,
     M104Rows1.pRows_length]

private theorem check_rows :
    checkWitnessRows M104Base.supportA M104Base.supportB M104Base.idDict
      0 M104Base.supportA partners = true := by
  let aAcc0 := M104Base.aSlice0
  let pAcc0 := M104Rows0.pRows
  have h0 : checkWitnessRows M104Base.supportA M104Base.supportB
      M104Base.idDict 0 aAcc0 pAcc0 = true := M104Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp
      [aAcc0, pAcc0, M104Base.aSlice0, M104Rows0.pRows_length]
  have h1 := checkWitnessRows_append M104Base.supportA M104Base.supportB
    M104Base.idDict 0 aAcc0 M104Base.aSlice1 pAcc0
    M104Rows1.pRows hlen1 h0 M104Rows1.check_rows
  let aAcc1 := aAcc0 ++ M104Base.aSlice1
  let pAcc1 := pAcc0 ++ M104Rows1.pRows
  exact h1

private def cert : NonUPCert 2 :=
  .witnessTable M104Base.rep M104Base.supportA M104Base.supportB M104Base.idDict partners

private theorem cert_check : cert.check relsM104 = true :=
  check_witnessTable_of_parts relsM104 M104Base.rep M104Base.supportA M104Base.supportB
    M104Base.idDict partners M104Base.check_core partners_length check_rows

/-- Census entry ID 104 `m149(1,2)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup104 :=
  Proof.NonUPCert.sound relsM104 cert cert_check

end Classify.Data.M104
end
