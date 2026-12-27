/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M50Base
public import Order.Hyperbolic3.Census.Data.M50Rows0
public import Order.Hyperbolic3.Census.Data.M50Rows1
public import Order.Hyperbolic3.Census.Data.M50Rows2
public import Order.Hyperbolic3.Census.Data.M50Rows3

/-!
# Certified Non-UP Assembly for Census ID 50 `m010(4,1)` (Stratum N2)

Combines the 4 parallel row-chunk certificates (136 × 123,
15 canonical scripts, 30 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M50

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M50Rows0.pRows ++ M50Rows1.pRows ++ M50Rows2.pRows ++ M50Rows3.pRows

private theorem aSlice0_length : M50Base.aSlice0.length = 41 := rfl

private theorem aSlice1_length : M50Base.aSlice1.length = 40 := rfl

private theorem aSlice2_length : M50Base.aSlice2.length = 40 := rfl

private theorem aSlice3_length : M50Base.aSlice3.length = 15 := rfl

private theorem partners_length : partners.length = M50Base.supportA.length := by
  simp only [partners, M50Base.supportA, List.length_append, aSlice0_length, aSlice1_length,
    aSlice2_length, aSlice3_length, M50Rows0.pRows_length, M50Rows1.pRows_length,
    M50Rows2.pRows_length, M50Rows3.pRows_length]

private theorem check_rows :
    checkWitnessRows M50Base.supportA M50Base.supportB M50Base.idDict
      0 M50Base.supportA partners = true := by
  let aAcc0 := M50Base.aSlice0
  let pAcc0 := M50Rows0.pRows
  have h0 : checkWitnessRows M50Base.supportA M50Base.supportB
      M50Base.idDict 0 aAcc0 pAcc0 = true := M50Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp only [aAcc0, pAcc0, aSlice0_length, M50Rows0.pRows_length]
  have h1 := checkWitnessRows_append M50Base.supportA M50Base.supportB
    M50Base.idDict 0 aAcc0 M50Base.aSlice1 pAcc0
    M50Rows1.pRows hlen1 h0 M50Rows1.check_rows
  let aAcc1 := aAcc0 ++ M50Base.aSlice1
  let pAcc1 := pAcc0 ++ M50Rows1.pRows
  have hlen2 : aAcc1.length = pAcc1.length := by
    simp only [aAcc0, aAcc1, pAcc0, pAcc1, List.length_append, aSlice0_length, aSlice1_length,
      M50Rows0.pRows_length, M50Rows1.pRows_length]
  have h2 := checkWitnessRows_append M50Base.supportA M50Base.supportB
    M50Base.idDict 0 aAcc1 M50Base.aSlice2 pAcc1
    M50Rows2.pRows hlen2 h1 M50Rows2.check_rows
  let aAcc2 := aAcc1 ++ M50Base.aSlice2
  let pAcc2 := pAcc1 ++ M50Rows2.pRows
  have hlen3 : aAcc2.length = pAcc2.length := by
    simp only [aAcc0, aAcc1, aAcc2, pAcc0, pAcc1, pAcc2, List.length_append, aSlice0_length,
      aSlice1_length, aSlice2_length, M50Rows0.pRows_length, M50Rows1.pRows_length,
      M50Rows2.pRows_length]
  have hlen2_val : 0 + aAcc2.length = 121 := by
    simp only [aAcc0, aAcc1, aAcc2, List.length_append, aSlice0_length, aSlice1_length,
      aSlice2_length]
  have h3 := checkWitnessRows_append M50Base.supportA M50Base.supportB
    M50Base.idDict 0 aAcc2 M50Base.aSlice3 pAcc2
    M50Rows3.pRows hlen3 h2 (by rw [hlen2_val]; exact M50Rows3.check_rows)
  exact h3

private def cert : NonUPCert 2 :=
  .witnessTable M50Base.rep M50Base.supportA M50Base.supportB M50Base.idDict partners

private theorem cert_check : cert.check relsM50 = true :=
  check_witnessTable_of_parts relsM50 M50Base.rep M50Base.supportA M50Base.supportB
    M50Base.idDict partners M50Base.check_core partners_length check_rows

/-- Census entry ID 50 `m010(4,1)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup50 :=
  Proof.NonUPCert.sound relsM50 cert cert_check

end Classify.Data.M50
end
