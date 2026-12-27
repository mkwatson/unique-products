/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M32Base
public import Order.Hyperbolic3.Census.Data.M32Rows0
public import Order.Hyperbolic3.Census.Data.M32Rows1

/-!
# Certified Non-UP Assembly for Census ID 32 `m006(3,2)` (Stratum N2)

Combines the 2 parallel row-chunk certificates (184 × 45,
25 canonical scripts, 68 steps) into `not_uniqueProds`.
-/

public section

namespace Classify.Data.M32

open Classify Classify.Codec

private def partners : List (List PartnerEntry) :=
  M32Rows0.pRows ++ M32Rows1.pRows

private theorem aSlice0_length : M32Base.aSlice0.length = 97 := rfl

private theorem aSlice1_length : M32Base.aSlice1.length = 87 := rfl

private theorem partners_length : partners.length = M32Base.supportA.length := by
  simp only [partners, M32Base.supportA, List.length_append, aSlice0_length, aSlice1_length,
    M32Rows0.pRows_length, M32Rows1.pRows_length]

private theorem check_rows :
    checkWitnessRows M32Base.supportA M32Base.supportB M32Base.idDict
      0 M32Base.supportA partners = true := by
  let aAcc0 := M32Base.aSlice0
  let pAcc0 := M32Rows0.pRows
  have h0 : checkWitnessRows M32Base.supportA M32Base.supportB
      M32Base.idDict 0 aAcc0 pAcc0 = true := M32Rows0.check_rows
  have hlen1 : aAcc0.length = pAcc0.length := by
    simp only [aAcc0, pAcc0, aSlice0_length, M32Rows0.pRows_length]
  have h1 := checkWitnessRows_append M32Base.supportA M32Base.supportB
    M32Base.idDict 0 aAcc0 M32Base.aSlice1 pAcc0
    M32Rows1.pRows hlen1 h0 M32Rows1.check_rows
  exact h1

private def cert : NonUPCert 2 :=
  .witnessTable M32Base.rep M32Base.supportA M32Base.supportB M32Base.idDict partners

private theorem cert_check : cert.check relsM32 = true :=
  check_witnessTable_of_parts relsM32 M32Base.rep M32Base.supportA M32Base.supportB
    M32Base.idDict partners M32Base.check_core partners_length check_rows

/-- Census entry ID 32 `m006(3,2)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup32 :=
  Proof.NonUPCert.sound relsM32 cert cert_check

end Classify.Data.M32
end
