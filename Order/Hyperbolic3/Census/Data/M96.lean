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
# Certified Non-UP Data for Census ID 96 `m017(-4,3)` (Stratum N1a)

Presentation involution certificate (5 rewrite scripts, 11 steps).
-/

public section

namespace Classify.Data.M96

open Classify Classify.Codec

private def cert : NonUPCert 2 :=
  .involution
    ⟨500000101, [⟨0, 500000100, 1, 6205728⟩,
    ⟨3, 123671001, 857194, 6205725⟩]⟩
    [A, B, B, A, A, B, B, B, a]
    [A, b, b, b, a, a, b, b, b, b, b, a, a, b, b, a, a]
    [[A, b, a], [A, b, a, B, a]]
    [
    [ri 2 0 7],
    [ri 12 0 9, rf 6 1 23, ri 2 0 2]
  ]
    [rf 1 0 2]
    [ri 6 0 5, rf 13 1 4, rf 6 0 4, ri 0 0 4]
    [2, 5, 2, 1, 2, 2, 1]
    [ri 21 0 0, rf 0 1 4]

private theorem cert_check : cert.check relsM96 = true := by
  decide +kernel

/-- Census entry ID 96 `m017(-4,3)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup96 :=
  Proof.NonUPCert.sound relsM96 cert cert_check

end Classify.Data.M96
end
