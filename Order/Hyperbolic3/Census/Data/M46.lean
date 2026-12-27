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
# Certified Non-UP Data for Census ID 46 `m016(-2,3)` (Stratum N1b)

Two-monoid certificate (2 rewrite scripts, 12 steps).
-/

public section

namespace Classify.Data.M46

open Classify Classify.Codec

private def cert : NonUPCert 2 :=
  .twoMonoid
    ⟨500000041, [⟨0, 500000040, 1, 4512257⟩,
    ⟨1, 302607997, 374966765, 393849282⟩]⟩
    [A, b, A]
    [A, b, A, A]
    [2, 1, 4, 1, 2, 1, 1]
    [2, 1, 4, 1, 2, 1, 1]
    [ri 1 0 8, ri 14 0 8, ri 33 0 8, ri 7 0 8, rf 1 1 11, ri 3 0 8, ri 8 0 8, rf 0 1 8,
     ri 5 0 8, rf 0 1 10, ri 0 0 2]
    [rf 1 0 0]

private theorem cert_check : cert.check relsM46 = true := by
  decide +kernel

/-- Census entry ID 46 `m016(-2,3)` fails `UniqueProds`. -/
theorem not_uniqueProds : ¬ UniqueProds CensusGroup46 :=
  Proof.NonUPCert.sound relsM46 cert cert_check

end Classify.Data.M46
end
