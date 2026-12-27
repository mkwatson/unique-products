/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Orbit
public import Order.Hyperbolic3.Q7.ReduceC
public import Order.Hyperbolic3.Q7.Cover.All

/-!
# Depth-2 peak-freeness of `q7Group` (Theorem 6)

Combines the Klein-orbit normalizer reduction (`Depth1.Orbit.reduce_to_C`), the algebraic
symmetry reduction at `g = C` (`Depth1.ReduceC.reduce_bad_at_C`), and the 64-shard kernel-verified
4D cover certificate (`Depth1.Cover.All.rootBox_closed`) to establish
`IsDepthPeakFree (sl2Pairing q7Group) 2`.
-/

@[expose] public section

namespace Depth1.DepthTwo

open UPMech Depth1

/-- **Theorem 6 (Depth-2 peak-freeness)**: `q7Group` satisfies depth-2 peak-freeness for the
standard `SL(2, ℂ)` pairing. -/
theorem q7Group_depthTwo_peakFree :
    IsDepthPeakFree (sl2Pairing q7Group) 2 :=
  Orbit.reduce_to_C (ReduceC.reduce_bad_at_C Cover.All.rootBox_closed)

end Depth1.DepthTwo
end
