/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `m46_diff173_f2`
-/

satlift_prep M46Diff173 "m46_diff173_f2"
  "data/satlift/m46_diff173_f2.cnf"
  "data/satlift/m46_diff173_f2.lrat"
  ".lake/build/satlift_shards/m46_diff173_f2"
  12 2000 200 10000
