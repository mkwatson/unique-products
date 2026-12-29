/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `m3_diff101x277_f2`
-/

satlift_prep M3Diff101x277 "m3_diff101x277_f2"
  "data/satlift/m3_diff101x277_f2.cnf"
  "data/satlift/m3_diff101x277_f2.lrat"
  ".lake/build/satlift_shards/m3_diff101x277_f2"
  12 5000 1000 15000
