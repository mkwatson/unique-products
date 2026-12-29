/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `m100_b4_univ2`
-/

satlift_prep M220B4 "m100_b4_univ2"
  "data/satlift/m100_b4_univ2.cnf"
  "data/satlift/m100_b4_univ2.lrat"
  ".lake/build/satlift_shards/m100_b4_univ2"
  12 5000 1000 15000
