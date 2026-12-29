/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `m46_u63_univ2`
-/

satlift_prep M46U63 "m46_u63_univ2"
  "data/satlift/m46_u63_univ2.cnf"
  "data/satlift/m46_u63_univ2.lrat"
  ".lake/build/satlift_shards/m46_u63_univ2"
  2 2000 100 6000
