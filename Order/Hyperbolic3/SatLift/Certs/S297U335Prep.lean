/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `s297_u335_univ2`
-/

satlift_prep S297U335 "s297_u335_univ2"
  "data/satlift/s297_u335_univ2.cnf"
  "data/satlift/s297_u335_univ2.lrat"
  ".lake/build/satlift_shards/s297_u335_univ2"
  20 5000 1000 15000
