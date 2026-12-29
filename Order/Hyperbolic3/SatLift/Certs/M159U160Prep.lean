/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `m159_u160_univ2`
-/

satlift_prep M159U160 "m159_u160_univ2"
  "data/satlift/m159_u160_univ2.cnf"
  "data/satlift/m159_u160_univ2.lrat"
  ".lake/build/satlift_shards/m159_u160_univ2"
  4 2000 200 10000
