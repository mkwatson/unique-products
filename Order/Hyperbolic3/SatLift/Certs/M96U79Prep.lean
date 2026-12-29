/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.BvsDriver

/-!
# Sharded SAT Certificate Prep: `m96_u79_univ2`
-/

satlift_prep M96U79 "m96_u79_univ2"
  "data/satlift/m96_u79_univ2.cnf"
  "data/satlift/m96_u79_univ2.lrat"
  ".lake/build/satlift_shards/m96_u79_univ2"
  2 2000 100 6000
