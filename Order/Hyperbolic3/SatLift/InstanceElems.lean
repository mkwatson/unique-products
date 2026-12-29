/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.Instances

@[expose] public section

/-!
# Named Support Element Matrix Lists for Lifted SAT Certificates

Mathlib-free abbreviations mapping each of the 10 lifted SAT instances to its exact ordered
`List (Mat2 P)` under the verified `SL₂(ℤ/Pℤ)` representation in `SatLift.Instances`.
-/

namespace SatLift.InstanceElems

open SatLift.Instances

/-- `m159(2, 3)` Cayley ball `B(4)` matrix list (`161` elements). -/
def elemsM159B4 : List (Mat2 repM159P) := (freeBallStr 4).map (evalStrMat repM159A repM159B)
/-- `m100(2, 3)` Cayley ball `B(4)` matrix list (`161` elements). -/
def elemsM220B4 : List (Mat2 repM220P) := (freeBallStr 4).map (evalStrMat repM220A repM220B)
/-- `s297(-1, 3)` Cayley ball `B(4)` matrix list (`161` elements). -/
def elemsS297B4 : List (Mat2 repS297P) := (freeBallStr 4).map (evalStrMat repS297A repS297B)
/-- `m017(-4, 3)` Cayley ball `B(4)` matrix list (`161` elements). -/
def elemsM96B4 : List (Mat2 repM96P) := (freeBallStr 4).map (evalStrMat repM96A repM96B)
/-- `m016(-2, 3)` symmetric witness closure `U` matrix list (`63` elements). -/
def elemsM46U63 : List (Mat2 repM46P) := wordsM46U63.map (evalStrMat repM46A repM46B)
/-- `m159(2, 3)` symmetric witness closure `U` matrix list (`160` elements). -/
def elemsM159U160 : List (Mat2 repM159P) := wordsM159U160.map (evalStrMat repM159A repM159B)
/-- `s297(-1, 3)` symmetric witness closure `U` matrix list (`335` elements). -/
def elemsS297U335 : List (Mat2 repS297P) := wordsS297U335.map (evalStrMat repS297A repS297B)
/-- `m017(-4, 3)` symmetric witness closure `U` matrix list (`79` elements). -/
def elemsM96U79 : List (Mat2 repM96P) := wordsM96U79.map (evalStrMat repM96A repM96B)
/-- `m016(-2, 3)` left difference set `A⁻¹A` matrix list (`173` elements). -/
def elemsM46DiffL : List (Mat2 repM46P) := wordsM46DiffL.map (evalStrMat repM46A repM46B)
/-- `m016(-2, 3)` right difference set `BB⁻¹` matrix list (`173` elements). -/
def elemsM46DiffR : List (Mat2 repM46P) := wordsM46DiffR.map (evalStrMat repM46A repM46B)
/-- `m003(-4, 3)` left difference set `A⁻¹A` matrix list (`101` elements). -/
def elemsM3DiffL : List (Mat2 repM3P) := wordsM3DiffL.map (evalStrMat repM3A repM3B)
/-- `m003(-4, 3)` right difference set `BB⁻¹` matrix list (`277` elements). -/
def elemsM3DiffR : List (Mat2 repM3P) := wordsM3DiffR.map (evalStrMat repM3A repM3B)

end SatLift.InstanceElems
