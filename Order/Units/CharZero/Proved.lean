/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.Promislow
public import Order.Units.CharZero.Murray
public import Order.Units.CharZero.Handshake
public import Order.Units.CharZero.Lefschetz
public import Order.Units.CharZero.H4
public import Order.Units.CharZero.SignedUnitLRAT

/-!
# Certified Barrel Module for `Units0`

Re-exports all 15 certified headline theorems in `namespace Units0.Proved`:
* Promislow's group: `promislow_torsionFree`, `abSymmetric_unit_gardamDual_mul`,
  `murray_no_nontrivial_unit_charZero`.
* Characteristic-zero signed-handshake, finite-order, and Lefschetz obstructions:
  `selfPaired_signedHandshake_obstruction_charZero`,
  `selfPaired_signedHandshake_no_nontrivial_unit_charZero`,
  `twoGraph_signedHandshake_rootException_obstruction`,
  `finiteOrder_unit_trivial_of_trivialIdempotents_charZero`,
  `lefschetz_nontrivialUnit_fixed_support`.
* The torsion-free non-UP group `H4 = F(3, 4)` and certified signed-unit LRAT pipeline:
  `h4_torsionFree`, `h4_not_uniqueProds`, `h4_no_Z3_embedding`, `h4_no_promislow_embedding`,
  `h4_ball2_unit_free`, `no_signedUnit_of_lrat`, `checkSignedUnit_sound`.
-/
