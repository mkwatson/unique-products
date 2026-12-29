/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.SoundnessBase
public import Order.Hyperbolic3.SatLift.SoundnessUniv2
public import Order.Hyperbolic3.SatLift.SoundnessF2

/-!
# Soundness Barrel for `encodeUniv2CNF`, `encodeF2CNF`, and Ternary Reduction

Re-exports Theorems 1–3 (`encodeUniv2CNF_sound`, `encodeF2CNF_sound`, and
`ternary_charZero_unit_reduces_zmod2`) from `SatLift.SoundnessBase`, `SatLift.SoundnessUniv2`,
and `SatLift.SoundnessF2`.
-/
