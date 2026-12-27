/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.H4ProofA
public import Order.Units.CharZero.H4ProofB
public import Order.Units.CharZero.H4ProofC
public import Order.Units.CharZero.H4ProofD

/-!
# Certificate Data for `H4 = F(3, 4)`

This data module isolates the compact finite certificates used by `Units0.H4`:
* `h4WitnessA` (size `27`) and `h4WitnessB` (size `17`): an explicit non-unique-product pair inside
  `H4.h4Ball 3`, certifying `¬ UniqueProds H4`.
* `h4Ball2ProdsTree`: balanced `BinTree H4` of the `273` distinct products in
  `H4.h4Ball 2 * H4.h4Ball 2`.
* `h4Ball2ProofTree`: a trimmed `724`-step pure-RUP balanced `BinTree` LRAT proof
  certifying unsatisfiability of `encodeUniv2Tree` on `H4.h4Ball 2`.
-/

@[expose] public section

namespace Units0.Proved.H4Data

open Units0 Units0.Proved.KernelLRAT

/-- Left factor (`27` elements in `H4.h4Ball 3`) of a non-unique-product pair in `H4`. -/
def h4WitnessA : List H4 := [
  ⟨false, 1, 0, 0⟩, ⟨false, -1, 0, 0⟩, ⟨false, 0, 1, 0⟩,
  ⟨true, 0, 0, 1⟩, ⟨false, 1, 0, 1⟩, ⟨false, 0, 1, 1⟩,
  ⟨false, 0, -1, 1⟩, ⟨true, -2, 0, 0⟩, ⟨true, -1, 1, 0⟩,
  ⟨true, -1, 1, -2⟩, ⟨true, -1, -1, 2⟩, ⟨true, 0, -2, 0⟩,
  ⟨true, 0, 0, -2⟩, ⟨false, 1, 0, -1⟩, ⟨false, -1, 0, -1⟩,
  ⟨false, 0, -1, -1⟩, ⟨true, 1, -1, -1⟩, ⟨true, -2, 0, -1⟩,
  ⟨true, -1, 1, -1⟩, ⟨true, -1, -1, -1⟩, ⟨true, -1, 1, -3⟩,
  ⟨true, -1, -1, 1⟩, ⟨false, 2, -1, 0⟩, ⟨false, 0, -1, 2⟩,
  ⟨false, 1, -2, 0⟩, ⟨false, 1, 0, 2⟩, ⟨false, 1, -2, -2⟩
]

/-- Right factor (`17` elements in `H4.h4Ball 3`) of a non-unique-product pair in `H4`. -/
def h4WitnessB : List H4 := [
  ⟨true, 0, 0, -1⟩, ⟨false, 1, 0, 0⟩, ⟨false, -1, 0, 0⟩,
  ⟨false, 0, 1, 0⟩, ⟨false, 0, -1, 0⟩, ⟨true, 0, 0, 1⟩,
  ⟨false, 1, 0, 1⟩, ⟨false, -1, 0, 1⟩, ⟨false, 0, 1, 1⟩,
  ⟨false, 0, -1, 1⟩, ⟨true, -2, 0, 0⟩, ⟨true, -1, -1, 0⟩,
  ⟨true, 1, -1, -2⟩, ⟨true, -1, -1, 2⟩, ⟨true, 0, -2, 0⟩,
  ⟨true, -2, 0, -1⟩, ⟨false, -2, 1, -4⟩
]

/-- Product-fibre subtree `0`. -/
def h4Ball2ProdsG0 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, 0, 0, 0⟩) (.leaf ⟨true, 0, 0, 0⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨true, 0, 0, -1⟩) (.leaf ⟨false, 1, 0, 0⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨false, -1, 0, 0⟩) (.leaf ⟨false, 0, 1, 0⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨false, 0, -1, 0⟩) (.leaf ⟨false, 0, 0, 1⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨true, 1, 0, 0⟩) (.leaf ⟨true, -1, 0, 0⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨true, 0, 1, 0⟩) (.leaf ⟨true, 0, -1, 0⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, 0, 0, -1⟩) (.leaf ⟨true, 1, 0, -1⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨true, -1, 0, -1⟩) (.leaf ⟨true, 0, 1, -1⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨true, 0, -1, -1⟩) (.leaf ⟨false, 2, 0, 0⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨false, 1, 1, 0⟩) (.leaf ⟨false, 1, -1, 0⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, -2, 0, 0⟩) (.leaf ⟨false, -1, 1, 0⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨false, -1, -1, 0⟩) (.leaf ⟨false, 1, 1, 2⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨false, -1, 1, -2⟩) (.leaf ⟨false, 0, 2, 0⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨false, 1, -1, -2⟩) (.leaf ⟨false, -1, -1, 2⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `1`. -/
def h4Ball2ProdsG1 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, 0, -2, 0⟩) (.leaf ⟨true, 0, 0, 1⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨false, 1, 0, 1⟩) (.leaf ⟨false, -1, 0, 1⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨false, 0, 1, 1⟩) (.leaf ⟨false, 0, -1, 1⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨true, 2, 0, 0⟩) (.leaf ⟨true, 1, 1, 0⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨true, 1, -1, 0⟩) (.leaf ⟨true, -2, 0, 0⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨true, -1, 1, 0⟩) (.leaf ⟨true, -1, -1, 0⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨true, 1, 1, 2⟩) (.leaf ⟨true, -1, 1, -2⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨true, 0, 2, 0⟩) (.leaf ⟨true, 1, -1, -2⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨true, -1, -1, 2⟩) (.leaf ⟨true, 0, -2, 0⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨true, 0, 0, -2⟩) (.leaf ⟨false, 1, 0, -1⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, -1, 0, -1⟩) (.leaf ⟨false, 0, 1, -1⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨false, 0, -1, -1⟩) (.leaf ⟨true, 2, 0, -1⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨true, 1, 1, -1⟩) (.leaf ⟨true, 1, -1, -1⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨true, -2, 0, -1⟩) (.leaf ⟨true, -1, 1, -1⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `2`. -/
def h4Ball2ProdsG2 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨true, -1, -1, -1⟩) (.leaf ⟨true, 1, 1, 1⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨true, -1, 1, -3⟩) (.leaf ⟨true, 0, 2, -1⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨true, 1, -1, -3⟩) (.leaf ⟨true, -1, -1, 1⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨true, 0, -2, -1⟩) (.leaf ⟨false, 3, 0, 0⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨false, 2, 1, 0⟩) (.leaf ⟨false, 2, -1, 0⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨false, 2, 1, 2⟩) (.leaf ⟨false, 0, 1, -2⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, 1, 2, 0⟩) (.leaf ⟨false, 2, -1, -2⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨false, 0, -1, 2⟩) (.leaf ⟨false, 1, -2, 0⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨false, -3, 0, 0⟩) (.leaf ⟨false, -2, 1, 0⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨false, -2, -1, 0⟩) (.leaf ⟨false, 0, 1, 2⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, -2, 1, -2⟩) (.leaf ⟨false, -1, 2, 0⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨false, 0, -1, -2⟩) (.leaf ⟨false, -2, -1, 2⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨false, -1, -2, 0⟩) (.leaf ⟨false, 2, 1, 4⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨false, 1, 2, 2⟩) (.leaf ⟨false, 1, 0, 2⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `3`. -/
def h4Ball2ProdsG3 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, -2, 1, -4⟩) (.leaf ⟨false, -1, 2, -2⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨false, -1, 0, -2⟩) (.leaf ⟨false, 1, 2, 4⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨false, -1, 2, -4⟩) (.leaf ⟨false, 0, 3, 0⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨false, 2, -1, -4⟩) (.leaf ⟨false, 1, 0, -2⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨false, 1, -2, -2⟩) (.leaf ⟨false, -2, -1, 4⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨false, -1, 0, 2⟩) (.leaf ⟨false, -1, -2, 2⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, 1, -2, -4⟩) (.leaf ⟨false, -1, -2, 4⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨false, 0, -3, 0⟩) (.leaf ⟨false, 0, 0, 2⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨true, 1, 0, 1⟩) (.leaf ⟨true, -1, 0, 1⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨true, 0, 1, 1⟩) (.leaf ⟨true, 0, -1, 1⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, 2, 0, 1⟩) (.leaf ⟨false, 1, 1, 1⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨false, 1, -1, 1⟩) (.leaf ⟨false, -2, 0, 1⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨false, -1, 1, 1⟩) (.leaf ⟨false, -1, -1, 1⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨false, 1, 1, 3⟩) (.leaf ⟨false, -1, 1, -1⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `4`. -/
def h4Ball2ProdsG4 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, 0, 2, 1⟩) (.leaf ⟨false, 1, -1, -1⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨false, -1, -1, 3⟩) (.leaf ⟨false, 0, -2, 1⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨true, 3, 0, 0⟩) (.leaf ⟨true, 2, 1, 0⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨true, 2, -1, 0⟩) (.leaf ⟨true, 2, 1, 2⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨true, 0, 1, -2⟩) (.leaf ⟨true, 1, 2, 0⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨true, 2, -1, -2⟩) (.leaf ⟨true, 0, -1, 2⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨true, 1, -2, 0⟩) (.leaf ⟨true, -3, 0, 0⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨true, -2, 1, 0⟩) (.leaf ⟨true, -2, -1, 0⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨true, 0, 1, 2⟩) (.leaf ⟨true, -2, 1, -2⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨true, -1, 2, 0⟩) (.leaf ⟨true, 0, -1, -2⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨true, -2, -1, 2⟩) (.leaf ⟨true, -1, -2, 0⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨true, 2, 1, 4⟩) (.leaf ⟨true, 1, 2, 2⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨true, 1, 0, 2⟩) (.leaf ⟨true, -2, 1, -4⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨true, -1, 2, -2⟩) (.leaf ⟨true, -1, 0, -2⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `5`. -/
def h4Ball2ProdsG5 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨true, 1, 2, 4⟩) (.leaf ⟨true, -1, 2, -4⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨true, 0, 3, 0⟩) (.leaf ⟨true, 2, -1, -4⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨true, 1, 0, -2⟩) (.leaf ⟨true, 1, -2, -2⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨true, -2, -1, 4⟩) (.leaf ⟨true, -1, 0, 2⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨true, -1, -2, 2⟩) (.leaf ⟨true, 1, -2, -4⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨true, -1, -2, 4⟩) (.leaf ⟨true, 0, -3, 0⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, 0, 0, -2⟩) (.leaf ⟨false, 2, 0, -1⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨false, 1, 1, -1⟩) (.leaf ⟨false, -2, 0, -1⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨false, -1, -1, -1⟩) (.leaf ⟨false, -1, 1, -3⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨false, 0, 2, -1⟩) (.leaf ⟨false, 1, -1, -3⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, 0, -2, -1⟩) (.leaf ⟨true, 3, 0, -1⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨true, 2, 1, -1⟩) (.leaf ⟨true, 2, -1, -1⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨true, 2, 1, 1⟩) (.leaf ⟨true, 0, 1, -3⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨true, 1, 2, -1⟩) (.leaf ⟨true, 2, -1, -3⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `6`. -/
def h4Ball2ProdsG6 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨true, 1, -2, -1⟩) (.leaf ⟨true, -3, 0, -1⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨true, -2, 1, -1⟩) (.leaf ⟨true, -2, -1, -1⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨true, -2, 1, -3⟩) (.leaf ⟨true, -1, 2, -1⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨true, 0, -1, -3⟩) (.leaf ⟨true, -2, -1, 1⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨true, -1, -2, -1⟩) (.leaf ⟨true, 2, 1, 3⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨true, 1, 2, 1⟩) (.leaf ⟨true, -2, 1, -5⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨true, -1, 2, -3⟩) (.leaf ⟨true, -1, 0, -3⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨true, 1, 2, 3⟩) (.leaf ⟨true, -1, 2, -5⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨true, 0, 3, -1⟩) (.leaf ⟨true, 2, -1, -5⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨true, 1, 0, -3⟩) (.leaf ⟨true, 1, -2, -3⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨true, -2, -1, 3⟩) (.leaf ⟨true, -1, -2, 1⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨true, 1, -2, -5⟩) (.leaf ⟨true, -1, -2, 3⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨true, 0, -3, -1⟩) (.leaf ⟨false, 4, 0, 0⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨false, 3, 1, 0⟩) (.leaf ⟨false, 3, -1, 0⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `7`. -/
def h4Ball2ProdsG7 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, 3, 1, 2⟩) (.leaf ⟨false, 1, 1, -2⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨false, 2, 2, 0⟩) (.leaf ⟨false, 3, -1, -2⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨false, 1, -1, 2⟩) (.leaf ⟨false, 2, -2, 0⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨false, 3, 1, 4⟩) (.leaf ⟨false, 2, 2, 2⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨false, 2, 0, 2⟩) (.leaf ⟨false, -1, 1, -4⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨false, 0, 2, -2⟩) (.leaf ⟨false, 2, 2, 4⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, 0, 2, -4⟩) (.leaf ⟨false, 1, 3, 0⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨false, 3, -1, -4⟩) (.leaf ⟨false, 2, 0, -2⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨false, 2, -2, -2⟩) (.leaf ⟨false, -1, -1, 4⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨false, 0, -2, 2⟩) (.leaf ⟨false, 2, -2, -4⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, 0, -2, 4⟩) (.leaf ⟨false, 1, -3, 0⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨false, -4, 0, 0⟩) (.leaf ⟨false, -3, 1, 0⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨false, -3, -1, 0⟩) (.leaf ⟨false, -1, 1, 2⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨false, -3, 1, -2⟩) (.leaf ⟨false, -2, 2, 0⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `8`. -/
def h4Ball2ProdsG8 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, -1, -1, -2⟩) (.leaf ⟨false, -3, -1, 2⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨false, -2, -2, 0⟩) (.leaf ⟨false, 1, 1, 4⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨false, 0, 2, 2⟩) (.leaf ⟨false, -3, 1, -4⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨false, -2, 2, -2⟩) (.leaf ⟨false, -2, 0, -2⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨false, 0, 2, 4⟩) (.leaf ⟨false, -2, 2, -4⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨false, -1, 3, 0⟩) (.leaf ⟨false, 1, -1, -4⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, 0, -2, -2⟩) (.leaf ⟨false, -3, -1, 4⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨false, -2, 0, 2⟩) (.leaf ⟨false, -2, -2, 2⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨false, 0, -2, -4⟩) (.leaf ⟨false, -2, -2, 4⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨false, -1, -3, 0⟩) (.leaf ⟨false, 3, 1, 6⟩)
  let p10 : BinTree H4 := .node (.leaf ⟨false, 2, 0, 4⟩) (.leaf ⟨false, 2, 2, 6⟩)
  let p11 : BinTree H4 := .node (.leaf ⟨false, 1, 3, 2⟩) (.leaf ⟨false, -3, 1, -6⟩)
  let p12 : BinTree H4 := .node (.leaf ⟨false, -2, 0, -4⟩) (.leaf ⟨false, -2, 2, -6⟩)
  let p13 : BinTree H4 := .node (.leaf ⟨false, -1, 3, -2⟩) (.leaf ⟨false, 2, 2, 8⟩)
  let l := (.node (.node p0 (.node p1 p2)) (.node (.node p3 p4) (.node p5 p6)))
  let r := (.node (.node p7 (.node p8 p9)) (.node (.node p10 p11) (.node p12 p13)))
  .node l r

/-- Product-fibre subtree `9`. -/
def h4Ball2ProdsG9 : BinTree H4 :=
  let p0 : BinTree H4 := .node (.leaf ⟨false, 1, 3, 4⟩) (.leaf ⟨false, -2, 2, -8⟩)
  let p1 : BinTree H4 := .node (.leaf ⟨false, -1, 3, -4⟩) (.leaf ⟨false, 1, 3, 6⟩)
  let p2 : BinTree H4 := .node (.leaf ⟨false, -1, 3, -6⟩) (.leaf ⟨false, 0, 4, 0⟩)
  let p3 : BinTree H4 := .node (.leaf ⟨false, 3, -1, -6⟩) (.leaf ⟨false, 2, 0, -4⟩)
  let p4 : BinTree H4 := .node (.leaf ⟨false, 2, -2, -6⟩) (.leaf ⟨false, 1, -3, -2⟩)
  let p5 : BinTree H4 := .node (.leaf ⟨false, -3, -1, 6⟩) (.leaf ⟨false, -2, 0, 4⟩)
  let p6 : BinTree H4 := .node (.leaf ⟨false, -2, -2, 6⟩) (.leaf ⟨false, -1, -3, 2⟩)
  let p7 : BinTree H4 := .node (.leaf ⟨false, 2, -2, -8⟩) (.leaf ⟨false, 1, -3, -4⟩)
  let p8 : BinTree H4 := .node (.leaf ⟨false, -2, -2, 8⟩) (.leaf ⟨false, -1, -3, 4⟩)
  let p9 : BinTree H4 := .node (.leaf ⟨false, 1, -3, -6⟩) (.leaf ⟨false, -1, -3, 6⟩)
  let p10 : BinTree H4 := .leaf ⟨false, 0, -4, 0⟩
  let l := (.node (.node p0 p1) (.node p2 (.node p3 p4)))
  let r := (.node (.node p5 (.node p6 p7)) (.node p8 (.node p9 p10)))
  .node l r

/-- Balanced `BinTree` of the `273` distinct products in `H4.h4Ball 2 * H4.h4Ball 2`. -/
def h4Ball2ProdsTree : BinTree H4 :=
  let l1 := .node h4Ball2ProdsG0 h4Ball2ProdsG1
  let l2 := .node h4Ball2ProdsG2 (.node h4Ball2ProdsG3 h4Ball2ProdsG4)
  let r1 := .node h4Ball2ProdsG5 h4Ball2ProdsG6
  let r2 := .node h4Ball2ProdsG7 (.node h4Ball2ProdsG8 h4Ball2ProdsG9)
  .node (.node l1 l2) (.node r1 r2)

/-- Trimmed `724`-step pure-RUP balanced `BinTree` LRAT proof certifying
unsatisfiability of `encodeUniv2Tree` on `H4.h4Ball 2`. -/
def h4Ball2ProofTree : BinTree TreeAction :=
  .node (.node h4Ball2ProofTreeA h4Ball2ProofTreeB)
    (.node h4Ball2ProofTreeC h4Ball2ProofTreeD)

end Units0.Proved.H4Data
