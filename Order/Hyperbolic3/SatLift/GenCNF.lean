/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.Encode
public import Order.Hyperbolic3.SatLift.Instances

@[expose] public section

/-!
# Executable CNF Generator for SHA-256 Parity Verification

Generates DIMACS `.cnf` files directly from `SatLift.Encode.encodeUniv2CNF` and
`SatLift.Encode.encodeF2CNF` on all ten hyperbolic 3-manifold SAT instances.
-/

open SatLift.Encode SatLift.Instances

/-- Emit one `univ2` instance CNF to `<dir>/<tag>.cnf`. -/
def emitUniv2 {P : Nat} (dir : System.FilePath) (tag : String)
    (gA gB : Mat2 P) (words : List String) : IO Unit := do
  let elems := words.map (evalStrMat gA gB)
  let (nv, cls) := encodeUniv2CNF elems
  let out := dir / s!"{tag}.cnf"
  writeDimacs out nv cls
  IO.println s!"{tag}: elems={elems.length} vars={nv} clauses={cls.length}"

/-- Emit one `f2` instance CNF to `<dir>/<tag>.cnf`. -/
def emitF2 {P : Nat} (dir : System.FilePath) (tag : String)
    (gA gB : Mat2 P) (wordsL wordsR : List String) : IO Unit := do
  let elemsL := wordsL.map (evalStrMat gA gB)
  let elemsR := wordsR.map (evalStrMat gA gB)
  let (nv, cls) := encodeF2CNF elemsL elemsR
  let out := dir / s!"{tag}.cnf"
  writeDimacs out nv cls
  IO.println s!"{tag}: elems={elemsL.length}x{elemsR.length} vars={nv} clauses={cls.length}"

/-- CLI entry point: `gen_cnf <outDir>`. -/
def main (args : List String) : IO Unit := do
  let dir : System.FilePath := match args with
    | d :: _ => d
    | [] => "generated_cnf"
  IO.FS.createDirAll dir
  let b4 := freeBallStr 4
  emitUniv2 dir "m159_b4_univ2" repM159A repM159B b4
  emitUniv2 dir "m100_b4_univ2" repM220A repM220B b4
  emitUniv2 dir "s297_b4_univ2" repS297A repS297B b4
  emitUniv2 dir "m46_u63_univ2" repM46A repM46B wordsM46U63
  emitUniv2 dir "m159_u160_univ2" repM159A repM159B wordsM159U160
  emitUniv2 dir "s297_u335_univ2" repS297A repS297B wordsS297U335
  emitF2 dir "m46_diff173_f2" repM46A repM46B wordsM46DiffL wordsM46DiffR
  emitF2 dir "m3_diff101x277_f2" repM3A repM3B wordsM3DiffL wordsM3DiffR
  emitUniv2 dir "m96_u79_univ2" repM96A repM96B wordsM96U79
  emitUniv2 dir "m96_b4_univ2" repM96A repM96B b4
