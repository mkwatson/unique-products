/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson

Untrusted `meta` preprocessing for the verbatim `BVS` kernel LRAT checker from
`tejasvi/native-trust` (`addons/bvs`, Apache-2.0).
-/
module

public import Lean
public import Std.Tactic.BVDecide.LRAT.Actions

public meta section

/-!
# Streaming DIMACS CNF and Text LRAT Parser + Backward Trimmer (Untrusted `meta` Code)

Reads large DIMACS `.cnf` and text `.lrat` files line-by-line, trims unreachable steps backward
from the first empty clause, and annotates unit hints for `BVS.chkUR`. All output enters Lean
only through kernel-checked `Eq.refl true` proofs.
-/

namespace SatLift.Parser

open Std.Tactic.BVDecide

/-- Parse signed/unsigned integers separated by ASCII whitespace from a line. -/
def parseIntsLine (s : String) : Array Int := Id.run do
  let bytes := s.toUTF8
  let n := bytes.size
  let mut out : Array Int := #[]
  let mut i := 0
  while i < n do
    let b := bytes.get! i
    if b ≤ 32 then
      i := i + 1
    else if b == 99 || b == 112 || b == 100 then
      return out
    else
      let mut neg := false
      if b == 45 then
        neg := true
        i := i + 1
      let mut acc : Nat := 0
      let mut hasDigit := false
      while i < n do
        let c := bytes.get! i
        if 48 ≤ c && c ≤ 57 then
          acc := acc * 10 + (c.toNat - 48)
          hasDigit := true
          i := i + 1
        else
          break
      if hasDigit then
        let v : Int := if neg then -(acc : Int) else (acc : Int)
        out := out.push v
      else
        i := i + 1
  return out

/-- Parse a DIMACS CNF file into `Array (List (Nat × Bool))` (0-indexed vars) and `maxVar + 1`. -/
def readDIMACS (path : String) : IO (Array (List (Nat × Bool)) × Nat) := do
  let h ← IO.FS.Handle.mk path .read
  let mut clauses : Array (List (Nat × Bool)) := #[]
  let mut cur : Array (Nat × Bool) := #[]
  let mut maxVar : Nat := 0
  while true do
    let line ← h.getLine
    if line.isEmpty then break
    let b0 := line.toUTF8.get! 0
    if b0 == 99 || b0 == 112 || b0 == 37 || b0 == 10 || b0 == 13 then
      continue
    let nums := parseIntsLine line
    for x in nums do
      if x == 0 then
        clauses := clauses.push cur.toList
        cur := #[]
      else
        let v := x.natAbs - 1
        if v + 1 > maxVar then maxVar := v + 1
        cur := cur.push (v, x > 0)
  if !cur.isEmpty then
    clauses := clauses.push cur.toList
  return (clauses, maxVar)

/-- Check if an LRAT line is a deletion line (`<id> d ...`). -/
def isDelLine (s : String) : Bool := Id.run do
  let bytes := s.toUTF8
  let n := bytes.size
  let mut i := 0
  while i < n && bytes.get! i ≤ 32 do i := i + 1
  while i < n && bytes.get! i > 32 do i := i + 1
  while i < n && bytes.get! i ≤ 32 do i := i + 1
  return i < n && bytes.get! i == 100

/-- Parse one non-deletion LRAT line: returns `(id, litsDIMACS, hints)`. -/
def parseLratAddLine (s : String) : Option (Nat × Array Int × Array Int) := Id.run do
  let bytes := s.toUTF8
  let n := bytes.size
  let mut nums : Array Int := #[]
  let mut i := 0
  while i < n do
    let b := bytes.get! i
    if b ≤ 32 then
      i := i + 1
    else
      let mut neg := false
      if b == 45 then
        neg := true
        i := i + 1
      let mut acc : Nat := 0
      let mut hasDigit := false
      while i < n do
        let c := bytes.get! i
        if 48 ≤ c && c ≤ 57 then
          acc := acc * 10 + (c.toNat - 48)
          hasDigit := true
          i := i + 1
        else
          break
      if hasDigit then
        nums := nums.push (if neg then -(acc : Int) else (acc : Int))
      else
        return none
  if nums.size < 3 then return none
  let id := nums[0]!.toNat
  let mut z1 := 1
  while z1 < nums.size && nums[z1]! != 0 do
    z1 := z1 + 1
  if z1 >= nums.size then return none
  let lits := nums.extract 1 z1
  let mut z2 := z1 + 1
  while z2 < nums.size && nums[z2]! != 0 do
    z2 := z2 + 1
  let hints := nums.extract (z1 + 1) z2
  return some (id, lits, hints)

/-- One reachable trimmed LRAT RUP addition step. -/
structure TrimmedStep where
  origId : Nat
  newId : Nat
  litsDIMACS : Array Int
  clause : List (Nat × Bool)
  hints : Array Nat
  deriving Inhabited

/-- Trimmed, densely renumbered LRAT proof ending at the empty clause. -/
structure TrimmedProof where
  origCount : Nat
  maxVar : Nat
  totalLines : Nat
  totalRup : Nat
  steps : Array TrimmedStep

/-- Stream a text LRAT file in two passes, keeping only RUP steps reachable from the first empty
clause and renumbering them densely `origCount + 1 ..`. -/
def readAndTrimLRAT (lratPath : String) (origCount maxVar0 : Nat) :
    IO (Except String TrimmedProof) := do
  let h1 ← IO.FS.Handle.mk lratPath .read
  let mut rawSteps : Array (Nat × Bool × Array Nat) := #[]
  let mut totalLines := 0
  let mut totalRup := 0
  let mut foundEmpty := false
  let mut ratCount := 0
  while true do
    let line ← h1.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    totalLines := totalLines + 1
    if isDelLine trimmed then continue
    let some (id, lits, hints) := parseLratAddLine trimmed | continue
    totalRup := totalRup + 1
    let mut posHints : Array Nat := #[]
    let mut isRat := false
    for x in hints do
      if x < 0 then isRat := true
      else posHints := posHints.push x.toNat
    if isRat then ratCount := ratCount + 1
    let isEmp := lits.isEmpty
    rawSteps := rawSteps.push (id, isEmp, posHints)
    if isEmp then
      foundEmpty := true
      break
  if !foundEmpty then
    return .error "no empty clause found in LRAT file"
  if ratCount > 0 then
    return .error s!"{ratCount} RAT steps found (RUP-only trimmer)"

  let mut needed : Std.HashSet Nat := {}
  let mut started := false
  for i in [0:rawSteps.size] do
    let (id, isEmp, hints) := rawSteps[rawSteps.size - 1 - i]!
    if !started then
      if isEmp then
        started := true
        needed := needed.insert id
        for x in hints do needed := needed.insert x
    else if needed.contains id then
      for x in hints do needed := needed.insert x
  rawSteps := #[]

  let h2 ← IO.FS.Handle.mk lratPath .read
  let mut ren : Std.HashMap Nat Nat := {}
  for i in [0:origCount] do
    ren := ren.insert (i + 1) (i + 1)
  let mut nextId := origCount + 1
  let mut steps : Array TrimmedStep := #[]
  let mut maxVar := maxVar0
  while true do
    let line ← h2.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty || isDelLine trimmed then continue
    let some (id, lits, hints) := parseLratAddLine trimmed | continue
    if !needed.contains id then continue
    let mut cl : Array (Nat × Bool) := #[]
    for x in lits do
      let v := x.natAbs - 1
      if v + 1 > maxVar then maxVar := v + 1
      cl := cl.push (v, x > 0)
    let mut renHints : Array Nat := #[]
    for x in hints do
      if x < 0 then
        return .error s!"RAT hint {x} in needed step {id}"
      let some hid := ren.get? x.toNat
        | return .error s!"unknown hint id {x} in step {id}"
      renHints := renHints.push hid
    let newId := nextId
    nextId := nextId + 1
    ren := ren.insert id newId
    steps := steps.push {
      origId := id
      newId := newId
      litsDIMACS := lits
      clause := cl.toList
      hints := renHints
    }
    if lits.isEmpty then break
  return .ok { origCount, maxVar, totalLines, totalRup, steps }

/-- Fast O(1)-per-literal hint annotator for `BVS.chkUR` using a byte-array trail. -/
def annotateForBvs (F : Array (List (Nat × Bool))) (tp : TrimmedProof) :
    Except String (Array (List (Nat × Nat)) × Nat) := Id.run do
  let L := F.size
  let N := L + tp.steps.size
  let mut store : Array (List (Nat × Bool)) := Array.mkEmpty (N + 1)
  store := store.push []
  for c in F do store := store.push c
  for s in tp.steps do store := store.push s.clause
  let mut assign : ByteArray := ByteArray.mk (Array.replicate (tp.maxVar + 1) 0)
  let mut trail : Array Nat := #[]
  let mut outHints : Array (List (Nat × Nat)) := Array.mkEmpty tp.steps.size
  let mut totalAnn := 0
  for step in tp.steps do
    for v in trail do
      assign := assign.set! v 0
    trail := #[]
    let mut taut := false
    for (v, b) in step.clause do
      let want : UInt8 := if b then 2 else 1
      let cur := assign.get! v
      if cur == 0 then
        assign := assign.set! v want
        trail := trail.push v
      else if cur != want then
        taut := true
        break
    if taut then
      outHints := outHints.push []
      continue
    let mut ann : Array (Nat × Nat) := #[]
    let mut done := false
    for hid in step.hints do
      if done then break
      let hc := store[hid]!
      let mut sat := false
      let mut hasUn := false
      let mut unV : Nat := 0
      let mut unB : Bool := false
      let mut multiUn := false
      for (v, b) in hc do
        let a := assign.get! v
        if (b && a == 1) || (!b && a == 2) then
          sat := true
          break
        else if a == 0 then
          if !hasUn then
            hasUn := true; unV := v; unB := b
          else if unV != v || unB != b then
            multiUn := true
            break
      if sat || multiUn then continue
      if !hasUn then
        ann := ann.push (hid, 0)
        done := true
      else
        let k := if unB then 2 * unV + 1 else 2 * unV + 2
        ann := ann.push (hid, k)
        let val : UInt8 := if unB then 1 else 2
        assign := assign.set! unV val
        trail := trail.push unV
    if !done then
      return .error s!"BVS annotator: step {step.newId} (orig {step.origId}) did not reach conflict"
    totalAnn := totalAnn + ann.size
    outHints := outHints.push ann.toList
  return .ok (outHints, totalAnn)

end SatLift.Parser
