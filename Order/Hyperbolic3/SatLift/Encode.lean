/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.BvsCNF
public import Std.Data.HashMap.Basic

@[expose] public section

/-!
# Sound SAT CNF Encodings for the Group-Ring Unit Equation

This module defines two executable, purely functional SAT CNF encoders producing `List BVS.Clause`
(0-indexed Boolean variables, matching `SatLift.BvsCNF` and `native-trust/addons/bvs`):

1. `encodeUniv2CNF`: the all-domain two-sided peeled unit encoding (`univ2`).
   Given a list `elems : List Q` of group elements (for instance images under a homomorphism
   `φ : G →* Q` with `Q` finite or discrete), it encodes the necessary support constraints for a
   nontrivial two-sided unit `u * v = 1 = v * u` in `MonoidAlgebra R G` over an arbitrary
   nontrivial semiring `R` without zero divisors:
   * variables `0 .. n - 1` (`x_i`) indicate `u(g_i) ≠ 0`,
   * variables `n .. 2 * n - 1` (`y_j`) indicate `v(g_j) ≠ 0`,
   * cardinality clauses enforce `|supp u| ≥ 2` and `|supp v| ≥ 2`,
   * iterative two-sided peeling eliminates every pair `(i, j)` that is the sole remaining member
     of a non-identity left-right fibre `g_i * g_j = h ≠ 1` or right-left fibre `g_j * g_i = h ≠ 1`,
   * Tseitin variables `p_{ij} ↔ x_i ∧ y_j` are allocated for surviving pairs, while peeled pairs
     emit `¬x_i ∨ ¬y_j`,
   * the identity fibres emit `⋁ p_{ij}`, and every non-identity fibre of size `≥ 2` emits
     no-singleton-true clauses `¬p_k ∨ ⋁_{m ≠ k} p_m` (with binary fibres emitted as
     `(¬p₀ ∨ p₁) ∧ (p₀ ∨ ¬p₁)`).

2. `encodeF2CNF`: the exact `𝔽₂` (and ternary characteristic-0) two-sided unit encoding (`f2`).
   Given left and right support lists `elemsL elemsR : List Q`, it allocates Tseitin variables
   `p_{ij} ↔ x_i ∧ y_j` for all pairs `(i, j)` and enforces:
   * `|supp u| ≥ 2` and `|supp v| ≥ 2`,
   * odd augmentation `⨁ x_i = 1` and `⨁ y_j = 1`,
   * exact mod-2 fibre parity `⨁_{(i,j) ∈ F(h)} p_{ij} = δ_{h, 1}` on both left-right and
     right-left fibres via Tseitin XOR chains.

Both encoders preserve exact first-seen insertion order of fibres so that `toDimacs` reproduces
the release `.cnf` files byte-for-byte.
-/

namespace SatLift.Encode

open BVS

universe u v

/-- Insertion-ordered grouping table mapping keys `Q` to arrays of values `α`. -/
structure OrderedGroups (Q : Type u) (α : Type v) [BEq Q] [Hashable Q] where
  /-- Index lookup from key to position in `buckets`. -/
  idxMap : Std.HashMap Q Nat
  /-- Buckets in exact first-seen key insertion order. -/
  buckets : Array (Q × Array α)

namespace OrderedGroups

/-- Empty insertion-ordered grouping table. -/
def empty {Q : Type u} {α : Type v} [BEq Q] [Hashable Q] : OrderedGroups Q α :=
  { idxMap := {}, buckets := #[] }

/-- Append `val` to the bucket of `key`, creating a new bucket at the end if `key` is unseen. -/
def push {Q : Type u} {α : Type v} [BEq Q] [Hashable Q] (g : OrderedGroups Q α) (key : Q)
    (val : α) : OrderedGroups Q α :=
  match g.idxMap[key]? with
  | some idx =>
    if h : idx < g.buckets.size then
      let (k, vs) := g.buckets[idx]
      { g with buckets := g.buckets.set idx (k, vs.push val) h }
    else g
  | none =>
    let idx := g.buckets.size
    { idxMap := g.idxMap.insert key idx
      buckets := g.buckets.push (key, #[val]) }

/-- Look up the bucket associated with `key`, if present. -/
def get? {Q : Type u} {α : Type v} [BEq Q] [Hashable Q] (g : OrderedGroups Q α) (key : Q) :
    Option (Array α) :=
  match g.idxMap[key]? with
  | some idx => (g.buckets[idx]?).map Prod.snd
  | none => none

end OrderedGroups

/-- Emit cardinality-at-least-2 clauses on a list of 0-indexed variable IDs `vs`:
`⋁ vs` together with `¬v_k ∨ ⋁_{m ≠ k} v_m` for every `k`. -/
def atLeastTwoClauses (vs : Array Nat) : Array BVS.Clause := Id.run do
  let mut out : Array BVS.Clause := Array.mkEmpty (vs.size + 1)
  out := out.push (vs.toList.map fun v => (v, true))
  for idx in [0:vs.size] do
    let mut cl : Array (Nat × Bool) := Array.mkEmpty vs.size
    cl := cl.push (vs[idx]!, false)
    for k in [0:vs.size] do
      if k != idx then
        cl := cl.push (vs[k]!, true)
    out := out.push cl.toList
  return out

/-- One pass of singleton non-identity fibre peeling over a table of fibres. -/
def peelPass {Q : Type u} [One Q] [DecidableEq Q] (n : Nat) (alive : Array Bool)
    (fibs : Array (Q × Array (Nat × Nat))) : Array Bool × Bool := Id.run do
  let mut al := alive
  let mut changed := false
  for (h, pairs) in fibs do
    if h ≠ (1 : Q) then
      let mut cnt := 0
      let mut lastI := 0
      let mut lastJ := 0
      for (i, j) in pairs do
        if al[i * n + j]! then
          cnt := cnt + 1
          lastI := i
          lastJ := j
      if cnt == 1 then
        al := al.set! (lastI * n + lastJ) false
        changed := true
  return (al, changed)

/-- Iterated two-sided peeling with explicit structural fuel (`fuel = n * n` suffices to reach
the exact fixed point, while any `fuel` preserves soundness). -/
def peelLoop {Q : Type u} [One Q] [DecidableEq Q] (n : Nat)
    (lr rl : Array (Q × Array (Nat × Nat))) : Nat → Array Bool → Array Bool
  | 0, alive => alive
  | fuel + 1, alive =>
    let (al1, ch1) := peelPass n alive lr
    let (al2, ch2) := peelPass n al1 rl
    if ch1 || ch2 then peelLoop n lr rl fuel al2 else al2

/-- Emit fibre clauses for `univ2` from one post-peeling fibre table (`lr2` or `rl2`):
first the identity fibre `⋁ vs` (if present), then for every non-identity fibre with `|vs| ≥ 2`
the no-singleton-true clauses (with `|vs| = 2` emitted as `(¬v₀ ∨ v₁) ∧ (v₀ ∨ ¬v₁)`). -/
def emitUniv2Fibres {Q : Type u} [One Q] [DecidableEq Q] [Hashable Q]
    (fibs : OrderedGroups Q Nat) (acc : Array BVS.Clause) : Array BVS.Clause :=
  let out0 := match fibs.get? (1 : Q) with
    | some vs => acc.push (vs.toList.map fun v => (v, true))
    | none => acc
  fibs.buckets.foldl (init := out0) fun out (h, vs) =>
    if h ≠ (1 : Q) then
      if vs.size == 2 then
        let v0 := vs[0]!
        let v1 := vs[1]!
        (out.push [(v0, false), (v1, true)]).push [(v0, true), (v1, false)]
      else if vs.size > 2 then
        Nat.fold vs.size (init := out) fun k hk out' =>
          let cl := Nat.fold vs.size (init := #[(vs[k]'hk, false)]) fun m hm cl' =>
            if m != k then cl'.push (vs[m]'hm, true) else cl'
          out'.push cl.toList
      else out
    else out

/-- Executable all-domain two-sided peeled unit CNF encoder (`univ2`).
Returns `(numVars, clauses)` with 0-indexed variables in `List BVS.Clause`. -/
def encodeUniv2CNF {Q : Type u} [Mul Q] [One Q] [DecidableEq Q] [Hashable Q]
    (elems : List Q) : Nat × List BVS.Clause :=
  let arr := elems.toArray
  let n := arr.size
  let (lr, rl) := Nat.fold n (init := (OrderedGroups.empty, OrderedGroups.empty)) fun i hi st =>
    let gi := arr[i]'hi
    Nat.fold n (init := st) fun j hj (lrAcc, rlAcc) =>
      let gj := arr[j]'hj
      (lrAcc.push (gi * gj) (i, j), rlAcc.push (gj * gi) (i, j))
  let alive := peelLoop n lr.buckets rl.buckets (n * n) (Array.replicate (n * n) true)
  let xs := Array.ofFn (n := n) fun i => i.1
  let ys := Array.ofFn (n := n) fun j => n + j.1
  let initCls := atLeastTwoClauses xs ++ atLeastTwoClauses ys
  let (clauses, nv, lr2, rl2) :=
    Nat.fold n (init := (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty)) fun i hi st =>
      let gi := arr[i]'hi
      Nat.fold n (init := st) fun j hj (clsAcc, nvAcc, lr2Acc, rl2Acc) =>
        let gj := arr[j]'hj
        let xi := i
        let yj := n + j
        if !alive[i * n + j]! then
          (clsAcc.push [(xi, false), (yj, false)], nvAcc, lr2Acc, rl2Acc)
        else
          let v := nvAcc
          let cls' := (((clsAcc.push [(xi, false), (yj, false), (v, true)]).push
            [(v, false), (xi, true)]).push [(v, false), (yj, true)])
          (cls', nvAcc + 1, lr2Acc.push (gi * gj) v, rl2Acc.push (gj * gi) v)
  let clauses := emitUniv2Fibres rl2 (emitUniv2Fibres lr2 clauses)
  (nv, clauses.toList)

/-- Emit Tseitin XOR-chain clauses asserting `⨁ vs = rhs`, allocating fresh auxiliary variables
starting from `nv`. -/
def emitXorChain (vs : Array Nat) (rhs : Bool) (nv : Nat) (acc : Array BVS.Clause) :
    Nat × Array BVS.Clause := Id.run do
  let mut curNv := nv
  let mut out := acc
  if vs.size == 0 then
    if rhs then out := out.push []
    return (curNv, out)
  else if vs.size == 1 then
    out := out.push [(vs[0]!, rhs)]
    return (curNv, out)
  else if vs.size == 2 then
    let a := vs[0]!
    let b := vs[1]!
    if !rhs then
      out := out.push [(a, false), (b, true)]
      out := out.push [(a, true), (b, false)]
    else
      out := out.push [(a, true), (b, true)]
      out := out.push [(a, false), (b, false)]
    return (curNv, out)
  else
    let mut cur := vs[vs.size - 1]!
    let steps := vs.size - 3
    for t in [0:steps] do
      let k := vs.size - 2 - t
      let a := cur
      let b := vs[k]!
      let c := curNv
      curNv := curNv + 1
      out := out.push [(a, false), (b, false), (c, false)]
      out := out.push [(a, true), (b, true), (c, false)]
      out := out.push [(a, false), (b, true), (c, true)]
      out := out.push [(a, true), (b, false), (c, true)]
      cur := c
    let a := vs[0]!
    let b := vs[1]!
    let c := cur
    if rhs then
      out := out.push [(a, true), (b, true), (c, true)]
      out := out.push [(a, true), (b, false), (c, false)]
      out := out.push [(a, false), (b, true), (c, false)]
      out := out.push [(a, false), (b, false), (c, true)]
    else
      out := out.push [(a, true), (b, true), (c, false)]
      out := out.push [(a, true), (b, false), (c, true)]
      out := out.push [(a, false), (b, true), (c, true)]
      out := out.push [(a, false), (b, false), (c, false)]
    return (curNv, out)

/-- Executable exact `𝔽₂` (and ternary characteristic-0) two-sided unit CNF encoder (`f2`).
Returns `(numVars, clauses)` with 0-indexed variables in `List BVS.Clause`. -/
def encodeF2CNF {Q : Type u} [Mul Q] [One Q] [DecidableEq Q] [Hashable Q]
    (elemsL elemsR : List Q) : Nat × List BVS.Clause :=
  let arrL := elemsL.toArray
  let arrR := elemsR.toArray
  let n1 := arrL.size
  let n2 := arrR.size
  let xs := Array.ofFn (n := n1) fun i => i.1
  let ys := Array.ofFn (n := n2) fun j => n1 + j.1
  let initCls := atLeastTwoClauses xs ++ atLeastTwoClauses ys
  let (clauses, nv, lr, rl) :=
    Nat.fold n1 (init := (initCls, n1 + n2, OrderedGroups.empty, OrderedGroups.empty)) fun i hi st =>
      let gi := arrL[i]'hi
      Nat.fold n2 (init := st) fun j hj (clsAcc, nvAcc, lrAcc, rlAcc) =>
        let gj := arrR[j]'hj
        let v := nvAcc
        let cls' := (((clsAcc.push [(i, false), (n1 + j, false), (v, true)]).push
          [(v, false), (i, true)]).push [(v, false), (n1 + j, true)])
        (cls', nvAcc + 1, lrAcc.push (gi * gj) v, rlAcc.push (gj * gi) v)
  let (nv1, cls1) := emitXorChain xs true nv clauses
  let (nv2, cls2) := emitXorChain ys true nv1 cls1
  let (nv3, cls3) := lr.buckets.foldl (init := (nv2, cls2)) fun (curNv, curCls) (h, vs) =>
    emitXorChain vs (decide (h = (1 : Q))) curNv curCls
  let (nv4, cls4) := rl.buckets.foldl (init := (nv3, cls3)) fun (curNv, curCls) (h, vs) =>
    emitXorChain vs (decide (h = (1 : Q))) curNv curCls
  (nv4, cls4.toList)

/-- Write a 0-indexed `(numVars, clauses)` CNF directly to a DIMACS file on disk (1-indexed
variables, matching `SatKernel2.Parser.readDIMACS` and standard SAT solvers). -/
def writeDimacs (path : System.FilePath) (numVars : Nat) (clauses : List BVS.Clause) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn s!"p cnf {numVars} {clauses.length}"
  for cl in clauses do
    let mut line := ""
    for (v, pol) in cl do
      line := line ++ (if pol then s!"{v + 1} " else s!"-{v + 1} ")
    h.putStrLn (line ++ "0")
  h.flush

end SatLift.Encode
