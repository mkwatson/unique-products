/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson

Sharded BVS + Soundness driver bridging the verbatim kernel LRAT checker of
`tejasvi/native-trust` (`addons/bvs`, Apache-2.0).
-/
module

public import Order.Hyperbolic3.SatLift.BvsCNF
public import Order.Hyperbolic3.SatLift.CertCore
public import Order.Hyperbolic3.SatLift.InstanceElems
public import Order.Hyperbolic3.SatLift.Parser
public meta import Order.Hyperbolic3.SatLift.BvsCNF
public meta import Order.Hyperbolic3.SatLift.CertCore
public meta import Order.Hyperbolic3.SatLift.Encode
public meta import Order.Hyperbolic3.SatLift.InstanceElems
public meta import Order.Hyperbolic3.SatLift.Parser

public meta section

/-!
# Unified Sharded `BVS` + `CertCore` Kernel Driver

Prepares, shards, and assembles complete Mathlib-free kernel certificates (`Univ2CertBundle` and
`F2CertBundle`) combining:
1. `BVS` kernel LRAT unsatisfiability (`CnfUnsat base.cnf`), and
2. `CertCore` kernel soundness of every clause segment and every `(i, j)` pair row against the
   exact `SL₂(ℤ/Pℤ)` support matrix list `SatLift.InstanceElems.elems*`.

All preprocessing runs in untrusted `meta` code; every theorem entering the environment is checked
by Lean's kernel on `[propext, Classical.choice, Quot.sound]` only.
-/

namespace SatLift.BvsDriver

open Lean Meta Elab Command BVS SatLift.BvsCNF SatLift.CertCore SatLift.Encode
  SatLift.Instances SatLift.InstanceElems SatLift.Parser

local instance {P : Nat} : Inhabited (Mat2 P) := ⟨⟨0, 0, 0, 0⟩⟩

def logLine (msg : String) : IO Unit := IO.println s!"[satlift-bvs] {msg}"

/-! ### Section 1: Low-level `Expr` builders (zero Mathlib) -/

def natTy : Expr := mkConst ``Nat
def boolTy : Expr := mkConst ``Bool
def litTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) natTy boolTy
def clTy : Expr := mkApp (mkConst ``List [0]) litTy
def cnfTy : Expr := mkApp (mkConst ``List [0]) clTy
def natPairTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) natTy natTy
def natPairListTy : Expr := mkApp (mkConst ``List [0]) natPairTy
def natPairListListTy : Expr := mkApp (mkConst ``List [0]) natPairListTy
def hintsTy : Expr := natPairListTy
def stepsTy : Expr := mkApp (mkConst ``List [0]) hintsTy
def leafTy : Expr := mkConst ``BVS.Leaf
def ltTy : Expr := mkConst ``BVS.LTree
def trueE : Expr := mkConst ``Bool.true
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) boolTy trueE

def boolE (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false

def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc)
    (mkApp (mkConst ``List.nil [0]) ty)

/-- Balanced binary tree of `List.append` over chunks of at most 256 elements. -/
partial def balListE (ty : Expr) (xs : Array Expr) : Expr :=
  let rec go (lo hi : Nat) : Expr :=
    if hi - lo ≤ 256 then
      listE ty (xs.extract lo hi).toList
    else
      let mid := (lo + hi) / 2
      mkApp3 (mkConst ``List.append [0]) ty (go lo mid) (go mid hi)
  go 0 xs.size

def natPairE (a b : Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) natTy natTy (mkRawNatLit a) (mkRawNatLit b)

def clauseE (c : List (Nat × Bool)) : Expr :=
  listE litTy (c.map fun (v, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) natTy boolTy (mkRawNatLit v) (boolE b))

def hintsE (hs : List (Nat × Nat)) : Expr :=
  balListE hintsTy.appArg! (hs.toArray.map fun (h, k) => natPairE h k)

def leafClE (c : List (Nat × Bool)) : Expr :=
  mkApp (mkConst ``BVS.Leaf.cl) (clauseE c)

def mat2Ty (P : Nat) : Expr := mkApp (mkConst ``Mat2) (mkRawNatLit P)
def mat2E (P : Nat) (m : Mat2 P) : Expr :=
  mkAppN (mkConst ``Mat2.mk)
    #[mkRawNatLit P, mkRawNatLit m.a00, mkRawNatLit m.a01, mkRawNatLit m.a10, mkRawNatLit m.a11]

def univ2FibTy (P : Nat) : Expr := mkApp (mkConst ``Univ2Fib) (mkRawNatLit P)
def univ2FibE (P : Nat) : Univ2Fib P → Expr
  | .peeled h r i j =>
    mkAppN (mkConst ``Univ2Fib.peeled)
      #[mkRawNatLit P, mat2E P h, mkRawNatLit r, mkRawNatLit i, mkRawNatLit j]
  | .surv h vs =>
    mkAppN (mkConst ``Univ2Fib.surv)
      #[mkRawNatLit P, mat2E P h, balListE natTy (vs.toArray.map mkRawNatLit)]

def f2FibTy (P : Nat) : Expr := mkApp (mkConst ``F2Fib) (mkRawNatLit P)
def f2FibE (P : Nat) (e : F2Fib P) : Expr :=
  mkAppN (mkConst ``F2Fib.mk)
    #[mkRawNatLit P, mat2E P e.h, balListE natTy (e.vars.toArray.map mkRawNatLit)]

def univ2HintTy : Expr := mkConst ``Univ2ClauseHint
def univ2HintE : Univ2ClauseHint → Expr
  | .cardXAll => mkConst ``Univ2ClauseHint.cardXAll
  | .cardXOne k => mkApp (mkConst ``Univ2ClauseHint.cardXOne) (mkRawNatLit k)
  | .cardYAll => mkConst ``Univ2ClauseHint.cardYAll
  | .cardYOne k => mkApp (mkConst ``Univ2ClauseHint.cardYOne) (mkRawNatLit k)
  | .peeled i j => mkApp2 (mkConst ``Univ2ClauseHint.peeled) (mkRawNatLit i) (mkRawNatLit j)
  | .tseitin v => mkApp (mkConst ``Univ2ClauseHint.tseitin) (mkRawNatLit v)
  | .idFib isLR fid =>
    mkApp2 (mkConst ``Univ2ClauseHint.idFib) (boolE isLR) (mkRawNatLit fid)
  | .nonIdFib isLR fid vNeg =>
    mkApp3 (mkConst ``Univ2ClauseHint.nonIdFib) (boolE isLR) (mkRawNatLit fid) (mkRawNatLit vNeg)

def f2HintTy : Expr := mkConst ``F2ClauseHint
def f2HintE : F2ClauseHint → Expr
  | .cardXAll => mkConst ``F2ClauseHint.cardXAll
  | .cardXOne k => mkApp (mkConst ``F2ClauseHint.cardXOne) (mkRawNatLit k)
  | .cardYAll => mkConst ``F2ClauseHint.cardYAll
  | .cardYOne k => mkApp (mkConst ``F2ClauseHint.cardYOne) (mkRawNatLit k)
  | .tseitin i j => mkApp2 (mkConst ``F2ClauseHint.tseitin) (mkRawNatLit i) (mkRawNatLit j)
  | .xorGate v => mkApp (mkConst ``F2ClauseHint.xorGate) (mkRawNatLit v)
  | .xorAugX cur => mkApp (mkConst ``F2ClauseHint.xorAugX) (mkRawNatLit cur)
  | .xorAugY cur => mkApp (mkConst ``F2ClauseHint.xorAugY) (mkRawNatLit cur)
  | .xorFib isLR fid cur =>
    mkApp3 (mkConst ``F2ClauseHint.xorFib) (boolE isLR) (mkRawNatLit fid) (mkRawNatLit cur)

def treeDepth (sz : Nat) : Nat :=
  if sz ≤ 1 then 1
  else
    let d := Nat.log2 sz
    if 2 ^ d < sz then d + 1 else d

/-- Build a perfect `VTree α` of depth `D` starting at slice offset `lo0`. -/
partial def buildVTreeSliceE (αTy : Expr) (entries : Array (Option Expr)) (lo0 D : Nat) : Expr := Id.run do
  let noneLeaf := mkApp2 (mkConst ``VTree.leaf) αTy (mkApp (mkConst ``Option.none [0]) αTy)
  let rec go (lo sz : Nat) : Expr :=
    if lo ≥ entries.size then
      if sz == 1 then noneLeaf
      else
        Id.run do
          let h := Nat.log2 sz
          let mut t := noneLeaf
          for _ in [0:h] do
            t := mkApp3 (mkConst ``VTree.node) αTy t t
          return t
    else if sz == 1 then
      match entries[lo]! with
      | none => noneLeaf
      | some v => mkApp2 (mkConst ``VTree.leaf) αTy (mkApp2 (mkConst ``Option.some [0]) αTy v)
    else
      let half := sz / 2
      mkApp3 (mkConst ``VTree.node) αTy (go lo half) (go (lo + half) half)
  go lo0 (2 ^ D)

/-- Build a perfect `VTree α` of depth `D` (`H = 2^(D-1)`) from `entries : Array (Option Expr)`. -/
def buildVTreeE (αTy : Expr) (entries : Array (Option Expr)) (D : Nat) : Expr :=
  buildVTreeSliceE αTy entries 0 D

partial def foldVTreeNodesE (αTy : Expr) (mkSub : Nat → Name) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then mkConst (mkSub lo)
  else
    let mid := (lo + hi) / 2
    mkApp3 (mkConst ``VTree.node) αTy
      (foldVTreeNodesE αTy mkSub lo mid) (foldVTreeNodesE αTy mkSub mid hi)

partial def foldF2FibOkRange (P : Nat) (elemLT elemRT : Expr) (H_l H_r n1 n2 : Nat)
    (isLR : Bool) (mkSub mkOk : Nat → Name) (lo hi : Nat) : Expr × Expr :=
  if hi - lo ≤ 1 then (mkConst (mkSub lo), mkConst (mkOk lo))
  else
    let mid := (lo + hi) / 2
    let (tL, pfL) := foldF2FibOkRange P elemLT elemRT H_l H_r n1 n2 isLR mkSub mkOk lo mid
    let (tR, pfR) := foldF2FibOkRange P elemLT elemRT H_l H_r n1 n2 isLR mkSub mkOk mid hi
    let pf := mkAppN (mkConst ``SatLift.CertCore.F2FibTreeOK.node)
      #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit H_l, mkRawNatLit H_r,
        mkRawNatLit n1, mkRawNatLit n2, boolE isLR, tL, tR, pfL, pfR]
    let t := mkApp3 (mkConst ``VTree.node) (f2FibTy P) tL tR
    (t, pf)

def nFibLRSub (b : Name) (i : Nat) : Name := b ++ Name.mkSimple s!"_flr_{i}"
def nFibRLSub (b : Name) (i : Nat) : Name := b ++ Name.mkSimple s!"_frl_{i}"
def nFibLRSubOk (b : Name) (i : Nat) : Name := b ++ Name.mkSimple s!"_flrok_{i}"
def nFibRLSubOk (b : Name) (i : Nat) : Name := b ++ Name.mkSimple s!"_frlok_{i}"

/-- Build a perfect `BVS.LTree` of depth `D` holding `Leaf.cl` for 1-indexed array `clauses`. -/
partial def buildLTreeE (clauses : Array (List (Nat × Bool))) (N D : Nat) : Expr := Id.run do
  let noneLeaf := mkApp (mkConst ``LTree.leaf) (mkApp (mkConst ``Option.none [0]) leafTy)
  let rec go (lo sz : Nat) : Expr :=
    if lo > N then
      if sz == 1 then noneLeaf
      else
        Id.run do
          let h := Nat.log2 sz
          let mut t := noneLeaf
          for _ in [0:h] do
            t := mkApp2 (mkConst ``LTree.node) t t
          return t
    else if sz == 1 then
      if lo == 0 then noneLeaf
      else mkApp (mkConst ``LTree.leaf)
        (mkApp2 (mkConst ``Option.some [0]) leafTy (leafClE clauses[lo]!))
    else
      let half := sz / 2
      mkApp2 (mkConst ``LTree.node) (go lo half) (go (lo + half) half)
  go 0 (2 ^ D)

def addDefn (n : Name) (ty val : Expr) : CoreM Unit :=
  addDecl (.defnDecl {
    name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe
  })

def addTrueThm (n : Name) (e : Expr) : CoreM Nat := do
  let ty := mkApp3 (mkConst ``Eq [1]) boolTy e trueE
  let t0 ← IO.monoMsNow
  withOptions (fun o => o.set `Elab.async false) <|
    addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := reflTrue })
  return (← IO.monoMsNow) - t0

def addThm (n : Name) (ty pf : Expr) : CoreM Nat := do
  let t0 ← IO.monoMsNow
  withOptions (fun o => o.set `Elab.async false) <|
    addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := pf })
  return (← IO.monoMsNow) - t0

/-! ### Section 2: Declaration naming & metadata helpers -/

def nTree (base : Name) : Name := base ++ `_T
def nCnf (base : Name) : Name := base ++ `cnf
def nFSeg (base : Name) (j : Nat) : Name := base ++ Name.mkSimple s!"_f{j}"
def nDims (base : Name) : Name := base ++ `_dims
def nEmpty (base : Name) : Name := base ++ `_empty
def nMeta (base : Name) : Name := base ++ `_meta
def nBaseSeg (base : Name) (j : Nat) : Name := base ++ Name.mkSimple s!"_base_{j}"
def nSegVal (base : Name) (j : Nat) : Name := base ++ Name.mkSimple s!"_segv_{j}"
def nShardChain (base : Name) (s : Nat) : Name := base ++ Name.mkSimple s!"_chain_s{s}"
def nShardRow (base : Name) (s : Nat) : Name := base ++ Name.mkSimple s!"_row_s{s}"
def nElemT (base : Name) : Name := base ++ `_elemT
def nElemLT (base : Name) : Name := base ++ `_elemLT
def nElemRT (base : Name) : Name := base ++ `_elemRT
def nPairT (base : Name) : Name := base ++ `_pairT
def nVarT (base : Name) : Name := base ++ `_varT
def nFibLRT (base : Name) : Name := base ++ `_fibLRT
def nFibRLT (base : Name) : Name := base ++ `_fibRLT
def nXorT (base : Name) : Name := base ++ `_xorT
def nElemOk (base : Name) : Name := base ++ `_elemOk
def nElemLOk (base : Name) : Name := base ++ `_elemLOk
def nElemROk (base : Name) : Name := base ++ `_elemROk
def nSortLR (base : Name) : Name := base ++ `_sortLR
def nSortRL (base : Name) : Name := base ++ `_sortRL
def nFibLROk (base : Name) : Name := base ++ `_fibLROk
def nFibRLOk (base : Name) : Name := base ++ `_fibRLOk

partial def readNatListAux (n : Name) (e : Expr) (acc : Array Nat) : MetaM (Array Nat) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return acc
  | (``List.cons, #[_, hd, tl]) =>
    let some k := hd.rawNatLit? | throwError "expected nat lit in {n}"
    readNatListAux n tl (acc.push k)
  | (``List.append, #[_, l, r]) =>
    let acc1 ← readNatListAux n l acc
    readNatListAux n r acc1
  | _ => throwError "expected list lit in {n}"

def readNatList (n : Name) : MetaM (List Nat) := do
  let some v := (← getConstInfo n).value? | throwError "missing {n}"
  return (← readNatListAux n v #[]).toList

partial def cnfAppendRangeE (base : Name) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then mkConst (nFSeg base lo)
  else
    let mid := (lo + hi) / 2
    mkApp3 (mkConst ``List.append [0]) clTy
      (cnfAppendRangeE base lo mid) (cnfAppendRangeE base mid hi)

partial def foldBaseRange (base : Name) (T : Expr) (H : Nat) (segOff : Nat)
    (metaVals : Array Nat) (lo hi : Nat) : Expr × Nat × Nat × Expr :=
  if hi - lo ≤ 1 then
    let fLo := metaVals[segOff + 2 * lo]!
    let fHi := metaVals[segOff + 2 * lo + 1]!
    (mkConst (nFSeg base lo), fLo, fHi, mkConst (nBaseSeg base lo))
  else
    let mid := (lo + hi) / 2
    let (fL, loL, hiL, pfL) := foldBaseRange base T H segOff metaVals lo mid
    let (fR, _loR, hiR, pfR) := foldBaseRange base T H segOff metaVals mid hi
    let pf := mkAppN (mkConst ``SatLift.BvsCNF.baseOK_append)
      #[T, mkRawNatLit H, mkRawNatLit loL, mkRawNatLit hiL, mkRawNatLit hiR, fL, fR, pfL, pfR]
    let f := mkApp3 (mkConst ``List.append [0]) clTy fL fR
    (f, loL, hiR, pf)

partial def foldUniv2SegRange (base : Name) (P : Nat) (elemT pairT varT fibLRT fibRLT : Expr)
    (H_n H_p H_v H_f n Rmax lo hi : Nat) : Expr × Expr :=
  if hi - lo ≤ 1 then
    (mkConst (nFSeg base lo), mkConst (nSegVal base lo))
  else
    let mid := (lo + hi) / 2
    let (fL, pfL) := foldUniv2SegRange base P elemT pairT varT fibLRT fibRLT H_n H_p H_v H_f n Rmax lo mid
    let (fR, pfR) := foldUniv2SegRange base P elemT pairT varT fibLRT fibRLT H_n H_p H_v H_f n Rmax mid hi
    let pf := mkAppN (mkConst ``SatLift.CertCore.Univ2SegValid.append)
      #[mkRawNatLit P, elemT, mkRawNatLit H_n, pairT, mkRawNatLit H_p, varT, mkRawNatLit H_v,
        fibLRT, fibRLT, mkRawNatLit H_f, mkRawNatLit n, mkRawNatLit Rmax, fL, fR, pfL, pfR]
    let f := mkApp3 (mkConst ``List.append [0]) clTy fL fR
    (f, pf)

partial def foldF2SegRange (base : Name) (P : Nat) (fibLRT fibRLT xorT : Expr)
    (H_f H_x n1 n2 lo hi : Nat) : Expr × Expr :=
  if hi - lo ≤ 1 then
    (mkConst (nFSeg base lo), mkConst (nSegVal base lo))
  else
    let mid := (lo + hi) / 2
    let (fL, pfL) := foldF2SegRange base P fibLRT fibRLT xorT H_f H_x n1 n2 lo mid
    let (fR, pfR) := foldF2SegRange base P fibLRT fibRLT xorT H_f H_x n1 n2 mid hi
    let pf := mkAppN (mkConst ``SatLift.CertCore.F2SegValid.append)
      #[mkRawNatLit P, fibLRT, fibRLT, mkRawNatLit H_f, xorT, mkRawNatLit H_x,
        mkRawNatLit n1, mkRawNatLit n2, fL, fR, pfL, pfR]
    let f := mkApp3 (mkConst ``List.append [0]) clTy fL fR
    (f, pf)

/-! ### Section 3: Instance registry (pure Lean values, zero `unsafe`) -/

inductive InstanceSpec where
  | univ2 (P : Nat) (elems : List (Mat2 P)) (elemsName : Name)
  | f2 (P : Nat) (elemsL elemsR : List (Mat2 P)) (elemsLName elemsRName : Name)

def lookupInstance (tag : String) : Option InstanceSpec :=
  match tag with
  | "m159_b4_univ2" => some (.univ2 repM159P elemsM159B4 ``elemsM159B4)
  | "m100_b4_univ2" => some (.univ2 repM220P elemsM220B4 ``elemsM220B4)
  | "s297_b4_univ2" => some (.univ2 repS297P elemsS297B4 ``elemsS297B4)
  | "m96_b4_univ2" => some (.univ2 repM96P elemsM96B4 ``elemsM96B4)
  | "m46_u63_univ2" => some (.univ2 repM46P elemsM46U63 ``elemsM46U63)
  | "m159_u160_univ2" => some (.univ2 repM159P elemsM159U160 ``elemsM159U160)
  | "s297_u335_univ2" => some (.univ2 repS297P elemsS297U335 ``elemsS297U335)
  | "m96_u79_univ2" => some (.univ2 repM96P elemsM96U79 ``elemsM96U79)
  | "m46_diff173_f2" => some (.f2 repM46P elemsM46DiffL elemsM46DiffR ``elemsM46DiffL ``elemsM46DiffR)
  | "m3_diff101x277_f2" => some (.f2 repM3P elemsM3DiffL elemsM3DiffR ``elemsM3DiffL ``elemsM3DiffR)
  | _ => none

/-! ### Section 4: Untrusted `meta` trace generators for `univ2` and `f2` -/

structure Univ2Trace (P : Nat) where
  n : Nat
  Rmax : Nat
  numVars : Nat
  pairInfo : Array (Nat × Nat)       -- length n*n: (rank, tag)
  varInfo : Array (Option (Nat × Nat)) -- length numVars
  fibsLR : Array (Univ2Fib P)
  fibsRL : Array (Univ2Fib P)
  rowData : Array (List (Nat × Nat)) -- length n, each inner list length n: (fidLR, fidRL)
  clauses : Array BVS.Clause
  hints : Array Univ2ClauseHint

def traceUniv2 {P : Nat} (elems : List (Mat2 P)) : Univ2Trace P := Id.run do
  let arr := elems.toArray
  let n := arr.size
  let mut lr : OrderedGroups (Mat2 P) (Nat × Nat) := OrderedGroups.empty
  let mut rl : OrderedGroups (Mat2 P) (Nat × Nat) := OrderedGroups.empty
  for i in [0:n] do
    let gi := arr[i]!
    for j in [0:n] do
      let gj := arr[j]!
      lr := lr.push (gi * gj) (i, j)
      rl := rl.push (gj * gi) (i, j)
  -- Peeling with sequential rank recording (exact same order as `SatLift.Encode.peelLoop`)
  let mut alive : Array Bool := Array.replicate (n * n) true
  let mut rank : Array Nat := Array.replicate (n * n) 0
  let mut tag : Array Nat := Array.replicate (n * n) 0
  let mut winLR : Std.HashMap (Mat2 P) (Nat × Nat × Nat) := {}
  let mut winRL : Std.HashMap (Mat2 P) (Nat × Nat × Nat) := {}
  let mut curRank := 0
  for _ in [0:n * n] do
    let mut changed := false
    for (h, pairs) in lr.buckets do
      if h != (1 : Mat2 P) then
        let mut cnt := 0
        let mut li := 0
        let mut lj := 0
        for (i, j) in pairs do
          if alive[i * n + j]! then
            cnt := cnt + 1; li := i; lj := j
        if cnt == 1 then
          alive := alive.set! (li * n + lj) false
          rank := rank.set! (li * n + lj) curRank
          tag := tag.set! (li * n + lj) 0
          winLR := winLR.insert h (curRank, li, lj)
          curRank := curRank + 1
          changed := true
    for (h, pairs) in rl.buckets do
      if h != (1 : Mat2 P) then
        let mut cnt := 0
        let mut li := 0
        let mut lj := 0
        for (i, j) in pairs do
          if alive[i * n + j]! then
            cnt := cnt + 1; li := i; lj := j
        if cnt == 1 then
          alive := alive.set! (li * n + lj) false
          rank := rank.set! (li * n + lj) curRank
          tag := tag.set! (li * n + lj) 1
          winRL := winRL.insert h (curRank, li, lj)
          curRank := curRank + 1
          changed := true
    if !changed then break
  let Rmax := curRank
  -- Cardinality clauses + hints
  let xs := Array.ofFn (n := n) fun i => i.1
  let ys := Array.ofFn (n := n) fun j => n + j.1
  let mut clauses : Array BVS.Clause := atLeastTwoClauses xs ++ atLeastTwoClauses ys
  let mut hints : Array Univ2ClauseHint := Array.mkEmpty (clauses.size + 4 * n * n)
  hints := hints.push .cardXAll
  for k in [0:n] do hints := hints.push (.cardXOne k)
  hints := hints.push .cardYAll
  for k in [0:n] do hints := hints.push (.cardYOne k)
  -- Assign surviving Tseitin vars
  let mut nv := 2 * n
  let mut lr2 : OrderedGroups (Mat2 P) Nat := OrderedGroups.empty
  let mut rl2 : OrderedGroups (Mat2 P) Nat := OrderedGroups.empty
  let mut varList : Array (Nat × Nat) := #[]
  for i in [0:n] do
    let gi := arr[i]!
    for j in [0:n] do
      let gj := arr[j]!
      if !alive[i * n + j]! then
        clauses := clauses.push [(i, false), (n + j, false)]
        hints := hints.push (.peeled i j)
      else
        let v := nv
        rank := rank.set! (i * n + j) Rmax
        tag := tag.set! (i * n + j) v
        varList := varList.push (i, j)
        clauses := (((clauses.push [(i, false), (n + j, false), (v, true)]).push
          [(v, false), (i, true)]).push [(v, false), (n + j, true)])
        hints := ((hints.push (.tseitin v)).push (.tseitin v)).push (.tseitin v)
        nv := nv + 1
        lr2 := lr2.push (gi * gj) v
        rl2 := rl2.push (gj * gi) v
  let mut varInfo : Array (Option (Nat × Nat)) := Array.replicate nv none
  for idx in [0:varList.size] do
    varInfo := varInfo.set! (2 * n + idx) (some varList[idx]!)
  -- Build strictly sorted fibsLR and fibsRL
  let keysLR := (lr.buckets.map Prod.fst).toList.mergeSort (fun x y => matLt x y) |>.toArray
  let keysRL := (rl.buckets.map Prod.fst).toList.mergeSort (fun x y => matLt x y) |>.toArray
  let mut fidLRMap : Std.HashMap (Mat2 P) Nat := {}
  let mut fibsLR : Array (Univ2Fib P) := Array.mkEmpty keysLR.size
  for idx in [0:keysLR.size] do
    let h := keysLR[idx]!
    fidLRMap := fidLRMap.insert h idx
    match winLR[h]? with
    | some (r, wi, wj) => fibsLR := fibsLR.push (.peeled h r wi wj)
    | none =>
      let vs := (lr2.get? h).map Array.toList |>.getD []
      fibsLR := fibsLR.push (.surv h vs)
  let mut fidRLMap : Std.HashMap (Mat2 P) Nat := {}
  let mut fibsRL : Array (Univ2Fib P) := Array.mkEmpty keysRL.size
  for idx in [0:keysRL.size] do
    let h := keysRL[idx]!
    fidRLMap := fidRLMap.insert h idx
    match winRL[h]? with
    | some (r, wi, wj) => fibsRL := fibsRL.push (.peeled h r wi wj)
    | none =>
      let vs := (rl2.get? h).map Array.toList |>.getD []
      fibsRL := fibsRL.push (.surv h vs)
  -- Emit fibre clauses + hints matching `emitUniv2Fibres`
  let emitFibs (isLR : Bool) (fibs : OrderedGroups (Mat2 P) Nat)
      (fidMap : Std.HashMap (Mat2 P) Nat) (clsIn : Array BVS.Clause)
      (hIn : Array Univ2ClauseHint) : Array BVS.Clause × Array Univ2ClauseHint := Id.run do
    let mut cls := clsIn
    let mut hs := hIn
    match fibs.get? (1 : Mat2 P) with
    | some vs =>
      cls := cls.push (vs.toList.map fun v => (v, true))
      hs := hs.push (.idFib isLR fidMap[(1 : Mat2 P)]!)
    | none => pure ()
    for (h, vs) in fibs.buckets do
      if h != (1 : Mat2 P) then
        let fid := fidMap[h]!
        if vs.size == 2 then
          let v0 := vs[0]!
          let v1 := vs[1]!
          cls := (cls.push [(v0, false), (v1, true)]).push [(v0, true), (v1, false)]
          hs := (hs.push (.nonIdFib isLR fid v0)).push (.nonIdFib isLR fid v1)
        else if vs.size > 2 then
          for k in [0:vs.size] do
            let vk := vs[k]!
            let mut cl : Array (Nat × Bool) := #[(vk, false)]
            for m in [0:vs.size] do
              if m != k then cl := cl.push (vs[m]!, true)
            cls := cls.push cl.toList
            hs := hs.push (.nonIdFib isLR fid vk)
    return (cls, hs)
  let (clauses1, hints1) := emitFibs true lr2 fidLRMap clauses hints
  let (clauses2, hints2) := emitFibs false rl2 fidRLMap clauses1 hints1
  -- Pair info and row data
  let mut pairInfo : Array (Nat × Nat) := Array.mkEmpty (n * n)
  for k in [0:n * n] do pairInfo := pairInfo.push (rank[k]!, tag[k]!)
  let mut rowData : Array (List (Nat × Nat)) := Array.mkEmpty n
  for i in [0:n] do
    let gi := arr[i]!
    let mut row : Array (Nat × Nat) := Array.mkEmpty n
    for j in [0:n] do
      let gj := arr[j]!
      row := row.push (fidLRMap[gi * gj]!, fidRLMap[gj * gi]!)
    rowData := rowData.push row.toList
  return {
    n, Rmax, numVars := nv, pairInfo, varInfo, fibsLR, fibsRL, rowData,
    clauses := clauses2, hints := hints2
  }

structure F2Trace (P : Nat) where
  n1 : Nat
  n2 : Nat
  numVars : Nat
  fibsLR : Array (F2Fib P)
  fibsRL : Array (F2Fib P)
  xorInfo : Array (Option (Nat × Nat))
  rowData : Array (List (Nat × Nat))
  clauses : Array BVS.Clause
  hints : Array F2ClauseHint

def traceF2 {P : Nat} (elemsL elemsR : List (Mat2 P)) : F2Trace P := Id.run do
  let arrL := elemsL.toArray
  let arrR := elemsR.toArray
  let n1 := arrL.size
  let n2 := arrR.size
  let xs := Array.ofFn (n := n1) fun i => i.1
  let ys := Array.ofFn (n := n2) fun j => n1 + j.1
  let mut clauses : Array BVS.Clause := atLeastTwoClauses xs ++ atLeastTwoClauses ys
  let mut hints : Array F2ClauseHint := Array.mkEmpty (clauses.size + 4 * n1 * n2)
  hints := hints.push .cardXAll
  for k in [0:n1] do hints := hints.push (.cardXOne k)
  hints := hints.push .cardYAll
  for k in [0:n2] do hints := hints.push (.cardYOne k)
  let mut nv := n1 + n2
  let mut lr : OrderedGroups (Mat2 P) Nat := OrderedGroups.empty
  let mut rl : OrderedGroups (Mat2 P) Nat := OrderedGroups.empty
  for i in [0:n1] do
    let gi := arrL[i]!
    for j in [0:n2] do
      let gj := arrR[j]!
      let v := nv
      clauses := (((clauses.push [(i, false), (n1 + j, false), (v, true)]).push
        [(v, false), (i, true)]).push [(v, false), (n1 + j, true)])
      hints := ((hints.push (.tseitin i j)).push (.tseitin i j)).push (.tseitin i j)
      nv := nv + 1
      lr := lr.push (gi * gj) v
      rl := rl.push (gj * gi) v
  -- Strictly sorted fibsLR and fibsRL
  let keysLR := (lr.buckets.map Prod.fst).toList.mergeSort (fun x y => matLt x y) |>.toArray
  let keysRL := (rl.buckets.map Prod.fst).toList.mergeSort (fun x y => matLt x y) |>.toArray
  let mut fidLRMap : Std.HashMap (Mat2 P) Nat := {}
  let mut fibsLR : Array (F2Fib P) := Array.mkEmpty keysLR.size
  for idx in [0:keysLR.size] do
    let h := keysLR[idx]!
    fidLRMap := fidLRMap.insert h idx
    fibsLR := fibsLR.push ⟨h, (lr.get? h).map Array.toList |>.getD []⟩
  let mut fidRLMap : Std.HashMap (Mat2 P) Nat := {}
  let mut fibsRL : Array (F2Fib P) := Array.mkEmpty keysRL.size
  for idx in [0:keysRL.size] do
    let h := keysRL[idx]!
    fidRLMap := fidRLMap.insert h idx
    fibsRL := fibsRL.push ⟨h, (rl.get? h).map Array.toList |>.getD []⟩
  -- Emit XOR chains recording xorDefs and terminal hints (O(1) amortized, no O(N^2) array copies!)
  let emitXorTr (vs : Array Nat) (rhs : Bool) (mkTerm : Nat → F2ClauseHint)
      (nvIn : Nat) :
      Nat × Array BVS.Clause × Array F2ClauseHint × Array (Nat × Nat × Nat) := Id.run do
    let mut curNv := nvIn
    let mut cls : Array BVS.Clause := #[]
    let mut hs : Array F2ClauseHint := #[]
    let mut xd : Array (Nat × Nat × Nat) := #[]
    if vs.size == 0 then
      if rhs then cls := cls.push []; hs := hs.push (mkTerm 0)
      return (curNv, cls, hs, xd)
    else if vs.size == 1 then
      cls := cls.push [(vs[0]!, rhs)]
      hs := hs.push (mkTerm vs[0]!)
      return (curNv, cls, hs, xd)
    else if vs.size == 2 then
      let a := vs[0]!; let b := vs[1]!
      if !rhs then
        cls := (cls.push [(a, false), (b, true)]).push [(a, true), (b, false)]
      else
        cls := (cls.push [(a, true), (b, true)]).push [(a, false), (b, false)]
      hs := (hs.push (mkTerm 0)).push (mkTerm 0)
      return (curNv, cls, hs, xd)
    else
      let mut cur := vs[vs.size - 1]!
      let steps := vs.size - 3
      for t in [0:steps] do
        let k := vs.size - 2 - t
        let a := cur; let b := vs[k]!; let c := curNv
        curNv := curNv + 1
        xd := xd.push (c, a, b)
        cls := (((cls.push [(a, false), (b, false), (c, false)]).push
          [(a, true), (b, true), (c, false)]).push
          [(a, false), (b, true), (c, true)]).push
          [(a, true), (b, false), (c, true)]
        hs := (((hs.push (.xorGate c)).push (.xorGate c)).push (.xorGate c)).push (.xorGate c)
        cur := c
      let a := vs[0]!; let b := vs[1]!; let c := cur
      if rhs then
        cls := (((cls.push [(a, true), (b, true), (c, true)]).push
          [(a, true), (b, false), (c, false)]).push
          [(a, false), (b, true), (c, false)]).push
          [(a, false), (b, false), (c, true)]
      else
        cls := (((cls.push [(a, true), (b, true), (c, false)]).push
          [(a, true), (b, false), (c, true)]).push
          [(a, false), (b, true), (c, true)]).push
          [(a, false), (b, false), (c, false)]
      let th := mkTerm c
      hs := (((hs.push th).push th).push th).push th
      return (curNv, cls, hs, xd)
  let mut curNv := nv
  let mut curCls := clauses
  let mut curHs := hints
  let mut curXd : Array (Nat × Nat × Nat) := #[]
  let (n1', c1', h1', x1') := emitXorTr xs true .xorAugX curNv
  curNv := n1'; curCls := curCls ++ c1'; curHs := curHs ++ h1'; curXd := curXd ++ x1'
  let (n2', c2', h2', x2') := emitXorTr ys true .xorAugY curNv
  curNv := n2'; curCls := curCls ++ c2'; curHs := curHs ++ h2'; curXd := curXd ++ x2'
  for (h, vs) in lr.buckets do
    let fid := fidLRMap[h]!
    let (n', c', h', x') := emitXorTr vs (h == (1 : Mat2 P)) (.xorFib true fid) curNv
    curNv := n'
    for cl in c' do curCls := curCls.push cl
    for hi in h' do curHs := curHs.push hi
    for xd in x' do curXd := curXd.push xd
  for (h, vs) in rl.buckets do
    let fid := fidRLMap[h]!
    let (n', c', h', x') := emitXorTr vs (h == (1 : Mat2 P)) (.xorFib false fid) curNv
    curNv := n'
    for cl in c' do curCls := curCls.push cl
    for hi in h' do curHs := curHs.push hi
    for xd in x' do curXd := curXd.push xd
  let mut xorInfo : Array (Option (Nat × Nat)) := Array.replicate curNv none
  for (c, a, b) in curXd do
    xorInfo := xorInfo.set! c (some (a, b))
  let mut rowData : Array (List (Nat × Nat)) := Array.mkEmpty n1
  for i in [0:n1] do
    let gi := arrL[i]!
    let mut row : Array (Nat × Nat) := Array.mkEmpty n2
    for j in [0:n2] do
      let gj := arrR[j]!
      row := row.push (fidLRMap[gi * gj]!, fidRLMap[gj * gi]!)
    rowData := rowData.push row.toList
  return {
    n1, n2, numVars := curNv, fibsLR, fibsRL, xorInfo, rowData,
    clauses := curCls, hints := curHs
  }

/-! ### Section 5: Shard file serialization for unified BVS + Soundness shards -/

def writeUniv2HintLine (h : IO.FS.Handle) : Univ2ClauseHint → IO Unit
  | .cardXAll => h.putStrLn "0"
  | .cardXOne k => h.putStrLn s!"1 {k}"
  | .cardYAll => h.putStrLn "2"
  | .cardYOne k => h.putStrLn s!"3 {k}"
  | .peeled i j => h.putStrLn s!"4 {i} {j}"
  | .tseitin v => h.putStrLn s!"5 {v}"
  | .idFib isLR fid => h.putStrLn s!"6 {if isLR then 1 else 0} {fid}"
  | .nonIdFib isLR fid vN => h.putStrLn s!"7 {if isLR then 1 else 0} {fid} {vN}"

def parseUniv2HintLine (s : String) : Univ2ClauseHint :=
  let ps := s.trimAscii.toString.splitOn " "
  match ps[0]!.toNat! with
  | 0 => .cardXAll
  | 1 => .cardXOne ps[1]!.toNat!
  | 2 => .cardYAll
  | 3 => .cardYOne ps[1]!.toNat!
  | 4 => .peeled ps[1]!.toNat! ps[2]!.toNat!
  | 5 => .tseitin ps[1]!.toNat!
  | 6 => .idFib (ps[1]!.toNat! == 1) ps[2]!.toNat!
  | _ => .nonIdFib (ps[1]!.toNat! == 1) ps[2]!.toNat! ps[3]!.toNat!

def writeF2HintLine (h : IO.FS.Handle) : F2ClauseHint → IO Unit
  | .cardXAll => h.putStrLn "0"
  | .cardXOne k => h.putStrLn s!"1 {k}"
  | .cardYAll => h.putStrLn "2"
  | .cardYOne k => h.putStrLn s!"3 {k}"
  | .tseitin i j => h.putStrLn s!"4 {i} {j}"
  | .xorGate v => h.putStrLn s!"5 {v}"
  | .xorAugX cur => h.putStrLn s!"6 {cur}"
  | .xorAugY cur => h.putStrLn s!"7 {cur}"
  | .xorFib isLR fid cur => h.putStrLn s!"8 {if isLR then 1 else 0} {fid} {cur}"

def parseF2HintLine (s : String) : F2ClauseHint :=
  let ps := s.trimAscii.toString.splitOn " "
  match ps[0]!.toNat! with
  | 0 => .cardXAll
  | 1 => .cardXOne ps[1]!.toNat!
  | 2 => .cardYAll
  | 3 => .cardYOne ps[1]!.toNat!
  | 4 => .tseitin ps[1]!.toNat! ps[2]!.toNat!
  | 5 => .xorGate ps[1]!.toNat!
  | 6 => .xorAugX ps[1]!.toNat!
  | 7 => .xorAugY ps[1]!.toNat!
  | _ => .xorFib (ps[1]!.toNat! == 1) ps[2]!.toNat! ps[3]!.toNat!

def writeShardCommon {α : Type} (path : String) (writeHint : IO.FS.Handle → α → IO Unit)
    (baseSegs : Array (Nat × Nat × Nat × Array α))
    (rowLo rowHi : Nat) (rows : Array (List (Nat × Nat)))
    (chunks : Array (Nat × Nat × List (List (Nat × Nat)))) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn s!"B {baseSegs.size}"
  for (j, lo, hi, hs) in baseSegs do
    h.putStrLn s!"{j} {lo} {hi} {hs.size}"
    for ht in hs do writeHint h ht
  h.putStrLn s!"R {rowLo} {rowHi} {rows.size}"
  for row in rows do
    let mut line := ""
    for (fl, fr) in row do
      line := line ++ s!"{fl} {fr} "
    h.putStrLn line
  h.putStrLn s!"C {chunks.size}"
  for (cidx, startId, steps) in chunks do
    h.putStrLn s!"CHUNK {cidx} {startId} {steps.length}"
    for hs in steps do
      let mut line := ""
      for (hid, k) in hs do
        line := line ++ s!"{hid} {k} "
      h.putStrLn line
  h.flush

def readShardCommon {α : Type} (path : String) (parseHint : String → α) :
    IO (Array (Nat × Nat × Nat × Array α) × Nat × Nat × Array (List (Nat × Nat)) ×
        Array (Nat × Nat × List (List (Nat × Nat)))) := do
  let h ← IO.FS.Handle.mk path .read
  let bLine := (← h.getLine).trimAscii.toString
  let nb := (bLine.splitOn " ")[1]!.toNat!
  let mut baseSegs : Array (Nat × Nat × Nat × Array α) := Array.mkEmpty nb
  for _ in [0:nb] do
    let ps := (← h.getLine).trimAscii.toString.splitOn " "
    let j := ps[0]!.toNat!
    let lo := ps[1]!.toNat!
    let hi := ps[2]!.toNat!
    let nh := ps[3]!.toNat!
    let mut hs : Array α := Array.mkEmpty nh
    for _ in [0:nh] do
      hs := hs.push (parseHint (← h.getLine))
    baseSegs := baseSegs.push (j, lo, hi, hs)
  let rParts := (← h.getLine).trimAscii.toString.splitOn " "
  let rowLo := rParts[1]!.toNat!
  let rowHi := rParts[2]!.toNat!
  let nr := rParts[3]!.toNat!
  let mut rows : Array (List (Nat × Nat)) := Array.mkEmpty nr
  for _ in [0:nr] do
    let ln := (← h.getLine).trimAscii.toString
    if ln.isEmpty then rows := rows.push []
    else
      let ints := parseIntsLine ln
      let mut row : Array (Nat × Nat) := Array.mkEmpty (ints.size / 2)
      let mut idx := 0
      while idx + 1 < ints.size do
        row := row.push (ints[idx]!.toNat, ints[idx + 1]!.toNat)
        idx := idx + 2
      rows := rows.push row.toList
  let cLine := (← h.getLine).trimAscii.toString
  let nc := (cLine.splitOn " ")[1]!.toNat!
  let mut chunks : Array (Nat × Nat × List (List (Nat × Nat))) := Array.mkEmpty nc
  for _ in [0:nc] do
    let hdr := (← h.getLine).trimAscii.toString.splitOn " "
    let cidx := hdr[1]!.toNat!
    let startId := hdr[2]!.toNat!
    let nsteps := hdr[3]!.toNat!
    let mut steps : Array (List (Nat × Nat)) := Array.mkEmpty nsteps
    for _ in [0:nsteps] do
      let ln := (← h.getLine).trimAscii.toString
      if ln.isEmpty then
        steps := steps.push []
      else
        let ints := parseIntsLine ln
        let mut hs : Array (Nat × Nat) := Array.mkEmpty (ints.size / 2)
        let mut idx := 0
        while idx + 1 < ints.size do
          hs := hs.push (ints[idx]!.toNat, ints[idx + 1]!.toNat)
          idx := idx + 2
        steps := steps.push hs.toList
    chunks := chunks.push (cidx, startId, steps.toList)
  return (baseSegs, rowLo, rowHi, rows, chunks)

/-! ### Section 6: Unified `satlift_prep`, `satlift_shard`, and `satlift_assemble` commands -/

/-- `satlift_prep base tag cnfPath lratPath datDir numShards segSize chunkSteps chunkHints` -/
elab "satlift_prep" base:ident tag:str cnfPath:str lratPath:str datDir:str
    numShards:num segSize:num chunkSteps:num chunkHints:num : command => liftTermElabM do
  let t0 ← IO.monoMsNow
  let baseName := base.getId
  let tagStr := tag.getString
  let some spec := lookupInstance tagStr
    | throwError "satlift_prep: unknown instance tag {tagStr}"
  let cnfStr := cnfPath.getString
  let lratStr := lratPath.getString
  if !(← System.FilePath.pathExists cnfStr) then
    throwError "satlift_prep: missing CNF file '{cnfStr}'. Run ./Order/Hyperbolic3/scripts/fetch_satlift_data.sh first."
  if !(← System.FilePath.pathExists lratStr) then
    throwError "satlift_prep: missing LRAT file '{lratStr}'. Run ./Order/Hyperbolic3/scripts/fetch_satlift_data.sh first."
  let (F, maxV) ← readDIMACS cnfStr
  let tp ← match ← readAndTrimLRAT lratStr F.size maxV with
    | .ok p => pure p
    | .error e => throwError "satlift_prep: {e}"
  let (annHints, totalAnn) ← match annotateForBvs F tp with
    | .ok r => pure r
    | .error e => throwError "satlift_prep: {e}"

  let K := max 1 numShards.getNat
  let segSz := max 1 segSize.getNat
  let cSteps := max 1 chunkSteps.getNat
  let cHints := max 1 chunkHints.getNat
  let L := F.size
  let N := L + tp.steps.size
  let D := Nat.log2 (N + 1) + (if 2 ^ Nat.log2 (N + 1) < N + 1 then 1 else 0)
  let H := 2 ^ D / 2

  -- Build BVS LTree and CNF segments
  let mut allCl : Array (List (Nat × Bool)) := Array.mkEmpty (N + 1)
  allCl := allCl.push []
  for c in F do allCl := allCl.push c
  for s in tp.steps do allCl := allCl.push s.clause
  addDefn (nTree baseName) ltTy (buildLTreeE allCl N D)

  let mut segInfos : Array (Nat × Nat × Nat) := #[]
  let mut idx := 0
  let mut segIdx := 0
  while idx < L do
    let endIdx := min L (idx + segSz)
    let slice := F.extract idx endIdx
    addDefn (nFSeg baseName segIdx) cnfTy (balListE clTy (slice.map clauseE))
    segInfos := segInfos.push (segIdx, idx + 1, endIdx + 1)
    idx := endIdx
    segIdx := segIdx + 1
  let M := segInfos.size
  addDefn (nCnf baseName) cnfTy (cnfAppendRangeE baseName 0 M)

  let _ ← addTrueThm (nDims baseName)
    (mkApp2 (mkConst ``BVS.dimsOK) (mkRawNatLit D) (mkRawNatLit H))
  let _ ← addTrueThm (nEmpty baseName)
    (mkApp4 (mkConst ``BVS.stepEmpty4) (mkConst (nTree baseName)) (mkRawNatLit D) (mkRawNatLit H) (mkRawNatLit N))

  -- Partition LRAT steps into chunks and assign contiguously to K shards
  let mut allChunks : Array (Nat × Nat × Nat × List (List (Nat × Nat))) := #[]
  let mut ci := 0
  let mut ck := 0
  while ci < annHints.size do
    let mut cj := ci
    let mut hc := 0
    while cj < annHints.size && cj - ci < cSteps && (cj == ci || hc + annHints[cj]!.length ≤ cHints) do
      hc := hc + annHints[cj]!.length
      cj := cj + 1
    allChunks := allChunks.push (ck, L + 1 + ci, L + 1 + cj, (annHints.extract ci cj).toList)
    ci := cj; ck := ck + 1

  let actualK := min K (max 1 allChunks.size)
  let mut chunkWeights : Array Nat := Array.mkEmpty allChunks.size
  let mut totalW : Nat := 0
  for (_, _, _, st) in allChunks do
    let w := st.foldl (fun a h => a + h.length + 1) 0
    chunkWeights := chunkWeights.push w
    totalW := totalW + w

  let mut shardRanges : Array (Nat × Nat) := #[]
  let mut shardChunkArr : Array (Array (Nat × Nat × List (List (Nat × Nat)))) := Array.replicate actualK #[]
  let mut pos := 0
  let mut remW := totalW
  for s in [0:actualK] do
    let remShards := actualK - s
    let targetW := remW / remShards
    let mut curW := 0
    let startPos := pos
    while pos < allChunks.size do
      let remaining := allChunks.size - pos
      if s + 1 < actualK && remaining <= (actualK - s - 1) then break
      let (cidx, sId, _, st) := allChunks[pos]!
      shardChunkArr := shardChunkArr.set! s (shardChunkArr[s]!.push (cidx, sId, st))
      let w := chunkWeights[pos]!
      curW := curW + w
      remW := remW - w
      pos := pos + 1
      if s + 1 < actualK && curW >= targetW then break
    let (_, sId, _, _) := allChunks[startPos]!
    let (_, _, eId, _) := allChunks[pos - 1]!
    shardRanges := shardRanges.push (sId, eId)

  IO.FS.createDirAll datDir.getString

  match spec with
  | .univ2 P elems elemsName =>
    let tr := traceUniv2 elems
    if tr.clauses != F then
      throwError "satlift_prep ({tagStr}): traced CNF ({tr.clauses.size}) differs from DIMACS ({F.size})"
    let n := tr.n
    let Dn := treeDepth n; let Hn := 2 ^ Dn / 2
    let Dp := treeDepth (n * n); let Hp := 2 ^ Dp / 2
    let Dv := treeDepth tr.numVars; let Hv := 2 ^ Dv / 2
    let Df := treeDepth (max tr.fibsLR.size tr.fibsRL.size); let Hf := 2 ^ Df / 2
    let mTy := mat2Ty P
    let fTy := univ2FibTy P
    addDefn (nElemT baseName) (mkApp (mkConst ``VTree) mTy)
      (buildVTreeE mTy (elems.toArray.map fun m => some (mat2E P m)) Dn)
    addDefn (nPairT baseName) (mkApp (mkConst ``VTree) natPairTy)
      (buildVTreeE natPairTy (tr.pairInfo.map fun (r, t) => some (natPairE r t)) Dp)
    addDefn (nVarT baseName) (mkApp (mkConst ``VTree) natPairTy)
      (buildVTreeE natPairTy (tr.varInfo.map fun o => o.map fun (i, j) => natPairE i j) Dv)
    addDefn (nFibLRT baseName) (mkApp (mkConst ``VTree) fTy)
      (buildVTreeE fTy (tr.fibsLR.map fun e => some (univ2FibE P e)) Df)
    addDefn (nFibRLT baseName) (mkApp (mkConst ``VTree) fTy)
      (buildVTreeE fTy (tr.fibsRL.map fun e => some (univ2FibE P e)) Df)

    let _ ← addTrueThm (nElemOk baseName)
      (mkAppN (mkConst ``checkElemList)
        #[mkRawNatLit P, mkConst (nElemT baseName), mkRawNatLit Hn, mkConst elemsName])
    let _ ← addTrueThm (nSortLR baseName)
      (mkApp2 (mkConst ``Option.isSome [0])
        (mkApp (mkConst ``Option [0]) (mkApp2 (mkConst ``Prod [0, 0]) mTy mTy))
        (mkAppN (mkConst ``VTree.checkSorted)
          #[fTy, mkRawNatLit P, mkApp (mkConst ``Univ2Fib.key) (mkRawNatLit P),
            mkConst (nFibLRT baseName)]))
    let _ ← addTrueThm (nSortRL baseName)
      (mkApp2 (mkConst ``Option.isSome [0])
        (mkApp (mkConst ``Option [0]) (mkApp2 (mkConst ``Prod [0, 0]) mTy mTy))
        (mkAppN (mkConst ``VTree.checkSorted)
          #[fTy, mkRawNatLit P, mkApp (mkConst ``Univ2Fib.key) (mkRawNatLit P),
            mkConst (nFibRLT baseName)]))

    -- Assign segments & rows across actualK shards
    let mut shardBase : Array (Array (Nat × Nat × Nat × Array Univ2ClauseHint)) := Array.replicate actualK #[]
    for j in [0:M] do
      let (_, lo, hi) := segInfos[j]!
      let hs := tr.hints.extract (lo - 1) (hi - 1)
      let s := j % actualK
      shardBase := shardBase.set! s (shardBase[s]!.push (j, lo, hi, hs))

    let mut rowRanges : Array (Nat × Nat) := #[]
    for s in [0:actualK] do
      let rLo := (s * n) / actualK
      let rHi := ((s + 1) * n) / actualK
      rowRanges := rowRanges.push (rLo, rHi)
      let datPath := s!"{datDir.getString}/shard_{s}.dat"
      writeShardCommon datPath writeUniv2HintLine shardBase[s]! rLo rHi
        (tr.rowData.extract rLo rHi) shardChunkArr[s]!

    -- Meta: [0 (univ2), P, D, H, L, N, M, actualK, n, tr.Rmax, Hn, Hp, Hv, Hf, segLo/Hi..., shardS/E..., rowLo/Hi...]
    let mut metaVals : Array Nat := #[0, P, D, H, L, N, M, actualK, n, tr.Rmax, Hn, Hp, Hv, Hf]
    for (_, lo, hi) in segInfos do metaVals := metaVals.push lo |>.push hi
    for (sId, eId) in shardRanges do metaVals := metaVals.push sId |>.push eId
    for (rLo, rHi) in rowRanges do metaVals := metaVals.push rLo |>.push rHi
    addDefn (nMeta baseName) (mkApp (mkConst ``List [0]) natTy)
      (balListE natTy (metaVals.map mkRawNatLit))

    let t1 ← IO.monoMsNow
    logLine s!"{baseName} (univ2 {tagStr}): n={n} Rmax={tr.Rmax} vars={tr.numVars} orig={L} rup={tp.steps.size} hints={totalAnn} shards={actualK} prep={t1-t0}ms"

  | .f2 P elemsL elemsR elemsLName elemsRName =>
    let tr := traceF2 elemsL elemsR
    if tr.clauses != F then
      throwError "satlift_prep ({tagStr}): traced CNF ({tr.clauses.size}) differs from DIMACS ({F.size})"
    let n1 := tr.n1; let n2 := tr.n2
    let Dl := treeDepth n1; let Hl := 2 ^ Dl / 2
    let Dr := treeDepth n2; let Hr := 2 ^ Dr / 2
    let Df := treeDepth (max tr.fibsLR.size tr.fibsRL.size); let Hf := 2 ^ Df / 2
    let Dx := treeDepth tr.numVars; let Hx := 2 ^ Dx / 2
    let mTy := mat2Ty P
    let fTy := f2FibTy P
    addDefn (nElemLT baseName) (mkApp (mkConst ``VTree) mTy)
      (buildVTreeE mTy (elemsL.toArray.map fun m => some (mat2E P m)) Dl)
    addDefn (nElemRT baseName) (mkApp (mkConst ``VTree) mTy)
      (buildVTreeE mTy (elemsR.toArray.map fun m => some (mat2E P m)) Dr)
    let splitD := min 4 Df
    let numSubs := 2 ^ splitD
    let subD := Df - splitD
    let subLen := 2 ^ subD
    let lrEnts := tr.fibsLR.map fun e => some (f2FibE P e)
    let rlEnts := tr.fibsRL.map fun e => some (f2FibE P e)
    for subIdx in [0:numSubs] do
      addDefn (nFibLRSub baseName subIdx) (mkApp (mkConst ``VTree) fTy)
        (buildVTreeSliceE fTy lrEnts (subIdx * subLen) subD)
      addDefn (nFibRLSub baseName subIdx) (mkApp (mkConst ``VTree) fTy)
        (buildVTreeSliceE fTy rlEnts (subIdx * subLen) subD)
    addDefn (nFibLRT baseName) (mkApp (mkConst ``VTree) fTy)
      (foldVTreeNodesE fTy (nFibLRSub baseName) 0 numSubs)
    addDefn (nFibRLT baseName) (mkApp (mkConst ``VTree) fTy)
      (foldVTreeNodesE fTy (nFibRLSub baseName) 0 numSubs)
    addDefn (nXorT baseName) (mkApp (mkConst ``VTree) natPairTy)
      (buildVTreeE natPairTy (tr.xorInfo.map fun o => o.map fun (a, b) => natPairE a b) Dx)

    let _ ← addTrueThm (nElemLOk baseName)
      (mkAppN (mkConst ``checkElemList)
        #[mkRawNatLit P, mkConst (nElemLT baseName), mkRawNatLit Hl, mkConst elemsLName])
    let _ ← addTrueThm (nElemROk baseName)
      (mkAppN (mkConst ``checkElemList)
        #[mkRawNatLit P, mkConst (nElemRT baseName), mkRawNatLit Hr, mkConst elemsRName])
    let _ ← addTrueThm (nSortLR baseName)
      (mkApp2 (mkConst ``Option.isSome [0])
        (mkApp (mkConst ``Option [0]) (mkApp2 (mkConst ``Prod [0, 0]) mTy mTy))
        (mkAppN (mkConst ``VTree.checkSorted)
          #[fTy, mkRawNatLit P, mkApp (mkConst ``F2Fib.h) (mkRawNatLit P),
            mkConst (nFibLRT baseName)]))
    let _ ← addTrueThm (nSortRL baseName)
      (mkApp2 (mkConst ``Option.isSome [0])
        (mkApp (mkConst ``Option [0]) (mkApp2 (mkConst ``Prod [0, 0]) mTy mTy))
        (mkAppN (mkConst ``VTree.checkSorted)
          #[fTy, mkRawNatLit P, mkApp (mkConst ``F2Fib.h) (mkRawNatLit P),
            mkConst (nFibRLT baseName)]))

    let mut shardBase : Array (Array (Nat × Nat × Nat × Array F2ClauseHint)) := Array.replicate actualK #[]
    for j in [0:M] do
      let (_, lo, hi) := segInfos[j]!
      let hs := tr.hints.extract (lo - 1) (hi - 1)
      let s := j % actualK
      shardBase := shardBase.set! s (shardBase[s]!.push (j, lo, hi, hs))

    let mut rowRanges : Array (Nat × Nat) := #[]
    for s in [0:actualK] do
      let rLo := (s * n1) / actualK
      let rHi := ((s + 1) * n1) / actualK
      rowRanges := rowRanges.push (rLo, rHi)
      let datPath := s!"{datDir.getString}/shard_{s}.dat"
      writeShardCommon datPath writeF2HintLine shardBase[s]! rLo rHi
        (tr.rowData.extract rLo rHi) shardChunkArr[s]!

    -- Meta: [1 (f2), P, D, H, L, N, M, actualK, n1, n2, Hl, Hr, Hf, Hx, segLo/Hi..., shardS/E..., rowLo/Hi...]
    let mut metaVals : Array Nat := #[1, P, D, H, L, N, M, actualK, n1, n2, Hl, Hr, Hf, Hx]
    for (_, lo, hi) in segInfos do metaVals := metaVals.push lo |>.push hi
    for (sId, eId) in shardRanges do metaVals := metaVals.push sId |>.push eId
    for (rLo, rHi) in rowRanges do metaVals := metaVals.push rLo |>.push rHi
    addDefn (nMeta baseName) (mkApp (mkConst ``List [0]) natTy)
      (balListE natTy (metaVals.map mkRawNatLit))

    let t1 ← IO.monoMsNow
    logLine s!"{baseName} (f2 {tagStr}): n={n1}x{n2} vars={tr.numVars} orig={L} rup={tp.steps.size} hints={totalAnn} shards={actualK} prep={t1-t0}ms"

/-- `satlift_shard base datPath shardIdx` -/
elab "satlift_shard" base:ident datPath:str shardIdx:num : command => liftTermElabM <|
  withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) 200000)) <|
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 200000 }) do
  let t0 ← IO.monoMsNow
  let baseName := base.getId
  let sIdx := shardIdx.getNat
  let metaVals := (← readNatList (nMeta baseName)).toArray
  let mode := metaVals[0]!
  let P := metaVals[1]!
  let D := metaVals[2]!
  let H := metaVals[3]!
  let T := mkConst (nTree baseName)
  let lookE := mkApp2 (mkConst ``BVS.look4) T (mkRawNatLit H)
  let dimsPf := mkConst (nDims baseName)

  let runBaseAndChunks (baseSegs : Array (Nat × Nat × Nat))
      (chunks : Array (Nat × Nat × List (List (Nat × Nat)))) : TermElabM (Nat × Nat) := do
    let mut baseMs := 0
    for (j, lo, hi) in baseSegs do
      let segE := mkConst (nFSeg baseName j)
      let hiCheckE := mkApp2 (mkConst ``Nat.beq) (mkRawNatLit hi)
        (mkApp2 (mkConst ``Nat.add) (mkRawNatLit lo) (mkApp2 (mkConst ``List.length [0]) clTy segE))
      let hiName := baseName ++ Name.mkSimple s!"_hi_{j}"
      let ms1 ← addTrueThm hiName hiCheckE
      let mapClE := mkApp4 (mkConst ``List.map [0, 0]) clTy leafTy (mkConst ``BVS.Leaf.cl) segE
      let agE := mkApp4 (mkConst ``BVS.agreeSeg) T (mkRawNatLit D) (mkRawNatLit lo) mapClE
      let agName := baseName ++ Name.mkSimple s!"_ag_{j}"
      let ms2 ← addTrueThm agName agE
      baseMs := baseMs + ms1 + ms2
      let baseTy := mkApp5 (mkConst ``SatLift.BvsCNF.BaseOK) T (mkRawNatLit H) segE (mkRawNatLit lo) (mkRawNatLit hi)
      let pf := mkAppN (mkConst ``SatLift.BvsCNF.baseOK_of_agreeSeg)
        #[T, mkRawNatLit D, mkRawNatLit H, mkRawNatLit lo, mkRawNatLit hi, segE,
          dimsPf, mkConst hiName, mkConst agName]
      let _ ← addThm (nBaseSeg baseName j) baseTy pf

    let mut chunkMs := 0
    let mut chainAcc : Option (Nat × Nat × Expr) := none
    for (cidx, startId, steps) in chunks do
      let cnt := steps.length
      let endId := startId + cnt
      let sName := baseName ++ Name.mkSimple s!"_s{cidx}"
      addDefn sName stepsTy (balListE hintsTy (steps.toArray.map hintsE))
      let ckName := baseName ++ Name.mkSimple s!"_ck{cidx}"
      let chkE := mkApp3 (mkConst ``BVS.chkUR) lookE (mkRawNatLit startId) (mkConst sName)
      let ms ← addTrueThm ckName chkE
      chunkMs := chunkMs + ms
      let stepPf := mkApp4 (mkConst ``BVS.chkUR_sound) lookE (mkConst sName) (mkRawNatLit startId) (mkConst ckName)
      let stepTy := mkApp3 (mkConst ``BVS.ChainL) lookE (mkRawNatLit startId) (mkRawNatLit endId)
      let chName := baseName ++ Name.mkSimple s!"_ch{cidx}"
      let _ ← addThm chName stepTy stepPf
      match chainAcc with
      | none => chainAcc := some (startId, endId, mkConst chName)
      | some (accS, accMid, accPf) =>
        let comb := mkAppN (mkConst ``BVS.ChainL.trans)
          #[lookE, mkRawNatLit accS, mkRawNatLit accMid, mkRawNatLit endId, accPf, mkConst chName]
        chainAcc := some (accS, endId, comb)
    match chainAcc with
    | none => throwError "satlift_shard: empty shard {sIdx}"
    | some (accS, accE, accPf) =>
      let ty := mkApp3 (mkConst ``BVS.ChainL) lookE (mkRawNatLit accS) (mkRawNatLit accE)
      let _ ← addThm (nShardChain baseName sIdx) ty accPf
    return (baseMs, chunkMs)

  if mode == 0 then
    -- univ2 shard
    let n := metaVals[8]!
    let Rmax := metaVals[9]!
    let Hn := metaVals[10]!; let Hp := metaVals[11]!; let Hv := metaVals[12]!; let Hf := metaVals[13]!
    let elemT := mkConst (nElemT baseName)
    let pairT := mkConst (nPairT baseName)
    let varT := mkConst (nVarT baseName)
    let fibLRT := mkConst (nFibLRT baseName)
    let fibRLT := mkConst (nFibRLT baseName)
    let (baseSegs, rowLo, rowHi, rows, chunks) ← readShardCommon datPath.getString parseUniv2HintLine
    let (baseMs, chunkMs) ← runBaseAndChunks (baseSegs.map fun (j, lo, hi, _) => (j, lo, hi)) chunks
    -- Soundness checks for assigned clause segments
    let mut segMs := 0
    for (j, _, _, hs) in baseSegs do
      let segE := mkConst (nFSeg baseName j)
      let hDefName := baseName ++ Name.mkSimple s!"_sh_{j}"
      addDefn hDefName (mkApp (mkConst ``List [0]) univ2HintTy) (balListE univ2HintTy (hs.map univ2HintE))
      let chkE := mkAppN (mkConst ``checkUniv2Seg)
        #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
          fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax, segE, mkConst hDefName]
      let ckName := baseName ++ Name.mkSimple s!"_sck_{j}"
      let ms ← addTrueThm ckName chkE
      segMs := segMs + ms
      let valTy := mkAppN (mkConst ``Univ2SegValid)
        #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
          fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax, segE]
      let pf := mkAppN (mkConst ``checkUniv2Seg_sound)
        #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
          fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax, segE, mkConst hDefName,
          mkConst ckName]
      let _ ← addThm (nSegVal baseName j) valTy pf
    -- Soundness check for assigned row slice `[rowLo, rowHi)`
    let rDefName := baseName ++ Name.mkSimple s!"_rd_s{sIdx}"
    let rowsE := balListE natPairListTy (rows.map fun r => balListE natPairTy (r.toArray.map fun (a, b) => natPairE a b))
    addDefn rDefName natPairListListTy rowsE
    let rChkE := mkAppN (mkConst ``checkUniv2Rows)
      #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax,
        mkRawNatLit rowLo, mkRawNatLit rowHi, mkConst rDefName]
    let rCkName := baseName ++ Name.mkSimple s!"_rck_s{sIdx}"
    let rowMs ← addTrueThm rCkName rChkE
    let rowTy := mkAppN (mkConst ``Univ2RowOK)
      #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax,
        mkRawNatLit rowLo, mkRawNatLit rowHi]
    let rowPf := mkAppN (mkConst ``checkUniv2Rows_sound)
      #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax,
        mkRawNatLit rowLo, mkRawNatLit rowHi, mkConst rDefName, mkConst rCkName]
    let _ ← addThm (nShardRow baseName sIdx) rowTy rowPf
    let t1 ← IO.monoMsNow
    logLine s!"{baseName} shard {sIdx} (univ2): base={baseMs}ms seg={segMs}ms rows[{rowLo}..{rowHi})={rowMs}ms lrat={chunkMs}ms total={t1-t0}ms"
  else
    -- f2 shard
    let K := metaVals[7]!
    let n1 := metaVals[8]!; let n2 := metaVals[9]!
    let Hl := metaVals[10]!; let Hr := metaVals[11]!; let Hf := metaVals[12]!; let Hx := metaVals[13]!
    let elemLT := mkConst (nElemLT baseName)
    let elemRT := mkConst (nElemRT baseName)
    let fibLRT := mkConst (nFibLRT baseName)
    let fibRLT := mkConst (nFibRLT baseName)
    let xorT := mkConst (nXorT baseName)
    let numSubs := min 16 (max 1 (2 * Hf))
    let mut fibMs := 0
    for idx in [0:numSubs] do
      if idx % K == sIdx then
        let subLR := mkConst (nFibLRSub baseName idx)
        let ckLRName := baseName ++ Name.mkSimple s!"_flrck_{idx}"
        let ms1 ← addTrueThm ckLRName
          (mkAppN (mkConst ``checkF2FibTree)
            #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
              mkRawNatLit n1, mkRawNatLit n2, boolE true, subLR])
        let _ ← addThm (nFibLRSubOk baseName idx)
          (mkAppN (mkConst ``F2FibTreeOK)
            #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
              mkRawNatLit n1, mkRawNatLit n2, boolE true, subLR])
          (mkAppN (mkConst ``checkF2FibTree_sound)
            #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
              mkRawNatLit n1, mkRawNatLit n2, boolE true, subLR, mkConst ckLRName])
        let subRL := mkConst (nFibRLSub baseName idx)
        let ckRLName := baseName ++ Name.mkSimple s!"_frlck_{idx}"
        let ms2 ← addTrueThm ckRLName
          (mkAppN (mkConst ``checkF2FibTree)
            #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
              mkRawNatLit n1, mkRawNatLit n2, boolE false, subRL])
        let _ ← addThm (nFibRLSubOk baseName idx)
          (mkAppN (mkConst ``F2FibTreeOK)
            #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
              mkRawNatLit n1, mkRawNatLit n2, boolE false, subRL])
          (mkAppN (mkConst ``checkF2FibTree_sound)
            #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
              mkRawNatLit n1, mkRawNatLit n2, boolE false, subRL, mkConst ckRLName])
        fibMs := fibMs + ms1 + ms2
    let (baseSegs, rowLo, rowHi, rows, chunks) ← readShardCommon datPath.getString parseF2HintLine
    let (baseMs, chunkMs) ← runBaseAndChunks (baseSegs.map fun (j, lo, hi, _) => (j, lo, hi)) chunks
    let mut segMs := 0
    for (j, _, _, hs) in baseSegs do
      let segE := mkConst (nFSeg baseName j)
      let hDefName := baseName ++ Name.mkSimple s!"_sh_{j}"
      addDefn hDefName (mkApp (mkConst ``List [0]) f2HintTy) (balListE f2HintTy (hs.map f2HintE))
      let chkE := mkAppN (mkConst ``checkF2Seg)
        #[mkRawNatLit P, fibLRT, fibRLT, mkRawNatLit Hf, xorT, mkRawNatLit Hx,
          mkRawNatLit n1, mkRawNatLit n2, segE, mkConst hDefName]
      let ckName := baseName ++ Name.mkSimple s!"_sck_{j}"
      let ms ← addTrueThm ckName chkE
      segMs := segMs + ms
      let valTy := mkAppN (mkConst ``F2SegValid)
        #[mkRawNatLit P, fibLRT, fibRLT, mkRawNatLit Hf, xorT, mkRawNatLit Hx,
          mkRawNatLit n1, mkRawNatLit n2, segE]
      let pf := mkAppN (mkConst ``checkF2Seg_sound)
        #[mkRawNatLit P, fibLRT, fibRLT, mkRawNatLit Hf, xorT, mkRawNatLit Hx,
          mkRawNatLit n1, mkRawNatLit n2, segE, mkConst hDefName, mkConst ckName]
      let _ ← addThm (nSegVal baseName j) valTy pf
    let rDefName := baseName ++ Name.mkSimple s!"_rd_s{sIdx}"
    let rowsE := balListE natPairListTy (rows.map fun r => balListE natPairTy (r.toArray.map fun (a, b) => natPairE a b))
    addDefn rDefName natPairListListTy rowsE
    let rChkE := mkAppN (mkConst ``checkF2Rows)
      #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n1, mkRawNatLit n2,
        mkRawNatLit rowLo, mkRawNatLit rowHi, mkConst rDefName]
    let rCkName := baseName ++ Name.mkSimple s!"_rck_s{sIdx}"
    let rowMs ← addTrueThm rCkName rChkE
    let rowTy := mkAppN (mkConst ``F2RowOK)
      #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n1, mkRawNatLit n2,
        mkRawNatLit rowLo, mkRawNatLit rowHi]
    let rowPf := mkAppN (mkConst ``checkF2Rows_sound)
      #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n1, mkRawNatLit n2,
        mkRawNatLit rowLo, mkRawNatLit rowHi, mkConst rDefName, mkConst rCkName]
    let _ ← addThm (nShardRow baseName sIdx) rowTy rowPf
    let t1 ← IO.monoMsNow
    logLine s!"{baseName} shard {sIdx} (f2): fibs={fibMs}ms base={baseMs}ms seg={segMs}ms rows[{rowLo}..{rowHi})={rowMs}ms lrat={chunkMs}ms total={t1-t0}ms"

/-- `satlift_assemble base tag` -/
elab "satlift_assemble" base:ident tag:str : command => liftTermElabM do
  let t0 ← IO.monoMsNow
  let baseName := base.getId
  let tagStr := tag.getString
  let some spec := lookupInstance tagStr
    | throwError "satlift_assemble: unknown instance tag {tagStr}"
  let metaVals := (← readNatList (nMeta baseName)).toArray
  let mode := metaVals[0]!
  let P := metaVals[1]!
  let D := metaVals[2]!
  let H := metaVals[3]!
  let L := metaVals[4]!
  let N := metaVals[5]!
  let M := metaVals[6]!
  let K := metaVals[7]!
  let T := mkConst (nTree baseName)
  let lookE := mkApp2 (mkConst ``BVS.look4) T (mkRawNatLit H)
  let segOff := 14
  let shardOff := segOff + 2 * M
  let rowOff := shardOff + 2 * K

  let (_, _, _, basePf) := foldBaseRange baseName T H segOff metaVals 0 M
  let mut chS := metaVals[shardOff]!
  let mut chPf := mkConst (nShardChain baseName 0)
  for s in [1:K] do
    let sStart := metaVals[shardOff + 2 * s]!
    let sEnd := metaVals[shardOff + 2 * s + 1]!
    chPf := mkAppN (mkConst ``BVS.ChainL.trans)
      #[lookE, mkRawNatLit chS, mkRawNatLit sStart, mkRawNatLit sEnd, chPf, mkConst (nShardChain baseName s)]

  let cnfE := mkConst (nCnf baseName)
  let unsatTy := mkApp (mkConst ``SatLift.BvsCNF.CnfUnsat) cnfE
  let unsatPf := mkAppN (mkConst ``SatLift.BvsCNF.unsat_of_bvs)
    #[cnfE, T, mkRawNatLit D, mkRawNatLit H, mkRawNatLit L, mkRawNatLit N,
      basePf, chPf, mkConst (nEmpty baseName)]
  let _ ← addThm (baseName ++ `unsat) unsatTy unsatPf

  match spec with
  | .univ2 _ _ elemsName =>
    if mode != 0 then throwError "mode mismatch"
    let n := metaVals[8]!; let Rmax := metaVals[9]!
    let Hn := metaVals[10]!; let Hp := metaVals[11]!; let Hv := metaVals[12]!; let Hf := metaVals[13]!
    let elemT := mkConst (nElemT baseName)
    let pairT := mkConst (nPairT baseName)
    let varT := mkConst (nVarT baseName)
    let fibLRT := mkConst (nFibLRT baseName)
    let fibRLT := mkConst (nFibRLT baseName)
    let (_, segsPf) := foldUniv2SegRange baseName P elemT pairT varT fibLRT fibRLT Hn Hp Hv Hf n Rmax 0 M
    let mut rLo0 := metaVals[rowOff]!
    let mut rowPf := mkConst (nShardRow baseName 0)
    for s in [1:K] do
      let sLo := metaVals[rowOff + 2 * s]!
      let sHi := metaVals[rowOff + 2 * s + 1]!
      rowPf := mkAppN (mkConst ``Univ2RowOK.trans)
        #[mkRawNatLit P, elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
          fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n, mkRawNatLit Rmax,
          mkRawNatLit rLo0, mkRawNatLit sLo, mkRawNatLit sHi, rowPf, mkConst (nShardRow baseName s)]
    let bundleTy := mkApp3 (mkConst ``Univ2CertBundle) (mkRawNatLit P) (mkConst elemsName) cnfE
    let bundleVal := mkAppN (mkConst ``Univ2CertBundle.mk)
      #[mkRawNatLit P, mkConst elemsName, cnfE,
        elemT, mkRawNatLit Hn, pairT, mkRawNatLit Hp, varT, mkRawNatLit Hv,
        fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit Rmax,
        mkConst (nElemOk baseName), mkConst (nSortLR baseName), mkConst (nSortRL baseName),
        rowPf, segsPf, mkConst (baseName ++ `unsat)]
    addDefn (baseName ++ `bundle) bundleTy bundleVal
    let t1 ← IO.monoMsNow
    logLine s!"{baseName}: assembled Univ2CertBundle in {t1-t0}ms"
  | .f2 _ _ _ elemsLName elemsRName =>
    if mode != 1 then throwError "mode mismatch"
    let n1 := metaVals[8]!; let n2 := metaVals[9]!
    let Hl := metaVals[10]!; let Hr := metaVals[11]!; let Hf := metaVals[12]!; let Hx := metaVals[13]!
    let elemLT := mkConst (nElemLT baseName)
    let elemRT := mkConst (nElemRT baseName)
    let fibLRT := mkConst (nFibLRT baseName)
    let fibRLT := mkConst (nFibRLT baseName)
    let xorT := mkConst (nXorT baseName)
    let (_, segsPf) := foldF2SegRange baseName P fibLRT fibRLT xorT Hf Hx n1 n2 0 M
    let mut rLo0 := metaVals[rowOff]!
    let mut rowPf := mkConst (nShardRow baseName 0)
    for s in [1:K] do
      let sLo := metaVals[rowOff + 2 * s]!
      let sHi := metaVals[rowOff + 2 * s + 1]!
      rowPf := mkAppN (mkConst ``F2RowOK.trans)
        #[mkRawNatLit P, elemLT, elemRT, mkRawNatLit Hl, mkRawNatLit Hr,
          fibLRT, fibRLT, mkRawNatLit Hf, mkRawNatLit n1, mkRawNatLit n2,
          mkRawNatLit rLo0, mkRawNatLit sLo, mkRawNatLit sHi, rowPf, mkConst (nShardRow baseName s)]
    let numSubs := min 16 (max 1 (2 * Hf))
    let (_, fibLRPf) := foldF2FibOkRange P elemLT elemRT Hl Hr n1 n2 true
      (nFibLRSub baseName) (nFibLRSubOk baseName) 0 numSubs
    let (_, fibRLPf) := foldF2FibOkRange P elemLT elemRT Hl Hr n1 n2 false
      (nFibRLSub baseName) (nFibRLSubOk baseName) 0 numSubs
    let bundleTy := mkApp4 (mkConst ``F2CertBundle) (mkRawNatLit P)
      (mkConst elemsLName) (mkConst elemsRName) cnfE
    let bundleVal := mkAppN (mkConst ``F2CertBundle.mk)
      #[mkRawNatLit P, mkConst elemsLName, mkConst elemsRName, cnfE,
        elemLT, mkRawNatLit Hl, elemRT, mkRawNatLit Hr, fibLRT, fibRLT, mkRawNatLit Hf,
        xorT, mkRawNatLit Hx,
        mkConst (nElemLOk baseName), mkConst (nElemROk baseName),
        mkConst (nSortLR baseName), mkConst (nSortRL baseName),
        fibLRPf, fibRLPf,
        rowPf, segsPf, mkConst (baseName ++ `unsat)]
    addDefn (baseName ++ `bundle) bundleTy bundleVal
    let t1 ← IO.monoMsNow
    logLine s!"{baseName}: assembled F2CertBundle in {t1-t0}ms"

end SatLift.BvsDriver
