module
public import Order.Hyperbolic3.M036.MovePoolEngine

/-!
# Zero-hint cluster-tree `ScaledClosed` verifier and soundness engine (`CoverVerifier`)

Defines the compact zero-hint certificate types (`ClosedCert`, `CoverLeaf`), the pure-kernel
fixed-point + 10-bit pure-`Nat` verifier (`checkCoverLeaf`), and proves the unconditional
soundness theorem `checkCoverLeaf_sound` connecting any verified `CoverLeaf` to
`CoverPrune.BoxCovered` (and hence via `CoverPrune.up_of_boxTree` directly to frozen
`UniqueProds M036.G`).
-/

@[expose] public section
namespace M036.CoverVerifier

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Sym M036.Faithful M036.FullBase M036.FullPool M036.CoverBase
open M036.SharpBounds M036.CoverGeom M036.CoverPrune M036.MovePoolBase M036.MovePoolEngine

/-! ## Part 1: Compact zero-hint certificate types and `2^32` enclosure primitives -/

/-- Zero-hint closed derivation tree certificate.
`code` packs `(i, j, c1, c2, r1, r2)` in base 64.
Each child location `loc` packs `(rg, fb, path)` as `rg + 6 * (fb + 8 * path)`. -/
inductive ClosedCert where
  | leaf0 (code : Nat)
  | branch1 (code loc : Nat) (sub : ClosedCert)
  | branchN (code : Nat) (children : List (Nat × ClosedCert))

/-- Leaf certificate for `CoverPrune.BoxTree`. -/
inductive CoverLeaf where
  | outsideGeom
  | anchorOutside
  | closed (αIdx : Fin 4) (cert : ClosedCert)

def matA32 : FMat :=
  ⟨⟨1510097858, 6436126961⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨637385789, -2716576175⟩⟩
def upperA32 : Int := 7175665309

private lemma matA32_eq : matA32 = evalMat32 1 1 (Five.coeff [a]) := by decide +kernel
private lemma upperA32_eq : upperA32 = MovePoolEngine.isqrtHi (fmatRaw matA32) + 4 := by decide +kernel

/-! ### Fast pure-`Nat` kernel square root and arithmetic primitives -/

/-- 4-bit binary-search initial upper bound for `√n` (within factor 4 for all `n < 2^96`). -/
def isqrtInitFast (n : Nat) : Nat :=
  match Nat.blt n 281474976710656 with -- < 2^48
  | true =>
    match Nat.blt n 16777216 with -- < 2^24
    | true =>
      match Nat.blt n 4096 with -- < 2^12
      | true => match Nat.blt n 64 with | true => 8 | false => 64
      | false => match Nat.blt n 262144 with | true => 512 | false => 4096
    | false =>
      match Nat.blt n 68719476736 with -- < 2^36
      | true => match Nat.blt n 1073741824 with | true => 32768 | false => 262144
      | false => match Nat.blt n 4398046511104 with | true => 2097152 | false => 16777216
  | false =>
    match Nat.blt n 4722366482869645213696 with -- < 2^72
    | true =>
      match Nat.blt n 1152921504606846976 with -- < 2^60
      | true => match Nat.blt n 18014398509481984 with | true => 134217728 | false => 1073741824
      | false => match Nat.blt n 73786976294838206464 with | true => 8589934592 | false => 68719476736
    | false =>
      match Nat.blt n 79228162514264337593543950336 with -- < 2^96
      | true =>
        match Nat.blt n 19342813113834066795298816 with -- < 2^84
        | true => match Nat.blt n 302231454903657293676544 with | true => 549755813888 | false => 4398046511104
        | false => match Nat.blt n 1237940039285380274899124224 with | true => 35184372088832 | false => 281474976710656
      | false =>
        match Nat.blt n 340282366920938463463374607431768211456 with
        | true => 18446744073709551616
        | false => n

def isqrtNewtonFast (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
    let x' := Nat.div (Nat.add x (Nat.div n x)) 2
    match Nat.blt x' x with
    | true => isqrtNewtonFast n k x'
    | false => x

@[inline] def isqrtNatFast (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => n
  | false => isqrtNewtonFast n 16 (isqrtInitFast n)

@[inline] def isqrtLo (n : Int) : Int :=
  match n with
  | Int.negSucc _ => 0
  | Int.ofNat m =>
    let s := isqrtNatFast m
    match Nat.ble (Nat.mul s s) m with
    | true => Int.ofNat s
    | false => 0

@[inline] def isqrtHi (n : Int) : Int :=
  match n with
  | Int.negSucc _ => 0
  | Int.ofNat m =>
    let s := isqrtNatFast m
    match Nat.ble m (Nat.mul s s) with
    | true => Int.ofNat s
    | false =>
      let s1 := Nat.add s 1
      match Nat.ble m (Nat.mul s1 s1) with
      | true => Int.ofNat s1
      | false => Int.ofNat m

private lemma isqrtLo_nonneg (n : Int) : 0 ≤ isqrtLo n := by
  unfold isqrtLo; cases n with
  | negSucc _ => dsimp only; omega
  | ofNat m =>
    dsimp only
    cases Nat.ble _ _
    · dsimp only; omega
    · dsimp only; exact Int.natCast_nonneg _

private lemma isqrtLo_sq_le {n : Int} (hn : 0 ≤ n) : isqrtLo n * isqrtLo n ≤ n := by
  unfold isqrtLo; cases n with
  | negSucc _ => omega
  | ofNat m =>
    dsimp only
    cases h : Nat.ble (Nat.mul (isqrtNatFast m) (isqrtNatFast m)) m
    · dsimp only; omega
    · dsimp only
      have hle : isqrtNatFast m * isqrtNatFast m ≤ m := Nat.ble_eq.mp h
      exact Int.ofNat_le.mpr hle

private lemma isqrtHi_nonneg (n : Int) : 0 ≤ isqrtHi n := by
  unfold isqrtHi; cases n with
  | negSucc _ => dsimp only; omega
  | ofNat m =>
    dsimp only
    cases Nat.ble _ _
    · dsimp only
      cases Nat.ble _ _ <;> (dsimp only; exact Int.natCast_nonneg _)
    · dsimp only; exact Int.natCast_nonneg _

private lemma le_isqrtHi_sq {n : Int} (hn : 0 ≤ n) : n ≤ isqrtHi n * isqrtHi n := by
  unfold isqrtHi; cases n with
  | negSucc _ => omega
  | ofNat m =>
    dsimp only
    cases h1 : Nat.ble m (Nat.mul (isqrtNatFast m) (isqrtNatFast m))
    · dsimp only
      cases h2 : Nat.ble m (Nat.mul (Nat.add (isqrtNatFast m) 1) (Nat.add (isqrtNatFast m) 1))
      · dsimp only
        exact Int.ofNat_le.mpr (Nat.le_mul_self m)
      · dsimp only
        exact Int.ofNat_le.mpr (Nat.ble_eq.mp h2)
    · dsimp only
      exact Int.ofNat_le.mpr (Nat.ble_eq.mp h1)

@[inline] def absDiffP (a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => Nat.sub a b
  | false => Nat.sub b a

@[inline] def intLtFast (a : Nat) : Int → Bool
  | Int.ofNat m => Nat.blt a m
  | Int.negSucc _ => false

@[inline] def divUp32 (a b : Int) : Int := (a * S32 + b - 1) / b
@[inline] def areaHi (v w : FV) : Int := isqrtHi (farea v w).raw + 2
@[inline] def dotHi (v w : FV) : Int := isqrtHi (fdot v w).raw + 2

def makePt (v w : FV) (e rad : Int) : EncPt :=
  let vn := isqrtHi v.raw
  let wn := isqrtHi w.raw
  let dev := e + prod32 rad (wn + e)
  ⟨v, w, e, vn, wn, dev, vn + dev⟩

def movedPt (p : EncPt) (g : FMat) (gUpper rad : Int) : EncPt :=
  let e' := up32 (gUpper * p.e + 4 * max p.vn p.wn) + 2
  makePt (g.apply p.v) (g.apply p.w) e' rad

def crossHi (x y : EncPt) : Int :=
  dotHi x.v y.v + prod32 x.dev y.hi + prod32 y.dev x.hi

def errCross (rt ru : Int) (x y : EncPt) : Int :=
  let slope := prod32 rt (areaHi x.w y.v) + prod32 ru (areaHi x.v y.w) +
               prod32 (prod32 rt ru) (areaHi x.w y.w)
  2 + slope + prod32 (x.e + prod32 rt x.e) y.hi + prod32 (y.e + prod32 ru y.e) x.hi

def capPt (D : Int) (x y : EncPt) (den : Int) : Int :=
  let up := isqrtHi (x.hi * x.hi + y.hi * y.hi + 2 * S32 * crossHi x y)
  divUp32 (prod32 up D) den

def impossiblePt (rt ru D : Int) (x y : EncPt) : Bool :=
  let thr := D + errCross rt ru x y
  decide (0 ≤ thr ∧ thr * thr < (farea x.v y.v).raw)

def bigPt (g : FMat) (gUpper : Int) (x : EncPt) (K : Int) : Bool :=
  let v := g.apply x.v
  let thr := K + up32 (gUpper * x.dev + 4 * x.vn) + 2
  decide (0 ≤ thr ∧ thr * thr < v.raw)

/-! ## Part 2: 10-bit pure-`Nat` vector quantization and zero-hint `ClusterTree` DFS -/

structure Vec10 where
  x1r : Nat
  x1i : Nat
  x2r : Nat
  x2i : Nat
  norm10 : Nat
  dev10 : Nat

def quantCoord10 (c : Int) : Option Nat :=
  let q := (c + 2097152) / 4194304 + 32768
  if 0 ≤ q then some q.toNat else none

def quantPt10 (p : EncPt) : Option Vec10 :=
  match quantCoord10 p.v.a.x, quantCoord10 p.v.a.y,
        quantCoord10 p.v.b.x, quantCoord10 p.v.b.y with
  | some x1r, some x1i, some x2r, some x2i =>
    let d1r : Int := (x1r : Int) - 32768
    let d1i : Int := (x1i : Int) - 32768
    let d2r : Int := (x2r : Int) - 32768
    let d2i : Int := (x2i : Int) - 32768
    let n10 := (isqrtHi (d1r * d1r + d1i * d1i + d2r * d2r + d2i * d2i)).toNat
    let dev10 := if p.dev ≤ 0 then 1 else ((p.dev + 4194303) / 4194304 + 1).toNat
    some ⟨x1r, x1i, x2r, x2i, n10, dev10⟩
  | _, _, _, _ => none

@[inline] def ceil10 (a : Int) : Nat :=
  if a ≤ 0 then 0 else ((a + 4194303) / 4194304).toNat

/-- Compute 10-bit quantized `mq * xq` (offset `32768`) if all coordinates stay in `[-32, 32)`. -/
def applyQuant10 (e : MoveEntry) (x : Vec10) : Option (Nat × Nat × Nat × Nat) :=
  let sx := x.x1r + x.x1i + x.x2r + x.x2i
  let sxr := x.x1r + x.x2r
  let sxi := x.x1i + x.x2i
  let r1p := e.m0 * x.x1r + e.m2 * x.x2r + 32768 * (e.m1 + e.m3 + sxi)
  let r1m := e.m1 * x.x1i + e.m3 * x.x2i + 32768 * (e.m0 + e.m2 + sxr)
  let i1p := e.m0 * x.x1i + e.m1 * x.x1r + e.m2 * x.x2i + e.m3 * x.x2r + 4294967296
  let i1m := 32768 * (e.m0 + e.m1 + e.m2 + e.m3 + sx)
  let r2p := e.m4 * x.x1r + e.m6 * x.x2r + 32768 * (e.m5 + e.m7 + sxi)
  let r2m := e.m5 * x.x1i + e.m7 * x.x2i + 32768 * (e.m4 + e.m6 + sxr)
  let i2p := e.m4 * x.x1i + e.m5 * x.x1r + e.m6 * x.x2i + e.m7 * x.x2r + 4294967296
  let i2m := 32768 * (e.m4 + e.m5 + e.m6 + e.m7 + sx)
  let off := 33554432 -- 32768 * 1024
  if Nat.ble r1m (r1p + off) && Nat.ble i1m (i1p + off) &&
     Nat.ble r2m (r2p + off) && Nat.ble i2m (i2p + off) then
    some ((r1p + off - r1m) / 1024, (i1p + off - i1m) / 1024,
          (r2p + off - r2m) / 1024, (i2p + off - i2m) / 1024)
  else none

def checkWedgeListX (D10 K10 xerr10 : Nat) (gx1r gx1i gx2r gx2i : Nat) : List Vec10 → Bool
  | [] => false
  | q :: qs =>
    let werr := ((xerr10 + 2) * q.norm10 + K10 * q.dev10 + 1023) / 1024
    if checkWedge10Nat gx1r gx1i gx2r gx2i q.x1r q.x1i q.x2r q.x2i (D10 + werr) then true
    else checkWedgeListX D10 K10 xerr10 gx1r gx1i gx2r gx2i qs

def checkWedgeListY (D10 L10 yerr10 : Nat) (gy1r gy1i gy2r gy2i : Nat) : List Vec10 → Bool
  | [] => false
  | p :: ps =>
    let werr := ((yerr10 + 2) * p.norm10 + L10 * p.dev10 + 1023) / 1024
    if checkWedge10Nat p.x1r p.x1i p.x2r p.x2i gy1r gy1i gy2r gy2i (D10 + werr) then true
    else checkWedgeListY D10 L10 yerr10 gy1r gy1i gy2r gy2i ps

def checkLeafPruned (rt ru D curK curL : Int) (D10 K10 L10 : Nat) (xFirst : Bool)
    (x y : EncPt) (x10 y10 : Option Vec10)
    (rows cols : List EncPt) (rows10 cols10 : List Vec10) (e : MoveEntry) : Bool :=
  let fastOk :=
    match x10, y10 with
    | some vx, some vy =>
      let xerr := (e.upper10 * vx.dev10 + 3 * vx.norm10 + 1023) / 1024
      let yerr := (e.upper10 * vy.dev10 + 3 * vy.norm10 + 1023) / 1024
      let normPruned :=
        if xFirst then
          checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First
            vx.x1r vx.x1i vx.x2r vx.x2i (K10 + xerr) ||
          checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First
            vy.x1r vy.x1i vy.x2r vy.x2i (L10 + yerr)
        else
          checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First
            vy.x1r vy.x1i vy.x2r vy.x2i (L10 + yerr) ||
          checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First
            vx.x1r vx.x1i vx.x2r vx.x2i (K10 + xerr)
      if normPruned then true
      else
        let wx :=
          match applyQuant10 e vx with
          | some (g1r, g1i, g2r, g2i) => checkWedgeListX D10 K10 xerr g1r g1i g2r g2i cols10
          | none => false
        if wx then true
        else
          match applyQuant10 e vy with
          | some (g1r, g1i, g2r, g2i) => checkWedgeListY D10 L10 yerr g1r g1i g2r g2i rows10
          | none => false
    | _, _ => false
  if fastOk then true
  else
    if bigPt e.mat e.upper x curK || bigPt e.mat e.upper y curL then true
    else
      let a := movedPt x e.mat e.upper rt
      if cols.any (fun c => impossiblePt rt ru D a c) then true
      else
        let b := movedPt y e.mat e.upper ru
        rows.any (fun r => impossiblePt rt ru D r b)

def hasPackedV (pv : Nat) : List Nat → Bool
  | [] => false
  | k :: rest => if k == pv then true else hasPackedV pv rest

/-- Non-recursive-over-`ClosedCert` zero-hint `ClusterTree` DFS: checks that every leaf move
`e` with `e.lower ≤ lim` either has `e.packedV ∈ survivors` or is pruned by `checkLeafPruned`. -/
def checkClusterBranch (rt ru D curK curL lim : Int) (D10 K10 L10 : Nat) (xFirst : Bool)
    (x y : EncPt) (x10 y10 : Option Vec10)
    (rows cols : List EncPt) (rows10 cols10 : List Vec10)
    (survivors : List Nat) : ClusterTree → Bool
  | .empty => true
  | .leaf e =>
    if lim < e.lower then true
    else if hasPackedV e.packedV survivors then true
    else checkLeafPruned rt ru D curK curL D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 e
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
    if lim < minF then true
    else
      let pruned :=
        match x10, y10 with
        | some vx, some vy =>
          let xthr := K10 + (maxU10 * vx.dev10 + 1023) / 1024
          let ythr := L10 + (maxU10 * vy.dev10 + 1023) / 1024
          if xFirst then
            checkBlochClusterNat vx.x1r vx.x1i vx.x2r vx.x2i vx.norm10 xthr v1r v1i v2r v2i a10 b10 ||
            checkBlochClusterNat vy.x1r vy.x1i vy.x2r vy.x2i vy.norm10 ythr v1r v1i v2r v2i a10 b10
          else
            checkBlochClusterNat vy.x1r vy.x1i vy.x2r vy.x2i vy.norm10 ythr v1r v1i v2r v2i a10 b10 ||
            checkBlochClusterNat vx.x1r vx.x1i vx.x2r vx.x2i vx.norm10 xthr v1r v1i v2r v2i a10 b10
        | _, _ => false
      if pruned then true
      else
        checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 survivors c0 &&
        checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 survivors c1
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
    if lim < minF then true
    else
      let pruned :=
        match x10, y10 with
        | some vx, some vy =>
          let xthr := K10 + (maxU10 * vx.dev10 + 1023) / 1024
          let ythr := L10 + (maxU10 * vy.dev10 + 1023) / 1024
          if xFirst then
            checkBlochClusterNat vx.x1r vx.x1i vx.x2r vx.x2i vx.norm10 xthr v1r v1i v2r v2i a10 b10 ||
            checkBlochClusterNat vy.x1r vy.x1i vy.x2r vy.x2i vy.norm10 ythr v1r v1i v2r v2i a10 b10
          else
            checkBlochClusterNat vy.x1r vy.x1i vy.x2r vy.x2i vy.norm10 ythr v1r v1i v2r v2i a10 b10 ||
            checkBlochClusterNat vx.x1r vx.x1i vx.x2r vx.x2i vx.norm10 xthr v1r v1i v2r v2i a10 b10
        | _, _ => false
      if pruned then true
      else
        checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 survivors c0 &&
        checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 survivors c1 &&
        checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 survivors c2 &&
        checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst x y x10 y10 rows cols rows10 cols10 survivors c3

/-- Precomputed per-vector constants for fast pure-`Nat` Bloch and leaf norm checks. -/
structure Vec10Pre where
  x1r : Nat
  x1i : Nat
  x2r : Nat
  x2i : Nat
  norm10 : Nat
  dev10 : Nat
  thrBase : Nat
  sx : Nat
  sxr : Nat
  sxi : Nat
  c_1i2r : Nat
  c_1r2i : Nat
  c_2r2i : Nat
  c_1r1i : Nat
  c_all : Nat
  c_xr : Nat
  c_xi : Nat

def mkVec10Pre (v : Vec10) (thrBase : Nat) : Vec10Pre :=
  let sx := Nat.add (Nat.add (Nat.add v.x1r v.x1i) v.x2r) v.x2i
  let sxr := Nat.add v.x1r v.x2r
  let sxi := Nat.add v.x1i v.x2i
  ⟨v.x1r, v.x1i, v.x2r, v.x2i, v.norm10, v.dev10, thrBase, sx, sxr, sxi,
   Nat.mul 1024 (Nat.add v.x1i v.x2r),
   Nat.mul 1024 (Nat.add v.x1r v.x2i),
   Nat.mul 1024 (Nat.add v.x2r v.x2i),
   Nat.mul 1024 (Nat.add v.x1r v.x1i),
   Nat.mul 1024 sx,
   Nat.mul 1024 sxr,
   Nat.mul 1024 sxi⟩

def checkBlochBandP (aw2 t6sq b10 dr di : Nat) : Bool :=
  let b2d2 := Nat.mul (Nat.mul b10 b10) (Nat.add (Nat.mul dr dr) (Nat.mul di di))
  let tb := Nat.add t6sq b2d2
  match Nat.ble aw2 tb with
  | true => false
  | false =>
    let diff := Nat.sub aw2 tb
    Nat.blt (Nat.mul (Nat.mul 4 t6sq) b2d2) (Nat.mul diff diff)

def checkBlochDotP (p : Vec10Pre) (aw2 t6sq v1r v1i v2r v2i b10 : Nat) : Bool :=
  let drp := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v1r) (Nat.mul p.x1i v1i)) (Nat.mul p.x2r v2r)) (Nat.mul p.x2i v2i)) 134217728
  let drm := Nat.add (Nat.mul 32768 (Nat.add (Nat.add (Nat.add v1r v1i) v2r) v2i)) p.c_all
  let dr := absDiffP drp drm
  let dip := Nat.add (Nat.add (Nat.add (Nat.mul p.x1i v1r) (Nat.mul p.x2i v2r)) (Nat.mul 32768 (Nat.add v1i v2i))) p.c_xr
  let dim := Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v1i) (Nat.mul p.x2r v2i)) (Nat.mul 32768 (Nat.add v1r v2r))) p.c_xi
  let di := absDiffP dip dim
  checkBlochBandP aw2 t6sq b10 dr di

def checkBlochAfterWedgeP (p : Vec10Pre) (thr10 aw2 t6sq v1r v1i v2r v2i b10 : Nat) : Bool :=
  match Nat.ble aw2 t6sq with
  | true => false
  | false =>
    let rfast := Nat.add (Nat.mul 1024 thr10) (Nat.mul b10 p.norm10)
    match Nat.blt (Nat.mul 1048576 (Nat.mul rfast rfast)) aw2 with
    | true => true
    | false => checkBlochDotP p aw2 t6sq v1r v1i v2r v2i b10

def checkBlochPre (p : Vec10Pre) (maxU10 v1r v1i v2r v2i a10 b10 : Nat) : Bool :=
  let thr10 := Nat.add p.thrBase (Nat.div (Nat.add (Nat.mul maxU10 p.dev10) 1023) 1024)
  match Nat.ble (Nat.mul a10 p.norm10) (Nat.mul 1024 thr10) with
  | true => false
  | false =>
    let wrp := Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v2r) (Nat.mul p.x2i v1i)) (Nat.mul 32768 (Nat.add v2i v1r))) p.c_1i2r
    let wrm := Nat.add (Nat.add (Nat.add (Nat.mul p.x1i v2i) (Nat.mul p.x2r v1r)) (Nat.mul 32768 (Nat.add v2r v1i))) p.c_1r2i
    let wr := absDiffP wrp wrm
    let wip := Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v2i) (Nat.mul p.x1i v2r)) (Nat.mul 32768 (Nat.add v1i v1r))) p.c_2r2i
    let wim := Nat.add (Nat.add (Nat.add (Nat.mul p.x2r v1i) (Nat.mul p.x2i v1r)) (Nat.mul 32768 (Nat.add v2i v2r))) p.c_1r1i
    let wi := absDiffP wip wim
    let aw2 := Nat.mul (Nat.mul a10 a10) (Nat.add (Nat.mul wr wr) (Nat.mul wi wi))
    let t6 := Nat.mul 1048576 thr10
    let t6sq := Nat.mul t6 t6
    checkBlochAfterWedgeP p thr10 aw2 t6sq v1r v1i v2r v2i b10

def checkLeafNormPre (p : Vec10Pre) (e : MoveEntry) : Bool :=
  let thr10 := Nat.add p.thrBase (Nat.div (Nat.add (Nat.add (Nat.mul e.upper10 p.dev10) (Nat.mul 3 p.norm10)) 1023) 1024)
  let thr4 := Nat.mul thr10 1024
  let thrSq := Nat.mul thr4 thr4
  match e.row1First with
  | true =>
    let r1p := Nat.add (Nat.add (Nat.mul e.m0 p.x1r) (Nat.mul e.m2 p.x2r)) (Nat.mul 32768 (Nat.add (Nat.add e.m1 e.m3) p.sxi))
    let r1m := Nat.add (Nat.add (Nat.mul e.m1 p.x1i) (Nat.mul e.m3 p.x2i)) (Nat.mul 32768 (Nat.add (Nat.add e.m0 e.m2) p.sxr))
    let r1 := absDiffP r1p r1m
    let i1p := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.m0 p.x1i) (Nat.mul e.m1 p.x1r)) (Nat.mul e.m2 p.x2i)) (Nat.mul e.m3 p.x2r)) 4294967296
    let i1m := Nat.mul 32768 (Nat.add (Nat.add (Nat.add (Nat.add e.m0 e.m1) e.m2) e.m3) p.sx)
    let i1 := absDiffP i1p i1m
    let s1 := Nat.add (Nat.mul r1 r1) (Nat.mul i1 i1)
    match Nat.blt thrSq s1 with
    | true => true
    | false =>
      let r2p := Nat.add (Nat.add (Nat.mul e.m4 p.x1r) (Nat.mul e.m6 p.x2r)) (Nat.mul 32768 (Nat.add (Nat.add e.m5 e.m7) p.sxi))
      let r2m := Nat.add (Nat.add (Nat.mul e.m5 p.x1i) (Nat.mul e.m7 p.x2i)) (Nat.mul 32768 (Nat.add (Nat.add e.m4 e.m6) p.sxr))
      let r2 := absDiffP r2p r2m
      let i2p := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.m4 p.x1i) (Nat.mul e.m5 p.x1r)) (Nat.mul e.m6 p.x2i)) (Nat.mul e.m7 p.x2r)) 4294967296
      let i2m := Nat.mul 32768 (Nat.add (Nat.add (Nat.add (Nat.add e.m4 e.m5) e.m6) e.m7) p.sx)
      let i2 := absDiffP i2p i2m
      Nat.blt thrSq (Nat.add s1 (Nat.add (Nat.mul r2 r2) (Nat.mul i2 i2)))
  | false =>
    let r2p := Nat.add (Nat.add (Nat.mul e.m4 p.x1r) (Nat.mul e.m6 p.x2r)) (Nat.mul 32768 (Nat.add (Nat.add e.m5 e.m7) p.sxi))
    let r2m := Nat.add (Nat.add (Nat.mul e.m5 p.x1i) (Nat.mul e.m7 p.x2i)) (Nat.mul 32768 (Nat.add (Nat.add e.m4 e.m6) p.sxr))
    let r2 := absDiffP r2p r2m
    let i2p := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.m4 p.x1i) (Nat.mul e.m5 p.x1r)) (Nat.mul e.m6 p.x2i)) (Nat.mul e.m7 p.x2r)) 4294967296
    let i2m := Nat.mul 32768 (Nat.add (Nat.add (Nat.add (Nat.add e.m4 e.m5) e.m6) e.m7) p.sx)
    let i2 := absDiffP i2p i2m
    let s2 := Nat.add (Nat.mul r2 r2) (Nat.mul i2 i2)
    match Nat.blt thrSq s2 with
    | true => true
    | false =>
      let r1p := Nat.add (Nat.add (Nat.mul e.m0 p.x1r) (Nat.mul e.m2 p.x2r)) (Nat.mul 32768 (Nat.add (Nat.add e.m1 e.m3) p.sxi))
      let r1m := Nat.add (Nat.add (Nat.mul e.m1 p.x1i) (Nat.mul e.m3 p.x2i)) (Nat.mul 32768 (Nat.add (Nat.add e.m0 e.m2) p.sxr))
      let r1 := absDiffP r1p r1m
      let i1p := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.m0 p.x1i) (Nat.mul e.m1 p.x1r)) (Nat.mul e.m2 p.x2i)) (Nat.mul e.m3 p.x2r)) 4294967296
      let i1m := Nat.mul 32768 (Nat.add (Nat.add (Nat.add (Nat.add e.m0 e.m1) e.m2) e.m3) p.sx)
      let i1 := absDiffP i1p i1m
      Nat.blt thrSq (Nat.add s2 (Nat.add (Nat.mul r1 r1) (Nat.mul i1 i1)))

def checkWedge10Prim (x1r x1i x2r x2i y1r y1i y2r y2i thr10 : Nat) : Bool :=
  let wrp := Nat.add (Nat.add (Nat.mul x1r y2r) (Nat.mul x2i y1i)) (Nat.mul 32768 (Nat.add (Nat.add (Nat.add y2i y1r) x1i) x2r))
  let wrm := Nat.add (Nat.add (Nat.mul x1i y2i) (Nat.mul x2r y1r)) (Nat.mul 32768 (Nat.add (Nat.add (Nat.add y2r y1i) x1r) x2i))
  let wr := absDiffP wrp wrm
  let wip := Nat.add (Nat.add (Nat.mul x1r y2i) (Nat.mul x1i y2r)) (Nat.mul 32768 (Nat.add (Nat.add (Nat.add y1i y1r) x2r) x2i))
  let wim := Nat.add (Nat.add (Nat.mul x2r y1i) (Nat.mul x2i y1r)) (Nat.mul 32768 (Nat.add (Nat.add (Nat.add y2i y2r) x1r) x1i))
  let wi := absDiffP wip wim
  let thr4 := Nat.mul thr10 1024
  Nat.blt (Nat.mul thr4 thr4) (Nat.add (Nat.mul wr wr) (Nat.mul wi wi))

def applyQuant10Pre (e : MoveEntry) (p : Vec10Pre) : Option (Nat × Nat × Nat × Nat) :=
  let r1p := Nat.add (Nat.add (Nat.mul e.m0 p.x1r) (Nat.mul e.m2 p.x2r)) (Nat.mul 32768 (Nat.add (Nat.add e.m1 e.m3) p.sxi))
  let r1m := Nat.add (Nat.add (Nat.mul e.m1 p.x1i) (Nat.mul e.m3 p.x2i)) (Nat.mul 32768 (Nat.add (Nat.add e.m0 e.m2) p.sxr))
  let i1p := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.m0 p.x1i) (Nat.mul e.m1 p.x1r)) (Nat.mul e.m2 p.x2i)) (Nat.mul e.m3 p.x2r)) 4294967296
  let i1m := Nat.mul 32768 (Nat.add (Nat.add (Nat.add (Nat.add e.m0 e.m1) e.m2) e.m3) p.sx)
  let r2p := Nat.add (Nat.add (Nat.mul e.m4 p.x1r) (Nat.mul e.m6 p.x2r)) (Nat.mul 32768 (Nat.add (Nat.add e.m5 e.m7) p.sxi))
  let r2m := Nat.add (Nat.add (Nat.mul e.m5 p.x1i) (Nat.mul e.m7 p.x2i)) (Nat.mul 32768 (Nat.add (Nat.add e.m4 e.m6) p.sxr))
  let i2p := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.m4 p.x1i) (Nat.mul e.m5 p.x1r)) (Nat.mul e.m6 p.x2i)) (Nat.mul e.m7 p.x2r)) 4294967296
  let i2m := Nat.mul 32768 (Nat.add (Nat.add (Nat.add (Nat.add e.m4 e.m5) e.m6) e.m7) p.sx)
  let r1po := Nat.add r1p 33554432
  let i1po := Nat.add i1p 33554432
  let r2po := Nat.add r2p 33554432
  let i2po := Nat.add i2p 33554432
  match Nat.ble r1m r1po with
  | false => none
  | true => match Nat.ble i1m i1po with
    | false => none
    | true => match Nat.ble r2m r2po with
      | false => none
      | true => match Nat.ble i2m i2po with
        | false => none
        | true => some (Nat.div (Nat.sub r1po r1m) 1024, Nat.div (Nat.sub i1po i1m) 1024,
                        Nat.div (Nat.sub r2po r2m) 1024, Nat.div (Nat.sub i2po i2m) 1024)

def checkWedgeListXPrim (D10 K10 xerr10 : Nat) (gx1r gx1i gx2r gx2i : Nat) : List Vec10 → Bool
  | [] => false
  | q :: qs =>
    let werr := Nat.div (Nat.add (Nat.add (Nat.mul (Nat.add xerr10 2) q.norm10) (Nat.mul K10 q.dev10)) 1023) 1024
    match checkWedge10Prim gx1r gx1i gx2r gx2i q.x1r q.x1i q.x2r q.x2i (Nat.add D10 werr) with
    | true => true
    | false => checkWedgeListXPrim D10 K10 xerr10 gx1r gx1i gx2r gx2i qs

def checkWedgeListYPrim (D10 L10 yerr10 : Nat) (gy1r gy1i gy2r gy2i : Nat) : List Vec10 → Bool
  | [] => false
  | p :: ps =>
    let werr := Nat.div (Nat.add (Nat.add (Nat.mul (Nat.add yerr10 2) p.norm10) (Nat.mul L10 p.dev10)) 1023) 1024
    match checkWedge10Prim p.x1r p.x1i p.x2r p.x2i gy1r gy1i gy2r gy2i (Nat.add D10 werr) with
    | true => true
    | false => checkWedgeListYPrim D10 L10 yerr10 gy1r gy1i gy2r gy2i ps

structure SlowCtx where
  rt : Int
  ru : Int
  D : Int
  curK : Int
  curL : Int
  x : EncPt
  y : EncPt
  rows : List EncPt
  cols : List EncPt

structure FastCtx where
  limNat : Nat
  D10 : Nat
  K10 : Nat
  L10 : Nat
  p1 : Vec10Pre
  p2 : Vec10Pre
  px : Vec10Pre
  py : Vec10Pre
  rows10 : List Vec10
  cols10 : List Vec10
  survivors : List Nat
  noSurv : Bool
  slow : SlowCtx

def checkLeafFast (ctx : FastCtx) (e : MoveEntry) : Bool :=
  match checkLeafNormPre ctx.p1 e with
  | true => true
  | false =>
    match checkLeafNormPre ctx.p2 e with
    | true => true
    | false =>
      let wx :=
        match applyQuant10Pre e ctx.px with
        | some (g1r, g1i, g2r, g2i) =>
          let xerr := Nat.div (Nat.add (Nat.add (Nat.mul e.upper10 ctx.px.dev10) (Nat.mul 3 ctx.px.norm10)) 1023) 1024
          checkWedgeListXPrim ctx.D10 ctx.K10 xerr g1r g1i g2r g2i ctx.cols10
        | none => false
      match wx with
      | true => true
      | false =>
        let wy :=
          match applyQuant10Pre e ctx.py with
          | some (g1r, g1i, g2r, g2i) =>
            let yerr := Nat.div (Nat.add (Nat.add (Nat.mul e.upper10 ctx.py.dev10) (Nat.mul 3 ctx.py.norm10)) 1023) 1024
            checkWedgeListYPrim ctx.D10 ctx.L10 yerr g1r g1i g2r g2i ctx.rows10
          | none => false
        match wy with
        | true => true
        | false =>
          let s := ctx.slow
          if bigPt e.mat e.upper s.x s.curK || bigPt e.mat e.upper s.y s.curL then true
          else
            let a := movedPt s.x e.mat e.upper s.rt
            if s.cols.any (fun c => impossiblePt s.rt s.ru s.D a c) then true
            else
              let b := movedPt s.y e.mat e.upper s.ru
              s.rows.any (fun r => impossiblePt s.rt s.ru s.D r b)

/-- Packed 2-argument fast `ClusterTree` DFS (zero `Option` matches, zero `xFirst` checks, pure-`Nat` primitives). -/
def checkClusterBranchFast (ctx : FastCtx) : ClusterTree → Bool
  | .empty => true
  | .leaf e =>
    match intLtFast ctx.limNat e.lower with
    | true => true
    | false =>
      match ctx.noSurv with
      | true => checkLeafFast ctx e
      | false =>
        match hasPackedV e.packedV ctx.survivors with
        | true => true
        | false => checkLeafFast ctx e
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
    match intLtFast ctx.limNat minF with
    | true => true
    | false =>
      match checkBlochPre ctx.p1 maxU10 v1r v1i v2r v2i a10 b10 with
      | true => true
      | false =>
        match checkBlochPre ctx.p2 maxU10 v1r v1i v2r v2i a10 b10 with
        | true => true
        | false =>
          match checkClusterBranchFast ctx c0 with
          | true => checkClusterBranchFast ctx c1
          | false => false
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
    match intLtFast ctx.limNat minF with
    | true => true
    | false =>
      match checkBlochPre ctx.p1 maxU10 v1r v1i v2r v2i a10 b10 with
      | true => true
      | false =>
        match checkBlochPre ctx.p2 maxU10 v1r v1i v2r v2i a10 b10 with
        | true => true
        | false =>
          match checkClusterBranchFast ctx c0 with
          | false => false
          | true => match checkClusterBranchFast ctx c1 with
            | false => false
            | true => match checkClusterBranchFast ctx c2 with
              | false => false
              | true => checkClusterBranchFast ctx c3

def getListOpt {α : Type*} : Nat → List α → Option α
  | _, [] => none
  | 0, x :: _ => some x
  | n + 1, _ :: xs => getListOpt n xs

def quantList10 : List EncPt → List Vec10
  | [] => []
  | p :: ps =>
    match quantPt10 p with
    | some v => v :: quantList10 ps
    | none => quantList10 ps

def lookupPoolLoc (pool : Fin 6 → Fin 8 → ClusterTree) (loc : Nat) : Option MoveEntry :=
  let rg : Fin 6 := ⟨loc % 6, Nat.mod_lt loc (by decide)⟩
  let c1 := loc / 6
  let fb : Fin 8 := ⟨c1 % 8, Nat.mod_lt c1 (by decide)⟩
  let path := c1 / 8
  getClusterLeaf path (pool rg fb)

/-- Shared branch-node verification given already-checked `survivors : List Nat`. -/
def checkBranchBody (pool : Fin 6 → Fin 8 → ClusterTree) (rt ru D K0 L0 : Int)
    (rows cols : List EncPt) (code : Nat) (survivors : List Nat) : Bool :=
  let i := code % 64
  let j := (code / 64) % 64
  let c1 := (code / 4096) % 64
  let c2 := (code / 262144) % 64
  let r1 := (code / 16777216) % 64
  let r2 := (code / 1073741824) % 64
  match getListOpt i rows, getListOpt j cols,
        getListOpt c1 cols, getListOpt c2 cols,
        getListOpt r1 rows, getListOpt r2 rows with
  | some x, some y, some pc1, some pc2, some pr1, some pr2 =>
    let curK :=
      if c1 == 0 && c2 == 1 then K0
      else
        let dk := isqrtLo (farea pc1.v pc2.v).raw - errCross ru ru pc1 pc2
        if 0 < dk then capPt D pc1 pc2 dk else -1
    let curL :=
      if r1 == 0 && r2 == 1 then L0
      else
        let dl := isqrtLo (farea pr1.v pr2.v).raw - errCross rt rt pr1 pr2
        if 0 < dl then capPt D pr1 pr2 dl else -1
    let d := isqrtLo (farea x.v y.v).raw - errCross rt ru x y
    if curK ≤ 0 || curL ≤ 0 || d ≤ 0 then false
    else
      let a := min curK x.hi
      let b := min curL y.hi
      let cr := min (prod32 a b) (crossHi x y)
      let top := prod32 (prod32 a a) (prod32 curL curL) +
                 prod32 (prod32 b b) (prod32 curK curK) +
                 2 * prod32 (prod32 curK curL) cr
      let bottom := down32 (d * d)
      if bottom ≤ 0 then false
      else
        let lim := divUp32 top bottom
        if 112 * S32 < lim || lim < 0 then false
        else
          let D10 := ceil10 D
          let K10 := ceil10 curK
          let L10 := ceil10 curL
          let x10 := quantPt10 x
          let y10 := quantPt10 y
          let xFirst :=
            match x10, y10 with
            | some vx, some vy => Nat.blt (vy.norm10 * K10) (vx.norm10 * L10)
            | _, _ => true
          let rows10 := quantList10 rows
          let cols10 := quantList10 cols
          let D2 := 4 * D * D
          let d2 := d * d
          match x10, y10 with
          | some vx, some vy =>
            let px := mkVec10Pre vx K10
            let py := mkVec10Pre vy L10
            let p1 := if xFirst then px else py
            let p2 := if xFirst then py else px
            let slow : SlowCtx := ⟨rt, ru, D, curK, curL, x, y, rows, cols⟩
            let ctx : FastCtx := ⟨lim.toNat, D10, K10, L10, p1, p2, px, py, rows10, cols10, survivors, survivors.isEmpty, slow⟩
            (List.finRange 6).all fun rg =>
              if decide (D2 < (ringTrSq rg : Int) * d2) then true
              else
                (List.finRange 8).all fun fb =>
                  checkClusterBranchFast ctx (pool rg fb)
          | _, _ =>
            (List.finRange 6).all fun rg =>
              if decide (D2 < (ringTrSq rg : Int) * d2) then true
              else
                (List.finRange 8).all fun fb =>
                  checkClusterBranch rt ru D curK curL lim D10 K10 L10 xFirst
                    x y x10 y10 rows cols rows10 cols10 survivors (pool rg fb)
  | _, _, _, _, _, _ => false

-- Pure structural recursion over `ClosedCert` (zero `termination_by`, zero closures!).
mutual
def checkClosed (pool : Fin 6 → Fin 8 → ClusterTree) (rt ru D K0 L0 : Int)
    (rows cols : List EncPt) : ClosedCert → Bool
  | .leaf0 code =>
    checkBranchBody pool rt ru D K0 L0 rows cols code []
  | .branch1 code loc sub =>
    let i := code % 64
    let j := (code / 64) % 64
    match getListOpt i rows, getListOpt j cols, lookupPoolLoc pool loc with
    | some x, some y, some e =>
      let a' := movedPt x e.mat e.upper rt
      let b' := movedPt y e.mat e.upper ru
      checkClosed pool rt ru D K0 L0 (rows ++ [a']) (cols ++ [b']) sub &&
      checkBranchBody pool rt ru D K0 L0 rows cols code [e.packedV]
    | _, _, _ => false
  | .branchN code children =>
    let i := code % 64
    let j := (code / 64) % 64
    match getListOpt i rows, getListOpt j cols with
    | some x, some y =>
      match checkChildren pool rt ru D K0 L0 rows cols x y children with
      | some survivors => checkBranchBody pool rt ru D K0 L0 rows cols code survivors
      | none => false
    | _, _ => false

def checkChildren (pool : Fin 6 → Fin 8 → ClusterTree) (rt ru D K0 L0 : Int)
    (rows cols : List EncPt) (x y : EncPt) : List (Nat × ClosedCert) → Option (List Nat)
  | [] => some []
  | (loc, sub) :: rest =>
    match lookupPoolLoc pool loc with
    | none => none
    | some e =>
      let a' := movedPt x e.mat e.upper rt
      let b' := movedPt y e.mat e.upper ru
      if checkClosed pool rt ru D K0 L0 (rows ++ [a']) (cols ++ [b']) sub then
        match checkChildren pool rt ru D K0 L0 rows cols x y rest with
        | some restIds => some (e.packedV :: restIds)
        | none => none
      else none
end

/-! ## Part 3: Top-level `checkCoverLeaf` for `CoverPrune.BoxTree` -/

def checkCoverLeaf (pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree) (bx : Box4) : CoverLeaf → Bool
  | .outsideGeom =>
    let rt0 := isqrtHi (bx.htx * bx.htx + bx.hty * bx.hty)
    let ru0 := isqrtHi (bx.hux * bx.hux + bx.huy * bx.huy)
    let ti_lo := isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩)
    let ti_hi := isqrtHi (FC.raw ⟨bx.tx, bx.ty⟩)
    let ui_lo := isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩)
    let ui_hi := isqrtHi (FC.raw ⟨bx.ux, bx.uy⟩)
    let z := sumProducts ⟨bx.tx, bx.ty⟩ ⟨bx.ux, bx.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
    let z_lo := isqrtLo z.raw
    checkOutsideGeom bx rt0 ru0 ti_lo ti_hi ui_lo ui_hi z_lo
  | .anchorOutside =>
    let rt0 := isqrtHi (bx.htx * bx.htx + bx.hty * bx.hty)
    let ru0 := isqrtHi (bx.hux * bx.hux + bx.huy * bx.huy)
    let ti_hi := isqrtHi (FC.raw ⟨bx.tx, bx.ty⟩)
    let ui_hi := isqrtHi (FC.raw ⟨bx.ux, bx.uy⟩)
    let z := sumProducts ⟨bx.tx, bx.ty⟩ ⟨bx.ux, bx.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
    let dz := 2 + prod32 rt0 ui_hi + prod32 ru0 ti_hi + prod32 rt0 ru0
    let D := isqrtHi (FC.sub ⟨S32, 0⟩ z).raw + dz
    let r0 := makePt ⟨⟨S32, 0⟩, ⟨bx.tx, bx.ty⟩⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rt0
    let c0 := makePt ⟨⟨bx.ux, bx.uy⟩, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 ru0
    let r1 := movedPt r0 matA32 upperA32 rt0
    let c1 := movedPt c0 matA32 upperA32 ru0
    impossiblePt rt0 ru0 D r0 c1 || impossiblePt rt0 ru0 D r1 c0
  | .closed αIdx cert =>
    let rt0 := isqrtHi (bx.htx * bx.htx + bx.hty * bx.hty)
    let ru0 := isqrtHi (bx.hux * bx.hux + bx.huy * bx.huy)
    let ti_lo := isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩)
    let ti_hi := isqrtHi (FC.raw ⟨bx.tx, bx.ty⟩)
    let ui_lo := isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩)
    let ui_hi := isqrtHi (FC.raw ⟨bx.ux, bx.uy⟩)
    let z := sumProducts ⟨bx.tx, bx.ty⟩ ⟨bx.ux, bx.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
    let dz := 2 + prod32 rt0 ui_hi + prod32 ru0 ti_hi + prod32 rt0 ru0
    let D := isqrtHi (FC.sub ⟨S32, 0⟩ z).raw + dz
    let num := alphaNum αIdx
    let den := alphaDen αIdx
    let t_sc : FC := ⟨(bx.tx * den) / num, (bx.ty * den) / num⟩
    let u_sc : FC := ⟨(bx.ux * num) / den, (bx.uy * num) / den⟩
    let rt := (rt0 * den + num - 1) / num + 2
    let ru := (ru0 * num + den - 1) / den + 2
    let r0 := makePt ⟨⟨S32, 0⟩, t_sc⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rt
    let c0 := makePt ⟨u_sc, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 ru
    let r1 := movedPt r0 matA32 upperA32 rt
    let c1 := movedPt c0 matA32 upperA32 ru
    let t_lo := max ((649 * S32) / 1000) (ti_lo - rt0)
    let u_lo := max ((3 * S32) / 10) (ui_lo - ru0)
    let denK := down32 (((214 * S32) / 100) * ((u_lo * num) / den))
    let denL := down32 (((214 * S32) / 100) * ((t_lo * den) / num))
    if denK ≤ 0 || denL ≤ 0 then false
    else
      let K0 := capPt D c0 c1 denK
      let L0 := capPt D r0 r1 denL
      checkClosed (pools αIdx) rt ru D K0 L0 [r0, r1] [c0, c1] cert

/-! ## Part 4: Unconditional soundness proofs on standard axioms -/

noncomputable section Soundness
open Classical

/-- Certified pool hypothesis linking `pools` to `M036.FullPool.pool`. -/
structure CertifiedPools (pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree) : Prop where
  valid : ∀ αIdx rg fb, ValidClusterTree αIdx (ringTrSq rg) (pools αIdx rg fb)
  covers : ∀ αIdx g, g ∈ M036.FullPool.pool → g ≠ 1 →
    F (scaleMat (alphaVal αIdx) (Rep.ρ g)) ≤ 112 →
    ∃ rg fb e, InClusterTree (pools αIdx rg fb) e ∧ Rep.ρ g = evalDiag (unpackV e.packedV) ∧
      normSq (tr (Rep.ρ g)) = (e.trSq : ℝ)

/-! ### Helper lemmas for fixed-point arithmetic & enclosures -/

private lemma divUp32_ge {a b : Int} (hb : 0 < b) :
    toR a / toR b ≤ toR (divUp32 a b) := by
  have hS := S32R_pos
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  unfold divUp32 toR
  rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hbr hS]
  have h1 : b * ((a * S32 + b - 1) / b) + (a * S32 + b - 1) % b = a * S32 + b - 1 := by
    rw [Int.emod_def]; omega
  have h2 : (a * S32 + b - 1) % b < b := Int.emod_lt_of_pos _ hb
  have h3 : a * S32 ≤ b * ((a * S32 + b - 1) / b) := by omega
  have h3r : (a : ℝ) * S32R ≤ (b : ℝ) * (((a * S32 + b - 1) / b : Int) : ℝ) := by
    unfold S32R; exact_mod_cast h3
  linarith

private lemma areaHi_ge (v w : FV) : ‖wedge (toV v) (toV w)‖ ≤ toR (areaHi v w) := by
  have h1 := farea_err v w
  have hnn : 0 ≤ (farea v w).raw := by simp [FC.raw]; nlinarith
  have h2 : ‖toC (farea v w)‖ ≤ toR (isqrtHi (farea v w).raw) :=
    fc_norm_le (isqrtHi_nonneg _) (le_isqrtHi_sq hnn)
  have htri := norm_sub_norm_le (wedge (toV v) (toV w)) (toC (farea v w))
  rw [norm_sub_rev] at htri
  unfold areaHi; rw [toR_add]; linarith

private lemma dotHi_ge (v w : FV) : ‖dot (toV v) (toV w)‖ ≤ toR (dotHi v w) := by
  have h1 := fdot_norm_le v w
  have hnn : 0 ≤ (fdot v w).raw := by simp [FC.raw]; nlinarith
  have h2 : ‖toC (fdot v w)‖ ≤ toR (isqrtHi (fdot v w).raw) :=
    fc_norm_le (isqrtHi_nonneg _) (le_isqrtHi_sq hnn)
  unfold dotHi; rw [toR_add]; linarith

private lemma crossHi_ge {px py : EncPt} {δx δy : ℂ} {rx ry : Int} {x y : Vec}
    (hx : Encloses px δx rx x) (hy : Encloses py δy ry y) :
    ‖dot x y‖ ≤ toR (crossHi px py) := by
  obtain ⟨hxdev, hxhi⟩ := encloses_dev hx
  obtain ⟨hydev, hyhi⟩ := encloses_dev hy
  have hch := Boundary.inner_change x y (toV px.v) (toV py.v)
  have htri := norm_sub_norm_le (dot x y) (dot (toV px.v) (toV py.v))
  have hv_le : size (toV px.v) ≤ toR px.hi := by
    have h1 := hx.2.2.2.1; have h2 := hx.2.2.2.2.2.1; have h3 := hx.2.2.2.2.2.2.1
    have hdev_nn : 0 ≤ toR px.dev := le_trans (spos _) hxdev
    linarith
  have h1 : size (x - toV px.v) * size y ≤ toR (prod32 px.dev py.hi) :=
    (mul_le_mul hxdev hyhi (spos _) (le_trans (spos _) hxdev)).trans (prod32_ge _ _)
  have h2 : size (y - toV py.v) * size (toV px.v) ≤ toR (prod32 py.dev px.hi) :=
    (mul_le_mul hydev hv_le (spos _) (le_trans (spos _) hydev)).trans (prod32_ge _ _)
  unfold crossHi; rw [toR_add, toR_add]
  linarith [dotHi_ge px.v py.v]

private lemma errCross_ge {px py : EncPt} {δx δy : ℂ} {rx ry : Int} {x y : Vec}
    (hx : Encloses px δx rx x) (hy : Encloses py δy ry y) :
    toR 2 + toR rx * ‖wedge (toV px.w) (toV py.v)‖ +
    toR ry * ‖wedge (toV px.v) (toV py.w)‖ +
    toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ +
    (1 + toR rx) * toR px.e * toR py.hi +
    (1 + toR ry) * toR py.e * toR px.hi ≤ toR (errCross rx ry px py) := by
  have hrx : 0 ≤ toR rx := toR_nonneg hx.1
  have hry : 0 ≤ toR ry := toR_nonneg hy.1
  have hxe : 0 ≤ toR px.e := toR_nonneg hx.2.1
  have hye : 0 ≤ toR py.e := toR_nonneg hy.2.1
  have hxhi : 0 ≤ toR px.hi := le_trans (spos _) (encloses_dev hx).2
  have hyhi : 0 ≤ toR py.hi := le_trans (spos _) (encloses_dev hy).2
  have s1 : toR rx * ‖wedge (toV px.w) (toV py.v)‖ ≤ toR (prod32 rx (areaHi px.w py.v)) :=
    (mul_le_mul_of_nonneg_left (areaHi_ge _ _) hrx).trans (prod32_ge _ _)
  have s2 : toR ry * ‖wedge (toV px.v) (toV py.w)‖ ≤ toR (prod32 ry (areaHi px.v py.w)) :=
    (mul_le_mul_of_nonneg_left (areaHi_ge _ _) hry).trans (prod32_ge _ _)
  have s3 : toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ ≤
      toR (prod32 (prod32 rx ry) (areaHi px.w py.w)) := by
    have h1 := mul_le_mul (prod32_ge rx ry) (areaHi_ge px.w py.w) (norm_nonneg _)
      (le_trans (mul_nonneg hrx hry) (prod32_ge rx ry))
    exact h1.trans (prod32_ge _ _)
  have e1 : (1 + toR rx) * toR px.e * toR py.hi ≤ toR (prod32 (px.e + prod32 rx px.e) py.hi) := by
    have h1 : (1 + toR rx) * toR px.e ≤ toR (px.e + prod32 rx px.e) := by
      rw [toR_add]; linarith [prod32_ge rx px.e]
    exact (mul_le_mul_of_nonneg_right h1 hyhi).trans (prod32_ge _ _)
  have e2 : (1 + toR ry) * toR py.e * toR px.hi ≤ toR (prod32 (py.e + prod32 ry py.e) px.hi) := by
    have h1 : (1 + toR ry) * toR py.e ≤ toR (py.e + prod32 ry py.e) := by
      rw [toR_add]; linarith [prod32_ge ry py.e]
    exact (mul_le_mul_of_nonneg_right h1 hxhi).trans (prod32_ge _ _)
  unfold errCross
  simp only [toR_add]
  linarith

private lemma wedge_lo_of_errCross {px py : EncPt} {δx δy : ℂ} {rx ry : Int} {x y : Vec}
    (hx : Encloses px δx rx x) (hy : Encloses py δy ry y) :
    toR (isqrtLo (farea px.v py.v).raw - errCross rx ry px py) ≤ ‖wedge x y‖ := by
  have hnn : 0 ≤ (farea px.v py.v).raw := by simp [FC.raw]; nlinarith
  have hlo : toR (isqrtLo (farea px.v py.v).raw) ≤ ‖toC (farea px.v py.v)‖ :=
    fc_le_norm (isqrtLo_nonneg _) (isqrtLo_sq_le hnn)
  -- Reuse the exact triangle decomposition from impossible_sound!
  have hfe := farea_err px.v py.v
  obtain ⟨_, hxhi⟩ := encloses_dev hx
  obtain ⟨_, hyhi⟩ := encloses_dev hy
  have herr := errCross_ge hx hy
  rcases hx with ⟨hrx, hpxe, hδx, hpxvn, hpxwn, hpxdev, hpxhi, hxe⟩
  rcases hy with ⟨hry, hpye, hδy, _, _, _, _, hye⟩
  set x' := toV px.v + Boundary.scale δx (toV px.w)
  set y' := toV py.v + Boundary.scale δy (toV py.w)
  have hdet_xy : ‖wedge x y - wedge x' y'‖ ≤
      (1 + toR rx) * toR px.e * toR py.hi + (1 + toR ry) * toR py.e * toR px.hi := by
    have h1 := Boundary.det_change x y x' y'
    have hx'hi : size x' ≤ toR px.hi := by
      have htri := Boundary.triangle (toV px.v) (Boundary.scale δx (toV px.w))
      rw [Boundary.size_scale] at htri
      have h1' : ‖δx‖ * size (toV px.w) ≤ toR rx * toR px.wn :=
        mul_le_mul hδx hpxwn (spos _) (toR_nonneg hrx)
      nlinarith [toR_nonneg hrx, toR_nonneg hpxe, hpxvn, hpxdev, hpxhi]
    have h2 : size (x - x') * size y ≤ (1 + toR rx) * toR px.e * toR py.hi :=
      mul_le_mul hxe hyhi (spos _) (by positivity [toR_nonneg hrx, toR_nonneg hpxe])
    have h3 : size (y - y') * size x' ≤ (1 + toR ry) * toR py.e * toR px.hi :=
      mul_le_mul hye hx'hi (spos _) (by positivity [toR_nonneg hry, toR_nonneg hpye])
    linarith
  have haff : ‖wedge x' y' - wedge (toV px.v) (toV py.v)‖ ≤
      toR rx * ‖wedge (toV px.w) (toV py.v)‖ + toR ry * ‖wedge (toV px.v) (toV py.w)‖ +
      toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ := by
    have heq : wedge x' y' - wedge (toV px.v) (toV py.v) =
        δx * wedge (toV px.w) (toV py.v) + δy * wedge (toV px.v) (toV py.w) +
        (δx * δy) * wedge (toV px.w) (toV py.w) := by
      simp only [x', y', wedge, Boundary.scale, Prod.fst_add, Prod.snd_add]; ring
    rw [heq]
    have h1 : ‖δx * wedge (toV px.w) (toV py.v)‖ ≤ toR rx * ‖wedge (toV px.w) (toV py.v)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hδx (norm_nonneg _)
    have h2 : ‖δy * wedge (toV px.v) (toV py.w)‖ ≤ toR ry * ‖wedge (toV px.v) (toV py.w)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hδy (norm_nonneg _)
    have h3 : ‖(δx * δy) * wedge (toV px.w) (toV py.w)‖ ≤
        toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hδx hδy (norm_nonneg _) (toR_nonneg hrx)) (norm_nonneg _)
    linarith [norm_add_le (δx * wedge (toV px.w) (toV py.v) + δy * wedge (toV px.v) (toV py.w))
        (δx * δy * wedge (toV px.w) (toV py.w)),
      norm_add_le (δx * wedge (toV px.w) (toV py.v)) (δy * wedge (toV px.v) (toV py.w))]
  have htri1 := norm_sub_norm_le (toC (farea px.v py.v)) (wedge (toV px.v) (toV py.v))
  have htri2 := norm_sub_norm_le (wedge (toV px.v) (toV py.v)) (wedge x' y')
  rw [norm_sub_rev] at htri2
  have htri3 := norm_sub_norm_le (wedge x' y') (wedge x y)
  rw [norm_sub_rev] at htri3
  rw [toR_sub]; linarith

private lemma impossiblePt_sound {px py : EncPt} {δx δy : ℂ} {rx ry D : Int} {x y : Vec}
    (hx : Encloses px δx rx x) (hy : Encloses py δy ry y)
    (hok : impossiblePt rx ry D px py = true) : toR D < ‖wedge x y‖ := by
  unfold impossiblePt at hok
  simp only [decide_eq_true_eq] at hok
  exact impossible_sound hx hy (errCross_ge hx hy) hok.1 hok.2

private lemma bigPt_sound {m : Mat} {g : FMat} {gUpper K : Int} {pt : EncPt} {δ : ℂ} {rad : Int} {x : Vec}
    (hpt : Encloses pt δ rad x)
    (hm_norm : Real.sqrt (F m) ≤ toR gUpper)
    (hm_err : Real.sqrt (F (Boundary.diff m (toMat g))) ≤ 4 * toR 1)
    (hok : bigPt g gUpper pt K = true) :
    toR K < size (Boundary.act m x) := by
  unfold bigPt at hok
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hdev, _⟩ := encloses_dev hpt
  have hprop := Boundary.propagate m (toMat g) x (toV pt.v) (toV (g.apply pt.v)) (toR pt.dev) (toR 1)
    hdev hm_err (by have := fmat_apply_err g pt.v; have h2 : toR 2 = 2 * toR 1 := by unfold toR; ring
                    linarith)
  have hvn := hpt.2.2.2.1
  have herr_le : Real.sqrt (F m) * toR pt.dev + 4 * toR 1 * size (toV pt.v) + 2 * toR 1 ≤
      toR (up32 (gUpper * pt.dev + 4 * pt.vn) + 2) := by
    have h1 : Real.sqrt (F m) * toR pt.dev ≤ toR gUpper * toR pt.dev :=
      mul_le_mul_of_nonneg_right hm_norm (le_trans (spos _) hdev)
    have h2 : 4 * toR 1 * size (toV pt.v) ≤ 4 * toR 1 * toR pt.vn :=
      mul_le_mul_of_nonneg_left hvn (by positivity [toR_nonneg (a := 1) (by decide)])
    have h3 := up32_ge (gUpper * pt.dev + 4 * pt.vn)
    have hcast : ((gUpper * pt.dev + 4 * pt.vn : Int) : ℝ) / S32R ^ 2 =
        toR gUpper * toR pt.dev + 4 * toR 1 * toR pt.vn := by unfold toR; push_cast; ring
    rw [hcast] at h3
    rw [toR_add]; have h2r : toR 2 = 2 * toR 1 := by unfold toR; ring
    linarith
  have hv_gt : toR (K + up32 (gUpper * pt.dev + 4 * pt.vn) + 2) < size (toV (g.apply pt.v)) := by
    by_contra! hle
    have hp := pow_le_pow_left₀ (spos _) hle 2
    rw [size_sq, fv_sq] at hp
    have hgt : (toR (K + up32 (gUpper * pt.dev + 4 * pt.vn) + 2)) ^ 2 <
        ((g.apply pt.v).raw : ℝ) / S32R ^ 2 := by
      unfold toR; rw [div_pow, pow_two]
      exact div_lt_div_of_pos_right (by exact_mod_cast hok.2) (sq_pos_of_pos S32R_pos)
    linarith
  have htri := Boundary.triangle (Boundary.act m x) (toV (g.apply pt.v) - Boundary.act m x)
  have hid : Boundary.act m x + (toV (g.apply pt.v) - Boundary.act m x) = toV (g.apply pt.v) := by abel
  have hneg : size (toV (g.apply pt.v) - Boundary.act m x) = size (Boundary.act m x - toV (g.apply pt.v)) := by
    simp only [size, Boundary.sq, Prod.fst_sub, Prod.snd_sub]
    have f : ∀ a b : ℂ, normSq (a - b) = normSq (b - a) := fun a b => by rw [← neg_sub, normSq_neg]
    simp only [f]
  rw [hid, hneg] at htri
  have hadd : toR (K + up32 (gUpper * pt.dev + 4 * pt.vn) + 2) =
      toR K + toR (up32 (gUpper * pt.dev + 4 * pt.vn) + 2) := by
    rw [add_assoc, toR_add]
  linarith

private lemma capPt_sound {px py : EncPt} {δx δy : ℂ} {rx ry D den : Int} {x y : Vec}
    (hx : Encloses px δx rx x) (hy : Encloses py δy ry y)
    (hD : 0 ≤ D) (hden_pos : 0 < den)
    (hw : toR den ≤ ‖wedge x y‖) :
    Boundary.Cap x y (toR D) (toR (capPt D px py den)) := by
  have hxhi := (encloses_dev hx).2
  have hyhi := (encloses_dev hy).2
  have hcr := crossHi_ge hx hy
  have hrad_nn : 0 ≤ px.hi * px.hi + py.hi * py.hi + 2 * S32 * crossHi px py := by
    have h1 : 0 ≤ toR (crossHi px py) := le_trans (norm_nonneg _) hcr
    have h2 : 0 ≤ crossHi px py := by
      by_contra hlt; push Not at hlt
      have : toR (crossHi px py) < 0 := by rw [← toR_zero]; exact toR_lt hlt
      linarith
    have hS : (0 : Int) ≤ S32 := by decide
    nlinarith
  set up := isqrtHi (px.hi * px.hi + py.hi * py.hi + 2 * S32 * crossHi px py)
  have hup_nn : 0 ≤ up := isqrtHi_nonneg _
  have hup_sq : (toR px.hi) ^ 2 + (toR py.hi) ^ 2 + 2 * toR (crossHi px py) ≤ (toR up) ^ 2 := by
    have hle := le_isqrtHi_sq hrad_nn
    have hr : (px.hi : ℝ) ^ 2 + (py.hi : ℝ) ^ 2 + 2 * S32R * (crossHi px py : ℝ) ≤ (up : ℝ) ^ 2 := by
      rw [pow_two, pow_two, pow_two]; unfold S32R; exact_mod_cast hle
    unfold toR; rw [div_pow, div_pow, div_pow]
    have hS2 : 0 < S32R ^ 2 := sq_pos_of_pos S32R_pos
    have hrew : (px.hi : ℝ) ^ 2 / S32R ^ 2 + (py.hi : ℝ) ^ 2 / S32R ^ 2 + 2 * ((crossHi px py : ℝ) / S32R) =
        ((px.hi : ℝ) ^ 2 + (py.hi : ℝ) ^ 2 + 2 * S32R * (crossHi px py : ℝ)) / S32R ^ 2 := by
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hr hS2.le
  have hden_r : 0 < toR den := by rw [← toR_zero]; exact toR_lt hden_pos
  have hK_ge : toR up * toR D / toR den ≤ toR (capPt D px py den) :=
    (div_le_div_of_nonneg_right (prod32_ge up D) hden_r.le).trans (divUp32_ge hden_pos)
  have hK_nn : 0 ≤ toR (capPt D px py den) :=
    le_trans (div_nonneg (mul_nonneg (toR_nonneg hup_nn) (toR_nonneg hD)) hden_r.le) hK_ge
  refine cap_sound hK_nn hden_r hxhi hyhi hcr hw ?_
  have hmul : toR up * toR D ≤ toR (capPt D px py den) * toR den :=
    (div_le_iff₀ hden_r).mp hK_ge
  have hsq := pow_le_pow_left₀ (mul_nonneg (toR_nonneg hup_nn) (toR_nonneg hD)) hmul 2
  rw [mul_pow, mul_pow] at hsq
  have h1 := mul_le_mul_of_nonneg_left hup_sq (sq_nonneg (toR D))
  linarith

private lemma movedPt_sound {pt : EncPt} {δ : ℂ} {rad : Int} {x : Vec}
    {m : Mat} {g : FMat} {gUpper : Int}
    (hpt : Encloses pt δ rad x)
    (hm_norm : Real.sqrt (F m) ≤ toR gUpper)
    (hm_err : Real.sqrt (F (Boundary.diff m (toMat g))) ≤ 4 * toR 1) :
    Encloses (movedPt pt g gUpper rad) δ rad (Boundary.act m x) := by
  unfold movedPt makePt
  have hv_nn : 0 ≤ (g.apply pt.v).raw := by simp [FV.raw, FC.raw]; nlinarith
  have hw_nn : 0 ≤ (g.apply pt.w).raw := by simp [FV.raw, FC.raw]; nlinarith
  exact moved_sound hpt hm_norm hm_err le_rfl
    ⟨isqrtHi_nonneg _, le_isqrtHi_sq hv_nn⟩
    ⟨isqrtHi_nonneg _, le_isqrtHi_sq hw_nn⟩ le_rfl le_rfl

private lemma matA32_bounds (αIdx : Fin 4) :
    Real.sqrt (F (scaleMat (alphaVal αIdx) (Rep.ρ frame.a))) ≤ toR upperA32 ∧
    Real.sqrt (F (Boundary.diff (scaleMat (alphaVal αIdx) (Rep.ρ frame.a)) (toMat matA32))) ≤ 4 * toR 1 := by
  have hρa : Rep.ρ frame.a = evalDiag (Five.coeff [a]) := by
    change Rep.ρ (gen r s false) = Character.eval Rep.t matA matB (Five.coeff [a])
    rw [← ρ_val_eq_eval [a]]; simp [val, ev, letter]
  have hsc : scaleMat (alphaVal αIdx) (Rep.ρ frame.a) = scaleMat 1 (evalDiag (Five.coeff [a])) := by
    rw [hρa]
    have hm : evalDiag (Five.coeff [a]) = matA := by
      rw [← hρa]; exact ρ_gen_a
    rw [hm]; simp [matA, scaleMat_diag]
  have hl1 : l1NormFour (Five.coeff [a]) ≤ 100 := by decide +kernel
  have herr : Real.sqrt (F (Boundary.diff (scaleMat (alphaVal αIdx) (Rep.ρ frame.a)) (toMat matA32))) ≤ 4 * toR 1 := by
    rw [hsc, matA32_eq]
    exact evalMat32_err (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) hl1
  obtain ⟨hF_hi, _⟩ := sqrt_F_bounds_of_diff herr
  have hnn : 0 ≤ fmatRaw matA32 := by simp only [fmatRaw, FC.raw]; nlinarith
  have hsHi : Real.sqrt (F (toMat matA32)) ≤ toR (MovePoolEngine.isqrtHi (fmatRaw matA32)) := by
    rw [← Real.sqrt_sq (toR_nonneg (MovePoolEngine.isqrtHi_nonneg _)),
        show F (toMat matA32) = (fmatRaw matA32 : ℝ) / S32R ^ 2 by
          simp only [F, Boundary.sq, toMat, fmatRaw, fc_normSq]; push_cast; ring]
    apply Real.sqrt_le_sqrt
    unfold toR; rw [div_pow]
    have hle : (fmatRaw matA32 : ℝ) ≤ (MovePoolEngine.isqrtHi (fmatRaw matA32) : ℝ) ^ 2 := by
      rw [pow_two]; exact_mod_cast MovePoolEngine.le_isqrtHi_sq hnn
    exact div_le_div_of_nonneg_right hle (sq_nonneg S32R)
  have hup : toR (MovePoolEngine.isqrtHi (fmatRaw matA32)) + 4 * toR 1 = toR upperA32 := by
    rw [upperA32_eq]; unfold toR; push_cast; ring
  exact ⟨by linarith, herr⟩

/-! ### 10-bit quantization soundness -/

def toV10 (v : Vec10) : Vec :=
  (⟨((v.x1r : ℝ) - 32768) / 1024, ((v.x1i : ℝ) - 32768) / 1024⟩,
   ⟨((v.x2r : ℝ) - 32768) / 1024, ((v.x2i : ℝ) - 32768) / 1024⟩)

private lemma quantCoord10_err {c : Int} {q : Nat} (h : quantCoord10 c = some q) :
    |toR c - ((q : ℝ) - 32768) / 1024| ≤ 1 / 2048 := by
  unfold quantCoord10 at h
  dsimp only at h
  split at h
  · rename_i hnn
    simp only [Option.some.injEq] at h
    subst h
    have hqcast : ((Int.toNat ((c + 2097152) / 4194304 + 32768) : Int) : ℝ) - 32768 =
        (((c + 2097152) / 4194304 : Int) : ℝ) := by
      have : (Int.toNat ((c + 2097152) / 4194304 + 32768) : Int) = (c + 2097152) / 4194304 + 32768 :=
        Int.toNat_of_nonneg hnn
      have hr : ((Int.toNat ((c + 2097152) / 4194304 + 32768) : Int) : ℝ) =
          (((c + 2097152) / 4194304 : Int) : ℝ) + 32768 := by exact_mod_cast this
      linarith
    have hdiv : 4194304 * ((c + 2097152) / 4194304) + (c + 2097152) % 4194304 = c + 2097152 := by omega
    have hrem1 : 0 ≤ (c + 2097152) % 4194304 := by omega
    have hrem2 : (c + 2097152) % 4194304 < 4194304 := by omega
    have hdiff : |c - 4194304 * ((c + 2097152) / 4194304)| ≤ 2097152 := abs_le.mpr ⟨by omega, by omega⟩
    have hS : S32R = 1024 * 4194304 := by unfold S32R S32; norm_num
    have heq : toR c - ((Int.toNat ((c + 2097152) / 4194304 + 32768) : ℝ) - 32768) / 1024 =
        ((c : ℝ) - 4194304 * (((c + 2097152) / 4194304 : Int) : ℝ)) / S32R := by
      rw [show (Int.toNat ((c + 2097152) / 4194304 + 32768) : ℝ) - 32768 =
          (((c + 2097152) / 4194304 : Int) : ℝ) by exact_mod_cast hqcast]
      unfold toR; rw [hS]; field_simp
    rw [heq, abs_div, abs_of_pos S32R_pos, div_le_iff₀ S32R_pos]
    have hdr : |(c : ℝ) - 4194304 * (((c + 2097152) / 4194304 : Int) : ℝ)| ≤ 2097152 := by
      exact_mod_cast hdiff
    rw [hS]; linarith
  · exact absurd h (by simp)

private lemma quantPt10_sound {p : EncPt} {v10 : Vec10} {δ : ℂ} {rad : Int} {x : Vec}
    (hp : Encloses p δ rad x) (hq : quantPt10 p = some v10) :
    size (x - toV10 v10) ≤ (v10.dev10 : ℝ) / 1024 ∧
    1024 * size (toV10 v10) ≤ (v10.norm10 : ℝ) := by
  unfold quantPt10 at hq
  cases h0 : quantCoord10 p.v.a.x with
  | none => rw [h0] at hq; simp at hq
  | some x1r =>
  cases h1 : quantCoord10 p.v.a.y with
  | none => rw [h0, h1] at hq; simp at hq
  | some x1i =>
  cases h2 : quantCoord10 p.v.b.x with
  | none => rw [h0, h1, h2] at hq; simp at hq
  | some x2r =>
  cases h3 : quantCoord10 p.v.b.y with
  | none => rw [h0, h1, h2, h3] at hq; simp at hq
  | some x2i =>
  rw [h0, h1, h2, h3] at hq
  simp only [Option.some.injEq] at hq
  subst hq
  have e0 := pow_le_pow_left₀ (abs_nonneg _) (quantCoord10_err h0) 2
  have e1 := pow_le_pow_left₀ (abs_nonneg _) (quantCoord10_err h1) 2
  have e2 := pow_le_pow_left₀ (abs_nonneg _) (quantCoord10_err h2) 2
  have e3 := pow_le_pow_left₀ (abs_nonneg _) (quantCoord10_err h3) 2
  have hv_err : size (toV p.v - toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩) ≤ 1 / 1024 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [size_sq]
    simp only [Boundary.sq, toV, toC, toV10, Prod.fst_sub, Prod.snd_sub, normSq_apply, sub_re, sub_im, ← pow_two]
    simp only [sq_abs] at e0 e1 e2 e3
    linarith
  obtain ⟨hdev, _⟩ := encloses_dev hp
  have htri := Boundary.triangle (x - toV p.v) (toV p.v - toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩)
  have hid : (x - toV p.v) + (toV p.v - toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩) =
      x - toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩ := by abel
  rw [hid] at htri
  have hdev10 : toR p.dev + 1 / 1024 ≤ ((if p.dev ≤ 0 then 1 else ((p.dev + 4194303) / 4194304 + 1).toNat : Nat) : ℝ) / 1024 := by
    have hS : S32R = 1024 * 4194304 := by unfold S32R S32; norm_num
    split_ifs with hle
    · have : toR p.dev ≤ 0 := by rw [← toR_zero]; exact toR_le hle
      norm_num; linarith
    · push Not at hle
      have hnn : 0 ≤ (p.dev + 4194303) / 4194304 + 1 := by omega
      have hceil : p.dev ≤ 4194304 * ((p.dev + 4194303) / 4194304) := by omega
      have hceil_r : (p.dev : ℝ) ≤ 4194304 * (((p.dev + 4194303) / 4194304 : Int) : ℝ) := by
        exact_mod_cast hceil
      have hcast : ((Int.toNat ((p.dev + 4194303) / 4194304 + 1) : Nat) : ℝ) =
          (((p.dev + 4194303) / 4194304 : Int) : ℝ) + 1 := by
        have : (Int.toNat ((p.dev + 4194303) / 4194304 + 1) : Int) = (p.dev + 4194303) / 4194304 + 1 :=
          Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast]; unfold toR; rw [hS]; field_simp; linarith
  have hnorm10 : 1024 * size (toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩) ≤
      (((isqrtHi (((x1r : Int) - 32768) * ((x1r : Int) - 32768) + ((x1i : Int) - 32768) * ((x1i : Int) - 32768) +
        ((x2r : Int) - 32768) * ((x2r : Int) - 32768) + ((x2i : Int) - 32768) * ((x2i : Int) - 32768))).toNat : Nat) : ℝ) := by
    set d1r : Int := (x1r : Int) - 32768; set d1i : Int := (x1i : Int) - 32768
    set d2r : Int := (x2r : Int) - 32768; set d2i : Int := (x2i : Int) - 32768
    set s := d1r * d1r + d1i * d1i + d2r * d2r + d2i * d2i
    have hs_nn : 0 ≤ s := by dsimp [s]; nlinarith
    have hsq := le_isqrtHi_sq hs_nn
    have hcast : ((isqrtHi s).toNat : ℝ) = (isqrtHi s : ℝ) := by
      have : ((isqrtHi s).toNat : Int) = isqrtHi s := Int.toNat_of_nonneg (isqrtHi_nonneg s)
      exact_mod_cast this
    rw [hcast]
    apply le_of_sq_le_sq _ (by exact_mod_cast isqrtHi_nonneg s)
    rw [mul_pow, size_sq]
    have hsq_v : 1024 ^ 2 * Boundary.sq (toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩) = (s : ℝ) := by
      simp only [Boundary.sq, toV10, normSq_apply, s, d1r, d1i, d2r, d2i]; push_cast; ring
    rw [hsq_v]
    have hr : (s : ℝ) ≤ (isqrtHi s : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast hsq
    exact hr
  exact ⟨by change size (x - toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩) ≤ _; linarith,
         by change 1024 * size (toV10 ⟨x1r, x1i, x2r, x2i, 0, 0⟩) ≤ _; exact hnorm10⟩

private lemma ceil10_ge (a : Int) : toR a ≤ (ceil10 a : ℝ) / 1024 := by
  unfold ceil10
  have hS : S32R = 1024 * 4194304 := by unfold S32R S32; norm_num
  split_ifs with hle
  · have : toR a ≤ 0 := by rw [← toR_zero]; exact toR_le hle
    norm_num; linarith
  · push Not at hle
    have hnn : 0 ≤ (a + 4194303) / 4194304 := by omega
    have hceil : a ≤ 4194304 * ((a + 4194303) / 4194304) := by omega
    have hcast : (((a + 4194303) / 4194304).toNat : ℝ) = (((a + 4194303) / 4194304 : Int) : ℝ) := by
      have : (((a + 4194303) / 4194304).toNat : Int) = (a + 4194303) / 4194304 := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    rw [hcast]; unfold toR; rw [hS]
    have hr : (a : ℝ) ≤ 4194304 * (((a + 4194303) / 4194304 : Int) : ℝ) := by exact_mod_cast hceil
    field_simp; linarith

private lemma applyQuant10_sound {e : MoveEntry} {vx : Vec10} {g1r g1i g2r g2i : Nat}
    (h : applyQuant10 e vx = some (g1r, g1i, g2r, g2i)) :
    size (Boundary.act (toMat10 e) (toV10 vx) - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) ≤ 2 / 1024 := by
  unfold applyQuant10 at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Nat.ble_eq, Option.some.injEq, Prod.mk.injEq] at hcond h
    rcases hcond with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hdiv_err : ∀ (p m : Nat) (val : ℝ),
        m ≤ p + 33554432 →
        ((p : ℝ) - (m : ℝ)) = 1024 ^ 2 * val →
        |val - ((((p + 33554432 - m) / 1024 : Nat) : ℝ) - 32768) / 1024| ≤ 1 / 1024 := by
      intro p m val hle hval
      set n := p + 33554432 - m
      have hn : (n : ℝ) = 1024 ^ 2 * val + 33554432 := by
        have : (n : ℝ) = (p : ℝ) + 33554432 - (m : ℝ) := by
          simp only [n]; rw [Nat.cast_sub hle]; push_cast; ring
        linarith
      have hd : 1024 * (n / 1024) + n % 1024 = n := by omega
      have hrem : n % 1024 < 1024 := by omega
      have hdr : 1024 * ((n / 1024 : Nat) : ℝ) + ((n % 1024 : Nat) : ℝ) = (n : ℝ) := by exact_mod_cast hd
      have hremr : ((n % 1024 : Nat) : ℝ) < 1024 := by exact_mod_cast hrem
      have hdiff : val - (((n / 1024 : Nat) : ℝ) - 32768) / 1024 = ((n % 1024 : Nat) : ℝ) / 1024 ^ 2 := by
        linarith
      rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
      have : ((n % 1024 : Nat) : ℝ) / 1024 ^ 2 ≤ 1024 / 1024 ^ 2 :=
        div_le_div_of_nonneg_right hremr.le (by positivity)
      linarith
    have hm0 : (e.m0 : ℝ) - 32768 = 1024 * (toMat10 e).a.re := by simp only [toMat10]; ring
    have hm1 : (e.m1 : ℝ) - 32768 = 1024 * (toMat10 e).a.im := by simp only [toMat10]; ring
    have hm2 : (e.m2 : ℝ) - 32768 = 1024 * (toMat10 e).b.re := by simp only [toMat10]; ring
    have hm3 : (e.m3 : ℝ) - 32768 = 1024 * (toMat10 e).b.im := by simp only [toMat10]; ring
    have hm4 : (e.m4 : ℝ) - 32768 = 1024 * (toMat10 e).c.re := by simp only [toMat10]; ring
    have hm5 : (e.m5 : ℝ) - 32768 = 1024 * (toMat10 e).c.im := by simp only [toMat10]; ring
    have hm6 : (e.m6 : ℝ) - 32768 = 1024 * (toMat10 e).d.re := by simp only [toMat10]; ring
    have hm7 : (e.m7 : ℝ) - 32768 = 1024 * (toMat10 e).d.im := by simp only [toMat10]; ring
    have hx1r : (vx.x1r : ℝ) - 32768 = 1024 * (toV10 vx).1.re := by simp only [toV10]; ring
    have hx1i : (vx.x1i : ℝ) - 32768 = 1024 * (toV10 vx).1.im := by simp only [toV10]; ring
    have hx2r : (vx.x2r : ℝ) - 32768 = 1024 * (toV10 vx).2.re := by simp only [toV10]; ring
    have hx2i : (vx.x2i : ℝ) - 32768 = 1024 * (toV10 vx).2.im := by simp only [toV10]; ring
    have e1 := hdiv_err _ _ (Boundary.act (toMat10 e) (toV10 vx)).1.re h1 (by
      simp only [Boundary.act, add_re, mul_re]; push_cast
      linear_combination ((vx.x1r : ℝ) - 32768) * hm0 + 1024 * (toMat10 e).a.re * hx1r
        - ((vx.x1i : ℝ) - 32768) * hm1 - 1024 * (toMat10 e).a.im * hx1i
        + ((vx.x2r : ℝ) - 32768) * hm2 + 1024 * (toMat10 e).b.re * hx2r
        - ((vx.x2i : ℝ) - 32768) * hm3 - 1024 * (toMat10 e).b.im * hx2i)
    have e2 := hdiv_err _ _ (Boundary.act (toMat10 e) (toV10 vx)).1.im h2 (by
      simp only [Boundary.act, add_im, mul_im]; push_cast
      linear_combination ((vx.x1i : ℝ) - 32768) * hm0 + 1024 * (toMat10 e).a.re * hx1i
        + ((vx.x1r : ℝ) - 32768) * hm1 + 1024 * (toMat10 e).a.im * hx1r
        + ((vx.x2i : ℝ) - 32768) * hm2 + 1024 * (toMat10 e).b.re * hx2i
        + ((vx.x2r : ℝ) - 32768) * hm3 + 1024 * (toMat10 e).b.im * hx2r)
    have e3 := hdiv_err _ _ (Boundary.act (toMat10 e) (toV10 vx)).2.re h3 (by
      simp only [Boundary.act, add_re, mul_re]; push_cast
      linear_combination ((vx.x1r : ℝ) - 32768) * hm4 + 1024 * (toMat10 e).c.re * hx1r
        - ((vx.x1i : ℝ) - 32768) * hm5 - 1024 * (toMat10 e).c.im * hx1i
        + ((vx.x2r : ℝ) - 32768) * hm6 + 1024 * (toMat10 e).d.re * hx2r
        - ((vx.x2i : ℝ) - 32768) * hm7 - 1024 * (toMat10 e).d.im * hx2i)
    have e4 := hdiv_err _ _ (Boundary.act (toMat10 e) (toV10 vx)).2.im h4 (by
      simp only [Boundary.act, add_im, mul_im]; push_cast
      linear_combination ((vx.x1i : ℝ) - 32768) * hm4 + 1024 * (toMat10 e).c.re * hx1i
        + ((vx.x1r : ℝ) - 32768) * hm5 + 1024 * (toMat10 e).c.im * hx1r
        + ((vx.x2i : ℝ) - 32768) * hm6 + 1024 * (toMat10 e).d.re * hx2i
        + ((vx.x2r : ℝ) - 32768) * hm7 + 1024 * (toMat10 e).d.im * hx2r)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [size_sq]
    have s1 := pow_le_pow_left₀ (abs_nonneg _) e1 2
    have s2 := pow_le_pow_left₀ (abs_nonneg _) e2 2
    have s3 := pow_le_pow_left₀ (abs_nonneg _) e3 2
    have s4 := pow_le_pow_left₀ (abs_nonneg _) e4 2
    simp only [Boundary.sq, toV10, Prod.fst_sub, Prod.snd_sub, normSq_apply, sub_re, sub_im, ← pow_two]
    simp only [sq_abs, toV10] at s1 s2 s3 s4
    norm_num at s1 s2 s3 s4 ⊢
    linarith
  · exact absurd h (by simp)

private lemma det_change_alt (a b c d : Vec) :
    ‖wedge a b - wedge c d‖ ≤ size (a - c) * size d + size a * size (b - d) := by
  have heq : wedge a b - wedge c d = wedge (a - c) d + wedge a (b - d) := by
    simp [wedge]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (Boundary.det_le _ _) (Boundary.det_le _ _))

/-! ### Normed-coordinate bridge to `ScaledClosed` -/

def normRow (α : ℝ) (v : Vec) : Vec :=
  Boundary.scale ((α⁻¹ : ℝ) : ℂ) (scaleVec α v)

def normCol (α : ℝ) (v : Vec) : Vec :=
  Boundary.scale (α : ℂ) (scaleVec α v)

lemma normRow_eq {α : ℝ} (hα : α ≠ 0) (v : Vec) :
    normRow α v = (v.1, (((α ^ 2)⁻¹ : ℝ) : ℂ) * v.2) := by
  apply Prod.ext
  · simp only [normRow, Boundary.scale, scaleVec]
    have : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hα
    linear_combination v.1 * this
  · simp only [normRow, Boundary.scale, scaleVec]
    have : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) = (((α ^ 2)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast (show α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ by rw [pow_two, mul_inv])
    linear_combination v.2 * this

lemma normCol_eq {α : ℝ} (hα : α ≠ 0) (v : Vec) :
    normCol α v = (((α ^ 2 : ℝ) : ℂ) * v.1, v.2) := by
  apply Prod.ext
  · simp only [normCol, Boundary.scale, scaleVec]
    have : (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by exact_mod_cast (pow_two α).symm
    linear_combination v.1 * this
  · simp only [normCol, Boundary.scale, scaleVec]
    have : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hα
    linear_combination v.2 * this

lemma normRow_wedge_normCol {α : ℝ} (hα : α ≠ 0) (v w : Vec) :
    wedge (normRow α v) (normCol α w) = wedge v w := by
  simp only [normRow, normCol, Boundary.scale, wedge]
  have h1 : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hα
  rw [show ((α⁻¹ : ℝ) : ℂ) * (scaleVec α v).1 * ((α : ℂ) * (scaleVec α w).2) -
          ((α⁻¹ : ℝ) : ℂ) * (scaleVec α v).2 * ((α : ℂ) * (scaleVec α w).1) =
          (((α⁻¹ : ℝ) : ℂ) * (α : ℂ)) * wedge (scaleVec α v) (scaleVec α w) by simp [wedge]; ring]
  rw [h1, one_mul, scaleVec_wedge α hα]; rfl

lemma act_scaleMat_normRow {α : ℝ} (hα : α ≠ 0) (m : Mat) (v : Vec) :
    Boundary.act (scaleMat α m) (normRow α v) = normRow α (Boundary.act m v) := by
  simp only [normRow]
  rw [← scaleMat_act α hα]
  apply Prod.ext <;> simp [Boundary.act, Boundary.scale] <;> ring

lemma act_scaleMat_normCol {α : ℝ} (hα : α ≠ 0) (m : Mat) (v : Vec) :
    Boundary.act (scaleMat α m) (normCol α v) = normCol α (Boundary.act m v) := by
  simp only [normCol]
  rw [← scaleMat_act α hα]
  apply Prod.ext <;> simp [Boundary.act, Boundary.scale] <;> ring

lemma size_normRow {α : ℝ} (hα : 0 < α) (v : Vec) :
    size (normRow α v) = α⁻¹ * size (scaleVec α v) := by
  rw [normRow, Boundary.size_scale, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]

lemma size_normCol {α : ℝ} (hα : 0 < α) (v : Vec) :
    size (normCol α v) = α * size (scaleVec α v) := by
  rw [normCol, Boundary.size_scale, Complex.norm_real, Real.norm_of_nonneg hα.le]

lemma cap_scale_col {α : ℝ} (hα : 0 < α) {y₁ y₂ : Vec} {D K' : ℝ}
    (h : Cap (normCol α y₁) (normCol α y₂) D K') :
    Cap (scaleVec α y₁) (scaleVec α y₂) D (α * K') := by
  rcases h with ⟨hK, hpos, hineq⟩
  have hw : normSq (wedge (normCol α y₁) (normCol α y₂)) = α ^ 4 * normSq (wedge (scaleVec α y₁) (scaleVec α y₂)) := by
    have heq : wedge (normCol α y₁) (normCol α y₂) = ((α ^ 2 : ℝ) : ℂ) * wedge (scaleVec α y₁) (scaleVec α y₂) := by
      simp [normCol, Boundary.scale, wedge]; ring
    rw [heq, normSq_mul, normSq_ofReal]; ring
  have hsq1 : Boundary.sq (normCol α y₁) = α ^ 2 * Boundary.sq (scaleVec α y₁) := by
    simp [normCol, Boundary.scaled, Complex.normSq_ofReal, pow_two]
  have hsq2 : Boundary.sq (normCol α y₂) = α ^ 2 * Boundary.sq (scaleVec α y₂) := by
    simp [normCol, Boundary.scaled, Complex.normSq_ofReal, pow_two]
  have hdot : ‖dot (normCol α y₁) (normCol α y₂)‖ = α ^ 2 * ‖dot (scaleVec α y₁) (scaleVec α y₂)‖ := by
    have heq : dot (normCol α y₁) (normCol α y₂) = ((α ^ 2 : ℝ) : ℂ) * dot (scaleVec α y₁) (scaleVec α y₂) := by
      simp [normCol, Boundary.scale, dot]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α)]
  have ha2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have ha4 : 0 < α ^ 4 := pow_pos hα 4
  refine ⟨mul_nonneg hα.le hK, ?_, ?_⟩
  · rw [hw] at hpos; nlinarith
  · rw [hw, hsq1, hsq2, hdot] at hineq
    have hmul : α ^ 2 * (D ^ 2 * (Boundary.sq (scaleVec α y₁) + Boundary.sq (scaleVec α y₂) +
        2 * ‖dot (scaleVec α y₁) (scaleVec α y₂)‖)) ≤
        α ^ 2 * ((α * K') ^ 2 * normSq (wedge (scaleVec α y₁) (scaleVec α y₂))) := by
      linarith
    exact le_of_mul_le_mul_left hmul ha2

lemma cap_scale_row {α : ℝ} (hα : 0 < α) {x₁ x₂ : Vec} {D L' : ℝ}
    (h : Cap (normRow α x₁) (normRow α x₂) D L') :
    Cap (scaleVec α x₁) (scaleVec α x₂) D (α⁻¹ * L') := by
  rcases h with ⟨hL, hpos, hineq⟩
  have hw : normSq (wedge (normRow α x₁) (normRow α x₂)) = (α ^ 4)⁻¹ * normSq (wedge (scaleVec α x₁) (scaleVec α x₂)) := by
    have heq : wedge (normRow α x₁) (normRow α x₂) = (((α ^ 2)⁻¹ : ℝ) : ℂ) * wedge (scaleVec α x₁) (scaleVec α x₂) := by
      simp only [normRow, Boundary.scale, wedge]
      have : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) = (((α ^ 2)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (show α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ by rw [pow_two, mul_inv])
      linear_combination ((scaleVec α x₁).1 * (scaleVec α x₂).2 - (scaleVec α x₁).2 * (scaleVec α x₂).1) * this
    rw [heq, normSq_mul, normSq_ofReal]
    have : (α ^ 2)⁻¹ * (α ^ 2)⁻¹ = (α ^ 4)⁻¹ := by rw [← mul_inv]; ring_nf
    rw [this]
  have hsq1 : Boundary.sq (normRow α x₁) = (α ^ 2)⁻¹ * Boundary.sq (scaleVec α x₁) := by
    simp [normRow, Boundary.scaled, Complex.normSq_ofReal, pow_two]
  have hsq2 : Boundary.sq (normRow α x₂) = (α ^ 2)⁻¹ * Boundary.sq (scaleVec α x₂) := by
    simp [normRow, Boundary.scaled, Complex.normSq_ofReal, pow_two]
  have hdot : ‖dot (normRow α x₁) (normRow α x₂)‖ = (α ^ 2)⁻¹ * ‖dot (scaleVec α x₁) (scaleVec α x₂)‖ := by
    have heq : dot (normRow α x₁) (normRow α x₂) = (((α ^ 2)⁻¹ : ℝ) : ℂ) * dot (scaleVec α x₁) (scaleVec α x₂) := by
      simp only [normRow, Boundary.scale, dot, map_mul, Complex.conj_ofReal]
      have : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) = (((α ^ 2)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (show α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ by rw [pow_two, mul_inv])
      linear_combination ((scaleVec α x₁).1 * starRingEnd ℂ (scaleVec α x₂).1 +
                          (scaleVec α x₁).2 * starRingEnd ℂ (scaleVec α x₂).2) * this
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg α))]
  have ha2i : 0 < (α ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hα)
  have ha4i : 0 < (α ^ 4)⁻¹ := inv_pos.mpr (pow_pos hα 4)
  refine ⟨mul_nonneg (inv_nonneg.mpr hα.le) hL, ?_, ?_⟩
  · rw [hw] at hpos; nlinarith
  · rw [hw, hsq1, hsq2, hdot] at hineq
    have hmul : (α ^ 2)⁻¹ * (D ^ 2 * (Boundary.sq (scaleVec α x₁) + Boundary.sq (scaleVec α x₂) +
        2 * ‖dot (scaleVec α x₁) (scaleVec α x₂)‖)) ≤
        (α ^ 2)⁻¹ * ((α⁻¹ * L') ^ 2 * normSq (wedge (scaleVec α x₁) (scaleVec α x₂))) := by
      have : (α ^ 4)⁻¹ = (α ^ 2)⁻¹ * (α ^ 2)⁻¹ := by rw [← mul_inv]; ring_nf
      rw [this] at hineq
      have hL2 : (α⁻¹ * L') ^ 2 = (α ^ 2)⁻¹ * L' ^ 2 := by rw [mul_pow, inv_pow]
      rw [hL2]; linarith
    exact le_of_mul_le_mul_left hmul ha2i

lemma numerator_norm_eq {α : ℝ} (hα : 0 < α) (x y : Vec) (K' L' : ℝ) :
    numerator (scaleVec α x) (scaleVec α y) (α * K') (α⁻¹ * L') =
    numerator (normRow α x) (normCol α y) K' L' := by
  have h1 : size (normRow α x) = α⁻¹ * size (scaleVec α x) := size_normRow hα x
  have h2 : size (normCol α y) = α * size (scaleVec α y) := size_normCol hα y
  have hdot : ‖dot (normCol α y) (normRow α x)‖ = ‖dot (scaleVec α y) (scaleVec α x)‖ := by
    have heq : dot (normCol α y) (normRow α x) = dot (scaleVec α y) (scaleVec α x) := by
      simp only [normRow, normCol, Boundary.scale, dot, map_mul, Complex.conj_ofReal]
      have : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hα.ne'
      linear_combination ((scaleVec α y).1 * starRingEnd ℂ (scaleVec α x).1 +
                          (scaleVec α y).2 * starRingEnd ℂ (scaleVec α x).2) * this
    rw [heq]
  have hsq1 : Boundary.sq (normRow α x) = (α ^ 2)⁻¹ * Boundary.sq (scaleVec α x) := by
    rw [← size_sq, h1, mul_pow, inv_pow, size_sq]
  have hsq2 : Boundary.sq (normCol α y) = α ^ 2 * Boundary.sq (scaleVec α y) := by
    rw [← size_sq, h2, mul_pow, size_sq]
  unfold numerator
  rw [hdot, hsq1, hsq2]
  field_simp [hα.ne']

/-! ### Invariant for `rows` / `cols` lists and soundness of `checkLeafPruned`, `checkClusterBranch`, `checkClosed` -/

def EnclosesList (δ : ℂ) (rad : Int) (f : Γ → Vec) (S : Finset Γ) (pts : List EncPt) : Prop :=
  ∀ p ∈ pts, ∃ g ∈ S, Encloses p δ rad (f g)

lemma getListOpt_mem {α : Type*} : ∀ {n : Nat} {ls : List α} {x : α},
    getListOpt n ls = some x → x ∈ ls
  | _, [], _, h => by simp [getListOpt] at h
  | 0, y :: _, x, h => by simp only [getListOpt, Option.some.injEq] at h; subst h; exact List.mem_cons_self
  | n + 1, _ :: ys, x, h => List.mem_cons_of_mem _ (getListOpt_mem h)

lemma quantList10_mem : ∀ {pts : List EncPt} {v : Vec10},
    v ∈ quantList10 pts → ∃ p ∈ pts, quantPt10 p = some v
  | [], _, h => nomatch h
  | p :: ps, v, h => by
    simp only [quantList10] at h
    cases hq : quantPt10 p with
    | none =>
      rw [hq] at h
      obtain ⟨p', hp', hq'⟩ := quantList10_mem h
      exact ⟨p', List.mem_cons_of_mem _ hp', hq'⟩
    | some v0 =>
      rw [hq] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨p, List.mem_cons_self, hq⟩
      · obtain ⟨p', hp', hq'⟩ := quantList10_mem hrest
        exact ⟨p', List.mem_cons_of_mem _ hp', hq'⟩

private lemma checkWedgeListX_sound {D10 K10 xerr10 g1r g1i g2r g2i : Nat}
    {m : Mat} {xR : Vec} {δu : ℂ} {ru D : Int} {T : Finset Γ} {cols : List EncPt}
    {fcol : Γ → Vec}
    (hD10 : toR D ≤ (D10 : ℝ) / 1024) (hK10 : size (Boundary.act m xR) ≤ (K10 : ℝ) / 1024)
    (hxerr : size (Boundary.act m xR - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) ≤ ((xerr10 + 2 : Nat) : ℝ) / 1024)
    (hcols : EnclosesList δu ru fcol T cols)
    (hpos : ∀ z ∈ T, ‖wedge (Boundary.act m xR) (fcol z)‖ ≤ toR D)
    {qs : List Vec10} (hsub : ∀ q ∈ qs, ∃ c ∈ cols, quantPt10 c = some q)
    (hok : checkWedgeListX D10 K10 xerr10 g1r g1i g2r g2i qs = true) : False := by
  induction qs with
  | nil => simp [checkWedgeListX] at hok
  | cons q rest ih =>
    simp only [checkWedgeListX] at hok
    split at hok
    · rename_i hw
      obtain ⟨c, hc, hqc⟩ := hsub q List.mem_cons_self
      obtain ⟨z, hz, hen⟩ := hcols c hc
      obtain ⟨hq_err, hq_norm⟩ := quantPt10_sound hen hqc
      set werr := ((xerr10 + 2) * q.norm10 + K10 * q.dev10 + 1023) / 1024
      have hgt := checkWedge10Nat_sound (xq := toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) (yq := toV10 q)
        (D := ((D10 + werr : Nat) : ℝ) / 1024)
        (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
        (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
        (by ring_nf; exact le_rfl) hw
      have hdc := det_change_alt (Boundary.act m xR) (fcol z) (toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) (toV10 q)
      have htri := norm_sub_norm_le (wedge (toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) (toV10 q))
        (wedge (Boundary.act m xR) (fcol z))
      rw [norm_sub_rev] at htri
      have hwerr_ge : ((xerr10 + 2 : Nat) : ℝ) / 1024 * size (toV10 q) +
          (K10 : ℝ) / 1024 * ((q.dev10 : ℝ) / 1024) ≤ (werr : ℝ) / 1024 := by
        have h1 : 1024 * size (toV10 q) ≤ (q.norm10 : ℝ) := hq_norm
        have h2 : (xerr10 + 2) * q.norm10 + K10 * q.dev10 ≤ 1024 * werr := by dsimp [werr]; omega
        have h2r : (((xerr10 + 2 : Nat) : ℝ) * (q.norm10 : ℝ) + (K10 : ℝ) * (q.dev10 : ℝ)) ≤ 1024 * (werr : ℝ) := by
          exact_mod_cast h2
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (xerr10 + 2))
        nlinarith
      have h1 := mul_le_mul_of_nonneg_right hxerr (spos (toV10 q))
      have h2 := mul_le_mul hK10 hq_err (spos _) (div_nonneg (Nat.cast_nonneg K10) (by norm_num))
      have htop := hpos z hz
      push_cast at hgt
      linarith
    · exact ih (fun q' hq' => hsub q' (List.mem_cons_of_mem _ hq')) hok

private lemma checkWedgeListY_sound {D10 L10 yerr10 g1r g1i g2r g2i : Nat}
    {m : Mat} {yR : Vec} {δt : ℂ} {rt D : Int} {S : Finset Γ} {rows : List EncPt}
    {frow : Γ → Vec}
    (hD10 : toR D ≤ (D10 : ℝ) / 1024) (hL10 : size (Boundary.act m yR) ≤ (L10 : ℝ) / 1024)
    (hyerr : size (Boundary.act m yR - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) ≤ ((yerr10 + 2 : Nat) : ℝ) / 1024)
    (hrows : EnclosesList δt rt frow S rows)
    (hpos : ∀ z ∈ S, ‖wedge (frow z) (Boundary.act m yR)‖ ≤ toR D)
    {ps : List Vec10} (hsub : ∀ p ∈ ps, ∃ r ∈ rows, quantPt10 r = some p)
    (hok : checkWedgeListY D10 L10 yerr10 g1r g1i g2r g2i ps = true) : False := by
  induction ps with
  | nil => simp [checkWedgeListY] at hok
  | cons p rest ih =>
    simp only [checkWedgeListY] at hok
    split at hok
    · rename_i hw
      obtain ⟨r, hr, hqr⟩ := hsub p List.mem_cons_self
      obtain ⟨z, hz, hen⟩ := hrows r hr
      obtain ⟨hp_err, hp_norm⟩ := quantPt10_sound hen hqr
      set werr := ((yerr10 + 2) * p.norm10 + L10 * p.dev10 + 1023) / 1024
      have hgt := checkWedge10Nat_sound (xq := toV10 p) (yq := toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩)
        (D := ((D10 + werr : Nat) : ℝ) / 1024)
        (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
        (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
        (by ring_nf; exact le_rfl) hw
      have hdc := det_change_alt (Boundary.act m yR) (frow z) (toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) (toV10 p)
      have hflip1 : ‖wedge (toV10 p) (toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) - wedge (frow z) (Boundary.act m yR)‖ =
          ‖wedge (Boundary.act m yR) (frow z) - wedge (toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) (toV10 p)‖ := by
        congr 1; simp [wedge]; ring
      have htri := norm_sub_norm_le (wedge (toV10 p) (toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩))
        (wedge (frow z) (Boundary.act m yR))
      rw [hflip1] at htri
      have hwerr_ge : ((yerr10 + 2 : Nat) : ℝ) / 1024 * size (toV10 p) +
          (L10 : ℝ) / 1024 * ((p.dev10 : ℝ) / 1024) ≤ (werr : ℝ) / 1024 := by
        have h1 : 1024 * size (toV10 p) ≤ (p.norm10 : ℝ) := hp_norm
        have h2 : (yerr10 + 2) * p.norm10 + L10 * p.dev10 ≤ 1024 * werr := by dsimp [werr]; omega
        have h2r : (((yerr10 + 2 : Nat) : ℝ) * (p.norm10 : ℝ) + (L10 : ℝ) * (p.dev10 : ℝ)) ≤ 1024 * (werr : ℝ) := by
          exact_mod_cast h2
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (yerr10 + 2))
        nlinarith
      have h1 := mul_le_mul_of_nonneg_right hyerr (spos (toV10 p))
      have h2 := mul_le_mul hL10 hp_err (spos _) (div_nonneg (Nat.cast_nonneg L10) (by norm_num))
      have htop := hpos z hz
      push_cast at hgt
      linarith
    · exact ih (fun p' hp' => hsub p' (List.mem_cons_of_mem _ hp')) hok

private lemma checkLeafPruned_sound {αIdx : Fin 4} {minTrSq : Nat} {e : MoveEntry}
    {rt ru D curK curL : Int} {xFirst : Bool}
    {x y : EncPt} {δt δu : ℂ} {xR yR : Vec}
    {S T : Finset Γ} {rows cols : List EncPt} {frow fcol : Γ → Vec}
    (he : ValidEntry αIdx minTrSq e)
    (hx : Encloses x δt rt xR) (hy : Encloses y δu ru yR)
    (hrows : EnclosesList δt rt frow S rows) (hcols : EnclosesList δu ru fcol T cols)
    (hK : size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) xR) ≤ toR curK)
    (hL : size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) yR) ≤ toR curL)
    (hWT : ∀ z ∈ T, ‖wedge (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) xR) (fcol z)‖ ≤ toR D)
    (hWS : ∀ z ∈ S, ‖wedge (frow z) (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) yR)‖ ≤ toR D)
    (hok : checkLeafPruned rt ru D curK curL (ceil10 D) (ceil10 curK) (ceil10 curL) xFirst
      x y (quantPt10 x) (quantPt10 y) rows cols (quantList10 rows) (quantList10 cols) e = true) :
    False := by
  set m := scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))
  have hact_err : ∀ (zR : Vec) (vz : Vec10) (zerr : Nat),
      size (zR - toV10 vz) ≤ (vz.dev10 : ℝ) / 1024 →
      1024 * size (toV10 vz) ≤ (vz.norm10 : ℝ) →
      zerr = (e.upper10 * vz.dev10 + 3 * vz.norm10 + 1023) / 1024 →
      size (Boundary.act m zR - Boundary.act (toMat10 e) (toV10 vz)) ≤ (zerr : ℝ) / 1024 := by
    intro zR vz zerr hzd hzn hzdef
    have hdecomp : Boundary.act m zR - Boundary.act (toMat10 e) (toV10 vz) =
        Boundary.act m (zR - toV10 vz) + Boundary.act (Boundary.diff m (toMat10 e)) (toV10 vz) := by
      apply Prod.ext <;> simp [Boundary.act, Boundary.diff] <;> ring
    rw [hdecomp]
    have htri := Boundary.triangle (Boundary.act m (zR - toV10 vz))
      (Boundary.act (Boundary.diff m (toMat10 e)) (toV10 vz))
    have h1 := (Boundary.op_size m (zR - toV10 vz)).trans
      (mul_le_mul he.upper10_ge hzd (spos _) (div_nonneg (Nat.cast_nonneg e.upper10) (by norm_num)))
    have h2 := (Boundary.op_size (Boundary.diff m (toMat10 e)) (toV10 vz)).trans
      (mul_le_mul he.mat10_err (show size (toV10 vz) ≤ (vz.norm10 : ℝ) / 1024 by linarith)
        (spos _) (by norm_num))
    have hceil : e.upper10 * vz.dev10 + 3 * vz.norm10 ≤ 1024 * zerr := by rw [hzdef]; omega
    have hceil_r : (e.upper10 : ℝ) * (vz.dev10 : ℝ) + 3 * (vz.norm10 : ℝ) ≤ 1024 * (zerr : ℝ) := by
      exact_mod_cast hceil
    nlinarith
  have hnorm_contra : ∀ (zR : Vec) (vz : Vec10) (B : Int) (zerr : Nat),
      size (Boundary.act m zR) ≤ toR B →
      size (Boundary.act m zR - Boundary.act (toMat10 e) (toV10 vz)) ≤ (zerr : ℝ) / 1024 →
      checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First
        vz.x1r vz.x1i vz.x2r vz.x2i (ceil10 B + zerr) = true → False := by
    intro zR vz B zerr hB herr hchk
    have hgt := checkLeafNormNat_sound (mq := toMat10 e) (xq := toV10 vz)
      (K := ((ceil10 B + zerr : Nat) : ℝ) / 1024)
      (by simp only [toMat10]; ring) (by simp only [toMat10]; ring) (by simp only [toMat10]; ring) (by simp only [toMat10]; ring)
      (by simp only [toMat10]; ring) (by simp only [toMat10]; ring) (by simp only [toMat10]; ring) (by simp only [toMat10]; ring)
      (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
      (by ring_nf; exact le_rfl) hchk
    have htri := Boundary.triangle (Boundary.act m zR) (Boundary.act (toMat10 e) (toV10 vz) - Boundary.act m zR)
    have hid : Boundary.act m zR + (Boundary.act (toMat10 e) (toV10 vz) - Boundary.act m zR) =
        Boundary.act (toMat10 e) (toV10 vz) := by abel
    have hneg : size (Boundary.act (toMat10 e) (toV10 vz) - Boundary.act m zR) =
        size (Boundary.act m zR - Boundary.act (toMat10 e) (toV10 vz)) := by
      simp only [size, Boundary.sq, Prod.fst_sub, Prod.snd_sub]
      have f : ∀ a b : ℂ, normSq (a - b) = normSq (b - a) := fun a b => by rw [← neg_sub, normSq_neg]
      simp only [f]
    rw [hid, hneg] at htri
    have hcB := ceil10_ge B
    push_cast at hgt
    linarith
  have hite : ∀ (a b : Bool), (if a = true then true else b) = true → a = true ∨ b = true := by
    intro a b h; cases a <;> simp_all
  have hfallback :
      (if bigPt e.mat e.upper x curK || bigPt e.mat e.upper y curL then true
       else
         let a := movedPt x e.mat e.upper rt
         if cols.any (fun c => impossiblePt rt ru D a c) then true
         else
           let b := movedPt y e.mat e.upper ru
           rows.any (fun r => impossiblePt rt ru D r b)) = true → False := by
    intro hfb
    rcases hite _ _ hfb with hbig | hfb1
    · simp only [Bool.or_eq_true] at hbig
      rcases hbig with hbx | hby
      · exact (bigPt_sound hx he.upper_ge he.mat_err hbx).not_ge hK
      · exact (bigPt_sound hy he.upper_ge he.mat_err hby).not_ge hL
    · rcases hite _ _ hfb1 with hc1 | hfb2
      · rw [List.any_eq_true] at hc1
        obtain ⟨c, hc, himp⟩ := hc1
        obtain ⟨z, hz, hzc⟩ := hcols c hc
        have ha := movedPt_sound hx he.upper_ge he.mat_err
        exact (impossiblePt_sound ha hzc himp).not_ge (hWT z hz)
      · rw [List.any_eq_true] at hfb2
        obtain ⟨r, hr, himp⟩ := hfb2
        obtain ⟨z, hz, hzr⟩ := hrows r hr
        have hb := movedPt_sound hy he.upper_ge he.mat_err
        exact (impossiblePt_sound hzr hb himp).not_ge (hWS z hz)
  unfold checkLeafPruned at hok
  dsimp only at hok
  rcases hite _ _ hok with hfast | hfb
  swap
  · exact hfallback hfb
  cases hqx : quantPt10 x with
  | none => rw [hqx] at hfast; exact absurd hfast Bool.false_ne_true
  | some vx =>
  cases hqy : quantPt10 y with
  | none => rw [hqx, hqy] at hfast; exact absurd hfast Bool.false_ne_true
  | some vy =>
  rw [hqx, hqy] at hfast; dsimp only at hfast
  obtain ⟨hxd, hxn⟩ := quantPt10_sound hx hqx
  obtain ⟨hyd, hyn⟩ := quantPt10_sound hy hqy
  set xerr := (e.upper10 * vx.dev10 + 3 * vx.norm10 + 1023) / 1024
  set yerr := (e.upper10 * vy.dev10 + 3 * vy.norm10 + 1023) / 1024
  have hxae := hact_err xR vx xerr hxd hxn rfl
  have hyae := hact_err yR vy yerr hyd hyn rfl
  rcases hite _ _ hfast with hnp | hfast1
  · cases xFirst <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.or_eq_true] at hnp
    · rcases hnp with hy_ok | hx_ok
      · exact hnorm_contra yR vy curL yerr hL hyae hy_ok
      · exact hnorm_contra xR vx curK xerr hK hxae hx_ok
    · rcases hnp with hx_ok | hy_ok
      · exact hnorm_contra xR vx curK xerr hK hxae hx_ok
      · exact hnorm_contra yR vy curL yerr hL hyae hy_ok
  · rcases hite _ _ hfast1 with hwx | hwy
    · cases haq : applyQuant10 e vx with
      | none => rw [haq] at hwx; exact absurd hwx Bool.false_ne_true
      | some gx =>
        rcases gx with ⟨g1r, g1i, g2r, g2i⟩
        rw [haq] at hwx
        have hqerr := applyQuant10_sound haq
        have htot : size (Boundary.act m xR - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) ≤ ((xerr + 2 : Nat) : ℝ) / 1024 := by
          have htri := Boundary.triangle (Boundary.act m xR - Boundary.act (toMat10 e) (toV10 vx))
            (Boundary.act (toMat10 e) (toV10 vx) - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩)
          have hid : (Boundary.act m xR - Boundary.act (toMat10 e) (toV10 vx)) +
              (Boundary.act (toMat10 e) (toV10 vx) - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) =
              Boundary.act m xR - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩ := by abel
          rw [hid] at htri; push_cast; linarith
        exact checkWedgeListX_sound (ceil10_ge D) (hK.trans (ceil10_ge curK)) htot hcols hWT
          (fun q hq => quantList10_mem hq) hwx
    · cases haq : applyQuant10 e vy with
      | none => rw [haq] at hwy; exact absurd hwy Bool.false_ne_true
      | some gy =>
        rcases gy with ⟨g1r, g1i, g2r, g2i⟩
        rw [haq] at hwy
        have hqerr := applyQuant10_sound haq
        have htot : size (Boundary.act m yR - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) ≤ ((yerr + 2 : Nat) : ℝ) / 1024 := by
          have htri := Boundary.triangle (Boundary.act m yR - Boundary.act (toMat10 e) (toV10 vy))
            (Boundary.act (toMat10 e) (toV10 vy) - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩)
          have hid : (Boundary.act m yR - Boundary.act (toMat10 e) (toV10 vy)) +
              (Boundary.act (toMat10 e) (toV10 vy) - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩) =
              Boundary.act m yR - toV10 ⟨g1r, g1i, g2r, g2i, 0, 0⟩ := by abel
          rw [hid] at htri; push_cast; linarith
        exact checkWedgeListY_sound (ceil10_ge D) (hL.trans (ceil10_ge curL)) htot hrows hWS
          (fun p hp => quantList10_mem hp) hwy

private lemma hasPackedV_iff {pv : Nat} : ∀ {ls : List Nat}, hasPackedV pv ls = true ↔ pv ∈ ls
  | [] => by simp [hasPackedV]
  | k :: rest => by
    simp only [hasPackedV, List.mem_cons]
    split_ifs with h
    · simp only [beq_iff_eq] at h; subst h; simp
    · simp only [beq_iff_eq] at h; rw [hasPackedV_iff]; constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · exact absurd rfl h
        · exact hm

private lemma bloch_prune_contra {αIdx : Fin 4} {e : MoveEntry}
    {minF : Int} {maxU10 v1r v1i v2r v2i a10 b10 : Nat}
    {zR : Vec} {vz : Vec10} {B : Int}
    (hu : 0 < Boundary.sq (toU0 v1r v1i v2r v2i) ∧ Boundary.sq (toU0 v1r v1i v2r v2i) ≤ 1)
    (hanc : ValidAnc αIdx e minF maxU10 v1r v1i v2r v2i a10 b10)
    (hzd : size (zR - toV10 vz) ≤ (vz.dev10 : ℝ) / 1024)
    (hzn : 1024 * size (toV10 vz) ≤ (vz.norm10 : ℝ))
    (hB : size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) zR) ≤ toR B)
    (hok : checkBlochClusterNat vz.x1r vz.x1i vz.x2r vz.x2i vz.norm10
      (ceil10 B + (maxU10 * vz.dev10 + 1023) / 1024) v1r v1i v2r v2i a10 b10 = true) :
    False := by
  set m := scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))
  set thr := ceil10 B + (maxU10 * vz.dev10 + 1023) / 1024
  have hgt := checkBlochClusterNat_sound (m := m) (u₀ := toU0 v1r v1i v2r v2i) (xq := toV10 vz)
    (K := (thr : ℝ) / 1024) hu.1 hu.2
    (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
    (by simp only [toU0]; ring) (by simp only [toU0]; ring) (by simp only [toU0]; ring) (by simp only [toU0]; ring)
    hzn (by show 1024 * ((thr : ℝ) / 1024) ≤ (thr : ℝ); ring_nf; exact le_rfl) hanc.2.2.1 hanc.2.2.2 hok
  have htri := Boundary.triangle (Boundary.act m zR) (Boundary.act m (toV10 vz - zR))
  have hid : Boundary.act m zR + Boundary.act m (toV10 vz - zR) = Boundary.act m (toV10 vz) := by
    apply Prod.ext <;> simp [Boundary.act] <;> ring
  rw [hid] at htri
  have hneg : size (toV10 vz - zR) = size (zR - toV10 vz) := by
    simp only [size, Boundary.sq, Prod.fst_sub, Prod.snd_sub]
    have f : ∀ a b : ℂ, normSq (a - b) = normSq (b - a) := fun a b => by rw [← neg_sub, normSq_neg]
    simp only [f]
  have hop := (Boundary.op_size m (toV10 vz - zR)).trans
    (mul_le_mul hanc.2.1 (hneg ▸ hzd) (spos _) (div_nonneg (Nat.cast_nonneg maxU10) (by norm_num)))
  have hceil : maxU10 * vz.dev10 ≤ 1024 * ((maxU10 * vz.dev10 + 1023) / 1024) := by omega
  have hceil_r : (maxU10 : ℝ) * (vz.dev10 : ℝ) ≤ 1024 * (((maxU10 * vz.dev10 + 1023) / 1024 : Nat) : ℝ) := by
    exact_mod_cast hceil
  have hcB := ceil10_ge B
  have hthr_r : (thr : ℝ) / 1024 = (ceil10 B : ℝ) / 1024 + (((maxU10 * vz.dev10 + 1023) / 1024 : Nat) : ℝ) / 1024 := by
    simp [thr, add_div]
  nlinarith

private lemma checkClusterBranch_sound {αIdx : Fin 4} {minTrSq : Nat}
    {rt ru D curK curL lim : Int} {xFirst : Bool}
    {x y : EncPt} {δt δu : ℂ} {xR yR : Vec}
    {S T : Finset Γ} {rows cols : List EncPt} {frow fcol : Γ → Vec}
    {survivors : List Nat}
    (hx : Encloses x δt rt xR) (hy : Encloses y δu ru yR)
    (hrows : EnclosesList δt rt frow S rows) (hcols : EnclosesList δu ru fcol T cols) :
    ∀ {t : ClusterTree}, ValidClusterTree αIdx minTrSq t →
      checkClusterBranch rt ru D curK curL lim (ceil10 D) (ceil10 curK) (ceil10 curL) xFirst
        x y (quantPt10 x) (quantPt10 y) rows cols (quantList10 rows) (quantList10 cols) survivors t = true →
      ∀ {e : MoveEntry}, InClusterTree t e →
        F (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) ≤ toR lim →
        size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) xR) ≤ toR curK →
        size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) yR) ≤ toR curL →
        (∀ z ∈ T, ‖wedge (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) xR) (fcol z)‖ ≤ toR D) →
        (∀ z ∈ S, ‖wedge (frow z) (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) yR)‖ ≤ toR D) →
        e.packedV ∈ survivors
  | .empty, _, _, _, hin, _, _, _, _, _ => False.elim hin
  | .leaf e', hv, hok, e, hin, hF, hK, hL, hWT, hWS => by
    simp only [InClusterTree] at hin; subst hin
    simp only [checkClusterBranch] at hok
    split at hok
    · rename_i hlt
      exact absurd ((toR_lt hlt).trans_le hv.lower_le) (not_lt_of_ge hF)
    · split at hok
      · rename_i hs; exact hasPackedV_iff.mp hs
      · exact False.elim (checkLeafPruned_sound hv hx hy hrows hcols hK hL hWT hWS hok)
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1, hv, hok, e, hin, hF, hK, hL, hWT, hWS => by
    rcases hv with ⟨hu, hanc_all, hv0, hv1⟩
    have hanc := hanc_all e hin
    simp only [checkClusterBranch] at hok
    split at hok
    · rename_i hlt
      exact absurd ((toR_lt hlt).trans_le hanc.1) (not_lt_of_ge hF)
    · have hite : ∀ (a b : Bool), (if a = true then true else b) = true → a = true ∨ b = true := by
        intro a b h; cases a <;> simp_all
      rcases hite _ _ hok with hpr | hrec
      · cases hqx : quantPt10 x with
        | none => rw [hqx] at hpr; exact absurd hpr Bool.false_ne_true
        | some vx =>
        cases hqy : quantPt10 y with
        | none => rw [hqx, hqy] at hpr; exact absurd hpr Bool.false_ne_true
        | some vy =>
        rw [hqx, hqy] at hpr; dsimp only at hpr
        obtain ⟨hxd, hxn⟩ := quantPt10_sound hx hqx
        obtain ⟨hyd, hyn⟩ := quantPt10_sound hy hqy
        cases xFirst <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.or_eq_true] at hpr
        · rcases hpr with hyb | hxb
          · exact False.elim (bloch_prune_contra hu hanc hyd hyn hL hyb)
          · exact False.elim (bloch_prune_contra hu hanc hxd hxn hK hxb)
        · rcases hpr with hxb | hyb
          · exact False.elim (bloch_prune_contra hu hanc hxd hxn hK hxb)
          · exact False.elim (bloch_prune_contra hu hanc hyd hyn hL hyb)
      · simp only [Bool.and_eq_true] at hrec
        rcases hin with h0 | h1
        · exact checkClusterBranch_sound hx hy hrows hcols hv0 hrec.1 h0 hF hK hL hWT hWS
        · exact checkClusterBranch_sound hx hy hrows hcols hv1 hrec.2 h1 hF hK hL hWT hWS
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3, hv, hok, e, hin, hF, hK, hL, hWT, hWS => by
    rcases hv with ⟨hu, hanc_all, hv0, hv1, hv2, hv3⟩
    have hanc := hanc_all e hin
    simp only [checkClusterBranch] at hok
    split at hok
    · rename_i hlt
      exact absurd ((toR_lt hlt).trans_le hanc.1) (not_lt_of_ge hF)
    · have hite : ∀ (a b : Bool), (if a = true then true else b) = true → a = true ∨ b = true := by
        intro a b h; cases a <;> simp_all
      rcases hite _ _ hok with hpr | hrec
      · cases hqx : quantPt10 x with
        | none => rw [hqx] at hpr; exact absurd hpr Bool.false_ne_true
        | some vx =>
        cases hqy : quantPt10 y with
        | none => rw [hqx, hqy] at hpr; exact absurd hpr Bool.false_ne_true
        | some vy =>
        rw [hqx, hqy] at hpr; dsimp only at hpr
        obtain ⟨hxd, hxn⟩ := quantPt10_sound hx hqx
        obtain ⟨hyd, hyn⟩ := quantPt10_sound hy hqy
        cases xFirst <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.or_eq_true] at hpr
        · rcases hpr with hyb | hxb
          · exact False.elim (bloch_prune_contra hu hanc hyd hyn hL hyb)
          · exact False.elim (bloch_prune_contra hu hanc hxd hxn hK hxb)
        · rcases hpr with hxb | hyb
          · exact False.elim (bloch_prune_contra hu hanc hxd hxn hK hxb)
          · exact False.elim (bloch_prune_contra hu hanc hyd hyn hL hyb)
      · simp only [Bool.and_eq_true] at hrec
        rcases hin with h0 | h1 | h2 | h3
        · exact checkClusterBranch_sound hx hy hrows hcols hv0 hrec.1.1.1 h0 hF hK hL hWT hWS
        · exact checkClusterBranch_sound hx hy hrows hcols hv1 hrec.1.1.2 h1 hF hK hL hWT hWS
        · exact checkClusterBranch_sound hx hy hrows hcols hv2 hrec.1.2 h2 hF hK hL hWT hWS
        · exact checkClusterBranch_sound hx hy hrows hcols hv3 hrec.2 h3 hF hK hL hWT hWS

private lemma validEntry_of_inClusterTree {αIdx : Fin 4} {minTrSq : Nat} :
    ∀ {t : ClusterTree}, ValidClusterTree αIdx minTrSq t →
      ∀ {e : MoveEntry}, InClusterTree t e → ValidEntry αIdx minTrSq e
  | .empty, _, _, hin => False.elim hin
  | .leaf e', hv, e, hin => by simp only [InClusterTree] at hin; subst hin; exact hv
  | .node2 _ _ _ _ _ _ _ _ _ _, hv, _, hin => by
    rcases hin with h0 | h1
    · exact validEntry_of_inClusterTree hv.2.2.1 h0
    · exact validEntry_of_inClusterTree hv.2.2.2 h1
  | .node4 _ _ _ _ _ _ _ _ _ _ _ _, hv, _, hin => by
    rcases hin with h0 | h1 | h2 | h3
    · exact validEntry_of_inClusterTree hv.2.2.1 h0
    · exact validEntry_of_inClusterTree hv.2.2.2.1 h1
    · exact validEntry_of_inClusterTree hv.2.2.2.2.1 h2
    · exact validEntry_of_inClusterTree hv.2.2.2.2.2 h3

private lemma match_bool_eq_ite {α : Type*} (c : Bool) (x y : α) :
    (match c with | true => x | false => y) = if c = true then x else y := by
  cases c <;> rfl

private lemma absDiffP_eq (a b : Nat) : absDiffP a b = absDiff a b := by
  unfold absDiffP absDiff; cases Nat.ble b a <;> rfl

private lemma intLtFast_eq {a : Int} (ha : 0 ≤ a) (z : Int) :
    intLtFast a.toNat z = decide (a < z) := by
  cases a with
  | negSucc _ => omega
  | ofNat n =>
    cases z with
    | ofNat m =>
      change Nat.blt n m = decide (Int.ofNat n < Int.ofNat m)
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.blt_eq, decide_eq_true_eq]
      exact Int.ofNat_lt.symm
    | negSucc m =>
      change false = decide (Int.ofNat n < Int.negSucc m)
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]
      omega

private lemma checkBlochBandP_sound {aw2 t6sq b10 dr di : Nat}
    (hok : checkBlochBandP aw2 t6sq b10 dr di = true) :
    let b2d2 := (b10 * b10) * (dr * dr + di * di)
    let tb := t6sq + b2d2
    tb < aw2 ∧ 4 * t6sq * b2d2 < (aw2 - tb) * (aw2 - tb) := by
  unfold checkBlochBandP at hok
  dsimp only at hok
  split at hok
  · exact absurd hok Bool.false_ne_true
  · rename_i h4
    have h4' : aw2.ble (t6sq + b10 * b10 * (dr * dr + di * di)) = false := h4
    refine ⟨Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq.mpr h] at h4'; exact Bool.noConfusion h4'),
            Nat.blt_eq.mp hok⟩

private lemma bloch_wedge_sq_eq {u₀ xq : Vec}
    {x1r x1i x2r x2i v1r v1i v2r v2i : Nat}
    (hx1r : (x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im) :
    let wr := absDiffP (x1r * v2r + x2i * v1i + 32768 * (v2i + v1r) + 1024 * (x1i + x2r))
                       (x1i * v2i + x2r * v1r + 32768 * (v2r + v1i) + 1024 * (x1r + x2i))
    let wi := absDiffP (x1r * v2i + x1i * v2r + 32768 * (v1i + v1r) + 1024 * (x2r + x2i))
                       (x2r * v1i + x2i * v1r + 32768 * (v2i + v2r) + 1024 * (x1r + x1i))
    ((wr * wr + wi * wi : Nat) : ℝ) = 1024 ^ 4 * normSq (wedge xq u₀) := by
  dsimp only
  have hwr : ((x1r * v2r + x2i * v1i + 32768 * (v2i + v1r) + 1024 * (x1i + x2r) : Nat) : ℝ) -
      ((x1i * v2i + x2r * v1r + 32768 * (v2r + v1i) + 1024 * (x1r + x2i) : Nat) : ℝ) =
      1024 ^ 2 * (wedge xq u₀).re := by
    simp only [wedge, sub_re, mul_re]; push_cast
    linear_combination
      ((v2r : ℝ) - 1024) * hx1r + 1024 * xq.1.re * hv2r
      - ((v2i : ℝ) - 1024) * hx1i - 1024 * xq.1.im * hv2i
      - ((v1r : ℝ) - 1024) * hx2r - 1024 * xq.2.re * hv1r
      + ((v1i : ℝ) - 1024) * hx2i + 1024 * xq.2.im * hv1i
  have hwi : ((x1r * v2i + x1i * v2r + 32768 * (v1i + v1r) + 1024 * (x2r + x2i) : Nat) : ℝ) -
      ((x2r * v1i + x2i * v1r + 32768 * (v2i + v2r) + 1024 * (x1r + x1i) : Nat) : ℝ) =
      1024 ^ 2 * (wedge xq u₀).im := by
    simp only [wedge, sub_im, mul_im]; push_cast
    linear_combination
      ((v2i : ℝ) - 1024) * hx1r + 1024 * xq.1.re * hv2i
      + ((v2r : ℝ) - 1024) * hx1i + 1024 * xq.1.im * hv2r
      - ((v1i : ℝ) - 1024) * hx2r - 1024 * xq.2.re * hv1i
      - ((v1r : ℝ) - 1024) * hx2i - 1024 * xq.2.im * hv1r
  push_cast
  simp only [absDiffP_eq, absDiff_cast, ← pow_two, sq_abs, hwr, hwi, normSq_apply]
  ring

private lemma bloch_dot_sq_eq {u₀ xq : Vec}
    {x1r x1i x2r x2i v1r v1i v2r v2i : Nat}
    (hx1r : (x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im) :
    let dr := absDiffP (x1r * v1r + x1i * v1i + x2r * v2r + x2i * v2i + 134217728)
                       (32768 * (v1r + v1i + v2r + v2i) + 1024 * (x1r + x1i + x2r + x2i))
    let di := absDiffP (x1i * v1r + x2i * v2r + 32768 * (v1i + v2i) + 1024 * (x1r + x2r))
                       (x1r * v1i + x2r * v2i + 32768 * (v1r + v2r) + 1024 * (x1i + x2i))
    ((dr * dr + di * di : Nat) : ℝ) = 1024 ^ 4 * normSq (dot xq u₀) := by
  dsimp only
  have hdr : ((x1r * v1r + x1i * v1i + x2r * v2r + x2i * v2i + 134217728 : Nat) : ℝ) -
      ((32768 * (v1r + v1i + v2r + v2i) + 1024 * (x1r + x1i + x2r + x2i) : Nat) : ℝ) =
      1024 ^ 2 * (dot xq u₀).re := by
    simp only [dot, add_re, mul_re, conj_re, conj_im]; push_cast
    linear_combination
      ((v1r : ℝ) - 1024) * hx1r + 1024 * xq.1.re * hv1r
      + ((v1i : ℝ) - 1024) * hx1i + 1024 * xq.1.im * hv1i
      + ((v2r : ℝ) - 1024) * hx2r + 1024 * xq.2.re * hv2r
      + ((v2i : ℝ) - 1024) * hx2i + 1024 * xq.2.im * hv2i
  have hdi : ((x1i * v1r + x2i * v2r + 32768 * (v1i + v2i) + 1024 * (x1r + x2r) : Nat) : ℝ) -
      ((x1r * v1i + x2r * v2i + 32768 * (v1r + v2r) + 1024 * (x1i + x2i) : Nat) : ℝ) =
      1024 ^ 2 * (dot xq u₀).im := by
    simp only [dot, add_im, mul_im, conj_re, conj_im]; push_cast
    linear_combination
      ((v1r : ℝ) - 1024) * hx1i + 1024 * xq.1.im * hv1r
      - ((v1i : ℝ) - 1024) * hx1r - 1024 * xq.1.re * hv1i
      + ((v2r : ℝ) - 1024) * hx2i + 1024 * xq.2.im * hv2r
      - ((v2i : ℝ) - 1024) * hx2r - 1024 * xq.2.re * hv2i
  push_cast
  simp only [absDiffP_eq, absDiff_cast, ← pow_two, sq_abs, hdr, hdi, normSq_apply]
  ring

private lemma bloch_fast_step {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {thr10 b10 norm10 aw2 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hxn : 1024 * size xq ≤ (norm10 : ℝ))
    (hthr : 1024 * K ≤ (thr10 : ℝ))
    (hb : 1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ))
    (haw2_le : (aw2 : ℝ) ≤ 1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2)
    (hlt : 1048576 * ((1024 * thr10 + b10 * norm10) * (1024 * thr10 + b10 * norm10)) < aw2) :
    K < size (Boundary.act m xq) := by
  by_cases hpos : 0 ≤ K + size (Boundary.act m u₀) * size xq
  · have h1' : 1024 ^ 3 * (K + size (Boundary.act m u₀) * size xq) ≤
        ((thr10 : ℝ) * 1024 + (b10 : ℝ) * norm10) * 1024 := by
      have hbx : 1024 ^ 2 * (size (Boundary.act m u₀) * size xq) ≤ (b10 : ℝ) * norm10 := by
        have := mul_le_mul hb hxn (mul_nonneg (by norm_num) (spos xq)) (Nat.cast_nonneg b10)
        linarith only [this]
      linarith only [hthr, hbx]
    have h2' : (((thr10 : ℝ) * 1024 + (b10 : ℝ) * norm10) * 1024) ^ 2 < (aw2 : ℝ) := by
      have hr : ((1048576 * ((1024 * thr10 + b10 * norm10) * (1024 * thr10 + b10 * norm10)) : Nat) : ℝ) < (aw2 : ℝ) := by
        exact_mod_cast hlt
      push_cast at hr; linarith only [hr]
    have hp := pow_le_pow_left₀ (by positivity) h1' 2
    have hsq_lt : (K + size (Boundary.act m u₀) * size xq) ^ 2 <
        (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2 := by
      have h12 : (1024 ^ 3 * (K + size (Boundary.act m u₀) * size xq)) ^ 2 <
          1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2 := by
        linarith only [hp, h2', haw2_le]
      rw [mul_pow] at h12
      have h6 : (1024 ^ 3 : ℝ) ^ 2 = 1024 ^ 6 := by norm_num
      rw [h6] at h12
      linarith only [h12]
    have hlin : K + size (Boundary.act m u₀) * size xq <
        size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖ := by
      by_contra! hle
      have hsq_ge := pow_le_pow_left₀ (mul_nonneg (spos _) (norm_nonneg _)) hle 2
      linarith only [hsq_lt, hsq_ge]
    linarith only [hlin, bloch_norm_fast_lb_le_one m u₀ xq hu_pos hu_le]
  · have hlt0 : K < 0 := by
      have hnn : 0 ≤ size (Boundary.act m u₀) * size xq := mul_nonneg (spos _) (spos _)
      linarith only [hpos, hnn]
    linarith only [spos (Boundary.act m xq), hlt0]

private lemma bloch_band_step {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {thr10 t6 t6sq aw2 b2d2 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hthr : 1024 * K ≤ (thr10 : ℝ))
    (ht6_eq : t6 = 1048576 * thr10)
    (ht6sq_eq' : t6sq = t6 * t6)
    (haw2_le : (aw2 : ℝ) ≤ 1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2)
    (hb2d2_ge : 1024 ^ 6 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) ^ 2 ≤ (b2d2 : ℝ))
    (hgt1 : t6sq + b2d2 < aw2)
    (hgt2 : 4 * t6sq * b2d2 < (aw2 - (t6sq + b2d2)) * (aw2 - (t6sq + b2d2))) :
    K < size (Boundary.act m xq) := by
  set tb : Nat := t6sq + b2d2
  have hgt1_r : (t6sq : ℝ) + (b2d2 : ℝ) < (aw2 : ℝ) := by
    have : ((tb : Nat) : ℝ) < (aw2 : ℝ) := by exact_mod_cast hgt1
    simpa [tb] using this
  have hgt2_r : 4 * (t6sq : ℝ) * (b2d2 : ℝ) < ((aw2 : ℝ) - ((t6sq : ℝ) + (b2d2 : ℝ))) ^ 2 := by
    have hlt_r : ((4 * t6sq * b2d2 : Nat) : ℝ) < (((aw2 - tb) * (aw2 - tb) : Nat) : ℝ) := by
      exact_mod_cast hgt2
    have hsub : ((aw2 - tb : Nat) : ℝ) = (aw2 : ℝ) - ((t6sq : ℝ) + (b2d2 : ℝ)) := by
      rw [Nat.cast_sub hgt1.le]; simp [tb]
    push_cast at hlt_r
    rw [hsub, ← pow_two] at hlt_r
    exact hlt_r
  have hTB : (t6 : ℝ) + Real.sqrt (b2d2 : ℝ) < Real.sqrt (aw2 : ℝ) := by
    have hBsq : Real.sqrt (b2d2 : ℝ) ^ 2 = (b2d2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hAsq : Real.sqrt (aw2 : ℝ) ^ 2 = (aw2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have ht6sq_eq : (t6sq : ℝ) = (t6 : ℝ) ^ 2 := by
      rw [ht6sq_eq']; push_cast; ring
    have hcross : 2 * (t6 : ℝ) * Real.sqrt (b2d2 : ℝ) < (aw2 : ℝ) - ((t6sq : ℝ) + (b2d2 : ℝ)) := by
      by_contra! hle
      have hp := pow_le_pow_left₀ (by linarith only [hgt1_r]) hle 2
      have h4' : (2 * (t6 : ℝ) * Real.sqrt (b2d2 : ℝ)) ^ 2 = 4 * (t6sq : ℝ) * (b2d2 : ℝ) := by
        rw [mul_pow, mul_pow, hBsq, ht6sq_eq]; ring
      linarith only [hgt2_r, hp, h4']
    have hsq_lt : ((t6 : ℝ) + Real.sqrt (b2d2 : ℝ)) ^ 2 < Real.sqrt (aw2 : ℝ) ^ 2 := by
      have hexp : ((t6 : ℝ) + Real.sqrt (b2d2 : ℝ)) ^ 2 =
          (t6sq : ℝ) + 2 * (t6 : ℝ) * Real.sqrt (b2d2 : ℝ) + (b2d2 : ℝ) := by
        rw [add_sq, hBsq, ht6sq_eq]
      linarith only [hexp, hcross, hAsq]
    by_contra! hge
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    linarith only [hsq_lt, hp]
  have hA_le : Real.sqrt (aw2 : ℝ) ≤ 1024 ^ 3 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) := by
    rw [← Real.sqrt_sq (show 0 ≤ 1024 ^ 3 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) by
      exact mul_nonneg (by norm_num) (mul_nonneg (spos _) (norm_nonneg _)))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow]
    have h6 : (1024 ^ 3 : ℝ) ^ 2 = 1024 ^ 6 := by norm_num
    rw [h6]; exact haw2_le
  have hB_ge : 1024 ^ 3 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) ≤ Real.sqrt (b2d2 : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 1024 ^ 3 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) by
      exact mul_nonneg (by norm_num) (mul_nonneg (spos _) (norm_nonneg _)))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow]
    have h6 : (1024 ^ 3 : ℝ) ^ 2 = 1024 ^ 6 := by norm_num
    rw [h6]; exact hb2d2_ge
  have hT_ge : 1024 ^ 3 * K ≤ (t6 : ℝ) := by
    have ht6 : (t6 : ℝ) = 1048576 * (thr10 : ℝ) := by
      rw [ht6_eq]; push_cast; norm_num
    rw [ht6]; linarith only [hthr]
  have hlin : K + size (Boundary.act m u₀) * ‖dot xq u₀‖ <
      size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖ := by
    linarith only [hTB, hA_le, hB_ge, hT_ge]
  linarith only [hlin, bloch_norm_lb_le_one m u₀ xq hu_pos hu_le]

private lemma checkBlochDotP_sound {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {p : Vec10Pre} {thr10 t6 t6sq aw2 v1r v1i v2r v2i b10 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hx1r : (p.x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (p.x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (p.x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (p.x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im)
    (hthr : 1024 * K ≤ (thr10 : ℝ))
    (ht6_eq : t6 = 1048576 * thr10) (ht6sq_eq : t6sq = t6 * t6)
    (hb : 1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ))
    (haw2_le : (aw2 : ℝ) ≤ 1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2)
    (hc5 : p.c_all = 1024 * (p.x1r + p.x1i + p.x2r + p.x2i))
    (hc6 : p.c_xr = 1024 * (p.x1r + p.x2r))
    (hc7 : p.c_xi = 1024 * (p.x1i + p.x2i))
    (hok : checkBlochDotP p aw2 t6sq v1r v1i v2r v2i b10 = true) :
    K < size (Boundary.act m xq) := by
  unfold checkBlochDotP at hok
  obtain ⟨hgt1, hgt2⟩ := checkBlochBandP_sound hok
  set dr := absDiffP (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v1r) (Nat.mul p.x1i v1i)) (Nat.mul p.x2r v2r)) (Nat.mul p.x2i v2i)) 134217728)
                     (Nat.add (Nat.mul 32768 (Nat.add (Nat.add (Nat.add v1r v1i) v2r) v2i)) p.c_all)
  set di := absDiffP (Nat.add (Nat.add (Nat.add (Nat.mul p.x1i v1r) (Nat.mul p.x2i v2r)) (Nat.mul 32768 (Nat.add v1i v2i))) p.c_xr)
                     (Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v1i) (Nat.mul p.x2r v2i)) (Nat.mul 32768 (Nat.add v1r v2r))) p.c_xi)
  have hd2_eq : ((dr * dr + di * di : Nat) : ℝ) = 1024 ^ 4 * normSq (dot xq u₀) := by
    have hdr_eq : dr = absDiffP (p.x1r * v1r + p.x1i * v1i + p.x2r * v2r + p.x2i * v2i + 134217728)
                                (32768 * (v1r + v1i + v2r + v2i) + 1024 * (p.x1r + p.x1i + p.x2r + p.x2i)) := by
      show absDiffP _ _ = _; rw [← hc5]; rfl
    have hdi_eq : di = absDiffP (p.x1i * v1r + p.x2i * v2r + 32768 * (v1i + v2i) + 1024 * (p.x1r + p.x2r))
                                (p.x1r * v1i + p.x2r * v2i + 32768 * (v1r + v2r) + 1024 * (p.x1i + p.x2i)) := by
      show absDiffP _ _ = _; rw [← hc6, ← hc7]; rfl
    rw [hdr_eq, hdi_eq]
    exact bloch_dot_sq_eq hx1r hx1i hx2r hx2i hv1r hv1i hv2r hv2i
  have hb2d2_ge : 1024 ^ 6 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) ^ 2 ≤
      ((b10 * b10 * (dr * dr + di * di) : Nat) : ℝ) := by
    have hb2 : 1024 ^ 2 * size (Boundary.act m u₀) ^ 2 ≤ (b10 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (by norm_num) (spos _)) hb 2; linarith only [this]
    have hcast : ((b10 * b10 * (dr * dr + di * di) : Nat) : ℝ) =
        (b10 : ℝ) ^ 2 * (1024 ^ 4 * normSq (dot xq u₀)) := by
      simp only [Nat.cast_mul, hd2_eq]; ring
    rw [hcast, mul_pow, Complex.sq_norm]
    have := mul_le_mul_of_nonneg_right hb2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 ^ 4) (normSq_nonneg (dot xq u₀)))
    linarith only [this]
  exact bloch_band_step hu_pos hu_le hthr ht6_eq ht6sq_eq haw2_le hb2d2_ge hgt1 hgt2

private lemma checkBlochAfterWedgeP_sound {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {p : Vec10Pre} {thr10 t6 t6sq aw2 v1r v1i v2r v2i b10 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hx1r : (p.x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (p.x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (p.x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (p.x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im)
    (hxn : 1024 * size xq ≤ (p.norm10 : ℝ))
    (hthr : 1024 * K ≤ (thr10 : ℝ))
    (ht6_eq : t6 = 1048576 * thr10) (ht6sq_eq : t6sq = t6 * t6)
    (hb : 1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ))
    (haw2_le : (aw2 : ℝ) ≤ 1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2)
    (hc5 : p.c_all = 1024 * (p.x1r + p.x1i + p.x2r + p.x2i))
    (hc6 : p.c_xr = 1024 * (p.x1r + p.x2r))
    (hc7 : p.c_xi = 1024 * (p.x1i + p.x2i))
    (hok : checkBlochAfterWedgeP p thr10 aw2 t6sq v1r v1i v2r v2i b10 = true) :
    K < size (Boundary.act m xq) := by
  unfold checkBlochAfterWedgeP at hok
  dsimp only at hok
  split at hok
  · exact absurd hok Bool.false_ne_true
  · split at hok
    · rename_i h3
      exact bloch_fast_step hu_pos hu_le hxn hthr hb haw2_le (Nat.blt_eq.mp h3)
    · exact checkBlochDotP_sound hu_pos hu_le hx1r hx1i hx2r hx2i hv1r hv1i hv2r hv2i
        hthr ht6_eq ht6sq_eq hb haw2_le hc5 hc6 hc7 hok

private lemma checkBlochPre_sound_gen {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {p : Vec10Pre} {maxU10 v1r v1i v2r v2i a10 b10 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hx1r : (p.x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (p.x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (p.x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (p.x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im)
    (hxn : 1024 * size xq ≤ (p.norm10 : ℝ))
    (hthr : 1024 * K ≤ ((p.thrBase + (maxU10 * p.dev10 + 1023) / 1024 : Nat) : ℝ))
    (ha : (a10 : ℝ) ≤ 1024 * size (Boundary.act m (perp u₀)))
    (hb : 1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ))
    (hc1 : p.c_1i2r = 1024 * (p.x1i + p.x2r))
    (hc2 : p.c_1r2i = 1024 * (p.x1r + p.x2i))
    (hc3 : p.c_2r2i = 1024 * (p.x2r + p.x2i))
    (hc4 : p.c_1r1i = 1024 * (p.x1r + p.x1i))
    (hc5 : p.c_all = 1024 * (p.x1r + p.x1i + p.x2r + p.x2i))
    (hc6 : p.c_xr = 1024 * (p.x1r + p.x2r))
    (hc7 : p.c_xi = 1024 * (p.x1i + p.x2i))
    (hok : checkBlochPre p maxU10 v1r v1i v2r v2i a10 b10 = true) :
    K < size (Boundary.act m xq) := by
  unfold checkBlochPre at hok
  dsimp only at hok
  split at hok
  · exact absurd hok Bool.false_ne_true
  · set thr10 := Nat.add p.thrBase (Nat.div (Nat.add (Nat.mul maxU10 p.dev10) 1023) 1024)
    set wr := absDiffP (Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v2r) (Nat.mul p.x2i v1i)) (Nat.mul 32768 (Nat.add v2i v1r))) p.c_1i2r)
                       (Nat.add (Nat.add (Nat.add (Nat.mul p.x1i v2i) (Nat.mul p.x2r v1r)) (Nat.mul 32768 (Nat.add v2r v1i))) p.c_1r2i)
    set wi := absDiffP (Nat.add (Nat.add (Nat.add (Nat.mul p.x1r v2i) (Nat.mul p.x1i v2r)) (Nat.mul 32768 (Nat.add v1i v1r))) p.c_2r2i)
                       (Nat.add (Nat.add (Nat.add (Nat.mul p.x2r v1i) (Nat.mul p.x2i v1r)) (Nat.mul 32768 (Nat.add v2i v2r))) p.c_1r1i)
    set aw2 := Nat.mul (Nat.mul a10 a10) (Nat.add (Nat.mul wr wr) (Nat.mul wi wi))
    have hw2_eq : ((wr * wr + wi * wi : Nat) : ℝ) = 1024 ^ 4 * normSq (wedge xq u₀) := by
      have hwr_eq : wr = absDiffP (p.x1r * v2r + p.x2i * v1i + 32768 * (v2i + v1r) + 1024 * (p.x1i + p.x2r))
                                  (p.x1i * v2i + p.x2r * v1r + 32768 * (v2r + v1i) + 1024 * (p.x1r + p.x2i)) := by
        show absDiffP _ _ = _; rw [← hc1, ← hc2]; rfl
      have hwi_eq : wi = absDiffP (p.x1r * v2i + p.x1i * v2r + 32768 * (v1i + v1r) + 1024 * (p.x2r + p.x2i))
                                  (p.x2r * v1i + p.x2i * v1r + 32768 * (v2i + v2r) + 1024 * (p.x1r + p.x1i)) := by
        show absDiffP _ _ = _; rw [← hc3, ← hc4]; rfl
      rw [hwr_eq, hwi_eq]
      exact bloch_wedge_sq_eq hx1r hx1i hx2r hx2i hv1r hv1i hv2r hv2i
    have haw2_le : (aw2 : ℝ) ≤
        1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2 := by
      have ha2 : (a10 : ℝ) ^ 2 ≤ 1024 ^ 2 * size (Boundary.act m (perp u₀)) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg a10) ha 2; linarith only [this]
      have hcast : (aw2 : ℝ) = (a10 : ℝ) ^ 2 * (1024 ^ 4 * normSq (wedge xq u₀)) := by
        have hdef : aw2 = (a10 * a10) * (wr * wr + wi * wi) := rfl
        rw [hdef]; simp only [Nat.cast_mul, hw2_eq]; ring
      rw [hcast, mul_pow, Complex.sq_norm]
      have := mul_le_mul_of_nonneg_right ha2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 ^ 4) (normSq_nonneg (wedge xq u₀)))
      linarith only [this]
    exact checkBlochAfterWedgeP_sound hu_pos hu_le hx1r hx1i hx2r hx2i hv1r hv1i hv2r hv2i
      hxn hthr rfl rfl hb haw2_le hc5 hc6 hc7 hok

private lemma checkBlochPre_sound {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {v : Vec10} {thrBase maxU10 v1r v1i v2r v2i a10 b10 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hx1r : (v.x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (v.x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (v.x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (v.x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im)
    (hxn : 1024 * size xq ≤ (v.norm10 : ℝ))
    (hthr : 1024 * K ≤ ((thrBase + (maxU10 * v.dev10 + 1023) / 1024 : Nat) : ℝ))
    (ha : (a10 : ℝ) ≤ 1024 * size (Boundary.act m (perp u₀)))
    (hb : 1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ))
    (hok : checkBlochPre (mkVec10Pre v thrBase) maxU10 v1r v1i v2r v2i a10 b10 = true) :
    K < size (Boundary.act m xq) :=
  checkBlochPre_sound_gen hu_pos hu_le hx1r hx1i hx2r hx2i hv1r hv1i hv2r hv2i hxn hthr ha hb
    rfl rfl rfl rfl rfl rfl rfl hok

private lemma blochPre_prune_contra {αIdx : Fin 4} {e : MoveEntry}
    {minF : Int} {maxU10 v1r v1i v2r v2i a10 b10 : Nat}
    {zR : Vec} {vz : Vec10} {B : Int}
    (hu : 0 < Boundary.sq (toU0 v1r v1i v2r v2i) ∧ Boundary.sq (toU0 v1r v1i v2r v2i) ≤ 1)
    (hanc : ValidAnc αIdx e minF maxU10 v1r v1i v2r v2i a10 b10)
    (hzd : size (zR - toV10 vz) ≤ (vz.dev10 : ℝ) / 1024)
    (hzn : 1024 * size (toV10 vz) ≤ (vz.norm10 : ℝ))
    (hB : size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) zR) ≤ toR B)
    (hok : checkBlochPre (mkVec10Pre vz (ceil10 B)) maxU10 v1r v1i v2r v2i a10 b10 = true) :
    False := by
  set m := scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))
  set thr := ceil10 B + (maxU10 * vz.dev10 + 1023) / 1024
  have hgt := checkBlochPre_sound (m := m) (u₀ := toU0 v1r v1i v2r v2i) (xq := toV10 vz)
    (K := (thr : ℝ) / 1024) hu.1 hu.2
    (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring) (by simp only [toV10]; ring)
    (by simp only [toU0]; ring) (by simp only [toU0]; ring) (by simp only [toU0]; ring) (by simp only [toU0]; ring)
    hzn (by show 1024 * ((thr : ℝ) / 1024) ≤ (thr : ℝ); ring_nf; exact le_rfl) hanc.2.2.1 hanc.2.2.2 hok
  have htri := Boundary.triangle (Boundary.act m zR) (Boundary.act m (toV10 vz - zR))
  have hid : Boundary.act m zR + Boundary.act m (toV10 vz - zR) = Boundary.act m (toV10 vz) := by
    apply Prod.ext <;> simp [Boundary.act] <;> ring
  rw [hid] at htri
  have hneg : size (toV10 vz - zR) = size (zR - toV10 vz) := by
    simp only [size, Boundary.sq, Prod.fst_sub, Prod.snd_sub]
    have f : ∀ a b : ℂ, normSq (a - b) = normSq (b - a) := fun a b => by rw [← neg_sub, normSq_neg]
    simp only [f]
  have hop := (Boundary.op_size m (toV10 vz - zR)).trans
    (mul_le_mul hanc.2.1 (hneg ▸ hzd) (spos _) (div_nonneg (Nat.cast_nonneg maxU10) (by norm_num)))
  have hceil : maxU10 * vz.dev10 ≤ 1024 * ((maxU10 * vz.dev10 + 1023) / 1024) := by omega
  have hceil_r : (maxU10 : ℝ) * (vz.dev10 : ℝ) ≤ 1024 * (((maxU10 * vz.dev10 + 1023) / 1024 : Nat) : ℝ) := by
    exact_mod_cast hceil
  have hcB := ceil10_ge B
  have hthr_r : (thr : ℝ) / 1024 = (ceil10 B : ℝ) / 1024 + (((maxU10 * vz.dev10 + 1023) / 1024 : Nat) : ℝ) / 1024 := by
    simp [thr, add_div]
  nlinarith

private lemma checkLeafNormPre_eq (v : Vec10) (thrBase : Nat) (e : MoveEntry) :
    checkLeafNormPre (mkVec10Pre v thrBase) e =
    checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First
      v.x1r v.x1i v.x2r v.x2i (thrBase + (e.upper10 * v.dev10 + 3 * v.norm10 + 1023) / 1024) := by
  unfold checkLeafNormPre mkVec10Pre checkLeafNormNat
  dsimp only
  simp only [absDiffP_eq]
  cases e.row1First <;> (dsimp only; cases Nat.blt _ _ <;> rfl)

private lemma checkWedge10Prim_eq (x1r x1i x2r x2i y1r y1i y2r y2i thr10 : Nat) :
    checkWedge10Prim x1r x1i x2r x2i y1r y1i y2r y2i thr10 =
    checkWedge10Nat x1r x1i x2r x2i y1r y1i y2r y2i thr10 := by
  unfold checkWedge10Prim checkWedge10Nat
  simp only [absDiffP_eq]; rfl

private lemma applyQuant10Pre_eq (e : MoveEntry) (v : Vec10) (thrBase : Nat) :
    applyQuant10Pre e (mkVec10Pre v thrBase) = applyQuant10 e v := by
  unfold applyQuant10Pre mkVec10Pre applyQuant10
  dsimp only
  cases Nat.ble _ _ <;> [rfl; cases Nat.ble _ _ <;> [rfl; cases Nat.ble _ _ <;> [rfl; cases Nat.ble _ _ <;> rfl]]]

private lemma checkWedgeListXPrim_eq (D10 K10 xerr10 g1r g1i g2r g2i : Nat) (qs : List Vec10) :
    checkWedgeListXPrim D10 K10 xerr10 g1r g1i g2r g2i qs =
    checkWedgeListX D10 K10 xerr10 g1r g1i g2r g2i qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold checkWedgeListXPrim checkWedgeListX
    dsimp only
    rw [checkWedge10Prim_eq]
    cases checkWedge10Nat _ _ _ _ _ _ _ _ _ <;> [exact ih; rfl]

private lemma checkWedgeListYPrim_eq (D10 L10 yerr10 g1r g1i g2r g2i : Nat) (ps : List Vec10) :
    checkWedgeListYPrim D10 L10 yerr10 g1r g1i g2r g2i ps =
    checkWedgeListY D10 L10 yerr10 g1r g1i g2r g2i ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold checkWedgeListYPrim checkWedgeListY
    dsimp only
    rw [checkWedge10Prim_eq]
    cases checkWedge10Nat _ _ _ _ _ _ _ _ _ <;> [exact ih; rfl]

private lemma checkLeafFast_eq (rt ru D curK curL : Int) (limNat D10 K10 L10 : Nat) (xFirst : Bool)
    (x y : EncPt) (vx vy : Vec10) (rows cols : List EncPt) (rows10 cols10 : List Vec10)
    (survivors : List Nat) (e : MoveEntry) :
    let px := mkVec10Pre vx K10
    let py := mkVec10Pre vy L10
    let ctx : FastCtx := ⟨limNat, D10, K10, L10, if xFirst then px else py, if xFirst then py else px,
      px, py, rows10, cols10, survivors, survivors.isEmpty, ⟨rt, ru, D, curK, curL, x, y, rows, cols⟩⟩
    checkLeafFast ctx e =
    checkLeafPruned rt ru D curK curL D10 K10 L10 xFirst x y (some vx) (some vy) rows cols rows10 cols10 e := by
  dsimp only
  unfold checkLeafFast checkLeafPruned
  dsimp only
  have hpx_dev : (mkVec10Pre vx K10).dev10 = vx.dev10 := rfl
  have hpx_norm : (mkVec10Pre vx K10).norm10 = vx.norm10 := rfl
  have hpy_dev : (mkVec10Pre vy L10).dev10 = vy.dev10 := rfl
  have hpy_norm : (mkVec10Pre vy L10).norm10 = vy.norm10 := rfl
  have hbool : ∀ (bx by_ rest : Bool),
      (match bx with | true => true | false => match by_ with | true => true | false => rest) =
      (if (if bx = true then true else by_) = true then true else rest) := by
    intro bx by_ rest; cases bx <;> cases by_ <;> rfl
  cases xFirst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [checkLeafNormPre_eq, checkLeafNormPre_eq, applyQuant10Pre_eq, applyQuant10Pre_eq]
    cases checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First vy.x1r vy.x1i vy.x2r vy.x2i _
    · cases checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First vx.x1r vx.x1i vx.x2r vx.x2i _
      · simp only [hpx_dev, hpx_norm, hpy_dev, hpy_norm, checkWedgeListXPrim_eq, checkWedgeListYPrim_eq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact hbool _ _ _
      · rfl
    · rfl
  · simp only [↓reduceIte]
    rw [checkLeafNormPre_eq, checkLeafNormPre_eq, applyQuant10Pre_eq, applyQuant10Pre_eq]
    cases checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First vx.x1r vx.x1i vx.x2r vx.x2i _
    · cases checkLeafNormNat e.m0 e.m1 e.m2 e.m3 e.m4 e.m5 e.m6 e.m7 e.row1First vy.x1r vy.x1i vy.x2r vy.x2i _
      · simp only [hpx_dev, hpx_norm, hpy_dev, hpy_norm, checkWedgeListXPrim_eq, checkWedgeListYPrim_eq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact hbool _ _ _
      · rfl
    · rfl

private lemma checkClusterBranchFast_sound {αIdx : Fin 4} {minTrSq : Nat}
    {rt ru D curK curL lim : Int} (hlim : 0 ≤ lim) {xFirst : Bool}
    {x y : EncPt} {vx vy : Vec10} {δt δu : ℂ} {xR yR : Vec}
    {S T : Finset Γ} {rows cols : List EncPt} {frow fcol : Γ → Vec}
    {survivors : List Nat}
    (hx : Encloses x δt rt xR) (hy : Encloses y δu ru yR)
    (hqx : quantPt10 x = some vx) (hqy : quantPt10 y = some vy)
    (hrows : EnclosesList δt rt frow S rows) (hcols : EnclosesList δu ru fcol T cols) :
    ∀ {t : ClusterTree}, ValidClusterTree αIdx minTrSq t →
      (let px := mkVec10Pre vx (ceil10 curK)
       let py := mkVec10Pre vy (ceil10 curL)
       let ctx : FastCtx := ⟨lim.toNat, ceil10 D, ceil10 curK, ceil10 curL,
         if xFirst then px else py, if xFirst then py else px,
         px, py, quantList10 rows, quantList10 cols, survivors, survivors.isEmpty,
         ⟨rt, ru, D, curK, curL, x, y, rows, cols⟩⟩
       checkClusterBranchFast ctx t = true) →
      ∀ {e : MoveEntry}, InClusterTree t e →
        F (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) ≤ toR lim →
        size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) xR) ≤ toR curK →
        size (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) yR) ≤ toR curL →
        (∀ z ∈ T, ‖wedge (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) xR) (fcol z)‖ ≤ toR D) →
        (∀ z ∈ S, ‖wedge (frow z) (Boundary.act (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) yR)‖ ≤ toR D) →
        e.packedV ∈ survivors
  | .empty, _, _, _, hin, _, _, _, _, _ => False.elim hin
  | .leaf e', hv, hok, e, hin, hF, hK, hL, hWT, hWS => by
    simp only [InClusterTree] at hin; subst hin
    dsimp only at hok; unfold checkClusterBranchFast at hok; dsimp only at hok
    rw [intLtFast_eq hlim e'.lower] at hok
    by_cases hlt : lim < e'.lower
    · exact absurd ((toR_lt hlt).trans_le hv.lower_le) (not_lt_of_ge hF)
    · simp only [hlt, decide_false] at hok
      have hlf := checkLeafFast_eq rt ru D curK curL lim.toNat (ceil10 D) (ceil10 curK) (ceil10 curL)
        xFirst x y vx vy rows cols (quantList10 rows) (quantList10 cols) survivors e'
      dsimp only at hlf
      have hpr : checkLeafPruned rt ru D curK curL (ceil10 D) (ceil10 curK) (ceil10 curL)
          xFirst x y (quantPt10 x) (quantPt10 y) rows cols (quantList10 rows) (quantList10 cols) e' = true → False :=
        checkLeafPruned_sound hv hx hy hrows hcols hK hL hWT hWS
      rw [hqx, hqy] at hpr
      cases survivors with
      | nil =>
        simp only [List.isEmpty] at hok hlf
        exact False.elim (hpr (hlf ▸ hok))
      | cons s ss =>
        simp only [List.isEmpty] at hok hlf
        cases hs : hasPackedV e'.packedV (s :: ss)
        · rw [hs] at hok; dsimp only at hok
          exact False.elim (hpr (hlf ▸ hok))
        · exact hasPackedV_iff.mp hs
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1, hv, hok, e, hin, hF, hK, hL, hWT, hWS => by
    rcases hv with ⟨hu, hanc_all, hv0, hv1⟩
    have hanc := hanc_all e hin
    dsimp only at hok; unfold checkClusterBranchFast at hok; dsimp only at hok
    rw [intLtFast_eq hlim minF] at hok
    by_cases hlt : lim < minF
    · exact absurd ((toR_lt hlt).trans_le hanc.1) (not_lt_of_ge hF)
    · simp only [hlt, decide_false] at hok
      obtain ⟨hxd, hxn⟩ := quantPt10_sound hx hqx
      obtain ⟨hyd, hyn⟩ := quantPt10_sound hy hqy
      cases xFirst
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        cases hp1 : checkBlochPre (mkVec10Pre vy (ceil10 curL)) maxU10 v1r v1i v2r v2i a10 b10
        · rw [hp1] at hok; dsimp only at hok
          cases hp2 : checkBlochPre (mkVec10Pre vx (ceil10 curK)) maxU10 v1r v1i v2r v2i a10 b10
          · rw [hp2] at hok; dsimp only at hok
            cases hc0 : checkClusterBranchFast _ c0
            · rw [hc0] at hok; exact absurd hok Bool.false_ne_true
            · rw [hc0] at hok; dsimp only at hok
              rcases hin with h0 | h1
              · exact checkClusterBranchFast_sound (xFirst := false) hlim hx hy hqx hqy hrows hcols hv0
                  (by simpa [Bool.false_eq_true] using hc0) h0 hF hK hL hWT hWS
              · exact checkClusterBranchFast_sound (xFirst := false) hlim hx hy hqx hqy hrows hcols hv1
                  (by simpa [Bool.false_eq_true] using hok) h1 hF hK hL hWT hWS
          · exact False.elim (blochPre_prune_contra hu hanc hxd hxn hK hp2)
        · exact False.elim (blochPre_prune_contra hu hanc hyd hyn hL hp1)
      · simp only [↓reduceIte] at hok
        cases hp1 : checkBlochPre (mkVec10Pre vx (ceil10 curK)) maxU10 v1r v1i v2r v2i a10 b10
        · rw [hp1] at hok; dsimp only at hok
          cases hp2 : checkBlochPre (mkVec10Pre vy (ceil10 curL)) maxU10 v1r v1i v2r v2i a10 b10
          · rw [hp2] at hok; dsimp only at hok
            cases hc0 : checkClusterBranchFast _ c0
            · rw [hc0] at hok; exact absurd hok Bool.false_ne_true
            · rw [hc0] at hok; dsimp only at hok
              rcases hin with h0 | h1
              · exact checkClusterBranchFast_sound (xFirst := true) hlim hx hy hqx hqy hrows hcols hv0
                  (by simpa using hc0) h0 hF hK hL hWT hWS
              · exact checkClusterBranchFast_sound (xFirst := true) hlim hx hy hqx hqy hrows hcols hv1
                  (by simpa using hok) h1 hF hK hL hWT hWS
          · exact False.elim (blochPre_prune_contra hu hanc hyd hyn hL hp2)
        · exact False.elim (blochPre_prune_contra hu hanc hxd hxn hK hp1)
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3, hv, hok, e, hin, hF, hK, hL, hWT, hWS => by
    rcases hv with ⟨hu, hanc_all, hv0, hv1, hv2, hv3⟩
    have hanc := hanc_all e hin
    dsimp only at hok; unfold checkClusterBranchFast at hok; dsimp only at hok
    rw [intLtFast_eq hlim minF] at hok
    by_cases hlt : lim < minF
    · exact absurd ((toR_lt hlt).trans_le hanc.1) (not_lt_of_ge hF)
    · simp only [hlt, decide_false] at hok
      obtain ⟨hxd, hxn⟩ := quantPt10_sound hx hqx
      obtain ⟨hyd, hyn⟩ := quantPt10_sound hy hqy
      cases xFirst
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        cases hp1 : checkBlochPre (mkVec10Pre vy (ceil10 curL)) maxU10 v1r v1i v2r v2i a10 b10
        · rw [hp1] at hok; dsimp only at hok
          cases hp2 : checkBlochPre (mkVec10Pre vx (ceil10 curK)) maxU10 v1r v1i v2r v2i a10 b10
          · rw [hp2] at hok; dsimp only at hok
            cases hc0 : checkClusterBranchFast _ c0
            · rw [hc0] at hok; exact absurd hok Bool.false_ne_true
            · rw [hc0] at hok; dsimp only at hok
              cases hc1 : checkClusterBranchFast _ c1
              · rw [hc1] at hok; exact absurd hok Bool.false_ne_true
              · rw [hc1] at hok; dsimp only at hok
                cases hc2 : checkClusterBranchFast _ c2
                · rw [hc2] at hok; exact absurd hok Bool.false_ne_true
                · rw [hc2] at hok; dsimp only at hok
                  rcases hin with h0 | h1 | h2 | h3
                  · exact checkClusterBranchFast_sound (xFirst := false) hlim hx hy hqx hqy hrows hcols hv0
                      (by simpa [Bool.false_eq_true] using hc0) h0 hF hK hL hWT hWS
                  · exact checkClusterBranchFast_sound (xFirst := false) hlim hx hy hqx hqy hrows hcols hv1
                      (by simpa [Bool.false_eq_true] using hc1) h1 hF hK hL hWT hWS
                  · exact checkClusterBranchFast_sound (xFirst := false) hlim hx hy hqx hqy hrows hcols hv2
                      (by simpa [Bool.false_eq_true] using hc2) h2 hF hK hL hWT hWS
                  · exact checkClusterBranchFast_sound (xFirst := false) hlim hx hy hqx hqy hrows hcols hv3
                      (by simpa [Bool.false_eq_true] using hok) h3 hF hK hL hWT hWS
          · exact False.elim (blochPre_prune_contra hu hanc hxd hxn hK hp2)
        · exact False.elim (blochPre_prune_contra hu hanc hyd hyn hL hp1)
      · simp only [↓reduceIte] at hok
        cases hp1 : checkBlochPre (mkVec10Pre vx (ceil10 curK)) maxU10 v1r v1i v2r v2i a10 b10
        · rw [hp1] at hok; dsimp only at hok
          cases hp2 : checkBlochPre (mkVec10Pre vy (ceil10 curL)) maxU10 v1r v1i v2r v2i a10 b10
          · rw [hp2] at hok; dsimp only at hok
            cases hc0 : checkClusterBranchFast _ c0
            · rw [hc0] at hok; exact absurd hok Bool.false_ne_true
            · rw [hc0] at hok; dsimp only at hok
              cases hc1 : checkClusterBranchFast _ c1
              · rw [hc1] at hok; exact absurd hok Bool.false_ne_true
              · rw [hc1] at hok; dsimp only at hok
                cases hc2 : checkClusterBranchFast _ c2
                · rw [hc2] at hok; exact absurd hok Bool.false_ne_true
                · rw [hc2] at hok; dsimp only at hok
                  rcases hin with h0 | h1 | h2 | h3
                  · exact checkClusterBranchFast_sound (xFirst := true) hlim hx hy hqx hqy hrows hcols hv0
                      (by simpa using hc0) h0 hF hK hL hWT hWS
                  · exact checkClusterBranchFast_sound (xFirst := true) hlim hx hy hqx hqy hrows hcols hv1
                      (by simpa using hc1) h1 hF hK hL hWT hWS
                  · exact checkClusterBranchFast_sound (xFirst := true) hlim hx hy hqx hqy hrows hcols hv2
                      (by simpa using hc2) h2 hF hK hL hWT hWS
                  · exact checkClusterBranchFast_sound (xFirst := true) hlim hx hy hqx hqy hrows hcols hv3
                      (by simpa using hok) h3 hF hK hL hWT hWS
          · exact False.elim (blochPre_prune_contra hu hanc hyd hyn hL hp2)
        · exact False.elim (blochPre_prune_contra hu hanc hxd hxn hK hp1)

private lemma checkBranchBody_sound {pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree}
    (hpools : CertifiedPools pools) {αIdx : Fin 4} {p q : Vec}
    {rt ru D K0 L0 : Int} {δt δu : ℂ} {S T : Finset Γ} {rows cols : List EncPt}
    {code : Nat} {survivors : List Nat}
    (hD_le : ‖wedge p q‖ ≤ toR D) (hD_nn : 0 ≤ D)
    (h1S : (1 : Γ) ∈ S) (haS : frame.a ∈ S) (h1T : (1 : Γ) ∈ T) (haT : frame.a ∈ T)
    (hK0 : Cap (normCol (alphaVal αIdx) (atG model 1 q)) (normCol (alphaVal αIdx) (atG model frame.a q))
      ‖wedge p q‖ (toR K0))
    (hL0 : Cap (normRow (alphaVal αIdx) (atG model 1 p)) (normRow (alphaVal αIdx) (atG model frame.a p))
      ‖wedge p q‖ (toR L0))
    (hrows : EnclosesList δt rt (fun s => normRow (alphaVal αIdx) (atG model s p)) S rows)
    (hcols : EnclosesList δu ru (fun t' => normCol (alphaVal αIdx) (atG model t' q)) T cols)
    (hbody : checkBranchBody (pools αIdx) rt ru D K0 L0 rows cols code survivors = true)
    (hsurv : ∀ (x y : EncPt),
      getListOpt (code % 64) rows = some x →
      getListOpt ((code / 64) % 64) cols = some y →
      ∀ (i j : Γ), i ∈ S → j ∈ T →
      Encloses x δt rt (normRow (alphaVal αIdx) (atG model i p)) →
      Encloses y δu ru (normCol (alphaVal αIdx) (atG model j q)) →
      ∀ g ∈ M036.FullPool.pool, ∀ e : MoveEntry,
      Rep.ρ g = evalDiag (unpackV e.packedV) → e.packedV ∈ survivors →
      ScaledClosed model M036.FullPool.pool (alphaVal αIdx) p q (insert (g * i) S) (insert (g * j) T)) :
    ScaledClosed model M036.FullPool.pool (alphaVal αIdx) p q S T := by
  set α := alphaVal αIdx
  have hα : 0 < α := alphaVal_pos αIdx
  unfold checkBranchBody at hbody
  dsimp only at hbody
  cases hx : getListOpt (code % 64) rows with
  | none => rw [hx] at hbody; simp at hbody
  | some x =>
  cases hy : getListOpt ((code / 64) % 64) cols with
  | none => rw [hx, hy] at hbody; simp at hbody
  | some y =>
  cases hpc1 : getListOpt ((code / 4096) % 64) cols with
  | none => rw [hx, hy, hpc1] at hbody; simp at hbody
  | some pc1 =>
  cases hpc2 : getListOpt ((code / 262144) % 64) cols with
  | none => rw [hx, hy, hpc1, hpc2] at hbody; simp at hbody
  | some pc2 =>
  cases hpr1 : getListOpt ((code / 16777216) % 64) rows with
  | none => rw [hx, hy, hpc1, hpc2, hpr1] at hbody; simp at hbody
  | some pr1 =>
  cases hpr2 : getListOpt ((code / 1073741824) % 64) rows with
  | none => rw [hx, hy, hpc1, hpc2, hpr1, hpr2] at hbody; simp at hbody
  | some pr2 =>
  rw [hx, hy, hpc1, hpc2, hpr1, hpr2] at hbody; dsimp only at hbody
  obtain ⟨gi, hgiS, hxi⟩ := hrows x (getListOpt_mem hx)
  obtain ⟨gj, hgjT, hyj⟩ := hcols y (getListOpt_mem hy)
  obtain ⟨gc1, hgc1T, hxc1⟩ := hcols pc1 (getListOpt_mem hpc1)
  obtain ⟨gc2, hgc2T, hxc2⟩ := hcols pc2 (getListOpt_mem hpc2)
  obtain ⟨gr1, hgr1S, hxr1⟩ := hrows pr1 (getListOpt_mem hpr1)
  obtain ⟨gr2, hgr2S, hxr2⟩ := hrows pr2 (getListOpt_mem hpr2)
  set curK := if (code / 4096) % 64 == 0 && (code / 262144) % 64 == 1 then K0
              else let dk := isqrtLo (farea pc1.v pc2.v).raw - errCross ru ru pc1 pc2
                   if 0 < dk then capPt D pc1 pc2 dk else -1
  set curL := if (code / 16777216) % 64 == 0 && (code / 1073741824) % 64 == 1 then L0
              else let dl := isqrtLo (farea pr1.v pr2.v).raw - errCross rt rt pr1 pr2
                   if 0 < dl then capPt D pr1 pr2 dl else -1
  set d := isqrtLo (farea x.v y.v).raw - errCross rt ru x y
  split at hbody
  · exact absurd hbody Bool.false_ne_true
  · rename_i hpos_cond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hpos_cond
    rcases hpos_cond with ⟨⟨hKpos, hLpos⟩, hdpos⟩
    set a := min curK x.hi
    set b := min curL y.hi
    set cr := min (prod32 a b) (crossHi x y)
    set top := prod32 (prod32 a a) (prod32 curL curL) +
               prod32 (prod32 b b) (prod32 curK curK) +
               2 * prod32 (prod32 curK curL) cr
    set bottom := down32 (d * d)
    split at hbody
    · exact absurd hbody Bool.false_ne_true
    · rename_i hbot_cond
      simp only [not_le] at hbot_cond
      set lim := divUp32 top bottom
      split at hbody
      · exact absurd hbody Bool.false_ne_true
      · rename_i hlim_cond
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlim_cond
        rcases hlim_cond with ⟨hlim_cond, hlim_nn_int⟩
        -- Cap for K'
        have hCapK : ∃ u₁ u₂ : Γ, u₁ ∈ T ∧ u₂ ∈ T ∧
            Cap (scaleVec α (atG model u₁ q)) (scaleVec α (atG model u₂ q)) ‖wedge p q‖ (α * toR curK) := by
          dsimp only [curK]
          split_ifs with h01 hdk
          · exact ⟨1, frame.a, h1T, haT, cap_scale_col hα hK0⟩
          · set dk := isqrtLo (farea pc1.v pc2.v).raw - errCross ru ru pc1 pc2
            have hcap_D := capPt_sound hxc1 hxc2 hD_nn hdk (wedge_lo_of_errCross hxc1 hxc2)
            have hcap_pq : Cap (normCol α (atG model gc1 q)) (normCol α (atG model gc2 q))
                ‖wedge p q‖ (toR (capPt D pc1 pc2 dk)) := by
              refine ⟨hcap_D.1, hcap_D.2.1, ?_⟩
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hD_le 2
              have hnn : 0 ≤ Boundary.sq (normCol α (atG model gc1 q)) +
                  Boundary.sq (normCol α (atG model gc2 q)) +
                  2 * ‖dot (normCol α (atG model gc1 q)) (normCol α (atG model gc2 q))‖ := by
                linarith [positive (normCol α (atG model gc1 q)), positive (normCol α (atG model gc2 q)),
                  norm_nonneg (dot (normCol α (atG model gc1 q)) (normCol α (atG model gc2 q)))]
              exact (mul_le_mul_of_nonneg_right hsq hnn).trans hcap_D.2.2
            exact ⟨gc1, gc2, hgc1T, hgc2T, cap_scale_col hα hcap_pq⟩
          · have hdk' : ¬(errCross ru ru pc1 pc2 < isqrtLo (farea pc1.v pc2.v).raw) := by omega
            have hKneg : curK = -1 := by dsimp only [curK]; simp [h01, hdk']
            omega
        -- Cap for L'
        have hCapL : ∃ v₁ v₂ : Γ, v₁ ∈ S ∧ v₂ ∈ S ∧
            Cap (scaleVec α (atG model v₁ p)) (scaleVec α (atG model v₂ p)) ‖wedge p q‖ (α⁻¹ * toR curL) := by
          dsimp only [curL]
          split_ifs with h01 hdl
          · exact ⟨1, frame.a, h1S, haS, cap_scale_row hα hL0⟩
          · set dl := isqrtLo (farea pr1.v pr2.v).raw - errCross rt rt pr1 pr2
            have hcap_D := capPt_sound hxr1 hxr2 hD_nn hdl (wedge_lo_of_errCross hxr1 hxr2)
            have hcap_pq : Cap (normRow α (atG model gr1 p)) (normRow α (atG model gr2 p))
                ‖wedge p q‖ (toR (capPt D pr1 pr2 dl)) := by
              refine ⟨hcap_D.1, hcap_D.2.1, ?_⟩
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hD_le 2
              have hnn : 0 ≤ Boundary.sq (normRow α (atG model gr1 p)) +
                  Boundary.sq (normRow α (atG model gr2 p)) +
                  2 * ‖dot (normRow α (atG model gr1 p)) (normRow α (atG model gr2 p))‖ := by
                linarith [positive (normRow α (atG model gr1 p)), positive (normRow α (atG model gr2 p)),
                  norm_nonneg (dot (normRow α (atG model gr1 p)) (normRow α (atG model gr2 p)))]
              exact (mul_le_mul_of_nonneg_right hsq hnn).trans hcap_D.2.2
            exact ⟨gr1, gr2, hgr1S, hgr2S, cap_scale_row hα hcap_pq⟩
          · have hdl' : ¬(errCross rt rt pr1 pr2 < isqrtLo (farea pr1.v pr2.v).raw) := by omega
            have hLneg : curL = -1 := by dsimp only [curL]; simp [h01, hdl']
            omega
        obtain ⟨u₁, u₂, hu1T, hu2T, hcapK_sc⟩ := hCapK
        obtain ⟨v₁, v₂, hv1S, hv2S, hcapL_sc⟩ := hCapL
        -- Lower bound on wedge (atG gi p) (atG gj q)
        have hwedge_eq : wedge (normRow α (atG model gi p)) (normCol α (atG model gj q)) =
            wedge (atG model gi p) (atG model gj q) := normRow_wedge_normCol hα.ne' _ _
        have hd_le : toR d ≤ ‖wedge (atG model gi p) (atG model gj q)‖ := by
          rw [← hwedge_eq]; exact wedge_lo_of_errCross hxi hyj
        have hd_pos_r : 0 < toR d := by rw [← toR_zero]; exact toR_lt hdpos
        have hw_pos : 0 < normSq (wedge (atG model gi p) (atG model gj q)) := by
          rw [← Complex.sq_norm]; exact lt_of_lt_of_le (sq_pos_of_pos hd_pos_r) (pow_le_pow_left₀ hd_pos_r.le hd_le 2)
        have hbot_le : toR bottom ≤ normSq (wedge (atG model gi p) (atG model gj q)) := by
          have h1 := (down32_bounds (d * d)).1
          have hcast : ((d * d : Int) : ℝ) / S32R ^ 2 = (toR d) ^ 2 := by unfold toR; push_cast; ring
          rw [hcast] at h1
          have h2 : (toR d) ^ 2 ≤ normSq (wedge (atG model gi p) (atG model gj q)) := by
            rw [← Complex.sq_norm]; exact pow_le_pow_left₀ hd_pos_r.le hd_le 2
          exact h1.trans h2
        -- Prune immediately if `gi` violates `hcapK_sc` or `gj` violates `hcapL_sc`!
        by_cases hgi_cap : size (scaleVec α (atG model gi p)) ≤ α * toR curK
        swap
        · by_cases hw1 : ‖wedge (atG model gi p) (atG model u₁ q)‖ ≤ ‖wedge p q‖
          · by_cases hw2 : ‖wedge (atG model gi p) (atG model u₂ q)‖ ≤ ‖wedge p q‖
            · exfalso; apply hgi_cap
              refine hcapK_sc.bound ?_ ?_
              · rwa [scaleVec_wedge α hα.ne']
              · rwa [scaleVec_wedge α hα.ne']
            · exact ScaledClosed.prune gi u₂ hgiS hu2T (lt_of_not_ge hw2)
          · exact ScaledClosed.prune gi u₁ hgiS hu1T (lt_of_not_ge hw1)
        by_cases hgj_cap : size (scaleVec α (atG model gj q)) ≤ α⁻¹ * toR curL
        swap
        · by_cases hw1 : ‖wedge (atG model v₁ p) (atG model gj q)‖ ≤ ‖wedge p q‖
          · by_cases hw2 : ‖wedge (atG model v₂ p) (atG model gj q)‖ ≤ ‖wedge p q‖
            · exfalso; apply hgj_cap
              refine hcapL_sc.bound ?_ ?_
              · rw [scaleVec_wedge α hα.ne', Boundary.flip, norm_neg]; exact hw1
              · rw [scaleVec_wedge α hα.ne', Boundary.flip, norm_neg]; exact hw2
            · exact ScaledClosed.prune v₂ gj hv2S hgjT (lt_of_not_ge hw2)
          · exact ScaledClosed.prune v₁ gj hv1S hgjT (lt_of_not_ge hw1)
        -- Upper bound on numerator (now we know size(normRow gi) ≤ curK and size(normCol gj) ≤ curL!)
        have hnum_le : numerator (scaleVec α (atG model gi p)) (scaleVec α (atG model gj q))
            (α * toR curK) (α⁻¹ * toR curL) ≤ toR top := by
          rw [numerator_norm_eq hα]
          unfold numerator
          have hK_nn : 0 ≤ toR curK := toR_nonneg hKpos.le
          have hL_nn : 0 ≤ toR curL := toR_nonneg hLpos.le
          have hxi_K : size (normRow α (atG model gi p)) ≤ toR curK := by
            rw [size_normRow hα]
            have := mul_le_mul_of_nonneg_left hgi_cap (inv_nonneg.mpr hα.le)
            rwa [inv_mul_cancel_left₀ hα.ne'] at this
          have hyj_L : size (normCol α (atG model gj q)) ≤ toR curL := by
            rw [size_normCol hα]
            have := mul_le_mul_of_nonneg_left hgj_cap hα.le
            rwa [mul_inv_cancel_left₀ hα.ne'] at this
          have hxi_a : size (normRow α (atG model gi p)) ≤ toR a := by
            dsimp [a]; rcases le_total curK x.hi with h | h
            · rw [min_eq_left h]; exact hxi_K
            · rw [min_eq_right h]; exact (encloses_dev hxi).2
          have hyj_b : size (normCol α (atG model gj q)) ≤ toR b := by
            dsimp [b]; rcases le_total curL y.hi with h | h
            · rw [min_eq_left h]; exact hyj_L
            · rw [min_eq_right h]; exact (encloses_dev hyj).2
          have hdot_sym : ‖dot (normCol α (atG model gj q)) (normRow α (atG model gi p))‖ =
              ‖dot (normRow α (atG model gi p)) (normCol α (atG model gj q))‖ := by
            have heq : dot (normCol α (atG model gj q)) (normRow α (atG model gi p)) =
                starRingEnd ℂ (dot (normRow α (atG model gi p)) (normCol α (atG model gj q))) := by
              simp [dot, mul_comm]
            rw [heq, norm_conj]
          have hdot_cr : ‖dot (normCol α (atG model gj q)) (normRow α (atG model gi p))‖ ≤ toR cr := by
            rw [hdot_sym]
            dsimp [cr]; rcases le_total (prod32 a b) (crossHi x y) with h | h
            · rw [min_eq_left h]
              have hcs := Boundary.cauchy (normRow α (atG model gi p)) (normCol α (atG model gj q))
              exact hcs.trans ((mul_le_mul hxi_a hyj_b (spos _) (le_trans (spos _) hxi_a)).trans (prod32_ge a b))
            · rw [min_eq_right h]; exact crossHi_ge hxi hyj
          have h1 : (toR curL) ^ 2 * Boundary.sq (normRow α (atG model gi p)) ≤
              toR (prod32 (prod32 a a) (prod32 curL curL)) := by
            rw [← size_sq]
            have ha2 : size (normRow α (atG model gi p)) ^ 2 ≤ toR (prod32 a a) := by
              rw [pow_two]; exact (mul_le_mul hxi_a hxi_a (spos _) (le_trans (spos _) hxi_a)).trans (prod32_ge a a)
            have hL2 : (toR curL) ^ 2 ≤ toR (prod32 curL curL) := by rw [pow_two]; exact prod32_ge curL curL
            rw [mul_comm]
            exact (mul_le_mul ha2 hL2 (sq_nonneg _) (le_trans (sq_nonneg _) ha2)).trans (prod32_ge _ _)
          have h2 : (toR curK) ^ 2 * Boundary.sq (normCol α (atG model gj q)) ≤
              toR (prod32 (prod32 b b) (prod32 curK curK)) := by
            rw [← size_sq]
            have hb2 : size (normCol α (atG model gj q)) ^ 2 ≤ toR (prod32 b b) := by
              rw [pow_two]; exact (mul_le_mul hyj_b hyj_b (spos _) (le_trans (spos _) hyj_b)).trans (prod32_ge b b)
            have hK2 : (toR curK) ^ 2 ≤ toR (prod32 curK curK) := by rw [pow_two]; exact prod32_ge curK curK
            rw [mul_comm]
            exact (mul_le_mul hb2 hK2 (sq_nonneg _) (le_trans (sq_nonneg _) hb2)).trans (prod32_ge _ _)
          have h3 : toR curK * toR curL * ‖dot (normCol α (atG model gj q)) (normRow α (atG model gi p))‖ ≤
              toR (prod32 (prod32 curK curL) cr) := by
            have hKL := prod32_ge curK curL
            exact (mul_le_mul hKL hdot_cr (norm_nonneg _) (le_trans (mul_nonneg hK_nn hL_nn) hKL)).trans (prod32_ge _ _)
          have htop_eq : toR top = toR (prod32 (prod32 a a) (prod32 curL curL)) +
              toR (prod32 (prod32 b b) (prod32 curK curK)) + 2 * toR (prod32 (prod32 curK curL) cr) := by
            dsimp [top]; unfold toR; push_cast; ring
          rw [htop_eq]
          linarith
        have hvalid : numerator (scaleVec α (atG model gi p)) (scaleVec α (atG model gj q))
            (α * toR curK) (α⁻¹ * toR curL) ≤
            toR lim * normSq (wedge (atG model gi p) (atG model gj q)) := by
          have hbot_pos_r : 0 < toR bottom := by rw [← toR_zero]; exact toR_lt hbot_cond
          have htop_nn : 0 ≤ toR top := le_trans (by
            unfold numerator; positivity [positive (scaleVec α (atG model gi p)),
              positive (scaleVec α (atG model gj q)),
              norm_nonneg (dot (scaleVec α (atG model gj q)) (scaleVec α (atG model gi p))),
              hα.le, toR_nonneg hKpos.le, toR_nonneg hLpos.le]) hnum_le
          have hlim_ge : toR top / toR bottom ≤ toR lim := divUp32_ge hbot_cond
          have hlim_nn : 0 ≤ toR lim := le_trans (div_nonneg htop_nn hbot_pos_r.le) hlim_ge
          have h1 : toR top ≤ toR lim * toR bottom := (div_le_iff₀ hbot_pos_r).mp hlim_ge
          have h2 := mul_le_mul_of_nonneg_left hbot_le hlim_nn
          linarith
        have hlim_112 : toR lim ≤ 112 := by
          have h := toR_le hlim_cond
          have h112 : toR (112 * S32) = 112 := by unfold toR S32R S32; norm_num
          linarith
        have hsmall : max (α ^ 4) (α ^ 4)⁻¹ * toR lim ≤ 200 :=
          discrete_alpha_pool_bound hα (alphaVal_bounds αIdx).1 (alphaVal_bounds αIdx).2 hlim_112
        set trLim : ℝ := 2 * toR D / toR d
        have htrValid : 2 * ‖wedge p q‖ ≤ trLim * ‖wedge (atG model gi p) (atG model gj q)‖ := by
          have h1 : 2 * ‖wedge p q‖ ≤ 2 * toR D := by linarith
          have h2 : 2 * toR D = trLim * toR d := by dsimp [trLim]; field_simp [hd_pos_r.ne']
          have htr_nn : 0 ≤ trLim := div_nonneg (by linarith [toR_nonneg hD_nn]) hd_pos_r.le
          have h3 := mul_le_mul_of_nonneg_left hd_le htr_nn
          linarith
        -- Assemble ScaledClosed.branch!
        refine ScaledClosed.branch gi gj hgiS hgjT u₁ u₂ hu1T hu2T v₁ v₂ hv1S hv2S
          (α * toR curK) (α⁻¹ * toR curL) (toR lim) trLim
          hcapK_sc hcapL_sc hw_pos hvalid htrValid hsmall ?_
        intro g hgpool hgne hFg htrg hposs
        have hFg112 : F (scaleMat α (Rep.ρ g)) ≤ 112 := hFg.trans hlim_112
        obtain ⟨rg, fb, e, hin, hρg, htr_eq⟩ := hpools.covers αIdx g hgpool hgne hFg112
        -- Check ring rg wasn't skipped by trace bound (handling both fast and slow paths)!
        have htr_contra : 4 * D * D < (ringTrSq rg : Int) * (d * d) → False := by
          intro hskip
          have htr_ge : ringTrSq rg ≤ e.trSq :=
            (validEntry_of_inClusterTree (hpools.valid αIdx rg fb) hin).tr_ge
          have htr_sq : (ringTrSq rg : ℝ) ≤ normSq (tr (Rep.ρ g)) := by
            rw [htr_eq]; exact_mod_cast htr_ge
          have htr_le_sq : normSq (tr (Rep.ρ g)) ≤ trLim ^ 2 := by
            rw [← Complex.sq_norm]
            exact pow_le_pow_left₀ (norm_nonneg _) htrg 2
          have hD2_lt : 4 * (toR D) ^ 2 < (ringTrSq rg : ℝ) * (toR d) ^ 2 := by
            have hr : (4 * D * D : ℝ) < (ringTrSq rg : ℝ) * (d * d : ℝ) := by exact_mod_cast hskip
            unfold toR; rw [div_pow, div_pow, mul_div_assoc', mul_div_assoc',
              div_lt_div_iff_of_pos_right (sq_pos_of_pos S32R_pos)]
            nlinarith
          have htrLim_sq : trLim ^ 2 * (toR d) ^ 2 = 4 * (toR D) ^ 2 := by
            dsimp [trLim]; field_simp [hd_pos_r.ne']; ring
          nlinarith [sq_pos_of_pos hd_pos_r]
        rcases hposs with ⟨hposK, hposL, hposT, hposS⟩
        have hat_gi : Boundary.act (Rep.ρ g) (atG model gi p) = atG model (g * gi) p :=
          (at_mul model g gi p).symm
        have hat_gj : Boundary.act (Rep.ρ g) (atG model gj q) = atG model (g * gj) q :=
          (at_mul model g gj q).symm
        have hK' : size (Boundary.act (scaleMat α (evalDiag (unpackV e.packedV)))
            (normRow α (atG model gi p))) ≤ toR curK := by
          rw [← hρg, act_scaleMat_normRow hα.ne', size_normRow hα, hat_gi]
          have := mul_le_mul_of_nonneg_left hposK (inv_nonneg.mpr hα.le)
          rwa [inv_mul_cancel_left₀ hα.ne'] at this
        have hL' : size (Boundary.act (scaleMat α (evalDiag (unpackV e.packedV)))
            (normCol α (atG model gj q))) ≤ toR curL := by
          rw [← hρg, act_scaleMat_normCol hα.ne', size_normCol hα, hat_gj]
          have := mul_le_mul_of_nonneg_left hposL hα.le
          rwa [mul_inv_cancel_left₀ hα.ne'] at this
        have hWT' : ∀ z ∈ T, ‖wedge (Boundary.act (scaleMat α (evalDiag (unpackV e.packedV)))
            (normRow α (atG model gi p))) (normCol α (atG model z q))‖ ≤ toR D := by
          intro z hz
          rw [← hρg, act_scaleMat_normRow hα.ne', normRow_wedge_normCol hα.ne', hat_gi]
          exact (hposT z hz).trans hD_le
        have hWS' : ∀ z ∈ S, ‖wedge (normRow α (atG model z p))
            (Boundary.act (scaleMat α (evalDiag (unpackV e.packedV)))
            (normCol α (atG model gj q)))‖ ≤ toR D := by
          intro z hz
          rw [← hρg, act_scaleMat_normCol hα.ne', normRow_wedge_normCol hα.ne', hat_gj]
          exact (hposS z hz).trans hD_le
        have hmem_surv : e.packedV ∈ survivors := by
          cases hx10 : quantPt10 x with
          | none =>
            simp only [hx10, List.all_eq_true] at hbody
            have hrg := hbody rg (List.mem_finRange rg)
            split at hrg
            · rename_i hsk; simp only [decide_eq_true_eq] at hsk; exact False.elim (htr_contra hsk)
            · rw [List.all_eq_true] at hrg
              have hfb := hrg fb (List.mem_finRange fb)
              have hfb' : checkClusterBranch rt ru D curK curL lim (ceil10 D) (ceil10 curK) (ceil10 curL) true
                  x y (quantPt10 x) (quantPt10 y) rows cols (quantList10 rows) (quantList10 cols) survivors
                  (pools αIdx rg fb) = true := by simpa [hx10] using hfb
              exact checkClusterBranch_sound hxi hyj hrows hcols (hpools.valid αIdx rg fb) hfb' hin
                (hρg ▸ hFg) hK' hL' hWT' hWS'
          | some vx =>
            cases hy10 : quantPt10 y with
            | none =>
              simp only [hx10, hy10, List.all_eq_true] at hbody
              have hrg := hbody rg (List.mem_finRange rg)
              split at hrg
              · rename_i hsk; simp only [decide_eq_true_eq] at hsk; exact False.elim (htr_contra hsk)
              · rw [List.all_eq_true] at hrg
                have hfb := hrg fb (List.mem_finRange fb)
                have hfb' : checkClusterBranch rt ru D curK curL lim (ceil10 D) (ceil10 curK) (ceil10 curL) true
                    x y (quantPt10 x) (quantPt10 y) rows cols (quantList10 rows) (quantList10 cols) survivors
                    (pools αIdx rg fb) = true := by simpa [hx10, hy10] using hfb
                exact checkClusterBranch_sound hxi hyj hrows hcols (hpools.valid αIdx rg fb) hfb' hin
                  (hρg ▸ hFg) hK' hL' hWT' hWS'
            | some vy =>
              simp only [hx10, hy10, List.all_eq_true] at hbody
              have hrg := hbody rg (List.mem_finRange rg)
              split at hrg
              · rename_i hsk; simp only [decide_eq_true_eq] at hsk; exact False.elim (htr_contra hsk)
              · rw [List.all_eq_true] at hrg
                have hfb := hrg fb (List.mem_finRange fb)
                exact checkClusterBranchFast_sound hlim_nn_int hxi hyj hx10 hy10 hrows hcols
                  (hpools.valid αIdx rg fb) hfb hin (hρg ▸ hFg) hK' hL' hWT' hWS'
        exact hsurv x y hx hy gi gj hgiS hgjT hxi hyj g hgpool e hρg hmem_surv

private lemma lookupPoolLoc_valid {pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree}
    (hpools : CertifiedPools pools) {αIdx : Fin 4} {loc : Nat} {e : MoveEntry}
    (h : lookupPoolLoc (pools αIdx) loc = some e) :
    ValidEntry αIdx (ringTrSq ⟨loc % 6, Nat.mod_lt loc (by decide)⟩) e := by
  unfold lookupPoolLoc at h
  exact validEntry_of_inClusterTree
    (hpools.valid αIdx ⟨loc % 6, Nat.mod_lt loc (by decide)⟩
      ⟨(loc / 6) % 8, Nat.mod_lt (loc / 6) (by decide)⟩)
    (inClusterTree_of_getClusterLeaf h)

private lemma enclosesList_append {δ : ℂ} {rad : Int} {f : Γ → Vec} {S : Finset Γ} {pts : List EncPt}
    {g : Γ} {p : EncPt}
    (hl : EnclosesList δ rad f S pts) (hp : Encloses p δ rad (f g)) :
    EnclosesList δ rad f (insert g S) (pts ++ [p]) := by
  intro q hq
  rcases List.mem_append.mp hq with h1 | h2
  · obtain ⟨s, hs, hen⟩ := hl q h1
    exact ⟨s, Finset.mem_insert_of_mem hs, hen⟩
  · simp only [List.mem_singleton] at h2; subst h2
    exact ⟨g, Finset.mem_insert_self _ _, hp⟩

theorem checkClosed_sound {pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree}
    (hpools : CertifiedPools pools) {αIdx : Fin 4} {p q : Vec}
    {rt ru D K0 L0 : Int} {δt δu : ℂ}
    (hD_le : ‖wedge p q‖ ≤ toR D) (hD_nn : 0 ≤ D)
    (hK0 : Cap (normCol (alphaVal αIdx) (atG model 1 q)) (normCol (alphaVal αIdx) (atG model frame.a q))
      ‖wedge p q‖ (toR K0))
    (hL0 : Cap (normRow (alphaVal αIdx) (atG model 1 p)) (normRow (alphaVal αIdx) (atG model frame.a p))
      ‖wedge p q‖ (toR L0)) :
    ∀ (cert : ClosedCert) {S T : Finset Γ} {rows cols : List EncPt},
      (1 : Γ) ∈ S → frame.a ∈ S → (1 : Γ) ∈ T → frame.a ∈ T →
      EnclosesList δt rt (fun s => normRow (alphaVal αIdx) (atG model s p)) S rows →
      EnclosesList δu ru (fun t' => normCol (alphaVal αIdx) (atG model t' q)) T cols →
      checkClosed (pools αIdx) rt ru D K0 L0 rows cols cert = true →
      ScaledClosed model M036.FullPool.pool (alphaVal αIdx) p q S T
  | .leaf0 code, S, T, rows, cols, h1S, haS, h1T, haT, hrows, hcols, hok => by
    simp only [checkClosed] at hok
    exact checkBranchBody_sound hpools hD_le hD_nn h1S haS h1T haT hK0 hL0 hrows hcols hok
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm => nomatch hm)
  | .branch1 code loc sub, S, T, rows, cols, h1S, haS, h1T, haT, hrows, hcols, hok => by
    simp only [checkClosed] at hok
    cases hx : getListOpt (code % 64) rows with
    | none => rw [hx] at hok; simp at hok
    | some x =>
    cases hy : getListOpt ((code / 64) % 64) cols with
    | none => rw [hx, hy] at hok; simp at hok
    | some y =>
    cases hl : lookupPoolLoc (pools αIdx) loc with
    | none => rw [hx, hy, hl] at hok; simp at hok
    | some e0 =>
    rw [hx, hy, hl] at hok
    simp only [Bool.and_eq_true] at hok
    refine checkBranchBody_sound hpools hD_le hD_nn h1S haS h1T haT hK0 hL0 hrows hcols hok.2 ?_
    intro x' y' hx' hy' gi gj _ _ hxi hyj g _ e hρg hmem
    rw [hx] at hx'; rw [hy] at hy'
    simp only [Option.some.injEq] at hx' hy'; subst hx'; subst hy'
    simp only [List.mem_singleton] at hmem
    have hv0 := lookupPoolLoc_valid hpools hl
    have hρg' : scaleMat (alphaVal αIdx) (Rep.ρ g) = scaleMat (alphaVal αIdx) (evalDiag (unpackV e0.packedV)) := by
      rw [hρg, hmem]
    have ha' : Encloses (movedPt x e0.mat e0.upper rt) δt rt
        (normRow (alphaVal αIdx) (atG model (g * gi) p)) := by
      rw [at_mul]
      change Encloses _ _ _ (normRow (alphaVal αIdx) (Boundary.act (Rep.ρ g) (atG model gi p)))
      rw [← act_scaleMat_normRow (alphaVal_pos αIdx).ne', hρg']
      exact movedPt_sound hxi hv0.upper_ge hv0.mat_err
    have hb' : Encloses (movedPt y e0.mat e0.upper ru) δu ru
        (normCol (alphaVal αIdx) (atG model (g * gj) q)) := by
      rw [at_mul]
      change Encloses _ _ _ (normCol (alphaVal αIdx) (Boundary.act (Rep.ρ g) (atG model gj q)))
      rw [← act_scaleMat_normCol (alphaVal_pos αIdx).ne', hρg']
      exact movedPt_sound hyj hv0.upper_ge hv0.mat_err
    exact checkClosed_sound hpools hD_le hD_nn hK0 hL0 sub
      (Finset.mem_insert_of_mem h1S) (Finset.mem_insert_of_mem haS)
      (Finset.mem_insert_of_mem h1T) (Finset.mem_insert_of_mem haT)
      (enclosesList_append hrows ha') (enclosesList_append hcols hb') hok.1
  | .branchN code children, S, T, rows, cols, h1S, haS, h1T, haT, hrows, hcols, hok => by
    simp only [checkClosed] at hok
    cases hx : getListOpt (code % 64) rows with
    | none => rw [hx] at hok; simp at hok
    | some x =>
    cases hy : getListOpt ((code / 64) % 64) cols with
    | none => rw [hx, hy] at hok; simp at hok
    | some y =>
    rw [hx, hy] at hok; dsimp only at hok
    cases hch : checkChildren (pools αIdx) rt ru D K0 L0 rows cols x y children with
    | none => rw [hch] at hok; simp at hok
    | some survivors =>
    rw [hch] at hok
    refine checkBranchBody_sound hpools hD_le hD_nn h1S haS h1T haT hK0 hL0 hrows hcols hok ?_
    intro x' y' hx' hy' gi gj _ _ hxi hyj g _ e hρg hmem
    rw [hx] at hx'; rw [hy] at hy'
    simp only [Option.some.injEq] at hx' hy'; subst hx'; subst hy'
    -- Find the matching child in `children` by induction on `children`!
    have hfind : ∀ (ch : List (Nat × ClosedCert)) (survs : List Nat),
        (∀ p ∈ ch, p ∈ children) →
        checkChildren (pools αIdx) rt ru D K0 L0 rows cols x y ch = some survs →
        e.packedV ∈ survs →
        ScaledClosed model M036.FullPool.pool (alphaVal αIdx) p q (insert (g * gi) S) (insert (g * gj) T) := by
      intro ch
      induction ch with
      | nil =>
        intro survs _ hc hm
        simp only [checkChildren, Option.some.injEq] at hc
        subst hc; exact nomatch hm
      | cons hd rest ih =>
        rcases hd with ⟨loc, sub⟩
        intro survs hsub_ch hc hm
        simp only [checkChildren] at hc
        cases hl : lookupPoolLoc (pools αIdx) loc with
        | none => rw [hl] at hc; simp at hc
        | some e0 =>
          rw [hl] at hc; dsimp only at hc
          split at hc
          · rename_i hsub
            cases hrest : checkChildren (pools αIdx) rt ru D K0 L0 rows cols x y rest with
            | none => rw [hrest] at hc; simp at hc
            | some restIds =>
              rw [hrest] at hc; simp only [Option.some.injEq] at hc
              subst hc
              rcases List.mem_cons.mp hm with heq | htail
              · have hv0 := lookupPoolLoc_valid hpools hl
                have hρg' : scaleMat (alphaVal αIdx) (Rep.ρ g) =
                    scaleMat (alphaVal αIdx) (evalDiag (unpackV e0.packedV)) := by
                  rw [hρg, heq]
                have ha' : Encloses (movedPt x e0.mat e0.upper rt) δt rt
                    (normRow (alphaVal αIdx) (atG model (g * gi) p)) := by
                  rw [at_mul]
                  change Encloses _ _ _ (normRow (alphaVal αIdx) (Boundary.act (Rep.ρ g) (atG model gi p)))
                  rw [← act_scaleMat_normRow (alphaVal_pos αIdx).ne', hρg']
                  exact movedPt_sound hxi hv0.upper_ge hv0.mat_err
                have hb' : Encloses (movedPt y e0.mat e0.upper ru) δu ru
                    (normCol (alphaVal αIdx) (atG model (g * gj) q)) := by
                  rw [at_mul]
                  change Encloses _ _ _ (normCol (alphaVal αIdx) (Boundary.act (Rep.ρ g) (atG model gj q)))
                  rw [← act_scaleMat_normCol (alphaVal_pos αIdx).ne', hρg']
                  exact movedPt_sound hyj hv0.upper_ge hv0.mat_err
                have _hsz : sizeOf sub < 1 + code + sizeOf children := by
                  have h1 := List.sizeOf_lt_of_mem (hsub_ch (loc, sub) List.mem_cons_self)
                  simp only [Prod.mk.sizeOf_spec] at h1
                  omega
                exact checkClosed_sound hpools hD_le hD_nn hK0 hL0 sub
                  (Finset.mem_insert_of_mem h1S) (Finset.mem_insert_of_mem haS)
                  (Finset.mem_insert_of_mem h1T) (Finset.mem_insert_of_mem haT)
                  (enclosesList_append hrows ha') (enclosesList_append hcols hb') hsub
              · exact ih restIds (fun p hp => hsub_ch p (List.mem_cons_of_mem _ hp)) hrest htail
          · simp at hc
    exact hfind children survivors (fun _ hp => hp) hch hmem
termination_by cert => sizeOf cert

/-! ### Top-level `checkCoverLeaf_sound` and `up_of_cover_tree` -/

private lemma box_D_bound {bx : Box4} {t u : ℂ} (hin : InBox bx t u) :
    let rt0 := isqrtHi (bx.htx * bx.htx + bx.hty * bx.hty)
    let ru0 := isqrtHi (bx.hux * bx.hux + bx.huy * bx.huy)
    let ti_hi := isqrtHi (FC.raw ⟨bx.tx, bx.ty⟩)
    let ui_hi := isqrtHi (FC.raw ⟨bx.ux, bx.uy⟩)
    let z := sumProducts ⟨bx.tx, bx.ty⟩ ⟨bx.ux, bx.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
    let dz := 2 + prod32 rt0 ui_hi + prod32 ru0 ti_hi + prod32 rt0 ru0
    let D := isqrtHi (FC.sub ⟨S32, 0⟩ z).raw + dz
    ‖wedge ((1 : ℂ), t) (u, 1)‖ ≤ toR D ∧ 0 ≤ D := by
  intro rt0 ru0 ti_hi ui_hi z dz D
  have hrt0_ok : isSqrtHi (bx.htx * bx.htx + bx.hty * bx.hty) rt0 = true := by
    simp only [isSqrtHi, decide_eq_true_eq]
    exact ⟨isqrtHi_nonneg _, le_isqrtHi_sq (by nlinarith)⟩
  have hru0_ok : isSqrtHi (bx.hux * bx.hux + bx.huy * bx.huy) ru0 = true := by
    simp only [isSqrtHi, decide_eq_true_eq]
    exact ⟨isqrtHi_nonneg _, le_isqrtHi_sq (by nlinarith)⟩
  obtain ⟨hdt, hdu⟩ := inBox_dist hin hrt0_ok hru0_ok
  have htc_hi : ‖toC ⟨bx.tx, bx.ty⟩‖ ≤ toR ti_hi :=
    fc_norm_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FC.raw]; nlinarith))
  have huc_hi : ‖toC ⟨bx.ux, bx.uy⟩‖ ≤ toR ui_hi :=
    fc_norm_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FC.raw]; nlinarith))
  have hz_err : ‖toC z - toC ⟨bx.tx, bx.ty⟩ * toC ⟨bx.ux, bx.uy⟩‖ ≤ toR 2 := by
    have h := sumProducts_err ⟨bx.tx, bx.ty⟩ ⟨bx.ux, bx.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
    have h0 : toC ⟨0, 0⟩ = 0 := by apply Complex.ext <;> simp [toC, toR_zero]
    simpa [z, h0] using h
  set tc := toC ⟨bx.tx, bx.ty⟩
  set uc := toC ⟨bx.ux, bx.uy⟩
  have htu_diff : t * u - tc * uc = (t - tc) * uc + tc * (u - uc) + (t - tc) * (u - uc) := by ring
  have htu_err : ‖t * u - tc * uc‖ ≤
      toR rt0 * toR ui_hi + toR ru0 * toR ti_hi + toR rt0 * toR ru0 := by
    rw [htu_diff]
    have h1 : ‖(t - tc) * uc‖ ≤ toR rt0 * toR ui_hi := by
      rw [norm_mul]; exact mul_le_mul hdt huc_hi (norm_nonneg _) (toR_nonneg (isqrtHi_nonneg _))
    have h2 : ‖tc * (u - uc)‖ ≤ toR ru0 * toR ti_hi := by
      rw [norm_mul, mul_comm]; exact mul_le_mul hdu htc_hi (norm_nonneg _) (toR_nonneg (isqrtHi_nonneg _))
    have h3 : ‖(t - tc) * (u - uc)‖ ≤ toR rt0 * toR ru0 := by
      rw [norm_mul]; exact mul_le_mul hdt hdu (norm_nonneg _) (toR_nonneg (isqrtHi_nonneg _))
    linarith [norm_add_le ((t - tc) * uc + tc * (u - uc)) ((t - tc) * (u - uc)),
      norm_add_le ((t - tc) * uc) (tc * (u - uc))]
  have hdz_ge : toR 2 + toR rt0 * toR ui_hi + toR ru0 * toR ti_hi + toR rt0 * toR ru0 ≤ toR dz := by
    dsimp [dz]; simp only [toR_add]
    linarith [prod32_ge rt0 ui_hi, prod32_ge ru0 ti_hi, prod32_ge rt0 ru0]
  have h1mz : ‖1 - toC z‖ ≤ toR (isqrtHi (FC.sub ⟨S32, 0⟩ z).raw) := by
    have heq : 1 - toC z = toC (FC.sub ⟨S32, 0⟩ z) := by
      apply Complex.ext <;> simp [toC, FC.sub, toR_sub, toR_S32, toR_neg]
    rw [heq]
    exact fc_norm_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FC.raw]; nlinarith))
  have hw_eq : wedge ((1 : ℂ), t) (u, 1) = (1 - toC z) + (toC z - tc * uc) - (t * u - tc * uc) := by
    simp [wedge]
  have hw_le : ‖wedge ((1 : ℂ), t) (u, 1)‖ ≤ toR D := by
    rw [hw_eq]
    have h1 := norm_sub_le ((1 - toC z) + (toC z - tc * uc)) (t * u - tc * uc)
    have h2 := norm_add_le (1 - toC z) (toC z - tc * uc)
    dsimp [D]; rw [toR_add]; linarith
  have hD_nn : 0 ≤ D := by
    have : (0 : ℝ) ≤ toR D := le_trans (norm_nonneg _) hw_le
    by_contra hlt; push Not at hlt
    have : toR D < 0 := by rw [← toR_zero]; exact toR_lt hlt
    linarith
  exact ⟨hw_le, hD_nn⟩

private lemma makePt_initial_row {v : FC} {δ t' : ℂ} {rad : Int}
    (hrad : 0 ≤ rad) (hδ : ‖δ‖ ≤ toR rad) (ht : t' = toC v + δ) :
    Encloses (makePt ⟨⟨S32, 0⟩, v⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rad) δ rad (1, t') := by
  unfold makePt Encloses; dsimp only
  refine ⟨hrad, le_rfl, hδ,
    fv_size_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FV.raw, FC.raw]; nlinarith)),
    fv_size_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FV.raw, FC.raw]; nlinarith)),
    by have h := prod32_ge rad (isqrtHi (FV.raw ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩) + 0); rw [toR_add] at h; rw [toR_add]; linarith,
    by simp only [toR_add, le_refl], ?_⟩
  have heq : ((1 : ℂ), t') - (toV ⟨⟨S32, 0⟩, v⟩ + Boundary.scale δ (toV ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩)) = (0, 0) := by
    apply Prod.ext <;> apply Complex.ext <;>
      simp [toV, toC, Boundary.scale, toR_S32, toR_zero, ht]
  rw [heq]; simp [size, Boundary.sq, toR_zero]

private lemma makePt_initial_col {v : FC} {δ u' : ℂ} {rad : Int}
    (hrad : 0 ≤ rad) (hδ : ‖δ‖ ≤ toR rad) (hu : u' = toC v + δ) :
    Encloses (makePt ⟨v, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 rad) δ rad (u', 1) := by
  unfold makePt Encloses; dsimp only
  refine ⟨hrad, le_rfl, hδ,
    fv_size_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FV.raw, FC.raw]; nlinarith)),
    fv_size_le (isqrtHi_nonneg _) (le_isqrtHi_sq (by simp [FV.raw, FC.raw]; nlinarith)),
    by have h := prod32_ge rad (isqrtHi (FV.raw ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩) + 0); rw [toR_add] at h; rw [toR_add]; linarith,
    by simp only [toR_add, le_refl], ?_⟩
  have heq : (u', (1 : ℂ)) - (toV ⟨v, ⟨S32, 0⟩⟩ + Boundary.scale δ (toV ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩)) = (0, 0) := by
    apply Prod.ext <;> apply Complex.ext <;>
      simp [toV, toC, Boundary.scale, toR_S32, toR_zero, hu]
  rw [heq]; simp [size, Boundary.sq, toR_zero]

private lemma scaled_dist_bound {c : FC} {z : ℂ} {r0 p q : Int}
    (hp : 0 < p) (hq : 0 < q)
    (hdist : ‖z - toC c‖ ≤ toR r0) :
    ‖(((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * z - toC ⟨(c.x * p) / q, (c.y * p) / q⟩‖ ≤
      toR ((r0 * p + q - 1) / q + 2) := by
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hS := S32R_pos
  have hqS : 0 < (q : ℝ) * S32R := mul_pos hqr hS
  have hdiv_err : ∀ a : Int, |(p : ℝ) / (q : ℝ) * toR a - toR ((a * p) / q)| ≤ toR 1 := by
    intro a
    have h1 : q * ((a * p) / q) + (a * p) % q = a * p := by rw [Int.emod_def]; omega
    have h2 : 0 ≤ (a * p) % q := Int.emod_nonneg _ (by omega)
    have h3 : (a * p) % q < q := Int.emod_lt_of_pos _ hq
    have h1r : (q : ℝ) * (((a * p) / q : Int) : ℝ) + (((a * p) % q : Int) : ℝ) = (a : ℝ) * (p : ℝ) := by
      exact_mod_cast h1
    have h2r : (0 : ℝ) ≤ (((a * p) % q : Int) : ℝ) := by exact_mod_cast h2
    have h3r : (((a * p) % q : Int) : ℝ) < (q : ℝ) := by exact_mod_cast h3
    have heq : (p : ℝ) / (q : ℝ) * toR a - toR ((a * p) / q) =
        (((a * p) % q : Int) : ℝ) / ((q : ℝ) * S32R) := by
      unfold toR; field_simp [hqr.ne', hS.ne']; linarith
    rw [heq, abs_of_nonneg (div_nonneg h2r hqS.le)]
    simp only [toR, Int.cast_one]; rw [div_le_div_iff₀ hqS hS]; nlinarith
  have hround : ‖(((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * toC c - toC ⟨(c.x * p) / q, (c.y * p) / q⟩‖ ≤ toR 2 := by
    refine rect_disc _ (toR 1) (toR 1) (toR 2) ?_ ?_ (toR_nonneg (by decide)) ?_
    · simpa [toC] using hdiv_err c.x
    · simpa [toC] using hdiv_err c.y
    · have : toR 2 = 2 * toR 1 := by unfold toR; ring
      rw [this]; nlinarith [sq_nonneg (toR 1)]
  have hsc : ‖(((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * (z - toC c)‖ ≤ (p : ℝ) / (q : ℝ) * toR r0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hpr.le hqr.le)]
    exact mul_le_mul_of_nonneg_left hdist (div_nonneg hpr.le hqr.le)
  have hceil : (p : ℝ) / (q : ℝ) * toR r0 ≤ toR ((r0 * p + q - 1) / q) := by
    have hmod := Int.emod_lt_of_pos (r0 * p + q - 1) hq
    have hdiv : q * ((r0 * p + q - 1) / q) + (r0 * p + q - 1) % q = r0 * p + q - 1 := by
      rw [Int.emod_def]; omega
    have h1 : r0 * p ≤ q * ((r0 * p + q - 1) / q) := by omega
    have h1r : (r0 : ℝ) * (p : ℝ) ≤ (q : ℝ) * (((r0 * p + q - 1) / q : Int) : ℝ) := by exact_mod_cast h1
    unfold toR; rw [mul_div_assoc', div_mul_eq_mul_div, div_div, div_le_div_iff₀ hqS hS]; nlinarith
  have hdecomp : (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * z - toC ⟨(c.x * p) / q, (c.y * p) / q⟩ =
      (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * (z - toC c) +
      ((((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * toC c - toC ⟨(c.x * p) / q, (c.y * p) / q⟩) := by ring
  rw [hdecomp, toR_add]
  linarith [norm_add_le ((((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * (z - toC c))
    ((((p : ℝ) / (q : ℝ) : ℝ) : ℂ) * toC c - toC ⟨(c.x * p) / q, (c.y * p) / q⟩)]

private lemma cap_mono_D {x y : Vec} {D₁ D₂ K : ℝ}
    (h : Cap x y D₂ K) (hD : D₁ ≤ D₂) (hD1 : 0 ≤ D₁) : Cap x y D₁ K := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hsq := pow_le_pow_left₀ hD1 hD 2
  have hnn : 0 ≤ Boundary.sq x + Boundary.sq y + 2 * ‖dot x y‖ := by
    linarith [positive x, positive y, norm_nonneg (dot x y)]
  exact (mul_le_mul_of_nonneg_right hsq hnn).trans h.2.2

theorem checkCoverLeaf_sound {pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree}
    (hpools : CertifiedPools pools) :
    ∀ bx w, checkCoverLeaf pools bx w = true → BoxCovered bx := by
  intro bx w hok t u hin hhalf
  cases w with
  | outsideGeom =>
    unfold checkCoverLeaf at hok
    exact absurd hhalf (checkOutsideGeom_sound hok hin)
  | anchorOutside =>
    obtain ⟨hD_le, _⟩ := box_D_bound hin
    let rt0 := isqrtHi (bx.htx * bx.htx + bx.hty * bx.hty)
    let ru0 := isqrtHi (bx.hux * bx.hux + bx.huy * bx.huy)
    have hrt0_ok : isSqrtHi (bx.htx * bx.htx + bx.hty * bx.hty) rt0 = true := by
      simp only [isSqrtHi, decide_eq_true_eq]
      exact ⟨isqrtHi_nonneg _, le_isqrtHi_sq (by nlinarith)⟩
    have hru0_ok : isSqrtHi (bx.hux * bx.hux + bx.huy * bx.huy) ru0 = true := by
      simp only [isSqrtHi, decide_eq_true_eq]
      exact ⟨isqrtHi_nonneg _, le_isqrtHi_sq (by nlinarith)⟩
    obtain ⟨hdt, hdu⟩ := inBox_dist hin hrt0_ok hru0_ok
    have hr0 := makePt_initial_row (v := ⟨bx.tx, bx.ty⟩) (δ := t - toC ⟨bx.tx, bx.ty⟩) (t' := t)
      (isqrtHi_nonneg _) hdt (by ring)
    have hc0 := makePt_initial_col (v := ⟨bx.ux, bx.uy⟩) (δ := u - toC ⟨bx.ux, bx.uy⟩) (u' := u)
      (isqrtHi_nonneg _) hdu (by ring)
    obtain ⟨hAnorm, hAerr⟩ := matA32_bounds ⟨1, by decide⟩
    have hA1 : scaleMat (alphaVal ⟨1, by decide⟩) (Rep.ρ frame.a) = Rep.ρ frame.a := by
      rw [show alphaVal ⟨1, by decide⟩ = 1 by simp [alphaVal, alphaNum, alphaDen]]
      apply same <;> simp [scaleMat]
    rw [hA1] at hAnorm hAerr
    have hr1 : Encloses (movedPt _ matA32 upperA32 rt0) (t - toC ⟨bx.tx, bx.ty⟩) rt0
        (atG model frame.a (1, t)) := movedPt_sound hr0 hAnorm hAerr
    have hc1 : Encloses (movedPt _ matA32 upperA32 ru0) (u - toC ⟨bx.ux, bx.uy⟩) ru0
        (atG model frame.a (u, 1)) := movedPt_sound hc0 hAnorm hAerr
    unfold checkCoverLeaf at hok
    simp only [Bool.or_eq_true] at hok
    rcases hok with h01 | h10
    · exact Or.inr (Or.inl (lt_of_le_of_lt hD_le (impossiblePt_sound hr0 hc1 h01)))
    · exact Or.inl (lt_of_le_of_lt hD_le (impossiblePt_sound hr1 hc0 h10))
  | closed αIdx cert =>
    obtain ⟨hD_le, hD_nn⟩ := box_D_bound hin
    let α := alphaVal αIdx
    have hα : 0 < α := alphaVal_pos αIdx
    let num := alphaNum αIdx
    let den := alphaDen αIdx
    have hnum : 0 < num := alphaNum_pos αIdx
    have hden : 0 < den := alphaDen_pos αIdx
    let rt0 := isqrtHi (bx.htx * bx.htx + bx.hty * bx.hty)
    let ru0 := isqrtHi (bx.hux * bx.hux + bx.huy * bx.huy)
    have hrt0_ok : isSqrtHi (bx.htx * bx.htx + bx.hty * bx.hty) rt0 = true := by
      simp only [isSqrtHi, decide_eq_true_eq]
      exact ⟨isqrtHi_nonneg _, le_isqrtHi_sq (by nlinarith)⟩
    have hru0_ok : isSqrtHi (bx.hux * bx.hux + bx.huy * bx.huy) ru0 = true := by
      simp only [isSqrtHi, decide_eq_true_eq]
      exact ⟨isqrtHi_nonneg _, le_isqrtHi_sq (by nlinarith)⟩
    obtain ⟨hdt0, hdu0⟩ := inBox_dist hin hrt0_ok hru0_ok
    let t_sc : FC := ⟨(bx.tx * den) / num, (bx.ty * den) / num⟩
    let u_sc : FC := ⟨(bx.ux * num) / den, (bx.uy * num) / den⟩
    let rt := (rt0 * den + num - 1) / num + 2
    let ru := (ru0 * num + den - 1) / den + 2
    have hrt_nn : 0 ≤ rt := by
      have h0 : 0 ≤ rt0 := isqrtHi_nonneg _
      have h1 : 0 ≤ (rt0 * den + num - 1) / num := Int.ediv_nonneg (by nlinarith) hnum.le
      dsimp [rt]; omega
    have hru_nn : 0 ≤ ru := by
      have h0 : 0 ≤ ru0 := isqrtHi_nonneg _
      have h1 : 0 ≤ (ru0 * num + den - 1) / den := Int.ediv_nonneg (by nlinarith) hden.le
      dsimp [ru]; omega
    have hα2 : (α ^ 2 : ℝ) = (num : ℝ) / (den : ℝ) := alphaVal_sq αIdx
    have hα2i : ((α ^ 2)⁻¹ : ℝ) = (den : ℝ) / (num : ℝ) := by rw [hα2, inv_div]
    let t' : ℂ := (((α ^ 2)⁻¹ : ℝ) : ℂ) * t
    let u' : ℂ := ((α ^ 2 : ℝ) : ℂ) * u
    have hdt : ‖t' - toC t_sc‖ ≤ toR rt := by
      dsimp only [t', t_sc, rt]; rw [hα2i]
      exact scaled_dist_bound (c := ⟨bx.tx, bx.ty⟩) (z := t) (r0 := rt0) hden hnum hdt0
    have hdu : ‖u' - toC u_sc‖ ≤ toR ru := by
      dsimp only [u', u_sc, ru]; rw [hα2]
      exact scaled_dist_bound (c := ⟨bx.ux, bx.uy⟩) (z := u) (r0 := ru0) hnum hden hdu0
    have hr0_en : Encloses (makePt ⟨⟨S32, 0⟩, t_sc⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rt) (t' - toC t_sc) rt
        (normRow α (atG model 1 (1, t))) := by
      rw [at_one, normRow_eq hα.ne']
      exact makePt_initial_row hrt_nn hdt (by ring)
    have hc0_en : Encloses (makePt ⟨u_sc, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 ru) (u' - toC u_sc) ru
        (normCol α (atG model 1 (u, 1))) := by
      rw [at_one, normCol_eq hα.ne']
      exact makePt_initial_col hru_nn hdu (by ring)
    obtain ⟨hAnorm, hAerr⟩ := matA32_bounds αIdx
    have hr1_en : Encloses (movedPt (makePt ⟨⟨S32, 0⟩, t_sc⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rt) matA32 upperA32 rt)
        (t' - toC t_sc) rt (normRow α (atG model frame.a (1, t))) := by
      change Encloses _ _ _ (normRow α (Boundary.act (Rep.ρ frame.a) (1, t)))
      rw [← act_scaleMat_normRow hα.ne', ← at_one (M := model) (1, t)]
      exact movedPt_sound hr0_en hAnorm hAerr
    have hc1_en : Encloses (movedPt (makePt ⟨u_sc, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 ru) matA32 upperA32 ru)
        (u' - toC u_sc) ru (normCol α (atG model frame.a (u, 1))) := by
      change Encloses _ _ _ (normCol α (Boundary.act (Rep.ρ frame.a) (u, 1)))
      rw [← act_scaleMat_normCol hα.ne', ← at_one (M := model) (u, 1)]
      exact movedPt_sound hc0_en hAnorm hAerr
    -- Check denK, denL positivity and lower bounds on ‖wedge (normCol 1) (normCol a)‖ and ‖wedge (normRow 1) (normRow a)‖
    unfold checkCoverLeaf at hok
    dsimp only at hok
    split at hok
    · exact absurd hok Bool.false_ne_true
    · rename_i hden_ok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hden_ok
      rcases hden_ok with ⟨hdenK_pos, hdenL_pos⟩
      have hti_lo : toR (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) ≤ ‖t‖ := by
        have h1 : toR (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩)) ≤ ‖toC ⟨bx.tx, bx.ty⟩‖ :=
          fc_le_norm (isqrtLo_nonneg _) (isqrtLo_sq_le (by simp [FC.raw]; nlinarith))
        have h2 := norm_sub_norm_le (toC ⟨bx.tx, bx.ty⟩) t
        rw [norm_sub_rev] at h2; rw [toR_sub]; linarith
      have hui_lo : toR (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) ≤ ‖u‖ := by
        have h1 : toR (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩)) ≤ ‖toC ⟨bx.ux, bx.uy⟩‖ :=
          fc_le_norm (isqrtLo_nonneg _) (isqrtLo_sq_le (by simp [FC.raw]; nlinarith))
        have h2 := norm_sub_norm_le (toC ⟨bx.ux, bx.uy⟩) u
        rw [norm_sub_rev] at h2; rw [toR_sub]; linarith
      have ht_lo_le : toR (max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0)) ≤ ‖t‖ := by
        rcases le_total ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h]
          have : toR ((649 * S32) / 1000) ≤ 649 / 1000 := by unfold toR S32R S32; norm_num
          linarith [hhalf.1.1]
      have hu_lo_le : toR (max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0)) ≤ ‖u‖ := by
        rcases le_total ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h]
          have : toR ((3 * S32) / 10) ≤ 3 / 10 := by unfold toR S32R S32; norm_num
          linarith [hhalf.1.2.2.1]
      have hw_col : ‖wedge (normCol α (atG model 1 (u, 1))) (normCol α (atG model frame.a (u, 1)))‖ =
          α ^ 2 * ‖l - μ‖ * ‖u‖ := by
        rw [at_one, normCol_eq hα.ne', show atG model frame.a (u, 1) = (l * u, μ) by
          change Boundary.act (Rep.ρ (gen r s false)) (u, 1) = (l * u, μ)
          rw [ρ_gen_a]; apply Prod.ext <;> simp [Boundary.act, matA, diag],
          normCol_eq hα.ne']
        have heq : wedge (((α ^ 2 : ℝ) : ℂ) * u, 1) (((α ^ 2 : ℝ) : ℂ) * (l * u), μ) =
            ((α ^ 2 : ℝ) : ℂ) * (μ - l) * u := by simp [wedge]; ring
        rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α), norm_sub_rev]
      have hw_row : ‖wedge (normRow α (atG model 1 (1, t))) (normRow α (atG model frame.a (1, t)))‖ =
          (α ^ 2)⁻¹ * ‖l - μ‖ * ‖t‖ := by
        rw [at_one, normRow_eq hα.ne', show atG model frame.a (1, t) = (l, μ * t) by
          change Boundary.act (Rep.ρ (gen r s false)) (1, t) = (l, μ * t)
          rw [ρ_gen_a]; apply Prod.ext <;> simp [Boundary.act, matA, diag],
          normRow_eq hα.ne']
        have heq : wedge (1, (((α ^ 2)⁻¹ : ℝ) : ℂ) * t) (l, (((α ^ 2)⁻¹ : ℝ) : ℂ) * (μ * t)) =
            (((α ^ 2)⁻¹ : ℝ) : ℂ) * (μ - l) * t := by simp [wedge]; ring
        rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg α)), norm_sub_rev]
      have hdenK_le : toR (down32 (((214 * S32) / 100) *
          ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den))) ≤
          ‖wedge (normCol α (atG model 1 (u, 1))) (normCol α (atG model frame.a (u, 1)))‖ := by
        rw [hw_col, hα2]
        have h1 := (down32_bounds (((214 * S32) / 100) *
          ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den))).1
        have hcast : ((((214 * S32) / 100) * ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den) : Int) : ℝ) / S32R ^ 2 =
            toR ((214 * S32) / 100) * toR ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den) := by
          unfold toR; push_cast; ring
        rw [hcast] at h1
        have h214 : toR ((214 * S32) / 100) ≤ 214 / 100 := by unfold toR S32R S32; norm_num
        have hnumr : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
        have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
        have hu_sc_le : toR ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den) ≤
            (num : ℝ) / (den : ℝ) * ‖u‖ := by
          have hd := div_le_div_of_nonneg_right
            (show (((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den : Int) : ℝ) ≤
              ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num : Int) : ℝ) / (den : ℝ) by
              have hq : den * ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den) ≤
                  max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num := by
                have h1 := Int.emod_nonneg (max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) (by omega : den ≠ 0)
                have h2 : den * ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den) +
                    (max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) % den =
                    max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num := by rw [Int.emod_def]; omega
                omega
              rw [le_div_iff₀ hdenr, mul_comm]; exact_mod_cast hq) S32R_pos.le
          have hrew : ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num : Int) : ℝ) / (den : ℝ) / S32R =
              (num : ℝ) / (den : ℝ) * toR (max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0)) := by
            unfold toR; push_cast; ring
          unfold toR at hd ⊢; rw [hrew] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left hu_lo_le (div_nonneg hnumr.le hdenr.le))
        have hlm := l_sub_μ_norm_gt
        have h214_nn : 0 ≤ toR ((214 * S32) / 100) := by unfold toR S32R S32; norm_num
        have hu_nn : 0 ≤ toR ((max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) * num) / den) := by
          apply toR_nonneg; have : (0 : Int) ≤ (3 * S32) / 10 := by decide
          have : 0 ≤ max ((3 * S32) / 10) (isqrtLo (FC.raw ⟨bx.ux, bx.uy⟩) - ru0) := le_trans this (le_max_left _ _)
          exact Int.ediv_nonneg (mul_nonneg this hnum.le) hden.le
        nlinarith [mul_le_mul (h214.trans hlm.le) hu_sc_le hu_nn (norm_nonneg (l - μ))]
      have hdenL_le : toR (down32 (((214 * S32) / 100) *
          ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num))) ≤
          ‖wedge (normRow α (atG model 1 (1, t))) (normRow α (atG model frame.a (1, t)))‖ := by
        rw [hw_row, hα2i]
        have h1 := (down32_bounds (((214 * S32) / 100) *
          ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num))).1
        have hcast : ((((214 * S32) / 100) * ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num) : Int) : ℝ) / S32R ^ 2 =
            toR ((214 * S32) / 100) * toR ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num) := by
          unfold toR; push_cast; ring
        rw [hcast] at h1
        have h214 : toR ((214 * S32) / 100) ≤ 214 / 100 := by unfold toR S32R S32; norm_num
        have hnumr : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
        have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
        have ht_sc_le : toR ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num) ≤
            (den : ℝ) / (num : ℝ) * ‖t‖ := by
          have hd := div_le_div_of_nonneg_right
            (show (((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num : Int) : ℝ) ≤
              ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den : Int) : ℝ) / (num : ℝ) by
              have hq : num * ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num) ≤
                  max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den := by
                have h1 := Int.emod_nonneg (max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) (by omega : num ≠ 0)
                have h2 : num * ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num) +
                    (max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) % num =
                    max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den := by rw [Int.emod_def]; omega
                omega
              rw [le_div_iff₀ hnumr, mul_comm]; exact_mod_cast hq) S32R_pos.le
          have hrew : ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den : Int) : ℝ) / (num : ℝ) / S32R =
              (den : ℝ) / (num : ℝ) * toR (max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0)) := by
            unfold toR; push_cast; ring
          unfold toR at hd ⊢; rw [hrew] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left ht_lo_le (div_nonneg hdenr.le hnumr.le))
        have hlm := l_sub_μ_norm_gt
        have ht_nn : 0 ≤ toR ((max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) * den) / num) := by
          apply toR_nonneg; have : (0 : Int) ≤ (649 * S32) / 1000 := by decide
          have : 0 ≤ max ((649 * S32) / 1000) (isqrtLo (FC.raw ⟨bx.tx, bx.ty⟩) - rt0) := le_trans this (le_max_left _ _)
          exact Int.ediv_nonneg (mul_nonneg this hden.le) hnum.le
        nlinarith [mul_le_mul (h214.trans hlm.le) ht_sc_le ht_nn (norm_nonneg (l - μ))]
      have hK0_D := capPt_sound hc0_en hc1_en hD_nn hdenK_pos hdenK_le
      have hL0_D := capPt_sound hr0_en hr1_en hD_nn hdenL_pos hdenL_le
      have hK0 := cap_mono_D hK0_D hD_le (norm_nonneg _)
      have hL0 := cap_mono_D hL0_D hD_le (norm_nonneg _)
      have hrows0 : EnclosesList (t' - toC t_sc) rt (fun s => normRow α (atG model s (1, t)))
          {1, frame.a} [makePt ⟨⟨S32, 0⟩, t_sc⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rt,
                        movedPt (makePt ⟨⟨S32, 0⟩, t_sc⟩ ⟨⟨0, 0⟩, ⟨S32, 0⟩⟩ 0 rt) matA32 upperA32 rt] := by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨1, by simp, hr0_en⟩
        · exact ⟨frame.a, by simp, hr1_en⟩
      have hcols0 : EnclosesList (u' - toC u_sc) ru (fun s => normCol α (atG model s (u, 1)))
          {1, frame.a} [makePt ⟨u_sc, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 ru,
                        movedPt (makePt ⟨u_sc, ⟨S32, 0⟩⟩ ⟨⟨S32, 0⟩, ⟨0, 0⟩⟩ 0 ru) matA32 upperA32 ru] := by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨1, by simp, hc0_en⟩
        · exact ⟨frame.a, by simp, hc1_en⟩
      exact Or.inr (Or.inr ⟨α, hα, checkClosed_sound hpools hD_le hD_nn hK0 hL0 cert
        (by simp) (by simp) (by simp) (by simp) hrows0 hcols0 hok⟩)

/-- Master bridge: any verified `BoxTree CoverLeaf` over `rootBox` proves frozen `UniqueProds M036.G`. -/
theorem up_of_cover_tree {pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree}
    (hpools : CertifiedPools pools)
    {tree : BoxTree CoverLeaf}
    (hok : checkBoxTree (checkCoverLeaf pools) rootBox tree = true) :
    UniqueProds M036.G :=
  up_of_boxTree (checkCoverLeaf_sound hpools) hok

end Soundness
end M036.CoverVerifier
end