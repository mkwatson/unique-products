/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Statement: Reusable `PresentedGroup` non-UP checker and Hodgson-Weeks negative census

This file defines a single computable certificate checker `Classify.NonUPCert.check` for proving
`¬ UniqueProds (PresentedGroup R)` directly on finite group presentations without appealing to
holonomy faithfulness, number fields, or floating-point arithmetic, together with exact SnapPy
presentations for the negative entries of the first 114 Hodgson-Weeks closed orientable hyperbolic
3-manifold census groups.

## Architecture

Every manifold `M` is represented by its exact combinatorial census presentation
`PresGroup R := PresentedGroup (relSet R)` on `Fin 2`. Three certificate strata share one unified
soundness theorem `NonUPCert.sound`:

1. **Stratum N1a (`NonUPCert.involution`)**: a single positive cyclic relation
   `∏ (u^{pᵢ} * s) = 1`, a presentation endomorphism `τ` with `τ(u) = u⁻¹` and `τ(s) = s`
   (certified by relator-rewriting scripts), and a modular `SL₂(ℤ/mℤ)` representation witnessing
   `u ≠ 1` and `s ≠ 1`.
2. **Stratum N1b (`NonUPCert.twoMonoid`)**: a two-monoid pair `(u, s)` with positive and negative
   cyclic relations `∏ (u^{pᵢ} * s) = 1` and `∏ (u^{-qⱼ} * s) = 1` certified by two rewrite
   scripts, plus a modular `SL₂(ℤ/mℤ)` check that `u ≠ 1` and `s ≠ 1`.
3. **Stratum N2 (`NonUPCert.witnessTable`)**: finite nonempty word lists `A, B` sorted in strictly
   increasing lexicographic order under a verified modular homomorphism
   `φ : PresGroup R →* SL₂(ℤ/mℤ)` (giving `O(|A| + |B|)` distinctness), a deduplicated dictionary
   `idDict` of trivial words with relator-rewriting scripts, and a partner entry
   `(i', j', dictIdx, rot, inv)` per cell `(i, j)` matching the cyclic reduction of
   `A[i] ++ B[j] ++ B[j']⁻¹ ++ A[i']⁻¹` against a rotated (optionally inverted) dictionary word.
-/

@[expose] public section

namespace Classify

/-! ### Section 1: Exact `PresentedGroup` words and reductions -/

/-- A word on `n` generators, matching `FreeGroup.mk` (`true` = generator, `false` = inverse). -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- Formal inverse of a word. -/
def wordInv {n : ℕ} (w : Word n) : Word n :=
  (w.map fun l ↦ (l.1, !l.2)).reverse

/-- Prepend one letter while canceling an adjacent inverse pair. -/
def freeReduceStep {n : ℕ} (l : Fin n × Bool) : Word n → Word n
  | [] => [l]
  | k :: rest => if k.1 == l.1 && k.2 == !l.2 then rest else l :: k :: rest

/-- Free reduction of a word by canceling adjacent inverse pairs. -/
def freeReduce {n : ℕ} : Word n → Word n
  | [] => []
  | l :: rest => freeReduceStep l (freeReduce rest)

/-- Peel matching inverse letters from the two ends of a freely reduced word. -/
def cyclicReduceAux {n : ℕ} : ℕ → Word n → Word n
  | 0, w => w
  | fuel + 1, w =>
    match w with
    | a :: rest =>
      match rest.reverse with
      | b :: midRev =>
        if a.1 == b.1 && a.2 == !b.2 then
          cyclicReduceAux fuel midRev.reverse
        else w
      | [] => w
    | [] => []

/-- Free reduction followed by cyclic reduction. -/
def cyclicReduce {n : ℕ} (w : Word n) : Word n :=
  let r := freeReduce w
  cyclicReduceAux r.length r

/-- Cyclic left rotation of a word by `k` positions. -/
def rotateWord {n : ℕ} (w : Word n) (k : ℕ) : Word n :=
  if w.isEmpty then []
  else
    let k' := k % w.length
    w.drop k' ++ w.take k'

/-- Repeat a word `p` times. -/
def repeatWord {n : ℕ} (w : Word n) : ℕ → Word n
  | 0 => []
  | p + 1 => w ++ repeatWord w p

/-- Substitute each generator `i : Fin n` by `imgs[i]` (and its inverse by `wordInv imgs[i]`). -/
def substWord {n : ℕ} (imgs : List (Word n)) (w : Word n) : Word n :=
  w.flatMap fun l ↦
    let img := imgs.getD l.1.1 []
    if l.2 then img else wordInv img

/-- Positive cyclic relation word `∏ (u^{pᵢ} * s)`. -/
def posRelWord {n : ℕ} (u s : Word n) (ps : List ℕ) : Word n :=
  ps.flatMap fun p ↦ repeatWord u p ++ s

/-- Negative cyclic relation word `∏ (u^{-qⱼ} * s)`. -/
def negRelWord {n : ℕ} (u s : Word n) (qs : List ℕ) : Word n :=
  qs.flatMap fun q ↦ repeatWord (wordInv u) q ++ s

/-- Relator set in `FreeGroup (Fin n)` associated with a finite relator list `R`. -/
def relSet {n : ℕ} (R : List (Word n)) : Set (FreeGroup (Fin n)) :=
  {g | ∃ w ∈ R, g = FreeGroup.mk w}

/-- The exact Mathlib `PresentedGroup` defined by the finite relator list `R`. -/
abbrev PresGroup {n : ℕ} (R : List (Word n)) := PresentedGroup (relSet R)

/-- Canonical evaluation of a word into `PresGroup R`. -/
def evalWord {n : ℕ} (R : List (Word n)) (w : Word n) : PresGroup R :=
  PresentedGroup.mk (relSet R) (FreeGroup.mk w)

/-! ### Section 2: Relator-rewriting script checker -/

/-- One atomic relator insertion step at position `pos` using relator `relIdx` (optionally inverted
and cyclically rotated by `rot`), followed by free reduction. -/
structure RewriteStep where
  /-- Insertion index in the current word (`0 ≤ pos ≤ cur.length`). -/
  pos : ℕ
  /-- Index into the relator list `R`. -/
  relIdx : ℕ
  /-- Cyclic left-rotation offset applied to the (possibly inverted) relator. -/
  rot : ℕ
  /-- If `true`, invert the relator before rotating and inserting. -/
  inv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A finite sequence of relator insertions proving a word is trivial in `PresGroup R`. -/
abbrev RewriteScript := List RewriteStep

/-- Apply one relator-insertion step and freely reduce the resulting word. -/
def applyStep {n : ℕ} (R : List (Word n)) (cur : Word n) (st : RewriteStep) : Option (Word n) :=
  match R[st.relIdx]? with
  | none => none
  | some r =>
    if st.pos ≤ cur.length then
      let r' := rotateWord (if st.inv then wordInv r else r) st.rot
      some (freeReduce (cur.take st.pos ++ r' ++ cur.drop st.pos))
    else none

/-- Check that applying `sc` to `freeReduce w` reduces to the empty word `[]`. -/
def checkTrivial {n : ℕ} (R : List (Word n)) (w : Word n) (sc : RewriteScript) : Bool :=
  match sc.foldlM (applyStep R) (freeReduce w) with
  | some [] => true
  | _ => false

/-! ### Section 3: Modular `SL₂(ℤ/mℤ)` distinctness checker -/

/-- A `2 × 2` matrix over `ℤ/mℤ` represented by four canonical natural residues. -/
structure Mat2Mod where
  /-- Top-left entry. -/
  a : ℕ
  /-- Top-right entry. -/
  b : ℕ
  /-- Bottom-left entry. -/
  c : ℕ
  /-- Bottom-right entry. -/
  d : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The `2 × 2` identity matrix modulo `m`. -/
def idMat (m : ℕ) : Mat2Mod :=
  ⟨1 % m, 0, 0, 1 % m⟩

/-- Multiplication of `2 × 2` matrices modulo `m`. -/
def matMulMod (m : ℕ) (M N : Mat2Mod) : Mat2Mod :=
  ⟨(M.a * N.a + M.b * N.c) % m,
   (M.a * N.b + M.b * N.d) % m,
   (M.c * N.a + M.d * N.c) % m,
   (M.c * N.b + M.d * N.d) % m⟩

/-- Inverse of a determinant-`1` matrix modulo `m`. -/
def matInvMod (m : ℕ) (M : Mat2Mod) : Mat2Mod :=
  ⟨M.d % m, (m - M.b % m) % m, (m - M.c % m) % m, M.a % m⟩

/-- Check whether `M` has determinant `1` modulo `m`. -/
def isDetOne (m : ℕ) (M : Mat2Mod) : Bool :=
  (M.a * M.d) % m == (M.b * M.c + 1) % m

/-- Strict lexicographic ordering on `Mat2Mod` for `O(|A|)` sorted distinctness checks. -/
def matLt (M N : Mat2Mod) : Bool :=
  if M.a != N.a then M.a < N.a
  else if M.b != N.b then M.b < N.b
  else if M.c != N.c then M.c < N.c
  else M.d < N.d

/-- Embed a `Mat2Mod` into `Matrix (Fin 2) (Fin 2) (ZMod m)`. -/
def matToZMod (m : ℕ) (M : Mat2Mod) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![(M.a : ZMod m), (M.b : ZMod m); (M.c : ZMod m), (M.d : ZMod m)]

/-- Generator images defining a candidate homomorphism `PresGroup R →* SL₂(ℤ/mℤ)`. -/
structure SL2ModRep (n : ℕ) where
  /-- Modulus `m ≥ 2`. -/
  modulus : ℕ
  /-- Generator matrices in `SL₂(ℤ/mℤ)`. -/
  gens : List Mat2Mod
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a word under a modular `SL₂(ℤ/mℤ)` representation. -/
def evalMat {n : ℕ} (rep : SL2ModRep n) (w : Word n) : Mat2Mod :=
  let m := rep.modulus
  w.foldl (fun acc l ↦
    let g := rep.gens.getD l.1.1 (idMat m)
    matMulMod m acc (if l.2 then g else matInvMod m g)) (idMat m)

/-- Verify that `rep` defines a valid homomorphism `PresGroup R →* SL₂(ℤ/mℤ)`. -/
def checkRep {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n) : Bool :=
  let m := rep.modulus
  decide (2 ≤ m) &&
  (rep.gens.length == n) &&
  rep.gens.all (isDetOne m) &&
  R.all (fun r ↦ evalMat rep r == idMat m)

/-- Check that a list of modular matrices is strictly increasing in lexicographic order. -/
def isStrictlySortedList : List Mat2Mod → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => matLt x y && isStrictlySortedList (y :: rest)

/-- Verify that the images of `ws` under `evalMat rep` are strictly increasing (hence distinct). -/
def isStrictlySortedMat {n : ℕ} (rep : SL2ModRep n) (ws : List (Word n)) : Bool :=
  isStrictlySortedList (ws.map (evalMat rep))

/-! ### Section 4: Unified reusable non-UP certificate checker -/

/-- One cell partner entry in a compressed witness-table certificate. -/
structure PartnerEntry where
  /-- Partner row index `i' < A.length`. -/
  row : ℕ
  /-- Partner column index `j' < B.length`. -/
  col : ℕ
  /-- Index into `idDict` whose proved identity word matches the cyclic collision word. -/
  dictIdx : ℕ
  /-- Cyclic left-rotation offset applied to the dictionary word. -/
  rot : ℕ
  /-- If `true`, invert the dictionary word before rotating. -/
  inv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Unified non-`UniqueProds` certificate for `PresGroup R`, covering Strata N1a, N1b, and N2. -/
inductive NonUPCert (n : ℕ) where
  /-- Stratum N1a: single positive relation plus presentation endomorphism `τ` with
  `τ(u) = u⁻¹` and `τ(s) = s`. -/
  | involution
      (rep : SL2ModRep n)
      (u s : Word n)
      (tauImgs : List (Word n))
      (tauRelScripts : List RewriteScript)
      (tauUScript : RewriteScript)
      (tauSScript : RewriteScript)
      (ps : List ℕ)
      (posScript : RewriteScript)
  /-- Stratum N1b: two-monoid pair `(u, s)` with positive and negative cyclic relations. -/
  | twoMonoid
      (rep : SL2ModRep n)
      (u s : Word n)
      (ps qs : List ℕ)
      (posScript : RewriteScript)
      (negScript : RewriteScript)
  /-- Stratum N2: witness table `(A, B)` with sorted `SL₂(ℤ/mℤ)` distinctness, deduplicated
  identity-word dictionary `idDict`, and per-cell partner references. -/
  | witnessTable
      (rep : SL2ModRep n)
      (A B : List (Word n))
      (idDict : List (Word n × RewriteScript))
      (partners : List (List PartnerEntry))
  deriving DecidableEq, Repr

/-- Check a single cell `(i, j)` against its `PartnerEntry` and the proved dictionary `idDict`. -/
def checkPartnerCell {n : ℕ} (A B : List (Word n)) (idDict : List (Word n × RewriteScript))
    (i : ℕ) (ai : Word n) (j : ℕ) (bj : Word n) (pe : PartnerEntry) : Bool :=
  (pe.row != i || pe.col != j) &&
  match A[pe.row]?, B[pe.col]?, idDict[pe.dictIdx]? with
  | some ai', some bj', some (dw, _) =>
    let cw := cyclicReduce (ai ++ bj ++ wordInv bj' ++ wordInv ai')
    let target := rotateWord (if pe.inv then wordInv dw else dw) pe.rot
    cw == target
  | _, _, _ => false

/-- Computable verifier for `NonUPCert n` against relator list `R`. -/
def NonUPCert.check {n : ℕ} (R : List (Word n)) : NonUPCert n → Bool
  | .involution rep u s tauImgs tauRelScripts tauUScript tauSScript ps posScript =>
    checkRep R rep &&
    (evalMat rep u != idMat rep.modulus) &&
    (evalMat rep s != idMat rep.modulus) &&
    (tauImgs.length == n) &&
    (tauRelScripts.length == R.length) &&
    (R.zip tauRelScripts).all (fun p ↦ checkTrivial R (substWord tauImgs p.1) p.2) &&
    checkTrivial R (substWord tauImgs u ++ u) tauUScript &&
    checkTrivial R (substWord tauImgs s ++ wordInv s) tauSScript &&
    !ps.isEmpty &&
    ps.all (fun p ↦ decide (1 ≤ p)) &&
    checkTrivial R (posRelWord u s ps) posScript
  | .twoMonoid rep u s ps qs posScript negScript =>
    checkRep R rep &&
    (evalMat rep u != idMat rep.modulus) &&
    (evalMat rep s != idMat rep.modulus) &&
    !ps.isEmpty &&
    !qs.isEmpty &&
    ps.all (fun p ↦ decide (1 ≤ p)) &&
    qs.all (fun q ↦ decide (1 ≤ q)) &&
    checkTrivial R (posRelWord u s ps) posScript &&
    checkTrivial R (negRelWord u s qs) negScript
  | .witnessTable rep A B idDict partners =>
    checkRep R rep &&
    !A.isEmpty &&
    !B.isEmpty &&
    isStrictlySortedMat rep A &&
    isStrictlySortedMat rep B &&
    idDict.all (fun p ↦ checkTrivial R p.1 p.2) &&
    (partners.length == A.length) &&
    (A.zipIdx.zip partners).all fun ((ai, i), rowEntries) ↦
      (rowEntries.length == B.length) &&
      (B.zipIdx.zip rowEntries).all fun ((bj, j), pe) ↦
        checkPartnerCell A B idDict i ai j bj pe

/-! ### Section 6: Exact Hodgson-Weeks closed census presentations and per-family statements -/

/-- Generator `a` in a 2-generator census presentation. -/
abbrev g0 : Fin 2 × Bool := (⟨0, by decide⟩, true)
/-- Inverse generator `a⁻¹` in a 2-generator census presentation. -/
abbrev G0 : Fin 2 × Bool := (⟨0, by decide⟩, false)
/-- Generator `b` in a 2-generator census presentation. -/
abbrev g1 : Fin 2 × Bool := (⟨1, by decide⟩, true)
/-- Inverse generator `b⁻¹` in a 2-generator census presentation. -/
abbrev G1 : Fin 2 × Bool := (⟨1, by decide⟩, false)

/-- Exact SnapPy census presentation for ID 0 `m003(-3,1)` (N2_witnessTable). -/
def relsM0 : List (Word 2) :=
  [[g0, g0, g1, g1, g0, g0, G1, g0, G1],
   [g0, g0, g1, g1, G0, g1, G0, g1, g1]]

/-- Presented group for census entry ID 0 `m003(-3,1)`. -/
abbrev CensusGroup0 := PresGroup relsM0

/-- Exact SnapPy census presentation for ID 2 `m007(3,1)` (N2_witnessTable). -/
def relsM2 : List (Word 2) :=
  [[g0, g0, g1, g1, G0, G1, G0, g1, g1],
   [g0, G1, g0, G1, g0, g1, g0, g0, g0, g1]]

/-- Presented group for census entry ID 2 `m007(3,1)`. -/
abbrev CensusGroup2 := PresGroup relsM2

/-- Exact SnapPy census presentation for ID 3 `m003(-4,3)` (N2_witnessTable). -/
def relsM3 : List (Word 2) :=
  [[g0, g1, g0, g1, G0, g1, g1, G0, g1],
   [g0, g0, g1, G0, g1, g0, g0, g1, G0, g1, g0, g0, g1, G0, g1, g0, g0, G1]]

/-- Presented group for census entry ID 3 `m003(-4,3)`. -/
abbrev CensusGroup3 := PresGroup relsM3

/-- Exact SnapPy census presentation for ID 8 `m003(-4,1)` (N2_witnessTable). -/
def relsM8 : List (Word 2) :=
  [[g0, g1, g0, g1, G0, g1, g1, G0, g1],
   [g0, g0, G1, g0, g0, G1, g0, g0, G1, g0, g0, g1, G0, g1]]

/-- Presented group for census entry ID 8 `m003(-4,1)`. -/
abbrev CensusGroup8 := PresGroup relsM8

/-- Exact SnapPy census presentation for ID 12 `m003(-5,3)` (N2_witnessTable). -/
def relsM12 : List (Word 2) :=
  [[g0, g1, g0, g1, G0, g1, g1, G0, g1],
   [g0, g0, g1, G0, g1, g0, g0, G1, g0, g0, g1, G0, g1, g0, g0, G1, g0, g0, g1, G0, g1]]

/-- Presented group for census entry ID 12 `m003(-5,3)`. -/
abbrev CensusGroup12 := PresGroup relsM12

/-- Exact SnapPy census presentation for ID 13 `m007(1,2)` (N2_witnessTable). -/
def relsM13 : List (Word 2) :=
  [[g0, g0, g1, g1, G0, G1, G0, g1, g1],
   [g0, g0, g0, g1, g1, g1, g0, g0, g0, g1, g0, g1]]

/-- Presented group for census entry ID 13 `m007(1,2)`. -/
abbrev CensusGroup13 := PresGroup relsM13

/-- Exact SnapPy census presentation for ID 16 `m006(3,1)` (N2_witnessTable). -/
def relsM16 : List (Word 2) :=
  [[g0, g1, g0, g0, g1, g0, g1, g0, g0, g1, g0, g1, G0, G1, G0, g1],
   [g0, G1, G1, G1, g0, g1, g0, g0, g0, g1]]

/-- Presented group for census entry ID 16 `m006(3,1)`. -/
abbrev CensusGroup16 := PresGroup relsM16

/-- Exact SnapPy census presentation for ID 17 `m003(-5,4)` (N2_witnessTable). -/
def relsM17 : List (Word 2) :=
  [[g0, g1, g0, g1, G0, g1, g1, G0, g1],
   [g0, g0, g1, G0, g1, g0, g0, g1, G0, g1, g0, g0, g1, G0, g1, g0, g0, G1, g0, g0, g1, G0,
    g1]]

/-- Presented group for census entry ID 17 `m003(-5,4)`. -/
abbrev CensusGroup17 := PresGroup relsM17

/-- Exact SnapPy census presentation for ID 22 `m010(-2,3)` (N2_witnessTable). -/
def relsM22 : List (Word 2) :=
  [[g0, g1, g0, G1, g0, g0, g0, G1, g0, g1],
   [g0, g1, g1, G0, G0, g1, g1, g0, G1, g0, g1, g1, g0, G1]]

/-- Presented group for census entry ID 22 `m010(-2,3)`. -/
abbrev CensusGroup22 := PresGroup relsM22

/-- Exact SnapPy census presentation for ID 25 `m006(1,3)` (N2_witnessTable). -/
def relsM25 : List (Word 2) :=
  [[g0, g0, g1, g1, G0, g1, G0, g1, g1],
   [g0, g0, g0, g1, g0, g0, g0, g1, g0, g0, g0, G1, g0, G1]]

/-- Presented group for census entry ID 25 `m006(1,3)`. -/
abbrev CensusGroup25 := PresGroup relsM25

/-- Exact SnapPy census presentation for ID 28 `m016(-3,2)` (N2_witnessTable). -/
def relsM28 : List (Word 2) :=
  [[g0, g0, g1, g0, g0, g1, g1, G0, g1, g1],
   [g0, G1, G1, g0, g1, g0, g0, g1, g0, G1, G1, g0, G1]]

/-- Presented group for census entry ID 28 `m016(-3,2)`. -/
abbrev CensusGroup28 := PresGroup relsM28

/-- Exact SnapPy census presentation for ID 30 `m006(-1,3)` (N2_witnessTable). -/
def relsM30 : List (Word 2) :=
  [[g0, g0, g1, g1, G0, g1, G0, g1, g1],
   [g0, G1, G1, g0, g1, g0, g0, g0, g1, g0, g0, g0, g1]]

/-- Presented group for census entry ID 30 `m006(-1,3)`. -/
abbrev CensusGroup30 := PresGroup relsM30

/-- Exact SnapPy census presentation for ID 31 `m017(-3,2)` (N2_witnessTable). -/
def relsM31 : List (Word 2) :=
  [[g0, g0, g1, g1, g1, g0, g0, g1, g1, g0, g0, g0, g1, g1],
   [g0, g0, g1, g1, G0, G0, G1, G1, G0, G0, g1, g1, g0, g0, g1, g1, g1, g1, g1]]

/-- Presented group for census entry ID 31 `m017(-3,2)`. -/
abbrev CensusGroup31 := PresGroup relsM31

/-- Exact SnapPy census presentation for ID 32 `m006(3,2)` (N2_witnessTable). -/
def relsM32 : List (Word 2) :=
  [[g0, g0, g1, g1, G0, g1, G0, g1, g1],
   [g0, g0, g1, g1, g0, g0, G1, g0, G1, g0, g0, g0, G1, g0, G1]]

/-- Presented group for census entry ID 32 `m006(3,2)`. -/
abbrev CensusGroup32 := PresGroup relsM32

/-- Exact SnapPy census presentation for ID 46 `m016(-2,3)` (N1b_twoMonoid). -/
def relsM46 : List (Word 2) :=
  [[g0, g1, g1, G0, G0, g1, G0, G0, g1, g1],
   [g0, g1, g1, g0, g1, g0, g0, g0, g1, g0, g1, g1, g0, g1]]

/-- Presented group for census entry ID 46 `m016(-2,3)`. -/
abbrev CensusGroup46 := PresGroup relsM46

/-- Exact SnapPy census presentation for ID 50 `m010(4,1)` (N2_witnessTable). -/
def relsM50 : List (Word 2) :=
  [[g0, g1, g0, g0, g0, g0, g1, g0, G1, G1],
   [g0, g0, g0, g1, g1, G0, g1, G0, g1, G0, g1, g1]]

/-- Presented group for census entry ID 50 `m010(4,1)`. -/
abbrev CensusGroup50 := PresGroup relsM50

/-- Exact SnapPy census presentation for ID 52 `m010(3,2)` (N2_witnessTable). -/
def relsM52 : List (Word 2) :=
  [[g0, g1, g0, g0, g0, g0, g1, g0, G1, G1],
   [g0, g0, g0, g1, g1, g1, g0, g0, g0, g1, g1, G0, g1, g1]]

/-- Presented group for census entry ID 52 `m010(3,2)`. -/
abbrev CensusGroup52 := PresGroup relsM52

/-- Exact SnapPy census presentation for ID 68 `m011(-2,3)` (N2_witnessTable). -/
def relsM68 : List (Word 2) :=
  [[g0, g0, g0, g1, G0, g1, g1, g1, G0, g1],
   [g0, g0, g0, g1, g0, g0, g0, G1, G1, g0, g0, g0, g0, G1, G1]]

/-- Presented group for census entry ID 68 `m011(-2,3)`. -/
abbrev CensusGroup68 := PresGroup relsM68

/-- Exact SnapPy census presentation for ID 74 `m011(-3,2)` (N2_witnessTable). -/
def relsM74 : List (Word 2) :=
  [[g0, g1, g1, g1, g0, g1, G0, G0, G0, g1],
   [g0, g0, g0, g0, g1, g1, g0, g1, g0, g1, g1, g0, g0, g0, g0, g1, g1]]

/-- Presented group for census entry ID 74 `m011(-3,2)`. -/
abbrev CensusGroup74 := PresGroup relsM74

/-- Exact SnapPy census presentation for ID 85 `m011(-1,4)` (N2_witnessTable). -/
def relsM85 : List (Word 2) :=
  [[g0, g0, g0, g1, G0, g1, g1, g1, G0, g1],
   [g0, g0, g0, g1, g0, g0, g1, g0, g0, g1, g0, g0, g0, G1, G1]]

/-- Presented group for census entry ID 85 `m011(-1,4)`. -/
abbrev CensusGroup85 := PresGroup relsM85

/-- Exact SnapPy census presentation for ID 91 `m017(-5,1)` (N2_witnessTable). -/
def relsM91 : List (Word 2) :=
  [[g0, g0, g0, g1, g1, g0, g0, g1, g1, g1, g0, g0, g1, g1],
   [g0, g0, g1, g1, g0, g0, g1, g0, g0, g1, g1, g0, g0, g1, g0, g0, g1, g1, g0, g0, g1, g0,
    g0, g1, g1, g0, g0, G1, G1, G0, G0, G1, G1]]

/-- Presented group for census entry ID 91 `m017(-5,1)`. -/
abbrev CensusGroup91 := PresGroup relsM91

/-- Exact SnapPy census presentation for ID 95 `m016(-4,3)` (N2_witnessTable). -/
def relsM95 : List (Word 2) :=
  [[g0, g1, g1, G0, G0, g1, G0, G0, g1, g1],
   [g0, g1, g1, g0, G1, g0, g0, G1, g0, g1, g1, g0, g1, g0, g1, g1, g0, g1]]

/-- Presented group for census entry ID 95 `m016(-4,3)`. -/
abbrev CensusGroup95 := PresGroup relsM95

/-- Exact SnapPy census presentation for ID 96 `m017(-4,3)` (N1a_involution). -/
def relsM96 : List (Word 2) :=
  [[g0, g0, g1, g1, g1, g0, g0, g1, g1, g0, g0, g0, g1, g1],
   [g0, g0, g1, g1, G0, G0, G1, G1, G0, G0, g1, g1, g0, g0, g1, g1, g1, g1, g1, g0, g0, g1,
    g1, g1, g1, g1]]

/-- Presented group for census entry ID 96 `m017(-4,3)`. -/
abbrev CensusGroup96 := PresGroup relsM96

/-- Exact SnapPy census presentation for ID 104 `m149(1,2)` (N2_witnessTable). -/
def relsM104 : List (Word 2) :=
  [[g0, g1, G0, G0, g1, g1, G0, G0, G0, g1, g1, G0, G0, g1],
   [g0, G1, G1, g0, g0, G1, G1, g0, g1, g0, G1, g0, g1]]

/-- Presented group for census entry ID 104 `m149(1,2)`. -/
abbrev CensusGroup104 := PresGroup relsM104

/-- Exact SnapPy census presentation for ID 107 `m019(3,4)` (N2_witnessTable). -/
def relsM107 : List (Word 2) :=
  [[g0, g1, g1, g0, g1, G0, G0, g1, G0, G0, g1],
   [g0, g1, g1, g1, g0, g1, g1, g0, g0, g0, g1, g1, g0, g1, g1, g1]]

/-- Presented group for census entry ID 107 `m019(3,4)`. -/
abbrev CensusGroup107 := PresGroup relsM107

end Classify
