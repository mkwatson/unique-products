module
public import Order.Hyperbolic3.M036.MovePoolBase

/-!
# Cluster-tree data structures, `V₄(fullRoot)` filter verifier, and `ClusterTree` bound verifier (`MovePoolEngine`)

Defines `MoveEntry`, `ClusterTree`, and the pure-kernel checkers + soundness proofs:
1. `checkFilterSubTree`: certifies every `v ∈ V₄(fullRoot) \ {1}` either has `F(evalDiag v) > 200`
   or lies in the 31,234-element `baseRoot` `RepTree8`.
2. `checkAlphaCoverSubTree`: certifies every `v ∈ baseRoot` either has `F_α(evalDiag v) > 112`
   or appears as a leaf in one of the `(rg, fb)` `ClusterTree`s for `α`.
3. `checkClusterNode`: certifies every leaf `MoveEntry` matches `evalMat32` / `trSq` / `upper` /
   `lower` / `m0..m7`, and every internal node `(minF, maxU10, u₀, a10, b10)` soundly bounds
   all moves in its subtree.
-/

@[expose] public section
namespace M036.MovePoolEngine

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Sym M036.Faithful M036.FullBase M036.FullPool M036.CoverBase
open M036.SharpBounds M036.CoverGeom M036.CoverPrune M036.MovePoolBase

/-! ## Part 1: Kernel-reducible `isqrt` helpers and exact `α` specifications -/

def isqrtInit (n : Nat) : Nat :=
  if n < 18446744073709551616 then
    if n < 4294967296 then
      if n < 65536 then 256 else 65536
    else
      if n < 281474976710656 then 16777216 else 4294967296
  else
    if n < 79228162514264337593543950336 then
      if n < 1208925819614629174706176 then 1099511627776 else 281474976710656
    else
      if n < 340282366920938463463374607431768211456 then 18446744073709551616 else n

def isqrtNewton (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
    let x' := (x + n / x) / 2
    if x' < x then isqrtNewton n k x' else x

@[inline] def isqrtNat (n : Nat) : Nat :=
  if n ≤ 1 then n else isqrtNewton n 24 (isqrtInit n)

@[inline] def isqrtLo (n : Int) : Int :=
  if n ≤ 0 then 0
  else
    let m := n.toNat
    let s := isqrtNat m
    if s * s ≤ m then (s : Int) else 0

@[inline] def isqrtHi (n : Int) : Int :=
  if n ≤ 0 then 0
  else
    let m := n.toNat
    let s := isqrtNat m
    if m ≤ s * s then (s : Int)
    else if m ≤ (s + 1) * (s + 1) then ((s + 1 : Nat) : Int)
    else (m : Int)

lemma isqrtLo_nonneg (n : Int) : 0 ≤ isqrtLo n := by
  unfold isqrtLo
  split_ifs
  · omega
  · dsimp only; split_ifs <;> omega

lemma isqrtLo_sq_le {n : Int} (hn : 0 ≤ n) : isqrtLo n * isqrtLo n ≤ n := by
  unfold isqrtLo
  split_ifs with h
  · omega
  · dsimp only
    have htn : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
    split_ifs with hs
    · have h1 : ((isqrtNat n.toNat : Int) * (isqrtNat n.toNat : Int)) ≤ (n.toNat : Int) := by
        exact_mod_cast hs
      omega
    · omega

lemma isqrtHi_nonneg (n : Int) : 0 ≤ isqrtHi n := by
  unfold isqrtHi
  split_ifs
  · omega
  · dsimp only; split_ifs <;> omega

lemma le_isqrtHi_sq {n : Int} (hn : 0 ≤ n) : n ≤ isqrtHi n * isqrtHi n := by
  unfold isqrtHi
  have htn : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  split_ifs with h1
  · omega
  · dsimp only
    split_ifs with h2 h3
    · have hle : (n.toNat : Int) ≤ (isqrtNat n.toNat : Int) * (isqrtNat n.toNat : Int) := by
        exact_mod_cast h2
      omega
    · have hle : (n.toNat : Int) ≤
          ((isqrtNat n.toNat + 1 : Nat) : Int) * ((isqrtNat n.toNat + 1 : Nat) : Int) := by
        exact_mod_cast h3
      omega
    · have hle : (n.toNat : Int) ≤ (n.toNat : Int) * (n.toNat : Int) := by
        exact_mod_cast Nat.le_mul_self n.toNat
      omega

def alphaNum : Fin 4 → Int
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 4

def alphaDen : Fin 4 → Int
  | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 3

noncomputable def alphaVal (k : Fin 4) : ℝ :=
  Real.sqrt ((alphaNum k : ℝ) / (alphaDen k : ℝ))

lemma alphaNum_pos (k : Fin 4) : 0 < alphaNum k := by fin_cases k <;> decide
lemma alphaDen_pos (k : Fin 4) : 0 < alphaDen k := by fin_cases k <;> decide

lemma alphaVal_pos (k : Fin 4) : 0 < alphaVal k := by
  unfold alphaVal
  apply Real.sqrt_pos.mpr
  exact div_pos (by exact_mod_cast alphaNum_pos k) (by exact_mod_cast alphaDen_pos k)

lemma alphaVal_sq (k : Fin 4) : (alphaVal k) ^ 2 = (alphaNum k : ℝ) / (alphaDen k : ℝ) := by
  unfold alphaVal
  exact Real.sq_sqrt (div_nonneg (by exact_mod_cast (alphaNum_pos k).le)
    (by exact_mod_cast (alphaDen_pos k).le))

lemma alphaVal_bounds (k : Fin 4) :
    5 / 6 ≤ (alphaVal k) ^ 2 ∧ (alphaVal k) ^ 2 ≤ 4 / 3 := by
  rw [alphaVal_sq]
  fin_cases k <;> simp [alphaNum, alphaDen] <;> norm_num

lemma alphaRatio_bounds (k : Fin 4) :
    (alphaNum k : ℝ) ≤ 2 * (alphaDen k : ℝ) ∧ (alphaDen k : ℝ) ≤ 2 * (alphaNum k : ℝ) := by
  fin_cases k <;> simp [alphaNum, alphaDen] <;> norm_num

/-- Exact integer squared-trace thresholds for the 6 discrete Eisenstein trace rings. -/
def ringTrSq : Fin 6 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 13 | ⟨4, _⟩ => 16 | ⟨5, _⟩ => 19

/-! ## Part 2: `MoveEntry` and `ClusterTree` definitions and checkers -/

structure MoveEntry where
  id : Nat
  packedV : Nat
  trSq : Nat
  lower : Int
  upper : Int
  upper10 : Nat
  row1First : Bool
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat
  m7 : Nat
  mat : FMat
  deriving DecidableEq

inductive ClusterTree where
  | empty
  | leaf (e : MoveEntry)
  | node2 (minF : Int) (maxU10 : Nat) (v1r v1i v2r v2i a10 b10 : Nat)
          (c0 c1 : ClusterTree)
  | node4 (minF : Int) (maxU10 : Nat) (v1r v1i v2r v2i a10 b10 : Nat)
          (c0 c1 c2 c3 : ClusterTree)

def fmatRaw (g : FMat) : Int := g.a.raw + g.b.raw + g.c.raw + g.d.raw

def checkQuant10 (m : Nat) (g : Int) : Bool :=
  let diff := ((m : Int) - 32768) * S32 - 1024 * g
  decide (|diff| ≤ 3 * S32 / 4)

def checkMoveEntry (num den : Int) (minTrSq : Nat) (e : MoveEntry) : Bool :=
  let v := unpackV e.packedV
  let g := evalMat32 num den v
  let sLo := isqrtLo (fmatRaw g)
  let sHi := isqrtHi (fmatRaw g)
  let loS := if 4 < sLo then sLo - 4 else 0
  decide (l1NormFour v ≤ 100) &&
  decide (e.mat = g) &&
  decide ((e.trSq : Int) = trSq v) &&
  decide (minTrSq ≤ e.trSq) &&
  decide (e.lower * S32 ≤ loS * loS) &&
  decide (sHi + 4 ≤ e.upper) &&
  decide (e.upper * 1024 ≤ (e.upper10 : Int) * S32) &&
  checkQuant10 e.m0 g.a.x && checkQuant10 e.m1 g.a.y &&
  checkQuant10 e.m2 g.b.x && checkQuant10 e.m3 g.b.y &&
  checkQuant10 e.m4 g.c.x && checkQuant10 e.m5 g.c.y &&
  checkQuant10 e.m6 g.d.x && checkQuant10 e.m7 g.d.y

def checkUnitU0 (v1r v1i v2r v2i : Nat) : Bool :=
  let d1r : Int := (v1r : Int) - 1024
  let d1i : Int := (v1i : Int) - 1024
  let d2r : Int := (v2r : Int) - 1024
  let d2i : Int := (v2i : Int) - 1024
  let sq := d1r * d1r + d1i * d1i + d2r * d2r + d2i * d2i
  decide (0 < sq ∧ sq ≤ 1048576)

def fvOfU0 (v1r v1i v2r v2i : Nat) : FV :=
  ⟨⟨((v1r : Int) - 1024) * 4194304, ((v1i : Int) - 1024) * 4194304⟩,
   ⟨((v2r : Int) - 1024) * 4194304, ((v2i : Int) - 1024) * 4194304⟩⟩

def fvOfPerpU0 (v1r v1i v2r v2i : Nat) : FV :=
  ⟨⟨((v2r : Int) - 1024) * 4194304, -(((v2i : Int) - 1024) * 4194304)⟩,
   ⟨-(((v1r : Int) - 1024) * 4194304), ((v1i : Int) - 1024) * 4194304⟩⟩

def checkAncBound (e : MoveEntry)
    (minF : Int) (maxU10 v1r v1i v2r v2i a10 b10 : Nat) : Bool :=
  decide (minF ≤ e.lower) &&
  decide (e.upper10 ≤ maxU10) &&
  let mp := e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)
  let mv := e.mat.apply (fvOfU0 v1r v1i v2r v2i)
  decide ((a10 : Int) * 4194304 + 6 ≤ isqrtLo mp.raw) &&
  decide (isqrtHi mv.raw + 6 ≤ (b10 : Int) * 4194304)

def checkClusterNode (num den : Int) (minTrSq : Nat)
    (ancs : List (Int × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : ClusterTree → Bool
  | .empty => true
  | .leaf e =>
      checkMoveEntry num den minTrSq e &&
      ancs.all fun (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10) =>
        checkAncBound e minF maxU10 v1r v1i v2r v2i a10 b10
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      checkUnitU0 v1r v1i v2r v2i &&
      let ancs' := (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10) :: ancs
      checkClusterNode num den minTrSq ancs' c0 &&
      checkClusterNode num den minTrSq ancs' c1
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      checkUnitU0 v1r v1i v2r v2i &&
      let ancs' := (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10) :: ancs
      checkClusterNode num den minTrSq ancs' c0 &&
      checkClusterNode num den minTrSq ancs' c1 &&
      checkClusterNode num den minTrSq ancs' c2 &&
      checkClusterNode num den minTrSq ancs' c3

/-! ## Part 3: Filter and α-coverage lockstep DFS checkers -/

def idFour : Five.Four ℤ := ((1, 0), (0, 0), (0, 0), (0, 0))

def checkFilterCode (baseRoot : RepTree8) (v : Five.Four ℤ) (code : Nat) : Bool :=
  if code == 0 then
    decide (v = idFour) || fExceeds200 v
  else
    match getRep8 (code - 1) baseRoot with
    | none => false
    | some u => decide (v = u)

def checkFilterOrbit (baseRoot : RepTree8) (p : Nat) (packed : Nat) : Bool :=
  let u := unpackV p
  let c0 := packed % 65536
  let p1 := packed / 65536
  let c1 := p1 % 65536
  let p2 := p1 / 65536
  let c2 := p2 % 65536
  let c3 := p2 / 65536
  checkFilterCode baseRoot u c0 &&
  checkFilterCode baseRoot (vSwap u) c1 &&
  checkFilterCode baseRoot (vInv u) c2 &&
  checkFilterCode baseRoot (vSwap (vInv u)) c3

def checkFilterSubTree (baseRoot : RepTree8) : RepTree8 → List Nat → Option (List Nat)
  | .empty, cs => some cs
  | .leaf p, c :: cs => if checkFilterOrbit baseRoot p c then some cs else none
  | .leaf _, [] => none
  | .node c0 c1 c2 c3 c4 c5 c6 c7, cs =>
    match checkFilterSubTree baseRoot c0 cs with
    | none => none
    | some cs1 => match checkFilterSubTree baseRoot c1 cs1 with
    | none => none
    | some cs2 => match checkFilterSubTree baseRoot c2 cs2 with
    | none => none
    | some cs3 => match checkFilterSubTree baseRoot c3 cs3 with
    | none => none
    | some cs4 => match checkFilterSubTree baseRoot c4 cs4 with
    | none => none
    | some cs5 => match checkFilterSubTree baseRoot c5 cs5 with
    | none => none
    | some cs6 => match checkFilterSubTree baseRoot c6 cs6 with
    | none => none
    | some cs7 => checkFilterSubTree baseRoot c7 cs7

def checkFilterSubTreeOk (baseRoot t : RepTree8) (cs : List Nat) : Bool :=
  match checkFilterSubTree baseRoot t cs with
  | some [] => true
  | _ => false

def getClusterLeaf : Nat → ClusterTree → Option MoveEntry
  | _, .empty => none
  | _, .leaf e => some e
  | path, .node2 _ _ _ _ _ _ _ _ c0 c1 =>
      match path % 2 with
      | 0 => getClusterLeaf (path / 2) c0
      | _ => getClusterLeaf (path / 2) c1
  | path, .node4 _ _ _ _ _ _ _ _ c0 c1 c2 c3 =>
      match path % 4 with
      | 0 => getClusterLeaf (path / 4) c0
      | 1 => getClusterLeaf (path / 4) c1
      | 2 => getClusterLeaf (path / 4) c2
      | _ => getClusterLeaf (path / 4) c3

def checkAlphaLeaf (num den : Int) (pool : Fin 6 → Fin 8 → ClusterTree)
    (p : Nat) (code : Nat) : Bool :=
  let v := unpackV p
  if code == 0 then
    fScaledExceeds112 num den v
  else
    let c := code - 1
    let rg : Fin 6 := ⟨c % 6, Nat.mod_lt c (by decide)⟩
    let c1 := c / 6
    let fb : Fin 8 := ⟨c1 % 8, Nat.mod_lt c1 (by decide)⟩
    let path := c1 / 8
    match getClusterLeaf path (pool rg fb) with
    | none => false
    | some e => decide (e.packedV = p)

def checkAlphaSubTree (num den : Int) (pool : Fin 6 → Fin 8 → ClusterTree) :
    RepTree8 → List Nat → Option (List Nat)
  | .empty, cs => some cs
  | .leaf p, c :: cs => if checkAlphaLeaf num den pool p c then some cs else none
  | .leaf _, [] => none
  | .node c0 c1 c2 c3 c4 c5 c6 c7, cs =>
    match checkAlphaSubTree num den pool c0 cs with
    | none => none
    | some cs1 => match checkAlphaSubTree num den pool c1 cs1 with
    | none => none
    | some cs2 => match checkAlphaSubTree num den pool c2 cs2 with
    | none => none
    | some cs3 => match checkAlphaSubTree num den pool c3 cs3 with
    | none => none
    | some cs4 => match checkAlphaSubTree num den pool c4 cs4 with
    | none => none
    | some cs5 => match checkAlphaSubTree num den pool c5 cs5 with
    | none => none
    | some cs6 => match checkAlphaSubTree num den pool c6 cs6 with
    | none => none
    | some cs7 => checkAlphaSubTree num den pool c7 cs7

def checkAlphaSubTreeOk (num den : Int) (pool : Fin 6 → Fin 8 → ClusterTree)
    (t : RepTree8) (cs : List Nat) : Bool :=
  match checkAlphaSubTree num den pool t cs with
  | some [] => true
  | _ => false

/-! ## Part 4: Soundness theorems for `MoveEntry`, `ClusterTree`, and `V₄(fullRoot)` coverage -/

noncomputable section Soundness
open Classical

def toMat10 (e : MoveEntry) : Mat :=
  ⟨⟨((e.m0 : ℝ) - 32768) / 1024, ((e.m1 : ℝ) - 32768) / 1024⟩,
   ⟨((e.m2 : ℝ) - 32768) / 1024, ((e.m3 : ℝ) - 32768) / 1024⟩,
   ⟨((e.m4 : ℝ) - 32768) / 1024, ((e.m5 : ℝ) - 32768) / 1024⟩,
   ⟨((e.m6 : ℝ) - 32768) / 1024, ((e.m7 : ℝ) - 32768) / 1024⟩⟩

def toU0 (v1r v1i v2r v2i : Nat) : Vec :=
  (⟨((v1r : ℝ) - 1024) / 1024, ((v1i : ℝ) - 1024) / 1024⟩,
   ⟨((v2r : ℝ) - 1024) / 1024, ((v2i : ℝ) - 1024) / 1024⟩)

lemma toV_fvOfU0 (v1r v1i v2r v2i : Nat) :
    toV (fvOfU0 v1r v1i v2r v2i) = toU0 v1r v1i v2r v2i := by
  have hS : S32R = 1024 * 4194304 := by unfold S32R S32; norm_num
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [toV, toC, fvOfU0, toU0, toR, hS, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_ofNat] <;> ring

lemma toV_fvOfPerpU0 (v1r v1i v2r v2i : Nat) :
    toV (fvOfPerpU0 v1r v1i v2r v2i) = perp (toU0 v1r v1i v2r v2i) := by
  have hS : S32R = 1024 * 4194304 := by unfold S32R S32; norm_num
  dsimp only [perp]
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [toV, toC, fvOfPerpU0, toU0, toR, hS,
      conj_re, conj_im, neg_re, neg_im, Int.cast_neg, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Int.cast_ofNat] <;> ring

lemma checkUnitU0_sound {v1r v1i v2r v2i : Nat} (h : checkUnitU0 v1r v1i v2r v2i = true) :
    0 < Boundary.sq (toU0 v1r v1i v2r v2i) ∧ Boundary.sq (toU0 v1r v1i v2r v2i) ≤ 1 := by
  unfold checkUnitU0 at h
  simp only [decide_eq_true_eq] at h
  set sqI : Int := ((v1r : Int) - 1024) * ((v1r : Int) - 1024) + ((v1i : Int) - 1024) * ((v1i : Int) - 1024) +
    ((v2r : Int) - 1024) * ((v2r : Int) - 1024) + ((v2i : Int) - 1024) * ((v2i : Int) - 1024)
  have hsq : Boundary.sq (toU0 v1r v1i v2r v2i) = (sqI : ℝ) / 1048576 := by
    simp only [Boundary.sq, toU0, normSq_apply, sqI]; push_cast; ring
  rw [hsq]
  have h1 : (0 : ℝ) < (sqI : ℝ) := by exact_mod_cast h.1
  have h2 : (sqI : ℝ) ≤ 1048576 := by exact_mod_cast h.2
  constructor
  · exact div_pos h1 (by norm_num)
  · rw [div_le_one (by norm_num)]; exact h2

/-- Semantic validity of a `MoveEntry` for frame `αIdx` and trace ring `minTrSq`. -/
structure ValidEntry (αIdx : Fin 4) (minTrSq : Nat) (e : MoveEntry) : Prop where
  tr_eq : (e.trSq : Int) = trSq (unpackV e.packedV)
  tr_ge : minTrSq ≤ e.trSq
  mat_err : Real.sqrt (F (Boundary.diff (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) (toMat e.mat))) ≤ 4 * toR 1
  lower_le : toR e.lower ≤ F (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV)))
  upper_ge : Real.sqrt (F (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV)))) ≤ toR e.upper
  upper10_ge : Real.sqrt (F (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV)))) ≤ (e.upper10 : ℝ) / 1024
  mat10_err : Real.sqrt (F (Boundary.diff (scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))) (toMat10 e))) ≤ 3 / 1024

private lemma fmat_F (g : FMat) : F (toMat g) = (fmatRaw g : ℝ) / S32R ^ 2 := by
  simp only [F, Boundary.sq, toMat, fmatRaw, fc_normSq]; push_cast; ring

private lemma checkQuant10_err {m : Nat} {g : Int} (h : checkQuant10 m g = true) :
    |toR g - ((m : ℝ) - 32768) / 1024| ≤ 3 / 4096 := by
  unfold checkQuant10 at h
  simp only [decide_eq_true_eq] at h
  have hS := S32R_pos
  have h34 : ((3 * S32 / 4 : Int) : ℝ) = 3 * S32R / 4 := by unfold S32R S32; norm_num
  have hr : |((m : ℝ) - 32768) * S32R - 1024 * (g : ℝ)| ≤ 3 * S32R / 4 := by
    have hcast : ((|((m : Int) - 32768) * S32 - 1024 * g| : Int) : ℝ) ≤ ((3 * S32 / 4 : Int) : ℝ) := by
      exact_mod_cast h
    rw [h34] at hcast
    simpa [S32R] using hcast
  have heq : toR g - ((m : ℝ) - 32768) / 1024 =
      -(((m : ℝ) - 32768) * S32R - 1024 * (g : ℝ)) / (1024 * S32R) := by
    unfold toR; field_simp; ring
  have h1024S : (0 : ℝ) < 1024 * S32R := by positivity
  rw [heq, abs_div, abs_neg, abs_of_pos h1024S, div_le_iff₀ h1024S]
  linarith

theorem checkMoveEntry_sound {αIdx : Fin 4} {minTrSq : Nat} {e : MoveEntry}
    (h : checkMoveEntry (alphaNum αIdx) (alphaDen αIdx) minTrSq e = true) :
    ValidEntry αIdx minTrSq e := by
  unfold checkMoveEntry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hmat⟩, htr⟩, htrge⟩, hlo⟩, hup⟩, hu10⟩,
    hq0⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hq6⟩, hq7⟩
  set v := unpackV e.packedV
  set m := scaleMat (alphaVal αIdx) (evalDiag v)
  have hFnn : ∀ x : Mat, 0 ≤ F x := fun x => add_nonneg (positive _) (positive _)
  have herr : Real.sqrt (F (Boundary.diff m (toMat e.mat))) ≤ 4 * toR 1 := by
    rw [hmat]
    exact evalMat32_err (alphaNum_pos αIdx) (alphaDen_pos αIdx) (alphaVal_sq αIdx)
      (alphaRatio_bounds αIdx).1 (alphaRatio_bounds αIdx).2 hl1
  obtain ⟨hF_hi, hF_lo⟩ := sqrt_F_bounds_of_diff herr
  have hgraw_nn : 0 ≤ fmatRaw e.mat := by
    simp only [fmatRaw, FC.raw]; nlinarith
  have hS := S32R_pos
  have hsHi_ge : Real.sqrt (F (toMat e.mat)) ≤ toR (isqrtHi (fmatRaw e.mat)) := by
    rw [← Real.sqrt_sq (toR_nonneg (isqrtHi_nonneg (fmatRaw e.mat))), fmat_F]
    apply Real.sqrt_le_sqrt
    unfold toR; rw [div_pow]
    have hle : (fmatRaw e.mat : ℝ) ≤ (isqrtHi (fmatRaw e.mat) : ℝ) ^ 2 := by
      rw [pow_two]; exact_mod_cast le_isqrtHi_sq hgraw_nn
    exact div_le_div_of_nonneg_right hle (sq_nonneg S32R)
  have hup_ge : Real.sqrt (F m) ≤ toR e.upper := by
    have h1 : toR (isqrtHi (fmatRaw e.mat)) + 4 * toR 1 ≤ toR e.upper := by
      have := toR_le (hmat ▸ hup)
      have h4 : toR (isqrtHi (fmatRaw e.mat) + 4) = toR (isqrtHi (fmatRaw e.mat)) + 4 * toR 1 := by
        unfold toR; push_cast; ring
      linarith
    linarith
  have hu10_ge : Real.sqrt (F m) ≤ (e.upper10 : ℝ) / 1024 := by
    have h1 : toR e.upper ≤ (e.upper10 : ℝ) / 1024 := by
      have hr : ((e.upper * 1024 : Int) : ℝ) ≤ (((e.upper10 : Int) * S32 : Int) : ℝ) := by
        exact_mod_cast hu10
      push_cast at hr
      unfold toR; rw [div_le_div_iff₀ hS (by norm_num)]; unfold S32R; linarith
    linarith
  have hlo_le : toR e.lower ≤ F m := by
    have hsLo_le : toR (isqrtLo (fmatRaw e.mat)) ≤ Real.sqrt (F (toMat e.mat)) := by
      rw [← Real.sqrt_sq (toR_nonneg (isqrtLo_nonneg (fmatRaw e.mat))), fmat_F]
      apply Real.sqrt_le_sqrt
      unfold toR; rw [div_pow]
      have hle : (isqrtLo (fmatRaw e.mat) : ℝ) ^ 2 ≤ (fmatRaw e.mat : ℝ) := by
        rw [pow_two]; exact_mod_cast isqrtLo_sq_le hgraw_nn
      exact div_le_div_of_nonneg_right hle (sq_nonneg S32R)
    set loS := if 4 < isqrtLo (fmatRaw e.mat) then isqrtLo (fmatRaw e.mat) - 4 else 0
    have hloS_nn : 0 ≤ loS := by dsimp [loS]; split_ifs <;> omega
    have hloS_le : toR loS ≤ Real.sqrt (F m) := by
      dsimp [loS]; split_ifs with h4
      · have : toR (isqrtLo (fmatRaw e.mat) - 4) = toR (isqrtLo (fmatRaw e.mat)) - 4 * toR 1 := by
          unfold toR; push_cast; ring
        linarith
      · rw [toR_zero]; exact Real.sqrt_nonneg _
    have hloS_sq : (toR loS) ^ 2 ≤ F m := by
      have hp := pow_le_pow_left₀ (toR_nonneg hloS_nn) hloS_le 2
      rwa [Real.sq_sqrt (hFnn m)] at hp
    have hlo_r : toR e.lower ≤ (toR loS) ^ 2 := by
      have hr : (e.lower : ℝ) * S32R ≤ (loS : ℝ) * (loS : ℝ) := by
        unfold S32R; exact_mod_cast (hmat ▸ hlo)
      unfold toR; rw [div_pow, pow_two, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
      nlinarith
    linarith
  -- 10-bit matrix error: √F(m - toMat10 e) ≤ √F(m - toMat e.mat) + √F(toMat e.mat - toMat10 e) ≤ 4/S32 + √8 * 3/4096 ≤ 3/1024
  have hmat10 : Real.sqrt (F (Boundary.diff m (toMat10 e))) ≤ 3 / 1024 := by
    have hq_F : Real.sqrt (F (Boundary.diff (toMat e.mat) (toMat10 e))) ≤ 29 / 10240 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 10240)]
      apply Real.sqrt_le_sqrt
      have e0 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq0)) 2
      have e1 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq1)) 2
      have e2 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq2)) 2
      have e3 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq3)) 2
      have e4 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq4)) 2
      have e5 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq5)) 2
      have e6 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq6)) 2
      have e7 := pow_le_pow_left₀ (abs_nonneg _) (checkQuant10_err (hmat ▸ hq7)) 2
      simp only [F, Boundary.sq, Boundary.diff, toMat, toMat10, toC, normSq_apply, sub_re, sub_im]
      simp only [sq_abs] at e0 e1 e2 e3 e4 e5 e6 e7
      nlinarith
    have htri : Real.sqrt (F (Boundary.diff m (toMat10 e))) ≤
        Real.sqrt (F (Boundary.diff m (toMat e.mat))) +
        Real.sqrt (F (Boundary.diff (toMat e.mat) (toMat10 e))) := by
      have hdecomp : Boundary.diff m (toMat10 e) =
          ⟨(Boundary.diff m (toMat e.mat)).a + (Boundary.diff (toMat e.mat) (toMat10 e)).a,
           (Boundary.diff m (toMat e.mat)).b + (Boundary.diff (toMat e.mat) (toMat10 e)).b,
           (Boundary.diff m (toMat e.mat)).c + (Boundary.diff (toMat e.mat) (toMat10 e)).c,
           (Boundary.diff m (toMat e.mat)).d + (Boundary.diff (toMat e.mat) (toMat10 e)).d⟩ := by
        apply same <;> simp [Boundary.diff]
      set x := Boundary.diff m (toMat e.mat)
      set y := Boundary.diff (toMat e.mat) (toMat10 e)
      rw [hdecomp]
      apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (hFnn _), add_sq, Real.sq_sqrt (hFnn _), Real.sq_sqrt (hFnn _)]
      have h1 := pow_le_pow_left₀ (spos _) (Boundary.triangle (x.a, x.b) (y.a, y.b)) 2
      have h2 := pow_le_pow_left₀ (spos _) (Boundary.triangle (x.c, x.d) (y.c, y.d)) 2
      rw [size_sq, add_sq, size_sq, size_sq] at h1 h2
      have hcs : size (x.a, x.b) * size (y.a, y.b) + size (x.c, x.d) * size (y.c, y.d) ≤
          Real.sqrt (F x) * Real.sqrt (F y) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [mul_pow, Real.sq_sqrt (hFnn _), Real.sq_sqrt (hFnn _)]
        have hFx : F x = size (x.a, x.b) ^ 2 + size (x.c, x.d) ^ 2 := by
          rw [size_sq, size_sq]; rfl
        have hFy : F y = size (y.a, y.b) ^ 2 + size (y.c, y.d) ^ 2 := by
          rw [size_sq, size_sq]; rfl
        rw [hFx, hFy]
        nlinarith [sq_nonneg (size (x.a, x.b) * size (y.c, y.d) - size (x.c, x.d) * size (y.a, y.b))]
      change Boundary.sq ((x.a, x.b) + (y.a, y.b)) + Boundary.sq ((x.c, x.d) + (y.c, y.d)) ≤ _
      unfold F at hcs ⊢; linarith
    have h4S : 4 * toR 1 ≤ 1 / 10240 := by unfold toR S32R S32; norm_num
    linarith
  exact ⟨htr, htrge, herr, hlo_le, hup_ge, hu10_ge, hmat10⟩

/-- Semantic ancestor bound for an internal node over a move `e`. -/
def ValidAnc (αIdx : Fin 4) (e : MoveEntry)
    (minF : Int) (maxU10 v1r v1i v2r v2i a10 b10 : Nat) : Prop :=
  let m := scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))
  let u₀ := toU0 v1r v1i v2r v2i
  toR minF ≤ F m ∧
  Real.sqrt (F m) ≤ (maxU10 : ℝ) / 1024 ∧
  (a10 : ℝ) ≤ 1024 * size (Boundary.act m (perp u₀)) ∧
  1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ)

theorem checkAncBound_sound {αIdx : Fin 4} {minTrSq : Nat} {e : MoveEntry}
    {minF : Int} {maxU10 v1r v1i v2r v2i a10 b10 : Nat}
    (he : ValidEntry αIdx minTrSq e)
    (hu : 0 < Boundary.sq (toU0 v1r v1i v2r v2i) ∧ Boundary.sq (toU0 v1r v1i v2r v2i) ≤ 1)
    (h : checkAncBound e minF maxU10 v1r v1i v2r v2i a10 b10 = true) :
    ValidAnc αIdx e minF maxU10 v1r v1i v2r v2i a10 b10 := by
  unfold checkAncBound at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hminF, hmaxU⟩, ⟨ha, hb⟩⟩
  set m := scaleMat (alphaVal αIdx) (evalDiag (unpackV e.packedV))
  set u₀ := toU0 v1r v1i v2r v2i
  have hu_sz : size u₀ ≤ 1 := by have := size_sq u₀; nlinarith [spos u₀, hu.2]
  have hp_sz : size (perp u₀) ≤ 1 := by
    have : Boundary.sq (perp u₀) = Boundary.sq u₀ := by
      simp [Boundary.sq, perp, normSq_conj, normSq_neg]; ring
    have := size_sq (perp u₀); nlinarith [spos (perp u₀), hu.2]
  have herr_p : size (Boundary.act m (perp u₀) - toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i))) ≤ 6 * toR 1 := by
    have hp := Boundary.propagate m (toMat e.mat) (perp u₀) (perp u₀)
      (toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i))) 0 (toR 1)
      (by simp [size, Boundary.sq]) he.mat_err
      (by rw [← toV_fvOfPerpU0]; have := fmat_apply_err e.mat (fvOfPerpU0 v1r v1i v2r v2i)
          have h2 : toR 2 = 2 * toR 1 := by unfold toR; ring
          linarith)
    have h1 : 4 * toR 1 * size (perp u₀) ≤ 4 * toR 1 := by
      nlinarith [toR_nonneg (a := 1) (by decide)]
    linarith
  have herr_v : size (Boundary.act m u₀ - toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i))) ≤ 6 * toR 1 := by
    have hp := Boundary.propagate m (toMat e.mat) u₀ u₀
      (toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i))) 0 (toR 1)
      (by simp [size, Boundary.sq]) he.mat_err
      (by dsimp only [u₀]; rw [← toV_fvOfU0]; have := fmat_apply_err e.mat (fvOfU0 v1r v1i v2r v2i)
          have h2 : toR 2 = 2 * toR 1 := by unfold toR; ring
          linarith)
    have h1 : 4 * toR 1 * size u₀ ≤ 4 * toR 1 := by
      nlinarith [toR_nonneg (a := 1) (by decide)]
    linarith
  have hS : S32R = 1024 * 4194304 := by unfold S32R S32; norm_num
  have hmp_nn : 0 ≤ (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)).raw := by
    simp only [FV.raw, FC.raw]; nlinarith
  have hmv_nn : 0 ≤ (e.mat.apply (fvOfU0 v1r v1i v2r v2i)).raw := by
    simp only [FV.raw, FC.raw]; nlinarith
  have hmp_lo : toR (isqrtLo (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)).raw) ≤
      size (toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i))) :=
    fv_le_size (isqrtLo_nonneg _) (isqrtLo_sq_le hmp_nn)
  have hmv_hi : size (toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i))) ≤
      toR (isqrtHi (e.mat.apply (fvOfU0 v1r v1i v2r v2i)).raw) :=
    fv_size_le (isqrtHi_nonneg _) (le_isqrtHi_sq hmv_nn)
  have htri_p : size (toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i))) - size (Boundary.act m (perp u₀)) ≤ 6 * toR 1 := by
    have ht := Boundary.triangle (Boundary.act m (perp u₀))
      (toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)) - Boundary.act m (perp u₀))
    have hid : Boundary.act m (perp u₀) + (toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)) - Boundary.act m (perp u₀)) =
        toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)) := by abel
    have hneg : size (toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)) - Boundary.act m (perp u₀)) =
        size (Boundary.act m (perp u₀) - toV (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i))) := by
      simp only [size, Boundary.sq, Prod.fst_sub, Prod.snd_sub]
      have f : ∀ a b : ℂ, normSq (a - b) = normSq (b - a) := fun a b => by rw [← neg_sub, normSq_neg]
      simp only [f]
    rw [hid, hneg] at ht; linarith
  have htri_v : size (Boundary.act m u₀) - size (toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i))) ≤ 6 * toR 1 := by
    have ht := Boundary.triangle (toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i)))
      (Boundary.act m u₀ - toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i)))
    have hid : toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i)) +
        (Boundary.act m u₀ - toV (e.mat.apply (fvOfU0 v1r v1i v2r v2i))) = Boundary.act m u₀ := by abel
    rw [hid] at ht; linarith
  refine ⟨(toR_le hminF).trans he.lower_le,
          he.upper10_ge.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmaxU) (by norm_num)),
          ?_, ?_⟩
  · have ha_r : toR ((a10 : Int) * 4194304 + 6) ≤ toR (isqrtLo (e.mat.apply (fvOfPerpU0 v1r v1i v2r v2i)).raw) :=
      toR_le ha
    have hrew : toR ((a10 : Int) * 4194304 + 6) = (a10 : ℝ) / 1024 + 6 * toR 1 := by
      unfold toR; rw [hS]; push_cast; ring
    rw [hrew] at ha_r; linarith
  · have hb_r : toR (isqrtHi (e.mat.apply (fvOfU0 v1r v1i v2r v2i)).raw + 6) ≤ toR ((b10 : Int) * 4194304) :=
      toR_le hb
    have hrew1 : toR (isqrtHi (e.mat.apply (fvOfU0 v1r v1i v2r v2i)).raw + 6) =
        toR (isqrtHi (e.mat.apply (fvOfU0 v1r v1i v2r v2i)).raw) + 6 * toR 1 := by
      unfold toR; push_cast; ring
    have hrew2 : toR ((b10 : Int) * 4194304) = (b10 : ℝ) / 1024 := by
      unfold toR; rw [hS]; push_cast; ring
    rw [hrew1, hrew2] at hb_r; linarith

/-- Membership of a `MoveEntry` in a `ClusterTree`. -/
def InClusterTree : ClusterTree → MoveEntry → Prop
  | .empty, _ => False
  | .leaf e', e => e' = e
  | .node2 _ _ _ _ _ _ _ _ c0 c1, e => InClusterTree c0 e ∨ InClusterTree c1 e
  | .node4 _ _ _ _ _ _ _ _ c0 c1 c2 c3, e =>
      InClusterTree c0 e ∨ InClusterTree c1 e ∨ InClusterTree c2 e ∨ InClusterTree c3 e

lemma inClusterTree_of_getClusterLeaf : ∀ {t : ClusterTree} {path : Nat} {e : MoveEntry},
    getClusterLeaf path t = some e → InClusterTree t e
  | .empty, _, _, h => by simp [getClusterLeaf] at h
  | .leaf e', _, e, h => by simpa [getClusterLeaf, InClusterTree] using h
  | .node2 _ _ _ _ _ _ _ _ c0 c1, path, e, h => by
    simp only [getClusterLeaf] at h
    split at h
    · exact Or.inl (inClusterTree_of_getClusterLeaf h)
    · exact Or.inr (inClusterTree_of_getClusterLeaf h)
  | .node4 _ _ _ _ _ _ _ _ c0 c1 c2 c3, path, e, h => by
    simp only [getClusterLeaf] at h
    split at h
    · exact Or.inl (inClusterTree_of_getClusterLeaf h)
    · exact Or.inr (Or.inl (inClusterTree_of_getClusterLeaf h))
    · exact Or.inr (Or.inr (Or.inl (inClusterTree_of_getClusterLeaf h)))
    · exact Or.inr (Or.inr (Or.inr (inClusterTree_of_getClusterLeaf h)))

/-- Recursive semantic validity of a `ClusterTree` (every leaf is `ValidEntry` and every internal
node has valid `u₀` and bounds all its descendant leaves). -/
def ValidClusterTree (αIdx : Fin 4) (minTrSq : Nat) : ClusterTree → Prop
  | .empty => True
  | .leaf e => ValidEntry αIdx minTrSq e
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      (0 < Boundary.sq (toU0 v1r v1i v2r v2i) ∧ Boundary.sq (toU0 v1r v1i v2r v2i) ≤ 1) ∧
      (∀ e, InClusterTree (.node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1) e →
        ValidAnc αIdx e minF maxU10 v1r v1i v2r v2i a10 b10) ∧
      ValidClusterTree αIdx minTrSq c0 ∧ ValidClusterTree αIdx minTrSq c1
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      (0 < Boundary.sq (toU0 v1r v1i v2r v2i) ∧ Boundary.sq (toU0 v1r v1i v2r v2i) ≤ 1) ∧
      (∀ e, InClusterTree (.node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3) e →
        ValidAnc αIdx e minF maxU10 v1r v1i v2r v2i a10 b10) ∧
      ValidClusterTree αIdx minTrSq c0 ∧ ValidClusterTree αIdx minTrSq c1 ∧
      ValidClusterTree αIdx minTrSq c2 ∧ ValidClusterTree αIdx minTrSq c3

private lemma checkClusterNode_sound_aux {αIdx : Fin 4} {minTrSq : Nat} :
    ∀ {t : ClusterTree} {ancs : List (Int × Nat × Nat × Nat × Nat × Nat × Nat × Nat)},
      (∀ a ∈ ancs, 0 < Boundary.sq (toU0 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1) ∧
                   Boundary.sq (toU0 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1) ≤ 1) →
      checkClusterNode (alphaNum αIdx) (alphaDen αIdx) minTrSq ancs t = true →
      ValidClusterTree αIdx minTrSq t ∧
      ∀ e, InClusterTree t e → ∀ a ∈ ancs,
        ValidAnc αIdx e a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2
  | .empty, _, _, _ => ⟨trivial, fun _ h => False.elim h⟩
  | .leaf e, ancs, hu, h => by
    simp only [checkClusterNode, Bool.and_eq_true, List.all_eq_true] at h
    have he := checkMoveEntry_sound h.1
    refine ⟨he, fun e' he' a ha => ?_⟩
    subst he'
    exact checkAncBound_sound he (hu a ha) (h.2 a ha)
  | .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1, ancs, hu, h => by
    simp only [checkClusterNode, Bool.and_eq_true] at h
    have hu0 := checkUnitU0_sound h.1
    set a0 := (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10)
    have hu' : ∀ a ∈ a0 :: ancs, 0 < Boundary.sq (toU0 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1) ∧
        Boundary.sq (toU0 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1) ≤ 1 := by
      intro a ha; rcases List.mem_cons.mp ha with rfl | hmem
      · exact hu0
      · exact hu a hmem
    obtain ⟨hv0, ha0⟩ := checkClusterNode_sound_aux hu' h.2.1
    obtain ⟨hv1, ha1⟩ := checkClusterNode_sound_aux hu' h.2.2
    refine ⟨⟨hu0, fun e he => ?_, hv0, hv1⟩, fun e he a ha => ?_⟩
    · rcases he with h0 | h1
      · exact ha0 e h0 a0 List.mem_cons_self
      · exact ha1 e h1 a0 List.mem_cons_self
    · rcases he with h0 | h1
      · exact ha0 e h0 a (List.mem_cons_of_mem a0 ha)
      · exact ha1 e h1 a (List.mem_cons_of_mem a0 ha)
  | .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3, ancs, hu, h => by
    simp only [checkClusterNode, Bool.and_eq_true] at h
    have hu0 := checkUnitU0_sound h.1
    set a0 := (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10)
    have hu' : ∀ a ∈ a0 :: ancs, 0 < Boundary.sq (toU0 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1) ∧
        Boundary.sq (toU0 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1) ≤ 1 := by
      intro a ha; rcases List.mem_cons.mp ha with rfl | hmem
      · exact hu0
      · exact hu a hmem
    obtain ⟨hv0, ha0⟩ := checkClusterNode_sound_aux hu' h.2.1.1.1
    obtain ⟨hv1, ha1⟩ := checkClusterNode_sound_aux hu' h.2.1.1.2
    obtain ⟨hv2, ha2⟩ := checkClusterNode_sound_aux hu' h.2.1.2
    obtain ⟨hv3, ha3⟩ := checkClusterNode_sound_aux hu' h.2.2
    refine ⟨⟨hu0, fun e he => ?_, hv0, hv1, hv2, hv3⟩, fun e he a ha => ?_⟩
    · rcases he with h0 | h1 | h2 | h3
      · exact ha0 e h0 a0 List.mem_cons_self
      · exact ha1 e h1 a0 List.mem_cons_self
      · exact ha2 e h2 a0 List.mem_cons_self
      · exact ha3 e h3 a0 List.mem_cons_self
    · rcases he with h0 | h1 | h2 | h3
      · exact ha0 e h0 a (List.mem_cons_of_mem a0 ha)
      · exact ha1 e h1 a (List.mem_cons_of_mem a0 ha)
      · exact ha2 e h2 a (List.mem_cons_of_mem a0 ha)
      · exact ha3 e h3 a (List.mem_cons_of_mem a0 ha)

theorem checkClusterNode_sound {αIdx : Fin 4} {minTrSq : Nat} {t : ClusterTree}
    (h : checkClusterNode (alphaNum αIdx) (alphaDen αIdx) minTrSq [] t = true) :
    ValidClusterTree αIdx minTrSq t :=
  (checkClusterNode_sound_aux (fun _ hm => by simp at hm) h).1

private lemma checkFilterSubTree_sound_aux {baseRoot : RepTree8} :
    ∀ {t : RepTree8} {cs cs' : List Nat},
      checkFilterSubTree baseRoot t cs = some cs' →
      ∀ idx u, getRep8 idx t = some u →
        ∀ k : Fin 4,
          vSym k u = idFour ∨ 200 < F (evalDiag (vSym k u)) ∨
          ∃ idx', getRep8 idx' baseRoot = some (vSym k u)
  | .empty, _, _, _, _, _, hget => by simp [getRep8] at hget
  | .leaf p, [], _, h, _, _, _ => by simp [checkFilterSubTree] at h
  | .leaf p, c :: cs, cs', h, idx, u, hget => by
    simp only [getRep8, Option.some.injEq] at hget
    subst hget
    simp only [checkFilterSubTree] at h
    split at h
    · rename_i hok
      intro k
      unfold checkFilterOrbit at hok
      simp only [Bool.and_eq_true] at hok
      have hcode : ∀ v code, checkFilterCode baseRoot v code = true →
          v = idFour ∨ 200 < F (evalDiag v) ∨ ∃ idx', getRep8 idx' baseRoot = some v := by
        intro v code hc
        unfold checkFilterCode at hc
        split at hc
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          rcases hc with rfl | hf
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (fExceeds200_sound hf))
        · cases hget' : getRep8 (code - 1) baseRoot with
          | none => rw [hget'] at hc; exact absurd hc Bool.false_ne_true
          | some w =>
            rw [hget'] at hc; simp only [decide_eq_true_eq] at hc
            exact Or.inr (Or.inr ⟨code - 1, hc ▸ hget'⟩)
      fin_cases k
      · exact hcode _ _ hok.1.1.1
      · exact hcode _ _ hok.1.1.2
      · exact hcode _ _ hok.1.2
      · exact hcode _ _ hok.2
    · exact absurd h (by simp)
  | .node c0 c1 c2 c3 c4 c5 c6 c7, cs, cs', h, idx, u, hget => by
    simp only [checkFilterSubTree] at h
    cases h0 : checkFilterSubTree baseRoot c0 cs with
    | none => rw [h0] at h; exact absurd h (by simp)
    | some cs1 =>
    rw [h0] at h; dsimp only at h; cases h1 : checkFilterSubTree baseRoot c1 cs1 with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some cs2 =>
    rw [h1] at h; dsimp only at h; cases h2 : checkFilterSubTree baseRoot c2 cs2 with
    | none => rw [h2] at h; exact absurd h (by simp)
    | some cs3 =>
    rw [h2] at h; dsimp only at h; cases h3 : checkFilterSubTree baseRoot c3 cs3 with
    | none => rw [h3] at h; exact absurd h (by simp)
    | some cs4 =>
    rw [h3] at h; dsimp only at h; cases h4 : checkFilterSubTree baseRoot c4 cs4 with
    | none => rw [h4] at h; exact absurd h (by simp)
    | some cs5 =>
    rw [h4] at h; dsimp only at h; cases h5 : checkFilterSubTree baseRoot c5 cs5 with
    | none => rw [h5] at h; exact absurd h (by simp)
    | some cs6 =>
    rw [h5] at h; dsimp only at h; cases h6 : checkFilterSubTree baseRoot c6 cs6 with
    | none => rw [h6] at h; exact absurd h (by simp)
    | some cs7 =>
    rw [h6] at h; dsimp only at h
    have hm : idx % 8 < 8 := Nat.mod_lt idx (by decide)
    change (match idx % 8 with
      | 0 => getRep8 (idx / 8) c0 | 1 => getRep8 (idx / 8) c1
      | 2 => getRep8 (idx / 8) c2 | 3 => getRep8 (idx / 8) c3
      | 4 => getRep8 (idx / 8) c4 | 5 => getRep8 (idx / 8) c5
      | 6 => getRep8 (idx / 8) c6 | _ => getRep8 (idx / 8) c7) = some u at hget
    match hrem : idx % 8 with
    | 0 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h0 _ _ hget
    | 1 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h1 _ _ hget
    | 2 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h2 _ _ hget
    | 3 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h3 _ _ hget
    | 4 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h4 _ _ hget
    | 5 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h5 _ _ hget
    | 6 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h6 _ _ hget
    | 7 => rw [hrem] at hget; exact checkFilterSubTree_sound_aux h _ _ hget
    | _ + 8 => omega

theorem checkFilterSubTreeOk_sound {baseRoot t : RepTree8} {cs : List Nat}
    (h : checkFilterSubTreeOk baseRoot t cs = true)
    {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx t = some u) (k : Fin 4) :
    vSym k u = idFour ∨ 200 < F (evalDiag (vSym k u)) ∨
    ∃ idx', getRep8 idx' baseRoot = some (vSym k u) := by
  unfold checkFilterSubTreeOk at h
  cases hs : checkFilterSubTree baseRoot t cs with
  | none => rw [hs] at h; exact absurd h Bool.false_ne_true
  | some rest =>
    cases rest with
    | nil => exact checkFilterSubTree_sound_aux hs idx u hget k
    | cons _ _ => rw [hs] at h; exact absurd h Bool.false_ne_true

private lemma checkAlphaSubTree_sound_aux {αIdx : Fin 4} {pool : Fin 6 → Fin 8 → ClusterTree} :
    ∀ {t : RepTree8} {cs cs' : List Nat},
      checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool t cs = some cs' →
      ∀ idx u, getRep8 idx t = some u →
        112 < F (scaleMat (alphaVal αIdx) (evalDiag u)) ∨
        ∃ rg fb e, InClusterTree (pool rg fb) e ∧ unpackV e.packedV = u
  | .empty, _, _, _, _, _, hget => by simp [getRep8] at hget
  | .leaf p, [], _, h, _, _, _ => by simp [checkAlphaSubTree] at h
  | .leaf p, c :: cs, cs', h, idx, u, hget => by
    simp only [getRep8, Option.some.injEq] at hget
    subst hget
    simp only [checkAlphaSubTree] at h
    split at h
    · rename_i hok
      unfold checkAlphaLeaf at hok
      split at hok
      · exact Or.inl (fScaledExceeds112_sound (alphaNum_pos αIdx) (alphaDen_pos αIdx)
          (alphaVal_sq αIdx) hok)
      · dsimp only at hok
        set c0 := c - 1
        set rg : Fin 6 := ⟨c0 % 6, Nat.mod_lt c0 (by decide)⟩
        set fb : Fin 8 := ⟨(c0 / 6) % 8, Nat.mod_lt (c0 / 6) (by decide)⟩
        set path := (c0 / 6) / 8
        cases hl : getClusterLeaf path (pool rg fb) with
        | none => rw [hl] at hok; exact absurd hok Bool.false_ne_true
        | some e =>
          rw [hl] at hok; simp only [decide_eq_true_eq] at hok
          exact Or.inr ⟨rg, fb, e, inClusterTree_of_getClusterLeaf hl, congrArg unpackV hok⟩
    · exact absurd h (by simp)
  | .node c0 c1 c2 c3 c4 c5 c6 c7, cs, cs', h, idx, u, hget => by
    simp only [checkAlphaSubTree] at h
    cases h0 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c0 cs with
    | none => rw [h0] at h; exact absurd h (by simp)
    | some cs1 =>
    rw [h0] at h; dsimp only at h; cases h1 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c1 cs1 with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some cs2 =>
    rw [h1] at h; dsimp only at h; cases h2 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c2 cs2 with
    | none => rw [h2] at h; exact absurd h (by simp)
    | some cs3 =>
    rw [h2] at h; dsimp only at h; cases h3 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c3 cs3 with
    | none => rw [h3] at h; exact absurd h (by simp)
    | some cs4 =>
    rw [h3] at h; dsimp only at h; cases h4 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c4 cs4 with
    | none => rw [h4] at h; exact absurd h (by simp)
    | some cs5 =>
    rw [h4] at h; dsimp only at h; cases h5 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c5 cs5 with
    | none => rw [h5] at h; exact absurd h (by simp)
    | some cs6 =>
    rw [h5] at h; dsimp only at h; cases h6 : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool c6 cs6 with
    | none => rw [h6] at h; exact absurd h (by simp)
    | some cs7 =>
    rw [h6] at h; dsimp only at h
    have hm : idx % 8 < 8 := Nat.mod_lt idx (by decide)
    change (match idx % 8 with
      | 0 => getRep8 (idx / 8) c0 | 1 => getRep8 (idx / 8) c1
      | 2 => getRep8 (idx / 8) c2 | 3 => getRep8 (idx / 8) c3
      | 4 => getRep8 (idx / 8) c4 | 5 => getRep8 (idx / 8) c5
      | 6 => getRep8 (idx / 8) c6 | _ => getRep8 (idx / 8) c7) = some u at hget
    match hrem : idx % 8 with
    | 0 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h0 _ _ hget
    | 1 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h1 _ _ hget
    | 2 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h2 _ _ hget
    | 3 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h3 _ _ hget
    | 4 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h4 _ _ hget
    | 5 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h5 _ _ hget
    | 6 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h6 _ _ hget
    | 7 => rw [hrem] at hget; exact checkAlphaSubTree_sound_aux h _ _ hget
    | _ + 8 => omega

theorem checkAlphaSubTreeOk_sound {αIdx : Fin 4} {pool : Fin 6 → Fin 8 → ClusterTree}
    {t : RepTree8} {cs : List Nat}
    (h : checkAlphaSubTreeOk (alphaNum αIdx) (alphaDen αIdx) pool t cs = true)
    {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx t = some u) :
    112 < F (scaleMat (alphaVal αIdx) (evalDiag u)) ∨
    ∃ rg fb e, InClusterTree (pool rg fb) e ∧ unpackV e.packedV = u := by
  unfold checkAlphaSubTreeOk at h
  cases hs : checkAlphaSubTree (alphaNum αIdx) (alphaDen αIdx) pool t cs with
  | none => rw [hs] at h; exact absurd h Bool.false_ne_true
  | some rest =>
    cases rest with
    | nil => exact checkAlphaSubTree_sound_aux hs idx u hget
    | cons _ _ => rw [hs] at h; exact absurd h Bool.false_ne_true

end Soundness
end M036.MovePoolEngine
end