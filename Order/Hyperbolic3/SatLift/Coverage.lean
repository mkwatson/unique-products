/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.Statement
public import Order.Hyperbolic3.SatLift.CertCore
public import Order.Hyperbolic3.SatLift.Instances
public import Order.Hyperbolic3.SatLift.CoverageData
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.HypUnit.WitnessChecker
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Verified `SL₂(ℤ/Pℤ)` Homomorphisms, Injectivity (`Nodup`), and Support Coverage

This module proves both explicit semantic prerequisites for all 10 lifted SAT instances:
1. **Homomorphism and injectivity (`Nodup`)**: for each of the 6 presented groups
   (`HypUnit.M159Pres`, `HypUnit.M220Pres`, `HypUnit.S297Pres`, `HypUnit.M46Pres`,
   `Classify.CensusGroup3`, `Classify.CensusGroup96`), constructs the exact Mathlib group
   homomorphism `φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ`, proves `φ (eval w) = evalStrMat w`,
   and proves `(W.map φ).Nodup` in the kernel for all 10 support lists `W`.
2. **Support-list coverage**: proves in the kernel that every element of each mathematical support
   set (`cayleyBall _ 4`, `symClosure _ _`, `leftDiffSet _`, `rightDiffSet _`) belongs to the
   corresponding ordered support list `W` (using a universal 341-word check for `B(4)`, free
   reduction for `m159_u160` and `s297_u335`, and verified canonical cyclic relator-rewriting
   scripts via `HypUnit.WitnessChecker.checkTrivial_sound` and `Classify.Proof.checkTrivial_sound`
   for `m46_u63`, `m96_u79`, `m46_diff173`, and `m3_diff101x277`).
-/

@[expose] public section

namespace SatLift.Coverage

open SatLift SatLift.CertCore SatLift.Instances SatLift.CoverageData Matrix

/-! ### Section 1: `Mat2 P` to `(Matrix (Fin 2) (Fin 2) (ZMod P))ˣ` bridge -/

/-- Determinant `1 mod P` check for `Mat2 P`. -/
def matDetOne {P : Nat} (M : Mat2 P) : Bool :=
  (M.a00 * M.a11 + P - (M.a01 * M.a10) % P) % P == 1 % P

/-- Embed `Mat2 P` into `Matrix (Fin 2) (Fin 2) (ZMod P)`. -/
def matToMatrix {P : Nat} (M : Mat2 P) : Matrix (Fin 2) (Fin 2) (ZMod P) :=
  !![(M.a00 : ZMod P), (M.a01 : ZMod P); (M.a10 : ZMod P), (M.a11 : ZMod P)]

lemma matWf_one {P : Nat} (hP : 0 < P) : matWf (1 : Mat2 P) = true := by
  change matWf ⟨1 % P, 0, 0, 1 % P⟩ = true
  simp [matWf, Nat.mod_lt _ hP, hP]

lemma matWf_mul {P : Nat} (hP : 0 < P) (x y : Mat2 P) : matWf (x * y) = true := by
  change matWf ⟨(x.a00 * y.a00 + x.a01 * y.a10) % P,
    (x.a00 * y.a01 + x.a01 * y.a11) % P,
    (x.a10 * y.a00 + x.a11 * y.a10) % P,
    (x.a10 * y.a01 + x.a11 * y.a11) % P⟩ = true
  simp [matWf, Nat.mod_lt _ hP]

lemma matWf_inv {P : Nat} (hP : 0 < P) (x : Mat2 P) : matWf x.inv = true := by
  simp [matWf, Mat2.inv, Nat.mod_lt _ hP]

lemma matToMatrix_one {P : Nat} : matToMatrix (1 : Mat2 P) = 1 := by
  change matToMatrix ⟨1 % P, 0, 0, 1 % P⟩ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matToMatrix, ZMod.natCast_mod]

lemma matToMatrix_mul {P : Nat} (x y : Mat2 P) :
    matToMatrix (x * y) = matToMatrix x * matToMatrix y := by
  change matToMatrix ⟨(x.a00 * y.a00 + x.a01 * y.a10) % P,
    (x.a00 * y.a01 + x.a01 * y.a11) % P,
    (x.a10 * y.a00 + x.a11 * y.a10) % P,
    (x.a10 * y.a01 + x.a11 * y.a11) % P⟩ = matToMatrix x * matToMatrix y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matToMatrix, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod]

lemma matToMatrix_inj {P : Nat} [NeZero P] {x y : Mat2 P}
    (hx : matWf x = true) (hy : matWf y = true) (h : matToMatrix x = matToMatrix y) : x = y := by
  simp only [matWf, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have h00 : (x.a00 : ZMod P) = (y.a00 : ZMod P) := congrFun (congrFun h 0) 0
  have h01 : (x.a01 : ZMod P) = (y.a01 : ZMod P) := congrFun (congrFun h 0) 1
  have h10 : (x.a10 : ZMod P) = (y.a10 : ZMod P) := congrFun (congrFun h 1) 0
  have h11 : (x.a11 : ZMod P) = (y.a11 : ZMod P) := congrFun (congrFun h 1) 1
  have e00 : x.a00 = y.a00 := by
    have := congrArg ZMod.val h00
    rwa [ZMod.val_natCast_of_lt hx.1.1.1, ZMod.val_natCast_of_lt hy.1.1.1] at this
  have e01 : x.a01 = y.a01 := by
    have := congrArg ZMod.val h01
    rwa [ZMod.val_natCast_of_lt hx.1.1.2, ZMod.val_natCast_of_lt hy.1.1.2] at this
  have e10 : x.a10 = y.a10 := by
    have := congrArg ZMod.val h10
    rwa [ZMod.val_natCast_of_lt hx.1.2, ZMod.val_natCast_of_lt hy.1.2] at this
  have e11 : x.a11 = y.a11 := by
    have := congrArg ZMod.val h11
    rwa [ZMod.val_natCast_of_lt hx.2, ZMod.val_natCast_of_lt hy.2] at this
  cases x; cases y; simp_all

lemma mat2_det_eq_one {P : Nat} (hP : 0 < P) (M : Mat2 P) (hdet : matDetOne M = true) :
    (M.a00 : ZMod P) * (M.a11 : ZMod P) - (M.a01 : ZMod P) * (M.a10 : ZMod P) = 1 := by
  simp only [matDetOne, beq_iff_eq] at hdet
  have hcast : ((M.a00 * M.a11 + P - (M.a01 * M.a10) % P) % P : ZMod P) =
      ((1 % P : Nat) : ZMod P) := by
    rw [hdet]
  rw [ZMod.natCast_mod, ZMod.natCast_mod] at hcast
  have hle : (M.a01 * M.a10) % P ≤ M.a00 * M.a11 + P :=
    le_trans (le_of_lt (Nat.mod_lt _ hP)) (Nat.le_add_left P _)
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod, Nat.cast_mul] at hcast
  simpa using hcast

lemma mat2_mul_inv_toMatrix {P : Nat} (hP : 0 < P) (M : Mat2 P) (hdet : matDetOne M = true) :
    matToMatrix M * matToMatrix M.inv = 1 ∧ matToMatrix M.inv * matToMatrix M = 1 := by
  have hd := mat2_det_eq_one hP M hdet
  have hsub : ∀ k : Nat, (((P - k % P) % P : Nat) : ZMod P) = -(k : ZMod P) := by
    intro k
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt k hP)), ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matToMatrix, Mat2.inv, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod, hsub]
    · rw [← hd]; ring
    · ring
    · ring
    · rw [← hd]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matToMatrix, Mat2.inv, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod, hsub]
    · rw [← hd]; ring
    · ring
    · ring
    · rw [← hd]; ring

/-- Promote a determinant-1 `Mat2 P` to a unit in `(Matrix (Fin 2) (Fin 2) (ZMod P))ˣ`. -/
def matToUnit {P : Nat} (hP : 0 < P) (M : Mat2 P) (hdet : matDetOne M = true) :
    (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
  Units.mk (matToMatrix M) (matToMatrix M.inv)
    (mat2_mul_inv_toMatrix hP M hdet).1 (mat2_mul_inv_toMatrix hP M hdet).2

/-! ### Section 2: Group homomorphisms from `PresGroup2` and `Classify.PresGroup` -/

/-- Evaluate a `HypUnit.Word2` in `Mat2 P`. -/
def evalWord2Mat {P : Nat} (gA gB : Mat2 P) (w : HypUnit.Word2) : Mat2 P :=
  let gAi := gA.inv
  let gBi := gB.inv
  w.foldl (fun acc l =>
    match l with
    | .a => acc * gA
    | .A => acc * gAi
    | .b => acc * gB
    | .B => acc * gBi) (1 : Mat2 P)

/-- Evaluate a `Classify.Word 2` in `Mat2 P`. -/
def evalClassifyMat {P : Nat} (gA gB : Mat2 P) (w : Classify.Word 2) : Mat2 P :=
  let gAi := gA.inv
  let gBi := gB.inv
  w.foldl (fun acc l =>
    match l with
    | (⟨0, _⟩, true) => acc * gA
    | (⟨0, _⟩, false) => acc * gAi
    | (⟨1, _⟩, true) => acc * gB
    | (⟨1, _⟩, false) => acc * gBi) (1 : Mat2 P)

/-- Check that `(gA, gB)` defines a valid `SL₂(ℤ/Pℤ)` representation of `HypUnit.PresGroup2 rels`. -/
def checkRepPres2 (rels : List HypUnit.Word2) (P : Nat) (gA gB : Mat2 P) : Bool :=
  (P > 0) && matDetOne gA && matDetOne gB &&
    rels.all fun r => evalWord2Mat gA gB r == (1 : Mat2 P)

/-- Check that `(gA, gB)` defines a valid `SL₂(ℤ/Pℤ)` representation of `Classify.PresGroup rels`. -/
def checkRepClassify (rels : List (Classify.Word 2)) (P : Nat) (gA gB : Mat2 P) : Bool :=
  (P > 0) && matDetOne gA && matDetOne gB &&
    rels.all fun r => evalClassifyMat gA gB r == (1 : Mat2 P)

private lemma freeLift_evalFree2 {P : Nat} (hP : 0 < P) (gA gB : Mat2 P)
    (hA : matDetOne gA = true) (hB : matDetOne gB = true) (w : HypUnit.Word2) :
    let uA := matToUnit hP gA hA
    let uB := matToUnit hP gB hB
    let f : FreeGroup (Fin 2) →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
      FreeGroup.lift fun i : Fin 2 => if i = 0 then uA else uB
    (f (HypUnit.evalFree2 w)).val = matToMatrix (evalWord2Mat gA gB w) := by
  intro uA uB f
  have hfold : ∀ (ws : HypUnit.Word2) (acc : Mat2 P),
      matToMatrix acc * (f (HypUnit.evalFree2 ws)).val =
        matToMatrix (ws.foldl (fun a l =>
          match l with
          | .a => a * gA
          | .A => a * gA.inv
          | .b => a * gB
          | .B => a * gB.inv) acc) := by
    intro ws
    induction ws with
    | nil =>
      intro acc
      simp [HypUnit.evalFree2]
    | cons l rest ih =>
      intro acc
      cases l <;>
        simp only [HypUnit.evalFree2, map_mul, map_inv, Units.val_mul, List.foldl_cons, ← mul_assoc]
      · have hf0 : (f (FreeGroup.of 0)).val = matToMatrix gA := by simp [f, uA, matToUnit]
        rw [hf0, ← matToMatrix_mul, ih]
      · have hf0i : ((f (FreeGroup.of 0))⁻¹).val = matToMatrix gA.inv := by
          simp [f, uA, matToUnit]
        rw [hf0i, ← matToMatrix_mul, ih]
      · have hf1 : (f (FreeGroup.of 1)).val = matToMatrix gB := by simp [f, uB, matToUnit]
        rw [hf1, ← matToMatrix_mul, ih]
      · have hf1i : ((f (FreeGroup.of 1))⁻¹).val = matToMatrix gB.inv := by
          simp [f, uB, matToUnit]
        rw [hf1i, ← matToMatrix_mul, ih]
  have h1 := hfold w 1
  rw [matToMatrix_one, one_mul] at h1
  exact h1

/-- Construct the exact group homomorphism `HypUnit.PresGroup2 rels →* GL₂(ZMod P)` from a
verified `checkRepPres2` certificate. -/
def mkPres2Hom (rels : List HypUnit.Word2) (P : Nat) (gA gB : Mat2 P)
    (hcheck : checkRepPres2 rels P gA gB = true) :
    HypUnit.PresGroup2 rels →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
  have hP : 0 < P := by
    simp only [checkRepPres2, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck.1.1.1
  have hA : matDetOne gA = true := by
    simp only [checkRepPres2, Bool.and_eq_true] at hcheck; exact hcheck.1.1.2
  have hB : matDetOne gB = true := by
    simp only [checkRepPres2, Bool.and_eq_true] at hcheck; exact hcheck.1.2
  PresentedGroup.toGroup
    (f := fun i : Fin 2 => if i = 0 then matToUnit hP gA hA else matToUnit hP gB hB) <| by
    intro w hw
    rcases hw with ⟨r, hr, rfl⟩
    simp only [checkRepPres2, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcheck
    have hr1 : evalWord2Mat gA gB r = 1 := hcheck.2 r hr
    apply Units.ext
    rw [freeLift_evalFree2 hP gA gB hA hB r, hr1, matToMatrix_one]
    rfl

private lemma evalWord2Mat_parseWord2 {P : Nat} (gA gB : Mat2 P) (s : String) :
    evalWord2Mat gA gB (HypUnit.parseWord2 s) = evalStrMat gA gB s := by
  unfold evalWord2Mat evalStrMat HypUnit.parseWord2
  have hgen : ∀ (cs : List Char) (acc : Mat2 P),
      (cs.filterMap fun c =>
        match c with
        | 'a' => some HypUnit.Letter2.a
        | 'A' => some HypUnit.Letter2.A
        | 'b' => some HypUnit.Letter2.b
        | 'B' => some HypUnit.Letter2.B
        | _ => none).foldl (fun a l =>
        match l with
        | .a => a * gA
        | .A => a * gA.inv
        | .b => a * gB
        | .B => a * gB.inv) acc =
      cs.foldl (fun a ch =>
        match ch with
        | 'a' => a * gA
        | 'A' => a * gA.inv
        | 'b' => a * gB
        | 'B' => a * gB.inv
        | _ => a) acc := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons c rest ih =>
      intro acc
      by_cases ha : c = 'a'
      · subst ha; simpa using ih (acc * gA)
      · by_cases hA : c = 'A'
        · subst hA; simpa using ih (acc * gA.inv)
        · by_cases hb : c = 'b'
          · subst hb; simpa using ih (acc * gB)
          · by_cases hB : c = 'B'
            · subst hB; simpa using ih (acc * gB.inv)
            · simp [ih]
  exact hgen s.toList 1

lemma mkPres2Hom_evalStr {rels : List HypUnit.Word2} {P : Nat} {gA gB : Mat2 P}
    (hcheck : checkRepPres2 rels P gA gB = true) (s : String) :
    (mkPres2Hom rels P gA gB hcheck (HypUnit.evalPres2 rels (HypUnit.parseWord2 s))).val =
      matToMatrix (evalStrMat gA gB s) := by
  have hP : 0 < P := by
    simp only [checkRepPres2, Bool.and_eq_true, decide_eq_true_eq] at hcheck; exact hcheck.1.1.1
  have hA : matDetOne gA = true := by
    simp only [checkRepPres2, Bool.and_eq_true] at hcheck; exact hcheck.1.1.2
  have hB : matDetOne gB = true := by
    simp only [checkRepPres2, Bool.and_eq_true] at hcheck; exact hcheck.1.2
  change (FreeGroup.lift
      (fun i : Fin 2 => if i = 0 then matToUnit hP gA hA else matToUnit hP gB hB)
      (HypUnit.evalFree2 (HypUnit.parseWord2 s))).val = matToMatrix (evalStrMat gA gB s)
  rw [freeLift_evalFree2 hP gA gB hA hB, evalWord2Mat_parseWord2]

private lemma freeLift_evalClassify {P : Nat} (hP : 0 < P) (gA gB : Mat2 P)
    (hA : matDetOne gA = true) (hB : matDetOne gB = true) (w : Classify.Word 2) :
    let uA := matToUnit hP gA hA
    let uB := matToUnit hP gB hB
    let f : FreeGroup (Fin 2) →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
      FreeGroup.lift fun i : Fin 2 => if i = 0 then uA else uB
    (f (FreeGroup.mk w)).val = matToMatrix (evalClassifyMat gA gB w) := by
  intro uA uB f
  have hfold : ∀ (ws : Classify.Word 2) (acc : Mat2 P),
      matToMatrix acc * (f (FreeGroup.mk ws)).val =
        matToMatrix (ws.foldl (fun a l =>
          match l with
          | (⟨0, _⟩, true) => a * gA
          | (⟨0, _⟩, false) => a * gA.inv
          | (⟨1, _⟩, true) => a * gB
          | (⟨1, _⟩, false) => a * gB.inv) acc) := by
    intro ws
    induction ws with
    | nil =>
      intro acc
      have h1 : FreeGroup.mk ([] : Classify.Word 2) = 1 := rfl
      rw [h1, map_one]; simp
    | cons l rest ih =>
      intro acc
      have hcons : FreeGroup.mk (l :: rest) = FreeGroup.mk [l] * FreeGroup.mk rest := rfl
      rw [hcons, map_mul, Units.val_mul, ← mul_assoc]
      rcases l with ⟨⟨i, hi⟩, b⟩
      interval_cases i
      · cases b
        · have hf : (f (FreeGroup.mk [(⟨0, hi⟩, false)])).val = matToMatrix gA.inv := by
            have hm : FreeGroup.mk [(⟨0, hi⟩, false)] = (FreeGroup.of (0 : Fin 2))⁻¹ := rfl
            rw [hm, map_inv]; simp [f, uA, matToUnit]
          rw [hf, ← matToMatrix_mul, ih]; rfl
        · have hf : (f (FreeGroup.mk [(⟨0, hi⟩, true)])).val = matToMatrix gA := by
            have hm : FreeGroup.mk [(⟨0, hi⟩, true)] = FreeGroup.of (0 : Fin 2) := rfl
            rw [hm]; simp [f, uA, matToUnit]
          rw [hf, ← matToMatrix_mul, ih]; rfl
      · cases b
        · have hf : (f (FreeGroup.mk [(⟨1, hi⟩, false)])).val = matToMatrix gB.inv := by
            have hm : FreeGroup.mk [(⟨1, hi⟩, false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
            rw [hm, map_inv]; simp [f, uB, matToUnit]
          rw [hf, ← matToMatrix_mul, ih]; rfl
        · have hf : (f (FreeGroup.mk [(⟨1, hi⟩, true)])).val = matToMatrix gB := by
            have hm : FreeGroup.mk [(⟨1, hi⟩, true)] = FreeGroup.of (1 : Fin 2) := rfl
            rw [hm]; simp [f, uB, matToUnit]
          rw [hf, ← matToMatrix_mul, ih]; rfl
  have h1 := hfold w 1
  rw [matToMatrix_one, one_mul] at h1
  exact h1

/-- Construct the exact group homomorphism `Classify.PresGroup rels →* GL₂(ZMod P)` from a
verified `checkRepClassify` certificate. -/
def mkClassifyHom (rels : List (Classify.Word 2)) (P : Nat) (gA gB : Mat2 P)
    (hcheck : checkRepClassify rels P gA gB = true) :
    Classify.PresGroup rels →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
  have hP : 0 < P := by
    simp only [checkRepClassify, Bool.and_eq_true, decide_eq_true_eq] at hcheck; exact hcheck.1.1.1
  have hA : matDetOne gA = true := by
    simp only [checkRepClassify, Bool.and_eq_true] at hcheck; exact hcheck.1.1.2
  have hB : matDetOne gB = true := by
    simp only [checkRepClassify, Bool.and_eq_true] at hcheck; exact hcheck.1.2
  PresentedGroup.toGroup
    (f := fun i : Fin 2 => if i = 0 then matToUnit hP gA hA else matToUnit hP gB hB) <| by
    intro w hw
    rcases hw with ⟨r, hr, rfl⟩
    simp only [checkRepClassify, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcheck
    have hr1 : evalClassifyMat gA gB r = 1 := hcheck.2 r hr
    apply Units.ext
    rw [freeLift_evalClassify hP gA gB hA hB r, hr1, matToMatrix_one]
    rfl

private lemma evalClassifyMat_parseClassifyWord2 {P : Nat} (gA gB : Mat2 P) (s : String) :
    evalClassifyMat gA gB (parseClassifyWord2 s) = evalStrMat gA gB s := by
  unfold evalClassifyMat evalStrMat parseClassifyWord2
  have hgen : ∀ (cs : List Char) (acc : Mat2 P),
      (cs.filterMap fun c =>
        match c with
        | 'a' => some Classify.g0
        | 'A' => some Classify.G0
        | 'b' => some Classify.g1
        | 'B' => some Classify.G1
        | _ => none).foldl (fun a l =>
        match l with
        | (⟨0, _⟩, true) => a * gA
        | (⟨0, _⟩, false) => a * gA.inv
        | (⟨1, _⟩, true) => a * gB
        | (⟨1, _⟩, false) => a * gB.inv) acc =
      cs.foldl (fun a ch =>
        match ch with
        | 'a' => a * gA
        | 'A' => a * gA.inv
        | 'b' => a * gB
        | 'B' => a * gB.inv
        | _ => a) acc := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons c rest ih =>
      intro acc
      by_cases ha : c = 'a'
      · subst ha; simpa [Classify.g0] using ih (acc * gA)
      · by_cases hA : c = 'A'
        · subst hA; simpa [Classify.G0] using ih (acc * gA.inv)
        · by_cases hb : c = 'b'
          · subst hb; simpa [Classify.g1] using ih (acc * gB)
          · by_cases hB : c = 'B'
            · subst hB; simpa [Classify.G1] using ih (acc * gB.inv)
            · simp [ih]
  exact hgen s.toList 1

lemma mkClassifyHom_evalStr {rels : List (Classify.Word 2)} {P : Nat} {gA gB : Mat2 P}
    (hcheck : checkRepClassify rels P gA gB = true) (s : String) :
    (mkClassifyHom rels P gA gB hcheck (Classify.evalWord rels (parseClassifyWord2 s))).val =
      matToMatrix (evalStrMat gA gB s) := by
  have hP : 0 < P := by
    simp only [checkRepClassify, Bool.and_eq_true, decide_eq_true_eq] at hcheck; exact hcheck.1.1.1
  have hA : matDetOne gA = true := by
    simp only [checkRepClassify, Bool.and_eq_true] at hcheck; exact hcheck.1.1.2
  have hB : matDetOne gB = true := by
    simp only [checkRepClassify, Bool.and_eq_true] at hcheck; exact hcheck.1.2
  change (FreeGroup.lift
      (fun i : Fin 2 => if i = 0 then matToUnit hP gA hA else matToUnit hP gB hB)
      (FreeGroup.mk (parseClassifyWord2 s))).val = matToMatrix (evalStrMat gA gB s)
  rw [freeLift_evalClassify hP gA gB hA hB, evalClassifyMat_parseClassifyWord2]

/-! ### Section 3: Kernel-checked `Nodup` via `mergeSort` + strict monotonicity -/

/-- Check that a list of `Mat2 P` is strictly increasing under `matLt`. -/
def isStrictlySortedMat {P : Nat} : List (Mat2 P) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => matLt x y && isStrictlySortedMat (y :: rest)

private lemma isStrictlySortedMat_lt_all {P : Nat} :
    ∀ (x : Mat2 P) (xs : List (Mat2 P)),
      isStrictlySortedMat (x :: xs) = true → ∀ y ∈ xs, matLt x y = true := by
  intro x xs
  induction xs generalizing x with
  | nil => intro _ y hy; cases hy
  | cons z rest ih =>
    intro h y hy
    simp only [isStrictlySortedMat, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact matLt_trans h.1 (ih z h.2 y hy')

private lemma isStrictlySortedMat_nodup {P : Nat} :
    ∀ (xs : List (Mat2 P)), isStrictlySortedMat xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x rest ih =>
    intro h
    have hrest : isStrictlySortedMat rest = true := by
      cases rest with
      | nil => rfl
      | cons y ys => exact (Bool.and_eq_true _ _ |>.mp h).2
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    exact matLt_ne (isStrictlySortedMat_lt_all x rest h x hmem) rfl

/-- Simple structural insertion sort for `Mat2 P` (fast kernel reduction, zero `WellFounded`). -/
def insertMat {P : Nat} (x : Mat2 P) : List (Mat2 P) → List (Mat2 P)
  | [] => [x]
  | y :: rest => if matLt x y then x :: y :: rest else y :: insertMat x rest

/-- Sort a list of `Mat2 P` structurally under `matLt`. -/
def sortMats {P : Nat} : List (Mat2 P) → List (Mat2 P)
  | [] => []
  | x :: rest => insertMat x (sortMats rest)

private lemma insertMat_perm {P : Nat} (x : Mat2 P) (xs : List (Mat2 P)) :
    List.Perm (insertMat x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y rest ih =>
    unfold insertMat
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y rest)

private lemma sortMats_perm {P : Nat} (xs : List (Mat2 P)) : List.Perm (sortMats xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x rest ih => exact (insertMat_perm x (sortMats rest)).trans (List.Perm.cons x ih)

/-- Check that all matrices in `ms` are canonical (`matWf`) and pairwise distinct. -/
def checkDistinctMats {P : Nat} (ms : List (Mat2 P)) : Bool :=
  ms.all matWf && isStrictlySortedMat (sortMats ms)

lemma checkDistinctMats_nodup {P : Nat} [NeZero P] {ms : List (Mat2 P)}
    (h : checkDistinctMats ms = true) : (ms.map matToMatrix).Nodup := by
  simp only [checkDistinctMats, Bool.and_eq_true, List.all_eq_true] at h
  have hnodup_ms : ms.Nodup := by
    have hsort : (sortMats ms).Nodup := isStrictlySortedMat_nodup _ h.2
    exact (sortMats_perm ms).nodup_iff.mp hsort
  exact List.Nodup.map_on (fun x hx y hy heq => matToMatrix_inj (h.1 x hx) (h.1 y hy) heq)
    hnodup_ms

lemma pres2_nodup_of_check {rels : List HypUnit.Word2} {P : Nat} [NeZero P] {gA gB : Mat2 P}
    (hcheck : checkRepPres2 rels P gA gB = true) (words : List String)
    (hdist : checkDistinctMats (words.map (evalStrMat gA gB)) = true) :
    ((words.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s))).map
      (mkPres2Hom rels P gA gB hcheck)).Nodup := by
  have hmat := checkDistinctMats_nodup hdist
  have hmap_eq : ((words.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s))).map
      (mkPres2Hom rels P gA gB hcheck)).map Units.val =
      (words.map (evalStrMat gA gB)).map matToMatrix := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro s _
    exact mkPres2Hom_evalStr hcheck s
  rw [← hmap_eq] at hmat
  exact List.Nodup.of_map Units.val hmat

lemma classify_nodup_of_check {rels : List (Classify.Word 2)} {P : Nat} [NeZero P] {gA gB : Mat2 P}
    (hcheck : checkRepClassify rels P gA gB = true) (words : List String)
    (hdist : checkDistinctMats (words.map (evalStrMat gA gB)) = true) :
    ((words.map (fun s => Classify.evalWord rels (parseClassifyWord2 s))).map
      (mkClassifyHom rels P gA gB hcheck)).Nodup := by
  have hmat := checkDistinctMats_nodup hdist
  have hmap_eq : ((words.map (fun s => Classify.evalWord rels (parseClassifyWord2 s))).map
      (mkClassifyHom rels P gA gB hcheck)).map Units.val =
      (words.map (evalStrMat gA gB)).map matToMatrix := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro s _
    exact mkClassifyHom_evalStr hcheck s
  rw [← hmap_eq] at hmat
  exact List.Nodup.of_map Units.val hmat

/-! ### Section 4: Universal Cayley ball `B(4)` coverage (`4` instances in one theorem) -/

/-- All words of exact length `k` over `Fin 2 × Bool`. -/
def allWords2Len : ℕ → List (Classify.Word 2)
  | 0 => [[]]
  | k + 1 =>
    [Classify.g0, Classify.G0, Classify.g1, Classify.G1].flatMap fun l =>
      (allWords2Len k).map (l :: ·)

/-- All `341` words of length at most `4` over `Fin 2 × Bool`. -/
def allWords2UpTo4 : List (Classify.Word 2) :=
  allWords2Len 0 ++ allWords2Len 1 ++ allWords2Len 2 ++ allWords2Len 3 ++ allWords2Len 4

private lemma mem_allWords2Len : ∀ (w : Classify.Word 2), w ∈ allWords2Len w.length := by
  intro w
  induction w with
  | nil => simp [allWords2Len]
  | cons l rest ih =>
    simp only [List.length_cons, allWords2Len, List.mem_flatMap, List.mem_map]
    refine ⟨l, ?_, rest, ih, rfl⟩
    rcases l with ⟨⟨i, hi⟩, b⟩
    interval_cases i <;> cases b <;> simp [Classify.g0, Classify.G0, Classify.g1, Classify.G1]

private lemma mem_allWords2UpTo4 {w : Classify.Word 2} (hlen : w.length ≤ 4) :
    w ∈ allWords2UpTo4 := by
  have h := mem_allWords2Len w
  unfold allWords2UpTo4
  have hcases : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · rw [h0] at h; simp [h]
  · rw [h1] at h; simp [h]
  · rw [h2] at h; simp [h]
  · rw [h3] at h; simp [h]
  · rw [h4] at h; simp [h]

private lemma freeGroup_mk_freeReduceStep (l : Fin 2 × Bool) (w : Classify.Word 2) :
    FreeGroup.mk (Classify.freeReduceStep l w) = FreeGroup.mk (l :: w) := by
  cases w with
  | nil => rfl
  | cons k rest =>
    dsimp [Classify.freeReduceStep]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨h1, h2⟩
      have hk : k = (l.1, !l.2) := Prod.ext h1 h2
      subst hk
      have hcat : l :: (l.1, !l.2) :: rest = [l, (l.1, !l.2)] ++ rest := rfl
      have hmul : FreeGroup.mk ([l, (l.1, !l.2)] ++ rest) =
          FreeGroup.mk [l, (l.1, !l.2)] * FreeGroup.mk rest := rfl
      have hcancel : FreeGroup.mk [l, (l.1, !l.2)] = 1 := by
        rcases l with ⟨x, b⟩
        cases b
        · change (FreeGroup.of x)⁻¹ * FreeGroup.of x = 1; exact inv_mul_cancel _
        · change FreeGroup.of x * (FreeGroup.of x)⁻¹ = 1; exact mul_inv_cancel _
      rw [hcat, hmul, hcancel, one_mul]
    · rfl

private lemma freeGroup_mk_freeReduce (w : Classify.Word 2) :
    FreeGroup.mk (Classify.freeReduce w) = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    simp only [Classify.freeReduce]
    rw [freeGroup_mk_freeReduceStep]
    change FreeGroup.mk [l] * FreeGroup.mk (Classify.freeReduce rest) =
      FreeGroup.mk [l] * FreeGroup.mk rest
    rw [ih]

private lemma allWords2UpTo4_in_freeBall4 :
    (allWords2UpTo4.all fun w =>
      ((freeBallStr 4).map parseClassifyWord2).contains (Classify.freeReduce w)) = true := by
  decide +kernel

private lemma evalFree2_parseWord2_eq_mk_parseClassifyWord2 (s : String) :
    HypUnit.evalFree2 (HypUnit.parseWord2 s) = FreeGroup.mk (parseClassifyWord2 s) := by
  unfold HypUnit.parseWord2 parseClassifyWord2
  have hgen : ∀ (cs : List Char),
      HypUnit.evalFree2 (cs.filterMap fun c =>
        match c with
        | 'a' => some HypUnit.Letter2.a | 'A' => some HypUnit.Letter2.A
        | 'b' => some HypUnit.Letter2.b | 'B' => some HypUnit.Letter2.B | _ => none) =
      FreeGroup.mk (cs.filterMap fun c =>
        match c with
        | 'a' => some Classify.g0 | 'A' => some Classify.G0
        | 'b' => some Classify.g1 | 'B' => some Classify.G1 | _ => none) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      by_cases ha : c = 'a'
      · subst ha; simp only [List.filterMap_cons, HypUnit.evalFree2, ih]; rfl
      · by_cases hA : c = 'A'
        · subst hA; simp only [List.filterMap_cons, HypUnit.evalFree2, ih]; rfl
        · by_cases hb : c = 'b'
          · subst hb; simp only [List.filterMap_cons, HypUnit.evalFree2, ih]; rfl
          · by_cases hB : c = 'B'
            · subst hB; simp only [List.filterMap_cons, HypUnit.evalFree2, ih]; rfl
            · simp [ih]
  exact hgen s.toList

/-- Universal coverage of `cayleyBall (HypUnit.relSet2 rels) 4` by `freeBallStr 4`. -/
theorem cayleyBall4_subset_freeBall4_pres2 (rels : List HypUnit.Word2) :
    ∀ g ∈ cayleyBall (HypUnit.relSet2 rels) 4,
      g ∈ (freeBallStr 4).map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s)) := by
  rintro g ⟨w, hlen, rfl⟩
  have hmem4 : w ∈ allWords2UpTo4 := mem_allWords2UpTo4 hlen
  have hcont := List.all_eq_true.mp allWords2UpTo4_in_freeBall4 w hmem4
  have hin : Classify.freeReduce w ∈ (freeBallStr 4).map parseClassifyWord2 := by
    simpa [List.contains_iff_mem] using hcont
  obtain ⟨s, hs_mem, hs_eq⟩ := List.mem_map.mp hin
  refine List.mem_map.mpr ⟨s, hs_mem, ?_⟩
  unfold HypUnit.evalPres2
  rw [evalFree2_parseWord2_eq_mk_parseClassifyWord2, hs_eq, freeGroup_mk_freeReduce]

/-- Universal coverage of `cayleyBall (Classify.relSet rels) 4` by `freeBallStr 4`. -/
theorem cayleyBall4_subset_freeBall4_classify (rels : List (Classify.Word 2)) :
    ∀ g ∈ cayleyBall (Classify.relSet rels) 4,
      g ∈ (freeBallStr 4).map (fun s => Classify.evalWord rels (parseClassifyWord2 s)) := by
  rintro g ⟨w, hlen, rfl⟩
  have hmem4 : w ∈ allWords2UpTo4 := mem_allWords2UpTo4 hlen
  have hcont := List.all_eq_true.mp allWords2UpTo4_in_freeBall4 w hmem4
  have hin : Classify.freeReduce w ∈ (freeBallStr 4).map parseClassifyWord2 := by
    simpa [List.contains_iff_mem] using hcont
  obtain ⟨s, hs_mem, hs_eq⟩ := List.mem_map.mp hin
  refine List.mem_map.mpr ⟨s, hs_mem, ?_⟩
  unfold Classify.evalWord
  rw [hs_eq, freeGroup_mk_freeReduce]

/-! ### Section 5: Coverage checkers for symmetric closures and difference sets -/

/-- Pure free-reduction coverage check for `HypUnit.Word2`: every word in `src` freely reduces
to the free reduction of some word in `tgt`. -/
def checkFreeCover2 (src : List HypUnit.Word2) (tgt : List String) : Bool :=
  let tgtRed := tgt.map fun s => HypUnit.WitnessChecker.freeReduce (HypUnit.parseWord2 s)
  src.all fun w => tgtRed.contains (HypUnit.WitnessChecker.freeReduce w)

private lemma evalPres2_freeReduce_eq (rels : List HypUnit.Word2) (w : HypUnit.Word2) :
    HypUnit.evalPres2 rels (HypUnit.WitnessChecker.freeReduce w) = HypUnit.evalPres2 rels w := by
  have hstep : ∀ (l : HypUnit.Letter2) (xs : HypUnit.Word2),
      HypUnit.evalPres2 rels (HypUnit.WitnessChecker.freeReduceStep l xs) =
        HypUnit.evalPres2 rels (l :: xs) := by
    intro l xs
    cases xs with
    | nil => rfl
    | cons k rest =>
      dsimp [HypUnit.WitnessChecker.freeReduceStep]
      split_ifs with hinv
      · have hcat : l :: k :: rest = [l, k] ++ rest := rfl
        rw [hcat, HypUnit.WitnessChecker.evalPres2_append]
        have hpair : HypUnit.evalPres2 rels [l, k] = 1 := by
          cases l <;> cases k <;> simp [HypUnit.WitnessChecker.invLetter] at hinv <;>
            simp [HypUnit.evalPres2, HypUnit.evalFree2]
        rw [hpair, one_mul]
      · rfl
  induction w with
  | nil => rfl
  | cons l rest ih =>
    simp only [HypUnit.WitnessChecker.freeReduce]
    rw [hstep]
    have hcat1 : l :: HypUnit.WitnessChecker.freeReduce rest =
        [l] ++ HypUnit.WitnessChecker.freeReduce rest := rfl
    have hcat2 : l :: rest = [l] ++ rest := rfl
    rw [hcat1, hcat2, HypUnit.WitnessChecker.evalPres2_append,
      HypUnit.WitnessChecker.evalPres2_append, ih]

lemma checkFreeCover2_sound (rels : List HypUnit.Word2) (src : List HypUnit.Word2)
    (tgt : List String) (h : checkFreeCover2 src tgt = true) :
    ∀ w ∈ src, HypUnit.evalPres2 rels w ∈
      tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s)) := by
  intro w hw
  unfold checkFreeCover2 at h
  have hmem := List.all_eq_true.mp h w hw
  have hin : HypUnit.WitnessChecker.freeReduce w ∈
      tgt.map (fun s => HypUnit.WitnessChecker.freeReduce (HypUnit.parseWord2 s)) := by
    simpa [List.contains_iff_mem] using hmem
  obtain ⟨s, hs, hreq⟩ := List.mem_map.mp hin
  refine List.mem_map.mpr ⟨s, hs, ?_⟩
  rw [← evalPres2_freeReduce_eq rels (HypUnit.parseWord2 s), hreq, evalPres2_freeReduce_eq]

/-- Relator-rewrite coverage check for `HypUnit.PresGroup2`: checks all canonical scripts and
every `(srcWord, entry)` pair against `tgt`. -/
def checkRewriteCoverPres2 (rels : List HypUnit.Word2)
    (canons : List (String × List HypUnit.WitnessChecker.RewriteStep))
    (src : List HypUnit.Word2) (tgt : List String) (entries : List CovEntry) : Bool :=
  let canonsArr := canons.toArray
  let tgtArr := tgt.toArray
  let canonsOk := canons.all fun (cc, sc) =>
    HypUnit.WitnessChecker.checkTrivial rels (HypUnit.parseWord2 cc) sc
  let lenOk := src.length == entries.length
  let pairsOk := (src.zip entries).all fun (sw, (ti, opt)) =>
    match tgtArr[ti]? with
    | none => false
    | some tw =>
      let cr :=
        HypUnit.WitnessChecker.cyclicReduce (sw ++ HypUnit.invWord2 (HypUnit.parseWord2 tw))
      match opt with
      | none => cr.isEmpty
      | some (cid, rot, inv) =>
        match canonsArr[cid]? with
        | none => false
        | some (cc, _) =>
          let base := if inv then HypUnit.invWord2 cr else cr
          HypUnit.WitnessChecker.rotateWord base rot == HypUnit.parseWord2 cc
  canonsOk && lenOk && pairsOk

private lemma evalPres2_rotateWord_eq_one_of_eq_one (rels : List HypUnit.Word2)
    (w : HypUnit.Word2) (k : Nat)
    (h : HypUnit.evalPres2 rels (HypUnit.WitnessChecker.rotateWord w k) = 1) :
    HypUnit.evalPres2 rels w = 1 := by
  unfold HypUnit.WitnessChecker.rotateWord at h
  split_ifs at h with hemp
  · have : w = [] := List.isEmpty_iff.mp hemp
    subst this; simp [HypUnit.evalPres2, HypUnit.evalFree2]
  · set k' := k % w.length
    have hcat : w = w.take k' ++ w.drop k' := (List.take_append_drop k' w).symm
    rw [HypUnit.WitnessChecker.evalPres2_append] at h
    have hcomm : HypUnit.evalPres2 rels (w.take k') * HypUnit.evalPres2 rels (w.drop k') = 1 := by
      have h1 : HypUnit.evalPres2 rels (w.take k') *
          (HypUnit.evalPres2 rels (w.drop k') * HypUnit.evalPres2 rels (w.take k')) *
          (HypUnit.evalPres2 rels (w.take k'))⁻¹ = 1 := by
        rw [h, mul_one, mul_inv_cancel]
      simpa [mul_assoc] using h1
    rw [hcat, HypUnit.WitnessChecker.evalPres2_append, hcomm]

lemma checkRewriteCoverPres2_sound (rels : List HypUnit.Word2)
    (canons : List (String × List HypUnit.WitnessChecker.RewriteStep))
    (src : List HypUnit.Word2) (tgt : List String) (entries : List CovEntry)
    (h : checkRewriteCoverPres2 rels canons src tgt entries = true) :
    ∀ w ∈ src, HypUnit.evalPres2 rels w ∈
      tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s)) := by
  unfold checkRewriteCoverPres2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hcanons, hlen⟩, hpairs⟩ := h
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i < entries.length := hlen ▸ hi
  have hzip : (src[i]'hi, entries[i]'hi') ∈ src.zip entries := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hi'], by simp⟩
  have hpair := hpairs _ hzip
  rcases h_ent : entries[i]'hi' with ⟨ti, opt⟩
  rw [h_ent] at hpair
  cases htgt : tgt.toArray[ti]? with
  | none => simp [htgt] at hpair
  | some tw =>
    simp only [htgt] at hpair
    have htw_mem : tw ∈ tgt := by
      have hlt : ti < tgt.toArray.size := by
        cases Nat.lt_or_ge ti tgt.toArray.size with
        | inl h => exact h
        | inr h => simp [Array.getElem?_eq_none h] at htgt
      have hget : tgt.toArray[ti]'hlt = tw := by simpa [Array.getElem?_eq_getElem hlt] using htgt
      rw [← hget]; exact Array.getElem_mem_toList hlt
    refine List.mem_map.mpr ⟨tw, htw_mem, ?_⟩
    set cr :=
      HypUnit.WitnessChecker.cyclicReduce (src[i]'hi ++ HypUnit.invWord2 (HypUnit.parseWord2 tw))
    have hcr1 : HypUnit.evalPres2 rels cr = 1 := by
      cases opt with
      | none =>
        have hemp : cr = [] := List.isEmpty_iff.mp hpair
        rw [hemp]; simp [HypUnit.evalPres2, HypUnit.evalFree2]
      | some triple =>
        rcases triple with ⟨cid, rot, inv⟩
        cases hcan : canons.toArray[cid]? with
        | none => simp [hcan] at hpair
        | some pair =>
          rcases pair with ⟨cc, sc⟩
          simp only [hcan, beq_iff_eq] at hpair
          have hcc_mem : (cc, sc) ∈ canons := by
            have hlt : cid < canons.toArray.size := by
              cases Nat.lt_or_ge cid canons.toArray.size with
              | inl h => exact h
              | inr h => simp [Array.getElem?_eq_none h] at hcan
            have hget : canons.toArray[cid]'hlt = (cc, sc) := by
              simpa [Array.getElem?_eq_getElem hlt] using hcan
            rw [← hget]; exact Array.getElem_mem_toList hlt
          have hcc1 : HypUnit.evalPres2 rels (HypUnit.parseWord2 cc) = 1 :=
            HypUnit.WitnessChecker.checkTrivial_sound rels _ sc (hcanons (cc, sc) hcc_mem)
          rw [← hpair] at hcc1
          have hbase1 := evalPres2_rotateWord_eq_one_of_eq_one rels _ rot hcc1
          cases inv
          · simpa using hbase1
          · simp only [↓reduceIte, HypUnit.WitnessChecker.evalPres2_invWord2, inv_eq_one] at hbase1
            exact hbase1
    have hprod1 := HypUnit.WitnessChecker.evalPres2_eq_one_of_cyclicReduce rels _ hcr1
    rw [HypUnit.WitnessChecker.evalPres2_append,
      HypUnit.WitnessChecker.evalPres2_invWord2] at hprod1
    exact (eq_of_mul_inv_eq_one hprod1).symm

/-- Relator-rewrite coverage check for `Classify.PresGroup`: checks all canonical scripts and
every `(srcWord, entry)` pair against `tgt`. -/
def checkRewriteCoverClassify (rels : List (Classify.Word 2))
    (canons : List (String × Classify.RewriteScript))
    (src : List (Classify.Word 2)) (tgt : List String) (entries : List CovEntry) : Bool :=
  let canonsArr := canons.toArray
  let tgtArr := tgt.toArray
  let canonsOk := canons.all fun (cc, sc) =>
    Classify.checkTrivial rels (parseClassifyWord2 cc) sc
  let lenOk := src.length == entries.length
  let pairsOk := (src.zip entries).all fun (sw, (ti, opt)) =>
    match tgtArr[ti]? with
    | none => false
    | some tw =>
      let cr := Classify.cyclicReduce (sw ++ Classify.wordInv (parseClassifyWord2 tw))
      match opt with
      | none => cr.isEmpty
      | some (cid, rot, inv) =>
        match canonsArr[cid]? with
        | none => false
        | some (cc, _) =>
          let base := if inv then Classify.wordInv cr else cr
          Classify.rotateWord base rot == parseClassifyWord2 cc
  canonsOk && lenOk && pairsOk

private lemma evalWord_append_cls (rels : List (Classify.Word 2)) (w₁ w₂ : Classify.Word 2) :
    Classify.evalWord rels (w₁ ++ w₂) = Classify.evalWord rels w₁ * Classify.evalWord rels w₂ := by
  unfold Classify.evalWord
  have h : FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ := rfl
  rw [h, map_mul]

private lemma evalWord_wordInv_cls (rels : List (Classify.Word 2)) (w : Classify.Word 2) :
    Classify.evalWord rels (Classify.wordInv w) = (Classify.evalWord rels w)⁻¹ := by
  unfold Classify.evalWord
  rw [← map_inv]
  rfl

private lemma evalWord_eq_one_of_cyclicReduce_cls (rels : List (Classify.Word 2))
    (w : Classify.Word 2)
    (h : Classify.evalWord rels (Classify.cyclicReduce w) = 1) :
    Classify.evalWord rels w = 1 := by
  have haux : ∀ (fuel : Nat) (u : Classify.Word 2),
      Classify.evalWord rels (Classify.cyclicReduceAux fuel u) = 1 →
      Classify.evalWord rels u = 1 := by
    intro fuel
    induction fuel with
    | zero => intro u hu; exact hu
    | succ f ih =>
      intro u hu
      unfold Classify.cyclicReduceAux at hu
      cases u with
      | nil => exact hu
      | cons a rest =>
        cases hrev : rest.reverse with
        | nil => simp only [hrev] at hu; exact hu
        | cons b midRev =>
          simp only [hrev] at hu
          split_ifs at hu with hpair
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpair
            have hb2 : b.2 = !a.2 := by cases ha2 : a.2 <;> cases hb2' : b.2 <;> simp_all
            have hb : b = (a.1, !a.2) := Prod.ext hpair.1.symm hb2
            have hmid1 := ih midRev.reverse hu
            have hrest : rest = midRev.reverse ++ [b] := by
              have := congrArg List.reverse hrev
              simpa using this
            have hcat : a :: rest = [a] ++ midRev.reverse ++ [b] := by
              rw [hrest]; simp
            rw [hcat, evalWord_append_cls, evalWord_append_cls, hmid1, mul_one]
            rw [← evalWord_append_cls, hb]
            unfold Classify.evalWord
            have hcan : FreeGroup.mk [a, (a.1, !a.2)] = 1 := by
              rcases a with ⟨x, bb⟩
              cases bb
              · change (FreeGroup.of x)⁻¹ * FreeGroup.of x = 1; exact inv_mul_cancel _
              · change FreeGroup.of x * (FreeGroup.of x)⁻¹ = 1; exact mul_inv_cancel _
            simp [hcan]
          · exact hu
  have hfr1 := haux _ _ h
  unfold Classify.evalWord at hfr1 ⊢
  rwa [freeGroup_mk_freeReduce] at hfr1

private lemma evalWord_rotateWord_eq_one_of_eq_one (rels : List (Classify.Word 2))
    (w : Classify.Word 2) (k : Nat)
    (h : Classify.evalWord rels (Classify.rotateWord w k) = 1) :
    Classify.evalWord rels w = 1 := by
  unfold Classify.rotateWord at h
  split_ifs at h with hemp
  · have : w = [] := List.isEmpty_iff.mp hemp
    subst this; unfold Classify.evalWord; exact map_one _
  · set k' := k % w.length
    have hcat : w = w.take k' ++ w.drop k' := (List.take_append_drop k' w).symm
    rw [evalWord_append_cls] at h
    have hcomm : Classify.evalWord rels (w.take k') * Classify.evalWord rels (w.drop k') = 1 := by
      have h1 : Classify.evalWord rels (w.take k') *
          (Classify.evalWord rels (w.drop k') * Classify.evalWord rels (w.take k')) *
          (Classify.evalWord rels (w.take k'))⁻¹ = 1 := by
        rw [h, mul_one, mul_inv_cancel]
      simpa [mul_assoc] using h1
    rw [hcat, evalWord_append_cls, hcomm]

lemma checkRewriteCoverClassify_sound (rels : List (Classify.Word 2))
    (canons : List (String × Classify.RewriteScript))
    (src : List (Classify.Word 2)) (tgt : List String) (entries : List CovEntry)
    (h : checkRewriteCoverClassify rels canons src tgt entries = true) :
    ∀ w ∈ src, Classify.evalWord rels w ∈
      tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s)) := by
  unfold checkRewriteCoverClassify at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hcanons, hlen⟩, hpairs⟩ := h
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i < entries.length := hlen ▸ hi
  have hzip : (src[i]'hi, entries[i]'hi') ∈ src.zip entries := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hi'], by simp⟩
  have hpair := hpairs _ hzip
  rcases h_ent : entries[i]'hi' with ⟨ti, opt⟩
  rw [h_ent] at hpair
  cases htgt : tgt.toArray[ti]? with
  | none => simp [htgt] at hpair
  | some tw =>
    simp only [htgt] at hpair
    have htw_mem : tw ∈ tgt := by
      have hlt : ti < tgt.toArray.size := by
        cases Nat.lt_or_ge ti tgt.toArray.size with
        | inl h => exact h
        | inr h => simp [Array.getElem?_eq_none h] at htgt
      have hget : tgt.toArray[ti]'hlt = tw := by simpa [Array.getElem?_eq_getElem hlt] using htgt
      rw [← hget]; exact Array.getElem_mem_toList hlt
    refine List.mem_map.mpr ⟨tw, htw_mem, ?_⟩
    set cr := Classify.cyclicReduce (src[i]'hi ++ Classify.wordInv (parseClassifyWord2 tw))
    have hcr1 : Classify.evalWord rels cr = 1 := by
      cases opt with
      | none =>
        have hemp : cr = [] := List.isEmpty_iff.mp hpair
        rw [hemp]; unfold Classify.evalWord; exact map_one _
      | some triple =>
        rcases triple with ⟨cid, rot, inv⟩
        cases hcan : canons.toArray[cid]? with
        | none => simp [hcan] at hpair
        | some pair =>
          rcases pair with ⟨cc, sc⟩
          simp only [hcan, beq_iff_eq] at hpair
          have hcc_mem : (cc, sc) ∈ canons := by
            have hlt : cid < canons.toArray.size := by
              cases Nat.lt_or_ge cid canons.toArray.size with
              | inl h => exact h
              | inr h => simp [Array.getElem?_eq_none h] at hcan
            have hget : canons.toArray[cid]'hlt = (cc, sc) := by
              simpa [Array.getElem?_eq_getElem hlt] using hcan
            rw [← hget]; exact Array.getElem_mem_toList hlt
          have hcc1 : Classify.evalWord rels (parseClassifyWord2 cc) = 1 :=
            Classify.Proof.checkTrivial_sound rels _ sc (hcanons (cc, sc) hcc_mem)
          rw [← hpair] at hcc1
          have hbase1 := evalWord_rotateWord_eq_one_of_eq_one rels _ rot hcc1
          cases inv
          · simpa using hbase1
          · simp only [↓reduceIte, evalWord_wordInv_cls, inv_eq_one] at hbase1
            exact hbase1
    have hprod1 := evalWord_eq_one_of_cyclicReduce_cls rels _ hcr1
    rw [evalWord_append_cls, evalWord_wordInv_cls] at hprod1
    exact (eq_of_mul_inv_eq_one hprod1).symm

/-! ### Section 6: All 6 homomorphisms, all 10 `Nodup` theorems, and all 10 coverage theorems -/

/-- Verified `SL₂(ℤ/500000041ℤ)` representation check for `HypUnit.M159Pres`. -/
theorem repM159_ok : checkRepPres2 HypUnit.relsM159 repM159P repM159A repM159B = true := by decide
/-- Verified `SL₂(ℤ/37ℤ)` representation check for `HypUnit.M220Pres`. -/
theorem repM220_ok : checkRepPres2 HypUnit.relsM220 repM220P repM220A repM220B = true := by decide
/-- Verified `SL₂(ℤ/500000009ℤ)` representation check for `HypUnit.S297Pres`. -/
theorem repS297_ok : checkRepPres2 HypUnit.relsS297 repS297P repS297A repS297B = true := by decide
/-- Verified `SL₂(ℤ/500000041ℤ)` representation check for `HypUnit.M46Pres`. -/
theorem repM46_ok : checkRepPres2 HypUnit.relsM46 repM46P repM46A repM46B = true := by decide
/-- Verified `SL₂(ℤ/500000003ℤ)` representation check for `Classify.CensusGroup3`. -/
theorem repM3_ok : checkRepClassify Classify.relsM3 repM3P repM3A repM3B = true := by decide
/-- Verified `SL₂(ℤ/500000101ℤ)` representation check for `Classify.CensusGroup96`. -/
theorem repM96_ok : checkRepClassify Classify.relsM96 repM96P repM96A repM96B = true := by decide

/-- Exact homomorphism `φ : HypUnit.M159Pres →* GL₂(ZMod 500000041)`. -/
def homM159 := mkPres2Hom HypUnit.relsM159 repM159P repM159A repM159B repM159_ok
/-- Exact homomorphism `φ : HypUnit.M220Pres →* GL₂(ZMod 37)`. -/
def homM220 := mkPres2Hom HypUnit.relsM220 repM220P repM220A repM220B repM220_ok
/-- Exact homomorphism `φ : HypUnit.S297Pres →* GL₂(ZMod 500000009)`. -/
def homS297 := mkPres2Hom HypUnit.relsS297 repS297P repS297A repS297B repS297_ok
/-- Exact homomorphism `φ : HypUnit.M46Pres →* GL₂(ZMod 500000041)`. -/
def homM46 := mkPres2Hom HypUnit.relsM46 repM46P repM46A repM46B repM46_ok
/-- Exact homomorphism `φ : Classify.CensusGroup3 →* GL₂(ZMod 500000003)`. -/
def homM3 := mkClassifyHom Classify.relsM3 repM3P repM3A repM3B repM3_ok
/-- Exact homomorphism `φ : Classify.CensusGroup96 →* GL₂(ZMod 500000101)`. -/
def homM96 := mkClassifyHom Classify.relsM96 repM96P repM96A repM96B repM96_ok

private theorem dist_m159_b4 :
    checkDistinctMats ((freeBallStr 4).map (evalStrMat repM159A repM159B)) = true := by
  decide +kernel
private theorem dist_m220_b4 :
    checkDistinctMats ((freeBallStr 4).map (evalStrMat repM220A repM220B)) = true := by
  decide +kernel
private theorem dist_s297_b4 :
    checkDistinctMats ((freeBallStr 4).map (evalStrMat repS297A repS297B)) = true := by
  decide +kernel
private theorem dist_m96_b4 :
    checkDistinctMats ((freeBallStr 4).map (evalStrMat repM96A repM96B)) = true := by
  decide +kernel
private theorem dist_m46_u63 :
    checkDistinctMats (wordsM46U63.map (evalStrMat repM46A repM46B)) = true := by
  decide +kernel
private theorem dist_m159_u160 :
    checkDistinctMats (wordsM159U160.map (evalStrMat repM159A repM159B)) = true := by
  decide +kernel
private theorem dist_s297_u335 :
    checkDistinctMats (wordsS297U335.map (evalStrMat repS297A repS297B)) = true := by
  decide +kernel
private theorem dist_m96_u79 :
    checkDistinctMats (wordsM96U79.map (evalStrMat repM96A repM96B)) = true := by
  decide +kernel
private theorem dist_m46_diffL :
    checkDistinctMats (wordsM46DiffL.map (evalStrMat repM46A repM46B)) = true := by
  decide +kernel
private theorem dist_m46_diffR :
    checkDistinctMats (wordsM46DiffR.map (evalStrMat repM46A repM46B)) = true := by
  decide +kernel
private theorem dist_m3_diffL :
    checkDistinctMats (wordsM3DiffL.map (evalStrMat repM3A repM3B)) = true := by
  decide +kernel
private theorem dist_m3_diffR :
    checkDistinctMats (wordsM3DiffR.map (evalStrMat repM3A repM3B)) = true := by
  decide +kernel

instance : NeZero repM159P := ⟨by decide⟩
instance : NeZero repM220P := ⟨by decide⟩
instance : NeZero repS297P := ⟨by decide⟩
instance : NeZero repM46P := ⟨by decide⟩
instance : NeZero repM3P := ⟨by decide⟩
instance : NeZero repM96P := ⟨by decide⟩

/-- Support group-element list for `m159_b4_univ2`. -/
def suppM159B4 : List HypUnit.M159Pres :=
  (freeBallStr 4).map fun s => HypUnit.evalPres2 HypUnit.relsM159 (HypUnit.parseWord2 s)
/-- Support group-element list for `m100_b4_univ2`. -/
def suppM220B4 : List HypUnit.M220Pres :=
  (freeBallStr 4).map fun s => HypUnit.evalPres2 HypUnit.relsM220 (HypUnit.parseWord2 s)
/-- Support group-element list for `s297_b4_univ2`. -/
def suppS297B4 : List HypUnit.S297Pres :=
  (freeBallStr 4).map fun s => HypUnit.evalPres2 HypUnit.relsS297 (HypUnit.parseWord2 s)
/-- Support group-element list for `m96_b4_univ2`. -/
def suppM96B4 : List Classify.CensusGroup96 :=
  (freeBallStr 4).map fun s => Classify.evalWord Classify.relsM96 (parseClassifyWord2 s)
/-- Support group-element list for `m46_u63_univ2`. -/
def suppM46U63 : List HypUnit.M46Pres :=
  wordsM46U63.map fun s => HypUnit.evalPres2 HypUnit.relsM46 (HypUnit.parseWord2 s)
/-- Support group-element list for `m159_u160_univ2`. -/
def suppM159U160 : List HypUnit.M159Pres :=
  wordsM159U160.map fun s => HypUnit.evalPres2 HypUnit.relsM159 (HypUnit.parseWord2 s)
/-- Support group-element list for `s297_u335_univ2`. -/
def suppS297U335 : List HypUnit.S297Pres :=
  wordsS297U335.map fun s => HypUnit.evalPres2 HypUnit.relsS297 (HypUnit.parseWord2 s)
/-- Support group-element list for `m96_u79_univ2`. -/
def suppM96U79 : List Classify.CensusGroup96 :=
  wordsM96U79.map fun s => Classify.evalWord Classify.relsM96 (parseClassifyWord2 s)
/-- Left support group-element list for `m46_diff173_f2`. -/
def suppM46DiffL : List HypUnit.M46Pres :=
  wordsM46DiffL.map fun s => HypUnit.evalPres2 HypUnit.relsM46 (HypUnit.parseWord2 s)
/-- Right support group-element list for `m46_diff173_f2`. -/
def suppM46DiffR : List HypUnit.M46Pres :=
  wordsM46DiffR.map fun s => HypUnit.evalPres2 HypUnit.relsM46 (HypUnit.parseWord2 s)
/-- Left support group-element list for `m3_diff101x277_f2`. -/
def suppM3DiffL : List Classify.CensusGroup3 :=
  wordsM3DiffL.map fun s => Classify.evalWord Classify.relsM3 (parseClassifyWord2 s)
/-- Right support group-element list for `m3_diff101x277_f2`. -/
def suppM3DiffR : List Classify.CensusGroup3 :=
  wordsM3DiffR.map fun s => Classify.evalWord Classify.relsM3 (parseClassifyWord2 s)

theorem nodup_m159_b4 : (suppM159B4.map homM159).Nodup :=
  pres2_nodup_of_check repM159_ok _ dist_m159_b4
theorem nodup_m220_b4 : (suppM220B4.map homM220).Nodup :=
  pres2_nodup_of_check repM220_ok _ dist_m220_b4
theorem nodup_s297_b4 : (suppS297B4.map homS297).Nodup :=
  pres2_nodup_of_check repS297_ok _ dist_s297_b4
theorem nodup_m96_b4 : (suppM96B4.map homM96).Nodup :=
  classify_nodup_of_check repM96_ok _ dist_m96_b4
theorem nodup_m46_u63 : (suppM46U63.map homM46).Nodup :=
  pres2_nodup_of_check repM46_ok _ dist_m46_u63
theorem nodup_m159_u160 : (suppM159U160.map homM159).Nodup :=
  pres2_nodup_of_check repM159_ok _ dist_m159_u160
theorem nodup_s297_u335 : (suppS297U335.map homS297).Nodup :=
  pres2_nodup_of_check repS297_ok _ dist_s297_u335
theorem nodup_m96_u79 : (suppM96U79.map homM96).Nodup :=
  classify_nodup_of_check repM96_ok _ dist_m96_u79
theorem nodup_m46_diffL : (suppM46DiffL.map homM46).Nodup :=
  pres2_nodup_of_check repM46_ok _ dist_m46_diffL
theorem nodup_m46_diffR : (suppM46DiffR.map homM46).Nodup :=
  pres2_nodup_of_check repM46_ok _ dist_m46_diffR
theorem nodup_m3_diffL : (suppM3DiffL.map homM3).Nodup :=
  classify_nodup_of_check repM3_ok _ dist_m3_diffL
theorem nodup_m3_diffR : (suppM3DiffR.map homM3).Nodup :=
  classify_nodup_of_check repM3_ok _ dist_m3_diffR

private lemma symClosure_mem_of_wordList_pres2 (rels : List HypUnit.Word2)
    [DecidableEq (HypUnit.PresGroup2 rels)]
    (wA wB : List HypUnit.Word2) (tgt : List String)
    (hcov : ∀ w ∈ (wA ++ wB ++ wA.map HypUnit.invWord2 ++ wB.map HypUnit.invWord2),
      HypUnit.evalPres2 rels w ∈ tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s))) :
    ∀ g ∈ symClosure ((wA.map (HypUnit.evalPres2 rels)).toFinset : Set (HypUnit.PresGroup2 rels))
      ((wB.map (HypUnit.evalPres2 rels)).toFinset : Set (HypUnit.PresGroup2 rels)),
      g ∈ tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s)) := by
  intro g hg
  rcases hg with hA | hB | hAi | hBi
  · rw [Finset.mem_coe, List.mem_toFinset] at hA
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hA
    exact hcov w (by simp [hw])
  · rw [Finset.mem_coe, List.mem_toFinset] at hB
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hB
    exact hcov w (by simp [hw])
  · rw [Finset.mem_coe, List.mem_toFinset] at hAi
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hAi
    have hg_eq : g = HypUnit.evalPres2 rels (HypUnit.invWord2 w) := by
      rw [HypUnit.WitnessChecker.evalPres2_invWord2, hweq, inv_inv]
    rw [hg_eq]
    exact hcov (HypUnit.invWord2 w) (by simp [List.mem_map.mpr ⟨w, hw, rfl⟩])
  · rw [Finset.mem_coe, List.mem_toFinset] at hBi
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hBi
    have hg_eq : g = HypUnit.evalPres2 rels (HypUnit.invWord2 w) := by
      rw [HypUnit.WitnessChecker.evalPres2_invWord2, hweq, inv_inv]
    rw [hg_eq]
    exact hcov (HypUnit.invWord2 w) (by simp [List.mem_map.mpr ⟨w, hw, rfl⟩])

private lemma symClosure_mem_of_wordList_classify (rels : List (Classify.Word 2))
    [DecidableEq (Classify.PresGroup rels)]
    (wA wB : List (Classify.Word 2)) (tgt : List String)
    (hcov : ∀ w ∈ (wA ++ wB ++ wA.map Classify.wordInv ++ wB.map Classify.wordInv),
      Classify.evalWord rels w ∈ tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s))) :
    ∀ g ∈ symClosure ((wA.map (Classify.evalWord rels)).toFinset : Set (Classify.PresGroup rels))
      ((wB.map (Classify.evalWord rels)).toFinset : Set (Classify.PresGroup rels)),
      g ∈ tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s)) := by
  intro g hg
  rcases hg with hA | hB | hAi | hBi
  · rw [Finset.mem_coe, List.mem_toFinset] at hA
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hA
    exact hcov w (by simp [hw])
  · rw [Finset.mem_coe, List.mem_toFinset] at hB
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hB
    exact hcov w (by simp [hw])
  · rw [Finset.mem_coe, List.mem_toFinset] at hAi
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hAi
    have hg_eq : g = Classify.evalWord rels (Classify.wordInv w) := by
      rw [evalWord_wordInv_cls, hweq, inv_inv]
    rw [hg_eq]
    exact hcov (Classify.wordInv w) (by simp [List.mem_map.mpr ⟨w, hw, rfl⟩])
  · rw [Finset.mem_coe, List.mem_toFinset] at hBi
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hBi
    have hg_eq : g = Classify.evalWord rels (Classify.wordInv w) := by
      rw [evalWord_wordInv_cls, hweq, inv_inv]
    rw [hg_eq]
    exact hcov (Classify.wordInv w) (by simp [List.mem_map.mpr ⟨w, hw, rfl⟩])

private lemma leftDiff_mem_of_wordList_pres2 (rels : List HypUnit.Word2)
    [DecidableEq (HypUnit.PresGroup2 rels)]
    (wA : List HypUnit.Word2) (tgt : List String)
    (hcov : ∀ w ∈ (wA.flatMap fun a₁ => wA.map fun a₂ => HypUnit.invWord2 a₁ ++ a₂),
      HypUnit.evalPres2 rels w ∈ tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s))) :
    ∀ g ∈ leftDiffSet ((wA.map (HypUnit.evalPres2 rels)).toFinset : Set (HypUnit.PresGroup2 rels)),
      g ∈ tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s)) := by
  rintro g ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset] at ha₁ ha₂
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp ha₁
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp ha₂
  have heq : (HypUnit.evalPres2 rels u₁)⁻¹ * HypUnit.evalPres2 rels u₂ =
      HypUnit.evalPres2 rels (HypUnit.invWord2 u₁ ++ u₂) := by
    rw [HypUnit.WitnessChecker.evalPres2_append, HypUnit.WitnessChecker.evalPres2_invWord2]
  rw [heq]
  exact hcov _ (List.mem_flatMap.mpr ⟨u₁, hu₁, List.mem_map.mpr ⟨u₂, hu₂, rfl⟩⟩)

private lemma rightDiff_mem_of_wordList_pres2 (rels : List HypUnit.Word2)
    [DecidableEq (HypUnit.PresGroup2 rels)]
    (wB : List HypUnit.Word2) (tgt : List String)
    (hcov : ∀ w ∈ (wB.flatMap fun b₁ => wB.map fun b₂ => b₁ ++ HypUnit.invWord2 b₂),
      HypUnit.evalPres2 rels w ∈ tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s))) :
    ∀ g ∈ rightDiffSet ((wB.map (HypUnit.evalPres2 rels)).toFinset : Set (HypUnit.PresGroup2 rels)),
      g ∈ tgt.map (fun s => HypUnit.evalPres2 rels (HypUnit.parseWord2 s)) := by
  rintro g ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset] at hb₁ hb₂
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hb₁
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hb₂
  have heq : HypUnit.evalPres2 rels u₁ * (HypUnit.evalPres2 rels u₂)⁻¹ =
      HypUnit.evalPres2 rels (u₁ ++ HypUnit.invWord2 u₂) := by
    rw [HypUnit.WitnessChecker.evalPres2_append, HypUnit.WitnessChecker.evalPres2_invWord2]
  rw [heq]
  exact hcov _ (List.mem_flatMap.mpr ⟨u₁, hu₁, List.mem_map.mpr ⟨u₂, hu₂, rfl⟩⟩)

private lemma leftDiff_mem_of_wordList_classify (rels : List (Classify.Word 2))
    [DecidableEq (Classify.PresGroup rels)]
    (wA : List (Classify.Word 2)) (tgt : List String)
    (hcov : ∀ w ∈ (wA.flatMap fun a₁ => wA.map fun a₂ => Classify.wordInv a₁ ++ a₂),
      Classify.evalWord rels w ∈ tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s))) :
    ∀ g ∈ leftDiffSet ((wA.map (Classify.evalWord rels)).toFinset : Set (Classify.PresGroup rels)),
      g ∈ tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s)) := by
  rintro g ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset] at ha₁ ha₂
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp ha₁
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp ha₂
  have heq : (Classify.evalWord rels u₁)⁻¹ * Classify.evalWord rels u₂ =
      Classify.evalWord rels (Classify.wordInv u₁ ++ u₂) := by
    rw [evalWord_append_cls, evalWord_wordInv_cls]
  rw [heq]
  exact hcov _ (List.mem_flatMap.mpr ⟨u₁, hu₁, List.mem_map.mpr ⟨u₂, hu₂, rfl⟩⟩)

private lemma rightDiff_mem_of_wordList_classify (rels : List (Classify.Word 2))
    [DecidableEq (Classify.PresGroup rels)]
    (wB : List (Classify.Word 2)) (tgt : List String)
    (hcov : ∀ w ∈ (wB.flatMap fun b₁ => wB.map fun b₂ => b₁ ++ Classify.wordInv b₂),
      Classify.evalWord rels w ∈ tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s))) :
    ∀ g ∈ rightDiffSet ((wB.map (Classify.evalWord rels)).toFinset : Set (Classify.PresGroup rels)),
      g ∈ tgt.map (fun s => Classify.evalWord rels (parseClassifyWord2 s)) := by
  rintro g ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset] at hb₁ hb₂
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hb₁
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hb₂
  have heq : Classify.evalWord rels u₁ * (Classify.evalWord rels u₂)⁻¹ =
      Classify.evalWord rels (u₁ ++ Classify.wordInv u₂) := by
    rw [evalWord_append_cls, evalWord_wordInv_cls]
  rw [heq]
  exact hcov _ (List.mem_flatMap.mpr ⟨u₁, hu₁, List.mem_map.mpr ⟨u₂, hu₂, rfl⟩⟩)

private theorem cov_m159_u160_ok :
    checkFreeCover2
      (HypUnit.m159WitnessAWords ++ HypUnit.m159WitnessBWords ++
       HypUnit.m159WitnessAWords.map HypUnit.invWord2 ++
       HypUnit.m159WitnessBWords.map HypUnit.invWord2)
      wordsM159U160 = true := by decide +kernel

private theorem cov_s297_u335_ok :
    checkFreeCover2
      (s297WitnessAWords ++ s297WitnessBWords ++
       s297WitnessAWords.map HypUnit.invWord2 ++
       s297WitnessBWords.map HypUnit.invWord2)
      wordsS297U335 = true := by decide +kernel

private theorem cov_m46_u63_ok :
    checkRewriteCoverPres2 HypUnit.relsM46 m46Canons
      (HypUnit.m46WitnessAWords ++ HypUnit.m46WitnessBWords ++
       HypUnit.m46WitnessAWords.map HypUnit.invWord2 ++
       HypUnit.m46WitnessBWords.map HypUnit.invWord2)
      wordsM46U63 m46UCovMap = true := by decide +kernel

private theorem cov_m96_u79_ok :
    checkRewriteCoverClassify Classify.relsM96 m96Canons
      (m96WitnessAWords ++ m96WitnessBWords ++
       m96WitnessAWords.map Classify.wordInv ++
       m96WitnessBWords.map Classify.wordInv)
      wordsM96U79 m96UCovMap = true := by decide +kernel

private theorem cov_m46_diffL_ok :
    checkRewriteCoverPres2 HypUnit.relsM46 m46Canons
      (HypUnit.m46WitnessAWords.flatMap fun a₁ =>
        HypUnit.m46WitnessAWords.map fun a₂ => HypUnit.invWord2 a₁ ++ a₂)
      wordsM46DiffL m46DiffLCovMap = true := by decide +kernel

private theorem cov_m46_diffR_ok :
    checkRewriteCoverPres2 HypUnit.relsM46 m46Canons
      (HypUnit.m46WitnessBWords.flatMap fun b₁ =>
        HypUnit.m46WitnessBWords.map fun b₂ => b₁ ++ HypUnit.invWord2 b₂)
      wordsM46DiffR m46DiffRCovMap = true := by decide +kernel

private theorem cov_m3_diffL_ok :
    checkRewriteCoverClassify Classify.relsM3 m3Canons
      (m3WitnessAWords.flatMap fun a₁ =>
        m3WitnessAWords.map fun a₂ => Classify.wordInv a₁ ++ a₂)
      wordsM3DiffL m3DiffLCovMap = true := by decide +kernel

private theorem cov_m3_diffR_ok :
    checkRewriteCoverClassify Classify.relsM3 m3Canons
      (m3WitnessBWords.flatMap fun b₁ =>
        m3WitnessBWords.map fun b₂ => b₁ ++ Classify.wordInv b₂)
      wordsM3DiffR m3DiffRCovMap = true := by decide +kernel

theorem cover_m159_b4 : ∀ g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsM159) 4, g ∈ suppM159B4 :=
  cayleyBall4_subset_freeBall4_pres2 HypUnit.relsM159

theorem cover_m220_b4 : ∀ g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsM220) 4, g ∈ suppM220B4 :=
  cayleyBall4_subset_freeBall4_pres2 HypUnit.relsM220

theorem cover_s297_b4 : ∀ g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsS297) 4, g ∈ suppS297B4 :=
  cayleyBall4_subset_freeBall4_pres2 HypUnit.relsS297

theorem cover_m96_b4 : ∀ g ∈ cayleyBall (Classify.relSet Classify.relsM96) 4, g ∈ suppM96B4 :=
  cayleyBall4_subset_freeBall4_classify Classify.relsM96

theorem cover_m46_u63 :
    ∀ g ∈ symClosure (HypUnit.m46WitnessA : Set HypUnit.M46Pres)
      (HypUnit.m46WitnessB : Set HypUnit.M46Pres), g ∈ suppM46U63 := by
  classical
  exact symClosure_mem_of_wordList_pres2 HypUnit.relsM46 _ _ wordsM46U63
    (checkRewriteCoverPres2_sound _ _ _ _ _ cov_m46_u63_ok)

theorem cover_m159_u160 :
    ∀ g ∈ symClosure (HypUnit.m159WitnessA : Set HypUnit.M159Pres)
      (HypUnit.m159WitnessB : Set HypUnit.M159Pres), g ∈ suppM159U160 := by
  classical
  exact symClosure_mem_of_wordList_pres2 HypUnit.relsM159 _ _ wordsM159U160
    (checkFreeCover2_sound _ _ _ cov_m159_u160_ok)

theorem cover_s297_u335 :
    ∀ g ∈ symClosure (s297WitnessA : Set HypUnit.S297Pres)
      (s297WitnessB : Set HypUnit.S297Pres), g ∈ suppS297U335 := by
  classical
  exact symClosure_mem_of_wordList_pres2 HypUnit.relsS297 _ _ wordsS297U335
    (checkFreeCover2_sound _ _ _ cov_s297_u335_ok)

theorem cover_m96_u79 :
    ∀ g ∈ symClosure (m96WitnessA : Set Classify.CensusGroup96)
      (m96WitnessB : Set Classify.CensusGroup96), g ∈ suppM96U79 := by
  classical
  exact symClosure_mem_of_wordList_classify Classify.relsM96 _ _ wordsM96U79
    (checkRewriteCoverClassify_sound _ _ _ _ _ cov_m96_u79_ok)

theorem cover_m46_diffL :
    ∀ g ∈ leftDiffSet (HypUnit.m46WitnessA : Set HypUnit.M46Pres), g ∈ suppM46DiffL := by
  classical
  exact leftDiff_mem_of_wordList_pres2 HypUnit.relsM46 _ wordsM46DiffL
    (checkRewriteCoverPres2_sound _ _ _ _ _ cov_m46_diffL_ok)

theorem cover_m46_diffR :
    ∀ g ∈ rightDiffSet (HypUnit.m46WitnessB : Set HypUnit.M46Pres), g ∈ suppM46DiffR := by
  classical
  exact rightDiff_mem_of_wordList_pres2 HypUnit.relsM46 _ wordsM46DiffR
    (checkRewriteCoverPres2_sound _ _ _ _ _ cov_m46_diffR_ok)

theorem cover_m3_diffL :
    ∀ g ∈ leftDiffSet (m3WitnessA : Set Classify.CensusGroup3), g ∈ suppM3DiffL := by
  classical
  exact leftDiff_mem_of_wordList_classify Classify.relsM3 _ wordsM3DiffL
    (checkRewriteCoverClassify_sound _ _ _ _ _ cov_m3_diffL_ok)

theorem cover_m3_diffR :
    ∀ g ∈ rightDiffSet (m3WitnessB : Set Classify.CensusGroup3), g ∈ suppM3DiffR := by
  classical
  exact rightDiff_mem_of_wordList_classify Classify.relsM3 _ wordsM3DiffR
    (checkRewriteCoverClassify_sound _ _ _ _ _ cov_m3_diffR_ok)

end SatLift.Coverage
