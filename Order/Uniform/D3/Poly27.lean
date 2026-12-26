/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.Criterion
public import Order.Uniform.D3.CubicRing
public import Order.Uniform.D3.Frobenius
public import Order.Uniform.D3.Newton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 27-Variable `D₃` Polynomial System and Master Bridge Theorem

We define the polymorphic 27-variable polynomial two-chain ravel system `poly27Eval`, its exact
directional derivative `poly27Deriv`, and its `27 × 27` Jacobian `poly27Jac` over any commutative
ring `R`, prove its functoriality along ring homomorphisms, its algebraic `C²` Taylor remainder and
Lipschitz bounds, and prove the master bridge theorem `not_diffuse_of_poly27_root` converting an
exact `ℤ_[p]` root into `¬ Collision.Diffuse (SL1D3GammaK p c₀ c₁ σ k)`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-! ### Part 1: The 27-Variable `D₃` Two-Chain Polynomial System -/

/-- Parameters for the 27-variable polynomial system over a commutative ring `R`. -/
structure Poly27Params (R : Type*) [CommRing R] (c₀ c₁ : R) where
  /-- Uniformizer `π = p`. -/
  π : R
  /-- Frobenius image `σ(w)`. -/
  σw : CubicRing R c₀ c₁
  /-- Frobenius image `σ(w²)`. -/
  σw2 : CubicRing R c₀ c₁
  /-- `τ₁` multiplier on `b`: `ω * σ(ω⁻¹)`. -/
  cw₁ : CubicRing R c₀ c₁
  /-- `τ₁` multiplier on `c`: `ω * σ²(ω⁻¹)`. -/
  cw₂ : CubicRing R c₀ c₁
  /-- Chain length `L`. -/
  L : ℕ
  /-- Chain length `M`. -/
  M : ℕ
  /-- Interior index `m₁`. -/
  m₁ : ℕ
  /-- Interior index `m₂`. -/
  m₂ : ℕ
  /-- Interior index `n₁`. -/
  n₁ : ℕ
  /-- Interior index `n₂`. -/
  n₂ : ℕ
  /-- Which coordinate of `E₁, E₂, E₃` is dropped (implied by `det = 1`): `0` for `p ≠ 3`,
  `2` for `p = 3`. -/
  dropIdx : Fin 9

/-- Map `Poly27Params` along a ring homomorphism `f : R →+* S`. -/
def Poly27Params.map {R S : Type*} [CommRing R] [CommRing S] {c₀ c₁ : R}
    (f : R →+* S) (P : Poly27Params R c₀ c₁) : Poly27Params S (f c₀) (f c₁) where
  π := f P.π
  σw := CubicRing.map f P.σw
  σw2 := CubicRing.map f P.σw2
  cw₁ := CubicRing.map f P.cw₁
  cw₂ := CubicRing.map f P.cw₂
  L := P.L
  M := P.M
  m₁ := P.m₁
  m₂ := P.m₂
  n₁ := P.n₁
  n₂ := P.n₂
  dropIdx := P.dropIdx

section Poly27Def

variable {R S : Type*} [CommRing R] [CommRing S] {c₀ c₁ : R}

/-- Extract the 9 coordinates of a `Cyc3` element as a vector `Fin 9 → R`. -/
def cyc3ToFin9 (X : Cyc3 R c₀ c₁) : Fin 9 → R
  | ⟨0, _⟩ => X.a.a₀
  | ⟨1, _⟩ => X.a.a₁
  | ⟨2, _⟩ => X.a.a₂
  | ⟨3, _⟩ => X.b.a₀
  | ⟨4, _⟩ => X.b.a₁
  | ⟨5, _⟩ => X.b.a₂
  | ⟨6, _⟩ => X.c.a₀
  | ⟨7, _⟩ => X.c.a₁
  | ⟨8, _⟩ => X.c.a₂

/-- Drop index `d : Fin 9` from a `Fin 9` vector, producing a `Fin 8` vector. -/
def dropFin9 (d : Fin 9) (i : Fin 8) : Fin 9 :=
  if h : i.1 < d.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

/-- Unpack 9 entries starting at offset `off` into a `Cyc3` element (optionally adding `1`). -/
def unpackCyc3 (v : Fin 27 → R) (off : ℕ) (hoff : off + 8 < 27) (addOne : Bool) :
    Cyc3 R c₀ c₁ :=
  let o : R := if addOne then 1 else 0
  ⟨⟨v ⟨off, by omega⟩ + o, v ⟨off + 1, by omega⟩, v ⟨off + 2, by omega⟩⟩,
   ⟨v ⟨off + 3, by omega⟩, v ⟨off + 4, by omega⟩, v ⟨off + 5, by omega⟩⟩,
   ⟨v ⟨off + 6, by omega⟩, v ⟨off + 7, by omega⟩, v ⟨off + 8, by omega⟩⟩⟩

/-- Pack three `Cyc3` residuals (dropping `dropIdx` from each) and three determinant scalars into
`Fin 27 → R`. -/
def pack27 (dropIdx : Fin 9) (E₁ E₂ E₃ : Cyc3 R c₀ c₁) (d₁ d₂ d₃ : R) : Fin 27 → R :=
  fun i ↦
    if h1 : i.1 < 8 then cyc3ToFin9 E₁ (dropFin9 dropIdx ⟨i.1, h1⟩)
    else if h2 : i.1 < 16 then cyc3ToFin9 E₂ (dropFin9 dropIdx ⟨i.1 - 8, by omega⟩)
    else if h3 : i.1 < 24 then cyc3ToFin9 E₃ (dropFin9 dropIdx ⟨i.1 - 16, by omega⟩)
    else if i.1 = 24 then d₁
    else if i.1 = 25 then d₂
    else d₃

/-- Evaluate the 27-variable polynomial two-chain ravel system. -/
def poly27Eval (P : Poly27Params R c₀ c₁) (v : Fin 27 → R) : Fin 27 → R :=
  let y := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 0 (by omega) true
  let g := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 9 (by omega) true
  let h := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 18 (by omega) true
  let mul := Cyc3.mul P.σw P.σw2 P.π
  let pow := Cyc3.binPow P.σw P.σw2 P.π
  let t1 := Cyc3.tau1 P.cw₁ P.cw₂
  let t2 := Cyc3.tau2 P.σw P.σw2
  let x := mul y (pow h P.n₁)
  let E₁ := Cyc3.sub (t1 (mul x (pow g P.m₁))) y
  let E₂ := Cyc3.sub (t2 (mul y (pow h P.n₂))) (mul x (pow g P.L))
  let E₃ := Cyc3.sub (t1 (t2 (mul x (pow g P.m₂)))) (mul y (pow h P.M))
  pack27 P.dropIdx E₁ E₂ E₃
    (Cyc3.det0 P.σw P.σw2 P.π y - 1)
    (Cyc3.det0 P.σw P.σw2 P.π g - 1)
    (Cyc3.det0 P.σw P.σw2 P.π h - 1)

/-- Evaluate the directional derivative of `poly27Eval` at `v` in direction `dv`. -/
def poly27Deriv (P : Poly27Params R c₀ c₁) (v dv : Fin 27 → R) : Fin 27 → R :=
  let y := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 0 (by omega) true
  let g := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 9 (by omega) true
  let h := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 18 (by omega) true
  let dy := unpackCyc3 (c₀ := c₀) (c₁ := c₁) dv 0 (by omega) false
  let dg := unpackCyc3 (c₀ := c₀) (c₁ := c₁) dv 9 (by omega) false
  let dh := unpackCyc3 (c₀ := c₀) (c₁ := c₁) dv 18 (by omega) false
  let mul := Cyc3.mul P.σw P.σw2 P.π
  let dmul := fun Av Ad Bv Bd ↦ (mul Av Bv, Cyc3.add (mul Ad Bv) (mul Av Bd))
  let powD := Cyc3.binPowDual P.σw P.σw2 P.π
  let t1 := Cyc3.tau1 P.cw₁ P.cw₂
  let t2 := Cyc3.tau2 P.σw P.σw2
  let hn1 := powD h dh P.n₁
  let hn2 := powD h dh P.n₂
  let hM := powD h dh P.M
  let gm1 := powD g dg P.m₁
  let gm2 := powD g dg P.m₂
  let gL := powD g dg P.L
  let x := dmul y dy hn1.1 hn1.2
  let xgm1 := dmul x.1 x.2 gm1.1 gm1.2
  let dE₁ := Cyc3.sub (t1 xgm1.2) dy
  let yhn2 := dmul y dy hn2.1 hn2.2
  let xgL := dmul x.1 x.2 gL.1 gL.2
  let dE₂ := Cyc3.sub (t2 yhn2.2) xgL.2
  let xgm2 := dmul x.1 x.2 gm2.1 gm2.2
  let yhM := dmul y dy hM.1 hM.2
  let dE₃ := Cyc3.sub (t1 (t2 xgm2.2)) yhM.2
  pack27 P.dropIdx dE₁ dE₂ dE₃
    (Cyc3.dDet0 P.σw P.σw2 P.π y dy)
    (Cyc3.dDet0 P.σw P.σw2 P.π g dg)
    (Cyc3.dDet0 P.σw P.σw2 P.π h dh)

/-- The `27 × 27` Jacobian matrix of `poly27Eval` at `v`. -/
def poly27Jac (P : Poly27Params R c₀ c₁) (v : Fin 27 → R) : Matrix (Fin 27) (Fin 27) R :=
  fun i j ↦ poly27Deriv P v (fun k ↦ if k = j then 1 else 0) i

/-- Functoriality of `poly27Eval` along any ring homomorphism `f : R →+* S`. -/
theorem map_poly27Eval (f : R →+* S) (P : Poly27Params R c₀ c₁) (v : Fin 27 → R) (i : Fin 27) :
    f (poly27Eval P v i) = poly27Eval (P.map f) (fun k ↦ f (v k)) i := by
  have hunpack : ∀ (off : ℕ) (hoff : off + 8 < 27) (b : Bool),
      Cyc3.map f (unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff b) =
        unpackCyc3 (c₀ := f c₀) (c₁ := f c₁) (fun k ↦ f (v k)) off hoff b := by
    intro off hoff b
    cases b <;> refine Cyc3.ext ?_ ?_ ?_ <;>
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.map, unpackCyc3, CubicRing.map]
  have hfin9 : ∀ (X : Cyc3 R c₀ c₁) (j : Fin 9),
      f (cyc3ToFin9 X j) = cyc3ToFin9 (Cyc3.map f X) j := by
    intro X j; fin_cases j <;> rfl
  simp only [poly27Eval, Poly27Params.map, pack27]
  split_ifs <;>
    simp only [hfin9, map_sub, map_one, Cyc3.map_sub, Cyc3.map_tau1, Cyc3.map_tau2,
      Cyc3.map_mul, Cyc3.map_binPow, Cyc3.map_det0, hunpack]

/-- Functoriality of `poly27Deriv` along any ring homomorphism `f : R →+* S`. -/
theorem map_poly27Deriv (f : R →+* S) (P : Poly27Params R c₀ c₁)
    (v dv : Fin 27 → R) (i : Fin 27) :
    f (poly27Deriv P v dv i) =
      poly27Deriv (P.map f) (fun k ↦ f (v k)) (fun k ↦ f (dv k)) i := by
  have hunpack : ∀ (w : Fin 27 → R) (off : ℕ) (hoff : off + 8 < 27) (b : Bool),
      Cyc3.map f (unpackCyc3 (c₀ := c₀) (c₁ := c₁) w off hoff b) =
        unpackCyc3 (c₀ := f c₀) (c₁ := f c₁) (fun k ↦ f (w k)) off hoff b := by
    intro w off hoff b
    cases b <;> refine Cyc3.ext ?_ ?_ ?_ <;>
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.map, unpackCyc3, CubicRing.map]
  have hfin9 : ∀ (X : Cyc3 R c₀ c₁) (j : Fin 9),
      f (cyc3ToFin9 X j) = cyc3ToFin9 (Cyc3.map f X) j := by
    intro X j; fin_cases j <;> rfl
  have hpow1 : ∀ (X dX : Cyc3 R c₀ c₁) (n : ℕ),
      Cyc3.map f (Cyc3.binPowDual P.σw P.σw2 P.π X dX n).1 =
        (Cyc3.binPowDual (CubicRing.map f P.σw) (CubicRing.map f P.σw2) (f P.π)
          (Cyc3.map f X) (Cyc3.map f dX) n).1 := fun X dX n ↦
    congrArg Prod.fst (Cyc3.map_binPowDual f P.σw P.σw2 P.π X dX n)
  have hpow2 : ∀ (X dX : Cyc3 R c₀ c₁) (n : ℕ),
      Cyc3.map f (Cyc3.binPowDual P.σw P.σw2 P.π X dX n).2 =
        (Cyc3.binPowDual (CubicRing.map f P.σw) (CubicRing.map f P.σw2) (f P.π)
          (Cyc3.map f X) (Cyc3.map f dX) n).2 := fun X dX n ↦
    congrArg Prod.snd (Cyc3.map_binPowDual f P.σw P.σw2 P.π X dX n)
  simp only [poly27Deriv, Poly27Params.map, pack27]
  split_ifs <;>
    simp only [hfin9, Cyc3.map_sub, Cyc3.map_add, Cyc3.map_tau1, Cyc3.map_tau2,
      Cyc3.map_mul, Cyc3.map_dDet0, hpow1, hpow2, hunpack]

/-- Functoriality of `poly27Jac` along any ring homomorphism `f : R →+* S`. -/
theorem map_poly27Jac (f : R →+* S) (P : Poly27Params R c₀ c₁) (v : Fin 27 → R) (i j : Fin 27) :
    f (poly27Jac P v i j) = poly27Jac (P.map f) (fun k ↦ f (v k)) i j := by
  simp only [poly27Jac, map_poly27Deriv]
  congr 1
  funext k
  split_ifs <;> simp

/-- `poly27Deriv P v dv` equals the matrix-vector product `poly27Jac P v *ᵥ dv`. -/
theorem poly27Deriv_eq_jac_mul (P : Poly27Params R c₀ c₁) (v dv : Fin 27 → R) (i : Fin 27) :
    poly27Deriv P v dv i = ∑ k : Fin 27, poly27Jac P v i k * dv k := by
  let mul := Cyc3.mul P.σw P.σw2 P.π
  let dm := fun Av Ad Bv Bd ↦ Cyc3.add (mul Ad Bv) (mul Av Bd)
  have hzero : ∀ j, poly27Deriv P v 0 j = 0 := by
    intro j
    have hu0 : ∀ (off : ℕ) (hoff : off + 8 < 27),
        unpackCyc3 (c₀ := c₀) (c₁ := c₁) (0 : Fin 27 → R) off hoff false = Cyc3.zero := by
      intro off hoff
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [unpackCyc3, Cyc3.zero]
    have ht1z : Cyc3.tau1 P.cw₁ P.cw₂ Cyc3.zero = Cyc3.zero := by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau1, Cyc3.zero]
    have ht2z : Cyc3.tau2 P.σw P.σw2 Cyc3.zero = Cyc3.zero := by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau2, Cyc3.zero, Cyc3.applySig_zero]
    have haddz : Cyc3.add (c₀ := c₀) (c₁ := c₁) Cyc3.zero Cyc3.zero = Cyc3.zero := by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.zero]
    have hsubz : Cyc3.sub (c₀ := c₀) (c₁ := c₁) Cyc3.zero Cyc3.zero = Cyc3.zero := by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.sub, Cyc3.zero]
    have hddet0 : ∀ X : Cyc3 R c₀ c₁, Cyc3.dDet0 P.σw P.σw2 P.π X Cyc3.zero = 0 := fun X ↦ by
      simp [Cyc3.dDet0, Cyc3.dDetCubic, Cyc3.zero, Cyc3.applySig_zero]
    have hfin9z : ∀ k : Fin 9, cyc3ToFin9 (Cyc3.zero : Cyc3 R c₀ c₁) k = 0 := fun k ↦ by
      fin_cases k <;> rfl
    simp only [poly27Deriv, hu0, Cyc3.binPowDual_zero, Cyc3.cyc3_mul_zero_left,
      Cyc3.cyc3_mul_zero_right, haddz, hsubz, ht1z, ht2z, hddet0, pack27]
    split_ifs <;> simp [hfin9z]
  have hadd : ∀ (w₁ w₂ : Fin 27 → R) (j : Fin 27),
      poly27Deriv P v (w₁ + w₂) j = poly27Deriv P v w₁ j + poly27Deriv P v w₂ j := by
    intro w₁ w₂ j
    have hu : ∀ (off : ℕ) (hoff : off + 8 < 27),
        unpackCyc3 (c₀ := c₀) (c₁ := c₁) (w₁ + w₂) off hoff false =
        Cyc3.add (unpackCyc3 w₁ off hoff false) (unpackCyc3 w₂ off hoff false) := by
      intro off hoff
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [unpackCyc3, Cyc3.add]
    have hdm_add : ∀ Av Ad₁ Ad₂ Bv Bd₁ Bd₂ : Cyc3 R c₀ c₁,
        dm Av (Cyc3.add Ad₁ Ad₂) Bv (Cyc3.add Bd₁ Bd₂) =
        Cyc3.add (dm Av Ad₁ Bv Bd₁) (dm Av Ad₂ Bv Bd₂) := fun Av Ad₁ Ad₂ Bv Bd₁ Bd₂ ↦ by
      dsimp only [dm, mul]
      rw [Cyc3.cyc3_mul_add_left, Cyc3.cyc3_mul_add_right]
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add] <;> ring
    have ht1a : ∀ X Y, Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.add X Y) =
        Cyc3.add (Cyc3.tau1 P.cw₁ P.cw₂ X) (Cyc3.tau1 P.cw₁ P.cw₂ Y) := fun X Y ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau1, Cyc3.add, mul_add]
    have ht2a : ∀ X Y, Cyc3.tau2 P.σw P.σw2 (Cyc3.add X Y) =
        Cyc3.add (Cyc3.tau2 P.σw P.σw2 X) (Cyc3.tau2 P.σw P.σw2 Y) := fun X Y ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau2, Cyc3.add, Cyc3.applySig_add]
    have hsuba : ∀ A₁ A₂ B₁ B₂ : Cyc3 R c₀ c₁,
        Cyc3.sub (Cyc3.add A₁ A₂) (Cyc3.add B₁ B₂) =
        Cyc3.add (Cyc3.sub A₁ B₁) (Cyc3.sub A₂ B₂) := fun _ _ _ _ ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub] <;> ring
    have hddeta : ∀ X d₁ d₂ : Cyc3 R c₀ c₁,
        Cyc3.dDet0 P.σw P.σw2 P.π X (Cyc3.add d₁ d₂) =
        Cyc3.dDet0 P.σw P.σw2 P.π X d₁ + Cyc3.dDet0 P.σw P.σw2 P.π X d₂ := fun X d₁ d₂ ↦ by
      have hc : Cyc3.dDetCubic P.σw P.σw2 P.π X (Cyc3.add d₁ d₂) =
          Cyc3.dDetCubic P.σw P.σw2 P.π X d₁ + Cyc3.dDetCubic P.σw P.σw2 P.π X d₂ := by
        dsimp only [Cyc3.dDetCubic, Cyc3.add]
        simp only [Cyc3.applySig_add]
        ring
      exact congrArg CubicRing.a₀ hc
    have hfin9 : ∀ (X Y : Cyc3 R c₀ c₁) (k : Fin 9),
        cyc3ToFin9 (Cyc3.add X Y) k = cyc3ToFin9 X k + cyc3ToFin9 Y k := fun X Y k ↦ by
      fin_cases k <;> rfl
    dsimp only [poly27Deriv]
    simp only [hu, Cyc3.binPowDual_fst, Cyc3.binPowDual_add]
    change pack27 P.dropIdx _ _ _ _ _ _ j =
      pack27 P.dropIdx _ _ _ _ _ _ j + pack27 P.dropIdx _ _ _ _ _ _ j
    simp only [pack27]
    split_ifs
    · rw [← hfin9]; congr 1
      change Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (dm _ (dm _ _ _ _) _ _)) _ =
        Cyc3.add (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (dm _ (dm _ _ _ _) _ _)) _)
          (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (dm _ (dm _ _ _ _) _ _)) _)
      simp only [hdm_add, ht1a, hsuba]
    · rw [← hfin9]; congr 1
      change Cyc3.sub (Cyc3.tau2 P.σw P.σw2 (dm _ _ _ _)) (dm _ (dm _ _ _ _) _ _) =
        Cyc3.add (Cyc3.sub (Cyc3.tau2 P.σw P.σw2 (dm _ _ _ _)) (dm _ (dm _ _ _ _) _ _))
          (Cyc3.sub (Cyc3.tau2 P.σw P.σw2 (dm _ _ _ _)) (dm _ (dm _ _ _ _) _ _))
      simp only [hdm_add, ht2a, hsuba]
    · rw [← hfin9]; congr 1
      change Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.tau2 P.σw P.σw2 (dm _ (dm _ _ _ _) _ _)))
        (dm _ _ _ _) =
        Cyc3.add
          (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.tau2 P.σw P.σw2 (dm _ (dm _ _ _ _) _ _)))
            (dm _ _ _ _))
          (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.tau2 P.σw P.σw2 (dm _ (dm _ _ _ _) _ _)))
            (dm _ _ _ _))
      simp only [hdm_add, ht2a, ht1a, hsuba]
    · exact hddeta _ _ _
    · exact hddeta _ _ _
    · exact hddeta _ _ _
  have hsmul : ∀ (r : R) (w : Fin 27 → R) (j : Fin 27),
      poly27Deriv P v (fun k ↦ r * w k) j = r * poly27Deriv P v w j := by
    intro r w j
    have hu : ∀ (off : ℕ) (hoff : off + 8 < 27),
        unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun k ↦ r * w k) off hoff false =
        Cyc3.smul r (unpackCyc3 w off hoff false) := by
      intro off hoff
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [unpackCyc3, Cyc3.smul, CubicRing.ofBase]
    have hdm_smul : ∀ Av Ad Bv Bd : Cyc3 R c₀ c₁,
        dm Av (Cyc3.smul r Ad) Bv (Cyc3.smul r Bd) = Cyc3.smul r (dm Av Ad Bv Bd) :=
      fun Av Ad Bv Bd ↦ by
        dsimp only [dm, mul]
        rw [Cyc3.cyc3_mul_smul_left, Cyc3.cyc3_mul_smul_right]
        refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.smul, mul_add]
    have ht1s : ∀ X, Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.smul r X) =
        Cyc3.smul r (Cyc3.tau1 P.cw₁ P.cw₂ X) := fun X ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau1, Cyc3.smul] <;> ring
    have ht2s : ∀ X, Cyc3.tau2 P.σw P.σw2 (Cyc3.smul r X) =
        Cyc3.smul r (Cyc3.tau2 P.σw P.σw2 X) := fun X ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau2, Cyc3.smul, Cyc3.applySig_smul]
    have hsubs : ∀ X Y : Cyc3 R c₀ c₁,
        Cyc3.sub (Cyc3.smul r X) (Cyc3.smul r Y) = Cyc3.smul r (Cyc3.sub X Y) := fun X Y ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.sub, Cyc3.smul, mul_sub]
    have hddets : ∀ X dX : Cyc3 R c₀ c₁,
        Cyc3.dDet0 P.σw P.σw2 P.π X (Cyc3.smul r dX) =
        r * Cyc3.dDet0 P.σw P.σw2 P.π X dX := fun X dX ↦ by
      have hc : Cyc3.dDetCubic P.σw P.σw2 P.π X (Cyc3.smul r dX) =
          CubicRing.ofBase r * Cyc3.dDetCubic P.σw P.σw2 P.π X dX := by
        dsimp only [Cyc3.dDetCubic, Cyc3.smul]
        simp only [Cyc3.applySig_smul]
        ring
      have h0 := congrArg CubicRing.a₀ hc
      simpa [Cyc3.dDet0, CubicRing.ofBase] using h0
    have hfin9 : ∀ (X : Cyc3 R c₀ c₁) (k : Fin 9),
        cyc3ToFin9 (Cyc3.smul r X) k = r * cyc3ToFin9 X k := fun X k ↦ by
      fin_cases k <;> simp [cyc3ToFin9, Cyc3.smul, CubicRing.ofBase]
    dsimp only [poly27Deriv]
    simp only [hu, Cyc3.binPowDual_fst, Cyc3.binPowDual_smul]
    simp only [pack27]
    split_ifs
    · rw [← hfin9]; congr 1
      change Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (dm _ (dm _ _ _ _) _ _)) _ = _
      rw [hdm_smul, hdm_smul, ht1s, hsubs]
    · rw [← hfin9]; congr 1
      change Cyc3.sub (Cyc3.tau2 P.σw P.σw2 (dm _ _ _ _)) (dm _ (dm _ _ _ _) _ _) = _
      rw [hdm_smul, hdm_smul, hdm_smul, ht2s, hsubs]
    · rw [← hfin9]; congr 1
      change Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.tau2 P.σw P.σw2 (dm _ (dm _ _ _ _) _ _)))
        (dm _ _ _ _) = _
      rw [hdm_smul, hdm_smul, hdm_smul, ht2s, ht1s, hsubs]
    · exact hddets _ _
    · exact hddets _ _
    · exact hddets _ _
  have hsum_lin : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Fin 27 → R),
      poly27Deriv P v (fun t ↦ ∑ k ∈ s, f k t) i = ∑ k ∈ s, poly27Deriv P v (f k) i := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero i
    | insert a s ha ih =>
      have heq : (fun t ↦ ∑ k ∈ insert a s, f k t) = f a + (fun t ↦ ∑ k ∈ s, f k t) := by
        funext t; simp [Finset.sum_insert ha]
      rw [heq, hadd, ih, Finset.sum_insert ha]
  have hdv : dv = fun t ↦ ∑ k : Fin 27, dv k * (if t = k then 1 else 0) := by
    funext t; simp [Finset.sum_ite_eq]
  conv_lhs => rw [hdv]
  rw [hsum_lin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsmul, mul_comm]
  rfl

/-- `C²` Taylor remainder bound for `poly27Eval` and `poly27Jac`. -/
theorem poly27_taylor (P : Poly27Params R c₀ c₁) (v h : Fin 27 → R) (d : R)
    (hh : ∀ i, d ∣ h i) (j : Fin 27) :
    d ^ 2 ∣ (poly27Eval P (v + h) j - poly27Eval P v j - ∑ k, poly27Jac P v j k * h k) := by
  rw [← poly27Deriv_eq_jac_mul]
  have hunpack_c2 : ∀ (off : ℕ) (hoff : off + 8 < 27),
      Cyc3.C2 d (unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff true)
        (unpackCyc3 (v + h) off hoff true) (unpackCyc3 h off hoff false) := by
    intro off hoff
    have hsub1 : Cyc3.sub (unpackCyc3 (c₀ := c₀) (c₁ := c₁) (v + h) off hoff true)
        (unpackCyc3 v off hoff true) = unpackCyc3 h off hoff false := by
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [unpackCyc3, Cyc3.sub, Pi.add_apply]
    refine ⟨?_, ?_⟩
    · rw [hsub1]
      exact ⟨⟨by simpa [unpackCyc3] using hh ⟨off, by omega⟩, hh _, hh _⟩,
        ⟨hh _, hh _, hh _⟩, ⟨hh _, hh _, hh _⟩⟩
    · rw [hsub1, Cyc3.sub_self]
      exact Cyc3.dvd_zero _
  have hy := hunpack_c2 0 (by omega)
  have hg := hunpack_c2 9 (by omega)
  have hh_c2 := hunpack_c2 18 (by omega)
  have hhn1 := Cyc3.c2_binPow P.σw P.σw2 P.π hh_c2 P.n₁
  have hhn2 := Cyc3.c2_binPow P.σw P.σw2 P.π hh_c2 P.n₂
  have hhM := Cyc3.c2_binPow P.σw P.σw2 P.π hh_c2 P.M
  have hgm1 := Cyc3.c2_binPow P.σw P.σw2 P.π hg P.m₁
  have hgm2 := Cyc3.c2_binPow P.σw P.σw2 P.π hg P.m₂
  have hgL := Cyc3.c2_binPow P.σw P.σw2 P.π hg P.L
  have hx := Cyc3.c2_mul P.σw P.σw2 P.π hy hhn1
  have hE1 := Cyc3.c2_sub (Cyc3.c2_tau1 P.cw₁ P.cw₂ (Cyc3.c2_mul P.σw P.σw2 P.π hx hgm1)) hy
  have hE2 := Cyc3.c2_sub (Cyc3.c2_tau2 P.σw P.σw2 (Cyc3.c2_mul P.σw P.σw2 P.π hy hhn2))
    (Cyc3.c2_mul P.σw P.σw2 P.π hx hgL)
  have hE3 := Cyc3.c2_sub
    (Cyc3.c2_tau1 P.cw₁ P.cw₂ (Cyc3.c2_tau2 P.σw P.σw2 (Cyc3.c2_mul P.σw P.σw2 P.π hx hgm2)))
    (Cyc3.c2_mul P.σw P.σw2 P.π hy hhM)
  have hfin9 : ∀ {X X' dX : Cyc3 R c₀ c₁}, Cyc3.C2 d X X' dX →
      ∀ idx : Fin 9, d ^ 2 ∣ (cyc3ToFin9 X' idx - cyc3ToFin9 X idx - cyc3ToFin9 dX idx) := by
    intro X X' dX hC idx
    have h2 := hC.2
    fin_cases idx
    · exact h2.1.1
    · exact h2.1.2.1
    · exact h2.1.2.2
    · exact h2.2.1.1
    · exact h2.2.1.2.1
    · exact h2.2.1.2.2
    · exact h2.2.2.1
    · exact h2.2.2.2.1
    · exact h2.2.2.2.2
  simp only [poly27Eval, poly27Deriv, pack27, Cyc3.binPowDual_fst]
  split_ifs
  · exact hfin9 hE1 _
  · exact hfin9 hE2 _
  · exact hfin9 hE3 _
  · have := Cyc3.c2_det0 P.σw P.σw2 P.π hy; convert this using 1; ring
  · have := Cyc3.c2_det0 P.σw P.σw2 P.π hg; convert this using 1; ring
  · have := Cyc3.c2_det0 P.σw P.σw2 P.π hh_c2; convert this using 1; ring

/-- Lipschitz divisibility for `poly27Jac`. -/
theorem poly27_lip (P : Poly27Params R c₀ c₁) (v h : Fin 27 → R) (d : R)
    (hh : ∀ i, d ∣ h i) (j k : Fin 27) :
    d ∣ (poly27Jac P (v + h) j k - poly27Jac P v j k) := by
  simp only [poly27Jac]
  let dv : Fin 27 → R := fun t ↦ if t = k then 1 else 0
  have hunpack_lip : ∀ (off : ℕ) (hoff : off + 8 < 27),
      Cyc3.Dvd d (Cyc3.sub (unpackCyc3 (c₀ := c₀) (c₁ := c₁) (v + h) off hoff true)
        (unpackCyc3 v off hoff true)) := by
    intro off hoff
    have hsub1 : Cyc3.sub (unpackCyc3 (c₀ := c₀) (c₁ := c₁) (v + h) off hoff true)
        (unpackCyc3 v off hoff true) = unpackCyc3 h off hoff false := by
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [unpackCyc3, Cyc3.sub, Pi.add_apply]
    rw [hsub1]
    exact ⟨⟨by simpa [unpackCyc3] using hh ⟨off, by omega⟩, hh _, hh _⟩,
      ⟨hh _, hh _, hh _⟩, ⟨hh _, hh _, hh _⟩⟩
  have hmul_lip : ∀ {A A' B B' : Cyc3 R c₀ c₁},
      Cyc3.Dvd d (Cyc3.sub A' A) → Cyc3.Dvd d (Cyc3.sub B' B) →
      Cyc3.Dvd d (Cyc3.sub (Cyc3.mul P.σw P.σw2 P.π A' B') (Cyc3.mul P.σw P.σw2 P.π A B)) := by
    intro A A' B B' hA hB
    have hdecomp : Cyc3.sub (Cyc3.mul P.σw P.σw2 P.π A' B') (Cyc3.mul P.σw P.σw2 P.π A B) =
        Cyc3.add (Cyc3.mul P.σw P.σw2 P.π (Cyc3.sub A' A) B')
          (Cyc3.mul P.σw P.σw2 P.π A (Cyc3.sub B' B)) := by
      rw [Cyc3.cyc3_mul_sub_left, Cyc3.cyc3_mul_sub_right]
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub]
    rw [hdecomp]
    exact Cyc3.dvd_add (Cyc3.dvd_mul_right P.σw P.σw2 P.π hA B')
      (Cyc3.dvd_mul_left P.σw P.σw2 P.π A hB)
  have hdmul_lip : ∀ {Av Av' Ad Ad' Bv Bv' Bd Bd' : Cyc3 R c₀ c₁},
      Cyc3.Dvd d (Cyc3.sub Av' Av) → Cyc3.Dvd d (Cyc3.sub Ad' Ad) →
      Cyc3.Dvd d (Cyc3.sub Bv' Bv) → Cyc3.Dvd d (Cyc3.sub Bd' Bd) →
      Cyc3.Dvd d (Cyc3.sub (Cyc3.mul P.σw P.σw2 P.π Av' Bv') (Cyc3.mul P.σw P.σw2 P.π Av Bv)) ∧
      Cyc3.Dvd d (Cyc3.sub
        (Cyc3.add (Cyc3.mul P.σw P.σw2 P.π Ad' Bv') (Cyc3.mul P.σw P.σw2 P.π Av' Bd'))
        (Cyc3.add (Cyc3.mul P.σw P.σw2 P.π Ad Bv) (Cyc3.mul P.σw P.σw2 P.π Av Bd))) := by
    intro Av Av' Ad Ad' Bv Bv' Bd Bd' hAv hAd hBv hBd
    refine ⟨hmul_lip hAv hBv, ?_⟩
    have hsub : ∀ U₁ U₂ V₁ V₂ : Cyc3 R c₀ c₁,
        Cyc3.sub (Cyc3.add U₁ U₂) (Cyc3.add V₁ V₂) =
        Cyc3.add (Cyc3.sub U₁ V₁) (Cyc3.sub U₂ V₂) := fun _ _ _ _ ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.sub] <;> ring
    rw [hsub]
    exact Cyc3.dvd_add (hmul_lip hAd hBv) (hmul_lip hAv hBd)
  have hsub_lip : ∀ {A A' B B' : Cyc3 R c₀ c₁},
      Cyc3.Dvd d (Cyc3.sub A' A) → Cyc3.Dvd d (Cyc3.sub B' B) →
      Cyc3.Dvd d (Cyc3.sub (Cyc3.sub A' B') (Cyc3.sub A B)) := fun hA hB ↦ by
    have h : ∀ A A' B B' : Cyc3 R c₀ c₁,
        Cyc3.sub (Cyc3.sub A' B') (Cyc3.sub A B) = Cyc3.sub (Cyc3.sub A' A) (Cyc3.sub B' B) :=
      fun _ _ _ _ ↦ by refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.sub] <;> ring
    rw [h]; exact Cyc3.dvd_sub hA hB
  have ht1_lip : ∀ {A A' : Cyc3 R c₀ c₁}, Cyc3.Dvd d (Cyc3.sub A' A) →
      Cyc3.Dvd d (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ A') (Cyc3.tau1 P.cw₁ P.cw₂ A)) := fun hA ↦ by
    have h : ∀ A A' : Cyc3 R c₀ c₁,
        Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ A') (Cyc3.tau1 P.cw₁ P.cw₂ A) =
        Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.sub A' A) := fun _ _ ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau1, Cyc3.sub, mul_sub]
    rw [h]; exact Cyc3.dvd_tau1 P.cw₁ P.cw₂ hA
  have ht2_lip : ∀ {A A' : Cyc3 R c₀ c₁}, Cyc3.Dvd d (Cyc3.sub A' A) →
      Cyc3.Dvd d (Cyc3.sub (Cyc3.tau2 P.σw P.σw2 A') (Cyc3.tau2 P.σw P.σw2 A)) := fun hA ↦ by
    have h : ∀ A A' : Cyc3 R c₀ c₁,
        Cyc3.sub (Cyc3.tau2 P.σw P.σw2 A') (Cyc3.tau2 P.σw P.σw2 A) =
        Cyc3.tau2 P.σw P.σw2 (Cyc3.sub A' A) := fun _ _ ↦ by
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau2, Cyc3.sub, Cyc3.applySig_sub]
    rw [h]; exact Cyc3.dvd_tau2 P.σw P.σw2 hA
  have hddet_lip : ∀ {X X' dX : Cyc3 R c₀ c₁}, Cyc3.Dvd d (Cyc3.sub X' X) →
      d ∣ (Cyc3.dDet0 P.σw P.σw2 P.π X' dX - Cyc3.dDet0 P.σw P.σw2 P.π X dX) := by
    intro X X' dX hX
    have htri : ∀ {u u' v v' w w' du dv dw : CubicRing R c₀ c₁},
        Cyc3.ElemDvd d (u' - u) → Cyc3.ElemDvd d (v' - v) → Cyc3.ElemDvd d (w' - w) →
        Cyc3.ElemDvd d ((du * v' * w' + u' * dv * w' + u' * v' * dw) -
          (du * v * w + u * dv * w + u * v * dw)) := by
      intro u u' v v' w w' du dv dw hu hv hw
      have hdecomp :
          (du * v' * w' + u' * dv * w' + u' * v' * dw) -
          (du * v * w + u * dv * w + u * v * dw) =
          du * (v' - v) * w' + du * v * (w' - w) +
          (u' - u) * dv * w' + u * dv * (w' - w) +
          (u' - u) * v' * dw + u * (v' - v) * dw := by ring
      rw [hdecomp]
      exact Cyc3.elemDvd_add
        (Cyc3.elemDvd_add
          (Cyc3.elemDvd_add
            (Cyc3.elemDvd_add
              (Cyc3.elemDvd_add
                (Cyc3.elemDvd_mul_right (Cyc3.elemDvd_mul_left du hv) w')
                (Cyc3.elemDvd_mul_left (du * v) hw))
              (Cyc3.elemDvd_mul_right (Cyc3.elemDvd_mul_right hu dv) w'))
            (Cyc3.elemDvd_mul_left (u * dv) hw))
          (Cyc3.elemDvd_mul_right (Cyc3.elemDvd_mul_right hu v') dw))
        (Cyc3.elemDvd_mul_right (Cyc3.elemDvd_mul_left u hv) dw)
    have hsig : ∀ {u u' : CubicRing R c₀ c₁}, Cyc3.ElemDvd d (u' - u) →
        Cyc3.ElemDvd d (Cyc3.applySig P.σw P.σw2 u' - Cyc3.applySig P.σw P.σw2 u) := fun h ↦ by
      rw [← Cyc3.applySig_sub]; exact Cyc3.elemDvd_applySig P.σw P.σw2 h
    have ha := hX.1; have hb := hX.2.1; have hc := hX.2.2
    let pE := CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) P.π
    have hna := htri ha (hsig ha) (hsig (hsig ha))
      (du := dX.a) (dv := Cyc3.applySig P.σw P.σw2 dX.a)
      (dw := Cyc3.applySig P.σw P.σw2 (Cyc3.applySig P.σw P.σw2 dX.a))
    have hnb := htri hb (hsig hb) (hsig (hsig hb))
      (du := dX.b) (dv := Cyc3.applySig P.σw P.σw2 dX.b)
      (dw := Cyc3.applySig P.σw P.σw2 (Cyc3.applySig P.σw P.σw2 dX.b))
    have hnc := htri hc (hsig hc) (hsig (hsig hc))
      (du := dX.c) (dv := Cyc3.applySig P.σw P.σw2 dX.c)
      (dw := Cyc3.applySig P.σw P.σw2 (Cyc3.applySig P.σw P.σw2 dX.c))
    have ht1 := htri ha (hsig hb) (hsig (hsig hc))
      (du := dX.a) (dv := Cyc3.applySig P.σw P.σw2 dX.b)
      (dw := Cyc3.applySig P.σw P.σw2 (Cyc3.applySig P.σw P.σw2 dX.c))
    have ht2 := htri hb (hsig hc) (hsig (hsig ha))
      (du := dX.b) (dv := Cyc3.applySig P.σw P.σw2 dX.c)
      (dw := Cyc3.applySig P.σw P.σw2 (Cyc3.applySig P.σw P.σw2 dX.a))
    have ht3 := htri hc (hsig ha) (hsig (hsig hb))
      (du := dX.c) (dv := Cyc3.applySig P.σw P.σw2 dX.a)
      (dw := Cyc3.applySig P.σw P.σw2 (Cyc3.applySig P.σw P.σw2 dX.b))
    have hcomb := Cyc3.elemDvd_sub
      (Cyc3.elemDvd_add (Cyc3.elemDvd_add hna (Cyc3.elemDvd_mul_left pE hnb))
        (Cyc3.elemDvd_mul_left (pE ^ 2) hnc))
      (Cyc3.elemDvd_mul_left pE (Cyc3.elemDvd_add (Cyc3.elemDvd_add ht1 ht2) ht3))
    have hdvd : Cyc3.ElemDvd d
        (Cyc3.dDetCubic P.σw P.σw2 P.π X' dX - Cyc3.dDetCubic P.σw P.σw2 P.π X dX) := by
      convert hcomb using 1
      dsimp only [Cyc3.dDetCubic, pE]
      ring
    exact hdvd.1
  have hy := hunpack_lip 0 (by omega)
  have hg := hunpack_lip 9 (by omega)
  have hh_l := hunpack_lip 18 (by omega)
  have hdy : Cyc3.Dvd d (Cyc3.sub (unpackCyc3 (c₀ := c₀) (c₁ := c₁) dv 0 (by omega) false)
      (unpackCyc3 dv 0 (by omega) false)) := by
    rw [Cyc3.sub_self]; exact Cyc3.dvd_zero d
  have hhn1 := Cyc3.binPowDual_lip P.σw P.σw2 P.π hh_l P.n₁
    (dX := unpackCyc3 dv 18 (by omega) false)
  have hhn2 := Cyc3.binPowDual_lip P.σw P.σw2 P.π hh_l P.n₂
    (dX := unpackCyc3 dv 18 (by omega) false)
  have hhM := Cyc3.binPowDual_lip P.σw P.σw2 P.π hh_l P.M
    (dX := unpackCyc3 dv 18 (by omega) false)
  have hgm1 := Cyc3.binPowDual_lip P.σw P.σw2 P.π hg P.m₁
    (dX := unpackCyc3 dv 9 (by omega) false)
  have hgm2 := Cyc3.binPowDual_lip P.σw P.σw2 P.π hg P.m₂
    (dX := unpackCyc3 dv 9 (by omega) false)
  have hgL := Cyc3.binPowDual_lip P.σw P.σw2 P.π hg P.L
    (dX := unpackCyc3 dv 9 (by omega) false)
  have hx := hdmul_lip hy hdy hhn1.1 hhn1.2
  have hE1 := hsub_lip (ht1_lip (hdmul_lip hx.1 hx.2 hgm1.1 hgm1.2).2) hdy
  have hE2 := hsub_lip (ht2_lip (hdmul_lip hy hdy hhn2.1 hhn2.2).2)
    (hdmul_lip hx.1 hx.2 hgL.1 hgL.2).2
  have hE3 := hsub_lip (ht1_lip (ht2_lip (hdmul_lip hx.1 hx.2 hgm2.1 hgm2.2).2))
    (hdmul_lip hy hdy hhM.1 hhM.2).2
  have hfin9 : ∀ {X X' : Cyc3 R c₀ c₁}, Cyc3.Dvd d (Cyc3.sub X' X) →
      ∀ idx : Fin 9, d ∣ (cyc3ToFin9 X' idx - cyc3ToFin9 X idx) := by
    intro X X' hC idx
    fin_cases idx
    · exact hC.1.1
    · exact hC.1.2.1
    · exact hC.1.2.2
    · exact hC.2.1.1
    · exact hC.2.1.2.1
    · exact hC.2.1.2.2
    · exact hC.2.2.1
    · exact hC.2.2.2.1
    · exact hC.2.2.2.2
  simp only [poly27Deriv, pack27, Cyc3.binPowDual_fst]
  split_ifs
  · exact hfin9 hE1 _
  · exact hfin9 hE2 _
  · exact hfin9 hE3 _
  · exact hddet_lip hy
  · exact hddet_lip hg
  · exact hddet_lip hh_l

end Poly27Def

/-! ### Part 2: Master Bridge from a `Poly27` Root to `¬ Collision.Diffuse` -/

section MasterBridge

variable {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}

/-- If `σ` fixes only base scalars (i.e., `σ z = z → z = ofBase z.a₀`), then `cycDet` of any
element `X` is `ofBase (det0 X)`, so `det0 X = 1` implies `det (cycMat X) = 1`. -/
theorem det_cycMat_eq_one_of_det0_eq_one
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x)
    (hfix : ∀ z : CubicPadicInt p c₀ c₁, σ z = z → z = CubicRing.ofBase z.a₀)
    (X : Cyc3 ℤ_[p] c₀ c₁)
    (hdet0 : Cyc3.det0 (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) (p : ℤ_[p]) X = 1) :
    (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c).det = 1 := by
  rw [det_cycMat]
  have hfixed : σ (cycDet σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c) =
      cycDet σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c :=
    map_cycDet σ (CubicRing.ofBase (p : ℤ_[p])) (hbase (p : ℤ_[p])) hσ3 X.a X.b X.c
  have hbase_eq := hfix _ hfixed
  have ha0 : (cycDet σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c).a₀ = 1 := by
    simpa only [Cyc3.det0, Cyc3.detCubic, Cyc3.applySig_eq_sigma σ hbase, cycDet] using hdet0
  rw [hbase_eq, ha0]
  rfl

/-- Construct an element of `SL1D3GammaK p c₀ c₁ σ k` from a `Cyc3` triple of determinant `1`
congruent to `1` modulo `p ^ k`. -/
noncomputable def mkSL1D3GammaK
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ) (k : ℕ)
    (X : Cyc3 ℤ_[p] c₀ c₁)
    (hd : (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c).det = 1)
    (hcong : CubicDvd k (X.a - 1) ∧ CubicDvd k X.b ∧ CubicDvd k X.c) :
    SL1D3GammaK p c₀ c₁ σ k :=
  ⟨⟨cycMat σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c, hd⟩,
   piMatrix_mul_cycMat σ (CubicRing.ofBase (p : ℤ_[p])) (hσ.1 _) hσ.2.1 X.a X.b X.c, by
    obtain ⟨ha, hb, hc⟩ := hcong
    change Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) _ = 1
    apply Subtype.ext
    refine Matrix.ext fun i j ↦ ?_
    change cubicToZModPow p c₀ c₁ k (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) X.a X.b X.c i j) =
      (1 : Matrix (Fin 3) (Fin 3) _) i j
    have h0 : ∀ z : CubicPadicInt p c₀ c₁, CubicDvd k z → cubicToZModPow p c₀ c₁ k z = 0 :=
      fun z hz ↦ (cubicDvd_iff_toZModPow_eq_zero k z).mp hz
    have h1 : ∀ z : CubicPadicInt p c₀ c₁, CubicDvd k (z - 1) → cubicToZModPow p c₀ c₁ k z = 1 :=
      fun z hz ↦ sub_eq_zero.mp (by simpa [map_sub, map_one] using h0 _ hz)
    have hσa : CubicDvd k (σ X.a - 1) := by
      simpa [map_sub, map_one] using cubicDvd_map_of_fixes_base σ.toRingHom hσ.1 ha
    have hσ2a : CubicDvd k (σ (σ X.a) - 1) := by
      simpa [map_sub, map_one] using cubicDvd_map_of_fixes_base σ.toRingHom hσ.1 hσa
    have hσb : CubicDvd k (σ X.b) := cubicDvd_map_of_fixes_base σ.toRingHom hσ.1 hb
    have hσ2b : CubicDvd k (σ (σ X.b)) := cubicDvd_map_of_fixes_base σ.toRingHom hσ.1 hσb
    have hσc : CubicDvd k (σ X.c) := cubicDvd_map_of_fixes_base σ.toRingHom hσ.1 hc
    have hσ2c : CubicDvd k (σ (σ X.c)) := cubicDvd_map_of_fixes_base σ.toRingHom hσ.1 hσc
    fin_cases i <;> fin_cases j
    · simpa [cycMat] using h1 _ ha
    · simpa [cycMat] using h0 _ hb
    · simpa [cycMat] using h0 _ hc
    · simp [cycMat, map_mul, h0 _ hσc]
    · simpa [cycMat] using h1 _ hσa
    · simpa [cycMat] using h0 _ hσb
    · simp [cycMat, map_mul, h0 _ hσ2b]
    · simp [cycMat, map_mul, h0 _ hσ2c]
    · simpa [cycMat] using h1 _ hσ2a⟩

/-- Canonical `Poly27Params` associated to a Frobenius lift `σ`, unit `ω`, exponents, and drop
index. -/
noncomputable def poly27ParamsOf (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (ω : (CubicPadicInt p c₀ c₁)ˣ) (L M m₁ m₂ n₁ n₂ : ℕ) (dropIdx : Fin 9) :
    Poly27Params ℤ_[p] c₀ c₁ where
  π := (p : ℤ_[p])
  σw := σ CubicRing.gen
  σw2 := σ (CubicRing.gen ^ 2)
  cw₁ := (ω : CubicPadicInt p c₀ c₁) * σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁)
  cw₂ := (ω : CubicPadicInt p c₀ c₁) * σ (σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁))
  L := L
  M := M
  m₁ := m₁
  m₂ := m₂
  n₁ := n₁
  n₂ := n₂
  dropIdx := dropIdx

/-- Unpack `pack27 dropIdx E₁ E₂ E₃ d₁ d₂ d₃ = 0` into its component equations. -/
theorem pack27_eq_zero_iff {R : Type*} [CommRing R] {c₀' c₁' : R} (dropIdx : Fin 9)
    (E₁ E₂ E₃ : Cyc3 R c₀' c₁') (d₁ d₂ d₃ : R)
    (hp : ∀ j : Fin 27, pack27 dropIdx E₁ E₂ E₃ d₁ d₂ d₃ j = 0) :
    (∀ idx : Fin 8, cyc3ToFin9 E₁ (dropFin9 dropIdx idx) = 0) ∧
    (∀ idx : Fin 8, cyc3ToFin9 E₂ (dropFin9 dropIdx idx) = 0) ∧
    (∀ idx : Fin 8, cyc3ToFin9 E₃ (dropFin9 dropIdx idx) = 0) ∧
    d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx ↦ ?_, ?_, ?_, ?_⟩
  · have h0 := hp ⟨idx.1, by omega⟩
    dsimp only [pack27] at h0
    split_ifs at h0 <;> first | exact h0 | omega
  · have h0 := hp ⟨8 + idx.1, by omega⟩
    dsimp only [pack27] at h0
    split_ifs at h0
    · omega
    · have hsub : (⟨8 + idx.1 - 8, by omega⟩ : Fin 8) = idx := by ext; dsimp; omega
      rwa [hsub] at h0
    all_goals omega
  · have h0 := hp ⟨16 + idx.1, by omega⟩
    dsimp only [pack27] at h0
    split_ifs at h0
    · omega
    · omega
    · have hsub : (⟨16 + idx.1 - 16, by omega⟩ : Fin 8) = idx := by ext; dsimp; omega
      rwa [hsub] at h0
    all_goals omega
  · have h0 := hp ⟨24, by omega⟩; dsimp only [pack27] at h0; simpa using h0
  · have h0 := hp ⟨25, by omega⟩; dsimp only [pack27] at h0; simpa using h0
  · have h0 := hp ⟨26, by omega⟩; dsimp only [pack27] at h0; simpa using h0

/-- Unpack `poly27Eval P v = 0` directly into the three matrix-equation residuals and three
determinant equations. -/
theorem poly27Eval_eq_zero_iff {R : Type*} [CommRing R] {c₀' c₁' : R}
    (P : Poly27Params R c₀' c₁') (v : Fin 27 → R)
    (hp : ∀ j : Fin 27, poly27Eval P v j = 0) :
    let y := unpackCyc3 (c₀ := c₀') (c₁ := c₁') v 0 (by omega) true
    let g := unpackCyc3 (c₀ := c₀') (c₁ := c₁') v 9 (by omega) true
    let h := unpackCyc3 (c₀ := c₀') (c₁ := c₁') v 18 (by omega) true
    let x := Cyc3.mul P.σw P.σw2 P.π y (Cyc3.binPow P.σw P.σw2 P.π h P.n₁)
    (∀ idx : Fin 8, cyc3ToFin9 (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂
      (Cyc3.mul P.σw P.σw2 P.π x (Cyc3.binPow P.σw P.σw2 P.π g P.m₁))) y)
      (dropFin9 P.dropIdx idx) = 0) ∧
    (∀ idx : Fin 8, cyc3ToFin9 (Cyc3.sub (Cyc3.tau2 P.σw P.σw2
      (Cyc3.mul P.σw P.σw2 P.π y (Cyc3.binPow P.σw P.σw2 P.π h P.n₂)))
      (Cyc3.mul P.σw P.σw2 P.π x (Cyc3.binPow P.σw P.σw2 P.π g P.L)))
      (dropFin9 P.dropIdx idx) = 0) ∧
    (∀ idx : Fin 8, cyc3ToFin9 (Cyc3.sub (Cyc3.tau1 P.cw₁ P.cw₂ (Cyc3.tau2 P.σw P.σw2
      (Cyc3.mul P.σw P.σw2 P.π x (Cyc3.binPow P.σw P.σw2 P.π g P.m₂))))
      (Cyc3.mul P.σw P.σw2 P.π y (Cyc3.binPow P.σw P.σw2 P.π h P.M)))
      (dropFin9 P.dropIdx idx) = 0) ∧
    Cyc3.det0 P.σw P.σw2 P.π y - 1 = 0 ∧
    Cyc3.det0 P.σw P.σw2 P.π g - 1 = 0 ∧
    Cyc3.det0 P.σw P.σw2 P.π h - 1 = 0 :=
  pack27_eq_zero_iff P.dropIdx _ _ _ _ _ _ hp

private theorem sl1D3GammaK_mem_a_cong
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (k : ℕ) (hk : 1 ≤ k) (A : SL1D3GammaK p c₀ c₁ σ k) :
    CubicDvd 1 (A.1.1 0 0 - 1) := by
  have hmem : Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) A.1 = 1 := A.2.2
  have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) _ ↦ M.1 0 0) hmem
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply_eq] at h00
  have hk_dvd : CubicDvd k (A.1.1 0 0 - 1) := by
    rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, map_one, h00, sub_self]
  exact cubicDvd_mono hk hk_dvd

private theorem sl1D3GammaK_eq_of_8
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ)
    (k : ℕ) (hk : 1 ≤ k)
    (dropIdx : Fin 9) (hdrop_lt : dropIdx.1 < 3)
    (u₀ : CubicPadicInt p c₀ c₁) (tr₀ : ℤ_[p])
    (htr : u₀ + σ u₀ + σ (σ u₀) = CubicRing.ofBase tr₀)
    (htr_unit : IsUnit tr₀)
    (hdrop : ∀ (a₁ a₂ : CubicPadicInt p c₀ c₁),
      (∀ idx : Fin 8,
        (dropFin9 dropIdx idx).1 < 3 →
          cyc3ToFin9 (Cyc3.sub ⟨a₁, 0, 0⟩ ⟨a₂, 0, 0⟩) (dropFin9 dropIdx idx) = 0) →
      ∃ t : ℤ_[p], a₁ - a₂ = t • u₀ ∧ ((p : ℤ_[p]) ∣ (a₁ - a₂).a₀ ∧ (p : ℤ_[p]) ∣ (a₁ - a₂).a₁ ∧
        (p : ℤ_[p]) ∣ (a₁ - a₂).a₂ → (p : ℤ_[p]) ∣ t))
    (A B : SL1D3GammaK p c₀ c₁ σ k) (AC BC : Cyc3 ℤ_[p] c₀ c₁)
    (hA : A.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a AC.b AC.c)
    (hB : B.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) BC.a BC.b BC.c)
    (h8 : ∀ idx : Fin 8, cyc3ToFin9 (Cyc3.sub AC BC) (dropFin9 dropIdx idx) = 0) :
    B = A := by
  have hgt3 : ∀ m : Fin 9, 3 ≤ m.1 → cyc3ToFin9 (Cyc3.sub AC BC) m = 0 := by
    intro m hm
    have hm9 : m.1 < 9 := m.2
    have hidx : dropFin9 dropIdx ⟨m.1 - 1, by omega⟩ = m := by
      simp only [dropFin9]
      split_ifs with hlt
      · omega
      · ext; dsimp; omega
    simpa [hidx] using h8 ⟨m.1 - 1, by omega⟩
  have hb_eq : AC.b = BC.b := by
    refine CubicRing.ext ?_ ?_ ?_
    · exact sub_eq_zero.mp (hgt3 ⟨3, by norm_num⟩ (by norm_num))
    · exact sub_eq_zero.mp (hgt3 ⟨4, by norm_num⟩ (by norm_num))
    · exact sub_eq_zero.mp (hgt3 ⟨5, by norm_num⟩ (by norm_num))
  have hc_eq : AC.c = BC.c := by
    refine CubicRing.ext ?_ ?_ ?_
    · exact sub_eq_zero.mp (hgt3 ⟨6, by norm_num⟩ (by norm_num))
    · exact sub_eq_zero.mp (hgt3 ⟨7, by norm_num⟩ (by norm_num))
    · exact sub_eq_zero.mp (hgt3 ⟨8, by norm_num⟩ (by norm_num))
  have ha_drop : ∀ idx : Fin 8, (dropFin9 dropIdx idx).1 < 3 →
      cyc3ToFin9 (Cyc3.sub ⟨AC.a, 0, 0⟩ ⟨BC.a, 0, 0⟩) (dropFin9 dropIdx idx) = 0 := by
    intro idx hlt
    have h := h8 idx
    generalize hm : dropFin9 dropIdx idx = m at h hlt ⊢
    fin_cases m <;> (dsimp at hlt ⊢; first | exact h | omega)
  obtain ⟨t, ht_sub, ht_dvd⟩ := hdrop AC.a BC.a ha_drop
  have hA_a : CubicDvd 1 (AC.a - 1) := by
    have := sl1D3GammaK_mem_a_cong σ k hk A; rwa [hA] at this
  have hB_a : CubicDvd 1 (BC.a - 1) := by
    have := sl1D3GammaK_mem_a_cong σ k hk B; rwa [hB] at this
  have hsub_dvd : CubicDvd 1 (AC.a - BC.a) := by
    have : AC.a - BC.a = (AC.a - 1) - (BC.a - 1) := by ring
    rw [this]; exact cubicDvd_sub hA_a hB_a
  have hpt : (p : ℤ_[p]) ∣ t := ht_dvd ⟨by simpa using hsub_dvd.1,
    by simpa using hsub_dvd.2.1, by simpa using hsub_dvd.2.2⟩
  have hdet_eq : cycDet σ (CubicRing.ofBase (p : ℤ_[p])) AC.a BC.b BC.c =
      cycDet σ (CubicRing.ofBase (p : ℤ_[p])) BC.a BC.b BC.c := by
    have hdA : (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a BC.b BC.c).det = 1 := by
      rw [← hb_eq, ← hc_eq, ← hA]; exact A.1.2
    have hdB : (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) BC.a BC.b BC.c).det = 1 := by
      rw [← hB]; exact B.1.2
    rw [← det_cycMat, ← det_cycMat, hdA, hdB]
  have ht0 : t = 0 :=
    eq_of_cycDet_eq_of_sub_eq_smul σ hσ.1 hB_a ht_sub hpt htr htr_unit hdet_eq
  have ha_eq : AC.a = BC.a := by
    rw [ht0, zero_smul] at ht_sub
    exact sub_eq_zero.mp ht_sub
  apply Subtype.ext; apply Subtype.ext
  rw [hB, hA, ha_eq, hb_eq, hc_eq]

private theorem sl1D3GammaK_mul_cyc
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ) (k : ℕ)
    (A B : SL1D3GammaK p c₀ c₁ σ k) (AC BC : Cyc3 ℤ_[p] c₀ c₁)
    (hA : A.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a AC.b AC.c)
    (hB : B.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) BC.a BC.b BC.c) :
    let W := Cyc3.mul (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) (p : ℤ_[p]) AC BC
    (A * B).1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) W.a W.b W.c := by
  change A.1.1 * B.1.1 = _
  rw [hA, hB]
  dsimp only [Cyc3.mul]
  simp only [Cyc3.applySig_eq_sigma σ hσ.1]
  exact cycMat_mul σ (CubicRing.ofBase (p : ℤ_[p])) (hσ.1 _) hσ.2.1 AC.a AC.b AC.c BC.a BC.b BC.c

private theorem sl1D3GammaK_pow_cyc
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ) (k : ℕ)
    (A : SL1D3GammaK p c₀ c₁ σ k) (AC : Cyc3 ℤ_[p] c₀ c₁) (n : ℕ)
    (hA : A.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a AC.b AC.c) :
    let W := Cyc3.binPow (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) (p : ℤ_[p]) AC n
    (A ^ n).1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) W.a W.b W.c := by
  have hpow_mat : ∀ r : ℕ, (A ^ r).1.1 = A.1.1 ^ r := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, pow_succ, ← ih]; rfl
  rw [hpow_mat, hA]
  exact (Cyc3.cycMat_binPow σ hσ.1 hσ.2.1 (p : ℤ_[p]) AC n).symm

private theorem sl1D3GammaK_tau1_cyc
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ) (ω : (CubicPadicInt p c₀ c₁)ˣ) (k : ℕ)
    (A : SL1D3GammaK p c₀ c₁ σ k) (AC : Cyc3 ℤ_[p] c₀ c₁)
    (hA : A.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a AC.b AC.c) :
    let W := Cyc3.tau1
      ((ω : CubicPadicInt p c₀ c₁) * σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁))
      ((ω : CubicPadicInt p c₀ c₁) * σ (σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁))) AC
    (diagConjAut σ hσ.2.1 k ω A).1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) W.a W.b W.c := by
  rw [diagConjAut_apply_val, hA]
  exact diagConjAut_cycMat σ (CubicRing.ofBase (p : ℤ_[p])) hσ.2.1 ω AC.a AC.b AC.c

private theorem sl1D3GammaK_tau2_cyc
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ) (k : ℕ)
    (A : SL1D3GammaK p c₀ c₁ σ k) (AC : Cyc3 ℤ_[p] c₀ c₁)
    (hA : A.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a AC.b AC.c) :
    let W := Cyc3.tau2 (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) AC
    (tau2Aut σ hσ.1 hσ.2.1 k A).1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) W.a W.b W.c := by
  rw [tau2Aut_apply_val, hA]
  dsimp only [Cyc3.tau2]
  simp only [Cyc3.applySig_eq_sigma σ hσ.1]
  exact cycMat_map_sigma σ (CubicRing.ofBase (p : ℤ_[p])) (hσ.1 _) AC.a AC.b AC.c

private theorem sl1D3GammaK_ne_one_of_unpack
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁) (k : ℕ)
    (v : Fin 27 → ℤ_[p]) (A : SL1D3GammaK p c₀ c₁ σ k) (off : ℕ) (hoff : off + 8 < 27)
    (hA : A.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p]))
      (unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff true).a
      (unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff true).b
      (unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff true).c)
    (hne : ∃ i : Fin 9, v ⟨off + i.1, by omega⟩ ≠ 0) : A ≠ 1 := by
  obtain ⟨i, hi⟩ := hne
  intro hA1
  let AC := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff true
  have hmat1 : cycMat σ (CubicRing.ofBase (p : ℤ_[p])) AC.a AC.b AC.c = 1 := by
    rw [← hA, hA1]; rfl
  have ha1 : AC.a = 1 := by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) _ ↦ M 0 0) hmat1
    simpa [cycMat] using this
  have hb0 : AC.b = 0 := by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) _ ↦ M 0 1) hmat1
    simpa [cycMat] using this
  have hc0 : AC.c = 0 := by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) _ ↦ M 0 2) hmat1
    simpa [cycMat] using this
  apply hi
  fin_cases i
  · have := congrArg CubicRing.a₀ ha1; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₁ ha1; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₂ ha1; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₀ hb0; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₁ hb0; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₂ hb0; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₀ hc0; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₁ hc0; simpa [AC, unpackCyc3] using this
  · have := congrArg CubicRing.a₂ hc0; simpa [AC, unpackCyc3] using this

/-- Master bridge theorem: given an exact root `v : Fin 27 → ℤ_[p]` of `poly27Eval P` (obtained
from `exists_root_of_newton_cert`) with `v ≡ 0 (mod p^k)`, nontrivial `g, h`, and a finite
automorphism subgroup `H = ⟨diagConjAut ω, tau2Aut⟩`, conclude
`¬ Collision.Diffuse (SL1D3GammaK p c₀ c₁ σ k)`. -/
theorem not_diffuse_of_poly27_root
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ)
    (hfix : ∀ z : CubicPadicInt p c₀ c₁, σ z = z → z = CubicRing.ofBase z.a₀)
    (ω : (CubicPadicInt p c₀ c₁)ˣ)
    (k : ℕ) (hk : 1 ≤ k)
    (hfinH : Finite (Subgroup.closure
      ({diagConjAut σ hσ.2.1 k ω, tau2Aut σ hσ.1 hσ.2.1 k} :
        Set (MulAut (SL1D3GammaK p c₀ c₁ σ k)))))
    (L M m₁ m₂ n₁ n₂ : ℕ)
    (hm₁ : 1 ≤ m₁) (hm₁L : m₁ < L) (hm₂ : 1 ≤ m₂) (hm₂L : m₂ < L)
    (hn₁ : 1 ≤ n₁) (hn₁M : n₁ < M) (hn₂ : 1 ≤ n₂) (hn₂M : n₂ < M)
    (dropIdx : Fin 9) (hdrop_lt : dropIdx.1 < 3)
    (u₀ : CubicPadicInt p c₀ c₁) (tr₀ : ℤ_[p])
    (htr : u₀ + σ u₀ + σ (σ u₀) = CubicRing.ofBase tr₀)
    (htr_unit : IsUnit tr₀)
    (hdrop : ∀ (a₁ a₂ : CubicPadicInt p c₀ c₁),
      (∀ idx : Fin 8,
        (dropFin9 dropIdx idx).1 < 3 →
          cyc3ToFin9 (Cyc3.sub ⟨a₁, 0, 0⟩ ⟨a₂, 0, 0⟩) (dropFin9 dropIdx idx) = 0) →
      ∃ t : ℤ_[p], a₁ - a₂ = t • u₀ ∧ ((p : ℤ_[p]) ∣ (a₁ - a₂).a₀ ∧ (p : ℤ_[p]) ∣ (a₁ - a₂).a₁ ∧
        (p : ℤ_[p]) ∣ (a₁ - a₂).a₂ → (p : ℤ_[p]) ∣ t))
    (v : Fin 27 → ℤ_[p])
    (hv_cong : ∀ i : Fin 27, (p : ℤ_[p]) ^ k ∣ v i)
    (hg_ne : ∃ i : Fin 9, v ⟨9 + i.1, by omega⟩ ≠ 0)
    (hh_ne : ∃ i : Fin 9, v ⟨18 + i.1, by omega⟩ ≠ 0)
    (hroot : ∀ j : Fin 27,
      poly27Eval (poly27ParamsOf σ ω L M m₁ m₂ n₁ n₂ dropIdx) v j = 0) :
    ¬ Collision.Diffuse (SL1D3GammaK p c₀ c₁ σ k) := by
  obtain ⟨hE1_zero, hE2_zero, hE3_zero, hd1, hd2, hd3⟩ :=
    poly27Eval_eq_zero_iff (poly27ParamsOf σ ω L M m₁ m₂ n₁ n₂ dropIdx) v hroot
  dsimp only [poly27ParamsOf] at hE1_zero hE2_zero hE3_zero hd1 hd2 hd3
  let yC := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 0 (by omega) true
  let gC := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 9 (by omega) true
  let hC := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v 18 (by omega) true
  have hdet_y : (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) yC.a yC.b yC.c).det = 1 :=
    det_cycMat_eq_one_of_det0_eq_one σ hσ.1 hσ.2.1 hfix yC (sub_eq_zero.mp hd1)
  have hdet_g : (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) gC.a gC.b gC.c).det = 1 :=
    det_cycMat_eq_one_of_det0_eq_one σ hσ.1 hσ.2.1 hfix gC (sub_eq_zero.mp hd2)
  have hdet_h : (cycMat σ (CubicRing.ofBase (p : ℤ_[p])) hC.a hC.b hC.c).det = 1 :=
    det_cycMat_eq_one_of_det0_eq_one σ hσ.1 hσ.2.1 hfix hC (sub_eq_zero.mp hd3)
  have hunpack_cong : ∀ (off : ℕ) (hoff : off + 8 < 27),
      let X := unpackCyc3 (c₀ := c₀) (c₁ := c₁) v off hoff true
      CubicDvd k (X.a - 1) ∧ CubicDvd k X.b ∧ CubicDvd k X.c := by
    intro off hoff
    refine ⟨⟨?_, ?_, ?_⟩, ⟨hv_cong _, hv_cong _, hv_cong _⟩, ⟨hv_cong _, hv_cong _, hv_cong _⟩⟩
    · simpa [unpackCyc3] using hv_cong ⟨off, by omega⟩
    · simpa [unpackCyc3] using hv_cong ⟨off + 1, by omega⟩
    · simpa [unpackCyc3] using hv_cong ⟨off + 2, by omega⟩
  obtain ⟨y, hy_val⟩ : ∃ y : SL1D3GammaK p c₀ c₁ σ k,
      y.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) yC.a yC.b yC.c :=
    ⟨mkSL1D3GammaK σ hσ k yC hdet_y (hunpack_cong 0 (by omega)), rfl⟩
  obtain ⟨g, hg_val⟩ : ∃ g : SL1D3GammaK p c₀ c₁ σ k,
      g.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) gC.a gC.b gC.c :=
    ⟨mkSL1D3GammaK σ hσ k gC hdet_g (hunpack_cong 9 (by omega)), rfl⟩
  obtain ⟨h, hh_val⟩ : ∃ h : SL1D3GammaK p c₀ c₁ σ k,
      h.1.1 = cycMat σ (CubicRing.ofBase (p : ℤ_[p])) hC.a hC.b hC.c :=
    ⟨mkSL1D3GammaK σ hσ k hC hdet_h (hunpack_cong 18 (by omega)), rfl⟩
  have hx_cyc := sl1D3GammaK_mul_cyc σ hσ k y (h ^ n₁) yC _ hy_val
    (sl1D3GammaK_pow_cyc σ hσ k h hC n₁ hh_val)
  have hE₁ : y = diagConjAut σ hσ.2.1 k ω (y * h ^ n₁ * g ^ m₁) :=
    sl1D3GammaK_eq_of_8 σ hσ k hk dropIdx hdrop_lt u₀ tr₀ htr htr_unit hdrop _ y _ yC
      (sl1D3GammaK_tau1_cyc σ hσ ω k _ _
        (sl1D3GammaK_mul_cyc σ hσ k _ _ _ _ hx_cyc (sl1D3GammaK_pow_cyc σ hσ k g gC m₁ hg_val)))
      hy_val hE1_zero
  have hE₂ : y * h ^ n₁ * g ^ L = tau2Aut σ hσ.1 hσ.2.1 k (y * h ^ n₂) :=
    sl1D3GammaK_eq_of_8 σ hσ k hk dropIdx hdrop_lt u₀ tr₀ htr htr_unit hdrop _ _ _ _
      (sl1D3GammaK_tau2_cyc σ hσ k _ _
        (sl1D3GammaK_mul_cyc σ hσ k y (h ^ n₂) yC _ hy_val
          (sl1D3GammaK_pow_cyc σ hσ k h hC n₂ hh_val)))
      (sl1D3GammaK_mul_cyc σ hσ k _ _ _ _ hx_cyc (sl1D3GammaK_pow_cyc σ hσ k g gC L hg_val))
      hE2_zero
  have hE₃' : y * h ^ M =
      diagConjAut σ hσ.2.1 k ω (tau2Aut σ hσ.1 hσ.2.1 k (y * h ^ n₁ * g ^ m₂)) :=
    sl1D3GammaK_eq_of_8 σ hσ k hk dropIdx hdrop_lt u₀ tr₀ htr htr_unit hdrop _ _ _ _
      (sl1D3GammaK_tau1_cyc σ hσ ω k _ _
        (sl1D3GammaK_tau2_cyc σ hσ k _ _
          (sl1D3GammaK_mul_cyc σ hσ k _ _ _ _ hx_cyc
            (sl1D3GammaK_pow_cyc σ hσ k g gC m₂ hg_val))))
      (sl1D3GammaK_mul_cyc σ hσ k y (h ^ M) yC _ hy_val
        (sl1D3GammaK_pow_cyc σ hσ k h hC M hh_val))
      hE3_zero
  have hg : g ≠ 1 := sl1D3GammaK_ne_one_of_unpack σ k v g 9 (by omega) hg_val hg_ne
  have hh : h ≠ 1 := sl1D3GammaK_ne_one_of_unpack σ k v h 18 (by omega) hh_val hh_ne
  let τ₁_aut := diagConjAut σ hσ.2.1 k ω
  let τ₂_aut := tau2Aut σ hσ.1 hσ.2.1 k
  let H := Subgroup.closure ({τ₁_aut, τ₂_aut} : Set (MulAut (SL1D3GammaK p c₀ c₁ σ k)))
  have _ : Finite H := hfinH
  let τ₁ : H := ⟨τ₁_aut, Subgroup.subset_closure (by simp)⟩
  let τ₂ : H := ⟨τ₂_aut, Subgroup.subset_closure (by simp)⟩
  have hE₃ :
      y * h ^ M = ((τ₁ * τ₂ : H) : MulAut (SL1D3GammaK p c₀ c₁ σ k)) (y * h ^ n₁ * g ^ m₂) := by
    rw [Subgroup.coe_mul, MulAut.mul_apply]
    exact hE₃'
  exact (not_diffuse_of_twoChain_aut H τ₁ τ₂ hg hh hm₁ hm₁L hm₂ hm₂L hn₁ hn₁M hn₂ hn₂M
    hE₁ hE₂ hE₃).2

/-- Helper for `dropIdx = 0` (`p ≠ 3`, `u₀ = 1`, `tr₀ = 3`): dropping coordinate `0` leaves
`a₁ - a₂ = t • 1`. -/
theorem drop_zero_spec {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]} (a₁ a₂ : CubicPadicInt p c₀ c₁)
    (h : ∀ idx : Fin 8, (dropFin9 ⟨0, by omega⟩ idx).1 < 3 →
      cyc3ToFin9 (Cyc3.sub ⟨a₁, 0, 0⟩ ⟨a₂, 0, 0⟩) (dropFin9 ⟨0, by omega⟩ idx) = 0) :
    ∃ t : ℤ_[p], a₁ - a₂ = t • (1 : CubicPadicInt p c₀ c₁) ∧
      ((p : ℤ_[p]) ∣ (a₁ - a₂).a₀ ∧ (p : ℤ_[p]) ∣ (a₁ - a₂).a₁ ∧
        (p : ℤ_[p]) ∣ (a₁ - a₂).a₂ → (p : ℤ_[p]) ∣ t) := by
  have h1 : (a₁ - a₂).a₁ = 0 := by
    simpa [dropFin9, cyc3ToFin9, Cyc3.sub] using h ⟨0, by omega⟩ (by decide)
  have h2 : (a₁ - a₂).a₂ = 0 := by
    simpa [dropFin9, cyc3ToFin9, Cyc3.sub] using h ⟨1, by omega⟩ (by decide)
  refine ⟨(a₁ - a₂).a₀, ?_, fun hd ↦ hd.1⟩
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [h1, h2]

/-- Helper for `dropIdx = 2` (`p = 3`, `u₀ = w²`, `tr₀ = 2`): dropping coordinate `2` leaves
`a₁ - a₂ = t • w²`. -/
theorem drop_two_spec {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]} (a₁ a₂ : CubicPadicInt p c₀ c₁)
    (h : ∀ idx : Fin 8, (dropFin9 ⟨2, by omega⟩ idx).1 < 3 →
      cyc3ToFin9 (Cyc3.sub ⟨a₁, 0, 0⟩ ⟨a₂, 0, 0⟩) (dropFin9 ⟨2, by omega⟩ idx) = 0) :
    ∃ t : ℤ_[p], a₁ - a₂ = t • ((CubicRing.gen : CubicPadicInt p c₀ c₁) ^ 2) ∧
      ((p : ℤ_[p]) ∣ (a₁ - a₂).a₀ ∧ (p : ℤ_[p]) ∣ (a₁ - a₂).a₁ ∧
        (p : ℤ_[p]) ∣ (a₁ - a₂).a₂ → (p : ℤ_[p]) ∣ t) := by
  have h0 : (a₁ - a₂).a₀ = 0 := by
    simpa [dropFin9, cyc3ToFin9, Cyc3.sub] using h ⟨0, by omega⟩ (by decide)
  have h1 : (a₁ - a₂).a₁ = 0 := by
    simpa [dropFin9, cyc3ToFin9, Cyc3.sub] using h ⟨1, by omega⟩ (by decide)
  refine ⟨(a₁ - a₂).a₂, ?_, fun hd ↦ hd.2.2⟩
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [h0, h1, CubicRing.gen, pow_two]

/-- If `σ` fixes `ℤ_[p]` and the `2 × 2` matrix of `σ - id` on `{w, w²}` has unit determinant in
`ℤ_[p]`, then every `σ`-fixed element is a base scalar `ofBase z.a₀`. -/
theorem sigma_fixed_eq_ofBase {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hdet_unit : IsUnit
      (((σ CubicRing.gen).a₁ - 1) * ((σ (CubicRing.gen ^ 2)).a₂ - 1) -
        (σ CubicRing.gen).a₂ * (σ (CubicRing.gen ^ 2)).a₁))
    (z : CubicPadicInt p c₀ c₁) (hz : σ z = z) :
    z = CubicRing.ofBase z.a₀ := by
  have hsig := Cyc3.applySig_eq_sigma σ hbase z
  rw [hz] at hsig
  have he1 : ((σ CubicRing.gen).a₁ - 1) * z.a₁ + (σ (CubicRing.gen ^ 2)).a₁ * z.a₂ = 0 := by
    have h := congrArg CubicRing.a₁ hsig
    simp only [Cyc3.applySig] at h
    linear_combination h
  have he2 : (σ CubicRing.gen).a₂ * z.a₁ + ((σ (CubicRing.gen ^ 2)).a₂ - 1) * z.a₂ = 0 := by
    have h := congrArg CubicRing.a₂ hsig
    simp only [Cyc3.applySig] at h
    linear_combination h
  let det := ((σ CubicRing.gen).a₁ - 1) * ((σ (CubicRing.gen ^ 2)).a₂ - 1) -
    (σ CubicRing.gen).a₂ * (σ (CubicRing.gen ^ 2)).a₁
  have hdz1 : det * z.a₁ = 0 := by
    dsimp only [det]
    linear_combination ((σ (CubicRing.gen ^ 2)).a₂ - 1) * he1 - (σ (CubicRing.gen ^ 2)).a₁ * he2
  have hdz2 : det * z.a₂ = 0 := by
    dsimp only [det]
    linear_combination ((σ CubicRing.gen).a₁ - 1) * he2 - (σ CubicRing.gen).a₂ * he1
  have hz1 : z.a₁ = 0 := hdet_unit.mul_right_eq_zero.mp hdz1
  have hz2 : z.a₂ = 0 := hdet_unit.mul_right_eq_zero.mp hdz2
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, hz1, hz2]

/-- Variant of `sigma_fixed_eq_ofBase` using the `a₀` and `a₁` rows of `σ - id` (used for `p = 3`,
where the `(a₁, a₂)` determinant vanishes mod 3 while the `(a₀, a₁)` determinant is `2 ≠ 0`). -/
theorem sigma_fixed_eq_ofBase_a01 {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hdet_unit : IsUnit
      ((σ CubicRing.gen).a₀ * (σ (CubicRing.gen ^ 2)).a₁ -
        (σ (CubicRing.gen ^ 2)).a₀ * ((σ CubicRing.gen).a₁ - 1)))
    (z : CubicPadicInt p c₀ c₁) (hz : σ z = z) :
    z = CubicRing.ofBase z.a₀ := by
  have hsig := Cyc3.applySig_eq_sigma σ hbase z
  rw [hz] at hsig
  have he0 : (σ CubicRing.gen).a₀ * z.a₁ + (σ (CubicRing.gen ^ 2)).a₀ * z.a₂ = 0 := by
    have h := congrArg CubicRing.a₀ hsig
    simp only [Cyc3.applySig] at h
    linear_combination h
  have he1 : ((σ CubicRing.gen).a₁ - 1) * z.a₁ + (σ (CubicRing.gen ^ 2)).a₁ * z.a₂ = 0 := by
    have h := congrArg CubicRing.a₁ hsig
    simp only [Cyc3.applySig] at h
    linear_combination h
  let det := (σ CubicRing.gen).a₀ * (σ (CubicRing.gen ^ 2)).a₁ -
    (σ (CubicRing.gen ^ 2)).a₀ * ((σ CubicRing.gen).a₁ - 1)
  have hdz1 : det * z.a₁ = 0 := by
    dsimp only [det]
    linear_combination (σ (CubicRing.gen ^ 2)).a₁ * he0 - (σ (CubicRing.gen ^ 2)).a₀ * he1
  have hdz2 : det * z.a₂ = 0 := by
    dsimp only [det]
    linear_combination (σ CubicRing.gen).a₀ * he1 - ((σ CubicRing.gen).a₁ - 1) * he0
  have hz1 : z.a₁ = 0 := hdet_unit.mul_right_eq_zero.mp hdz1
  have hz2 : z.a₂ = 0 := hdet_unit.mul_right_eq_zero.mp hdz2
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, hz1, hz2]

/-- Modular Hensel uniqueness for cubic roots: if `r` is an exact root of `X³ + c₁ X + c₀` and
`r_approx` satisfies `X³ + c₁ X + c₀ ≡ 0 (mod p^s)` and `r ≡ r_approx (mod p)` with invertible
derivative mod `p`, then `r ≡ r_approx (mod p^s)`. -/
theorem cubicDvd_of_cubic_root_mod_pow {s : ℕ}
    (r r_approx inv₀ : CubicPadicInt p c₀ c₁)
    (hr : r ^ 3 + CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀ = 0)
    (ha : CubicDvd s (r_approx ^ 3 + CubicRing.ofBase c₁ * r_approx + CubicRing.ofBase c₀))
    (hmod1 : CubicDvd 1 (r - r_approx))
    (hinv : CubicDvd 1 ((3 * r ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1)) :
    CubicDvd s (r - r_approx) := by
  suffices h : ∀ n ≤ s, CubicDvd n (r - r_approx) from h s le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [cubicDvd_iff_exists_smul]; exact ⟨r - r_approx, by simp⟩
  | succ m ih =>
    have hm : CubicDvd m (r - r_approx) := ih (by omega)
    have hPa : CubicDvd (m + 1)
        (r_approx ^ 3 + CubicRing.ofBase c₁ * r_approx + CubicRing.ofBase c₀) :=
      cubicDvd_mono hn ha
    let S := r ^ 2 + r * r_approx + r_approx ^ 2 + CubicRing.ofBase c₁
    have hfact : (r - r_approx) * S =
        -(r_approx ^ 3 + CubicRing.ofBase c₁ * r_approx + CubicRing.ofBase c₀) := by
      have : (r - r_approx) * S =
          (r ^ 3 + CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀) -
          (r_approx ^ 3 + CubicRing.ofBase c₁ * r_approx + CubicRing.ofBase c₀) := by
        simp only [S]; ring
      rw [this, hr, zero_sub]
    have hU : CubicDvd 1 (S * inv₀ - 1) := by
      have hdecomp : S * inv₀ - 1 =
          ((3 * r ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1) -
          (r - r_approx) * (2 * r + r_approx) * inv₀ := by
        simp only [S]; ring
      rw [hdecomp]
      exact cubicDvd_sub hinv (cubicDvd_mul_right (cubicDvd_mul_right hmod1 _) _)
    have hid : r - r_approx =
        (r - r_approx) * S * inv₀ - (r - r_approx) * (S * inv₀ - 1) := by ring
    rw [hid, hfact]
    exact cubicDvd_sub (cubicDvd_mul_right (cubicDvd_neg hPa) inv₀)
      (cubicDvd_mul (m := m) (n := 1) hm hU)

/-- Modular Hensel uniqueness for `N`-th roots of unity: if `ω ^ N = 1`,
`ω_approx ^ N ≡ 1 (mod p^s)`, `ω ≡ ω_approx (mod p)`, and `(N * ω ^ (N - 1)) * inv₀ ≡ 1 (mod p)`,
then `ω ≡ ω_approx (mod p^s)`. -/
theorem cubicDvd_of_root_of_unity_mod_pow {N s : ℕ}
    (ω ω_approx inv₀ : CubicPadicInt p c₀ c₁)
    (hω : ω ^ N = 1)
    (ha : CubicDvd s (ω_approx ^ N - 1))
    (hmod1 : CubicDvd 1 (ω - ω_approx))
    (hinv : CubicDvd 1 ((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) * inv₀ - 1)) :
    CubicDvd s (ω - ω_approx) := by
  suffices h : ∀ n ≤ s, CubicDvd n (ω - ω_approx) from h s le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [cubicDvd_iff_exists_smul]; exact ⟨ω - ω_approx, by simp⟩
  | succ m ih =>
    have hm : CubicDvd m (ω - ω_approx) := ih (by omega)
    have hPa : CubicDvd (m + 1) (ω_approx ^ N - 1) := cubicDvd_mono hn ha
    obtain ⟨Q, hQ⟩ := pow_sub_pow_eq_mul_deriv_add ω_approx ω N
    let S := (N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (ω_approx - ω) * Q
    have hfact : (ω - ω_approx) * S = -(ω_approx ^ N - 1) := by
      have : ω_approx ^ N - 1 = (ω_approx - ω) * S := by rw [← hω]; exact hQ
      rw [this]; ring
    have hU : CubicDvd 1 (S * inv₀ - 1) := by
      have hdecomp : S * inv₀ - 1 =
          ((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) * inv₀ - 1) -
          (ω - ω_approx) * Q * inv₀ := by
        simp only [S]; ring
      rw [hdecomp]
      exact cubicDvd_sub hinv (cubicDvd_mul_right (cubicDvd_mul_right hmod1 _) _)
    have hid : ω - ω_approx =
        (ω - ω_approx) * S * inv₀ - (ω - ω_approx) * (S * inv₀ - 1) := by ring
    rw [hid, hfact]
    exact cubicDvd_sub (cubicDvd_mul_right (cubicDvd_neg hPa) inv₀)
      (cubicDvd_mul (m := m) (n := 1) hm hU)

end MasterBridge

end Collision.D3.Proof
end
