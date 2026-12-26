/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Poly27
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fast Kernel-Decidable Modular Certificate Verification

This file mirrors the polymorphic 27-variable `D₃` polynomial system (`poly27Eval`, `poly27Jac`)
in pure `ℕ` modular arithmetic (`CubNat`, `CycNat`, `Poly27NatParams`) and verifies binary
exponentiations and their dual derivatives via step-by-step witness chains (`checkPowWit`,
`checkPowDualWit`). Because every witness step checks a depth-2 identity on literal values,
kernel `decide` executes in linear time with shallow recursion depth and default compiler limits,
checked strictly inside the Lean kernel.

We prove soundness into `ZMod m` and assemble `not_diffuse_of_nat_cert`, connecting the boolean
checks directly to `exists_root_of_newton_cert` and `not_diffuse_of_poly27_root`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-! ### Part 1: Pure-`ℕ` Modular Arithmetic (`CubNat` and `CycNat`) -/

/-- Modular subtraction `(a - b) mod m` in `ℕ`. -/
def subNat (m a b : ℕ) : ℕ :=
  (a + m - b % m) % m

theorem natCast_subNat {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    ((subNat m a b : ℕ) : ZMod m) = (a : ZMod m) - (b : ZMod m) := by
  unfold subNat
  have hle : b % m ≤ a + m := le_trans (Nat.le_of_lt (Nat.mod_lt b hm)) (Nat.le_add_left m a)
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod]

/-- Modular cubic element `(a₀, a₁, a₂)` represented as natural numbers mod `m`. -/
structure CubNat where
  /-- Constant coefficient. -/
  a₀ : ℕ
  /-- Coefficient of `w`. -/
  a₁ : ℕ
  /-- Coefficient of `w²`. -/
  a₂ : ℕ
  deriving DecidableEq, Repr

namespace CubNat

/-- Zero in `CubNat`. -/
def zero : CubNat := ⟨0, 0, 0⟩

/-- Multiplicative identity in `CubNat`. -/
def one : CubNat := ⟨1, 0, 0⟩

/-- Embed a scalar in `CubNat`. -/
def ofBase (a : ℕ) : CubNat := ⟨a, 0, 0⟩

/-- Reduce coordinates modulo `m`. -/
def mod (m : ℕ) (x : CubNat) : CubNat :=
  ⟨x.a₀ % m, x.a₁ % m, x.a₂ % m⟩

/-- Cast `CubNat` into `CubicRing (ZMod m) c₀ c₁`. -/
def toCubic (m : ℕ) (c₀ c₁ : ZMod m) (x : CubNat) : CubicRing (ZMod m) c₀ c₁ :=
  ⟨x.a₀, x.a₁, x.a₂⟩

/-- Cast `CubNat` into `CubicPadicInt p c₀ c₁`. -/
noncomputable def toPadic {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]} (x : CubNat) :
    CubicPadicInt p c₀ c₁ :=
  ⟨(x.a₀ : ℤ_[p]), (x.a₁ : ℤ_[p]), (x.a₂ : ℤ_[p])⟩

/-- Addition mod `m`. -/
def add (m : ℕ) (x y : CubNat) : CubNat :=
  ⟨(x.a₀ + y.a₀) % m, (x.a₁ + y.a₁) % m, (x.a₂ + y.a₂) % m⟩

/-- Subtraction mod `m`. -/
def sub (m : ℕ) (x y : CubNat) : CubNat :=
  ⟨subNat m x.a₀ y.a₀, subNat m x.a₁ y.a₁, subNat m x.a₂ y.a₂⟩

/-- Scalar multiplication mod `m`. -/
def smul (m s : ℕ) (x : CubNat) : CubNat :=
  ⟨(s * x.a₀) % m, (s * x.a₁) % m, (s * x.a₂) % m⟩

/-- Multiplication mod `m` using `nc₀ ≡ -c₀ (mod m)` and `nc₁ ≡ -c₁ (mod m)`. -/
def mul (m nc₀ nc₁ : ℕ) (x y : CubNat) : CubNat :=
  let p12 := (x.a₁ * y.a₂ + x.a₂ * y.a₁) % m
  let p22 := (x.a₂ * y.a₂) % m
  ⟨(x.a₀ * y.a₀ + nc₀ * p12) % m,
   (x.a₀ * y.a₁ + x.a₁ * y.a₀ + nc₁ * p12 + nc₀ * p22) % m,
   (x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀ + nc₁ * p22) % m⟩

/-- Apply `σ` specified by `σw = σ(w)` and `σw2 = σ(w²)` mod `m`. -/
def applySig (m : ℕ) (σw σw2 x : CubNat) : CubNat :=
  ⟨(x.a₀ + x.a₁ * σw.a₀ + x.a₂ * σw2.a₀) % m,
   (x.a₁ * σw.a₁ + x.a₂ * σw2.a₁) % m,
   (x.a₁ * σw.a₂ + x.a₂ * σw2.a₂) % m⟩

/-- Structurally recursive binary exponentiation in `CubNat` mod `m` (exact for `n < 2 ^ fuel`). -/
def binPowAux (m nc₀ nc₁ : ℕ) (x : CubNat) : ℕ → ℕ → CubNat
  | 0, _ => one
  | fuel + 1, n =>
    if n = 0 then one
    else
      let half := binPowAux m nc₀ nc₁ x fuel (n / 2)
      let sq := mul m nc₀ nc₁ half half
      if n % 2 = 0 then sq else mul m nc₀ nc₁ sq x

/-- Binary exponentiation in `CubNat` mod `m` (exact for `n < 2 ^ 10`). -/
def binPow (m nc₀ nc₁ : ℕ) (x : CubNat) (n : ℕ) : CubNat :=
  binPowAux m nc₀ nc₁ x 10 n

theorem mod_toCubic (m : ℕ) (c₀ c₁ : ZMod m) (x : CubNat) :
    (x.mod m).toCubic m c₀ c₁ = x.toCubic m c₀ c₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [mod, toCubic, ZMod.natCast_mod]

theorem zero_toCubic (m : ℕ) (c₀ c₁ : ZMod m) : zero.toCubic m c₀ c₁ = 0 := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [zero, toCubic]

theorem one_toCubic (m : ℕ) (c₀ c₁ : ZMod m) : one.toCubic m c₀ c₁ = 1 := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [one, toCubic]

theorem ofBase_toCubic (m : ℕ) (c₀ c₁ : ZMod m) (a : ℕ) :
    (ofBase a).toCubic m c₀ c₁ = CubicRing.ofBase (a : ZMod m) := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [ofBase, toCubic, CubicRing.ofBase]

theorem add_toCubic (m : ℕ) (c₀ c₁ : ZMod m) (x y : CubNat) :
    (add m x y).toCubic m c₀ c₁ = x.toCubic m c₀ c₁ + y.toCubic m c₀ c₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [add, toCubic, ZMod.natCast_mod]

theorem sub_toCubic {m : ℕ} (hm : 0 < m) (c₀ c₁ : ZMod m) (x y : CubNat) :
    (sub m x y).toCubic m c₀ c₁ = x.toCubic m c₀ c₁ - y.toCubic m c₀ c₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [sub, toCubic, natCast_subNat hm]

theorem smul_toCubic (m : ℕ) (c₀ c₁ : ZMod m) (s : ℕ) (x : CubNat) :
    (smul m s x).toCubic m c₀ c₁ = CubicRing.ofBase (s : ZMod m) * x.toCubic m c₀ c₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [smul, toCubic, CubicRing.ofBase, ZMod.natCast_mod]

theorem mul_toCubic {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁) (x y : CubNat) :
    (mul m nc₀ nc₁ x y).toCubic m c₀ c₁ = x.toCubic m c₀ c₁ * y.toCubic m c₀ c₁ := by
  refine CubicRing.ext ?_ ?_ ?_
  · simp [mul, toCubic, ZMod.natCast_mod, hnc₀]; ring
  · simp [mul, toCubic, ZMod.natCast_mod, hnc₀, hnc₁]; ring
  · simp [mul, toCubic, ZMod.natCast_mod, hnc₁]; ring

theorem applySig_toCubic (m : ℕ) (c₀ c₁ : ZMod m) (σw σw2 x : CubNat) :
    (applySig m σw σw2 x).toCubic m c₀ c₁ =
      Cyc3.applySig (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (x.toCubic m c₀ c₁) := by
  refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [applySig, toCubic, Cyc3.applySig, ZMod.natCast_mod]

theorem binPowAux_toCubic {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁) (x : CubNat) :
    ∀ fuel n : ℕ, n < 2 ^ fuel →
      (binPowAux m nc₀ nc₁ x fuel n).toCubic m c₀ c₁ = (x.toCubic m c₀ c₁) ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0; rw [binPowAux, one_toCubic, pow_zero]
  | fuel + 1, n, hn => by
    rw [binPowAux]
    split_ifs with h0 hev
    · subst h0; rw [one_toCubic, pow_zero]
    · have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [mul_toCubic hnc₀ hnc₁, binPowAux_toCubic hnc₀ hnc₁ x fuel (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [mul_toCubic hnc₀ hnc₁, mul_toCubic hnc₀ hnc₁,
        binPowAux_toCubic hnc₀ hnc₁ x fuel (n / 2) hhalf, ← pow_add, ← pow_succ]
      congr 1; omega

theorem binPow_toCubic {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁) (x : CubNat)
    {n : ℕ} (hn : n < 2 ^ 10) :
    (binPow m nc₀ nc₁ x n).toCubic m c₀ c₁ = (x.toCubic m c₀ c₁) ^ n :=
  binPowAux_toCubic hnc₀ hnc₁ x 10 n hn

/-- Check equality of two `CubNat` values modulo `m`. -/
def eqMod (m : ℕ) (x y : CubNat) : Bool :=
  x.a₀ % m == y.a₀ % m && x.a₁ % m == y.a₁ % m && x.a₂ % m == y.a₂ % m

theorem eqMod_sound (m : ℕ) (c₀ c₁ : ZMod m) (x y : CubNat) (h : eqMod m x y = true) :
    x.toCubic m c₀ c₁ = y.toCubic m c₀ c₁ := by
  simp only [eqMod, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine CubicRing.ext ?_ ?_ ?_
  · rw [toCubic, toCubic, ← ZMod.natCast_mod x.a₀, ← ZMod.natCast_mod y.a₀, h0]
  · rw [toCubic, toCubic, ← ZMod.natCast_mod x.a₁, ← ZMod.natCast_mod y.a₁, h1]
  · rw [toCubic, toCubic, ← ZMod.natCast_mod x.a₂, ← ZMod.natCast_mod y.a₂, h2]

end CubNat

/-- Modular cyclic algebra element `(a, b, c)` over `CubNat`. -/
structure CycNat where
  /-- Diagonal entry `a`. -/
  a : CubNat
  /-- First off-diagonal entry `b`. -/
  b : CubNat
  /-- Second off-diagonal entry `c`. -/
  c : CubNat
  deriving DecidableEq, Repr

namespace CycNat

/-- Zero in `CycNat`. -/
def zero : CycNat := ⟨CubNat.zero, CubNat.zero, CubNat.zero⟩

/-- Identity in `CycNat`. -/
def one : CycNat := ⟨CubNat.one, CubNat.zero, CubNat.zero⟩

/-- Cast `CycNat` into `Cyc3 (ZMod m) c₀ c₁`. -/
def toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) (X : CycNat) : Cyc3 (ZMod m) c₀ c₁ :=
  ⟨X.a.toCubic m c₀ c₁, X.b.toCubic m c₀ c₁, X.c.toCubic m c₀ c₁⟩

/-- Check equality of two `CycNat` values modulo `m`. -/
def eqMod (m : ℕ) (X Y : CycNat) : Bool :=
  CubNat.eqMod m X.a Y.a && CubNat.eqMod m X.b Y.b && CubNat.eqMod m X.c Y.c

theorem eqMod_sound (m : ℕ) (c₀ c₁ : ZMod m) (X Y : CycNat) (h : eqMod m X Y = true) :
    X.toCyc3 m c₀ c₁ = Y.toCyc3 m c₀ c₁ := by
  simp only [eqMod, Bool.and_eq_true] at h
  exact Cyc3.ext (CubNat.eqMod_sound m c₀ c₁ _ _ h.1.1) (CubNat.eqMod_sound m c₀ c₁ _ _ h.1.2)
    (CubNat.eqMod_sound m c₀ c₁ _ _ h.2)

/-- Addition mod `m`. -/
def add (m : ℕ) (X Y : CycNat) : CycNat :=
  ⟨CubNat.add m X.a Y.a, CubNat.add m X.b Y.b, CubNat.add m X.c Y.c⟩

/-- Subtraction mod `m`. -/
def sub (m : ℕ) (X Y : CycNat) : CycNat :=
  ⟨CubNat.sub m X.a Y.a, CubNat.sub m X.b Y.b, CubNat.sub m X.c Y.c⟩

/-- Negation mod `m`. -/
def neg (m : ℕ) (X : CycNat) : CycNat :=
  sub m zero X

/-- Multiplication in `CycNat` mod `m`. -/
def mul (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X Y : CycNat) : CycNat :=
  let sa := CubNat.applySig m σw σw2 Y.a
  let s2a := CubNat.applySig m σw σw2 sa
  let sb := CubNat.applySig m σw σw2 Y.b
  let s2b := CubNat.applySig m σw σw2 sb
  let sc := CubNat.applySig m σw σw2 Y.c
  let s2c := CubNat.applySig m σw σw2 sc
  let cmul := CubNat.mul m nc₀ nc₁
  let cadd := CubNat.add m
  let pX := CubNat.smul m π
  ⟨cadd (cadd (cmul X.a Y.a) (cmul (pX X.b) sc)) (cmul (pX X.c) s2b),
   cadd (cadd (cmul X.a Y.b) (cmul X.b sa)) (cmul (pX X.c) s2c),
   cadd (cadd (cmul X.a Y.c) (cmul X.b sb)) (cmul X.c s2a)⟩

/-- Frobenius twist `τ₂` on `CycNat`. -/
def tau2 (m : ℕ) (σw σw2 : CubNat) (X : CycNat) : CycNat :=
  ⟨CubNat.applySig m σw σw2 X.a, CubNat.applySig m σw σw2 X.b, CubNat.applySig m σw σw2 X.c⟩

/-- Diagonal conjugation twist `τ₁` on `CycNat`. -/
def tau1 (m nc₀ nc₁ : ℕ) (cw₁ cw₂ : CubNat) (X : CycNat) : CycNat :=
  ⟨X.a, CubNat.mul m nc₀ nc₁ cw₁ X.b, CubNat.mul m nc₀ nc₁ cw₂ X.c⟩

/-- Reduced norm `detCubic` in `CubNat` mod `m`. -/
def detCubic (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X : CycNat) : CubNat :=
  let sa := CubNat.applySig m σw σw2 X.a
  let s2a := CubNat.applySig m σw σw2 sa
  let sb := CubNat.applySig m σw σw2 X.b
  let s2b := CubNat.applySig m σw σw2 sb
  let sc := CubNat.applySig m σw σw2 X.c
  let s2c := CubNat.applySig m σw σw2 sc
  let cmul := CubNat.mul m nc₀ nc₁
  let cadd := CubNat.add m
  let pE := (π % m)
  let p2E := (pE * pE) % m
  let t1 := cmul (cmul X.a sa) s2a
  let t2 := CubNat.smul m pE (cmul (cmul X.b sb) s2b)
  let t3 := CubNat.smul m p2E (cmul (cmul X.c sc) s2c)
  let tri := cadd (cadd (cmul (cmul X.a sb) s2c) (cmul (cmul X.b sc) s2a))
    (cmul (cmul X.c sa) s2b)
  CubNat.sub m (cadd (cadd t1 t2) t3) (CubNat.smul m pE tri)

/-- Directional derivative `dDetCubic` in `CubNat` mod `m`. -/
def dDetCubic (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X dX : CycNat) : CubNat :=
  let sa := CubNat.applySig m σw σw2 X.a; let s2a := CubNat.applySig m σw σw2 sa
  let sb := CubNat.applySig m σw σw2 X.b; let s2b := CubNat.applySig m σw σw2 sb
  let sc := CubNat.applySig m σw σw2 X.c; let s2c := CubNat.applySig m σw σw2 sc
  let dsa := CubNat.applySig m σw σw2 dX.a; let ds2a := CubNat.applySig m σw σw2 dsa
  let dsb := CubNat.applySig m σw σw2 dX.b; let ds2b := CubNat.applySig m σw σw2 dsb
  let dsc := CubNat.applySig m σw σw2 dX.c; let ds2c := CubNat.applySig m σw σw2 dsc
  let cmul := CubNat.mul m nc₀ nc₁
  let cadd := CubNat.add m
  let pE := (π % m)
  let p2E := (pE * pE) % m
  let dTri := fun u v w du dv dw ↦
    cadd (cadd (cmul (cmul du v) w) (cmul (cmul u dv) w)) (cmul (cmul u v) dw)
  let t1 := dTri X.a sa s2a dX.a dsa ds2a
  let t2 := CubNat.smul m pE (dTri X.b sb s2b dX.b dsb ds2b)
  let t3 := CubNat.smul m p2E (dTri X.c sc s2c dX.c dsc ds2c)
  let tri := cadd (cadd (dTri X.a sb s2c dX.a dsb ds2c) (dTri X.b sc s2a dX.b dsc ds2a))
    (dTri X.c sa s2b dX.c dsa ds2b)
  CubNat.sub m (cadd (cadd t1 t2) t3) (CubNat.smul m pE tri)

/-- Reduced norm scalar `det0` mod `m`. -/
def det0 (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X : CycNat) : ℕ :=
  (detCubic m nc₀ nc₁ π σw σw2 X).a₀

/-- Directional derivative `dDet0` mod `m`. -/
def dDet0 (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X dX : CycNat) : ℕ :=
  (dDetCubic m nc₀ nc₁ π σw σw2 X dX).a₀

theorem zero_toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) : zero.toCyc3 m c₀ c₁ = Cyc3.zero :=
  Cyc3.ext (CubNat.zero_toCubic m c₀ c₁) (CubNat.zero_toCubic m c₀ c₁) (CubNat.zero_toCubic m c₀ c₁)

theorem one_toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) : one.toCyc3 m c₀ c₁ = Cyc3.one :=
  Cyc3.ext (CubNat.one_toCubic m c₀ c₁) (CubNat.zero_toCubic m c₀ c₁) (CubNat.zero_toCubic m c₀ c₁)

theorem add_toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) (X Y : CycNat) :
    (add m X Y).toCyc3 m c₀ c₁ = Cyc3.add (X.toCyc3 m c₀ c₁) (Y.toCyc3 m c₀ c₁) := by
  refine Cyc3.ext (CubNat.add_toCubic _ _ _ _ _) (CubNat.add_toCubic _ _ _ _ _)
    (CubNat.add_toCubic _ _ _ _ _)

theorem sub_toCyc3 {m : ℕ} (hm : 0 < m) (c₀ c₁ : ZMod m) (X Y : CycNat) :
    (sub m X Y).toCyc3 m c₀ c₁ = Cyc3.sub (X.toCyc3 m c₀ c₁) (Y.toCyc3 m c₀ c₁) := by
  refine Cyc3.ext (CubNat.sub_toCubic hm _ _ _ _) (CubNat.sub_toCubic hm _ _ _ _)
    (CubNat.sub_toCubic hm _ _ _ _)

theorem neg_toCyc3 {m : ℕ} (hm : 0 < m) (c₀ c₁ : ZMod m) (X : CycNat) :
    (neg m X).toCyc3 m c₀ c₁ = Cyc3.sub Cyc3.zero (X.toCyc3 m c₀ c₁) := by
  rw [neg, sub_toCyc3 hm, zero_toCyc3]

theorem mul_toCyc3 {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁)
    (π : ℕ) (σw σw2 : CubNat) (X Y : CycNat) :
    (mul m nc₀ nc₁ π σw σw2 X Y).toCyc3 m c₀ c₁ =
      Cyc3.mul (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
        (X.toCyc3 m c₀ c₁) (Y.toCyc3 m c₀ c₁) := by
  refine Cyc3.ext ?_ ?_ ?_ <;>
    simp only [mul, toCyc3, Cyc3.mul, CubNat.add_toCubic, CubNat.mul_toCubic hnc₀ hnc₁,
      CubNat.smul_toCubic, CubNat.applySig_toCubic]

theorem tau2_toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) (σw σw2 : CubNat) (X : CycNat) :
    (tau2 m σw σw2 X).toCyc3 m c₀ c₁ =
      Cyc3.tau2 (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (X.toCyc3 m c₀ c₁) := by
  refine Cyc3.ext (CubNat.applySig_toCubic _ _ _ _ _ _) (CubNat.applySig_toCubic _ _ _ _ _ _)
    (CubNat.applySig_toCubic _ _ _ _ _ _)

theorem tau1_toCyc3 {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁)
    (cw₁ cw₂ : CubNat) (X : CycNat) :
    (tau1 m nc₀ nc₁ cw₁ cw₂ X).toCyc3 m c₀ c₁ =
      Cyc3.tau1 (cw₁.toCubic m c₀ c₁) (cw₂.toCubic m c₀ c₁) (X.toCyc3 m c₀ c₁) := by
  refine Cyc3.ext rfl (CubNat.mul_toCubic hnc₀ hnc₁ _ _) (CubNat.mul_toCubic hnc₀ hnc₁ _ _)

theorem det0_toZMod {m nc₀ nc₁ : ℕ} (hm : 0 < m) {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁)
    (π : ℕ) (σw σw2 : CubNat) (X : CycNat) :
    (det0 m nc₀ nc₁ π σw σw2 X : ZMod m) =
      Cyc3.det0 (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m) (X.toCyc3 m c₀ c₁) := by
  have hp2 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) ((((π % m) * (π % m)) % m : ℕ) : ZMod m) =
      CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (π : ZMod m) ^ 2 := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [CubicRing.ofBase, ZMod.natCast_mod, pow_two]
  have hp1 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) ((π % m : ℕ) : ZMod m) =
      CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (π : ZMod m) := by
    simp [ZMod.natCast_mod]
  have hcub : (detCubic m nc₀ nc₁ π σw σw2 X).toCubic m c₀ c₁ =
      Cyc3.detCubic (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m) (X.toCyc3 m c₀ c₁) := by
    simp only [detCubic, Cyc3.detCubic, toCyc3, CubNat.sub_toCubic hm, CubNat.add_toCubic,
      CubNat.mul_toCubic hnc₀ hnc₁, CubNat.smul_toCubic, CubNat.applySig_toCubic, hp1, hp2]
  exact congrArg CubicRing.a₀ hcub

theorem dDet0_toZMod {m nc₀ nc₁ : ℕ} (hm : 0 < m) {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁)
    (π : ℕ) (σw σw2 : CubNat) (X dX : CycNat) :
    (dDet0 m nc₀ nc₁ π σw σw2 X dX : ZMod m) =
      Cyc3.dDet0 (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
        (X.toCyc3 m c₀ c₁) (dX.toCyc3 m c₀ c₁) := by
  have hp2 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) ((((π % m) * (π % m)) % m : ℕ) : ZMod m) =
      CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (π : ZMod m) ^ 2 := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [CubicRing.ofBase, ZMod.natCast_mod, pow_two]
  have hp1 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) ((π % m : ℕ) : ZMod m) =
      CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (π : ZMod m) := by
    simp [ZMod.natCast_mod]
  have hcub : (dDetCubic m nc₀ nc₁ π σw σw2 X dX).toCubic m c₀ c₁ =
      Cyc3.dDetCubic (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
        (X.toCyc3 m c₀ c₁) (dX.toCyc3 m c₀ c₁) := by
    simp only [dDetCubic, Cyc3.dDetCubic, toCyc3, CubNat.sub_toCubic hm, CubNat.add_toCubic,
      CubNat.mul_toCubic hnc₀ hnc₁, CubNat.smul_toCubic, CubNat.applySig_toCubic, hp1, hp2]
  exact congrArg CubicRing.a₀ hcub

end CycNat

/-! ### Part 2: Zero-Block Simplification Lemmas on `Cyc3` -/

section Cyc3Zero

variable {R : Type*} [CommRing R] {c₀ c₁ : R}

theorem cyc3_applySig_zero (σw σw2 : CubicRing R c₀ c₁) :
    Cyc3.applySig σw σw2 (0 : CubicRing R c₀ c₁) = 0 := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.applySig]

theorem cyc3_mul_zero_left (σw σw2 : CubicRing R c₀ c₁) (π : R) (Y : Cyc3 R c₀ c₁) :
    Cyc3.mul σw σw2 π Cyc3.zero Y = Cyc3.zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.mul, Cyc3.zero]

theorem cyc3_mul_zero_right (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) :
    Cyc3.mul σw σw2 π X Cyc3.zero = Cyc3.zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.mul, Cyc3.zero, cyc3_applySig_zero]

theorem cyc3_add_zero_left (X : Cyc3 R c₀ c₁) : Cyc3.add Cyc3.zero X = X := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.zero]

theorem cyc3_add_zero_right (X : Cyc3 R c₀ c₁) : Cyc3.add X Cyc3.zero = X := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.add, Cyc3.zero]

theorem cyc3_sub_zero (X : Cyc3 R c₀ c₁) : Cyc3.sub X Cyc3.zero = X := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.sub, Cyc3.zero]

theorem cyc3_tau1_zero (cw₁ cw₂ : CubicRing R c₀ c₁) :
    Cyc3.tau1 cw₁ cw₂ Cyc3.zero = Cyc3.zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau1, Cyc3.zero]

theorem cyc3_tau2_zero (σw σw2 : CubicRing R c₀ c₁) :
    Cyc3.tau2 σw σw2 Cyc3.zero = Cyc3.zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [Cyc3.tau2, Cyc3.zero, cyc3_applySig_zero]

theorem cyc3_dDet0_zero (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) :
    Cyc3.dDet0 σw σw2 π X Cyc3.zero = 0 := by
  have h : Cyc3.dDetCubic σw σw2 π X Cyc3.zero = 0 := by
    simp [Cyc3.dDetCubic, Cyc3.zero, cyc3_applySig_zero]
  exact congrArg CubicRing.a₀ h

theorem cyc3_binPowDual_zero_dir (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) (n : ℕ) :
    Cyc3.binPowDual σw σw2 π X Cyc3.zero n = (Cyc3.binPow σw σw2 π X n, Cyc3.zero) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [Cyc3.binPowDual_zero_n, Cyc3.binPow_zero]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [Cyc3.binPowDual_succ, Cyc3.binPow_succ]
      dsimp only
      rw [ih _ hlt]
      dsimp only
      simp only [cyc3_mul_zero_left, cyc3_mul_zero_right, cyc3_add_zero_left]
      split_ifs <;> rfl

end Cyc3Zero

/-! ### Part 3: Witness-Assisted `binPow` and `binPowDual` Checkers -/

/-- Basis vector `e_idx` (with `idx < 9`) as a `CycNat`. -/
def basisCycNat (idx : ℕ) : CycNat :=
  ⟨⟨if idx = 0 then 1 else 0, if idx = 1 then 1 else 0, if idx = 2 then 1 else 0⟩,
   ⟨if idx = 3 then 1 else 0, if idx = 4 then 1 else 0, if idx = 5 then 1 else 0⟩,
   ⟨if idx = 6 then 1 else 0, if idx = 7 then 1 else 0, if idx = 8 then 1 else 0⟩⟩

theorem basisCycNat_toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) (off : ℕ) (hoff : off + 8 < 27)
    (col : Fin 27) (hlo : off ≤ col.1) (hhi : col.1 < off + 9) :
    (basisCycNat (col.1 - off)).toCyc3 m c₀ c₁ =
      unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun k : Fin 27 ↦ if k = col then (1 : ZMod m) else 0)
        off hoff false := by
  have h1 : ∀ t : ℕ, (ht : off + t < 27) →
      ((if col.1 - off = t then (1 : ℕ) else 0) : ZMod m) =
        if (⟨off + t, ht⟩ : Fin 27) = col then (1 : ZMod m) else 0 := by
    intro t ht
    by_cases h : col.1 - off = t
    · have heq : (⟨off + t, ht⟩ : Fin 27) = col := by ext; dsimp; omega
      simp [h, heq]
    · have hne : (⟨off + t, ht⟩ : Fin 27) ≠ col := by
        intro heq; apply h; have := congrArg Fin.val heq; dsimp at this; omega
      simp [h, hne]
  refine Cyc3.ext (CubicRing.ext ?_ ?_ ?_) (CubicRing.ext ?_ ?_ ?_) (CubicRing.ext ?_ ?_ ?_)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 0 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 1 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 2 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 3 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 4 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 5 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 6 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 7 (by omega)
  · simpa [basisCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic] using h1 8 (by omega)

theorem unpackCyc3_basis_disjoint {R : Type*} [CommRing R] {c₀ c₁ : R}
    (off : ℕ) (hoff : off + 8 < 27) (col : Fin 27) (hdisj : col.1 < off ∨ off + 9 ≤ col.1) :
    unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun k : Fin 27 ↦ if k = col then (1 : R) else 0)
      off hoff false = Cyc3.zero := by
  have hne : ∀ t : ℕ, t < 9 → (ht : off + t < 27) → (⟨off + t, ht⟩ : Fin 27) ≠ col := by
    intro t ht1 ht2 heq
    have := congrArg Fin.val heq; dsimp at this; omega
  have hne0 : (⟨off, by omega⟩ : Fin 27) ≠ col := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  refine Cyc3.ext (CubicRing.ext ?_ ?_ ?_) (CubicRing.ext ?_ ?_ ?_) (CubicRing.ext ?_ ?_ ?_) <;>
    simp [unpackCyc3, Cyc3.zero, hne, hne0]

/-- Step-by-step witness checker for `Cyc3.binPow` matching its exact recursion, returning
`some cur` (the literal witness element) on success so callers never duplicate work. -/
def checkPowWit (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X : CycNat) :
    List CycNat → ℕ → Option CycNat
  | [], 0 => some CycNat.one
  | cur :: rest, n + 1 =>
    match checkPowWit m nc₀ nc₁ π σw σw2 X rest ((n + 1) / 2) with
    | none => none
    | some half =>
      let sq := CycNat.mul m nc₀ nc₁ π σw σw2 half half
      let expected := if (n + 1) % 2 = 0 then sq else CycNat.mul m nc₀ nc₁ π σw σw2 sq X
      if CycNat.eqMod m cur expected then some cur else none
  | _, _ => none

theorem checkPowWit_sound {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁)
    (π : ℕ) (σw σw2 : CubNat) (X : CycNat) :
    ∀ (ws : List CycNat) (n : ℕ) (res : CycNat),
      checkPowWit m nc₀ nc₁ π σw σw2 X ws n = some res →
      res.toCyc3 m c₀ c₁ =
        Cyc3.binPow (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
          (X.toCyc3 m c₀ c₁) n
  | [], 0, res, h => by
    simp only [checkPowWit, Option.some.injEq] at h
    rw [← h, CycNat.one_toCyc3, Cyc3.binPow_zero]
  | [], _ + 1, _, h => by simp [checkPowWit] at h
  | _ :: _, 0, _, h => by simp [checkPowWit] at h
  | cur :: rest, k + 1, res, h => by
    unfold checkPowWit at h
    cases hrec : checkPowWit m nc₀ nc₁ π σw σw2 X rest ((k + 1) / 2) with
    | none => simp [hrec] at h
    | some half =>
      simp only [hrec] at h
      have hih := checkPowWit_sound hnc₀ hnc₁ π σw σw2 X rest ((k + 1) / 2) half hrec
      by_cases hmod : (k + 1) % 2 = 0
      · simp only [hmod, ↓reduceIte] at h
        split_ifs at h with heq
        simp only [Option.some.injEq] at h; subst h
        rw [CycNat.eqMod_sound m c₀ c₁ cur _ heq, Cyc3.binPow_succ]
        simp only [hmod, ↓reduceIte, CycNat.mul_toCyc3 hnc₀ hnc₁, hih]
      · simp only [hmod, ↓reduceIte] at h
        split_ifs at h with heq
        simp only [Option.some.injEq] at h; subst h
        rw [CycNat.eqMod_sound m c₀ c₁ cur _ heq, Cyc3.binPow_succ]
        simp only [hmod, ↓reduceIte, CycNat.mul_toCyc3 hnc₀ hnc₁, hih]

/-- Check that a 9-element list of `CycNat`s matches `f idx` mod `m` for `idx .. 8`. -/
def checkCols9Go (m : ℕ) (f : ℕ → CycNat) (idx : ℕ) : List CycNat → Bool
  | [] => idx == 9
  | c :: rest => CycNat.eqMod m c (f idx) && checkCols9Go m f (idx + 1) rest

theorem checkCols9Go_sound (m : ℕ) (c₀ c₁ : ZMod m) (f : ℕ → CycNat) :
    ∀ (idx : ℕ) (l : List CycNat),
      checkCols9Go m f idx l = true →
      ∀ j : ℕ, idx ≤ j → j < 9 →
        (l.getD (j - idx) CycNat.zero).toCyc3 m c₀ c₁ = (f j).toCyc3 m c₀ c₁
  | idx, [], h, j, hlo, hhi => by
    simp only [checkCols9Go, beq_iff_eq] at h; omega
  | idx, c :: rest, h, j, hlo, hhi => by
    simp only [checkCols9Go, Bool.and_eq_true] at h
    by_cases heq : j = idx
    · subst heq
      simpa using CycNat.eqMod_sound m c₀ c₁ c (f j) h.1
    · have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa using checkCols9Go_sound m c₀ c₁ f (idx + 1) rest h.2 j (by omega) hhi

/-- Step-by-step witness checker for `Cyc3.binPowDual` across all 9 basis directions at once. -/
def checkPowDualWit (m nc₀ nc₁ π : ℕ) (σw σw2 : CubNat) (X : CycNat) :
    List (CycNat × List CycNat) → ℕ → Option (CycNat × List CycNat)
  | [], 0 => some (CycNat.one, List.replicate 9 CycNat.zero)
  | (cur, dcur) :: rest, n + 1 =>
    match checkPowDualWit m nc₀ nc₁ π σw σw2 X rest ((n + 1) / 2) with
    | none => none
    | some (half, dhalf) =>
      let mul := CycNat.mul m nc₀ nc₁ π σw σw2
      let sqv := mul half half
      let exp_v := if (n + 1) % 2 = 0 then sqv else mul sqv X
      if CycNat.eqMod m cur exp_v then
        let exp_d (j : ℕ) : CycNat :=
          let hd := dhalf.getD j CycNat.zero
          let sqd := CycNat.add m (mul hd half) (mul half hd)
          if (n + 1) % 2 = 0 then sqd
          else CycNat.add m (mul sqd X) (mul sqv (basisCycNat j))
        if checkCols9Go m exp_d 0 dcur then some (cur, dcur) else none
      else none
  | _, _ => none

theorem checkPowDualWit_sound {m nc₀ nc₁ : ℕ} {c₀ c₁ : ZMod m}
    (hnc₀ : (nc₀ : ZMod m) = -c₀) (hnc₁ : (nc₁ : ZMod m) = -c₁)
    (π : ℕ) (σw σw2 : CubNat) (X : CycNat) :
    ∀ (ws : List (CycNat × List CycNat)) (n : ℕ) (resV : CycNat) (resD : List CycNat),
      checkPowDualWit m nc₀ nc₁ π σw σw2 X ws n = some (resV, resD) →
      resV.toCyc3 m c₀ c₁ =
        Cyc3.binPow (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
          (X.toCyc3 m c₀ c₁) n ∧
      ∀ j : Fin 9,
        (resD.getD j.1 CycNat.zero).toCyc3 m c₀ c₁ =
          (Cyc3.binPowDual (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
            (X.toCyc3 m c₀ c₁) ((basisCycNat j.1).toCyc3 m c₀ c₁) n).2
  | [], 0, resV, resD, h => by
    simp only [checkPowDualWit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by rw [CycNat.one_toCyc3, Cyc3.binPow_zero], fun j ↦ ?_⟩
    have hget : (List.replicate 9 CycNat.zero).getD j.1 CycNat.zero = CycNat.zero := by
      fin_cases j <;> rfl
    rw [hget, CycNat.zero_toCyc3, Cyc3.binPowDual_zero_n]
  | [], _ + 1, _, _, h => by simp [checkPowDualWit] at h
  | _ :: _, 0, _, _, h => by simp [checkPowDualWit] at h
  | (cur, dcur) :: rest, k + 1, resV, resD, h => by
    unfold checkPowDualWit at h
    cases hrec : checkPowDualWit m nc₀ nc₁ π σw σw2 X rest ((k + 1) / 2) with
    | none => simp [hrec] at h
    | some hd =>
      rcases hd with ⟨half, dhalf⟩
      simp only [hrec] at h
      obtain ⟨hihV, hihD⟩ :=
        checkPowDualWit_sound hnc₀ hnc₁ π σw σw2 X rest ((k + 1) / 2) half dhalf hrec
      by_cases hmod : (k + 1) % 2 = 0
      · simp only [hmod, ↓reduceIte] at h
        split_ifs at h with hv hd_ok
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, fun j ↦ ?_⟩
        · rw [CycNat.eqMod_sound m c₀ c₁ cur _ hv, Cyc3.binPow_succ]
          simp only [hmod, ↓reduceIte, CycNat.mul_toCyc3 hnc₀ hnc₁, hihV]
        · have hd_j := checkCols9Go_sound m c₀ c₁ _ 0 dcur hd_ok j.1 (Nat.zero_le _) j.2
          simp only [Nat.sub_zero] at hd_j
          rw [hd_j, Cyc3.binPowDual_succ]
          have hfst : (Cyc3.binPowDual (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
              (X.toCyc3 m c₀ c₁) ((basisCycNat j.1).toCyc3 m c₀ c₁) ((k + 1) / 2)).1 =
              half.toCyc3 m c₀ c₁ := by rw [Cyc3.binPowDual_fst, hihV]
          simp only [hmod, ↓reduceIte, hfst, ← hihD j, CycNat.mul_toCyc3 hnc₀ hnc₁,
            CycNat.add_toCyc3]
      · simp only [hmod, ↓reduceIte] at h
        split_ifs at h with hv hd_ok
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, fun j ↦ ?_⟩
        · rw [CycNat.eqMod_sound m c₀ c₁ cur _ hv, Cyc3.binPow_succ]
          simp only [hmod, ↓reduceIte, CycNat.mul_toCyc3 hnc₀ hnc₁, hihV]
        · have hd_j := checkCols9Go_sound m c₀ c₁ _ 0 dcur hd_ok j.1 (Nat.zero_le _) j.2
          simp only [Nat.sub_zero] at hd_j
          rw [hd_j, Cyc3.binPowDual_succ]
          have hfst : (Cyc3.binPowDual (σw.toCubic m c₀ c₁) (σw2.toCubic m c₀ c₁) (π : ZMod m)
              (X.toCyc3 m c₀ c₁) ((basisCycNat j.1).toCyc3 m c₀ c₁) ((k + 1) / 2)).1 =
              half.toCyc3 m c₀ c₁ := by rw [Cyc3.binPowDual_fst, hihV]
          simp only [hmod, ↓reduceIte, hfst, ← hihD j, CycNat.mul_toCyc3 hnc₀ hnc₁,
            CycNat.add_toCyc3]

/-! ### Part 4: Witness-Assisted `Poly27` Evaluation, Jacobian, and Matrix Checks -/

/-- Pure-`ℕ` modular parameters for `poly27`. -/
structure Poly27NatParams where
  /-- Modulus `m = p^s` (or `p^(r+1)`). -/
  m : ℕ
  /-- `-c₀ mod m`. -/
  nc₀ : ℕ
  /-- `-c₁ mod m`. -/
  nc₁ : ℕ
  /-- Prime `π = p`. -/
  π : ℕ
  /-- `σ(w) mod m`. -/
  σw : CubNat
  /-- `σ(w²) mod m`. -/
  σw2 : CubNat
  /-- `ω * σ(ω⁻¹) mod m`. -/
  cw₁ : CubNat
  /-- `ω * σ²(ω⁻¹) mod m`. -/
  cw₂ : CubNat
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
  /-- Dropped coordinate index. -/
  dropIdx : Fin 9

/-- Cast `Poly27NatParams` into `Poly27Params (ZMod P.m) c₀ c₁`. -/
def Poly27NatParams.toParams (P : Poly27NatParams) (c₀ c₁ : ZMod P.m) :
    Poly27Params (ZMod P.m) c₀ c₁ where
  π := (P.π : ZMod P.m)
  σw := P.σw.toCubic P.m c₀ c₁
  σw2 := P.σw2.toCubic P.m c₀ c₁
  cw₁ := P.cw₁.toCubic P.m c₀ c₁
  cw₂ := P.cw₂.toCubic P.m c₀ c₁
  L := P.L
  M := P.M
  m₁ := P.m₁
  m₂ := P.m₂
  n₁ := P.n₁
  n₂ := P.n₂
  dropIdx := P.dropIdx

/-- Reduce a `Poly27NatParams` to a smaller modulus `m'` with new `-c₀, -c₁ mod m'`. -/
def Poly27NatParams.withMod (P : Poly27NatParams) (m' nc₀' nc₁' : ℕ) : Poly27NatParams where
  m := m'
  nc₀ := nc₀'
  nc₁ := nc₁'
  π := P.π
  σw := P.σw.mod m'
  σw2 := P.σw2.mod m'
  cw₁ := P.cw₁.mod m'
  cw₂ := P.cw₂.mod m'
  L := P.L
  M := P.M
  m₁ := P.m₁
  m₂ := P.m₂
  n₁ := P.n₁
  n₂ := P.n₂
  dropIdx := P.dropIdx

/-- Extract the 9 coordinates of a `CycNat`. -/
def cycNatToFin9 (X : CycNat) : Fin 9 → ℕ
  | ⟨0, _⟩ => X.a.a₀
  | ⟨1, _⟩ => X.a.a₁
  | ⟨2, _⟩ => X.a.a₂
  | ⟨3, _⟩ => X.b.a₀
  | ⟨4, _⟩ => X.b.a₁
  | ⟨5, _⟩ => X.b.a₂
  | ⟨6, _⟩ => X.c.a₀
  | ⟨7, _⟩ => X.c.a₁
  | ⟨8, _⟩ => X.c.a₂

theorem cycNatToFin9_toZMod (m : ℕ) (c₀ c₁ : ZMod m) (X : CycNat) (i : Fin 9) :
    (cycNatToFin9 X i : ZMod m) = cyc3ToFin9 (X.toCyc3 m c₀ c₁) i := by
  fin_cases i <;> rfl

/-- Unpack 9 entries from `v : Fin 27 → ℕ` into a `CycNat` mod `m` (optionally adding `1`). -/
def unpackCycNat (m : ℕ) (v : Fin 27 → ℕ) (off : ℕ) (hoff : off + 8 < 27) (addOne : Bool) :
    CycNat :=
  let o := if addOne then 1 else 0
  ⟨⟨(v ⟨off, by omega⟩ + o) % m, v ⟨off + 1, by omega⟩ % m, v ⟨off + 2, by omega⟩ % m⟩,
   ⟨v ⟨off + 3, by omega⟩ % m, v ⟨off + 4, by omega⟩ % m, v ⟨off + 5, by omega⟩ % m⟩,
   ⟨v ⟨off + 6, by omega⟩ % m, v ⟨off + 7, by omega⟩ % m, v ⟨off + 8, by omega⟩ % m⟩⟩

theorem unpackCycNat_toCyc3 (m : ℕ) (c₀ c₁ : ZMod m) (v : Fin 27 → ℕ)
    (off : ℕ) (hoff : off + 8 < 27) (addOne : Bool) :
    (unpackCycNat m v off hoff addOne).toCyc3 m c₀ c₁ =
      unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun j ↦ (v j : ZMod m)) off hoff addOne := by
  cases addOne <;>
    (refine Cyc3.ext (CubicRing.ext ?_ ?_ ?_) (CubicRing.ext ?_ ?_ ?_) (CubicRing.ext ?_ ?_ ?_) <;>
      simp [unpackCycNat, unpackCyc3, CycNat.toCyc3, CubNat.toCubic, ZMod.natCast_mod])

/-- Bundled output of a single `poly27` evaluation or Jacobian column. -/
structure Poly27Out where
  /-- Residual 1. -/
  E₁ : CycNat
  /-- Residual 2. -/
  E₂ : CycNat
  /-- Residual 3. -/
  E₃ : CycNat
  /-- Determinant scalar 1. -/
  d₁ : ℕ
  /-- Determinant scalar 2. -/
  d₂ : ℕ
  /-- Determinant scalar 3. -/
  d₃ : ℕ

/-- Extract entry `i : Fin 27` from a `Poly27Out`. -/
def Poly27Out.get (dropIdx : Fin 9) (o : Poly27Out) (i : Fin 27) : ℕ :=
  if h1 : i.1 < 8 then cycNatToFin9 o.E₁ (dropFin9 dropIdx ⟨i.1, h1⟩)
  else if h2 : i.1 < 16 then cycNatToFin9 o.E₂ (dropFin9 dropIdx ⟨i.1 - 8, by omega⟩)
  else if h3 : i.1 < 24 then cycNatToFin9 o.E₃ (dropFin9 dropIdx ⟨i.1 - 16, by omega⟩)
  else if i.1 = 24 then o.d₁
  else if i.1 = 25 then o.d₂
  else o.d₃

theorem Poly27Out.get_toZMod (m : ℕ) (c₀ c₁ : ZMod m) (dropIdx : Fin 9)
    (o : Poly27Out) (i : Fin 27) :
    (o.get dropIdx i : ZMod m) =
      pack27 dropIdx (o.E₁.toCyc3 m c₀ c₁) (o.E₂.toCyc3 m c₀ c₁) (o.E₃.toCyc3 m c₀ c₁)
        (o.d₁ : ZMod m) (o.d₂ : ZMod m) (o.d₃ : ZMod m) i := by
  unfold Poly27Out.get pack27
  split_ifs <;> first | exact cycNatToFin9_toZMod _ _ _ _ _ | rfl

/-- Check that every entry of `o` equals `col i` mod `m` across indices `0 .. n - 1`. -/
def Poly27Out.eqColGo (dropIdx : Fin 9) (m : ℕ) (o : Poly27Out) (col : Fin 27 → ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    if h : n < 27 then
      (o.get dropIdx ⟨n, h⟩ % m == col ⟨n, h⟩ % m) && eqColGo dropIdx m o col n
    else false

/-- Check that all 27 entries of `o` match `col` mod `m`. -/
def Poly27Out.eqCol (dropIdx : Fin 9) (m : ℕ) (o : Poly27Out) (col : Fin 27 → ℕ) : Bool :=
  eqColGo dropIdx m o col 27

theorem Poly27Out.eqColGo_sound (dropIdx : Fin 9) (m : ℕ) (o : Poly27Out) (col : Fin 27 → ℕ)
    (n : ℕ) (hn : n ≤ 27) (h : eqColGo dropIdx m o col n = true) :
    ∀ i : Fin 27, i.1 < n → (o.get dropIdx i : ZMod m) = (col i : ZMod m) := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [eqColGo, show k < 27 by omega, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    by_cases heq : i.1 = k
    · have hi' : i = ⟨k, by omega⟩ := Fin.ext heq
      rw [hi', ← ZMod.natCast_mod (o.get dropIdx _), ← ZMod.natCast_mod (col _), h.1]
    · exact ih (by omega) h.2 i (by omega)

theorem Poly27Out.eqCol_sound (dropIdx : Fin 9) (m : ℕ) (o : Poly27Out) (col : Fin 27 → ℕ)
    (h : o.eqCol dropIdx m col = true) :
    ∀ i : Fin 27, (o.get dropIdx i : ZMod m) = (col i : ZMod m) :=
  fun i ↦ eqColGo_sound dropIdx m o col 27 le_rfl h i i.2

/-- Witness chains for the six powers in `poly27Eval`. -/
structure Poly27EvalWit where
  /-- Witness chain for `h ^ n₁`. -/
  hn1 : List CycNat
  /-- Witness chain for `h ^ n₂`. -/
  hn2 : List CycNat
  /-- Witness chain for `h ^ M`. -/
  hM : List CycNat
  /-- Witness chain for `g ^ m₁`. -/
  gm1 : List CycNat
  /-- Witness chain for `g ^ m₂`. -/
  gm2 : List CycNat
  /-- Witness chain for `g ^ L`. -/
  gL : List CycNat

/-- Check `poly27Eval P v ≡ 0 (mod P.m)` using precomputed power chains. -/
def checkEvalWithWit (P : Poly27NatParams) (v : Fin 27 → ℕ) (W : Poly27EvalWit) : Bool :=
  let y := unpackCycNat P.m v 0 (by omega) true
  let g := unpackCycNat P.m v 9 (by omega) true
  let h := unpackCycNat P.m v 18 (by omega) true
  let chk := checkPowWit P.m P.nc₀ P.nc₁ P.π P.σw P.σw2
  match chk h W.hn1 P.n₁, chk h W.hn2 P.n₂, chk h W.hM P.M,
        chk g W.gm1 P.m₁, chk g W.gm2 P.m₂, chk g W.gL P.L with
  | some hn1, some hn2, some hM, some gm1, some gm2, some gL =>
    let mul := CycNat.mul P.m P.nc₀ P.nc₁ P.π P.σw P.σw2
    let t1 := CycNat.tau1 P.m P.nc₀ P.nc₁ P.cw₁ P.cw₂
    let t2 := CycNat.tau2 P.m P.σw P.σw2
    let x := mul y hn1
    let o : Poly27Out :=
      { E₁ := CycNat.sub P.m (t1 (mul x gm1)) y
        E₂ := CycNat.sub P.m (t2 (mul y hn2)) (mul x gL)
        E₃ := CycNat.sub P.m (t1 (t2 (mul x gm2))) (mul y hM)
        d₁ := subNat P.m (CycNat.det0 P.m P.nc₀ P.nc₁ P.π P.σw P.σw2 y) 1
        d₂ := subNat P.m (CycNat.det0 P.m P.nc₀ P.nc₁ P.π P.σw P.σw2 g) 1
        d₃ := subNat P.m (CycNat.det0 P.m P.nc₀ P.nc₁ P.π P.σw P.σw2 h) 1 }
    o.eqCol P.dropIdx P.m (fun _ ↦ 0)
  | _, _, _, _, _, _ => false

theorem checkEvalWithWit_sound (P : Poly27NatParams) (hm : 0 < P.m) (c₀ c₁ : ZMod P.m)
    (hnc₀ : (P.nc₀ : ZMod P.m) = -c₀) (hnc₁ : (P.nc₁ : ZMod P.m) = -c₁)
    (v : Fin 27 → ℕ) (W : Poly27EvalWit) (h : checkEvalWithWit P v W = true) :
    ∀ i : Fin 27, poly27Eval (P.toParams c₀ c₁) (fun j ↦ (v j : ZMod P.m)) i = 0 := by
  unfold checkEvalWithWit at h
  dsimp only at h
  split at h
  · rename_i hn1 hn2 hM gm1 gm2 gL h1 h2 h3 h4 h5 h6
    have e1 := checkPowWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.hn1 P.n₁ hn1 h1
    have e2 := checkPowWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.hn2 P.n₂ hn2 h2
    have e3 := checkPowWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.hM P.M hM h3
    have e4 := checkPowWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.gm1 P.m₁ gm1 h4
    have e5 := checkPowWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.gm2 P.m₂ gm2 h5
    have e6 := checkPowWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.gL P.L gL h6
    intro i
    have hi := Poly27Out.eqCol_sound P.dropIdx P.m _ (fun _ ↦ 0) h i
    rw [Poly27Out.get_toZMod P.m c₀ c₁] at hi
    simpa only [poly27Eval, Poly27NatParams.toParams,
      CycNat.sub_toCyc3 hm, CycNat.tau1_toCyc3 hnc₀ hnc₁, CycNat.tau2_toCyc3,
      CycNat.mul_toCyc3 hnc₀ hnc₁, e1, e2, e3, e4, e5, e6,
      unpackCycNat_toCyc3, natCast_subNat hm, CycNat.det0_toZMod hm hnc₀ hnc₁,
      Nat.cast_one, Nat.cast_zero] using hi
  · simp at h

/-- Witness chains for all six dual powers in `poly27Jac`. -/
structure Poly27JacWit where
  /-- Dual witness chain for `h ^ n₁`. -/
  hn1 : List (CycNat × List CycNat)
  /-- Dual witness chain for `h ^ n₂`. -/
  hn2 : List (CycNat × List CycNat)
  /-- Dual witness chain for `h ^ M`. -/
  hM : List (CycNat × List CycNat)
  /-- Dual witness chain for `g ^ m₁`. -/
  gm1 : List (CycNat × List CycNat)
  /-- Dual witness chain for `g ^ m₂`. -/
  gm2 : List (CycNat × List CycNat)
  /-- Dual witness chain for `g ^ L`. -/
  gL : List (CycNat × List CycNat)

/-- Verified powers and 9-column derivatives ready for `O(1)` column assembly. -/
structure Poly27JacCache where
  /-- `y`. -/
  y : CycNat
  /-- `g`. -/
  g : CycNat
  /-- `h`. -/
  h : CycNat
  /-- `h ^ n₁` and its 9 derivatives. -/
  hn1 : CycNat × List CycNat
  /-- `h ^ n₂` and its 9 derivatives. -/
  hn2 : CycNat × List CycNat
  /-- `h ^ M` and its 9 derivatives. -/
  hM : CycNat × List CycNat
  /-- `g ^ m₁` and its 9 derivatives. -/
  gm1 : CycNat × List CycNat
  /-- `g ^ m₂` and its 9 derivatives. -/
  gm2 : CycNat × List CycNat
  /-- `g ^ L` and its 9 derivatives. -/
  gL : CycNat × List CycNat
  /-- `x = y * h ^ n₁`. -/
  x : CycNat

/-- Assemble Jacobian column `col` in depth ≤ 2 from verified `Poly27JacCache`. -/
def poly27JacColFromCache (P : Poly27NatParams) (c : Poly27JacCache) (col : Fin 27) : Poly27Out :=
  let mul := CycNat.mul P.m P.nc₀ P.nc₁ P.π P.σw P.σw2
  let t1 := CycNat.tau1 P.m P.nc₀ P.nc₁ P.cw₁ P.cw₂
  let t2 := CycNat.tau2 P.m P.σw P.σw2
  let dDet := CycNat.dDet0 P.m P.nc₀ P.nc₁ P.π P.σw P.σw2
  if col.1 < 9 then
    let dy := basisCycNat col.1
    let dx := mul dy c.hn1.1
    { E₁ := CycNat.sub P.m (t1 (mul dx c.gm1.1)) dy
      E₂ := CycNat.sub P.m (t2 (mul dy c.hn2.1)) (mul dx c.gL.1)
      E₃ := CycNat.sub P.m (t1 (t2 (mul dx c.gm2.1))) (mul dy c.hM.1)
      d₁ := dDet c.y dy, d₂ := 0, d₃ := 0 }
  else if col.1 < 18 then
    let idx := col.1 - 9
    let dg := basisCycNat idx
    let dgm1 := c.gm1.2.getD idx CycNat.zero
    let dgm2 := c.gm2.2.getD idx CycNat.zero
    let dgL := c.gL.2.getD idx CycNat.zero
    { E₁ := t1 (mul c.x dgm1)
      E₂ := CycNat.neg P.m (mul c.x dgL)
      E₃ := t1 (t2 (mul c.x dgm2))
      d₁ := 0, d₂ := dDet c.g dg, d₃ := 0 }
  else
    let idx := col.1 - 18
    let dh := basisCycNat idx
    let dhn1 := c.hn1.2.getD idx CycNat.zero
    let dhn2 := c.hn2.2.getD idx CycNat.zero
    let dhM := c.hM.2.getD idx CycNat.zero
    let dx := mul c.y dhn1
    { E₁ := t1 (mul dx c.gm1.1)
      E₂ := CycNat.sub P.m (t2 (mul c.y dhn2)) (mul dx c.gL.1)
      E₃ := CycNat.sub P.m (t1 (t2 (mul dx c.gm2.1))) (mul c.y dhM)
      d₁ := 0, d₂ := 0, d₃ := dDet c.h dh }

/-- Check all columns `idx .. idx + count - 1` against `J`. -/
def checkJacCacheGo (P : Poly27NatParams) (c : Poly27JacCache) (J : Fin 27 → Fin 27 → ℕ)
    (idx : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    if h : idx < 27 then
      (poly27JacColFromCache P c ⟨idx, h⟩).eqCol P.dropIdx P.m (fun i ↦ J i ⟨idx, h⟩) &&
        checkJacCacheGo P c J (idx + 1) count
    else false

/-- Check `poly27Jac P v ≡ J (mod P.m)` using verified dual power chains. -/
def checkJacWithWit (P : Poly27NatParams) (v : Fin 27 → ℕ) (J : Fin 27 → Fin 27 → ℕ)
    (W : Poly27JacWit) : Bool :=
  let y := unpackCycNat P.m v 0 (by omega) true
  let g := unpackCycNat P.m v 9 (by omega) true
  let h := unpackCycNat P.m v 18 (by omega) true
  let chk := checkPowDualWit P.m P.nc₀ P.nc₁ P.π P.σw P.σw2
  match chk h W.hn1 P.n₁, chk h W.hn2 P.n₂, chk h W.hM P.M,
        chk g W.gm1 P.m₁, chk g W.gm2 P.m₂, chk g W.gL P.L with
  | some hn1, some hn2, some hM, some gm1, some gm2, some gL =>
    let x := CycNat.mul P.m P.nc₀ P.nc₁ P.π P.σw P.σw2 y hn1.1
    let cache : Poly27JacCache :=
      { y := y, g := g, h := h, hn1 := hn1, hn2 := hn2, hM := hM,
        gm1 := gm1, gm2 := gm2, gL := gL, x := x }
    checkJacCacheGo P cache J 0 27
  | _, _, _, _, _, _ => false

theorem poly27JacColFromCache_sound (P : Poly27NatParams) (hm : 0 < P.m) (c₀ c₁ : ZMod P.m)
    (hnc₀ : (P.nc₀ : ZMod P.m) = -c₀) (hnc₁ : (P.nc₁ : ZMod P.m) = -c₁)
    (v : Fin 27 → ℕ) (c : Poly27JacCache)
    (hy : c.y = unpackCycNat P.m v 0 (by omega) true)
    (hg : c.g = unpackCycNat P.m v 9 (by omega) true)
    (hh : c.h = unpackCycNat P.m v 18 (by omega) true)
    (hx : c.x = CycNat.mul P.m P.nc₀ P.nc₁ P.π P.σw P.σw2 c.y c.hn1.1)
    (e_hn1 : c.hn1.1.toCyc3 P.m c₀ c₁ =
      Cyc3.binPow (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.h.toCyc3 P.m c₀ c₁) P.n₁)
    (e_hn2 : c.hn2.1.toCyc3 P.m c₀ c₁ =
      Cyc3.binPow (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.h.toCyc3 P.m c₀ c₁) P.n₂)
    (e_hM : c.hM.1.toCyc3 P.m c₀ c₁ =
      Cyc3.binPow (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.h.toCyc3 P.m c₀ c₁) P.M)
    (e_gm1 : c.gm1.1.toCyc3 P.m c₀ c₁ =
      Cyc3.binPow (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.g.toCyc3 P.m c₀ c₁) P.m₁)
    (e_gm2 : c.gm2.1.toCyc3 P.m c₀ c₁ =
      Cyc3.binPow (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.g.toCyc3 P.m c₀ c₁) P.m₂)
    (e_gL : c.gL.1.toCyc3 P.m c₀ c₁ =
      Cyc3.binPow (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.g.toCyc3 P.m c₀ c₁) P.L)
    (d_hn1 : ∀ j : Fin 9, (c.hn1.2.getD j.1 CycNat.zero).toCyc3 P.m c₀ c₁ =
      (Cyc3.binPowDual (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.h.toCyc3 P.m c₀ c₁) ((basisCycNat j.1).toCyc3 P.m c₀ c₁) P.n₁).2)
    (d_hn2 : ∀ j : Fin 9, (c.hn2.2.getD j.1 CycNat.zero).toCyc3 P.m c₀ c₁ =
      (Cyc3.binPowDual (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.h.toCyc3 P.m c₀ c₁) ((basisCycNat j.1).toCyc3 P.m c₀ c₁) P.n₂).2)
    (d_hM : ∀ j : Fin 9, (c.hM.2.getD j.1 CycNat.zero).toCyc3 P.m c₀ c₁ =
      (Cyc3.binPowDual (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.h.toCyc3 P.m c₀ c₁) ((basisCycNat j.1).toCyc3 P.m c₀ c₁) P.M).2)
    (d_gm1 : ∀ j : Fin 9, (c.gm1.2.getD j.1 CycNat.zero).toCyc3 P.m c₀ c₁ =
      (Cyc3.binPowDual (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.g.toCyc3 P.m c₀ c₁) ((basisCycNat j.1).toCyc3 P.m c₀ c₁) P.m₁).2)
    (d_gm2 : ∀ j : Fin 9, (c.gm2.2.getD j.1 CycNat.zero).toCyc3 P.m c₀ c₁ =
      (Cyc3.binPowDual (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.g.toCyc3 P.m c₀ c₁) ((basisCycNat j.1).toCyc3 P.m c₀ c₁) P.m₂).2)
    (d_gL : ∀ j : Fin 9, (c.gL.2.getD j.1 CycNat.zero).toCyc3 P.m c₀ c₁ =
      (Cyc3.binPowDual (P.σw.toCubic P.m c₀ c₁) (P.σw2.toCubic P.m c₀ c₁) (P.π : ZMod P.m)
        (c.g.toCyc3 P.m c₀ c₁) ((basisCycNat j.1).toCyc3 P.m c₀ c₁) P.L).2)
    (col i : Fin 27) :
    ((poly27JacColFromCache P c col).get P.dropIdx i : ZMod P.m) =
      poly27Jac (P.toParams c₀ c₁) (fun k ↦ (v k : ZMod P.m)) i col := by
  rw [Poly27Out.get_toZMod P.m c₀ c₁]
  unfold poly27JacColFromCache poly27Jac poly27Deriv
  dsimp only [Poly27NatParams.toParams]
  split_ifs with h1 h2
  · have hdy : (basisCycNat col.1).toCyc3 P.m c₀ c₁ =
        unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0)
          0 (by omega) false := by
      simpa using basisCycNat_toCyc3 P.m c₀ c₁ 0 (by omega) col (by omega) (by omega)
    have hdg : unpackCyc3 (c₀ := c₀) (c₁ := c₁)
        (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0) 9 (by omega) false = Cyc3.zero :=
      unpackCyc3_basis_disjoint 9 (by omega) col (Or.inl (by omega))
    have hdh : unpackCyc3 (c₀ := c₀) (c₁ := c₁)
        (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0) 18 (by omega) false = Cyc3.zero :=
      unpackCyc3_basis_disjoint 18 (by omega) col (Or.inl (by omega))
    simp only [hdg, hdh, cyc3_binPowDual_zero_dir, cyc3_mul_zero_right, cyc3_add_zero_right,
      cyc3_dDet0_zero, CycNat.sub_toCyc3 hm, CycNat.tau1_toCyc3 hnc₀ hnc₁, CycNat.tau2_toCyc3,
      CycNat.mul_toCyc3 hnc₀ hnc₁, e_hn1, e_hn2, e_hM, e_gm1, e_gm2, e_gL, hy, hg, hh,
      unpackCycNat_toCyc3, hdy, CycNat.dDet0_toZMod hm hnc₀ hnc₁, Nat.cast_zero]
  · have hdy : unpackCyc3 (c₀ := c₀) (c₁ := c₁)
        (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0) 0 (by omega) false = Cyc3.zero :=
      unpackCyc3_basis_disjoint 0 (by omega) col (Or.inr (by omega))
    have hdg : (basisCycNat (col.1 - 9)).toCyc3 P.m c₀ c₁ =
        unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0)
          9 (by omega) false :=
      basisCycNat_toCyc3 P.m c₀ c₁ 9 (by omega) col (by omega) (by omega)
    have hdh : unpackCyc3 (c₀ := c₀) (c₁ := c₁)
        (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0) 18 (by omega) false = Cyc3.zero :=
      unpackCyc3_basis_disjoint 18 (by omega) col (Or.inl (by omega))
    let idx : Fin 9 := ⟨col.1 - 9, by omega⟩
    have hd1 := d_gm1 idx; have hd2 := d_gm2 idx; have hdL := d_gL idx
    simp only [hdy, hdh, cyc3_binPowDual_zero_dir, cyc3_mul_zero_left, cyc3_mul_zero_right,
      cyc3_add_zero_left, cyc3_add_zero_right, cyc3_sub_zero, cyc3_tau2_zero, cyc3_dDet0_zero,
      CycNat.neg_toCyc3 hm, CycNat.tau1_toCyc3 hnc₀ hnc₁, CycNat.tau2_toCyc3,
      CycNat.mul_toCyc3 hnc₀ hnc₁, hx, e_hn1, hd1, hd2, hdL, hy, hg, hh,
      unpackCycNat_toCyc3, hdg, CycNat.dDet0_toZMod hm hnc₀ hnc₁, Nat.cast_zero, idx]
  · have hdy : unpackCyc3 (c₀ := c₀) (c₁ := c₁)
        (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0) 0 (by omega) false = Cyc3.zero :=
      unpackCyc3_basis_disjoint 0 (by omega) col (Or.inr (by omega))
    have hdg : unpackCyc3 (c₀ := c₀) (c₁ := c₁)
        (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0) 9 (by omega) false = Cyc3.zero :=
      unpackCyc3_basis_disjoint 9 (by omega) col (Or.inr (by omega))
    have hdh : (basisCycNat (col.1 - 18)).toCyc3 P.m c₀ c₁ =
        unpackCyc3 (c₀ := c₀) (c₁ := c₁) (fun k : Fin 27 ↦ if k = col then (1 : ZMod P.m) else 0)
          18 (by omega) false :=
      basisCycNat_toCyc3 P.m c₀ c₁ 18 (by omega) col (by omega) (by omega)
    let idx : Fin 9 := ⟨col.1 - 18, by omega⟩
    have hd1 := d_hn1 idx; have hd2 := d_hn2 idx; have hdM := d_hM idx
    simp only [hdy, hdg, cyc3_binPowDual_zero_dir, cyc3_mul_zero_left, cyc3_mul_zero_right,
      cyc3_add_zero_left, cyc3_add_zero_right, cyc3_sub_zero, cyc3_dDet0_zero,
      CycNat.sub_toCyc3 hm, CycNat.tau1_toCyc3 hnc₀ hnc₁, CycNat.tau2_toCyc3,
      CycNat.mul_toCyc3 hnc₀ hnc₁, e_gm1, e_gm2, e_gL, hd1, hd2, hdM, hy, hg, hh,
      unpackCycNat_toCyc3, hdh, CycNat.dDet0_toZMod hm hnc₀ hnc₁, Nat.cast_zero, idx]

theorem checkJacWithWit_sound (P : Poly27NatParams) (hm : 0 < P.m) (c₀ c₁ : ZMod P.m)
    (hnc₀ : (P.nc₀ : ZMod P.m) = -c₀) (hnc₁ : (P.nc₁ : ZMod P.m) = -c₁)
    (v : Fin 27 → ℕ) (J : Fin 27 → Fin 27 → ℕ) (W : Poly27JacWit)
    (h : checkJacWithWit P v J W = true) :
    ∀ i j : Fin 27, poly27Jac (P.toParams c₀ c₁) (fun k ↦ (v k : ZMod P.m)) i j =
      (J i j : ZMod P.m) := by
  unfold checkJacWithWit at h
  dsimp only at h
  split at h
  · rename_i hn1 hn2 hM gm1 gm2 gL h1 h2 h3 h4 h5 h6
    obtain ⟨e1, d1⟩ := checkPowDualWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.hn1 P.n₁ hn1.1 hn1.2 h1
    obtain ⟨e2, d2⟩ := checkPowDualWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.hn2 P.n₂ hn2.1 hn2.2 h2
    obtain ⟨e3, d3⟩ := checkPowDualWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.hM P.M hM.1 hM.2 h3
    obtain ⟨e4, d4⟩ := checkPowDualWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.gm1 P.m₁ gm1.1 gm1.2 h4
    obtain ⟨e5, d5⟩ := checkPowDualWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.gm2 P.m₂ gm2.1 gm2.2 h5
    obtain ⟨e6, d6⟩ := checkPowDualWit_sound hnc₀ hnc₁ P.π P.σw P.σw2 _ W.gL P.L gL.1 gL.2 h6
    set cache : Poly27JacCache :=
      { y := unpackCycNat P.m v 0 (by omega) true
        g := unpackCycNat P.m v 9 (by omega) true
        h := unpackCycNat P.m v 18 (by omega) true
        hn1 := hn1, hn2 := hn2, hM := hM, gm1 := gm1, gm2 := gm2, gL := gL
        x := CycNat.mul P.m P.nc₀ P.nc₁ P.π P.σw P.σw2
          (unpackCycNat P.m v 0 (by omega) true) hn1.1 }
    have hgo : ∀ (idx count : ℕ), checkJacCacheGo P cache J idx count = true →
        ∀ col : Fin 27, idx ≤ col.1 → col.1 < idx + count →
          ∀ i : Fin 27, ((poly27JacColFromCache P cache col).get P.dropIdx i : ZMod P.m) =
            (J i col : ZMod P.m) := by
      intro idx count hg
      induction count generalizing idx with
      | zero => intro col hlo hhi; omega
      | succ k ih =>
        unfold checkJacCacheGo at hg
        split_ifs at hg with hlt
        simp only [Bool.and_eq_true] at hg
        intro col hlo hhi i
        by_cases heq : col.1 = idx
        · have hcol : col = ⟨idx, hlt⟩ := Fin.ext heq
          rw [hcol]
          exact Poly27Out.eqCol_sound P.dropIdx P.m _ _ hg.1 i
        · exact ih (idx + 1) hg.2 col (by omega) (by omega) i
    intro i j
    rw [← poly27JacColFromCache_sound P hm c₀ c₁ hnc₀ hnc₁ v cache rfl rfl rfl rfl
      e1 e2 e3 e4 e5 e6 d1 d2 d3 d4 d5 d6 j i]
    exact hgo 0 27 h j (Nat.zero_le _) j.2 i
  · simp at h

/-- Fast 27-entry dot product modulo `m`. -/
def dot27Go (m : ℕ) (f g : Fin 27 → ℕ) (acc : ℕ) : ℕ → ℕ
  | 0 => acc % m
  | k + 1 =>
    if h : k < 27 then dot27Go m f g (acc + f ⟨k, h⟩ * g ⟨k, h⟩) k else acc % m

theorem dot27Go_cast (m : ℕ) (f g : Fin 27 → ℕ) (n : ℕ) (hn : n ≤ 27) (acc : ℕ) :
    (dot27Go m f g acc n : ZMod m) =
      (acc : ZMod m) + ∑ k ∈ Finset.univ.filter (fun k : Fin 27 ↦ k.1 < n),
        (f k : ZMod m) * (g k : ZMod m) := by
  induction n generalizing acc with
  | zero =>
    simp [dot27Go, ZMod.natCast_mod]
  | succ k ih =>
    have hk : k < 27 := by omega
    simp only [dot27Go, hk, ↓reduceDIte]
    rw [ih (by omega) (acc + f ⟨k, hk⟩ * g ⟨k, hk⟩)]
    have hfilt : Finset.univ.filter (fun x : Fin 27 ↦ x.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun x : Fin 27 ↦ x.1 < k)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin 27) ∉ Finset.univ.filter (fun x : Fin 27 ↦ x.1 < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    push_cast
    ring

/-- Check `J * B ≡ diag * I (mod m)` for row `i` and columns `0 .. n - 1`. -/
def checkMatRowGo (m : ℕ) (J B : Fin 27 → Fin 27 → ℕ) (diag : ℕ) (i : Fin 27) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    if h : j < 27 then
      (dot27Go m (fun k ↦ J i k) (fun k ↦ B k ⟨j, h⟩) 0 27 ==
        if i.1 = j then diag % m else 0) &&
        checkMatRowGo m J B diag i j
    else false

/-- Check `J * B ≡ diag * I (mod m)` for rows `0 .. n - 1`. -/
def checkMatMulGo (m : ℕ) (J B : Fin 27 → Fin 27 → ℕ) (diag : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    if h : i < 27 then
      checkMatRowGo m J B diag ⟨i, h⟩ 27 && checkMatMulGo m J B diag i
    else false

/-- Check `J * B ≡ diag * I (mod m)` across all `27 × 27` entries. -/
def checkMatMulDiag (m : ℕ) (J B : Fin 27 → Fin 27 → ℕ) (diag : ℕ) : Bool :=
  checkMatMulGo m J B diag 27

theorem checkMatRowGo_sound (m : ℕ) (J B : Fin 27 → Fin 27 → ℕ) (diag : ℕ) (i : Fin 27)
    (n : ℕ) (hn : n ≤ 27) (h : checkMatRowGo m J B diag i n = true) :
    ∀ j : Fin 27, j.1 < n →
      ∑ k : Fin 27, (J i k : ZMod m) * (B k j : ZMod m) =
        if i = j then (diag : ZMod m) else 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ l ih =>
    simp only [checkMatRowGo, show l < 27 by omega, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j.1 = l
    · have hj' : j = ⟨l, by omega⟩ := Fin.ext heq
      rw [hj']
      have hdot := dot27Go_cast m (fun k ↦ J i k) (fun k ↦ B k ⟨l, by omega⟩) 27 le_rfl 0
      have huniv : Finset.univ.filter (fun k : Fin 27 ↦ k.1 < 27) = Finset.univ := by
        ext k; simp
      rw [huniv, Nat.cast_zero, zero_add] at hdot
      rw [← hdot, h.1]
      by_cases hij : i = ⟨l, by omega⟩
      · have hil : i.1 = l := congrArg Fin.val hij
        simp [hij, ZMod.natCast_mod]
      · have hil : i.1 ≠ l := fun hc ↦ hij (Fin.ext hc)
        simp [hij, hil]
    · exact ih (by omega) h.2 j (by omega)

theorem checkMatMulDiag_sound (m : ℕ) (J B : Fin 27 → Fin 27 → ℕ) (diag : ℕ)
    (h : checkMatMulDiag m J B diag = true) :
    ∀ i j : Fin 27,
      ∑ k : Fin 27, (J i k : ZMod m) * (B k j : ZMod m) =
        if i = j then (diag : ZMod m) else 0 := by
  have hgo : ∀ n ≤ 27, checkMatMulGo m J B diag n = true →
      ∀ i : Fin 27, i.1 < n → ∀ j : Fin 27,
        ∑ k : Fin 27, (J i k : ZMod m) * (B k j : ZMod m) =
          if i = j then (diag : ZMod m) else 0 := by
    intro n hn hmul
    induction n with
    | zero => intro i hi; omega
    | succ l ih =>
      simp only [checkMatMulGo, show l < 27 by omega, ↓reduceDIte, Bool.and_eq_true] at hmul
      intro i hi j
      by_cases heq : i.1 = l
      · have hi' : i = ⟨l, by omega⟩ := Fin.ext heq
        rw [hi']
        exact checkMatRowGo_sound m J B diag ⟨l, by omega⟩ 27 le_rfl hmul.1 j j.2
      · exact ih (by omega) hmul.2 i (by omega) j
  intro i j
  exact hgo 27 le_rfl h i i.2 j

/-- Check that `d ∣ v i` for all `i < n`. -/
def checkAllDvdGo (d : ℕ) (v : Fin 27 → ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    if h : n < 27 then (v ⟨n, h⟩ % d == 0) && checkAllDvdGo d v n else false

/-- Check that `d ∣ v i` for all `i : Fin 27`. -/
def checkAllDvd (d : ℕ) (v : Fin 27 → ℕ) : Bool :=
  checkAllDvdGo d v 27

theorem checkAllDvd_sound (d : ℕ) (v : Fin 27 → ℕ) (h : checkAllDvd d v = true) :
    ∀ i : Fin 27, d ∣ v i := by
  have hgo : ∀ n ≤ 27, checkAllDvdGo d v n = true → ∀ i : Fin 27, i.1 < n → d ∣ v i := by
    intro n hn hg
    induction n with
    | zero => intro i hi; omega
    | succ k ih =>
      simp only [checkAllDvdGo, show k < 27 by omega, ↓reduceDIte, Bool.and_eq_true,
        beq_iff_eq] at hg
      intro i hi
      by_cases heq : i.1 = k
      · have hi' : i = ⟨k, by omega⟩ := Fin.ext heq
        rw [hi']; exact Nat.dvd_of_mod_eq_zero hg.1
      · exact ih (by omega) hg.2 i (by omega)
  exact fun i ↦ hgo 27 le_rfl h i i.2

/-! ### Part 5: Master Bridge from Modular `ℕ` Certificate to `¬ Diffuse` -/

section NatCertBridge

variable {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}

/-- An element of `ℤ_[p]` is a unit iff its reduction modulo `p^1` is nonzero. -/
theorem padicInt_isUnit_iff_toZModPow_one_ne_zero (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZModPow 1 x ≠ 0 := by
  rw [← not_iff_not, not_not, toZModPow_eq_zero_iff_dvd, pow_one,
    ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]

/-- If `PadicInt.toZModPow s x = (a : ZMod (p ^ s))` and `m ≤ s`, then
`PadicInt.toZModPow m x = (a : ZMod (p ^ m))`. -/
theorem toZModPow_eq_natCast_of_le {m s : ℕ} (hle : m ≤ s) (x : ℤ_[p]) (a : ℕ)
    (h : PadicInt.toZModPow s x = (a : ZMod (p ^ s))) :
    PadicInt.toZModPow m x = (a : ZMod (p ^ m)) := by
  have hdvd : (p : ℤ_[p]) ^ s ∣ x - (a : ℤ_[p]) := by
    rw [← toZModPow_eq_zero_iff_dvd, map_sub, map_natCast, h, sub_self]
  have hdvd' : (p : ℤ_[p]) ^ m ∣ x - (a : ℤ_[p]) :=
    dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) hdvd
  have h0 : PadicInt.toZModPow m (x - (a : ℤ_[p])) = 0 :=
    (toZModPow_eq_zero_iff_dvd m _).mpr hdvd'
  rw [map_sub, map_natCast, sub_eq_zero] at h0
  exact h0

/-- Lift `CubicDvd s (x - y.toPadic)` to equality after `cubicToZModPow p c₀ c₁ s`. -/
theorem cubicToZModPow_eq_of_cubicDvd {s : ℕ} (x : CubicPadicInt p c₀ c₁) (y : CubNat)
    (hd : CubicDvd s (x - y.toPadic)) :
    cubicToZModPow p c₀ c₁ s x =
      y.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁) := by
  have h0 : cubicToZModPow p c₀ c₁ s (x - y.toPadic) = 0 :=
    (cubicDvd_iff_toZModPow_eq_zero s _).mp hd
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicToZModPow, CubicRing.map, CubNat.toPadic,
    CubNat.toCubic]

/-- Monotonicity of `cubicToZModPow` equality with a `CubNat` literal from `s` down to `m ≤ s`. -/
theorem cubicToZModPow_eq_of_le {m s : ℕ} (hle : m ≤ s) (x : CubicPadicInt p c₀ c₁) (y : CubNat)
    (h : cubicToZModPow p c₀ c₁ s x =
      y.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁)) :
    cubicToZModPow p c₀ c₁ m x =
      (y.mod (p ^ m)).toCubic (p ^ m) (PadicInt.toZModPow m c₀) (PadicInt.toZModPow m c₁) := by
  rw [CubNat.mod_toCubic]
  refine CubicRing.ext ?_ ?_ ?_
  · exact toZModPow_eq_natCast_of_le hle x.a₀ y.a₀ (congrArg CubicRing.a₀ h)
  · exact toZModPow_eq_natCast_of_le hle x.a₁ y.a₁ (congrArg CubicRing.a₁ h)
  · exact toZModPow_eq_natCast_of_le hle x.a₂ y.a₂ (congrArg CubicRing.a₂ h)

/-- Lift a `CubNat` check `r^3 + c₁ r + c₀ ≡ 0 (mod p^s)` to `CubicDvd s`. -/
theorem cubicDvd_of_cubNat_cubic_root {s nc₀ nc₁ c₀m c₁m : ℕ} (r : CubNat)
    (hnc₀ : (nc₀ : ZMod (p ^ s)) = -PadicInt.toZModPow s c₀)
    (hnc₁ : (nc₁ : ZMod (p ^ s)) = -PadicInt.toZModPow s c₁)
    (hc₀ : (c₀m : ZMod (p ^ s)) = PadicInt.toZModPow s c₀)
    (hc₁ : (c₁m : ZMod (p ^ s)) = PadicInt.toZModPow s c₁)
    (hchk : CubNat.eqMod (p ^ s)
      (CubNat.add (p ^ s)
        (CubNat.add (p ^ s) (CubNat.binPow (p ^ s) nc₀ nc₁ r 3) (CubNat.smul (p ^ s) c₁m r))
        (CubNat.ofBase c₀m))
      CubNat.zero = true) :
    CubicDvd s ((r.toPadic (p := p) (c₀ := c₀) (c₁ := c₁)) ^ 3 +
      CubicRing.ofBase c₁ * (r.toPadic (p := p) (c₀ := c₀) (c₁ := c₁)) +
      CubicRing.ofBase c₀) := by
  rw [cubicDvd_iff_toZModPow_eq_zero]
  have h := CubNat.eqMod_sound (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁)
    _ _ hchk
  have hto : cubicToZModPow p c₀ c₁ s (r.toPadic : CubicPadicInt p c₀ c₁) =
      r.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁) := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicToZModPow, CubicRing.map, CubNat.toPadic,
      CubNat.toCubic]
  have hof : ∀ x : ℤ_[p], cubicToZModPow p c₀ c₁ s (CubicRing.ofBase x) =
      CubicRing.ofBase (PadicInt.toZModPow s x) := by
    intro x; refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicToZModPow, CubicRing.map,
      CubicRing.ofBase]
  simpa only [map_add, map_mul, map_pow, hto, hof, CubNat.add_toCubic,
    CubNat.binPow_toCubic hnc₀ hnc₁ r (n := 3) (by omega), CubNat.smul_toCubic,
    CubNat.ofBase_toCubic, CubNat.zero_toCubic, hc₀, hc₁] using h

/-- Lift a `CubNat` check `ω^N ≡ 1 (mod p^s)` to `CubicDvd s (ω^N - 1)`. -/
theorem cubicDvd_of_cubNat_pow_one {N s nc₀ nc₁ : ℕ} (hN : N < 2 ^ 10) (ω : CubNat)
    (hnc₀ : (nc₀ : ZMod (p ^ s)) = -PadicInt.toZModPow s c₀)
    (hnc₁ : (nc₁ : ZMod (p ^ s)) = -PadicInt.toZModPow s c₁)
    (hchk : CubNat.eqMod (p ^ s) (CubNat.binPow (p ^ s) nc₀ nc₁ ω N) CubNat.one = true) :
    CubicDvd s ((ω.toPadic : CubicPadicInt p c₀ c₁) ^ N - 1) := by
  rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, map_pow, map_one, sub_eq_zero]
  have h := CubNat.eqMod_sound (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁)
    _ _ hchk
  have hto : cubicToZModPow p c₀ c₁ s (ω.toPadic : CubicPadicInt p c₀ c₁) =
      ω.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁) := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicToZModPow, CubicRing.map, CubNat.toPadic,
      CubNat.toCubic]
  simpa only [hto, CubNat.binPow_toCubic hnc₀ hnc₁ ω hN, CubNat.one_toCubic] using h

/-- Cancel a unit `u` in `CubicRing (ZMod (p^s))` to identify `cubicToZModPow s (a * u⁻¹)`. -/
theorem cubicToZModPow_mul_inv_eq {s nc₀ nc₁ : ℕ}
    (hnc₀ : (nc₀ : ZMod (p ^ s)) = -PadicInt.toZModPow s c₀)
    (hnc₁ : (nc₁ : ZMod (p ^ s)) = -PadicInt.toZModPow s c₁)
    (a : CubicPadicInt p c₀ c₁) (u : (CubicPadicInt p c₀ c₁)ˣ)
    (a_nat u_nat q_nat : CubNat)
    (ha : cubicToZModPow p c₀ c₁ s a =
      a_nat.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁))
    (hu : cubicToZModPow p c₀ c₁ s (u : CubicPadicInt p c₀ c₁) =
      u_nat.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁))
    (hchk : CubNat.eqMod (p ^ s) (CubNat.mul (p ^ s) nc₀ nc₁ q_nat u_nat) a_nat = true) :
    cubicToZModPow p c₀ c₁ s (a * (↑u⁻¹ : CubicPadicInt p c₀ c₁)) =
      q_nat.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁) := by
  have hunit : IsUnit (cubicToZModPow p c₀ c₁ s (u : CubicPadicInt p c₀ c₁)) :=
    (Units.isUnit u).map (cubicToZModPow p c₀ c₁ s)
  apply hunit.mul_right_cancel
  rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, ha, hu]
  have h := CubNat.eqMod_sound (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁)
    _ _ hchk
  simpa only [CubNat.mul_toCubic hnc₀ hnc₁] using h.symm

/-- Master theorem converting a kernel-checked pure-`ℕ` Newton certificate directly into
`¬ Collision.Diffuse (SL1D3GammaK p c₀ c₁ σ k)`. -/
theorem not_diffuse_of_nat_cert
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ : IsFrobeniusLift p c₀ c₁ σ)
    (hfix : ∀ z : CubicPadicInt p c₀ c₁, σ z = z → z = CubicRing.ofBase z.a₀)
    (ω : (CubicPadicInt p c₀ c₁)ˣ)
    (k r s : ℕ) (hk : 1 ≤ k) (hrs : 2 * r + 1 ≤ s) (hksr : k ≤ s - r)
    (hfinH : Finite (Subgroup.closure
      ({diagConjAut σ hσ.2.1 k ω, tau2Aut σ hσ.1 hσ.2.1 k} :
        Set (MulAut (SL1D3GammaK p c₀ c₁ σ k)))))
    (P : Poly27NatParams) (hPπ : P.π = p)
    (nc₀_s nc₁_s nc0R1 nc1R1 : ℕ)
    (hnc₀_s : (nc₀_s : ZMod (p ^ s)) = -PadicInt.toZModPow s c₀)
    (hnc₁_s : (nc₁_s : ZMod (p ^ s)) = -PadicInt.toZModPow s c₁)
    (hnc₀_r1 : (nc0R1 : ZMod (p ^ (r + 1))) = -PadicInt.toZModPow (r + 1) c₀)
    (hnc₁_r1 : (nc1R1 : ZMod (p ^ (r + 1))) = -PadicInt.toZModPow (r + 1) c₁)
    (hm₁ : 1 ≤ P.m₁) (hm₁L : P.m₁ < P.L) (hm₂ : 1 ≤ P.m₂) (hm₂L : P.m₂ < P.L)
    (hn₁ : 1 ≤ P.n₁) (hn₁M : P.n₁ < P.M) (hn₂ : 1 ≤ P.n₂) (hn₂M : P.n₂ < P.M)
    (hdrop_lt : P.dropIdx.1 < 3)
    (u₀ : CubicPadicInt p c₀ c₁) (tr₀ : ℤ_[p])
    (htr : u₀ + σ u₀ + σ (σ u₀) = CubicRing.ofBase tr₀)
    (htr_unit : IsUnit tr₀)
    (hdrop : ∀ (a₁ a₂ : CubicPadicInt p c₀ c₁),
      (∀ idx : Fin 8,
        (dropFin9 P.dropIdx idx).1 < 3 →
          cyc3ToFin9 (Cyc3.sub ⟨a₁, 0, 0⟩ ⟨a₂, 0, 0⟩) (dropFin9 P.dropIdx idx) = 0) →
      ∃ t : ℤ_[p], a₁ - a₂ = t • u₀ ∧ ((p : ℤ_[p]) ∣ (a₁ - a₂).a₀ ∧ (p : ℤ_[p]) ∣ (a₁ - a₂).a₁ ∧
        (p : ℤ_[p]) ∣ (a₁ - a₂).a₂ → (p : ℤ_[p]) ∣ t))
    (hσw : cubicToZModPow p c₀ c₁ s (σ CubicRing.gen) =
      P.σw.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁))
    (hσw2 : cubicToZModPow p c₀ c₁ s (σ (CubicRing.gen ^ 2)) =
      P.σw2.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁))
    (hcw1 : cubicToZModPow p c₀ c₁ s
        ((ω : CubicPadicInt p c₀ c₁) * σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁)) =
      P.cw₁.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁))
    (hcw2 : cubicToZModPow p c₀ c₁ s
        ((ω : CubicPadicInt p c₀ c₁) * σ (σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁))) =
      P.cw₂.toCubic (p ^ s) (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁))
    (x0 : Fin 27 → ℕ) (J B : Fin 27 → Fin 27 → ℕ)
    (evalWit : Poly27EvalWit) (jacWit : Poly27JacWit)
    (hF : checkEvalWithWit (P.withMod (p ^ s) nc₀_s nc₁_s) x0 evalWit = true)
    (hJ : checkJacWithWit (P.withMod (p ^ (r + 1)) nc0R1 nc1R1) x0 J jacWit = true)
    (hJB : checkMatMulDiag (p ^ (r + 1)) J B (p ^ r) = true)
    (hcong : checkAllDvd (p ^ k) x0 = true)
    (ig ih : Fin 9)
    (hg_nz : x0 ⟨9 + ig.1, by omega⟩ % p ^ (s - r) ≠ 0)
    (hh_nz : x0 ⟨18 + ih.1, by omega⟩ % p ^ (s - r) ≠ 0) :
    ¬ Collision.Diffuse (SL1D3GammaK p c₀ c₁ σ k) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hps_pos : 0 < p ^ s := pow_pos hp_pos s
  have hpr1_pos : 0 < p ^ (r + 1) := pow_pos hp_pos (r + 1)
  have hr1_le_s : r + 1 ≤ s := by omega
  let P_real := poly27ParamsOf σ ω P.L P.M P.m₁ P.m₂ P.n₁ P.n₂ P.dropIdx
  let x0_p : Fin 27 → ℤ_[p] := fun i ↦ (x0 i : ℤ_[p])
  let B_p : Matrix (Fin 27) (Fin 27) ℤ_[p] := fun i j ↦ (B i j : ℤ_[p])
  have hP_map_s : P_real.map (PadicInt.toZModPow s) =
      (P.withMod (p ^ s) nc₀_s nc₁_s).toParams
        (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁) := by
    simp only [Poly27Params.map, Poly27NatParams.toParams, Poly27NatParams.withMod, P_real,
      poly27ParamsOf, map_natCast, hPπ, CubNat.mod_toCubic]
    congr 1
  have hF0 : ∀ i : Fin 27, (p : ℤ_[p]) ^ s ∣ poly27Eval P_real x0_p i := by
    intro i
    rw [← toZModPow_eq_zero_iff_dvd, map_poly27Eval, hP_map_s]
    have hsound := checkEvalWithWit_sound (P.withMod (p ^ s) nc₀_s nc₁_s) hps_pos
      (PadicInt.toZModPow s c₀) (PadicInt.toZModPow s c₁) hnc₀_s hnc₁_s x0 evalWit hF i
    have hx0' : (fun j ↦ PadicInt.toZModPow s (x0_p j)) =
        (fun j ↦ (x0 j : ZMod (p ^ s))) := by funext j; simp [x0_p]
    rw [hx0']
    exact hsound
  have hP_map_r1 : P_real.map (PadicInt.toZModPow (r + 1)) =
      (P.withMod (p ^ (r + 1)) nc0R1 nc1R1).toParams
        (PadicInt.toZModPow (r + 1) c₀) (PadicInt.toZModPow (r + 1) c₁) := by
    simp only [Poly27Params.map, Poly27NatParams.toParams, Poly27NatParams.withMod, P_real,
      poly27ParamsOf, map_natCast, hPπ]
    congr 1
    · exact cubicToZModPow_eq_of_le hr1_le_s _ _ hσw
    · exact cubicToZModPow_eq_of_le hr1_le_s _ _ hσw2
    · exact cubicToZModPow_eq_of_le hr1_le_s _ _ hcw1
    · exact cubicToZModPow_eq_of_le hr1_le_s _ _ hcw2
  have hJ_sound := checkJacWithWit_sound (P.withMod (p ^ (r + 1)) nc0R1 nc1R1) hpr1_pos
    (PadicInt.toZModPow (r + 1) c₀) (PadicInt.toZModPow (r + 1) c₁) hnc₀_r1 hnc₁_r1 x0 J jacWit hJ
  have hJB_sound := checkMatMulDiag_sound (p ^ (r + 1)) J B (p ^ r) hJB
  have hJB_p : ∀ i j : Fin 27, (p : ℤ_[p]) ^ (r + 1) ∣
      ((∑ k : Fin 27, poly27Jac P_real x0_p i k * B_p k j) -
        if i = j then (p : ℤ_[p]) ^ r else 0) := by
    intro i j
    rw [← toZModPow_eq_zero_iff_dvd, map_sub, map_sum]
    have hterm : ∀ k : Fin 27,
        PadicInt.toZModPow (r + 1) (poly27Jac P_real x0_p i k * B_p k j) =
          (J i k : ZMod (p ^ (r + 1))) * (B k j : ZMod (p ^ (r + 1))) := by
      intro k
      rw [map_mul, map_poly27Jac, hP_map_r1]
      have hx0' : (fun t ↦ PadicInt.toZModPow (r + 1) (x0_p t)) =
          (fun t ↦ (x0 t : ZMod (p ^ (r + 1)))) := by funext t; simp [x0_p]
      rw [hx0']
      have hJk : poly27Jac ((P.withMod (p ^ (r + 1)) nc0R1 nc1R1).toParams
          (PadicInt.toZModPow (r + 1) c₀) (PadicInt.toZModPow (r + 1) c₁))
          (fun t ↦ (x0 t : ZMod (p ^ (r + 1)))) i k = (J i k : ZMod (p ^ (r + 1))) :=
        hJ_sound i k
      exact congrArg₂ (· * ·) hJk (by simp [B_p])
    simp only [hterm]
    rw [hJB_sound i j]
    split_ifs <;> simp
  obtain ⟨v, hv_root, hv_close⟩ := exists_root_of_newton_cert (p := p) (n := 27) (r := r) (s := s)
    (poly27Eval P_real) (poly27Jac P_real) (poly27_taylor P_real) (poly27_lip P_real)
    x0_p B_p hrs hF0 hJB_p
  have hv_cong : ∀ i : Fin 27, (p : ℤ_[p]) ^ k ∣ v i := by
    intro i
    have hdiff : (p : ℤ_[p]) ^ k ∣ v i - x0_p i :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) hksr) (hv_close i)
    have hx0_dvd : (p : ℤ_[p]) ^ k ∣ x0_p i := by
      obtain ⟨q, hq⟩ := checkAllDvd_sound (p ^ k) x0 hcong i
      exact ⟨(q : ℤ_[p]), by simp [x0_p, hq]⟩
    have := dvd_add hdiff hx0_dvd
    simpa using this
  have hne_of_mod : ∀ (idx : Fin 27), x0 idx % p ^ (s - r) ≠ 0 → v idx ≠ 0 := by
    intro idx hmod hv0
    have hclose := hv_close idx
    rw [hv0, zero_sub, dvd_neg] at hclose
    have h0 : PadicInt.toZModPow (s - r) (x0_p idx) = 0 :=
      (toZModPow_eq_zero_iff_dvd (s - r) _).mpr hclose
    have h0' : (x0 idx : ZMod (p ^ (s - r))) = 0 := by simpa [x0_p] using h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hmod (Nat.mod_eq_zero_of_dvd h0')
  have hg_ne : ∃ i : Fin 9, v ⟨9 + i.1, by omega⟩ ≠ 0 := ⟨ig, hne_of_mod _ hg_nz⟩
  have hh_ne : ∃ i : Fin 9, v ⟨18 + i.1, by omega⟩ ≠ 0 := ⟨ih, hne_of_mod _ hh_nz⟩
  exact not_diffuse_of_poly27_root σ hσ hfix ω k hk hfinH P.L P.M P.m₁ P.m₂ P.n₁ P.n₂
    hm₁ hm₁L hm₂ hm₂L hn₁ hn₁M hn₂ hn₂M P.dropIdx hdrop_lt u₀ tr₀ htr htr_unit hdrop
    v hv_cong hg_ne hh_ne hv_root

end NatCertBridge

end Collision.D3.Proof
end
