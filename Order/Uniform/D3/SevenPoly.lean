/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.Poly27
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact Degree-7 Bivariate Formal Power Series Engine for `p = 7` (All `k ≥ 2`)

We implement exact integer arithmetic in `ℤ[ζ, r]` (`K4Int`, where `ζ² + ζ + 1 = 0` and
`r² = -4 - 11 ζ`), sparse truncated bivariate polynomials in `ℤ[ζ, r][X₀, X₁] / (X₀, X₁)⁸`
(`PolySparse`), and the cyclic algebra `CubPoly` / `CycPoly` over `PolySparse`, together with
kernel-decidable checkers `checkPoly27E1Det`, `checkPoly27E2`, `checkPoly27E3`, `checkBinomK4`,
and `checkAIndInv`.

We prove polymorphic soundness over any commutative ring `S` receiving a ring homomorphism
`f : ℤ_[7] →+* S` (used with `S = MvPolynomial (Fin 27) ℤ_[7]` in `Order/Uniform/D3/Seven.lean`), yielding
exact `O(7^{8k})` residual expansions on all 27 equations for every `k ≥ 2`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-! ### Part 1: Exact Arithmetic in `ℤ[ζ, r]` (`ζ² + ζ + 1 = 0`, `r² = -4 - 11 ζ`) -/

/-- An element `a + b ζ + c r + d ζ r` of `ℤ[ζ, r]`. -/
@[ext]
structure K4Int where
  /-- Coefficient of `1`. -/
  a : ℤ
  /-- Coefficient of `ζ`. -/
  b : ℤ
  /-- Coefficient of `r`. -/
  c : ℤ
  /-- Coefficient of `ζ r`. -/
  d : ℤ
  deriving DecidableEq

namespace K4Int

/-- Zero in `K4Int`. -/
def zero : K4Int := ⟨0, 0, 0, 0⟩

/-- Integer embedding `n ↦ n` in `K4Int`. -/
def ofInt (n : ℤ) : K4Int := ⟨n, 0, 0, 0⟩

/-- The primitive cube root of unity `ζ`. -/
def zeta : K4Int := ⟨0, 1, 0, 0⟩

/-- `ζ² = -1 - ζ`. -/
def zeta2 : K4Int := ⟨-1, -1, 0, 0⟩

/-- Test whether all four integer coordinates vanish. -/
def isZero (u : K4Int) : Bool :=
  u.a == 0 && u.b == 0 && u.c == 0 && u.d == 0

/-- Addition in `K4Int`. -/
def add (u v : K4Int) : K4Int :=
  ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩

/-- Subtraction in `K4Int`. -/
def sub (u v : K4Int) : K4Int :=
  ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d⟩

/-- Negation in `K4Int`. -/
def neg (u : K4Int) : K4Int :=
  ⟨-u.a, -u.b, -u.c, -u.d⟩

/-- Integer scalar multiplication in `K4Int`. -/
def scaleZ (s : ℤ) (u : K4Int) : K4Int :=
  ⟨s * u.a, s * u.b, s * u.c, s * u.d⟩

/-- Multiplication in `ℤ[ζ, r] / (ζ² + ζ + 1, r² + 4 + 11 ζ)`. -/
def mul (u v : K4Int) : K4Int :=
  let p00_0 := u.a * v.a - u.b * v.b
  let p00_1 := u.a * v.b + u.b * v.a - u.b * v.b
  let p11_0 := u.c * v.c - u.d * v.d
  let p11_1 := u.c * v.d + u.d * v.c - u.d * v.d
  let r2_0 := -4 * p11_0 + 11 * p11_1
  let r2_1 := -11 * p11_0 + 7 * p11_1
  let p01_0 := u.a * v.c - u.b * v.d
  let p01_1 := u.a * v.d + u.b * v.c - u.b * v.d
  let p10_0 := u.c * v.a - u.d * v.b
  let p10_1 := u.c * v.b + u.d * v.a - u.d * v.b
  ⟨p00_0 + r2_0, p00_1 + r2_1, p01_0 + p10_0, p01_1 + p10_1⟩

/-- Evaluate `u ∈ K4Int` in any commutative ring `R` at `(ζ, r)`. -/
def eval {R : Type*} [CommRing R] (ζ r : R) (u : K4Int) : R :=
  (u.a : R) + (u.b : R) * ζ + (u.c : R) * r + (u.d : R) * ζ * r

section EvalLemmas

variable {R : Type*} [CommRing R] (ζ r : R)

@[simp] theorem eval_zero : zero.eval ζ r = 0 := by simp [eval, zero]
@[simp] theorem eval_ofInt (n : ℤ) : (ofInt n).eval ζ r = (n : R) := by simp [eval, ofInt]
@[simp] theorem eval_zeta : zeta.eval ζ r = ζ := by simp [eval, zeta]

theorem eval_zeta2 (hζ : ζ ^ 2 + ζ + 1 = 0) : zeta2.eval ζ r = ζ ^ 2 := by
  simp only [eval, zeta2, Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
  linear_combination -hζ

theorem eval_add (u v : K4Int) : (u.add v).eval ζ r = u.eval ζ r + v.eval ζ r := by
  simp only [eval, add, Int.cast_add]; ring

theorem eval_sub (u v : K4Int) : (u.sub v).eval ζ r = u.eval ζ r - v.eval ζ r := by
  simp only [eval, sub, Int.cast_sub]; ring

theorem eval_neg (u : K4Int) : u.neg.eval ζ r = -u.eval ζ r := by
  simp only [eval, neg, Int.cast_neg]; ring

theorem eval_scaleZ (s : ℤ) (u : K4Int) : (u.scaleZ s).eval ζ r = (s : R) * u.eval ζ r := by
  simp only [eval, scaleZ, Int.cast_mul]; ring

theorem eval_eq_zero_of_isZero {u : K4Int} (h : u.isZero = true) : u.eval ζ r = 0 := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  simp [eval, ha, hb, hc, hd]

theorem eval_mul (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0) (u v : K4Int) :
    (u.mul v).eval ζ r = u.eval ζ r * v.eval ζ r := by
  simp only [eval, mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination
    -((u.b : R) * (v.b : R) + (u.b : R) * (v.d : R) * r + (u.d : R) * (v.b : R) * r -
      (u.c : R) * (v.d : R) * 11 - (u.d : R) * (v.c : R) * 11 -
      (u.d : R) * (v.d : R) * (11 * ζ - 7)) * hζ -
    ((u.c : R) * (v.c : R) + ((u.c : R) * (v.d : R) + (u.d : R) * (v.c : R)) * ζ +
      (u.d : R) * (v.d : R) * ζ ^ 2) * hr

theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (u : K4Int) :
    f (u.eval ζ r) = u.eval (f ζ) (f r) := by
  simp [eval]

end EvalLemmas

end K4Int

/-! ### Part 2: Sparse Truncated Bivariate Polynomials in `K4Int[X₀, X₁] / (X₀, X₁)⁸` -/

/-- Sparse bivariate polynomial over `K4Int`, stored as a list of `(deg₀, deg₁, coeff)` terms. -/
abbrev PolySparse := List (ℕ × ℕ × K4Int)

namespace PolySparse

/-- Zero polynomial. -/
def pzero : PolySparse := []

/-- Constant polynomial. -/
def pconst (c : K4Int) : PolySparse := if c.isZero then [] else [(0, 0, c)]

/-- Test whether all coefficients in `P` are zero. -/
def isZero (P : PolySparse) : Bool := P.all fun t ↦ t.2.2.isZero

/-- Test whether every term of `P` has total degree at least `1`. -/
def noConst (P : PolySparse) : Bool := P.all fun t ↦ 1 ≤ t.1 + t.2.1

/-- Insert a term `(a, b, c)` into a sorted sparse list, merging equal exponents and dropping
zeros. -/
def insertTerm (a b : ℕ) (c : K4Int) : PolySparse → PolySparse
  | [] => if c.isZero then [] else [(a, b, c)]
  | (a', b', c') :: rest =>
    if a < a' || (a == a' && b < b') then
      if c.isZero then (a', b', c') :: rest else (a, b, c) :: (a', b', c') :: rest
    else if a == a' && b == b' then
      let s := c.add c'
      if s.isZero then rest else (a, b, s) :: rest
    else
      (a', b', c') :: insertTerm a b c rest

/-- Polynomial addition. -/
def padd : PolySparse → PolySparse → PolySparse
  | [], Q => Q
  | (a, b, c) :: rest, Q => insertTerm a b c (padd rest Q)

/-- Scale by an integer `s : ℤ`. -/
def pscaleZAux (s : ℤ) : PolySparse → PolySparse
  | [] => []
  | (a, b, c) :: rest =>
    let c' := c.scaleZ s
    if c'.isZero then pscaleZAux s rest else (a, b, c') :: pscaleZAux s rest

/-- Scale by an integer `s : ℤ`, short-circuiting on `s = 0`. -/
def pscaleZ (s : ℤ) (P : PolySparse) : PolySparse :=
  if s == 0 then [] else pscaleZAux s P

/-- Scale by a `K4Int` constant `k`. -/
def pscaleAux (k : K4Int) : PolySparse → PolySparse
  | [] => []
  | (a, b, c) :: rest =>
    let c' := k.mul c
    if c'.isZero then pscaleAux k rest else (a, b, c') :: pscaleAux k rest

/-- Scale by a `K4Int` constant `k`, short-circuiting on `k = 0`. -/
def pscale (k : K4Int) (P : PolySparse) : PolySparse :=
  if k.isZero then [] else pscaleAux k P

/-- Polynomial negation. -/
def pneg (P : PolySparse) : PolySparse := pscaleZ (-1) P

/-- Polynomial subtraction. -/
def psub (P Q : PolySparse) : PolySparse := padd P (pneg Q)

/-- Multiply a single term `(a, b, c)` by `Q`, truncating at total degree `≤ 7`. -/
def pmulTerm (a b : ℕ) (c : K4Int) : PolySparse → PolySparse → PolySparse
  | [], acc => acc
  | (a', b', c') :: rest, acc =>
    let acc' :=
      if a + b + a' + b' ≤ 7 then insertTerm (a + a') (b + b') (c.mul c') acc else acc
    pmulTerm a b c rest acc'

/-- Tail-recursive helper for truncated polynomial multiplication. -/
def pmulAux : PolySparse → PolySparse → PolySparse → PolySparse
  | [], _, acc => acc
  | (a, b, c) :: rest, Q, acc => pmulAux rest Q (pmulTerm a b c Q acc)

/-- Polynomial multiplication truncated modulo `(X₀, X₁)⁸`. -/
def pmul (P Q : PolySparse) : PolySparse := pmulAux P Q []

/-- Evaluate a sparse polynomial in any commutative ring `R` at `(ζ, r, x₀, x₁)`. -/
def eval {R : Type*} [CommRing R] (ζ r x₀ x₁ : R) : PolySparse → R
  | [] => 0
  | (a, b, c) :: rest => c.eval ζ r * x₀ ^ a * x₁ ^ b + eval ζ r x₀ x₁ rest

section EvalLemmas

variable {R : Type*} [CommRing R] (ζ r x₀ x₁ : R)

@[simp] theorem eval_nil : eval ζ r x₀ x₁ [] = 0 := rfl
@[simp] theorem eval_pzero : eval ζ r x₀ x₁ pzero = 0 := rfl

theorem eval_pconst (c : K4Int) : eval ζ r x₀ x₁ (pconst c) = c.eval ζ r := by
  unfold pconst
  split_ifs with hc
  · simp [K4Int.eval_eq_zero_of_isZero ζ r hc]
  · simp [eval]

theorem eval_eq_zero_of_isZero {P : PolySparse} (h : P.isZero = true) :
    eval ζ r x₀ x₁ P = 0 := by
  induction P with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [isZero, List.all_cons, Bool.and_eq_true] at h
    simp only [eval, K4Int.eval_eq_zero_of_isZero ζ r h.1, zero_mul, zero_add]
    exact ih h.2

theorem dvd_eval_of_noConst {P : PolySparse} (h : P.noConst = true) {T : R}
    (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) : T ∣ eval ζ r x₀ x₁ P := by
  induction P with
  | nil => exact dvd_zero T
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [noConst, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [eval]
    refine dvd_add ?_ (ih h.2)
    by_cases ha : 1 ≤ a
    · have hxa : T ∣ x₀ ^ a := dvd_pow hx₀ (by omega)
      rw [mul_assoc, mul_left_comm]
      exact dvd_mul_of_dvd_left hxa _
    · have hb : 1 ≤ b := by omega
      have hxb : T ∣ x₁ ^ b := dvd_pow hx₁ (by omega)
      exact dvd_mul_of_dvd_right hxb _

theorem eval_insertTerm (a b : ℕ) (c : K4Int) (P : PolySparse) :
    eval ζ r x₀ x₁ (insertTerm a b c P) = c.eval ζ r * x₀ ^ a * x₁ ^ b + eval ζ r x₀ x₁ P := by
  induction P with
  | nil =>
    unfold insertTerm
    split_ifs with hc
    · simp [eval, K4Int.eval_eq_zero_of_isZero ζ r hc]
    · simp [eval]
  | cons hd tl ih =>
    rcases hd with ⟨a', b', c'⟩
    unfold insertTerm
    dsimp only
    split_ifs with hlt hc heq hs
    · simp [eval, K4Int.eval_eq_zero_of_isZero ζ r hc]
    · simp [eval]
    · simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hzero := K4Int.eval_eq_zero_of_isZero ζ r hs
      rw [K4Int.eval_add] at hzero
      simp only [eval]
      linear_combination -(x₀ ^ a * x₁ ^ b) * hzero
    · simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [eval, K4Int.eval_add]
      ring
    · simp only [eval, ih]
      ring

theorem eval_padd (P Q : PolySparse) :
    eval ζ r x₀ x₁ (padd P Q) = eval ζ r x₀ x₁ P + eval ζ r x₀ x₁ Q := by
  induction P with
  | nil => simp [padd, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [padd, eval, eval_insertTerm, ih]
    ring

theorem eval_pscaleZAux (s : ℤ) (P : PolySparse) :
    eval ζ r x₀ x₁ (pscaleZAux s P) = (s : R) * eval ζ r x₀ x₁ P := by
  induction P with
  | nil => simp [pscaleZAux, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    unfold pscaleZAux
    dsimp only
    split_ifs with hc
    · have hz := K4Int.eval_eq_zero_of_isZero ζ r hc
      rw [K4Int.eval_scaleZ] at hz
      simp only [eval, ih]
      linear_combination -(x₀ ^ a * x₁ ^ b) * hz
    · simp only [eval, K4Int.eval_scaleZ, ih]
      ring

theorem eval_pscaleZ (s : ℤ) (P : PolySparse) :
    eval ζ r x₀ x₁ (pscaleZ s P) = (s : R) * eval ζ r x₀ x₁ P := by
  unfold pscaleZ
  split_ifs with hs
  · simp only [beq_iff_eq] at hs; simp [hs, eval]
  · exact eval_pscaleZAux ζ r x₀ x₁ s P

theorem eval_pscaleAux (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (k : K4Int) (P : PolySparse) :
    eval ζ r x₀ x₁ (pscaleAux k P) = k.eval ζ r * eval ζ r x₀ x₁ P := by
  induction P with
  | nil => simp [pscaleAux, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    unfold pscaleAux
    dsimp only
    split_ifs with hc
    · have hz := K4Int.eval_eq_zero_of_isZero ζ r hc
      rw [K4Int.eval_mul ζ r hζ hr] at hz
      simp only [eval, ih]
      linear_combination -(x₀ ^ a * x₁ ^ b) * hz
    · simp only [eval, K4Int.eval_mul ζ r hζ hr, ih]
      ring

theorem eval_pscale (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (k : K4Int) (P : PolySparse) :
    eval ζ r x₀ x₁ (pscale k P) = k.eval ζ r * eval ζ r x₀ x₁ P := by
  unfold pscale
  split_ifs with hk
  · simp [eval, K4Int.eval_eq_zero_of_isZero ζ r hk]
  · exact eval_pscaleAux ζ r x₀ x₁ hζ hr k P

theorem eval_pneg (P : PolySparse) : eval ζ r x₀ x₁ (pneg P) = -eval ζ r x₀ x₁ P := by
  simp [pneg, eval_pscaleZ]

theorem eval_psub (P Q : PolySparse) :
    eval ζ r x₀ x₁ (psub P Q) = eval ζ r x₀ x₁ P - eval ζ r x₀ x₁ Q := by
  simp [psub, eval_padd, eval_pneg, sub_eq_add_neg]

private theorem dvd_pow8_of_deg_ge8 {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁)
    {a b : ℕ} (hab : 8 ≤ a + b) : T ^ 8 ∣ x₀ ^ a * x₁ ^ b := by
  have h1 : T ^ a ∣ x₀ ^ a := pow_dvd_pow_of_dvd hx₀ a
  have h2 : T ^ b ∣ x₁ ^ b := pow_dvd_pow_of_dvd hx₁ b
  have h3 : T ^ (a + b) ∣ x₀ ^ a * x₁ ^ b := by
    rw [pow_add]; exact mul_dvd_mul h1 h2
  exact dvd_trans (pow_dvd_pow T hab) h3

theorem eval_pmulTerm (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁)
    (a b : ℕ) (c : K4Int) (Q acc : PolySparse) :
    T ^ 8 ∣ (c.eval ζ r * x₀ ^ a * x₁ ^ b * eval ζ r x₀ x₁ Q + eval ζ r x₀ x₁ acc -
      eval ζ r x₀ x₁ (pmulTerm a b c Q acc)) := by
  induction Q generalizing acc with
  | nil => simp [pmulTerm, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a', b', c'⟩
    simp only [pmulTerm, eval]
    split_ifs with hdeg
    · have hstep := ih (insertTerm (a + a') (b + b') (c.mul c') acc)
      rw [eval_insertTerm, K4Int.eval_mul ζ r hζ hr] at hstep
      convert hstep using 1
      rw [pow_add, pow_add]; ring
    · have hstep := ih acc
      have hdrop : T ^ 8 ∣ (c.eval ζ r * c'.eval ζ r) * (x₀ ^ (a + a') * x₁ ^ (b + b')) :=
        dvd_mul_of_dvd_right (dvd_pow8_of_deg_ge8 x₀ x₁ hx₀ hx₁ (by omega)) _
      have hdecomp :
          c.eval ζ r * x₀ ^ a * x₁ ^ b *
              (c'.eval ζ r * x₀ ^ a' * x₁ ^ b' + eval ζ r x₀ x₁ tl) +
            eval ζ r x₀ x₁ acc - eval ζ r x₀ x₁ (pmulTerm a b c tl acc) =
          (c.eval ζ r * c'.eval ζ r) * (x₀ ^ (a + a') * x₁ ^ (b + b')) +
          (c.eval ζ r * x₀ ^ a * x₁ ^ b * eval ζ r x₀ x₁ tl +
            eval ζ r x₀ x₁ acc - eval ζ r x₀ x₁ (pmulTerm a b c tl acc)) := by
        rw [pow_add, pow_add]; ring
      rw [hdecomp]
      exact dvd_add hdrop hstep

theorem eval_pmulAux (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) (P Q acc : PolySparse) :
    T ^ 8 ∣ (eval ζ r x₀ x₁ P * eval ζ r x₀ x₁ Q + eval ζ r x₀ x₁ acc -
      eval ζ r x₀ x₁ (pmulAux P Q acc)) := by
  induction P generalizing acc with
  | nil => simp [pmulAux, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [pmulAux, eval]
    have h1 := eval_pmulTerm ζ r x₀ x₁ hζ hr hx₀ hx₁ a b c Q acc
    have h2 := ih (pmulTerm a b c Q acc)
    have hdecomp :
        (c.eval ζ r * x₀ ^ a * x₁ ^ b + eval ζ r x₀ x₁ tl) * eval ζ r x₀ x₁ Q +
          eval ζ r x₀ x₁ acc - eval ζ r x₀ x₁ (pmulAux tl Q (pmulTerm a b c Q acc)) =
        (c.eval ζ r * x₀ ^ a * x₁ ^ b * eval ζ r x₀ x₁ Q + eval ζ r x₀ x₁ acc -
          eval ζ r x₀ x₁ (pmulTerm a b c Q acc)) +
        (eval ζ r x₀ x₁ tl * eval ζ r x₀ x₁ Q + eval ζ r x₀ x₁ (pmulTerm a b c Q acc) -
          eval ζ r x₀ x₁ (pmulAux tl Q (pmulTerm a b c Q acc))) := by ring
    rw [hdecomp]
    exact dvd_add h1 h2

theorem eval_pmul (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) (P Q : PolySparse) :
    T ^ 8 ∣ (eval ζ r x₀ x₁ P * eval ζ r x₀ x₁ Q - eval ζ r x₀ x₁ (pmul P Q)) := by
  simpa [pmul, eval] using eval_pmulAux ζ r x₀ x₁ hζ hr hx₀ hx₁ P Q []

theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (P : PolySparse) :
    f (eval ζ r x₀ x₁ P) = eval (f ζ) (f r) (f x₀) (f x₁) P := by
  induction P with
  | nil => simp [eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp [eval, K4Int.map_eval, ih]

end EvalLemmas

end PolySparse

/-! ### Part 3: `CubPoly` and `CycPoly` over `PolySparse` (`p = 7, c₀ = -2, c₁ = 0`) -/

/-- Triple of `PolySparse` representing an element of `CubicRing _ (-2) 0`. -/
structure CubPoly where
  /-- Constant coefficient. -/
  a₀ : PolySparse
  /-- Linear (`w`) coefficient. -/
  a₁ : PolySparse
  /-- Quadratic (`w²`) coefficient. -/
  a₂ : PolySparse

/-- Triple of `CubPoly` representing an element of `Cyc3 _ (-2) 0`. -/
structure CycPoly where
  /-- Degree-0 component `a`. -/
  a : CubPoly
  /-- Degree-1 component `b`. -/
  b : CubPoly
  /-- Degree-2 component `c`. -/
  c : CubPoly

namespace CubPoly

open PolySparse

/-- Zero element of `CubPoly`. -/
def zero : CubPoly := ⟨[], [], []⟩

/-- Identity element of `CubPoly`. -/
def one : CubPoly := ⟨pconst (K4Int.ofInt 1), [], []⟩

/-- Addition in `CubPoly`. -/
def add (x y : CubPoly) : CubPoly := ⟨padd x.a₀ y.a₀, padd x.a₁ y.a₁, padd x.a₂ y.a₂⟩

/-- Subtraction in `CubPoly`. -/
def sub (x y : CubPoly) : CubPoly := ⟨psub x.a₀ y.a₀, psub x.a₁ y.a₁, psub x.a₂ y.a₂⟩

/-- Integer scaling in `CubPoly`. -/
def scaleZ (s : ℤ) (x : CubPoly) : CubPoly := ⟨pscaleZ s x.a₀, pscaleZ s x.a₁, pscaleZ s x.a₂⟩

/-- `K4Int` scaling in `CubPoly`. -/
def scale (k : K4Int) (x : CubPoly) : CubPoly := ⟨pscale k x.a₀, pscale k x.a₁, pscale k x.a₂⟩

/-- Multiplication in `CubicRing _ (-2) 0` (`w³ = 2`) truncated modulo `(X₀, X₁)⁸`. -/
def mul (x y : CubPoly) : CubPoly :=
  let p12 := padd (pmul x.a₁ y.a₂) (pmul x.a₂ y.a₁)
  let p22 := pmul x.a₂ y.a₂
  ⟨padd (pmul x.a₀ y.a₀) (pscaleZ 2 p12),
   padd (padd (pmul x.a₀ y.a₁) (pmul x.a₁ y.a₀)) (pscaleZ 2 p22),
   padd (padd (pmul x.a₀ y.a₂) (pmul x.a₁ y.a₁)) (pmul x.a₂ y.a₀)⟩

/-- Diagonal Frobenius `σ ⟨a₀, a₁, a₂⟩ = ⟨a₀, ζ a₁, ζ² a₂⟩`. -/
def sig (x : CubPoly) : CubPoly := ⟨x.a₀, pscale K4Int.zeta x.a₁, pscale K4Int.zeta2 x.a₂⟩

/-- Evaluate a `CubPoly` into `CubicRing R (-2) 0`. -/
def eval {R : Type*} [CommRing R] (ζ r x₀ x₁ : R) (x : CubPoly) : CubicRing R (-2) 0 :=
  ⟨PolySparse.eval ζ r x₀ x₁ x.a₀, PolySparse.eval ζ r x₀ x₁ x.a₁, PolySparse.eval ζ r x₀ x₁ x.a₂⟩

section EvalLemmas

variable {R : Type*} [CommRing R] (ζ r x₀ x₁ : R)

@[simp] theorem eval_zero : zero.eval ζ r x₀ x₁ = 0 := rfl

theorem eval_one : one.eval ζ r x₀ x₁ = 1 := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [eval, one, pconst, K4Int.isZero, K4Int.ofInt,
    K4Int.eval, PolySparse.eval]

theorem eval_add (x y : CubPoly) :
    (add x y).eval ζ r x₀ x₁ = x.eval ζ r x₀ x₁ + y.eval ζ r x₀ x₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [eval, add, eval_padd]

theorem eval_sub (x y : CubPoly) :
    (sub x y).eval ζ r x₀ x₁ = x.eval ζ r x₀ x₁ - y.eval ζ r x₀ x₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [eval, sub, eval_psub]

theorem eval_scaleZ (s : ℤ) (x : CubPoly) :
    (scaleZ s x).eval ζ r x₀ x₁ = CubicRing.ofBase (s : R) * x.eval ζ r x₀ x₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [eval, scaleZ, eval_pscaleZ, CubicRing.ofBase]

theorem eval_scale (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (k : K4Int) (x : CubPoly) :
    (scale k x).eval ζ r x₀ x₁ = CubicRing.ofBase (k.eval ζ r) * x.eval ζ r x₀ x₁ := by
  refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [eval, scale, eval_pscale ζ r x₀ x₁ hζ hr, CubicRing.ofBase]

theorem eval_sig (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0) (x : CubPoly) :
    (sig x).eval ζ r x₀ x₁ =
      Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ (x.eval ζ r x₀ x₁) := by
  refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [eval, sig, Cyc3.applySig, eval_pscale ζ r x₀ x₁ hζ hr, K4Int.eval_zeta2 ζ r hζ] <;> ring

theorem eval_mul (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) (x y : CubPoly) :
    Cyc3.ElemDvd (T ^ 8) (x.eval ζ r x₀ x₁ * y.eval ζ r x₀ x₁ - (mul x y).eval ζ r x₀ x₁) := by
  have hm := fun P Q ↦ eval_pmul ζ r x₀ x₁ hζ hr hx₀ hx₁ P Q
  refine ⟨?_, ?_, ?_⟩
  · simp only [CubicRing.sub_a₀, CubicRing.mul_a₀, eval, mul, eval_padd, eval_pscaleZ,
      Int.cast_ofNat]
    have hdecomp :
        PolySparse.eval ζ r x₀ x₁ x.a₀ * PolySparse.eval ζ r x₀ x₁ y.a₀ -
          (-2) * (PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₂ +
            PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₁) -
          (PolySparse.eval ζ r x₀ x₁ (pmul x.a₀ y.a₀) +
            2 * (PolySparse.eval ζ r x₀ x₁ (pmul x.a₁ y.a₂) +
              PolySparse.eval ζ r x₀ x₁ (pmul x.a₂ y.a₁))) =
        (PolySparse.eval ζ r x₀ x₁ x.a₀ * PolySparse.eval ζ r x₀ x₁ y.a₀ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₀ y.a₀)) +
        2 * (PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₂ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₁ y.a₂)) +
        2 * (PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₁ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₂ y.a₁)) := by ring
    rw [hdecomp]
    exact dvd_add (dvd_add (hm _ _) (dvd_mul_of_dvd_right (hm _ _) 2))
      (dvd_mul_of_dvd_right (hm _ _) 2)
  · simp only [CubicRing.sub_a₁, CubicRing.mul_a₁, eval, mul, eval_padd, eval_pscaleZ,
      Int.cast_ofNat]
    have hdecomp :
        PolySparse.eval ζ r x₀ x₁ x.a₀ * PolySparse.eval ζ r x₀ x₁ y.a₁ +
          PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₀ -
          0 * (PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₂ +
            PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₁) -
          (-2) * (PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₂) -
          (PolySparse.eval ζ r x₀ x₁ (pmul x.a₀ y.a₁) +
            PolySparse.eval ζ r x₀ x₁ (pmul x.a₁ y.a₀) +
            2 * PolySparse.eval ζ r x₀ x₁ (pmul x.a₂ y.a₂)) =
        (PolySparse.eval ζ r x₀ x₁ x.a₀ * PolySparse.eval ζ r x₀ x₁ y.a₁ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₀ y.a₁)) +
        (PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₀ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₁ y.a₀)) +
        2 * (PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₂ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₂ y.a₂)) := by ring
    rw [hdecomp]
    exact dvd_add (dvd_add (hm _ _) (hm _ _)) (dvd_mul_of_dvd_right (hm _ _) 2)
  · simp only [CubicRing.sub_a₂, CubicRing.mul_a₂, eval, mul, eval_padd]
    have hdecomp :
        PolySparse.eval ζ r x₀ x₁ x.a₀ * PolySparse.eval ζ r x₀ x₁ y.a₂ +
          PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₁ +
          PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₀ -
          0 * (PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₂) -
          (PolySparse.eval ζ r x₀ x₁ (pmul x.a₀ y.a₂) +
            PolySparse.eval ζ r x₀ x₁ (pmul x.a₁ y.a₁) +
            PolySparse.eval ζ r x₀ x₁ (pmul x.a₂ y.a₀)) =
        (PolySparse.eval ζ r x₀ x₁ x.a₀ * PolySparse.eval ζ r x₀ x₁ y.a₂ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₀ y.a₂)) +
        (PolySparse.eval ζ r x₀ x₁ x.a₁ * PolySparse.eval ζ r x₀ x₁ y.a₁ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₁ y.a₁)) +
        (PolySparse.eval ζ r x₀ x₁ x.a₂ * PolySparse.eval ζ r x₀ x₁ y.a₀ -
          PolySparse.eval ζ r x₀ x₁ (pmul x.a₂ y.a₀)) := by ring
    rw [hdecomp]
    exact dvd_add (dvd_add (hm _ _) (hm _ _)) (hm _ _)

end EvalLemmas

end CubPoly

namespace CycPoly

open PolySparse

/-- Identity element of `CycPoly`. -/
def one : CycPoly := ⟨CubPoly.one, CubPoly.zero, CubPoly.zero⟩

/-- Addition in `CycPoly`. -/
def add (X Y : CycPoly) : CycPoly :=
  ⟨CubPoly.add X.a Y.a, CubPoly.add X.b Y.b, CubPoly.add X.c Y.c⟩

/-- Subtraction in `CycPoly`. -/
def sub (X Y : CycPoly) : CycPoly :=
  ⟨CubPoly.sub X.a Y.a, CubPoly.sub X.b Y.b, CubPoly.sub X.c Y.c⟩

/-- Integer scaling in `CycPoly`. -/
def scaleZ (s : ℤ) (X : CycPoly) : CycPoly :=
  ⟨CubPoly.scaleZ s X.a, CubPoly.scaleZ s X.b, CubPoly.scaleZ s X.c⟩

/-- `K4Int` scaling in `CycPoly`. -/
def scale (k : K4Int) (X : CycPoly) : CycPoly :=
  ⟨CubPoly.scale k X.a, CubPoly.scale k X.b, CubPoly.scale k X.c⟩

/-- Cyclic algebra multiplication at `π = 7` truncated modulo `(X₀, X₁)⁸`. -/
def mul (X Y : CycPoly) : CycPoly :=
  let sa := CubPoly.sig Y.a; let s2a := CubPoly.sig sa
  let sb := CubPoly.sig Y.b; let s2b := CubPoly.sig sb
  let sc := CubPoly.sig Y.c; let s2c := CubPoly.sig sc
  let pXb := CubPoly.scaleZ 7 X.b
  let pXc := CubPoly.scaleZ 7 X.c
  ⟨CubPoly.add (CubPoly.add (CubPoly.mul X.a Y.a) (CubPoly.mul pXb sc)) (CubPoly.mul pXc s2b),
   CubPoly.add (CubPoly.add (CubPoly.mul X.a Y.b) (CubPoly.mul X.b sa)) (CubPoly.mul pXc s2c),
   CubPoly.add (CubPoly.add (CubPoly.mul X.a Y.c) (CubPoly.mul X.b sb)) (CubPoly.mul X.c s2a)⟩

/-- Automorphism `τ₁` (`cw₁ = ζ²`, `cw₂ = ζ`). -/
def t1 (X : CycPoly) : CycPoly :=
  ⟨X.a, CubPoly.scale K4Int.zeta2 X.b, CubPoly.scale K4Int.zeta X.c⟩

/-- Automorphism `τ₂` (entrywise `σ`). -/
def t2 (X : CycPoly) : CycPoly :=
  ⟨CubPoly.sig X.a, CubPoly.sig X.b, CubPoly.sig X.c⟩

/-- Constant-term reduced norm `det0` at `π = 7` truncated modulo `(X₀, X₁)⁸`. -/
def det0 (X : CycPoly) : PolySparse :=
  let sa := CubPoly.sig X.a; let s2a := CubPoly.sig sa
  let sb := CubPoly.sig X.b; let s2b := CubPoly.sig sb
  let sc := CubPoly.sig X.c; let s2c := CubPoly.sig sc
  let t1 := CubPoly.mul (CubPoly.mul X.a sa) s2a
  let t2 := CubPoly.scaleZ 7 (CubPoly.mul (CubPoly.mul X.b sb) s2b)
  let t3 := CubPoly.scaleZ 49 (CubPoly.mul (CubPoly.mul X.c sc) s2c)
  let tri := CubPoly.add (CubPoly.add
    (CubPoly.mul (CubPoly.mul X.a sb) s2c)
    (CubPoly.mul (CubPoly.mul X.b sc) s2a))
    (CubPoly.mul (CubPoly.mul X.c sa) s2b)
  (CubPoly.sub (CubPoly.add (CubPoly.add t1 t2) t3) (CubPoly.scaleZ 7 tri)).a₀

/-- Unpack 9 coordinates of `U : Fin 27 → PolySparse` (optionally adding `D` to `a.a₀`). -/
def unpack (D : ℕ) (U : Fin 27 → PolySparse) (off : ℕ) (hoff : off + 8 < 27)
    (addD : Bool) : CycPoly :=
  let a0 := if addD then padd (U ⟨off, by omega⟩) (pconst (K4Int.ofInt D)) else U ⟨off, by omega⟩
  ⟨⟨a0, U ⟨off + 1, by omega⟩, U ⟨off + 2, by omega⟩⟩,
   ⟨U ⟨off + 3, by omega⟩, U ⟨off + 4, by omega⟩, U ⟨off + 5, by omega⟩⟩,
   ⟨U ⟨off + 6, by omega⟩, U ⟨off + 7, by omega⟩, U ⟨off + 8, by omega⟩⟩⟩

/-- Horner evaluation of `∑_{j=0}^7 C_S(j) * D^{7 - j} * dU^j` modulo `(X₀, X₁)⁸`.
Each intermediate term is used once so kernel reduction performs only 7 `CycPoly.mul` calls. -/
def powSeries (D : ℕ) (C_S : ℕ → K4Int) (dU : CycPoly) : CycPoly :=
  let d : ℤ := D
  let a7 := scale (C_S 7) one
  let a6 := add (scale (C_S 6) (scaleZ d one)) (mul dU a7)
  let a5 := add (scale (C_S 5) (scaleZ (d ^ 2) one)) (mul dU a6)
  let a4 := add (scale (C_S 4) (scaleZ (d ^ 3) one)) (mul dU a5)
  let a3 := add (scale (C_S 3) (scaleZ (d ^ 4) one)) (mul dU a4)
  let a2 := add (scale (C_S 2) (scaleZ (d ^ 5) one)) (mul dU a3)
  let a1 := add (scale (C_S 1) (scaleZ (d ^ 6) one)) (mul dU a2)
  add (scale (C_S 0) (scaleZ (d ^ 7) one)) (mul dU a1)

/-- Evaluate a `CycPoly` into `Cyc3 R (-2) 0`. -/
def eval {R : Type*} [CommRing R] (ζ r x₀ x₁ : R) (X : CycPoly) : Cyc3 R (-2) 0 :=
  ⟨X.a.eval ζ r x₀ x₁, X.b.eval ζ r x₀ x₁, X.c.eval ζ r x₀ x₁⟩

section EvalLemmas

variable {R : Type*} [CommRing R] (ζ r x₀ x₁ : R)

theorem eval_one : one.eval ζ r x₀ x₁ = Cyc3.one := by
  refine Cyc3.ext ?_ ?_ ?_
  · exact CubPoly.eval_one ζ r x₀ x₁
  · rfl
  · rfl

theorem eval_add (X Y : CycPoly) :
    (add X Y).eval ζ r x₀ x₁ = Cyc3.add (X.eval ζ r x₀ x₁) (Y.eval ζ r x₀ x₁) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> exact CubPoly.eval_add ζ r x₀ x₁ _ _

theorem eval_sub (X Y : CycPoly) :
    (sub X Y).eval ζ r x₀ x₁ = Cyc3.sub (X.eval ζ r x₀ x₁) (Y.eval ζ r x₀ x₁) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> exact CubPoly.eval_sub ζ r x₀ x₁ _ _

theorem eval_scaleZ (s : ℤ) (X : CycPoly) :
    (scaleZ s X).eval ζ r x₀ x₁ = Cyc3.smul (s : R) (X.eval ζ r x₀ x₁) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> exact CubPoly.eval_scaleZ ζ r x₀ x₁ s _

theorem eval_scale (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (k : K4Int) (X : CycPoly) :
    (scale k X).eval ζ r x₀ x₁ = Cyc3.smul (k.eval ζ r) (X.eval ζ r x₀ x₁) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> exact CubPoly.eval_scale ζ r x₀ x₁ hζ hr k _

theorem eval_t1 (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0) (X : CycPoly) :
    (t1 X).eval ζ r x₀ x₁ =
      Cyc3.tau1 (CubicRing.ofBase (ζ ^ 2)) (CubicRing.ofBase ζ) (X.eval ζ r x₀ x₁) := by
  refine Cyc3.ext rfl ?_ ?_
  · dsimp only [eval, t1, Cyc3.tau1]
    rw [CubPoly.eval_scale ζ r x₀ x₁ hζ hr, K4Int.eval_zeta2 ζ r hζ]
  · dsimp only [eval, t1, Cyc3.tau1]
    rw [CubPoly.eval_scale ζ r x₀ x₁ hζ hr, K4Int.eval_zeta]

theorem eval_t2 (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0) (X : CycPoly) :
    (t2 X).eval ζ r x₀ x₁ =
      Cyc3.tau2 (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ (X.eval ζ r x₀ x₁) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> exact CubPoly.eval_sig ζ r x₀ x₁ hζ hr _

theorem eval_mul (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) (X Y : CycPoly) :
    Cyc3.Dvd (T ^ 8) (Cyc3.sub
      (Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7
        (X.eval ζ r x₀ x₁) (Y.eval ζ r x₀ x₁))
      ((mul X Y).eval ζ r x₀ x₁)) := by
  have hm := fun x y ↦ CubPoly.eval_mul ζ r x₀ x₁ hζ hr hx₀ hx₁ x y
  have hsig := fun x ↦ CubPoly.eval_sig ζ r x₀ x₁ hζ hr x
  have hsc7 : ∀ x : CubPoly,
      (CubPoly.scaleZ 7 x).eval ζ r x₀ x₁ =
        CubicRing.ofBase (7 : R) * x.eval ζ r x₀ x₁ := fun x ↦ by
    simpa using CubPoly.eval_scaleZ ζ r x₀ x₁ 7 x
  have hadd3 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : CubicRing R (-2) 0,
      Cyc3.ElemDvd (T ^ 8) (a₁ - b₁) → Cyc3.ElemDvd (T ^ 8) (a₂ - b₂) →
      Cyc3.ElemDvd (T ^ 8) (a₃ - b₃) →
      Cyc3.ElemDvd (T ^ 8) ((a₁ + a₂ + a₃) - (b₁ + b₂ + b₃)) := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h1 h2 h3
    rw [show (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) by ring]
    exact Cyc3.elemDvd_add (Cyc3.elemDvd_add h1 h2) h3
  refine ⟨?_, ?_, ?_⟩
  · change Cyc3.ElemDvd (T ^ 8) (_ - (CubPoly.add (CubPoly.add _ _) _).eval ζ r x₀ x₁)
    dsimp only [eval]
    simp only [CubPoly.eval_add]
    refine hadd3 _ _ _ _ _ _ (hm _ _) ?_ ?_
    · rw [← hsc7, ← hsig]; exact hm _ _
    · rw [← hsc7, ← hsig, ← hsig]; exact hm _ _
  · change Cyc3.ElemDvd (T ^ 8) (_ - (CubPoly.add (CubPoly.add _ _) _).eval ζ r x₀ x₁)
    dsimp only [eval]
    simp only [CubPoly.eval_add]
    refine hadd3 _ _ _ _ _ _ (hm _ _) ?_ ?_
    · rw [← hsig]; exact hm _ _
    · rw [← hsc7, ← hsig, ← hsig]; exact hm _ _
  · change Cyc3.ElemDvd (T ^ 8) (_ - (CubPoly.add (CubPoly.add _ _) _).eval ζ r x₀ x₁)
    dsimp only [eval]
    simp only [CubPoly.eval_add]
    refine hadd3 _ _ _ _ _ _ (hm _ _) ?_ ?_
    · rw [← hsig]; exact hm _ _
    · rw [← hsig, ← hsig]; exact hm _ _

theorem eval_det0 (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    {T : R} (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) (X : CycPoly) :
    T ^ 8 ∣ (Cyc3.det0 (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 (X.eval ζ r x₀ x₁) -
      PolySparse.eval ζ r x₀ x₁ (det0 X)) := by
  have hm := fun x y ↦ CubPoly.eval_mul ζ r x₀ x₁ hζ hr hx₀ hx₁ x y
  have hsig := fun x ↦ CubPoly.eval_sig ζ r x₀ x₁ hζ hr x
  have htriple : ∀ x y z : CubPoly,
      Cyc3.ElemDvd (T ^ 8)
        (x.eval ζ r x₀ x₁ * y.eval ζ r x₀ x₁ * z.eval ζ r x₀ x₁ -
          (CubPoly.mul (CubPoly.mul x y) z).eval ζ r x₀ x₁) := by
    intro x y z
    have h1 := Cyc3.elemDvd_mul_right (hm x y) (z.eval ζ r x₀ x₁)
    have h2 := hm (CubPoly.mul x y) z
    have hdecomp :
        x.eval ζ r x₀ x₁ * y.eval ζ r x₀ x₁ * z.eval ζ r x₀ x₁ -
          (CubPoly.mul (CubPoly.mul x y) z).eval ζ r x₀ x₁ =
        (x.eval ζ r x₀ x₁ * y.eval ζ r x₀ x₁ - (CubPoly.mul x y).eval ζ r x₀ x₁) *
          z.eval ζ r x₀ x₁ +
        ((CubPoly.mul x y).eval ζ r x₀ x₁ * z.eval ζ r x₀ x₁ -
          (CubPoly.mul (CubPoly.mul x y) z).eval ζ r x₀ x₁) := by ring
    rw [hdecomp]
    exact Cyc3.elemDvd_add h1 h2
  have hsc7 : ∀ x : CubPoly,
      (CubPoly.scaleZ 7 x).eval ζ r x₀ x₁ =
        CubicRing.ofBase (7 : R) * x.eval ζ r x₀ x₁ := fun x ↦ by
    simpa using CubPoly.eval_scaleZ ζ r x₀ x₁ 7 x
  have hsc49 : ∀ x : CubPoly,
      (CubPoly.scaleZ 49 x).eval ζ r x₀ x₁ =
        CubicRing.ofBase (7 : R) ^ 2 * x.eval ζ r x₀ x₁ := fun x ↦ by
    rw [CubPoly.eval_scaleZ]
    have h49 : CubicRing.ofBase (c₀ := (-2 : R)) (c₁ := 0) ((49 : ℤ) : R) =
        CubicRing.ofBase (7 : R) ^ 2 := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, pow_two]
      norm_num
    rw [h49]
  let sa := CubPoly.sig X.a; let s2a := CubPoly.sig sa
  let sb := CubPoly.sig X.b; let s2b := CubPoly.sig sb
  let sc := CubPoly.sig X.c; let s2c := CubPoly.sig sc
  have h1 := htriple X.a sa s2a
  have h2 := Cyc3.elemDvd_mul_left (CubicRing.ofBase (7 : R)) (htriple X.b sb s2b)
  have h3 := Cyc3.elemDvd_mul_left (CubicRing.ofBase (7 : R) ^ 2) (htriple X.c sc s2c)
  have h4 := Cyc3.elemDvd_mul_left (CubicRing.ofBase (7 : R))
    (Cyc3.elemDvd_add (Cyc3.elemDvd_add (htriple X.a sb s2c) (htriple X.b sc s2a))
      (htriple X.c sa s2b))
  have hcomb := Cyc3.elemDvd_sub (Cyc3.elemDvd_add (Cyc3.elemDvd_add h1 h2) h3) h4
  have hdet : Cyc3.ElemDvd (T ^ 8)
      (Cyc3.detCubic (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ 7 (X.eval ζ r x₀ x₁) -
        (CubPoly.sub
          (CubPoly.add (CubPoly.add
            (CubPoly.mul (CubPoly.mul X.a sa) s2a)
            (CubPoly.scaleZ 7 (CubPoly.mul (CubPoly.mul X.b sb) s2b)))
            (CubPoly.scaleZ 49 (CubPoly.mul (CubPoly.mul X.c sc) s2c)))
          (CubPoly.scaleZ 7 (CubPoly.add (CubPoly.add
            (CubPoly.mul (CubPoly.mul X.a sb) s2c)
            (CubPoly.mul (CubPoly.mul X.b sc) s2a))
            (CubPoly.mul (CubPoly.mul X.c sa) s2b)))).eval ζ r x₀ x₁) := by
    convert hcomb using 1
    simp only [Cyc3.detCubic, CycPoly.eval, CubPoly.eval_sub, CubPoly.eval_add, hsc7, hsc49,
      sa, s2a, sb, s2b, sc, s2c, hsig]
    ring
  exact hdet.1

theorem eval_unpack (D : ℕ) (U : Fin 27 → PolySparse) (off : ℕ) (hoff : off + 8 < 27)
    (addD : Bool) :
    (unpack D U off hoff addD).eval ζ r x₀ x₁ =
      let v : Fin 27 → R := fun i ↦ PolySparse.eval ζ r x₀ x₁ (U i)
      let o : R := if addD then (D : R) else 0
      ⟨⟨v ⟨off, by omega⟩ + o, v ⟨off + 1, by omega⟩, v ⟨off + 2, by omega⟩⟩,
       ⟨v ⟨off + 3, by omega⟩, v ⟨off + 4, by omega⟩, v ⟨off + 5, by omega⟩⟩,
       ⟨v ⟨off + 6, by omega⟩, v ⟨off + 7, by omega⟩, v ⟨off + 8, by omega⟩⟩⟩ := by
  cases addD <;>
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
    simp [eval, unpack, CubPoly.eval, eval_padd, eval_pconst]

end EvalLemmas

end CycPoly

/-! ### Part 4: Closed-Form Linearization at `v = 0` and Kernel-Decidable Checkers -/

/-- Embedding of the 25 independent equation indices into `Fin 27` (omitting rows `16` and `18`). -/
def indRowIdx (i : Fin 25) : Fin 27 :=
  if h1 : i.1 < 16 then ⟨i.1, by omega⟩
  else if h2 : i.1 = 16 then ⟨17, by omega⟩
  else ⟨i.1 + 2, by omega⟩

/-- Embedding of the 25 dependent variable indices into `Fin 27` (omitting `19` and `21`). -/
def depColIdx (j : Fin 25) : Fin 27 :=
  if h1 : j.1 < 19 then ⟨j.1, by omega⟩
  else if h2 : j.1 = 19 then ⟨20, by omega⟩
  else ⟨j.1 + 2, by omega⟩

/-- Exact closed-form directional derivative of `poly27Eval` at `v = 0` for `p = 7`
(`σ ⟨a₀, a₁, a₂⟩ = ⟨a₀, ζ a₁, ζ² a₂⟩`, `cw₁ = ζ²`, `cw₂ = ζ`, `m₁ = 1, m₂ = 2, n₁ = 1, n₂ = 2`,
`dropIdx = 0`), polymorphic over any commutative ring `R` and scalars `ζ, L, M : R`. -/
def linDeriv7 {R : Type*} [CommRing R] (ζ L M : R) (dv : Fin 27 → R) : Fin 27 → R :=
  let dy := unpackCyc3 (c₀ := (-2 : R)) (c₁ := 0) dv 0 (by omega) false
  let dg := unpackCyc3 (c₀ := (-2 : R)) (c₁ := 0) dv 9 (by omega) false
  let dh := unpackCyc3 (c₀ := (-2 : R)) (c₁ := 0) dv 18 (by omega) false
  let t1 := Cyc3.tau1 (CubicRing.ofBase (ζ ^ 2)) (CubicRing.ofBase ζ)
  let t2 := Cyc3.tau2 (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩
  let dE₁ := Cyc3.sub (t1 (Cyc3.add (Cyc3.add dy dh) dg)) dy
  let dE₂ := Cyc3.sub (t2 (Cyc3.add dy (Cyc3.smul 2 dh)))
    (Cyc3.add (Cyc3.add dy dh) (Cyc3.smul L dg))
  let dE₃ := Cyc3.sub (t1 (t2 (Cyc3.add (Cyc3.add dy dh) (Cyc3.smul 2 dg))))
    (Cyc3.add dy (Cyc3.smul M dh))
  pack27 ⟨0, by omega⟩ dE₁ dE₂ dE₃ (3 * dv ⟨0, by omega⟩) (3 * dv ⟨9, by omega⟩)
    (3 * dv ⟨18, by omega⟩)

/-- Exact closed-form `27 × 27` Jacobian at `v = 0` for `p = 7`. -/
def linJac7 {R : Type*} [CommRing R] (ζ L M : R) : Matrix (Fin 27) (Fin 27) R :=
  fun i j ↦ linDeriv7 ζ L M (fun k ↦ if k = j then 1 else 0) i

/-- Helper: `binPowDual` at `X = Cyc3.one` evaluates to `(Cyc3.one, n • dX)` for diagonal `σ`. -/
theorem binPowDual_one_seven {R : Type*} [CommRing R] (ζ π : R)
    (dX : Cyc3 R (-2) 0) (n : ℕ) :
    Cyc3.binPowDual (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Cyc3.one dX n =
      (Cyc3.one, Cyc3.smul (n : R) dX) := by
  have hmul1L : ∀ Y : Cyc3 R (-2) 0,
      Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Cyc3.one Y = Y := fun Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  have hmul1R : ∀ Y : Cyc3 R (-2) 0,
      Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Y Cyc3.one = Y := fun Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Cyc3.binPowDual_zero_n]
      refine Prod.ext rfl ?_
      refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [Cyc3.smul, Cyc3.zero, CubicRing.ofBase]
    | succ k =>
      have hk_half : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have hih := ih ((k + 1) / 2) hk_half
      rw [Cyc3.binPowDual_succ]
      simp only [hih, hmul1L, hmul1R]
      split_ifs with heven
      · refine Prod.ext rfl ?_
        have h2 : (2 * ((k + 1) / 2) : ℕ) = k + 1 := by omega
        have hcast : ((k + 1 : ℕ) : R) = (((k + 1) / 2 : ℕ) : R) + (((k + 1) / 2 : ℕ) : R) := by
          have := congrArg (Nat.cast (R := R)) h2
          simpa [two_mul] using this.symm
        rw [hcast]
        refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
          simp [Cyc3.add, Cyc3.smul, CubicRing.ofBase] <;> ring
      · refine Prod.ext rfl ?_
        have h2 : (2 * ((k + 1) / 2) + 1 : ℕ) = k + 1 := by omega
        have hcast :
            ((k + 1 : ℕ) : R) = (((k + 1) / 2 : ℕ) : R) + (((k + 1) / 2 : ℕ) : R) + 1 := by
          have := congrArg (Nat.cast (R := R)) h2
          simpa [two_mul] using this.symm
        rw [hcast]
        refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
          simp [Cyc3.add, Cyc3.smul, CubicRing.ofBase] <;> ring

/-- At `v = 0`, `poly27Deriv P 0 dv` equals the closed-form linear expression `linDeriv7`. -/
theorem poly27Deriv_zero_eq_linDeriv7 {R : Type*} [CommRing R] (ζ π : R)
    (L M : ℕ) (dv : Fin 27 → R) (i : Fin 27) :
    let P : Poly27Params R (-2) 0 :=
      { π := π, σw := ⟨0, ζ, 0⟩, σw2 := ⟨0, 0, ζ ^ 2⟩,
        cw₁ := CubicRing.ofBase (ζ ^ 2), cw₂ := CubicRing.ofBase ζ,
        L := L, M := M, m₁ := 1, m₂ := 2, n₁ := 1, n₂ := 2, dropIdx := ⟨0, by omega⟩ }
    poly27Deriv P 0 dv i = linDeriv7 ζ (L : R) (M : R) dv i := by
  intro P
  have hunp0 : ∀ (off : ℕ) (hoff : off + 8 < 27),
      unpackCyc3 (c₀ := (-2 : R)) (c₁ := 0) (0 : Fin 27 → R) off hoff true = Cyc3.one := by
    intro off hoff
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;> simp [unpackCyc3, Cyc3.one]
  have hmul1L : ∀ Y : Cyc3 R (-2) 0,
      Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Cyc3.one Y = Y := fun Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  have hmul1R : ∀ Y : Cyc3 R (-2) 0,
      Cyc3.mul (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Y Cyc3.one = Y := fun Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.mul, Cyc3.one, Cyc3.applySig, CubicRing.ofBase]
  have hsmul1 : ∀ Y : Cyc3 R (-2) 0, Cyc3.smul (1 : R) Y = Y := fun Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [Cyc3.smul, CubicRing.ofBase]
  have hddet1 : ∀ dX : Cyc3 R (-2) 0,
      Cyc3.dDet0 (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Cyc3.one dX = 3 * dX.a.a₀ := by
    intro dX
    have hc : Cyc3.dDetCubic (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ π Cyc3.one dX =
        dX.a + Cyc3.applySig ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ dX.a +
          Cyc3.applySig ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ (Cyc3.applySig ⟨0, ζ, 0⟩ ⟨0, 0, ζ ^ 2⟩ dX.a) := by
      simp only [Cyc3.dDetCubic, Cyc3.one, Cyc3.applySig_zero]
      have h1 : Cyc3.applySig (⟨0, ζ, 0⟩ : CubicRing R (-2) 0) ⟨0, 0, ζ ^ 2⟩ 1 = 1 := by
        refine CubicRing.ext ?_ ?_ ?_ <;> simp [Cyc3.applySig]
      rw [h1, h1]
      ring
    have h0 := congrArg CubicRing.a₀ hc
    simpa [Cyc3.dDet0, Cyc3.applySig] using h0.trans (by simp [Cyc3.applySig]; ring)
  simp only [poly27Deriv, linDeriv7, P, hunp0, binPowDual_one_seven, hmul1L, hmul1R,
    Nat.cast_one, Nat.cast_ofNat, hsmul1, hddet1]
  simp only [unpackCyc3, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- At `v = 0`, `poly27Jac P 0 i j = linJac7 ζ L M i j`. -/
theorem poly27Jac_zero_eq_linJac7 {R : Type*} [CommRing R] (ζ π : R)
    (L M : ℕ) (i j : Fin 27) :
    let P : Poly27Params R (-2) 0 :=
      { π := π, σw := ⟨0, ζ, 0⟩, σw2 := ⟨0, 0, ζ ^ 2⟩,
        cw₁ := CubicRing.ofBase (ζ ^ 2), cw₂ := CubicRing.ofBase ζ,
        L := L, M := M, m₁ := 1, m₂ := 2, n₁ := 1, n₂ := 2, dropIdx := ⟨0, by omega⟩ }
    poly27Jac P 0 i j = linJac7 ζ (L : R) (M : R) i j :=
  poly27Deriv_zero_eq_linDeriv7 ζ π L M _ i

/-- Exact left null-vector identity for `ℓ₀`:
`dE₃.a.a₁ - dE₂.a.a₁ - ((1 + ζ + r) / 2) * dE₁.a.a₁ = (L - L_∞) * dg.a.a₁ - (M - M_∞) * dh.a.a₁`. -/
theorem linDeriv7_null0 {R : Type*} [CommRing R] (ζ r L_inf M_inf half0 L M : R)
    (hL : 2 * L_inf = 1 - 3 * ζ + r) (hM : 2 * M_inf = 1 - 3 * ζ - r)
    (hhalf : 2 * half0 = 1 + ζ + r)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (dv : Fin 27 → R) :
    linDeriv7 ζ L M dv ⟨16, by omega⟩ - linDeriv7 ζ L M dv ⟨8, by omega⟩ -
      half0 * linDeriv7 ζ L M dv ⟨0, by omega⟩ =
    (L - L_inf) * dv ⟨10, by omega⟩ - (M - M_inf) * dv ⟨19, by omega⟩ := by
  apply sub_eq_zero.mp
  apply h2
  have h16 : linDeriv7 ζ L M dv ⟨16, by omega⟩ =
      ζ * (dv ⟨1, by omega⟩ + dv ⟨19, by omega⟩ + 2 * dv ⟨10, by omega⟩) -
        (dv ⟨1, by omega⟩ + M * dv ⟨19, by omega⟩) := by
    simp [linDeriv7, pack27, dropFin9, cyc3ToFin9, Cyc3.sub, Cyc3.add, Cyc3.smul,
      Cyc3.tau1, Cyc3.tau2, Cyc3.applySig, unpackCyc3, CubicRing.ofBase]
    ring
  have h8 : linDeriv7 ζ L M dv ⟨8, by omega⟩ =
      ζ * (dv ⟨1, by omega⟩ + 2 * dv ⟨19, by omega⟩) -
        (dv ⟨1, by omega⟩ + dv ⟨19, by omega⟩ + L * dv ⟨10, by omega⟩) := by
    simp [linDeriv7, pack27, dropFin9, cyc3ToFin9, Cyc3.sub, Cyc3.add, Cyc3.smul,
      Cyc3.tau2, Cyc3.applySig, unpackCyc3, CubicRing.ofBase]
    ring
  have h0 : linDeriv7 ζ L M dv ⟨0, by omega⟩ =
      dv ⟨19, by omega⟩ + dv ⟨10, by omega⟩ := by
    simp [linDeriv7, pack27, dropFin9, cyc3ToFin9, Cyc3.sub, Cyc3.add,
      Cyc3.tau1, unpackCyc3, CubicRing.ofBase]
    ring
  rw [h16, h8, h0]
  linear_combination
    dv ⟨10, by omega⟩ * hL - dv ⟨19, by omega⟩ * hM -
      (dv ⟨19, by omega⟩ + dv ⟨10, by omega⟩) * hhalf

/-- Exact left null-vector identity for `ℓ₁`:
`dE₃.b.a₀ - dE₁.b.a₀ + M_∞ * dE₂.b.a₀ = -M_∞ * (L - L_∞) * dg.b.a₀ - (M - M_∞) * dh.b.a₀`. -/
theorem linDeriv7_null1 {R : Type*} [CommRing R] (ζ r L_inf M_inf L M : R)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hL : 2 * L_inf = 1 - 3 * ζ + r) (hM : 2 * M_inf = 1 - 3 * ζ - r)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (dv : Fin 27 → R) :
    linDeriv7 ζ L M dv ⟨18, by omega⟩ - linDeriv7 ζ L M dv ⟨2, by omega⟩ +
      M_inf * linDeriv7 ζ L M dv ⟨10, by omega⟩ =
    -M_inf * (L - L_inf) * dv ⟨12, by omega⟩ - (M - M_inf) * dv ⟨21, by omega⟩ := by
  have hLM' : 4 * (L_inf * M_inf - ζ ^ 2) = 0 := by
    linear_combination (2 * M_inf) * hL + (1 - 3 * ζ + r) * hM + 5 * hζ - hr
  have hLM_eq : L_inf * M_inf = ζ ^ 2 := by
    apply sub_eq_zero.mp
    apply h2; apply h2
    linear_combination hLM'
  have h18 : linDeriv7 ζ L M dv ⟨18, by omega⟩ =
      ζ ^ 2 * (dv ⟨3, by omega⟩ + dv ⟨21, by omega⟩ + 2 * dv ⟨12, by omega⟩) -
        (dv ⟨3, by omega⟩ + M * dv ⟨21, by omega⟩) := by
    simp [linDeriv7, pack27, dropFin9, cyc3ToFin9, Cyc3.sub, Cyc3.add, Cyc3.smul,
      Cyc3.tau1, Cyc3.tau2, Cyc3.applySig, unpackCyc3, CubicRing.ofBase]
  have h2_eq : linDeriv7 ζ L M dv ⟨2, by omega⟩ =
      ζ ^ 2 * (dv ⟨3, by omega⟩ + dv ⟨21, by omega⟩ + dv ⟨12, by omega⟩) -
        dv ⟨3, by omega⟩ := by
    simp [linDeriv7, pack27, dropFin9, cyc3ToFin9, Cyc3.sub, Cyc3.add,
      Cyc3.tau1, unpackCyc3, CubicRing.ofBase]
  have h10 : linDeriv7 ζ L M dv ⟨10, by omega⟩ =
      dv ⟨21, by omega⟩ - L * dv ⟨12, by omega⟩ := by
    simp [linDeriv7, pack27, dropFin9, cyc3ToFin9, Cyc3.sub, Cyc3.add, Cyc3.smul,
      Cyc3.tau2, Cyc3.applySig, unpackCyc3, CubicRing.ofBase]
    ring
  rw [h18, h2_eq, h10]
  linear_combination -dv ⟨12, by omega⟩ * hLM_eq

/-! ### Part 5: Kernel-Decidable Certificate Checkers (Matching `Order/Uniform/D3/SevenPolyData.lean`) -/

/-- Exact integer denominator `S₇ = 92160 = 2¹¹ · 3² · 5` (`7 ∤ S₇`, a unit in `ℤ_[7]`) clearing
all binomial coefficients `C(L_∞, j)` and `C(M_∞, j)` for `j = 0..7`. -/
def s7Scale : ℤ := 92160

/-- Check that `U` has zero constant terms, `E₁` (rows `0..7`) vanishes modulo `(X₀, X₁)⁸`, and
`det0(y) - 1, det0(g) - 1, det0(h) - 1` (rows `24..26`) vanish modulo `(X₀, X₁)⁸`. -/
def checkPoly27E1Det (D : ℕ) (U : Fin 27 → PolySparse) : Bool :=
  let noC := (List.finRange 27).all fun i ↦ (U i).noConst
  let y := CycPoly.unpack D U 0 (by omega) true
  let g := CycPoly.unpack D U 9 (by omega) true
  let h := CycPoly.unpack D U 18 (by omega) true
  let x := CycPoly.mul y h
  let d : ℤ := D
  let E₁ := CycPoly.sub (CycPoly.t1 (CycPoly.mul x g)) (CycPoly.scaleZ (d ^ 2) y)
  let cD3 := PolySparse.pconst (K4Int.ofInt (d ^ 3))
  let d₁ := PolySparse.psub (CycPoly.det0 y) cD3
  let d₂ := PolySparse.psub (CycPoly.det0 g) cD3
  let d₃ := PolySparse.psub (CycPoly.det0 h) cD3
  noC &&
    E₁.a.a₁.isZero && E₁.a.a₂.isZero &&
    E₁.b.a₀.isZero && E₁.b.a₁.isZero && E₁.b.a₂.isZero &&
    E₁.c.a₀.isZero && E₁.c.a₁.isZero && E₁.c.a₂.isZero &&
    d₁.isZero && d₂.isZero && d₃.isZero

/-- Check that `E₂` (rows `8..15`) vanishes modulo `(X₀, X₁)⁸` at `L = L_∞`. -/
def checkPoly27E2 (D : ℕ) (cLS : ℕ → K4Int) (U : Fin 27 → PolySparse) : Bool :=
  let y := CycPoly.unpack D U 0 (by omega) true
  let h := CycPoly.unpack D U 18 (by omega) true
  let dg := CycPoly.unpack D U 9 (by omega) false
  let x := CycPoly.mul y h
  let h2 := CycPoly.mul h h
  let gL := CycPoly.powSeries D cLS dg
  let d : ℤ := D
  let E₂ := CycPoly.sub
    (CycPoly.scaleZ (s7Scale * d ^ 6) (CycPoly.t2 (CycPoly.mul y h2)))
    (CycPoly.mul x gL)
  E₂.a.a₁.isZero && E₂.a.a₂.isZero &&
    E₂.b.a₀.isZero && E₂.b.a₁.isZero && E₂.b.a₂.isZero &&
    E₂.c.a₀.isZero && E₂.c.a₁.isZero && E₂.c.a₂.isZero

/-- Check `E₃` (rows `16..23`) modulo `(X₀, X₁)⁸` at `M = M_∞`: rows `17, 19..23` vanish and
rows `16, 18` match the exact degree-7 remainders `c1616, c1643, c1834, c1861`. -/
def checkPoly27E3 (D : ℕ) (cMS : ℕ → K4Int) (U : Fin 27 → PolySparse)
    (c1616 c1643 c1834 c1861 : K4Int) : Bool :=
  let y := CycPoly.unpack D U 0 (by omega) true
  let g := CycPoly.unpack D U 9 (by omega) true
  let h := CycPoly.unpack D U 18 (by omega) true
  let dh := CycPoly.unpack D U 18 (by omega) false
  let x := CycPoly.mul y h
  let g2 := CycPoly.mul g g
  let hM := CycPoly.powSeries D cMS dh
  let d : ℤ := D
  let E₃ := CycPoly.sub
    (CycPoly.scaleZ (s7Scale * d ^ 4) (CycPoly.t1 (CycPoly.t2 (CycPoly.mul x g2))))
    (CycPoly.mul y hM)
  let exp16 : PolySparse :=
    [(1, 6, c1616.scaleZ (144 * d ^ 8)), (4, 3, c1643.scaleZ (144 * d ^ 8))]
  let exp18 : PolySparse :=
    [(3, 4, c1834.scaleZ (192 * d ^ 8)), (6, 1, c1861.scaleZ (576 * d ^ 8))]
  (PolySparse.psub E₃.a.a₁ exp16).isZero && E₃.a.a₂.isZero &&
    (PolySparse.psub E₃.b.a₀ exp18).isZero && E₃.b.a₁.isZero && E₃.b.a₂.isZero &&
    E₃.c.a₀.isZero && E₃.c.a₁.isZero && E₃.c.a₂.isZero

/-- Check that `cLS j = 92160 * C(L_∞, j)` and `cMS j = 92160 * C(M_∞, j)` for `j = 0..7` via
the exact integer binomial recurrence with `2 L_∞ = 1 - 3 ζ + r` and `2 M_∞ = 1 - 3 ζ - r`. -/
def checkBinomK4 (cLS cMS : ℕ → K4Int) : Bool :=
  (cLS 0 == K4Int.ofInt s7Scale) && (cMS 0 == K4Int.ofInt s7Scale) &&
  (List.range 7).all fun j ↦
    ((cLS (j + 1)).scaleZ (2 * ((j : ℤ) + 1)) ==
      (K4Int.sub ⟨1, -3, 1, 0⟩ (K4Int.ofInt (2 * (j : ℤ)))).mul (cLS j)) &&
    ((cMS (j + 1)).scaleZ (2 * ((j : ℤ) + 1)) ==
      (K4Int.sub ⟨1, -3, -1, 0⟩ (K4Int.ofInt (2 * (j : ℤ)))).mul (cMS j))

/-- Check that `A_ind * BInd = I₂₅` modulo `7`, where `A_ind` is the `25 × 25` submatrix of
`linJac7 (4 : ZMod 7) 2 1` on `indRowIdx` and `depColIdx`. -/
def checkAIndInv (BInd : Fin 25 → Fin 25 → ℕ) : Bool :=
  let J := linJac7 (4 : ZMod 7) 2 1
  (List.finRange 25).all fun i ↦
    (List.finRange 25).all fun j ↦
      let sm : ZMod 7 := (List.finRange 25).foldl
        (fun acc k ↦ acc + J (indRowIdx i) (depColIdx k) * (BInd k j : ZMod 7)) 0
      sm == (if i == j then 1 else 0)

/-! ### Part 6: Soundness of `checkAIndInv`, `checkBinomK4`, and the `O(7^{8k})` Expansion -/

theorem checkAIndInv_sound {BInd : Fin 25 → Fin 25 → ℕ} (h : checkAIndInv BInd = true)
    (i j : Fin 25) :
    ∑ k : Fin 25, linJac7 (4 : ZMod 7) 2 1 (indRowIdx i) (depColIdx k) * (BInd k j : ZMod 7) =
      if i = j then 1 else 0 := by
  simp only [checkAIndInv, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hij := h i j
  have hfold : ∀ (l : List (Fin 25)) (init : ZMod 7) (f : Fin 25 → ZMod 7),
      l.foldl (fun acc k ↦ acc + f k) init = init + (l.map f).sum := by
    intro l init f
    induction l generalizing init with
    | nil => simp
    | cons hd tl ih => simp [List.foldl, ih, add_assoc]
  rw [hfold, zero_add] at hij
  have hsum : ((List.finRange 25).map fun k ↦
      linJac7 (4 : ZMod 7) 2 1 (indRowIdx i) (depColIdx k) * (BInd k j : ZMod 7)).sum =
      ∑ k : Fin 25, linJac7 (4 : ZMod 7) 2 1 (indRowIdx i) (depColIdx k) * (BInd k j : ZMod 7) := by
    rw [← Fin.sum_univ_def]
  rw [hsum] at hij
  simpa using hij

/-- Soundness of `checkBinomK4`: in any integral domain `R` of characteristic `0`, `j! * C_S(j)`
equals `92160 * ∏_{i < j} (α - i)` for `j = 0..7`. -/
theorem checkBinomK4_sound {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {cLS cMS : ℕ → K4Int} (h : checkBinomK4 cLS cMS = true)
    {ζ r L_inf M_inf : R}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hL : 2 * L_inf = 1 - 3 * ζ + r) (hM : 2 * M_inf = 1 - 3 * ζ - r) :
    (∀ j ≤ 7, (j.factorial : R) * (cLS j).eval ζ r =
      (s7Scale : R) * ∏ i ∈ Finset.range j, (L_inf - (i : R))) ∧
    (∀ j ≤ 7, (j.factorial : R) * (cMS j).eval ζ r =
      (s7Scale : R) * ∏ i ∈ Finset.range j, (M_inf - (i : R))) := by
  simp only [checkBinomK4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hL0, hM0⟩, hstep⟩ := h
  have h2nz : (2 : R) ≠ 0 := by norm_num
  have hprove : ∀ (C_S : ℕ → K4Int) (α : R) (kα : K4Int),
      C_S 0 = K4Int.ofInt s7Scale →
      kα.eval ζ r = 2 * α →
      (∀ j < 7, (C_S (j + 1)).scaleZ (2 * ((j : ℤ) + 1)) =
        (K4Int.sub kα (K4Int.ofInt (2 * (j : ℤ)))).mul (C_S j)) →
      ∀ j ≤ 7, (j.factorial : R) * (C_S j).eval ζ r =
        (s7Scale : R) * ∏ i ∈ Finset.range j, (α - (i : R)) := by
    intro C_S α kα h0 hkα hrec j hj
    induction j with
    | zero => simp [h0]
    | succ m ih =>
      have hm : m < 7 := by omega
      have hrm := congrArg (K4Int.eval ζ r) (hrec m hm)
      rw [K4Int.eval_scaleZ, K4Int.eval_mul ζ r hζ hr, K4Int.eval_sub, hkα, K4Int.eval_ofInt]
        at hrm
      have hcast : ((2 * ((m : ℤ) + 1) : ℤ) : R) = 2 * ((m + 1 : ℕ) : R) := by push_cast; ring
      have hcast2 : ((2 * (m : ℤ) : ℤ) : R) = 2 * (m : R) := by push_cast; ring
      rw [hcast, hcast2] at hrm
      have hstep_eq : ((m + 1 : ℕ) : R) * (C_S (m + 1)).eval ζ r =
          (α - (m : R)) * (C_S m).eval ζ r := by
        apply mul_left_cancel₀ h2nz
        linear_combination hrm
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ]
      calc (((m + 1 : ℕ) : R) * (m.factorial : R)) * (C_S (m + 1)).eval ζ r
          = (m.factorial : R) * (((m + 1 : ℕ) : R) * (C_S (m + 1)).eval ζ r) := by ring
        _ = (α - (m : R)) * ((m.factorial : R) * (C_S m).eval ζ r) := by rw [hstep_eq]; ring
        _ = (α - (m : R)) * ((s7Scale : R) * ∏ i ∈ Finset.range m, (α - (i : R))) := by
              rw [ih (by omega)]
        _ = (s7Scale : R) * ((∏ i ∈ Finset.range m, (α - (i : R))) * (α - (m : R))) := by ring
  refine ⟨hprove cLS L_inf ⟨1, -3, 1, 0⟩ hL0 ?_ (fun j hj ↦ (hstep j hj).1),
    hprove cMS M_inf ⟨1, -3, -1, 0⟩ hM0 ?_ (fun j hj ↦ (hstep j hj).2)⟩
  · rw [hL]; simp [K4Int.eval]; ring
  · rw [hM]; simp [K4Int.eval]; ring

/-- In `ℤ_[7]`, if `7 ^ N ∣ (L - α)` (`N ≥ 1`) and `j! * C_S(j) = 92160 * ∏_{i<j} (α - i)`,
then `92160 * C(L, j) - C_S(j)` matches `0` (`j = 0`), `92160 * (L - α)` (`j = 1`),
`O(7^N)` (`2 ≤ j ≤ 6`), and `O(7^{N-1})` (`j = 7`). -/
theorem binom_diff_padic7 [Fact (Nat.Prime 7)]
    {L : ℕ} {α : ℤ_[7]} {N : ℕ} (hN : 1 ≤ N) (hLα : (7 : ℤ_[7]) ^ N ∣ ((L : ℤ_[7]) - α))
    {cs : ℕ → ℤ_[7]}
    (hcs : ∀ j ≤ 7, (j.factorial : ℤ_[7]) * cs j =
      (s7Scale : ℤ_[7]) * ∏ i ∈ Finset.range j, (α - (i : ℤ_[7]))) :
    ((s7Scale : ℤ_[7]) * (L.choose 0 : ℤ_[7]) - cs 0 = 0) ∧
    ((s7Scale : ℤ_[7]) * (L.choose 1 : ℤ_[7]) - cs 1 = (s7Scale : ℤ_[7]) * ((L : ℤ_[7]) - α)) ∧
    (∀ j, 2 ≤ j → j ≤ 6 → (7 : ℤ_[7]) ^ N ∣ ((s7Scale : ℤ_[7]) * (L.choose j : ℤ_[7]) - cs j)) ∧
    ((7 : ℤ_[7]) ^ (N - 1) ∣ ((s7Scale : ℤ_[7]) * (L.choose 7 : ℤ_[7]) - cs 7)) := by
  have hchoose_prod : ∀ j : ℕ,
      (j.factorial : ℤ_[7]) * (L.choose j : ℤ_[7]) =
        ∏ i ∈ Finset.range j, ((L : ℤ_[7]) - (i : ℤ_[7])) := by
    intro j
    have hnat : j.factorial * L.choose j = L.descFactorial j :=
      (Nat.descFactorial_eq_factorial_mul_choose L j).symm
    have hcast : ((j.factorial * L.choose j : ℕ) : ℤ_[7]) = (L.descFactorial j : ℤ_[7]) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_mul] at hcast
    rw [hcast]
    clear hnat hcast
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul]
      by_cases hmL : m ≤ L
      · rw [← ih, Nat.cast_sub hmL]; ring
      · have hzero_prod : (∏ i ∈ Finset.range m, ((L : ℤ_[7]) - (i : ℤ_[7]))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)
        rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul, hzero_prod, zero_mul]
  have hprod_dvd : ∀ j : ℕ,
      (7 : ℤ_[7]) ^ N ∣
        ((∏ i ∈ Finset.range j, ((L : ℤ_[7]) - (i : ℤ_[7]))) -
          ∏ i ∈ Finset.range j, (α - (i : ℤ_[7]))) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hdecomp :
          (∏ i ∈ Finset.range m, ((L : ℤ_[7]) - (i : ℤ_[7]))) * ((L : ℤ_[7]) - (m : ℤ_[7])) -
            (∏ i ∈ Finset.range m, (α - (i : ℤ_[7]))) * (α - (m : ℤ_[7])) =
          ((∏ i ∈ Finset.range m, ((L : ℤ_[7]) - (i : ℤ_[7]))) -
            ∏ i ∈ Finset.range m, (α - (i : ℤ_[7]))) * ((L : ℤ_[7]) - (m : ℤ_[7])) +
          (∏ i ∈ Finset.range m, (α - (i : ℤ_[7]))) * ((L : ℤ_[7]) - α) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hLα _)
  have hfact_eq : ∀ j ≤ 7,
      (j.factorial : ℤ_[7]) * ((s7Scale : ℤ_[7]) * (L.choose j : ℤ_[7]) - cs j) =
        (s7Scale : ℤ_[7]) * ((∏ i ∈ Finset.range j, ((L : ℤ_[7]) - (i : ℤ_[7]))) -
          ∏ i ∈ Finset.range j, (α - (i : ℤ_[7]))) := by
    intro j hj
    rw [mul_sub, mul_left_comm, hchoose_prod j, hcs j hj, mul_sub]
  have hunit_of_lt7 : ∀ j ≤ 6, IsUnit (j.factorial : ℤ_[7]) := by
    intro j hj
    have hndvd : ¬ (7 ∣ j.factorial) := by
      interval_cases j <;> decide
    by_contra hnu
    have hlt : ‖(j.factorial : ℤ_[7])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (mt PadicInt.isUnit_iff.mpr hnu)
    have h7 : (7 : ℤ_[7]) ∣ (j.factorial : ℤ_[7]) :=
      (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have h0 := (toZModPow_eq_zero_iff_dvd 1 (j.factorial : ℤ_[7])).mpr (by simpa using h7)
    rw [map_natCast, ZMod.natCast_eq_zero_iff, pow_one] at h0
    exact hndvd h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := hfact_eq 0 (by omega)
    simpa using h0
  · have h1 := hfact_eq 1 (by omega)
    simpa using h1
  · intro j _ hj6
    have hdvd : (7 : ℤ_[7]) ^ N ∣
        (j.factorial : ℤ_[7]) * ((s7Scale : ℤ_[7]) * (L.choose j : ℤ_[7]) - cs j) := by
      rw [hfact_eq j (by omega)]
      exact dvd_mul_of_dvd_right (hprod_dvd j) _
    obtain ⟨u, hu⟩ := hunit_of_lt7 j hj6
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨↑u⁻¹ * q, ?_⟩
    have h1 := congrArg (fun x ↦ (↑u⁻¹ : ℤ_[7]) * x) hq
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1
    rw [h1]; ring
  · have hdvd7 : (7 : ℤ_[7]) ^ N ∣
        (Nat.factorial 7 : ℤ_[7]) * ((s7Scale : ℤ_[7]) * (L.choose 7 : ℤ_[7]) - cs 7) := by
      rw [hfact_eq 7 le_rfl]
      exact dvd_mul_of_dvd_right (hprod_dvd 7) _
    have h7fact : (Nat.factorial 7 : ℤ_[7]) = (7 : ℤ_[7]) * (720 : ℤ_[7]) := by
      norm_num [Nat.factorial]
    have h720 : IsUnit (720 : ℤ_[7]) := by
      have h6 := hunit_of_lt7 6 le_rfl
      simpa [Nat.factorial] using h6
    obtain ⟨u, hu⟩ := h720
    obtain ⟨q, hq⟩ := hdvd7
    rw [h7fact] at hq
    have hpow : (7 : ℤ_[7]) ^ N = (7 : ℤ_[7]) * (7 : ℤ_[7]) ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
    rw [hpow, mul_assoc, mul_assoc] at hq
    have h7nz : (7 : ℤ_[7]) ≠ 0 := by norm_num
    have hq' := mul_left_cancel₀ h7nz hq
    refine ⟨↑u⁻¹ * q, ?_⟩
    have h1 := congrArg (fun x ↦ (↑u⁻¹ : ℤ_[7]) * x) hq'
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1
    rw [h1]; ring


end Collision.D3.Proof
end
