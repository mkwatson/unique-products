/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.CubicRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multivariate `p`-Adic Newton Engine and `Cyc3` Algebraic `C²` Calculus

We prove:
1. `exists_root_of_newton_cert`: a general `n`-dimensional `p`-adic Newton lifting theorem for any
   algebraically `C²` map `F : (Fin n → ℤ_[p]) → (Fin n → ℤ_[p])` with Jacobian `J`, given an
   approximate root `x₀` modulo `p ^ s` and right approximate Jacobian inverse `B` satisfying
   `J(x₀) * B ≡ p ^ r * I (mod p ^ (r + 1))` with `2 * r + 1 ≤ s`.
2. Polymorphic `Cyc3` arithmetic, binary exponentiation `binPow`, dual-number derivative
   `binPowDual`, functoriality along ring homomorphisms, and the algebraic `C²` Taylor remainder,
   linearity, and Lipschitz bounds.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-! ### Part 1: General `n`-dimensional `p`-adic Newton's Theorem -/

section MultivariateNewton

variable {p : ℕ} [Fact p.Prime]

/-- **General `n`-dimensional `p`-adic Newton/Hensel Lifting Theorem.**
Let `F : (Fin n → ℤ_[p]) → (Fin n → ℤ_[p])` have Jacobian `J` satisfying the algebraic `C²`
divisibility bounds `hTaylor` and `hLip`. If `x₀ : Fin n → ℤ_[p]` and
`B : Matrix (Fin n) (Fin n) ℤ_[p]` satisfy `F(x₀) ≡ 0 (mod p^s)` and
`J(x₀) * B ≡ p^r * I (mod p^(r+1))` with `2 * r + 1 ≤ s`, then there exists an exact root
`x : Fin n → ℤ_[p]` of `F` with `x ≡ x₀ (mod p^(s - r))`. -/
theorem exists_root_of_newton_cert {n : ℕ}
    (F : (Fin n → ℤ_[p]) → (Fin n → ℤ_[p]))
    (J : (Fin n → ℤ_[p]) → Matrix (Fin n) (Fin n) ℤ_[p])
    (hTaylor : ∀ (x h : Fin n → ℤ_[p]) (d : ℤ_[p]), (∀ i, d ∣ h i) →
      ∀ j, d ^ 2 ∣ (F (x + h) j - F x j - ∑ k, J x j k * h k))
    (hLip : ∀ (x h : Fin n → ℤ_[p]) (d : ℤ_[p]), (∀ i, d ∣ h i) →
      ∀ j k, d ∣ (J (x + h) j k - J x j k))
    (x₀ : Fin n → ℤ_[p]) (B : Matrix (Fin n) (Fin n) ℤ_[p])
    {r s : ℕ} (hrs : 2 * r + 1 ≤ s)
    (hF₀ : ∀ j, (p : ℤ_[p]) ^ s ∣ F x₀ j)
    (hJB : ∀ i j, (p : ℤ_[p]) ^ (r + 1) ∣
      ((∑ k, J x₀ i k * B k j) - if i = j then (p : ℤ_[p]) ^ r else 0)) :
    ∃ x : Fin n → ℤ_[p],
      (∀ j, F x j = 0) ∧ (∀ i, (p : ℤ_[p]) ^ (s - r) ∣ (x i - x₀ i)) := by
  classical
  let State (m : ℕ) :=
    { x : Fin n → ℤ_[p] //
      (∀ j, (p : ℤ_[p]) ^ (s + m) ∣ F x j) ∧ (∀ i, (p : ℤ_[p]) ^ (s - r) ∣ (x i - x₀ i)) }
  have hstep : ∀ (m : ℕ) (st : State m),
      ∃ st' : State (m + 1), ∀ i, (p : ℤ_[p]) ^ (s + m - r) ∣ (st'.1 i - st.1 i) := by
    intro m ⟨x, hFx, hmod⟩
    let v : Fin n → ℤ_[p] := fun j ↦ Classical.choose (hFx j)
    have hv : ∀ j, F x j = (p : ℤ_[p]) ^ (s + m) * v j := fun j ↦
      Classical.choose_spec (hFx j)
    let h : Fin n → ℤ_[p] := fun i ↦ -((p : ℤ_[p]) ^ (s + m - r) * ∑ j, B i j * v j)
    have hh_dvd : ∀ i, (p : ℤ_[p]) ^ (s + m - r) ∣ h i := fun i ↦
      dvd_neg.mpr (dvd_mul_right _ _)
    have hmod_r1 : ∀ i, (p : ℤ_[p]) ^ (r + 1) ∣ (x i - x₀ i) := fun i ↦
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) (hmod i)
    have hJx_sub : ∀ i k, (p : ℤ_[p]) ^ (r + 1) ∣ (J x i k - J x₀ i k) := by
      have hx : x = x₀ + (x - x₀) := (add_sub_cancel x₀ x).symm
      intro i k
      have := hLip x₀ (x - x₀) ((p : ℤ_[p]) ^ (r + 1)) hmod_r1 i k
      rwa [← hx] at this
    have hJBx : ∀ i j, (p : ℤ_[p]) ^ (r + 1) ∣
        ((∑ k, J x i k * B k j) - if i = j then (p : ℤ_[p]) ^ r else 0) := by
      intro i j
      have hdecomp :
          ((∑ k, J x i k * B k j) - if i = j then (p : ℤ_[p]) ^ r else 0) =
          (∑ k, (J x i k - J x₀ i k) * B k j) +
          ((∑ k, J x₀ i k * B k j) - if i = j then (p : ℤ_[p]) ^ r else 0) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hdecomp]
      exact dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hJx_sub i k) _) (hJB i j)
    have hlin : ∀ i, (p : ℤ_[p]) ^ (s + m + 1) ∣ (F x i + ∑ k, J x i k * h k) := by
      intro i
      have hpow_split : (p : ℤ_[p]) ^ (s + m) = (p : ℤ_[p]) ^ (s + m - r) * (p : ℤ_[p]) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hcalc : F x i + ∑ k, J x i k * h k =
          -((p : ℤ_[p]) ^ (s + m - r) *
            ∑ j, ((∑ k, J x i k * B k j) - if i = j then (p : ℤ_[p]) ^ r else 0) * v j) := by
        have h1 : ∑ k, J x i k * h k =
            -((p : ℤ_[p]) ^ (s + m - r) * ∑ j, (∑ k, J x i k * B k j) * v j) := by
          simp only [h, mul_neg, Finset.sum_neg_distrib]
          congr 1
          calc ∑ k, J x i k * ((p : ℤ_[p]) ^ (s + m - r) * ∑ j, B k j * v j)
              = (p : ℤ_[p]) ^ (s + m - r) * ∑ k, ∑ j, J x i k * (B k j * v j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [mul_left_comm, Finset.mul_sum]
            _ = (p : ℤ_[p]) ^ (s + m - r) * ∑ j, ∑ k, J x i k * (B k j * v j) := by
                rw [Finset.sum_comm]
            _ = (p : ℤ_[p]) ^ (s + m - r) * ∑ j, (∑ k, J x i k * B k j) * v j := by
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
        have h2 : F x i = (p : ℤ_[p]) ^ (s + m - r) *
            ∑ j, (if i = j then (p : ℤ_[p]) ^ r else 0) * v j := by
          rw [hv i, hpow_split, mul_assoc]
          congr 1
          simp [Finset.sum_ite_eq]
        rw [h1, h2]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hcalc]
      apply dvd_neg.mpr
      have hpow_add : (p : ℤ_[p]) ^ (s + m + 1) =
          (p : ℤ_[p]) ^ (s + m - r) * (p : ℤ_[p]) ^ (r + 1) := by
        rw [← pow_add]
        congr 1; omega
      rw [hpow_add]
      exact mul_dvd_mul_left _ (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hJBx i j) _)
    have hF_next : ∀ i, (p : ℤ_[p]) ^ (s + (m + 1)) ∣ F (x + h) i := by
      intro i
      have hT := hTaylor x h ((p : ℤ_[p]) ^ (s + m - r)) hh_dvd i
      rw [← pow_mul] at hT
      have hT' : (p : ℤ_[p]) ^ (s + m + 1) ∣ (F (x + h) i - F x i - ∑ k, J x i k * h k) :=
        dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) hT
      have hsum : F (x + h) i =
          (F (x + h) i - F x i - ∑ k, J x i k * h k) + (F x i + ∑ k, J x i k * h k) := by ring
      rw [show s + (m + 1) = s + m + 1 by omega, hsum]
      exact dvd_add hT' (hlin i)
    have hmod_next : ∀ i, (p : ℤ_[p]) ^ (s - r) ∣ ((x + h) i - x₀ i) := by
      intro i
      have : (x + h) i - x₀ i = (x i - x₀ i) + h i := by simp [Pi.add_apply]; ring
      rw [this]
      exact dvd_add (hmod i) (dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) (hh_dvd i))
    refine ⟨⟨x + h, hF_next, hmod_next⟩, fun i ↦ ?_⟩
    simpa [Pi.add_apply] using hh_dvd i
  let states : (m : ℕ) → State m :=
    Nat.rec ⟨x₀, by simpa using hF₀, fun i ↦ by simp⟩
      fun m st ↦ Classical.choose (hstep m st)
  have hcauchy : ∀ (i : Fin n) (m : ℕ),
      (p : ℤ_[p]) ^ m ∣ ((states (m + 1)).1 i - (states m).1 i) := by
    intro i m
    have h := Classical.choose_spec (hstep m (states m)) i
    exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) h
  have hlim : ∀ i : Fin n, ∃ L : ℤ_[p], ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ (L - (states m).1 i) :=
    fun i ↦ padicInt_limit_of_pow_dvd (fun m ↦ (states m).1 i) (hcauchy i)
  let x : Fin n → ℤ_[p] := fun i ↦ Classical.choose (hlim i)
  have hx : ∀ (i : Fin n) (m : ℕ), (p : ℤ_[p]) ^ m ∣ (x i - (states m).1 i) :=
    fun i m ↦ Classical.choose_spec (hlim i) m
  refine ⟨x, ?_, ?_⟩
  · intro j
    apply padicInt_eq_zero_of_forall_pow_dvd
    intro m
    have hdiff : x = (states m).1 + (x - (states m).1) := (add_sub_cancel _ _).symm
    have hT := hTaylor (states m).1 (x - (states m).1) ((p : ℤ_[p]) ^ m) (fun i ↦ hx i m) j
    rw [← hdiff] at hT
    have hT' : (p : ℤ_[p]) ^ m ∣
        (F x j - F (states m).1 j - ∑ k, J (states m).1 j k * (x k - (states m).1 k)) :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hT
    have hlin : (p : ℤ_[p]) ^ m ∣ ∑ k, J (states m).1 j k * (x k - (states m).1 k) :=
      Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hx k m) _
    have hFm : (p : ℤ_[p]) ^ m ∣ F (states m).1 j :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) ((states m).2.1 j)
    have hdecomp : F x j =
        (F x j - F (states m).1 j - ∑ k, J (states m).1 j k * (x k - (states m).1 k)) +
        F (states m).1 j + ∑ k, J (states m).1 j k * (x k - (states m).1 k) := by ring
    rw [hdecomp]
    exact dvd_add (dvd_add hT' hFm) hlin
  · intro i
    have hdecomp : x i - x₀ i = (x i - (states (s - r)).1 i) + ((states (s - r)).1 i - x₀ i) := by
      ring
    rw [hdecomp]
    exact dvd_add (hx i (s - r)) ((states (s - r)).2.2 i)

end MultivariateNewton

/-! ### Part 2: Polymorphic `Cyc3` Algebra, Binary Powers, and Dual-Number Derivative -/

section Cyc3Poly

/-- A triple `(a, b, c)` representing `a + b Π + c Π²` in the cyclic algebra order `𝒪_D` over
`CubicRing R c₀ c₁`. -/
@[ext]
structure Cyc3 (R : Type*) (c₀ c₁ : R) where
  /-- Degree-0 component `a`. -/
  a : CubicRing R c₀ c₁
  /-- Degree-1 component `b`. -/
  b : CubicRing R c₀ c₁
  /-- Degree-2 component `c`. -/
  c : CubicRing R c₀ c₁
  deriving DecidableEq

namespace Cyc3

variable {R S : Type*} [CommRing R] [CommRing S] {c₀ c₁ : R}

/-- Apply a base-linear endomorphism given by `σ(w) = σw` and `σ(w²) = σw2`. -/
def applySig (σw σw2 : CubicRing R c₀ c₁) (x : CubicRing R c₀ c₁) : CubicRing R c₀ c₁ :=
  ⟨x.a₀ + x.a₁ * σw.a₀ + x.a₂ * σw2.a₀,
   x.a₁ * σw.a₁ + x.a₂ * σw2.a₁,
   x.a₁ * σw.a₂ + x.a₂ * σw2.a₂⟩

/-- `applySig` matches `ofBase a₀ + ofBase a₁ * σw + ofBase a₂ * σw2`. -/
theorem applySig_eq (σw σw2 x : CubicRing R c₀ c₁) :
    applySig σw σw2 x =
      CubicRing.ofBase x.a₀ + CubicRing.ofBase x.a₁ * σw + CubicRing.ofBase x.a₂ * σw2 := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [applySig, CubicRing.ofBase]

/-- `applySig` agrees with any base-fixing ring automorphism `σ`. -/
theorem applySig_eq_sigma (σ : CubicRing R c₀ c₁ ≃+* CubicRing R c₀ c₁)
    (hbase : ∀ r : R, σ (CubicRing.ofBase r) = CubicRing.ofBase r) (x : CubicRing R c₀ c₁) :
    applySig (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) x = σ x := by
  rw [applySig_eq]
  conv_rhs => rw [cubicRing_decomp x]
  simp only [map_add, map_mul, hbase]

/-- Zero element of `Cyc3`. -/
def zero : Cyc3 R c₀ c₁ := ⟨0, 0, 0⟩

/-- Identity element `1` of `Cyc3`. -/
def one : Cyc3 R c₀ c₁ := ⟨1, 0, 0⟩

/-- Addition on `Cyc3`. -/
def add (X Y : Cyc3 R c₀ c₁) : Cyc3 R c₀ c₁ := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c⟩

/-- Subtraction on `Cyc3`. -/
def sub (X Y : Cyc3 R c₀ c₁) : Cyc3 R c₀ c₁ := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c⟩

/-- Scalar multiplication by `r : R` on `Cyc3`. -/
def smul (r : R) (X : Cyc3 R c₀ c₁) : Cyc3 R c₀ c₁ :=
  ⟨CubicRing.ofBase r * X.a, CubicRing.ofBase r * X.b, CubicRing.ofBase r * X.c⟩

theorem sub_self (X : Cyc3 R c₀ c₁) : sub X X = zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [sub, zero]

/-- Cyclic algebra multiplication on `Cyc3` with Frobenius images `σw, σw2` and uniformizer `π`. -/
def mul (σw σw2 : CubicRing R c₀ c₁) (π : R) (X Y : Cyc3 R c₀ c₁) : Cyc3 R c₀ c₁ :=
  let sa := applySig σw σw2 Y.a
  let sb := applySig σw σw2 Y.b
  let sc := applySig σw σw2 Y.c
  let s2a := applySig σw σw2 sa
  let s2b := applySig σw σw2 sb
  let s2c := applySig σw σw2 sc
  let pE := CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π
  ⟨X.a * Y.a + pE * X.b * sc + pE * X.c * s2b,
   X.a * Y.b + X.b * sa + pE * X.c * s2c,
   X.a * Y.c + X.b * sb + X.c * s2a⟩

/-- Frobenius twist `τ₂` on `Cyc3`. -/
def tau2 (σw σw2 : CubicRing R c₀ c₁) (X : Cyc3 R c₀ c₁) : Cyc3 R c₀ c₁ :=
  ⟨applySig σw σw2 X.a, applySig σw σw2 X.b, applySig σw σw2 X.c⟩

/-- Diagonal conjugation twist `τ₁` on `Cyc3` with multipliers `cw₁, cw₂`. -/
def tau1 (cw₁ cw₂ : CubicRing R c₀ c₁) (X : Cyc3 R c₀ c₁) : Cyc3 R c₀ c₁ :=
  ⟨X.a, cw₁ * X.b, cw₂ * X.c⟩

/-- Reduced norm element in `CubicRing` on `Cyc3`. -/
def detCubic (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) : CubicRing R c₀ c₁ :=
  let sa := applySig σw σw2 X.a; let s2a := applySig σw σw2 sa
  let sb := applySig σw σw2 X.b; let s2b := applySig σw σw2 sb
  let sc := applySig σw σw2 X.c; let s2c := applySig σw σw2 sc
  let pE := CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π
  X.a * sa * s2a + pE * (X.b * sb * s2b) + pE ^ 2 * (X.c * sc * s2c) -
    pE * (X.a * sb * s2c + X.b * sc * s2a + X.c * sa * s2b)

/-- Directional derivative of `detCubic` in `CubicRing`. -/
def dDetCubic (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) : CubicRing R c₀ c₁ :=
  let sa := applySig σw σw2 X.a; let s2a := applySig σw σw2 sa
  let sb := applySig σw σw2 X.b; let s2b := applySig σw σw2 sb
  let sc := applySig σw σw2 X.c; let s2c := applySig σw σw2 sc
  let dsa := applySig σw σw2 dX.a; let ds2a := applySig σw σw2 dsa
  let dsb := applySig σw σw2 dX.b; let ds2b := applySig σw σw2 dsb
  let dsc := applySig σw σw2 dX.c; let ds2c := applySig σw σw2 dsc
  let pE := CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π
  let dNorm := fun u su s2u du dsu ds2u : CubicRing R c₀ c₁ ↦
    du * su * s2u + u * dsu * s2u + u * su * ds2u
  let dTri := fun u v w du dv dw : CubicRing R c₀ c₁ ↦
    du * v * w + u * dv * w + u * v * dw
  dNorm X.a sa s2a dX.a dsa ds2a + pE * dNorm X.b sb s2b dX.b dsb ds2b +
    pE ^ 2 * dNorm X.c sc s2c dX.c dsc ds2c -
    pE * (dTri X.a sb s2c dX.a dsb ds2c + dTri X.b sc s2a dX.b dsc ds2a +
      dTri X.c sa s2b dX.c dsa ds2b)

/-- Reduced norm scalar (`a₀`-component of `detCubic`) on `Cyc3`. -/
def det0 (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) : R :=
  (detCubic σw σw2 π X).a₀

/-- Directional derivative of `det0` at `X` in direction `dX`. -/
def dDet0 (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) : R :=
  (dDetCubic σw σw2 π X dX).a₀

/-- Binary exponentiation on `Cyc3`. -/
def binPow (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) : ℕ → Cyc3 R c₀ c₁
  | 0 => one
  | n + 1 =>
    let m := n + 1
    let half := binPow σw σw2 π X (m / 2)
    let sq := mul σw σw2 π half half
    if m % 2 = 0 then sq else mul σw σw2 π sq X

/-- Dual-number binary exponentiation returning `(X^n, d(X^n))`. -/
def binPowDual (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) :
    ℕ → Cyc3 R c₀ c₁ × Cyc3 R c₀ c₁
  | 0 => (one, zero)
  | n + 1 =>
    let m := n + 1
    let p := binPowDual σw σw2 π X dX (m / 2)
    let sqv := mul σw σw2 π p.1 p.1
    let sqd := add (mul σw σw2 π p.2 p.1) (mul σw σw2 π p.1 p.2)
    if m % 2 = 0 then (sqv, sqd)
    else (mul σw σw2 π sqv X, add (mul σw σw2 π sqd X) (mul σw σw2 π sqv dX))

@[simp]
theorem binPow_zero (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) :
    binPow σw σw2 π X 0 = one := by
  rw [binPow]

@[simp]
theorem binPowDual_zero_n (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) :
    binPowDual σw σw2 π X dX 0 = (one, zero) := by
  rw [binPowDual]

theorem binPow_succ (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) (k : ℕ) :
    binPow σw σw2 π X (k + 1) =
      let half := binPow σw σw2 π X ((k + 1) / 2)
      let sq := mul σw σw2 π half half
      if (k + 1) % 2 = 0 then sq else mul σw σw2 π sq X := by
  rw [binPow]

theorem binPowDual_succ (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) (k : ℕ) :
    binPowDual σw σw2 π X dX (k + 1) =
      let p := binPowDual σw σw2 π X dX ((k + 1) / 2)
      let sqv := mul σw σw2 π p.1 p.1
      let sqd := add (mul σw σw2 π p.2 p.1) (mul σw σw2 π p.1 p.2)
      if (k + 1) % 2 = 0 then (sqv, sqd)
      else (mul σw σw2 π sqv X, add (mul σw σw2 π sqd X) (mul σw σw2 π sqv dX)) := by
  rw [binPowDual]

theorem binPowDual_fst (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) (n : ℕ) :
    (binPowDual σw σw2 π X dX n).1 = binPow σw σw2 π X n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [binPowDual_succ, binPow_succ]
      dsimp only
      rw [ih ((k + 1) / 2) hlt]
      split_ifs <;> rfl

/-- Functoriality of `Cyc3` along a ring homomorphism `f : R →+* S`. -/
def map (f : R →+* S) (X : Cyc3 R c₀ c₁) : Cyc3 S (f c₀) (f c₁) :=
  ⟨CubicRing.map f X.a, CubicRing.map f X.b, CubicRing.map f X.c⟩

theorem map_applySig (f : R →+* S) (σw σw2 x : CubicRing R c₀ c₁) :
    CubicRing.map f (applySig σw σw2 x) =
      applySig (CubicRing.map f σw) (CubicRing.map f σw2) (CubicRing.map f x) := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [applySig, CubicRing.map, map_add, map_mul]

theorem map_mul (f : R →+* S) (σw σw2 : CubicRing R c₀ c₁) (π : R) (X Y : Cyc3 R c₀ c₁) :
    map f (mul σw σw2 π X Y) =
      mul (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) (map f Y) := by
  have hof : CubicRing.map f (CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π) =
      CubicRing.ofBase (f π) := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.map, CubicRing.ofBase]
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [map, mul, map_add, map_applySig, hof]

theorem map_add (f : R →+* S) (X Y : Cyc3 R c₀ c₁) :
    map f (add X Y) = add (map f X) (map f Y) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [map, add]

theorem map_sub (f : R →+* S) (X Y : Cyc3 R c₀ c₁) :
    map f (sub X Y) = sub (map f X) (map f Y) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [map, sub]

theorem map_tau2 (f : R →+* S) (σw σw2 : CubicRing R c₀ c₁) (X : Cyc3 R c₀ c₁) :
    map f (tau2 σw σw2 X) = tau2 (CubicRing.map f σw) (CubicRing.map f σw2) (map f X) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [map, tau2, map_applySig]

theorem map_tau1 (f : R →+* S) (cw₁ cw₂ : CubicRing R c₀ c₁) (X : Cyc3 R c₀ c₁) :
    map f (tau1 cw₁ cw₂ X) = tau1 (CubicRing.map f cw₁) (CubicRing.map f cw₂) (map f X) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [map, tau1]

theorem map_det0 (f : R →+* S) (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) :
    f (det0 σw σw2 π X) = det0 (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) := by
  have hof : CubicRing.map f (CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π) =
      CubicRing.ofBase (f π) := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.map, CubicRing.ofBase]
  have hcub : CubicRing.map f (detCubic σw σw2 π X) =
      detCubic (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) := by
    simp [detCubic, map, map_applySig, hof]
  exact congrArg CubicRing.a₀ hcub

theorem map_dDet0 (f : R →+* S) (σw σw2 : CubicRing R c₀ c₁) (π : R) (X dX : Cyc3 R c₀ c₁) :
    f (dDet0 σw σw2 π X dX) =
      dDet0 (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) (map f dX) := by
  have hof : CubicRing.map f (CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π) =
      CubicRing.ofBase (f π) := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.map, CubicRing.ofBase]
  have hcub : CubicRing.map f (dDetCubic σw σw2 π X dX) =
      dDetCubic (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) (map f dX) := by
    simp [dDetCubic, map, map_applySig, hof]
  exact congrArg CubicRing.a₀ hcub

theorem map_binPow (f : R →+* S) (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) (n : ℕ) :
    map f (binPow σw σw2 π X n) =
      binPow (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [binPow_zero, binPow_zero]
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [one, map]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [binPow_succ, binPow_succ]
      split_ifs <;> simp only [map_mul, ih ((k + 1) / 2) hlt]

theorem map_binPowDual (f : R →+* S) (σw σw2 : CubicRing R c₀ c₁) (π : R)
    (X dX : Cyc3 R c₀ c₁) (n : ℕ) :
    (map f (binPowDual σw σw2 π X dX n).1, map f (binPowDual σw σw2 π X dX n).2) =
      binPowDual (CubicRing.map f σw) (CubicRing.map f σw2) (f π) (map f X) (map f dX) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [binPowDual_zero_n, binPowDual_zero_n]
      ext <;> simp [one, zero, map]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      have ih1 : map f (binPowDual σw σw2 π X dX ((k + 1) / 2)).1 =
          (binPowDual (CubicRing.map f σw) (CubicRing.map f σw2) (f π)
            (map f X) (map f dX) ((k + 1) / 2)).1 := congrArg Prod.fst ih'
      have ih2 : map f (binPowDual σw σw2 π X dX ((k + 1) / 2)).2 =
          (binPowDual (CubicRing.map f σw) (CubicRing.map f σw2) (f π)
            (map f X) (map f dX) ((k + 1) / 2)).2 := congrArg Prod.snd ih'
      rw [binPowDual_succ, binPowDual_succ]
      split_ifs <;> simp only [map_mul, map_add, ih1, ih2]

/-- Bridge between `Cyc3.binPow` and matrix powers of `cycMat`. -/
theorem cycMat_binPow (σ : CubicRing R c₀ c₁ ≃+* CubicRing R c₀ c₁)
    (hbase : ∀ r : R, σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (π : R) (X : Cyc3 R c₀ c₁) (n : ℕ) :
    let P := binPow (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) π X n
    cycMat σ (CubicRing.ofBase π) P.a P.b P.c =
      (cycMat σ (CubicRing.ofBase π) X.a X.b X.c) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [binPow_zero, one, pow_zero]
      exact cycMat_one σ (CubicRing.ofBase π)
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      have hmul_bridge : ∀ U V : Cyc3 R c₀ c₁,
          let W := mul (σ CubicRing.gen) (σ (CubicRing.gen ^ 2)) π U V
          cycMat σ (CubicRing.ofBase π) W.a W.b W.c =
            cycMat σ (CubicRing.ofBase π) U.a U.b U.c *
            cycMat σ (CubicRing.ofBase π) V.a V.b V.c := by
        intro U V
        dsimp only [mul]
        simp only [applySig_eq_sigma σ hbase]
        exact (cycMat_mul σ (CubicRing.ofBase π) (hbase π) hσ3 U.a U.b U.c V.a V.b V.c).symm
      dsimp only
      rw [binPow_succ]
      split_ifs with heven
      · rw [hmul_bridge, ih', ← pow_add]
        congr 1; omega
      · rw [hmul_bridge, hmul_bridge, ih', ← pow_add, ← pow_succ]
        congr 1; omega

/-! ### Part 3: Divisibility, Algebraic `C²` Triples, Linearity, and Lipschitz for `Cyc3` -/

/-- Elementwise divisibility by `d : R` on `CubicRing R c₀ c₁`. -/
def ElemDvd (d : R) (x : CubicRing R c₀ c₁) : Prop :=
  d ∣ x.a₀ ∧ d ∣ x.a₁ ∧ d ∣ x.a₂

/-- Elementwise divisibility by `d : R` on `Cyc3 R c₀ c₁`. -/
def Dvd (d : R) (X : Cyc3 R c₀ c₁) : Prop :=
  ElemDvd d X.a ∧ ElemDvd d X.b ∧ ElemDvd d X.c

theorem elemDvd_zero (d : R) : ElemDvd d (0 : CubicRing R c₀ c₁) :=
  ⟨dvd_zero _, dvd_zero _, dvd_zero _⟩

theorem elemDvd_add {d : R} {x y : CubicRing R c₀ c₁}
    (hx : ElemDvd d x) (hy : ElemDvd d y) : ElemDvd d (x + y) :=
  ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2 hy.2.2⟩

theorem elemDvd_sub {d : R} {x y : CubicRing R c₀ c₁}
    (hx : ElemDvd d x) (hy : ElemDvd d y) : ElemDvd d (x - y) :=
  ⟨dvd_sub hx.1 hy.1, dvd_sub hx.2.1 hy.2.1, dvd_sub hx.2.2 hy.2.2⟩

theorem elemDvd_mul_left {d : R} (x : CubicRing R c₀ c₁) {y : CubicRing R c₀ c₁}
    (hy : ElemDvd d y) : ElemDvd d (x * y) := by
  refine ⟨?_, ?_, ?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hy.1 _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hy.2.2 _)
        (dvd_mul_of_dvd_right hy.2.1 _)) _)
  · exact dvd_sub
      (dvd_sub (dvd_add (dvd_mul_of_dvd_right hy.2.1 _) (dvd_mul_of_dvd_right hy.1 _))
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hy.2.2 _)
          (dvd_mul_of_dvd_right hy.2.1 _)) _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hy.2.2 _) _)
  · exact dvd_sub
      (dvd_add (dvd_add (dvd_mul_of_dvd_right hy.2.2 _) (dvd_mul_of_dvd_right hy.2.1 _))
        (dvd_mul_of_dvd_right hy.1 _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hy.2.2 _) _)

theorem elemDvd_mul_right {d : R} {x : CubicRing R c₀ c₁} (hx : ElemDvd d x)
    (y : CubicRing R c₀ c₁) : ElemDvd d (x * y) := by
  rw [mul_comm]; exact elemDvd_mul_left y hx

theorem elemDvd_mul {d₁ d₂ : R} {x y : CubicRing R c₀ c₁}
    (hx : ElemDvd d₁ x) (hy : ElemDvd d₂ y) : ElemDvd (d₁ * d₂) (x * y) := by
  obtain ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := hx
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ := hy
  let u : CubicRing R c₀ c₁ := ⟨u₀, u₁, u₂⟩
  let v : CubicRing R c₀ c₁ := ⟨v₀, v₁, v₂⟩
  have hx' : x = CubicRing.ofBase d₁ * u := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, u, hu₀, hu₁, hu₂]
  have hy' : y = CubicRing.ofBase d₂ * v := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, v, hv₀, hv₁, hv₂]
  have hxy : x * y = CubicRing.ofBase (d₁ * d₂) * (u * v) := by
    have hof : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (d₁ * d₂) =
        CubicRing.ofBase d₁ * CubicRing.ofBase d₂ := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    rw [hx', hy', hof]; ring
  rw [hxy]
  exact ⟨⟨(u * v).a₀, by simp [CubicRing.ofBase]⟩,
    ⟨(u * v).a₁, by simp [CubicRing.ofBase]⟩,
    ⟨(u * v).a₂, by simp [CubicRing.ofBase]⟩⟩

theorem elemDvd_applySig (σw σw2 : CubicRing R c₀ c₁) {d : R} {x : CubicRing R c₀ c₁}
    (hx : ElemDvd d x) : ElemDvd d (applySig σw σw2 x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact dvd_add (dvd_add hx.1 (dvd_mul_of_dvd_left hx.2.1 _)) (dvd_mul_of_dvd_left hx.2.2 _)
  · exact dvd_add (dvd_mul_of_dvd_left hx.2.1 _) (dvd_mul_of_dvd_left hx.2.2 _)
  · exact dvd_add (dvd_mul_of_dvd_left hx.2.1 _) (dvd_mul_of_dvd_left hx.2.2 _)

theorem applySig_add (σw σw2 x y : CubicRing R c₀ c₁) :
    applySig σw σw2 (x + y) = applySig σw σw2 x + applySig σw σw2 y := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [applySig] <;> ring

theorem applySig_sub (σw σw2 x y : CubicRing R c₀ c₁) :
    applySig σw σw2 (x - y) = applySig σw σw2 x - applySig σw σw2 y := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [applySig] <;> ring

theorem applySig_zero (σw σw2 : CubicRing R c₀ c₁) :
    applySig σw σw2 0 = 0 := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [applySig]

theorem applySig_smul (σw σw2 : CubicRing R c₀ c₁) (r : R) (x : CubicRing R c₀ c₁) :
    applySig σw σw2 (CubicRing.ofBase r * x) = CubicRing.ofBase r * applySig σw σw2 x := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [applySig, CubicRing.ofBase] <;> ring

theorem cyc3_mul_add_left (σw σw2 : CubicRing R c₀ c₁) (π : R) (X Y Z : Cyc3 R c₀ c₁) :
    mul σw σw2 π (add X Y) Z = add (mul σw σw2 π X Z) (mul σw σw2 π Y Z) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, add] <;> ring

theorem cyc3_mul_add_right (σw σw2 : CubicRing R c₀ c₁) (π : R) (X Y Z : Cyc3 R c₀ c₁) :
    mul σw σw2 π X (add Y Z) = add (mul σw σw2 π X Y) (mul σw σw2 π X Z) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, add, applySig_add] <;> ring

theorem cyc3_mul_sub_left (σw σw2 : CubicRing R c₀ c₁) (π : R) (X Y Z : Cyc3 R c₀ c₁) :
    mul σw σw2 π (sub X Y) Z = sub (mul σw σw2 π X Z) (mul σw σw2 π Y Z) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, sub] <;> ring

theorem cyc3_mul_sub_right (σw σw2 : CubicRing R c₀ c₁) (π : R) (X Y Z : Cyc3 R c₀ c₁) :
    mul σw σw2 π X (sub Y Z) = sub (mul σw σw2 π X Y) (mul σw σw2 π X Z) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, sub, applySig_sub] <;> ring

theorem cyc3_mul_zero_left (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) :
    mul σw σw2 π zero X = zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, zero]

theorem cyc3_mul_zero_right (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) :
    mul σw σw2 π X zero = zero := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, zero, applySig_zero]

theorem cyc3_mul_smul_left (σw σw2 : CubicRing R c₀ c₁) (π r : R) (X Y : Cyc3 R c₀ c₁) :
    mul σw σw2 π (smul r X) Y = smul r (mul σw σw2 π X Y) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, smul] <;> ring

theorem cyc3_mul_smul_right (σw σw2 : CubicRing R c₀ c₁) (π r : R) (X Y : Cyc3 R c₀ c₁) :
    mul σw σw2 π X (smul r Y) = smul r (mul σw σw2 π X Y) := by
  refine Cyc3.ext ?_ ?_ ?_ <;> simp [mul, smul, applySig_smul] <;> ring

theorem dvd_zero (d : R) : Dvd d (zero : Cyc3 R c₀ c₁) :=
  ⟨elemDvd_zero d, elemDvd_zero d, elemDvd_zero d⟩

theorem dvd_add {d : R} {X Y : Cyc3 R c₀ c₁} (hX : Dvd d X) (hY : Dvd d Y) :
    Dvd d (add X Y) :=
  ⟨elemDvd_add hX.1 hY.1, elemDvd_add hX.2.1 hY.2.1, elemDvd_add hX.2.2 hY.2.2⟩

theorem dvd_sub {d : R} {X Y : Cyc3 R c₀ c₁} (hX : Dvd d X) (hY : Dvd d Y) :
    Dvd d (sub X Y) :=
  ⟨elemDvd_sub hX.1 hY.1, elemDvd_sub hX.2.1 hY.2.1, elemDvd_sub hX.2.2 hY.2.2⟩

theorem dvd_tau2 (σw σw2 : CubicRing R c₀ c₁) {d : R} {X : Cyc3 R c₀ c₁} (hX : Dvd d X) :
    Dvd d (tau2 σw σw2 X) :=
  ⟨elemDvd_applySig σw σw2 hX.1, elemDvd_applySig σw σw2 hX.2.1, elemDvd_applySig σw σw2 hX.2.2⟩

theorem dvd_tau1 (cw₁ cw₂ : CubicRing R c₀ c₁) {d : R} {X : Cyc3 R c₀ c₁} (hX : Dvd d X) :
    Dvd d (tau1 cw₁ cw₂ X) :=
  ⟨hX.1, elemDvd_mul_left cw₁ hX.2.1, elemDvd_mul_left cw₂ hX.2.2⟩

theorem dvd_mul_left (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁)
    {d : R} {Y : Cyc3 R c₀ c₁} (hY : Dvd d Y) : Dvd d (mul σw σw2 π X Y) := by
  have hsa := elemDvd_applySig σw σw2 hY.1
  have hsb := elemDvd_applySig σw σw2 hY.2.1
  have hsc := elemDvd_applySig σw σw2 hY.2.2
  have hs2a := elemDvd_applySig σw σw2 hsa
  have hs2b := elemDvd_applySig σw σw2 hsb
  have hs2c := elemDvd_applySig σw σw2 hsc
  refine ⟨?_, ?_, ?_⟩
  · exact elemDvd_add (elemDvd_add (elemDvd_mul_left _ hY.1) (elemDvd_mul_left _ hsc))
      (elemDvd_mul_left _ hs2b)
  · exact elemDvd_add (elemDvd_add (elemDvd_mul_left _ hY.2.1) (elemDvd_mul_left _ hsa))
      (elemDvd_mul_left _ hs2c)
  · exact elemDvd_add (elemDvd_add (elemDvd_mul_left _ hY.2.2) (elemDvd_mul_left _ hsb))
      (elemDvd_mul_left _ hs2a)

theorem dvd_mul_right (σw σw2 : CubicRing R c₀ c₁) (π : R)
    {d : R} {X : Cyc3 R c₀ c₁} (hX : Dvd d X) (Y : Cyc3 R c₀ c₁) :
    Dvd d (mul σw σw2 π X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · exact elemDvd_add
      (elemDvd_add (elemDvd_mul_right hX.1 _) (elemDvd_mul_right (elemDvd_mul_left _ hX.2.1) _))
      (elemDvd_mul_right (elemDvd_mul_left _ hX.2.2) _)
  · exact elemDvd_add
      (elemDvd_add (elemDvd_mul_right hX.1 _) (elemDvd_mul_right hX.2.1 _))
      (elemDvd_mul_right (elemDvd_mul_left _ hX.2.2) _)
  · exact elemDvd_add
      (elemDvd_add (elemDvd_mul_right hX.1 _) (elemDvd_mul_right hX.2.1 _))
      (elemDvd_mul_right hX.2.2 _)

theorem dvd_mul (σw σw2 : CubicRing R c₀ c₁) (π : R)
    {d₁ d₂ : R} {X Y : Cyc3 R c₀ c₁} (hX : Dvd d₁ X) (hY : Dvd d₂ Y) :
    Dvd (d₁ * d₂) (mul σw σw2 π X Y) := by
  have hsa := elemDvd_applySig σw σw2 hY.1
  have hsb := elemDvd_applySig σw σw2 hY.2.1
  have hsc := elemDvd_applySig σw σw2 hY.2.2
  have hs2a := elemDvd_applySig σw σw2 hsa
  have hs2b := elemDvd_applySig σw σw2 hsb
  have hs2c := elemDvd_applySig σw σw2 hsc
  refine ⟨?_, ?_, ?_⟩
  · exact elemDvd_add
      (elemDvd_add (elemDvd_mul hX.1 hY.1) (elemDvd_mul (elemDvd_mul_left _ hX.2.1) hsc))
      (elemDvd_mul (elemDvd_mul_left _ hX.2.2) hs2b)
  · exact elemDvd_add
      (elemDvd_add (elemDvd_mul hX.1 hY.2.1) (elemDvd_mul hX.2.1 hsa))
      (elemDvd_mul (elemDvd_mul_left _ hX.2.2) hs2c)
  · exact elemDvd_add
      (elemDvd_add (elemDvd_mul hX.1 hY.2.2) (elemDvd_mul hX.2.1 hsb))
      (elemDvd_mul hX.2.2 hs2a)

/-- Algebraic `C²` predicate: `X' - X` is divisible by `d`, and `X' - X - dX` is divisible by
`d²`. -/
def C2 (d : R) (X X' dX : Cyc3 R c₀ c₁) : Prop :=
  Dvd d (sub X' X) ∧ Dvd (d ^ 2) (sub (sub X' X) dX)

theorem c2_add {d : R} {A A' dA B B' dB : Cyc3 R c₀ c₁}
    (hA : C2 d A A' dA) (hB : C2 d B B' dB) :
    C2 d (add A B) (add A' B') (add dA dB) := by
  have h1 : sub (add A' B') (add A B) = add (sub A' A) (sub B' B) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, sub] <;> ring
  have h2 : sub (sub (add A' B') (add A B)) (add dA dB) =
      add (sub (sub A' A) dA) (sub (sub B' B) dB) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, sub] <;> ring
  exact ⟨by rw [h1]; exact dvd_add hA.1 hB.1, by rw [h2]; exact dvd_add hA.2 hB.2⟩

theorem c2_sub {d : R} {A A' dA B B' dB : Cyc3 R c₀ c₁}
    (hA : C2 d A A' dA) (hB : C2 d B B' dB) :
    C2 d (sub A B) (sub A' B') (sub dA dB) := by
  have h1 : sub (sub A' B') (sub A B) = sub (sub A' A) (sub B' B) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [sub] <;> ring
  have h2 : sub (sub (sub A' B') (sub A B)) (sub dA dB) =
      sub (sub (sub A' A) dA) (sub (sub B' B) dB) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [sub] <;> ring
  exact ⟨by rw [h1]; exact dvd_sub hA.1 hB.1, by rw [h2]; exact dvd_sub hA.2 hB.2⟩

theorem c2_tau2 (σw σw2 : CubicRing R c₀ c₁) {d : R} {A A' dA : Cyc3 R c₀ c₁}
    (hA : C2 d A A' dA) :
    C2 d (tau2 σw σw2 A) (tau2 σw σw2 A') (tau2 σw σw2 dA) := by
  have h1 : sub (tau2 σw σw2 A') (tau2 σw σw2 A) = tau2 σw σw2 (sub A' A) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [tau2, sub, applySig_sub]
  have h2 : sub (sub (tau2 σw σw2 A') (tau2 σw σw2 A)) (tau2 σw σw2 dA) =
      tau2 σw σw2 (sub (sub A' A) dA) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [tau2, sub, applySig_sub]
  exact ⟨by rw [h1]; exact dvd_tau2 σw σw2 hA.1, by rw [h2]; exact dvd_tau2 σw σw2 hA.2⟩

theorem c2_tau1 (cw₁ cw₂ : CubicRing R c₀ c₁) {d : R} {A A' dA : Cyc3 R c₀ c₁}
    (hA : C2 d A A' dA) :
    C2 d (tau1 cw₁ cw₂ A) (tau1 cw₁ cw₂ A') (tau1 cw₁ cw₂ dA) := by
  have h1 : sub (tau1 cw₁ cw₂ A') (tau1 cw₁ cw₂ A) = tau1 cw₁ cw₂ (sub A' A) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [tau1, sub, mul_sub]
  have h2 : sub (sub (tau1 cw₁ cw₂ A') (tau1 cw₁ cw₂ A)) (tau1 cw₁ cw₂ dA) =
      tau1 cw₁ cw₂ (sub (sub A' A) dA) := by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [tau1, sub, mul_sub]
  exact ⟨by rw [h1]; exact dvd_tau1 cw₁ cw₂ hA.1, by rw [h2]; exact dvd_tau1 cw₁ cw₂ hA.2⟩

theorem c2_mul (σw σw2 : CubicRing R c₀ c₁) (π : R)
    {d : R} {A A' dA B B' dB : Cyc3 R c₀ c₁}
    (hA : C2 d A A' dA) (hB : C2 d B B' dB) :
    C2 d (mul σw σw2 π A B) (mul σw σw2 π A' B')
      (add (mul σw σw2 π dA B) (mul σw σw2 π A dB)) := by
  let ΔA := sub A' A
  let ΔB := sub B' B
  have hA' : A' = add A ΔA := by refine Cyc3.ext ?_ ?_ ?_ <;> simp [ΔA, add, sub]
  have hB' : B' = add B ΔB := by refine Cyc3.ext ?_ ?_ ?_ <;> simp [ΔB, add, sub]
  have hdiff : sub (mul σw σw2 π A' B') (mul σw σw2 π A B) =
      add (add (mul σw σw2 π ΔA B) (mul σw σw2 π A ΔB)) (mul σw σw2 π ΔA ΔB) := by
    conv_lhs => rw [hA', hB']
    rw [cyc3_mul_add_left, cyc3_mul_add_right, cyc3_mul_add_right]
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, sub] <;> ring
  have hrem :
      sub (sub (mul σw σw2 π A' B') (mul σw σw2 π A B))
        (add (mul σw σw2 π dA B) (mul σw σw2 π A dB)) =
      add (add (mul σw σw2 π (sub ΔA dA) B) (mul σw σw2 π A (sub ΔB dB)))
        (mul σw σw2 π ΔA ΔB) := by
    rw [hdiff]
    conv_rhs => rw [cyc3_mul_sub_left, cyc3_mul_sub_right]
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, sub] <;> ring
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    exact dvd_add
      (dvd_add (dvd_mul_right σw σw2 π hA.1 B) (dvd_mul_left σw σw2 π A hB.1))
      (dvd_mul_right σw σw2 π hA.1 ΔB)
  · rw [hrem]
    have hprod : Dvd (d ^ 2) (mul σw σw2 π ΔA ΔB) := by
      rw [sq]; exact dvd_mul σw σw2 π hA.1 hB.1
    exact dvd_add
      (dvd_add (dvd_mul_right σw σw2 π hA.2 B) (dvd_mul_left σw σw2 π A hB.2)) hprod

theorem c2_binPow (σw σw2 : CubicRing R c₀ c₁) (π : R)
    {d : R} {X X' dX : Cyc3 R c₀ c₁} (hX : C2 d X X' dX) (n : ℕ) :
    C2 d (binPow σw σw2 π X n) (binPow σw σw2 π X' n) (binPowDual σw σw2 π X dX n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [binPow_zero, binPow_zero, binPowDual_zero_n]
      exact ⟨by rw [sub_self]; exact dvd_zero d,
        by rw [sub_self, sub_self]; exact dvd_zero (d ^ 2)⟩
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      have hsq := c2_mul σw σw2 π ih' ih'
      rw [binPow_succ, binPow_succ, binPowDual_succ]
      simp only [binPowDual_fst]
      split_ifs
      · exact hsq
      · exact c2_mul σw σw2 π hsq hX

/-- `C²` Taylor remainder bound for `det0` and `dDet0`. -/
theorem c2_det0 (σw σw2 : CubicRing R c₀ c₁) (π : R)
    {d : R} {X X' dX : Cyc3 R c₀ c₁} (hX : C2 d X X' dX) :
    d ^ 2 ∣ (det0 σw σw2 π X' - det0 σw σw2 π X - dDet0 σw σw2 π X dX) := by
  have htri : ∀ {u u' du v v' dv w w' dw : CubicRing R c₀ c₁},
      ElemDvd d (u' - u) → ElemDvd (d ^ 2) (u' - u - du) →
      ElemDvd d (v' - v) → ElemDvd (d ^ 2) (v' - v - dv) →
      ElemDvd d (w' - w) → ElemDvd (d ^ 2) (w' - w - dw) →
      ElemDvd (d ^ 2) (u' * v' * w' - u * v * w - (du * v * w + u * dv * w + u * v * dw)) := by
    intro u u' du v v' dv w w' dw hu1 hu2 hv1 hv2 hw1 hw2
    have hu' : u' = u + (u' - u) := by ring
    have hv' : v' = v + (v' - v) := by ring
    have hw' : w' = w + (w' - w) := by ring
    have hexp :
        u' * v' * w' - u * v * w - (du * v * w + u * dv * w + u * v * dw) =
        (u' - u - du) * (v * w) + (v' - v - dv) * (u * w) + (w' - w - dw) * (u * v) +
        ((u' - u) * (v' - v)) * w + ((u' - u) * (w' - w)) * v + ((v' - v) * (w' - w)) * u +
        ((u' - u) * (v' - v)) * (w' - w) := by
      conv_lhs => rw [hu', hv', hw']
      ring
    rw [hexp]
    have hsq : ∀ {a b : CubicRing R c₀ c₁},
        ElemDvd d a → ElemDvd d b → ElemDvd (d ^ 2) (a * b) := by
      intro a b ha hb; rw [sq]; exact elemDvd_mul ha hb
    exact elemDvd_add
      (elemDvd_add
        (elemDvd_add
          (elemDvd_add
            (elemDvd_add
              (elemDvd_add (elemDvd_mul_right hu2 _) (elemDvd_mul_right hv2 _))
              (elemDvd_mul_right hw2 _))
            (elemDvd_mul_right (hsq hu1 hv1) _))
          (elemDvd_mul_right (hsq hu1 hw1) _))
        (elemDvd_mul_right (hsq hv1 hw1) _))
      (elemDvd_mul_right (hsq hu1 hv1) _)
  have hsig1 : ∀ {u u' : CubicRing R c₀ c₁}, ElemDvd d (u' - u) →
      ElemDvd d (applySig σw σw2 u' - applySig σw σw2 u) := fun h ↦ by
    rw [← applySig_sub]; exact elemDvd_applySig σw σw2 h
  have hsig2 : ∀ {u u' du : CubicRing R c₀ c₁}, ElemDvd (d ^ 2) (u' - u - du) →
      ElemDvd (d ^ 2) (applySig σw σw2 u' - applySig σw σw2 u - applySig σw σw2 du) := fun h ↦ by
    rw [← applySig_sub, ← applySig_sub]; exact elemDvd_applySig σw σw2 h
  have ha1 := hX.1.1; have ha2 := hX.2.1
  have hb1 := hX.1.2.1; have hb2 := hX.2.2.1
  have hc1 := hX.1.2.2; have hc2 := hX.2.2.2
  have hna := htri ha1 ha2 (hsig1 ha1) (hsig2 ha2) (hsig1 (hsig1 ha1)) (hsig2 (hsig2 ha2))
  have hnb := htri hb1 hb2 (hsig1 hb1) (hsig2 hb2) (hsig1 (hsig1 hb1)) (hsig2 (hsig2 hb2))
  have hnc := htri hc1 hc2 (hsig1 hc1) (hsig2 hc2) (hsig1 (hsig1 hc1)) (hsig2 (hsig2 hc2))
  have ht1 := htri ha1 ha2 (hsig1 hb1) (hsig2 hb2) (hsig1 (hsig1 hc1)) (hsig2 (hsig2 hc2))
  have ht2 := htri hb1 hb2 (hsig1 hc1) (hsig2 hc2) (hsig1 (hsig1 ha1)) (hsig2 (hsig2 ha2))
  have ht3 := htri hc1 hc2 (hsig1 ha1) (hsig2 ha2) (hsig1 (hsig1 hb1)) (hsig2 (hsig2 hb2))
  let pE := CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) π
  have hcomb := elemDvd_sub
    (elemDvd_add (elemDvd_add hna (elemDvd_mul_left pE hnb)) (elemDvd_mul_left (pE ^ 2) hnc))
    (elemDvd_mul_left pE (elemDvd_add (elemDvd_add ht1 ht2) ht3))
  have hdvd : ElemDvd (d ^ 2)
      (detCubic σw σw2 π X' - detCubic σw σw2 π X - dDetCubic σw σw2 π X dX) := by
    convert hcomb using 1
    dsimp only [detCubic, dDetCubic, pE]
    ring
  exact hdvd.1

/-- Linearity of `(binPowDual X dX n).2` in `dX` (zero, add, smul). -/
theorem binPowDual_zero (σw σw2 : CubicRing R c₀ c₁) (π : R) (X : Cyc3 R c₀ c₁) (n : ℕ) :
    (binPowDual σw σw2 π X zero n).2 = zero := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [binPowDual_zero_n]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [binPowDual_succ]
      dsimp only
      rw [ih ((k + 1) / 2) hlt, cyc3_mul_zero_left, cyc3_mul_zero_right]
      have hzz : add (c₀ := c₀) (c₁ := c₁) zero zero = zero := by
        refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, zero]
      rw [hzz]
      split_ifs
      · rfl
      · rw [cyc3_mul_zero_left, cyc3_mul_zero_right, hzz]

theorem binPowDual_add (σw σw2 : CubicRing R c₀ c₁) (π : R)
    (X dX₁ dX₂ : Cyc3 R c₀ c₁) (n : ℕ) :
    (binPowDual σw σw2 π X (add dX₁ dX₂) n).2 =
      add (binPowDual σw σw2 π X dX₁ n).2 (binPowDual σw σw2 π X dX₂ n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [binPowDual_zero_n, binPowDual_zero_n, binPowDual_zero_n]
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, zero]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [binPowDual_succ, binPowDual_succ, binPowDual_succ]
      dsimp only
      simp only [binPowDual_fst, ih ((k + 1) / 2) hlt]
      have hsq_add :
          add (mul σw σw2 π (add (binPowDual σw σw2 π X dX₁ ((k + 1) / 2)).2
              (binPowDual σw σw2 π X dX₂ ((k + 1) / 2)).2)
            (binPow σw σw2 π X ((k + 1) / 2)))
            (mul σw σw2 π (binPow σw σw2 π X ((k + 1) / 2))
              (add (binPowDual σw σw2 π X dX₁ ((k + 1) / 2)).2
                (binPowDual σw σw2 π X dX₂ ((k + 1) / 2)).2)) =
          add (add (mul σw σw2 π (binPowDual σw σw2 π X dX₁ ((k + 1) / 2)).2
                (binPow σw σw2 π X ((k + 1) / 2)))
              (mul σw σw2 π (binPow σw σw2 π X ((k + 1) / 2))
                (binPowDual σw σw2 π X dX₁ ((k + 1) / 2)).2))
            (add (mul σw σw2 π (binPowDual σw σw2 π X dX₂ ((k + 1) / 2)).2
                (binPow σw σw2 π X ((k + 1) / 2)))
              (mul σw σw2 π (binPow σw σw2 π X ((k + 1) / 2))
                (binPowDual σw σw2 π X dX₂ ((k + 1) / 2)).2)) := by
        rw [cyc3_mul_add_left, cyc3_mul_add_right]
        refine Cyc3.ext ?_ ?_ ?_ <;> simp [add] <;> ring
      split_ifs
      · exact hsq_add
      · dsimp only
        rw [hsq_add, cyc3_mul_add_left, cyc3_mul_add_right]
        refine Cyc3.ext ?_ ?_ ?_ <;> simp [add] <;> ring

theorem binPowDual_smul (σw σw2 : CubicRing R c₀ c₁) (π r : R)
    (X dX : Cyc3 R c₀ c₁) (n : ℕ) :
    (binPowDual σw σw2 π X (smul r dX) n).2 =
      smul r (binPowDual σw σw2 π X dX n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [binPowDual_zero_n, binPowDual_zero_n]
      refine Cyc3.ext ?_ ?_ ?_ <;> simp [smul, zero]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [binPowDual_succ, binPowDual_succ]
      simp only [binPowDual_fst, ih ((k + 1) / 2) hlt]
      have hsmul_add : ∀ U V : Cyc3 R c₀ c₁,
          add (smul r U) (smul r V) = smul r (add U V) := fun U V ↦ by
        refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, smul, mul_add]
      split_ifs
      · rw [cyc3_mul_smul_left, cyc3_mul_smul_right, hsmul_add]
      · rw [cyc3_mul_smul_left, cyc3_mul_smul_right, hsmul_add,
          cyc3_mul_smul_left, cyc3_mul_smul_right, hsmul_add]

/-- Lipschitz divisibility of `binPow` and `(binPowDual ...).2` in `X`. -/
theorem binPowDual_lip (σw σw2 : CubicRing R c₀ c₁) (π : R)
    {d : R} {X X' dX : Cyc3 R c₀ c₁} (hX : Dvd d (sub X' X)) (n : ℕ) :
    Dvd d (sub (binPow σw σw2 π X' n) (binPow σw σw2 π X n)) ∧
    Dvd d (sub (binPowDual σw σw2 π X' dX n).2 (binPowDual σw σw2 π X dX n).2) := by
  have hmul_lip : ∀ {A A' B B' : Cyc3 R c₀ c₁},
      Dvd d (sub A' A) → Dvd d (sub B' B) →
      Dvd d (sub (mul σw σw2 π A' B') (mul σw σw2 π A B)) := by
    intro A A' B B' hA hB
    have hdecomp : sub (mul σw σw2 π A' B') (mul σw σw2 π A B) =
        add (mul σw σw2 π (sub A' A) B') (mul σw σw2 π A (sub B' B)) := by
      rw [cyc3_mul_sub_left, cyc3_mul_sub_right]
      refine Cyc3.ext ?_ ?_ ?_ <;> (simp only [add, sub]; ring)
    rw [hdecomp]
    exact dvd_add (dvd_mul_right σw σw2 π hA B') (dvd_mul_left σw σw2 π A hB)
  have hadd_sub : ∀ U₁ U₂ V₁ V₂ : Cyc3 R c₀ c₁,
      sub (add U₁ U₂) (add V₁ V₂) = add (sub U₁ V₁) (sub U₂ V₂) := fun _ _ _ _ ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [add, sub]
    all_goals abel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [binPow_zero, binPow_zero, binPowDual_zero_n, binPowDual_zero_n]
      exact ⟨by rw [sub_self]; exact dvd_zero d, by rw [sub_self]; exact dvd_zero d⟩
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨ihv, ihd⟩ := ih ((k + 1) / 2) hlt
      rw [binPow_succ, binPow_succ, binPowDual_succ, binPowDual_succ]
      simp only [binPowDual_fst]
      have hsqv := hmul_lip ihv ihv
      have hsqd : Dvd d (sub
          (add (mul σw σw2 π (binPowDual σw σw2 π X' dX ((k + 1) / 2)).2
              (binPow σw σw2 π X' ((k + 1) / 2)))
            (mul σw σw2 π (binPow σw σw2 π X' ((k + 1) / 2))
              (binPowDual σw σw2 π X' dX ((k + 1) / 2)).2))
          (add (mul σw σw2 π (binPowDual σw σw2 π X dX ((k + 1) / 2)).2
              (binPow σw σw2 π X ((k + 1) / 2)))
            (mul σw σw2 π (binPow σw σw2 π X ((k + 1) / 2))
              (binPowDual σw σw2 π X dX ((k + 1) / 2)).2))) := by
        rw [hadd_sub]
        exact dvd_add (hmul_lip ihd ihv) (hmul_lip ihv ihd)
      split_ifs
      · exact ⟨hsqv, hsqd⟩
      · refine ⟨hmul_lip hsqv hX, ?_⟩
        dsimp only
        rw [hadd_sub]
        exact dvd_add (hmul_lip hsqd hX) (hmul_lip hsqv (by rw [sub_self]; exact dvd_zero d))

end Cyc3

end Cyc3Poly

end Collision.D3.Proof
end
