/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.Frobenius
public import Order.Uniform.D3.CertVerify
public import Order.Uniform.D3.SevenPolyData
public import Order.Uniform.D3.SevenPolyApprox
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bivariate Bifurcation Reduction for `p = 7` (`k ≥ 2`)

We collect the `7`-adic arithmetic helpers (`r² + 4 + 11 ζ = 0`, mod-49 congruences), the
universal algebraic `C²` Taylor and Lipschitz lemmas for `MvPolynomial`, the dependent-coordinate
embedding `depEmbed`, and the `2`-variable bifurcation remainder theorem `seven_bifurc_S2` in
`MvPolynomial (Fin 2) ℤ_[7]`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-! ### Part 1: Finite Mod-7 and Mod-49 Checks and `7`-adic Units -/

/-- Decidable finite modular checks at `p = 7` (mod `7` and mod `49`). -/
theorem mod7_basic_checks :
    ((2 : ZMod (7 ^ 1)) ≠ 0) ∧
    ((3 : ZMod (7 ^ 1)) ≠ 0) ∧
    (((SevenPolyCert.dScale : ℕ) : ZMod (7 ^ 1)) ≠ 0) ∧
    (((s7Scale : ℤ) : ZMod (7 ^ 1)) ≠ 0) ∧
    ((4 : ZMod (7 ^ 1)) - 1 ≠ 0) ∧
    ((4 : ZMod (7 ^ 1)) ^ 2 - 1 ≠ 0) ∧
    ((4 : ZMod (7 ^ 1)) + 4 + 1 ≠ 0) ∧
    ((2 : ZMod (7 ^ 1)) * 4 = 1) ∧
    ((4 : ZMod (7 ^ 1)) + 18 + 1 ≠ 0) ∧
    ((1 : ZMod (7 ^ 1)) + 22 ≠ 0) ∧
    ((SevenPolyCert.c1616.eval (18 : ZMod (7 ^ 2)) 22) = 0) ∧
    ((144 : ZMod (7 ^ 2)) * SevenPolyCert.c1643.eval (18 : ZMod (7 ^ 2)) 22 +
      7 * (s7Scale : ZMod (7 ^ 2)) = 0) ∧
    ((SevenPolyCert.c1834.eval (4 : ZMod (7 ^ 1)) 1) = 0) ∧
    ((576 : ZMod (7 ^ 1)) * SevenPolyCert.c1861.eval (4 : ZMod (7 ^ 1)) 1 -
      (s7Scale : ZMod (7 ^ 1)) = 0) ∧
    ((SevenPolyCert.dScale : ZMod (7 ^ 1)) = 5) ∧
    ((3 : ZMod (7 ^ 1)) * 5 = 1) ∧
    ((3 : ZMod (7 ^ 1)) * K4Int.eval (4 : ZMod (7 ^ 1)) 1 ⟨77760, 103680, 0, -25920⟩ = 4) ∧
    ((1 : ZMod (7 ^ 1)) * 9 * 4 - 2 + 1 = 0) := by
  decide

/-- `2` is a unit in `ℤ_[7]`. -/
theorem isUnit_two_padic7 [Fact (Nat.Prime 7)] : IsUnit (2 : ℤ_[7]) := by
  rw [padicInt_isUnit_iff_toZModPow_one_ne_zero, map_ofNat]
  exact mod7_basic_checks.1

/-- `3` is a unit in `ℤ_[7]`. -/
theorem isUnit_three_padic7 [Fact (Nat.Prime 7)] : IsUnit (3 : ℤ_[7]) := by
  rw [padicInt_isUnit_iff_toZModPow_one_ne_zero, map_ofNat]
  exact mod7_basic_checks.2.1

/-- The polynomial denominator `dScale = 51840` is a unit in `ℤ_[7]`. -/
theorem isUnit_D_padic7 [Fact (Nat.Prime 7)] :
    IsUnit (SevenPolyCert.dScale : ℤ_[7]) := by
  rw [padicInt_isUnit_iff_toZModPow_one_ne_zero, map_natCast]
  exact mod7_basic_checks.2.2.1

/-- The binomial scaling factor `s7Scale = 92160` is a unit in `ℤ_[7]`. -/
theorem isUnit_S7_padic7 [Fact (Nat.Prime 7)] : IsUnit (s7Scale : ℤ_[7]) := by
  rw [padicInt_isUnit_iff_toZModPow_one_ne_zero, map_intCast]
  exact mod7_basic_checks.2.2.2.1

/-- The inverse of `dScale` in `ℤ_[7]`. -/
noncomputable def Dinv7 [Fact (Nat.Prime 7)] : ℤ_[7] :=
  ↑(isUnit_D_padic7.unit⁻¹)

/-- `Dinv7 * dScale = 1` in `ℤ_[7]`. -/
theorem Dinv7_mul [Fact (Nat.Prime 7)] :
    Dinv7 * (SevenPolyCert.dScale : ℤ_[7]) = 1 := by
  simp [Dinv7]

/-! ### Part 2: Existence of `r ∈ ℤ_[7]` (`r² + 4 + 11 ζ = 0`) and Mod-49 Values -/

/-- Existence of `r ∈ ℤ_[7]` satisfying `r² + 4 + 11 ζ = 0` and `r ≡ 1 (mod 7)`. -/
theorem exists_r_seven [Fact (Nat.Prime 7)]
    {ζ : ℤ_[7]} (hζmod : PadicInt.toZModPow 1 ζ = 4) :
    ∃ r : ℤ_[7], r ^ 2 + 4 + 11 * ζ = 0 ∧ PadicInt.toZModPow 1 r = 1 := by
  let P : ℤ_[7] → ℤ_[7] := fun x ↦ x ^ 2 + 4 + 11 * ζ
  let seq : ℕ → ℤ_[7] := Nat.rec 1 fun _ prev ↦ prev - P prev * 4
  have hζ_dvd : (7 : ℤ_[7]) ∣ (ζ - 4) := by
    rw [← pow_one (7 : ℤ_[7])]
    exact (toZModPow_eq_zero_iff_dvd (p := 7) 1 _).mp (by
      rw [map_sub, hζmod, map_ofNat, sub_self])
  have hseq : ∀ n : ℕ, (7 : ℤ_[7]) ^ (n + 1) ∣ P (seq n) ∧ (7 : ℤ_[7]) ∣ (seq n - 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp [seq]⟩
      have hdecomp : P (seq 0) = 49 + 11 * (ζ - 4) := by
        change (1 : ℤ_[7]) ^ 2 + 4 + 11 * ζ = 49 + 11 * (ζ - 4); ring
      rw [pow_one, hdecomp]
      exact dvd_add ⟨7, by norm_num⟩ (dvd_mul_of_dvd_right hζ_dvd 11)
    | succ n ih =>
      obtain ⟨hPn, hmod⟩ := ih
      let δ := -(P (seq n) * 4)
      have hδ : (7 : ℤ_[7]) ^ (n + 1) ∣ δ := dvd_neg.mpr (dvd_mul_of_dvd_left hPn 4)
      have hstep : seq (n + 1) = seq n + δ := by
        change seq n - P (seq n) * 4 = seq n + -(P (seq n) * 4); rw [sub_eq_add_neg]
      have hmod' : (7 : ℤ_[7]) ∣ (seq (n + 1) - 1) := by
        rw [hstep, show seq n + δ - 1 = (seq n - 1) + δ by ring]
        refine dvd_add hmod ?_
        rw [← pow_one (7 : ℤ_[7])]
        exact dvd_trans (pow_dvd_pow _ (by omega)) hδ
      have hderiv : (7 : ℤ_[7]) ∣ (1 - 2 * seq n * 4) := by
        rw [show 1 - 2 * seq n * 4 = -7 - 8 * (seq n - 1) by ring]
        exact dvd_sub ⟨-1, by norm_num⟩ (dvd_mul_of_dvd_right hmod 8)
      have hTaylor : P (seq (n + 1)) = P (seq n) * (1 - 2 * seq n * 4) + δ * δ := by
        rw [hstep]; simp only [P, δ]; ring
      have h1 : (7 : ℤ_[7]) ^ (n + 2) ∣ P (seq n) * (1 - 2 * seq n * 4) := by
        rw [pow_succ]; exact mul_dvd_mul hPn hderiv
      have h2 : (7 : ℤ_[7]) ^ (n + 2) ∣ δ * δ := by
        have := mul_dvd_mul hδ hδ
        rw [← pow_add] at this
        exact dvd_trans (pow_dvd_pow _ (by omega)) this
      exact ⟨by rw [hTaylor]; exact dvd_add h1 h2, hmod'⟩
  have hcauchy : ∀ n : ℕ, (7 : ℤ_[7]) ^ n ∣ (seq (n + 1) - seq n) := by
    intro n
    have : seq (n + 1) - seq n = -(P (seq n) * 4) := by
      change (seq n - P (seq n) * 4) - seq n = -(P (seq n) * 4); ring
    rw [this]
    exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_neg.mpr (dvd_mul_of_dvd_left (hseq n).1 4))
  obtain ⟨r, hr⟩ := padicInt_limit_of_pow_dvd seq hcauchy
  have hPr : P r = 0 := by
    apply padicInt_eq_zero_of_forall_pow_dvd
    intro n
    have hdiff : P r - P (seq n) = (r - seq n) * (r + seq n) := by simp only [P]; ring
    have h1 : (7 : ℤ_[7]) ^ n ∣ (P r - P (seq n)) := by
      rw [hdiff]; exact dvd_mul_of_dvd_left (hr n) _
    have h2 : (7 : ℤ_[7]) ^ n ∣ P (seq n) := dvd_trans (pow_dvd_pow _ (by omega)) (hseq n).1
    simpa using dvd_add h1 h2
  have hrmod : PadicInt.toZModPow 1 r = 1 := by
    have hsub : (7 : ℤ_[7]) ^ 1 ∣ (r - 1) := by
      rw [show r - 1 = (r - seq 1) + (seq 1 - 1) by ring, pow_one]
      exact dvd_add (by simpa using hr 1) (hseq 1).2
    have h0 := (toZModPow_eq_zero_iff_dvd 1 (r - 1)).mpr hsub
    rw [map_sub, map_one] at h0
    exact sub_eq_zero.mp h0
  exact ⟨r, hPr, hrmod⟩

/-- Exact mod-49 values of `ζ` (`18`) and `r` (`22`). -/
theorem zeta_r_mod49 [Fact (Nat.Prime 7)]
    {ζ r : ℤ_[7]} (hζ : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hζmod : PadicInt.toZModPow 1 ζ = 4) (hrmod : PadicInt.toZModPow 1 r = 1) :
    PadicInt.toZModPow 2 ζ = 18 ∧ PadicInt.toZModPow 2 r = 22 := by
  have hζ49 : (7 : ℤ_[7]) ^ 2 ∣ (ζ - 18) := by
    have hunit : IsUnit (ζ + 18 + 1) := by
      rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
      simp only [map_add, hζmod, map_ofNat, map_one]
      exact mod7_basic_checks.2.2.2.2.2.2.2.2.1
    have hfact : (ζ + 18 + 1) * (ζ - 18) = (7 : ℤ_[7]) ^ 2 * (-7) := by
      linear_combination hζ
    obtain ⟨u, hu⟩ := hunit
    refine ⟨↑u⁻¹ * (-7), ?_⟩
    have h1 := congrArg (fun x ↦ (↑u⁻¹ : ℤ_[7]) * x) hfact
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1
    rw [h1]; ring
  have hr49 : (7 : ℤ_[7]) ^ 2 ∣ (r - 22) := by
    have hunit : IsUnit (r + 22) := by
      rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
      simp only [map_add, hrmod, map_ofNat]
      exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.1
    have hfact : (r + 22) * (r - 22) = (7 : ℤ_[7]) ^ 2 * (-14) - 11 * (ζ - 18) := by
      linear_combination hr
    have hdvd : (7 : ℤ_[7]) ^ 2 ∣ (r + 22) * (r - 22) := by
      rw [hfact]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hζ49 11)
    obtain ⟨u, hu⟩ := hunit
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨↑u⁻¹ * q, ?_⟩
    have h1 := congrArg (fun x ↦ (↑u⁻¹ : ℤ_[7]) * x) hq
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1
    rw [h1]; ring
  refine ⟨?_, ?_⟩
  · have h0 := (toZModPow_eq_zero_iff_dvd 2 (ζ - 18)).mpr hζ49
    rw [map_sub, map_ofNat] at h0; exact sub_eq_zero.mp h0
  · have h0 := (toZModPow_eq_zero_iff_dvd 2 (r - 22)).mpr hr49
    rw [map_sub, map_ofNat] at h0; exact sub_eq_zero.mp h0

/-! ### Part 3: Universal `MvPolynomial` `C²` Calculus and Dependent Embedding -/

/-- Universal algebraic `C²` Taylor remainder for any multivariate polynomial `P`. -/
theorem mvPoly_taylor {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (z h : Fin n → R) (d : R) (hh : ∀ i, d ∣ h i) :
    d ^ 2 ∣ (MvPolynomial.eval (z + h) P - MvPolynomial.eval z P -
      ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k P) * h k) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    have hdecomp :
        MvPolynomial.eval (z + h) (p + q) - MvPolynomial.eval z (p + q) -
          ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k (p + q)) * h k =
        (MvPolynomial.eval (z + h) p - MvPolynomial.eval z p -
          ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k p) * h k) +
        (MvPolynomial.eval (z + h) q - MvPolynomial.eval z q -
          ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k q) * h k) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [hdecomp]
    exact dvd_add ihp ihq
  | mul_X p i ihp =>
    have hsum : ∑ k : Fin n,
        MvPolynomial.eval z (MvPolynomial.pderiv k (p * MvPolynomial.X i)) * h k =
        (∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k p) * h k) * z i +
          MvPolynomial.eval z p * h i := by
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · simp [Pi.single_apply]
    have hdecomp :
        MvPolynomial.eval (z + h) (p * MvPolynomial.X i) -
          MvPolynomial.eval z (p * MvPolynomial.X i) -
          ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k (p * MvPolynomial.X i)) * h k =
        (MvPolynomial.eval (z + h) p - MvPolynomial.eval z p -
          ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k p) * h k) * (z i + h i) +
        (∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k p) * h k) * h i := by
      rw [hsum]
      simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply]
      ring
    rw [hdecomp]
    refine dvd_add (dvd_mul_of_dvd_left ihp _) ?_
    rw [pow_two]
    exact mul_dvd_mul (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hh k) _) (hh i)

/-- Universal Lipschitz divisibility for any multivariate polynomial `P`. -/
theorem mvPoly_lip {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (z h : Fin n → R) (d : R) (hh : ∀ i, d ∣ h i) :
    d ∣ (MvPolynomial.eval (z + h) P - MvPolynomial.eval z P) := by
  have hT := mvPoly_taylor P z h d hh
  have h1 : d ∣ (MvPolynomial.eval (z + h) P - MvPolynomial.eval z P -
      ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k P) * h k) :=
    dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hT
  have h2 : d ∣ ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k P) * h k :=
    Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hh k) _
  have hsum : MvPolynomial.eval (z + h) P - MvPolynomial.eval z P =
      (MvPolynomial.eval (z + h) P - MvPolynomial.eval z P -
        ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k P) * h k) +
      ∑ k : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv k P) * h k := by ring
  rw [hsum]
  exact dvd_add h1 h2

/-- Lifting a `2`-variable polynomial into `27` variables via `a ↦ ⟨a.1, _⟩` has zero derivative
with respect to variables `2..26`. -/
theorem pderiv_rename_two_eq_zero {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) (j : Fin 27) (hj : 2 ≤ j.1) :
    MvPolynomial.pderiv j
      (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27)) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p a ihp =>
    have hne : (⟨a.1, by omega⟩ : Fin 27) ≠ j := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ihp, zero_mul, zero_add,
      MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]

/-- Embed `Fin 25` dependent perturbation variables into `Fin 27`
(zero on free columns `19` and `21`). -/
def depEmbed {R : Type*} [Zero R] (w : Fin 25 → R) : Fin 27 → R :=
  fun i ↦
    if h1 : i.1 < 19 then w ⟨i.1, by omega⟩
    else if h2 : i.1 = 19 then 0
    else if h3 : i.1 = 20 then w ⟨19, by omega⟩
    else if h4 : i.1 = 21 then 0
    else w ⟨i.1 - 2, by omega⟩

/-- Sum of products against `depEmbed w` restricts to the `25` dependent columns `depColIdx`. -/
theorem sum_mul_depEmbed {R : Type*} [CommRing R]
    (a : Fin 27 → R) (w : Fin 25 → R) :
    ∑ k : Fin 27, a k * depEmbed w k = ∑ m : Fin 25, a (depColIdx m) * w m := by
  have h27 : ∀ f : Fin 27 → R, ∑ k : Fin 27, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ +
      f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ + f ⟨8, by omega⟩ + f ⟨9, by omega⟩ +
      f ⟨10, by omega⟩ + f ⟨11, by omega⟩ + f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ +
      f ⟨15, by omega⟩ + f ⟨16, by omega⟩ + f ⟨17, by omega⟩ + f ⟨18, by omega⟩ + f ⟨19, by omega⟩ +
      f ⟨20, by omega⟩ + f ⟨21, by omega⟩ + f ⟨22, by omega⟩ + f ⟨23, by omega⟩ + f ⟨24, by omega⟩ +
      f ⟨25, by omega⟩ + f ⟨26, by omega⟩ := fun f ↦ by
    simp [Fin.sum_univ_succ]; ring
  have h25 : ∀ g : Fin 25 → R, ∑ m : Fin 25, g m =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ + g ⟨4, by omega⟩ +
      g ⟨5, by omega⟩ + g ⟨6, by omega⟩ + g ⟨7, by omega⟩ + g ⟨8, by omega⟩ + g ⟨9, by omega⟩ +
      g ⟨10, by omega⟩ + g ⟨11, by omega⟩ + g ⟨12, by omega⟩ + g ⟨13, by omega⟩ + g ⟨14, by omega⟩ +
      g ⟨15, by omega⟩ + g ⟨16, by omega⟩ + g ⟨17, by omega⟩ + g ⟨18, by omega⟩ + g ⟨19, by omega⟩ +
      g ⟨20, by omega⟩ + g ⟨21, by omega⟩ + g ⟨22, by omega⟩ + g ⟨23, by omega⟩ +
      g ⟨24, by omega⟩ :=
    fun g ↦ by simp [Fin.sum_univ_succ]; ring
  rw [h27, h25]
  simp [depEmbed, depColIdx]

/-! ### Part 4: Bivariate Power-Series Vector `V0Poly2` and Exact Bifurcation Remainders -/

/-- Exact coordinate `19` of the formal power series solution equals `x₀`. -/
theorem U19_eval {R : Type*} [CommRing R] (ζ r x₀ x₁ Dinv : R)
    (hD : Dinv * (SevenPolyCert.dScale : R) = 1) :
    Dinv * PolySparse.eval ζ r x₀ x₁ (SevenPolyCert.U ⟨19, by omega⟩) = x₀ := by
  simp only [SevenPolyCert.U, SevenPolyCert.UCoord, PolySparse.eval, K4Int.eval,
    Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, pow_one, pow_zero, mul_one]
  have h51840 : (51840 : R) = (SevenPolyCert.dScale : R) := by simp [SevenPolyCert.dScale]
  rw [h51840, ← mul_assoc, hD, one_mul]

/-- Exact coordinate `21` of the formal power series solution equals `x₁`. -/
theorem U21_eval {R : Type*} [CommRing R] (ζ r x₀ x₁ Dinv : R)
    (hD : Dinv * (SevenPolyCert.dScale : R) = 1) :
    Dinv * PolySparse.eval ζ r x₀ x₁ (SevenPolyCert.U ⟨21, by omega⟩) = x₁ := by
  simp only [SevenPolyCert.U, SevenPolyCert.UCoord, PolySparse.eval, K4Int.eval,
    Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, pow_one, pow_zero, mul_one]
  have h51840 : (51840 : R) = (SevenPolyCert.dScale : R) := by simp [SevenPolyCert.dScale]
  rw [h51840, ← mul_assoc, hD, one_mul]

/-- Coordinate `10` of the formal power series solution equals `-x₀ + O(T⁴)`. -/
theorem U10_eval_approx {R : Type*} [CommRing R] (ζ r x₀ x₁ Dinv T : R)
    (hD : Dinv * (SevenPolyCert.dScale : R) = 1) (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) :
    T ^ 4 ∣ (Dinv * PolySparse.eval ζ r x₀ x₁ (SevenPolyCert.U ⟨10, by omega⟩) + x₀) := by
  have hterm : ∀ {a b : ℕ} (c : R), 4 ≤ a + b → T ^ 4 ∣ c * x₀ ^ a * x₁ ^ b := by
    intro a b c hab
    have h1 : T ^ (a + b) ∣ x₀ ^ a * x₁ ^ b := by
      rw [pow_add]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hx₀ a) (pow_dvd_pow_of_dvd hx₁ b)
    have h2 : T ^ 4 ∣ x₀ ^ a * x₁ ^ b := dvd_trans (pow_dvd_pow T hab) h1
    rw [mul_assoc]; exact dvd_mul_of_dvd_right h2 c
  simp only [SevenPolyCert.U, SevenPolyCert.UCoord, PolySparse.eval]
  have hlead : Dinv * ((K4Int.mk (-51840) 0 0 0).eval ζ r * x₀ ^ 1 * x₁ ^ 0) + x₀ = 0 := by
    simp only [K4Int.eval, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero,
      pow_one, pow_zero, mul_one]
    have h51840 : (51840 : R) = (SevenPolyCert.dScale : R) := by simp [SevenPolyCert.dScale]
    rw [h51840]
    linear_combination -x₀ * hD
  have hsplit : Dinv * (K4Int.eval ζ r ⟨-51840, 0, 0, 0⟩ * x₀ ^ 1 * x₁ ^ 0 +
      (K4Int.eval ζ r ⟨3160080, 136080, -1073520, -786240⟩ * x₀ ^ 1 * x₁ ^ 3 +
      (K4Int.eval ζ r ⟨8640, 0, 0, 0⟩ * x₀ ^ 4 * x₁ ^ 0 +
      (K4Int.eval ζ r ⟨-191804130, -23787540, 64315440, 49369950⟩ * x₀ ^ 1 * x₁ ^ 6 +
      (K4Int.eval ζ r ⟨-10192140, -8879220, 1309140, 3548160⟩ * x₀ ^ 4 * x₁ ^ 3 +
      (K4Int.eval ζ r ⟨-2880, 0, 0, 0⟩ * x₀ ^ 7 * x₁ ^ 0 + 0)))))) + x₀ =
      (Dinv * (K4Int.eval ζ r ⟨-51840, 0, 0, 0⟩ * x₀ ^ 1 * x₁ ^ 0) + x₀) +
      Dinv * (K4Int.eval ζ r ⟨3160080, 136080, -1073520, -786240⟩ * x₀ ^ 1 * x₁ ^ 3 +
      K4Int.eval ζ r ⟨8640, 0, 0, 0⟩ * x₀ ^ 4 * x₁ ^ 0 +
      K4Int.eval ζ r ⟨-191804130, -23787540, 64315440, 49369950⟩ * x₀ ^ 1 * x₁ ^ 6 +
      K4Int.eval ζ r ⟨-10192140, -8879220, 1309140, 3548160⟩ * x₀ ^ 4 * x₁ ^ 3 +
      K4Int.eval ζ r ⟨-2880, 0, 0, 0⟩ * x₀ ^ 7 * x₁ ^ 0) := by ring
  rw [hsplit, hlead, zero_add]
  refine dvd_mul_of_dvd_right ?_ Dinv
  exact dvd_add (dvd_add (dvd_add (dvd_add (hterm _ (by omega)) (hterm _ (by omega)))
    (hterm _ (by omega))) (hterm _ (by omega))) (hterm _ (by omega))

/-- Coordinate `12` of the formal power series solution equals `u₁₂ * x₁ + O(T⁴)`. -/
theorem U12_eval_approx {R : Type*} [CommRing R] (ζ r x₀ x₁ Dinv T : R)
    (hx₀ : T ∣ x₀) (hx₁ : T ∣ x₁) :
    let u12 : R := Dinv * K4Int.eval ζ r ⟨77760, 103680, 0, -25920⟩
    T ^ 4 ∣ (Dinv * PolySparse.eval ζ r x₀ x₁ (SevenPolyCert.U ⟨12, by omega⟩) - u12 * x₁) := by
  intro u12
  have hterm : ∀ {a b : ℕ} (c : R), 4 ≤ a + b → T ^ 4 ∣ c * x₀ ^ a * x₁ ^ b := by
    intro a b c hab
    have h1 : T ^ (a + b) ∣ x₀ ^ a * x₁ ^ b := by
      rw [pow_add]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hx₀ a) (pow_dvd_pow_of_dvd hx₁ b)
    have h2 : T ^ 4 ∣ x₀ ^ a * x₁ ^ b := dvd_trans (pow_dvd_pow T hab) h1
    rw [mul_assoc]; exact dvd_mul_of_dvd_right h2 c
  simp only [SevenPolyCert.U, SevenPolyCert.UCoord, PolySparse.eval]
  have hsplit : Dinv * (K4Int.eval ζ r ⟨77760, 103680, 0, -25920⟩ * x₀ ^ 0 * x₁ ^ 1 +
      (K4Int.eval ζ r ⟨90720, -922320, -257040, 90720⟩ * x₀ ^ 0 * x₁ ^ 4 +
      (K4Int.eval ζ r ⟨-77760, -244080, -32400, 36720⟩ * x₀ ^ 3 * x₁ ^ 1 +
      (K4Int.eval ζ r ⟨-1243620, 1187172, 742644, 155232⟩ * x₀ ^ 0 * x₁ ^ 7 +
      (K4Int.eval ζ r ⟨-14993748, 12955824, 8689968, 2103948⟩ * x₀ ^ 3 * x₁ ^ 4 +
      (K4Int.eval ζ r ⟨-33156, 208476, 64044, 5472⟩ * x₀ ^ 6 * x₁ ^ 1 + 0)))))) - u12 * x₁ =
      Dinv * (K4Int.eval ζ r ⟨90720, -922320, -257040, 90720⟩ * x₀ ^ 0 * x₁ ^ 4 +
      K4Int.eval ζ r ⟨-77760, -244080, -32400, 36720⟩ * x₀ ^ 3 * x₁ ^ 1 +
      K4Int.eval ζ r ⟨-1243620, 1187172, 742644, 155232⟩ * x₀ ^ 0 * x₁ ^ 7 +
      K4Int.eval ζ r ⟨-14993748, 12955824, 8689968, 2103948⟩ * x₀ ^ 3 * x₁ ^ 4 +
      K4Int.eval ζ r ⟨-33156, 208476, 64044, 5472⟩ * x₀ ^ 6 * x₁ ^ 1) := by
    dsimp only [u12]; rw [pow_zero, pow_one, mul_one]; ring
  rw [hsplit]
  refine dvd_mul_of_dvd_right ?_ Dinv
  exact dvd_add (dvd_add (dvd_add (dvd_add (hterm _ (by omega)) (hterm _ (by omega)))
    (hterm _ (by omega))) (hterm _ (by omega))) (hterm _ (by omega))

/-- The `2`-variable degree-7 base vector `V₀` in `MvPolynomial (Fin 2) ℤ_[7]` at scale `7^k`. -/
noncomputable def V0Poly2 [Fact (Nat.Prime 7)] (ζ r : ℤ_[7]) (k : ℕ) :
    Fin 27 → MvPolynomial (Fin 2) ℤ_[7] :=
  let C₂ : ℤ_[7] →+* MvPolynomial (Fin 2) ℤ_[7] := MvPolynomial.C
  let x₀ := C₂ ((7 : ℤ_[7]) ^ k) * MvPolynomial.X ⟨0, by omega⟩
  let x₁ := C₂ ((7 : ℤ_[7]) ^ k) * MvPolynomial.X ⟨1, by omega⟩
  fun i ↦ C₂ Dinv7 * PolySparse.eval (C₂ ζ) (C₂ r) x₀ x₁ (SevenPolyCert.U i)

/-- Exact evaluation of `V0Poly2` at coordinate `19`. -/
theorem V0Poly2_19 [Fact (Nat.Prime 7)] (ζ r : ℤ_[7]) (k : ℕ) :
    V0Poly2 ζ r k ⟨19, by omega⟩ =
      MvPolynomial.C ((7 : ℤ_[7]) ^ k) * MvPolynomial.X ⟨0, by omega⟩ := by
  have hD : (MvPolynomial.C Dinv7 : MvPolynomial (Fin 2) ℤ_[7]) *
      (SevenPolyCert.dScale : MvPolynomial (Fin 2) ℤ_[7]) = 1 := by
    rw [← map_natCast MvPolynomial.C, ← map_mul, Dinv7_mul, map_one]
  exact U19_eval _ _ _ _ _ hD

/-- Exact evaluation of `V0Poly2` at coordinate `21`. -/
theorem V0Poly2_21 [Fact (Nat.Prime 7)] (ζ r : ℤ_[7]) (k : ℕ) :
    V0Poly2 ζ r k ⟨21, by omega⟩ =
      MvPolynomial.C ((7 : ℤ_[7]) ^ k) * MvPolynomial.X ⟨1, by omega⟩ := by
  have hD : (MvPolynomial.C Dinv7 : MvPolynomial (Fin 2) ℤ_[7]) *
      (SevenPolyCert.dScale : MvPolynomial (Fin 2) ℤ_[7]) = 1 := by
    rw [← map_natCast MvPolynomial.C, ← map_mul, Dinv7_mul, map_one]
  exact U21_eval _ _ _ _ _ hD

/-- Coordinate `10` approximation of `V0Poly2`. -/
theorem V0Poly2_10_approx [Fact (Nat.Prime 7)] (ζ r : ℤ_[7]) (k : ℕ) :
    (MvPolynomial.C ((7 : ℤ_[7]) ^ k) : MvPolynomial (Fin 2) ℤ_[7]) ^ 4 ∣
      (V0Poly2 ζ r k ⟨10, by omega⟩ +
        MvPolynomial.C ((7 : ℤ_[7]) ^ k) * MvPolynomial.X ⟨0, by omega⟩) := by
  have hD : (MvPolynomial.C Dinv7 : MvPolynomial (Fin 2) ℤ_[7]) *
      (SevenPolyCert.dScale : MvPolynomial (Fin 2) ℤ_[7]) = 1 := by
    rw [← map_natCast MvPolynomial.C, ← map_mul, Dinv7_mul, map_one]
  exact U10_eval_approx _ _ _ _ _ _ hD (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- Bivariate bifurcation reduction in `S₂ = MvPolynomial (Fin 2) ℤ_[7]` for `p = 7`, `k ≥ 2`:
divisibility of `V₀` by `7^k`, of the `25` independent rows by `7^{7k}`, and exact leading
mod-7 bifurcation polynomials `X₀ - X₀⁴ X₁³` (at scale `7^{7k+1}`) and `X₀⁶ X₁ - X₁` (at scale
`7^{7k}`) along the two left-null directions `ℓ₀` and `ℓ₁`. -/
theorem seven_bifurc_S2 [Fact (Nat.Prime 7)]
    {ζ r L_inf M_inf half0 : ℤ_[7]} {L M k : ℕ} (hk : 2 ≤ k)
    (hζ2 : ζ ^ 2 + ζ + 1 = 0) (hr : r ^ 2 + 4 + 11 * ζ = 0)
    (hζmod : PadicInt.toZModPow 1 ζ = 4) (hrmod : PadicInt.toZModPow 1 r = 1)
    (hζ49 : PadicInt.toZModPow 2 ζ = 18) (hr49 : PadicInt.toZModPow 2 r = 22)
    (hL_inf : 2 * L_inf = 1 - 3 * ζ + r) (hM_inf : 2 * M_inf = 1 - 3 * ζ - r)
    (hM_mod1 : PadicInt.toZModPow 1 M_inf = 1)
    (hdL_shift : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ ((L : ℤ_[7]) - L_inf + 9 * (7 : ℤ_[7]) ^ (6 * k)))
    (hdM_shift : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ ((M : ℤ_[7]) - M_inf - 2 * (7 : ℤ_[7]) ^ (6 * k)))
    (hL_close : (7 : ℤ_[7]) ^ (6 * k) ∣ ((L : ℤ_[7]) - L_inf))
    (hM_close : (7 : ℤ_[7]) ^ (6 * k) ∣ ((M : ℤ_[7]) - M_inf)) :
    let S₂ := MvPolynomial (Fin 2) ℤ_[7]
    let C₂ : ℤ_[7] →+* S₂ := MvPolynomial.C
    let V₀_2 := V0Poly2 ζ r k
    let P₂ := sevenPoly27Params (C₂ ζ) L M
    let X0 : S₂ := MvPolynomial.X ⟨0, by omega⟩
    let X1 : S₂ := MvPolynomial.X ⟨1, by omega⟩
    (∀ i : Fin 27, C₂ ((7 : ℤ_[7]) ^ k) ∣ V₀_2 i) ∧
    (∀ i : Fin 25, C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣ poly27Eval P₂ V₀_2 (indRowIdx i)) ∧
    (C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
      ((poly27Eval P₂ V₀_2 ⟨16, by omega⟩ - poly27Eval P₂ V₀_2 ⟨8, by omega⟩ -
          C₂ half0 * poly27Eval P₂ V₀_2 ⟨0, by omega⟩) -
        C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0 - X0 ^ 4 * X1 ^ 3))) ∧
    (C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
      ((poly27Eval P₂ V₀_2 ⟨18, by omega⟩ - poly27Eval P₂ V₀_2 ⟨2, by omega⟩ +
          C₂ M_inf * poly27Eval P₂ V₀_2 ⟨10, by omega⟩) -
        C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0 ^ 6 * X1 - X1))) := by
  dsimp only
  let S₂ := MvPolynomial (Fin 2) ℤ_[7]
  let C₂ : ℤ_[7] →+* S₂ := MvPolynomial.C
  let X0_2 : S₂ := MvPolynomial.X ⟨0, by omega⟩
  let X1_2 : S₂ := MvPolynomial.X ⟨1, by omega⟩
  let x₀_2 : S₂ := C₂ ((7 : ℤ_[7]) ^ k) * X0_2
  let x₁_2 : S₂ := C₂ ((7 : ℤ_[7]) ^ k) * X1_2
  let V₀_2 : Fin 27 → S₂ := V0Poly2 ζ r k
  let P₂ := sevenPoly27Params (C₂ ζ) L M
  let dL : ℤ_[7] := (L : ℤ_[7]) - L_inf
  let dM : ℤ_[7] := (M : ℤ_[7]) - M_inf
  obtain ⟨hV₀_dvd, hE1_2, hE2_2, hE3_ind_2, h16_2, h18_2⟩ :=
    poly27Eval_at_U_approx C₂ hζ2 hr hL_inf hM_inf isUnit_D_padic7 isUnit_S7_padic7
      SevenPolyCert.hE1_det SevenPolyCert.hE2 SevenPolyCert.hE3 SevenPolyCert.hBinom
      hk hL_close hM_close (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hT8_dvd_7k : ∀ {q : S₂}, C₂ ((7 : ℤ_[7]) ^ k) ^ 8 ∣ q →
      C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣ q := by
    intro q hq
    have hpow : C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣ C₂ ((7 : ℤ_[7]) ^ k) ^ 8 := by
      rw [← map_pow, ← pow_mul]
      exact map_dvd C₂ (pow_dvd_pow _ (by omega))
    exact dvd_trans hpow hq
  have hT8_dvd_7k2 : ∀ {q : S₂}, C₂ ((7 : ℤ_[7]) ^ k) ^ 8 ∣ q →
      C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣ q := by
    intro q hq
    have hpow : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣ C₂ ((7 : ℤ_[7]) ^ k) ^ 8 := by
      rw [← map_pow, ← pow_mul]
      exact map_dvd C₂ (pow_dvd_pow _ (by omega))
    exact dvd_trans hpow hq
  have hT8_dvd_7k1 : ∀ {q : S₂}, C₂ ((7 : ℤ_[7]) ^ k) ^ 8 ∣ q →
      C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣ q := fun hq ↦
    dvd_trans (map_dvd C₂ (pow_dvd_pow _ (by omega))) (hT8_dvd_7k2 hq)
  have hInd_div_2 : ∀ i : Fin 25,
      C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣ poly27Eval P₂ V₀_2 (indRowIdx i) := by
    intro i
    let idx := indRowIdx i
    have hne16 : idx.1 ≠ 16 := by dsimp only [idx, indRowIdx]; split_ifs <;> dsimp <;> omega
    have hne18 : idx.1 ≠ 18 := by dsimp only [idx, indRowIdx]; split_ifs <;> dsimp <;> omega
    by_cases h1 : idx.1 < 8 ∨ 24 ≤ idx.1
    · exact hT8_dvd_7k (hE1_2 idx h1)
    · by_cases h2 : idx.1 < 16
      · have h8 : 8 ≤ idx.1 := by omega
        have ha : C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣
            (poly27Eval P₂ V₀_2 idx + C₂ dL * V₀_2 ⟨idx.1 + 2, by omega⟩) :=
          hT8_dvd_7k (hE2_2 idx h8 h2)
        have hb : C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣ C₂ dL * V₀_2 ⟨idx.1 + 2, by omega⟩ := by
          have hm := mul_dvd_mul (map_dvd C₂ hL_close) (hV₀_dvd ⟨idx.1 + 2, by omega⟩)
          rwa [← map_mul, ← pow_add, show 6 * k + k = 7 * k by omega] at hm
        simpa only [add_sub_cancel_right] using dvd_sub ha hb
      · have h16 : 16 ≤ idx.1 := by omega
        have h24 : idx.1 < 24 := by omega
        have ha : C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣
            (poly27Eval P₂ V₀_2 idx + C₂ dM * V₀_2 ⟨idx.1 + 3, by omega⟩) :=
          hT8_dvd_7k (hE3_ind_2 idx h16 h24 hne16 hne18)
        have hb : C₂ ((7 : ℤ_[7]) ^ (7 * k)) ∣ C₂ dM * V₀_2 ⟨idx.1 + 3, by omega⟩ := by
          have hm := mul_dvd_mul (map_dvd C₂ hM_close) (hV₀_dvd ⟨idx.1 + 3, by omega⟩)
          rwa [← map_mul, ← pow_add, show 6 * k + k = 7 * k by omega] at hm
        simpa only [add_sub_cancel_right] using dvd_sub ha hb
  have hV19_2 : V₀_2 ⟨19, by omega⟩ = x₀_2 := V0Poly2_19 ζ r k
  have hV21_2 : V₀_2 ⟨21, by omega⟩ = x₁_2 := V0Poly2_21 ζ r k
  have hV10_2 : C₂ ((7 : ℤ_[7]) ^ k) ^ 4 ∣ (V₀_2 ⟨10, by omega⟩ + x₀_2) :=
    V0Poly2_10_approx ζ r k
  have hV12_2 := U12_eval_approx (C₂ ζ) (C₂ r) x₀_2 x₁_2 (C₂ Dinv7) (C₂ ((7 : ℤ_[7]) ^ k))
    (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hL0_2 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
      ((poly27Eval P₂ V₀_2 ⟨16, by omega⟩ - poly27Eval P₂ V₀_2 ⟨8, by omega⟩ -
          C₂ half0 * poly27Eval P₂ V₀_2 ⟨0, by omega⟩) -
        C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0_2 - X0_2 ^ 4 * X1_2 ^ 3)) := by
    have hS7_u : IsUnit (s7Scale : S₂) := by simpa using isUnit_S7_padic7.map C₂
    obtain ⟨uS7, huS7⟩ := hS7_u
    suffices hmul : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        (s7Scale : S₂) *
          ((poly27Eval P₂ V₀_2 ⟨16, by omega⟩ - poly27Eval P₂ V₀_2 ⟨8, by omega⟩ -
              C₂ half0 * poly27Eval P₂ V₀_2 ⟨0, by omega⟩) -
            C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0_2 - X0_2 ^ 4 * X1_2 ^ 3)) by
      obtain ⟨q, hq⟩ := hmul
      refine ⟨↑uS7⁻¹ * q, ?_⟩
      have h1 := congrArg (fun z ↦ (↑uS7⁻¹ : S₂) * z) hq
      rw [← huS7, ← mul_assoc, Units.inv_mul, one_mul] at h1
      rw [h1]; ring
    have ha16 := hT8_dvd_7k2 h16_2
    have ha8 := dvd_mul_of_dvd_right (hT8_dvd_7k2 (hE2_2 ⟨8, by omega⟩ (by dsimp; omega)
      (by dsimp; omega))) (s7Scale : S₂)
    have ha0 := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (hT8_dvd_7k2 (hE1_2 ⟨0, by omega⟩ (Or.inl (by dsimp; omega))))
        (C₂ half0))
      (s7Scale : S₂)
    have hc16_16 : (7 : ℤ_[7]) ^ 2 ∣ SevenPolyCert.c1616.eval ζ r := by
      exact (toZModPow_eq_zero_iff_dvd (p := 7) 2 _).mp (by
        rw [K4Int.map_eval, hζ49, hr49]
        exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.1)
    have hc16_43 : (7 : ℤ_[7]) ^ 2 ∣
        (144 * SevenPolyCert.c1643.eval ζ r + 7 * (s7Scale : ℤ_[7])) := by
      exact (toZModPow_eq_zero_iff_dvd (p := 7) 2 _).mp (by
        rw [map_add, map_mul, map_mul, map_ofNat, map_ofNat, map_intCast, K4Int.map_eval,
          hζ49, hr49]
        exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.1)
    have hdLM : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ (dL + dM + 7 * (7 : ℤ_[7]) ^ (6 * k)) := by
      have hsum := dvd_add hdL_shift hdM_shift
      convert hsum using 1; ring
    have hterm1 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        144 * C₂ (SevenPolyCert.c1616.eval ζ r) * x₀_2 * x₁_2 ^ 6 := by
      have hpow : x₀_2 * x₁_2 ^ 6 = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 * X1_2 ^ 6) := by
        simp only [x₀_2, x₁_2, mul_pow, ← map_pow, ← pow_mul]
        calc C₂ ((7 : ℤ_[7]) ^ k) * X0_2 * (C₂ ((7 : ℤ_[7]) ^ (k * 6)) * X1_2 ^ 6)
            = (C₂ ((7 : ℤ_[7]) ^ k) * C₂ ((7 : ℤ_[7]) ^ (k * 6))) * (X0_2 * X1_2 ^ 6) := by ring
          _ = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 * X1_2 ^ 6) := by
                rw [← map_mul, ← pow_add]; congr 3; omega
      rw [mul_assoc, mul_assoc, hpow]
      have h1 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
          C₂ (SevenPolyCert.c1616.eval ζ r) * C₂ ((7 : ℤ_[7]) ^ (7 * k)) := by
        have := mul_dvd_mul (map_dvd C₂ hc16_16) (dvd_refl (C₂ ((7 : ℤ_[7]) ^ (7 * k))))
        rwa [← map_mul, ← pow_add, add_comm 2 (7 * k)] at this
      rw [show 144 * (C₂ (SevenPolyCert.c1616.eval ζ r) * (C₂ ((7 : ℤ_[7]) ^ (7 * k)) *
        (X0_2 * X1_2 ^ 6))) = (C₂ (SevenPolyCert.c1616.eval ζ r) * C₂ ((7 : ℤ_[7]) ^ (7 * k))) *
          (144 * (X0_2 * X1_2 ^ 6)) by ring]
      exact dvd_mul_of_dvd_left h1 _
    have hterm2 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        (144 * C₂ (SevenPolyCert.c1643.eval ζ r) * x₀_2 ^ 4 * x₁_2 ^ 3 +
          (s7Scale : S₂) * C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0_2 ^ 4 * X1_2 ^ 3)) := by
      have hpow : x₀_2 ^ 4 * x₁_2 ^ 3 = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 4 * X1_2 ^ 3) := by
        simp only [x₀_2, x₁_2, mul_pow, ← map_pow, ← pow_mul]
        calc C₂ ((7 : ℤ_[7]) ^ (k * 4)) * X0_2 ^ 4 * (C₂ ((7 : ℤ_[7]) ^ (k * 3)) * X1_2 ^ 3)
            = (C₂ ((7 : ℤ_[7]) ^ (k * 4)) * C₂ ((7 : ℤ_[7]) ^ (k * 3))) *
                (X0_2 ^ 4 * X1_2 ^ 3) := by ring
          _ = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 4 * X1_2 ^ 3) := by
                rw [← map_mul, ← pow_add]; congr 3; omega
      have hS7c : (s7Scale : S₂) = C₂ (s7Scale : ℤ_[7]) := (map_intCast C₂ s7Scale).symm
      have hfac :
          144 * C₂ (SevenPolyCert.c1643.eval ζ r) * x₀_2 ^ 4 * x₁_2 ^ 3 +
            (s7Scale : S₂) * C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0_2 ^ 4 * X1_2 ^ 3) =
          C₂ ((144 * SevenPolyCert.c1643.eval ζ r + 7 * (s7Scale : ℤ_[7])) *
            (7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 4 * X1_2 ^ 3) := by
        rw [mul_assoc (144 * C₂ _), hpow, hS7c]
        simp only [map_mul, map_add, map_ofNat, pow_succ]
        ring
      rw [hfac]
      refine dvd_mul_of_dvd_left ?_ _
      rw [map_mul]
      have := mul_dvd_mul (map_dvd C₂ hc16_43) (dvd_refl (C₂ ((7 : ℤ_[7]) ^ (7 * k))))
      rwa [← map_mul, ← pow_add, add_comm 2 (7 * k)] at this
    have hterm3 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        ((s7Scale : S₂) * C₂ dL * (V₀_2 ⟨10, by omega⟩ + x₀_2)) := by
      have h1 := mul_dvd_mul (map_dvd C₂ hL_close) hV10_2
      rw [← map_pow C₂, ← pow_mul, ← map_mul, ← pow_add] at h1
      have h2 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣ C₂ ((7 : ℤ_[7]) ^ (6 * k + k * 4)) :=
        map_dvd C₂ (pow_dvd_pow _ (by omega))
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_trans h2 h1) _
    have hterm4 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        ((s7Scale : S₂) * (C₂ (dL + dM) * x₀_2 + C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * X0_2)) := by
      have hfac : C₂ (dL + dM) * x₀_2 + C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * X0_2 =
          C₂ ((dL + dM + 7 * (7 : ℤ_[7]) ^ (6 * k)) * (7 : ℤ_[7]) ^ k) * X0_2 := by
        simp only [x₀_2, map_mul, map_add, map_ofNat]
        have h7 : (7 : ℤ_[7]) ^ (7 * k + 1) = 7 * (7 : ℤ_[7]) ^ (6 * k) * (7 : ℤ_[7]) ^ k := by
          rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
        rw [h7, map_mul, map_mul, map_ofNat]; ring
      rw [hfac]
      refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
      rw [map_mul]
      exact dvd_mul_of_dvd_left (map_dvd C₂ hdLM) _
    have hdecomp :
        (s7Scale : S₂) *
          ((poly27Eval P₂ V₀_2 ⟨16, by omega⟩ - poly27Eval P₂ V₀_2 ⟨8, by omega⟩ -
              C₂ half0 * poly27Eval P₂ V₀_2 ⟨0, by omega⟩) -
            C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0_2 - X0_2 ^ 4 * X1_2 ^ 3)) =
        ((s7Scale : S₂) * poly27Eval P₂ V₀_2 ⟨16, by omega⟩ -
          (144 * C₂ (SevenPolyCert.c1616.eval ζ r) * x₀_2 * x₁_2 ^ 6 +
            144 * C₂ (SevenPolyCert.c1643.eval ζ r) * x₀_2 ^ 4 * x₁_2 ^ 3 -
            (s7Scale : S₂) * C₂ dM * V₀_2 ⟨19, by omega⟩)) -
        (s7Scale : S₂) * (poly27Eval P₂ V₀_2 ⟨8, by omega⟩ + C₂ dL * V₀_2 ⟨10, by omega⟩) -
        (s7Scale : S₂) * (C₂ half0 * poly27Eval P₂ V₀_2 ⟨0, by omega⟩) +
        144 * C₂ (SevenPolyCert.c1616.eval ζ r) * x₀_2 * x₁_2 ^ 6 +
        (144 * C₂ (SevenPolyCert.c1643.eval ζ r) * x₀_2 ^ 4 * x₁_2 ^ 3 +
          (s7Scale : S₂) * C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * (X0_2 ^ 4 * X1_2 ^ 3)) +
        (s7Scale : S₂) * C₂ dL * (V₀_2 ⟨10, by omega⟩ + x₀_2) -
        (s7Scale : S₂) * (C₂ (dL + dM) * x₀_2 + C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) * X0_2) := by
      rw [hV19_2, map_add]; ring
    rw [hdecomp]
    exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub ha16 ha8) ha0) hterm1) hterm2)
      hterm3) hterm4
  have hL1_2 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
      ((poly27Eval P₂ V₀_2 ⟨18, by omega⟩ - poly27Eval P₂ V₀_2 ⟨2, by omega⟩ +
          C₂ M_inf * poly27Eval P₂ V₀_2 ⟨10, by omega⟩) -
        C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2 - X1_2)) := by
    have hS7_u : IsUnit (s7Scale : S₂) := by simpa using isUnit_S7_padic7.map C₂
    obtain ⟨uS7, huS7⟩ := hS7_u
    suffices hmul : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        (s7Scale : S₂) *
          ((poly27Eval P₂ V₀_2 ⟨18, by omega⟩ - poly27Eval P₂ V₀_2 ⟨2, by omega⟩ +
              C₂ M_inf * poly27Eval P₂ V₀_2 ⟨10, by omega⟩) -
            C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2 - X1_2)) by
      obtain ⟨q, hq⟩ := hmul
      refine ⟨↑uS7⁻¹ * q, ?_⟩
      have h1 := congrArg (fun z ↦ (↑uS7⁻¹ : S₂) * z) hq
      rw [← huS7, ← mul_assoc, Units.inv_mul, one_mul] at h1
      rw [h1]; ring
    have ha18 := hT8_dvd_7k1 h18_2
    have ha2 := dvd_mul_of_dvd_right (hT8_dvd_7k1 (hE1_2 ⟨2, by omega⟩ (Or.inl (by dsimp; omega))))
      (s7Scale : S₂)
    have ha10 := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (hT8_dvd_7k1 (hE2_2 ⟨10, by omega⟩ (by dsimp; omega)
        (by dsimp; omega))) (C₂ M_inf))
      (s7Scale : S₂)
    have hc18_34 : (7 : ℤ_[7]) ∣ SevenPolyCert.c1834.eval ζ r := by
      rw [← pow_one (7 : ℤ_[7])]
      exact (toZModPow_eq_zero_iff_dvd (p := 7) 1 _).mp (by
        rw [K4Int.map_eval, hζmod, hrmod]
        exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hc18_61 : (7 : ℤ_[7]) ∣ (576 * SevenPolyCert.c1861.eval ζ r - (s7Scale : ℤ_[7])) := by
      rw [← pow_one (7 : ℤ_[7])]
      exact (toZModPow_eq_zero_iff_dvd (p := 7) 1 _).mp (by
        rw [map_sub, map_mul, map_ofNat, map_intCast, K4Int.map_eval, hζmod, hrmod]
        exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    let u12 : ℤ_[7] := Dinv7 * K4Int.eval ζ r ⟨77760, 103680, 0, -25920⟩
    have hu12_mod1 : PadicInt.toZModPow 1 u12 = 4 := by
      have hDmod : PadicInt.toZModPow 1 Dinv7 * (SevenPolyCert.dScale : ZMod (7 ^ 1)) = 1 := by
        have := congrArg (PadicInt.toZModPow 1) Dinv7_mul
        simpa [map_mul, map_natCast, map_one] using this
      have hD5 : (SevenPolyCert.dScale : ZMod (7 ^ 1)) = 5 :=
        mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hD5] at hDmod
      have hDinv3 : PadicInt.toZModPow 1 Dinv7 = 3 := by
        have h35 : (3 : ZMod (7 ^ 1)) * 5 = 1 :=
          mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have := congrArg (fun x ↦ (3 : ZMod (7 ^ 1)) * x) hDmod
        rw [mul_left_comm, h35, mul_one, mul_one] at this; exact this
      simp only [u12, map_mul, hDinv3, K4Int.map_eval, hζmod, hrmod]
      exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcoeff_lin : (7 : ℤ_[7]) ∣ (M_inf * 9 * u12 - 2 + 1) := by
      rw [← pow_one (7 : ℤ_[7])]
      exact (toZModPow_eq_zero_iff_dvd (p := 7) 1 _).mp (by
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one, hM_mod1, hu12_mod1]
        exact mod7_basic_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hlin_dvd : (7 : ℤ_[7]) ^ (6 * k + 1) ∣
        (-M_inf * dL * u12 - dM + (7 : ℤ_[7]) ^ (6 * k)) := by
      have h1 : (7 : ℤ_[7]) ^ (6 * k + 1) ∣ (dL + 9 * (7 : ℤ_[7]) ^ (6 * k)) :=
        dvd_trans (pow_dvd_pow _ (by omega)) hdL_shift
      have h2 : (7 : ℤ_[7]) ^ (6 * k + 1) ∣ (dM - 2 * (7 : ℤ_[7]) ^ (6 * k)) :=
        dvd_trans (pow_dvd_pow _ (by omega)) hdM_shift
      have h3 : (7 : ℤ_[7]) ^ (6 * k + 1) ∣
          (M_inf * 9 * u12 - 2 + 1) * (7 : ℤ_[7]) ^ (6 * k) := by
        rw [pow_succ']
        exact mul_dvd_mul hcoeff_lin (dvd_refl _)
      have hdecomp : -M_inf * dL * u12 - dM + (7 : ℤ_[7]) ^ (6 * k) =
          -M_inf * u12 * (dL + 9 * (7 : ℤ_[7]) ^ (6 * k)) -
            (dM - 2 * (7 : ℤ_[7]) ^ (6 * k)) +
            (M_inf * 9 * u12 - 2 + 1) * (7 : ℤ_[7]) ^ (6 * k) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h1 _) h2) h3
    have hterm1 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        192 * C₂ (SevenPolyCert.c1834.eval ζ r) * x₀_2 ^ 3 * x₁_2 ^ 4 := by
      have hpow : x₀_2 ^ 3 * x₁_2 ^ 4 = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 3 * X1_2 ^ 4) := by
        simp only [x₀_2, x₁_2, mul_pow, ← map_pow, ← pow_mul]
        calc C₂ ((7 : ℤ_[7]) ^ (k * 3)) * X0_2 ^ 3 * (C₂ ((7 : ℤ_[7]) ^ (k * 4)) * X1_2 ^ 4)
            = (C₂ ((7 : ℤ_[7]) ^ (k * 3)) * C₂ ((7 : ℤ_[7]) ^ (k * 4))) *
                (X0_2 ^ 3 * X1_2 ^ 4) := by ring
          _ = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 3 * X1_2 ^ 4) := by
                rw [← map_mul, ← pow_add]; congr 3; omega
      rw [mul_assoc, mul_assoc, hpow]
      have h1 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
          C₂ (SevenPolyCert.c1834.eval ζ r) * C₂ ((7 : ℤ_[7]) ^ (7 * k)) := by
        have := mul_dvd_mul (map_dvd C₂ hc18_34) (dvd_refl (C₂ ((7 : ℤ_[7]) ^ (7 * k))))
        rwa [← map_mul, ← pow_succ'] at this
      rw [show 192 * (C₂ (SevenPolyCert.c1834.eval ζ r) * (C₂ ((7 : ℤ_[7]) ^ (7 * k)) *
        (X0_2 ^ 3 * X1_2 ^ 4))) =
          (C₂ (SevenPolyCert.c1834.eval ζ r) * C₂ ((7 : ℤ_[7]) ^ (7 * k))) *
            (192 * (X0_2 ^ 3 * X1_2 ^ 4)) by ring]
      exact dvd_mul_of_dvd_left h1 _
    have hterm2 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        (576 * C₂ (SevenPolyCert.c1861.eval ζ r) * x₀_2 ^ 6 * x₁_2 -
          (s7Scale : S₂) * C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2)) := by
      have hpow : x₀_2 ^ 6 * x₁_2 = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2) := by
        simp only [x₀_2, x₁_2, mul_pow, ← map_pow, ← pow_mul]
        calc C₂ ((7 : ℤ_[7]) ^ (k * 6)) * X0_2 ^ 6 * (C₂ ((7 : ℤ_[7]) ^ k) * X1_2)
            = (C₂ ((7 : ℤ_[7]) ^ (k * 6)) * C₂ ((7 : ℤ_[7]) ^ k)) * (X0_2 ^ 6 * X1_2) := by ring
          _ = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2) := by
                rw [← map_mul, ← pow_add]; congr 3; omega
      have hS7c : (s7Scale : S₂) = C₂ (s7Scale : ℤ_[7]) := (map_intCast C₂ s7Scale).symm
      have hfac : 576 * C₂ (SevenPolyCert.c1861.eval ζ r) * x₀_2 ^ 6 * x₁_2 -
            (s7Scale : S₂) * C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2) =
          C₂ ((576 * SevenPolyCert.c1861.eval ζ r - (s7Scale : ℤ_[7])) *
            (7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2) := by
        rw [mul_assoc (576 * C₂ _), hpow, hS7c]
        simp only [map_mul, map_sub, map_ofNat]
        ring
      rw [hfac]
      refine dvd_mul_of_dvd_left ?_ _
      rw [map_mul]
      have := mul_dvd_mul (map_dvd C₂ hc18_61) (dvd_refl (C₂ ((7 : ℤ_[7]) ^ (7 * k))))
      rwa [← map_mul, ← pow_succ'] at this
    have hterm3 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        ((s7Scale : S₂) * C₂ M_inf * C₂ dL * (V₀_2 ⟨12, by omega⟩ - C₂ u12 * x₁_2)) := by
      have hV12' : C₂ ((7 : ℤ_[7]) ^ k) ^ 4 ∣ (V₀_2 ⟨12, by omega⟩ - C₂ u12 * x₁_2) := by
        have hu12c : C₂ u12 = C₂ Dinv7 * K4Int.eval (C₂ ζ) (C₂ r) ⟨77760, 103680, 0, -25920⟩ := by
          rw [map_mul, K4Int.map_eval]
        rw [hu12c]
        exact hV12_2
      have h1 := mul_dvd_mul (map_dvd C₂ hL_close) hV12'
      rw [← map_pow C₂, ← pow_mul, ← map_mul, ← pow_add] at h1
      have h2 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣ C₂ ((7 : ℤ_[7]) ^ (6 * k + k * 4)) :=
        map_dvd C₂ (pow_dvd_pow _ (by omega))
      rw [mul_assoc, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_trans h2 h1) _) _
    have hterm4 : C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        ((s7Scale : S₂) * (C₂ (-M_inf * dL * u12 - dM) * x₁_2 +
          C₂ ((7 : ℤ_[7]) ^ (7 * k)) * X1_2)) := by
      have hfac : C₂ (-M_inf * dL * u12 - dM) * x₁_2 + C₂ ((7 : ℤ_[7]) ^ (7 * k)) * X1_2 =
          C₂ ((-M_inf * dL * u12 - dM + (7 : ℤ_[7]) ^ (6 * k)) * (7 : ℤ_[7]) ^ k) * X1_2 := by
        simp only [x₁_2, map_mul, map_add]
        have h7 : (7 : ℤ_[7]) ^ (7 * k) = (7 : ℤ_[7]) ^ (6 * k) * (7 : ℤ_[7]) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [h7, map_mul]; ring
      rw [hfac]
      refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
      rw [map_mul]
      have h1 := mul_dvd_mul (map_dvd C₂ hlin_dvd) (dvd_refl (C₂ ((7 : ℤ_[7]) ^ k)))
      rwa [← map_mul, ← pow_add, show 6 * k + 1 + k = 7 * k + 1 by omega] at h1
    have hdecomp :
        (s7Scale : S₂) *
          ((poly27Eval P₂ V₀_2 ⟨18, by omega⟩ - poly27Eval P₂ V₀_2 ⟨2, by omega⟩ +
              C₂ M_inf * poly27Eval P₂ V₀_2 ⟨10, by omega⟩) -
            C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2 - X1_2)) =
        ((s7Scale : S₂) * poly27Eval P₂ V₀_2 ⟨18, by omega⟩ -
          (192 * C₂ (SevenPolyCert.c1834.eval ζ r) * x₀_2 ^ 3 * x₁_2 ^ 4 +
            576 * C₂ (SevenPolyCert.c1861.eval ζ r) * x₀_2 ^ 6 * x₁_2 -
            (s7Scale : S₂) * C₂ dM * V₀_2 ⟨21, by omega⟩)) -
        (s7Scale : S₂) * poly27Eval P₂ V₀_2 ⟨2, by omega⟩ +
        (s7Scale : S₂) *
          (C₂ M_inf * (poly27Eval P₂ V₀_2 ⟨10, by omega⟩ + C₂ dL * V₀_2 ⟨12, by omega⟩)) +
        192 * C₂ (SevenPolyCert.c1834.eval ζ r) * x₀_2 ^ 3 * x₁_2 ^ 4 +
        (576 * C₂ (SevenPolyCert.c1861.eval ζ r) * x₀_2 ^ 6 * x₁_2 -
          (s7Scale : S₂) * C₂ ((7 : ℤ_[7]) ^ (7 * k)) * (X0_2 ^ 6 * X1_2)) -
        (s7Scale : S₂) * C₂ M_inf * C₂ dL * (V₀_2 ⟨12, by omega⟩ - C₂ u12 * x₁_2) +
        (s7Scale : S₂) * (C₂ (-M_inf * dL * u12 - dM) * x₁_2 +
          C₂ ((7 : ℤ_[7]) ^ (7 * k)) * X1_2) := by
      rw [hV21_2]
      simp only [map_sub, map_mul, map_neg]
      ring
    rw [hdecomp]
    exact dvd_add (dvd_sub (dvd_add (dvd_add (dvd_add (dvd_sub ha18 ha2) ha10) hterm1) hterm2)
      hterm3) hterm4
  exact ⟨hV₀_dvd, hInd_div_2, hL0_2, hL1_2⟩

end Collision.D3.Proof
