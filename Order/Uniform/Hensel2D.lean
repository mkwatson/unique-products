module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

/-!
# Two-Variable Hensel's Lemma over `ℤ_p`

We prove a purely algebraic two-variable Hensel lifting theorem for pairs of bivariate polynomials
`F₁, F₂ ∈ MvPolynomial (Fin 2) ℤ_[p]`, using only `p`-adic divisibility and `IsAdicComplete` on
`ℤ_[p]`.

The statement handles both the unramified case (`r = 0, s = 1`: unit Jacobian determinant modulo
`p`, used for odd primes) and the ramified `2`-adic case (`r = 1, s = 3`: `v₂(det J) = 1` and
`v₂(Fᵢ) ≥ 3`, used for `p = 2`).
-/

@[expose] public section

namespace Collision.Uniform

open MvPolynomial

section PadicHelpers

variable {p : ℕ} [Fact p.Prime]

/-- `PadicInt.toZModPow n x = 0` iff `(p : ℤ_[p]) ^ n ∣ x`. -/
theorem toZModPow_eq_zero_iff_dvd (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- If `(p : ℤ_[p]) ^ n ∣ x` for every `n`, then `x = 0`. -/
theorem padicInt_eq_zero_of_forall_pow_dvd {x : ℤ_[p]}
    (hx : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  rw [map_zero, toZModPow_eq_zero_iff_dvd]
  exact hx n

/-- Any sequence `x : ℕ → ℤ_[p]` with `(p : ℤ_[p]) ^ n ∣ x (n + 1) - x n` has a `p`-adic limit
`L : ℤ_[p]` satisfying `(p : ℤ_[p]) ^ n ∣ L - x n` for every `n`. -/
theorem padicInt_limit_of_pow_dvd (x : ℕ → ℤ_[p])
    (hx : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ (x (n + 1) - x n)) :
    ∃ L : ℤ_[p], ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ (L - x n) := by
  have hle : ∀ {m n : ℕ}, m ≤ n → (p : ℤ_[p]) ^ m ∣ (x m - x n) := by
    intro m n hmn
    induction hmn with
    | refl => simp
    | @step k hmk ih =>
      have h1 : x m - x (k + 1) = (x m - x k) - (x (k + 1) - x k) := by ring
      rw [h1]
      exact dvd_sub ih (dvd_trans (pow_dvd_pow (p : ℤ_[p]) hmk) (hx k))
  have hprec : ∀ {m n : ℕ}, m ≤ n →
      x m ≡ x n [SMOD ((IsLocalRing.maximalIdeal ℤ_[p]) ^ m • (⊤ : Submodule ℤ_[p] ℤ_[p]))] := by
    intro m n hmn
    simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hle hmn
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p]) x hprec
  refine ⟨L, fun n ↦ ?_⟩
  have hLn := hL n
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
    PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hLn
  have : L - x n = -(x n - L) := by ring
  rw [this]
  exact dvd_neg.mpr hLn

/-- Adding a multiple of `p` to a unit in `ℤ_[p]` yields a unit. -/
theorem padicInt_isUnit_add_p_mul {u : ℤ_[p]} (hu : IsUnit u) (v : ℤ_[p]) :
    IsUnit (u + (p : ℤ_[p]) * v) := by
  by_contra hnu
  have hdvd : (p : ℤ_[p]) ∣ u + (p : ℤ_[p]) * v :=
    (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hnu)
  have hu_dvd : (p : ℤ_[p]) ∣ u := by
    have : u = (u + (p : ℤ_[p]) * v) - (p : ℤ_[p]) * v := by ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have : ¬ IsUnit u :=
    PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd u).mpr hu_dvd)
  exact this hu

/-- An element of `ℤ_[p]` is a unit iff its reduction modulo `p` is nonzero. -/
theorem padicInt_isUnit_iff_toZMod_ne_zero (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← not_iff_not, not_not, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]

/-- For `n ≥ 1`, `1 + p ^ n * y` is a unit in `ℤ_[p]`. -/
theorem padicInt_isUnit_one_add_pow {n : ℕ} (hn : 1 ≤ n) (y : ℤ_[p]) :
    IsUnit (1 + (p : ℤ_[p]) ^ n * y) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', mul_assoc]
  exact padicInt_isUnit_add_p_mul isUnit_one _

end PadicHelpers

section MvPolyTaylor

variable {R : Type*} [CommRing R]

/-- Evaluate a bivariate polynomial `F : MvPolynomial (Fin 2) R` at `(t, c)`. -/
noncomputable def eval2 (F : MvPolynomial (Fin 2) R) (t c : R) : R :=
  MvPolynomial.eval ![t, c] F

@[simp]
theorem eval2_zero (t c : R) : eval2 (0 : MvPolynomial (Fin 2) R) t c = 0 := by
  simp [eval2]

@[simp]
theorem eval2_one (t c : R) : eval2 (1 : MvPolynomial (Fin 2) R) t c = 1 := by
  simp [eval2]

@[simp]
theorem eval2_ofNat (n : ℕ) [n.AtLeastTwo] (t c : R) :
    eval2 (OfNat.ofNat n : MvPolynomial (Fin 2) R) t c = OfNat.ofNat n := by
  simp [eval2]

@[simp]
theorem eval2_two (t c : R) :
    eval2 (2 : MvPolynomial (Fin 2) R) t c = 2 := by
  simp [eval2]

@[simp]
theorem pderiv_ofNat (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : MvPolynomial (Fin 2) R) = 0 := by
  rw [← map_ofNat C n, pderiv_C]

@[simp]
theorem pderiv_two (i : Fin 2) :
    pderiv i (2 : MvPolynomial (Fin 2) R) = 0 := by
  rw [← map_ofNat C 2, pderiv_C]

@[simp]
theorem eval2_C (a t c : R) : eval2 (C a) t c = a := by
  simp [eval2]

@[simp]
theorem eval2_X0 (t c : R) : eval2 (X (0 : Fin 2)) t c = t := by
  simp [eval2]

@[simp]
theorem eval2_X1 (t c : R) : eval2 (X (1 : Fin 2)) t c = c := by
  simp [eval2]

@[simp]
theorem eval2_add (F G : MvPolynomial (Fin 2) R) (t c : R) :
    eval2 (F + G) t c = eval2 F t c + eval2 G t c := by
  simp [eval2]

@[simp]
theorem eval2_sub (F G : MvPolynomial (Fin 2) R) (t c : R) :
    eval2 (F - G) t c = eval2 F t c - eval2 G t c := by
  simp [eval2]

@[simp]
theorem eval2_mul (F G : MvPolynomial (Fin 2) R) (t c : R) :
    eval2 (F * G) t c = eval2 F t c * eval2 G t c := by
  simp [eval2]

@[simp]
theorem eval2_pow (F : MvPolynomial (Fin 2) R) (n : ℕ) (t c : R) :
    eval2 (F ^ n) t c = (eval2 F t c) ^ n := by
  simp [eval2]

/-- Lipschitz divisibility for bivariate polynomials: if `d ∣ h` and `d ∣ k`, then
`d ∣ eval2 F (t + h) (c + k) - eval2 F t c`. -/
theorem eval2_sub_dvd (F : MvPolynomial (Fin 2) R) {d t c h k : R}
    (hh : d ∣ h) (hk : d ∣ k) :
    d ∣ (eval2 F (t + h) (c + k) - eval2 F t c) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q ihP ihQ =>
    have : eval2 (P + Q) (t + h) (c + k) - eval2 (P + Q) t c =
        (eval2 P (t + h) (c + k) - eval2 P t c) +
        (eval2 Q (t + h) (c + k) - eval2 Q t c) := by simp; ring
    rw [this]
    exact dvd_add ihP ihQ
  | mul_X P i ihP =>
    fin_cases i <;> dsimp only
    · have : eval2 (P * X 0) (t + h) (c + k) - eval2 (P * X 0) t c =
          (eval2 P (t + h) (c + k) - eval2 P t c) * (t + h) + eval2 P t c * h := by
        simp; ring
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, this]
      exact dvd_add (dvd_mul_of_dvd_left ihP _) (dvd_mul_of_dvd_right hh _)
    · have : eval2 (P * X 1) (t + h) (c + k) - eval2 (P * X 1) t c =
          (eval2 P (t + h) (c + k) - eval2 P t c) * (c + k) + eval2 P t c * k := by
        simp; ring
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, this]
      exact dvd_add (dvd_mul_of_dvd_left ihP _) (dvd_mul_of_dvd_right hk _)

/-- Second-order Taylor divisibility for bivariate polynomials: if `d ∣ h` and `d ∣ k`, then `d ^ 2`
divides the linear Taylor remainder of `eval2 F (t + h) (c + k)`. -/
theorem eval2_taylor_dvd (F : MvPolynomial (Fin 2) R) {d t c h k : R}
    (hh : d ∣ h) (hk : d ∣ k) :
    d ^ 2 ∣ (eval2 F (t + h) (c + k) - eval2 F t c -
      eval2 (pderiv 0 F) t c * h - eval2 (pderiv 1 F) t c * k) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add P Q ihP ihQ =>
    have hsplit :
        eval2 (P + Q) (t + h) (c + k) - eval2 (P + Q) t c -
          eval2 (pderiv 0 (P + Q)) t c * h - eval2 (pderiv 1 (P + Q)) t c * k =
        (eval2 P (t + h) (c + k) - eval2 P t c -
          eval2 (pderiv 0 P) t c * h - eval2 (pderiv 1 P) t c * k) +
        (eval2 Q (t + h) (c + k) - eval2 Q t c -
          eval2 (pderiv 0 Q) t c * h - eval2 (pderiv 1 Q) t c * k) := by
      simp [map_add]; ring
    rw [hsplit]
    exact dvd_add ihP ihQ
  | mul_X P i ihP =>
    have hdiff : d ∣ (eval2 P (t + h) (c + k) - eval2 P t c) := eval2_sub_dvd P hh hk
    fin_cases i <;> dsimp only
    · have hp0 : pderiv (0 : Fin 2) (P * X 0) = pderiv 0 P * X 0 + P := by
        simp; ring
      have hp1 : pderiv (1 : Fin 2) (P * X 0) = pderiv 1 P * X 0 := by
        simp; ring
      have hsplit :
          eval2 (P * X 0) (t + h) (c + k) - eval2 (P * X 0) t c -
            eval2 (pderiv 0 (P * X 0)) t c * h - eval2 (pderiv 1 (P * X 0)) t c * k =
          (eval2 P (t + h) (c + k) - eval2 P t c -
            eval2 (pderiv 0 P) t c * h - eval2 (pderiv 1 P) t c * k) * t +
          (eval2 P (t + h) (c + k) - eval2 P t c) * h := by
        rw [hp0, hp1]
        simp only [eval2_mul, eval2_add, eval2_X0]
        ring
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ihP t) (by rw [sq]; exact mul_dvd_mul hdiff hh)
    · have hp0 : pderiv (0 : Fin 2) (P * X 1) = pderiv 0 P * X 1 := by
        simp; ring
      have hp1 : pderiv (1 : Fin 2) (P * X 1) = pderiv 1 P * X 1 + P := by
        simp; ring
      have hsplit :
          eval2 (P * X 1) (t + h) (c + k) - eval2 (P * X 1) t c -
            eval2 (pderiv 0 (P * X 1)) t c * h - eval2 (pderiv 1 (P * X 1)) t c * k =
          (eval2 P (t + h) (c + k) - eval2 P t c -
            eval2 (pderiv 0 P) t c * h - eval2 (pderiv 1 P) t c * k) * c +
          (eval2 P (t + h) (c + k) - eval2 P t c) * k := by
        rw [hp0, hp1]
        simp only [eval2_mul, eval2_add, eval2_X1]
        ring
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ihP c) (by rw [sq]; exact mul_dvd_mul hdiff hk)

end MvPolyTaylor

section Hensel2D

variable {p : ℕ} [Fact p.Prime]

/-- The Jacobian determinant of `(F₁, F₂)` as a bivariate polynomial. -/
noncomputable def jacobianDet {R : Type*} [CommRing R]
    (F₁ F₂ : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv 0 F₁ * pderiv 1 F₂ - pderiv 1 F₁ * pderiv 0 F₂

/-- **General Two-Variable Hensel's Lemma over `ℤ_p`.**
Given `F₁, F₂ ∈ MvPolynomial (Fin 2) ℤ_[p]`, an initial point `(t₀, c₀)`, and integers `r, s`
with `2 * r + 1 ≤ s` such that `p ^ s ∣ F₁(t₀, c₀)`, `p ^ s ∣ F₂(t₀, c₀)`, and
`det J(t₀, c₀) = p ^ r * u₀` with `u₀` a unit in `ℤ_[p]`, there exists an exact solution
`(t, c) ∈ ℤ_[p] × ℤ_[p]` with `F₁(t, c) = 0`, `F₂(t, c) = 0`, `p ^ (s - r) ∣ (t - t₀)`, and
`p ^ (s - r) ∣ (c - c₀)`. -/
theorem hensel_2d (F₁ F₂ : MvPolynomial (Fin 2) ℤ_[p])
    (t₀ c₀ : ℤ_[p]) (r s : ℕ) (hrs : 2 * r + 1 ≤ s)
    (hF₁ : (p : ℤ_[p]) ^ s ∣ eval2 F₁ t₀ c₀)
    (hF₂ : (p : ℤ_[p]) ^ s ∣ eval2 F₂ t₀ c₀)
    (hJ : ∃ u₀ : ℤ_[p]ˣ, eval2 (jacobianDet F₁ F₂) t₀ c₀ = (p : ℤ_[p]) ^ r * (u₀ : ℤ_[p])) :
    ∃ t c : ℤ_[p],
      eval2 F₁ t c = 0 ∧
      eval2 F₂ t c = 0 ∧
      (p : ℤ_[p]) ^ (s - r) ∣ (t - t₀) ∧
      (p : ℤ_[p]) ^ (s - r) ∣ (c - c₀) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hJ
  let Inv (n : ℕ) (tc : ℤ_[p] × ℤ_[p]) : Prop :=
    (p : ℤ_[p]) ^ (s + n) ∣ eval2 F₁ tc.1 tc.2 ∧
    (p : ℤ_[p]) ^ (s + n) ∣ eval2 F₂ tc.1 tc.2 ∧
    (p : ℤ_[p]) ^ (s - r) ∣ (tc.1 - t₀) ∧
    (p : ℤ_[p]) ^ (s - r) ∣ (tc.2 - c₀)
  have hstep : ∀ (n : ℕ) (tc : ℤ_[p] × ℤ_[p]), Inv n tc →
      ∃ tc' : ℤ_[p] × ℤ_[p], Inv (n + 1) tc' ∧
        (p : ℤ_[p]) ^ (s + n - r) ∣ (tc'.1 - tc.1) ∧
        (p : ℤ_[p]) ^ (s + n - r) ∣ (tc'.2 - tc.2) := by
    intro n ⟨t, c⟩ ⟨h1, h2, hdt, hdc⟩
    -- Step 1: Jacobian determinant at `(t, c)` is still `p ^ r * u` for a unit `u`.
    have hsr : r + 1 ≤ s - r := by omega
    have hJdiff : (p : ℤ_[p]) ^ (r + 1) ∣
        (eval2 (jacobianDet F₁ F₂) t c - eval2 (jacobianDet F₁ F₂) t₀ c₀) := by
      have ht' : (p : ℤ_[p]) ^ (r + 1) ∣ (t - t₀) :=
        dvd_trans (pow_dvd_pow (p : ℤ_[p]) hsr) hdt
      have hc' : (p : ℤ_[p]) ^ (r + 1) ∣ (c - c₀) :=
        dvd_trans (pow_dvd_pow (p : ℤ_[p]) hsr) hdc
      have hsub := eval2_sub_dvd (jacobianDet F₁ F₂) (t := t₀) (c := c₀) ht' hc'
      simpa [add_sub_cancel] using hsub
    obtain ⟨w, hw⟩ := hJdiff
    have hJtc : eval2 (jacobianDet F₁ F₂) t c =
        (p : ℤ_[p]) ^ r * ((u₀ : ℤ_[p]) + (p : ℤ_[p]) * w) := by
      have : eval2 (jacobianDet F₁ F₂) t c =
          eval2 (jacobianDet F₁ F₂) t₀ c₀ + (p : ℤ_[p]) ^ (r + 1) * w := by
        linear_combination hw
      rw [this, hu₀, pow_succ]
      ring
    have hu_unit : IsUnit ((u₀ : ℤ_[p]) + (p : ℤ_[p]) * w) :=
      padicInt_isUnit_add_p_mul u₀.isUnit w
    obtain ⟨u, hu⟩ := hu_unit
    -- Step 2: Solve the linearized system `J(t, c) * (h, k) = -(F₁(t, c), F₂(t, c))`.
    obtain ⟨y₁, hy₁⟩ := h1
    obtain ⟨y₂, hy₂⟩ := h2
    let a := eval2 (pderiv 0 F₁) t c
    let b := eval2 (pderiv 1 F₁) t c
    let d := eval2 (pderiv 0 F₂) t c
    let e := eval2 (pderiv 1 F₂) t c
    have hdet : a * e - b * d = (p : ℤ_[p]) ^ r * (u : ℤ_[p]) := by
      simpa [a, b, d, e, jacobianDet, hu] using hJtc
    let scale : ℤ_[p] := (p : ℤ_[p]) ^ (s + n - r) * (u⁻¹ : ℤ_[p]ˣ)
    let h : ℤ_[p] := -scale * (e * y₁ - b * y₂)
    let k : ℤ_[p] := -scale * (-d * y₁ + a * y₂)
    have hscale_det : scale * (a * e - b * d) = (p : ℤ_[p]) ^ (s + n) := by
      rw [hdet]
      dsimp [scale]
      have hexp : s + n - r + r = s + n := by omega
      calc
        (p : ℤ_[p]) ^ (s + n - r) * ↑u⁻¹ * ((p : ℤ_[p]) ^ r * ↑u)
            = ((p : ℤ_[p]) ^ (s + n - r) * (p : ℤ_[p]) ^ r) * ((u⁻¹ : ℤ_[p]ˣ) * u : ℤ_[p]ˣ) := by
                push_cast; ring
        _ = (p : ℤ_[p]) ^ (s + n) * 1 := by rw [← pow_add, hexp, inv_mul_cancel]; rfl
        _ = (p : ℤ_[p]) ^ (s + n) := mul_one _
    have hlin1 : eval2 F₁ t c + a * h + b * k = 0 := by
      have h1 : a * h + b * k = -(scale * (a * e - b * d)) * y₁ := by
        dsimp [h, k]; ring
      rw [hy₁, add_assoc, h1, hscale_det]
      ring
    have hlin2 : eval2 F₂ t c + d * h + e * k = 0 := by
      have h2 : d * h + e * k = -(scale * (a * e - b * d)) * y₂ := by
        dsimp [h, k]; ring
      rw [hy₂, add_assoc, h2, hscale_det]
      ring
    have hh_dvd : (p : ℤ_[p]) ^ (s + n - r) ∣ h := by
      refine ⟨-((u⁻¹ : ℤ_[p]ˣ) * (e * y₁ - b * y₂)), ?_⟩
      dsimp [h, scale]; ring
    have hk_dvd : (p : ℤ_[p]) ^ (s + n - r) ∣ k := by
      refine ⟨-((u⁻¹ : ℤ_[p]ˣ) * (-d * y₁ + a * y₂)), ?_⟩
      dsimp [k, scale]; ring
    -- Step 3: Quadratic Taylor remainder gives divisibility by `p ^ (s + n + 1)`.
    have hexp2 : s + (n + 1) ≤ 2 * (s + n - r) := by omega
    have hrem1 : (p : ℤ_[p]) ^ (s + (n + 1)) ∣ eval2 F₁ (t + h) (c + k) := by
      have htay := eval2_taylor_dvd F₁ (t := t) (c := c) hh_dvd hk_dvd
      have hsq : ((p : ℤ_[p]) ^ (s + n - r)) ^ 2 = (p : ℤ_[p]) ^ (2 * (s + n - r)) := by
        rw [← pow_mul, mul_comm]
      rw [hsq] at htay
      have heq : eval2 F₁ (t + h) (c + k) - eval2 F₁ t c -
          eval2 (pderiv 0 F₁) t c * h - eval2 (pderiv 1 F₁) t c * k =
          eval2 F₁ (t + h) (c + k) := by
        dsimp [a, b] at hlin1
        linear_combination -hlin1
      rw [heq] at htay
      exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) hexp2) htay
    have hrem2 : (p : ℤ_[p]) ^ (s + (n + 1)) ∣ eval2 F₂ (t + h) (c + k) := by
      have htay := eval2_taylor_dvd F₂ (t := t) (c := c) hh_dvd hk_dvd
      have hsq : ((p : ℤ_[p]) ^ (s + n - r)) ^ 2 = (p : ℤ_[p]) ^ (2 * (s + n - r)) := by
        rw [← pow_mul, mul_comm]
      rw [hsq] at htay
      have heq : eval2 F₂ (t + h) (c + k) - eval2 F₂ t c -
          eval2 (pderiv 0 F₂) t c * h - eval2 (pderiv 1 F₂) t c * k =
          eval2 F₂ (t + h) (c + k) := by
        dsimp [d, e] at hlin2
        linear_combination -hlin2
      rw [heq] at htay
      exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) hexp2) htay
    have hsr_le : s - r ≤ s + n - r := by omega
    refine ⟨(t + h, c + k), ⟨hrem1, hrem2, ?_, ?_⟩, ?_, ?_⟩
    · have : t + h - t₀ = (t - t₀) + h := by ring
      rw [this]
      exact dvd_add hdt (dvd_trans (pow_dvd_pow (p : ℤ_[p]) hsr_le) hh_dvd)
    · have : c + k - c₀ = (c - c₀) + k := by ring
      rw [this]
      exact dvd_add hdc (dvd_trans (pow_dvd_pow (p : ℤ_[p]) hsr_le) hk_dvd)
    · simpa [add_sub_cancel_left] using hh_dvd
    · simpa [add_sub_cancel_left] using hk_dvd
  -- Build the Newton sequence by recursion.
  have hbase : Inv 0 (t₀, c₀) := ⟨by simpa using hF₁, by simpa using hF₂, by simp, by simp⟩
  let seq : ∀ n : ℕ, { tc : ℤ_[p] × ℤ_[p] // Inv n tc } :=
    Nat.rec ⟨(t₀, c₀), hbase⟩ fun n prev ↦
      ⟨Classical.choose (hstep n prev.1 prev.2),
        (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩
  have hseq_diff : ∀ n : ℕ,
      (p : ℤ_[p]) ^ n ∣ ((seq (n + 1)).1.1 - (seq n).1.1) ∧
      (p : ℤ_[p]) ^ n ∣ ((seq (n + 1)).1.2 - (seq n).1.2) := by
    intro n
    have hspec := Classical.choose_spec (hstep n (seq n).1 (seq n).2)
    have hle : n ≤ s + n - r := by omega
    exact ⟨dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) hspec.2.1,
           dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) hspec.2.2⟩
  obtain ⟨t, ht⟩ := padicInt_limit_of_pow_dvd (fun n ↦ (seq n).1.1) (fun n ↦ (hseq_diff n).1)
  obtain ⟨c, hc⟩ := padicInt_limit_of_pow_dvd (fun n ↦ (seq n).1.2) (fun n ↦ (hseq_diff n).2)
  refine ⟨t, c, ?_, ?_, ?_, ?_⟩
  · apply padicInt_eq_zero_of_forall_pow_dvd
    intro n
    have hsub := eval2_sub_dvd F₁ (t := (seq n).1.1) (c := (seq n).1.2) (ht n) (hc n)
    have h1 : (p : ℤ_[p]) ^ n ∣ eval2 F₁ (seq n).1.1 (seq n).1.2 :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s + n)) (seq n).2.1
    have hsum : eval2 F₁ t c =
        (eval2 F₁ ((seq n).1.1 + (t - (seq n).1.1)) ((seq n).1.2 + (c - (seq n).1.2)) -
          eval2 F₁ (seq n).1.1 (seq n).1.2) + eval2 F₁ (seq n).1.1 (seq n).1.2 := by
      simp [add_sub_cancel]
    rw [hsum]
    exact dvd_add hsub h1
  · apply padicInt_eq_zero_of_forall_pow_dvd
    intro n
    have hsub := eval2_sub_dvd F₂ (t := (seq n).1.1) (c := (seq n).1.2) (ht n) (hc n)
    have h2 : (p : ℤ_[p]) ^ n ∣ eval2 F₂ (seq n).1.1 (seq n).1.2 :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s + n)) (seq n).2.2.1
    have hsum : eval2 F₂ t c =
        (eval2 F₂ ((seq n).1.1 + (t - (seq n).1.1)) ((seq n).1.2 + (c - (seq n).1.2)) -
          eval2 F₂ (seq n).1.1 (seq n).1.2) + eval2 F₂ (seq n).1.1 (seq n).1.2 := by
      simp [add_sub_cancel]
    rw [hsum]
    exact dvd_add hsub h2
  · have h1 := ht (s - r)
    have h2 := (seq (s - r)).2.2.2.1
    have : t - t₀ = (t - (seq (s - r)).1.1) + ((seq (s - r)).1.1 - t₀) := by ring
    rw [this]
    exact dvd_add h1 h2
  · have h1 := hc (s - r)
    have h2 := (seq (s - r)).2.2.2.2
    have : c - c₀ = (c - (seq (s - r)).1.2) + ((seq (s - r)).1.2 - c₀) := by ring
    rw [this]
    exact dvd_add h1 h2

/-- Dividing an integer bivariate polynomial by `m : ℤ` when every coefficient is divisible
by `m`. -/
theorem mvPoly_exists_div_C {m : ℤ} (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.map (Int.castRingHom (ZMod m.natAbs)) P = 0) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, P = C m * Q := by
  classical
  have hdvd : ∀ s : Fin 2 →₀ ℕ, m ∣ P.coeff s := by
    intro s
    have h0 := congrArg (fun f ↦ f.coeff s) hP
    rw [coeff_map, eq_intCast] at h0
    have h0' : ((P.coeff s : ℤ) : ZMod m.natAbs) = 0 := by
      simpa using h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
    exact Int.natAbs_dvd.mp h0'
  let Q : MvPolynomial (Fin 2) ℤ :=
    ∑ s ∈ P.support, monomial s (P.coeff s / m)
  refine ⟨Q, ?_⟩
  ext s
  rw [coeff_C_mul]
  dsimp [Q]
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hs
  · exact (Int.mul_ediv_cancel' (hdvd s)).symm
  · rw [notMem_support_iff.mp hs, mul_zero]

/-- If `P ≡ C (d ^ k) * R (mod d ^ (k + l))` as polynomials in `MvPolynomial (Fin 2) ℤ` with
`d > 0`, then `P = C (d ^ k) * Q` for a polynomial `Q` satisfying `Q ≡ R (mod d ^ l)`. -/
theorem mvPoly_factor_and_mod {d : ℕ} (hd : 0 < d) (k l : ℕ)
    (P R : MvPolynomial (Fin 2) ℤ)
    (hcongr : MvPolynomial.map (Int.castRingHom (ZMod (d ^ (k + l)))) P =
      MvPolynomial.map (Int.castRingHom (ZMod (d ^ (k + l)))) (C ((d : ℤ) ^ k) * R)) :
    ∃ Q : MvPolynomial (Fin 2) ℤ,
      P = C ((d : ℤ) ^ k) * Q ∧
      MvPolynomial.map (Int.castRingHom (ZMod (d ^ l))) Q =
        MvPolynomial.map (Int.castRingHom (ZMod (d ^ l))) R := by
  have hdvd_kl : d ^ k ∣ d ^ (k + l) := pow_dvd_pow d (Nat.le_add_right k l)
  have hP0 : MvPolynomial.map (Int.castRingHom (ZMod (((d : ℤ) ^ k).natAbs))) P = 0 := by
    have hnat : ((d : ℤ) ^ k).natAbs = d ^ k := by
      rw [← Nat.cast_pow, Int.natAbs_natCast]
    rw [hnat]
    have hcomp : (ZMod.castHom hdvd_kl (ZMod (d ^ k))).comp
        (Int.castRingHom (ZMod (d ^ (k + l)))) = Int.castRingHom (ZMod (d ^ k)) :=
      RingHom.ext_int _ _
    rw [← hcomp, ← map_map, hcongr, map_map, hcomp, map_mul, map_C]
    have h0 : (Int.castRingHom (ZMod (d ^ k))) ((d : ℤ) ^ k) = 0 := by
      change (((d : ℤ) ^ k : ℤ) : ZMod (d ^ k)) = 0
      rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
    rw [h0, map_zero, zero_mul]
  obtain ⟨Q, hQ⟩ := mvPoly_exists_div_C P hP0
  refine ⟨Q, hQ, ?_⟩
  ext s
  rw [coeff_map, coeff_map]
  have hcoeff := congrArg (fun f ↦ f.coeff s) hcongr
  rw [hQ, coeff_map, coeff_map, coeff_C_mul, coeff_C_mul] at hcoeff
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hcoeff ⊢
  have hsub : (((d : ℤ) ^ k * (Q.coeff s - R.coeff s) : ℤ) : ZMod (d ^ (k + l))) = 0 := by
    push_cast
    linear_combination hcoeff
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hdvd : ((d ^ l : ℕ) : ℤ) ∣ (Q.coeff s - R.coeff s) := by
    rw [Nat.cast_pow, pow_add] at hsub
    have hdk_ne : ((d : ℤ) ^ k) ≠ 0 := pow_ne_zero k (by positivity)
    exact (mul_dvd_mul_iff_left hdk_ne).mp (by simpa [Nat.cast_pow] using hsub)
  have h0 : ((Q.coeff s - R.coeff s : ℤ) : ZMod (d ^ l)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at h0
  exact sub_eq_zero.mp h0

end Hensel2D

end Collision.Uniform
end
