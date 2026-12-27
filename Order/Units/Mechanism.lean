/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Denominator-Cancelling Mechanisms

We isolate the ring-theoretic cores of both known constructions of nontrivial integral units
(O'Neill-Astra 2026 and Bartholdi-Mikhailov 2026) in their noncommutative forms:

* `Units.commutator_mem_ideal_pow`: congruence subgroups `1 + I^r` of a two-sided ideal `I`
  gain exponent under commutators.
* `Units.conjugation_debt_implies_twoSided_le_left`: clearing conjugation debt `C J C⁻¹ ⊆ O`
  for a nonzero two-sided ideal `J` forces a nonzero two-sided ideal inside `O · C`.
* `Units.twisted_commutator_unit`: Bartholdi-Mikhailov's twisted-unitary commutator
  `α = 1 + β ξ†` works without assuming centrality of `ν = ξ† ξ`.
-/

@[expose] public section

namespace Units

private lemma ideal_pow_mul_mem_right {O : Type*} [Ring O] (I : Ideal O) [I.IsTwoSided] :
    ∀ (n : ℕ) {x : O}, x ∈ I ^ n → ∀ r : O, x * r ∈ I ^ n := by
  intro n
  induction n with
  | zero =>
    intro x _ r
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    intro x hx r
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (Ideal.IsTwoSided.mul_mem_of_left r hb)
    · intro a b ha hb
      rw [add_mul]
      exact Ideal.add_mem _ ha hb

private lemma ideal_pow_mul_mem_add {O : Type*} [Ring O] (I : Ideal O) [I.IsTwoSided] :
    ∀ {a b : ℕ} {x y : O}, x ∈ I ^ a → y ∈ I ^ b → x * y ∈ I ^ (a + b) := by
  intro a b
  induction b with
  | zero =>
    intro x y hx _
    rw [add_zero]
    exact ideal_pow_mul_mem_right I a hx y
  | succ b ih =>
    intro x y hx hy
    rw [Submodule.pow_succ] at hy
    rw [← Nat.add_assoc, Submodule.pow_succ]
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro u hu v hv
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (ih hx hu) hv
    · intro u v hu hv
      rw [mul_add]
      exact Ideal.add_mem _ hu hv

/-- **Noncommutative Commutator Gain Lemma (O'Neill-Astra mechanism).**
For any ring `O` and any two-sided ideal `I` of `O`, if units `X, Y : Oˣ` satisfy
`X ≡ 1 (mod I^r)` and `Y ≡ 1 (mod I^s)`, then `[X, Y] = X Y X⁻¹ Y⁻¹` and its inverse both lie
in `1 + I^{r+s}`. -/
theorem commutator_mem_ideal_pow {O : Type*} [Ring O] (I : Ideal O) [I.IsTwoSided]
    {r s : ℕ} {X Y : Oˣ}
    (hX : X.val - 1 ∈ I ^ r) (hY : Y.val - 1 ∈ I ^ s) :
    (X * Y * X⁻¹ * Y⁻¹).val - 1 ∈ I ^ (r + s) ∧
      (X * Y * X⁻¹ * Y⁻¹).inv - 1 ∈ I ^ (r + s) := by
  have hcomm : ∀ {A B : Oˣ} {a b : ℕ},
      (A.val - 1 ∈ I ^ a) → (B.val - 1 ∈ I ^ b) →
      (A * B * A⁻¹ * B⁻¹).val - 1 ∈ I ^ (a + b) := by
    intro A B a b hA hB
    have hdiff : A.val * B.val - B.val * A.val ∈ I ^ (a + b) := by
      have hid : A.val * B.val - B.val * A.val =
          (A.val - 1) * (B.val - 1) - (B.val - 1) * (A.val - 1) := by
        noncomm_ring
      rw [hid]
      refine Ideal.sub_mem _ (ideal_pow_mul_mem_add I hA hB) ?_
      rw [add_comm a b]
      exact ideal_pow_mul_mem_add I hB hA
    have hmul : (A * B * A⁻¹ * B⁻¹).val - 1 =
        (A.val * B.val - B.val * A.val) * (A.inv * B.inv) := by
      simp only [Units.val_mul]
      have hB' : B.val * A.val * A.inv * B.inv = 1 := by
        rw [mul_assoc B.val A.val A.inv, A.val_inv, mul_one, B.val_inv]
      calc
        A.val * B.val * A.inv * B.inv - 1
            = A.val * B.val * A.inv * B.inv - B.val * A.val * A.inv * B.inv := by rw [hB']
        _ = (A.val * B.val - B.val * A.val) * (A.inv * B.inv) := by noncomm_ring
    rw [hmul]
    exact ideal_pow_mul_mem_right I (a + b) hdiff (A.inv * B.inv)
  refine ⟨hcomm hX hY, ?_⟩
  have hinv : (X * Y * X⁻¹ * Y⁻¹)⁻¹ = Y * X * Y⁻¹ * X⁻¹ := by
    group
  have hval : (X * Y * X⁻¹ * Y⁻¹).inv = (Y * X * Y⁻¹ * X⁻¹).val := by
    change ((X * Y * X⁻¹ * Y⁻¹)⁻¹ : Oˣ).val = _
    rw [hinv]
  rw [hval, add_comm]
  exact hcomm hY hX

/-- **Conjugation Debt Forces a Two-Sided Ideal Core.**
In a domain `D` with subring `O`, if `C : Dˣ` lies in `O` and conjugates a nonzero two-sided
ideal `J` of `O` into `O`, then `O · C · J` is a nonzero two-sided ideal of `O` contained in
the principal left ideal `O · C`. -/
theorem conjugation_debt_implies_twoSided_le_left {D : Type*} [Ring D] [NoZeroDivisors D]
    (O : Subring D) {C : Dˣ} (hC : C.val ∈ O)
    (J : Ideal O) [J.IsTwoSided] (hJ : J ≠ ⊥)
    (hdebt : ∀ x : O, x ∈ J → C.val * (x : D) * C.inv ∈ O) :
    ∃ J' : TwoSidedIdeal O, J' ≠ ⊥ ∧
      ∀ y ∈ J', ∃ r : O, r * ⟨C.val, hC⟩ = y := by
  let c : O := ⟨C.val, hC⟩
  have hx_ex : ∃ x : O, x ∈ J ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hJ (le_antisymm (fun x hx => by simp [h x hx]) bot_le)
  rcases hx_ex with ⟨x₀, hx₀J, hx₀ne⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    have hC0 : C.val = 0 := congrArg Subtype.val h0
    have h01 : (0 : D) = 1 := by simpa [hC0] using C.val_inv
    apply hx₀ne
    ext
    calc
      (x₀ : D) = (x₀ : D) * 1 := (mul_one _).symm
      _ = (x₀ : D) * 0 := by rw [← h01]
      _ = 0 := mul_zero _
  let S : Set O := { z : O | ∃ x : O, x ∈ J ∧ z = c * x }
  let L : Ideal O := Ideal.span S
  have hL_right : ∀ {y : O}, y ∈ L → ∀ b : O, y * b ∈ L := by
    intro y hy b
    refine Submodule.span_induction (s := S) (p := fun z _ => z * b ∈ L) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨x, hxJ, rfl⟩
      apply Ideal.subset_span
      exact ⟨x * b, Ideal.IsTwoSided.mul_mem_of_left b hxJ, by rw [mul_assoc]⟩
    · rw [zero_mul]; exact L.zero_mem
    · intro x₁ x₂ _ _ h₁ h₂; rw [add_mul]; exact L.add_mem h₁ h₂
    · intro a z _ hz
      change (a * z) * b ∈ L
      rw [mul_assoc]
      exact L.mul_mem_left a hz
  have : L.IsTwoSided := { mul_mem_of_left := fun {y} b hy => hL_right hy b }
  let J' : TwoSidedIdeal O := Ideal.toTwoSided L
  refine ⟨J', ?_, ?_⟩
  · intro hbot
    have hmem : c * x₀ ∈ J' := by
      rw [Ideal.mem_toTwoSided]
      exact Ideal.subset_span ⟨x₀, hx₀J, rfl⟩
    rw [hbot] at hmem
    have hzero : c * x₀ = 0 := by simpa using hmem
    have hD : C.val * (x₀ : D) = 0 := congrArg Subtype.val hzero
    rcases mul_eq_zero.mp hD with hC0 | hxD0
    · exact hc_ne (Subtype.ext hC0)
    · exact hx₀ne (Subtype.ext hxD0)
  · intro y hy
    rw [Ideal.mem_toTwoSided] at hy
    refine Submodule.span_induction (s := S) (p := fun z _ => ∃ r : O, r * c = z) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨x, hxJ, rfl⟩
      refine ⟨⟨C.val * (x : D) * C.inv, hdebt x hxJ⟩, ?_⟩
      ext
      simp only [Subring.coe_mul, c, mul_assoc, C.inv_val, mul_one]
    · exact ⟨0, zero_mul c⟩
    · intro x₁ x₂ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      exact ⟨r₁ + r₂, by rw [add_mul, hr₁, hr₂]⟩
    · intro a z _ ⟨r, hr⟩
      exact ⟨a * r, by change (a * r) * c = a * z; rw [mul_assoc, hr]⟩

/-- **Noncommutative Bartholdi-Mikhailov Twisted-Unitary Lemma.**
Let `R` be a domain with an anti-involution `star` (`StarRing R`) and a ring automorphism
`τ : R ≃+* R` commuting with `star`. If `ξ ≠ 0` has `τ`-invariant norm `ν = star ξ * ξ`
(not necessarily central) and `τ ξ - ξ = β * ν`, then `α = 1 + β * star ξ` satisfies
`α * ξ = τ ξ` and `star α * α = 1`. -/
theorem twisted_commutator_unit {R : Type*} [Ring R] [NoZeroDivisors R] [StarRing R]
    (τ : R ≃+* R) (hcomm : ∀ x : R, star (τ x) = τ (star x))
    {ξ β : R} (hξ : ξ ≠ 0)
    (hinv : τ (star ξ * ξ) = star ξ * ξ)
    (hcong : τ ξ - ξ = β * (star ξ * ξ)) :
    let α : R := 1 + β * star ξ
    α * ξ = τ ξ ∧ star α * α = 1 := by
  intro α
  have hαξ : α * ξ = τ ξ := by
    dsimp [α]
    rw [add_mul, one_mul, mul_assoc, ← hcong, add_sub_cancel]
  refine ⟨hαξ, ?_⟩
  have hstar_ne : star ξ ≠ 0 := by
    intro h0
    apply hξ
    simpa [h0] using (star_star ξ).symm
  have hprod : star ξ * (star α * α * ξ) = star ξ * (1 * ξ) := by
    calc
      star ξ * (star α * α * ξ)
          = (star ξ * star α) * (α * ξ) := by simp only [mul_assoc]
      _ = star (α * ξ) * (α * ξ) := by rw [star_mul]
      _ = star (τ ξ) * τ ξ := by rw [hαξ]
      _ = τ (star ξ) * τ ξ := by rw [hcomm]
      _ = τ (star ξ * ξ) := (map_mul τ (star ξ) ξ).symm
      _ = star ξ * ξ := hinv
      _ = star ξ * (1 * ξ) := by rw [one_mul]
  have hmid : star α * α * ξ = 1 * ξ := by
    have hzero : star ξ * (star α * α * ξ - 1 * ξ) = 0 := by
      rw [mul_sub, hprod, sub_self]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd h1 hstar_ne
    · exact sub_eq_zero.mp h2
  have hzero2 : (star α * α - 1) * ξ = 0 := by
    rw [sub_mul, hmid, one_mul, sub_self]
  rcases mul_eq_zero.mp hzero2 with h1 | h2
  · exact sub_eq_zero.mp h1
  · exact absurd h2 hξ

end Units
