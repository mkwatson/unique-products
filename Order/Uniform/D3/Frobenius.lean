/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.CubicRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Existence and Uniqueness of Frobenius Lifts and Teichmüller Units (Theorem 2)

We prove purely algebraic Hensel lifting theorems on `CubicPadicInt p c₀ c₁` for both the
defining cubic polynomial `X³ + c₁ X + c₀` and cyclotomic polynomials `X ^ N - 1`, and deduce:
- Existence and uniqueness of the Frobenius lift `σ` for all four models (`p = 7, 5, 3, 2`).
- Existence of the primitive cube root of unity `ζ ∈ ℤ_[7]` (`ζ² + ζ + 1 = 0`, `ζ ≡ 4 (mod 7)`)
  and the explicit diagonal formula `σ ⟨a₀, a₁, a₂⟩ = ⟨a₀, ζ * a₁, ζ² * a₂⟩` at `p = 7`.
- Existence and Frobenius equivariance (`σ ω = ω ^ p`) of Teichmüller units `ω` of order
  `p² + p + 1` in `CubicPadicInt p c₀ c₁` for `p = 5, 3, 2`.
-/

@[expose] public section

namespace Collision.D3.Proof

section CubicHensel

variable {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}

/-- Hensel's lemma for the defining cubic `P(x) = x³ + c₁ x + c₀` in `CubicPadicInt p c₀ c₁`:
given an approximate root `r₀` modulo `p` with derivative inverse `inv₀` modulo `p`, there exists
a unique exact root `r` congruent to `r₀` modulo `p`. -/
theorem existsUnique_cubic_root_of_mod_p (r₀ inv₀ : CubicPadicInt p c₀ c₁)
    (hroot : CubicDvd 1 (r₀ ^ 3 + CubicRing.ofBase c₁ * r₀ + CubicRing.ofBase c₀))
    (hinv : CubicDvd 1 ((3 * r₀ ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1)) :
    ∃! r : CubicPadicInt p c₀ c₁,
      r ^ 3 + CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀ = 0 ∧ CubicDvd 1 (r - r₀) := by
  let P : CubicPadicInt p c₀ c₁ → CubicPadicInt p c₀ c₁ :=
    fun x ↦ x ^ 3 + CubicRing.ofBase c₁ * x + CubicRing.ofBase c₀
  let P' : CubicPadicInt p c₀ c₁ → CubicPadicInt p c₀ c₁ :=
    fun x ↦ 3 * x ^ 2 + CubicRing.ofBase c₁
  let seq : ℕ → CubicPadicInt p c₀ c₁ :=
    Nat.rec r₀ fun _ prev ↦ prev - P prev * inv₀
  have hseq_prop : ∀ n : ℕ, CubicDvd (n + 1) (P (seq n)) ∧ CubicDvd 1 (seq n - r₀) := by
    intro n
    induction n with
    | zero => exact ⟨hroot, by simpa [seq] using cubicDvd_zero 1⟩
    | succ n ih =>
      obtain ⟨hPn, hmod⟩ := ih
      let δ := -(P (seq n) * inv₀)
      have hδ : CubicDvd (n + 1) δ := cubicDvd_neg (cubicDvd_mul_right hPn inv₀)
      have hstep_eq : seq (n + 1) = seq n + δ := by
        change seq n - P (seq n) * inv₀ = seq n + -(P (seq n) * inv₀)
        rw [sub_eq_add_neg]
      have hmod' : CubicDvd 1 (seq (n + 1) - r₀) := by
        rw [hstep_eq, show seq n + δ - r₀ = (seq n - r₀) + δ by ring]
        exact cubicDvd_add hmod (cubicDvd_mono (by omega) hδ)
      have hP'mod : CubicDvd 1 (P' (seq n) * inv₀ - 1) := by
        have hdiff : P' (seq n) * inv₀ - 1 =
            (P' r₀ * inv₀ - 1) + 3 * (seq n - r₀) * (seq n + r₀) * inv₀ := by
          simp only [P']; ring
        rw [hdiff]
        exact cubicDvd_add hinv
          (cubicDvd_mul_right (cubicDvd_mul_right (cubicDvd_mul_left _ hmod) _) _)
      have hTaylor : P (seq (n + 1)) =
          P (seq n) * (1 - P' (seq n) * inv₀) + 3 * seq n * (δ * δ) + δ * (δ * δ) := by
        rw [hstep_eq]
        simp only [P, P', δ]
        ring
      have hterm1 : CubicDvd (n + 2) (P (seq n) * (1 - P' (seq n) * inv₀)) := by
        have hneg : CubicDvd 1 (1 - P' (seq n) * inv₀) := by
          simpa [neg_sub] using cubicDvd_neg hP'mod
        exact cubicDvd_mul (m := n + 1) (n := 1) hPn hneg
      have hδ2 : CubicDvd (n + 2) (δ * δ) :=
        cubicDvd_mono (by omega) (cubicDvd_mul hδ hδ)
      have hterm2 : CubicDvd (n + 2) (3 * seq n * (δ * δ)) := cubicDvd_mul_left _ hδ2
      have hterm3 : CubicDvd (n + 2) (δ * (δ * δ)) := cubicDvd_mul_left _ hδ2
      refine ⟨?_, hmod'⟩
      rw [hTaylor]
      exact cubicDvd_add (cubicDvd_add hterm1 hterm2) hterm3
  have hcauchy : ∀ n : ℕ, CubicDvd n (seq (n + 1) - seq n) := by
    intro n
    have : seq (n + 1) - seq n = -(P (seq n) * inv₀) := by
      change (seq n - P (seq n) * inv₀) - seq n = -(P (seq n) * inv₀)
      ring
    rw [this]
    exact cubicDvd_mono (by omega) (cubicDvd_neg (cubicDvd_mul_right (hseq_prop n).1 inv₀))
  obtain ⟨r, hr⟩ := cubicPadicInt_limit_of_cubicDvd seq hcauchy
  have hr_root : P r = 0 := by
    apply cubicPadicInt_eq_zero_of_forall_cubicDvd
    intro n
    have hdiff : P r - P (seq n) =
        (r - seq n) * (r ^ 2 + r * seq n + seq n ^ 2 + CubicRing.ofBase c₁) := by
      simp only [P]; ring
    have h1 : CubicDvd n (P r - P (seq n)) := by
      rw [hdiff]; exact cubicDvd_mul_right (hr n) _
    have h2 : CubicDvd n (P (seq n)) := cubicDvd_mono (by omega) (hseq_prop n).1
    simpa using cubicDvd_add h1 h2
  have hr_mod : CubicDvd 1 (r - r₀) := by
    have : r - r₀ = (r - seq 1) + (seq 1 - r₀) := by ring
    rw [this]
    exact cubicDvd_add (hr 1) (hseq_prop 1).2
  refine ⟨r, ⟨hr_root, hr_mod⟩, ?_⟩
  rintro y ⟨hy_root, hy_mod⟩
  suffices h0 : y - r = 0 from sub_eq_zero.mp h0
  apply cubicPadicInt_eq_zero_of_forall_cubicDvd
  intro n
  induction n with
  | zero =>
    rw [cubicDvd_iff_exists_smul]
    exact ⟨y - r, by simp⟩
  | succ n ih =>
    have hfact : (y - r) * (y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) = 0 := by
      have : (y - r) * (y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) = P y - P r := by
        simp only [P]; ring
      rw [this]
      dsimp only [P] at hr_root ⊢
      rw [hy_root, hr_root, sub_self]
    have hU : CubicDvd 1 ((y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1) := by
      have hdecomp : (y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1 =
          (P' r₀ * inv₀ - 1) +
          ((y - r₀) * (y + r₀ + r) + (r - r₀) * (2 * r₀ + r)) * inv₀ := by
        simp only [P']; ring
      rw [hdecomp]
      exact cubicDvd_add hinv
        (cubicDvd_mul_right
          (cubicDvd_add (cubicDvd_mul_right hy_mod _) (cubicDvd_mul_right hr_mod _)) _)
    have hid : y - r =
        -(y - r) * ((y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1) := by
      have hzero : (y - r) * ((y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) * inv₀) = 0 := by
        rw [← mul_assoc, hfact, zero_mul]
      calc y - r = (y - r) - (y - r) * ((y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) * inv₀) := by
              rw [hzero, sub_zero]
        _ = -(y - r) * ((y ^ 2 + y * r + r ^ 2 + CubicRing.ofBase c₁) * inv₀ - 1) := by ring
    rw [hid]
    exact cubicDvd_mul (cubicDvd_neg ih) hU

/-- Given a root `r` of `X³ + c₁ X + c₀ = 0` in `CubicPadicInt p c₀ c₁`, build the `ℤ_[p]`-linear
ring endomorphism sending `w ↦ r`. -/
noncomputable def cubicEndoOfRoot (r : CubicPadicInt p c₀ c₁)
    (hr : r ^ 3 + CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀ = 0) :
    CubicPadicInt p c₀ c₁ →+* CubicPadicInt p c₀ c₁ where
  toFun x := CubicRing.ofBase x.a₀ + CubicRing.ofBase x.a₁ * r + CubicRing.ofBase x.a₂ * r ^ 2
  map_zero' := by refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
  map_one' := by refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
  map_add' x y := by
    simp only [CubicRing.add_a₀, CubicRing.add_a₁, CubicRing.add_a₂]
    have hadd : ∀ a b : ℤ_[p],
        CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (a + b) =
          CubicRing.ofBase a + CubicRing.ofBase b := fun a b ↦ by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    rw [hadd, hadd, hadd]; ring
  map_mul' x y := by
    have hr3 : r ^ 3 = -(CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀) := by
      linear_combination hr
    have hr4 : r ^ 4 = -(CubicRing.ofBase c₁ * r ^ 2 + CubicRing.ofBase c₀ * r) := by
      calc r ^ 4 = r ^ 3 * r := by ring
        _ = -(CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀) * r := by rw [hr3]
        _ = -(CubicRing.ofBase c₁ * r ^ 2 + CubicRing.ofBase c₀ * r) := by ring
    have hmul : ∀ a b : ℤ_[p],
        CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (a * b) =
          CubicRing.ofBase a * CubicRing.ofBase b := fun a b ↦ by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    have hadd : ∀ a b : ℤ_[p],
        CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (a + b) =
          CubicRing.ofBase a + CubicRing.ofBase b := fun a b ↦ by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    have hsub : ∀ a b : ℤ_[p],
        CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (a - b) =
          CubicRing.ofBase a - CubicRing.ofBase b := fun a b ↦ by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    simp only [CubicRing.mul_a₀, CubicRing.mul_a₁, CubicRing.mul_a₂, hsub, hadd, hmul]
    linear_combination
      (CubicRing.ofBase x.a₁ * CubicRing.ofBase y.a₂ +
        CubicRing.ofBase x.a₂ * CubicRing.ofBase y.a₁) * (-hr3) +
      (CubicRing.ofBase x.a₂ * CubicRing.ofBase y.a₂) * (-hr4)

theorem cubicEndoOfRoot_ofBase (r : CubicPadicInt p c₀ c₁)
    (hr : r ^ 3 + CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀ = 0) (a : ℤ_[p]) :
    cubicEndoOfRoot r hr (CubicRing.ofBase a) = CubicRing.ofBase a := by
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicEndoOfRoot, CubicRing.ofBase]

theorem cubicEndoOfRoot_gen (r : CubicPadicInt p c₀ c₁)
    (hr : r ^ 3 + CubicRing.ofBase c₁ * r + CubicRing.ofBase c₀ = 0) :
    cubicEndoOfRoot r hr CubicRing.gen = r := by
  have h0 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (0 : ℤ_[p]) = 0 := rfl
  have h1 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (1 : ℤ_[p]) = 1 := rfl
  simp [cubicEndoOfRoot, CubicRing.gen, h0, h1]

omit [Fact p.Prime] in
/-- Characteristic `p` for `CubicRing (ZMod (p ^ 1))`. -/
theorem charP_cubicRing_zmod_pow_one (a₀ a₁ : ZMod (p ^ 1)) :
    CharP (CubicRing (ZMod (p ^ 1)) a₀ a₁) p := by
  constructor
  intro n
  have h1 : p ^ 1 = p := pow_one p
  have hcast : ∀ m : ℕ, (m : ZMod (p ^ 1)) = 0 ↔ p ∣ m := by
    intro m
    rw [ZMod.natCast_eq_zero_iff, h1]
  simp only [CubicRing.ext_iff, CubicRing.natCast_a₀, CubicRing.natCast_a₁, CubicRing.natCast_a₂,
    CubicRing.zero_a₀, CubicRing.zero_a₁, CubicRing.zero_a₂, and_true]
  exact hcast n

/-- Any `ℤ_[p]`-linear ring endomorphism `φ` with `φ(w) ≡ w^p (mod p)` satisfies
`φ(x) ≡ x^p (mod p)` for all `x : CubicPadicInt p c₀ c₁`. -/
theorem cubicDvd_endo_sub_pow (φ : CubicPadicInt p c₀ c₁ →+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ a : ℤ_[p], φ (CubicRing.ofBase a) = CubicRing.ofBase a)
    (hgen : CubicDvd 1 (φ CubicRing.gen - CubicRing.gen ^ p))
    (x : CubicPadicInt p c₀ c₁) :
    CubicDvd 1 (φ x - x ^ p) := by
  rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, sub_eq_zero]
  let _ : CharP (CubicRing (ZMod (p ^ 1)) (PadicInt.toZModPow 1 c₀)
      (PadicInt.toZModPow 1 c₁)) p := charP_cubicRing_zmod_pow_one _ _
  have hbase_p : ∀ a : ℤ_[p], (PadicInt.toZModPow 1 a) ^ p = PadicInt.toZModPow 1 a := by
    intro a
    have h1 : p ^ 1 = p := pow_one p
    have : ∀ z : ZMod (p ^ 1), z ^ p = z := by
      rw [h1]; exact fun z ↦ ZMod.pow_card z
    exact this _
  have hred_ofBase : ∀ a : ℤ_[p],
      (cubicToZModPow p c₀ c₁ 1 (CubicRing.ofBase a)) ^ p =
        cubicToZModPow p c₀ c₁ 1 (CubicRing.ofBase a) := by
    intro a
    have hof : cubicToZModPow p c₀ c₁ 1 (CubicRing.ofBase a) =
        CubicRing.ofBase (PadicInt.toZModPow 1 a) := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicToZModPow, CubicRing.map, CubicRing.ofBase]
    have hpow : ∀ n : ℕ,
        (CubicRing.ofBase (R := ZMod (p ^ 1)) (c₀ := PadicInt.toZModPow 1 c₀)
          (c₁ := PadicInt.toZModPow 1 c₁) (PadicInt.toZModPow 1 a)) ^ n =
        CubicRing.ofBase ((PadicInt.toZModPow 1 a) ^ n) := fun n ↦
      (map_pow (CubicRing.ofBaseHom (R := ZMod (p ^ 1))
        (c₀ := PadicInt.toZModPow 1 c₀) (c₁ := PadicInt.toZModPow 1 c₁)) _ n).symm
    rw [hof, hpow, hbase_p]
  have hred_gen : cubicToZModPow p c₀ c₁ 1 (φ CubicRing.gen) =
      (cubicToZModPow p c₀ c₁ 1 CubicRing.gen) ^ p := by
    have h := (cubicDvd_iff_toZModPow_eq_zero 1 _).mp hgen
    rw [map_sub, sub_eq_zero, map_pow] at h
    exact h
  conv_lhs => rw [cubicRing_decomp x]
  conv_rhs => rw [cubicRing_decomp x]
  simp only [map_add, map_mul, map_pow, hbase, hred_gen]
  rw [add_pow_char, add_pow_char, mul_pow, mul_pow, hred_ofBase, hred_ofBase, hred_ofBase,
    ← pow_mul, mul_comm p 2, pow_mul]

/-- General Frobenius lift construction and uniqueness theorem from 4 finite mod-`p` checks. -/
theorem existsUnique_frobeniusLift_of_mod_p (inv_w inv_wp : CubicPadicInt p c₀ c₁)
    (hroot_wp : CubicDvd 1
      (((CubicRing.gen : CubicPadicInt p c₀ c₁) ^ p) ^ 3 +
        CubicRing.ofBase c₁ * ((CubicRing.gen : CubicPadicInt p c₀ c₁) ^ p) + CubicRing.ofBase c₀))
    (hinv_wp : CubicDvd 1
      ((3 * ((CubicRing.gen : CubicPadicInt p c₀ c₁) ^ p) ^ 2 + CubicRing.ofBase c₁) * inv_wp - 1))
    (hinv_w : CubicDvd 1
      ((3 * (CubicRing.gen : CubicPadicInt p c₀ c₁) ^ 2 + CubicRing.ofBase c₁) * inv_w - 1))
    (hfrob3 : CubicDvd 1
      ((CubicRing.gen : CubicPadicInt p c₀ c₁) ^ (p ^ 3) - CubicRing.gen)) :
    ∃! σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁, IsFrobeniusLift p c₀ c₁ σ := by
  obtain ⟨r, ⟨hr_root, hr_mod⟩, hr_uniq⟩ :=
    existsUnique_cubic_root_of_mod_p (CubicRing.gen ^ p) inv_wp hroot_wp hinv_wp
  let φ := cubicEndoOfRoot r hr_root
  have hφ_base : ∀ a : ℤ_[p], φ (CubicRing.ofBase a) = CubicRing.ofBase a :=
    cubicEndoOfRoot_ofBase r hr_root
  have hφ_gen : φ CubicRing.gen = r := cubicEndoOfRoot_gen r hr_root
  have hφ_pow : ∀ x, CubicDvd 1 (φ x - x ^ p) :=
    cubicDvd_endo_sub_pow φ hφ_base (by rw [hφ_gen]; exact hr_mod)
  -- Check `φ (φ (φ gen)) = gen` by Hensel uniqueness at `r₀ = gen`.
  have hφ3_gen : φ (φ (φ CubicRing.gen)) = CubicRing.gen := by
    have hgen_root : (CubicRing.gen : CubicPadicInt p c₀ c₁) ^ 3 +
        CubicRing.ofBase c₁ * CubicRing.gen + CubicRing.ofBase c₀ = 0 :=
      CubicRing.gen_cube_add ℤ_[p] c₀ c₁
    obtain ⟨u, ⟨_, _⟩, hu_uniq⟩ :=
      existsUnique_cubic_root_of_mod_p (CubicRing.gen : CubicPadicInt p c₀ c₁) inv_w
        (by rw [hgen_root]; exact cubicDvd_zero 1) hinv_w
    have h1 : CubicRing.gen = u := hu_uniq _ ⟨hgen_root, by simpa using cubicDvd_zero 1⟩
    have h2 : φ (φ (φ CubicRing.gen)) = u := by
      apply hu_uniq
      refine ⟨?_, ?_⟩
      · have hmap := congrArg (fun x ↦ φ (φ (φ x))) hgen_root
        simpa only [map_add, map_mul, map_pow, map_zero, hφ_base] using hmap
      · -- Show `φ³(w) ≡ w^(p³) ≡ w (mod p)`.
        have hstep1 : CubicDvd 1 (φ CubicRing.gen - CubicRing.gen ^ p) := hφ_pow _
        have hstep2 : CubicDvd 1 (φ (φ CubicRing.gen) - CubicRing.gen ^ (p ^ 2)) := by
          have ha : CubicDvd 1 (φ (φ CubicRing.gen) - (φ CubicRing.gen) ^ p) := hφ_pow _
          have hb : CubicDvd 1 ((φ CubicRing.gen) ^ p - (CubicRing.gen ^ p) ^ p) := by
            rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, map_pow, map_pow]
            have h1' := (cubicDvd_iff_toZModPow_eq_zero 1 _).mp hstep1
            rw [map_sub, sub_eq_zero] at h1'
            rw [h1', sub_self]
          rw [← pow_mul, ← sq] at hb
          simpa using cubicDvd_add ha hb
        have hstep3 : CubicDvd 1 (φ (φ (φ CubicRing.gen)) - CubicRing.gen ^ (p ^ 3)) := by
          have ha : CubicDvd 1 (φ (φ (φ CubicRing.gen)) - (φ (φ CubicRing.gen)) ^ p) := hφ_pow _
          have hb : CubicDvd 1 ((φ (φ CubicRing.gen)) ^ p - (CubicRing.gen ^ (p ^ 2)) ^ p) := by
            rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, map_pow, map_pow]
            have h2' := (cubicDvd_iff_toZModPow_eq_zero 1 _).mp hstep2
            rw [map_sub, sub_eq_zero] at h2'
            rw [h2', sub_self]
          rw [← pow_mul, show p ^ 2 * p = p ^ 3 by ring] at hb
          simpa using cubicDvd_add ha hb
        simpa using cubicDvd_add hstep3 hfrob3
    exact h2.trans h1.symm
  have hφ3 : ∀ x : CubicPadicInt p c₀ c₁, φ (φ (φ x)) = x := by
    intro x
    conv_lhs => rw [cubicRing_decomp x]
    conv_rhs => rw [cubicRing_decomp x]
    simp only [map_add, map_mul, map_pow, hφ_base, hφ3_gen]
  let σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁ :=
    { toFun := φ
      invFun := fun x ↦ φ (φ x)
      left_inv := hφ3
      right_inv := hφ3
      map_mul' := φ.map_mul
      map_add' := φ.map_add }
  have hσ_lift : IsFrobeniusLift p c₀ c₁ σ := by
    refine ⟨hφ_base, hφ3, ?_⟩
    have h := (cubicDvd_iff_toZModPow_eq_zero 1 _).mp hr_mod
    rw [map_sub, sub_eq_zero] at h
    change cubicToZModPow p c₀ c₁ 1 (φ CubicRing.gen) = _
    rw [hφ_gen]
    exact h
  refine ⟨σ, hσ_lift, ?_⟩
  rintro τ ⟨hτ_base, -, hτ_mod⟩
  have hτ_gen : τ CubicRing.gen = r := by
    apply hr_uniq
    refine ⟨?_, ?_⟩
    · have hmap := congrArg τ (CubicRing.gen_cube_add ℤ_[p] c₀ c₁)
      simpa only [map_add, map_mul, map_pow, map_zero, hτ_base] using hmap
    · rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, hτ_mod, sub_self]
  refine RingEquiv.ext fun x ↦ ?_
  conv_lhs => rw [cubicRing_decomp x]
  conv_rhs => rw [cubicRing_decomp x]
  change τ _ = φ _
  simp only [map_add, map_mul, map_pow, hτ_base, hτ_gen, hφ_base, hφ_gen]

end CubicHensel

/-! ### Part 2: Existence and uniqueness of Frobenius lifts at `p = 7, 5, 3, 2` (Theorem 2) -/

section ConcreteFrobenius

/-- Ring homomorphism `CubicRing (ZMod (p ^ 1)) (toZModPow 1 c₀) (toZModPow 1 c₁) →+*
CubicRing (ZMod (p ^ 1)) d₀ d₁` rewriting the cubic parameters. -/
def cubicRingCast {R : Type*} [CommRing R] {a₀ a₁ b₀ b₁ : R}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) : CubicRing R a₀ a₁ →+* CubicRing R b₀ b₁ where
  toFun x := ⟨x.a₀, x.a₁, x.a₂⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by subst h₀ h₁; rfl

theorem cubicDvd_one_of_cast {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}
    {d₀ d₁ : ZMod (p ^ 1)} (h₀ : PadicInt.toZModPow 1 c₀ = d₀)
    (h₁ : PadicInt.toZModPow 1 c₁ = d₁) {x : CubicPadicInt p c₀ c₁}
    (h : cubicRingCast h₀ h₁ (cubicToZModPow p c₀ c₁ 1 x) = 0) : CubicDvd 1 x := by
  rw [cubicDvd_iff_toZModPow_eq_zero]
  refine CubicRing.ext ?_ ?_ ?_
  · exact congrArg (CubicRing.a₀ (c₀ := d₀) (c₁ := d₁)) h
  · exact congrArg (CubicRing.a₁ (c₀ := d₀) (c₁ := d₁)) h
  · exact congrArg (CubicRing.a₂ (c₀ := d₀) (c₁ := d₁)) h

private theorem mod7_checks :
    (((⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) ^ 7) ^ 3 +
      CubicRing.ofBase 0 * (⟨0, 1, 0⟩ ^ 7) + CubicRing.ofBase (-2) = 0) ∧
    ((3 * ((⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) ^ 7) ^ 2 +
      CubicRing.ofBase 0) * ⟨0, 3, 0⟩ - 1 = 0) ∧
    ((3 * (⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) ^ 2 +
      CubicRing.ofBase 0) * ⟨0, 6, 0⟩ - 1 = 0) ∧
    ((((⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) ^ 7) ^ 7) ^ 7 - ⟨0, 1, 0⟩ = 0) ∧
    ((⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) ^ 7 = ⟨0, 4, 0⟩) := by
  decide

private theorem mod5_checks :
    (((⟨0, 1, 0⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 3 +
      CubicRing.ofBase 1 * (⟨0, 1, 0⟩ ^ 5) + CubicRing.ofBase 1 = 0) ∧
    ((3 * ((⟨0, 1, 0⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 2 +
      CubicRing.ofBase 1) * ⟨3, 4, 2⟩ - 1 = 0) ∧
    ((3 * (⟨0, 1, 0⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 2 +
      CubicRing.ofBase 1) * ⟨4, 1, 1⟩ - 1 = 0) ∧
    ((((⟨0, 1, 0⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 5) ^ 5 - ⟨0, 1, 0⟩ = 0) := by
  decide

private theorem mod3_checks :
    (((⟨0, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 3) ^ 3 +
      CubicRing.ofBase (-1) * (⟨0, 1, 0⟩ ^ 3) + CubicRing.ofBase 1 = 0) ∧
    ((3 * ((⟨0, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 3) ^ 2 +
      CubicRing.ofBase (-1)) * ⟨2, 0, 0⟩ - 1 = 0) ∧
    ((3 * (⟨0, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 2 +
      CubicRing.ofBase (-1)) * ⟨2, 0, 0⟩ - 1 = 0) ∧
    ((((⟨0, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 3) ^ 3) ^ 3 - ⟨0, 1, 0⟩ = 0) := by
  decide

private theorem mod2_checks :
    (((⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2) ^ 3 +
      CubicRing.ofBase 1 * (⟨0, 1, 0⟩ ^ 2) + CubicRing.ofBase 1 = 0) ∧
    ((3 * ((⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2) ^ 2 +
      CubicRing.ofBase 1) * ⟨0, 0, 1⟩ - 1 = 0) ∧
    ((3 * (⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2 +
      CubicRing.ofBase 1) * ⟨0, 1, 0⟩ - 1 = 0) ∧
    ((((⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2) ^ 2) ^ 2 - ⟨0, 1, 0⟩ = 0) := by
  decide

/-- Existence and uniqueness of the Frobenius lift on `ℤ₇[w] / (w³ - 2)`. -/
theorem existsUnique_frobeniusLift_seven [Fact (Nat.Prime 7)] :
    ∃! σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0,
      IsFrobeniusLift 7 (-2) 0 σ := by
  have h₀ : PadicInt.toZModPow 1 (-2 : ℤ_[7]) = (-2 : ZMod (7 ^ 1)) := by
    rw [map_neg, map_ofNat]
  have h₁ : PadicInt.toZModPow 1 (0 : ℤ_[7]) = (0 : ZMod (7 ^ 1)) := by simp
  let f : CubicPadicInt 7 (-2) 0 →+* CubicRing (ZMod (7 ^ 1)) (-2) 0 :=
    (cubicRingCast h₀ h₁).comp (cubicToZModPow 7 (-2) 0 1)
  have hf_gen : f CubicRing.gen = (⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.gen]
  have hf_c₀ : f (CubicRing.ofBase (-2 : ℤ_[7])) =
      (CubicRing.ofBase (-2 : ZMod (7 ^ 1)) : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.ofBase, h₀]
  have hf_c₁ : f (CubicRing.ofBase (0 : ℤ_[7])) =
      (CubicRing.ofBase (0 : ZMod (7 ^ 1)) : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.ofBase]
  have hf_i1 : f ⟨0, 6, 0⟩ = (⟨0, 6, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, map_ofNat]
  have hf_i2 : f ⟨0, 3, 0⟩ = (⟨0, 3, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, map_ofNat]
  refine existsUnique_frobeniusLift_of_mod_p ⟨0, 6, 0⟩ ⟨0, 3, 0⟩ ?_ ?_ ?_ ?_
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_add, map_mul, map_pow, hf_gen, hf_c₀, hf_c₁]
    exact mod7_checks.1
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_c₁, hf_i2]
    exact mod7_checks.2.1
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_c₁, hf_i1]
    exact mod7_checks.2.2.1
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_sub, map_pow, hf_gen]
    rw [show 7 ^ 3 = 7 * 7 * 7 by rfl, pow_mul, pow_mul]
    exact mod7_checks.2.2.2.1

/-- **Theorem 2a:** Existence of the Frobenius lift on `ℤ₇[w] / (w³ - 2)`. -/
theorem exists_frobeniusLift_seven [Fact (Nat.Prime 7)] :
    ∃ σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0,
      IsFrobeniusLift 7 (-2) 0 σ :=
  existsUnique_frobeniusLift_seven.exists

/-- Existence and uniqueness of the Frobenius lift on `ℤ₅[w] / (w³ + w + 1)`. -/
theorem existsUnique_frobeniusLift_five [Fact (Nat.Prime 5)] :
    ∃! σ : CubicPadicInt 5 1 1 ≃+* CubicPadicInt 5 1 1,
      IsFrobeniusLift 5 1 1 σ := by
  have h₀ : PadicInt.toZModPow 1 (1 : ℤ_[5]) = (1 : ZMod (5 ^ 1)) := by simp
  let f : CubicPadicInt 5 1 1 →+* CubicRing (ZMod (5 ^ 1)) 1 1 :=
    (cubicRingCast h₀ h₀).comp (cubicToZModPow 5 1 1 1)
  have hf_gen : f CubicRing.gen = (⟨0, 1, 0⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.gen]
  have hf_one : f (CubicRing.ofBase (1 : ℤ_[5])) =
      (CubicRing.ofBase (1 : ZMod (5 ^ 1)) : CubicRing (ZMod (5 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.ofBase]
  have hf_i1 : f ⟨4, 1, 1⟩ = (⟨4, 1, 1⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, map_ofNat]
  have hf_i2 : f ⟨3, 4, 2⟩ = (⟨3, 4, 2⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, map_ofNat]
  refine existsUnique_frobeniusLift_of_mod_p ⟨4, 1, 1⟩ ⟨3, 4, 2⟩ ?_ ?_ ?_ ?_
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_add, map_mul, map_pow, hf_gen, hf_one]
    exact mod5_checks.1
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_one, hf_i2]
    exact mod5_checks.2.1
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_one, hf_i1]
    exact mod5_checks.2.2.1
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_sub, map_pow, hf_gen]
    rw [show 5 ^ 3 = 5 * 5 * 5 by rfl, pow_mul, pow_mul]
    exact mod5_checks.2.2.2

/-- **Theorem 2b:** Existence of the Frobenius lift on `ℤ₅[w] / (w³ + w + 1)`. -/
theorem exists_frobeniusLift_five [Fact (Nat.Prime 5)] :
    ∃ σ : CubicPadicInt 5 1 1 ≃+* CubicPadicInt 5 1 1,
      IsFrobeniusLift 5 1 1 σ :=
  existsUnique_frobeniusLift_five.exists

/-- Existence and uniqueness of the Frobenius lift on `ℤ₃[w] / (w³ - w + 1)`. -/
theorem existsUnique_frobeniusLift_three [Fact (Nat.Prime 3)] :
    ∃! σ : CubicPadicInt 3 1 (-1) ≃+* CubicPadicInt 3 1 (-1),
      IsFrobeniusLift 3 1 (-1) σ := by
  have h₀ : PadicInt.toZModPow 1 (1 : ℤ_[3]) = (1 : ZMod (3 ^ 1)) := by simp
  have h₁ : PadicInt.toZModPow 1 (-1 : ℤ_[3]) = (-1 : ZMod (3 ^ 1)) := by simp
  let f : CubicPadicInt 3 1 (-1) →+* CubicRing (ZMod (3 ^ 1)) 1 (-1) :=
    (cubicRingCast h₀ h₁).comp (cubicToZModPow 3 1 (-1) 1)
  have hf_gen : f CubicRing.gen = (⟨0, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.gen]
  have hf_c₀ : f (CubicRing.ofBase (1 : ℤ_[3])) =
      (CubicRing.ofBase (1 : ZMod (3 ^ 1)) : CubicRing (ZMod (3 ^ 1)) 1 (-1)) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.ofBase]
  have hf_c₁ : f (CubicRing.ofBase (-1 : ℤ_[3])) =
      (CubicRing.ofBase (-1 : ZMod (3 ^ 1)) : CubicRing (ZMod (3 ^ 1)) 1 (-1)) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.ofBase]
  have hf_i1 : f ⟨2, 0, 0⟩ = (⟨2, 0, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, map_ofNat]
  refine existsUnique_frobeniusLift_of_mod_p ⟨2, 0, 0⟩ ⟨2, 0, 0⟩ ?_ ?_ ?_ ?_
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_add, map_mul, map_pow, hf_gen, hf_c₀, hf_c₁]
    exact mod3_checks.1
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_c₁, hf_i1]
    exact mod3_checks.2.1
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_c₁, hf_i1]
    exact mod3_checks.2.2.1
  · refine cubicDvd_one_of_cast h₀ h₁ ?_
    change f _ = 0
    simp only [map_sub, map_pow, hf_gen]
    rw [show 3 ^ 3 = 3 * 3 * 3 by rfl, pow_mul, pow_mul]
    exact mod3_checks.2.2.2

/-- **Theorem 2c:** Existence of the Frobenius lift on `ℤ₃[w] / (w³ - w + 1)`. -/
theorem exists_frobeniusLift_three [Fact (Nat.Prime 3)] :
    ∃ σ : CubicPadicInt 3 1 (-1) ≃+* CubicPadicInt 3 1 (-1),
      IsFrobeniusLift 3 1 (-1) σ :=
  existsUnique_frobeniusLift_three.exists

/-- Existence and uniqueness of the Frobenius lift on `ℤ₂[w] / (w³ + w + 1)`. -/
theorem existsUnique_frobeniusLift_two [Fact (Nat.Prime 2)] :
    ∃! σ : CubicPadicInt 2 1 1 ≃+* CubicPadicInt 2 1 1,
      IsFrobeniusLift 2 1 1 σ := by
  have h₀ : PadicInt.toZModPow 1 (1 : ℤ_[2]) = (1 : ZMod (2 ^ 1)) := by simp
  let f : CubicPadicInt 2 1 1 →+* CubicRing (ZMod (2 ^ 1)) 1 1 :=
    (cubicRingCast h₀ h₀).comp (cubicToZModPow 2 1 1 1)
  have hf_gen : f CubicRing.gen = (⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.gen]
  have hf_one : f (CubicRing.ofBase (1 : ℤ_[2])) =
      (CubicRing.ofBase (1 : ZMod (2 ^ 1)) : CubicRing (ZMod (2 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.ofBase]
  have hf_i1 : f ⟨0, 1, 0⟩ = (⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map]
  have hf_i2 : f ⟨0, 0, 1⟩ = (⟨0, 0, 1⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [f, cubicRingCast, cubicToZModPow, CubicRing.map]
  refine existsUnique_frobeniusLift_of_mod_p ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ?_ ?_ ?_ ?_
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_add, map_mul, map_pow, hf_gen, hf_one]
    exact mod2_checks.1
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_one, hf_i2]
    exact mod2_checks.2.1
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf_gen, hf_one, hf_i1]
    exact mod2_checks.2.2.1
  · refine cubicDvd_one_of_cast h₀ h₀ ?_
    change f _ = 0
    simp only [map_sub, map_pow, hf_gen]
    rw [show 2 ^ 3 = 2 * 2 * 2 by rfl, pow_mul, pow_mul]
    exact mod2_checks.2.2.2

/-- **Theorem 2d:** Existence of the Frobenius lift on `ℤ₂[w] / (w³ + w + 1)`. -/
theorem exists_frobeniusLift_two [Fact (Nat.Prime 2)] :
    ∃ σ : CubicPadicInt 2 1 1 ≃+* CubicPadicInt 2 1 1,
      IsFrobeniusLift 2 1 1 σ :=
  existsUnique_frobeniusLift_two.exists

end ConcreteFrobenius

/-! ### Part 3: Teichmüller roots of unity `X ^ N - 1` and Frobenius equivariance -/

section Teichmuller

variable {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}

/-- Polynomial Taylor expansion of `(x + δ) ^ N` modulo `δ ^ 2` in any commutative ring:
`(x + δ) ^ N = x ^ N + N * x ^ (N - 1) * δ + δ ^ 2 * Q`. -/
theorem add_pow_sub_linear_eq_mul_sq {R : Type*} [CommRing R] (x δ : R) (N : ℕ) :
    ∃ Q : R, (x + δ) ^ N = x ^ N + (N : R) * x ^ (N - 1) * δ + δ ^ 2 * Q := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨Q, hQ⟩ := ih
    cases N with
    | zero => exact ⟨0, by simp⟩
    | succ M =>
      simp only [Nat.add_sub_cancel] at hQ
      refine ⟨((M + 1 : ℕ) : R) * x ^ M + (x + δ) * Q, ?_⟩
      simp only [Nat.add_sub_cancel]
      calc (x + δ) ^ (M + 2) = (x + δ) * (x + δ) ^ (M + 1) := by rw [pow_succ']
        _ = (x + δ) * (x ^ (M + 1) + ((M + 1 : ℕ) : R) * x ^ M * δ + δ ^ 2 * Q) := by rw [hQ]
        _ = x ^ (M + 2) + ((M + 2 : ℕ) : R) * x ^ (M + 1) * δ +
            δ ^ 2 * (((M + 1 : ℕ) : R) * x ^ M + (x + δ) * Q) := by
            push_cast; ring

/-- Difference of `N`-th powers factored as `(y - r) * S` with `S ≡ N * r ^ (N - 1) (mod y - r)`. -/
theorem pow_sub_pow_eq_mul_deriv_add {R : Type*} [CommRing R] (y r : R) (N : ℕ) :
    ∃ Q : R, y ^ N - r ^ N = (y - r) * ((N : R) * r ^ (N - 1) + (y - r) * Q) := by
  obtain ⟨Q, hQ⟩ := add_pow_sub_linear_eq_mul_sq r (y - r) N
  have hy : r + (y - r) = y := add_sub_cancel r y
  rw [hy] at hQ
  refine ⟨Q, ?_⟩
  linear_combination hQ

/-- Hensel's lemma for `X ^ N - 1` in `CubicPadicInt p c₀ c₁`: given `ω₀` and `inv₀` such that
`ω₀ ^ N ≡ 1 (mod p)` and `(N * ω₀ ^ (N - 1)) * inv₀ ≡ 1 (mod p)`, there exists a unique `ω`
with `ω ^ N = 1` and `ω ≡ ω₀ (mod p)`. -/
theorem existsUnique_root_of_unity_cubic {N : ℕ}
    (ω₀ inv₀ : CubicPadicInt p c₀ c₁)
    (hroot : CubicDvd 1 (ω₀ ^ N - 1))
    (hinv : CubicDvd 1 ((N : CubicPadicInt p c₀ c₁) * ω₀ ^ (N - 1) * inv₀ - 1)) :
    ∃! ω : CubicPadicInt p c₀ c₁, ω ^ N = 1 ∧ CubicDvd 1 (ω - ω₀) := by
  let P : CubicPadicInt p c₀ c₁ → CubicPadicInt p c₀ c₁ := fun x ↦ x ^ N - 1
  let P' : CubicPadicInt p c₀ c₁ → CubicPadicInt p c₀ c₁ := fun x ↦ (N : _) * x ^ (N - 1)
  let seq : ℕ → CubicPadicInt p c₀ c₁ :=
    Nat.rec ω₀ fun _ prev ↦ prev - P prev * inv₀
  have hseq_prop : ∀ n : ℕ, CubicDvd (n + 1) (P (seq n)) ∧ CubicDvd 1 (seq n - ω₀) := by
    intro n
    induction n with
    | zero => exact ⟨hroot, by simpa [seq] using cubicDvd_zero 1⟩
    | succ n ih =>
      obtain ⟨hPn, hmod⟩ := ih
      let δ := -(P (seq n) * inv₀)
      have hδ : CubicDvd (n + 1) δ := cubicDvd_neg (cubicDvd_mul_right hPn inv₀)
      have hstep_eq : seq (n + 1) = seq n + δ := by
        change seq n - P (seq n) * inv₀ = seq n + -(P (seq n) * inv₀)
        rw [sub_eq_add_neg]
      have hmod' : CubicDvd 1 (seq (n + 1) - ω₀) := by
        rw [hstep_eq, show seq n + δ - ω₀ = (seq n - ω₀) + δ by ring]
        exact cubicDvd_add hmod (cubicDvd_mono (by omega) hδ)
      have hP'mod : CubicDvd 1 (P' (seq n) * inv₀ - 1) := by
        obtain ⟨Q, hQ⟩ := pow_sub_pow_eq_mul_deriv_add (seq n) ω₀ (N - 1)
        have hdiff : P' (seq n) * inv₀ - 1 =
            (P' ω₀ * inv₀ - 1) + (N : _) * ((seq n) ^ (N - 1) - ω₀ ^ (N - 1)) * inv₀ := by
          simp only [P']; ring
        rw [hdiff, hQ]
        exact cubicDvd_add hinv
          (cubicDvd_mul_right (cubicDvd_mul_left _ (cubicDvd_mul_right hmod _)) _)
      obtain ⟨Q, hQ⟩ := add_pow_sub_linear_eq_mul_sq (seq n) δ N
      have hTaylor : P (seq (n + 1)) =
          P (seq n) * (1 - P' (seq n) * inv₀) + (δ * δ) * Q := by
        rw [hstep_eq]
        simp only [P, P'] at hQ ⊢
        rw [hQ]
        simp only [δ, P]
        ring
      have hterm1 : CubicDvd (n + 2) (P (seq n) * (1 - P' (seq n) * inv₀)) := by
        have hneg : CubicDvd 1 (1 - P' (seq n) * inv₀) := by
          simpa [neg_sub] using cubicDvd_neg hP'mod
        exact cubicDvd_mul (m := n + 1) (n := 1) hPn hneg
      have hterm2 : CubicDvd (n + 2) ((δ * δ) * Q) :=
        cubicDvd_mul_right (cubicDvd_mono (by omega) (cubicDvd_mul hδ hδ)) Q
      refine ⟨?_, hmod'⟩
      rw [hTaylor]
      exact cubicDvd_add hterm1 hterm2
  have hcauchy : ∀ n : ℕ, CubicDvd n (seq (n + 1) - seq n) := by
    intro n
    have : seq (n + 1) - seq n = -(P (seq n) * inv₀) := by
      change (seq n - P (seq n) * inv₀) - seq n = -(P (seq n) * inv₀)
      ring
    rw [this]
    exact cubicDvd_mono (by omega) (cubicDvd_neg (cubicDvd_mul_right (hseq_prop n).1 inv₀))
  obtain ⟨ω, hω⟩ := cubicPadicInt_limit_of_cubicDvd seq hcauchy
  have hω_root : ω ^ N = 1 := by
    suffices h0 : P ω = 0 from sub_eq_zero.mp h0
    apply cubicPadicInt_eq_zero_of_forall_cubicDvd
    intro n
    obtain ⟨Q, hQ⟩ := pow_sub_pow_eq_mul_deriv_add ω (seq n) N
    have hdiff : P ω - P (seq n) = ω ^ N - (seq n) ^ N := by simp only [P]; ring
    have h1 : CubicDvd n (P ω - P (seq n)) := by
      rw [hdiff, hQ]; exact cubicDvd_mul_right (hω n) _
    have h2 : CubicDvd n (P (seq n)) := cubicDvd_mono (by omega) (hseq_prop n).1
    simpa using cubicDvd_add h1 h2
  have hω_mod : CubicDvd 1 (ω - ω₀) := by
    have : ω - ω₀ = (ω - seq 1) + (seq 1 - ω₀) := by ring
    rw [this]
    exact cubicDvd_add (hω 1) (hseq_prop 1).2
  refine ⟨ω, ⟨hω_root, hω_mod⟩, ?_⟩
  rintro y ⟨hy_root, hy_mod⟩
  suffices h0 : y - ω = 0 from sub_eq_zero.mp h0
  apply cubicPadicInt_eq_zero_of_forall_cubicDvd
  intro n
  induction n with
  | zero =>
    rw [cubicDvd_iff_exists_smul]
    exact ⟨y - ω, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := pow_sub_pow_eq_mul_deriv_add y ω N
    have hfact : (y - ω) * ((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) = 0 := by
      rw [← hQ, hy_root, hω_root, sub_self]
    have hU : CubicDvd 1
        (((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) * inv₀ - 1) := by
      obtain ⟨Q', hQ'⟩ := pow_sub_pow_eq_mul_deriv_add ω ω₀ (N - 1)
      have hsub : y - ω = (y - ω₀) - (ω - ω₀) := by ring
      have hdecomp : ((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) * inv₀ - 1 =
          (P' ω₀ * inv₀ - 1) +
          (N : CubicPadicInt p c₀ c₁) * (ω ^ (N - 1) - ω₀ ^ (N - 1)) * inv₀ +
          (y - ω) * Q * inv₀ := by
        simp only [P']; ring
      rw [hdecomp, hQ']
      have h1 : CubicDvd 1 ((N : CubicPadicInt p c₀ c₁) * ((ω - ω₀) *
          (((N - 1 : ℕ) : CubicPadicInt p c₀ c₁) * ω₀ ^ (N - 1 - 1) + (ω - ω₀) * Q')) * inv₀) :=
        cubicDvd_mul_right (cubicDvd_mul_left _ (cubicDvd_mul_right hω_mod _)) _
      have h2 : CubicDvd 1 ((y - ω) * Q * inv₀) :=
        cubicDvd_mul_right (cubicDvd_mul_right (by rw [hsub]; exact cubicDvd_sub hy_mod hω_mod) _) _
      exact cubicDvd_add (cubicDvd_add hinv h1) h2
    have hid : y - ω =
        -(y - ω) * (((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) * inv₀ - 1) := by
      have hzero :
          (y - ω) * (((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) * inv₀) = 0 := by
        rw [← mul_assoc, hfact, zero_mul]
      calc y - ω = (y - ω) -
            (y - ω) * (((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) * inv₀) := by
              rw [hzero, sub_zero]
        _ = -(y - ω) *
            (((N : CubicPadicInt p c₀ c₁) * ω ^ (N - 1) + (y - ω) * Q) * inv₀ - 1) := by ring
    rw [hid]
    exact cubicDvd_mul (cubicDvd_neg ih) hU

/-- Any Frobenius lift `σ` satisfies `σ ω = ω ^ p` on a Teichmüller root of unity `ω` of order
`N` coprime to `p`. -/
theorem frobeniusLift_teichmuller_eq_pow {N : ℕ}
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁) (hσ : IsFrobeniusLift p c₀ c₁ σ)
    (ω inv_p : CubicPadicInt p c₀ c₁)
    (hωN : ω ^ N = 1)
    (hinv_p : CubicDvd 1 ((N : CubicPadicInt p c₀ c₁) * (ω ^ p) ^ (N - 1) * inv_p - 1)) :
    σ ω = ω ^ p := by
  have hωpN : (ω ^ p) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hωN, one_pow]
  obtain ⟨u, ⟨_, _⟩, hu_uniq⟩ :=
    existsUnique_root_of_unity_cubic (ω ^ p) inv_p
      (by rw [hωpN, sub_self]; exact cubicDvd_zero 1) hinv_p
  have h1 : ω ^ p = u := hu_uniq _ ⟨hωpN, by simpa using cubicDvd_zero 1⟩
  have h2 : σ ω = u := by
    apply hu_uniq
    refine ⟨?_, ?_⟩
    · rw [← map_pow, hωN, map_one]
    · exact cubicDvd_endo_sub_pow σ.toRingHom hσ.1
        (by rw [cubicDvd_iff_toZModPow_eq_zero, map_sub]; simpa using sub_eq_zero.mpr hσ.2.2) ω
  exact h2.trans h1.symm

/-- Construct a unit from an `N`-th root of unity (`N ≥ 1`). -/
def unitOfPowEqOne {R : Type*} [CommRing R] {ω : R} {N : ℕ} (hN : 1 ≤ N) (h : ω ^ N = 1) : Rˣ where
  val := ω
  inv := ω ^ (N - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel hN, h]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel hN, h]

/-- Existence and uniqueness of the primitive cube root of unity `ζ ∈ ℤ_[7]` (`ζ² + ζ + 1 = 0`,
`ζ ≡ 4 (mod 7)`), and the explicit formula `σ ⟨a₀, a₁, a₂⟩ = ⟨a₀, ζ * a₁, ζ² * a₂⟩` for any
Frobenius lift `σ` on `ℤ₇[w] / (w³ - 2)`. -/
theorem exists_zeta_seven [Fact (Nat.Prime 7)] :
    ∃ ζ : ℤ_[7], ζ ^ 2 + ζ + 1 = 0 ∧ ζ ^ 3 = 1 ∧ PadicInt.toZModPow 1 ζ = 4 := by
  -- Use Hensel's lemma for `X ^ 3 - 1` on `CubicPadicInt 7 (-2) 0`, or directly via `ofBase`!
  -- Actually, construct `ζ` directly in `ℤ_[7]` by Newton iteration on `x^2 + x + 1`.
  let P : ℤ_[7] → ℤ_[7] := fun x ↦ x ^ 2 + x + 1
  let seq : ℕ → ℤ_[7] := Nat.rec 4 fun _ prev ↦ prev - P prev * 4
  have hseq : ∀ n : ℕ, (7 : ℤ_[7]) ^ (n + 1) ∣ P (seq n) ∧ (7 : ℤ_[7]) ∣ (seq n - 4) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨3, by norm_num [seq, P]⟩, by simp [seq]⟩
    | succ n ih =>
      obtain ⟨hPn, hmod⟩ := ih
      let δ := -(P (seq n) * 4)
      have hδ : (7 : ℤ_[7]) ^ (n + 1) ∣ δ := dvd_neg.mpr (dvd_mul_of_dvd_left hPn 4)
      have hstep : seq (n + 1) = seq n + δ := by
        change seq n - P (seq n) * 4 = seq n + -(P (seq n) * 4)
        rw [sub_eq_add_neg]
      have hmod' : (7 : ℤ_[7]) ∣ (seq (n + 1) - 4) := by
        rw [hstep, show seq n + δ - 4 = (seq n - 4) + δ by ring]
        have h7 : (7 : ℤ_[7]) ∣ δ := by
          rw [← pow_one (7 : ℤ_[7])]
          exact dvd_trans (pow_dvd_pow _ (by omega)) hδ
        exact dvd_add hmod h7
      have hderiv : (7 : ℤ_[7]) ∣ (1 - (2 * seq n + 1) * 4) := by
        have hdecomp : 1 - (2 * seq n + 1) * 4 = -35 - 8 * (seq n - 4) := by ring
        rw [hdecomp]
        exact dvd_sub ⟨-5, by norm_num⟩ (dvd_mul_of_dvd_right hmod 8)
      have hTaylor : P (seq (n + 1)) = P (seq n) * (1 - (2 * seq n + 1) * 4) + δ * δ := by
        rw [hstep]; simp only [P, δ]; ring
      have h1 : (7 : ℤ_[7]) ^ (n + 2) ∣ P (seq n) * (1 - (2 * seq n + 1) * 4) := by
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
  obtain ⟨ζ, hζ⟩ := padicInt_limit_of_pow_dvd seq hcauchy
  have hPζ : P ζ = 0 := by
    apply padicInt_eq_zero_of_forall_pow_dvd
    intro n
    have hdiff : P ζ - P (seq n) = (ζ - seq n) * (ζ + seq n + 1) := by simp only [P]; ring
    have h1 : (7 : ℤ_[7]) ^ n ∣ (P ζ - P (seq n)) := by
      rw [hdiff]; exact dvd_mul_of_dvd_left (hζ n) _
    have h2 : (7 : ℤ_[7]) ^ n ∣ P (seq n) := dvd_trans (pow_dvd_pow _ (by omega)) (hseq n).1
    simpa using dvd_add h1 h2
  have hζ3 : ζ ^ 3 = 1 := by
    have : ζ ^ 3 - 1 = (ζ - 1) * P ζ := by simp only [P]; ring
    rw [hPζ, mul_zero] at this
    exact sub_eq_zero.mp this
  have hζmod : PadicInt.toZModPow 1 ζ = 4 := by
    have hsub : (7 : ℤ_[7]) ^ 1 ∣ (ζ - 4) := by
      have : ζ - 4 = (ζ - seq 1) + (seq 1 - 4) := by ring
      rw [this, pow_one]
      exact dvd_add (by simpa using hζ 1) (hseq 1).2
    have h0 := (toZModPow_eq_zero_iff_dvd 1 (ζ - 4)).mpr hsub
    rw [map_sub, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  exact ⟨ζ, hPζ, hζ3, hζmod⟩

/-- At `p = 7`, any Frobenius lift `σ` acts diagonally as
`σ ⟨a₀, a₁, a₂⟩ = ⟨a₀, ζ * a₁, ζ² * a₂⟩`. -/
theorem frobeniusLift_seven_apply [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ)
    {ζ : ℤ_[7]} (hζ3 : ζ ^ 3 = 1) (hζmod : PadicInt.toZModPow 1 ζ = 4)
    (x : CubicPadicInt 7 (-2) 0) :
    σ x = ⟨x.a₀, ζ * x.a₁, ζ ^ 2 * x.a₂⟩ := by
  -- Build the diagonal Frobenius lift `σ_diag` and invoke uniqueness.
  have hr_root :
      (CubicRing.ofBase (c₀ := (-2 : ℤ_[7])) (c₁ := 0) ζ * CubicRing.gen) ^ 3 +
      CubicRing.ofBase 0 * (CubicRing.ofBase ζ * CubicRing.gen) + CubicRing.ofBase (-2) = 0 := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [pow_succ, CubicRing.ofBase, CubicRing.gen]
    linear_combination 2 * hζ3
  let φ := cubicEndoOfRoot (CubicRing.ofBase ζ * CubicRing.gen) hr_root
  have hφ_apply : ∀ y : CubicPadicInt 7 (-2) 0, φ y = ⟨y.a₀, ζ * y.a₁, ζ ^ 2 * y.a₂⟩ := by
    intro y
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [φ, cubicEndoOfRoot, CubicRing.ofBase, CubicRing.gen, pow_two] <;> ring
  have hφ3 : ∀ y, φ (φ (φ y)) = y := by
    intro y
    simp only [hφ_apply]
    refine CubicRing.ext ?_ ?_ ?_
    · rfl
    · change ζ * (ζ * (ζ * y.a₁)) = y.a₁
      calc ζ * (ζ * (ζ * y.a₁)) = ζ ^ 3 * y.a₁ := by ring
        _ = y.a₁ := by rw [hζ3, one_mul]
    · change ζ ^ 2 * (ζ ^ 2 * (ζ ^ 2 * y.a₂)) = y.a₂
      calc ζ ^ 2 * (ζ ^ 2 * (ζ ^ 2 * y.a₂)) = (ζ ^ 3) ^ 2 * y.a₂ := by ring
        _ = y.a₂ := by rw [hζ3, one_pow, one_mul]
  let σ_diag : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0 :=
    { toFun := φ
      invFun := fun y ↦ φ (φ y)
      left_inv := hφ3
      right_inv := hφ3
      map_mul' := φ.map_mul
      map_add' := φ.map_add }
  have hσ_diag : IsFrobeniusLift 7 (-2) 0 σ_diag := by
    refine ⟨fun r ↦ by refine CubicRing.ext ?_ ?_ ?_ <;> simp [σ_diag, hφ_apply, CubicRing.ofBase],
      hφ3, ?_⟩
    have hpow7 : cubicToZModPow 7 (-2) 0 1 ((CubicRing.gen : CubicPadicInt 7 (-2) 0) ^ 7) =
        ⟨0, 4, 0⟩ := by
      have h₀ : PadicInt.toZModPow 1 (-2 : ℤ_[7]) = (-2 : ZMod (7 ^ 1)) := by
        rw [map_neg, map_ofNat]
      have h₁ : PadicInt.toZModPow 1 (0 : ℤ_[7]) = (0 : ZMod (7 ^ 1)) := by simp
      let f : CubicPadicInt 7 (-2) 0 →+* CubicRing (ZMod (7 ^ 1)) (-2) 0 :=
        (cubicRingCast h₀ h₁).comp (cubicToZModPow 7 (-2) 0 1)
      have hfg : f ((CubicRing.gen : CubicPadicInt 7 (-2) 0) ^ 7) =
          (⟨0, 4, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
        rw [map_pow]
        have hg : f CubicRing.gen = (⟨0, 1, 0⟩ : CubicRing (ZMod (7 ^ 1)) (-2) 0) := by
          refine CubicRing.ext ?_ ?_ ?_ <;>
            simp [f, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.gen]
        rw [hg]
        exact mod7_checks.2.2.2.2
      refine CubicRing.ext ?_ ?_ ?_
      · exact congrArg (CubicRing.a₀ (c₀ := (-2 : ZMod (7 ^ 1))) (c₁ := 0)) hfg
      · exact congrArg (CubicRing.a₁ (c₀ := (-2 : ZMod (7 ^ 1))) (c₁ := 0)) hfg
      · exact congrArg (CubicRing.a₂ (c₀ := (-2 : ZMod (7 ^ 1))) (c₁ := 0)) hfg
    rw [hpow7]
    refine CubicRing.ext ?_ ?_ ?_
    · simp [σ_diag, hφ_apply, cubicToZModPow, CubicRing.map, CubicRing.gen]
    · simp [σ_diag, hφ_apply, cubicToZModPow, CubicRing.map, CubicRing.gen, hζmod]
    · simp [σ_diag, hφ_apply, cubicToZModPow, CubicRing.map, CubicRing.gen]
  obtain ⟨τ, -, huniq⟩ := existsUnique_frobeniusLift_seven
  have heq : σ = σ_diag := (huniq σ hσ).trans (huniq σ_diag hσ_diag).symm
  rw [heq]
  exact hφ_apply x

end Teichmuller

end Collision.D3.Proof
end
