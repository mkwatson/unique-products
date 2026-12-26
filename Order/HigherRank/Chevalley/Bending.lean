/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.HigherRank.Chevalley.Statement
public import Order.HigherRank.Octagon.Bending
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Unified symmetric step-3 zero-drift bending and power-commutator law

Proves the two unified bending headlines:
* `step3_sym_bending` (Headline 1): simultaneous zero-drift bending for `A₂` (`γ₁ = γ₂ = 0`),
  `B₂` (`γ₁ = 0`), and `G₂` (`2β₁ = (2k)γ₁`, `2β₂ = (2k)γ₂`).
* `step3_sym_commutator_pow` (Headline 2): the companion power-commutator law
  `[u^p, v^q] = w^(α p q) * z₁^(β₁ p² q) * z₂^(β₂ p q²)`.

Midpoint ravel helpers, dyadic ladders, Heisenberg bending, and asymmetric step-3 Borel bending
are reused directly from `Order.HigherRank.Bending` and `Order.HigherRank.Octagon.Bending`.
-/

@[expose] public section

namespace Collision.Chevalley.Proof

export Collision.HexGen.Proof (not_diffuse_of_isRavel commutator_swap comm_of_conj_mul_zpow
  heisenberg_conj_pow)

/-- Rewriting a commutator `[v, w] = z ^ e` as a conjugation `v * w * v⁻¹ = w * z ^ e` when `w`
and `z` commute. -/
lemma conj_of_comm_zpow {H : Type*} [Group H] {v w z : H} {e : ℤ}
    (hwz : Commute w z) (hcomm : v * w * v⁻¹ * w⁻¹ = z ^ e) :
    v * w * v⁻¹ = w * z ^ e := by
  calc
    v * w * v⁻¹ = (v * w * v⁻¹ * w⁻¹) * w := by simp [mul_assoc]
    _ = z ^ e * w := by rw [hcomm]
    _ = w * z ^ e := (hwz.zpow_right e).symm.eq

private lemma conj_zpow_of_mul_zpow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvw : v * w * v⁻¹ = w * z ^ γ) (m : ℤ) :
    v * w ^ m * v⁻¹ = w ^ m * z ^ (m * γ) := by
  rw [← conj_zpow, hvw, (hwz.zpow_right γ).mul_zpow, ← zpow_mul, mul_comm γ m]

private lemma inv_conj_w {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) :
    v⁻¹ * w * v = w * z ^ (-γ) := by
  calc
    v⁻¹ * w * v = v⁻¹ * (w * z ^ γ) * z ^ (-γ) * v := by
      simp only [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = v⁻¹ * (v * w * v⁻¹) * z ^ (-γ) * v := by rw [hvw]
    _ = w * (v⁻¹ * z ^ (-γ)) * v := by simp [mul_assoc]
    _ = w * z ^ (-γ) := by rw [(hvz.inv_left.zpow_right (-γ)).eq]; simp [mul_assoc]

private lemma inv_conj_w_zpow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) (m : ℤ) :
    v⁻¹ * w ^ m * v = w ^ m * z ^ (-(m * γ)) := by
  have h1 : v⁻¹ * w ^ m * v = (v⁻¹ * w * v) ^ m := by
    simpa [inv_inv] using (conj_zpow (a := v⁻¹) (b := w) (i := m)).symm
  rw [h1, inv_conj_w hvz hvw, (hwz.zpow_right (-γ)).mul_zpow, ← zpow_mul]
  congr 2; ring

/-! ### Headline 1: Unified symmetric step-3 zero-drift bending -/

/-- **Unified Symmetric Step-3 Zero-Drift Bending.** -/
theorem step3_sym_bending {H : Type*} [Group H] {u v w z₁ z₂ : H} {k β₁ β₂ γ₁ γ₂ : ℤ}
    (huz₁ : Commute u z₁) (_huz₂ : Commute u z₂)
    (hvz₁ : Commute v z₁) (hvz₂ : Commute v z₂)
    (hwz₁ : Commute w z₁) (hwz₂ : Commute w z₂)
    (hz₁₂ : Commute z₁ z₂)
    (huw : u * w * u⁻¹ * w⁻¹ = z₁ ^ γ₁)
    (hvw : v * w * v⁻¹ * w⁻¹ = z₂ ^ γ₂)
    (huv : u * v * u⁻¹ * v⁻¹ = w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂)
    (hzd₁ : 2 * β₁ = (2 * k) * γ₁)
    (hzd₂ : 2 * β₂ = (2 * k) * γ₂)
    (hw4k : w ^ (4 * k) ≠ 1)
    (p q c₁ c₂ ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    u ^ (p + 1) * v ^ (q + ε) * z₁ ^ c₁ * z₂ ^ c₂ ≠
        u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂ ∧
      (u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂) *
        (u ^ (p + 1) * v ^ (q + ε) * z₁ ^ c₁ * z₂ ^ c₂)⁻¹ *
        (u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂) =
        u ^ (p - 1) * v ^ (q - ε) * z₁ ^ c₁ * z₂ ^ c₂ := by
  have hβ₁ : β₁ = k * γ₁ := by linarith
  have hβ₂ : β₂ = k * γ₂ := by linarith
  have huw_conj : u * w * u⁻¹ = w * z₁ ^ γ₁ := conj_of_comm_zpow hwz₁ huw
  have hvw_conj : v * w * v⁻¹ = w * z₂ ^ γ₂ := conj_of_comm_zpow hwz₂ hvw
  have hvw_pow : ∀ m : ℤ, v * w ^ m * v⁻¹ = w ^ m * z₂ ^ (m * γ₂) :=
    conj_zpow_of_mul_zpow hwz₂ hvw_conj
  have hvw_inv_pow : ∀ m : ℤ, v⁻¹ * w ^ m * v = w ^ m * z₂ ^ (-(m * γ₂)) :=
    inv_conj_w_zpow hwz₂ hvz₂ hvw_conj
  have huw_pow : ∀ m : ℤ, u * w ^ m * u⁻¹ = w ^ m * z₁ ^ (m * γ₁) :=
    conj_zpow_of_mul_zpow hwz₁ huw_conj
  have hwm_v_comm : ∀ m : ℤ, w ^ m * v * w ^ (-m) * v⁻¹ = z₂ ^ (-(m * γ₂)) := by
    intro m
    calc
      w ^ m * v * w ^ (-m) * v⁻¹ = w ^ m * (v * w ^ (-m) * v⁻¹) := by simp [mul_assoc]
      _ = w ^ m * (w ^ (-m) * z₂ ^ ((-m) * γ₂)) := by rw [hvw_pow (-m)]
      _ = (w ^ m * w ^ (-m)) * z₂ ^ (-(m * γ₂)) := by rw [← mul_assoc, neg_mul]
      _ = z₂ ^ (-(m * γ₂)) := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  constructor
  · intro heq
    have hcancel1 : u ^ (p + 1) * v ^ (q + ε) = u ^ p * w ^ (ε * k) * v ^ q :=
      mul_right_cancel (mul_right_cancel heq)
    have hcancel2 : u ^ p * (u * v ^ ε) * v ^ q = u ^ p * w ^ (ε * k) * v ^ q := by
      rw [← hcancel1, zpow_add, zpow_one, add_comm q ε, zpow_add]
      simp [mul_assoc]
    have huv_eq : u * v ^ ε = w ^ (ε * k) :=
      mul_left_cancel (mul_right_cancel hcancel2)
    have hu_eq : u = w ^ (ε * k) * v ^ (-ε) := by
      calc
        u = (u * v ^ ε) * v ^ (-ε) := by
          rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        _ = w ^ (ε * k) * v ^ (-ε) := by rw [huv_eq]
    have hw2k_eq : w ^ (2 * k) = z₂ ^ (-(k * γ₂)) := by
      rcases hε with rfl | rfl
      · have hu1 : u = w ^ k * v⁻¹ := by simpa using hu_eq
        have hz1_eq : z₁ ^ γ₁ = z₂ ^ (-γ₂) := by
          calc
            z₁ ^ γ₁ = u * w * u⁻¹ * w⁻¹ := huw.symm
            _ = w ^ k * (v⁻¹ * w * v) * w ^ (-k) * w⁻¹ := by
              rw [hu1]; simp [mul_inv_rev, ← zpow_neg, mul_assoc]
            _ = w ^ k * (w * z₂ ^ (-γ₂)) * w ^ (-k) * w⁻¹ := by
              rw [inv_conj_w hvz₂ hvw_conj]
            _ = (w ^ k * w * w ^ (-k) * w⁻¹) * z₂ ^ (-γ₂) := by
              have hc : Commute (w ^ (-k) * w⁻¹) (z₂ ^ (-γ₂)) :=
                (hwz₂.zpow_zpow (-k) (-γ₂)).mul_left (hwz₂.inv_left.zpow_right (-γ₂))
              calc
                w ^ k * (w * z₂ ^ (-γ₂)) * w ^ (-k) * w⁻¹
                    = w ^ k * w * (z₂ ^ (-γ₂) * (w ^ (-k) * w⁻¹)) := by simp only [mul_assoc]
                _ = w ^ k * w * ((w ^ (-k) * w⁻¹) * z₂ ^ (-γ₂)) := by rw [hc.symm.eq]
                _ = (w ^ k * w * w ^ (-k) * w⁻¹) * z₂ ^ (-γ₂) := by simp only [mul_assoc]
            _ = z₂ ^ (-γ₂) := by
              have hwk : w ^ k * w * w ^ (-k) * w⁻¹ = 1 := by
                rw [← zpow_add_one, ← zpow_add, ← zpow_neg_one, ← zpow_add,
                  show k + 1 + -k + -1 = 0 by ring, zpow_zero]
              rw [hwk, one_mul]
        have hz1_b : z₁ ^ β₁ = z₂ ^ (-(k * γ₂)) := by
          rw [hβ₁, mul_comm k γ₁, zpow_mul, hz1_eq, ← zpow_mul]
          congr 1; ring
        have huv_lhs : u * v * u⁻¹ * v⁻¹ = z₂ ^ (-(k * γ₂)) := by
          calc
            u * v * u⁻¹ * v⁻¹ = w ^ k * v⁻¹ * v * v * w ^ (-k) * v⁻¹ := by
              rw [hu1]; simp [mul_inv_rev, ← zpow_neg, mul_assoc]
            _ = w ^ k * v * w ^ (-k) * v⁻¹ := by simp [mul_assoc]
            _ = z₂ ^ (-(k * γ₂)) := hwm_v_comm k
        have heq_comm : w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂ = z₂ ^ (-(k * γ₂)) :=
          huv.symm.trans huv_lhs
        rw [hz1_b, hβ₂, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at heq_comm
        exact heq_comm
      · have hu1 : u = w ^ (-k) * v := by simpa using hu_eq
        have hz1_eq : z₁ ^ γ₁ = z₂ ^ γ₂ := by
          calc
            z₁ ^ γ₁ = u * w * u⁻¹ * w⁻¹ := huw.symm
            _ = w ^ (-k) * (v * w * v⁻¹) * w ^ k * w⁻¹ := by
              rw [hu1]; simp [mul_inv_rev, ← zpow_neg, mul_assoc]
            _ = w ^ (-k) * (w * z₂ ^ γ₂) * w ^ k * w⁻¹ := by rw [hvw_conj]
            _ = (w ^ (-k) * w * w ^ k * w⁻¹) * z₂ ^ γ₂ := by
              have hc : Commute (w ^ k * w⁻¹) (z₂ ^ γ₂) :=
                (hwz₂.zpow_zpow k γ₂).mul_left (hwz₂.inv_left.zpow_right γ₂)
              calc
                w ^ (-k) * (w * z₂ ^ γ₂) * w ^ k * w⁻¹
                    = w ^ (-k) * w * (z₂ ^ γ₂ * (w ^ k * w⁻¹)) := by simp only [mul_assoc]
                _ = w ^ (-k) * w * ((w ^ k * w⁻¹) * z₂ ^ γ₂) := by rw [hc.symm.eq]
                _ = (w ^ (-k) * w * w ^ k * w⁻¹) * z₂ ^ γ₂ := by simp only [mul_assoc]
            _ = z₂ ^ γ₂ := by
              have hwk : w ^ (-k) * w * w ^ k * w⁻¹ = 1 := by
                rw [← zpow_add_one, ← zpow_add, ← zpow_neg_one, ← zpow_add,
                  show -k + 1 + k + -1 = 0 by ring, zpow_zero]
              rw [hwk, one_mul]
        have hz1_b : z₁ ^ β₁ = z₂ ^ (k * γ₂) := by
          rw [hβ₁, mul_comm k γ₁, zpow_mul, hz1_eq, ← zpow_mul, mul_comm]
        have huv_lhs : u * v * u⁻¹ * v⁻¹ = z₂ ^ (k * γ₂) := by
          calc
            u * v * u⁻¹ * v⁻¹ = w ^ (-k) * v * v * v⁻¹ * w ^ k * v⁻¹ := by
              rw [hu1]; simp [mul_inv_rev, ← zpow_neg, mul_assoc]
            _ = w ^ (-k) * v * w ^ (-(-k)) * v⁻¹ := by simp [mul_assoc]
            _ = z₂ ^ (-((-k) * γ₂)) := hwm_v_comm (-k)
            _ = z₂ ^ (k * γ₂) := by congr 1; ring
        have heq_comm : w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂ = z₂ ^ (k * γ₂) :=
          huv.symm.trans huv_lhs
        rw [hz1_b, hβ₂] at heq_comm
        have h1 : w ^ (2 * k) * z₂ ^ (k * γ₂) = 1 :=
          mul_right_cancel (heq_comm.trans (one_mul _).symm)
        calc
          w ^ (2 * k) = (w ^ (2 * k) * z₂ ^ (k * γ₂)) * z₂ ^ (-(k * γ₂)) := by
            rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          _ = z₂ ^ (-(k * γ₂)) := by rw [h1, one_mul]
    have hcomm_v_w2k : v * w ^ (2 * k) * v⁻¹ = w ^ (2 * k) := by
      rw [hw2k_eq, (hvz₂.zpow_right (-(k * γ₂))).eq]; simp
    have hz2_triv : z₂ ^ (2 * k * γ₂) = 1 := by
      have h1 := hvw_pow (2 * k)
      rw [hcomm_v_w2k] at h1
      exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
    apply hw4k
    calc
      w ^ (4 * k) = (w ^ (2 * k)) ^ (2 : ℤ) := by rw [← zpow_mul]; congr 1; ring
      _ = (z₂ ^ (-(k * γ₂))) ^ (2 : ℤ) := by rw [hw2k_eq]
      _ = (z₂ ^ (2 * k * γ₂))⁻¹ := by rw [← zpow_mul, ← zpow_neg]; congr 1; ring
      _ = 1 := by rw [hz2_triv, inv_one]
  · -- Central coordinates `z₁ ^ c₁ * z₂ ^ c₂` commute with everything and pull straight out.
    let Z : H := z₁ ^ c₁ * z₂ ^ c₂
    have hpull_Z :
        (u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂) *
          (u ^ (p + 1) * v ^ (q + ε) * z₁ ^ c₁ * z₂ ^ c₂)⁻¹ *
          (u ^ p * w ^ (ε * k) * v ^ q * z₁ ^ c₁ * z₂ ^ c₂) =
        ((u ^ p * w ^ (ε * k) * v ^ q) * (u ^ (p + 1) * v ^ (q + ε))⁻¹ *
          (u ^ p * w ^ (ε * k) * v ^ q)) * z₁ ^ c₁ * z₂ ^ c₂ := by
      have hassoc : ∀ a : H, a * z₁ ^ c₁ * z₂ ^ c₂ = a * Z := fun a => mul_assoc a _ _
      rw [hassoc, hassoc, hassoc, mul_inv_rev]
      calc
        (u ^ p * w ^ (ε * k) * v ^ q) * Z * (Z⁻¹ * (u ^ (p + 1) * v ^ (q + ε))⁻¹) *
            ((u ^ p * w ^ (ε * k) * v ^ q) * Z)
            = (u ^ p * w ^ (ε * k) * v ^ q) * (Z * Z⁻¹) * (u ^ (p + 1) * v ^ (q + ε))⁻¹ *
              (u ^ p * w ^ (ε * k) * v ^ q) * Z := by simp only [mul_assoc]
        _ = ((u ^ p * w ^ (ε * k) * v ^ q) * (u ^ (p + 1) * v ^ (q + ε))⁻¹ *
              (u ^ p * w ^ (ε * k) * v ^ q)) * Z := by rw [mul_inv_cancel, mul_one]
    rw [hpull_Z]
    suffices hcore :
        (u ^ p * w ^ (ε * k) * v ^ q) * (u ^ (p + 1) * v ^ (q + ε))⁻¹ *
          (u ^ p * w ^ (ε * k) * v ^ q) =
        u ^ (p - 1) * v ^ (q - ε) by
      rw [hcore]
    have hreduce :
        (u ^ p * w ^ (ε * k) * v ^ q) * (u ^ (p + 1) * v ^ (q + ε))⁻¹ *
          (u ^ p * w ^ (ε * k) * v ^ q) =
        u ^ (p - 1) * (u * w ^ (ε * k) * v ^ (-ε) * u⁻¹ * w ^ (ε * k) * v ^ ε) * v ^ (q - ε) := by
      have hv1 : v ^ q * v ^ (-(q + ε)) = v ^ (-ε) := by rw [← zpow_add]; congr 1; ring
      have hu1 : u ^ (-(p + 1)) * u ^ p = u⁻¹ := by
        rw [← zpow_add, show -(p + 1) + p = -1 by ring, zpow_neg_one]
      have hu2 : u ^ p = u ^ (p - 1) * u := by
        rw [← zpow_add_one]; congr 1; ring
      have hv2 : v ^ q = v ^ ε * v ^ (q - ε) := by
        rw [← zpow_add]; congr 1; ring
      calc
        (u ^ p * w ^ (ε * k) * v ^ q) * (u ^ (p + 1) * v ^ (q + ε))⁻¹ *
            (u ^ p * w ^ (ε * k) * v ^ q)
            = u ^ p * w ^ (ε * k) * (v ^ q * v ^ (-(q + ε))) *
              (u ^ (-(p + 1)) * u ^ p) * w ^ (ε * k) * v ^ q := by
                simp only [mul_inv_rev, ← zpow_neg, mul_assoc]
        _ = u ^ p * w ^ (ε * k) * v ^ (-ε) * u⁻¹ * w ^ (ε * k) * v ^ q := by rw [hv1, hu1]
        _ = (u ^ (p - 1) * u) * w ^ (ε * k) * v ^ (-ε) * u⁻¹ * w ^ (ε * k) *
              (v ^ ε * v ^ (q - ε)) := by rw [← hu2, ← hv2]
        _ = u ^ (p - 1) * (u * w ^ (ε * k) * v ^ (-ε) * u⁻¹ * w ^ (ε * k) * v ^ ε) *
              v ^ (q - ε) := by simp only [mul_assoc]
    rw [hreduce]
    suffices hmid1 : u * w ^ (ε * k) * v ^ (-ε) * u⁻¹ * w ^ (ε * k) * v ^ ε = 1 by
      rw [hmid1, mul_one]
    have hu_wm : ∀ m : ℤ, u * w ^ m = w ^ m * u * z₁ ^ (m * γ₁) := fun m => by
      calc
        u * w ^ m = (u * w ^ m * u⁻¹) * u := by simp [mul_assoc]
        _ = w ^ m * z₁ ^ (m * γ₁) * u := by rw [huw_pow m]
        _ = w ^ m * u * z₁ ^ (m * γ₁) := by
          rw [mul_assoc, (huz₁.zpow_right (m * γ₁)).symm.eq, ← mul_assoc]
    have hwm_v : ∀ m : ℤ, w ^ m * v = v * w ^ m * z₂ ^ (-(m * γ₂)) := fun m => by
      calc
        w ^ m * v = v * (v⁻¹ * w ^ m * v) := by simp [mul_assoc]
        _ = v * (w ^ m * z₂ ^ (-(m * γ₂))) := by rw [hvw_inv_pow m]
        _ = v * w ^ m * z₂ ^ (-(m * γ₂)) := by simp [mul_assoc]
    have hwm_vinv : ∀ m : ℤ, w ^ m * v⁻¹ = v⁻¹ * w ^ m * z₂ ^ (m * γ₂) := fun m => by
      calc
        w ^ m * v⁻¹ = v⁻¹ * (v * w ^ m * v⁻¹) := by simp [mul_assoc]
        _ = v⁻¹ * (w ^ m * z₂ ^ (m * γ₂)) := by rw [hvw_pow m]
        _ = v⁻¹ * w ^ m * z₂ ^ (m * γ₂) := by simp [mul_assoc]
    have hz1_w : ∀ m n : ℤ, z₁ ^ m * w ^ n = w ^ n * z₁ ^ m :=
      fun m n => (hwz₁.zpow_zpow n m).symm.eq
    have hz2_w : ∀ m n : ℤ, z₂ ^ m * w ^ n = w ^ n * z₂ ^ m :=
      fun m n => (hwz₂.zpow_zpow n m).symm.eq
    have hz12_c : ∀ m n : ℤ, z₁ ^ m * z₂ ^ n = z₂ ^ n * z₁ ^ m := fun m n => (hz₁₂.zpow_zpow m n).eq
    have hmul_w : ∀ a b c d e f : ℤ,
        w ^ a * (w ^ b * z₁ ^ c * z₂ ^ d) * w ^ a * z₁ ^ e * z₂ ^ f =
          w ^ (a + b + a) * z₁ ^ (c + e) * z₂ ^ (d + f) := by
      intro a b c d e f
      calc
        w ^ a * (w ^ b * z₁ ^ c * z₂ ^ d) * w ^ a * z₁ ^ e * z₂ ^ f
            = w ^ a * w ^ b * z₁ ^ c * (z₂ ^ d * w ^ a) * z₁ ^ e * z₂ ^ f := by
              simp only [mul_assoc]
        _ = w ^ a * w ^ b * (z₁ ^ c * w ^ a) * (z₂ ^ d * z₁ ^ e) * z₂ ^ f := by
              rw [hz2_w]; simp only [mul_assoc]
        _ = (w ^ a * w ^ b * w ^ a) * (z₁ ^ c * z₁ ^ e) * (z₂ ^ d * z₂ ^ f) := by
              rw [hz1_w, ← hz12_c]; simp only [mul_assoc]
        _ = w ^ (a + b + a) * z₁ ^ (c + e) * z₂ ^ (d + f) := by
              rw [← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add]
    rcases hε with rfl | rfl
    · -- `ε = 1`: need `u * w^k * v⁻¹ * u⁻¹ * w^k * v = 1`.
      simp only [one_mul, zpow_neg_one, zpow_one]
      have huv_inv : u * v⁻¹ * u⁻¹ * v = w ^ (-(2 * k)) * z₁ ^ (-β₁) * z₂ ^ β₂ := by
        have h1 : u * v * u⁻¹ = w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂ * v := by
          calc
            u * v * u⁻¹ = (u * v * u⁻¹ * v⁻¹) * v := by simp [mul_assoc]
            _ = w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂ * v := by rw [huv]
        have h2 : u * v⁻¹ * u⁻¹ = v⁻¹ * z₂ ^ (-β₂) * z₁ ^ (-β₁) * w ^ (-(2 * k)) := by
          have := congrArg Inv.inv h1
          simpa [mul_inv_rev, mul_assoc, ← zpow_neg] using this
        have hcz : Commute (w ^ (-(2 * k)) * v) (z₂ ^ (-β₂) * z₁ ^ (-β₁)) :=
          ((hwz₂.zpow_zpow _ _).mul_right (hwz₁.zpow_zpow _ _)).mul_left
            ((hvz₂.zpow_right _).mul_right (hvz₁.zpow_right _))
        calc
          u * v⁻¹ * u⁻¹ * v
              = v⁻¹ * ((z₂ ^ (-β₂) * z₁ ^ (-β₁)) * (w ^ (-(2 * k)) * v)) := by
                rw [h2]; simp only [mul_assoc]
          _ = v⁻¹ * ((w ^ (-(2 * k)) * v) * (z₂ ^ (-β₂) * z₁ ^ (-β₁))) := by rw [hcz.symm.eq]
          _ = (v⁻¹ * w ^ (-(2 * k)) * v) * z₂ ^ (-β₂) * z₁ ^ (-β₁) := by simp only [mul_assoc]
          _ = (w ^ (-(2 * k)) * z₂ ^ (2 * k * γ₂)) * z₂ ^ (-β₂) * z₁ ^ (-β₁) := by
            rw [hvw_inv_pow (-(2 * k)), neg_mul, neg_neg]
          _ = w ^ (-(2 * k)) * (z₂ ^ (2 * k * γ₂) * z₂ ^ (-β₂)) * z₁ ^ (-β₁) := by
            simp only [mul_assoc]
          _ = w ^ (-(2 * k)) * z₂ ^ β₂ * z₁ ^ (-β₁) := by
            rw [← zpow_add, show 2 * k * γ₂ + -β₂ = β₂ by linarith]
          _ = w ^ (-(2 * k)) * z₁ ^ (-β₁) * z₂ ^ β₂ := by
            rw [mul_assoc, ← hz12_c, ← mul_assoc]
      have hc1 : Commute (v⁻¹ * u⁻¹ * v * w ^ k) (z₁ ^ (k * γ₁)) :=
        (((hvz₁.inv_left.zpow_right _).mul_left (huz₁.inv_left.zpow_right _)).mul_left
          (hvz₁.zpow_right _)).mul_left (hwz₁.zpow_zpow _ _)
      calc
        u * w ^ k * v⁻¹ * u⁻¹ * w ^ k * v
            = w ^ k * u * (z₁ ^ (k * γ₁) * (v⁻¹ * u⁻¹ * v * w ^ k)) * z₂ ^ (-(k * γ₂)) := by
              have hstep : u * w ^ k * v⁻¹ * u⁻¹ * w ^ k * v =
                  (u * w ^ k) * v⁻¹ * u⁻¹ * (w ^ k * v) := by simp only [mul_assoc]
              rw [hstep, hu_wm k, hwm_v k]; simp only [mul_assoc]
        _ = w ^ k * u * ((v⁻¹ * u⁻¹ * v * w ^ k) * z₁ ^ (k * γ₁)) * z₂ ^ (-(k * γ₂)) := by
              rw [hc1.symm.eq]
        _ = w ^ k * (u * v⁻¹ * u⁻¹ * v) * w ^ k * z₁ ^ (k * γ₁) * z₂ ^ (-(k * γ₂)) := by
              simp only [mul_assoc]
        _ = w ^ k * (w ^ (-(2 * k)) * z₁ ^ (-β₁) * z₂ ^ β₂) * w ^ k *
              z₁ ^ (k * γ₁) * z₂ ^ (-(k * γ₂)) := by rw [huv_inv]
        _ = w ^ (k + -(2 * k) + k) * z₁ ^ (-β₁ + k * γ₁) * z₂ ^ (β₂ + -(k * γ₂)) :=
              hmul_w _ _ _ _ _ _
        _ = 1 := by
              rw [show k + -(2 * k) + k = 0 by ring, show -β₁ + k * γ₁ = 0 by linarith,
                show β₂ + -(k * γ₂) = 0 by linarith, zpow_zero, zpow_zero, zpow_zero,
                mul_one, mul_one]
    · -- `ε = -1`: need `u * w^(-k) * v * u⁻¹ * w^(-k) * v⁻¹ = 1`.
      simp only [neg_one_mul, neg_neg, zpow_one, zpow_neg_one]
      have hc1 : Commute (v * u⁻¹ * v⁻¹ * w ^ (-k)) (z₁ ^ ((-k) * γ₁)) :=
        (((hvz₁.zpow_right _).mul_left (huz₁.inv_left.zpow_right _)).mul_left
          (hvz₁.inv_left.zpow_right _)).mul_left (hwz₁.zpow_zpow _ _)
      calc
        u * w ^ (-k) * v * u⁻¹ * w ^ (-k) * v⁻¹
            = w ^ (-k) * u * (z₁ ^ ((-k) * γ₁) * (v * u⁻¹ * v⁻¹ * w ^ (-k))) *
                z₂ ^ ((-k) * γ₂) := by
              have hstep : u * w ^ (-k) * v * u⁻¹ * w ^ (-k) * v⁻¹ =
                  (u * w ^ (-k)) * v * u⁻¹ * (w ^ (-k) * v⁻¹) := by simp only [mul_assoc]
              rw [hstep, hu_wm (-k), hwm_vinv (-k)]; simp only [mul_assoc]
        _ = w ^ (-k) * u * ((v * u⁻¹ * v⁻¹ * w ^ (-k)) * z₁ ^ ((-k) * γ₁)) *
                z₂ ^ ((-k) * γ₂) := by rw [hc1.symm.eq]
        _ = w ^ (-k) * (u * v * u⁻¹ * v⁻¹) * w ^ (-k) *
              z₁ ^ ((-k) * γ₁) * z₂ ^ ((-k) * γ₂) := by simp only [mul_assoc]
        _ = w ^ (-k) * (w ^ (2 * k) * z₁ ^ β₁ * z₂ ^ β₂) * w ^ (-k) *
              z₁ ^ ((-k) * γ₁) * z₂ ^ ((-k) * γ₂) := by rw [huv]
        _ = w ^ (-k + 2 * k + -k) * z₁ ^ (β₁ + (-k) * γ₁) * z₂ ^ (β₂ + (-k) * γ₂) :=
              hmul_w _ _ _ _ _ _
        _ = 1 := by
              rw [show -k + 2 * k + -k = 0 by ring, show β₁ + (-k) * γ₁ = 0 by linarith,
                show β₂ + (-k) * γ₂ = 0 by linarith, zpow_zero, zpow_zero, zpow_zero,
                mul_one, mul_one]

/-! ### Headline 2: Symmetric step-3 power-commutator law -/

/-- **Symmetric Step-3 Power-Commutator Law.** -/
theorem step3_sym_commutator_pow {H : Type*} [Group H] {u v w z₁ z₂ : H} {α β₁ β₂ γ₁ γ₂ : ℤ}
    (huz₁ : Commute u z₁) (huz₂ : Commute u z₂)
    (hvz₁ : Commute v z₁) (hvz₂ : Commute v z₂)
    (hwz₁ : Commute w z₁) (hwz₂ : Commute w z₂)
    (hz₁₂ : Commute z₁ z₂)
    (huw : u * w * u⁻¹ * w⁻¹ = z₁ ^ γ₁)
    (hvw : v * w * v⁻¹ * w⁻¹ = z₂ ^ γ₂)
    (huv : u * v * u⁻¹ * v⁻¹ = w ^ α * z₁ ^ β₁ * z₂ ^ β₂)
    (hzd₁ : 2 * β₁ = α * γ₁)
    (hzd₂ : 2 * β₂ = α * γ₂)
    (p q : ℕ) :
    u ^ p * v ^ q * (u ^ p)⁻¹ * (v ^ q)⁻¹ =
      w ^ (α * (p : ℤ) * (q : ℤ)) *
        z₁ ^ (β₁ * (p : ℤ) ^ 2 * (q : ℤ)) *
        z₂ ^ (β₂ * (p : ℤ) * (q : ℤ) ^ 2) := by
  have huw_conj : u * w * u⁻¹ = w * z₁ ^ γ₁ := conj_of_comm_zpow hwz₁ huw
  have hvw_conj : v * w * v⁻¹ = w * z₂ ^ γ₂ := conj_of_comm_zpow hwz₂ hvw
  have huw_pow : ∀ m : ℤ, u * w ^ m * u⁻¹ = w ^ m * z₁ ^ (m * γ₁) :=
    conj_zpow_of_mul_zpow hwz₁ huw_conj
  have hz1_w : ∀ m n : ℤ, z₁ ^ m * w ^ n = w ^ n * z₁ ^ m :=
    fun m n => (hwz₁.zpow_zpow n m).symm.eq
  have hz2_w : ∀ m n : ℤ, z₂ ^ m * w ^ n = w ^ n * z₂ ^ m :=
    fun m n => (hwz₂.zpow_zpow n m).symm.eq
  have hz12_c : ∀ m n : ℤ, z₁ ^ m * z₂ ^ n = z₂ ^ n * z₁ ^ m := fun m n => (hz₁₂.zpow_zpow m n).eq
  have hmul3 : ∀ a1 b1 c1 a2 b2 c2 : ℤ,
      (w ^ a1 * z₁ ^ b1 * z₂ ^ c1) * (w ^ a2 * z₁ ^ b2 * z₂ ^ c2) =
        w ^ (a1 + a2) * z₁ ^ (b1 + b2) * z₂ ^ (c1 + c2) := by
    intro a1 b1 c1 a2 b2 c2
    calc
      (w ^ a1 * z₁ ^ b1 * z₂ ^ c1) * (w ^ a2 * z₁ ^ b2 * z₂ ^ c2)
          = w ^ a1 * z₁ ^ b1 * (z₂ ^ c1 * w ^ a2) * z₁ ^ b2 * z₂ ^ c2 := by simp only [mul_assoc]
      _ = w ^ a1 * (z₁ ^ b1 * w ^ a2) * (z₂ ^ c1 * z₁ ^ b2) * z₂ ^ c2 := by
            rw [hz2_w]; simp only [mul_assoc]
      _ = (w ^ a1 * w ^ a2) * (z₁ ^ b1 * z₁ ^ b2) * (z₂ ^ c1 * z₂ ^ c2) := by
            rw [hz1_w, ← hz12_c]; simp only [mul_assoc]
      _ = w ^ (a1 + a2) * z₁ ^ (b1 + b2) * z₂ ^ (c1 + c2) := by
            rw [← zpow_add, ← zpow_add, ← zpow_add]
  -- Step 1: induction on `p` with `q = 1`.
  have hstep_p : ∀ n : ℕ, u ^ n * v * (u ^ n)⁻¹ * v⁻¹ =
      w ^ (α * (n : ℤ)) * z₁ ^ (β₁ * (n : ℤ) ^ 2) * z₂ ^ (β₂ * (n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomm_succ : u ^ (n + 1) * v * (u ^ (n + 1))⁻¹ * v⁻¹ =
          (u * (u ^ n * v * (u ^ n)⁻¹ * v⁻¹) * u⁻¹) * (u * v * u⁻¹ * v⁻¹) := by
        rw [pow_succ', mul_inv_rev]; simp [mul_assoc]
      rw [hcomm_succ, ih, huv]
      have hconj : u * (w ^ (α * (n : ℤ)) * z₁ ^ (β₁ * (n : ℤ) ^ 2) * z₂ ^ (β₂ * (n : ℤ))) * u⁻¹ =
          w ^ (α * (n : ℤ)) * z₁ ^ (α * (n : ℤ) * γ₁ + β₁ * (n : ℤ) ^ 2) * z₂ ^ (β₂ * (n : ℤ)) := by
        calc
          u * (w ^ (α * (n : ℤ)) * z₁ ^ (β₁ * (n : ℤ) ^ 2) * z₂ ^ (β₂ * (n : ℤ))) * u⁻¹
              = (u * w ^ (α * (n : ℤ)) * u⁻¹) *
                (u * z₁ ^ (β₁ * (n : ℤ) ^ 2) * u⁻¹) *
                (u * z₂ ^ (β₂ * (n : ℤ)) * u⁻¹) := by simp [mul_assoc]
          _ = (w ^ (α * (n : ℤ)) * z₁ ^ (α * (n : ℤ) * γ₁)) *
                z₁ ^ (β₁ * (n : ℤ) ^ 2) * z₂ ^ (β₂ * (n : ℤ)) := by
                rw [huw_pow, (huz₁.zpow_right _).eq, (huz₂.zpow_right _).eq]; simp
          _ = w ^ (α * (n : ℤ)) * z₁ ^ (α * (n : ℤ) * γ₁ + β₁ * (n : ℤ) ^ 2) *
                z₂ ^ (β₂ * (n : ℤ)) := by
                rw [mul_assoc (w ^ _), ← zpow_add]
      rw [hconj, hmul3]
      have h1 : α * (n : ℤ) + α = α * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : α * (n : ℤ) * γ₁ + β₁ * (n : ℤ) ^ 2 + β₁ = β₁ * ((n + 1 : ℕ) : ℤ) ^ 2 := by
        have h2b : α * (n : ℤ) * γ₁ = (n : ℤ) * (2 * β₁) := by
          calc
            α * (n : ℤ) * γ₁ = (n : ℤ) * (α * γ₁) := by ring
            _ = (n : ℤ) * (2 * β₁) := by rw [← hzd₁]
        rw [h2b]; push_cast; ring
      have h3 : β₂ * (n : ℤ) + β₂ = β₂ * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2, h3]
  -- Step 2: fix `U = u ^ p`, induce on `q`.
  let U := u ^ p
  let α' := α * (p : ℤ)
  let β₁' := β₁ * (p : ℤ) ^ 2
  let β₂' := β₂ * (p : ℤ)
  have hUv : U * v * U⁻¹ * v⁻¹ = w ^ α' * z₁ ^ β₁' * z₂ ^ β₂' := hstep_p p
  have hstep_q : ∀ m : ℕ, U * v ^ m * U⁻¹ * (v ^ m)⁻¹ =
      w ^ (α' * (m : ℤ)) * z₁ ^ (β₁' * (m : ℤ)) * z₂ ^ (β₂' * (m : ℤ) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcomm_succ : U * v ^ (m + 1) * U⁻¹ * (v ^ (m + 1))⁻¹ =
          (U * v ^ m * U⁻¹ * (v ^ m)⁻¹) * (v ^ m * (U * v * U⁻¹ * v⁻¹) * (v ^ m)⁻¹) := by
        rw [pow_succ, mul_inv_rev]; simp [mul_assoc]
      rw [hcomm_succ, ih, hUv]
      have hvm_w : ∀ t : ℤ, v ^ m * w ^ t * (v ^ m)⁻¹ = w ^ t * z₂ ^ ((m : ℤ) * t * γ₂) := by
        intro t
        have h1 : v ^ m * w * (v ^ m)⁻¹ = w * z₂ ^ ((m : ℤ) * γ₂) := by
          simpa using heisenberg_conj_pow hwz₂ hvz₂ hvw_conj 1 m
        have h2 : v ^ m * w ^ t * (v ^ m)⁻¹ = (v ^ m * w * (v ^ m)⁻¹) ^ t := conj_zpow.symm
        rw [h2, h1, (hwz₂.zpow_right _).mul_zpow, ← zpow_mul]
        congr 2; ring
      have hconj : v ^ m * (w ^ α' * z₁ ^ β₁' * z₂ ^ β₂') * (v ^ m)⁻¹ =
          w ^ α' * z₁ ^ β₁' * z₂ ^ ((m : ℤ) * α' * γ₂ + β₂') := by
        calc
          v ^ m * (w ^ α' * z₁ ^ β₁' * z₂ ^ β₂') * (v ^ m)⁻¹
              = (v ^ m * w ^ α' * (v ^ m)⁻¹) *
                (v ^ m * z₁ ^ β₁' * (v ^ m)⁻¹) *
                (v ^ m * z₂ ^ β₂' * (v ^ m)⁻¹) := by simp [mul_assoc]
          _ = w ^ α' * (z₂ ^ ((m : ℤ) * α' * γ₂) * z₁ ^ β₁') * z₂ ^ β₂' := by
                rw [hvm_w, ((hvz₁.pow_left m).zpow_right _).eq,
                  ((hvz₂.pow_left m).zpow_right _).eq]; simp [mul_assoc]
          _ = w ^ α' * z₁ ^ β₁' * (z₂ ^ ((m : ℤ) * α' * γ₂) * z₂ ^ β₂') := by
                rw [← hz12_c]; simp only [mul_assoc]
          _ = w ^ α' * z₁ ^ β₁' * z₂ ^ ((m : ℤ) * α' * γ₂ + β₂') := by
                rw [← zpow_add]
      rw [hconj, hmul3]
      have h1 : α' * (m : ℤ) + α' = α' * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : β₁' * (m : ℤ) + β₁' = β₁' * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have h3 : β₂' * (m : ℤ) ^ 2 + ((m : ℤ) * α' * γ₂ + β₂') = β₂' * ((m + 1 : ℕ) : ℤ) ^ 2 := by
        have h2b : (m : ℤ) * α' * γ₂ = (m : ℤ) * (2 * β₂') := by
          simp only [α', β₂']
          calc
            (m : ℤ) * (α * (p : ℤ)) * γ₂ = (m : ℤ) * (p : ℤ) * (α * γ₂) := by ring
            _ = (m : ℤ) * (p : ℤ) * (2 * β₂) := by rw [← hzd₂]
            _ = (m : ℤ) * (2 * (β₂ * (p : ℤ))) := by ring
        rw [h2b]; push_cast; ring
      rw [h1, h2, h3]
  simpa only [U, α', β₁', β₂', mul_assoc] using hstep_q q

end Collision.Chevalley.Proof
