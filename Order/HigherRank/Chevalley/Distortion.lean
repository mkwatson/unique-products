/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.HigherRank.Chevalley.Uniform
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Distortion barriers for `G₂` dodecagons and higher-rank Chevalley systems

Proves Headlines 7, 8, 18, and 19:
* `g2Dodecagon_zero_translation_length`
* `not_isG2Dodecagon_of_pos_translation_length`
* `chevalley_zero_translation_length`
* `not_chevalley_of_pos_translation_length`
-/

@[expose] public section

namespace Collision.Chevalley.Proof

open Filter

/-! ### Elementary inequalities for group length functions -/

private lemma length_pow_le {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (g : H) (k : ℕ) : ℓ (g ^ k) ≤ (k : ℝ) * ℓ g := by
  induction k with
  | zero => simp [hℓ.map_one]
  | succ k ih =>
    rw [pow_succ]
    calc
      ℓ (g ^ k * g) ≤ ℓ (g ^ k) + ℓ g := hℓ.triangle _ _
      _ ≤ (k : ℝ) * ℓ g + ℓ g := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * ℓ g := by push_cast; ring

private lemma length_zpow_natAbs_eq {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (g : H) (m : ℤ) : ℓ (g ^ m.natAbs) = ℓ (g ^ m) := by
  cases m with
  | ofNat k => simp
  | negSucc k =>
    have h1 : g ^ Int.negSucc k = (g ^ (k + 1))⁻¹ := zpow_negSucc g k
    rw [h1, hℓ.symm]
    rfl

private lemma length_commutator_pow_le {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (a b : H) (q : ℕ) :
    ℓ (a ^ q * b ^ q * (a ^ q)⁻¹ * (b ^ q)⁻¹) ≤ 2 * (q : ℝ) * (ℓ a + ℓ b) := by
  have ha := length_pow_le hℓ a q
  have hb := length_pow_le hℓ b q
  calc
    ℓ (a ^ q * b ^ q * (a ^ q)⁻¹ * (b ^ q)⁻¹)
        ≤ ℓ (a ^ q * b ^ q * (a ^ q)⁻¹) + ℓ (b ^ q)⁻¹ := hℓ.triangle _ _
    _ ≤ (ℓ (a ^ q * b ^ q) + ℓ (a ^ q)⁻¹) + ℓ (b ^ q)⁻¹ := by
          linarith [hℓ.triangle (a ^ q * b ^ q) (a ^ q)⁻¹]
    _ ≤ ((ℓ (a ^ q) + ℓ (b ^ q)) + ℓ (a ^ q)⁻¹) + ℓ (b ^ q)⁻¹ := by
          linarith [hℓ.triangle (a ^ q) (b ^ q)]
    _ = 2 * ℓ (a ^ q) + 2 * ℓ (b ^ q) := by rw [hℓ.symm, hℓ.symm]; ring
    _ ≤ 2 * (q : ℝ) * (ℓ a + ℓ b) := by linarith

/-! ### General `O(n^{1/2})` Heisenberg growth and zero translation length -/

private lemma heisenberg_sqrt_growth {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    {v w z : H} {γ : ℤ} (hγ : γ ≠ 0) (hvz : Commute v z) (hwz : Commute w z)
    (hcomm : v * w * v⁻¹ * w⁻¹ = z ^ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ℓ (z ^ n) ≤ C * ((Nat.sqrt n : ℝ) + 1) := by
  let g : ℕ := γ.natAbs
  have hg_pos : 0 < g := Int.natAbs_pos.mpr hγ
  have hconj : v * w * v⁻¹ = w * z ^ γ := conj_of_comm_zpow hwz hcomm
  have hquad : ∀ q : ℕ, ℓ (z ^ (g * q ^ 2)) ≤ 2 * (q : ℝ) * (ℓ v + ℓ w) := by
    intro q
    have hp := heisenberg_conj_pow hwz hvz hconj q q
    have hcommq : v ^ q * w ^ q * (v ^ q)⁻¹ * (w ^ q)⁻¹ = z ^ (((q * q : ℤ) * γ)) := by
      rw [hp, ((hwz.pow_left q).zpow_right _).eq]
      simp [mul_assoc]
    have habs : ((q * q : ℤ) * γ).natAbs = g * q ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      ring
    calc
      ℓ (z ^ (g * q ^ 2)) = ℓ (z ^ (((q * q : ℤ) * γ)).natAbs) := by rw [habs]
      _ = ℓ (z ^ (((q * q : ℤ) * γ))) := length_zpow_natAbs_eq hℓ z _
      _ = ℓ (v ^ q * w ^ q * (v ^ q)⁻¹ * (w ^ q)⁻¹) := by rw [← hcommq]
      _ ≤ 2 * (q : ℝ) * (ℓ v + ℓ w) := length_commutator_pow_le hℓ v w q
  refine ⟨2 * (ℓ v + ℓ w) + 2 * (g : ℝ) * ℓ z, by
    have := hℓ.nonneg v; have := hℓ.nonneg w; have := hℓ.nonneg z; positivity, ?_⟩
  intro n
  let q := Nat.sqrt (n / g)
  have hq_sq : q ^ 2 ≤ n / g := by simpa [sq] using Nat.sqrt_le (n / g)
  have hq_le_n : g * q ^ 2 ≤ n :=
    (Nat.mul_le_mul_left g hq_sq).trans (Nat.mul_div_le n g)
  have hq_lt_succ : n / g < (q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n / g)
  have hlt_n : n < g * (q + 1) ^ 2 := by
    have h1 : n / g + 1 ≤ (q + 1) ^ 2 := hq_lt_succ
    have h2 : n < g * (n / g + 1) := by
      have hmod := Nat.div_add_mod n g
      have hrm := Nat.mod_lt n hg_pos
      nlinarith
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left g h1)
  let r := n - g * q ^ 2
  have hn_eq : g * q ^ 2 + r = n := Nat.add_sub_of_le hq_le_n
  have hr_le : r ≤ 2 * g * (q + 1) := by
    have hdiff : g * (q + 1) ^ 2 = g * q ^ 2 + g * (2 * q + 1) := by ring
    nlinarith
  have hq_le_sqrt : q ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (Nat.div_le_self n g)
  have hq_le_sqrtR : (q : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_le.mpr hq_le_sqrt
  have hr_leR : (r : ℝ) ≤ 2 * (g : ℝ) * ((Nat.sqrt n : ℝ) + 1) := by
    have hr' : (r : ℝ) ≤ 2 * (g : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hr_le
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := by positivity
    nlinarith
  have hlv := hℓ.nonneg v
  have hlw := hℓ.nonneg w
  have hlz := hℓ.nonneg z
  calc
    ℓ (z ^ n) = ℓ (z ^ (g * q ^ 2) * z ^ r) := by rw [← pow_add, hn_eq]
    _ ≤ ℓ (z ^ (g * q ^ 2)) + ℓ (z ^ r) := hℓ.triangle _ _
    _ ≤ 2 * (q : ℝ) * (ℓ v + ℓ w) + (r : ℝ) * ℓ z := by linarith [hquad q, length_pow_le hℓ z r]
    _ ≤ 2 * ((Nat.sqrt n : ℝ) + 1) * (ℓ v + ℓ w) +
          (2 * (g : ℝ) * ((Nat.sqrt n : ℝ) + 1)) * ℓ z := by nlinarith
    _ = (2 * (ℓ v + ℓ w) + 2 * (g : ℝ) * ℓ z) * ((Nat.sqrt n : ℝ) + 1) := by ring

private lemma tendsto_zero_of_sqrt_growth {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    {z : H} {C : ℝ} (hC0 : 0 ≤ C) (hgrowth : ∀ n : ℕ, ℓ (z ^ n) ≤ C * ((Nat.sqrt n : ℝ) + 1)) :
    Tendsto (fun n : ℕ => ℓ (z ^ n) / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  let K := max M 1
  refine ⟨K ^ 2, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hℓ.nonneg _) (Nat.cast_nonneg n))]
  have hK_pos : 1 ≤ K := le_max_right M 1
  have hK_le_sqrt : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hsq_le : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
    have : 0 < Nat.sqrt n := lt_of_lt_of_le (by omega) hK_le_sqrt
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hsq_leR : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq_le
  have hs_ge_K : (K : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_le.mpr hK_le_sqrt
  have h2C_lt : 2 * C < ε * (K : ℝ) := by
    have hM_le_K : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left M 1)
    have hlt : 2 * C / ε < (K : ℝ) := lt_of_lt_of_le hM hM_le_K
    linarith [(div_lt_iff₀ hε).mp hlt]
  have hnum : C * ((Nat.sqrt n : ℝ) + 1) < ε * (n : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) + 1 ≤ 2 * (Nat.sqrt n : ℝ) := by
      have : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
        have : 1 ≤ Nat.sqrt n := le_trans hK_pos hK_le_sqrt
        exact_mod_cast this
      linarith
    have h2 : C * ((Nat.sqrt n : ℝ) + 1) ≤ 2 * C * (Nat.sqrt n : ℝ) := by nlinarith
    have h3 : 2 * C * (Nat.sqrt n : ℝ) < ε * (K : ℝ) * (Nat.sqrt n : ℝ) :=
      mul_lt_mul_of_pos_right h2C_lt hs_pos
    have h4 : ε * (K : ℝ) * (Nat.sqrt n : ℝ) ≤ ε * (Nat.sqrt n : ℝ) ^ 2 := by
      have hks : (K : ℝ) * (Nat.sqrt n : ℝ) ≤ (Nat.sqrt n : ℝ) ^ 2 := by nlinarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hks hε.le
    have h5 : ε * (Nat.sqrt n : ℝ) ^ 2 ≤ ε * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsq_leR hε.le
    linarith
  exact (div_lt_iff₀ hn_pos).mpr (lt_of_le_of_lt (hgrowth n) hnum)

/-! ### General `O(n^{3/4})` symmetric step-3 zero translation length -/

private lemma tendsto_zero_of_step3_bound {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) {w : H} {a b : ℕ} (ha_pos : 0 < a)
    {C0 Cz : ℝ} (hC0 : 0 ≤ C0) (hCz0 : 0 ≤ Cz)
    (hstep3 : ∀ q : ℕ, ℓ (w ^ (a * q ^ 2)) ≤
      C0 * (q : ℝ) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1)) :
    Tendsto (fun n : ℕ => ℓ (w ^ n) / (n : ℝ)) atTop (nhds 0) := by
  let K1 : ℝ := C0 + 2 * (a : ℝ) * ℓ w + Cz
  have hK1_0 : 0 ≤ K1 := by have := hℓ.nonneg w; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q1, hQ1⟩ := exists_nat_gt (4 * K1 / ε)
  obtain ⟨Q2, hQ2⟩ := exists_nat_gt ((4 * Cz ^ 2 * (b : ℝ)) / ε ^ 2)
  let Q := max (max Q1 Q2) 1
  refine ⟨a * Q ^ 2, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hℓ.nonneg _) (Nat.cast_nonneg n))]
  let q := Nat.sqrt (n / a)
  have hQ_pos : 1 ≤ Q := le_max_right _ 1
  have hQ_le_q : Q ≤ q := by
    apply Nat.le_sqrt.mpr
    have hdiv : Q ^ 2 ≤ n / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by simpa [mul_comm] using hn)
    simpa [sq] using hdiv
  have hq_sq : q ^ 2 ≤ n / a := by simpa [sq] using Nat.sqrt_le (n / a)
  have hq_le_n : a * q ^ 2 ≤ n := (Nat.mul_le_mul_left a hq_sq).trans (Nat.mul_div_le n a)
  have hq_lt_succ : n / a < (q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n / a)
  have hlt_n : n < a * (q + 1) ^ 2 := by
    have h1 : n / a + 1 ≤ (q + 1) ^ 2 := hq_lt_succ
    have h2 : n < a * (n / a + 1) := by
      have hmod := Nat.div_add_mod n a
      have hrm := Nat.mod_lt n ha_pos
      nlinarith
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left a h1)
  let r := n - a * q ^ 2
  have hn_eq : a * q ^ 2 + r = n := Nat.add_sub_of_le hq_le_n
  have hr_le : r ≤ 2 * a * (q + 1) := by
    have hdiff : a * (q + 1) ^ 2 = a * q ^ 2 + a * (2 * q + 1) := by ring
    nlinarith
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := le_trans hQ_pos hQ_le_q
    exact_mod_cast this
  have hq2_le_n : (q : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : q ^ 2 ≤ n := (Nat.le_mul_of_pos_left (q ^ 2) ha_pos).trans hq_le_n
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hlin_bound : K1 * ((q : ℝ) + 1) < (ε / 2) * (q : ℝ) ^ 2 := by
    have hQ1_le : (Q1 : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left Q1 Q2) (le_max_left _ 1)) hQ_le_q)
    have hlt : 4 * K1 / ε < (q : ℝ) := lt_of_lt_of_le hQ1 hQ1_le
    have h4K1 : 4 * K1 < ε * (q : ℝ) := by linarith [(div_lt_iff₀ hε).mp hlt]
    have h1 : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by linarith
    have h2 : K1 * ((q : ℝ) + 1) ≤ 2 * K1 * (q : ℝ) := by nlinarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have h3 : 2 * K1 * (q : ℝ) < (ε / 2) * (q : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_right h4K1 hq_pos
      linarith
    linarith
  have hcub_bound : Cz * (Nat.sqrt (b * q ^ 3) : ℝ) < (ε / 2) * (q : ℝ) ^ 2 := by
    have hQ2_le : (Q2 : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_right Q1 Q2) (le_max_left _ 1)) hQ_le_q)
    have hlt : 4 * Cz ^ 2 * (b : ℝ) / ε ^ 2 < (q : ℝ) := lt_of_lt_of_le hQ2 hQ2_le
    have hsq_lt : 4 * Cz ^ 2 * (b : ℝ) < ε ^ 2 * (q : ℝ) := by
      linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt]
    have hs_sq : ((Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 ≤ (b : ℝ) * (q : ℝ) ^ 3 := by
      have : (Nat.sqrt (b * q ^ 3)) ^ 2 ≤ b * q ^ 3 := by
        simpa [sq] using Nat.sqrt_le (b * q ^ 3)
      exact_mod_cast this
    have hlhs_sq : (Cz * (Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 < ((ε / 2) * (q : ℝ) ^ 2) ^ 2 := by
      have h1 : (Cz * (Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 ≤ Cz ^ 2 * ((b : ℝ) * (q : ℝ) ^ 3) := by
        have := mul_le_mul_of_nonneg_left hs_sq (sq_nonneg Cz)
        linarith [show (Cz * (Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 =
          Cz ^ 2 * ((Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 by ring]
      have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
      have h2 : Cz ^ 2 * ((b : ℝ) * (q : ℝ) ^ 3) < (ε / 2) ^ 2 * (q : ℝ) ^ 4 := by
        have := mul_lt_mul_of_pos_right hsq_lt hq3_pos
        linarith [show (ε / 2) ^ 2 * (q : ℝ) ^ 4 = (ε ^ 2 * (q : ℝ)) * (q : ℝ) ^ 3 / 4 by ring,
          show 4 * Cz ^ 2 * (b : ℝ) * (q : ℝ) ^ 3 = 4 * (Cz ^ 2 * ((b : ℝ) * (q : ℝ) ^ 3)) by ring]
      linarith [show ((ε / 2) * (q : ℝ) ^ 2) ^ 2 = (ε / 2) ^ 2 * (q : ℝ) ^ 4 by ring]
    have hnonneg1 : 0 ≤ Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by positivity
    have hnonneg2 : 0 ≤ (ε / 2) * (q : ℝ) ^ 2 := by positivity
    nlinarith
  have htotal : ℓ (w ^ n) < ε * (n : ℝ) := by
    have hlw := hℓ.nonneg w
    have hr_leR : (r : ℝ) ≤ 2 * (a : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hr_le
    have hwn : ℓ (w ^ n) ≤ K1 * ((q : ℝ) + 1) + Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by
      have hstep := hstep3 q
      have hpow := length_pow_le hℓ w r
      have hrw : (r : ℝ) * ℓ w ≤ (2 * (a : ℝ) * ((q : ℝ) + 1)) * ℓ w :=
        mul_le_mul_of_nonneg_right hr_leR hlw
      calc
        ℓ (w ^ n) = ℓ (w ^ (a * q ^ 2) * w ^ r) := by rw [← pow_add, hn_eq]
        _ ≤ ℓ (w ^ (a * q ^ 2)) + ℓ (w ^ r) := hℓ.triangle _ _
        _ ≤ (C0 * (q : ℝ) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1)) +
              (2 * (a : ℝ) * ((q : ℝ) + 1)) * ℓ w := by linarith
        _ ≤ K1 * ((q : ℝ) + 1) + Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by
              have hC0q : C0 * (q : ℝ) ≤ C0 * ((q : ℝ) + 1) := by linarith
              have hCz1 : Cz ≤ Cz * ((q : ℝ) + 1) := by nlinarith
              have hK1eq : K1 * ((q : ℝ) + 1) =
                  C0 * ((q : ℝ) + 1) + (2 * (a : ℝ) * ((q : ℝ) + 1)) * ℓ w +
                    Cz * ((q : ℝ) + 1) := by simp only [K1]; ring
              linarith
    have hq2_eps : ε * (q : ℝ) ^ 2 ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hq2_le_n hε.le
    linarith
  exact (div_lt_iff₀ hn_pos).mpr htotal

private lemma tendsto_zero_of_step3_sym_growth {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    {u v w z₁ z₂ : H} {α β₁ β₂ γ₁ γ₂ : ℤ} (hα : α ≠ 0)
    (huz₁ : Commute u z₁) (huz₂ : Commute u z₂)
    (hvz₁ : Commute v z₁) (hvz₂ : Commute v z₂)
    (hwz₁ : Commute w z₁) (hwz₂ : Commute w z₂)
    (hz₁₂ : Commute z₁ z₂)
    (huw : u * w * u⁻¹ * w⁻¹ = z₁ ^ γ₁)
    (hvw : v * w * v⁻¹ * w⁻¹ = z₂ ^ γ₂)
    (huv : u * v * u⁻¹ * v⁻¹ = w ^ α * z₁ ^ β₁ * z₂ ^ β₂)
    (hzd₁ : 2 * β₁ = α * γ₁) (hzd₂ : 2 * β₂ = α * γ₂)
    {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hgz₁ : ∀ n : ℕ, ℓ (z₁ ^ n) ≤ C₁ * ((Nat.sqrt n : ℝ) + 1))
    (hgz₂ : ∀ n : ℕ, ℓ (z₂ ^ n) ≤ C₂ * ((Nat.sqrt n : ℝ) + 1)) :
    Tendsto (fun n : ℕ => ℓ (w ^ n) / (n : ℝ)) atTop (nhds 0) := by
  let a : ℕ := α.natAbs
  let b₁ : ℕ := β₁.natAbs
  let b₂ : ℕ := β₂.natAbs
  let b : ℕ := max b₁ b₂
  let Cz : ℝ := C₁ + C₂
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hα
  have hCz0 : 0 ≤ Cz := by positivity
  have hC0 : 0 ≤ 2 * (ℓ u + ℓ v) := by
    have := hℓ.nonneg u; have := hℓ.nonneg v; positivity
  apply tendsto_zero_of_step3_bound hℓ ha_pos hC0 hCz0 (b := b)
  intro q
  have hcomm := step3_sym_commutator_pow huz₁ huz₂ hvz₁ hvz₂ hwz₁ hwz₂ hz₁₂
    huw hvw huv hzd₁ hzd₂ q q
  have hweq : w ^ (α * (q : ℤ) * (q : ℤ)) =
      (u ^ q * v ^ q * (u ^ q)⁻¹ * (v ^ q)⁻¹) *
        (z₂ ^ (β₂ * (q : ℤ) * (q : ℤ) ^ 2))⁻¹ *
        (z₁ ^ (β₁ * (q : ℤ) ^ 2 * (q : ℤ)))⁻¹ := by
    rw [hcomm]; simp [mul_assoc]
  have habs_a : (α * (q : ℤ) * (q : ℤ)).natAbs = a * q ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; ring
  have habs_b1 : (β₁ * (q : ℤ) ^ 2 * (q : ℤ)).natAbs = b₁ * q ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
  have habs_b2 : (β₂ * (q : ℤ) * (q : ℤ) ^ 2).natAbs = b₂ * q ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
  have hs1 : (Nat.sqrt (b₁ * q ^ 3) : ℝ) ≤ (Nat.sqrt (b * q ^ 3) : ℝ) :=
    Nat.cast_le.mpr (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (le_max_left b₁ b₂)))
  have hs2 : (Nat.sqrt (b₂ * q ^ 3) : ℝ) ≤ (Nat.sqrt (b * q ^ 3) : ℝ) :=
    Nat.cast_le.mpr (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (le_max_right b₁ b₂)))
  have hmul1 : C₁ * ((Nat.sqrt (b₁ * q ^ 3) : ℝ) + 1) ≤ C₁ * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₁0
  have hmul2 : C₂ * ((Nat.sqrt (b₂ * q ^ 3) : ℝ) + 1) ≤ C₂ * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₂0
  calc
    ℓ (w ^ (a * q ^ 2)) = ℓ (w ^ (α * (q : ℤ) * (q : ℤ)).natAbs) := by rw [habs_a]
    _ = ℓ (w ^ (α * (q : ℤ) * (q : ℤ))) := length_zpow_natAbs_eq hℓ w _
    _ = ℓ ((u ^ q * v ^ q * (u ^ q)⁻¹ * (v ^ q)⁻¹) *
          (z₂ ^ (β₂ * (q : ℤ) * (q : ℤ) ^ 2))⁻¹ *
          (z₁ ^ (β₁ * (q : ℤ) ^ 2 * (q : ℤ)))⁻¹) := by rw [hweq]
    _ ≤ ℓ ((u ^ q * v ^ q * (u ^ q)⁻¹ * (v ^ q)⁻¹) *
          (z₂ ^ (β₂ * (q : ℤ) * (q : ℤ) ^ 2))⁻¹) +
          ℓ (z₁ ^ (β₁ * (q : ℤ) ^ 2 * (q : ℤ)))⁻¹ := hℓ.triangle _ _
    _ ≤ ℓ (u ^ q * v ^ q * (u ^ q)⁻¹ * (v ^ q)⁻¹) +
          ℓ (z₂ ^ (β₂ * (q : ℤ) * (q : ℤ) ^ 2))⁻¹ +
          ℓ (z₁ ^ (β₁ * (q : ℤ) ^ 2 * (q : ℤ)))⁻¹ := by
          linarith [hℓ.triangle (u ^ q * v ^ q * (u ^ q)⁻¹ * (v ^ q)⁻¹)
            (z₂ ^ (β₂ * (q : ℤ) * (q : ℤ) ^ 2))⁻¹]
    _ = ℓ (u ^ q * v ^ q * (u ^ q)⁻¹ * (v ^ q)⁻¹) +
          ℓ (z₂ ^ (b₂ * q ^ 3)) + ℓ (z₁ ^ (b₁ * q ^ 3)) := by
          rw [hℓ.symm, hℓ.symm, ← length_zpow_natAbs_eq hℓ z₂, habs_b2,
            ← length_zpow_natAbs_eq hℓ z₁, habs_b1]
    _ ≤ 2 * (q : ℝ) * (ℓ u + ℓ v) +
          C₂ * ((Nat.sqrt (b₂ * q ^ 3) : ℝ) + 1) +
          C₁ * ((Nat.sqrt (b₁ * q ^ 3) : ℝ) + 1) := by
          linarith [length_commutator_pow_le hℓ u v q, hgz₂ (b₂ * q ^ 3), hgz₁ (b₁ * q ^ 3)]
    _ ≤ 2 * (ℓ u + ℓ v) * (q : ℝ) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1) := by
          simp only [Cz]; linarith

private lemma not_pos_translation_length_of_tendsto_zero {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) {g : H}
    (htend : Tendsto (fun n : ℕ => ℓ (g ^ n) / (n : ℝ)) atTop (nhds 0))
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n)) : False := by
  rcases hpos with ⟨c, hc, hlin⟩
  rw [Metric.tendsto_atTop] at htend
  rcases htend c hc with ⟨N, hN⟩
  let n := max N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_max_right N 1
    exact_mod_cast (by omega : 0 < n)
  have hlt := hN n (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hℓ.nonneg _) (Nat.cast_nonneg n))] at hlt
  have hge : c ≤ ℓ (g ^ n) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (hlin n)
  linarith

/-! ### Headlines 7 & 8: `G₂` dodecagon distortion barrier -/

private lemma g2Dodecagon_long_growth {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (j : ZMod 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ℓ (s (longIdx12 j) ^ n) ≤ C * ((Nat.sqrt n : ℝ) + 1) := by
  have hvz : Commute (s (longIdx12 j - 2)) (s (longIdx12 j)) := by
    have h1 := h.comm_long_adj (j - 1)
    rw [longIdx12_sub_one, sub_add_cancel] at h1
    exact h1
  have hwz : Commute (s (longIdx12 j + 2)) (s (longIdx12 j)) :=
    (h.comm_long_adj j).symm
  exact heisenberg_sqrt_growth hℓ (h.lam_ne_zero j) hvz hwz (h.comm_long_dist2 j)

/-- Every generator of a `G₂` dodecagon has zero translation length (Headline 7). -/
theorem g2Dodecagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 12) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) := by
  rcases zmod12_even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨C, hC0, hgrowth⟩ := g2Dodecagon_long_growth h hℓ j
    exact tendsto_zero_of_sqrt_growth hℓ hC0 hgrowth
  · obtain ⟨C₁, hC₁0, hgz₁⟩ := g2Dodecagon_long_growth h hℓ j
    obtain ⟨C₂, hC₂0, hgz₂⟩ := g2Dodecagon_long_growth h hℓ (j + 1)
    rw [longIdx12_add_one] at hgz₂
    have huz₁ : Commute (s (longIdx12 j - 1)) (s (longIdx12 j)) := by
      simpa [sub_add_cancel] using h.comm_adj (longIdx12 j - 1)
    have huz₂ : Commute (s (longIdx12 j - 1)) (s (longIdx12 j + 2)) := by
      simpa [show (longIdx12 j - 1) + 3 = longIdx12 j + 2 by ring] using
        h.comm_orth (longIdx12 j - 1)
    have hvz₁ : Commute (s (longIdx12 j + 3)) (s (longIdx12 j)) :=
      (h.comm_orth (longIdx12 j)).symm
    have hvz₂ : Commute (s (longIdx12 j + 3)) (s (longIdx12 j + 2)) := by
      simpa [show (longIdx12 j + 2) + 1 = longIdx12 j + 3 by ring] using
        (h.comm_adj (longIdx12 j + 2)).symm
    have hwz₁ : Commute (s (longIdx12 j + 1)) (s (longIdx12 j)) :=
      (h.comm_adj (longIdx12 j)).symm
    have hwz₂ : Commute (s (longIdx12 j + 1)) (s (longIdx12 j + 2)) := by
      simpa [show (longIdx12 j + 1) + 1 = longIdx12 j + 2 by ring] using
        h.comm_adj (longIdx12 j + 1)
    have hz₁₂ : Commute (s (longIdx12 j)) (s (longIdx12 j + 2)) := h.comm_long_adj j
    have hvw : s (longIdx12 j + 3) * s (longIdx12 j + 1) *
        (s (longIdx12 j + 3))⁻¹ * (s (longIdx12 j + 1))⁻¹ =
        s (longIdx12 j + 2) ^ (-gamma (j + 1)) := by
      have hc := commutator_swap (h.comm_short_adj (j + 1))
      rw [longIdx12_add_one, show longIdx12 j + 2 - 1 = longIdx12 j + 1 by ring,
        show longIdx12 j + 2 + 1 = longIdx12 j + 3 by ring] at hc
      exact hc
    exact tendsto_zero_of_step3_sym_growth hℓ (h.alpha_ne_zero j)
      huz₁ huz₂ hvz₁ hvz₂ hwz₁ hwz₂ hz₁₂
      (h.comm_short_adj j) hvw (h.comm_short_dist2 j)
      (h.zero_drift₁ j) (by simpa [mul_neg] using h.zero_drift₂ j)
      hC₁0 hC₂0 hgz₁ hgz₂

/-- Distortion barrier for `G₂` dodecagons (Headline 8). -/
theorem not_isG2Dodecagon_of_pos_translation_length {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (hpos : ∀ g : H, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n))
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ} :
    ¬ IsG2Dodecagon s lam alpha beta1 beta2 gamma := by
  intro h
  rcases h.nontrivial with ⟨i, hi⟩
  exact not_pos_translation_length_of_tendsto_zero hℓ
    (g2Dodecagon_zero_translation_length h hℓ i) (hpos (s i) hi)

/-! ### Headlines 18 & 19: Uniform Chevalley distortion barrier -/

private lemma heisenbergHexagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : HigherRank.IsHeisenbergHexagon s m)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 6) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) := by
  have hvz : Commute (s (i - 1)) (s i) := by simpa [sub_add_cancel] using h.comm_adj (i - 1)
  have hwz : Commute (s (i + 1)) (s i) := (h.comm_adj i).symm
  obtain ⟨C, hC0, hgrowth⟩ := heisenberg_sqrt_growth hℓ (h.exp_ne_zero i) hvz hwz (h.comm_dist2 i)
  exact tendsto_zero_of_sqrt_growth hℓ hC0 hgrowth

private lemma b2Octagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : Collision.HexGen.IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 8) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) :=
  Collision.HexGen.Proved.b2Octagon_zero_translation_length h
    ⟨hℓ.map_one, hℓ.nonneg, hℓ.symm, hℓ.triangle⟩ i

/-- **Uniform Chevalley Distortion Barrier** (Headline 18). -/
theorem chevalley_zero_translation_length {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    {r : ι} (hr : r ∈ rank2Span P α β) :
    Tendsto (fun n : ℕ => ℓ (x r 1 ^ n) / (n : ℝ)) atTop (nhds 0) := by
  by_cases hx1 : x r 1 = 1
  · simp [hx1, one_pow, hℓ.map_one]
  · let ℓtop : (⊤ : Subgroup H) → ℝ := fun g => ℓ g.1
    have hℓtop : IsGroupLength ℓtop :=
      ⟨hℓ.map_one, fun g => hℓ.nonneg g.1, fun g => hℓ.symm g.1, fun g h => hℓ.triangle g.1 h.1⟩
    rcases rank2_classification hsum with ⟨f, hA2⟩ | ⟨f, hB2⟩ | ⟨f, hG2⟩
    · obtain ⟨i, rfl⟩ := hA2.surj_span r hr
      have hhex := isHeisenbergHexagon_of_rank2A2 hX hA2 (K := ⊤) (D := 1) one_ne_zero
        (fun _ => Subgroup.mem_top _) ⟨i, hx1⟩
      simpa [ℓtop] using heisenbergHexagon_zero_translation_length hhex hℓtop i
    · obtain ⟨i, rfl⟩ := hB2.surj_span r hr
      have hoct := isB2Octagon_of_rank2B2 hX hB2 (K := ⊤) (D := 1) one_ne_zero
        (fun _ => Subgroup.mem_top _) ⟨i, hx1⟩
      simpa [ℓtop] using b2Octagon_zero_translation_length hoct hℓtop i
    · obtain ⟨i, rfl⟩ := hG2.surj_span r hr
      have hdod := isG2Dodecagon_of_rank2G2 hX hG2 (K := ⊤) (D := 1) one_ne_zero
        (fun _ => Subgroup.mem_top _) ⟨i, hx1⟩
      simpa [ℓtop] using g2Dodecagon_zero_translation_length hdod hℓtop i

/-- Distortion barrier for higher-rank Chevalley systems (Headline 19). -/
theorem not_chevalley_of_pos_translation_length {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (hpos : ∀ g : H, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n))
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hne : ∃ r ∈ rank2Span P α β, x r 1 ≠ 1) :
    ¬ IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂ := by
  intro hX
  rcases hne with ⟨r, hr, hxr⟩
  exact not_pos_translation_length_of_tendsto_zero hℓ
    (chevalley_zero_translation_length hX hsum hℓ hr) (hpos (x r 1) hxr)

end Collision.Chevalley.Proof
