module

public import Order.HigherRank.Octagon.Bending
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-!
# Distortion barrier for `CAT(0)` groups and cocompact building lattices

Proves that every generator of a `B₂` octagon has zero translation length under every symmetric
subadditive length function `ℓ : H → ℝ`: long roots satisfy `ℓ(s_{2j}^n) = O(n^{1/2})` via
Heisenberg quadratic scaling `[v^q, w^q] = z^{γ q²}`, and short roots satisfy
`ℓ(s_{2j+1}^n) = O(n^{3/4})` via step-3 cubic scaling
`v^q u^q v^{-q} u^{-q} = w^{α q²} z^{β q³}`. Consequently, no group in which every nontrivial
element has positive linear translation length can contain a nontrivial `B₂` octagon.
-/

@[expose] public section

namespace Collision.HexGen.Proof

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

/-! ### `O(n^{1/2})` growth of long roots -/

private lemma long_root_growth {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (j : ZMod 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ℓ (s (longIdx j + 2) ^ n) ≤ C * ((Nat.sqrt n : ℝ) + 1) := by
  let w := s (longIdx j + 1)
  let z := s (longIdx j + 2)
  let v := s (longIdx j + 3)
  let g : ℕ := (γ j).natAbs
  have hg_pos : 0 < g := Int.natAbs_pos.mpr (h.gamma_ne_zero j)
  have hwz : Commute w z := by
    change Commute (s (longIdx j + 1)) (s (longIdx j + 2))
    rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]
    exact h.comm_adj (longIdx j + 1)
  have hvz : Commute v z := by
    change Commute (s (longIdx j + 3)) (s (longIdx j + 2))
    rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]
    exact (h.comm_adj (longIdx j + 2)).symm
  -- Quadratic commutator bound: `ℓ(z^(g * q^2)) ≤ 2 * q * (ℓ v + ℓ w)`.
  have hquad : ∀ q : ℕ, ℓ (z ^ (g * q ^ 2)) ≤ 2 * (q : ℝ) * (ℓ v + ℓ w) := by
    intro q
    have hconj := heisenberg_conj_pow hwz hvz (h.conj_short j) q q
    have hcomm : v ^ q * w ^ q * (v ^ q)⁻¹ * (w ^ q)⁻¹ = z ^ (((q * q : ℤ) * γ j)) := by
      rw [hconj, ((hwz.pow_left q).zpow_right _).eq]
      simp [mul_assoc]
    have habs : ((q * q : ℤ) * γ j).natAbs = g * q ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      ring
    calc
      ℓ (z ^ (g * q ^ 2)) = ℓ (z ^ (((q * q : ℤ) * γ j)).natAbs) := by rw [habs]
      _ = ℓ (z ^ (((q * q : ℤ) * γ j))) := length_zpow_natAbs_eq hℓ z _
      _ = ℓ (v ^ q * w ^ q * (v ^ q)⁻¹ * (w ^ q)⁻¹) := by rw [← hcomm]
      _ ≤ 2 * (q : ℝ) * (ℓ v + ℓ w) := length_commutator_pow_le hℓ v w q
  refine ⟨2 * (ℓ v + ℓ w) + 2 * (g : ℝ) * ℓ z, by
    have := hℓ.nonneg v; have := hℓ.nonneg w; have := hℓ.nonneg z; positivity, ?_⟩
  intro n
  let q := Nat.sqrt (n / g)
  have hq_sq : q ^ 2 ≤ n / g := by simpa [sq] using Nat.sqrt_le (n / g)
  have hq_le_n : g * q ^ 2 ≤ n := by
    calc
      g * q ^ 2 ≤ g * (n / g) := Nat.mul_le_mul_left g hq_sq
      _ ≤ n := Nat.mul_div_le n g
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

private lemma tendsto_long_root {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (j : ZMod 4) :
    Tendsto (fun n : ℕ => ℓ (s (longIdx j + 2) ^ n) / (n : ℝ)) atTop (nhds 0) := by
  obtain ⟨C, hC0, hgrowth⟩ := long_root_growth h hℓ j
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

/-! ### `O(n^{3/4})` growth of short roots -/

private lemma tendsto_short_root {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (j : ZMod 4) :
    Tendsto (fun n : ℕ => ℓ (s (longIdx j + 1) ^ n) / (n : ℝ)) atTop (nhds 0) := by
  let u := s (longIdx j)
  let w := s (longIdx j + 1)
  let z := s (longIdx j + 2)
  let v := s (longIdx j + 3)
  let a : ℕ := (α j).natAbs
  let b : ℕ := (β j).natAbs
  have ha_pos : 0 < a := Int.natAbs_pos.mpr (h.alpha_ne_zero j)
  have huw : Commute u w := h.comm_adj (longIdx j)
  have huz : Commute u z := h.comm_long j
  have hwz : Commute w z := by
    change Commute (s (longIdx j + 1)) (s (longIdx j + 2))
    rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]
    exact h.comm_adj (longIdx j + 1)
  have hvz : Commute v z := by
    change Commute (s (longIdx j + 3)) (s (longIdx j + 2))
    rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]
    exact (h.comm_adj (longIdx j + 2)).symm
  obtain ⟨Cz, hCz0, hgrowth_z⟩ := long_root_growth h hℓ j
  -- Step-3 commutator bound: `ℓ(w^(a * q^2)) ≤ 2 * q * (ℓ v + ℓ u) + Cz * (sqrt(b * q^3) + 1)`.
  have hstep3 : ∀ q : ℕ, ℓ (w ^ (a * q ^ 2)) ≤
      2 * (q : ℝ) * (ℓ v + ℓ u) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1) := by
    intro q
    have hconj := step3_conj_pow huw huz hwz hvz (h.conj_short j) (h.conj_long j)
      (h.zero_drift j) q q
    have hcomm : v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹ =
        w ^ ((q * q : ℤ) * α j) * z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j) := by
      have hc : Commute (u ^ q) (w ^ ((q * q : ℤ) * α j) * z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j)) :=
        ((huw.pow_left q).zpow_right _).mul_right ((huz.pow_left q).zpow_right _)
      rw [hconj, mul_assoc (u ^ q), hc.eq]
      simp [mul_assoc]
    have hweq : w ^ ((q * q : ℤ) * α j) =
        (v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹) * (z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j))⁻¹ := by
      rw [hcomm, mul_inv_cancel_right]
    have habs_a : ((q * q : ℤ) * α j).natAbs = a * q ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; ring
    have habs_b : ((q : ℤ) * (q : ℤ) ^ 2 * β j).natAbs = b * q ^ 3 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
    calc
      ℓ (w ^ (a * q ^ 2)) = ℓ (w ^ ((q * q : ℤ) * α j).natAbs) := by rw [habs_a]
      _ = ℓ (w ^ ((q * q : ℤ) * α j)) := length_zpow_natAbs_eq hℓ w _
      _ = ℓ ((v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹) *
            (z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j))⁻¹) := by rw [hweq]
      _ ≤ ℓ (v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹) +
            ℓ (z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j))⁻¹ := hℓ.triangle _ _
      _ = ℓ (v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹) +
            ℓ (z ^ (b * q ^ 3)) := by
            rw [hℓ.symm, ← length_zpow_natAbs_eq hℓ z, habs_b]
      _ ≤ 2 * (q : ℝ) * (ℓ v + ℓ u) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1) := by
            linarith [length_commutator_pow_le hℓ v u q, hgrowth_z (b * q ^ 3)]
  -- Combine with remainder `n = a * q^2 + r`, `q = Nat.sqrt (n / a)`, `r ≤ 2 * a * (q + 1)`.
  let C1 : ℝ := 2 * (ℓ v + ℓ u) + 2 * (a : ℝ) * ℓ w + Cz
  have hC1_0 : 0 ≤ C1 := by
    have := hℓ.nonneg v; have := hℓ.nonneg u; have := hℓ.nonneg w; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q1, hQ1⟩ := exists_nat_gt (4 * C1 / ε)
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
  -- Bound the linear-in-`q` terms by `(ε / 2) * q^2`.
  have hlin_bound : C1 * ((q : ℝ) + 1) < (ε / 2) * (q : ℝ) ^ 2 := by
    have hQ1_le : (Q1 : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left Q1 Q2) (le_max_left _ 1)) hQ_le_q)
    have hlt : 4 * C1 / ε < (q : ℝ) := lt_of_lt_of_le hQ1 hQ1_le
    have h4C1 : 4 * C1 < ε * (q : ℝ) := by linarith [(div_lt_iff₀ hε).mp hlt]
    nlinarith
  -- Bound `Cz * Nat.sqrt (b * q^3)` by `(ε / 2) * q^2` via squaring (no `Real.sqrt` needed).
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
        have : Cz ^ 2 * ((Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 ≤ Cz ^ 2 * ((b : ℝ) * (q : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hs_sq (sq_nonneg Cz)
        linarith
      have h2 : Cz ^ 2 * ((b : ℝ) * (q : ℝ) ^ 3) < (ε / 2) ^ 2 * (q : ℝ) ^ 4 := by
        have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
        nlinarith
      nlinarith
    have hnonneg1 : 0 ≤ Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by positivity
    have hnonneg2 : 0 ≤ (ε / 2) * (q : ℝ) ^ 2 := by positivity
    nlinarith
  have htotal : ℓ (w ^ n) < ε * (n : ℝ) := by
    have hlw := hℓ.nonneg w
    have hlv := hℓ.nonneg v
    have hlu := hℓ.nonneg u
    have hr_leR : (r : ℝ) ≤ 2 * (a : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hr_le
    have hwn : ℓ (w ^ n) ≤ C1 * ((q : ℝ) + 1) + Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by
      calc
        ℓ (w ^ n) = ℓ (w ^ (a * q ^ 2) * w ^ r) := by rw [← pow_add, hn_eq]
        _ ≤ ℓ (w ^ (a * q ^ 2)) + ℓ (w ^ r) := hℓ.triangle _ _
        _ ≤ (2 * (q : ℝ) * (ℓ v + ℓ u) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1)) +
              (r : ℝ) * ℓ w := by linarith [hstep3 q, length_pow_le hℓ w r]
        _ ≤ C1 * ((q : ℝ) + 1) + Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by
              simp only [C1]; nlinarith
    have hq2_eps : ε * (q : ℝ) ^ 2 ≤ ε * (n : ℝ) := by nlinarith
    linarith
  exact (div_lt_iff₀ hn_pos).mpr htotal

/-! ### Main translation-length theorems -/

/-- Every generator of a `B₂` octagon has zero translation length under every group length function
on `H`: the long roots grow at most as `O(n^{1/2})` and the short roots at most as `O(n^{3/4})`. -/
theorem b2Octagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 8) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) := by
  have hcover : ∃ j : ZMod 4, i = longIdx j + 2 ∨ i = longIdx j + 1 := by
    fin_cases i
    · exact ⟨3, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inr rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨2, Or.inr rfl⟩
    · exact ⟨2, Or.inl rfl⟩
    · exact ⟨3, Or.inr rfl⟩
  rcases hcover with ⟨j, rfl | rfl⟩
  · exact tendsto_long_root h hℓ j
  · exact tendsto_short_root h hℓ j

/-- Distortion barrier: a group admitting a length function on which every nontrivial element has
positive linear translation length cannot contain a nontrivial `B₂` octagon. -/
theorem not_isB2Octagon_of_pos_translation_length {H : Type*} [Group H]
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (hpos : ∀ g : H, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ≤ ℓ (g ^ n))
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} :
    ¬ IsB2Octagon s α β γ := by
  intro h
  rcases h.nontrivial with ⟨i, hi⟩
  rcases hpos (s i) hi with ⟨c, hc, hlin⟩
  have htend := b2Octagon_zero_translation_length h hℓ i
  rw [Metric.tendsto_atTop] at htend
  rcases htend c hc with ⟨N, hN⟩
  let n := max N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_max_right N 1
    exact_mod_cast (by omega : 0 < n)
  have hlt := hN n (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hℓ.nonneg _) (Nat.cast_nonneg n))] at hlt
  have hge : c ≤ ℓ (s i ^ n) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (hlin n)
  linarith

end Collision.HexGen.Proof
