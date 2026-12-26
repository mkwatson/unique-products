module

public import Order.HigherRank.Octagon.Bending
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-!
# Distortion barrier for `CAT(0)` groups and cocompact building lattices

Proves `b2Octagon_zero_translation_length` and `not_isB2Octagon_of_pos_translation_length`
(Theorem 12): every generator of a `B₂` octagon has zero translation length under every symmetric
subadditive length function `ℓ : H → ℝ`. Quadratic Heisenberg scaling gives `ℓ(s_{2j}^n) = O(n^{1/2})`
for long roots, and substituting that bound into cubic step-3 scaling gives `ℓ(s_{2j+1}^n) = O(n^{3/4})`
for short roots, ruling out `B₂` octagons in any group where nontrivial elements have positive
linear translation length.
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
    rw [pow_succ]; push_cast
    linarith [hℓ.triangle (g ^ k) g]

private lemma length_zpow_natAbs_eq {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (g : H) (m : ℤ) : ℓ (g ^ m.natAbs) = ℓ (g ^ m) := by
  cases m with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, hℓ.symm]; rfl

private lemma length_commutator_pow_le {H : Type*} [Group H] {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ)
    (a b : H) (q : ℕ) :
    ℓ (a ^ q * b ^ q * (a ^ q)⁻¹ * (b ^ q)⁻¹) ≤ 2 * (q : ℝ) * (ℓ a + ℓ b) := by
  have t1 := hℓ.triangle (a ^ q * b ^ q * (a ^ q)⁻¹) (b ^ q)⁻¹
  have t2 := hℓ.triangle (a ^ q * b ^ q) (a ^ q)⁻¹
  have t3 := hℓ.triangle (a ^ q) (b ^ q)
  rw [hℓ.symm] at t1 t2
  linarith [length_pow_le hℓ a q, length_pow_le hℓ b q]

/-- Write `n = d * q^2 + r` with `q = Nat.sqrt (n / d)` and `r ≤ 2 * d * (q + 1)`. -/
private lemma mul_sq_add_rem {d : ℕ} (hd : 0 < d) (n : ℕ) :
    let q := Nat.sqrt (n / d)
    d * q ^ 2 ≤ n ∧ n - d * q ^ 2 ≤ 2 * d * (q + 1) := by
  intro q
  have hq_sq : q ^ 2 ≤ n / d := by simpa [sq] using Nat.sqrt_le (n / d)
  have hq_le : d * q ^ 2 ≤ n := (Nat.mul_le_mul_left d hq_sq).trans (Nat.mul_div_le n d)
  have hq_lt : n / d < (q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n / d)
  have hlt : n < d * (q + 1) ^ 2 :=
    lt_of_lt_of_le (by nlinarith [Nat.div_add_mod n d, Nat.mod_lt n hd])
      (Nat.mul_le_mul_left d hq_lt)
  refine ⟨hq_le, Nat.sub_le_of_le_add ?_⟩
  have : d * (q + 1) ^ 2 = d * q ^ 2 + d * (2 * q + 1) := by ring
  nlinarith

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
    rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]; exact h.comm_adj _
  have hvz : Commute v z := by
    change Commute (s (longIdx j + 3)) (s (longIdx j + 2))
    rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]; exact (h.comm_adj _).symm
  have hquad : ∀ q : ℕ, ℓ (z ^ (g * q ^ 2)) ≤ 2 * (q : ℝ) * (ℓ v + ℓ w) := fun q => by
    have hcomm : v ^ q * w ^ q * (v ^ q)⁻¹ * (w ^ q)⁻¹ = z ^ (((q * q : ℤ) * γ j)) := by
      rw [heisenberg_conj_pow hwz hvz (h.conj_short j) q q, ((hwz.pow_left q).zpow_right _).eq]
      simp [mul_assoc]
    have habs : ((q * q : ℤ) * γ j).natAbs = g * q ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; ring
    rw [← habs, length_zpow_natAbs_eq hℓ z, ← hcomm]
    exact length_commutator_pow_le hℓ v w q
  have hlv := hℓ.nonneg v; have hlw := hℓ.nonneg w; have hlz := hℓ.nonneg z
  refine ⟨2 * (ℓ v + ℓ w) + 2 * (g : ℝ) * ℓ z, by positivity, fun n => ?_⟩
  set q := Nat.sqrt (n / g)
  obtain ⟨hq_le, hr_le⟩ := mul_sq_add_rem hg_pos n
  have hq_sqrt : (q : ℝ) ≤ (Nat.sqrt n : ℝ) :=
    Nat.cast_le.mpr (Nat.sqrt_le_sqrt (Nat.div_le_self n g))
  have hr_leR : ((n - g * q ^ 2 : ℕ) : ℝ) ≤ 2 * (g : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hr_le
  have hq_le' : g * q ^ 2 ≤ n := hq_le
  have hsplit : ℓ (z ^ n) ≤ ℓ (z ^ (g * q ^ 2)) + ℓ (z ^ (n - g * q ^ 2)) := by
    calc ℓ (z ^ n) = ℓ (z ^ (g * q ^ 2) * z ^ (n - g * q ^ 2)) := by
          rw [← pow_add, Nat.add_sub_of_le hq_le']
      _ ≤ ℓ (z ^ (g * q ^ 2)) + ℓ (z ^ (n - g * q ^ 2)) := hℓ.triangle _ _
  have h1 := hquad q
  have h2 := length_pow_le hℓ z (n - g * q ^ 2)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h3 : ((n - g * q ^ 2 : ℕ) : ℝ) ≤ 2 * (g : ℝ) * ((Nat.sqrt n : ℝ) + 1) := by nlinarith
  show ℓ (z ^ n) ≤ _
  nlinarith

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
  have hK_le : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hsq_le : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : (Nat.sqrt n) ^ 2 ≤ n)
  have hs_ge_1 : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hK_pos.trans hK_le
  have h2C_lt : 2 * C < ε * (K : ℝ) := by
    have hlt : 2 * C / ε < (K : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_left M 1))
    linarith [(div_lt_iff₀ hε).mp hlt]
  have hs_ge_K : (K : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_le.mpr hK_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have h1 : 2 * C * (Nat.sqrt n : ℝ) < ε * (K : ℝ) * (Nat.sqrt n : ℝ) :=
    mul_lt_mul_of_pos_right h2C_lt (by linarith)
  have h2 : ε * (K : ℝ) * (Nat.sqrt n : ℝ) ≤ ε * (n : ℝ) := by
    have : (K : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by nlinarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hε.le
  exact (div_lt_iff₀ hn_pos).mpr (by have := hgrowth n; nlinarith)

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
    rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]; exact h.comm_adj _
  have hvz : Commute v z := by
    change Commute (s (longIdx j + 3)) (s (longIdx j + 2))
    rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]; exact (h.comm_adj _).symm
  obtain ⟨Cz, hCz0, hgrowth_z⟩ := long_root_growth h hℓ j
  have hstep3 : ∀ q : ℕ, ℓ (w ^ (a * q ^ 2)) ≤
      2 * (q : ℝ) * (ℓ v + ℓ u) + Cz * ((Nat.sqrt (b * q ^ 3) : ℝ) + 1) := fun q => by
    have hcomm : v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹ =
        w ^ ((q * q : ℤ) * α j) * z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j) := by
      have hc : Commute (u ^ q) (w ^ ((q * q : ℤ) * α j) * z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j)) :=
        ((huw.pow_left q).zpow_right _).mul_right ((huz.pow_left q).zpow_right _)
      rw [step3_conj_pow huw huz hwz hvz (h.conj_short j) (h.conj_long j) (h.zero_drift j) q q,
        mul_assoc (u ^ q), hc.eq]
      simp [mul_assoc]
    have habs_a : ((q * q : ℤ) * α j).natAbs = a * q ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; ring
    have habs_b : ((q : ℤ) * (q : ℤ) ^ 2 * β j).natAbs = b * q ^ 3 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
    have hweq : w ^ ((q * q : ℤ) * α j) =
        (v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹) * (z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j))⁻¹ := by
      rw [hcomm, mul_inv_cancel_right]
    rw [← habs_a, length_zpow_natAbs_eq hℓ w, hweq]
    have ht := hℓ.triangle (v ^ q * u ^ q * (v ^ q)⁻¹ * (u ^ q)⁻¹)
      (z ^ ((q : ℤ) * (q : ℤ) ^ 2 * β j))⁻¹
    rw [hℓ.symm, ← length_zpow_natAbs_eq hℓ z, habs_b] at ht
    linarith [ht, length_commutator_pow_le hℓ v u q, hgrowth_z (b * q ^ 3)]
  have hlv := hℓ.nonneg v; have hlu := hℓ.nonneg u; have hlw := hℓ.nonneg w
  let C1 : ℝ := 2 * (ℓ v + ℓ u) + 2 * (a : ℝ) * ℓ w + Cz
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q1, hQ1⟩ := exists_nat_gt (4 * C1 / ε)
  obtain ⟨Q2, hQ2⟩ := exists_nat_gt ((4 * Cz ^ 2 * (b : ℝ)) / ε ^ 2)
  let Q := max (max Q1 Q2) 1
  refine ⟨a * Q ^ 2, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hℓ.nonneg _) (Nat.cast_nonneg n))]
  set q := Nat.sqrt (n / a)
  have hQ_le_q : Q ≤ q := Nat.le_sqrt.mpr
    (by simpa [sq] using (Nat.le_div_iff_mul_le ha_pos).mpr (by simpa [sq, mul_comm] using hn))
  obtain ⟨hq_le, hr_le⟩ := mul_sq_add_rem ha_pos n
  have hq_le' : a * q ^ 2 ≤ n := hq_le
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_right _ 1 : 1 ≤ Q).trans hQ_le_q
  have hq2_le_n : (q : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left (q ^ 2) ha_pos).trans hq_le'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hlin : C1 * ((q : ℝ) + 1) < (ε / 2) * (q : ℝ) ^ 2 := by
    have hlt : 4 * C1 / ε < (q : ℝ) := lt_of_lt_of_le hQ1
      (Nat.cast_le.mpr ((le_max_left Q1 Q2).trans ((le_max_left _ 1).trans hQ_le_q)))
    have h4C1 : 4 * C1 < ε * (q : ℝ) := by linarith [(div_lt_iff₀ hε).mp hlt]
    have hC1_0 : 0 ≤ C1 := by positivity
    nlinarith [mul_lt_mul_of_pos_right h4C1 (by linarith : (0 : ℝ) < q)]
  have hcub : Cz * (Nat.sqrt (b * q ^ 3) : ℝ) < (ε / 2) * (q : ℝ) ^ 2 := by
    have hlt : 4 * Cz ^ 2 * (b : ℝ) / ε ^ 2 < (q : ℝ) := lt_of_lt_of_le hQ2
      (Nat.cast_le.mpr ((le_max_right Q1 Q2).trans ((le_max_left _ 1).trans hQ_le_q)))
    have hsq_lt : 4 * Cz ^ 2 * (b : ℝ) < ε ^ 2 * (q : ℝ) := by
      linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt]
    have hs_sq : ((Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 ≤ (b : ℝ) * (q : ℝ) ^ 3 := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (b * q ^ 3) : (Nat.sqrt (b * q ^ 3)) ^ 2 ≤ b * q ^ 3)
    have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    have h1 : (Cz * (Nat.sqrt (b * q ^ 3) : ℝ)) ^ 2 ≤ Cz ^ 2 * ((b : ℝ) * (q : ℝ) ^ 3) := by
      have := mul_le_mul_of_nonneg_left hs_sq (sq_nonneg Cz); linarith
    have : 0 ≤ Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by positivity
    have : 0 ≤ (ε / 2) * (q : ℝ) ^ 2 := by positivity
    nlinarith
  have hr_leR : ((n - a * q ^ 2 : ℕ) : ℝ) ≤ 2 * (a : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hr_le
  have hsplit : ℓ (w ^ n) ≤ ℓ (w ^ (a * q ^ 2)) + ℓ (w ^ (n - a * q ^ 2)) := by
    calc ℓ (w ^ n) = ℓ (w ^ (a * q ^ 2) * w ^ (n - a * q ^ 2)) := by
          rw [← pow_add, Nat.add_sub_of_le hq_le']
      _ ≤ ℓ (w ^ (a * q ^ 2)) + ℓ (w ^ (n - a * q ^ 2)) := hℓ.triangle _ _
  have hwn : ℓ (w ^ n) ≤ C1 * ((q : ℝ) + 1) + Cz * (Nat.sqrt (b * q ^ 3) : ℝ) := by
    have := hstep3 q; have := length_pow_le hℓ w (n - a * q ^ 2); simp only [C1]; nlinarith
  show ℓ (w ^ n) / (n : ℝ) < ε
  exact (div_lt_iff₀ hn_pos).mpr (by nlinarith)

/-! ### Main translation-length theorems -/

/-- Every generator of a `B₂` octagon has zero translation length under every group length function
on `H`: the long roots grow at most as `O(n^{1/2})` and the short roots at most as `O(n^{3/4})`. -/
theorem b2Octagon_zero_translation_length {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    {ℓ : H → ℝ} (hℓ : IsGroupLength ℓ) (i : ZMod 8) :
    Tendsto (fun n : ℕ => ℓ (s i ^ n) / (n : ℝ)) atTop (nhds 0) := by
  fin_cases i
  · exact tendsto_long_root h hℓ 3
  · exact tendsto_short_root h hℓ 0
  · exact tendsto_long_root h hℓ 0
  · exact tendsto_short_root h hℓ 1
  · exact tendsto_long_root h hℓ 1
  · exact tendsto_short_root h hℓ 2
  · exact tendsto_long_root h hℓ 2
  · exact tendsto_short_root h hℓ 3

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
  rcases Metric.tendsto_atTop.mp (b2Octagon_zero_translation_length h hℓ i) c hc with ⟨N, hN⟩
  let n := max N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < max N 1)
  have hlt := hN n (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hℓ.nonneg _) (Nat.cast_nonneg n))] at hlt
  linarith [(le_div_iff₀ hn_pos).mpr (hlin n)]

end Collision.HexGen.Proof