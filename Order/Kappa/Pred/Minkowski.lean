/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.Statement

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minkowski's torsion-freeness theorem for `Γ_m(N)` and `E₃(N)` (`N ≥ 3`)

Proves that the principal congruence subgroup `Γ_m(N) = ker(SL_m(ℤ) → SL_m(ZMod N))` is
torsion-free for every dimension `m : ℕ` and every level `N ≥ 3`, and deduces:
* **Theorem 12** (`KappaPred.Minkowski.e3_torsionFree_of_three_le`): `E₃(N)` is torsion-free for
  all `N ≥ 3`.
-/

@[expose] public section

namespace KappaPred.Minkowski

open Matrix

/-- Reduction modulo `N` from `SL_m(ℤ)` to `SL_m(ZMod N)`. -/
def modNHom (m N : ℕ) :
    SpecialLinearGroup (Fin m) ℤ →* SpecialLinearGroup (Fin m) (ZMod N) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- The principal congruence subgroup `Γ_m(N) = ker(SL_m(ℤ) → SL_m(ZMod N))`. -/
def Gamma (m N : ℕ) : Subgroup (SpecialLinearGroup (Fin m) ℤ) :=
  (modNHom m N).ker

/-- `Γ_m(N)` has finite index in `SL_m(ℤ)` whenever `N ≠ 0`. -/
theorem gamma_finiteIndex (m N : ℕ) [NeZero N] : (Gamma m N).FiniteIndex := by
  have _ : Finite (SpecialLinearGroup (Fin m) ℤ ⧸ Gamma m N) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (modNHom m N)).symm.toEquiv
  exact ⟨Nat.card_pos.ne'⟩

/-- A group with no nontrivial element of prime order is torsion-free. -/
theorem isMulTorsionFree_of_prime_order {G : Type*} [Group G]
    (h : ∀ (g : G) (q : ℕ), q.Prime → g ^ q = 1 → g = 1) : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : G := a * b⁻¹
    have hgn : g ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hg1 : g = 1 := by
      by_contra hgne
      have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hgn⟩
      have hord_pos : 0 < orderOf g := hfin.orderOf_pos
      have hord_ne1 : orderOf g ≠ 1 := fun h1 ↦ hgne (orderOf_eq_one_iff.mp h1)
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
      obtain ⟨d, hd⟩ := hq_dvd
      have hgd_ne : g ^ d ≠ 1 := by
        intro h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        have hd_pos : 0 < d := by
          by_contra h0
          have : d = 0 := by omega
          rw [this, mul_zero] at hd; omega
        have hle := Nat.le_of_dvd hd_pos hdvd
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have hgd_pow : (g ^ d) ^ q = 1 := by
        rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]
      exact hgd_ne (h (g ^ d) q hq_prime hgd_pow)
    exact mul_inv_eq_one.mp hg1

/-- Binomial split for `(1 + D) ^ q` when `2 ≤ q`. -/
private lemma matrix_one_add_pow_split {m : ℕ} (D : Matrix (Fin m) (Fin m) ℤ) {q : ℕ}
    (hq : 2 ≤ q) :
    (1 + D) ^ q =
      1 + (q : ℤ) • D +
      ∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) • D ^ r := by
  have hcomm : Commute D (1 : Matrix (Fin m) (Fin m) ℤ) := Commute.one_right D
  have hpow : (1 + D) ^ q =
      ∑ r ∈ Finset.range (q + 1), (q.choose r : ℤ) • D ^ r := by
    rw [add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', natCast_zsmul]
  rw [hpow]
  have hsplit : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Ico 2 (q + 1))) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [Nat.choose_zero_right, Nat.choose_one_right, add_assoc]

/-- Scalar-multiple power for integer matrices. -/
private lemma mat_smul_pow {m : ℕ} (c : ℤ) (B : Matrix (Fin m) (Fin m) ℤ) (r : ℕ) :
    (c • B) ^ r = (c ^ r) • B ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, pow_succ]

/-- Maximal `p`-adic divisibility extraction for a nonzero integer matrix divisible by `p ^ k₀`. -/
private lemma extract_max_prime_power {m : ℕ} {p : ℕ} (hp : 2 ≤ p) {k₀ : ℕ}
    {D : Matrix (Fin m) (Fin m) ℤ} (hD_ne : D ≠ 0)
    (hD_div : ∀ i j : Fin m, (p : ℤ) ^ k₀ ∣ D i j) :
    ∃ (k : ℕ) (B : Matrix (Fin m) (Fin m) ℤ),
      k₀ ≤ k ∧ D = ((p : ℤ) ^ k) • B ∧ ∃ i₁ j₁ : Fin m, ¬ ((p : ℤ) ∣ B i₁ j₁) := by
  classical
  have hex_not : ∃ r : ℕ, ¬ ∀ i j : Fin m, (p : ℤ) ^ r ∣ D i j := by
    have hex_ij : ∃ i j : Fin m, D i j ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hD_ne (by ext i j; exact hall0 i j)
    obtain ⟨i₀, j₀, hne0⟩ := hex_ij
    refine ⟨(D i₀ j₀).natAbs + 1, fun hall ↦ ?_⟩
    have hle : ((p : ℤ) ^ ((D i₀ j₀).natAbs + 1)).natAbs ≤ (D i₀ j₀).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero (hall i₀ j₀) hne0
    have hpow_abs : ((p : ℤ) ^ ((D i₀ j₀).natAbs + 1)).natAbs = p ^ ((D i₀ j₀).natAbs + 1) := by
      simp
    rw [hpow_abs] at hle
    have h2 : 2 ^ ((D i₀ j₀).natAbs + 1) ≤ p ^ ((D i₀ j₀).natAbs + 1) :=
      Nat.pow_le_pow_left hp _
    have hlt : (D i₀ j₀).natAbs < 2 ^ ((D i₀ j₀).natAbs + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  let k₁ := Nat.find hex_not
  have hk₁_not : ¬ ∀ i j : Fin m, (p : ℤ) ^ k₁ ∣ D i j := Nat.find_spec hex_not
  have hk₁_gt : k₀ < k₁ := by
    by_contra hle
    push Not at hle
    exact hk₁_not fun i j ↦ dvd_trans (pow_dvd_pow (p : ℤ) hle) (hD_div i j)
  let k := k₁ - 1
  have hk_ge : k₀ ≤ k := by omega
  have hk_dvd : ∀ i j : Fin m, (p : ℤ) ^ k ∣ D i j := by
    have := Nat.find_min hex_not (show k < k₁ by omega)
    simpa using this
  have hk_not : ¬ ∀ i j : Fin m, (p : ℤ) ^ (k + 1) ∣ D i j := by
    have : k + 1 = k₁ := by omega
    rwa [this]
  let B : Matrix (Fin m) (Fin m) ℤ := fun i j ↦ D i j / (p : ℤ) ^ k
  have hDB : D = ((p : ℤ) ^ k) • B := by
    ext i j
    change D i j = (p : ℤ) ^ k * (D i j / (p : ℤ) ^ k)
    exact (Int.mul_ediv_cancel' (hk_dvd i j)).symm
  have hB_not : ∃ i₁ j₁ : Fin m, ¬ ((p : ℤ) ∣ B i₁ j₁) := by
    by_contra hall
    push Not at hall
    apply hk_not
    intro i j
    obtain ⟨c, hc⟩ := hall i j
    refine ⟨c, ?_⟩
    have h1 : D i j = (p : ℤ) ^ k * B i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDB i) j
    rw [h1, hc, pow_succ, mul_assoc]
  exact ⟨k, B, hk_ge, hDB, hB_not⟩

/-- No nontrivial integer matrix `A ≡ I (mod p)` (for an odd prime `p`) has prime order `q`. -/
theorem mat_odd_prime_mod_ker_torsionFree {m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : Matrix (Fin m) (Fin m) ℤ) (hA_mod : ∀ i j : Fin m, (p : ℤ) ∣ (A - 1) i j)
    (hA_ne : A ≠ 1) {q : ℕ} (hq : q.Prime) (hAq : A ^ q = 1) : False := by
  let D : Matrix (Fin m) (Fin m) ℤ := A - 1
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hA_ne
  have hD_div : ∀ i j : Fin m, (p : ℤ) ^ 1 ∣ D i j := fun i j ↦ by
    simpa [D] using hA_mod i j
  obtain ⟨k, B, hk1, hDB, i₁, j₁, hB1⟩ := extract_max_prime_power hp.two_le hD_ne hD_div
  have h1Dq : (1 + D) ^ q = 1 := by simpa [D] using hAq
  have hexp := matrix_one_add_pow_split D hq.two_le
  rw [h1Dq] at hexp
  have hzero : (q : ℤ) • D + ∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) • D ^ r = 0 := by
    ext i j
    have := congrFun (congrFun hexp i) j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at this ⊢
    linarith
  have hentry := congrFun (congrFun hzero i₁) j₁
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hentry
  have hD_entry : D i₁ j₁ = (p : ℤ) ^ k * B i₁ j₁ := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDB i₁) j₁
  rw [hD_entry] at hentry
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  by_cases hqp : q = p
  · subst q
    have hdvd_sum : (p : ℤ) ^ (k + 2) ∣
        ∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) * (D ^ r) i₁ j₁ := by
      refine Finset.dvd_sum fun r hr ↦ ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      rw [hDB, mat_smul_pow]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← pow_mul]
      by_cases hr_eq2 : r = 2
      · subst hr_eq2
        have hp_lt : 2 < p := by have := hp.two_le; omega
        have hdvd_c : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) hp_lt
        have hdvd_cZ : (p : ℤ) ∣ (p.choose 2 : ℤ) := by exact_mod_cast hdvd_c
        obtain ⟨c, hc⟩ := hdvd_cZ
        rw [hc]
        have h1 : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) ^ (k * 2 + 1) := pow_dvd_pow (p : ℤ) (by omega)
        have hmul : (p : ℤ) * c * ((p : ℤ) ^ (k * 2) * (B ^ 2) i₁ j₁) =
            (p : ℤ) ^ (k * 2 + 1) * (c * (B ^ 2) i₁ j₁) := by rw [pow_succ]; ring
        rw [hmul]
        exact dvd_mul_of_dvd_left h1 _
      · have hr3 : 3 ≤ r := by omega
        have h1 : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) ^ (k * r) := pow_dvd_pow (p : ℤ) (by nlinarith)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
    have hdvd_main : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) ^ (k + 1) * B i₁ j₁ := by
      have heq : (p : ℤ) ^ (k + 1) * B i₁ j₁ =
          -(∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) * (D ^ r) i₁ j₁) := by
        rw [pow_succ']
        linarith
      rw [heq]
      exact dvd_neg.mpr hdvd_sum
    rw [pow_succ] at hdvd_main
    exact hB1 ((mul_dvd_mul_iff_left (pow_ne_zero _ hp_pos.ne')).mp hdvd_main)
  · have hdvd_sum : (p : ℤ) ^ (k + 1) ∣
        ∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) * (D ^ r) i₁ j₁ := by
      refine Finset.dvd_sum fun r hr ↦ ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      rw [hDB, mat_smul_pow]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← pow_mul]
      have h1 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (k * r) := pow_dvd_pow (p : ℤ) (by nlinarith)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
    have hdvd_main : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * ((q : ℤ) * B i₁ j₁) := by
      have heq : (p : ℤ) ^ k * ((q : ℤ) * B i₁ j₁) =
          -(∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) * (D ^ r) i₁ j₁) := by linarith
      rw [heq]
      exact dvd_neg.mpr hdvd_sum
    rw [pow_succ] at hdvd_main
    have hp_qB : (p : ℤ) ∣ (q : ℤ) * B i₁ j₁ :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ hp_pos.ne')).mp hdvd_main
    have hp_nat : p ∣ q * (B i₁ j₁).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hp_qB
      simpa [Int.natAbs_mul] using this
    rcases hp.dvd_mul.mp hp_nat with hpq | hpB
    · exact hqp ((hq.dvd_iff_eq hp.ne_one).mp hpq)
    · exact hB1 (Int.ofNat_dvd_left.mpr hpB)

/-- No nontrivial integer matrix `A ≡ I (mod 4)` has prime order `q`. -/
theorem mat_four_mod_ker_torsionFree {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (hA_mod : ∀ i j : Fin m, (4 : ℤ) ∣ (A - 1) i j)
    (hA_ne : A ≠ 1) {q : ℕ} (hq : q.Prime) (hAq : A ^ q = 1) : False := by
  let D : Matrix (Fin m) (Fin m) ℤ := A - 1
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hA_ne
  have hD_div : ∀ i j : Fin m, (2 : ℤ) ^ 2 ∣ D i j := fun i j ↦ by
    simpa [D] using hA_mod i j
  obtain ⟨k, B, hk2, hDB, i₁, j₁, hB1⟩ := extract_max_prime_power (p := 2) le_rfl hD_ne hD_div
  have h1Dq : (1 + D) ^ q = 1 := by simpa [D] using hAq
  have hexp := matrix_one_add_pow_split D hq.two_le
  rw [h1Dq] at hexp
  have hzero : (q : ℤ) • D + ∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) • D ^ r = 0 := by
    ext i j
    have := congrFun (congrFun hexp i) j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at this ⊢
    linarith
  have hentry := congrFun (congrFun hzero i₁) j₁
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hentry
  have hD_entry : D i₁ j₁ = (2 : ℤ) ^ k * B i₁ j₁ := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDB i₁) j₁
  rw [hD_entry] at hentry
  by_cases hq2 : q = 2
  · subst hq2
    have hIco : Finset.Ico 2 (2 + 1) = {2} := by decide
    rw [hIco, Finset.sum_singleton] at hentry
    rw [hDB, mat_smul_pow] at hentry
    simp only [Matrix.smul_apply, smul_eq_mul, Nat.choose_self, Nat.cast_one, one_mul] at hentry
    rw [← pow_mul] at hentry
    have hdvd : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + 1) * B i₁ j₁ := by
      have heq : (2 : ℤ) ^ (k + 1) * B i₁ j₁ = -((2 : ℤ) ^ (k * 2) * (B ^ 2) i₁ j₁) := by
        rw [pow_succ']
        have : (2 : ℤ) * ((2 : ℤ) ^ k * B i₁ j₁) + (2 : ℤ) ^ (k * 2) * (B ^ 2) i₁ j₁ = 0 := by
          simpa using hentry
        linarith
      rw [heq]
      exact (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _).neg_right
    rw [pow_succ] at hdvd
    exact hB1 ((mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))).mp hdvd)
  · have hdvd_sum : (2 : ℤ) ^ (k + 1) ∣
        ∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) * (D ^ r) i₁ j₁ := by
      refine Finset.dvd_sum fun r hr ↦ ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      rw [hDB, mat_smul_pow]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← pow_mul]
      have h1 : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ (k * r) := pow_dvd_pow (2 : ℤ) (by nlinarith)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
    have hdvd_main : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ k * ((q : ℤ) * B i₁ j₁) := by
      have heq : (2 : ℤ) ^ k * ((q : ℤ) * B i₁ j₁) =
          -(∑ r ∈ Finset.Ico 2 (q + 1), (q.choose r : ℤ) * (D ^ r) i₁ j₁) := by linarith
      rw [heq]
      exact dvd_neg.mpr hdvd_sum
    rw [pow_succ] at hdvd_main
    have h2_qB : (2 : ℤ) ∣ (q : ℤ) * B i₁ j₁ :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))).mp hdvd_main
    have h2_nat : 2 ∣ q * (B i₁ j₁).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h2_qB
      simpa [Int.natAbs_mul] using this
    rcases Nat.prime_two.dvd_mul.mp h2_nat with h2q | h2B
    · exact hq2 ((hq.dvd_iff_eq (by decide)).mp h2q)
    · exact hB1 (Int.ofNat_dvd_left.mpr h2B)

/-- Every `g ∈ Gamma m N` satisfies `N ∣ (g.1 - 1) i j`. -/
lemma dvd_sub_one_of_mem_gamma {m N : ℕ} {g : SpecialLinearGroup (Fin m) ℤ} (hg : g ∈ Gamma m N)
    (i j : Fin m) : (N : ℤ) ∣ (g.1 - 1) i j := by
  have hker : modNHom m N g = 1 := hg
  have hentry : (g.1 i j : ZMod N) = (1 : Matrix (Fin m) (Fin m) (ZMod N)) i j := by
    have := congrArg (fun M : SpecialLinearGroup (Fin m) (ZMod N) ↦ M.1 i j) hker
    simpa [modNHom] using this
  have h1cast : ((1 : Matrix (Fin m) (Fin m) ℤ) i j : ZMod N) =
      (1 : Matrix (Fin m) (Fin m) (ZMod N)) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h0 : (((g.1 - 1) i j : ℤ) : ZMod N) = 0 := by
    simp only [Matrix.sub_apply, Int.cast_sub, h1cast, hentry, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h0

/-- **Minkowski's theorem**: for every `m : ℕ` and `N ≥ 3`, `Γ_m(N)` is torsion-free. -/
theorem gamma_torsionFree (m N : ℕ) (hN : 3 ≤ N) : IsMulTorsionFree (Gamma m N) := by
  apply isMulTorsionFree_of_prime_order
  intro g q hq hgq
  by_contra hg1
  have hAne : g.1.1 ≠ 1 := fun h1 ↦ hg1 (Subtype.ext (Subtype.ext h1))
  have hAq : g.1.1 ^ q = 1 := by
    have := congrArg (fun x : Gamma m N ↦ x.1.1) hgq
    simpa using this
  have hdivN : ∀ i j : Fin m, (N : ℤ) ∣ (g.1.1 - 1) i j := dvd_sub_one_of_mem_gamma g.2
  by_cases h4 : 4 ∣ N
  · have hdiv4 : ∀ i j : Fin m, (4 : ℤ) ∣ (g.1.1 - 1) i j :=
      fun i j ↦ dvd_trans (by exact_mod_cast h4) (hdivN i j)
    exact mat_four_mod_ker_torsionFree g.1.1 hdiv4 hAne hq hAq
  · have hodd_fac : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ N := by
      by_cases h2 : 2 ∣ N
      · obtain ⟨M, rfl⟩ := h2
        have hM_odd : ¬ (2 ∣ M) := fun h2M ↦ h4 (by obtain ⟨k, rfl⟩ := h2M; exact ⟨k, by ring⟩)
        have hM_ne1 : M ≠ 1 := by omega
        let p := M.minFac
        have hp : p.Prime := Nat.minFac_prime hM_ne1
        have hpM : p ∣ M := Nat.minFac_dvd M
        have hp2 : p ≠ 2 := fun h ↦ hM_odd (h ▸ hpM)
        exact ⟨p, hp, hp2, dvd_mul_of_dvd_right hpM 2⟩
      · let p := N.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpN : p ∣ N := Nat.minFac_dvd N
        have hp2 : p ≠ 2 := fun h ↦ h2 (h ▸ hpN)
        exact ⟨p, hp, hp2, hpN⟩
    obtain ⟨p, hp, hp2, hpN⟩ := hodd_fac
    have hdivp : ∀ i j : Fin m, (p : ℤ) ∣ (g.1.1 - 1) i j :=
      fun i j ↦ dvd_trans (by exact_mod_cast hpN) (hdivN i j)
    exact mat_odd_prime_mod_ker_torsionFree hp hp2 g.1.1 hdivp hAne hq hAq

/-- `E3 N ≤ Gamma 3 N` for every `N : ℕ`. -/
lemma e3_le_gamma (N : ℕ) : E3 N ≤ Gamma 3 N := by
  rw [E3, Subgroup.closure_le]
  rintro g ⟨i, j, hij, rfl⟩
  change modNHom 3 N (elemSL3 i j hij (N : ℤ)) = 1
  apply Subtype.ext; ext a b
  change ((1 + Matrix.single i j (N : ℤ)) a b : ZMod N) =
    (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) a b
  by_cases ha : a = i ∧ b = j
  · rcases ha with ⟨rfl, rfl⟩
    simp [Matrix.single, hij]
  · have hsingle : Matrix.single i j (N : ℤ) a b = 0 := by
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs with h
      · exact (ha ⟨h.1.symm, h.2.symm⟩).elim
      · rfl
    simp only [Matrix.add_apply, hsingle, add_zero]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

/-- **Theorem 12 (Sharp torsion-freeness threshold for `E₃(N)`)**: for every `N ≥ 3`, `E₃(N)` is
torsion-free. -/
theorem e3_torsionFree_of_three_le (N : ℕ) (hN : 3 ≤ N) : IsMulTorsionFree (E3 N) := by
  have _ : IsMulTorsionFree (Gamma 3 N) := gamma_torsionFree 3 N hN
  let ι : E3 N →* Gamma 3 N := Subgroup.inclusion (e3_le_gamma N)
  have hι : Function.Injective ι := Subgroup.inclusion_injective (e3_le_gamma N)
  exact isMulTorsionFree_of_prime_order fun g q hq hgq ↦ by
    have h1 : ι g ^ q = 1 := by rw [← map_pow, hgq, map_one]
    have htriv : ι g = 1 :=
      IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (n := q) hq.ne_zero
        (Commute.one_right (ι g)) (by rw [h1, one_pow])
    exact hι (htriv.trans (map_one ι).symm)

end KappaPred.Minkowski
