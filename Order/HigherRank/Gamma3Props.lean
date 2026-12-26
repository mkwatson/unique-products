module
public import Order.HigherRank.Congruence
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Structural properties of `Γ(3) ≤ SL₃(ℤ)` and Minkowski's torsion-freeness theorem

Proves `HigherRank.Proved.gamma3_finiteIndex` (by finiteness of `SL₃(ℤ/3ℤ)`) and
`HigherRank.Proved.gamma3_torsionFree` via a general Minkowski torsion-freeness theorem
`HigherRank.Proved.minkowski_matrix_pow_eq_one` for integer matrices congruent to the identity
modulo `p ^ e` (`p` prime, `e ≥ 1`, and `e ≥ 2` when `p = 2`). Given a nontrivial matrix of prime
order `q`, factoring out the highest power `p ^ k` dividing `M - 1` and expanding `(1 + p^k • A)^q`
forces `p ∣ A` in both cases `q = p` and `q ≠ p`.
-/

@[expose] public section
namespace HigherRank.Proved

/-- `Γ(3)` has finite index in `SL₃(ℤ)` because `SL₃(ℤ/3ℤ)` is finite. -/
theorem gamma3_finiteIndex : HigherRank.Gamma3.FiniteIndex := by
  have : Finite (HigherRank.SL3Z ⧸ HigherRank.Gamma3) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange HigherRank.mod3Hom).symm.toEquiv
  exact ⟨Nat.card_pos.ne'⟩

private lemma matrix_one_add_pow_split {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ)
    {q : ℕ} (hq : 2 ≤ q) :
    (1 + D) ^ q =
      1 + (q : ℤ) • D +
      ∑ t ∈ Finset.range (q - 1), (q.choose (t + 2) : ℤ) • D ^ (t + 2) := by
  have hpow : (1 + D) ^ q = ∑ m ∈ Finset.range (q + 1), (q.choose m : ℤ) • D ^ m := by
    rw [add_comm, (Commute.one_right D).add_pow q]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', natCast_zsmul]
  rw [hpow, show q + 1 = (q - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_smul,
    Nat.zero_add, Nat.choose_one_right, pow_one]
  abel

private lemma mat_smul_pow {n : ℕ} (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) :
    (c • A) ^ m = (c ^ m) • A ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, pow_succ]

/-- Minkowski's theorem: an integer `n × n` matrix congruent to `1` modulo `p ^ e` (where `p` is
prime, `e ≥ 1`, and `e ≥ 2` when `p = 2`) has no nontrivial finite order. -/
theorem minkowski_matrix_pow_eq_one {n p e : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (he2 : p = 2 → 2 ≤ e)
    (M : Matrix (Fin n) (Fin n) ℤ)
    (hcong : ∀ i j : Fin n, (p : ℤ) ^ e ∣ (M - 1) i j)
    {m₀ : ℕ} (hm₀ : 0 < m₀) (hMpow : M ^ m₀ = 1) : M = 1 := by
  classical
  by_contra hM1
  have hm₀1 : 1 < m₀ := by
    by_contra hle; have : m₀ = 1 := by omega
    exact hM1 (by simpa [this] using hMpow)
  have hex : ∃ m : ℕ, 1 < m ∧ M ^ m = 1 := ⟨m₀, hm₀1, hMpow⟩
  let m := Nat.find hex
  have hm_spec : 1 < m ∧ M ^ m = 1 := Nat.find_spec hex
  set q := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d, hd⟩ := Nat.minFac_dvd m
  have hd_pos : 0 < d := by
    by_contra h0; rw [show d = 0 by omega, mul_zero] at hd; omega
  have hd_lt : d < m := by
    have : 2 * d ≤ m.minFac * d := Nat.mul_le_mul_right d hq_prime.two_le; omega
  let N : Matrix (Fin n) (Fin n) ℤ := M ^ d
  have hN_ne : N ≠ 1 := fun h1 => by
    by_cases hd1 : d = 1
    · exact hM1 (by simpa [N, hd1] using h1)
    · exact Nat.find_min hex hd_lt ⟨by omega, h1⟩
  have hN_pow : N ^ q = 1 := by
    dsimp [N]; rw [← pow_mul, mul_comm, ← hd]; exact hm_spec.2
  have hN_cong : ∀ i j : Fin n, (p : ℤ) ^ e ∣ (N - 1) i j := by
    have hmapM : M.map (Int.castRingHom (ZMod (p ^ e))) = 1 := by
      ext i j
      have h0 : (((M - 1) i j : ℤ) : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hcong i j)
      simpa [Matrix.one_apply, sub_eq_zero] using h0
    have hmapPow : ∀ r : ℕ, (M ^ r).map (Int.castRingHom (ZMod (p ^ e))) = 1 := fun r => by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, Matrix.map_mul, ih, hmapM, one_mul]
    have hmapN : N.map (Int.castRingHom (ZMod (p ^ e))) = 1 := hmapPow d
    intro i j
    have h0 : (((N - 1) i j : ℤ) : ZMod (p ^ e)) = 0 := by
      have := congrFun (congrFun hmapN i) j
      simpa [Matrix.one_apply, sub_eq_zero] using this
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  let D : Matrix (Fin n) (Fin n) ℤ := N - 1
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hN_ne
  -- Extract the maximal `k ≥ e` with `p ^ k ∣ D`.
  have hex_not : ∃ r : ℕ, ¬ ∀ i j : Fin n, (p : ℤ) ^ r ∣ D i j := by
    obtain ⟨i₀, j₀, hne0⟩ : ∃ i j : Fin n, D i j ≠ 0 := by
      by_contra h; push Not at h; exact hD_ne (Matrix.ext h)
    refine ⟨(D i₀ j₀).natAbs + 1, fun hall => ?_⟩
    have hle := Int.natAbs_le_of_dvd_ne_zero (hall i₀ j₀) hne0
    simp only [Int.natAbs_pow, Int.natAbs_natCast] at hle
    have hlt : (D i₀ j₀).natAbs < p ^ ((D i₀ j₀).natAbs + 1) :=
      (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left hp.two_le _))
    omega
  let k₁ := Nat.find hex_not
  have hk₁_not : ¬ ∀ i j : Fin n, (p : ℤ) ^ k₁ ∣ D i j := Nat.find_spec hex_not
  have hk₁_gt_e : e < k₁ := by
    by_contra hle
    exact hk₁_not fun i j =>
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hN_cong i j)
  let k := k₁ - 1
  have hk_ge_e : e ≤ k := by omega
  have hk_dvd : ∀ i j : Fin n, (p : ℤ) ^ k ∣ D i j := by
    simpa using Nat.find_min hex_not (show k < k₁ by omega)
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => D i j / (p : ℤ) ^ k
  have hDA : D = ((p : ℤ) ^ k) • A := Matrix.ext fun i j =>
    (Int.mul_ediv_cancel' (hk_dvd i j)).symm
  have hA_notp : ¬ ∀ i j : Fin n, (p : ℤ) ∣ A i j := fun hall =>
    (show ¬ ∀ i j : Fin n, (p : ℤ) ^ (k + 1) ∣ D i j by rwa [show k + 1 = k₁ by omega])
      fun i j => by
        obtain ⟨c, hc⟩ := hall i j
        refine ⟨c, ?_⟩
        have h1 : D i j = (p : ℤ) ^ k * A i j := congrFun (congrFun hDA i) j
        rw [h1, hc, pow_succ, mul_assoc]
  have hzero : (q : ℤ) • D +
      ∑ t ∈ Finset.range (q - 1), (q.choose (t + 2) : ℤ) • D ^ (t + 2) = 0 := by
    have hexp := matrix_one_add_pow_split D hq_prime.two_le
    rw [show 1 + D = N by simp [D], hN_pow] at hexp
    ext i j
    have := congrFun (congrFun hexp i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
    linarith
  apply hA_notp
  intro i j
  have hij := congrFun (congrFun hzero i) j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, hDA, mat_smul_pow] at hij
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hqp : q = p
  · rw [hqp] at hij
    have hdvd_sum : (p : ℤ) ^ (k + 2) ∣
        ∑ t ∈ Finset.range (p - 1),
          (p.choose (t + 2) : ℤ) * (((p : ℤ) ^ k) ^ (t + 2) * (A ^ (t + 2)) i j) := by
      refine Finset.dvd_sum fun t ht => ?_
      have ht_lt : t < p - 1 := Finset.mem_range.mp ht
      rw [← mul_assoc, ← pow_mul]
      by_cases hlast : t + 2 = p
      · have hexp_ge : k + 2 ≤ k * (t + 2) := by
          rw [hlast]
          by_cases hp2 : p = 2
          · have := he2 hp2; subst hp2; omega
          · have : 3 ≤ p := by have := hp.two_le; omega
            nlinarith
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hexp_ge) _) _
      · have hch : (p : ℤ) ∣ (p.choose (t + 2) : ℤ) :=
          Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) (by omega))
        have hexp_ge : k + 1 ≤ k * (t + 2) := by nlinarith
        have : (p : ℤ) ^ (k + 2) ∣ (p.choose (t + 2) : ℤ) * (p : ℤ) ^ (k * (t + 2)) := by
          rw [show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
          exact mul_dvd_mul hch (pow_dvd_pow _ hexp_ge)
        exact dvd_mul_of_dvd_left this _
    have hdvd_term : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) ^ (k + 1) * A i j := by
      have : (p : ℤ) ^ (k + 1) * A i j =
          -(∑ t ∈ Finset.range (p - 1),
            (p.choose (t + 2) : ℤ) * (((p : ℤ) ^ k) ^ (t + 2) * (A ^ (t + 2)) i j)) := by
        rw [pow_succ']; linarith
      exact this ▸ hdvd_sum.neg_right
    rw [pow_succ] at hdvd_term
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp_ne)).mp hdvd_term
  · have hdvd_sum : (p : ℤ) ^ (k + 1) ∣
        ∑ t ∈ Finset.range (q - 1),
          (q.choose (t + 2) : ℤ) * (((p : ℤ) ^ k) ^ (t + 2) * (A ^ (t + 2)) i j) := by
      refine Finset.dvd_sum fun t _ => ?_
      rw [← mul_assoc, ← pow_mul]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _
    have hdvd_term : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * ((q : ℤ) * A i j) := by
      have : (p : ℤ) ^ k * ((q : ℤ) * A i j) =
          -(∑ t ∈ Finset.range (q - 1),
            (q.choose (t + 2) : ℤ) * (((p : ℤ) ^ k) ^ (t + 2) * (A ^ (t + 2)) i j)) := by
        linarith
      exact this ▸ hdvd_sum.neg_right
    rw [pow_succ] at hdvd_term
    have hp_qa : (p : ℤ) ∣ (q : ℤ) * A i j :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ hp_ne)).mp hdvd_term
    have hcop : IsCoprime (p : ℤ) (q : ℤ) := by
      exact_mod_cast ((Nat.coprime_primes hp hq_prime).mpr (Ne.symm hqp)).isCoprime
    exact hcop.dvd_of_dvd_mul_left hp_qa

/-- `Γ(3)` is torsion-free (Minkowski 1887). -/
theorem gamma3_torsionFree :
    ∀ g : HigherRank.Gamma3, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
  intro g n hn hgn
  have hcong : ∀ i j : Fin 3, ((3 : ℕ) : ℤ) ^ 1 ∣ (g.1.1 - 1) i j := fun i j => by
    have hent := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3) => x.1 i j) g.2
    have h0 : (((g.1.1 - 1) i j : ℤ) : ZMod 3) = 0 := by
      simp only [Matrix.sub_apply, Int.cast_sub]
      have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 3) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) i j := by fin_cases i <;> fin_cases j <;> simp
      rw [h1]; simpa [HigherRank.mod3Hom, sub_eq_zero] using hent
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
  have hpow : g.1.1 ^ n = 1 := by simpa using congrArg (fun x : HigherRank.Gamma3 => x.1.1) hgn
  exact Subtype.ext (Subtype.ext (minkowski_matrix_pow_eq_one (by decide : Nat.Prime 3)
    le_rfl (by decide) g.1.1 hcong hn hpow))

end HigherRank.Proved
end