module
public import Order.HigherRank.Congruence
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Structural properties of `Γ(3) ≤ SL₃(ℤ)`

Proves two classical properties of `Γ(3)`:
- `HigherRank.Proved.gamma3_finiteIndex`: `Γ(3)` has finite index in `SL₃(ℤ)`.
- `HigherRank.Proved.gamma3_torsionFree`: `Γ(3)` is torsion-free (Minkowski 1887).
-/

@[expose] public section
namespace HigherRank.Proved

/-- `Γ(3)` has finite index in `SL₃(ℤ)` because `SL₃(ℤ/3ℤ)` is finite. -/
theorem gamma3_finiteIndex : HigherRank.Gamma3.FiniteIndex := by
  have : Finite (HigherRank.SL3Z ⧸ HigherRank.Gamma3) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange HigherRank.mod3Hom).symm.toEquiv
  exact ⟨Nat.card_pos.ne'⟩

private lemma int_dvd_of_zmod3_eq_zero {a : ℤ} (h : (a : ZMod 3) = 0) : (3 : ℤ) ∣ a := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h

private lemma matrix_one_add_pow_three (D : Matrix (Fin 3) (Fin 3) ℤ) :
    (1 + D) ^ 3 = 1 + (3 : ℤ) • D + (3 : ℤ) • D ^ 2 + D ^ 3 := by
  have h2 : (1 + D) ^ 2 = 1 + (2 : ℤ) • D + D ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, two_zsmul]
    rw [← sq]
    abel
  have h3_smul : ∀ X : Matrix (Fin 3) (Fin 3) ℤ, (3 : ℤ) • X = X + X + X := fun X => by
    rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, add_zsmul, add_zsmul, one_zsmul]
  rw [pow_succ, h2]
  simp only [two_zsmul, h3_smul, add_mul, mul_add, one_mul, mul_one]
  simp only [← sq, ← pow_succ]
  abel

private lemma matrix_one_add_pow_split (D : Matrix (Fin 3) (Fin 3) ℤ) {q : ℕ} (hq : 2 ≤ q) :
    (1 + D) ^ q =
      1 + (q : ℤ) • D +
      ∑ t ∈ Finset.range (q - 1), (q.choose (t + 2) : ℤ) • D ^ (t + 2) := by
  have hcomm : Commute D (1 : Matrix (Fin 3) (Fin 3) ℤ) := Commute.one_right D
  have hpow : (1 + D) ^ q = ∑ m ∈ Finset.range (q + 1), D ^ m * (1 : Matrix (Fin 3) (Fin 3) ℤ) ^ (q - m) * (q.choose m : ℕ) := by
    rw [add_comm]
    exact hcomm.add_pow q
  rw [hpow]
  have hsimp : ∀ m : ℕ,
      D ^ m * (1 : Matrix (Fin 3) (Fin 3) ℤ) ^ (q - m) * (q.choose m : ℕ) =
      (q.choose m : ℤ) • D ^ m := by
    intro m
    rw [one_pow, mul_one, ← nsmul_eq_mul', natCast_zsmul]
  simp_rw [hsimp]
  have hq1 : q + 1 = (q - 1) + 2 := by omega
  rw [hq1, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_smul,
    Nat.zero_add, Nat.choose_one_right, pow_one]
  have hsum_eq :
      ∑ x ∈ Finset.range (q - 1), (q.choose (x + 1 + 1) : ℤ) • D ^ (x + 1 + 1) =
      ∑ x ∈ Finset.range (q - 1), (q.choose (x + 2) : ℤ) • D ^ (x + 2) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hsum_eq]
  abel

private lemma mat_smul_pow (c : ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ) (m : ℕ) :
    (c • A) ^ m = (c ^ m) • A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, pow_succ]

private lemma three_dvd_of_prime_ne_three {q : ℕ} (hq : Nat.Prime q) (hne : q ≠ 3)
    {a : ℤ} (h : (3 : ℤ) ∣ (q : ℤ) * a) : (3 : ℤ) ∣ a := by
  have hcop : Nat.Coprime 3 q := by
    rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro hdvd
    have h3 : q = 3 := (hq.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide) |>.symm
    exact hne h3
  have hcopZ : IsCoprime (3 : ℤ) (q : ℤ) := by
    exact_mod_cast hcop.isCoprime
  exact hcopZ.dvd_of_dvd_mul_left h

/-- `Γ(3)` is torsion-free (Minkowski 1887). -/
theorem gamma3_torsionFree :
    ∀ g : HigherRank.Gamma3, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
  classical
  intro g n hn hgn
  by_contra hg1
  have hn1 : 1 < n := by
    by_contra hle
    have hne1 : n = 1 := by omega
    subst hne1
    exact hg1 (by simpa using hgn)
  have hex : ∃ m : ℕ, 1 < m ∧ g ^ m = 1 := ⟨n, hn1, hgn⟩
  let m := Nat.find hex
  have hm_spec : 1 < m ∧ g ^ m = 1 := Nat.find_spec hex
  have hm_min : ∀ k < m, ¬ (1 < k ∧ g ^ k = 1) := fun k hk => Nat.find_min hex hk
  let q := m.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  obtain ⟨d, hd⟩ := hq_dvd
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  have hd_lt : d < m := by
    have : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq_ge2
    omega
  let h : HigherRank.Gamma3 := g ^ d
  have hh_ne : h ≠ 1 := by
    intro hh1
    by_cases hd1 : d = 1
    · change g ^ d = 1 at hh1
      rw [hd1, pow_one] at hh1
      exact hg1 hh1
    · exact hm_min d hd_lt ⟨by omega, hh1⟩
  have hh_pow : h ^ q = 1 := by
    show (g ^ d) ^ q = 1
    rw [← pow_mul, mul_comm, ← hd]
    exact hm_spec.2
  -- Move to M = h.1.1 in Matrix (Fin 3) (Fin 3) ℤ
  let M : Matrix (Fin 3) (Fin 3) ℤ := h.1.1
  have hM_ne : M ≠ 1 := by
    intro hM1
    apply hh_ne
    apply Subtype.ext
    apply Subtype.ext
    exact hM1
  have hM_pow : M ^ q = 1 := by
    have h1 : (h ^ q).1.1 = (1 : HigherRank.Gamma3).1.1 := congrArg (fun x => x.1.1) hh_pow
    simpa [M] using h1
  let D : Matrix (Fin 3) (Fin 3) ℤ := M - 1
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hM_ne
  have hMD : M = 1 + D := by simp [D]
  have hD_div3 : ∀ i j : Fin 3, (3 : ℤ) ∣ D i j := by
    intro i j
    have hker : HigherRank.mod3Hom h.1 = 1 := h.2
    have hentry : (M.map (Int.castRingHom (ZMod 3))) i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) i j := by
      have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3) => x.1 i j) hker
      simpa [HigherRank.mod3Hom, M] using this
    apply int_dvd_of_zmod3_eq_zero
    simp only [D, Matrix.sub_apply, Int.cast_sub]
    have h1cast : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 3) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [h1cast]
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hentry
    rw [hentry, sub_self]
  -- Extract maximal k >= 1 with 3^k | D
  have hex_not : ∃ r : ℕ, ¬ ∀ i j : Fin 3, (3 : ℤ) ^ r ∣ D i j := by
    have hex_ij : ∃ i j : Fin 3, D i j ≠ 0 := by
      by_contra hall0
      push Not at hall0
      apply hD_ne
      ext i j
      exact hall0 i j
    obtain ⟨i₀, j₀, hne0⟩ := hex_ij
    refine ⟨(D i₀ j₀).natAbs + 1, ?_⟩
    intro hall
    have hdvd := hall i₀ j₀
    have hle : ((3 : ℤ) ^ ((D i₀ j₀).natAbs + 1)).natAbs ≤ (D i₀ j₀).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdvd hne0
    have hpow_abs : ((3 : ℤ) ^ ((D i₀ j₀).natAbs + 1)).natAbs = 3 ^ ((D i₀ j₀).natAbs + 1) := by
      simp
    rw [hpow_abs] at hle
    have hlt : (D i₀ j₀).natAbs < 3 ^ ((D i₀ j₀).natAbs + 1) := by
      calc (D i₀ j₀).natAbs
          < (D i₀ j₀).natAbs + 1 := Nat.lt_succ_self _
        _ < 2 ^ ((D i₀ j₀).natAbs + 1) := Nat.lt_two_pow_self
        _ ≤ 3 ^ ((D i₀ j₀).natAbs + 1) := Nat.pow_le_pow_left (by decide) _
    omega
  let k₁ := Nat.find hex_not
  have hk₁_not : ¬ ∀ i j : Fin 3, (3 : ℤ) ^ k₁ ∣ D i j := Nat.find_spec hex_not
  have hk₁_ge2 : 2 ≤ k₁ := by
    by_contra hlt2
    have hcases : k₁ = 0 ∨ k₁ = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0] at hk₁_not
      exact hk₁_not (fun i j => by simp)
    · rw [h1] at hk₁_not
      exact hk₁_not (fun i j => by simpa using hD_div3 i j)
  let k := k₁ - 1
  have hk_pos : 1 ≤ k := by omega
  have hk_dvd : ∀ i j : Fin 3, (3 : ℤ) ^ k ∣ D i j := by
    have := Nat.find_min hex_not (show k < k₁ by omega)
    simpa using this
  have hk_not : ¬ ∀ i j : Fin 3, (3 : ℤ) ^ (k + 1) ∣ D i j := by
    have : k + 1 = k₁ := by omega
    rwa [this]
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => D i j / (3 : ℤ) ^ k
  have hDA : D = ((3 : ℤ) ^ k) • A := by
    ext i j
    change D i j = (3 : ℤ) ^ k * (D i j / (3 : ℤ) ^ k)
    exact (Int.mul_ediv_cancel' (hk_dvd i j)).symm
  have hA_not3 : ¬ ∀ i j : Fin 3, (3 : ℤ) ∣ A i j := by
    intro hall3
    apply hk_not
    intro i j
    obtain ⟨c, hc⟩ := hall3 i j
    refine ⟨c, ?_⟩
    have h1 : D i j = (3 : ℤ) ^ k * A i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDA i) j
    rw [h1, hc, pow_succ, mul_assoc]
  have h1Dq : (1 + D) ^ q = 1 := by
    rw [← hMD]
    exact hM_pow
  by_cases hq3 : q = 3
  · -- Case q = 3
    rw [hq3] at h1Dq
    have hexp := matrix_one_add_pow_three D
    rw [h1Dq] at hexp
    have hzero : (3 : ℤ) • D + (3 : ℤ) • D ^ 2 + D ^ 3 = 0 := by
      ext i j
      have := congrFun (congrFun hexp i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
      linarith
    apply hA_not3
    intro i j
    have hij := congrFun (congrFun hzero i) j
    rw [hDA, mat_smul_pow, mat_smul_pow] at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    have hpow2 : (3 : ℤ) * ((3 : ℤ) ^ k) ^ 2 = (3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ k := by
      rw [← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      omega
    have hpow3 : ((3 : ℤ) ^ k) ^ 3 = (3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (2 * k - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hpow1 : (3 : ℤ) * (3 : ℤ) ^ k = (3 : ℤ) ^ (k + 1) := by
      rw [pow_succ']
    have hfac : (3 : ℤ) ^ (k + 1) * (A i j + (3 : ℤ) ^ k * (A ^ 2) i j + (3 : ℤ) ^ (2 * k - 1) * (A ^ 3) i j) = 0 := by
      calc (3 : ℤ) ^ (k + 1) * (A i j + (3 : ℤ) ^ k * (A ^ 2) i j + (3 : ℤ) ^ (2 * k - 1) * (A ^ 3) i j)
          = (3 : ℤ) ^ (k + 1) * A i j + ((3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ k) * (A ^ 2) i j +
            ((3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (2 * k - 1)) * (A ^ 3) i j := by ring
        _ = (3 : ℤ) * ((3 : ℤ) ^ k * A i j) + (3 : ℤ) * (((3 : ℤ) ^ k) ^ 2 * (A ^ 2) i j) +
            ((3 : ℤ) ^ k) ^ 3 * (A ^ 3) i j := by rw [← hpow2, ← hpow3, ← hpow1]; ring
        _ = 0 := hij
    have hne0 : (3 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by decide)
    have hsum0 : A i j + (3 : ℤ) ^ k * (A ^ 2) i j + (3 : ℤ) ^ (2 * k - 1) * (A ^ 3) i j = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hne0
    have h3_1 : (3 : ℤ) ∣ (3 : ℤ) ^ k := dvd_pow_self (3 : ℤ) (by omega)
    have h3_2 : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * k - 1) := dvd_pow_self (3 : ℤ) (by omega)
    have hA_eq : A i j = -((3 : ℤ) ^ k * (A ^ 2) i j + (3 : ℤ) ^ (2 * k - 1) * (A ^ 3) i j) := by
      linarith
    rw [hA_eq]
    exact (dvd_add (dvd_mul_of_dvd_left h3_1 _) (dvd_mul_of_dvd_left h3_2 _)).neg_right
  · -- Case q != 3
    have hexp := matrix_one_add_pow_split D hq_ge2
    rw [h1Dq] at hexp
    have hzero : (q : ℤ) • D + ∑ t ∈ Finset.range (q - 1), (q.choose (t + 2) : ℤ) • D ^ (t + 2) = 0 := by
      ext i j
      have := congrFun (congrFun hexp i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
      linarith
    apply hA_not3
    intro i j
    have hij := congrFun (congrFun hzero i) j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at hij
    have hterm : ∀ t : ℕ,
        (q.choose (t + 2) : ℤ) * (D ^ (t + 2)) i j =
        (3 : ℤ) ^ k * ((3 : ℤ) * ((q.choose (t + 2) : ℤ) * (3 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j)) := by
      intro t
      rw [hDA, mat_smul_pow]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hpow : ((3 : ℤ) ^ k) ^ (t + 2) = (3 : ℤ) ^ k * ((3 : ℤ) * (3 : ℤ) ^ (k * (t + 1) - 1)) := by
        rw [← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        have hpos : 1 ≤ k * (t + 1) := Nat.mul_pos hk_pos (Nat.succ_pos t)
        have h1 : k * (t + 1) - 1 + 1 = k * (t + 1) := Nat.sub_add_cancel hpos
        rw [h1]
        ring
      rw [hpow]
      ring
    simp_rw [hterm, ← Finset.mul_sum] at hij
    have hD_ij : D i j = (3 : ℤ) ^ k * A i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDA i) j
    rw [hD_ij] at hij
    have hfac : (3 : ℤ) ^ k * ((q : ℤ) * A i j +
        (3 : ℤ) * ∑ t ∈ Finset.range (q - 1),
          (q.choose (t + 2) : ℤ) * (3 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j) = 0 := by
      linarith
    have hne0 : (3 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
    have hsum0 : (q : ℤ) * A i j +
        (3 : ℤ) * ∑ t ∈ Finset.range (q - 1),
          (q.choose (t + 2) : ℤ) * (3 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hne0
    have h3_qa : (3 : ℤ) ∣ (q : ℤ) * A i j := by
      refine ⟨-(∑ t ∈ Finset.range (q - 1),
        (q.choose (t + 2) : ℤ) * (3 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j), ?_⟩
      linarith
    exact three_dvd_of_prime_ne_three hq_prime hq3 h3_qa

end HigherRank.Proved
end
