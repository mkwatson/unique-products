module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Order.HigherRank.SL3UP.Basic

/-!
# The principal congruence subgroup `Γ(4) ≤ SL₃(ℤ)`

Defines the level-4 principal congruence subgroup

`Gamma4 = ker (SL₃(ℤ) → SL₃(ℤ/4ℤ))`

and establishes its two classical structural properties:
- `SL3UP.gamma4_finiteIndex`: `Γ(4)` has finite index in `SL₃(ℤ)`.
- `SL3UP.gamma4_torsionFree`: `Γ(4)` is torsion-free (Minkowski 1887).
-/

@[expose] public section

namespace SL3UP

/-- Reduction modulo `4` from `SL₃(ℤ)` to `SL₃(ℤ/4ℤ)`. -/
def mod4Hom : SL3Z →* Matrix.SpecialLinearGroup (Fin 3) (ZMod 4) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))

/-- The principal congruence subgroup `Γ(4) = ker(SL₃(ℤ) → SL₃(ℤ/4ℤ))`. -/
def Gamma4 : Subgroup SL3Z :=
  mod4Hom.ker

/-- `Γ(4)` has finite index in `SL₃(ℤ)` because `SL₃(ℤ/4ℤ)` is finite. -/
theorem gamma4_finiteIndex : Gamma4.FiniteIndex := by
  have : Finite (SL3Z ⧸ Gamma4) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange mod4Hom).symm.toEquiv
  exact ⟨Nat.card_pos.ne'⟩

/-- A group in which no nontrivial element has finite positive order is torsion-free. -/
theorem isMulTorsionFree_of_pow_eq_one {G : Type*} [Group G]
    (h : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute n hn a b hab hpow := by
    have h1 : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (h (a * b⁻¹) n (Nat.pos_of_ne_zero hn) h1)

private lemma int_dvd_four_of_zmod4_eq_zero {a : ℤ} (h : (a : ZMod 4) = 0) : (4 : ℤ) ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp h

private lemma matrix_one_add_sq (D : Matrix (Fin 3) (Fin 3) ℤ) :
    (1 + D) ^ 2 = 1 + (2 : ℤ) • D + D ^ 2 := by
  rw [sq, add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, two_zsmul]
  rw [← sq]
  abel

private lemma matrix_one_add_pow_split (D : Matrix (Fin 3) (Fin 3) ℤ) {q : ℕ} (hq : 2 ≤ q) :
    (1 + D) ^ q =
      1 + (q : ℤ) • D +
      ∑ t ∈ Finset.range (q - 1), (q.choose (t + 2) : ℤ) • D ^ (t + 2) := by
  have hcomm : Commute D (1 : Matrix (Fin 3) (Fin 3) ℤ) := Commute.one_right D
  have hpow : (1 + D) ^ q =
      ∑ m ∈ Finset.range (q + 1),
        D ^ m * (1 : Matrix (Fin 3) (Fin 3) ℤ) ^ (q - m) * (q.choose m : ℕ) := by
    rw [add_comm]
    exact hcomm.add_pow q
  rw [hpow]
  have hsimp : ∀ m : ℕ,
      D ^ m * (1 : Matrix (Fin 3) (Fin 3) ℤ) ^ (q - m) * (q.choose m : ℕ) =
      (q.choose m : ℤ) • D ^ m := fun m => by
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

private lemma two_dvd_of_prime_ne_two {q : ℕ} (hq : Nat.Prime q) (hne : q ≠ 2)
    {a : ℤ} (h : (2 : ℤ) ∣ (q : ℤ) * a) : (2 : ℤ) ∣ a := by
  have hcop : Nat.Coprime 2 q := by
    rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro hdvd
    have h2 : q = 2 := (hq.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide) |>.symm
    exact hne h2
  have hcopZ : IsCoprime (2 : ℤ) (q : ℤ) := by
    exact_mod_cast hcop.isCoprime
  exact hcopZ.dvd_of_dvd_mul_left h

/-- No nontrivial element of `Γ(4)` has finite positive order (Minkowski 1887). -/
theorem gamma4_pow_eq_one :
    ∀ g : Gamma4, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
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
  let h : Gamma4 := g ^ d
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
  let M : Matrix (Fin 3) (Fin 3) ℤ := h.1.1
  have hM_ne : M ≠ 1 := by
    intro hM1
    apply hh_ne
    apply Subtype.ext
    apply Subtype.ext
    exact hM1
  have hM_pow : M ^ q = 1 := by
    have h1 : (h ^ q).1.1 = (1 : Gamma4).1.1 := congrArg (fun x => x.1.1) hh_pow
    simpa [M] using h1
  let D : Matrix (Fin 3) (Fin 3) ℤ := M - 1
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hM_ne
  have hMD : M = 1 + D := by simp [D]
  have hD_div4 : ∀ i j : Fin 3, (4 : ℤ) ∣ D i j := by
    intro i j
    have hker : mod4Hom h.1 = 1 := h.2
    have hentry : (M.map (Int.castRingHom (ZMod 4))) i j =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j := by
      have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 3) (ZMod 4) => x.1 i j) hker
      simpa [mod4Hom, M] using this
    apply int_dvd_four_of_zmod4_eq_zero
    simp only [D, Matrix.sub_apply, Int.cast_sub]
    have h1cast : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 4) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [h1cast]
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hentry
    rw [hentry, sub_self]
  have hex_not : ∃ r : ℕ, ¬ ∀ i j : Fin 3, (2 : ℤ) ^ r ∣ D i j := by
    have hex_ij : ∃ i j : Fin 3, D i j ≠ 0 := by
      by_contra hall0
      push Not at hall0
      apply hD_ne
      ext i j
      exact hall0 i j
    obtain ⟨i₀, j₀, hne0⟩ := hex_ij
    refine ⟨(D i₀ j₀).natAbs + 1, ?_⟩
    intro hall
    have hle : ((2 : ℤ) ^ ((D i₀ j₀).natAbs + 1)).natAbs ≤ (D i₀ j₀).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero (hall i₀ j₀) hne0
    have hpow_abs : ((2 : ℤ) ^ ((D i₀ j₀).natAbs + 1)).natAbs =
        2 ^ ((D i₀ j₀).natAbs + 1) := by simp
    rw [hpow_abs] at hle
    have hlt : (D i₀ j₀).natAbs < 2 ^ ((D i₀ j₀).natAbs + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  let k₁ := Nat.find hex_not
  have hk₁_not : ¬ ∀ i j : Fin 3, (2 : ℤ) ^ k₁ ∣ D i j := Nat.find_spec hex_not
  have hk₁_ge3 : 3 ≤ k₁ := by
    by_contra hlt3
    have hcases : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0] at hk₁_not
      exact hk₁_not fun _ _ => by simp
    · rw [h1] at hk₁_not
      exact hk₁_not fun i j => dvd_trans (by decide : (2 : ℤ) ^ 1 ∣ 4) (hD_div4 i j)
    · rw [h2] at hk₁_not
      exact hk₁_not fun i j => by simpa using hD_div4 i j
  let k := k₁ - 1
  have hk_ge2 : 2 ≤ k := by omega
  have hk_dvd : ∀ i j : Fin 3, (2 : ℤ) ^ k ∣ D i j := by
    have := Nat.find_min hex_not (show k < k₁ by omega)
    simpa using this
  have hk_not : ¬ ∀ i j : Fin 3, (2 : ℤ) ^ (k + 1) ∣ D i j := by
    have : k + 1 = k₁ := by omega
    rwa [this]
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => D i j / (2 : ℤ) ^ k
  have hDA : D = ((2 : ℤ) ^ k) • A := by
    ext i j
    change D i j = (2 : ℤ) ^ k * (D i j / (2 : ℤ) ^ k)
    exact (Int.mul_ediv_cancel' (hk_dvd i j)).symm
  have hA_not2 : ¬ ∀ i j : Fin 3, (2 : ℤ) ∣ A i j := by
    intro hall2
    apply hk_not
    intro i j
    obtain ⟨c, hc⟩ := hall2 i j
    refine ⟨c, ?_⟩
    have h1 : D i j = (2 : ℤ) ^ k * A i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDA i) j
    rw [h1, hc, pow_succ, mul_assoc]
  have h1Dq : (1 + D) ^ q = 1 := by
    rw [← hMD]
    exact hM_pow
  by_cases hq2 : q = 2
  · rw [hq2] at h1Dq
    have hexp := matrix_one_add_sq D
    rw [h1Dq] at hexp
    have hzero : (2 : ℤ) • D + D ^ 2 = 0 := by
      ext i j
      have := congrFun (congrFun hexp i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
      linarith
    apply hA_not2
    intro i j
    have hij := congrFun (congrFun hzero i) j
    rw [hDA, mat_smul_pow] at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    have hpow1 : (2 : ℤ) * (2 : ℤ) ^ k = (2 : ℤ) ^ (k + 1) := by rw [pow_succ']
    have hpow2 : ((2 : ℤ) ^ k) ^ 2 = (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hfac : (2 : ℤ) ^ (k + 1) * (A i j + (2 : ℤ) ^ (k - 1) * (A ^ 2) i j) = 0 := by
      calc (2 : ℤ) ^ (k + 1) * (A i j + (2 : ℤ) ^ (k - 1) * (A ^ 2) i j)
          = (2 : ℤ) ^ (k + 1) * A i j +
            ((2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1)) * (A ^ 2) i j := by ring
        _ = (2 : ℤ) * ((2 : ℤ) ^ k * A i j) + ((2 : ℤ) ^ k) ^ 2 * (A ^ 2) i j := by
            rw [← hpow2, ← hpow1]; ring
        _ = 0 := hij
    have hne0 : (2 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by decide)
    have hsum0 : A i j + (2 : ℤ) ^ (k - 1) * (A ^ 2) i j = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hne0
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := dvd_pow_self (2 : ℤ) (by omega)
    have hA_eq : A i j = -((2 : ℤ) ^ (k - 1) * (A ^ 2) i j) := by linarith
    rw [hA_eq]
    exact (dvd_mul_of_dvd_left h2dvd _).neg_right
  · have hexp := matrix_one_add_pow_split D hq_ge2
    rw [h1Dq] at hexp
    have hzero : (q : ℤ) • D +
        ∑ t ∈ Finset.range (q - 1), (q.choose (t + 2) : ℤ) • D ^ (t + 2) = 0 := by
      ext i j
      have := congrFun (congrFun hexp i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
      linarith
    apply hA_not2
    intro i j
    have hij := congrFun (congrFun hzero i) j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at hij
    have hterm : ∀ t : ℕ,
        (q.choose (t + 2) : ℤ) * (D ^ (t + 2)) i j =
        (2 : ℤ) ^ k * ((2 : ℤ) *
          ((q.choose (t + 2) : ℤ) * (2 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j)) := by
      intro t
      rw [hDA, mat_smul_pow]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hpow : ((2 : ℤ) ^ k) ^ (t + 2) =
          (2 : ℤ) ^ k * ((2 : ℤ) * (2 : ℤ) ^ (k * (t + 1) - 1)) := by
        rw [← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        have hpos : 1 ≤ k * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
        have h1 : k * (t + 1) - 1 + 1 = k * (t + 1) := Nat.sub_add_cancel hpos
        rw [h1]
        ring
      rw [hpow]
      ring
    simp_rw [hterm, ← Finset.mul_sum] at hij
    have hD_ij : D i j = (2 : ℤ) ^ k * A i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDA i) j
    rw [hD_ij] at hij
    have hfac : (2 : ℤ) ^ k * ((q : ℤ) * A i j +
        (2 : ℤ) * ∑ t ∈ Finset.range (q - 1),
          (q.choose (t + 2) : ℤ) * (2 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j) = 0 := by
      linarith
    have hne0 : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
    have hsum0 : (q : ℤ) * A i j +
        (2 : ℤ) * ∑ t ∈ Finset.range (q - 1),
          (q.choose (t + 2) : ℤ) * (2 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hne0
    have h2_qa : (2 : ℤ) ∣ (q : ℤ) * A i j := by
      refine ⟨-(∑ t ∈ Finset.range (q - 1),
        (q.choose (t + 2) : ℤ) * (2 : ℤ) ^ (k * (t + 1) - 1) * (A ^ (t + 2)) i j), ?_⟩
      linarith
    exact two_dvd_of_prime_ne_two hq_prime hq2 h2_qa

/-- `Γ(4)` is torsion-free (Minkowski 1887). -/
theorem gamma4_torsionFree : IsMulTorsionFree Gamma4 :=
  isMulTorsionFree_of_pow_eq_one gamma4_pow_eq_one

end SL3UP
