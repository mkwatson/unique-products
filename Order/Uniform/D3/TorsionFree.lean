/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.CubicRing
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Torsion-Freeness of `SL₁^k(𝒪_{D₃})` (Theorem 3)

We prove `Collision.D3.Proof.sl1D3GammaK_isMulTorsionFree`: for every prime `p`, cubic
parameters `c₀, c₁ ∈ ℤ_[p]`, automorphism `σ`, and congruence depth `k` in the uniform range
(`k ≥ 1` for odd `p`, `k ≥ 2` for `p = 2`), the principal congruence subgroup `SL₁^k(𝒪_{D₃})` is
torsion-free, by the binomial `p`-adic valuation argument in the free rank-27 `ℤ_[p]`-algebra
`M₃(CubicPadicInt p c₀ c₁)`.
-/

@[expose] public section

namespace Collision.D3.Proof

section GeneralTorsionFree

variable {p : ℕ} [Fact p.Prime]

/-- In a ring `A` which is a finite-rank free `ℤ_[p]`-algebra (`e : A ≃ₗ[ℤ_[p]] (ι → ℤ_[p])`),
any element `g : A` with `g ≡ 1 (mod p^k)` (in the uniform range) and `g ^ N = 1` for `N ≠ 0`
equals `1`. -/
theorem eq_one_of_pow_eq_one_of_congr {A ι : Type*} [Ring A] [Algebra ℤ_[p] A]
    (e : A ≃ₗ[ℤ_[p]] (ι → ℤ_[p]))
    {k : ℕ} (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k))
    {g : A} (hcong : ∀ i : ι, (p : ℤ_[p]) ^ k ∣ e (g - 1) i)
    {N : ℕ} (hN : N ≠ 0) (hgN : g ^ N = 1) :
    g = 1 := by
  classical
  have hprime : ∀ (q : ℕ), q.Prime → ∀ (x : A),
      (∀ i : ι, (p : ℤ_[p]) ^ k ∣ e (x - 1) i) → x ^ q = 1 → x = 1 := by
    intro q hq x hxcong hxq
    by_contra hx1
    have hsub_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hex_not : ∃ n : ℕ, ¬ ∀ i : ι, (p : ℤ_[p]) ^ n ∣ e (x - 1) i := by
      by_contra hall
      push Not at hall
      apply hsub_ne
      apply e.injective
      funext i
      rw [map_zero, Pi.zero_apply]
      exact padicInt_eq_zero_of_forall_pow_dvd fun n ↦ hall n i
    let M := Nat.find hex_not
    have hM_not : ¬ ∀ i : ι, (p : ℤ_[p]) ^ M ∣ e (x - 1) i := Nat.find_spec hex_not
    have hk_lt_M : k < M := by
      by_contra hle
      push Not at hle
      exact hM_not fun i ↦ dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) (hxcong i)
    let m := M - 1
    have hm_ge_k : k ≤ m := by omega
    have hm_succ : m + 1 = M := by omega
    have hm_dvd : ∀ i : ι, (p : ℤ_[p]) ^ m ∣ e (x - 1) i := by
      have hm_lt : m < M := by omega
      have := Nat.find_min hex_not hm_lt
      push Not at this
      exact this
    let y : A := e.symm fun i ↦ Classical.choose (hm_dvd i)
    have hy_eq : (p : ℤ_[p]) ^ m • y = x - 1 := by
      apply e.injective
      funext i
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, y, LinearEquiv.apply_symm_apply]
      exact (Classical.choose_spec (hm_dvd i)).symm
    have hy_not_dvd : ¬ ∀ i : ι, (p : ℤ_[p]) ∣ e y i := by
      intro hdvd
      apply hM_not
      intro i
      have h1 : e (x - 1) i = (p : ℤ_[p]) ^ m * e y i := by
        rw [← hy_eq, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [h1, ← hm_succ, pow_succ]
      exact mul_dvd_mul_left _ (hdvd i)
    have hx_eq : x = (p : ℤ_[p]) ^ m • y + 1 := by
      rw [hy_eq, sub_add_cancel]
    have hbinom :
        ∑ j ∈ Finset.range (q + 1),
          ((q.choose j : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ j) • y ^ j = 1 := by
      have h1 := (Commute.one_right ((p : ℤ_[p]) ^ m • y)).add_pow q
      rw [← hx_eq, hxq] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, smul_pow, Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast,
        mul_assoc, (Nat.cast_commute (q.choose j) _).eq]
    have hq2 : 2 ≤ q := hq.two_le
    have hsum_split :
        1 + ((q : ℤ_[p]) * (p : ℤ_[p]) ^ m) • y +
          ∑ j ∈ Finset.Ico 2 (q + 1),
            ((q.choose j : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ j) • y ^ j = 1 := by
      have h01 : Finset.range (q + 1) = {0, 1} ∪ Finset.Ico 2 (q + 1) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (q + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
        simp only [Finset.mem_Ico] at hj2
        omega
      rw [h01, Finset.sum_union hdisj, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] at hbinom
      simpa [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, add_assoc] using hbinom
    have hmain : ((q : ℤ_[p]) * (p : ℤ_[p]) ^ m) • y =
        - ∑ j ∈ Finset.Ico 2 (q + 1),
            ((q.choose j : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ j) • y ^ j := by
      have hsub := congrArg (· - 1) hsum_split
      simp only [sub_self] at hsub
      have hsub' : ((q : ℤ_[p]) * (p : ℤ_[p]) ^ m) • y +
          ∑ j ∈ Finset.Ico 2 (q + 1),
            ((q.choose j : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ j) • y ^ j = 0 := by
        simpa [add_assoc] using hsub
      exact eq_neg_of_add_eq_zero_left hsub'
    have hm1 : 1 ≤ m := by
      rcases hpk with ⟨_, hk1⟩ | ⟨_, hk2⟩ <;> omega
    by_cases hqp : q = p
    · have hterm : ∀ j ∈ Finset.Ico 2 (q + 1),
          (p : ℤ_[p]) ^ (m + 2) ∣ ((q.choose j : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ j) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [← pow_mul]
        by_cases hjq : j = q
        · rw [hjq]
          have hpm : m + 2 ≤ m * q := by
            rcases hpk with ⟨hp2, _⟩ | ⟨hp2, hk2⟩
            · have hp3 : 3 ≤ q := by have := hq.two_le; omega
              nlinarith
            · have hq2' : q = 2 := by omega
              nlinarith
          exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ_[p]) hpm) _
        · have hj_lt : j < q := by omega
          have hj_pos : j ≠ 0 := by omega
          have hdvd_choose : (p : ℤ_[p]) ∣ (q.choose j : ℤ_[p]) := by
            obtain ⟨c, hc⟩ := hq.dvd_choose_self hj_pos hj_lt
            have hc' : q.choose j = p * c := by simpa [hqp] using hc
            exact ⟨(c : ℤ_[p]), by exact_mod_cast hc'⟩
          have hmj : m + 1 ≤ m * j := by nlinarith
          have hpow : (p : ℤ_[p]) ^ (m + 1) ∣ (p : ℤ_[p]) ^ (m * j) := pow_dvd_pow _ hmj
          have hmul := mul_dvd_mul hdvd_choose hpow
          simpa [pow_succ', add_assoc] using hmul
      apply hy_not_dvd
      intro i
      have hi := congrArg (fun a : A ↦ e a i) hmain
      simp only [map_smul, map_neg, map_sum, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply,
        smul_eq_mul] at hi
      have hrhs_q : (p : ℤ_[p]) ^ (m + 2) ∣ ((q : ℤ_[p]) * (p : ℤ_[p]) ^ m * e y i) := by
        rw [hi]
        apply dvd_neg.mpr
        apply Finset.dvd_sum
        intro j hj
        exact dvd_mul_of_dvd_left (hterm j hj) _
      have hrhs_dvd : (p : ℤ_[p]) ^ (m + 2) ∣ ((p : ℤ_[p]) * (p : ℤ_[p]) ^ m * e y i) := by
        have hqp_cast : (q : ℤ_[p]) = (p : ℤ_[p]) := congrArg Nat.cast hqp
        rwa [hqp_cast] at hrhs_q
      have hp_pow_ne : (p : ℤ_[p]) ^ (m + 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [show (p : ℤ_[p]) ^ (m + 2) = (p : ℤ_[p]) ^ (m + 1) * (p : ℤ_[p]) by rw [pow_succ],
        show (p : ℤ_[p]) * (p : ℤ_[p]) ^ m * e y i = (p : ℤ_[p]) ^ (m + 1) * e y i by
          rw [pow_succ', mul_assoc]] at hrhs_dvd
      exact (mul_dvd_mul_iff_left hp_pow_ne).mp hrhs_dvd
    · have hterm : ∀ j ∈ Finset.Ico 2 (q + 1),
          (p : ℤ_[p]) ^ (m + 1) ∣ ((q.choose j : ℤ_[p]) * ((p : ℤ_[p]) ^ m) ^ j) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [← pow_mul]
        have hmj : m + 1 ≤ m * j := by nlinarith
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ_[p]) hmj) _
      have hq_unit : IsUnit (q : ℤ_[p]) := by
        rw [padicInt_isUnit_iff_toZMod_ne_zero]
        have hcast : PadicInt.toZMod (p := p) (q : ℤ_[p]) = (q : ZMod p) := map_natCast _ q
        rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hp : p.Prime := Fact.out
        exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm
      apply hy_not_dvd
      intro i
      have hi := congrArg (fun a : A ↦ e a i) hmain
      simp only [map_smul, map_neg, map_sum, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply,
        smul_eq_mul] at hi
      have hrhs_dvd : (p : ℤ_[p]) ^ (m + 1) ∣ ((q : ℤ_[p]) * (p : ℤ_[p]) ^ m * e y i) := by
        rw [hi]
        apply dvd_neg.mpr
        apply Finset.dvd_sum
        intro j hj
        exact dvd_mul_of_dvd_left (hterm j hj) _
      have hp_pow_ne : (p : ℤ_[p]) ^ m ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [pow_succ, show (q : ℤ_[p]) * (p : ℤ_[p]) ^ m * e y i =
          (p : ℤ_[p]) ^ m * ((q : ℤ_[p]) * e y i) by ring] at hrhs_dvd
      have hqy : (p : ℤ_[p]) ∣ (q : ℤ_[p]) * e y i :=
        (mul_dvd_mul_iff_left hp_pow_ne).mp hrhs_dvd
      exact hq_unit.dvd_mul_left.mp hqy
  have hcong_pow : ∀ (x : A) (r : ℕ),
      (∀ i : ι, (p : ℤ_[p]) ^ k ∣ e (x - 1) i) →
      (∀ i : ι, (p : ℤ_[p]) ^ k ∣ e (x ^ r - 1) i) := by
    intro x r hx
    induction r with
    | zero => simp
    | succ r ih =>
      intro i
      have hdecomp : x ^ (r + 1) - 1 = (x - 1) * x ^ r + (x ^ r - 1) := by
        rw [pow_succ', sub_mul, one_mul, sub_add_sub_cancel]
      rw [hdecomp, map_add, Pi.add_apply]
      refine dvd_add ?_ (ih i)
      let z : A := e.symm fun j ↦ Classical.choose (hx j)
      have hz : (p : ℤ_[p]) ^ k • z = x - 1 := by
        apply e.injective; funext j
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, z, LinearEquiv.apply_symm_apply]
        exact (Classical.choose_spec (hx j)).symm
      rw [← hz, smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
  revert g
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro g hcong hgN
    by_cases hN1 : N = 1
    · subst hN1; simpa using hgN
    · have hN_gt : 1 < N := by omega
      let q := N.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨d, hd⟩ := Nat.minFac_dvd N
      have hd_lt : d < N := by
        have hq2 : 2 ≤ q := hq.two_le
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hpos
          · simp at hd; omega
          · exact hpos
        nlinarith
      have hd_ne : d ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hd; omega
      have hgd_q : (g ^ d) ^ q = 1 := by rw [← pow_mul, mul_comm, ← hd, hgN]
      have hgd1 : g ^ d = 1 := hprime q hq (g ^ d) (hcong_pow g d hcong) hgd_q
      exact ih d hd_lt hd_ne hcong hgd1

/-- A group is `IsMulTorsionFree` if every element `g` with `g ^ N = 1` (`N ≠ 0`) equals `1`. -/
theorem isMulTorsionFree_of_pow_eq_one {G : Type*} [Group G]
    (h : ∀ (g : G) {N : ℕ}, N ≠ 0 → g ^ N = 1 → g = 1) :
    IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    have hg : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (h (a * b⁻¹) hn hg)

end GeneralTorsionFree

/-- **Theorem 3 (Torsion-freeness of `SL₁^k(𝒪_{D₃})`).** -/
theorem sl1D3GammaK_isMulTorsionFree (p : ℕ) [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁) (k : ℕ)
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    IsMulTorsionFree (SL1D3GammaK p c₀ c₁ σ k) := by
  apply isMulTorsionFree_of_pow_eq_one
  intro g N hN hgN
  let e := mat3CubicLinearEquiv ℤ_[p] c₀ c₁
  have hcong : ∀ ijk : Fin 3 × Fin 3 × Fin 3, (p : ℤ_[p]) ^ k ∣ e (g.1.1 - 1) ijk := by
    intro ⟨i, j, t⟩
    have hmem : Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) g.1 = 1 := g.2.2
    have hij := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) _ ↦ M.1 i j) hmem
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
      RingHom.mapMatrix_apply, Matrix.map_apply] at hij
    have hsub : CubicDvd k (g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) _) i j) := by
      rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, hij]
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    change (p : ℤ_[p]) ^ k ∣
      cubicRingLinearEquiv ℤ_[p] c₀ c₁ (g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) _) i j) t
    fin_cases t
    · exact hsub.1
    · exact hsub.2.1
    · exact hsub.2.2
  have hgN_mat : (g.1.1 : Matrix (Fin 3) (Fin 3) (CubicPadicInt p c₀ c₁)) ^ N = 1 := by
    have h1 := congrArg (fun x : SL1D3GammaK p c₀ c₁ σ k ↦ x.1.1) hgN
    have hpow : ∀ r : ℕ,
        ((g ^ r : SL1D3GammaK p c₀ c₁ σ k).1.1 :
          Matrix (Fin 3) (Fin 3) (CubicPadicInt p c₀ c₁)) = g.1.1 ^ r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, pow_succ, ← ih]; rfl
    rw [hpow] at h1
    exact h1
  have hmat1 : g.1.1 = 1 := eq_one_of_pow_eq_one_of_congr e hpk hcong hN hgN_mat
  exact Subtype.ext (Subtype.ext hmat1)

end Collision.D3.Proof
end
