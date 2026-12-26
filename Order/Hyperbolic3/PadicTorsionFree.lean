module

public import Order.Hyperbolic3.Statement

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Torsion-freeness and index-5 structure of the 5-adic saturable groups

This module proves:
* `sl2PadicIwahori_five_isMulTorsionFree` (Theorem 3b): the Sylow pro-`5` Iwahori subgroup
  `SL2PadicIwahori 5` is torsion-free.
* `sl1QuatPadicGamma1_five_isMulTorsionFree` (Theorem 4b): the non-split saturable pro-`5` group
  `SL1QuatPadicGamma1Five = SL₁¹(𝒪_{D₅})` is torsion-free.
* `sl2PadicGamma1_five_normal_index_in_iwahori` (Theorem 3c): `SL2PadicGamma1 5` sits inside
  `SL2PadicIwahori 5` as a normal subgroup of index `5`.

## Proof architecture

Both torsion-freeness proofs follow from a single unified filtration theorem
`isMulTorsionFree_of_twoStepFiltration`: in any ring `R` equipped with a separated, multiplicative
2-step filtration `F : ℕ → AddSubgroup R` satisfying `5 * x ∈ F (n + 2) ↔ x ∈ F n` and reflecting
multiplication by primes `ℓ ≠ 5`, no nontrivial element `u` with `u - 1 ∈ F 1` has finite order.
For `SL2PadicIwahori 5` we take the Iwahori radical filtration on `M₂(ℤ₅)`; for
`SL1QuatPadicGamma1Five` we take the `j`-adic filtration on `𝒪_{D₅}`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Matrix Subgroup

/-! ### Unified 2-step filtration torsion-freeness criterion -/

section TwoStepFiltration

/-- In a ring `R` with a separated multiplicative filtration `F : ℕ → AddSubgroup R` such that
`5 * x ∈ F (n + 2) ↔ x ∈ F n` and primes `ℓ ≠ 5` reflect membership in `F n`, any group `G`
admitting an injective monoid homomorphism `φ : G →* R` with `φ g - 1 ∈ F 1` for all `g ∈ G` is
torsion-free. -/
theorem isMulTorsionFree_of_twoStepFiltration {G R : Type*} [Group G] [Ring R]
    (F : ℕ → AddSubgroup R)
    (hanti : ∀ n, F (n + 1) ≤ F n)
    (hmul : ∀ m n x y, x ∈ F m → y ∈ F n → x * y ∈ F (m + n))
    (h5 : ∀ n x, (5 : R) * x ∈ F (n + 2) ↔ x ∈ F n)
    (hsep : ∀ x, (∀ n, x ∈ F n) → x = 0)
    (hcop : ∀ n (ℓ : ℕ), ℓ.Prime → ℓ ≠ 5 → ∀ x, (ℓ : R) * x ∈ F n → x ∈ F n)
    (φ : G →* R) (hφ : Function.Injective φ) (hmem1 : ∀ g : G, φ g - 1 ∈ F 1) :
    IsMulTorsionFree G := by
  have hanti_le : ∀ {m n : ℕ}, m ≤ n → F n ≤ F m := by
    intro m n hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans (hanti k) ih
  have hpow_mem : ∀ {m k : ℕ} {x : R}, x ∈ F m → 1 ≤ k → x ^ k ∈ F (k * m) := by
    intro m k x hx hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hx
      · have h1 : x ^ k ∈ F (k * m) := ih hkpos
        have h2 : x ^ k * x ∈ F (k * m + m) := hmul (k * m) m (x ^ k) x h1 hx
        simpa [pow_succ, Nat.succ_mul] using h2
  have hnat_mul : ∀ {n : ℕ} (c : ℕ) {x : R}, x ∈ F n → (c : R) * x ∈ F n := by
    intro n c x hx
    have hsmul : c • x ∈ F n := nsmul_mem hx c
    simpa [nsmul_eq_mul] using hsmul
  have hprime_free : ∀ (g : G) (ℓ : ℕ), ℓ.Prime → g ^ ℓ = 1 → g = 1 := by
    intro g ℓ hℓ hgℓ
    by_contra hg1
    set x : R := φ g - 1
    have hx0 : x ≠ 0 := by
      intro h0
      apply hg1
      apply hφ
      rw [map_one]
      exact sub_eq_zero.mp h0
    have hx1 : x ∈ F 1 := hmem1 g
    have hex : ∃ n, x ∉ F n := by
      by_contra hall
      push Not at hall
      exact hx0 (hsep x hall)
    classical
    let k := Nat.find hex
    have hk_not : x ∉ F k := Nat.find_spec hex
    have hk_gt1 : 1 < k := by
      by_contra hle
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · rw [hk0] at hk_not; exact hk_not (hanti_le (Nat.zero_le 1) hx1)
      · rw [hk1] at hk_not; exact hk_not hx1
    set m : ℕ := k - 1
    have hm_pos : 1 ≤ m := by omega
    have hm_mem : x ∈ F m := by
      by_contra hm_not
      exact Nat.find_min hex (show m < k by omega) hm_not
    have hm_not : x ∉ F (m + 1) := by
      have : m + 1 = k := by omega
      rw [this]
      exact hk_not
    have hpow1 : (1 + x) ^ ℓ = 1 := by
      have h1x : 1 + x = φ g := by dsimp [x]; abel
      rw [h1x, ← map_pow, hgℓ, map_one]
    by_cases hℓ5 : ℓ = 5
    · subst hℓ5
      have hexp :
          (5 : R) * x + (5 : R) * (2 * x ^ 2 + 2 * x ^ 3 + x ^ 4) + x ^ 5 = 0 := by
        have h5pow : (1 + x) ^ 5 =
            1 + (5 : R) * x + (5 : R) * (2 * x ^ 2 + 2 * x ^ 3 + x ^ 4) + x ^ 5 := by
          simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_one]
          have h2 : (2 : R) = 1 + 1 := by norm_num
          have h5c : (5 : R) = 1 + 1 + 1 + 1 + 1 := by norm_num
          simp only [h5c, h2, add_mul, mul_add, one_mul]
          abel
        rw [h5pow] at hpow1
        have := congrArg (fun t => t - 1) hpow1
        simp only [sub_self] at this
        rw [← this]
        abel
      have hx2 : x ^ 2 ∈ F (m + 1) :=
        hanti_le (by omega : m + 1 ≤ 2 * m) (hpow_mem hm_mem (by omega))
      have hx3 : x ^ 3 ∈ F (m + 1) :=
        hanti_le (by omega : m + 1 ≤ 3 * m) (hpow_mem hm_mem (by omega))
      have hx4 : x ^ 4 ∈ F (m + 1) :=
        hanti_le (by omega : m + 1 ≤ 4 * m) (hpow_mem hm_mem (by omega))
      have hmid : (5 : R) * (2 * x ^ 2 + 2 * x ^ 3 + x ^ 4) ∈ F (m + 3) := by
        rw [h5 (m + 1)]
        exact add_mem (add_mem (hnat_mul 2 hx2) (hnat_mul 2 hx3)) hx4
      have hx5 : x ^ 5 ∈ F (m + 3) :=
        hanti_le (by omega : m + 3 ≤ 5 * m) (hpow_mem hm_mem (by omega))
      have h5x : (5 : R) * x ∈ F (m + 3) := by
        have hneg : (5 : R) * x = -((5 : R) * (2 * x ^ 2 + 2 * x ^ 3 + x ^ 4) + x ^ 5) := by
          rw [← sub_eq_zero, sub_neg_eq_add, ← add_assoc]
          exact hexp
        rw [hneg]
        exact neg_mem (add_mem hmid hx5)
      exact hm_not ((h5 (m + 1) x).mp h5x)
    · have hcomm : Commute x (1 : R) := Commute.one_right x
      have hbin : (x + 1) ^ ℓ = ∑ i ∈ Finset.range (ℓ + 1), x ^ i * (1 : R) ^ (ℓ - i) *
          (ℓ.choose i : R) := hcomm.add_pow ℓ
      rw [add_comm x 1, hpow1] at hbin
      have hsplit :
          (∑ i ∈ Finset.range (ℓ + 1), x ^ i * (1 : R) ^ (ℓ - i) * (ℓ.choose i : R)) =
            1 + (ℓ : R) * x +
              ∑ i ∈ Finset.Ico 2 (ℓ + 1), x ^ i * (ℓ.choose i : R) := by
        have h2le : 2 ≤ ℓ + 1 := by have := hℓ.two_le; omega
        have hr0 : Finset.range (ℓ + 1) = insert 0 (insert 1 (Finset.Ico 2 (ℓ + 1))) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hr0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hterm0 : x ^ 0 * (1 : R) ^ (ℓ - 0) * (ℓ.choose 0 : R) = 1 := by simp
        have hterm1 : x ^ 1 * (1 : R) ^ (ℓ - 1) * (ℓ.choose 1 : R) = (ℓ : R) * x := by
          simp [Nat.cast_comm]
        rw [hterm0, hterm1, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hsplit] at hbin
      have htail_mem : ∑ i ∈ Finset.Ico 2 (ℓ + 1), x ^ i * (ℓ.choose i : R) ∈ F (m + 1) := by
        refine sum_mem fun i hi => ?_
        have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
        have hxi : x ^ i ∈ F (m + 1) :=
          hanti_le (by nlinarith : m + 1 ≤ i * m) (hpow_mem hm_mem (by omega))
        have hcomm_c : x ^ i * (ℓ.choose i : R) = (ℓ.choose i : R) * x ^ i :=
          (Nat.cast_commute (ℓ.choose i) (x ^ i)).symm
        rw [hcomm_c]
        exact hnat_mul (ℓ.choose i) hxi
      have hℓx_mem : (ℓ : R) * x ∈ F (m + 1) := by
        have hneg : (ℓ : R) * x = -(∑ i ∈ Finset.Ico 2 (ℓ + 1), x ^ i * (ℓ.choose i : R)) := by
          have h0 : (ℓ : R) * x + ∑ i ∈ Finset.Ico 2 (ℓ + 1), x ^ i * (ℓ.choose i : R) = 0 := by
            have := congrArg (fun t => t - 1) hbin.symm
            simp only [sub_self] at this
            rw [← this]
            abel
          rw [← sub_eq_zero, sub_neg_eq_add]
          exact h0
        rw [hneg]
        exact neg_mem htail_mem
      exact hm_not (hcop (m + 1) ℓ hℓ hℓ5 x hℓx_mem)
  have hno : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1 := by
    intro g n hn hgn
    by_contra hg1
    have hfin : IsOfFinOrder g :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hgn⟩
    set d := orderOf g
    have hd_pos : 0 < d := hfin.orderOf_pos
    have hd_gt : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Nat.ne_of_gt hd_pos, fun h1 => hg1 (orderOf_eq_one_iff.mp h1)⟩
    set ℓ := d.minFac
    have hℓ_prime : ℓ.Prime := Nat.minFac_prime (Nat.ne_of_gt hd_gt)
    have hℓ_dvd : ℓ ∣ d := Nat.minFac_dvd d
    set y := g ^ (d / ℓ)
    have hy_pow : y ^ ℓ = 1 := by
      dsimp [y]
      rw [← pow_mul, Nat.div_mul_cancel hℓ_dvd, pow_orderOf_eq_one]
    have hy_eq : y = 1 := hprime_free y ℓ hℓ_prime hy_pow
    have hdvd_div : d ∣ d / ℓ := orderOf_dvd_of_pow_eq_one hy_eq
    have hdiv_pos : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd hd_pos hℓ_dvd) hℓ_prime.pos
    have hle : d ≤ d / ℓ := Nat.le_of_dvd hdiv_pos hdvd_div
    have hlt : d / ℓ < d := Nat.div_lt_self hd_pos hℓ_prime.one_lt
    omega
  refine ⟨fun n hn a b hcomm hab => ?_⟩
  have hpow : (a * b⁻¹) ^ n = 1 := by
    rw [(hcomm.inv_right).mul_pow, inv_pow, hab, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hno (a * b⁻¹) n hn hpow)

end TwoStepFiltration

/-! ### Divisibility helpers in `ℤ_[5]` -/

section Padic5Helpers

variable [Fact (Nat.Prime 5)]

private lemma padic5_dvd_of_toZMod_eq_zero {x : ℤ_[5]} (h : PadicInt.toZMod x = 0) :
    (5 : ℤ_[5]) ∣ x := by
  have hmem : x ∈ IsLocalRing.maximalIdeal ℤ_[5] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact h
  have hlt : ‖x‖ < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
    exact lt_of_le_of_ne (PadicInt.norm_le_one x) hmem
  simpa using (PadicInt.norm_lt_one_iff_dvd x).mp hlt

private lemma padic5_five_ne_zero : (5 : ℤ_[5]) ≠ 0 := by
  have h : ((5 : ℕ) : ℤ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  exact h

private lemma padic5_pow_dvd_mul_five_iff (k : ℕ) (x : ℤ_[5]) :
    (5 : ℤ_[5]) ^ (k + 1) ∣ (5 : ℤ_[5]) * x ↔ (5 : ℤ_[5]) ^ k ∣ x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hy' : (5 : ℤ_[5]) * x = (5 : ℤ_[5]) * ((5 : ℤ_[5]) ^ k * y) := by
      rw [hy, pow_succ', mul_assoc]
    exact mul_left_cancel₀ padic5_five_ne_zero hy'
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [pow_succ', mul_assoc]⟩

private lemma padic5_eq_zero_of_forall_pow_dvd {x : ℤ_[5]}
    (h : ∀ k : ℕ, (5 : ℤ_[5]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    have := PadicInt.norm_p (p := 5)
    simpa using this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (show ((5 : ℝ)⁻¹) < 1 by norm_num)
  obtain ⟨y, hy⟩ := h k
  have hle : ‖x‖ ≤ ((5 : ℝ)⁻¹) ^ k := by
    rw [hy, norm_mul, norm_pow, hnorm5]
    calc
      ((5 : ℝ)⁻¹) ^ k * ‖y‖ ≤ ((5 : ℝ)⁻¹) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one y) (by positivity)
      _ = ((5 : ℝ)⁻¹) ^ k := mul_one _
  linarith

private lemma padic5_isUnit_of_prime_ne_five {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : ℓ ≠ 5) :
    IsUnit (ℓ : ℤ_[5]) := by
  have htoZ : PadicInt.toZMod (ℓ : ℤ_[5]) ≠ 0 := by
    rw [map_natCast]
    intro h0
    have hdvd : 5 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ 5).mp h0
    exact hℓ5 ((hℓ.eq_one_or_self_of_dvd 5 hdvd).resolve_left (by decide)).symm
  by_contra hnu
  have hmem : (ℓ : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hnu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
  exact htoZ hmem

private lemma padic5_pow_dvd_of_prime_mul {k ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : ℓ ≠ 5)
    {x : ℤ_[5]} (h : (5 : ℤ_[5]) ^ k ∣ (ℓ : ℤ_[5]) * x) : (5 : ℤ_[5]) ^ k ∣ x := by
  obtain ⟨u, hu⟩ := padic5_isUnit_of_prime_ne_five hℓ hℓ5
  obtain ⟨y, hy⟩ := h
  refine ⟨(u⁻¹ : ℤ_[5]ˣ).val * y, ?_⟩
  have h1 : (u⁻¹ : ℤ_[5]ˣ).val * ((ℓ : ℤ_[5]) * x) = x := by
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [← h1, hy]
  ring

/-! ### Theorem 3b: `SL2PadicIwahori 5` is torsion-free -/

/-- The 2-step Iwahori radical filtration on `M₂(ℤ₅)`:
* `iwahoriFilt (2 * k)` requires `5^k ∣ a, b, d` and `5^(k+1) ∣ c`;
* `iwahoriFilt (2 * k + 1)` requires `5^(k+1) ∣ a, c, d` and `5^k ∣ b`. -/
private def iwahoriFilt (n : ℕ) : AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ_[5]) where
  carrier := { M |
    (5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ M 0 0 ∧
    (5 : ℤ_[5]) ^ (n / 2) ∣ M 0 1 ∧
    (5 : ℤ_[5]) ^ (n / 2 + 1) ∣ M 1 0 ∧
    (5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ M 1 1 }
  zero_mem' := ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩
  add_mem' := by
    intro A B hA hB
    exact ⟨dvd_add hA.1 hB.1, dvd_add hA.2.1 hB.2.1,
      dvd_add hA.2.2.1 hB.2.2.1, dvd_add hA.2.2.2 hB.2.2.2⟩
  neg_mem' := by
    intro A hA
    exact ⟨dvd_neg.mpr hA.1, dvd_neg.mpr hA.2.1,
      dvd_neg.mpr hA.2.2.1, dvd_neg.mpr hA.2.2.2⟩

/-- **Theorem 3b (Torsion-freeness of `SL2PadicIwahori 5`).** -/
theorem sl2PadicIwahori_five_isMulTorsionFree :
    IsMulTorsionFree (SL2PadicIwahori 5) := by
  let φ : SL2PadicIwahori 5 →* Matrix (Fin 2) (Fin 2) ℤ_[5] :=
    { toFun := fun M => M.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b hab => Subtype.ext (Subtype.ext hab)
  refine isMulTorsionFree_of_twoStepFiltration iwahoriFilt ?_ ?_ ?_ ?_ ?_ φ hφ ?_
  · intro n M hM
    refine ⟨dvd_trans (pow_dvd_pow _ (by omega)) hM.1,
      dvd_trans (pow_dvd_pow _ (by omega)) hM.2.1,
      dvd_trans (pow_dvd_pow _ (by omega)) hM.2.2.1,
      dvd_trans (pow_dvd_pow _ (by omega)) hM.2.2.2⟩
  · intro m n A B hA hB
    rcases hA with ⟨hA00, hA01, hA10, hA11⟩
    rcases hB with ⟨hB00, hB01, hB10, hB11⟩
    have hm1 : (m + n + 1) / 2 ≤ (m + 1) / 2 + (n + 1) / 2 := by omega
    have hm2 : (m + n + 1) / 2 ≤ m / 2 + (n / 2 + 1) := by omega
    have hm3 : (m + n) / 2 ≤ (m + 1) / 2 + n / 2 := by omega
    have hm4 : (m + n) / 2 ≤ m / 2 + (n + 1) / 2 := by omega
    have hm5 : (m + n) / 2 + 1 ≤ (m / 2 + 1) + (n + 1) / 2 := by omega
    have hm6 : (m + n) / 2 + 1 ≤ (m + 1) / 2 + (n / 2 + 1) := by omega
    have hm7 : (m + n + 1) / 2 ≤ (m / 2 + 1) + n / 2 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_trans (pow_dvd_pow _ hm1) (by rw [pow_add]; exact mul_dvd_mul hA00 hB00))
        (dvd_trans (pow_dvd_pow _ hm2) (by rw [pow_add]; exact mul_dvd_mul hA01 hB10))
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_trans (pow_dvd_pow _ hm3) (by rw [pow_add]; exact mul_dvd_mul hA00 hB01))
        (dvd_trans (pow_dvd_pow _ hm4) (by rw [pow_add]; exact mul_dvd_mul hA01 hB11))
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_trans (pow_dvd_pow _ hm5) (by rw [pow_add]; exact mul_dvd_mul hA10 hB00))
        (dvd_trans (pow_dvd_pow _ hm6) (by rw [pow_add]; exact mul_dvd_mul hA11 hB10))
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_trans (pow_dvd_pow _ hm7) (by rw [pow_add]; exact mul_dvd_mul hA10 hB01))
        (dvd_trans (pow_dvd_pow _ hm1) (by rw [pow_add]; exact mul_dvd_mul hA11 hB11))
  · intro n M
    have hdiv1 : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    have hdiv2 : (n + 2) / 2 = n / 2 + 1 := by omega
    have h5M : ∀ i j, ((5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M) i j = (5 : ℤ_[5]) * M i j := by
      intro i j
      have h5 : (5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M = (5 : ℤ_[5]) • M := by
        have h : (5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M = 5 • M := by simp
        rw [h, ← Nat.cast_smul_eq_nsmul ℤ_[5] 5 M]
        simp
      rw [h5, Matrix.smul_apply, smul_eq_mul]
    change ((5 : ℤ_[5]) ^ ((n + 2 + 1) / 2) ∣ ((5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M) 0 0 ∧
      (5 : ℤ_[5]) ^ ((n + 2) / 2) ∣ ((5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M) 0 1 ∧
      (5 : ℤ_[5]) ^ ((n + 2) / 2 + 1) ∣ ((5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M) 1 0 ∧
      (5 : ℤ_[5]) ^ ((n + 2 + 1) / 2) ∣ ((5 : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M) 1 1) ↔
      ((5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ M 0 0 ∧ (5 : ℤ_[5]) ^ (n / 2) ∣ M 0 1 ∧
        (5 : ℤ_[5]) ^ (n / 2 + 1) ∣ M 1 0 ∧ (5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ M 1 1)
    simp only [h5M, hdiv1, hdiv2, padic5_pow_dvd_mul_five_iff]
  · intro M hM
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k + 1) / 2 = k by omega] using (hM (2 * k)).1
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k) / 2 = k by omega] using (hM (2 * k)).2.1
    · exact padic5_eq_zero_of_forall_pow_dvd fun k =>
        dvd_trans (pow_dvd_pow _ (by omega : k ≤ (2 * k) / 2 + 1)) (hM (2 * k)).2.2.1
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k + 1) / 2 = k by omega] using (hM (2 * k)).2.2.2
  · intro n ℓ hℓ hℓ5 M hM
    have hℓM : ∀ i j, ((ℓ : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M) i j = (ℓ : ℤ_[5]) * M i j := by
      intro i j
      have h : (ℓ : Matrix (Fin 2) (Fin 2) ℤ_[5]) * M = (ℓ : ℤ_[5]) • M := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[5] ℓ M]
      rw [h, Matrix.smul_apply, smul_eq_mul]
    rcases hM with ⟨h00, h01, h10, h11⟩
    rw [hℓM] at h00 h01 h10 h11
    exact ⟨padic5_pow_dvd_of_prime_mul hℓ hℓ5 h00,
      padic5_pow_dvd_of_prime_mul hℓ hℓ5 h01,
      padic5_pow_dvd_of_prime_mul hℓ hℓ5 h10,
      padic5_pow_dvd_of_prime_mul hℓ hℓ5 h11⟩
  · intro M
    rcases M.2 with ⟨h00, h10, h11⟩
    change PadicInt.toZMod (M.1.1 0 0) = 1 at h00
    change PadicInt.toZMod (M.1.1 1 0) = 0 at h10
    change PadicInt.toZMod (M.1.1 1 1) = 1 at h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using padic5_dvd_of_toZMod_eq_zero (by simp [φ, h00])
    · simp
    · simpa using padic5_dvd_of_toZMod_eq_zero (by simp [φ, h10])
    · simpa using padic5_dvd_of_toZMod_eq_zero (by simp [φ, h11])

/-! ### Theorem 4b: `SL1QuatPadicGamma1Five` is torsion-free -/

/-- The 2-step `j`-adic filtration on `𝒪_{D₅} = QuaternionAlgebra ℤ_[5] 2 0 5`:
* `quat5Filt (2 * k)` requires `5^k ∣ re, imI, imJ, imK`;
* `quat5Filt (2 * k + 1)` requires `5^(k+1) ∣ re, imI` and `5^k ∣ imJ, imK`. -/
private def quat5Filt (n : ℕ) : AddSubgroup QuatOrder5 where
  carrier := { q |
    (5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ q.re ∧
    (5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ q.imI ∧
    (5 : ℤ_[5]) ^ (n / 2) ∣ q.imJ ∧
    (5 : ℤ_[5]) ^ (n / 2) ∣ q.imK }
  zero_mem' := ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨dvd_add hp.1 hq.1, dvd_add hp.2.1 hq.2.1,
      dvd_add hp.2.2.1 hq.2.2.1, dvd_add hp.2.2.2 hq.2.2.2⟩
  neg_mem' := by
    intro p hp
    exact ⟨dvd_neg.mpr hp.1, dvd_neg.mpr hp.2.1,
      dvd_neg.mpr hp.2.2.1, dvd_neg.mpr hp.2.2.2⟩

/-- **Theorem 4b (Torsion-freeness of `SL1QuatPadicGamma1Five`).** -/
theorem sl1QuatPadicGamma1_five_isMulTorsionFree :
    IsMulTorsionFree SL1QuatPadicGamma1Five := by
  let φ : SL1QuatPadicGamma1Five →* QuatOrder5 :=
    { toFun := fun q => q.1.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b hab => Subtype.ext (Units.ext hab)
  refine isMulTorsionFree_of_twoStepFiltration quat5Filt ?_ ?_ ?_ ?_ ?_ φ hφ ?_
  · intro n q hq
    refine ⟨dvd_trans (pow_dvd_pow _ (by omega)) hq.1,
      dvd_trans (pow_dvd_pow _ (by omega)) hq.2.1,
      dvd_trans (pow_dvd_pow _ (by omega)) hq.2.2.1,
      dvd_trans (pow_dvd_pow _ (by omega)) hq.2.2.2⟩
  · intro m n p q hp hq
    rcases hp with ⟨hp0, hp1, hp2, hp3⟩
    rcases hq with ⟨hq0, hq1, hq2, hq3⟩
    have hm1 : (m + n + 1) / 2 ≤ (m + 1) / 2 + (n + 1) / 2 := by omega
    have hm2 : (m + n + 1) / 2 ≤ m / 2 + n / 2 + 1 := by omega
    have hm3 : (m + n) / 2 ≤ (m + 1) / 2 + n / 2 := by omega
    have hm4 : (m + n) / 2 ≤ m / 2 + (n + 1) / 2 := by omega
    have hdvd5 : ∀ {a b : ℤ_[5]},
        (5 : ℤ_[5]) ^ (m / 2) ∣ a → (5 : ℤ_[5]) ^ (n / 2) ∣ b →
        (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ (5 : ℤ_[5]) * a * b := by
      intro a b ha hb
      refine dvd_trans (pow_dvd_pow _ hm2) ?_
      have hmul := mul_dvd_mul ha hb
      rw [← pow_add] at hmul
      obtain ⟨t, ht⟩ := hmul
      exact ⟨t, by rw [mul_assoc, ht, pow_succ]; ring⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣
        (p.re * q.re + 2 * p.imI * q.imI + 5 * p.imJ * q.imJ +
          0 * 5 * p.imJ * q.imK - 2 * 5 * p.imK * q.imK)
      have h1 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ p.re * q.re :=
        dvd_trans (pow_dvd_pow _ hm1) (by rw [pow_add]; exact mul_dvd_mul hp0 hq0)
      have h2 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ 2 * p.imI * q.imI := by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow _ hm1) (by rw [pow_add]; exact mul_dvd_mul hp1 hq1)) 2
      have h3 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ 5 * p.imJ * q.imJ := hdvd5 hp2 hq2
      have h4 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ 2 * 5 * p.imK * q.imK := by
        have : (2 : ℤ_[5]) * 5 * p.imK * q.imK = 2 * (5 * p.imK * q.imK) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right (hdvd5 hp3 hq3) 2
      simp only [zero_mul, add_zero]
      exact dvd_sub (dvd_add (dvd_add h1 h2) h3) h4
    · change (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣
        (p.re * q.imI + p.imI * q.re + 0 * p.imI * q.imI -
          5 * p.imJ * q.imK + 5 * p.imK * q.imJ)
      have h1 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ p.re * q.imI :=
        dvd_trans (pow_dvd_pow _ hm1) (by rw [pow_add]; exact mul_dvd_mul hp0 hq1)
      have h2 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ p.imI * q.re :=
        dvd_trans (pow_dvd_pow _ hm1) (by rw [pow_add]; exact mul_dvd_mul hp1 hq0)
      have h3 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ 5 * p.imJ * q.imK := hdvd5 hp2 hq3
      have h4 : (5 : ℤ_[5]) ^ ((m + n + 1) / 2) ∣ 5 * p.imK * q.imJ := hdvd5 hp3 hq2
      simp only [zero_mul, add_zero]
      exact dvd_add (dvd_sub (dvd_add h1 h2) h3) h4
    · change (5 : ℤ_[5]) ^ ((m + n) / 2) ∣
        (p.re * q.imJ + 2 * p.imI * q.imK + p.imJ * q.re +
          0 * p.imJ * q.imI - 2 * p.imK * q.imI)
      have h1 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ p.re * q.imJ :=
        dvd_trans (pow_dvd_pow _ hm3) (by rw [pow_add]; exact mul_dvd_mul hp0 hq2)
      have h2 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ 2 * p.imI * q.imK := by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow _ hm3) (by rw [pow_add]; exact mul_dvd_mul hp1 hq3)) 2
      have h3 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ p.imJ * q.re :=
        dvd_trans (pow_dvd_pow _ hm4) (by rw [pow_add]; exact mul_dvd_mul hp2 hq0)
      have h4 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ 2 * p.imK * q.imI := by
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow _ hm4) (by rw [pow_add]; exact mul_dvd_mul hp3 hq1)) 2
      simp only [zero_mul, add_zero]
      exact dvd_sub (dvd_add (dvd_add h1 h2) h3) h4
    · rw [QuaternionAlgebra.imK_mul]
      simp only [zero_mul, add_zero]
      have h1 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ p.re * q.imK :=
        dvd_trans (pow_dvd_pow _ hm3) (by rw [pow_add]; exact mul_dvd_mul hp0 hq3)
      have h2 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ p.imI * q.imJ :=
        dvd_trans (pow_dvd_pow _ hm3) (by rw [pow_add]; exact mul_dvd_mul hp1 hq2)
      have h3 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ p.imJ * q.imI :=
        dvd_trans (pow_dvd_pow _ hm4) (by rw [pow_add]; exact mul_dvd_mul hp2 hq1)
      have h4 : (5 : ℤ_[5]) ^ ((m + n) / 2) ∣ p.imK * q.re :=
        dvd_trans (pow_dvd_pow _ hm4) (by rw [pow_add]; exact mul_dvd_mul hp3 hq0)
      exact dvd_add (dvd_sub (dvd_add h1 h2) h3) h4
  · intro n q
    have hdiv1 : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    have hdiv2 : (n + 2) / 2 = n / 2 + 1 := by omega
    have h5q : (5 : QuatOrder5) * q = (5 : ℤ_[5]) • q := by
      have h : (5 : QuatOrder5) * q = 5 • q := by simp
      rw [h, ← Nat.cast_smul_eq_nsmul ℤ_[5] 5 q]
      simp
    change ((5 : ℤ_[5]) ^ ((n + 2 + 1) / 2) ∣ ((5 : QuatOrder5) * q).re ∧
      (5 : ℤ_[5]) ^ ((n + 2 + 1) / 2) ∣ ((5 : QuatOrder5) * q).imI ∧
      (5 : ℤ_[5]) ^ ((n + 2) / 2) ∣ ((5 : QuatOrder5) * q).imJ ∧
      (5 : ℤ_[5]) ^ ((n + 2) / 2) ∣ ((5 : QuatOrder5) * q).imK) ↔
      ((5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ q.re ∧ (5 : ℤ_[5]) ^ ((n + 1) / 2) ∣ q.imI ∧
        (5 : ℤ_[5]) ^ (n / 2) ∣ q.imJ ∧ (5 : ℤ_[5]) ^ (n / 2) ∣ q.imK)
    simp only [h5q, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, hdiv1, hdiv2,
      padic5_pow_dvd_mul_five_iff]
  · intro q hq
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k + 1) / 2 = k by omega] using (hq (2 * k)).1
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k + 1) / 2 = k by omega] using (hq (2 * k)).2.1
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k) / 2 = k by omega] using (hq (2 * k)).2.2.1
    · exact padic5_eq_zero_of_forall_pow_dvd fun k => by
        simpa [show (2 * k) / 2 = k by omega] using (hq (2 * k)).2.2.2
  · intro n ℓ hℓ hℓ5 q hq
    have hℓq : (ℓ : QuatOrder5) * q = (ℓ : ℤ_[5]) • q := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[5] ℓ q]
    rcases hq with ⟨h0, h1, h2, h3⟩
    rw [hℓq] at h0 h1 h2 h3
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul] at h0 h1 h2 h3
    exact ⟨padic5_pow_dvd_of_prime_mul hℓ hℓ5 h0,
      padic5_pow_dvd_of_prime_mul hℓ hℓ5 h1,
      padic5_pow_dvd_of_prime_mul hℓ hℓ5 h2,
      padic5_pow_dvd_of_prime_mul hℓ hℓ5 h3⟩
  · intro q
    rcases q.2 with ⟨-, hre, hI⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using padic5_dvd_of_toZMod_eq_zero (by simp [φ, hre])
    · simpa using padic5_dvd_of_toZMod_eq_zero (by simp [φ, hI])
    · simp
    · simp

/-! ### Theorem 3c: `SL2PadicGamma1 5` has normal index `5` in `SL2PadicIwahori 5` -/

/-- **Theorem 3c (Index-5 uniform subgroup).** -/
theorem sl2PadicGamma1_five_normal_index_in_iwahori :
    ((SL2PadicGamma1 5).subgroupOf (SL2PadicIwahori 5)).Normal ∧
    ((SL2PadicGamma1 5).subgroupOf (SL2PadicIwahori 5)).index = 5 := by
  let ψ : SL2PadicIwahori 5 →* Multiplicative (ZMod 5) :=
    { toFun := fun M => Multiplicative.ofAdd (PadicInt.toZMod (M.1.1 0 1))
      map_one' := by simp
      map_mul' := by
        intro A B
        rcases A.2 with ⟨hA00, hA10, hA11⟩
        rcases B.2 with ⟨hB00, hB10, hB11⟩
        change PadicInt.toZMod (A.1.1 0 0) = 1 at hA00
        change PadicInt.toZMod (B.1.1 1 1) = 1 at hB11
        have h01 : PadicInt.toZMod ((A.1.1 * B.1.1) 0 1) =
            PadicInt.toZMod (A.1.1 0 1) + PadicInt.toZMod (B.1.1 0 1) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, hA00, hB11,
            one_mul, mul_one, add_comm]
        change Multiplicative.ofAdd (PadicInt.toZMod ((A.1.1 * B.1.1) 0 1)) =
          Multiplicative.ofAdd (PadicInt.toZMod (A.1.1 0 1)) *
            Multiplicative.ofAdd (PadicInt.toZMod (B.1.1 0 1))
        rw [h01, ofAdd_add] }
  have hker : ψ.ker = (SL2PadicGamma1 5).subgroupOf (SL2PadicIwahori 5) := by
    ext M
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, SL2PadicGamma1, ψ,
      MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h0
      have h01 : PadicInt.toZMod (M.1.1 0 1) = 0 := by simpa using h0
      rcases M.2 with ⟨h00, h10, h11⟩
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    · intro h1
      have h01 : PadicInt.toZMod (M.1.1 0 1) = 0 := by
        have := congrFun (congrFun (congrArg Subtype.val h1) 0) 1
        exact this
      simp [h01]
  have hsurj : Function.Surjective ψ := by
    intro y
    let r : ZMod 5 := Multiplicative.toAdd y
    let M : Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] :=
      ⟨!![1, (r.val : ℤ_[5]); 0, 1], by rw [Matrix.det_fin_two]; simp⟩
    have hM : M ∈ SL2PadicIwahori 5 := by
      refine ⟨?_, ?_, ?_⟩
      · change PadicInt.toZMod (M.1 0 0) = 1
        simp [M]
      · change PadicInt.toZMod (M.1 1 0) = 0
        simp [M]
      · change PadicInt.toZMod (M.1 1 1) = 1
        simp [M]
    refine ⟨⟨M, hM⟩, ?_⟩
    change Multiplicative.ofAdd (PadicInt.toZMod (r.val : ℤ_[5])) = y
    rw [map_natCast, ZMod.natCast_zmod_val]
    rfl
  rw [← hker]
  refine ⟨MonoidHom.normal_ker ψ, ?_⟩
  let e : SL2PadicIwahori 5 ⧸ ψ.ker ≃* Multiplicative (ZMod 5) :=
    QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
  change Nat.card (SL2PadicIwahori 5 ⧸ ψ.ker) = 5
  rw [Nat.card_congr e.toEquiv]
  simp

end Padic5Helpers

end Collision.CraiLin.Proof
