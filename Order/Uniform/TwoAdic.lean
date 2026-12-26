module

public import Order.Uniform.Statement
public import Order.Uniform.Hensel2D
public import Order.Uniform.Mod5Engine
public import Order.Uniform.OddSplit
public import Order.Uniform.QuatBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal `2`-Adic Refutations (`SL₂^k(ℤ₂)` and `SL1QuatPadicGammaK 2 k (-1) (-1)`) and All-Primes Assembly

Using the `HasMod5` expansion engine with `K = k + 2 ≥ 4`, `q = 2^K`, and `m = 16 q²`, we prove:
- Theorem 4 (`sl2PadicGammaK_two_not_uniqueProds`) and its 2-generated form
  (`exists_twoGen_sl2PadicGammaK_two_not_uniqueProds`).
- Theorem 5 (`slnPadicGammaK_not_uniqueProds`) for all `n ≥ 2` and all primes `p`.
- Corollary 6 (`slnPadicGammaK_not_diffuse`) for all `n ≥ 2` and all primes `p`.
- Theorem 7 (`exists_twoGen_subgroup_sl2PadicGammaK_not_uniqueProds`) for all primes `p`.
- Theorem 10 (`sl1QuatPadicGammaK_two_not_uniqueProds`) for `SL1QuatPadicGammaK 2 k (-1) (-1)` (`k ≥ 2`).
- Corollary 11b (`sl1QuatPadicGammaK_two_not_diffuse`) for `SL1QuatPadicGammaK 2 k (-1) (-1)` (`k ≥ 2`).
-/

@[expose] public section

namespace Collision.Uniform.Proof

open MvPolynomial

section TwoAdicHelpers

/-- For `n` divisible by `2 ^ e` (`e ≥ 1`), `2 ^ (e - 1) ∣ Nat.choose n 2`. -/
private theorem two_pow_dvd_choose_two {e n : ℕ} (he : 1 ≤ e) (hn : 2 ^ e ∣ n) :
    2 ^ (e - 1) ∣ Nat.choose n 2 := by
  have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hdvd : 2 ^ e ∣ 2 * Nat.choose n 2 := by
    rw [h2]; exact dvd_mul_of_dvd_left hn _
  rw [show e = (e - 1) + 1 by omega, pow_succ'] at hdvd
  exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd

/-- For `n` divisible by `2 ^ e` (`e ≥ 2`), `2 ^ e ∣ Nat.choose n 3`. -/
private theorem two_pow_dvd_choose_three {e n : ℕ} (he : 2 ≤ e) (hn : 2 ^ e ∣ n) :
    2 ^ e ∣ Nat.choose n 3 := by
  have h6 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    rcases le_or_gt 3 n with h3 | h3
    · have hfac := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_zero, mul_one] at hfac
      norm_num [Nat.factorial] at hfac
      linarith
    · interval_cases n <;> decide
  have h2n : 2 ∣ n := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ e)) hn
  have h2n2 : 2 ∣ (n - 2) := by
    obtain ⟨t, rfl⟩ := h2n
    rcases t with _ | t
    · simp
    · exact ⟨t, by omega⟩
  have hdvd : 2 ^ (e + 1) ∣ 6 * Nat.choose n 3 := by
    rw [h6, pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hn _) h2n2
  rw [pow_succ', show 6 * Nat.choose n 3 = 2 * (3 * Nat.choose n 3) by ring] at hdvd
  have h3 : 2 ^ e ∣ 3 * Nat.choose n 3 := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
  have hcop : Nat.Coprime (2 ^ e) 3 := (by decide : Nat.Coprime 2 3).pow_left e
  exact hcop.dvd_of_dvd_mul_left h3

/-- Middle gap list for the `2`-adic split family `SL₂^k(ℤ₂)` (`h = 8 q² ≥ 16`). -/
private def mid2Split (h : ℕ) : List ℕ :=
  [4, 2] ++ List.replicate (h - 3) 1 ++ [2] ++ List.replicate (h - 3) 1 ++ [2, 4]

private theorem mid2Split_reverse (h : ℕ) : (mid2Split h).reverse = mid2Split h := by
  simp [mid2Split, List.reverse_append, List.reverse_replicate, List.append_assoc]

private theorem mid2Split_ge_one (h : ℕ) : ∀ g ∈ mid2Split h, 1 ≤ g := by
  intro g hg
  simp only [mid2Split, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hg
  rcases hg with ((((rfl | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega

/-- Exact closed-form moments of `accumState (2 * h - 4) 0 0 0 0 (mid2Split h)` for `h ≥ 4`. -/
private theorem accumState_mid2Split (h : ℕ) (hh : 4 ≤ h) :
    let a₀ := 2 * h - 4
    let st := accumState a₀ 0 0 0 0 (mid2Split h)
    let P : ℕ := st.1 + a₀
    let m : ℕ := st.2.1
    let S₁ : ℤ := st.2.2.1
    let S₂ : ℤ := st.2.2.2.1
    let Sc : ℤ := st.2.2.2.2
    P = 6 * h ∧
    m = 2 * h ∧
    2 * S₁ = (m : ℤ) * (P : ℤ) ∧
    3 * (16 * S₂ - 16 * (P : ℤ) * S₁ + 4 * (m : ℤ) * (P : ℤ) ^ 2) =
      16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 61 * (h : ℤ) + 90) ∧
    3 * Sc = -4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 59 * (h : ℤ) + 42 := by
  dsimp only [mid2Split]
  rw [accumState_eq_stepState, stepState_append, stepState_append, stepState_append,
    stepState_append]
  let a₀ : ℕ := 2 * h - 4
  have ha₀_z : (a₀ : ℤ) = 2 * (h : ℤ) - 4 := by dsimp [a₀]; omega
  set st1 := stepState a₀ 0 0 0 0 [4, 2] with hst1
  set st2 := stepState st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    (List.replicate (h - 3) 1) with hst2
  set st3 := stepState st2.1 st2.2.1 st2.2.2.1 st2.2.2.2.1 st2.2.2.2.2 [2] with hst3
  set st4 := stepState st3.1 st3.2.1 st3.2.2.1 st3.2.2.2.1 st3.2.2.2.2
    (List.replicate (h - 3) 1) with hst4
  obtain ⟨r21, r22, r23, r24, r25⟩ :=
    stepState_replicate_one st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2 (h - 3)
  obtain ⟨r41, r42, r43, r44, r45⟩ :=
    stepState_replicate_one st3.1 st3.2.1 st3.2.2.1 st3.2.2.2.1 st3.2.2.2.2 (h - 3)
  have h1x : st1.1 = a₀ + 6 := by simp [hst1, stepState]
  have h1k : st1.2.1 = 2 := by simp [hst1, stepState]
  have h1S1 : st1.2.2.1 = 2 * (a₀ : ℤ) + 4 := by simp [hst1, stepState]; ring
  have h1S2 : st1.2.2.2.1 = 2 * (a₀ : ℤ) ^ 2 + 8 * (a₀ : ℤ) + 16 := by
    simp [hst1, stepState]; ring
  have h1Sc : st1.2.2.2.2 = -4 := by simp [hst1, stepState]
  have hn_z : ((h - 3 : ℕ) : ℤ) = (h : ℤ) - 3 := by omega
  have h2x : st2.1 = 3 * h - 1 := by
    change (stepState _ _ _ _ _ _).1 = _; omega
  have h2k : st2.2.1 = h - 1 := by
    change (stepState _ _ _ _ _ _).2.1 = _; omega
  have h2x_z : (st2.1 : ℤ) = 3 * (h : ℤ) - 1 := by omega
  have h2k_z : (st2.2.1 : ℤ) = (h : ℤ) - 1 := by omega
  have h2S1 : 2 * st2.2.2.1 = 2 * (2 * (2 * (h : ℤ) - 4) + 4) +
      2 * ((h : ℤ) - 3) * (2 * (h : ℤ) + 2) + ((h : ℤ) - 3) * ((h : ℤ) - 4) := by
    change 2 * (stepState _ _ _ _ _ _).2.2.1 = _
    rw [r23, h1x, h1S1, hn_z]; push_cast; rw [ha₀_z]; ring
  have h2S2 : 6 * st2.2.2.2.1 = 6 * (2 * (2 * (h : ℤ) - 4) ^ 2 + 8 * (2 * (h : ℤ) - 4) + 16) +
      6 * ((h : ℤ) - 3) * (2 * (h : ℤ) + 2) ^ 2 +
      6 * ((h : ℤ) - 3) * ((h : ℤ) - 4) * (2 * (h : ℤ) + 2) +
      ((h : ℤ) - 3) * ((h : ℤ) - 4) * (2 * (h : ℤ) - 7) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.1 = _
    rw [r24, h1x, h1S2, hn_z]; push_cast; rw [ha₀_z]; ring
  have h2Sc : 6 * st2.2.2.2.2 = 6 * (-4) + 6 * ((h : ℤ) - 3) * (2 * (2 * (h : ℤ) - 4) + 4) -
      6 * ((h : ℤ) - 3) * 2 * (2 * (h : ℤ) + 2) -
      3 * ((h : ℤ) - 3) * ((h : ℤ) - 4) * 2 -
      ((h : ℤ) - 3) * ((h : ℤ) - 4) * ((h : ℤ) - 2) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.2 = _
    rw [r25, h1x, h1k, h1S1, h1Sc, hn_z]; push_cast; rw [ha₀_z]; ring
  have h3x : st3.1 = 3 * h + 1 := by simp [hst3, stepState]; omega
  have h3k : st3.2.1 = h := by simp [hst3, stepState]; omega
  have h3x_z : (st3.1 : ℤ) = 3 * (h : ℤ) + 1 := by omega
  have h3k_z : (st3.2.1 : ℤ) = (h : ℤ) := by omega
  have h3S1 : 2 * st3.2.2.1 = 2 * st2.2.2.1 + 2 * (3 * (h : ℤ) - 1) := by
    simp [hst3, stepState, h2x_z]; ring
  have h3S2 : 6 * st3.2.2.2.1 = 6 * st2.2.2.2.1 + 6 * (3 * (h : ℤ) - 1) ^ 2 := by
    simp [hst3, stepState, h2x_z]; ring
  have h3Sc : 6 * st3.2.2.2.2 = 6 * st2.2.2.2.2 + 3 * (2 * st2.2.2.1) -
      6 * ((h : ℤ) - 1) * (3 * (h : ℤ) - 1) := by
    simp [hst3, stepState, h2x_z, h2k_z]; ring
  have h4x : st4.1 = 4 * h - 2 := by
    change (stepState _ _ _ _ _ _).1 = _; omega
  have h4k : st4.2.1 = 2 * h - 3 := by
    change (stepState _ _ _ _ _ _).2.1 = _; omega
  have h4x_z : (st4.1 : ℤ) = 4 * (h : ℤ) - 2 := by omega
  have h4k_z : (st4.2.1 : ℤ) = 2 * (h : ℤ) - 3 := by omega
  have h4S1 : 2 * st4.2.2.1 = 2 * st3.2.2.1 +
      2 * ((h : ℤ) - 3) * (3 * (h : ℤ) + 1) + ((h : ℤ) - 3) * ((h : ℤ) - 4) := by
    change 2 * (stepState _ _ _ _ _ _).2.2.1 = _
    rw [r43, h3x_z, hn_z]; ring
  have h4S2 : 6 * st4.2.2.2.1 = 6 * st3.2.2.2.1 +
      6 * ((h : ℤ) - 3) * (3 * (h : ℤ) + 1) ^ 2 +
      6 * ((h : ℤ) - 3) * ((h : ℤ) - 4) * (3 * (h : ℤ) + 1) +
      ((h : ℤ) - 3) * ((h : ℤ) - 4) * (2 * (h : ℤ) - 7) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.1 = _
    rw [r44, h3x_z, hn_z]; ring
  have h4Sc : 6 * st4.2.2.2.2 = 6 * st3.2.2.2.2 + 3 * ((h : ℤ) - 3) * (2 * st3.2.2.1) -
      6 * ((h : ℤ) - 3) * (h : ℤ) * (3 * (h : ℤ) + 1) -
      3 * ((h : ℤ) - 3) * ((h : ℤ) - 4) * (h : ℤ) -
      ((h : ℤ) - 3) * ((h : ℤ) - 4) * ((h : ℤ) - 2) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.2 = _
    rw [r45, h3x_z, h3k_z, hn_z]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [stepState]; omega
  · simp only [stepState]; omega
  · simp only [stepState]; push_cast
    rw [h4x_z, h4k_z, ha₀_z]
    linear_combination h4S1 + h3S1 + h2S1
  · simp only [stepState]
    have hP_z : ((st4.1 + 2 + 4 + a₀ : ℕ) : ℤ) = 6 * (h : ℤ) := by omega
    have hm_z : ((st4.2.1 + 1 + 1 + 1 : ℕ) : ℤ) = 2 * (h : ℤ) := by omega
    have hmul2 : 2 * (3 * (16 * (st4.2.2.2.1 + (st4.1 : ℤ) ^ 2 + ((st4.1 + 2 : ℕ) : ℤ) ^ 2 +
        ((st4.1 + 2 + 4 : ℕ) : ℤ) ^ 2) -
        16 * ((st4.1 + 2 + 4 + a₀ : ℕ) : ℤ) *
          (st4.2.2.1 + (st4.1 : ℤ) + ((st4.1 + 2 : ℕ) : ℤ) + ((st4.1 + 2 + 4 : ℕ) : ℤ)) +
        4 * ((st4.2.1 + 1 + 1 + 1 : ℕ) : ℤ) * ((st4.1 + 2 + 4 + a₀ : ℕ) : ℤ) ^ 2)) =
        2 * (16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 61 * (h : ℤ) + 90)) := by
      rw [hP_z, hm_z]; push_cast; rw [h4x_z]
      linear_combination 16 * (h4S2 + h3S2 + h2S2) - 48 * (6 * (h : ℤ)) * (h4S1 + h3S1 + h2S1)
    linarith
  · simp only [stepState]
    have hmul2 : 2 * (3 * (st4.2.2.2.2 + (st4.2.2.1 - (st4.2.1 : ℤ) * (st4.1 : ℤ)) +
        (st4.2.2.1 + (st4.1 : ℤ) - ((st4.2.1 + 1 : ℕ) : ℤ) * ((st4.1 + 2 : ℕ) : ℤ)) +
        (st4.2.2.1 + (st4.1 : ℤ) + ((st4.1 + 2 : ℕ) : ℤ) -
          ((st4.2.1 + 1 + 1 : ℕ) : ℤ) * ((st4.1 + 2 + 4 : ℕ) : ℤ)))) =
        2 * (-4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 59 * (h : ℤ) + 42) := by
      push_cast; rw [h4x_z, h4k_z]
      linear_combination h4Sc + h3Sc + h2Sc + 9 * h4S1 +
        (3 * (h : ℤ)) * h3S1 + (3 * (h : ℤ) + 3) * h2S1
    linarith

/-- Middle gap list for the `2`-adic Hamilton quaternion family `SL1QuatPadicGammaK 2 k (-1) (-1)` (`h = 8 q² ≥ 16`). -/
private def mid2Quat (h : ℕ) : List ℕ :=
  [2] ++ List.replicate (h - 2) 1 ++ [2] ++ List.replicate (h - 2) 1 ++ [2]

private theorem mid2Quat_reverse (h : ℕ) : (mid2Quat h).reverse = mid2Quat h := by
  simp [mid2Quat, List.reverse_append, List.reverse_replicate, List.append_assoc]

private theorem mid2Quat_ge_one (h : ℕ) : ∀ g ∈ mid2Quat h, 1 ≤ g := by
  intro g hg
  simp only [mid2Quat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hg
  rcases hg with (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl <;> omega

/-- Exact closed-form moments of `accumState (8 * h - 1) 0 0 0 0 (mid2Quat h)` for `h ≥ 4`. -/
private theorem accumState_mid2Quat (h : ℕ) (hh : 4 ≤ h) :
    let a₀ := 8 * h - 1
    let st := accumState a₀ 0 0 0 0 (mid2Quat h)
    let P : ℕ := st.1 + a₀
    let m : ℕ := st.2.1
    let S₁ : ℤ := st.2.2.1
    let S₂ : ℤ := st.2.2.2.1
    let Sc : ℤ := st.2.2.2.2
    P = 18 * h ∧
    m = 2 * h ∧
    2 * S₁ = (m : ℤ) * (P : ℤ) ∧
    3 * (16 * S₂ - 16 * (P : ℤ) * S₁ + 4 * (m : ℤ) * (P : ℤ) ^ 2) =
      16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 13 * (h : ℤ) + 6) ∧
    3 * Sc = -4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 11 * (h : ℤ) + 6 := by
  dsimp only [mid2Quat]
  rw [accumState_eq_stepState, stepState_append, stepState_append, stepState_append,
    stepState_append]
  let a₀ : ℕ := 8 * h - 1
  have ha₀_z : (a₀ : ℤ) = 8 * (h : ℤ) - 1 := by dsimp [a₀]; omega
  set st1 := stepState a₀ 0 0 0 0 [2] with hst1
  set st2 := stepState st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    (List.replicate (h - 2) 1) with hst2
  set st3 := stepState st2.1 st2.2.1 st2.2.2.1 st2.2.2.2.1 st2.2.2.2.2 [2] with hst3
  set st4 := stepState st3.1 st3.2.1 st3.2.2.1 st3.2.2.2.1 st3.2.2.2.2
    (List.replicate (h - 2) 1) with hst4
  obtain ⟨r21, r22, r23, r24, r25⟩ :=
    stepState_replicate_one st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2 (h - 2)
  obtain ⟨r41, r42, r43, r44, r45⟩ :=
    stepState_replicate_one st3.1 st3.2.1 st3.2.2.1 st3.2.2.2.1 st3.2.2.2.2 (h - 2)
  have h1x : st1.1 = a₀ + 2 := by simp [hst1, stepState]
  have h1k : st1.2.1 = 1 := by simp [hst1, stepState]
  have h1S1 : st1.2.2.1 = (a₀ : ℤ) := by simp [hst1, stepState]
  have h1S2 : st1.2.2.2.1 = (a₀ : ℤ) ^ 2 := by simp [hst1, stepState]
  have h1Sc : st1.2.2.2.2 = 0 := by simp [hst1, stepState]
  have hn_z : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
  have h2x : st2.1 = 9 * h - 1 := by
    change (stepState _ _ _ _ _ _).1 = _; omega
  have h2k : st2.2.1 = h - 1 := by
    change (stepState _ _ _ _ _ _).2.1 = _; omega
  have h2x_z : (st2.1 : ℤ) = 9 * (h : ℤ) - 1 := by omega
  have h2k_z : (st2.2.1 : ℤ) = (h : ℤ) - 1 := by omega
  have h2S1 : 2 * st2.2.2.1 = 2 * (8 * (h : ℤ) - 1) +
      2 * ((h : ℤ) - 2) * (8 * (h : ℤ) + 1) + ((h : ℤ) - 2) * ((h : ℤ) - 3) := by
    change 2 * (stepState _ _ _ _ _ _).2.2.1 = _
    rw [r23, h1x, h1S1, hn_z]; push_cast; rw [ha₀_z]; ring
  have h2S2 : 6 * st2.2.2.2.1 = 6 * (8 * (h : ℤ) - 1) ^ 2 +
      6 * ((h : ℤ) - 2) * (8 * (h : ℤ) + 1) ^ 2 +
      6 * ((h : ℤ) - 2) * ((h : ℤ) - 3) * (8 * (h : ℤ) + 1) +
      ((h : ℤ) - 2) * ((h : ℤ) - 3) * (2 * (h : ℤ) - 5) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.1 = _
    rw [r24, h1x, h1S2, hn_z]; push_cast; rw [ha₀_z]; ring
  have h2Sc : 6 * st2.2.2.2.2 = 6 * ((h : ℤ) - 2) * (8 * (h : ℤ) - 1) -
      6 * ((h : ℤ) - 2) * (8 * (h : ℤ) + 1) -
      3 * ((h : ℤ) - 2) * ((h : ℤ) - 3) -
      ((h : ℤ) - 2) * ((h : ℤ) - 3) * ((h : ℤ) - 1) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.2 = _
    rw [r25, h1x, h1k, h1S1, h1Sc, hn_z]; push_cast; rw [ha₀_z]; ring
  have h3x : st3.1 = 9 * h + 1 := by simp [hst3, stepState]; omega
  have h3k : st3.2.1 = h := by simp [hst3, stepState]; omega
  have h3x_z : (st3.1 : ℤ) = 9 * (h : ℤ) + 1 := by omega
  have h3k_z : (st3.2.1 : ℤ) = (h : ℤ) := by omega
  have h3S1 : 2 * st3.2.2.1 = 2 * st2.2.2.1 + 2 * (9 * (h : ℤ) - 1) := by
    simp [hst3, stepState, h2x_z]; ring
  have h3S2 : 6 * st3.2.2.2.1 = 6 * st2.2.2.2.1 + 6 * (9 * (h : ℤ) - 1) ^ 2 := by
    simp [hst3, stepState, h2x_z]; ring
  have h3Sc : 6 * st3.2.2.2.2 = 6 * st2.2.2.2.2 + 3 * (2 * st2.2.2.1) -
      6 * ((h : ℤ) - 1) * (9 * (h : ℤ) - 1) := by
    simp [hst3, stepState, h2x_z, h2k_z]; ring
  have h4x : st4.1 = 10 * h - 1 := by
    change (stepState _ _ _ _ _ _).1 = _; omega
  have h4k : st4.2.1 = 2 * h - 2 := by
    change (stepState _ _ _ _ _ _).2.1 = _; omega
  have h4x_z : (st4.1 : ℤ) = 10 * (h : ℤ) - 1 := by omega
  have h4k_z : (st4.2.1 : ℤ) = 2 * (h : ℤ) - 2 := by omega
  have h4S1 : 2 * st4.2.2.1 = 2 * st3.2.2.1 +
      2 * ((h : ℤ) - 2) * (9 * (h : ℤ) + 1) + ((h : ℤ) - 2) * ((h : ℤ) - 3) := by
    change 2 * (stepState _ _ _ _ _ _).2.2.1 = _
    rw [r43, h3x_z, hn_z]; ring
  have h4S2 : 6 * st4.2.2.2.1 = 6 * st3.2.2.2.1 +
      6 * ((h : ℤ) - 2) * (9 * (h : ℤ) + 1) ^ 2 +
      6 * ((h : ℤ) - 2) * ((h : ℤ) - 3) * (9 * (h : ℤ) + 1) +
      ((h : ℤ) - 2) * ((h : ℤ) - 3) * (2 * (h : ℤ) - 5) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.1 = _
    rw [r44, h3x_z, hn_z]; ring
  have h4Sc : 6 * st4.2.2.2.2 = 6 * st3.2.2.2.2 + 3 * ((h : ℤ) - 2) * (2 * st3.2.2.1) -
      6 * ((h : ℤ) - 2) * (h : ℤ) * (9 * (h : ℤ) + 1) -
      3 * ((h : ℤ) - 2) * ((h : ℤ) - 3) * (h : ℤ) -
      ((h : ℤ) - 2) * ((h : ℤ) - 3) * ((h : ℤ) - 1) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.2 = _
    rw [r45, h3x_z, h3k_z, hn_z]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [stepState]; omega
  · simp only [stepState]; omega
  · simp only [stepState]; push_cast
    rw [h4x_z, h4k_z, ha₀_z]
    linear_combination h4S1 + h3S1 + h2S1
  · simp only [stepState]
    have hP_z : ((st4.1 + 2 + a₀ : ℕ) : ℤ) = 18 * (h : ℤ) := by omega
    have hm_z : ((st4.2.1 + 1 + 1 : ℕ) : ℤ) = 2 * (h : ℤ) := by omega
    have hmul2 : 2 * (3 * (16 * (st4.2.2.2.1 + (st4.1 : ℤ) ^ 2 + ((st4.1 + 2 : ℕ) : ℤ) ^ 2) -
        16 * ((st4.1 + 2 + a₀ : ℕ) : ℤ) *
          (st4.2.2.1 + (st4.1 : ℤ) + ((st4.1 + 2 : ℕ) : ℤ)) +
        4 * ((st4.2.1 + 1 + 1 : ℕ) : ℤ) * ((st4.1 + 2 + a₀ : ℕ) : ℤ) ^ 2)) =
        2 * (16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 13 * (h : ℤ) + 6)) := by
      rw [hP_z, hm_z]; push_cast; rw [h4x_z]
      linear_combination 16 * (h4S2 + h3S2 + h2S2) - 48 * (18 * (h : ℤ)) * (h4S1 + h3S1 + h2S1)
    linarith
  · simp only [stepState]
    have hmul2 : 2 * (3 * (st4.2.2.2.2 + (st4.2.2.1 - (st4.2.1 : ℤ) * (st4.1 : ℤ)) +
        (st4.2.2.1 + (st4.1 : ℤ) - ((st4.2.1 + 1 : ℕ) : ℤ) * ((st4.1 + 2 : ℕ) : ℤ)))) =
        2 * (-4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 11 * (h : ℤ) + 6) := by
      push_cast; rw [h4x_z, h4k_z]
      linear_combination h4Sc + h3Sc + h2Sc + 6 * h4S1 +
        (3 * (h : ℤ)) * h3S1 + (3 * (h : ℤ) + 3) * h2S1
    linarith

end TwoAdicHelpers

section TwoAdicSL2

private abbrev Poly2Two := MvPolynomial (Fin 2) ℤ

private lemma zmod2_three_ne_zero : (3 : ZMod 2) ≠ 0 := by decide

/-- **2-generated refutation in `SL₂^k(ℤ₂)` for every `k ≥ 2`.** -/
theorem exists_twoGen_sl2PadicGammaK_two_not_uniqueProds [Fact (Nat.Prime 2)]
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ u s : SLnPadicGammaK 2 2 k,
      ¬ UniqueProds (Subgroup.closure ({u, s} : Set (SLnPadicGammaK 2 2 k))) := by
  let K : ℕ := k + 2
  have hK4 : 4 ≤ K := by omega
  let q : ℕ := 2 ^ K
  let h : ℕ := 8 * q ^ 2
  let m : ℕ := 16 * q ^ 2
  have hh4 : 4 ≤ h := by
    have : 1 ≤ q := Nat.one_le_pow K 2 (by omega)
    dsimp [h]; nlinarith
  have h16_h : (16 : ℤ) ∣ (h : ℤ) := by
    have : 2 ^ 4 ∣ 8 * (2 ^ K) ^ 2 := by
      rw [← pow_mul, show 8 = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_dvd_pow 2 (by omega)
    exact_mod_cast this
  let a₀ : ℕ := 2 * h - 4
  have ha₀_ge : 1 ≤ a₀ := by omega
  let pal : QuaternionAlgebra Poly2Two 1 0 (X 1) :=
    palWord (uTilde (1 : Poly2Two) (X 1) (C (q : ℤ)) (X 0))
      (sTilde (1 : Poly2Two) (X 1) (C (q : ℤ))) a₀ (mid2Split h)
  have hmod5 := palWord_wordMod5 (C (q : ℤ) : Poly2Two) (1 : Poly2Two) (X 1) (X 0) a₀ (mid2Split h)
  set st := accumState a₀ 0 0 0 0 (mid2Split h)
  obtain ⟨hP_eq, hm_eq, hS1_eq, hS2c_eq, hSc_eq⟩ := accumState_mid2Split h hh4
  let S₂c : ℤ := 16 * st.2.2.2.1 - 16 * ((st.1 + a₀ : ℕ) : ℤ) * st.2.2.1 +
    4 * (st.2.1 : ℤ) * ((st.1 + a₀ : ℕ) : ℤ) ^ 2
  let Sc : ℤ := st.2.2.2.2
  have hS2c_eq' : 3 * S₂c =
      16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 61 * (h : ℤ) + 90) := hS2c_eq
  have hSc_eq' : 3 * Sc =
      -4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 59 * (h : ℤ) + 42 := hSc_eq
  -- Compute `S₂c` and `16 * Sc` modulo `256` (both are `7 * 32 mod 256`).
  have hS2c_mod : (256 : ℤ) ∣ (S₂c - 224) := by
    obtain ⟨t, ht⟩ := h16_h
    have h3 : (256 : ℤ) ∣ (3 * (S₂c - 224)) := by
      have heq : 3 * (S₂c - 224) =
          16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 61 * (h : ℤ) + 90 - 42) := by
        linear_combination hS2c_eq'
      rw [heq, ht]
      exact ⟨2 * 256 * t ^ 3 + 48 * t ^ 2 + 61 * t + 3, by ring⟩
    exact (by decide : IsCoprime (256 : ℤ) 3).dvd_of_dvd_mul_left h3
  have hSc_mod : (256 : ℤ) ∣ (16 * Sc - 224) := by
    obtain ⟨t, ht⟩ := h16_h
    have h3 : (256 : ℤ) ∣ (3 * (16 * Sc - 224)) := by
      have heq : 3 * (16 * Sc - 224) =
          16 * (-4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 59 * (h : ℤ)) := by
        linear_combination 16 * hSc_eq'
      rw [heq, ht]
      exact ⟨-4 * 256 * t ^ 3 - 48 * t ^ 2 - 59 * t, by ring⟩
    exact (by decide : IsCoprime (256 : ℤ) 3).dvd_of_dvd_mul_left h3
  -- Directly factor `pal.imI = C (2^v) * Q₁` and `pal.imJ = C (2^v) * Q₂` in `Poly2Two`
  -- without constructing `ZMod (2 ^ (v + 3))`.
  let v := 3 * K + 5
  have hq_pow : ∀ n : ℕ, (C (q : ℤ) : Poly2Two) ^ n = C ((2 : ℤ) ^ (n * K)) := by
    intro n; rw [← map_pow]; congr 1; dsimp [q]; push_cast; rw [← pow_mul, mul_comm]
  have hq5_dvd : C ((2 : ℤ) ^ (v + 3)) ∣ ((C (q : ℤ) : Poly2Two) ^ 5) := by
    rw [hq_pow 5]
    exact map_dvd C (pow_dvd_pow (2 : ℤ) (by dsimp [v]; omega))
  have hnat_mul_dvd : ∀ (n : ℕ), 2 ^ 8 ∣ n →
      C ((2 : ℤ) ^ (v + 3)) ∣ ((n : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) := by
    intro n ⟨c, hc⟩
    rw [hq_pow 3, show (n : Poly2Two) = C (n : ℤ) by rw [map_natCast], ← map_mul]
    apply map_dvd C
    rw [hc, Nat.cast_mul, Nat.cast_pow, show v + 3 = 8 + 3 * K by dsimp [v]; omega, pow_add]
    exact ⟨(c : ℤ), by push_cast; ring⟩
  have hP_val : st.1 + a₀ = 6 * h := hP_eq
  have hm_val : st.2.1 = 2 * h := hm_eq
  have hdvd_2P : 2 ^ 8 ∣ (2 * (st.1 + a₀)) := by
    rw [hP_val]; dsimp [h, q]
    have : 2 * (6 * (8 * (2 ^ K) ^ 2)) = 3 * 2 ^ (2 * K + 5) := by
      rw [← pow_mul]; ring
    rw [this]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 8 ≤ 2 * K + 5)) 3
  have hdvd_m : 2 ^ 9 ∣ st.2.1 := by
    rw [hm_val]; dsimp [h, q]
    have : 2 * (8 * (2 ^ K) ^ 2) = 2 ^ (2 * K + 4) := by rw [← pow_mul]; ring
    rw [this]
    exact pow_dvd_pow 2 (by omega : 9 ≤ 2 * K + 4)
  let R₁ : Poly2Two := C 3 * X 0 + C 7 * X 0 * X 1
  have hI_div : C ((2 : ℤ) ^ (v + 3)) ∣ (pal.imI - C ((2 : ℤ) ^ v) * R₁) := by
    obtain ⟨u, hu⟩ := hmod5.himI
    obtain ⟨w, hw⟩ := hSc_mod
    have hSc_eq'' : 16 * Sc = 224 + 256 * w := by linear_combination hw
    have hB : 2 * ((st.1 + a₀ : ℕ) : Poly2Two) * X 0 * C (q : ℤ) =
        C ((2 : ℤ) ^ v) * (C 3 * X 0) := by
      rw [hP_val]
      have hC : (2 * ((6 * h : ℕ) : Poly2Two)) * C (q : ℤ) = C ((2 : ℤ) ^ v) * C 3 := by
        dsimp [h, q, v]
        rw [show (2 : Poly2Two) = C 2 by rw [map_ofNat],
          show ((6 * (8 * (2 ^ K) ^ 2) : ℕ) : Poly2Two) =
            C ((6 * (8 * (2 ^ K) ^ 2) : ℕ) : ℤ) by rw [map_natCast],
          ← map_mul, ← map_mul, ← map_mul]
        apply congrArg C; push_cast
        rw [pow_add (2 : ℤ) (3 * K) 5, mul_comm 3 K, pow_mul]; ring
      linear_combination X 0 * hC
    have ht1 : C ((2 : ℤ) ^ (v + 3)) ∣
        ((Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * 1 * X 0 ^ 3 *
          (C (q : ℤ) : Poly2Two) ^ 3) := by
      rw [show (Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * 1 * X 0 ^ 3 *
          (C (q : ℤ) : Poly2Two) ^ 3 =
          ((Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) * X 0 ^ 3 by ring]
      exact dvd_mul_of_dvd_left (hnat_mul_dvd _ (two_pow_dvd_choose_three (by omega) hdvd_2P)) _
    have ht2 : C ((2 : ℤ) ^ (v + 3)) ∣
        (2 * ((st.1 + a₀ : ℕ) : Poly2Two) * (Nat.choose (2 * st.2.1) 2 : Poly2Two) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3) := by
      have hdvd2m : 2 ^ 8 ∣ Nat.choose (2 * st.2.1) 2 :=
        two_pow_dvd_choose_two (by omega) (dvd_trans hdvd_m (dvd_mul_left _ 2))
      rw [show 2 * ((st.1 + a₀ : ℕ) : Poly2Two) * (Nat.choose (2 * st.2.1) 2 : Poly2Two) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3 =
          ((Nat.choose (2 * st.2.1) 2 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) *
            (2 * ((st.1 + a₀ : ℕ) : Poly2Two) * X 1 * X 0) by ring]
      exact dvd_mul_of_dvd_left (hnat_mul_dvd _ hdvd2m) _
    have ht3 : 16 * (Sc : Poly2Two) * X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3 -
        C ((2 : ℤ) ^ v) * (C 7 * X 0 * X 1) =
        C ((2 : ℤ) ^ (v + 3)) * (C w * (X 0 * X 1)) := by
      rw [hq_pow 3]
      have h16 : (16 : Poly2Two) * (Sc : Poly2Two) = C (16 * Sc) := by simp [map_mul]
      rw [h16, hSc_eq'']
      have hC : (C (224 + 256 * w) : Poly2Two) * C ((2 : ℤ) ^ (3 * K)) -
          C ((2 : ℤ) ^ v) * C 7 = C ((2 : ℤ) ^ (v + 3)) * C w := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_sub]
        apply congrArg C; dsimp [v]
        rw [pow_add (2 : ℤ) (3 * K + 5) 3, pow_add (2 : ℤ) (3 * K) 5]; ring
      linear_combination X 0 * X 1 * hC
    have hdecomp : pal.imI - C ((2 : ℤ) ^ v) * R₁ =
        (C (q : ℤ) : Poly2Two) ^ 5 * u +
        (Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * 1 * X 0 ^ 3 * (C (q : ℤ) : Poly2Two) ^ 3 +
        2 * ((st.1 + a₀ : ℕ) : Poly2Two) * (Nat.choose (2 * st.2.1) 2 : Poly2Two) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3 +
        C ((2 : ℤ) ^ (v + 3)) * (C w * (X 0 * X 1)) := by
      dsimp [R₁, Sc]
      linear_combination hu + hB + ht3
    rw [hdecomp]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hq5_dvd u) ht1) ht2) (dvd_mul_right _ _)
  let R₂ : Poly2Two := C 1 + C 7 * X 0 ^ 2
  have hJ_div : C ((2 : ℤ) ^ (v + 3)) ∣ (pal.imJ - C ((2 : ℤ) ^ v) * R₂) := by
    obtain ⟨u, hu⟩ := hmod5.himJ
    obtain ⟨w, hw⟩ := hS2c_mod
    have hS2c_eq'' : S₂c = 224 + 256 * w := by linear_combination hw
    have hC : 2 * ((st.2.1 : ℕ) : Poly2Two) * C (q : ℤ) = C ((2 : ℤ) ^ v) := by
      rw [hm_val]; dsimp [h, q, v]
      rw [show (2 : Poly2Two) = C 2 by rw [map_ofNat],
        show ((2 * (8 * (2 ^ K) ^ 2) : ℕ) : Poly2Two) =
          C ((2 * (8 * (2 ^ K) ^ 2) : ℕ) : ℤ) by rw [map_natCast],
        ← map_mul, ← map_mul]
      apply congrArg C; push_cast
      rw [pow_add (2 : ℤ) (3 * K) 5, mul_comm 3 K, pow_mul]; ring
    have ht_mP : C ((2 : ℤ) ^ (v + 3)) ∣
        ((2 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two)) *
          (C (q : ℤ) : Poly2Two) ^ 3) := by
      have hdvd : 2 ^ 8 ∣ (2 * st.2.1 * (st.1 + a₀)) :=
        dvd_trans (pow_dvd_pow 2 (by omega : 8 ≤ 9))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_m 2) _)
      rw [show (2 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two)) =
        ((2 * st.2.1 * (st.1 + a₀) : ℕ) : Poly2Two) by push_cast; ring]
      exact hnat_mul_dvd _ hdvd
    have ht_ch3 : C ((2 : ℤ) ^ (v + 3)) ∣
        ((Nat.choose (2 * st.2.1) 3 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) :=
      hnat_mul_dvd _ (dvd_trans (pow_dvd_pow 2 (by omega : 8 ≤ 9))
        (two_pow_dvd_choose_three (by omega) (dvd_trans hdvd_m (dvd_mul_left _ 2))))
    have ht_S2c : C S₂c * X 0 ^ 2 * (C (q : ℤ) : Poly2Two) ^ 3 -
        C ((2 : ℤ) ^ v) * (C 7 * X 0 ^ 2) =
        C ((2 : ℤ) ^ (v + 3)) * (C w * X 0 ^ 2) := by
      rw [hq_pow 3, hS2c_eq'']
      have hC' : (C (224 + 256 * w) : Poly2Two) * C ((2 : ℤ) ^ (3 * K)) -
          C ((2 : ℤ) ^ v) * C 7 = C ((2 : ℤ) ^ (v + 3)) * C w := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_sub]
        apply congrArg C; dsimp [v]
        rw [pow_add (2 : ℤ) (3 * K + 5) 3, pow_add (2 : ℤ) (3 * K) 5]; ring
      linear_combination X 0 ^ 2 * hC'
    have hS2c_poly : C S₂c = (16 * (st.2.2.2.1 : Poly2Two) -
        16 * ((st.1 + a₀ : ℕ) : Poly2Two) * (st.2.2.1 : Poly2Two) +
        4 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two) ^ 2 : Poly2Two) := by
      dsimp only [S₂c]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, eq_intCast]
    have hdecomp : pal.imJ - C ((2 : ℤ) ^ v) * R₂ =
        (C (q : ℤ) : Poly2Two) ^ 5 * u +
        C ((2 : ℤ) ^ (v + 3)) * (C w * X 0 ^ 2) -
        X 0 ^ 2 * ((2 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two)) *
          (C (q : ℤ) : Poly2Two) ^ 3) +
        X 1 * ((Nat.choose (2 * st.2.1) 3 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) := by
      dsimp [R₂]
      linear_combination hu + hC + ht_S2c - X 0 ^ 2 * (C (q : ℤ) : Poly2Two) ^ 3 * hS2c_poly
    rw [hdecomp]
    exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_left hq5_dvd u) (dvd_mul_right _ _))
      (dvd_mul_of_dvd_right ht_mP _)) (dvd_mul_of_dvd_right ht_ch3 _)
  -- Obtain exact polynomials `Q₁, Q₂ : Poly2Two` with `pal.imI = C (2^v) * Q₁`, `pal.imJ = C (2^v) * Q₂`,
  -- and exact mod-8 reductions `Q₁ ≡ R₁`, `Q₂ ≡ R₂ (mod 8)`.
  obtain ⟨E₁, hE₁⟩ := hI_div
  obtain ⟨E₂, hE₂⟩ := hJ_div
  let Q₁ : Poly2Two := R₁ + C 8 * E₁
  let Q₂ : Poly2Two := R₂ + C 8 * E₂
  have hQ₁_eq : pal.imI = C ((2 : ℤ) ^ v) * Q₁ := by
    dsimp [Q₁]
    have hpow : (C ((2 : ℤ) ^ (v + 3)) : Poly2Two) = C ((2 : ℤ) ^ v) * C 8 := by
      rw [← map_mul, pow_add]; norm_num
    linear_combination hE₁ + E₁ * hpow
  have hQ₂_eq : pal.imJ = C ((2 : ℤ) ^ v) * Q₂ := by
    dsimp [Q₂]
    have hpow : (C ((2 : ℤ) ^ (v + 3)) : Poly2Two) = C ((2 : ℤ) ^ v) * C 8 := by
      rw [← map_mul, pow_add]; norm_num
    linear_combination hE₂ + E₂ * hpow
  have hQ₁_mod8 : MvPolynomial.map (Int.castRingHom (ZMod 8)) Q₁ =
      C 3 * X 0 + C 7 * X 0 * X 1 := by
    dsimp [Q₁, R₁]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    have h8 : (Int.castRingHom (ZMod 8)) 8 = 0 := by decide
    have h3 : (Int.castRingHom (ZMod 8)) 3 = 3 := by decide
    have h7 : (Int.castRingHom (ZMod 8)) 7 = 7 := by decide
    rw [h8, h3, h7, map_zero, zero_mul, add_zero]
  have hQ₂_mod8 : MvPolynomial.map (Int.castRingHom (ZMod 8)) Q₂ =
      C 1 + C 7 * X 0 ^ 2 := by
    dsimp [Q₂, R₂]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, map_one]
    have h8 : (Int.castRingHom (ZMod 8)) 8 = 0 := by decide
    have h7 : (Int.castRingHom (ZMod 8)) 7 = 7 := by decide
    rw [h8, h7, map_zero, zero_mul, add_zero]
  let ι : ℤ →+* ℤ_[2] := Int.castRingHom ℤ_[2]
  let F₁ : MvPolynomial (Fin 2) ℤ_[2] := MvPolynomial.map ι Q₁
  let F₂ : MvPolynomial (Fin 2) ℤ_[2] := MvPolynomial.map ι Q₂
  have hcomp8 : (PadicInt.toZModPow (p := 2) 3).comp ι = Int.castRingHom (ZMod 8) :=
    RingHom.ext_int _ _
  have hmod8_eval : ∀ (P : Poly2Two) (t c : ℤ_[2]),
      PadicInt.toZModPow 3 (eval2 (MvPolynomial.map ι P) t c) =
        eval2 (MvPolynomial.map (Int.castRingHom (ZMod 8)) P)
          (PadicInt.toZModPow 3 t) (PadicInt.toZModPow 3 c) := by
    intro P t c
    dsimp [eval2]
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂, hcomp8]
    have hvec : (fun i ↦ PadicInt.toZModPow 3 (![t, c] i)) =
        ![PadicInt.toZModPow 3 t, PadicInt.toZModPow 3 c] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, ← MvPolynomial.eval_map]
  have h1_8 : PadicInt.toZModPow (p := 2) 3 1 = 1 := map_one _
  have h3_8 : PadicInt.toZModPow (p := 2) 3 3 = 3 := map_ofNat _ 3
  have hF₁_0 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ eval2 F₁ 1 3 := by
    rw [← toZModPow_eq_zero_iff_dvd, hmod8_eval, hQ₁_mod8]
    simp only [eval2_add, eval2_mul, eval2_C, eval2_X0, eval2_X1, h1_8, h3_8]
    decide
  have hF₂_0 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ eval2 F₂ 1 3 := by
    rw [← toZModPow_eq_zero_iff_dvd, hmod8_eval, hQ₂_mod8]
    simp only [eval2_add, eval2_mul, eval2_pow, eval2_C, eval2_X0, h1_8, h3_8]
    decide
  -- Show `det J(1, 3) ≡ 6 (mod 8)`, hence `det J(1, 3) = 2 * u₀` with `u₀` a unit in `ℤ_[2]`.
  have hJ_mod8 : PadicInt.toZModPow 3 (eval2 (jacobianDet F₁ F₂) 1 3) = 6 := by
    simp only [jacobianDet, F₁, F₂, MvPolynomial.pderiv_map, eval2_sub, eval2_mul, map_sub,
      map_mul, hmod8_eval]
    simp only [← MvPolynomial.pderiv_map, hQ₁_mod8, hQ₂_mod8]
    simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      eval2_add, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_X1, eval2_zero, eval2_one,
      eval2_two, h1_8, h3_8, Nat.cast_ofNat]
    decide
  have hJ_eq : ∃ u₀ : ℤ_[2]ˣ, eval2 (jacobianDet F₁ F₂) 1 3 = (2 : ℤ_[2]) ^ 1 * (u₀ : ℤ_[2]) := by
    have hdvd8 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ (eval2 (jacobianDet F₁ F₂) 1 3 - 6) := by
      rw [← toZModPow_eq_zero_iff_dvd, map_sub, hJ_mod8, map_ofNat, sub_self]
    obtain ⟨w, hw⟩ := hdvd8
    have hval : eval2 (jacobianDet F₁ F₂) 1 3 = (2 : ℤ_[2]) * (3 + 2 * (2 * w)) := by
      push_cast at hw; linear_combination hw
    have hu : IsUnit ((3 : ℤ_[2]) + 2 * (2 * w)) := by
      have h3u : IsUnit (3 : ℤ_[2]) := by
        rw [padicInt_isUnit_iff_toZMod_ne_zero, map_ofNat]; exact zmod2_three_ne_zero
      exact padicInt_isUnit_add_p_mul h3u (2 * w)
    obtain ⟨u₀, hu₀⟩ := hu
    exact ⟨u₀, by rw [pow_one, hu₀, hval]⟩
  obtain ⟨t, c, ht1, ht2, htdiff, _⟩ :=
    hensel_2d F₁ F₂ 1 3 1 3 (by omega) hF₁_0 hF₂_0 hJ_eq
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, zero_sub, dvd_neg] at htdiff
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ 3 - 1)) htdiff
    have hnu : ¬ IsUnit (1 : ℤ_[2]) :=
      PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd 1).mpr h1)
    exact hnu isUnit_one
  -- Evaluate `pal` at `(t, c) ∈ ℤ_[2]²` and apply the `SL₂^k(ℤ₂)` bridge.
  let ev : Poly2Two →+* ℤ_[2] := MvPolynomial.eval₂Hom ι ![t, c]
  have hev_eq : ∀ P : Poly2Two, ev P = eval2 (MvPolynomial.map ι P) t c := by
    intro P; simp [ev, eval2, MvPolynomial.eval_map]
  have h1 : ev 1 = 1 := map_one ev
  have ⟨hI_map, hJ_map⟩ := quatMap_palWord_imI_imJ ev
    (a := (1 : Poly2Two)) (c := X 1) (q := C (q : ℤ)) (t := X 0)
    (a' := (1 : ℤ_[2])) (c' := c) (q' := (q : ℤ_[2])) (t' := t)
    h1 (by simp [ev, MvPolynomial.eval₂Hom_X'])
    (by simp [ev, ι]) (by simp [ev, MvPolynomial.eval₂Hom_X'])
    a₀ (mid2Split h)
  have hI_zero : (palWord (uTilde 1 c (q : ℤ_[2]) t) (sTilde 1 c (q : ℤ_[2])) a₀
      (mid2Split h)).imI = 0 := by
    rw [← hI_map]
    change ev pal.imI = 0
    rw [hQ₁_eq, map_mul, hev_eq Q₁, ht1, mul_zero]
  have hJ_zero : (palWord (uTilde 1 c (q : ℤ_[2]) t) (sTilde 1 c (q : ℤ_[2])) a₀
      (mid2Split h)).imJ = 0 := by
    rw [← hJ_map]
    change ev pal.imJ = 0
    rw [hQ₂_eq, map_mul, hev_eq Q₂, ht2, mul_zero]
  have hq_cast : (q : ℤ_[2]) = (2 : ℤ_[2]) ^ K := by dsimp [q]; push_cast; rfl
  have hdu : IsUnit (1 - (q : ℤ_[2]) ^ 2 * t ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[2]) - (2 : ℤ_[2]) ^ (K * 2) * t ^ 2 =
      1 + (2 : ℤ_[2]) ^ (K * 2) * (-t ^ 2) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have hds : IsUnit (1 - c * (q : ℤ_[2]) ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[2]) - c * (2 : ℤ_[2]) ^ (K * 2) =
      1 + (2 : ℤ_[2]) ^ (K * 2) * (-c) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  exact exists_twoGen_sl2_not_uniqueProds_of_palWord (p := 2) (k := k)
    (Or.inr ⟨rfl, hk⟩) (q : ℤ_[2]) t c
    (by rw [hq_cast, ← pow_succ']; exact pow_dvd_pow 2 (by omega))
    (by rw [hq_cast]; exact mul_ne_zero two_ne_zero (pow_ne_zero K two_ne_zero))
    ht_ne hdu hds
    (by rw [hq_cast, ← pow_mul]; exact pow_dvd_pow 2 (by omega))
    a₀ ha₀_ge (mid2Split h) (mid2Split_ge_one h) (mid2Split_reverse h) hI_zero hJ_zero

/-- **Theorem 4 (Refutation of Craig-Linnell in `SL₂^k(ℤ₂)`).** -/
theorem sl2PadicGammaK_two_not_uniqueProds [Fact (Nat.Prime 2)] (k : ℕ) (hk : 2 ≤ k) :
    ¬ UniqueProds (SLnPadicGammaK 2 2 k) := by
  obtain ⟨u, s, hH⟩ := exists_twoGen_sl2PadicGammaK_two_not_uniqueProds k hk
  exact not_uniqueProds_of_injective (Subgroup.subtype _) Subtype.val_injective hH

/-- **Theorem 7 (2-generated torsion-free non-UP subgroup of `SL₂^k(ℤ_p)`).** -/
theorem exists_twoGen_subgroup_sl2PadicGammaK_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    ∃ u s : SLnPadicGammaK 2 p k,
      ¬ UniqueProds (Subgroup.closure ({u, s} : Set (SLnPadicGammaK 2 p k))) := by
  rcases hpk with ⟨hp2, hk1⟩ | ⟨rfl, hk2⟩
  · exact exists_twoGen_sl2PadicGammaK_odd_not_uniqueProds p k hp2 hk1
  · exact exists_twoGen_sl2PadicGammaK_two_not_uniqueProds k hk2

/-- **Theorem 5 (Refutation of Craig-Linnell in `SL_n^k(ℤ_p)` for all `n ≥ 2` and all `p`).** -/
theorem slnPadicGammaK_not_uniqueProds (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    ¬ UniqueProds (SLnPadicGammaK n p k) := by
  obtain ⟨u, s, hH⟩ := exists_twoGen_subgroup_sl2PadicGammaK_not_uniqueProds p k hpk
  have h2 : ¬ UniqueProds (SLnPadicGammaK 2 p k) :=
    not_uniqueProds_of_injective (Subgroup.subtype _) Subtype.val_injective hH
  exact not_uniqueProds_of_injective (sl2ToSLnEmbed n p k hn) (sl2ToSLnEmbed_injective n p k hn) h2

/-- **Corollary 6 (Non-diffuseness of `SL_n^k(ℤ_p)` for all `n ≥ 2` and all primes `p`).** -/
theorem slnPadicGammaK_not_diffuse (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    ¬ Collision.Diffuse (SLnPadicGammaK n p k) := by
  intro hdiff
  exact slnPadicGammaK_not_uniqueProds n p k hn hpk inferInstance

end TwoAdicSL2

section TwoAdicQuat

/-- **Theorem 10 (Refutation of Craig-Linnell in the non-split 2-adic quaternion pro-`2` group).** -/
theorem sl1QuatPadicGammaK_two_not_uniqueProds [Fact (Nat.Prime 2)] (k : ℕ) (hk : 2 ≤ k) :
    ¬ UniqueProds (SL1QuatPadicGammaK 2 k (-1 : ℤ_[2]) (-1 : ℤ_[2])) := by
  let K : ℕ := k + 2
  have hK4 : 4 ≤ K := by omega
  let q : ℕ := 2 ^ K
  let h : ℕ := 8 * q ^ 2
  have hh4 : 4 ≤ h := by
    have : 1 ≤ q := Nat.one_le_pow K 2 (by omega)
    dsimp [h]; nlinarith
  have h16_h : (16 : ℤ) ∣ (h : ℤ) := by
    have : 2 ^ 4 ∣ 8 * (2 ^ K) ^ 2 := by
      rw [← pow_mul, show 8 = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_dvd_pow 2 (by omega)
    exact_mod_cast this
  let a₀ : ℕ := 8 * h - 1
  have ha₀_ge : 1 ≤ a₀ := by omega
  let pal : QuaternionAlgebra Poly2Two (-1 : Poly2Two) 0 (X 1) :=
    palWord (uTilde (-1 : Poly2Two) (X 1) (C (q : ℤ)) (X 0))
      (sTilde (-1 : Poly2Two) (X 1) (C (q : ℤ))) a₀ (mid2Quat h)
  have hmod5 := palWord_wordMod5 (C (q : ℤ) : Poly2Two) (-1 : Poly2Two) (X 1) (X 0) a₀ (mid2Quat h)
  set st := accumState a₀ 0 0 0 0 (mid2Quat h)
  obtain ⟨hP_eq, hm_eq, hS1_eq, hS2c_eq, hSc_eq⟩ := accumState_mid2Quat h hh4
  let S₂c : ℤ := 16 * st.2.2.2.1 - 16 * ((st.1 + a₀ : ℕ) : ℤ) * st.2.2.1 +
    4 * (st.2.1 : ℤ) * ((st.1 + a₀ : ℕ) : ℤ) ^ 2
  let Sc : ℤ := st.2.2.2.2
  have hS2c_eq' : 3 * S₂c =
      16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 13 * (h : ℤ) + 6) := hS2c_eq
  have hSc_eq' : 3 * Sc =
      -4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 11 * (h : ℤ) + 6 := hSc_eq
  have hS2c_mod : (256 : ℤ) ∣ (S₂c - 32) := by
    obtain ⟨t, ht⟩ := h16_h
    have h3 : (256 : ℤ) ∣ (3 * (S₂c - 32)) := by
      have heq : 3 * (S₂c - 32) =
          16 * (2 * (h : ℤ) ^ 3 + 3 * (h : ℤ) ^ 2 + 13 * (h : ℤ)) := by
        linear_combination hS2c_eq'
      rw [heq, ht]
      exact ⟨2 * 256 * t ^ 3 + 48 * t ^ 2 + 13 * t, by ring⟩
    exact (by decide : IsCoprime (256 : ℤ) 3).dvd_of_dvd_mul_left h3
  have hSc_mod : (256 : ℤ) ∣ (16 * Sc - 32) := by
    obtain ⟨t, ht⟩ := h16_h
    have h3 : (256 : ℤ) ∣ (3 * (16 * Sc - 32)) := by
      have heq : 3 * (16 * Sc - 32) =
          16 * (-4 * (h : ℤ) ^ 3 - 3 * (h : ℤ) ^ 2 - 11 * (h : ℤ)) := by
        linear_combination 16 * hSc_eq'
      rw [heq, ht]
      exact ⟨-4 * 256 * t ^ 3 - 48 * t ^ 2 - 11 * t, by ring⟩
    exact (by decide : IsCoprime (256 : ℤ) 3).dvd_of_dvd_mul_left h3
  -- Directly factor `pal.imI = C (2^v) * Q₁` and `pal.imJ = C (2^v) * Q₂` in `Poly2Two`
  -- without constructing `ZMod (2 ^ (v + 3))`.
  let v := 3 * K + 5
  have hq_pow : ∀ n : ℕ, (C (q : ℤ) : Poly2Two) ^ n = C ((2 : ℤ) ^ (n * K)) := by
    intro n; rw [← map_pow]; congr 1; dsimp [q]; push_cast; rw [← pow_mul, mul_comm]
  have hq5_dvd : C ((2 : ℤ) ^ (v + 3)) ∣ ((C (q : ℤ) : Poly2Two) ^ 5) := by
    rw [hq_pow 5]
    exact map_dvd C (pow_dvd_pow (2 : ℤ) (by dsimp [v]; omega))
  have hnat_mul_dvd : ∀ (n : ℕ), 2 ^ 8 ∣ n →
      C ((2 : ℤ) ^ (v + 3)) ∣ ((n : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) := by
    intro n ⟨c, hc⟩
    rw [hq_pow 3, show (n : Poly2Two) = C (n : ℤ) by rw [map_natCast], ← map_mul]
    apply map_dvd C
    rw [hc, Nat.cast_mul, Nat.cast_pow, show v + 3 = 8 + 3 * K by dsimp [v]; omega, pow_add]
    exact ⟨(c : ℤ), by push_cast; ring⟩
  have hP_val : st.1 + a₀ = 18 * h := hP_eq
  have hm_val : st.2.1 = 2 * h := hm_eq
  have hdvd_2P : 2 ^ 8 ∣ (2 * (st.1 + a₀)) := by
    rw [hP_val]; dsimp [h, q]
    have : 2 * (18 * (8 * (2 ^ K) ^ 2)) = 9 * 2 ^ (2 * K + 5) := by
      rw [← pow_mul]; ring
    rw [this]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 8 ≤ 2 * K + 5)) 9
  have hdvd_m : 2 ^ 9 ∣ st.2.1 := by
    rw [hm_val]; dsimp [h, q]
    have : 2 * (8 * (2 ^ K) ^ 2) = 2 ^ (2 * K + 4) := by rw [← pow_mul]; ring
    rw [this]
    exact pow_dvd_pow 2 (by omega : 9 ≤ 2 * K + 4)
  let R₁ : Poly2Two := X 0 + X 0 * X 1
  have hI_div : C ((2 : ℤ) ^ (v + 3)) ∣ (pal.imI - C ((2 : ℤ) ^ v) * R₁) := by
    obtain ⟨u, hu⟩ := hmod5.himI
    obtain ⟨w, hw⟩ := hSc_mod
    have hSc_eq'' : 16 * Sc = 32 + 256 * w := by linear_combination hw
    have hB : 2 * ((st.1 + a₀ : ℕ) : Poly2Two) * X 0 * C (q : ℤ) -
        C ((2 : ℤ) ^ v) * X 0 = C ((2 : ℤ) ^ (v + 3)) * X 0 := by
      rw [hP_val]
      have h1 : (2 : Poly2Two) * ((18 * h : ℕ) : Poly2Two) * C (q : ℤ) -
          C ((2 : ℤ) ^ v) = C ((2 : ℤ) ^ (v + 3)) := by
        dsimp [h, q, v]
        rw [show (2 : Poly2Two) = C 2 by rw [map_ofNat],
          show ((18 * (8 * (2 ^ K) ^ 2) : ℕ) : Poly2Two) =
            C ((18 * (8 * (2 ^ K) ^ 2) : ℕ) : ℤ) by rw [map_natCast],
          ← map_mul, ← map_mul, ← map_sub]
        apply congrArg C; push_cast
        rw [pow_add (2 : ℤ) (3 * K + 5) 3, pow_add (2 : ℤ) (3 * K) 5, mul_comm 3 K, pow_mul]; ring
      linear_combination X 0 * h1
    have ht1 : C ((2 : ℤ) ^ (v + 3)) ∣
        ((Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * (-1) * X 0 ^ 3 *
          (C (q : ℤ) : Poly2Two) ^ 3) := by
      rw [show (Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * (-1) * X 0 ^ 3 *
          (C (q : ℤ) : Poly2Two) ^ 3 =
          ((Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) *
            (-X 0 ^ 3) by ring]
      exact dvd_mul_of_dvd_left (hnat_mul_dvd _ (two_pow_dvd_choose_three (by omega) hdvd_2P)) _
    have ht2 : C ((2 : ℤ) ^ (v + 3)) ∣
        (2 * ((st.1 + a₀ : ℕ) : Poly2Two) * (Nat.choose (2 * st.2.1) 2 : Poly2Two) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3) := by
      have hdvd2m : 2 ^ 8 ∣ Nat.choose (2 * st.2.1) 2 :=
        two_pow_dvd_choose_two (by omega) (dvd_trans hdvd_m (dvd_mul_left _ 2))
      rw [show 2 * ((st.1 + a₀ : ℕ) : Poly2Two) * (Nat.choose (2 * st.2.1) 2 : Poly2Two) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3 =
          ((Nat.choose (2 * st.2.1) 2 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) *
            (2 * ((st.1 + a₀ : ℕ) : Poly2Two) * X 1 * X 0) by ring]
      exact dvd_mul_of_dvd_left (hnat_mul_dvd _ hdvd2m) _
    have ht3 : 16 * (Sc : Poly2Two) * X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3 -
        C ((2 : ℤ) ^ v) * (X 0 * X 1) =
        C ((2 : ℤ) ^ (v + 3)) * (C w * (X 0 * X 1)) := by
      rw [hq_pow 3]
      have h16 : (16 : Poly2Two) * (Sc : Poly2Two) = C (16 * Sc) := by simp [map_mul]
      rw [h16, hSc_eq'']
      have hC : (C (32 + 256 * w) : Poly2Two) * C ((2 : ℤ) ^ (3 * K)) -
          C ((2 : ℤ) ^ v) = C ((2 : ℤ) ^ (v + 3)) * C w := by
        rw [← map_mul, ← map_mul, ← map_sub]
        apply congrArg C; dsimp [v]
        rw [pow_add (2 : ℤ) (3 * K + 5) 3, pow_add (2 : ℤ) (3 * K) 5]; ring
      linear_combination X 0 * X 1 * hC
    have hdecomp : pal.imI - C ((2 : ℤ) ^ v) * R₁ =
        (C (q : ℤ) : Poly2Two) ^ 5 * u +
        C ((2 : ℤ) ^ (v + 3)) * X 0 +
        (Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Two) * (-1) * X 0 ^ 3 * (C (q : ℤ) : Poly2Two) ^ 3 +
        2 * ((st.1 + a₀ : ℕ) : Poly2Two) * (Nat.choose (2 * st.2.1) 2 : Poly2Two) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Two) ^ 3 +
        C ((2 : ℤ) ^ (v + 3)) * (C w * (X 0 * X 1)) := by
      dsimp [R₁, Sc]
      linear_combination hu + hB + ht3
    rw [hdecomp]
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hq5_dvd u)
      (dvd_mul_right _ _)) ht1) ht2) (dvd_mul_right _ _)
  let R₂ : Poly2Two := C 1 - X 0 ^ 2
  have hJ_div : C ((2 : ℤ) ^ (v + 3)) ∣ (pal.imJ - C ((2 : ℤ) ^ v) * R₂) := by
    obtain ⟨u, hu⟩ := hmod5.himJ
    obtain ⟨w, hw⟩ := hS2c_mod
    have hS2c_eq'' : S₂c = 32 + 256 * w := by linear_combination hw
    have hC : 2 * ((st.2.1 : ℕ) : Poly2Two) * C (q : ℤ) = C ((2 : ℤ) ^ v) := by
      rw [hm_val]; dsimp [h, q, v]
      rw [show (2 : Poly2Two) = C 2 by rw [map_ofNat],
        show ((2 * (8 * (2 ^ K) ^ 2) : ℕ) : Poly2Two) =
          C ((2 * (8 * (2 ^ K) ^ 2) : ℕ) : ℤ) by rw [map_natCast],
        ← map_mul, ← map_mul]
      apply congrArg C; push_cast
      rw [pow_add (2 : ℤ) (3 * K) 5, mul_comm 3 K, pow_mul]; ring
    have ht_mP : C ((2 : ℤ) ^ (v + 3)) ∣
        ((2 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two)) *
          (C (q : ℤ) : Poly2Two) ^ 3) := by
      have hdvd : 2 ^ 8 ∣ (2 * st.2.1 * (st.1 + a₀)) :=
        dvd_trans (pow_dvd_pow 2 (by omega : 8 ≤ 9))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_m 2) _)
      rw [show (2 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two)) =
        ((2 * st.2.1 * (st.1 + a₀) : ℕ) : Poly2Two) by push_cast; ring]
      exact hnat_mul_dvd _ hdvd
    have ht_ch3 : C ((2 : ℤ) ^ (v + 3)) ∣
        ((Nat.choose (2 * st.2.1) 3 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) :=
      hnat_mul_dvd _ (dvd_trans (pow_dvd_pow 2 (by omega : 8 ≤ 9))
        (two_pow_dvd_choose_three (by omega) (dvd_trans hdvd_m (dvd_mul_left _ 2))))
    have ht_S2c : C S₂c * X 0 ^ 2 * (C (q : ℤ) : Poly2Two) ^ 3 -
        C ((2 : ℤ) ^ v) * X 0 ^ 2 = C ((2 : ℤ) ^ (v + 3)) * (C w * X 0 ^ 2) := by
      rw [hq_pow 3, hS2c_eq'']
      have hC' : (C (32 + 256 * w) : Poly2Two) * C ((2 : ℤ) ^ (3 * K)) -
          C ((2 : ℤ) ^ v) = C ((2 : ℤ) ^ (v + 3)) * C w := by
        rw [← map_mul, ← map_mul, ← map_sub]
        apply congrArg C; dsimp [v]
        rw [pow_add (2 : ℤ) (3 * K + 5) 3, pow_add (2 : ℤ) (3 * K) 5]; ring
      linear_combination X 0 ^ 2 * hC'
    have hS2c_poly : C S₂c = (16 * (st.2.2.2.1 : Poly2Two) -
        16 * ((st.1 + a₀ : ℕ) : Poly2Two) * (st.2.2.1 : Poly2Two) +
        4 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two) ^ 2 : Poly2Two) := by
      dsimp only [S₂c]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, eq_intCast]
    have hdecomp : pal.imJ - C ((2 : ℤ) ^ v) * R₂ =
        (C (q : ℤ) : Poly2Two) ^ 5 * u -
        C ((2 : ℤ) ^ (v + 3)) * (C w * X 0 ^ 2) +
        X 0 ^ 2 * ((2 * (st.2.1 : Poly2Two) * ((st.1 + a₀ : ℕ) : Poly2Two)) *
          (C (q : ℤ) : Poly2Two) ^ 3) +
        X 1 * ((Nat.choose (2 * st.2.1) 3 : Poly2Two) * (C (q : ℤ) : Poly2Two) ^ 3) := by
      dsimp [R₂]
      linear_combination hu + hC - ht_S2c + X 0 ^ 2 * (C (q : ℤ) : Poly2Two) ^ 3 * hS2c_poly
    rw [hdecomp]
    exact dvd_add (dvd_add (dvd_sub (dvd_mul_of_dvd_left hq5_dvd u) (dvd_mul_right _ _))
      (dvd_mul_of_dvd_right ht_mP _)) (dvd_mul_of_dvd_right ht_ch3 _)
  -- Obtain exact polynomials `Q₁, Q₂ : Poly2Two` with `pal.imI = C (2^v) * Q₁`, `pal.imJ = C (2^v) * Q₂`,
  -- and exact mod-8 reductions `Q₁ ≡ R₁`, `Q₂ ≡ R₂ (mod 8)`.
  obtain ⟨E₁, hE₁⟩ := hI_div
  obtain ⟨E₂, hE₂⟩ := hJ_div
  let Q₁ : Poly2Two := R₁ + C 8 * E₁
  let Q₂ : Poly2Two := R₂ + C 8 * E₂
  have hQ₁_eq : pal.imI = C ((2 : ℤ) ^ v) * Q₁ := by
    dsimp [Q₁]
    have hpow : (C ((2 : ℤ) ^ (v + 3)) : Poly2Two) = C ((2 : ℤ) ^ v) * C 8 := by
      rw [← map_mul, pow_add]; norm_num
    linear_combination hE₁ + E₁ * hpow
  have hQ₂_eq : pal.imJ = C ((2 : ℤ) ^ v) * Q₂ := by
    dsimp [Q₂]
    have hpow : (C ((2 : ℤ) ^ (v + 3)) : Poly2Two) = C ((2 : ℤ) ^ v) * C 8 := by
      rw [← map_mul, pow_add]; norm_num
    linear_combination hE₂ + E₂ * hpow
  have hQ₁_mod8 : MvPolynomial.map (Int.castRingHom (ZMod 8)) Q₁ = X 0 + X 0 * X 1 := by
    dsimp [Q₁, R₁]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    have h8 : (Int.castRingHom (ZMod 8)) 8 = 0 := by decide
    rw [h8, map_zero, zero_mul, add_zero]
  have hQ₂_mod8 : MvPolynomial.map (Int.castRingHom (ZMod 8)) Q₂ = C 1 - X 0 ^ 2 := by
    dsimp [Q₂, R₂]
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, map_one]
    have h8 : (Int.castRingHom (ZMod 8)) 8 = 0 := by decide
    rw [h8, map_zero, zero_mul, add_zero]
  let ι : ℤ →+* ℤ_[2] := Int.castRingHom ℤ_[2]
  let F₁ : MvPolynomial (Fin 2) ℤ_[2] := MvPolynomial.map ι Q₁
  let F₂ : MvPolynomial (Fin 2) ℤ_[2] := MvPolynomial.map ι Q₂
  have hcomp8 : (PadicInt.toZModPow (p := 2) 3).comp ι = Int.castRingHom (ZMod 8) :=
    RingHom.ext_int _ _
  have hmod8_eval : ∀ (P : Poly2Two) (t c : ℤ_[2]),
      PadicInt.toZModPow 3 (eval2 (MvPolynomial.map ι P) t c) =
        eval2 (MvPolynomial.map (Int.castRingHom (ZMod 8)) P)
          (PadicInt.toZModPow 3 t) (PadicInt.toZModPow 3 c) := by
    intro P t c
    dsimp [eval2]
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂, hcomp8]
    have hvec : (fun i ↦ PadicInt.toZModPow 3 (![t, c] i)) =
        ![PadicInt.toZModPow 3 t, PadicInt.toZModPow 3 c] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, ← MvPolynomial.eval_map]
  have h1_8 : PadicInt.toZModPow (p := 2) 3 1 = 1 := map_one _
  have h7_8 : PadicInt.toZModPow (p := 2) 3 7 = 7 := map_ofNat _ 7
  have hF₁_0 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ eval2 F₁ 1 7 := by
    rw [← toZModPow_eq_zero_iff_dvd, hmod8_eval, hQ₁_mod8]
    simp only [eval2_add, eval2_mul, eval2_X0, eval2_X1, h1_8, h7_8]
    decide
  have hF₂_0 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ eval2 F₂ 1 7 := by
    rw [← toZModPow_eq_zero_iff_dvd, hmod8_eval, hQ₂_mod8]
    simp only [eval2_sub, eval2_pow, eval2_C, eval2_X0, h1_8, h7_8]
    decide
  have hJ_mod8 : PadicInt.toZModPow 3 (eval2 (jacobianDet F₁ F₂) 1 7) = 2 := by
    simp only [jacobianDet, F₁, F₂, MvPolynomial.pderiv_map, eval2_sub, eval2_mul, map_sub,
      map_mul, hmod8_eval]
    simp only [← MvPolynomial.pderiv_map, hQ₁_mod8, hQ₂_mod8]
    simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      eval2_add, eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_X1, eval2_zero,
      eval2_one, eval2_two, h1_8, h7_8, Nat.cast_ofNat]
    decide
  have hJ_eq : ∃ u₀ : ℤ_[2]ˣ, eval2 (jacobianDet F₁ F₂) 1 7 = (2 : ℤ_[2]) ^ 1 * (u₀ : ℤ_[2]) := by
    have hdvd8 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ (eval2 (jacobianDet F₁ F₂) 1 7 - 2) := by
      rw [← toZModPow_eq_zero_iff_dvd, map_sub, hJ_mod8, map_ofNat, sub_self]
    obtain ⟨w, hw⟩ := hdvd8
    have hval : eval2 (jacobianDet F₁ F₂) 1 7 = (2 : ℤ_[2]) * (1 + 2 * (2 * w)) := by
      push_cast at hw; linear_combination hw
    obtain ⟨u₀, hu₀⟩ := padicInt_isUnit_add_p_mul (p := 2) isUnit_one (2 * w)
    exact ⟨u₀, by rw [pow_one, hu₀, hval]; push_cast; ring⟩
  obtain ⟨t, c, ht1, ht2, htdiff, _⟩ :=
    hensel_2d F₁ F₂ 1 7 1 3 (by omega) hF₁_0 hF₂_0 hJ_eq
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, zero_sub, dvd_neg] at htdiff
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ 3 - 1)) htdiff
    exact (PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd 1).mpr h1)) isUnit_one
  -- From `eval2 F₁ t c = 0` and `t ≡ 1 (mod 4)`, deduce `1 + c ≡ 0 (mod 8)` and lift `x = √(-c)`.
  have h1c_dvd8 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ (1 + c) := by
    rw [← toZModPow_eq_zero_iff_dvd]
    have h0 := congrArg (PadicInt.toZModPow 3) ht1
    rw [map_zero, hmod8_eval, hQ₁_mod8] at h0
    simp only [eval2_add, eval2_mul, eval2_X0, eval2_X1] at h0
    have ht_odd : IsUnit (PadicInt.toZModPow 3 t) := by
      have h2t : (2 : ℤ_[2]) ∣ (t - 1) := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ 3 - 1)) htdiff
      obtain ⟨w, hw⟩ := h2t
      have ht_u : IsUnit t := by
        rw [show t = 1 + 2 * w by linear_combination hw]
        exact padicInt_isUnit_add_p_mul isUnit_one w
      exact ht_u.map (PadicInt.toZModPow 3)
    have hmul0 : PadicInt.toZModPow 3 t * (1 + PadicInt.toZModPow 3 c) = 0 := by
      linear_combination h0
    rw [map_add, map_one]
    have hmul' := congrArg (((ht_odd.unit⁻¹ : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)) * ·) hmul0
    simpa [← mul_assoc] using hmul'
  -- Lift `x² = -c` using `hensel_2d` on `(X 0 ^ 2 + C c, X 1)` at `(1, 0)` with `r = 1, s = 3`.
  let G₁ : MvPolynomial (Fin 2) ℤ_[2] := X 0 ^ 2 + C c
  let G₂ : MvPolynomial (Fin 2) ℤ_[2] := X 1
  have hG₁_0 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ eval2 G₁ 1 0 := by
    simpa [G₁] using h1c_dvd8
  have hG₂_0 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ eval2 G₂ 1 0 := by
    simp [G₂]
  have hJG : ∃ u₀ : ℤ_[2]ˣ, eval2 (jacobianDet G₁ G₂) 1 0 = ((2 : ℕ) : ℤ_[2]) ^ 1 * (u₀ : ℤ_[2]) := by
    refine ⟨1, ?_⟩
    simp only [jacobianDet, G₁, G₂, map_add, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      eval2_sub, eval2_add, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_zero,
      eval2_one, eval2_two, Nat.cast_ofNat, Units.val_one]
    norm_num
  obtain ⟨x, _, hx_sq, _, hxdiff, _⟩ :=
    hensel_2d G₁ G₂ 1 0 1 3 (by omega) hG₁_0 hG₂_0 hJG
  have hc_eq : c = (-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2) := by
    simp only [G₁, eval2_add, eval2_pow, eval2_X0, eval2_C] at hx_sq
    linear_combination hx_sq
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_sub, dvd_neg] at hxdiff
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ 3 - 1)) hxdiff
    exact (PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd 1).mpr h1)) isUnit_one
  have hxy_ne : x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 hx_ne
  -- Evaluate `pal` at `(t, c)` and apply the quaternion bridge!
  let ev : Poly2Two →+* ℤ_[2] := MvPolynomial.eval₂Hom ι ![t, c]
  have hev_eq : ∀ P : Poly2Two, ev P = eval2 (MvPolynomial.map ι P) t c := by
    intro P; simp [ev, eval2, MvPolynomial.eval_map]
  have ⟨hI_map, hJ_map⟩ := quatMap_palWord_imI_imJ ev
    (a := (-1 : Poly2Two)) (c := X 1) (q := C (q : ℤ)) (t := X 0)
    (a' := (-1 : ℤ_[2])) (c' := c) (q' := (q : ℤ_[2])) (t' := t)
    (by rw [map_neg, map_one]) (by simp [ev, MvPolynomial.eval₂Hom_X'])
    (by simp [ev, ι]) (by simp [ev, MvPolynomial.eval₂Hom_X'])
    a₀ (mid2Quat h)
  have hI_zero : (palWord (uTilde (-1 : ℤ_[2]) ((-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2))
      (q : ℤ_[2]) t)
      (sTilde (-1 : ℤ_[2]) ((-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2)) (q : ℤ_[2]))
      a₀ (mid2Quat h)).imI = 0 := by
    rw [← hc_eq, ← hI_map]
    change ev pal.imI = 0
    rw [hQ₁_eq, map_mul, hev_eq Q₁, ht1, mul_zero]
  have hJ_zero : (palWord (uTilde (-1 : ℤ_[2]) ((-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2))
      (q : ℤ_[2]) t)
      (sTilde (-1 : ℤ_[2]) ((-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2)) (q : ℤ_[2]))
      a₀ (mid2Quat h)).imJ = 0 := by
    rw [← hc_eq, ← hJ_map]
    change ev pal.imJ = 0
    rw [hQ₂_eq, map_mul, hev_eq Q₂, ht2, mul_zero]
  have hq_cast : (q : ℤ_[2]) = (2 : ℤ_[2]) ^ K := by dsimp [q]; push_cast; rfl
  have hdu : IsUnit (1 - (-1 : ℤ_[2]) * (q : ℤ_[2]) ^ 2 * t ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[2]) - (-1 : ℤ_[2]) * (2 : ℤ_[2]) ^ (K * 2) * t ^ 2 =
      1 + (2 : ℤ_[2]) ^ (K * 2) * t ^ 2 by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have hds : IsUnit (1 - (-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2) * (q : ℤ_[2]) ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[2]) - (-1 : ℤ_[2]) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2) *
      (2 : ℤ_[2]) ^ (K * 2) =
      1 + (2 : ℤ_[2]) ^ (K * 2) * (x ^ 2 - (-1 : ℤ_[2]) * 0 ^ 2) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  exact sl1Quat_not_uniqueProds_of_palWord (p := 2) (k := k) (Or.inr ⟨rfl, hk⟩)
    (-1 : ℤ_[2]) (-1 : ℤ_[2]) (q : ℤ_[2]) t x 0
    (by rw [hq_cast, ← pow_succ']; exact pow_dvd_pow 2 (by omega))
    (by rw [hq_cast]; exact mul_ne_zero two_ne_zero (pow_ne_zero K two_ne_zero))
    ht_ne hxy_ne hdu hds
    (by rw [hq_cast, ← pow_mul]; exact pow_dvd_pow 2 (by omega))
    a₀ ha₀_ge (mid2Quat h) (mid2Quat_ge_one h) (mid2Quat_reverse h) hI_zero hJ_zero

/-- **Corollary 11b (Non-diffuseness of the non-split 2-adic quaternion pro-`2` group).** -/
theorem sl1QuatPadicGammaK_two_not_diffuse [Fact (Nat.Prime 2)] (k : ℕ) (hk : 2 ≤ k) :
    ¬ Collision.Diffuse (SL1QuatPadicGammaK 2 k (-1 : ℤ_[2]) (-1 : ℤ_[2])) := by
  intro hdiff
  exact sl1QuatPadicGammaK_two_not_uniqueProds k hk inferInstance

end TwoAdicQuat

end Collision.Uniform.Proof
end
