module

public import Order.Uniform.Statement
public import Order.Uniform.Hensel2D
public import Order.Uniform.Mod5Engine
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Universal Odd-`p` Refutation in `SL₂^k(ℤ_p)` and Block Embedding into `SL_n^k(ℤ_p)`

We prove:
- The closed-form moment computation for the universal odd-`p` palindrome
  `midOdd r = [1, 1, 1, 3] ++ List.replicate (2 * r - 8) 1 ++ [3, 1, 1, 1]` (`r ≥ 4`) for
  arbitrary `a₀ : ℕ` (shared with the non-split division quaternion family `SL₁^{2k}(𝒪_{D_p})`).
- Theorem 3 (`sl2PadicGammaK_odd_not_uniqueProds`) and its 2-generated strengthening
  (`exists_twoGen_sl2PadicGammaK_odd_not_uniqueProds`).
- Corollary 8a (`sl2PadicGamma1_five_not_uniqueProds`).
- The injective block embedding `SL₂^k(ℤ_p) ↪ SL_n^k(ℤ_p)` for all `n ≥ 2` and all primes `p`.
-/

@[expose] public section

namespace Collision.Uniform.Proof

open MvPolynomial

section UniversalOddMoments

/-- Universal odd-`p` palindromic middle gap list of length `2 * r` (`r ≥ 4`). -/
def midOdd (r : ℕ) : List ℕ :=
  [1, 1, 1, 3] ++ List.replicate (2 * r - 8) 1 ++ [3, 1, 1, 1]

theorem midOdd_reverse (r : ℕ) : (midOdd r).reverse = midOdd r := by
  simp [midOdd, List.reverse_append, List.reverse_replicate]

theorem midOdd_ge_one (r : ℕ) : ∀ g ∈ midOdd r, 1 ≤ g := by
  intro g hg
  simp only [midOdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hg
  rcases hg with ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl | rfl | rfl) <;> omega

/-- Splitting `accumState` across list concatenation: note that `accumState` processes every gap
plus a final `s` at the end, so we use an auxiliary `stepState` that processes a list of `(s, u^g)`
steps without the trailing `s`. -/
def stepState : ℕ → ℕ → ℤ → ℤ → ℤ → List ℕ → ℕ × ℕ × ℤ × ℤ × ℤ
  | x, k, S₁, S₂, Sc, [] => (x, k, S₁, S₂, Sc)
  | x, k, S₁, S₂, Sc, g :: rest =>
      stepState (x + g) (k + 1) (S₁ + x) (S₂ + (x : ℤ) ^ 2) (Sc + (S₁ - (k : ℤ) * (x : ℤ))) rest

theorem accumState_eq_stepState (x k : ℕ) (S₁ S₂ Sc : ℤ) (l : List ℕ) :
    accumState x k S₁ S₂ Sc l =
      let st := stepState x k S₁ S₂ Sc l
      (st.1, st.2.1 + 1, st.2.2.1 + st.1, st.2.2.2.1 + (st.1 : ℤ) ^ 2,
        st.2.2.2.2 + (st.2.2.1 - (st.2.1 : ℤ) * (st.1 : ℤ))) := by
  induction l generalizing x k S₁ S₂ Sc with
  | nil => rfl
  | cons g rest ih =>
    simp only [accumState, stepState]
    exact ih (x + g) (k + 1) (S₁ + x) (S₂ + (x : ℤ) ^ 2) (Sc + (S₁ - (k : ℤ) * (x : ℤ)))

theorem stepState_append (x k : ℕ) (S₁ S₂ Sc : ℤ) (l₁ l₂ : List ℕ) :
    stepState x k S₁ S₂ Sc (l₁ ++ l₂) =
      let st := stepState x k S₁ S₂ Sc l₁
      stepState st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 l₂ := by
  induction l₁ generalizing x k S₁ S₂ Sc with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.cons_append, stepState]
    exact ih _ _ _ _ _

/-- Closed-form polynomial evolution of `stepState` along `List.replicate n 1`. -/
theorem stepState_replicate_one (x k : ℕ) (S₁ S₂ Sc : ℤ) (n : ℕ) :
    let st := stepState x k S₁ S₂ Sc (List.replicate n 1)
    st.1 = x + n ∧
    st.2.1 = k + n ∧
    2 * st.2.2.1 = 2 * S₁ + 2 * (n : ℤ) * x + (n : ℤ) * ((n : ℤ) - 1) ∧
    6 * st.2.2.2.1 = 6 * S₂ + 6 * (n : ℤ) * (x : ℤ) ^ 2 +
      6 * (n : ℤ) * ((n : ℤ) - 1) * x + (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) ∧
    6 * st.2.2.2.2 = 6 * Sc + 6 * (n : ℤ) * S₁ - 6 * (n : ℤ) * (k : ℤ) * x -
      3 * (n : ℤ) * ((n : ℤ) - 1) * (k : ℤ) - (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
  induction n generalizing x k S₁ S₂ Sc with
  | zero =>
    simp [stepState]
  | succ n ih =>
    simp only [List.replicate_succ, stepState]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (x + 1) (k + 1) (S₁ + x) (S₂ + (x : ℤ) ^ 2)
      (Sc + (S₁ - (k : ℤ) * (x : ℤ)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · push_cast at h3 ⊢; linear_combination h3
    · push_cast at h4 ⊢; linear_combination h4
    · push_cast at h5 ⊢; linear_combination h5

/-- Exact closed-form moments of `accumState a₀ 0 0 0 0 (midOdd r)` for any `a₀ : ℕ` and `r ≥ 4`. -/
theorem accumState_midOdd (a₀ r : ℕ) (hr : 4 ≤ r) :
    let st := accumState a₀ 0 0 0 0 (midOdd r)
    let P : ℕ := st.1 + a₀
    let m : ℕ := st.2.1
    let S₁ : ℤ := st.2.2.1
    let S₂ : ℤ := st.2.2.2.1
    let Sc : ℤ := st.2.2.2.2
    P = 2 * a₀ + 2 * r + 4 ∧
    m = 2 * r + 1 ∧
    2 * S₁ = (m : ℤ) * (P : ℤ) ∧
    3 * (16 * S₂ - 16 * (P : ℤ) * S₁ + 4 * (m : ℤ) * (P : ℤ) ^ 2) =
      16 * ((r : ℤ) * ((r : ℤ) + 1) * (2 * (r : ℤ) + 1) + 96 * (r : ℤ) - 48) ∧
    3 * Sc = -2 * (r : ℤ) * ((r : ℤ) + 1) * (2 * (r : ℤ) + 1) - 96 * (r : ℤ) + 144 := by
  dsimp only [midOdd]
  rw [accumState_eq_stepState, stepState_append, stepState_append]
  -- Evaluate the first 4 steps `[1, 1, 1, 3]` explicitly.
  set st1 := stepState a₀ 0 0 0 0 [1, 1, 1, 3] with hst1_def
  -- Evaluate the middle `List.replicate (2 * r - 8) 1` using `stepState_replicate_one`.
  set st2 := stepState st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    (List.replicate (2 * r - 8) 1) with hst2_def
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ :=
    stepState_replicate_one st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2 (2 * r - 8)
  -- Express `st1` coordinates explicitly in terms of `a₀`.
  have h1_x : st1.1 = a₀ + 6 := by simp [hst1_def, stepState]
  have h1_k : st1.2.1 = 4 := by simp [hst1_def, stepState]
  have h1_S1 : st1.2.2.1 = 4 * (a₀ : ℤ) + 6 := by simp [hst1_def, stepState]; ring
  have h1_S2 : st1.2.2.2.1 = 4 * (a₀ : ℤ) ^ 2 + 12 * (a₀ : ℤ) + 14 := by
    simp [hst1_def, stepState]; ring
  have h1_Sc : st1.2.2.2.2 = -10 := by simp [hst1_def, stepState]; ring
  have hn_cast : ((2 * r - 8 : ℕ) : ℤ) = 2 * (r : ℤ) - 8 := by omega
  have h2_x : st2.1 = a₀ + 2 * r - 2 := by
    change (stepState st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
      (List.replicate (2 * r - 8) 1)).1 = _
    omega
  have h2_k : st2.2.1 = 2 * r - 4 := by
    change (stepState st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
      (List.replicate (2 * r - 8) 1)).2.1 = _
    omega
  have h2_S1 : 2 * st2.2.2.1 = 2 * (4 * (a₀ : ℤ) + 6) +
      2 * (2 * (r : ℤ) - 8) * (a₀ + 6 : ℤ) + (2 * (r : ℤ) - 8) * (2 * (r : ℤ) - 9) := by
    change 2 * (stepState _ _ _ _ _ _).2.2.1 = _
    rw [hr3, h1_x, h1_S1, hn_cast]; push_cast; ring
  have h2_S2 : 6 * st2.2.2.2.1 = 6 * (4 * (a₀ : ℤ) ^ 2 + 12 * (a₀ : ℤ) + 14) +
      6 * (2 * (r : ℤ) - 8) * ((a₀ : ℤ) + 6) ^ 2 +
      6 * (2 * (r : ℤ) - 8) * (2 * (r : ℤ) - 9) * ((a₀ : ℤ) + 6) +
      (2 * (r : ℤ) - 8) * (2 * (r : ℤ) - 9) * (4 * (r : ℤ) - 17) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.1 = _
    rw [hr4, h1_x, h1_S2, hn_cast]; push_cast; ring
  have h2_Sc : 6 * st2.2.2.2.2 = 6 * (-10) + 6 * (2 * (r : ℤ) - 8) * (4 * (a₀ : ℤ) + 6) -
      6 * (2 * (r : ℤ) - 8) * 4 * ((a₀ : ℤ) + 6) -
      3 * (2 * (r : ℤ) - 8) * (2 * (r : ℤ) - 9) * 4 -
      (2 * (r : ℤ) - 8) * (2 * (r : ℤ) - 9) * (2 * (r : ℤ) - 7) := by
    change 6 * (stepState _ _ _ _ _ _).2.2.2.2 = _
    rw [hr5, h1_x, h1_k, h1_S1, h1_Sc, hn_cast]; push_cast; ring
  -- Evaluate the final 4 steps `[3, 1, 1, 1]` and the trailing `s` explicitly.
  have h2_x_z : (st2.1 : ℤ) = (a₀ : ℤ) + 2 * (r : ℤ) - 2 := by omega
  have h2_k_z : (st2.2.1 : ℤ) = 2 * (r : ℤ) - 4 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [stepState]; omega
  · simp only [stepState]; omega
  · simp only [stepState]; push_cast
    rw [h2_x_z, h2_k_z]
    linear_combination h2_S1
  · simp only [stepState]
    have hP_z : ((st2.1 + 3 + 1 + 1 + 1 + a₀ : ℕ) : ℤ) = 2 * (a₀ : ℤ) + 2 * (r : ℤ) + 4 := by
      omega
    have hm_z : ((st2.2.1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 1 := by omega
    -- Clear denominators by multiplying by 2 and using `h2_S1, h2_S2, h2_x_z, h2_k_z`.
    have hmul2 : 2 * (3 * (16 * (st2.2.2.2.1 + (st2.1 : ℤ) ^ 2 + ((st2.1 + 3 : ℕ) : ℤ) ^ 2 +
        ((st2.1 + 3 + 1 : ℕ) : ℤ) ^ 2 + ((st2.1 + 3 + 1 + 1 : ℕ) : ℤ) ^ 2 +
        ((st2.1 + 3 + 1 + 1 + 1 : ℕ) : ℤ) ^ 2) -
        16 * ((st2.1 + 3 + 1 + 1 + 1 + a₀ : ℕ) : ℤ) *
          (st2.2.2.1 + (st2.1 : ℤ) + ((st2.1 + 3 : ℕ) : ℤ) + ((st2.1 + 3 + 1 : ℕ) : ℤ) +
            ((st2.1 + 3 + 1 + 1 : ℕ) : ℤ) + ((st2.1 + 3 + 1 + 1 + 1 : ℕ) : ℤ)) +
        4 * ((st2.2.1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) *
          ((st2.1 + 3 + 1 + 1 + 1 + a₀ : ℕ) : ℤ) ^ 2)) =
        2 * (16 * ((r : ℤ) * ((r : ℤ) + 1) * (2 * (r : ℤ) + 1) + 96 * (r : ℤ) - 48)) := by
      rw [hP_z, hm_z]
      push_cast
      rw [h2_x_z]
      linear_combination 16 * h2_S2 - 48 * (2 * (a₀ : ℤ) + 2 * (r : ℤ) + 4) * h2_S1
    linarith
  · simp only [stepState]
    have hmul2 : 2 * (3 * (st2.2.2.2.2 + (st2.2.2.1 - (st2.2.1 : ℤ) * (st2.1 : ℤ)) +
        (st2.2.2.1 + (st2.1 : ℤ) - ((st2.2.1 + 1 : ℕ) : ℤ) * ((st2.1 + 3 : ℕ) : ℤ)) +
        (st2.2.2.1 + (st2.1 : ℤ) + ((st2.1 + 3 : ℕ) : ℤ) -
          ((st2.2.1 + 1 + 1 : ℕ) : ℤ) * ((st2.1 + 3 + 1 : ℕ) : ℤ)) +
        (st2.2.2.1 + (st2.1 : ℤ) + ((st2.1 + 3 : ℕ) : ℤ) + ((st2.1 + 3 + 1 : ℕ) : ℤ) -
          ((st2.2.1 + 1 + 1 + 1 : ℕ) : ℤ) * ((st2.1 + 3 + 1 + 1 : ℕ) : ℤ)) +
        (st2.2.2.1 + (st2.1 : ℤ) + ((st2.1 + 3 : ℕ) : ℤ) + ((st2.1 + 3 + 1 : ℕ) : ℤ) +
          ((st2.1 + 3 + 1 + 1 : ℕ) : ℤ) -
          ((st2.2.1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) * ((st2.1 + 3 + 1 + 1 + 1 : ℕ) : ℤ)))) =
        2 * (-2 * (r : ℤ) * ((r : ℤ) + 1) * (2 * (r : ℤ) + 1) - 96 * (r : ℤ) + 144) := by
      push_cast
      rw [h2_x_z, h2_k_z]
      linear_combination h2_Sc + 15 * h2_S1
    linarith

/-- Divisibility of `Nat.choose n 3` by `p ^ k` whenever `p ^ (2 * k) ∣ n` (`p` odd, `k ≥ 1`). -/
theorem pow_dvd_choose_three_of_sq_dvd {p k n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hn : p ^ (2 * k) ∣ n) : p ^ k ∣ Nat.choose n 3 := by
  have h6 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    rcases le_or_gt 3 n with h3 | h3
    · have hfac := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_zero, mul_one] at hfac
      norm_num [Nat.factorial] at hfac
      linarith
    · interval_cases n <;> decide
  have hp : p.Prime := Fact.out
  have hdvd6 : p ^ (2 * k) ∣ 6 * Nat.choose n 3 := by
    rw [h6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  by_cases hp3 : p = 3
  · subst hp3
    have h2 : 3 ^ (2 * k) ∣ 3 * (2 * Nat.choose n 3) := by
      convert hdvd6 using 1; ring
    have hexp : 2 * k = (2 * k - 1) + 1 := by omega
    rw [hexp, pow_succ'] at h2
    have h3 : 3 ^ (2 * k - 1) ∣ 2 * Nat.choose n 3 := (Nat.mul_dvd_mul_iff_left (by omega)).mp h2
    have hcop : Nat.Coprime (3 ^ (2 * k - 1)) 2 := by
      exact (Nat.coprime_comm.mp (by decide : Nat.Coprime 2 3)).pow_left _
    have h4 : 3 ^ (2 * k - 1) ∣ Nat.choose n 3 := hcop.dvd_of_dvd_mul_left h3
    exact dvd_trans (pow_dvd_pow 3 (by omega : k ≤ 2 * k - 1)) h4
  · have hcop : Nat.Coprime (p ^ (2 * k)) 6 := by
      refine Nat.Coprime.pow_left _ ?_
      have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      exact h2.mul_right h3
    have h4 : p ^ (2 * k) ∣ Nat.choose n 3 := hcop.dvd_of_dvd_mul_left hdvd6
    exact dvd_trans (pow_dvd_pow p (by omega : k ≤ 2 * k)) h4

/-- Divisibility of `Nat.choose n 2` by `p ^ k` whenever `p ^ k ∣ n` and `p` is odd. -/
theorem pow_dvd_choose_two_of_dvd {p k n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : p ^ k ∣ n) : p ^ k ∣ Nat.choose n 2 := by
  have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
    have := Nat.choose_two_right n
    rw [this]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hdvd : p ^ k ∣ 2 * Nat.choose n 2 := by
    rw [h2]; exact dvd_mul_of_dvd_left hn _
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime (p ^ k) 2 :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_left _
  exact hcop.dvd_of_dvd_mul_left hdvd

end UniversalOddMoments

section OddSL2

private abbrev Poly2Odd := MvPolynomial (Fin 2) ℤ

/-- **2-generated refutation of Craig-Linnell in `SL₂^k(ℤ_p)` for every odd prime `p` and `k ≥ 1`.** -/
theorem exists_twoGen_sl2PadicGammaK_odd_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ∃ u s : SLnPadicGammaK 2 p k,
      ¬ UniqueProds (Subgroup.closure ({u, s} : Set (SLnPadicGammaK 2 p k))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let q : ℕ := p ^ k
  have hq3 : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hq_odd : Odd q := (hp.odd_of_ne_two hp2).pow
  have hq2_odd : Odd (q ^ 2) := hq_odd.pow
  let r : ℕ := (q ^ 2 - 1) / 2
  have h2r1 : 2 * r + 1 = q ^ 2 := by
    obtain ⟨t, ht⟩ := hq2_odd
    have : q ^ 2 - 1 = 2 * t := by omega
    dsimp [r]; omega
  have hr4 : 4 ≤ r := by nlinarith
  let a₀ : ℕ := r - 1
  have ha₀_ge : 1 ≤ a₀ := by omega
  have ha₀_eq : 2 * a₀ + 2 * r + 4 = 2 * q ^ 2 := by omega
  -- Work in `Poly2Odd = MvPolynomial (Fin 2) ℤ` and apply `palWord_wordMod5`.
  let pal : QuaternionAlgebra Poly2Odd 1 0 (X 1) :=
    palWord (uTilde (1 : Poly2Odd) (X 1) (C (q : ℤ)) (X 0))
      (sTilde (1 : Poly2Odd) (X 1) (C (q : ℤ))) a₀ (midOdd r)
  have hmod5 := palWord_wordMod5 (C (q : ℤ) : Poly2Odd) (1 : Poly2Odd) (X 1) (X 0) a₀ (midOdd r)
  set st := accumState a₀ 0 0 0 0 (midOdd r)
  obtain ⟨hP_eq, hm_eq, hS1_eq, hS2c_eq, hSc_eq⟩ := accumState_midOdd a₀ r hr4
  have hP_val : st.1 + a₀ = 2 * q ^ 2 := by dsimp [st]; linarith [hP_eq, ha₀_eq]
  have hm_val : st.2.1 = q ^ 2 := by dsimp [st]; linarith [hm_eq, h2r1]
  let S₂c : ℤ := 16 * st.2.2.2.1 - 16 * ((st.1 + a₀ : ℕ) : ℤ) * st.2.2.1 +
    4 * (st.2.1 : ℤ) * ((st.1 + a₀ : ℕ) : ℤ) ^ 2
  let Sc : ℤ := st.2.2.2.2
  -- Verify `S₂c ≡ -512 (mod p)` and `Sc ≡ 64 (mod p)`.
  have hS2c_mod : ((S₂c : ℤ) : ZMod p) = -512 := by
    have hr_z : 2 * (r : ℤ) + 1 = (q : ℤ) ^ 2 := by exact_mod_cast h2r1
    have hr4 : 4 * (r : ℤ) * ((r : ℤ) + 1) = (q : ℤ) ^ 4 - 1 := by
      linear_combination ((2 * (r : ℤ) + 1) + (q : ℤ) ^ 2) * hr_z
    have h4 : 12 * S₂c = 16 * ((q : ℤ) ^ 2 * ((q : ℤ) ^ 4 - 1) + 192 * ((q : ℤ) ^ 2 - 2)) := by
      have hmul4 := congrArg (4 * ·) hS2c_eq
      dsimp only [S₂c, st]
      linear_combination hmul4 + 16 * (2 * (r : ℤ) + 1) * hr4 +
        16 * ((q : ℤ) ^ 4 - 1 + 192) * hr_z
    have h3p : (3 * p : ℤ) ∣ (3 * S₂c + 3 * 512) := by
      have h1 : 4 * (3 * S₂c + 3 * 512) =
          16 * (q : ℤ) ^ 2 * ((q : ℤ) ^ 4 - 1 + 192) := by
        linear_combination h4
      have hq2_dvd : (3 * p : ℤ) ∣ (q : ℤ) ^ 2 * ((q : ℤ) ^ 4 - 1 + 192) := by
        have hpq : (p : ℤ) ∣ (q : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        by_cases hp3' : p = 3
        · subst hp3'
          have h9 : (9 : ℤ) ∣ (q : ℤ) ^ 2 := by
            have : (3 : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 := pow_dvd_pow_of_dvd hpq 2
            simpa using this
          exact dvd_mul_of_dvd_left h9 _
        · have h3_dvd : (3 : ℤ) ∣ ((q : ℤ) ^ 4 - 1 + 192) := by
            have hq_mod3 : (q : ZMod 3) ≠ 0 := by
              intro h0
              rw [ZMod.natCast_eq_zero_iff] at h0
              have : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h0
              exact hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
            have hq4 : ((q : ZMod 3) ^ 4 - 1 + 192 : ZMod 3) = 0 := by
              have hpow : ∀ z : ZMod 3, z ≠ 0 → z ^ 4 - 1 + 192 = 0 := by decide
              exact hpow (q : ZMod 3) hq_mod3
            change ((3 : ℕ) : ℤ) ∣ _
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa using hq4
          have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
            have : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦
              hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
            exact_mod_cast this
          exact hcop.mul_dvd (dvd_mul_of_dvd_right h3_dvd _)
            (dvd_mul_of_dvd_left (dvd_trans hpq (dvd_pow_self _ (by omega))) _)
      have h4_dvd : (3 * p : ℤ) ∣ 4 * (3 * S₂c + 3 * 512) := by
        rw [h1, mul_assoc]
        exact dvd_mul_of_dvd_right hq2_dvd 16
      have hcop : IsCoprime (3 * p : ℤ) 4 := by
        have hc3 : IsCoprime (3 : ℤ) 4 := by decide
        have hcp : IsCoprime (p : ℤ) 4 := by
          have : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
          exact_mod_cast (this.pow_right 2)
        exact hc3.mul_left hcp
      exact hcop.dvd_of_dvd_mul_left h4_dvd
    have hp_dvd : (p : ℤ) ∣ (S₂c + 512) := by
      have : (3 * p : ℤ) ∣ 3 * (S₂c + 512) := by simpa [mul_add] using h3p
      exact (mul_dvd_mul_iff_left (by omega : (3 : ℤ) ≠ 0)).mp this
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (S₂c + 512) p).mpr hp_dvd
    push_cast at h0
    linear_combination h0
  have hSc_mod : ((Sc : ℤ) : ZMod p) = 64 := by
    have hr_z : 2 * (r : ℤ) + 1 = (q : ℤ) ^ 2 := by exact_mod_cast h2r1
    have hr4 : 4 * (r : ℤ) * ((r : ℤ) + 1) = (q : ℤ) ^ 4 - 1 := by
      linear_combination ((2 * (r : ℤ) + 1) + (q : ℤ) ^ 2) * hr_z
    have h4 : 12 * Sc = -2 * (q : ℤ) ^ 2 * ((q : ℤ) ^ 4 - 1) - 192 * ((q : ℤ) ^ 2 - 4) := by
      have hmul4 := congrArg (4 * ·) hSc_eq
      dsimp only [Sc, st]
      linear_combination hmul4 - 2 * (2 * (r : ℤ) + 1) * hr4 -
        2 * ((q : ℤ) ^ 4 - 1 + 96) * hr_z
    have h3p : (3 * p : ℤ) ∣ (3 * Sc - 3 * 64) := by
      have h1 : 4 * (3 * Sc - 3 * 64) = -2 * (q : ℤ) ^ 2 * ((q : ℤ) ^ 4 - 1 + 96) := by
        linear_combination h4
      have hq2_dvd : (3 * p : ℤ) ∣ (q : ℤ) ^ 2 * ((q : ℤ) ^ 4 - 1 + 96) := by
        have hpq : (p : ℤ) ∣ (q : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        by_cases hp3' : p = 3
        · subst hp3'
          have h9 : (9 : ℤ) ∣ (q : ℤ) ^ 2 := by
            have : (3 : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 := pow_dvd_pow_of_dvd hpq 2
            simpa using this
          exact dvd_mul_of_dvd_left h9 _
        · have h3_dvd : (3 : ℤ) ∣ ((q : ℤ) ^ 4 - 1 + 96) := by
            have hq_mod3 : (q : ZMod 3) ≠ 0 := by
              intro h0
              rw [ZMod.natCast_eq_zero_iff] at h0
              have : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h0
              exact hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
            have hq4 : ((q : ZMod 3) ^ 4 - 1 + 96 : ZMod 3) = 0 := by
              have hpow : ∀ z : ZMod 3, z ≠ 0 → z ^ 4 - 1 + 96 = 0 := by decide
              exact hpow (q : ZMod 3) hq_mod3
            change ((3 : ℕ) : ℤ) ∣ _
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa using hq4
          have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
            have : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦
              hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
            exact_mod_cast this
          exact hcop.mul_dvd (dvd_mul_of_dvd_right h3_dvd _)
            (dvd_mul_of_dvd_left (dvd_trans hpq (dvd_pow_self _ (by omega))) _)
      have h4_dvd : (3 * p : ℤ) ∣ 4 * (3 * Sc - 3 * 64) := by
        rw [h1, mul_assoc]
        exact dvd_mul_of_dvd_right hq2_dvd (-2)
      have hcop : IsCoprime (3 * p : ℤ) 4 := by
        have hc3 : IsCoprime (3 : ℤ) 4 := by decide
        have hcp : IsCoprime (p : ℤ) 4 := by
          have : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
          exact_mod_cast (this.pow_right 2)
        exact hc3.mul_left hcp
      exact hcop.dvd_of_dvd_mul_left h4_dvd
    have hp_dvd : (p : ℤ) ∣ (Sc - 64) := by
      have : (3 * p : ℤ) ∣ 3 * (Sc - 64) := by simpa [mul_sub] using h3p
      exact (mul_dvd_mul_iff_left (by omega : (3 : ℤ) ≠ 0)).mp this
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Sc - 64) p).mpr hp_dvd
    push_cast at h0
    linear_combination h0
  -- Reduce `pal.imI` and `pal.imJ` modulo `p ^ (4 * k)` using `hmod5`.
  let φ4 : Poly2Odd →+* MvPolynomial (Fin 2) (ZMod (p ^ (3 * k + k))) :=
    MvPolynomial.map (Int.castRingHom (ZMod (p ^ (3 * k + k))))
  have hq_pow : ∀ m : ℕ, (C (q : ℤ) : Poly2Odd) ^ m = C ((p : ℤ) ^ (m * k)) := by
    intro m; rw [← map_pow]; congr 1; dsimp [q]; push_cast; rw [← pow_mul, mul_comm]
  have hC_dvd_zero : ∀ z : ℤ, ((p ^ (3 * k + k) : ℕ) : ℤ) ∣ z → φ4 (C z) = 0 := by
    intro z hz
    dsimp [φ4]
    rw [map_C]
    have : ((z : ℤ) : ZMod (p ^ (3 * k + k))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z _).mpr hz
    simpa [this]
  have hq4_zero : φ4 ((C (q : ℤ) : Poly2Odd) ^ 4) = 0 := by
    rw [hq_pow 4]
    apply hC_dvd_zero
    rw [show 3 * k + k = 4 * k by omega, Nat.cast_pow]
  have hq5_zero : φ4 ((C (q : ℤ) : Poly2Odd) ^ 5) = 0 := by
    rw [hq_pow 5]
    apply hC_dvd_zero
    rw [Nat.cast_pow]
    exact pow_dvd_pow (p : ℤ) (by omega)
  have hq_ch3_P : p ^ k ∣ Nat.choose (2 * (st.1 + a₀)) 3 :=
    pow_dvd_choose_three_of_sq_dvd hp2 hk ⟨4, by rw [hP_val]; dsimp [q]; ring⟩
  have hq_ch2_m : p ^ k ∣ Nat.choose (2 * st.2.1) 2 :=
    pow_dvd_choose_two_of_dvd hp2 ⟨2 * q, by rw [hm_val]; dsimp [q]; ring⟩
  have hq_ch3_2m : p ^ k ∣ Nat.choose (2 * st.2.1) 3 :=
    pow_dvd_choose_three_of_sq_dvd hp2 hk ⟨2, by rw [hm_val]; dsimp [q]; ring⟩
  have hq_mul_zero : ∀ (n : ℕ), p ^ k ∣ n → φ4 ((n : Poly2Odd) * (C (q : ℤ) : Poly2Odd) ^ 3) = 0 := by
    intro n ⟨c, hc⟩
    rw [hq_pow 3, show (n : Poly2Odd) = C (n : ℤ) by simp, ← map_mul]
    apply hC_dvd_zero
    rw [hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, show 3 * k + k = k + 3 * k by omega, pow_add]
    exact ⟨(c : ℤ), by ring⟩
  have hI_congr : φ4 pal.imI =
      φ4 (C ((p : ℤ) ^ (3 * k)) * (C 4 * X 0 + C (16 * Sc) * X 0 * X 1)) := by
    obtain ⟨u, hu⟩ := hmod5.himI
    have hdiff := congrArg φ4 hu
    rw [map_sub, map_mul, hq5_zero, zero_mul, sub_eq_zero] at hdiff
    dsimp only [pal]
    rw [hdiff]
    have hB : 2 * ((st.1 + a₀ : ℕ) : Poly2Odd) * X 0 * C (q : ℤ) =
        C ((p : ℤ) ^ (3 * k)) * (C 4 * X 0) := by
      rw [hP_val, ← hq_pow 3]
      have : ((2 * q ^ 2 : ℕ) : Poly2Odd) = C 2 * (C (q : ℤ)) ^ 2 := by
        simp
      rw [this, map_ofNat, map_ofNat]; ring
    have hterm1 : φ4 ((Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Odd) * 1 * X 0 ^ 3 *
        (C (q : ℤ) : Poly2Odd) ^ 3) = 0 := by
      rw [show (Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Odd) * 1 * X 0 ^ 3 * (C (q : ℤ) : Poly2Odd) ^ 3 =
          ((Nat.choose (2 * (st.1 + a₀)) 3 : Poly2Odd) * (C (q : ℤ) : Poly2Odd) ^ 3) * X 0 ^ 3 by ring,
        map_mul, hq_mul_zero _ hq_ch3_P, zero_mul]
    have hterm2 : φ4 (2 * ((st.1 + a₀ : ℕ) : Poly2Odd) * (Nat.choose (2 * st.2.1) 2 : Poly2Odd) *
        X 1 * X 0 * (C (q : ℤ) : Poly2Odd) ^ 3) = 0 := by
      rw [show 2 * ((st.1 + a₀ : ℕ) : Poly2Odd) * (Nat.choose (2 * st.2.1) 2 : Poly2Odd) *
          X 1 * X 0 * (C (q : ℤ) : Poly2Odd) ^ 3 =
          ((Nat.choose (2 * st.2.1) 2 : Poly2Odd) * (C (q : ℤ) : Poly2Odd) ^ 3) *
            (2 * ((st.1 + a₀ : ℕ) : Poly2Odd) * X 1 * X 0) by ring,
        map_mul, hq_mul_zero _ hq_ch2_m, zero_mul]
    have hterm3 : 16 * (Sc : Poly2Odd) * X 1 * X 0 * (C (q : ℤ) : Poly2Odd) ^ 3 =
        C ((p : ℤ) ^ (3 * k)) * (C (16 * Sc) * X 0 * X 1) := by
      rw [hq_pow 3]; simp [map_mul]; ring
    simp only [add_mul, map_add]
    rw [hB, hterm1, hterm2, hterm3, zero_add, zero_add]
    rw [← map_add, ← mul_add]
  have hJ_congr : φ4 pal.imJ =
      φ4 (C ((p : ℤ) ^ (3 * k)) * (C 2 + C S₂c * X 0 ^ 2)) := by
    obtain ⟨v, hv⟩ := hmod5.himJ
    have hdiff := congrArg φ4 hv
    rw [map_sub, map_mul, hq5_zero, zero_mul, sub_eq_zero] at hdiff
    dsimp only [pal]
    rw [hdiff]
    have hC : 2 * ((st.2.1 : ℕ) : Poly2Odd) * C (q : ℤ) = C ((p : ℤ) ^ (3 * k)) * C 2 := by
      rw [hm_val, ← hq_pow 3]
      have : ((q ^ 2 : ℕ) : Poly2Odd) = (C (q : ℤ)) ^ 2 := by simp
      rw [this, map_ofNat]; ring
    have hterm_mP : φ4 ((2 * (st.2.1 : Poly2Odd) * ((st.1 + a₀ : ℕ) : Poly2Odd)) *
        (C (q : ℤ) : Poly2Odd) ^ 3) = 0 := by
      have hdvd : p ^ k ∣ (2 * st.2.1 * (st.1 + a₀)) := by
        rw [hm_val]; exact ⟨2 * q * (st.1 + a₀), by dsimp [q]; ring⟩
      have heq : (2 * (st.2.1 : Poly2Odd) * ((st.1 + a₀ : ℕ) : Poly2Odd)) =
          ((2 * st.2.1 * (st.1 + a₀) : ℕ) : Poly2Odd) := by push_cast; ring
      rw [heq]
      exact hq_mul_zero _ hdvd
    have hterm_ch3 : φ4 ((Nat.choose (2 * st.2.1) 3 : Poly2Odd) * (C (q : ℤ) : Poly2Odd) ^ 3) = 0 :=
      hq_mul_zero _ hq_ch3_2m
    have hsplit :
        (1 * X 0 ^ 2 * (16 * (st.2.2.2.1 : Poly2Odd) - 16 * ((st.1 + a₀ : ℕ) : Poly2Odd) * (st.2.2.1 : Poly2Odd) +
            4 * (st.2.1 : Poly2Odd) * ((st.1 + a₀ : ℕ) : Poly2Odd) ^ 2 -
            2 * (st.2.1 : Poly2Odd) * ((st.1 + a₀ : ℕ) : Poly2Odd)) +
          X 1 * (Nat.choose (2 * st.2.1) 3 : Poly2Odd)) *
          (C (q : ℤ) : Poly2Odd) ^ 3 =
        C ((p : ℤ) ^ (3 * k)) * (C S₂c * X 0 ^ 2) -
          X 0 ^ 2 * ((2 * (st.2.1 : Poly2Odd) * ((st.1 + a₀ : ℕ) : Poly2Odd)) * (C (q : ℤ) : Poly2Odd) ^ 3) +
          X 1 * ((Nat.choose (2 * st.2.1) 3 : Poly2Odd) * (C (q : ℤ) : Poly2Odd) ^ 3) := by
      rw [hq_pow 3]
      have hS2c_poly : C S₂c = (16 * (st.2.2.2.1 : Poly2Odd) -
          16 * ((st.1 + a₀ : ℕ) : Poly2Odd) * (st.2.2.1 : Poly2Odd) +
          4 * (st.2.1 : Poly2Odd) * ((st.1 + a₀ : ℕ) : Poly2Odd) ^ 2 : Poly2Odd) := by
        dsimp only [S₂c]; simp [map_add, map_sub, map_mul, map_pow]
      rw [hS2c_poly]
      ring
    rw [map_add, hC, hsplit]
    simp only [map_add, map_sub, map_mul, hterm_mP, hterm_ch3, mul_zero, sub_zero, add_zero]
    ring
  -- Factor out `p ^ (3 * k)` and obtain exact mod-`p` polynomials `Q₁, Q₂`.
  obtain ⟨Q₁, hQ₁_eq, hQ₁_modqk⟩ :=
    mvPoly_factor_and_mod (d := p) hp.pos (3 * k) k pal.imI
      (C 4 * X 0 + C (16 * Sc) * X 0 * X 1) hI_congr
  obtain ⟨Q₂, hQ₂_eq, hQ₂_modqk⟩ :=
    mvPoly_factor_and_mod (d := p) hp.pos (3 * k) k pal.imJ
      (C 2 + C S₂c * X 0 ^ 2) hJ_congr
  have hcast_p : (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)).comp
      (Int.castRingHom (ZMod (p ^ k))) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hQ₁_modp : MvPolynomial.map (Int.castRingHom (ZMod p)) Q₁ =
      C 4 * X 0 + C 1024 * X 0 * X 1 := by
    have h1 := congrArg (MvPolynomial.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)))
      hQ₁_modqk
    rw [map_map, map_map, hcast_p] at h1
    rw [h1]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_ofNat]
    have hSc : (Int.castRingHom (ZMod p)) Sc = 64 := by simpa using hSc_mod
    rw [hSc]
    simp only [map_ofNat]
    ring
  have hQ₂_modp : MvPolynomial.map (Int.castRingHom (ZMod p)) Q₂ =
      C 2 - C 512 * X 0 ^ 2 := by
    have h1 := congrArg (MvPolynomial.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)))
      hQ₂_modqk
    rw [map_map, map_map, hcast_p] at h1
    rw [h1]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, map_ofNat]
    have hS : (Int.castRingHom (ZMod p)) S₂c = -512 := by simpa using hS2c_mod
    rw [hS, map_neg]; simp [map_ofNat]; ring
  -- Lift `(t₀, c₀) = (16⁻¹, -256⁻¹) (mod p)` via two-variable Hensel's lemma (`r = 0, s = 1`).
  let ι : ℤ →+* ℤ_[p] := Int.castRingHom ℤ_[p]
  let F₁ : MvPolynomial (Fin 2) ℤ_[p] := MvPolynomial.map ι Q₁
  let F₂ : MvPolynomial (Fin 2) ℤ_[p] := MvPolynomial.map ι Q₂
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2_ne
  have h256_ne : (256 : ZMod p) ≠ 0 := by
    rw [show (256 : ZMod p) = 2 ^ 8 by norm_num]; exact pow_ne_zero 8 h2_ne
  let t₀_mod : ZMod p := (16 : ZMod p)⁻¹
  let c₀_mod : ZMod p := -(256 : ZMod p)⁻¹
  let t₀ : ℤ_[p] := (t₀_mod.val : ℤ_[p])
  let c₀ : ℤ_[p] := (c₀_mod.val : ℤ_[p])
  have ht₀_mod : PadicInt.toZMod t₀ = t₀_mod := by simp [t₀]
  have hc₀_mod : PadicInt.toZMod c₀ = c₀_mod := by simp [c₀]
  have hcomp : (PadicInt.toZMod (p := p)).comp ι = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hmodp_eval : ∀ (P : Poly2Odd) (t c : ℤ_[p]),
      PadicInt.toZMod (eval2 (MvPolynomial.map ι P) t c) =
        eval2 (MvPolynomial.map (Int.castRingHom (ZMod p)) P)
          (PadicInt.toZMod t) (PadicInt.toZMod c) := by
    intro P t c
    dsimp [eval2]
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂, hcomp]
    have hvec : (fun i ↦ PadicInt.toZMod (![t, c] i)) = ![PadicInt.toZMod t, PadicInt.toZMod c] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, ← MvPolynomial.eval_map]
  have hF₁_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 F₁ t₀ c₀ := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not, hmodp_eval, hQ₁_modp, ht₀_mod, hc₀_mod]
    simp only [eval2_add, eval2_mul, eval2_C, eval2_X0, eval2_X1, t₀_mod, c₀_mod]
    have hmul : (1024 : ZMod p) * (256 : ZMod p)⁻¹ = 4 := by
      rw [show (1024 : ZMod p) = 4 * 256 by norm_num, mul_assoc, mul_inv_cancel₀ h256_ne, mul_one]
    calc 4 * (16 : ZMod p)⁻¹ + 1024 * (16 : ZMod p)⁻¹ * -(256 : ZMod p)⁻¹
        = (4 - 1024 * (256 : ZMod p)⁻¹) * (16 : ZMod p)⁻¹ := by ring
      _ = 0 := by rw [hmul, sub_self, zero_mul]
  have hF₂_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 F₂ t₀ c₀ := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not, hmodp_eval, hQ₂_modp, ht₀_mod, hc₀_mod]
    simp only [eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X0, t₀_mod]
    have hmul : (512 : ZMod p) * ((16 : ZMod p)⁻¹) ^ 2 = 2 := by
      rw [show (512 : ZMod p) = 2 * 16 * 16 by norm_num, sq]
      calc 2 * 16 * 16 * ((16 : ZMod p)⁻¹ * (16 : ZMod p)⁻¹)
          = 2 * (16 * (16 : ZMod p)⁻¹) * (16 * (16 : ZMod p)⁻¹) := by ring
        _ = 2 := by rw [mul_inv_cancel₀ h16_ne, mul_one, mul_one]
    rw [hmul, sub_self]
  have hJ_unit : IsUnit (eval2 (jacobianDet F₁ F₂) t₀ c₀) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero]
    simp only [jacobianDet, F₁, F₂, MvPolynomial.pderiv_map, eval2_sub, eval2_mul, map_sub,
      map_mul, hmodp_eval]
    simp only [← MvPolynomial.pderiv_map, hQ₁_modp, hQ₂_modp, ht₀_mod, hc₀_mod]
    simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      eval2_add, eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_X1, eval2_zero,
      eval2_two, Nat.cast_ofNat, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      mul_one, t₀_mod, c₀_mod]
    have hstep :
        0 - 1024 * (16 : ZMod p)⁻¹ * (0 - 512 * (2 * (16 : ZMod p)⁻¹ ^ (2 - 1))) =
          (4096 : ZMod p) := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      have hsq : (16 : ZMod p)⁻¹ * (16 : ZMod p)⁻¹ = (256 : ZMod p)⁻¹ := by
        rw [← mul_inv, show (16 : ZMod p) * 16 = 256 by norm_num]
      calc 0 - 1024 * (16 : ZMod p)⁻¹ * (0 - 512 * (2 * (16 : ZMod p)⁻¹))
          = (4096 * 256) * ((16 : ZMod p)⁻¹ * (16 : ZMod p)⁻¹) := by ring
        _ = 4096 * (256 * (256 : ZMod p)⁻¹) := by rw [hsq, mul_assoc]
        _ = 4096 := by rw [mul_inv_cancel₀ h256_ne, mul_one]
    have h4096 : (4096 : ZMod p) ≠ 0 := by
      rw [show (4096 : ZMod p) = 2 ^ 12 by norm_num]; exact pow_ne_zero 12 h2_ne
    rw [hstep]
    exact h4096
  obtain ⟨u₀, hu₀⟩ := hJ_unit
  obtain ⟨t, c, ht1, ht2, htdiff, _⟩ :=
    hensel_2d F₁ F₂ t₀ c₀ 0 1 (by omega) hF₁_0 hF₂_0 ⟨u₀, by simp [hu₀]⟩
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, zero_sub, pow_one, dvd_neg] at htdiff
    have ht0_zero : PadicInt.toZMod t₀ = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      exact htdiff
    rw [ht₀_mod] at ht0_zero
    exact inv_ne_zero h16_ne ht0_zero
  -- Evaluate `pal` at `(t, c) ∈ ℤ_[p]²`.
  let ev : Poly2Odd →+* ℤ_[p] := MvPolynomial.eval₂Hom ι ![t, c]
  have hev_eq : ∀ P : Poly2Odd, ev P = eval2 (MvPolynomial.map ι P) t c := by
    intro P; simp [ev, eval2, MvPolynomial.eval_map]
  have ⟨hI_map, hJ_map⟩ := quatMap_palWord_imI_imJ ev
    (a := (1 : Poly2Odd)) (c := X 1) (q := C (q : ℤ)) (t := X 0)
    (a' := (1 : ℤ_[p])) (c' := c) (q' := (q : ℤ_[p])) (t' := t)
    (map_one ev) (by simp [ev, MvPolynomial.eval₂Hom_X'])
    (by simp [ev, ι]) (by simp [ev, MvPolynomial.eval₂Hom_X']) a₀ (midOdd r)
  have hI_zero : (palWord (uTilde 1 c (q : ℤ_[p]) t) (sTilde 1 c (q : ℤ_[p])) a₀ (midOdd r)).imI = 0 := by
    rw [← hI_map]
    change ev pal.imI = 0
    rw [hQ₁_eq, map_mul, hev_eq Q₁, ht1, mul_zero]
  have hJ_zero : (palWord (uTilde 1 c (q : ℤ_[p]) t) (sTilde 1 c (q : ℤ_[p])) a₀ (midOdd r)).imJ = 0 := by
    rw [← hJ_map]
    change ev pal.imJ = 0
    rw [hQ₂_eq, map_mul, hev_eq Q₂, ht2, mul_zero]
  have hq_cast : (q : ℤ_[p]) = (p : ℤ_[p]) ^ k := by dsimp [q]; push_cast; rfl
  have hdu : IsUnit (1 - (q : ℤ_[p]) ^ 2 * t ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[p]) - (p : ℤ_[p]) ^ (k * 2) * t ^ 2 =
      1 + (p : ℤ_[p]) ^ (k * 2) * (-t ^ 2) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have hds : IsUnit (1 - c * (q : ℤ_[p]) ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[p]) - c * (p : ℤ_[p]) ^ (k * 2) =
      1 + (p : ℤ_[p]) ^ (k * 2) * (-c) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have h2q_ne : (2 : ℤ_[p]) * (q : ℤ_[p]) ≠ 0 := by
    rw [hq_cast]
    exact mul_ne_zero two_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))
  exact exists_twoGen_sl2_not_uniqueProds_of_palWord (p := p) (k := k)
    (Or.inl ⟨hp2, hk⟩) (q : ℤ_[p]) t c
    (by rw [hq_cast]; exact dvd_mul_left _ 2)
    h2q_ne ht_ne hdu hds
    (by rw [hq_cast]; exact dvd_pow_self _ (by omega))
    a₀ ha₀_ge (midOdd r) (midOdd_ge_one r) (midOdd_reverse r) hI_zero hJ_zero

/-- **Theorem 3 (Refutation of Craig-Linnell in `SL₂^k(ℤ_p)`, odd `p`).** -/
theorem sl2PadicGammaK_odd_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ¬ UniqueProds (SLnPadicGammaK 2 p k) := by
  obtain ⟨u, s, hH⟩ := exists_twoGen_sl2PadicGammaK_odd_not_uniqueProds p k hp2 hk
  exact not_uniqueProds_of_injective (Subgroup.subtype _) Subtype.val_injective hH

/-- **Corollary 8a (`SL₂¹(ℤ₅)` fails `UniqueProds`).** -/
theorem sl2PadicGamma1_five_not_uniqueProds [Fact (Nat.Prime 5)] :
    ¬ UniqueProds (SLnPadicGammaK 2 5 1) :=
  sl2PadicGammaK_odd_not_uniqueProds 5 1 (by omega) le_rfl

end OddSL2

section BlockEmbedding

/-- Upper-left `2 × 2` block embedding `M₂(R) →* M_n(R)` (with `1` on the remaining diagonal)
for `n ≥ 2`. -/
def blockEmbedMat {R : Type*} [CommRing R] (n : ℕ) (_hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

theorem blockEmbedMat_one {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    blockEmbedMat n hn (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  dsimp [blockEmbedMat]
  split_ifs with hi hj hij
  · simp [Matrix.one_apply, Fin.ext_iff]
  · have : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [Matrix.one_apply_ne this]
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

theorem blockEmbedMat_mul {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    blockEmbedMat n hn (A * B) = blockEmbedMat n hn A * blockEmbedMat n hn B := by
  ext i j
  rw [Matrix.mul_apply]
  dsimp [blockEmbedMat]
  by_cases hi : i.1 < 2
  · by_cases hj : j.1 < 2
    · simp only [hi, hj, ↓reduceDIte, Matrix.mul_apply]
      let f : Fin 2 → Fin n := fun k ↦ ⟨k.1, by omega⟩
      have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (g := f)
          (fun a _ b _ hab ↦ Fin.ext (by simpa [f] using congrArg Fin.val hab))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, k.2, ↓reduceDIte]
      · intro k _ hk
        have hge : ¬ k.1 < 2 := by
          intro hlt
          apply hk
          exact Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hge]
    · simp only [hi, hj, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.1 < 2
      · simp [hk]
      · simp [hk]
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      simp [hki.symm]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim

/-- `det (blockEmbedMat n hn M) = det M`, proved by identifying `blockEmbedMat` with a
block-diagonal matrix `fromBlocks M 0 0 1` under the equivalence `Fin n ≃ Fin 2 ⊕ Fin (n - 2)`. -/
theorem det_blockEmbedMat {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (blockEmbedMat n hn M).det = M.det := by
  let e : Fin n ≃ Fin 2 ⊕ Fin (n - 2) :=
    { toFun := fun i ↦ if hi : i.1 < 2 then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr j => ⟨j.1 + 2, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.1 < 2
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; ext; dsimp; omega
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.2]
        | inr j =>
          have hnot : ¬ (j.1 + 2 < 2) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1 }
  have hsub : (blockEmbedMat n hn M).submatrix e.symm e.symm =
      Matrix.fromBlocks M (0 : Matrix (Fin 2) (Fin (n - 2)) R) 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (if hi : i.1 < 2 then
          if hj : j.1 < 2 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else _) = M i j
        simp [i.2, j.2]
      | inr j =>
        change (if hi : i.1 < 2 then
          if hj : j.1 + 2 < 2 then M ⟨i.1, hi⟩ ⟨j.1 + 2, hj⟩ else 0 else _) = 0
        have hnot : ¬ (j.1 + 2 < 2) := by omega
        simp [i.2, hnot]
    | inr i =>
      cases j with
      | inl j =>
        have hnot : ¬ (i.1 + 2 < 2) := by omega
        have hne : (⟨i.1 + 2, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := by
          intro h; have hval := congrArg Fin.val h; dsimp at hval; omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          blockEmbedMat, Matrix.of_apply, e, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, hne,
          ↓reduceIte]
      | inr j =>
        have hnot : ¬ (i.1 + 2 < 2) := by omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, blockEmbedMat,
          Matrix.of_apply, e, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, Matrix.one_apply,
          Fin.ext_iff]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
  rw [← Matrix.det_submatrix_equiv_self e.symm, hsub, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]

/-- Injective group homomorphism `SL₂^k(ℤ_p) ↪ SL_n^k(ℤ_p)` for `n ≥ 2`. -/
noncomputable def sl2ToSLnEmbed (n p k : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    SLnPadicGammaK 2 p k →* SLnPadicGammaK n p k where
  toFun g :=
    ⟨⟨blockEmbedMat n hn g.1.1, by rw [det_blockEmbedMat, g.1.2]⟩, by
      change (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k))
        ⟨blockEmbedMat n hn g.1.1, _⟩ = 1
      have hg : (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k)) g.1 = 1 := g.2
      ext i j
      change PadicInt.toZModPow k (blockEmbedMat n hn g.1.1 i j) =
        (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j
      dsimp [blockEmbedMat]
      split_ifs with hi hj hij
      · have hij' := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k)) ↦
            M.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩) hg
        change PadicInt.toZModPow k (g.1.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ⟨i.1, hi⟩ ⟨j.1, hj⟩ at hij'
        rw [hij']
        simp [Matrix.one_apply, Fin.ext_iff]
      · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [Matrix.one_apply_ne hne]
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    exact blockEmbedMat_one n hn
  map_mul' a b := by
    apply Subtype.ext; apply Subtype.ext
    exact blockEmbedMat_mul n hn a.1.1 b.1.1

theorem sl2ToSLnEmbed_injective (n p k : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    Function.Injective (sl2ToSLnEmbed n p k hn) := by
  intro a b hab
  apply Subtype.ext; apply Subtype.ext
  apply Matrix.ext; intro i j
  have h := congrArg (fun g : SLnPadicGammaK n p k ↦ g.1.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) hab
  change blockEmbedMat n hn a.1.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
    blockEmbedMat n hn b.1.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ at h
  dsimp [blockEmbedMat] at h
  simpa [i.2, j.2] using h

end BlockEmbedding

end Collision.Uniform.Proof
end
