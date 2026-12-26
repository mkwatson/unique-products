module

public import Order.Uniform.Statement
public import Order.Uniform.Hensel2D
public import Order.Uniform.Mod5Engine
public import Order.Uniform.OddSplit
public import Order.Uniform.QuatBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-`p` Quaternion Division Algebra Congruence Subgroups

For every odd prime `p`, every `a ∈ ℤ_[p]` which is not a square modulo `p`, and every `k ≥ 1`,
we construct an exact palindromic Cayley relation in `QuaternionAlgebra ℤ_[p] a 0 (p * c̃)`
using `m = a_nat * q²` (`a_nat` the odd lift of `a mod p`), `P = 2 * a_nat * p * q²`, and
`midOdd ((m - 1) / 2)`. Lifting `(t, c̃)` by two-variable Hensel's lemma and solving the ternary
norm equation `x² - a y² = c̃` in `ℤ_[p]` (pigeonhole over `ZMod p` + Hensel lift) embeds the
two-monoid pair into `SL1QuatPadicGammaK p k a (p : ℤ_[p])`, proving Theorem 9 and Corollary 11a.
-/

@[expose] public section

namespace Collision.Uniform.Proof

open MvPolynomial

section NormFormSurjective

variable {p : ℕ} [Fact p.Prime]

/-- Over `ZMod p` (`p` odd prime), for any nonzero `a, c : ZMod p`, there exist `x, y : ZMod p`
such that `x ^ 2 - a * y ^ 2 = c`. -/
private theorem exists_sq_sub_mul_sq_eq_zmod (_hp2 : p ≠ 2) {a c : ZMod p}
    (ha : a ≠ 0) : ∃ x y : ZMod p, x ^ 2 - a * y ^ 2 = c := by
  classical
  have hp : p.Prime := Fact.out
  let sq : Finset (ZMod p) := Finset.univ.image fun x : ZMod p ↦ x ^ 2
  have hfiber : ∀ y : ZMod p,
      (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y).card ≤ if y = 0 then 1 else 2 := by
    intro y
    split_ifs with hy
    · subst hy
      have hsub : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = 0) ⊆ {0} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff] at hx
        simp [hx]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · by_cases hne : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
        have hsub : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y) ⊆ {x₀, -x₀} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hmul : (x - x₀) * (x + x₀) = 0 := by linear_combination hx - hx₀
          rcases mul_eq_zero.mp hmul with h1 | h2
          · simp [sub_eq_zero.mp h1]
          · simp [eq_neg_of_add_eq_zero_left h2]
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum_card : Fintype.card (ZMod p) =
      ∑ y ∈ sq, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_image (fun x : ZMod p ↦ x ^ 2) Finset.univ
  have h0_mem : (0 : ZMod p) ∈ sq :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hsq_card : p + 1 ≤ 2 * sq.card := by
    have hpos : 1 ≤ sq.card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
    have hle : ∑ y ∈ sq, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y).card ≤
        ∑ y ∈ sq, (if y = 0 then 1 else 2) :=
      Finset.sum_le_sum fun y _ ↦ hfiber y
    have hrhs : ∑ y ∈ sq, (if y = 0 then (1 : ℕ) else 2) = 2 * sq.card - 1 := by
      rw [← Finset.add_sum_erase _ _ h0_mem]
      simp only [↓reduceIte]
      have hrest : ∑ y ∈ sq.erase 0, (if y = 0 then (1 : ℕ) else 2) = 2 * (sq.erase 0).card := by
        calc ∑ y ∈ sq.erase 0, (if y = 0 then (1 : ℕ) else 2)
            = ∑ _y ∈ sq.erase 0, (2 : ℕ) :=
                Finset.sum_congr rfl fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hy).1 h).elim
          _ = 2 * (sq.erase 0).card := by simp [mul_comm]
      rw [hrest, Finset.card_erase_of_mem h0_mem]
      omega
    rw [ZMod.card p] at hsum_card
    omega
  let T : Finset (ZMod p) := sq.image fun z ↦ c + a * z
  have hT_card : T.card = sq.card := by
    apply Finset.card_image_of_injective
    intro z₁ z₂ hz
    exact mul_left_cancel₀ ha (add_left_cancel hz)
  have hnot_disj : ¬ Disjoint sq T := by
    intro hdisj
    have hle : (sq ∪ T).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hT_card, ZMod.card p] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨z, hz_sq, hz_T⟩ := hnot_disj
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz_sq
  obtain ⟨w, hw_sq, hzw⟩ := Finset.mem_image.mp hz_T
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hw_sq
  exact ⟨x, y, by linear_combination -hzw⟩

/-- Over `ℤ_[p]` (`p` odd prime), for any units `a, c̃ ∈ ℤ_[p]` (`toZMod a ≠ 0`, `toZMod c̃ ≠ 0`),
there exist `x, y : ℤ_[p]` with `x ^ 2 - a * y ^ 2 = c̃`. -/
private theorem exists_sq_sub_mul_sq_eq_padic (hp2 : p ≠ 2) {a c : ℤ_[p]}
    (ha : PadicInt.toZMod a ≠ 0) (hc : PadicInt.toZMod c ≠ 0) :
    ∃ x y : ℤ_[p], x ^ 2 - a * y ^ 2 = c := by
  have hp : p.Prime := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  obtain ⟨x₀_mod, y₀_mod, hxy_mod⟩ := exists_sq_sub_mul_sq_eq_zmod hp2 ha (c := PadicInt.toZMod c)
  let x₀ : ℤ_[p] := (x₀_mod.val : ℤ_[p])
  let y₀ : ℤ_[p] := (y₀_mod.val : ℤ_[p])
  have hx₀ : PadicInt.toZMod x₀ = x₀_mod := by simp [x₀]
  have hy₀ : PadicInt.toZMod y₀ = y₀_mod := by simp [y₀]
  let G₁ : MvPolynomial (Fin 2) ℤ_[p] := X 0 ^ 2 - C a * X 1 ^ 2 - C c
  have hG₁_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 G₁ x₀ y₀ := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not]
    simp only [G₁, eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_X1,
      map_sub, map_mul, map_pow, hx₀, hy₀, hxy_mod, sub_self]
  by_cases hx0 : x₀_mod ≠ 0
  · let G₂ : MvPolynomial (Fin 2) ℤ_[p] := X 1 - C y₀
    have hG₂_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 G₂ x₀ y₀ := by simp [G₂]
    have hJ : IsUnit (eval2 (jacobianDet G₁ G₂) x₀ y₀) := by
      rw [padicInt_isUnit_iff_toZMod_ne_zero]
      simp only [jacobianDet, G₁, G₂, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X0,
        eval2_two, show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_ofNat, pow_one, mul_zero, zero_mul,
        add_zero, sub_zero, mul_one, map_mul, map_ofNat, hx₀]
      exact mul_ne_zero h2_ne hx0
    obtain ⟨u₀, hu₀⟩ := hJ
    obtain ⟨x, y, h1, _, _, _⟩ := hensel_2d G₁ G₂ x₀ y₀ 0 1 (by omega) hG₁_0 hG₂_0
      ⟨u₀, by simp [hu₀]⟩
    exact ⟨x, y, by simp [G₁] at h1; linear_combination h1⟩
  · push Not at hx0
    have hy0 : y₀_mod ≠ 0 := by
      intro hy
      rw [hx0, hy] at hxy_mod
      simp at hxy_mod
      exact hc hxy_mod.symm
    let G₂ : MvPolynomial (Fin 2) ℤ_[p] := X 0 - C x₀
    have hG₂_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 G₂ x₀ y₀ := by simp [G₂]
    have hJ : IsUnit (eval2 (jacobianDet G₁ G₂) x₀ y₀) := by
      rw [padicInt_isUnit_iff_toZMod_ne_zero]
      simp only [jacobianDet, G₁, G₂, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        eval2_mul, eval2_C, eval2_X1,
        eval2_two, show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_ofNat, pow_one, mul_zero, zero_mul,
        zero_add, sub_zero, zero_sub, neg_neg, mul_one, map_mul, map_ofNat, hy₀]
      exact mul_ne_zero ha (mul_ne_zero h2_ne hy0)
    obtain ⟨u₀, hu₀⟩ := hJ
    obtain ⟨x, y, h1, _, _, _⟩ := hensel_2d G₁ G₂ x₀ y₀ 0 1 (by omega) hG₁_0 hG₂_0
      ⟨u₀, by simp [hu₀]⟩
    exact ⟨x, y, by simp [G₁] at h1; linear_combination h1⟩

end NormFormSurjective

section OddQuatMain

/-- **Theorem 9 (Refutation of Craig-Linnell in non-split division quaternion pro-`p` groups,
odd `p`).** -/
theorem sl1QuatPadicGammaK_odd_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a : ℤ_[p]) (ha : ¬ IsSquare (PadicInt.toZMod a)) (hk : 1 ≤ k) :
    ¬ UniqueProds (SL1QuatPadicGammaK p k a (p : ℤ_[p])) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha_ne : PadicInt.toZMod a ≠ 0 := by
    intro h0; exact ha (by rw [h0]; exact ⟨0, by simp⟩)
  -- Pick the odd natural lift `a_nat ∈ {1, ..., 2p - 1}` of `a mod p`.
  let a_mod : ZMod p := PadicInt.toZMod a
  let a_nat : ℕ := if a_mod.val % 2 = 1 then a_mod.val else a_mod.val + p
  have ha_nat_odd : Odd a_nat := by
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    dsimp [a_nat]
    split_ifs with h
    · exact Nat.odd_iff.mpr h
    · obtain ⟨t, ht⟩ := hp_odd
      have : a_mod.val % 2 = 0 := by omega
      exact ⟨a_mod.val / 2 + t, by omega⟩
  have ha_nat_pos : 1 ≤ a_nat := by
    have hval_ne : a_mod.val ≠ 0 := by
      intro h0
      apply ha_ne
      change a_mod = 0
      rw [← ZMod.natCast_zmod_val a_mod, h0, Nat.cast_zero]
    dsimp [a_nat]; split_ifs <;> omega
  have ha_nat_mod : (a_nat : ZMod p) = a_mod := by
    dsimp [a_nat]
    split_ifs with h
    · exact ZMod.natCast_zmod_val a_mod
    · rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  -- Parameters: `q = p ^ k`, `m = a_nat * q ^ 2` (odd), `r = (m - 1) / 2 ≥ 4`,
  -- `P = 2 * a_nat * p * q ^ 2`, `a₀ = a_nat * p * q ^ 2 - (r + 2)`.
  let q : ℕ := p ^ k
  have hq3 : 3 ≤ q := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hq_odd : Odd q := (hp.odd_of_ne_two hp2).pow
  let m : ℕ := a_nat * q ^ 2
  have hm_odd : Odd m := ha_nat_odd.mul hq_odd.pow
  let r : ℕ := (m - 1) / 2
  have h2r1 : 2 * r + 1 = m := by
    obtain ⟨t, ht⟩ := hm_odd
    dsimp [r]; omega
  have hr4 : 4 ≤ r := by
    have : 9 ≤ m := by dsimp [m]; nlinarith
    omega
  have h3m_le : 3 * m ≤ a_nat * p * q ^ 2 := by
    have hmul : 3 * (a_nat * q ^ 2) ≤ p * (a_nat * q ^ 2) := Nat.mul_le_mul_right _ hp3
    dsimp [m]; linarith
  let a₀ : ℕ := a_nat * p * q ^ 2 - (r + 2)
  have ha₀_ge : 1 ≤ a₀ := by dsimp [a₀]; omega
  have ha₀_P : 2 * a₀ + 2 * r + 4 = 2 * a_nat * p * q ^ 2 := by
    have hle : r + 2 ≤ a_nat * p * q ^ 2 := by omega
    have h2 : 2 * a₀ + 2 * r + 4 = 2 * (a_nat * p * q ^ 2) := by dsimp [a₀]; omega
    linarith
  -- Work directly in `MvPolynomial (Fin 2) ℤ_[p]` with `c = p * X 1`!
  let pal : QuaternionAlgebra (MvPolynomial (Fin 2) ℤ_[p]) (C a) 0 (C (p : ℤ_[p]) * X 1) :=
    palWord (uTilde (C a : MvPolynomial (Fin 2) ℤ_[p]) (C (p : ℤ_[p]) * X 1) (C (q : ℤ_[p])) (X 0))
      (sTilde (C a : MvPolynomial (Fin 2) ℤ_[p]) (C (p : ℤ_[p]) * X 1) (C (q : ℤ_[p]))) a₀ (midOdd r)
  have hmod5 := palWord_wordMod5 (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) (C a : MvPolynomial (Fin 2) ℤ_[p])
    (C (p : ℤ_[p]) * X 1) (X 0) a₀ (midOdd r)
  set st := accumState a₀ 0 0 0 0 (midOdd r)
  obtain ⟨hP_eq, hm_eq, hS1_eq, hS2c_eq, hSc_eq⟩ := accumState_midOdd a₀ r hr4
  have hP_val : st.1 + a₀ = 2 * a_nat * p * q ^ 2 := by dsimp [st]; linarith [hP_eq, ha₀_P]
  have hm_val : st.2.1 = m := by dsimp [st]; linarith [hm_eq, h2r1]
  let S₂c : ℤ := 16 * st.2.2.2.1 - 16 * ((st.1 + a₀ : ℕ) : ℤ) * st.2.2.1 +
    4 * (st.2.1 : ℤ) * ((st.1 + a₀ : ℕ) : ℤ) ^ 2
  let Sc : ℤ := st.2.2.2.2
  -- Show `S₂c ≡ -512 (mod p)` and `Sc ≡ 64 (mod p)` (identical to `OddSplit`, since `q^2 ∣ m`!).
  have hS2c_mod : ((S₂c : ℤ) : ZMod p) = -512 := by
    have hr_z : 2 * (r : ℤ) + 1 = (m : ℤ) := by exact_mod_cast h2r1
    have hr4 : 4 * (r : ℤ) * ((r : ℤ) + 1) = (m : ℤ) ^ 2 - 1 := by
      linear_combination ((2 * (r : ℤ) + 1) + (m : ℤ)) * hr_z
    have h4 : 12 * S₂c = 16 * ((m : ℤ) * ((m : ℤ) ^ 2 - 1) + 192 * ((m : ℤ) - 2)) := by
      have hmul4 := congrArg (4 * ·) hS2c_eq
      dsimp only [S₂c, st]
      linear_combination hmul4 + 16 * (2 * (r : ℤ) + 1) * hr4 +
        16 * ((m : ℤ) ^ 2 - 1 + 192) * hr_z
    have h3p : (3 * p : ℤ) ∣ (3 * S₂c + 3 * 512) := by
      have h1 : 4 * (3 * S₂c + 3 * 512) = 16 * (m : ℤ) * ((m : ℤ) ^ 2 - 1 + 192) := by
        linear_combination h4
      have hm_dvd : (3 * p : ℤ) ∣ (m : ℤ) * ((m : ℤ) ^ 2 - 1 + 192) := by
        have hpq : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        have hpm : (p : ℤ) ∣ (m : ℤ) := by
          dsimp [m]; push_cast
          exact dvd_mul_of_dvd_right (dvd_trans hpq (dvd_pow_self _ (by omega))) _
        by_cases hp3' : p = 3
        · subst hp3'
          have h9 : (9 : ℤ) ∣ (m : ℤ) := by
            dsimp [m]; push_cast
            have : (3 : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 := pow_dvd_pow_of_dvd hpq 2
            exact dvd_mul_of_dvd_right (by simpa using this) _
          exact dvd_mul_of_dvd_left h9 _
        · have h3_dvd : (3 : ℤ) ∣ ((m : ℤ) * ((m : ℤ) ^ 2 - 1 + 192)) := by
            have hm3 : ((m : ZMod 3) * ((m : ZMod 3) ^ 2 - 1 + 192) : ZMod 3) = 0 := by
              have h3all : ∀ z : ZMod 3, z * (z ^ 2 - 1 + 192) = 0 := by decide
              exact h3all (m : ZMod 3)
            change ((3 : ℕ) : ℤ) ∣ _
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hm3
          have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
            have : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦
              hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
            exact_mod_cast this
          exact hcop.mul_dvd h3_dvd (dvd_mul_of_dvd_left hpm _)
      have h4_dvd : (3 * p : ℤ) ∣ 4 * (3 * S₂c + 3 * 512) := by
        rw [h1, mul_assoc]; exact dvd_mul_of_dvd_right hm_dvd 16
      have hcop : IsCoprime (3 * p : ℤ) 4 := by
        have hcp : IsCoprime (p : ℤ) 4 := by
          have : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
          exact_mod_cast (this.pow_right 2)
        exact (by decide : IsCoprime (3 : ℤ) 4).mul_left hcp
      exact hcop.dvd_of_dvd_mul_left h4_dvd
    have hp_dvd : (p : ℤ) ∣ (S₂c + 512) :=
      (mul_dvd_mul_iff_left (by omega : (3 : ℤ) ≠ 0)).mp (by simpa [mul_add] using h3p)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (S₂c + 512) p).mpr hp_dvd
    push_cast at h0; linear_combination h0
  have hSc_mod : ((Sc : ℤ) : ZMod p) = 64 := by
    have hr_z : 2 * (r : ℤ) + 1 = (m : ℤ) := by exact_mod_cast h2r1
    have hr4 : 4 * (r : ℤ) * ((r : ℤ) + 1) = (m : ℤ) ^ 2 - 1 := by
      linear_combination ((2 * (r : ℤ) + 1) + (m : ℤ)) * hr_z
    have h4 : 12 * Sc = -2 * (m : ℤ) * ((m : ℤ) ^ 2 - 1) - 192 * ((m : ℤ) - 4) := by
      have hmul4 := congrArg (4 * ·) hSc_eq
      dsimp only [Sc, st]
      linear_combination hmul4 - 2 * (2 * (r : ℤ) + 1) * hr4 -
        2 * ((m : ℤ) ^ 2 - 1 + 96) * hr_z
    have h3p : (3 * p : ℤ) ∣ (3 * Sc - 3 * 64) := by
      have h1 : 4 * (3 * Sc - 3 * 64) = -2 * (m : ℤ) * ((m : ℤ) ^ 2 - 1 + 96) := by
        linear_combination h4
      have hm_dvd : (3 * p : ℤ) ∣ (m : ℤ) * ((m : ℤ) ^ 2 - 1 + 96) := by
        have hpq : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        have hpm : (p : ℤ) ∣ (m : ℤ) := by
          dsimp [m]; push_cast
          exact dvd_mul_of_dvd_right (dvd_trans hpq (dvd_pow_self _ (by omega))) _
        by_cases hp3' : p = 3
        · subst hp3'
          have h9 : (9 : ℤ) ∣ (m : ℤ) := by
            dsimp [m]; push_cast
            have : (3 : ℤ) ^ 2 ∣ (q : ℤ) ^ 2 := pow_dvd_pow_of_dvd hpq 2
            exact dvd_mul_of_dvd_right (by simpa using this) _
          exact dvd_mul_of_dvd_left h9 _
        · have h3_dvd : (3 : ℤ) ∣ ((m : ℤ) * ((m : ℤ) ^ 2 - 1 + 96)) := by
            have hm3 : ((m : ZMod 3) * ((m : ZMod 3) ^ 2 - 1 + 96) : ZMod 3) = 0 := by
              have h3all : ∀ z : ZMod 3, z * (z ^ 2 - 1 + 96) = 0 := by decide
              exact h3all (m : ZMod 3)
            change ((3 : ℕ) : ℤ) ∣ _
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hm3
          have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
            have : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦
              hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
            exact_mod_cast this
          exact hcop.mul_dvd h3_dvd (dvd_mul_of_dvd_left hpm _)
      have h4_dvd : (3 * p : ℤ) ∣ 4 * (3 * Sc - 3 * 64) := by
        rw [h1, mul_assoc]; exact dvd_mul_of_dvd_right hm_dvd (-2)
      have hcop : IsCoprime (3 * p : ℤ) 4 := by
        have hcp : IsCoprime (p : ℤ) 4 := by
          have : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
          exact_mod_cast (this.pow_right 2)
        exact (by decide : IsCoprime (3 : ℤ) 4).mul_left hcp
      exact hcop.dvd_of_dvd_mul_left h4_dvd
    have hp_dvd : (p : ℤ) ∣ (Sc - 64) :=
      (mul_dvd_mul_iff_left (by omega : (3 : ℤ) ≠ 0)).mp (by simpa [mul_sub] using h3p)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Sc - 64) p).mpr hp_dvd
    push_cast at h0; linear_combination h0
  -- Directly factor `pal.imI = C (p^(3k+1)) * F₁` and `pal.imJ = C (p^(3k)) * F₂` in `MvPolynomial (Fin 2) ℤ_[p]`!
  have hq_cast : (q : ℤ_[p]) = (p : ℤ_[p]) ^ k := by dsimp [q]; push_cast; rfl
  have hCq_pow : ∀ n : ℕ, (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ n = C ((p : ℤ_[p]) ^ (n * k)) := by
    intro n; rw [← map_pow, hq_cast, ← pow_mul, mul_comm]
  have hchoose_P : p ^ (k + 1) ∣ Nat.choose (2 * (st.1 + a₀)) 3 := by
    have h6 : 6 * Nat.choose (2 * (st.1 + a₀)) 3 =
        (2 * (st.1 + a₀)) * (2 * (st.1 + a₀) - 1) * (2 * (st.1 + a₀) - 2) := by
      have h3 : 3 ≤ 2 * (st.1 + a₀) := by rw [hP_val]; nlinarith
      have hfac := Nat.descFactorial_eq_factorial_mul_choose (2 * (st.1 + a₀)) 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_zero, mul_one] at hfac
      norm_num [Nat.factorial] at hfac; linarith
    have hdvd_2P : p ^ (2 * k + 1) ∣ (2 * (st.1 + a₀)) := by
      rw [hP_val]; dsimp [q]
      refine ⟨4 * a_nat, ?_⟩
      rw [← pow_mul p k 2, mul_comm k 2, pow_succ]; ring
    have hdvd6 : p ^ (2 * k + 1) ∣ 6 * Nat.choose (2 * (st.1 + a₀)) 3 := by
      rw [h6]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_2P _) _
    by_cases hp3' : p = 3
    · subst hp3'
      have h2 : 3 ^ (2 * k + 1) ∣ 3 * (2 * Nat.choose (2 * (st.1 + a₀)) 3) := by
        rwa [show 3 * (2 * Nat.choose (2 * (st.1 + a₀)) 3) =
          6 * Nat.choose (2 * (st.1 + a₀)) 3 by ring]
      rw [pow_succ'] at h2
      have h3 : 3 ^ (2 * k) ∣ 2 * Nat.choose (2 * (st.1 + a₀)) 3 :=
        (Nat.mul_dvd_mul_iff_left (by omega)).mp h2
      have hcop : Nat.Coprime (3 ^ (2 * k)) 2 :=
        (Nat.coprime_comm.mp (by decide : Nat.Coprime 2 3)).pow_left _
      exact dvd_trans (pow_dvd_pow 3 (by omega : k + 1 ≤ 2 * k)) (hcop.dvd_of_dvd_mul_left h3)
    · have hcop : Nat.Coprime (p ^ (2 * k + 1)) 6 := by
        refine Nat.Coprime.pow_left _ ?_
        have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun h ↦
          hp3' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
        exact h2.mul_right h3
      exact dvd_trans (pow_dvd_pow p (by omega : k + 1 ≤ 2 * k + 1))
        (hcop.dvd_of_dvd_mul_left hdvd6)
  -- Express `pal.imI - C (p^(3k+1)) * R₁` as `C (p^(3k+2)) * E₁`.
  let R₁ : MvPolynomial (Fin 2) ℤ_[p] := C (4 * (a_nat : ℤ_[p])) * X 0 + C (16 * (Sc : ℤ_[p])) * X 0 * X 1
  have hI_div : C ((p : ℤ_[p]) ^ (3 * k + 2)) ∣
      (pal.imI - C ((p : ℤ_[p]) ^ (3 * k + 1)) * R₁) := by
    obtain ⟨u, hu⟩ := hmod5.himI
    obtain ⟨dP, hdP⟩ := hchoose_P
    have hq5_dvd : C ((p : ℤ_[p]) ^ (3 * k + 2)) ∣ ((C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 5) := by
      rw [hCq_pow 5]; exact map_dvd C (pow_dvd_pow (p : ℤ_[p]) (by omega))
    have hB_eq : 2 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * X 0 * C (q : ℤ_[p]) =
        C ((p : ℤ_[p]) ^ (3 * k + 1)) * (C (4 * (a_nat : ℤ_[p])) * X 0) := by
      rw [hP_val, show ((2 * a_nat * p * q ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) =
        C ((2 * a_nat * p * q ^ 2 : ℕ) : ℤ_[p]) by rw [map_natCast],
        show (2 : MvPolynomial (Fin 2) ℤ_[p]) = C 2 by rw [map_ofNat]]
      have hC : (C (2 : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) *
            C ((2 * a_nat * p * q ^ 2 : ℕ) : ℤ_[p]) * C (q : ℤ_[p]) =
          C ((p : ℤ_[p]) ^ (3 * k + 1)) * C (4 * (a_nat : ℤ_[p])) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1; push_cast; rw [hq_cast, pow_succ (p : ℤ_[p]) (3 * k), pow_mul (p : ℤ_[p]) 3 k]; ring
      linear_combination X 0 * hC
    have hch_dvd : C ((p : ℤ_[p]) ^ (3 * k + 2)) ∣
        ((Nat.choose (2 * (st.1 + a₀)) 3 : MvPolynomial (Fin 2) ℤ_[p]) * C a * X 0 ^ 3 *
          (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3) := by
      rw [hCq_pow 3, show (Nat.choose (2 * (st.1 + a₀)) 3 : MvPolynomial (Fin 2) ℤ_[p]) =
        C ((Nat.choose (2 * (st.1 + a₀)) 3 : ℕ) : ℤ_[p]) by rw [map_natCast], hdP]
      refine ⟨C ((p : ℤ_[p]) ^ (k - 1)) * C (dP : ℤ_[p]) * C a * X 0 ^ 3, ?_⟩
      have hC2 : (C ((p ^ (k + 1) * dP : ℕ) : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) *
            C ((p : ℤ_[p]) ^ (3 * k)) =
          C ((p : ℤ_[p]) ^ (3 * k + 2)) * (C ((p : ℤ_[p]) ^ (k - 1)) * C (dP : ℤ_[p])) := by
        rw [← map_mul, ← map_mul, ← map_mul]; apply congrArg C; push_cast
        have : (p : ℤ_[p]) ^ (k + 1) * (p : ℤ_[p]) ^ (3 * k) =
            (p : ℤ_[p]) ^ (3 * k + 2) * (p : ℤ_[p]) ^ (k - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination (dP : ℤ_[p]) * this
      linear_combination C a * X 0 ^ 3 * hC2
    have h2P_dvd : C ((p : ℤ_[p]) ^ (3 * k + 2)) ∣
        (2 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * (Nat.choose (2 * st.2.1) 2 : MvPolynomial (Fin 2) ℤ_[p]) *
          (C (p : ℤ_[p]) * X 1) * X 0 * (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3) := by
      rw [hP_val, hCq_pow 3]
      have hdvd : (p : ℤ_[p]) ^ (3 * k + 2) ∣
          (((2 * a_nat * p * q ^ 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) * (p : ℤ_[p]) ^ (3 * k)) := by
        push_cast; rw [hq_cast]
        refine ⟨2 * (a_nat : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k), ?_⟩
        rw [← pow_mul (p : ℤ_[p]) k 2, mul_comm k 2, pow_add]; ring
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨2 * C w * (Nat.choose (2 * st.2.1) 2 : MvPolynomial (Fin 2) ℤ_[p]) * X 1 * X 0, ?_⟩
      rw [show ((2 * a_nat * p * q ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) =
        C ((2 * a_nat * p * q ^ 2 : ℕ) : ℤ_[p]) by rw [map_natCast]]
      have hC : (C ((2 * a_nat * p * q ^ 2 : ℕ) : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) *
            C (p : ℤ_[p]) * C ((p : ℤ_[p]) ^ (3 * k)) = C ((p : ℤ_[p]) ^ (3 * k + 2)) * C w := by
        rw [← map_mul, ← map_mul, ← map_mul, hw]
      linear_combination 2 * (Nat.choose (2 * st.2.1) 2 : MvPolynomial (Fin 2) ℤ_[p]) * X 1 * X 0 * hC
    have hSc_eq' : 16 * (Sc : MvPolynomial (Fin 2) ℤ_[p]) * (C (p : ℤ_[p]) * X 1) * X 0 * (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3 =
        C ((p : ℤ_[p]) ^ (3 * k + 1)) * (C (16 * (Sc : ℤ_[p])) * X 0 * X 1) := by
      rw [hCq_pow 3]
      have h16 : (16 : MvPolynomial (Fin 2) ℤ_[p]) * (Sc : MvPolynomial (Fin 2) ℤ_[p]) =
          C (16 * (Sc : ℤ_[p])) := by
        rw [map_mul, map_ofNat, map_intCast]
      rw [h16]
      have hC : (C (p : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) * C ((p : ℤ_[p]) ^ (3 * k)) =
          C ((p : ℤ_[p]) ^ (3 * k + 1)) := by
        rw [← map_mul, pow_succ']
      linear_combination C (16 * (Sc : ℤ_[p])) * X 0 * X 1 * hC
    have hdecomp : pal.imI - C ((p : ℤ_[p]) ^ (3 * k + 1)) * R₁ =
        (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 5 * u +
        (Nat.choose (2 * (st.1 + a₀)) 3 : MvPolynomial (Fin 2) ℤ_[p]) * C a * X 0 ^ 3 * (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3 +
        2 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * (Nat.choose (2 * st.2.1) 2 : MvPolynomial (Fin 2) ℤ_[p]) *
          (C (p : ℤ_[p]) * X 1) * X 0 * (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3 := by
      dsimp [R₁]
      linear_combination hu + hB_eq + hSc_eq'
    rw [hdecomp]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hq5_dvd u) hch_dvd) h2P_dvd
  -- Express `pal.imJ - C (p^(3k)) * R₂` as `C (p^(3k+1)) * E₂`.
  let R₂ : MvPolynomial (Fin 2) ℤ_[p] := C (2 * (a_nat : ℤ_[p])) + C (a * (S₂c : ℤ_[p])) * X 0 ^ 2
  have hJ_div : C ((p : ℤ_[p]) ^ (3 * k + 1)) ∣
      (pal.imJ - C ((p : ℤ_[p]) ^ (3 * k)) * R₂) := by
    obtain ⟨v, hv⟩ := hmod5.himJ
    have hq5_dvd : C ((p : ℤ_[p]) ^ (3 * k + 1)) ∣ ((C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 5) := by
      rw [hCq_pow 5]; exact map_dvd C (pow_dvd_pow (p : ℤ_[p]) (by omega))
    have hC_eq : 2 * ((st.2.1 : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * C (q : ℤ_[p]) =
        C ((p : ℤ_[p]) ^ (3 * k)) * C (2 * (a_nat : ℤ_[p])) := by
      rw [hm_val]; dsimp [m]
      rw [show ((a_nat * q ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) =
          C ((a_nat * q ^ 2 : ℕ) : ℤ_[p]) by rw [map_natCast],
        show (2 : MvPolynomial (Fin 2) ℤ_[p]) = C 2 by rw [map_ofNat],
        ← map_mul, ← map_mul, ← map_mul]
      apply congrArg C; push_cast; rw [hq_cast, pow_mul (p : ℤ_[p]) 3 k]; ring
    have hS2_eq : C a * X 0 ^ 2 * (16 * (st.2.2.2.1 : MvPolynomial (Fin 2) ℤ_[p]) -
        16 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * (st.2.2.1 : MvPolynomial (Fin 2) ℤ_[p]) +
        4 * (st.2.1 : MvPolynomial (Fin 2) ℤ_[p]) * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) ^ 2) * (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3 =
        C ((p : ℤ_[p]) ^ (3 * k)) * (C (a * (S₂c : ℤ_[p])) * X 0 ^ 2) := by
      rw [hCq_pow 3]
      have hS2p : C (S₂c : ℤ_[p]) = (16 * (st.2.2.2.1 : MvPolynomial (Fin 2) ℤ_[p]) -
          16 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * (st.2.2.1 : MvPolynomial (Fin 2) ℤ_[p]) +
          4 * (st.2.1 : MvPolynomial (Fin 2) ℤ_[p]) * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) ^ 2 : MvPolynomial (Fin 2) ℤ_[p]) := by
        dsimp [S₂c]; push_cast
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_intCast]
      rw [← hS2p, map_mul]; ring
    have hmP_dvd : C ((p : ℤ_[p]) ^ (3 * k + 1)) ∣
        (C a * X 0 ^ 2 * (2 * (st.2.1 : MvPolynomial (Fin 2) ℤ_[p]) * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p])) *
          (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3) := by
      rw [hm_val, hCq_pow 3]
      have hdvd : (p : ℤ_[p]) ^ (3 * k + 1) ∣ ((m : ℤ_[p]) * (p : ℤ_[p]) ^ (3 * k)) := by
        dsimp [m]; push_cast; rw [hq_cast]
        refine ⟨(a_nat : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k - 1), ?_⟩
        have hpow : (p : ℤ_[p]) ^ (3 * k + 1) * (p : ℤ_[p]) ^ (2 * k - 1) =
            ((p : ℤ_[p]) ^ k) ^ 2 * (p : ℤ_[p]) ^ (3 * k) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        linear_combination -(a_nat : ℤ_[p]) * hpow
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨C a * X 0 ^ 2 * 2 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * C w, ?_⟩
      rw [show (m : MvPolynomial (Fin 2) ℤ_[p]) = C (m : ℤ_[p]) by rw [map_natCast]]
      have hC : (C (m : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) * C ((p : ℤ_[p]) ^ (3 * k)) =
          C ((p : ℤ_[p]) ^ (3 * k + 1)) * C w := by rw [← map_mul, ← map_mul, hw]
      linear_combination C a * X 0 ^ 2 * 2 * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p]) * hC
    have hc_dvd : C ((p : ℤ_[p]) ^ (3 * k + 1)) ∣
        ((C (p : ℤ_[p]) * X 1) * (Nat.choose (2 * st.2.1) 3 : MvPolynomial (Fin 2) ℤ_[p]) *
          (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3) := by
      rw [hCq_pow 3]
      refine ⟨X 1 * (Nat.choose (2 * st.2.1) 3 : MvPolynomial (Fin 2) ℤ_[p]), ?_⟩
      have hC : (C (p : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) * C ((p : ℤ_[p]) ^ (3 * k)) =
          C ((p : ℤ_[p]) ^ (3 * k + 1)) := by
        rw [← map_mul, pow_succ']
      linear_combination X 1 * (Nat.choose (2 * st.2.1) 3 : MvPolynomial (Fin 2) ℤ_[p]) * hC
    have hdecomp : pal.imJ - C ((p : ℤ_[p]) ^ (3 * k)) * R₂ =
        (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 5 * v -
        C a * X 0 ^ 2 * (2 * (st.2.1 : MvPolynomial (Fin 2) ℤ_[p]) * ((st.1 + a₀ : ℕ) : MvPolynomial (Fin 2) ℤ_[p])) *
          (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3 +
        (C (p : ℤ_[p]) * X 1) * (Nat.choose (2 * st.2.1) 3 : MvPolynomial (Fin 2) ℤ_[p]) *
          (C (q : ℤ_[p]) : MvPolynomial (Fin 2) ℤ_[p]) ^ 3 := by
      dsimp [R₂]
      linear_combination hv + hC_eq + hS2_eq
    rw [hdecomp]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hq5_dvd v) hmP_dvd) hc_dvd
  -- Obtain exact polynomials `F₁, F₂ : MvPolynomial (Fin 2) ℤ_[p]` with `pal.imI = C (p^(3k+1)) * F₁`,
  -- `pal.imJ = C (p^(3k)) * F₂`, and exact mod-`p` reductions!
  obtain ⟨E₁, hE₁⟩ := hI_div
  obtain ⟨E₂, hE₂⟩ := hJ_div
  let F₁ : MvPolynomial (Fin 2) ℤ_[p] := R₁ + C (p : ℤ_[p]) * E₁
  let F₂ : MvPolynomial (Fin 2) ℤ_[p] := R₂ + C (p : ℤ_[p]) * E₂
  have hpalI_eq : pal.imI = C ((p : ℤ_[p]) ^ (3 * k + 1)) * F₁ := by
    dsimp [F₁]
    have hpow : (C ((p : ℤ_[p]) ^ (3 * k + 2)) : MvPolynomial (Fin 2) ℤ_[p]) =
        C ((p : ℤ_[p]) ^ (3 * k + 1)) * C (p : ℤ_[p]) := by rw [← map_mul, pow_succ]
    linear_combination hE₁ + E₁ * hpow
  have hpalJ_eq : pal.imJ = C ((p : ℤ_[p]) ^ (3 * k)) * F₂ := by
    dsimp [F₂]
    have hpow : (C ((p : ℤ_[p]) ^ (3 * k + 1)) : MvPolynomial (Fin 2) ℤ_[p]) =
        C ((p : ℤ_[p]) ^ (3 * k)) * C (p : ℤ_[p]) := by rw [← map_mul, pow_succ]
    linear_combination hE₂ + E₂ * hpow
  -- Reductions modulo `p` of `F₁` and `F₂`.
  have htoZ_p : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have hF₁_modp : MvPolynomial.map (PadicInt.toZMod (p := p)) F₁ =
      C (4 * a_mod) * X 0 + C 1024 * X 0 * X 1 := by
    dsimp [F₁, R₁]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, htoZ_p, map_zero,
      zero_mul, add_zero]
    simp only [map_ofNat, map_natCast, map_intCast, ha_nat_mod, hSc_mod]
    ring
  have hF₂_modp : MvPolynomial.map (PadicInt.toZMod (p := p)) F₂ =
      C (2 * a_mod) - C (512 * a_mod) * X 0 ^ 2 := by
    dsimp [F₂, R₂]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, htoZ_p,
      map_zero, zero_mul, add_zero]
    simp only [map_ofNat, map_natCast, map_intCast, ha_nat_mod, hS2c_mod, map_neg]
    change 2 * C a_mod + C a_mod * -512 * X 0 ^ 2 = 2 * C a_mod - 512 * C a_mod * X 0 ^ 2
    ring
  -- Initial root `(t₀, c̃₀) = (16⁻¹, -a_mod * 256⁻¹) (mod p)`.
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2_ne
  have h256_ne : (256 : ZMod p) ≠ 0 := by
    rw [show (256 : ZMod p) = 2 ^ 8 by norm_num]; exact pow_ne_zero 8 h2_ne
  let t₀_mod : ZMod p := (16 : ZMod p)⁻¹
  let ct₀_mod : ZMod p := -a_mod * (256 : ZMod p)⁻¹
  let t₀ : ℤ_[p] := (t₀_mod.val : ℤ_[p])
  let ct₀ : ℤ_[p] := (ct₀_mod.val : ℤ_[p])
  have ht₀_mod : PadicInt.toZMod t₀ = t₀_mod := by simp [t₀]
  have hct₀_mod : PadicInt.toZMod ct₀ = ct₀_mod := by simp [ct₀]
  have hmodp_eval : ∀ (P : MvPolynomial (Fin 2) ℤ_[p]) (t ct : ℤ_[p]),
      PadicInt.toZMod (eval2 P t ct) =
        eval2 (MvPolynomial.map (PadicInt.toZMod (p := p)) P)
          (PadicInt.toZMod t) (PadicInt.toZMod ct) := by
    intro P t ct
    dsimp [eval2]
    change PadicInt.toZMod (MvPolynomial.eval₂ (RingHom.id ℤ_[p]) ![t, ct] P) = _
    rw [MvPolynomial.hom_eval₂]
    have hvec : (fun i ↦ PadicInt.toZMod (![t, ct] i)) =
        ![PadicInt.toZMod t, PadicInt.toZMod ct] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, RingHom.comp_id, ← MvPolynomial.eval_map]
  have hF₁_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 F₁ t₀ ct₀ := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not, hmodp_eval, hF₁_modp, ht₀_mod, hct₀_mod]
    simp only [eval2_add, eval2_mul, eval2_C, eval2_X0, eval2_X1, t₀_mod, ct₀_mod]
    have hmul : (1024 : ZMod p) * (256 : ZMod p)⁻¹ = 4 := by
      rw [show (1024 : ZMod p) = 4 * 256 by norm_num, mul_assoc, mul_inv_cancel₀ h256_ne, mul_one]
    calc 4 * a_mod * (16 : ZMod p)⁻¹ + 1024 * (16 : ZMod p)⁻¹ * (-a_mod * (256 : ZMod p)⁻¹)
        = (4 - 1024 * (256 : ZMod p)⁻¹) * a_mod * (16 : ZMod p)⁻¹ := by ring
      _ = 0 := by rw [hmul, sub_self, zero_mul, zero_mul]
  have hF₂_0 : (p : ℤ_[p]) ^ 1 ∣ eval2 F₂ t₀ ct₀ := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not, hmodp_eval, hF₂_modp, ht₀_mod, hct₀_mod]
    simp only [eval2_sub, eval2_mul, eval2_pow, eval2_C, eval2_X0, t₀_mod]
    have hmul : (512 : ZMod p) * ((16 : ZMod p)⁻¹) ^ 2 = 2 := by
      rw [show (512 : ZMod p) = 2 * 16 * 16 by norm_num, sq]
      calc 2 * 16 * 16 * ((16 : ZMod p)⁻¹ * (16 : ZMod p)⁻¹)
          = 2 * (16 * (16 : ZMod p)⁻¹) * (16 * (16 : ZMod p)⁻¹) := by ring
        _ = 2 := by rw [mul_inv_cancel₀ h16_ne, mul_one, mul_one]
    calc 2 * a_mod - 512 * a_mod * (16 : ZMod p)⁻¹ ^ 2
        = a_mod * (2 - 512 * (16 : ZMod p)⁻¹ ^ 2) := by ring
      _ = 0 := by rw [hmul, sub_self, mul_zero]
  have hJ_unit : IsUnit (eval2 (jacobianDet F₁ F₂) t₀ ct₀) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero]
    simp only [jacobianDet, eval2_sub, eval2_mul, map_sub, map_mul, hmodp_eval,
      ← MvPolynomial.pderiv_map, hF₁_modp, hF₂_modp, ht₀_mod, hct₀_mod]
    simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      eval2_add, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_X1, eval2_zero,
      eval2_two, Nat.cast_ofNat, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one,
      t₀_mod, ct₀_mod]
    have hval :
        0 - 1024 * (16 : ZMod p)⁻¹ * (0 - 512 * a_mod * (2 * (16 : ZMod p)⁻¹ ^ (2 - 1))) =
          4096 * a_mod := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      have hsq : (16 : ZMod p)⁻¹ * (16 : ZMod p)⁻¹ = (256 : ZMod p)⁻¹ := by
        rw [← mul_inv, show (16 : ZMod p) * 16 = 256 by norm_num]
      calc 0 - 1024 * (16 : ZMod p)⁻¹ * (0 - 512 * a_mod * (2 * (16 : ZMod p)⁻¹))
          = 4096 * a_mod * (256 * ((16 : ZMod p)⁻¹ * (16 : ZMod p)⁻¹)) := by ring
        _ = 4096 * a_mod * (256 * (256 : ZMod p)⁻¹) := by rw [hsq]
        _ = 4096 * a_mod := by rw [mul_inv_cancel₀ h256_ne, mul_one]
    have h4096 : (4096 : ZMod p) ≠ 0 := by
      rw [show (4096 : ZMod p) = 2 ^ 12 by norm_num]; exact pow_ne_zero 12 h2_ne
    rw [hval]
    exact mul_ne_zero h4096 ha_ne
  obtain ⟨u₀, hu₀⟩ := hJ_unit
  obtain ⟨t, ct, ht1, ht2, htdiff, hctdiff⟩ :=
    hensel_2d F₁ F₂ t₀ ct₀ 0 1 (by omega) hF₁_0 hF₂_0 ⟨u₀, by simp [hu₀]⟩
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, zero_sub, pow_one, dvd_neg] at htdiff
    have h0' : PadicInt.toZMod t₀ = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      exact htdiff
    rw [ht₀_mod] at h0'
    exact inv_ne_zero h16_ne h0'
  have hct_mod_ne : PadicInt.toZMod ct ≠ 0 := by
    have hsub0 : PadicInt.toZMod (ct - ct₀) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      simpa using hctdiff
    rw [map_sub, hct₀_mod, sub_eq_zero] at hsub0
    rw [hsub0]
    exact mul_ne_zero (neg_ne_zero.mpr ha_ne) (inv_ne_zero h256_ne)
  -- Solve `x ^ 2 - a * y ^ 2 = ct` in `ℤ_[p]`.
  obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_eq_padic hp2 ha_ne hct_mod_ne
  have hxy_ne : x ^ 2 - a * y ^ 2 ≠ 0 := by
    rw [hxy]
    intro h0; rw [h0, map_zero] at hct_mod_ne; exact hct_mod_ne rfl
  -- Evaluate `pal` at `(t, ct)` and apply the quaternion bridge!
  let ev : MvPolynomial (Fin 2) ℤ_[p] →+* ℤ_[p] := MvPolynomial.eval₂Hom (RingHom.id ℤ_[p]) ![t, ct]
  have hev_eq : ∀ P : MvPolynomial (Fin 2) ℤ_[p], ev P = eval2 P t ct := fun _ ↦ rfl
  have ⟨hI_map, hJ_map⟩ := quatMap_palWord_imI_imJ ev
    (a := (C a : MvPolynomial (Fin 2) ℤ_[p])) (c := C (p : ℤ_[p]) * X 1) (q := C (q : ℤ_[p])) (t := X 0)
    (a' := a) (c' := (p : ℤ_[p]) * ct) (q' := (q : ℤ_[p])) (t' := t)
    (by simp [ev])
    (by simp [ev, map_mul, MvPolynomial.eval₂Hom_X'])
    (by simp [ev]) (by simp [ev, MvPolynomial.eval₂Hom_X']) a₀ (midOdd r)
  have hI_zero : (palWord (uTilde a ((p : ℤ_[p]) * (x ^ 2 - a * y ^ 2)) (q : ℤ_[p]) t)
      (sTilde a ((p : ℤ_[p]) * (x ^ 2 - a * y ^ 2)) (q : ℤ_[p])) a₀ (midOdd r)).imI = 0 := by
    rw [hxy, ← hI_map]
    change ev pal.imI = 0
    rw [hpalI_eq, map_mul, hev_eq F₁, ht1, mul_zero]
  have hJ_zero : (palWord (uTilde a ((p : ℤ_[p]) * (x ^ 2 - a * y ^ 2)) (q : ℤ_[p]) t)
      (sTilde a ((p : ℤ_[p]) * (x ^ 2 - a * y ^ 2)) (q : ℤ_[p])) a₀ (midOdd r)).imJ = 0 := by
    rw [hxy, ← hJ_map]
    change ev pal.imJ = 0
    rw [hpalJ_eq, map_mul, hev_eq F₂, ht2, mul_zero]
  have hdu : IsUnit (1 - a * (q : ℤ_[p]) ^ 2 * t ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[p]) - a * (p : ℤ_[p]) ^ (k * 2) * t ^ 2 =
      1 + (p : ℤ_[p]) ^ (k * 2) * (-(a * t ^ 2)) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have hds : IsUnit (1 - (p : ℤ_[p]) * (x ^ 2 - a * y ^ 2) * (q : ℤ_[p]) ^ 2) := by
    rw [hq_cast, ← pow_mul, show (1 : ℤ_[p]) - (p : ℤ_[p]) * (x ^ 2 - a * y ^ 2) *
      (p : ℤ_[p]) ^ (k * 2) =
      1 + (p : ℤ_[p]) ^ (k * 2) * (-((p : ℤ_[p]) * (x ^ 2 - a * y ^ 2))) by ring]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have h2q_ne : (2 : ℤ_[p]) * (q : ℤ_[p]) ≠ 0 := by
    rw [hq_cast]
    exact mul_ne_zero two_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))
  exact sl1Quat_not_uniqueProds_of_palWord (p := p) (k := k) (Or.inl ⟨hp2, hk⟩)
    a (p : ℤ_[p]) (q : ℤ_[p]) t x y
    (by rw [hq_cast]; exact dvd_mul_left _ 2)
    h2q_ne ht_ne hxy_ne hdu hds
    (by rw [hq_cast]; exact dvd_pow_self _ (by omega))
    a₀ ha₀_ge (midOdd r) (midOdd_ge_one r) (midOdd_reverse r) hI_zero hJ_zero

/-- **Corollary 11a (Non-diffuseness of non-split division quaternion pro-`p` groups, odd `p`).** -/
theorem sl1QuatPadicGammaK_odd_not_diffuse (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a : ℤ_[p]) (ha : ¬ IsSquare (PadicInt.toZMod a)) (hk : 1 ≤ k) :
    ¬ Collision.Diffuse (SL1QuatPadicGammaK p k a (p : ℤ_[p])) := by
  intro hdiff
  exact sl1QuatPadicGammaK_odd_not_uniqueProds p k hp2 a ha hk inferInstance

end OddQuatMain

end Collision.Uniform.Proof
end
