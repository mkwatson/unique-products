module

public import Order.Kappa.Spectrum.Descent
public import Order.Kappa.Spectrum.ZMod

/-!
# Universal Logarithmic Floors for Residually-`p` Groups and `SL_n^k(ℤ_p)`

This module proves the six universal logarithmic floor theorems from `Order.Kappa.Spectrum.Statement`:
`clog_two_add_two_le_mUnit_of_isResiduallyPGroup`,
`clog_two_add_two_le_m2_of_isResiduallyPGroup`,
`clog_two_add_two_le_unitSupport_of_isResiduallyPGroup`,
`slnPadicGammaK_isResiduallyPGroup`,
`clog_two_add_two_le_mUnit_slnPadicGammaK`, and
`clog_two_add_two_le_unitSupport_slnPadicGammaK`.
-/

@[expose] public section

namespace Spectrum.Proof

open Collision Finset
open scoped Pointwise

universe u v

/-! ### Universal logarithmic floors for residually-`p` groups -/

/-- **Universal logarithmic unit-defect lower bound for residually-`p` groups**: for every prime
`p` and every residually-(finite `p`-group) `G`, `⌈log₂ p⌉ + 2 ≤ mUnit G`. -/
theorem clog_two_add_two_le_mUnit_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsResiduallyPGroup p G) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.mUnit G :=
  (clog_two_add_two_le_mUnit_zmod p).trans (mUnit_zmod_le_of_isResiduallyPGroup hG)

/-- **Universal logarithmic collision-spectrum lower bound for residually-`p` groups**: for every
prime `p`, every residually-(finite `p`-group) `G`, and every `k ≥ 2`,
`⌈log₂ p⌉ + 2 ≤ m2 G k`. -/
theorem clog_two_add_two_le_m2_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsResiduallyPGroup p G) {k : ℕ} (hk : 2 ≤ k) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.m2 G k :=
  (clog_two_add_two_le_mUnit_of_isResiduallyPGroup hG).trans
    ((mUnit_le_m2_two G).trans (m2_mono G hk))

/-- **Universal logarithmic unit-support lower bound for residually-`p` group rings**: over every
nontrivial semiring `R` without zero divisors and every residually-(finite `p`-group) `G`, every
nontrivial unit pair has total support at least `⌈log₂ p⌉ + 2`. -/
theorem clog_two_add_two_le_unitSupport_of_isResiduallyPGroup
    (R : Type u) {G : Type v} [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    {p : ℕ} [Fact p.Prime] (hG : IsResiduallyPGroup p G) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.unitSupport R G :=
  (clog_two_add_two_le_mUnit_of_isResiduallyPGroup hG).trans (mUnit_le_unitSupport R G)

/-! ### Principal congruence subgroups `SL_n^k(ℤ_p)` -/

section SLnPadic

/-- In any ring `R`, if `r ≥ 1`, raising `1 + p^r * C` to the `p`-th power increases
the `p`-adic congruence depth by at least `1`. -/
private lemma one_add_pow_mul_pow {R : Type*} [Ring R] {p r : ℕ} (hr : 1 ≤ r)
    (C : R) :
    ∃ C' : R, (1 + ((p ^ r : ℕ) : R) * C) ^ p = 1 + ((p ^ (r + 1) : ℕ) : R) * C' := by
  have hcomm : Commute (((p ^ r : ℕ) : R) * C) (1 : R) := Commute.one_right _
  rw [add_comm, hcomm.add_pow]
  have h0 : ∑ j ∈ Finset.range (p + 1),
      (((p ^ r : ℕ) : R) * C) ^ j * (1 : R) ^ (p - j) * (p.choose j : R) =
      1 + ∑ j ∈ Finset.Ico 1 (p + 1),
        (((p ^ r : ℕ) : R) * C) ^ j * (p.choose j : R) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [h0]
  have hterm : ∀ j ∈ Finset.Ico 1 (p + 1),
      ∃ T : R, (((p ^ r : ℕ) : R) * C) ^ j * (p.choose j : R) =
        ((p ^ (r + 1) : ℕ) : R) * T := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hmul_pow : (((p ^ r : ℕ) : R) * C) ^ j = ((p ^ (r * j) : ℕ) : R) * C ^ j := by
      have hcomm' : Commute ((p ^ r : ℕ) : R) C := Nat.cast_commute _ C
      rw [hcomm'.mul_pow, ← Nat.cast_pow, ← pow_mul]
    rw [hmul_pow]
    by_cases hj_eq : j = 1
    · subst hj_eq
      refine ⟨C, ?_⟩
      simp only [mul_one, pow_one, Nat.choose_one_right]
      rw [pow_succ, Nat.cast_mul, mul_assoc, ← (Nat.cast_commute p C).eq, ← mul_assoc]
    · have hj2 : 2 ≤ j := by omega
      have hle : r + 1 ≤ r * j := by nlinarith
      refine ⟨((p ^ (r * j - (r + 1)) : ℕ) : R) * C ^ j * (p.choose j : R), ?_⟩
      have hpow_split : p ^ (r * j) = p ^ (r + 1) * p ^ (r * j - (r + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow_split, Nat.cast_mul]
      simp only [mul_assoc]
  choose T hT using hterm
  refine ⟨∑ j ∈ (Finset.Ico 1 (p + 1)).attach, T j.1 j.2, ?_⟩
  rw [Finset.mul_sum]
  congr 1
  rw [← Finset.sum_attach (s := Finset.Ico 1 (p + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ hT j.1 j.2

/-- Iterating `one_add_pow_mul_pow`: `(1 + p * C) ^ (p ^ t) = 1 + p ^ (t + 1) * C_t`. -/
private lemma one_add_mul_pow_prime_pow {R : Type*} [Ring R] {p : ℕ}
    (C : R) (t : ℕ) :
    ∃ C' : R, (1 + (p : R) * C) ^ (p ^ t) = 1 + ((p ^ (t + 1) : ℕ) : R) * C' := by
  induction t with
  | zero =>
    exact ⟨C, by simp⟩
  | succ t ih =>
    obtain ⟨Ct, hCt⟩ := ih
    rw [pow_succ, pow_mul, hCt]
    exact one_add_pow_mul_pow (by omega) Ct

/-- Every principal congruence subgroup `SL_n^k(ℤ_p)` (`k ≥ 1`) is residually a finite `p`-group. -/
theorem slnPadicGammaK_isResiduallyPGroup (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    IsResiduallyPGroup p (SLnPadicGammaK n p k) := by
  intro g hg
  have hval_ne : ((g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
      Matrix (Fin n) (Fin n) ℤ_[p]) ≠ 1 := by
    intro heq
    apply hg
    apply Subtype.ext
    apply Subtype.ext
    exact heq
  have hex_ij : ∃ i j : Fin n,
      ((g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) : Matrix (Fin n) (Fin n) ℤ_[p]) i j ≠
        (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j := by
    by_contra hall
    push Not at hall
    exact hval_ne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex_ij
  have hex_m : ∃ m₀ : ℕ,
      PadicInt.toZModPow m₀
          (((g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
            Matrix (Fin n) (Fin n) ℤ_[p]) i₀ j₀) ≠
        PadicInt.toZModPow m₀ ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i₀ j₀) := by
    by_contra hall
    push Not at hall
    exact hij (PadicInt.ext_of_toZModPow.mp hall)
  obtain ⟨m₀, hm₀⟩ := hex_m
  let m : ℕ := max m₀ k
  have hm₀_le : m₀ ≤ m := le_max_left _ _
  have hk_le : k ≤ m := le_max_right _ _
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  -- Reduction homomorphism `SL_n^k(ℤ_p) → SL_n(ℤ / p^m ℤ)`.
  let φm : SLnPadicGammaK n p k →* Matrix.SpecialLinearGroup (Fin n) (ZMod (p ^ m)) :=
    (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m))).comp
      (SLnPadicGammaK n p k).subtype
  let N : Subgroup (SLnPadicGammaK n p k) := φm.ker
  have hgN : g ∉ N := by
    intro hmem
    have h1 : φm g = 1 := hmem
    have hentry : ((φm g : Matrix.SpecialLinearGroup (Fin n) (ZMod (p ^ m))) :
        Matrix (Fin n) (Fin n) (ZMod (p ^ m))) i₀ j₀ =
        (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) i₀ j₀ := by
      rw [h1]; rfl
    have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hm₀_le) (ZMod (p ^ m₀))) hentry
    have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := p) m₀ m hm₀_le
    have hlhs : ZMod.castHom (pow_dvd_pow p hm₀_le) (ZMod (p ^ m₀))
        (PadicInt.toZModPow m (((g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
          Matrix (Fin n) (Fin n) ℤ_[p]) i₀ j₀)) =
        PadicInt.toZModPow m₀ (((g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
          Matrix (Fin n) (Fin n) ℤ_[p]) i₀ j₀) :=
      RingHom.congr_fun hcomp _
    have hrhs : ZMod.castHom (pow_dvd_pow p hm₀_le) (ZMod (p ^ m₀))
        ((1 : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) i₀ j₀) =
        PadicInt.toZModPow m₀ ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i₀ j₀) := by
      by_cases h : i₀ = j₀ <;>
        simp only [Matrix.one_apply, h, ↓reduceIte, map_one, map_zero]
    exact hm₀ (hlhs.symm.trans (hcast.trans hrhs))
  -- Quotient `SL_n^k(ℤ_p) ⧸ N` injects into `ker(SL_n(ℤ/p^mℤ) → SL_n(ℤ/p^kℤ))`.
  let ψ : Matrix.SpecialLinearGroup (Fin n) (ZMod (p ^ m)) →*
      Matrix.SpecialLinearGroup (Fin n) (ZMod (p ^ k)) :=
    Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow p hk_le) (ZMod (p ^ k)))
  have himg : ∀ x : SLnPadicGammaK n p k, φm x ∈ ψ.ker := by
    intro x
    change ψ (φm x) = 1
    have hx : (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)))
        x.1 = 1 := x.2
    apply Subtype.ext
    ext i j
    have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := p) k m hk_le
    have h1 : (ψ (φm x) : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j =
        (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) x.1 :
          Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j :=
      RingHom.congr_fun hcomp (x.1.1 i j)
    rw [h1, hx]
  let φm' : SLnPadicGammaK n p k →* ψ.ker := φm.codRestrict ψ.ker himg
  have hker_eq : φm'.ker = N := by
    ext x
    simp [φm', N, MonoidHom.mem_ker]
  let ι : SLnPadicGammaK n p k ⧸ N →* ψ.ker :=
    QuotientGroup.lift N φm' (fun x hx ↦ by rw [← hker_eq] at hx; exact hx)
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hx : x ∈ N := by
      rw [← hker_eq, MonoidHom.mem_ker]
      exact hq
    exact (QuotientGroup.eq_one_iff x).mpr hx
  have hFin_SL : Finite (Matrix.SpecialLinearGroup (Fin n) (ZMod (p ^ m))) :=
    Finite.of_injective (fun A : Matrix.SpecialLinearGroup (Fin n) (ZMod (p ^ m)) ↦ A.1)
      Subtype.val_injective
  have hFin_ker : Finite ψ.ker := inferInstance
  have hFin_Q : Finite (SLnPadicGammaK n p k ⧸ N) := Finite.of_injective ι hι_inj
  -- Every matrix `A ∈ ψ.ker` satisfies `A ≡ 1 (mod p)`, hence `A ^ (p ^ m) = 1`.
  have hP_ker : IsPGroup p ψ.ker := by
    intro A
    refine ⟨m, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (A.1.1 : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) ^ (p ^ m) = 1
    let D : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) := A.1.1 - 1
    let C : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) :=
      fun i j ↦ (((D i j).val / p : ℕ) : ZMod (p ^ m))
    have hD : D = ((p : ℕ) : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) * C := by
      ext i j
      have hψA : ψ A.1 = 1 := A.2
      have hmodk : ZMod.castHom (pow_dvd_pow p hk_le) (ZMod (p ^ k)) (D i j) = 0 := by
        have hAij : ZMod.castHom (pow_dvd_pow p hk_le) (ZMod (p ^ k)) (A.1.1 i j) =
            (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j := by
          have := congrFun (congrFun (congrArg Subtype.val hψA) i) j
          exact this
        simp only [D, Matrix.sub_apply, map_sub, hAij]
        by_cases h : i = j <;>
          simp only [Matrix.one_apply, h, ↓reduceIte, map_one, map_zero, sub_self]
      have hdvd_k : p ^ k ∣ (D i j).val := by
        have hcast : ((D i j).val : ZMod (p ^ k)) = 0 := by
          rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hk_le) (ZMod (p ^ k))),
            ZMod.natCast_zmod_val]
          exact hmodk
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd_p : p ∣ (D i j).val := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd_k
      have hval_eq : (D i j).val = p * ((D i j).val / p) := (Nat.mul_div_cancel' hdvd_p).symm
      have hDij : D i j = (p : ZMod (p ^ m)) * C i j := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (D i j), hval_eq, Nat.cast_mul]
      rw [hDij, Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Matrix.natCast_apply]
      · intro r _ hr
        simp [Matrix.natCast_apply, hr.symm]
      · intro hnot
        exact (hnot (mem_univ i)).elim
    have hA_eq : (A.1.1 : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) =
        1 + ((p : ℕ) : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) * C := by
      rw [← hD]
      simp [D]
    obtain ⟨C', hC'⟩ := one_add_mul_pow_prime_pow (p := p) C m
    rw [hA_eq, hC']
    have hpm0 : ((p ^ (m + 1) : ℕ) : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) = 0 := by
      ext i j
      have h0 : ((p ^ (m + 1) : ℕ) : ZMod (p ^ m)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (Nat.le_succ m)
      by_cases h : i = j <;> simp [Matrix.natCast_apply, h, h0]
    rw [hpm0, zero_mul, add_zero]
  exact ⟨N, inferInstance, hFin_Q, hP_ker.of_injective ι hι_inj, hgN⟩

/-- **Logarithmic unit-defect and non-UP support floor for `SL_n^k(ℤ_p)`**: for every prime `p`,
every `n : ℕ`, and every `k ≥ 1`, `⌈log₂ p⌉ + 2 ≤ mUnit (SL_n^k(ℤ_p)) ≤ m2 (SL_n^k(ℤ_p); 2)`. -/
theorem clog_two_add_two_le_mUnit_slnPadicGammaK (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.mUnit (SLnPadicGammaK n p k) :=
  clog_two_add_two_le_mUnit_of_isResiduallyPGroup (slnPadicGammaK_isResiduallyPGroup n p k hk)

/-- **Logarithmic group-ring unit-support floor for `SL_n^k(ℤ_p)`**: over every nontrivial
semiring `R` without zero divisors, every nontrivial unit pair in `R[SL_n^k(ℤ_p)]` (`k ≥ 1`) has
total support at least `⌈log₂ p⌉ + 2`. -/
theorem clog_two_add_two_le_unitSupport_slnPadicGammaK
    (R : Type u) [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.unitSupport R (SLnPadicGammaK n p k) :=
  clog_two_add_two_le_unitSupport_of_isResiduallyPGroup R
    (slnPadicGammaK_isResiduallyPGroup n p k hk)

end SLnPadic

end Spectrum.Proof
end
