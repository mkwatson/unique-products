module

public import Order.HigherRank.Cocompact.Statement
public import Order.HigherRank.Cocompact.NetBarrier
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Algebraic structure of the arithmetic lattice `PSL2x2Lattice`

Proves that `QuatOrder` has no nontrivial zero-norm elements (`quatOrder_no_zero_norm`), that its
real matrix representations are projectively net (`quatNormOne_projectively_net`), and that the
quotient lattice `PSL2x2Lattice = 𝒪_D¹ / {±1}` is torsion-free (`psl2x2Lattice_torsionFree`) and
contains no nontrivial Klein-bottle relations (`psl2x2Lattice_no_klein_relation`). Zero-norm
nonexistence follows by infinite descent modulo the prime `π = 2 + φ` of norm `5`, while
projective netness evaluates Chebyshev polynomials `Tₙ` at both real places to force `x₀ ∈ {±1, 0}`
and rules out `x₀ = 0` modulo `π`.
-/

@[expose] public section

namespace Collision.Cocompact.Proof

open Matrix Polynomial

/-! ### Arithmetic of `GoldenRing = ℤ[φ]` modulo `π = 2 + φ` -/

private def piGolden : GoldenRing := ⟨2, 1⟩
private def piConj : GoldenRing := ⟨3, -1⟩

private lemma piGolden_mul_piConj : piGolden * piConj = 5 := by
  apply QuadraticAlgebra.ext <;> simp [piGolden, piConj]

private lemma piGolden_mul_eq_zero {z : GoldenRing} (h : piGolden * z = 0) : z = 0 := by
  have h5 : (5 : GoldenRing) * z = 0 := by
    calc (5 : GoldenRing) * z = piConj * (piGolden * z) := by rw [← mul_assoc, mul_comm piConj, piGolden_mul_piConj]
      _ = 0 := by rw [h, mul_zero]
  have hre := congrArg QuadraticAlgebra.re h5
  have him := congrArg QuadraticAlgebra.im h5
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
    zero_mul, mul_zero, add_zero] at hre him
  exact QuadraticAlgebra.ext (by simp only [QuadraticAlgebra.re_zero]; omega)
    (by simp only [QuadraticAlgebra.im_zero]; omega)

/-- Reduction homomorphism `ℤ[φ] →+* ℤ/5ℤ` with kernel `(2 + φ)`, sending `a + bφ ↦ a + 3b`. -/
private def goldenMod5 : GoldenRing →+* ZMod 5 where
  toFun z := (z.re : ZMod 5) + 3 * (z.im : ZMod 5)
  map_one' := by change ((1 : ℤ) : ZMod 5) + 3 * ((0 : ℤ) : ZMod 5) = 1; norm_num
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, Int.cast_add, Int.cast_mul]
    ring_nf
    have h9 : (9 : ZMod 5) = 4 := by decide
    rw [h9]
  map_zero' := by simp
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

private lemma goldenMod5_piGolden : goldenMod5 piGolden = 0 := by
  change ((2 : ℤ) : ZMod 5) + 3 * ((1 : ℤ) : ZMod 5) = 0; decide

/-- `ℓ¹`-size of an element of `GoldenRing = ℤ[φ]`. -/
private def gSize (z : GoldenRing) : ℕ := z.re.natAbs + z.im.natAbs

private lemma gSize_eq_zero_iff {z : GoldenRing} : gSize z = 0 ↔ z = 0 := by
  constructor
  · intro h
    simp only [gSize, Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at h
    exact QuadraticAlgebra.ext h.1 h.2
  · rintro rfl; simp [gSize]

/-- Every element in the kernel of `goldenMod5` is divisible by `π = 2 + φ` with strictly smaller
`ℓ¹`-norm when nonzero. -/
private lemma exists_piGolden_mul_of_mod5 {z : GoldenRing} (hz : goldenMod5 z = 0) :
    ∃ y : GoldenRing, z = piGolden * y ∧ (z ≠ 0 → gSize y < gSize z) := by
  have h5 : (5 : ℤ) ∣ z.re + 3 * z.im :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by simpa [goldenMod5] using hz)
  obtain ⟨q, hq⟩ := h5
  refine ⟨⟨(3 * z.re - z.im) / 5, (-z.re + 2 * z.im) / 5⟩, ?_, ?_⟩
  · have hdiv1 : 5 * ((3 * z.re - z.im) / 5) = 3 * z.re - z.im := by omega
    have hdiv2 : 5 * ((-z.re + 2 * z.im) / 5) = -z.re + 2 * z.im := by omega
    apply QuadraticAlgebra.ext <;> simp only [piGolden, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, one_mul] <;> omega
  · intro hne
    have hne_or : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h; push Not at h; exact hne (QuadraticAlgebra.ext h.1 h.2)
    have hdiv1 : 5 * ((3 * z.re - z.im) / 5) = 3 * z.re - z.im := by omega
    have hdiv2 : 5 * ((-z.re + 2 * z.im) / 5) = -z.re + 2 * z.im := by omega
    simp only [gSize]; omega

private lemma zmod5_sq_sub_two_sq {a b : ZMod 5} (h : a ^ 2 - 2 * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  revert a b h; decide

private lemma zmod5_sq_eq_zero {a : ZMod 5} (h : a ^ 2 = 0) : a = 0 := by revert a h; decide

private lemma zmod5_neg_two_sq_ne_one (a : ZMod 5) : -(2 : ZMod 5) * a ^ 2 ≠ 1 := by
  revert a; decide

private lemma quatOrder_norm_re (x : QuatOrder) :
    (x * star x).re =
      x.re ^ 2 - 2 * x.imI ^ 2 - piGolden * x.imJ ^ 2 + 2 * piGolden * x.imK ^ 2 := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, piGolden]
  ring

/-- Division algebra property: `QuatOrder` has no nontrivial elements of reduced norm `0`. -/
theorem quatOrder_no_zero_norm (x : QuatOrder) (hx : x * star x = 0) : x = 0 := by
  have hre : x.re ^ 2 - 2 * x.imI ^ 2 - piGolden * x.imJ ^ 2 + 2 * piGolden * x.imK ^ 2 = 0 := by
    rw [← quatOrder_norm_re x, hx]; rfl
  let measure : QuatOrder → ℕ := fun q => gSize q.re + gSize q.imI + gSize q.imJ + gSize q.imK
  have hle_part : ∀ (a b : GoldenRing), a = piGolden * b →
      (a ≠ 0 → gSize b < gSize a) → gSize b ≤ gSize a := fun a b hab hlt => by
    by_cases ha : a = 0
    · obtain rfl : b = 0 := piGolden_mul_eq_zero (hab.symm.trans ha); subst ha; simp
    · exact (hlt ha).le
  suffices h : ∀ N : ℕ, ∀ q : QuatOrder, measure q ≤ N →
      q.re ^ 2 - 2 * q.imI ^ 2 - piGolden * q.imJ ^ 2 + 2 * piGolden * q.imK ^ 2 = 0 →
      q = 0 from h (measure x) x le_rfl hre
  intro N
  induction N with
  | zero =>
    intro q hle _
    simp only [measure, Nat.le_zero, Nat.add_eq_zero_iff, gSize_eq_zero_iff] at hle
    exact QuaternionAlgebra.ext hle.1.1.1 hle.1.1.2 hle.1.2 hle.2
  | succ N ih =>
    intro q hle hq
    by_cases hq0 : q = 0
    · exact hq0
    · have hmod1 : (goldenMod5 q.re) ^ 2 - 2 * (goldenMod5 q.imI) ^ 2 = 0 := by
        have hm := congrArg goldenMod5 hq
        simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, goldenMod5_piGolden,
          zero_mul, mul_zero, sub_zero, add_zero] at hm
        exact hm
      obtain ⟨hr0, hi0⟩ := zmod5_sq_sub_two_sq hmod1
      obtain ⟨y0, hy0, hlt0⟩ := exists_piGolden_mul_of_mod5 hr0
      obtain ⟨y1, hy1, hlt1⟩ := exists_piGolden_mul_of_mod5 hi0
      have hdiv : piGolden * y0 ^ 2 - 2 * piGolden * y1 ^ 2 - q.imJ ^ 2 + 2 * q.imK ^ 2 = 0 := by
        apply piGolden_mul_eq_zero
        calc piGolden * (piGolden * y0 ^ 2 - 2 * piGolden * y1 ^ 2 - q.imJ ^ 2 + 2 * q.imK ^ 2)
            = (piGolden * y0) ^ 2 - 2 * (piGolden * y1) ^ 2 -
                piGolden * q.imJ ^ 2 + 2 * piGolden * q.imK ^ 2 := by ring
          _ = 0 := by rw [← hy0, ← hy1]; exact hq
      have hmod2 : (goldenMod5 q.imJ) ^ 2 - 2 * (goldenMod5 q.imK) ^ 2 = 0 := by
        have hm := congrArg goldenMod5 hdiv
        simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, goldenMod5_piGolden,
          zero_mul, mul_zero, sub_zero, zero_sub] at hm
        exact neg_eq_zero.mp (by linear_combination hm)
      obtain ⟨hj0, hk0⟩ := zmod5_sq_sub_two_sq hmod2
      obtain ⟨y2, hy2, hlt2⟩ := exists_piGolden_mul_of_mod5 hj0
      obtain ⟨y3, hy3, hlt3⟩ := exists_piGolden_mul_of_mod5 hk0
      let y : QuatOrder := ⟨y0, y1, y2, y3⟩
      have hy_eq :
          y.re ^ 2 - 2 * y.imI ^ 2 - piGolden * y.imJ ^ 2 + 2 * piGolden * y.imK ^ 2 = 0 := by
        apply piGolden_mul_eq_zero
        calc piGolden * (y0 ^ 2 - 2 * y1 ^ 2 - piGolden * y2 ^ 2 + 2 * piGolden * y3 ^ 2)
            = piGolden * y0 ^ 2 - 2 * piGolden * y1 ^ 2 -
                (piGolden * y2) ^ 2 + 2 * (piGolden * y3) ^ 2 := by ring
          _ = 0 := by rw [← hy2, ← hy3]; exact hdiv
      have hlt_meas : measure y < measure q := by
        have h0 := hle_part q.re y0 hy0 hlt0; have h1 := hle_part q.imI y1 hy1 hlt1
        have h2 := hle_part q.imJ y2 hy2 hlt2; have h3 := hle_part q.imK y3 hy3 hlt3
        have hne_comp : q.re ≠ 0 ∨ q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
          by_contra hall; push Not at hall
          exact hq0 (QuaternionAlgebra.ext hall.1 hall.2.1 hall.2.2.1 hall.2.2.2)
        rcases hne_comp with h | h | h | h
        · have := hlt0 h; simp only [measure, y]; omega
        · have := hlt1 h; simp only [measure, y]; omega
        · have := hlt2 h; simp only [measure, y]; omega
        · have := hlt3 h; simp only [measure, y]; omega
      have hy0' : y = 0 := ih y (by omega) hy_eq
      have hys : y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 :=
        ⟨congrArg QuaternionAlgebra.re hy0', congrArg QuaternionAlgebra.imI hy0',
          congrArg QuaternionAlgebra.imJ hy0', congrArg QuaternionAlgebra.imK hy0'⟩
      apply QuaternionAlgebra.ext
      · rw [hy0, hys.1, mul_zero]; rfl
      · rw [hy1, hys.2.1, mul_zero]; rfl
      · rw [hy2, hys.2.2.1, mul_zero]; rfl
      · rw [hy3, hys.2.2.2, mul_zero]; rfl

/-- No norm-one element of `QuatOrder` has real part `0` (reduction mod `2 + φ`). -/
private lemma quatNormOne_re_ne_zero (x : QuatNormOne) : x.1.1.re ≠ 0 := by
  intro h0
  have hnorm : x.1.1.re ^ 2 - 2 * x.1.1.imI ^ 2 - piGolden * x.1.1.imJ ^ 2 +
      2 * piGolden * x.1.1.imK ^ 2 = 1 := by rw [← quatOrder_norm_re, x.2]; rfl
  rw [h0] at hnorm
  have hm := congrArg goldenMod5 hnorm
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_ofNat, goldenMod5_piGolden,
    zero_mul, mul_zero, sub_zero, add_zero] at hm
  exact zmod5_neg_two_sq_ne_one (goldenMod5 x.1.1.imI) (by simpa [neg_mul] using hm)

/-- A norm-one element with real part `1` equals `1`. -/
private lemma quatNormOne_eq_one_of_re_eq_one {x : QuatNormOne} (hre : x.1.1.re = 1) : x = 1 := by
  have hy : (x.1.1 - 1) * star (x.1.1 - 1) = 0 := by
    have hsum : x.1.1 + star x.1.1 = 1 + 1 := by apply QuaternionAlgebra.ext <;> simp [hre]
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, x.2]
    have : (1 : QuatOrder) - x.1.1 - (star x.1.1 - 1) = (1 + 1) - (x.1.1 + star x.1.1) := by abel
    rw [this, hsum, sub_self]
  exact Subtype.ext (Units.ext (sub_eq_zero.mp (quatOrder_no_zero_norm _ hy)))

/-- A norm-one element with real part `-1` equals `negOneNormOne`. -/
private lemma quatNormOne_eq_negOne_of_re_eq_negOne {x : QuatNormOne} (hre : x.1.1.re = -1) :
    x = negOneNormOne := by
  have h1 : negOneNormOne * x = 1 := quatNormOne_eq_one_of_re_eq_one (by
    change ((-1 : QuatOrder) * x.1.1).re = 1; simp [hre])
  have hsq : negOneNormOne * negOneNormOne = 1 :=
    Subtype.ext (Units.ext (by change (-1 : QuatOrder) * (-1 : QuatOrder) = 1; simp))
  calc x = negOneNormOne * (negOneNormOne * x) := by rw [← mul_assoc, hsq, one_mul]
    _ = negOneNormOne := by rw [h1, mul_one]

/-! ### Real embeddings and Chebyshev polynomials -/

private lemma goldenToReal_apply (sign : Bool) (z : GoldenRing) :
    goldenToReal sign z = (z.re : ℝ) +
      (z.im : ℝ) * (if sign then (1 + Real.sqrt 5) / 2 else (1 - Real.sqrt 5) / 2) := by
  simp [goldenToReal, QuadraticAlgebra.lift]

private lemma goldenToReal_injective (sign : Bool) : Function.Injective (goldenToReal sign) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [goldenToReal_apply] at hz
  have h5 : (2 * z.re + z.im) ^ 2 = 5 * z.im ^ 2 := by
    have hreal : ((2 * z.re + z.im : ℤ) : ℝ) ^ 2 = ((5 * z.im ^ 2 : ℤ) : ℝ) := by
      cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz
      · have h1 : (2 * (z.re : ℝ) + (z.im : ℝ)) = (z.im : ℝ) * Real.sqrt 5 := by
          linear_combination 2 * hz
        push_cast; rw [h1, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      · have h1 : (2 * (z.re : ℝ) + (z.im : ℝ)) = -(z.im : ℝ) * Real.sqrt 5 := by
          linear_combination 2 * hz
        push_cast; rw [h1, mul_pow, neg_sq, Real.sq_sqrt (by norm_num)]; ring
    exact_mod_cast hreal
  have h5_dvd_of_sq : ∀ m k : ℤ, m ^ 2 = 5 * k → (5 : ℤ) ∣ m := fun m k hmk => by
    have h5z : (5 : ZMod 5) = 0 := by decide
    have hm : ((m : ZMod 5)) ^ 2 = 0 := by
      have := congrArg (Int.cast (R := ZMod 5)) hmk; push_cast at this; simpa [h5z] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mp (zmod5_sq_eq_zero hm)
  have him0 : z.im = 0 := by
    suffices ∀ N : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ N → a ^ 2 = 5 * b ^ 2 → b = 0 from
      this _ (2 * z.re + z.im) z.im le_rfl h5
    intro N
    induction N with
    | zero => intro a b h _; omega
    | succ N ih =>
      intro a b h hab
      by_cases hb0 : b = 0
      · exact hb0
      · obtain ⟨a', rfl⟩ := h5_dvd_of_sq a (b ^ 2) hab
        obtain ⟨b', rfl⟩ := h5_dvd_of_sq b (a' ^ 2) (by nlinarith)
        have := ih a' b' (by omega) (by nlinarith); omega
  have hre0 : z.re = 0 := by
    rw [him0] at h5
    have hsq0 : (2 * z.re + 0) ^ 2 = 0 := by simpa using h5
    have := sq_eq_zero_iff.mp hsq0; omega
  exact QuadraticAlgebra.ext hre0 him0

/-- Chebyshev polynomials of the first kind `Tₙ ∈ ℤ[X]`. -/
private noncomputable def chebT : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * chebT (n + 1) - chebT n

private lemma aeval_chebT_complex {z : ℂ} (hz : z ≠ 0) :
    ∀ n : ℕ, 2 * aeval ((z + z⁻¹) / 2) (chebT n) = z ^ n + (z⁻¹) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp only [chebT, map_one, pow_zero]; ring
    | 1 => simp only [chebT, aeval_X, pow_one]; ring
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega); have ih0 := ih m (by omega)
      simp only [chebT, map_sub, map_mul, map_ofNat, aeval_X]
      have hmul : 2 * (2 * ((z + z⁻¹) / 2) * aeval ((z + z⁻¹) / 2) (chebT (m + 1)) -
          aeval ((z + z⁻¹) / 2) (chebT m)) =
          (z + z⁻¹) * (2 * aeval ((z + z⁻¹) / 2) (chebT (m + 1))) -
          (2 * aeval ((z + z⁻¹) / 2) (chebT m)) := by ring
      rw [hmul, ih1, ih0]
      calc (z + z⁻¹) * (z ^ (m + 1) + (z⁻¹) ^ (m + 1)) - (z ^ m + (z⁻¹) ^ m)
          = z ^ (m + 2) + (z⁻¹) ^ (m + 2) +
              (z * z⁻¹) * (z⁻¹) ^ m + (z⁻¹ * z) * z ^ m - z ^ m - (z⁻¹) ^ m := by
            simp only [pow_succ']; ring
        _ = z ^ (m + 2) + (z⁻¹) ^ (m + 2) := by
            rw [mul_inv_cancel₀ hz, inv_mul_cancel₀ hz]; ring

private lemma aeval_chebT_gt_one {r : ℝ} (hr : 1 < r) :
    ∀ n : ℕ, 1 ≤ aeval r (chebT n) ∧ aeval r (chebT n) < aeval r (chebT (n + 1)) := by
  intro n
  induction n with
  | zero => simp only [chebT, map_one, aeval_X]; exact ⟨le_rfl, hr⟩
  | succ n ih =>
    obtain ⟨h1, hlt⟩ := ih
    refine ⟨by linarith, ?_⟩
    simp only [chebT, map_sub, map_mul, map_ofNat, aeval_X]; nlinarith

private lemma aeval_chebT_neg (r : ℝ) :
    ∀ n : ℕ, aeval (-r) (chebT n) = (-1 : ℝ) ^ n * aeval r (chebT n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | m + 2 =>
      simp only [chebT, map_sub, map_mul, map_ofNat, aeval_X,
        ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma abs_le_one_of_aeval_chebT_eq_one {r : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (heq : aeval r (chebT N) = 1) : -1 ≤ r ∧ r ≤ 1 := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  constructor
  · by_contra hlt; push Not at hlt
    have hpos := aeval_chebT_gt_one (by linarith : 1 < -r) N'
    have h1 : 1 < aeval (-r) (chebT (N' + 1)) := hpos.1.trans_lt hpos.2
    rw [aeval_chebT_neg, heq, mul_one] at h1
    rcases neg_one_pow_eq_or ℝ (N' + 1) with h | h <;> linarith
  · by_contra hgt; push Not at hgt
    have hpos := aeval_chebT_gt_one hgt N'; linarith

private lemma aeval_int_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Polynomial ℤ) (x : R) : f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1; ext n; simp

/-- If `2 * σ(x₀) = z + z⁻¹` for a root of unity `z` (`z ^ N = 1`, `N ≥ 1`), then
`x₀ ∈ {-1, 0, 1}`. -/
private lemma golden_eq_pm_one_or_zero_of_root_of_unity (sign : Bool) (z0 : GoldenRing)
    {lam : ℂ} {N : ℕ} (hN : 1 ≤ N) (hpow : lam ^ N = 1)
    (hsum : lam + lam⁻¹ = 2 * (goldenToReal sign z0 : ℂ)) :
    z0 = 1 ∨ z0 = -1 ∨ z0 = 0 := by
  have hlam0 : lam ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega : N ≠ 0)] at hpow; exact zero_ne_one hpow
  have hchebC : aeval (goldenToReal sign z0 : ℂ) (chebT N) = 1 := by
    have h2 := aeval_chebT_complex hlam0 N
    rw [show (lam + lam⁻¹) / 2 = (goldenToReal sign z0 : ℂ) by rw [hsum]; ring,
      hpow, inv_pow, hpow, inv_one] at h2
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [one_add_one_eq_two] using h2)
  have hchebR : aeval (goldenToReal sign z0) (chebT N) = 1 := by
    have hcast : ((aeval (goldenToReal sign z0) (chebT N) : ℝ) : ℂ) = 1 := by
      simpa using (aeval_int_hom (algebraMap ℝ ℂ) (chebT N) (goldenToReal sign z0)).trans hchebC
    exact_mod_cast hcast
  have hchebG : aeval z0 (chebT N) = 1 :=
    goldenToReal_injective sign (by rw [map_one, aeval_int_hom, hchebR])
  have hbound : ∀ s : Bool, -1 ≤ goldenToReal s z0 ∧ goldenToReal s z0 ≤ 1 := fun s =>
    abs_le_one_of_aeval_chebT_eq_one hN (by rw [← aeval_int_hom (goldenToReal s), hchebG, map_one])
  obtain ⟨ht1, ht2⟩ := hbound true; obtain ⟨hf1, hf2⟩ := hbound false
  rw [goldenToReal_apply] at ht1 ht2 hf1 hf2
  simp only [↓reduceIte, Bool.false_eq_true] at ht1 ht2 hf1 hf2
  have hsq5 : 5 * (z0.im : ℝ) ^ 2 ≤ 4 := by
    have hsq : ((z0.im : ℝ) * Real.sqrt 5) ^ 2 ≤ 4 := by nlinarith
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have him0 : z0.im = 0 := by
    have h5z : 5 * z0.im ^ 2 ≤ 4 := by exact_mod_cast hsq5
    nlinarith
  rw [him0] at ht1 ht2
  simp only [Int.cast_zero, zero_mul, add_zero] at ht1 ht2
  have hre_le : z0.re ≤ 1 := by exact_mod_cast ht2
  have hre_ge : -1 ≤ z0.re := by exact_mod_cast ht1
  have hcases : z0.re = 1 ∨ z0.re = -1 ∨ z0.re = 0 := by omega
  rcases hcases with h | h | h
  · exact .inl (QuadraticAlgebra.ext h him0)
  · exact .inr (.inl (QuadraticAlgebra.ext h him0))
  · exact .inr (.inr (QuadraticAlgebra.ext h him0))

/-! ### Properties of the `2 × 2` real matrix representation `quatToMatReal` -/

private lemma quatToMatReal_one (sign : Bool) : quatToMatReal sign 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMatReal]

private lemma quatToMatReal_neg (sign : Bool) (x : QuatOrder) :
    quatToMatReal sign (-x) = -quatToMatReal sign x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMatReal] <;> ring

private lemma quatToMatReal_mul (sign : Bool) (x y : QuatOrder) :
    quatToMatReal sign (x * y) = quatToMatReal sign x * quatToMatReal sign y := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToMatReal, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
    · ring_nf; rw [hs2]

private lemma quatToMatReal_det (sign : Bool) (x : QuatOrder) :
    (quatToMatReal sign x).det = goldenToReal sign (x * star x).re := by
  rw [quatOrder_norm_re]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [quatToMatReal, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    piGolden, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring_nf; rw [hs2]; ring

private lemma quatToMatReal_trace (sign : Bool) (x : QuatOrder) :
    (quatToMatReal sign x).trace = 2 * goldenToReal sign x.re := by
  simp only [quatToMatReal, Matrix.trace_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private noncomputable def quatNormOneToGL2C (sign : Bool) :
    QuatNormOne →* GeneralLinearGroup (Fin 2) ℂ where
  toFun x :=
    { val := (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ)
      inv := (quatToMatReal sign (x⁻¹).1.1).map (algebraMap ℝ ℂ)
      val_inv := by
        rw [← Matrix.map_mul, ← quatToMatReal_mul, show x.1.1 * (x⁻¹).1.1 = 1 from x.1.mul_inv,
          quatToMatReal_one, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
      inv_val := by
        rw [← Matrix.map_mul, ← quatToMatReal_mul, show (x⁻¹).1.1 * x.1.1 = 1 from x.1.inv_mul,
          quatToMatReal_one, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)] }
  map_one' := Units.ext (by
    change (quatToMatReal sign 1).map (algebraMap ℝ ℂ) = 1
    rw [quatToMatReal_one, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)])
  map_mul' x y := Units.ext (by
    change (quatToMatReal sign (x.1.1 * y.1.1)).map (algebraMap ℝ ℂ) =
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *
        (quatToMatReal sign y.1.1).map (algebraMap ℝ ℂ)
    rw [quatToMatReal_mul, Matrix.map_mul])

private lemma eigen_char_eq_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ}
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = lam • v) :
    lam ^ 2 - M.trace * lam + M.det = 0 := by
  obtain ⟨v, hv, hMv⟩ := heig
  have h0 : M 0 0 * v 0 + M 0 1 * v 1 = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMv 0
  have h1 : M 1 0 * v 0 + M 1 1 * v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMv 1
  have hp0 : (lam ^ 2 - (M 0 0 + M 1 1) * lam + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * v 0 = 0 := by
    linear_combination -(lam - M 1 1) * h0 - M 0 1 * h1
  have hp1 : (lam ^ 2 - (M 0 0 + M 1 1) * lam + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * v 1 = 0 := by
    linear_combination -M 1 0 * h0 - (lam - M 0 0) * h1
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hv (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  rcases hv01 with h | h
  · exact (mul_eq_zero.mp hp0).resolve_right h
  · exact (mul_eq_zero.mp hp1).resolve_right h

private lemma quatNormOne_eigen_sum (sign : Bool) (x : QuatNormOne) {lam : ℂ}
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    lam ≠ 0 ∧ lam + lam⁻¹ = 2 * (goldenToReal sign x.1.1.re : ℂ) := by
  have hchar := eigen_char_eq_fin_two heig
  have htr : ((quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ)).trace =
      2 * (goldenToReal sign x.1.1.re : ℂ) := by
    simpa [Matrix.trace_fin_two] using congrArg (algebraMap ℝ ℂ) (quatToMatReal_trace sign x.1.1)
  have hdet : ((quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ)).det = 1 := by
    have hdR : (quatToMatReal sign x.1.1).det = 1 := by rw [quatToMatReal_det, x.2]; exact map_one _
    simpa [Matrix.det_fin_two] using congrArg (algebraMap ℝ ℂ) hdR
  rw [htr, hdet] at hchar
  have hlam0 : lam ≠ 0 := fun h0 => by rw [h0] at hchar; norm_num at hchar
  refine ⟨hlam0, mul_right_cancel₀ hlam0 ?_⟩
  calc (lam + lam⁻¹) * lam = lam ^ 2 + 1 := by rw [add_mul, inv_mul_cancel₀ hlam0, sq]
    _ = 2 * (goldenToReal sign x.1.1.re : ℂ) * lam := by linear_combination hchar

private lemma eq_of_smul_eq_smul_ne_zero {n : ℕ} {a b : ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (h : a • v = b • v) : a = b :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hv)

private lemma mem_centralSign_iff (x : QuatNormOne) :
    x ∈ centralSign ↔ x = 1 ∨ x = negOneNormOne := by
  rw [centralSign, Subgroup.mem_closure_singleton]
  have hsq : negOneNormOne ^ (2 : ℤ) = 1 :=
    Subtype.ext (Units.ext (by change (-1 : QuatOrder) ^ 2 = 1; simp))
  constructor
  · rintro ⟨k, rfl⟩
    have hmod : negOneNormOne ^ k = negOneNormOne ^ (k % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rw [hmod]
    have hlt : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hlt with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- If an eigenvalue of `quatToMatReal sign x` is a root of unity, then `x ∈ {±1}` and hence
`QuotientGroup.mk x = 1` in `PSL2x2Lattice`. -/
private lemma mk_eq_one_of_eigen_pow_eq_one (sign : Bool) (x : QuatNormOne)
    {lam : ℂ} {N : ℕ} (hN : 1 ≤ N) (hpow : lam ^ N = 1)
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    (QuotientGroup.mk x : PSL2x2Lattice) = 1 := by
  obtain ⟨_, hsum⟩ := quatNormOne_eigen_sum sign x heig
  rw [QuotientGroup.eq_one_iff, mem_centralSign_iff]
  rcases golden_eq_pm_one_or_zero_of_root_of_unity sign x.1.1.re hN hpow hsum with h1 | hm1 | h0
  · exact .inl (quatNormOne_eq_one_of_re_eq_one h1)
  · exact .inr (quatNormOne_eq_negOne_of_re_eq_negOne hm1)
  · exact (quatNormOne_re_ne_zero x h0).elim

/-- Projective netness at both real places: for every `x ∈ QuatNormOne` and both real places
`sign ∈ {true, false}`, no two distinct complex eigenvalues of `quatToMatReal sign x.1.1` have a
root of unity as their ratio. -/
theorem quatNormOne_projectively_net (sign : Bool) (x : QuatNormOne)
    (lam μ : ℂ) (k : ℕ) (hk : 1 ≤ k)
    (hlam : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *ᵥ v = lam • v)
    (hμ : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *ᵥ w = μ • w)
    (hratio : (lam / μ) ^ k = 1) :
    lam = μ := by
  by_contra hne
  obtain ⟨hlam0, hlam_sum⟩ := quatNormOne_eigen_sum sign x hlam
  obtain ⟨hμ0, hμ_sum⟩ := quatNormOne_eigen_sum sign x hμ
  have hprod : lam * μ = 1 := by
    have hdiff : (lam - μ) * (lam * μ - 1) = 0 := by
      have hmul := congrArg (· * (lam * μ)) (hlam_sum.trans hμ_sum.symm)
      field_simp at hmul; linear_combination hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
  have hdiv : lam / μ = lam ^ 2 := by
    rw [div_eq_iff hμ0]; calc lam = lam * (lam * μ) := by rw [hprod, mul_one]
      _ = lam ^ 2 * μ := by ring
  rw [hdiv, ← pow_mul] at hratio
  have hq : (QuotientGroup.mk x : PSL2x2Lattice) = 1 :=
    mk_eq_one_of_eigen_pow_eq_one sign x (by omega : 1 ≤ 2 * k) hratio hlam
  obtain ⟨v, hv, hMv⟩ := hlam; obtain ⟨w, hw, hMw⟩ := hμ
  rcases (mem_centralSign_iff x).mp ((QuotientGroup.eq_one_iff _).mp hq) with rfl | rfl
  · have hM : (quatToMatReal sign (1 : QuatNormOne).1.1).map (algebraMap ℝ ℂ) = 1 := by
      change (quatToMatReal sign 1).map (algebraMap ℝ ℂ) = 1
      rw [quatToMatReal_one, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    rw [hM, one_mulVec] at hMv hMw
    exact hne ((eq_of_smul_eq_smul_ne_zero hv (by rw [one_smul]; exact hMv)).symm.trans
      (eq_of_smul_eq_smul_ne_zero hw (by rw [one_smul]; exact hMw)))
  · have hM : (quatToMatReal sign negOneNormOne.1.1).map (algebraMap ℝ ℂ) = -1 := by
      change (quatToMatReal sign (-1)).map (algebraMap ℝ ℂ) = -1
      rw [quatToMatReal_neg, quatToMatReal_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM, neg_mulVec, one_mulVec] at hMv hMw
    exact hne ((eq_of_smul_eq_smul_ne_zero hv (by rw [neg_smul, one_smul]; exact hMv)).symm.trans
      (eq_of_smul_eq_smul_ne_zero hw (by rw [neg_smul, one_smul]; exact hMw)))

/-- The cocompact lattice `PSL2x2Lattice = 𝒪_D¹ / {±1}` is torsion-free. -/
theorem psl2x2Lattice_torsionFree : IsMulTorsionFree PSL2x2Lattice where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : PSL2x2Lattice := a * b⁻¹
    have hgn : g ^ n = 1 := by rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    suffices hg1 : g = 1 from mul_inv_eq_one.mp hg1
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
    rw [← hx] at hgn ⊢
    have hmem : x ^ n ∈ centralSign := by
      rw [← QuotientGroup.eq_one_iff]; simpa [map_pow] using hgn
    have h2n : x ^ (2 * n) = 1 := by
      rw [mul_comm, pow_mul]
      rcases (mem_centralSign_iff (x ^ n)).mp hmem with h1 | hm1
      · rw [h1, one_pow]
      · rw [hm1]; exact Subtype.ext (Units.ext (by change (-1 : QuatOrder) ^ 2 = 1; simp))
    let M : Matrix (Fin 2) (Fin 2) ℂ := (quatToMatReal true x.1.1).map (algebraMap ℝ ℂ)
    have hMpow : M ^ (2 * n) = 1 := by
      have h := congrArg (fun u => (quatNormOneToGL2C true u).1) h2n
      have h' : M ^ (2 * n) = (quatToMatReal true 1).map (algebraMap ℝ ℂ) := by
        simpa [map_pow, Units.val_pow_eq_pow_val, quatNormOneToGL2C, M] using h
      rw [h', quatToMatReal_one, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    obtain ⟨v, hv⟩ := hlam_ev.exists_hasEigenvector
    have hv_eig : M *ᵥ v = lam • v := hv.apply_eq_smul
    have hpow_v : ∀ m : ℕ, (M ^ m) *ᵥ v = (lam ^ m) • v := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv_eig, smul_smul, pow_succ]
    have hlam_pow : lam ^ (2 * n) = 1 :=
      eq_of_smul_eq_smul_ne_zero hv.2 (by rw [← hpow_v (2 * n), hMpow, one_mulVec, one_smul])
    exact mk_eq_one_of_eigen_pow_eq_one true x (by omega) hlam_pow ⟨v, hv.2, hv_eig⟩

/-- Absence of Klein-bottle relations: `PSL2x2Lattice` contains no nontrivial elements satisfying
`g * h * g⁻¹ = h⁻¹`. -/
theorem psl2x2Lattice_no_klein_relation (g h : PSL2x2Lattice)
    (hrel : g * h * g⁻¹ = h⁻¹) : h = 1 := by
  obtain ⟨xg, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨xh, rfl⟩ := QuotientGroup.mk_surjective h
  have hmem : xg * xh * xg⁻¹ * xh ∈ centralSign := (QuotientGroup.eq_one_iff _).mp (by
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; rw [hrel, inv_mul_cancel])
  rcases (mem_centralSign_iff _).mp hmem with hpos | hneg
  · have hconj : xg * xh * xg⁻¹ = xh⁻¹ := mul_eq_one_iff_eq_inv.mp hpos
    let Mg := quatNormOneToGL2C true xg; let Mh := quatNormOneToGL2C true xh
    have hMrel : Mg * Mh * Mg⁻¹ = Mh⁻¹ := by simpa [Mg, Mh] using congrArg (quatNormOneToGL2C true) hconj
    obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Mh.1)
    obtain ⟨v, hv⟩ := hlam_ev.exists_hasEigenvector
    by_cases hlam2 : lam ^ 2 = 1
    · exact mk_eq_one_of_eigen_pow_eq_one true xh (by decide) hlam2 ⟨v, hv.2, hv.apply_eq_smul⟩
    · obtain ⟨μ, hμ0, hu₁, hu₂⟩ :=
        klein_relation_opp_eigenvalues (by norm_num) Mg Mh hMrel hlam2 ⟨v, hv.2, hv.apply_eq_smul⟩
      have heq := quatNormOne_projectively_net true xg μ (-μ) 2 (by decide) hu₁ hu₂
        (by rw [div_neg, div_self hμ0]; norm_num)
      exact (hμ0 ((mul_eq_zero.mp (by linear_combination heq : 2 * μ = 0)).resolve_left
        (by norm_num))).elim
  · have hconj : xg * xh * xg⁻¹ = negOneNormOne * xh⁻¹ :=
      (mul_inv_eq_iff_eq_mul.mpr (by simpa [mul_assoc] using hneg.symm)).symm
    have htr_lhs : (quatToMatReal true (xg * xh * xg⁻¹).1.1).trace =
        2 * goldenToReal true xh.1.1.re := by
      change (quatToMatReal true (xg.1.1 * xh.1.1 * (xg⁻¹).1.1)).trace = _
      rw [quatToMatReal_mul, quatToMatReal_mul, Matrix.trace_mul_cycle, ← quatToMatReal_mul,
        show (xg⁻¹).1.1 * xg.1.1 = 1 from xg.1.inv_mul, quatToMatReal_one, one_mul,
        quatToMatReal_trace]
    have htr_rhs : (quatToMatReal true (negOneNormOne * xh⁻¹).1.1).trace =
        -2 * goldenToReal true xh.1.1.re := by
      have hstar : (xh⁻¹).1.1 = star xh.1.1 := Units.inv_eq_of_mul_eq_one_right xh.2
      change (quatToMatReal true ((-1 : QuatOrder) * (xh⁻¹).1.1)).trace = _
      rw [neg_one_mul, quatToMatReal_neg, Matrix.trace_neg, quatToMatReal_trace, hstar,
        QuaternionAlgebra.re_star, zero_mul, add_zero]
      ring
    have htr_eq : 2 * goldenToReal true xh.1.1.re = -2 * goldenToReal true xh.1.1.re := by
      rw [← htr_lhs, hconj, htr_rhs]
    exact (quatNormOne_re_ne_zero xh (goldenToReal_injective true
      ((by linarith : goldenToReal true xh.1.1.re = 0).trans (map_zero _).symm))).elim

end Collision.Cocompact.Proof
