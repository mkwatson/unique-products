module
public import Order.Hyperbolic3.M036.CoverGeom

/-!
# Soundness of pure-`Nat` offset-encoded cluster pruning and recursive box trees (`CoverPrune`)

Proves bit-level soundness of the pure-`Nat` kernel pruning checks in
`SharpBounds.lean` (`stepBlochFastNat`, `stepCoord4Nat`, `stepBox8dNat`) and
assembles the recursive 1D-bisection box-tree checker theorem reducing
`UniqueProds M036.G` directly to leaf `ScaledClosed` obligations.
-/

@[expose] public section
namespace M036.CoverPrune

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Faithful M036.FullPool M036.CoverBase M036.SharpBounds M036.CoverGeom

noncomputable section Soundness
open Classical

/-! ## Part 1: Pure-`Nat` offset-decoding identities -/

lemma absDiff_cast (a b : Nat) : ((absDiff a b : Nat) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold absDiff
  by_cases h : b ≤ a
  · have hble : Nat.ble b a = true := Nat.ble_eq.mpr h
    rw [hble, ite_eq_left rfl, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hlt : a < b := Nat.lt_of_not_ge h
    have hble : Nat.ble b a = false := by
      cases hb : Nat.ble b a
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hble, ite_eq_right Bool.false_ne_true, Nat.cast_sub hlt.le,
        abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt)), neg_sub]

/-- Soundness of `stepBlochFastNat`:
if `(x1r, x1i, x2r, x2i)` encodes `1024 * x + 2048` and `(v1r, v1i, v2r, v2i)` encodes
`1024 * v₀ + 1024` for a unit vector `v₀`, and `a2 ≤ 1024^2 * size(M v₀^⊥)^2`,
`1024^6 * (K + size(M v₀) * size x)^2 ≤ rhs2`, then `stepBlochFastNat ... = true` implies
`K < size (M x)`. -/
theorem stepBlochFastNat_sound {m : Mat} {v₀ x : Vec} {K : ℝ}
    {x1r x1i x2r x2i v1r v1i v2r v2i a2 rhs2 : Nat}
    (hv : Boundary.sq v₀ = 1)
    (hx1r : (x1r : ℝ) - 2048 = 1024 * x.1.re)
    (hx1i : (x1i : ℝ) - 2048 = 1024 * x.1.im)
    (hx2r : (x2r : ℝ) - 2048 = 1024 * x.2.re)
    (hx2i : (x2i : ℝ) - 2048 = 1024 * x.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * v₀.1.re)
    (hv1i : (v1i : ℝ) - 1024 = 1024 * v₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * v₀.2.re)
    (hv2i : (v2i : ℝ) - 1024 = 1024 * v₀.2.im)
    (ha2 : (a2 : ℝ) ≤ 1024 ^ 2 * Boundary.sq (Boundary.act m (perp v₀)))
    (hrhs : 1024 ^ 6 * (K + size (Boundary.act m v₀) * size x) ^ 2 ≤ (rhs2 : ℝ))
    (hok : stepBlochFastNat x1r x1i x2r x2i v1r v1i v2r v2i a2 rhs2 = true) :
    K < size (Boundary.act m x) := by
  unfold stepBlochFastNat at hok
  dsimp only at hok
  have hlt : rhs2 < a2 * (absDiff (x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r))
      (x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i)) *
    absDiff (x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r))
      (x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i)) +
    absDiff (x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i))
      (x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i)) *
    absDiff (x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i))
      (x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i))) :=
    Nat.blt_eq.mp hok
  have hlt_r : (rhs2 : ℝ) < (a2 : ℝ) *
      (((absDiff (x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r))
          (x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i)) : Nat) : ℝ) ^ 2 +
       ((absDiff (x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i))
          (x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i)) : Nat) : ℝ) ^ 2) := by
    have : (rhs2 : ℝ) < ((a2 * (absDiff (x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r))
        (x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i)) *
      absDiff (x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r))
        (x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i)) +
      absDiff (x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i))
        (x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i)) *
      absDiff (x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i))
        (x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i))) : Nat) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this
    simpa [pow_two] using this
  rw [absDiff_cast, absDiff_cast, sq_abs, sq_abs] at hlt_r
  have hwr : ((x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r) : Nat) : ℝ) -
      ((x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i) : Nat) : ℝ) =
      1024 ^ 2 * (wedge x v₀).re := by
    push_cast
    simp only [wedge, sub_re, mul_re]
    linear_combination
      ((v2r : ℝ) - 1024) * hx1r + 1024 * x.1.re * hv2r
      - ((v2i : ℝ) - 1024) * hx1i - 1024 * x.1.im * hv2i
      - ((v1r : ℝ) - 1024) * hx2r - 1024 * x.2.re * hv1r
      + ((v1i : ℝ) - 1024) * hx2i + 1024 * x.2.im * hv1i
  have hwi : ((x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i) : Nat) : ℝ) -
      ((x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i) : Nat) : ℝ) =
      1024 ^ 2 * (wedge x v₀).im := by
    push_cast
    simp only [wedge, sub_im, mul_im]
    linear_combination
      ((v2i : ℝ) - 1024) * hx1r + 1024 * x.1.re * hv2i
      + ((v2r : ℝ) - 1024) * hx1i + 1024 * x.1.im * hv2r
      - ((v1i : ℝ) - 1024) * hx2r - 1024 * x.2.re * hv1i
      - ((v1r : ℝ) - 1024) * hx2i - 1024 * x.2.im * hv1r
  rw [hwr, hwi] at hlt_r
  have hw2 : (1024 ^ 2 * (wedge x v₀).re) ^ 2 + (1024 ^ 2 * (wedge x v₀).im) ^ 2 =
      1024 ^ 4 * normSq (wedge x v₀) := by
    rw [normSq_apply]; ring
  rw [hw2] at hlt_r
  have hprod : (a2 : ℝ) * (1024 ^ 4 * normSq (wedge x v₀)) ≤
      1024 ^ 6 * (size (Boundary.act m (perp v₀)) * ‖wedge x v₀‖) ^ 2 := by
    rw [mul_pow, size_sq, Complex.sq_norm]
    have h1 := mul_le_mul_of_nonneg_right ha2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 ^ 4) (normSq_nonneg (wedge x v₀)))
    linarith
  have hsq_lt : (K + size (Boundary.act m v₀) * size x) ^ 2 <
      (size (Boundary.act m (perp v₀)) * ‖wedge x v₀‖) ^ 2 := by
    have hpos : (0 : ℝ) < 1024 ^ 6 := by norm_num
    nlinarith
  have hlin_lt : K + size (Boundary.act m v₀) * size x <
      size (Boundary.act m (perp v₀)) * ‖wedge x v₀‖ := by
    by_contra! hle
    have := pow_le_pow_left₀ (mul_nonneg (spos _) (norm_nonneg _)) hle 2
    linarith
  have hbloch := M036.SharpBounds.bloch_norm_fast_lb m v₀ x hv
  linarith

/-- Soundness of `stepCoord4Nat`:
if `c_k - 4096 = 1024 * c_k_real`, `u_k - 2048 = 1024 * u_k_real`, `|u_k_real| ≤ au_k / 1024`,
`|m_k - c_k_real| ≤ r_k / 1024`, and `1024^2 * K ≤ thr`, then `stepCoord4Nat ... = true` implies
`K < |∑_{k=0}^3 m_k * u_k_real|`. -/
theorem stepCoord4Nat_sound
    {c₀ c₁ c₂ c₃ r₀ r₁ r₂ r₃ u₀ u₁ u₂ u₃ au₀ au₁ au₂ au₃ thr : Nat}
    {cr₀ cr₁ cr₂ cr₃ mr₀ mr₁ mr₂ mr₃ ur₀ ur₁ ur₂ ur₃ K : ℝ}
    (hc0 : (c₀ : ℝ) - 4096 = 1024 * cr₀) (hc1 : (c₁ : ℝ) - 4096 = 1024 * cr₁)
    (hc2 : (c₂ : ℝ) - 4096 = 1024 * cr₂) (hc3 : (c₃ : ℝ) - 4096 = 1024 * cr₃)
    (hu0 : (u₀ : ℝ) - 2048 = 1024 * ur₀) (hu1 : (u₁ : ℝ) - 2048 = 1024 * ur₁)
    (hu2 : (u₂ : ℝ) - 2048 = 1024 * ur₂) (hu3 : (u₃ : ℝ) - 2048 = 1024 * ur₃)
    (hau0 : 1024 * |ur₀| ≤ (au₀ : ℝ)) (hau1 : 1024 * |ur₁| ≤ (au₁ : ℝ))
    (hau2 : 1024 * |ur₂| ≤ (au₂ : ℝ)) (hau3 : 1024 * |ur₃| ≤ (au₃ : ℝ))
    (hm0 : |mr₀ - cr₀| ≤ (r₀ : ℝ) / 1024) (hm1 : |mr₁ - cr₁| ≤ (r₁ : ℝ) / 1024)
    (hm2 : |mr₂ - cr₂| ≤ (r₂ : ℝ) / 1024) (hm3 : |mr₃ - cr₃| ≤ (r₃ : ℝ) / 1024)
    (hthr : 1024 ^ 2 * K ≤ (thr : ℝ))
    (hok : stepCoord4Nat c₀ c₁ c₂ c₃ r₀ r₁ r₂ r₃ u₀ u₁ u₂ u₃ au₀ au₁ au₂ au₃ thr = true) :
    K < |mr₀ * ur₀ + mr₁ * ur₁ + mr₂ * ur₂ + mr₃ * ur₃| := by
  unfold stepCoord4Nat at hok
  dsimp only at hok
  have hlt := Nat.blt_eq.mp hok
  have hlt_r : (r₀ : ℝ) * au₀ + r₁ * au₁ + r₂ * au₂ + r₃ * au₃ + thr <
      ((absDiff (c₀ * u₀ + c₁ * u₁ + c₂ * u₂ + c₃ * u₃ + 33554432)
        (4096 * (u₀ + u₁ + u₂ + u₃) + 2048 * (c₀ + c₁ + c₂ + c₃)) : Nat) : ℝ) := by
    have : ((r₀ * au₀ + r₁ * au₁ + r₂ * au₂ + r₃ * au₃ + thr : Nat) : ℝ) <
      ((absDiff (c₀ * u₀ + c₁ * u₁ + c₂ * u₂ + c₃ * u₃ + 33554432)
        (4096 * (u₀ + u₁ + u₂ + u₃) + 2048 * (c₀ + c₁ + c₂ + c₃)) : Nat) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this; exact this
  rw [absDiff_cast] at hlt_r
  have hdot : ((c₀ * u₀ + c₁ * u₁ + c₂ * u₂ + c₃ * u₃ + 33554432 : Nat) : ℝ) -
      ((4096 * (u₀ + u₁ + u₂ + u₃) + 2048 * (c₀ + c₁ + c₂ + c₃) : Nat) : ℝ) =
      1024 ^ 2 * (cr₀ * ur₀ + cr₁ * ur₁ + cr₂ * ur₂ + cr₃ * ur₃) := by
    push_cast
    linear_combination
      ((u₀ : ℝ) - 2048) * hc0 + 1024 * cr₀ * hu0 +
      ((u₁ : ℝ) - 2048) * hc1 + 1024 * cr₁ * hu1 +
      ((u₂ : ℝ) - 2048) * hc2 + 1024 * cr₂ * hu2 +
      ((u₃ : ℝ) - 2048) * hc3 + 1024 * cr₃ * hu3
  rw [hdot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024 ^ 2)] at hlt_r
  have hrad : 1024 ^ 2 * ((r₀ : ℝ) / 1024 * |ur₀| + (r₁ : ℝ) / 1024 * |ur₁| +
      (r₂ : ℝ) / 1024 * |ur₂| + (r₃ : ℝ) / 1024 * |ur₃|) ≤
      (r₀ : ℝ) * au₀ + r₁ * au₁ + r₂ * au₂ + r₃ * au₃ := by
    have a0 : (r₀ : ℝ) * (1024 * |ur₀|) ≤ (r₀ : ℝ) * au₀ :=
      mul_le_mul_of_nonneg_left hau0 (Nat.cast_nonneg _)
    have a1 : (r₁ : ℝ) * (1024 * |ur₁|) ≤ (r₁ : ℝ) * au₁ :=
      mul_le_mul_of_nonneg_left hau1 (Nat.cast_nonneg _)
    have a2 : (r₂ : ℝ) * (1024 * |ur₂|) ≤ (r₂ : ℝ) * au₂ :=
      mul_le_mul_of_nonneg_left hau2 (Nat.cast_nonneg _)
    have a3 : (r₃ : ℝ) * (1024 * |ur₃|) ≤ (r₃ : ℝ) * au₃ :=
      mul_le_mul_of_nonneg_left hau3 (Nat.cast_nonneg _)
    linarith
  have hlin := M036.SharpBounds.lin4_box_lb cr₀ cr₁ cr₂ cr₃
    ((r₀ : ℝ) / 1024) ((r₁ : ℝ) / 1024) ((r₂ : ℝ) / 1024) ((r₃ : ℝ) / 1024)
    mr₀ mr₁ mr₂ mr₃ ur₀ ur₁ ur₂ ur₃ hm0 hm1 hm2 hm3
  nlinarith

private lemma offset_term (c u : Nat) (cr ur : ℝ)
    (hc : (c : ℝ) - 4096 = 1024 * cr) (hu : (u : ℝ) - 2048 = 1024 * ur) :
    (c : ℝ) * u + 8388608 - (4096 * u + 2048 * c) = 1024 ^ 2 * (cr * ur) := by
  linear_combination ((u : ℝ) - 2048) * hc + 1024 * cr * hu

/-- Soundness of `stepBox8dNat`:
if `c_k - 4096 = 1024 * cr_k`, `u_k - 2048 = 1024 * ur_k`, `|ur_k| ≤ au_k / 1024`,
`|mr_k - cr_k| ≤ r_k / 1024`, and `1024^2 * K ≤ thr`, then `stepBox8dNat ... = true` implies
`K < |∑ k : Fin 8, mr k * ur k|`. -/
theorem stepBox8dNat_sound
    {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇
     u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ au₀ au₁ au₂ au₃ au₄ au₅ au₆ au₇ thr : Nat}
    {cr mr ur : Fin 8 → ℝ} {K : ℝ}
    (hc0 : (c₀ : ℝ) - 4096 = 1024 * cr 0) (hc1 : (c₁ : ℝ) - 4096 = 1024 * cr 1)
    (hc2 : (c₂ : ℝ) - 4096 = 1024 * cr 2) (hc3 : (c₃ : ℝ) - 4096 = 1024 * cr 3)
    (hc4 : (c₄ : ℝ) - 4096 = 1024 * cr 4) (hc5 : (c₅ : ℝ) - 4096 = 1024 * cr 5)
    (hc6 : (c₆ : ℝ) - 4096 = 1024 * cr 6) (hc7 : (c₇ : ℝ) - 4096 = 1024 * cr 7)
    (hu0 : (u₀ : ℝ) - 2048 = 1024 * ur 0) (hu1 : (u₁ : ℝ) - 2048 = 1024 * ur 1)
    (hu2 : (u₂ : ℝ) - 2048 = 1024 * ur 2) (hu3 : (u₃ : ℝ) - 2048 = 1024 * ur 3)
    (hu4 : (u₄ : ℝ) - 2048 = 1024 * ur 4) (hu5 : (u₅ : ℝ) - 2048 = 1024 * ur 5)
    (hu6 : (u₆ : ℝ) - 2048 = 1024 * ur 6) (hu7 : (u₇ : ℝ) - 2048 = 1024 * ur 7)
    (hau0 : 1024 * |ur 0| ≤ (au₀ : ℝ)) (hau1 : 1024 * |ur 1| ≤ (au₁ : ℝ))
    (hau2 : 1024 * |ur 2| ≤ (au₂ : ℝ)) (hau3 : 1024 * |ur 3| ≤ (au₃ : ℝ))
    (hau4 : 1024 * |ur 4| ≤ (au₄ : ℝ)) (hau5 : 1024 * |ur 5| ≤ (au₅ : ℝ))
    (hau6 : 1024 * |ur 6| ≤ (au₆ : ℝ)) (hau7 : 1024 * |ur 7| ≤ (au₇ : ℝ))
    (hm0 : |mr 0 - cr 0| ≤ (r₀ : ℝ) / 1024) (hm1 : |mr 1 - cr 1| ≤ (r₁ : ℝ) / 1024)
    (hm2 : |mr 2 - cr 2| ≤ (r₂ : ℝ) / 1024) (hm3 : |mr 3 - cr 3| ≤ (r₃ : ℝ) / 1024)
    (hm4 : |mr 4 - cr 4| ≤ (r₄ : ℝ) / 1024) (hm5 : |mr 5 - cr 5| ≤ (r₅ : ℝ) / 1024)
    (hm6 : |mr 6 - cr 6| ≤ (r₆ : ℝ) / 1024) (hm7 : |mr 7 - cr 7| ≤ (r₇ : ℝ) / 1024)
    (hthr : 1024 ^ 2 * K ≤ (thr : ℝ))
    (hok : stepBox8dNat c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇
      u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ au₀ au₁ au₂ au₃ au₄ au₅ au₆ au₇ thr = true) :
    K < |∑ k : Fin 8, mr k * ur k| := by
  unfold stepBox8dNat at hok
  dsimp only at hok
  have hlt := Nat.blt_eq.mp hok
  have hlt_r : (r₀ : ℝ) * au₀ + r₁ * au₁ + r₂ * au₂ + r₃ * au₃ +
      r₄ * au₄ + r₅ * au₅ + r₆ * au₆ + r₇ * au₇ + thr <
      ((absDiff (c₀ * u₀ + c₁ * u₁ + c₂ * u₂ + c₃ * u₃ +
                 c₄ * u₄ + c₅ * u₅ + c₆ * u₆ + c₇ * u₇ + 67108864)
        (4096 * (u₀ + u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇) +
         2048 * (c₀ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇)) : Nat) : ℝ) := by
    have : ((r₀ * au₀ + r₁ * au₁ + r₂ * au₂ + r₃ * au₃ +
             r₄ * au₄ + r₅ * au₅ + r₆ * au₆ + r₇ * au₇ + thr : Nat) : ℝ) <
      ((absDiff (c₀ * u₀ + c₁ * u₁ + c₂ * u₂ + c₃ * u₃ +
                 c₄ * u₄ + c₅ * u₅ + c₆ * u₆ + c₇ * u₇ + 67108864)
        (4096 * (u₀ + u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇) +
         2048 * (c₀ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇)) : Nat) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this; exact this
  rw [absDiff_cast] at hlt_r
  have hdot : ((c₀ * u₀ + c₁ * u₁ + c₂ * u₂ + c₃ * u₃ +
                c₄ * u₄ + c₅ * u₅ + c₆ * u₆ + c₇ * u₇ + 67108864 : Nat) : ℝ) -
      ((4096 * (u₀ + u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇) +
        2048 * (c₀ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇) : Nat) : ℝ) =
      1024 ^ 2 * (∑ k : Fin 8, cr k * ur k) := by
    rw [Fin.sum_univ_eight]
    push_cast
    linarith [offset_term c₀ u₀ (cr 0) (ur 0) hc0 hu0,
              offset_term c₁ u₁ (cr 1) (ur 1) hc1 hu1,
              offset_term c₂ u₂ (cr 2) (ur 2) hc2 hu2,
              offset_term c₃ u₃ (cr 3) (ur 3) hc3 hu3,
              offset_term c₄ u₄ (cr 4) (ur 4) hc4 hu4,
              offset_term c₅ u₅ (cr 5) (ur 5) hc5 hu5,
              offset_term c₆ u₆ (cr 6) (ur 6) hc6 hu6,
              offset_term c₇ u₇ (cr 7) (ur 7) hc7 hu7]
  rw [hdot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024 ^ 2)] at hlt_r
  let rf : Fin 8 → ℝ := fun k =>
    match k.1 with
    | 0 => (r₀ : ℝ) / 1024 | 1 => (r₁ : ℝ) / 1024 | 2 => (r₂ : ℝ) / 1024 | 3 => (r₃ : ℝ) / 1024
    | 4 => (r₄ : ℝ) / 1024 | 5 => (r₅ : ℝ) / 1024 | 6 => (r₆ : ℝ) / 1024 | _ => (r₇ : ℝ) / 1024
  have hhm : ∀ k : Fin 8, |mr k - cr k| ≤ rf k := by
    intro k; fin_cases k <;> assumption
  have hlin := M036.SharpBounds.lin8_box_lb cr rf mr ur hhm
  have hrad : 1024 ^ 2 * (∑ k : Fin 8, rf k * |ur k|) ≤
      (r₀ : ℝ) * au₀ + r₁ * au₁ + r₂ * au₂ + r₃ * au₃ +
      r₄ * au₄ + r₅ * au₅ + r₆ * au₆ + r₇ * au₇ := by
    rw [Fin.sum_univ_eight]
    change 1024 ^ 2 * ((r₀ : ℝ) / 1024 * |ur 0| + (r₁ : ℝ) / 1024 * |ur 1| +
      (r₂ : ℝ) / 1024 * |ur 2| + (r₃ : ℝ) / 1024 * |ur 3| +
      (r₄ : ℝ) / 1024 * |ur 4| + (r₅ : ℝ) / 1024 * |ur 5| +
      (r₆ : ℝ) / 1024 * |ur 6| + (r₇ : ℝ) / 1024 * |ur 7|) ≤ _
    have a0 := mul_le_mul_of_nonneg_left hau0 (Nat.cast_nonneg r₀)
    have a1 := mul_le_mul_of_nonneg_left hau1 (Nat.cast_nonneg r₁)
    have a2 := mul_le_mul_of_nonneg_left hau2 (Nat.cast_nonneg r₂)
    have a3 := mul_le_mul_of_nonneg_left hau3 (Nat.cast_nonneg r₃)
    have a4 := mul_le_mul_of_nonneg_left hau4 (Nat.cast_nonneg r₄)
    have a5 := mul_le_mul_of_nonneg_left hau5 (Nat.cast_nonneg r₅)
    have a6 := mul_le_mul_of_nonneg_left hau6 (Nat.cast_nonneg r₆)
    have a7 := mul_le_mul_of_nonneg_left hau7 (Nat.cast_nonneg r₇)
    linarith
  linarith

/-! ## Part 2: Recursive 1D-bisection box-tree certificate soundness -/

/-- Recursive covering tree certificate over `rootBox` (`[-1, 1]^2 × [-2, 2]^2`). -/
inductive BoxTree (Leaf : Type*) where
  | outsideGeom (rt ru ti_lo ti_hi ui_lo ui_hi z_lo : Int)
  | split (ax : Fin 4) (left right : BoxTree Leaf)
  | leaf (w : Leaf)

/-- Predicate stating that `ScaledCover` holds on every point `(t, u) ∈ InBox bx ∩ HalfRegion`. -/
def BoxCovered (bx : Box4) : Prop :=
  ∀ t u, InBox bx t u → HalfRegion t u →
    let p : Vec := (1, t)
    let q : Vec := (u, 1)
    let D := ‖wedge p q‖
    D < ‖wedge (atG model frame.a p) q‖ ∨ D < ‖wedge p (atG model frame.a q)‖ ∨
    ∃ α : ℝ, 0 < α ∧ ScaledClosed model M036.FullPool.pool α p q {1, frame.a} {1, frame.a}

/-- Check a recursive `BoxTree` given a leaf verifier `checkLeaf`. -/
def checkBoxTree {Leaf : Type*} (checkLeaf : Box4 → Leaf → Bool) :
    Box4 → BoxTree Leaf → Bool
  | bx, .outsideGeom rt ru ti_lo ti_hi ui_lo ui_hi z_lo =>
      checkOutsideGeom bx rt ru ti_lo ti_hi ui_lo ui_hi z_lo
  | bx, .split ax l r =>
      canSplit bx ax &&
      checkBoxTree checkLeaf (splitBox bx ax).1 l &&
      checkBoxTree checkLeaf (splitBox bx ax).2 r
  | bx, .leaf w => checkLeaf bx w

/-- Soundness of recursive 1D-bisection box-tree checking: any sound leaf verifier lifts to
`BoxCovered bx`. -/
theorem checkBoxTree_sound {Leaf : Type*} {checkLeaf : Box4 → Leaf → Bool}
    (hleaf : ∀ bx w, checkLeaf bx w = true → BoxCovered bx) :
    ∀ {bx : Box4} {tree : BoxTree Leaf}, checkBoxTree checkLeaf bx tree = true → BoxCovered bx
  | bx, .outsideGeom rt ru ti_lo ti_hi ui_lo ui_hi z_lo, h => by
      intro t u hin hhalf
      exact absurd hhalf (checkOutsideGeom_sound h hin)
  | bx, .split ax l r, h => by
      simp only [checkBoxTree, Bool.and_eq_true] at h
      obtain ⟨⟨hcan, hl⟩, hr⟩ := h
      intro t u hin hhalf
      rcases splitBox_sound hcan hin with h1 | h2
      · exact checkBoxTree_sound hleaf hl t u h1 hhalf
      · exact checkBoxTree_sound hleaf hr t u h2 hhalf
  | bx, .leaf w, h => hleaf bx w h

/-- End-to-end bridge: a verified `BoxTree` over `rootBox` directly proves the frozen headline
theorem `UniqueProds M036.G`. -/
theorem up_of_boxTree {Leaf : Type*} {checkLeaf : Box4 → Leaf → Bool}
    (hleaf : ∀ bx w, checkLeaf bx w = true → BoxCovered bx)
    {tree : BoxTree Leaf} (hok : checkBoxTree checkLeaf rootBox tree = true) :
    UniqueProds M036.G := by
  refine M036.SharpBounds.up_of_scaled_cover ?_
  intro t u hhalf
  exact checkBoxTree_sound hleaf hok t u (rootBox_covers_half hhalf) hhalf

end Soundness

end M036.CoverPrune
end
