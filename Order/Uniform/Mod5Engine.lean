module

public import Order.Uniform.QuaternionCayley
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Exact `q`-Adic Expansion Engine for Cayley Words in `QuaternionAlgebra`

Over any commutative ring `R` and parameters `q, a, c, t : R`, the cleared-denominator Cayley
elements `ũ = (1 + a q² t²) + (2 q t) i` and `s̃ = (1 + c q²) + (2 q) j` satisfy a `q`-graded
invariant (`re, imK` even in `q`; `imI, imJ` odd in `q`) that is closed under multiplication
modulo `(q⁴, q⁵, q⁵, q⁴)`.

We prove the exact closed-form formula for any alternating word
`ũ^{a₀} s̃ ũ^{g₁} s̃ ⋯ s̃ ũ^{g_{m-1}} s̃ ũ^{a₀}` in terms of the cumulative positions
`x₀ ≤ x₁ ≤ ⋯ ≤ x_{m-1}` of the `s̃` factors and their moments `S₁ = ∑ xⱼ`, `S₂ = ∑ xⱼ²`, and
`Sc = ∑_{j < m} (∑_{i < j} xᵢ - j xⱼ)`. This single theorem drives all odd-`p` split and
non-split families (`SL₂^k(ℤ_p)` and `SL₁^{2k}(𝒪_{D_p})`).
-/

@[expose] public section

namespace Collision.Uniform

section HasMod5

variable {R : Type*} [CommRing R]

/-- Congruence normal form for a quaternion modulo `(q⁴, q⁵, q⁵, q⁴)`:
`re ≡ 1 + A q² (mod q⁴)`, `imI ≡ B q + B' q³ (mod q⁵)`,
`imJ ≡ C q + C' q³ (mod q⁵)`, `imK ≡ D q² (mod q⁴)`. -/
structure HasMod5 (q a c : R) (x : QuaternionAlgebra R a 0 c)
    (A B B' C C' D : R) : Prop where
  hre : q ^ 4 ∣ (x.re - (1 + A * q ^ 2))
  himI : q ^ 5 ∣ (x.imI - (B * q + B' * q ^ 3))
  himJ : q ^ 5 ∣ (x.imJ - (C * q + C' * q ^ 3))
  himK : q ^ 4 ∣ (x.imK - D * q ^ 2)

theorem HasMod5.one (q a c : R) :
    HasMod5 q a c (1 : QuaternionAlgebra R a 0 c) 0 0 0 0 0 0 where
  hre := by simp
  himI := by simp
  himJ := by simp
  himK := by simp

theorem hasMod5_sTilde (q a c : R) :
    HasMod5 q a c (sTilde a c q) c 0 0 2 0 0 where
  hre := by
    have : (sTilde a c q).re - (1 + c * q ^ 2) = 0 := by simp [sTilde]
    rw [this]; exact dvd_zero _
  himI := by simp [sTilde]
  himJ := by
    have : (sTilde a c q).imJ - (2 * q + 0 * q ^ 3) = 0 := by simp [sTilde]
    rw [this]; exact dvd_zero _
  himK := by simp [sTilde]

theorem hasMod5_uTilde (q a c t : R) :
    HasMod5 q a c (uTilde a c q t) (a * t ^ 2) (2 * t) 0 0 0 0 where
  hre := by
    have : (uTilde a c q t).re - (1 + a * t ^ 2 * q ^ 2) = 0 := by simp [uTilde]; ring
    rw [this]; exact dvd_zero _
  himI := by
    have : (uTilde a c q t).imI - (2 * t * q + 0 * q ^ 3) = 0 := by simp [uTilde]; ring
    rw [this]; exact dvd_zero _
  himJ := by simp [uTilde]
  himK := by simp [uTilde]

/-- Multiplication law for `HasMod5`, exact over any `CommRing R`. -/
theorem HasMod5.mul {q a c : R} {x y : QuaternionAlgebra R a 0 c}
    {A₁ B₁ B₁' C₁ C₁' D₁ A₂ B₂ B₂' C₂ C₂' D₂ : R}
    (hx : HasMod5 q a c x A₁ B₁ B₁' C₁ C₁' D₁)
    (hy : HasMod5 q a c y A₂ B₂ B₂' C₂ C₂' D₂) :
    HasMod5 q a c (x * y)
      (A₁ + A₂ + a * B₁ * B₂ + c * C₁ * C₂)
      (B₁ + B₂)
      (B₁' + B₂' + A₁ * B₂ + B₁ * A₂ + c * (D₁ * C₂ - C₁ * D₂))
      (C₁ + C₂)
      (C₁' + C₂' + A₁ * C₂ + C₁ * A₂ + a * (B₁ * D₂ - D₁ * B₂))
      (D₁ + D₂ + B₁ * C₂ - C₁ * B₂) := by
  obtain ⟨r₁, hr₁⟩ := hx.hre
  obtain ⟨u₁, hu₁⟩ := hx.himI
  obtain ⟨v₁, hv₁⟩ := hx.himJ
  obtain ⟨w₁, hw₁⟩ := hx.himK
  obtain ⟨r₂, hr₂⟩ := hy.hre
  obtain ⟨u₂, hu₂⟩ := hy.himI
  obtain ⟨v₂, hv₂⟩ := hy.himJ
  obtain ⟨w₂, hw₂⟩ := hy.himK
  have hxr : x.re = 1 + A₁ * q ^ 2 + q ^ 4 * r₁ := by linear_combination hr₁
  have hxi : x.imI = B₁ * q + B₁' * q ^ 3 + q ^ 5 * u₁ := by linear_combination hu₁
  have hxj : x.imJ = C₁ * q + C₁' * q ^ 3 + q ^ 5 * v₁ := by linear_combination hv₁
  have hxk : x.imK = D₁ * q ^ 2 + q ^ 4 * w₁ := by linear_combination hw₁
  have hyr : y.re = 1 + A₂ * q ^ 2 + q ^ 4 * r₂ := by linear_combination hr₂
  have hyi : y.imI = B₂ * q + B₂' * q ^ 3 + q ^ 5 * u₂ := by linear_combination hu₂
  have hyj : y.imJ = C₂ * q + C₂' * q ^ 3 + q ^ 5 * v₂ := by linear_combination hv₂
  have hyk : y.imK = D₂ * q ^ 2 + q ^ 4 * w₂ := by linear_combination hw₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨r₁ + r₂ + A₁ * A₂ + A₁ * r₂ * q ^ 2 + r₁ * A₂ * q ^ 2 + r₁ * r₂ * q ^ 4 +
      a * (B₁ * B₂' + B₁' * B₂ + B₁ * u₂ * q ^ 2 + B₁' * B₂' * q ^ 2 + B₁' * u₂ * q ^ 4 +
        u₁ * B₂ * q ^ 2 + u₁ * B₂' * q ^ 4 + u₁ * u₂ * q ^ 6) +
      c * (C₁ * C₂' + C₁' * C₂ + C₁ * v₂ * q ^ 2 + C₁' * C₂' * q ^ 2 + C₁' * v₂ * q ^ 4 +
        v₁ * C₂ * q ^ 2 + v₁ * C₂' * q ^ 4 + v₁ * v₂ * q ^ 6) -
      a * c * (D₁ * D₂ + D₁ * w₂ * q ^ 2 + w₁ * D₂ * q ^ 2 + w₁ * w₂ * q ^ 4), ?_⟩
    simp only [QuaternionAlgebra.re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]
    ring
  · refine ⟨u₁ + u₂ + A₁ * B₂' + A₁ * u₂ * q ^ 2 + r₁ * B₂ + r₁ * B₂' * q ^ 2 + r₁ * u₂ * q ^ 4 +
      B₁' * A₂ + B₁ * r₂ + B₁' * r₂ * q ^ 2 + u₁ * A₂ * q ^ 2 + u₁ * r₂ * q ^ 4 +
      c * (D₁ * C₂' + D₁ * v₂ * q ^ 2 + w₁ * C₂ + w₁ * C₂' * q ^ 2 + w₁ * v₂ * q ^ 4 -
        C₁ * w₂ - C₁' * D₂ - C₁' * w₂ * q ^ 2 - v₁ * D₂ * q ^ 2 - v₁ * w₂ * q ^ 4), ?_⟩
    simp only [QuaternionAlgebra.imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]
    ring
  · refine ⟨v₁ + v₂ + A₁ * C₂' + A₁ * v₂ * q ^ 2 + r₁ * C₂ + r₁ * C₂' * q ^ 2 + r₁ * v₂ * q ^ 4 +
      C₁' * A₂ + C₁ * r₂ + C₁' * r₂ * q ^ 2 + v₁ * A₂ * q ^ 2 + v₁ * r₂ * q ^ 4 +
      a * (B₁ * w₂ + B₁' * D₂ + B₁' * w₂ * q ^ 2 + u₁ * D₂ * q ^ 2 + u₁ * w₂ * q ^ 4 -
        D₁ * B₂' - D₁ * u₂ * q ^ 2 - w₁ * B₂ - w₁ * B₂' * q ^ 2 - w₁ * u₂ * q ^ 4), ?_⟩
    simp only [QuaternionAlgebra.imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]
    ring
  · refine ⟨w₁ + w₂ + A₁ * D₂ + A₁ * w₂ * q ^ 2 + r₁ * D₂ * q ^ 2 + r₁ * w₂ * q ^ 4 +
      D₁ * A₂ + D₁ * r₂ * q ^ 2 + w₁ * A₂ * q ^ 2 + w₁ * r₂ * q ^ 4 +
      B₁ * C₂' + B₁' * C₂ + B₁ * v₂ * q ^ 2 + B₁' * C₂' * q ^ 2 + B₁' * v₂ * q ^ 4 +
        u₁ * C₂ * q ^ 2 + u₁ * C₂' * q ^ 4 + u₁ * v₂ * q ^ 6 -
      (C₁ * B₂' + C₁' * B₂ + C₁ * u₂ * q ^ 2 + C₁' * B₂' * q ^ 2 + C₁' * u₂ * q ^ 4 +
        v₁ * B₂ * q ^ 2 + v₁ * B₂' * q ^ 4 + v₁ * u₂ * q ^ 6), ?_⟩
    simp only [QuaternionAlgebra.imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]
    ring

/-! ### Exact binomial identities for `uTilde ^ n` and word accumulation -/

private lemma choose_two_mul_add_two_two (n : ℕ) :
    Nat.choose (2 * (n + 1)) 2 = Nat.choose (2 * n) 2 + 4 * n + 1 := by
  have h1 : Nat.choose (2 * n + 2) 2 = Nat.choose (2 * n + 1) 1 + Nat.choose (2 * n + 1) 2 :=
    Nat.choose_succ_succ (2 * n + 1) 1
  have h2 : Nat.choose (2 * n + 1) 2 = Nat.choose (2 * n) 1 + Nat.choose (2 * n) 2 :=
    Nat.choose_succ_succ (2 * n) 1
  rw [Nat.choose_one_right] at h1 h2
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  omega

private lemma choose_two_mul_add_two_three (n : ℕ) :
    Nat.choose (2 * (n + 1)) 3 = Nat.choose (2 * n) 3 + 2 * Nat.choose (2 * n) 2 + 2 * n := by
  have h1 : Nat.choose (2 * n + 2) 3 = Nat.choose (2 * n + 1) 2 + Nat.choose (2 * n + 1) 3 :=
    Nat.choose_succ_succ (2 * n + 1) 2
  have h2 : Nat.choose (2 * n + 1) 3 = Nat.choose (2 * n) 2 + Nat.choose (2 * n) 3 :=
    Nat.choose_succ_succ (2 * n) 2
  have h3 : Nat.choose (2 * n + 1) 2 = Nat.choose (2 * n) 1 + Nat.choose (2 * n) 2 :=
    Nat.choose_succ_succ (2 * n) 1
  rw [Nat.choose_one_right] at h3
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  omega

private lemma choose_two_mul_add_two_eq (n : ℕ) :
    2 * Nat.choose (2 * n) 2 = 4 * n ^ 2 - 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_two_mul_add_two_two]
    have h1 : 2 * n ≤ 4 * n ^ 2 := by nlinarith
    have h2 : 2 * (n + 1) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    zify [h1, h2] at ih ⊢
    linarith

/-- Exact `HasMod5` normal form for `uTilde a c q t ^ n`. -/
theorem hasMod5_uTilde_pow (q a c t : R) (n : ℕ) :
    HasMod5 q a c (uTilde a c q t ^ n)
      ((Nat.choose (2 * n) 2 : R) * a * t ^ 2)
      (2 * (n : R) * t)
      ((Nat.choose (2 * n) 3 : R) * a * t ^ 3)
      0 0 0 := by
  induction n with
  | zero =>
    simpa using HasMod5.one q a c
  | succ n ih =>
    rw [pow_succ]
    have h := ih.mul (hasMod5_uTilde q a c t)
    convert h using 1
    · rw [choose_two_mul_add_two_two]; push_cast; ring
    · push_cast; ring
    · rw [choose_two_mul_add_two_three]; push_cast; ring
    · ring
    · ring
    · ring

/-- Closed-form `HasMod5` accumulator invariant for an alternating word with cumulative
`u`-exponent `x`, `s`-count `k`, position sum `S₁`, square sum `S₂`, and cross-moment `Sc`. -/
def WordMod5 (q a c t : R) (w : QuaternionAlgebra R a 0 c)
    (x k : ℕ) (S₁ S₂ Sc : ℤ) : Prop :=
  HasMod5 q a c w
    ((Nat.choose (2 * x) 2 : R) * a * t ^ 2 + (Nat.choose (2 * k) 2 : R) * c)
    (2 * (x : R) * t)
    ((Nat.choose (2 * x) 3 : R) * a * t ^ 3 +
      2 * (x : R) * (Nat.choose (2 * k) 2 : R) * c * t + 16 * (Sc : R) * c * t)
    (2 * (k : R))
    (a * t ^ 2 * (16 * (S₂ : R) - 16 * (x : R) * (S₁ : R) +
      4 * (k : R) * (x : R) ^ 2 - 2 * (k : R) * (x : R)) +
      c * (Nat.choose (2 * k) 3 : R))
    (4 * t * (2 * (S₁ : R) - (k : R) * (x : R)))

theorem WordMod5.one (q a c t : R) :
    WordMod5 q a c t 1 0 0 0 0 0 := by
  simpa [WordMod5] using HasMod5.one q a c

/-- Multiplying on the right by `uTilde` advances `x ↦ x + 1` leaving `k, S₁, S₂, Sc` fixed. -/
theorem WordMod5.mul_uTilde {q a c t : R} {w : QuaternionAlgebra R a 0 c}
    {x k : ℕ} {S₁ S₂ Sc : ℤ}
    (hw : WordMod5 q a c t w x k S₁ S₂ Sc) :
    WordMod5 q a c t (w * uTilde a c q t) (x + 1) k S₁ S₂ Sc := by
  have h := hw.mul (hasMod5_uTilde q a c t)
  unfold WordMod5
  convert h using 1
  · rw [choose_two_mul_add_two_two]; push_cast; ring
  · push_cast; ring
  · rw [choose_two_mul_add_two_three]; push_cast; ring
  · ring
  · push_cast; ring
  · push_cast; ring

/-- Multiplying on the right by `uTilde ^ e` advances `x ↦ x + e` leaving `k, S₁, S₂, Sc` fixed. -/
theorem WordMod5.mul_uTilde_pow {q a c t : R} {w : QuaternionAlgebra R a 0 c}
    {x k : ℕ} {S₁ S₂ Sc : ℤ}
    (hw : WordMod5 q a c t w x k S₁ S₂ Sc) (e : ℕ) :
    WordMod5 q a c t (w * uTilde a c q t ^ e) (x + e) k S₁ S₂ Sc := by
  induction e with
  | zero => simpa using hw
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    exact ih.mul_uTilde

/-- Multiplying on the right by `sTilde` advances `k ↦ k + 1` and updates the moments
`S₁ ↦ S₁ + x`, `S₂ ↦ S₂ + x²`, `Sc ↦ Sc + (S₁ - k * x)`. -/
theorem WordMod5.mul_sTilde {q a c t : R} {w : QuaternionAlgebra R a 0 c}
    {x k : ℕ} {S₁ S₂ Sc : ℤ}
    (hw : WordMod5 q a c t w x k S₁ S₂ Sc) :
    WordMod5 q a c t (w * sTilde a c q) x (k + 1)
      (S₁ + x) (S₂ + (x : ℤ) ^ 2) (Sc + (S₁ - (k : ℤ) * (x : ℤ))) := by
  have h := hw.mul (hasMod5_sTilde q a c)
  have hch_x : (Nat.choose (2 * x) 2 : R) * 2 = 4 * (x : R) ^ 2 - 2 * (x : R) := by
    have hnat := choose_two_mul_add_two_eq x
    have hle : 2 * x ≤ 4 * x ^ 2 := by nlinarith
    have hz : (2 * Nat.choose (2 * x) 2 : ℤ) = 4 * (x : ℤ) ^ 2 - 2 * (x : ℤ) := by
      zify [hle] at hnat; linarith
    have hr := congrArg (Int.cast (R := R)) hz
    push_cast at hr
    linear_combination hr
  have hch_k : (Nat.choose (2 * (k + 1)) 3 : R) =
      (Nat.choose (2 * k) 3 : R) + 2 * (Nat.choose (2 * k) 2 : R) + 2 * (k : R) := by
    have hnat := congrArg (Nat.cast (R := R)) (choose_two_mul_add_two_three k)
    push_cast at hnat
    exact hnat
  unfold WordMod5
  convert h using 1
  · rw [choose_two_mul_add_two_two]; push_cast; ring
  · ring
  · rw [choose_two_mul_add_two_two]; push_cast; ring
  · push_cast; ring
  · rw [hch_k]
    push_cast
    linear_combination -a * t ^ 2 * hch_x
  · push_cast; ring

/-- Track `(x, k, S₁, S₂, Sc)` along a list of gaps `mid` starting from `(a₀, 0, 0, 0, 0)`. -/
def accumState : ℕ → ℕ → ℤ → ℤ → ℤ → List ℕ → ℕ × ℕ × ℤ × ℤ × ℤ
  | x, k, S₁, S₂, Sc, [] =>
      (x, k + 1, S₁ + x, S₂ + (x : ℤ) ^ 2, Sc + (S₁ - (k : ℤ) * (x : ℤ)))
  | x, k, S₁, S₂, Sc, g :: rest =>
      accumState (x + g) (k + 1) (S₁ + x) (S₂ + (x : ℤ) ^ 2) (Sc + (S₁ - (k : ℤ) * (x : ℤ))) rest

theorem WordMod5.mul_innerWord {q a c t : R} {w : QuaternionAlgebra R a 0 c}
    (x k : ℕ) (S₁ S₂ Sc : ℤ) (mid : List ℕ)
    (hw : WordMod5 q a c t w x k S₁ S₂ Sc) :
    let st := accumState x k S₁ S₂ Sc mid
    WordMod5 q a c t (w * innerWord (uTilde a c q t) (sTilde a c q) mid)
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 := by
  induction mid generalizing w x k S₁ S₂ Sc with
  | nil =>
    simpa [innerWord, accumState] using hw.mul_sTilde
  | cons g rest ih =>
    simp only [innerWord, accumState]
    rw [← mul_assoc, ← mul_assoc]
    exact ih (x + g) (k + 1) (S₁ + x) (S₂ + (x : ℤ) ^ 2) (Sc + (S₁ - (k : ℤ) * (x : ℤ)))
      (hw.mul_sTilde.mul_uTilde_pow g)

/-- Closed-form `HasMod5` normal form for any palindromic Cayley word `palWord ũ s̃ a₀ mid`. -/
theorem palWord_wordMod5 (q a c t : R) (a₀ : ℕ) (mid : List ℕ) :
    let st := accumState a₀ 0 0 0 0 mid
    WordMod5 q a c t (palWord (uTilde a c q t) (sTilde a c q) a₀ mid)
      (st.1 + a₀) st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 := by
  have h1 : WordMod5 q a c t (uTilde a c q t ^ a₀) a₀ 0 0 0 0 := by
    simpa using (WordMod5.one q a c t).mul_uTilde_pow a₀
  have h2 := h1.mul_innerWord a₀ 0 0 0 0 mid
  simpa [palWord] using h2.mul_uTilde_pow a₀

end HasMod5

end Collision.Uniform
end
