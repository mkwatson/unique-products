module

public import Order.HigherRank.Octagon.Bending
public import Order.HigherRank.Octagon.Ladder

/-!
# The `B₂` octagon criterion (`b2Octagon_exists_ravel` and `b2Octagon_not_diffuse`)

Given eight infinite-order elements `s : ZMod 8 → H` forming a `B₂` octagon with parameters
`α, β, γ : ZMod 4 → ℤ`, sixth-power scaling `t i = s i ^ 6` yields even bending exponents
`6 * α j = 2 * (3 * α j)` and `6 * γ j = 2 * (3 * γ j)` with half-steps `k_i ≥ 3`.

On the union of the two hyperplanes `{v₇ = 0}` and `{v₃ = 0}`, all four Heisenberg triples and all
four step-3 Borel blocks appear as contiguous middle sandwiches in
`evalOct t v = t₂^v₂ t₁^v₁ t₀^v₀ t₃^v₃ t₇^v₇ t₆^v₆ t₅^v₅ t₄^v₄`. Eight boxes arranged in the
4-fold symmetric cycle `B₂ → B₁ → B₄ → B₃ → B₆ → B₅ → B₀ → B₇ → B₂` cover every element by
either a linear ladder step or a bend into the next box, yielding a ravel of size at most
`1152 * Nat.log 2 M + 3744`.
-/

@[expose] public section

namespace Collision.HexGen.Proof

/-- Eight integer coordinates `(v₀, ..., v₇)` indexing `(t₀, ..., t₇)`. -/
structure OctCoord where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  deriving DecidableEq

/-- Cartesian box of eight integer finsets in `OctCoord`. -/
def mkOctBox (S0 S1 S2 S3 S4 S5 S6 S7 : Finset ℤ) : Finset OctCoord :=
  (S0 ×ˢ S1 ×ˢ S2 ×ˢ S3 ×ˢ S4 ×ˢ S5 ×ˢ S6 ×ˢ S7).image fun p =>
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩

private lemma mem_mkOctBox {S0 S1 S2 S3 S4 S5 S6 S7 : Finset ℤ} {p : OctCoord} :
    p ∈ mkOctBox S0 S1 S2 S3 S4 S5 S6 S7 ↔
      p.v0 ∈ S0 ∧ p.v1 ∈ S1 ∧ p.v2 ∈ S2 ∧ p.v3 ∈ S3 ∧
      p.v4 ∈ S4 ∧ p.v5 ∈ S5 ∧ p.v6 ∈ S6 ∧ p.v7 ∈ S7 := by
  cases p
  simp only [mkOctBox, Finset.mem_image, Finset.mem_product, Prod.exists, OctCoord.mk.injEq]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨_, _, _, _, _, _, _, _, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma card_mkOctBox_le (S0 S1 S2 S3 S4 S5 S6 S7 : Finset ℤ) :
    (mkOctBox S0 S1 S2 S3 S4 S5 S6 S7).card ≤
      S0.card * S1.card * S2.card * S3.card * S4.card * S5.card * S6.card * S7.card := by
  calc
    (mkOctBox S0 S1 S2 S3 S4 S5 S6 S7).card
        ≤ (S0 ×ˢ S1 ×ˢ S2 ×ˢ S3 ×ˢ S4 ×ˢ S5 ×ˢ S6 ×ˢ S7).card := Finset.card_image_le
    _ = S0.card * S1.card * S2.card * S3.card * S4.card * S5.card * S6.card * S7.card := by
        simp [Finset.card_product, mul_assoc]

/-- Coordinate interval `{0}`. -/
def I0 : Finset ℤ := {0}
/-- Coordinate interval `{-1, 0, 1}`. -/
def I1 : Finset ℤ := {-1, 0, 1}
/-- Coordinate interval `{-2, -1, 0, 1, 2}`. -/
def I2 : Finset ℤ := {-2, -1, 0, 1, 2}

private lemma card_I0 : I0.card = 1 := by decide
private lemma card_I1 : I1.card = 3 := by decide
private lemma card_I2 : I2.card = 5 := by decide

private lemma mem_I0 {t : ℤ} : t ∈ I0 ↔ t = 0 := by simp [I0]
private lemma zero_mem_I0 : (0 : ℤ) ∈ I0 := by simp [I0]
private lemma zero_mem_I1 : (0 : ℤ) ∈ I1 := by simp [I1]
private lemma one_mem_I1 : (1 : ℤ) ∈ I1 := by decide
private lemma neg_one_mem_I1 : (-1 : ℤ) ∈ I1 := by decide
private lemma zero_mem_I2 : (0 : ℤ) ∈ I2 := by simp [I2]

private lemma pm_one_mem_I1 {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε ∈ I1 ∧ -ε ∈ I1 := by
  rcases hε with rfl | rfl <;> decide

private lemma I1_add_pm_one_mem_I2 {t ε : ℤ} (ht : t ∈ I1) (hε : ε = 1 ∨ ε = -1) :
    t + ε ∈ I2 ∧ t - ε ∈ I2 := by
  have ht' : t = -1 ∨ t = 0 ∨ t = 1 := by simpa [I1] using ht
  rcases ht' with rfl | rfl | rfl <;> rcases hε with rfl | rfl <;> decide

private lemma I1_subset_dyadicLadder3 {k : ℕ} (hk : 3 ≤ k) {t : ℤ} (ht : t ∈ I1) :
    t ∈ dyadicLadder3 k := by
  have ht' : t = -1 ∨ t = 0 ∨ t = 1 := by simpa [I1] using ht
  rcases ht' with rfl | rfl | rfl <;>
    exact mem_dyadicLadder3_of_abs_le_three hk (by omega)

private lemma I2_add_pm_one_mem_dyadicLadder3 {k : ℕ} (hk : 3 ≤ k) {t ε : ℤ}
    (ht : t ∈ I2) (hε : ε = 1 ∨ ε = -1) :
    t + ε ∈ dyadicLadder3 k ∧ t - ε ∈ dyadicLadder3 k := by
  have ht' : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by simpa [I2] using ht
  rcases ht' with rfl | rfl | rfl | rfl | rfl <;> rcases hε with rfl | rfl <;>
    exact ⟨mem_dyadicLadder3_of_abs_le_three hk (by omega),
      mem_dyadicLadder3_of_abs_le_three hk (by omega)⟩

private lemma exists_sign_cancel (k' r : ℤ)
    (hr : r = (k'.natAbs : ℤ) ∨ r = -(k'.natAbs : ℤ)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ r - ε * k' = 0 := by
  rcases le_or_gt 0 k' with hk | hk
  · have habs : (k'.natAbs : ℤ) = k' := Int.natAbs_of_nonneg hk
    rcases hr with rfl | rfl
    · exact ⟨1, Or.inl rfl, by rw [habs]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [habs]; ring⟩
  · have habs : (k'.natAbs : ℤ) = -k' := Int.ofNat_natAbs_of_nonpos hk.le
    rcases hr with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by rw [habs]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [habs]; ring⟩

private lemma exists_sign_eq_neg_mul (k' r : ℤ)
    (hr : r = (k'.natAbs : ℤ) ∨ r = -(k'.natAbs : ℤ)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ r = -ε * k' := by
  rcases exists_sign_cancel k' r hr with ⟨ε, hε, h0⟩
  exact ⟨-ε, by rcases hε with rfl | rfl <;> simp, by linarith⟩

/-- Two-hyperplane evaluation map
`Φ(v₀, ..., v₇) = t₂^v₂ t₁^v₁ t₀^v₀ t₃^v₃ t₇^v₇ t₆^v₆ t₅^v₅ t₄^v₄`. -/
def evalOct {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) : H :=
  t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 *
    t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4

/-! ### Linear midpoint steps along each coordinate -/

private lemma evalOct_step_v0 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 0 ^ d ≠ 1) :
    evalOct t { p with v0 := p.v0 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v0 := p.v0 + d })⁻¹ * evalOct t p =
        evalOct t { p with v0 := p.v0 - d } := by
  simpa only [evalOct, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1)
      (t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 0) p.v0 d hd

private lemma evalOct_step_v1 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 1 ^ d ≠ 1) :
    evalOct t { p with v1 := p.v1 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v1 := p.v1 + d })⁻¹ * evalOct t p =
        evalOct t { p with v1 := p.v1 - d } := by
  simpa only [evalOct, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.v2)
      (t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 1) p.v1 d hd

private lemma evalOct_step_v2 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 2 ^ d ≠ 1) :
    evalOct t { p with v2 := p.v2 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v2 := p.v2 + d })⁻¹ * evalOct t p =
        evalOct t { p with v2 := p.v2 - d } := by
  simpa only [evalOct, one_mul, mul_assoc] using
    midpoint_middle_zpow (1 : H)
      (t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4)
      (t 2) p.v2 d hd

private lemma evalOct_step_v3 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 3 ^ d ≠ 1) :
    evalOct t { p with v3 := p.v3 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v3 := p.v3 + d })⁻¹ * evalOct t p =
        evalOct t { p with v3 := p.v3 - d } := by
  simpa only [evalOct, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0)
      (t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 3) p.v3 d hd

private lemma evalOct_step_v4 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 4 ^ d ≠ 1) :
    evalOct t { p with v4 := p.v4 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v4 := p.v4 + d })⁻¹ * evalOct t p =
        evalOct t { p with v4 := p.v4 - d } := by
  simpa only [evalOct, mul_one, mul_assoc] using
    midpoint_middle_zpow
      (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5)
      (1 : H) (t 4) p.v4 d hd

private lemma evalOct_step_v5 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 5 ^ d ≠ 1) :
    evalOct t { p with v5 := p.v5 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v5 := p.v5 + d })⁻¹ * evalOct t p =
        evalOct t { p with v5 := p.v5 - d } := by
  simpa only [evalOct, mul_assoc] using
    midpoint_middle_zpow
      (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6)
      (t 4 ^ p.v4) (t 5) p.v5 d hd

private lemma evalOct_step_v6 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 6 ^ d ≠ 1) :
    evalOct t { p with v6 := p.v6 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v6 := p.v6 + d })⁻¹ * evalOct t p =
        evalOct t { p with v6 := p.v6 - d } := by
  simpa only [evalOct, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7)
      (t 5 ^ p.v5 * t 4 ^ p.v4) (t 6) p.v6 d hd

private lemma evalOct_step_v7 {H : Type*} [Group H] (t : ZMod 8 → H) (p : OctCoord) (d : ℤ)
    (hd : t 7 ^ d ≠ 1) :
    evalOct t { p with v7 := p.v7 + d } ≠ evalOct t p ∧
      evalOct t p * (evalOct t { p with v7 := p.v7 + d })⁻¹ * evalOct t p =
        evalOct t { p with v7 := p.v7 - d } := by
  simpa only [evalOct, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3)
      (t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 7) p.v7 d hd

/-! ### Contiguous sandwiches on `{v₇ = 0}` and `{v₃ = 0}` -/

private lemma triple_rev {H : Type*} [Group H] {a b c : H}
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) (x y z : ℤ) :
    c ^ z * b ^ y * a ^ x = a ^ x * b ^ y * c ^ z := by
  calc
    c ^ z * b ^ y * a ^ x = b ^ y * c ^ z * a ^ x := by rw [(hbc.zpow_zpow y z).symm.eq]
    _ = b ^ y * (a ^ x * c ^ z) := by rw [mul_assoc, (hac.zpow_zpow x z).symm.eq]
    _ = a ^ x * b ^ y * c ^ z := by rw [← mul_assoc, (hab.zpow_zpow x y).symm.eq]

private lemma evalOct_sandwich_1 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c01 : Commute (t 0) (t 1)) (c02 : Commute (t 0) (t 2)) (c12 : Commute (t 1) (t 2))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      1 * (t 0 ^ v0 * t 1 ^ v1 * t 2 ^ v2 * t 3 ^ v3) *
        (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
  simp only [evalOct, zpow_zero, one_mul, mul_one]
  rw [triple_rev c01 c02 c12 v0 v1 v2]
  simp only [mul_assoc]

private lemma evalOct_sandwich_2 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c01 : Commute (t 0) (t 1)) (c02 : Commute (t 0) (t 2))
    (c12 : Commute (t 1) (t 2)) (c23 : Commute (t 2) (t 3))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      t 0 ^ v0 * (t 1 ^ v1 * t 3 ^ v3 * t 2 ^ v2) *
        (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
  rw [evalOct_sandwich_1 c01 c02 c12, one_mul]
  simp only [mul_assoc]
  congr 2
  rw [← mul_assoc (t 2 ^ v2) (t 3 ^ v3), (c23.zpow_zpow v2 v3).eq, mul_assoc]

private lemma evalOct_sandwich_3 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c02 : Commute (t 0) (t 2)) (c12 : Commute (t 1) (t 2))
    (c45 : Commute (t 4) (t 5)) (c46 : Commute (t 4) (t 6)) (c56 : Commute (t 5) (t 6))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      (t 1 ^ v1 * t 0 ^ v0) * (t 2 ^ v2 * t 3 ^ v3 * t 4 ^ v4 * t 5 ^ v5) * t 6 ^ v6 := by
  have hL : t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0 = t 1 ^ v1 * t 0 ^ v0 * t 2 ^ v2 := by
    calc
      t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0 = t 1 ^ v1 * t 2 ^ v2 * t 0 ^ v0 := by
        rw [(c12.zpow_zpow v1 v2).symm.eq]
      _ = t 1 ^ v1 * (t 0 ^ v0 * t 2 ^ v2) := by
        rw [mul_assoc, (c02.zpow_zpow v0 v2).symm.eq]
      _ = t 1 ^ v1 * t 0 ^ v0 * t 2 ^ v2 := by rw [← mul_assoc]
  have hR : t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4 = t 4 ^ v4 * t 5 ^ v5 * t 6 ^ v6 :=
    triple_rev c45 c46 c56 v4 v5 v6
  calc
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩
        = (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * t 3 ^ v3 * (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
          simp only [evalOct, zpow_zero, mul_one, mul_assoc]
    _ = (t 1 ^ v1 * t 0 ^ v0 * t 2 ^ v2) * t 3 ^ v3 * (t 4 ^ v4 * t 5 ^ v5 * t 6 ^ v6) := by
          rw [hL, hR]
    _ = (t 1 ^ v1 * t 0 ^ v0) * (t 2 ^ v2 * t 3 ^ v3 * t 4 ^ v4 * t 5 ^ v5) * t 6 ^ v6 := by
          simp only [mul_assoc]

private lemma evalOct_sandwich_4 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c45 : Commute (t 4) (t 5)) (c46 : Commute (t 4) (t 6)) (c56 : Commute (t 5) (t 6))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * (t 3 ^ v3 * t 5 ^ v5 * t 4 ^ v4) * t 6 ^ v6 := by
  have hR : t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4 = t 5 ^ v5 * t 4 ^ v4 * t 6 ^ v6 := by
    calc
      t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4 = t 4 ^ v4 * t 5 ^ v5 * t 6 ^ v6 :=
        triple_rev c45 c46 c56 v4 v5 v6
      _ = t 5 ^ v5 * t 4 ^ v4 * t 6 ^ v6 := by rw [(c45.zpow_zpow v4 v5).eq]
  calc
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩
        = (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * t 3 ^ v3 * (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
          simp only [evalOct, zpow_zero, mul_one, mul_assoc]
    _ = (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * t 3 ^ v3 * (t 5 ^ v5 * t 4 ^ v4 * t 6 ^ v6) := by
          rw [hR]
    _ = (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * (t 3 ^ v3 * t 5 ^ v5 * t 4 ^ v4) * t 6 ^ v6 := by
          simp only [mul_assoc]

private lemma evalOct_sandwich_5 {H : Type*} [Group H] {t : ZMod 8 → H}
    (v0 v1 v2 v4 v5 v6 v7 : ℤ) :
    evalOct t ⟨v0, v1, v2, 0, v4, v5, v6, v7⟩ =
      (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * (t 7 ^ v7 * t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) * 1 := by
  simp only [evalOct, zpow_zero, mul_one, mul_assoc]

private lemma evalOct_sandwich_6 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c56 : Commute (t 5) (t 6)) (v0 v1 v2 v4 v5 v6 v7 : ℤ) :
    evalOct t ⟨v0, v1, v2, 0, v4, v5, v6, v7⟩ =
      (t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0) * (t 7 ^ v7 * t 5 ^ v5 * t 6 ^ v6) * t 4 ^ v4 := by
  simp only [evalOct, zpow_zero, mul_one, mul_assoc]
  congr 4
  rw [← mul_assoc (t 6 ^ v6) (t 5 ^ v5), (c56.zpow_zpow v5 v6).symm.eq, mul_assoc]

private lemma evalOct_sandwich_0 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c70 : Commute (t 7) (t 0)) (v0 v1 v2 v4 v5 v6 v7 : ℤ) :
    evalOct t ⟨v0, v1, v2, 0, v4, v5, v6, v7⟩ =
      t 2 ^ v2 * (t 1 ^ v1 * t 7 ^ v7 * t 0 ^ v0) * (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
  simp only [evalOct, zpow_zero, mul_one, mul_assoc]
  congr 2
  rw [← mul_assoc (t 0 ^ v0) (t 7 ^ v7), (c70.zpow_zpow v7 v0).symm.eq, mul_assoc]

private lemma evalOct_sandwich_7 {H : Type*} [Group H] {t : ZMod 8 → H}
    (v0 v1 v2 v4 v5 v6 v7 : ℤ) :
    evalOct t ⟨v0, v1, v2, 0, v4, v5, v6, v7⟩ =
      t 2 ^ v2 * (t 1 ^ v1 * t 0 ^ v0 * t 7 ^ v7 * t 6 ^ v6) * (t 5 ^ v5 * t 4 ^ v4) := by
  simp only [evalOct, zpow_zero, mul_one, mul_assoc]

/-! ### Quantitative `B₂` octagon criterion -/

/-- **Quantitative `B₂` Octagon Criterion.** Every infinite-order `B₂` octagon in `H` forces an
explicit eight-box ravel of cardinality at most `1152 * Nat.log 2 M + 3744`, where
`M = max_j max(|α j|, |γ j|)`. -/
theorem b2Octagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    (hinf : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤
        1152 * Nat.log 2 (Finset.univ.sup fun j : ZMod 4 => max (α j).natAbs (γ j).natAbs) +
          3744 := by
  classical
  -- Sixth-power scaling `t i = s i ^ 6` ensures every bending half-step `k_i ≥ 3`.
  let t : ZMod 8 → H := fun i => s i ^ (6 : ℕ)
  let α' : ZMod 4 → ℤ := fun j => 6 * α j
  let β' : ZMod 4 → ℤ := fun j => 36 * β j
  let γ' : ZMod 4 → ℤ := fun j => 6 * γ j
  have ht : IsB2Octagon t α' β' γ' := scale_six_isB2Octagon h hinf
  have htinf : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → t i ^ n ≠ 1 := by
    intro i n hn
    change (s i ^ (6 : ℕ)) ^ n ≠ 1
    rw [← zpow_natCast, ← zpow_mul]
    exact hinf i ((6 : ℤ) * n) (by omega)
  -- Signed and unsigned half-steps for each of the eight generators.
  let ka : ZMod 4 → ℤ := fun j => 3 * α j
  let kg : ZMod 4 → ℤ := fun j => 3 * γ j
  let k0 : ℕ := (kg 3).natAbs
  let k1 : ℕ := (ka 0).natAbs
  let k2 : ℕ := (kg 0).natAbs
  let k3 : ℕ := (ka 1).natAbs
  let k4 : ℕ := (kg 1).natAbs
  let k5 : ℕ := (ka 2).natAbs
  let k6 : ℕ := (kg 2).natAbs
  let k7 : ℕ := (ka 3).natAbs
  have hka_ge3 : ∀ j : ZMod 4, 3 ≤ (ka j).natAbs := by
    intro j
    have ha : 1 ≤ (α j).natAbs := Int.natAbs_pos.mpr (h.alpha_ne_zero j)
    change 3 ≤ (3 * α j).natAbs
    rw [Int.natAbs_mul]
    have h3 : (3 : ℤ).natAbs = 3 := rfl
    rw [h3]; omega
  have hkg_ge3 : ∀ j : ZMod 4, 3 ≤ (kg j).natAbs := by
    intro j
    have hg : 1 ≤ (γ j).natAbs := Int.natAbs_pos.mpr (h.gamma_ne_zero j)
    change 3 ≤ (3 * γ j).natAbs
    rw [Int.natAbs_mul]
    have h3 : (3 : ℤ).natAbs = 3 := rfl
    rw [h3]; omega
  have hk0 : 3 ≤ k0 := hkg_ge3 3
  have hk1 : 3 ≤ k1 := hka_ge3 0
  have hk2 : 3 ≤ k2 := hkg_ge3 0
  have hk3 : 3 ≤ k3 := hka_ge3 1
  have hk4 : 3 ≤ k4 := hkg_ge3 1
  have hk5 : 3 ≤ k5 := hka_ge3 2
  have hk6 : 3 ≤ k6 := hkg_ge3 2
  have hk7 : 3 ≤ k7 := hka_ge3 3
  -- Commutativity relations on `t`.
  have c01 : Commute (t 0) (t 1) := by
    simpa [show (0 + 1 : ZMod 8) = 1 by decide] using ht.comm_adj 0
  have c12 : Commute (t 1) (t 2) := by
    simpa [show (1 + 1 : ZMod 8) = 2 by decide] using ht.comm_adj 1
  have c23 : Commute (t 2) (t 3) := by
    simpa [show (2 + 1 : ZMod 8) = 3 by decide] using ht.comm_adj 2
  have c34 : Commute (t 3) (t 4) := by
    simpa [show (3 + 1 : ZMod 8) = 4 by decide] using ht.comm_adj 3
  have c45 : Commute (t 4) (t 5) := by
    simpa [show (4 + 1 : ZMod 8) = 5 by decide] using ht.comm_adj 4
  have c56 : Commute (t 5) (t 6) := by
    simpa [show (5 + 1 : ZMod 8) = 6 by decide] using ht.comm_adj 5
  have c67 : Commute (t 6) (t 7) := by
    simpa [show (6 + 1 : ZMod 8) = 7 by decide] using ht.comm_adj 6
  have c70 : Commute (t 7) (t 0) := by
    simpa [show (7 + 1 : ZMod 8) = 0 by decide] using ht.comm_adj 7
  have c02 : Commute (t 0) (t 2) := by
    simpa [longIdx, show ((2 * (0 : ZMod 4).val : ℕ) : ZMod 8) = 0 by decide] using ht.comm_long 0
  have c24 : Commute (t 2) (t 4) := by
    simpa [longIdx, show ((2 * (1 : ZMod 4).val : ℕ) : ZMod 8) = 2 by decide,
      show (2 + 2 : ZMod 8) = 4 by decide] using ht.comm_long 1
  have c46 : Commute (t 4) (t 6) := by
    simpa [longIdx, show ((2 * (2 : ZMod 4).val : ℕ) : ZMod 8) = 4 by decide,
      show (4 + 2 : ZMod 8) = 6 by decide] using ht.comm_long 2
  have c60 : Commute (t 6) (t 0) := by
    simpa [longIdx, show ((2 * (3 : ZMod 4).val : ℕ) : ZMod 8) = 6 by decide,
      show (6 + 2 : ZMod 8) = 0 by decide] using ht.comm_long 3
  -- Conjugation relations unpacked for each `j : ZMod 4`.
  have hcs0 : t 3 * t 1 * (t 3)⁻¹ = t 1 * t 2 ^ (2 * kg 0) := by
    have h0 := ht.conj_short 0
    have hl : longIdx 0 = 0 := by decide
    rw [hl, zero_add, zero_add, zero_add] at h0
    simpa only [γ', kg, show 6 * γ 0 = 2 * (3 * γ 0) by ring] using h0
  have hcl0 : t 3 * t 0 * (t 3)⁻¹ = t 0 * t 1 ^ (2 * ka 0) * t 2 ^ β' 0 := by
    have h0 := ht.conj_long 0
    have hl : longIdx 0 = 0 := by decide
    rw [hl, zero_add, zero_add, zero_add] at h0
    simpa only [α', ka, show 6 * α 0 = 2 * (3 * α 0) by ring] using h0
  have hcs1 : t 5 * t 3 * (t 5)⁻¹ = t 3 * t 4 ^ (2 * kg 1) := by
    have h1 := ht.conj_short 1
    have hl : longIdx 1 = 2 := by decide
    rw [hl, show (2 + 3 : ZMod 8) = 5 by decide, show (2 + 1 : ZMod 8) = 3 by decide,
      show (2 + 2 : ZMod 8) = 4 by decide] at h1
    simpa only [γ', kg, show 6 * γ 1 = 2 * (3 * γ 1) by ring] using h1
  have hcl1 : t 5 * t 2 * (t 5)⁻¹ = t 2 * t 3 ^ (2 * ka 1) * t 4 ^ β' 1 := by
    have h1 := ht.conj_long 1
    have hl : longIdx 1 = 2 := by decide
    rw [hl, show (2 + 3 : ZMod 8) = 5 by decide, show (2 + 1 : ZMod 8) = 3 by decide,
      show (2 + 2 : ZMod 8) = 4 by decide] at h1
    simpa only [α', ka, show 6 * α 1 = 2 * (3 * α 1) by ring] using h1
  have hcs2 : t 7 * t 5 * (t 7)⁻¹ = t 5 * t 6 ^ (2 * kg 2) := by
    have h2 := ht.conj_short 2
    have hl : longIdx 2 = 4 := by decide
    rw [hl, show (4 + 3 : ZMod 8) = 7 by decide, show (4 + 1 : ZMod 8) = 5 by decide,
      show (4 + 2 : ZMod 8) = 6 by decide] at h2
    simpa only [γ', kg, show 6 * γ 2 = 2 * (3 * γ 2) by ring] using h2
  have hcl2 : t 7 * t 4 * (t 7)⁻¹ = t 4 * t 5 ^ (2 * ka 2) * t 6 ^ β' 2 := by
    have h2 := ht.conj_long 2
    have hl : longIdx 2 = 4 := by decide
    rw [hl, show (4 + 3 : ZMod 8) = 7 by decide, show (4 + 1 : ZMod 8) = 5 by decide,
      show (4 + 2 : ZMod 8) = 6 by decide] at h2
    simpa only [α', ka, show 6 * α 2 = 2 * (3 * α 2) by ring] using h2
  have hcs3 : t 1 * t 7 * (t 1)⁻¹ = t 7 * t 0 ^ (2 * kg 3) := by
    have h3 := ht.conj_short 3
    have hl : longIdx 3 = 6 := by decide
    rw [hl, show (6 + 3 : ZMod 8) = 1 by decide, show (6 + 1 : ZMod 8) = 7 by decide,
      show (6 + 2 : ZMod 8) = 0 by decide] at h3
    simpa only [γ', kg, show 6 * γ 3 = 2 * (3 * γ 3) by ring] using h3
  have hcl3 : t 1 * t 6 * (t 1)⁻¹ = t 6 * t 7 ^ (2 * ka 3) * t 0 ^ β' 3 := by
    have h3 := ht.conj_long 3
    have hl : longIdx 3 = 6 := by decide
    rw [hl, show (6 + 3 : ZMod 8) = 1 by decide, show (6 + 1 : ZMod 8) = 7 by decide,
      show (6 + 2 : ZMod 8) = 0 by decide] at h3
    simpa only [α', ka, show 6 * α 3 = 2 * (3 * α 3) by ring] using h3
  -- Eight boxes in the 4-fold symmetric cycle `B₂ → B₁ → B₄ → B₃ → B₆ → B₅ → B₀ → B₇ → B₂`.
  let B2 := mkOctBox I0 I2 (dyadicLadder3 k2) I0 I1 I0 I1 I0
  let B1 := mkOctBox I0 (dyadicLadder3 k1) I0 I1 I1 I0 I1 I0
  let B4 := mkOctBox I1 I0 I0 I2 (dyadicLadder3 k4) I0 I1 I0
  let B3 := mkOctBox I1 I0 I0 (dyadicLadder3 k3) I0 I1 I1 I0
  let B6 := mkOctBox I1 I0 I1 I0 I0 I2 (dyadicLadder3 k6) I0
  let B5 := mkOctBox I1 I0 I1 I0 I0 (dyadicLadder3 k5) I0 I1
  let B0 := mkOctBox (dyadicLadder3 k0) I0 I1 I0 I1 I0 I0 I2
  let B7 := mkOctBox I0 I1 I1 I0 I1 I0 I0 (dyadicLadder3 k7)
  let I : Finset OctCoord := B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5 ∪ B0 ∪ B7
  have hI_nonempty : I.Nonempty := by
    refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ?_⟩
    have h0B2 : (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : OctCoord) ∈ B2 := by
      rw [mem_mkOctBox]
      exact ⟨zero_mem_I0, zero_mem_I2, I1_subset_dyadicLadder3 hk2 zero_mem_I1,
        zero_mem_I0, zero_mem_I1, zero_mem_I0, zero_mem_I1, zero_mem_I0⟩
    simp only [I, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0B2))))))
  -- Every point of `I` has midpoint partners in `I`.
  have hcov : ∀ p ∈ I, ∃ pp ∈ I, ∃ pm ∈ I,
      evalOct t pp ≠ evalOct t p ∧
      evalOct t p * (evalOct t pp)⁻¹ * evalOct t p = evalOct t pm := by
    intro p hp
    have mem_B2 : ∀ q ∈ B2, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))))
    have mem_B1 : ∀ q ∈ B1, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))))
    have mem_B4 : ∀ q ∈ B4, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq)))))
    have mem_B3 : ∀ q ∈ B3, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))
    have mem_B6 : ∀ q ∈ B6, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    have mem_B5 : ∀ q ∈ B5, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hq))
    have mem_B0 : ∀ q ∈ B0, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inl (Or.inr hq)
    have mem_B7 : ∀ q ∈ B7, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]
      exact Or.inr hq
    simp only [I, Finset.mem_union] at hp
    rcases hp with (((((((hB2 | hB1) | hB4) | hB3) | hB6) | hB5) | hB0) | hB7)
    · -- Box B2 → linear step in `v2` or Heisenberg bend `v2 → 0` into B1.
      rcases mem_mkOctBox.mp hB2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h0 h3 h5 h7
      by_cases hbd : p.v2 = (k2 : ℤ) ∨ p.v2 = -(k2 : ℤ)
      · have hbd' : p.v2 = ((-kg 0).natAbs : ℤ) ∨ p.v2 = -((-kg 0).natAbs : ℤ) := by
          simpa [k2] using hbd
        rcases exists_sign_cancel (-kg 0) p.v2 hbd' with ⟨ε, hε, hzero⟩
        have hcomm : t 1 * t 3 * (t 1)⁻¹ * (t 3)⁻¹ = t 2 ^ (2 * (-kg 0)) := by
          have := commutator_swap (comm_of_conj_mul_zpow c12 hcs0)
          simpa [mul_neg] using this
        have hbend := midpoint_sandwich (t 0 ^ (0 : ℤ))
          (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) _ _ _
          (heisenberg_bending c12 c23.symm hcomm
            (htinf 2 (2 * (-kg 0)) (by have := h.gamma_ne_zero 0; simp only [kg]; omega))
            p.v1 0 p.v2 ε hε).1
          (heisenberg_bending c12 c23.symm hcomm
            (htinf 2 (2 * (-kg 0)) (by have := h.gamma_ne_zero 0; simp only [kg]; omega))
            p.v1 0 p.v2 ε hε).2
        let pp : OctCoord := ⟨0, p.v1 + 1, 0, ε, p.v4, 0, p.v6, 0⟩
        let pm : OctCoord := ⟨0, p.v1 - 1, 0, -ε, p.v4, 0, p.v6, 0⟩
        have hp_eq : evalOct t p =
            t 0 ^ (0 : ℤ) * (t 1 ^ p.v1 * t 3 ^ (0 : ℤ) * t 2 ^ p.v2) *
              (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          have : p = ⟨0, p.v1, p.v2, 0, p.v4, 0, p.v6, 0⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_2 c01 c02 c12 c23]
        have hpp_eq : evalOct t pp =
            t 0 ^ (0 : ℤ) * (t 1 ^ (p.v1 + 1) * t 3 ^ ((0 : ℤ) + ε) * t 2 ^ (p.v2 - ε * (-kg 0))) *
              (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pp, zero_add, hzero, evalOct_sandwich_2 c01 c02 c12 c23]
        have hpm_eq : evalOct t pm =
            t 0 ^ (0 : ℤ) * (t 1 ^ (p.v1 - 1) * t 3 ^ ((0 : ℤ) - ε) * t 2 ^ (p.v2 - ε * (-kg 0))) *
              (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pm, zero_sub, hzero, evalOct_sandwich_2 c01 c02 c12 c23]
        refine ⟨pp, mem_B1 _ (mem_mkOctBox.mpr ?_), pm, mem_B1 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, (I2_add_pm_one_mem_dyadicLadder3 hk1 h1 (Or.inl rfl)).1, zero_mem_I0,
            (pm_one_mem_I1 hε).1, h4, zero_mem_I0, h6, zero_mem_I0⟩
        · exact ⟨zero_mem_I0, (I2_add_pm_one_mem_dyadicLadder3 hk1 h1 (Or.inl rfl)).2, zero_mem_I0,
            (pm_one_mem_I1 hε).2, h4, zero_mem_I0, h6, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk2 h2 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v2 t p d (htinf 2 d hd)
        refine ⟨{ p with v2 := p.v2 + d }, mem_B2 _ (mem_mkOctBox.mpr ?_),
          { p with v2 := p.v2 - d }, mem_B2 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using h0, h1, hadd, by simpa [mem_I0] using h3, h4,
            by simpa [mem_I0] using h5, h6, by simpa [mem_I0] using h7⟩
        · exact ⟨by simpa [mem_I0] using h0, h1, hsub, by simpa [mem_I0] using h3, h4,
            by simpa [mem_I0] using h5, h6, by simpa [mem_I0] using h7⟩
    · -- Box B1 → linear step in `v1` or step-3 bend `v1 → 0` into B4.
      rcases mem_mkOctBox.mp hB1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h0 h2 h5 h7
      by_cases hbd : p.v1 = (k1 : ℤ) ∨ p.v1 = -(k1 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 0) p.v1 hbd with ⟨ε, hε, hv1eq⟩
        have hzd0 : 2 * β' 0 = (2 * ka 0) * (2 * kg 0) := by
          have := ht.zero_drift 0
          simp only [α', γ', ka, kg] at this ⊢; linarith
        have hbend := midpoint_sandwich (1 : H)
          (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) _ _ _
          (step3_bending c01 c02 c12 c23.symm hcs0 hcl0 hzd0
            (htinf 1 (2 * ka 0) (by have := h.alpha_ne_zero 0; simp only [ka]; omega))
            0 0 p.v3 ε hε).1
          (step3_bending c01 c02 c12 c23.symm hcs0 hcl0 hzd0
            (htinf 1 (2 * ka 0) (by have := h.alpha_ne_zero 0; simp only [ka]; omega))
            0 0 p.v3 ε hε).2
        let pp : OctCoord := ⟨1, 0, 0, p.v3 + ε, p.v4, 0, p.v6, 0⟩
        let pm : OctCoord := ⟨-1, 0, 0, p.v3 - ε, p.v4, 0, p.v6, 0⟩
        have hp_eq : evalOct t p =
            1 * (t 0 ^ (0 : ℤ) * t 1 ^ (-ε * ka 0) * t 2 ^ (0 : ℤ) * t 3 ^ p.v3) *
              (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          have : p = ⟨0, -ε * ka 0, 0, p.v3, p.v4, 0, p.v6, 0⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_1 c01 c02 c12]
        have hpp_eq : evalOct t pp =
            1 * (t 0 ^ ((0 : ℤ) + 1) * t 2 ^ (0 : ℤ) * t 3 ^ (p.v3 + ε)) *
              (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pp, zero_add, evalOct_sandwich_1 c01 c02 c12, zpow_zero, mul_one]
        have hpm_eq : evalOct t pm =
            1 * (t 0 ^ ((0 : ℤ) - 1) * t 2 ^ (0 : ℤ) * t 3 ^ (p.v3 - ε)) *
              (t 6 ^ p.v6 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pm, zero_sub, evalOct_sandwich_1 c01 c02 c12, zpow_zero, mul_one]
        refine ⟨pp, mem_B4 _ (mem_mkOctBox.mpr ?_), pm, mem_B4 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨one_mem_I1, zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h3 hε).1,
            I1_subset_dyadicLadder3 hk4 h4, zero_mem_I0, h6, zero_mem_I0⟩
        · exact ⟨neg_one_mem_I1, zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h3 hε).2,
            I1_subset_dyadicLadder3 hk4 h4, zero_mem_I0, h6, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk1 h1 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v1 t p d (htinf 1 d hd)
        refine ⟨{ p with v1 := p.v1 + d }, mem_B1 _ (mem_mkOctBox.mpr ?_),
          { p with v1 := p.v1 - d }, mem_B1 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using h0, hadd, by simpa [mem_I0] using h2, h3, h4,
            by simpa [mem_I0] using h5, h6, by simpa [mem_I0] using h7⟩
        · exact ⟨by simpa [mem_I0] using h0, hsub, by simpa [mem_I0] using h2, h3, h4,
            by simpa [mem_I0] using h5, h6, by simpa [mem_I0] using h7⟩
    · -- Box B4 → linear step in `v4` or Heisenberg bend `v4 → 0` into B3.
      rcases mem_mkOctBox.mp hB4 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h1 h2 h5 h7
      by_cases hbd : p.v4 = (k4 : ℤ) ∨ p.v4 = -(k4 : ℤ)
      · have hbd' : p.v4 = ((-kg 1).natAbs : ℤ) ∨ p.v4 = -((-kg 1).natAbs : ℤ) := by
          simpa [k4] using hbd
        rcases exists_sign_cancel (-kg 1) p.v4 hbd' with ⟨ε, hε, hzero⟩
        have hcomm : t 3 * t 5 * (t 3)⁻¹ * (t 5)⁻¹ = t 4 ^ (2 * (-kg 1)) := by
          have := commutator_swap (comm_of_conj_mul_zpow c34 hcs1)
          simpa [mul_neg] using this
        have hbend := midpoint_sandwich (t 2 ^ (0 : ℤ) * t 1 ^ (0 : ℤ) * t 0 ^ p.v0)
          (t 6 ^ p.v6) _ _ _
          (heisenberg_bending c34 c45.symm hcomm
            (htinf 4 (2 * (-kg 1)) (by have := h.gamma_ne_zero 1; simp only [kg]; omega))
            p.v3 0 p.v4 ε hε).1
          (heisenberg_bending c34 c45.symm hcomm
            (htinf 4 (2 * (-kg 1)) (by have := h.gamma_ne_zero 1; simp only [kg]; omega))
            p.v3 0 p.v4 ε hε).2
        let pp : OctCoord := ⟨p.v0, 0, 0, p.v3 + 1, 0, ε, p.v6, 0⟩
        let pm : OctCoord := ⟨p.v0, 0, 0, p.v3 - 1, 0, -ε, p.v6, 0⟩
        have hp_eq : evalOct t p =
            (t 2 ^ (0 : ℤ) * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 3 ^ p.v3 * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) * t 6 ^ p.v6 := by
          have : p = ⟨p.v0, 0, 0, p.v3, p.v4, 0, p.v6, 0⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_4 c45 c46 c56]
        have hpp_eq : evalOct t pp =
            (t 2 ^ (0 : ℤ) * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 3 ^ (p.v3 + 1) * t 5 ^ ((0 : ℤ) + ε) * t 4 ^ (p.v4 - ε * (-kg 1))) *
              t 6 ^ p.v6 := by
          simp only [pp, zero_add, hzero, evalOct_sandwich_4 c45 c46 c56]
        have hpm_eq : evalOct t pm =
            (t 2 ^ (0 : ℤ) * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 3 ^ (p.v3 - 1) * t 5 ^ ((0 : ℤ) - ε) * t 4 ^ (p.v4 - ε * (-kg 1))) *
              t 6 ^ p.v6 := by
          simp only [pm, zero_sub, hzero, evalOct_sandwich_4 c45 c46 c56]
        refine ⟨pp, mem_B3 _ (mem_mkOctBox.mpr ?_), pm, mem_B3 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨h0, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk3 h3 (Or.inl rfl)).1,
            zero_mem_I0, (pm_one_mem_I1 hε).1, h6, zero_mem_I0⟩
        · exact ⟨h0, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk3 h3 (Or.inl rfl)).2,
            zero_mem_I0, (pm_one_mem_I1 hε).2, h6, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk4 h4 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v4 t p d (htinf 4 d hd)
        refine ⟨{ p with v4 := p.v4 + d }, mem_B4 _ (mem_mkOctBox.mpr ?_),
          { p with v4 := p.v4 - d }, mem_B4 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, by simpa [mem_I0] using h2, h3, hadd,
            by simpa [mem_I0] using h5, h6, by simpa [mem_I0] using h7⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, by simpa [mem_I0] using h2, h3, hsub,
            by simpa [mem_I0] using h5, h6, by simpa [mem_I0] using h7⟩
    · -- Box B3 → linear step in `v3` or step-3 bend `v3 → 0` into B6 (crossing to `{v3 = 0}`).
      rcases mem_mkOctBox.mp hB3 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h1 h2 h4 h7
      by_cases hbd : p.v3 = (k3 : ℤ) ∨ p.v3 = -(k3 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 1) p.v3 hbd with ⟨ε, hε, hv3eq⟩
        have hzd1 : 2 * β' 1 = (2 * ka 1) * (2 * kg 1) := by
          have := ht.zero_drift 1
          simp only [α', γ', ka, kg] at this ⊢; linarith
        have hbend := midpoint_sandwich (t 1 ^ (0 : ℤ) * t 0 ^ p.v0) (t 6 ^ p.v6) _ _ _
          (step3_bending c23 c24 c34 c45.symm hcs1 hcl1 hzd1
            (htinf 3 (2 * ka 1) (by have := h.alpha_ne_zero 1; simp only [ka]; omega))
            0 0 p.v5 ε hε).1
          (step3_bending c23 c24 c34 c45.symm hcs1 hcl1 hzd1
            (htinf 3 (2 * ka 1) (by have := h.alpha_ne_zero 1; simp only [ka]; omega))
            0 0 p.v5 ε hε).2
        let pp : OctCoord := ⟨p.v0, 0, 1, 0, 0, p.v5 + ε, p.v6, 0⟩
        let pm : OctCoord := ⟨p.v0, 0, -1, 0, 0, p.v5 - ε, p.v6, 0⟩
        have hp_eq : evalOct t p =
            (t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 2 ^ (0 : ℤ) * t 3 ^ (-ε * ka 1) * t 4 ^ (0 : ℤ) * t 5 ^ p.v5) * t 6 ^ p.v6 := by
          have : p = ⟨p.v0, 0, 0, -ε * ka 1, 0, p.v5, p.v6, 0⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_3 c02 c12 c45 c46 c56]
        have hpp_eq : evalOct t pp =
            (t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 2 ^ ((0 : ℤ) + 1) * t 4 ^ (0 : ℤ) * t 5 ^ (p.v5 + ε)) * t 6 ^ p.v6 := by
          simp only [pp, zero_add, evalOct_sandwich_3 c02 c12 c45 c46 c56, zpow_zero, mul_one]
        have hpm_eq : evalOct t pm =
            (t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 2 ^ ((0 : ℤ) - 1) * t 4 ^ (0 : ℤ) * t 5 ^ (p.v5 - ε)) * t 6 ^ p.v6 := by
          simp only [pm, zero_sub, evalOct_sandwich_3 c02 c12 c45 c46 c56, zpow_zero, mul_one]
        refine ⟨pp, mem_B6 _ (mem_mkOctBox.mpr ?_), pm, mem_B6 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨h0, zero_mem_I0, one_mem_I1, zero_mem_I0, zero_mem_I0,
            (I1_add_pm_one_mem_I2 h5 hε).1, I1_subset_dyadicLadder3 hk6 h6, zero_mem_I0⟩
        · exact ⟨h0, zero_mem_I0, neg_one_mem_I1, zero_mem_I0, zero_mem_I0,
            (I1_add_pm_one_mem_I2 h5 hε).2, I1_subset_dyadicLadder3 hk6 h6, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk3 h3 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v3 t p d (htinf 3 d hd)
        refine ⟨{ p with v3 := p.v3 + d }, mem_B3 _ (mem_mkOctBox.mpr ?_),
          { p with v3 := p.v3 - d }, mem_B3 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, by simpa [mem_I0] using h2, hadd,
            by simpa [mem_I0] using h4, h5, h6, by simpa [mem_I0] using h7⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, by simpa [mem_I0] using h2, hsub,
            by simpa [mem_I0] using h4, h5, h6, by simpa [mem_I0] using h7⟩
    · -- Box B6 → linear step in `v6` or Heisenberg bend `v6 → 0` into B5.
      rcases mem_mkOctBox.mp hB6 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h1 h3 h4 h7
      by_cases hbd : p.v6 = (k6 : ℤ) ∨ p.v6 = -(k6 : ℤ)
      · rcases exists_sign_cancel (kg 2) p.v6 hbd with ⟨ε, hε, hzero⟩
        have hcomm : t 7 * t 5 * (t 7)⁻¹ * (t 5)⁻¹ = t 6 ^ (2 * kg 2) :=
          comm_of_conj_mul_zpow c56 hcs2
        have hbend := midpoint_sandwich (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0)
          (t 4 ^ (0 : ℤ)) _ _ _
          (heisenberg_bending c67.symm c56 hcomm
            (htinf 6 (2 * kg 2) (by have := h.gamma_ne_zero 2; simp only [kg]; omega))
            0 p.v5 p.v6 ε hε).1
          (heisenberg_bending c67.symm c56 hcomm
            (htinf 6 (2 * kg 2) (by have := h.gamma_ne_zero 2; simp only [kg]; omega))
            0 p.v5 p.v6 ε hε).2
        let pp : OctCoord := ⟨p.v0, 0, p.v2, 0, 0, p.v5 + ε, 0, 1⟩
        let pm : OctCoord := ⟨p.v0, 0, p.v2, 0, 0, p.v5 - ε, 0, -1⟩
        have hp_eq : evalOct t p =
            (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 7 ^ (0 : ℤ) * t 5 ^ p.v5 * t 6 ^ p.v6) * t 4 ^ (0 : ℤ) := by
          have : p = ⟨p.v0, 0, p.v2, 0, 0, p.v5, p.v6, 0⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_6 c56]
        have hpp_eq : evalOct t pp =
            (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 7 ^ ((0 : ℤ) + 1) * t 5 ^ (p.v5 + ε) * t 6 ^ (p.v6 - ε * kg 2)) *
              t 4 ^ (0 : ℤ) := by
          simp only [pp, zero_add, hzero, evalOct_sandwich_6 c56]
        have hpm_eq : evalOct t pm =
            (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 7 ^ ((0 : ℤ) - 1) * t 5 ^ (p.v5 - ε) * t 6 ^ (p.v6 - ε * kg 2)) *
              t 4 ^ (0 : ℤ) := by
          simp only [pm, zero_sub, hzero, evalOct_sandwich_6 c56]
        refine ⟨pp, mem_B5 _ (mem_mkOctBox.mpr ?_), pm, mem_B5 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨h0, zero_mem_I0, h2, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk5 h5 hε).1, zero_mem_I0, one_mem_I1⟩
        · exact ⟨h0, zero_mem_I0, h2, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk5 h5 hε).2, zero_mem_I0, neg_one_mem_I1⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk6 h6 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v6 t p d (htinf 6 d hd)
        refine ⟨{ p with v6 := p.v6 + d }, mem_B6 _ (mem_mkOctBox.mpr ?_),
          { p with v6 := p.v6 - d }, mem_B6 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, h2, by simpa [mem_I0] using h3,
            by simpa [mem_I0] using h4, h5, hadd, by simpa [mem_I0] using h7⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, h2, by simpa [mem_I0] using h3,
            by simpa [mem_I0] using h4, h5, hsub, by simpa [mem_I0] using h7⟩
    · -- Box B5 → linear step in `v5` or reversed step-3 bend `v5 → 0` into B0.
      rcases mem_mkOctBox.mp hB5 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h1 h3 h4 h6
      by_cases hbd : p.v5 = (k5 : ℤ) ∨ p.v5 = -(k5 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 2) p.v5 hbd with ⟨ε, hε, hv5eq⟩
        have hzd2 : 2 * β' 2 = (2 * ka 2) * (2 * kg 2) := by
          have := ht.zero_drift 2
          simp only [α', γ', ka, kg] at this ⊢; linarith
        have hbend := midpoint_sandwich (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) (1 : H) _ _ _
          (step3_bending_rev c45 c46 c56 c67.symm hcs2 hcl2 hzd2
            (htinf 5 (2 * ka 2) (by have := h.alpha_ne_zero 2; simp only [ka]; omega))
            0 0 p.v7 ε hε).1
          (step3_bending_rev c45 c46 c56 c67.symm hcs2 hcl2 hzd2
            (htinf 5 (2 * ka 2) (by have := h.alpha_ne_zero 2; simp only [ka]; omega))
            0 0 p.v7 ε hε).2
        let pp : OctCoord := ⟨p.v0, 0, p.v2, 0, -1, 0, 0, p.v7 + ε⟩
        let pm : OctCoord := ⟨p.v0, 0, p.v2, 0, 1, 0, 0, p.v7 - ε⟩
        have hp_eq : evalOct t p =
            (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 7 ^ p.v7 * t 6 ^ (0 : ℤ) * t 5 ^ (-ε * ka 2) * t 4 ^ (0 : ℤ)) * 1 := by
          have : p = ⟨p.v0, 0, p.v2, 0, 0, -ε * ka 2, 0, p.v7⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_5]
        have hpp_eq : evalOct t pp =
            (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 7 ^ (p.v7 + ε) * t 6 ^ (0 : ℤ) * t 4 ^ ((0 : ℤ) - 1)) * 1 := by
          simp only [pp, zero_sub, evalOct_sandwich_5, zpow_zero, mul_one]
        have hpm_eq : evalOct t pm =
            (t 2 ^ p.v2 * t 1 ^ (0 : ℤ) * t 0 ^ p.v0) *
              (t 7 ^ (p.v7 - ε) * t 6 ^ (0 : ℤ) * t 4 ^ ((0 : ℤ) + 1)) * 1 := by
          simp only [pm, zero_add, evalOct_sandwich_5, zpow_zero, mul_one]
        refine ⟨pp, mem_B0 _ (mem_mkOctBox.mpr ?_), pm, mem_B0 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨I1_subset_dyadicLadder3 hk0 h0, zero_mem_I0, h2, zero_mem_I0, neg_one_mem_I1,
            zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h7 hε).1⟩
        · exact ⟨I1_subset_dyadicLadder3 hk0 h0, zero_mem_I0, h2, zero_mem_I0, one_mem_I1,
            zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h7 hε).2⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk5 h5 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v5 t p d (htinf 5 d hd)
        refine ⟨{ p with v5 := p.v5 + d }, mem_B5 _ (mem_mkOctBox.mpr ?_),
          { p with v5 := p.v5 - d }, mem_B5 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, h2, by simpa [mem_I0] using h3,
            by simpa [mem_I0] using h4, hadd, by simpa [mem_I0] using h6, h7⟩
        · exact ⟨h0, by simpa [mem_I0] using h1, h2, by simpa [mem_I0] using h3,
            by simpa [mem_I0] using h4, hsub, by simpa [mem_I0] using h6, h7⟩
    · -- Box B0 → linear step in `v0` or Heisenberg bend `v0 → 0` into B7.
      rcases mem_mkOctBox.mp hB0 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h1 h3 h5 h6
      by_cases hbd : p.v0 = (k0 : ℤ) ∨ p.v0 = -(k0 : ℤ)
      · rcases exists_sign_cancel (kg 3) p.v0 hbd with ⟨ε, hε, hzero⟩
        have hcomm : t 1 * t 7 * (t 1)⁻¹ * (t 7)⁻¹ = t 0 ^ (2 * kg 3) :=
          comm_of_conj_mul_zpow c70 hcs3
        have hbend := midpoint_sandwich (t 2 ^ p.v2)
          (t 6 ^ (0 : ℤ) * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) _ _ _
          (heisenberg_bending c01.symm c70 hcomm
            (htinf 0 (2 * kg 3) (by have := h.gamma_ne_zero 3; simp only [kg]; omega))
            0 p.v7 p.v0 ε hε).1
          (heisenberg_bending c01.symm c70 hcomm
            (htinf 0 (2 * kg 3) (by have := h.gamma_ne_zero 3; simp only [kg]; omega))
            0 p.v7 p.v0 ε hε).2
        let pp : OctCoord := ⟨0, 1, p.v2, 0, p.v4, 0, 0, p.v7 + ε⟩
        let pm : OctCoord := ⟨0, -1, p.v2, 0, p.v4, 0, 0, p.v7 - ε⟩
        have hp_eq : evalOct t p =
            t 2 ^ p.v2 * (t 1 ^ (0 : ℤ) * t 7 ^ p.v7 * t 0 ^ p.v0) *
              (t 6 ^ (0 : ℤ) * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          have : p = ⟨p.v0, 0, p.v2, 0, p.v4, 0, 0, p.v7⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_0 c70]
        have hpp_eq : evalOct t pp =
            t 2 ^ p.v2 * (t 1 ^ ((0 : ℤ) + 1) * t 7 ^ (p.v7 + ε) * t 0 ^ (p.v0 - ε * kg 3)) *
              (t 6 ^ (0 : ℤ) * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pp, zero_add, hzero, evalOct_sandwich_0 c70]
        have hpm_eq : evalOct t pm =
            t 2 ^ p.v2 * (t 1 ^ ((0 : ℤ) - 1) * t 7 ^ (p.v7 - ε) * t 0 ^ (p.v0 - ε * kg 3)) *
              (t 6 ^ (0 : ℤ) * t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pm, zero_sub, hzero, evalOct_sandwich_0 c70]
        refine ⟨pp, mem_B7 _ (mem_mkOctBox.mpr ?_), pm, mem_B7 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, one_mem_I1, h2, zero_mem_I0, h4, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk7 h7 hε).1⟩
        · exact ⟨zero_mem_I0, neg_one_mem_I1, h2, zero_mem_I0, h4, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk7 h7 hε).2⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk0 h0 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v0 t p d (htinf 0 d hd)
        refine ⟨{ p with v0 := p.v0 + d }, mem_B0 _ (mem_mkOctBox.mpr ?_),
          { p with v0 := p.v0 - d }, mem_B0 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨hadd, by simpa [mem_I0] using h1, h2, by simpa [mem_I0] using h3, h4,
            by simpa [mem_I0] using h5, by simpa [mem_I0] using h6, h7⟩
        · exact ⟨hsub, by simpa [mem_I0] using h1, h2, by simpa [mem_I0] using h3, h4,
            by simpa [mem_I0] using h5, by simpa [mem_I0] using h6, h7⟩
    · -- Box B7 → linear step in `v7` or reversed step-3 bend `v7 → 0` into B2.
      rcases mem_mkOctBox.mp hB7 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      rw [mem_I0] at h0 h3 h5 h6
      by_cases hbd : p.v7 = (k7 : ℤ) ∨ p.v7 = -(k7 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 3) p.v7 hbd with ⟨ε, hε, hv7eq⟩
        have hzd3 : 2 * β' 3 = (2 * ka 3) * (2 * kg 3) := by
          have := ht.zero_drift 3
          simp only [α', γ', ka, kg] at this ⊢; linarith
        have hbend := midpoint_sandwich (t 2 ^ p.v2) (t 5 ^ (0 : ℤ) * t 4 ^ p.v4) _ _ _
          (step3_bending_rev c67 c60 c70 c01.symm hcs3 hcl3 hzd3
            (htinf 7 (2 * ka 3) (by have := h.alpha_ne_zero 3; simp only [ka]; omega))
            0 0 p.v1 ε hε).1
          (step3_bending_rev c67 c60 c70 c01.symm hcs3 hcl3 hzd3
            (htinf 7 (2 * ka 3) (by have := h.alpha_ne_zero 3; simp only [ka]; omega))
            0 0 p.v1 ε hε).2
        let pp : OctCoord := ⟨0, p.v1 + ε, p.v2, 0, p.v4, 0, -1, 0⟩
        let pm : OctCoord := ⟨0, p.v1 - ε, p.v2, 0, p.v4, 0, 1, 0⟩
        have hp_eq : evalOct t p =
            t 2 ^ p.v2 *
              (t 1 ^ p.v1 * t 0 ^ (0 : ℤ) * t 7 ^ (-ε * ka 3) * t 6 ^ (0 : ℤ)) *
              (t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          have : p = ⟨0, p.v1, p.v2, 0, p.v4, 0, 0, -ε * ka 3⟩ := by cases p; simp_all
          rw [this, evalOct_sandwich_7]
        have hpp_eq : evalOct t pp =
            t 2 ^ p.v2 *
              (t 1 ^ (p.v1 + ε) * t 0 ^ (0 : ℤ) * t 6 ^ ((0 : ℤ) - 1)) *
              (t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pp, zero_sub, evalOct_sandwich_7, zpow_zero, mul_one]
        have hpm_eq : evalOct t pm =
            t 2 ^ p.v2 *
              (t 1 ^ (p.v1 - ε) * t 0 ^ (0 : ℤ) * t 6 ^ ((0 : ℤ) + 1)) *
              (t 5 ^ (0 : ℤ) * t 4 ^ p.v4) := by
          simp only [pm, zero_add, evalOct_sandwich_7, zpow_zero, mul_one]
        refine ⟨pp, mem_B2 _ (mem_mkOctBox.mpr ?_), pm, mem_B2 _ (mem_mkOctBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 h1 hε).1, I1_subset_dyadicLadder3 hk2 h2,
            zero_mem_I0, h4, zero_mem_I0, neg_one_mem_I1, zero_mem_I0⟩
        · exact ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 h1 hε).2, I1_subset_dyadicLadder3 hk2 h2,
            zero_mem_I0, h4, zero_mem_I0, one_mem_I1, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk7 h7 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalOct_step_v7 t p d (htinf 7 d hd)
        refine ⟨{ p with v7 := p.v7 + d }, mem_B7 _ (mem_mkOctBox.mpr ?_),
          { p with v7 := p.v7 - d }, mem_B7 _ (mem_mkOctBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using h0, h1, h2, by simpa [mem_I0] using h3, h4,
            by simpa [mem_I0] using h5, by simpa [mem_I0] using h6, hadd⟩
        · exact ⟨by simpa [mem_I0] using h0, h1, h2, by simpa [mem_I0] using h3, h4,
            by simpa [mem_I0] using h5, by simpa [mem_I0] using h6, hsub⟩
  obtain ⟨hravel, hcard_img⟩ := isRavel_image_of_midpoints I hI_nonempty (evalOct t) hcov
  -- Cardinality bound: `|I| ≤ 288 * (4 * Nat.log 2 M + 13) = 1152 * Nat.log 2 M + 3744`.
  set M := Finset.univ.sup fun j : ZMod 4 => max (α j).natAbs (γ j).natAbs
  have hMpos : 1 ≤ M := by
    have h0 : 1 ≤ (α 0).natAbs := Int.natAbs_pos.mpr (h.alpha_ne_zero 0)
    exact h0.trans ((le_max_left _ _).trans
      (Finset.le_sup (f := fun j : ZMod 4 => max (α j).natAbs (γ j).natAbs) (Finset.mem_univ 0)))
  have hlog_bound : ∀ k : ℕ, 3 ≤ k → k ≤ 3 * M → (dyadicLadder3 k).card ≤ 4 * Nat.log 2 M + 13 := by
    intro k hk hkle
    have hlog4 : Nat.log 2 k ≤ Nat.log 2 M + 2 := by
      calc
        Nat.log 2 k ≤ Nat.log 2 (4 * M) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 (2 * (2 * M)) := by ring_nf
        _ = Nat.log 2 (2 * M) + 1 := by
            rw [mul_comm 2 (2 * M), Nat.log_mul_base (by norm_num) (by omega)]
        _ = Nat.log 2 M + 1 + 1 := by
            rw [mul_comm 2 M, Nat.log_mul_base (by norm_num) (by omega)]
        _ = Nat.log 2 M + 2 := by ring
    have hbase := dyadicLadder3_card_le hk
    omega
  have hka_le : ∀ j : ZMod 4, (ka j).natAbs ≤ 3 * M := by
    intro j
    have hm : (α j).natAbs ≤ M := (le_max_left _ _).trans
      (Finset.le_sup (f := fun i : ZMod 4 => max (α i).natAbs (γ i).natAbs) (Finset.mem_univ j))
    change (3 * α j).natAbs ≤ 3 * M
    rw [Int.natAbs_mul]; have h3 : (3 : ℤ).natAbs = 3 := rfl; rw [h3]; omega
  have hkg_le : ∀ j : ZMod 4, (kg j).natAbs ≤ 3 * M := by
    intro j
    have hm : (γ j).natAbs ≤ M := (le_max_right _ _).trans
      (Finset.le_sup (f := fun i : ZMod 4 => max (α i).natAbs (γ i).natAbs) (Finset.mem_univ j))
    change (3 * γ j).natAbs ≤ 3 * M
    rw [Int.natAbs_mul]; have h3 : (3 : ℤ).natAbs = 3 := rfl; rw [h3]; omega
  have hD0 := hlog_bound k0 hk0 (hkg_le 3)
  have hD1 := hlog_bound k1 hk1 (hka_le 0)
  have hD2 := hlog_bound k2 hk2 (hkg_le 0)
  have hD3 := hlog_bound k3 hk3 (hka_le 1)
  have hD4 := hlog_bound k4 hk4 (hkg_le 1)
  have hD5 := hlog_bound k5 hk5 (hka_le 2)
  have hD6 := hlog_bound k6 hk6 (hkg_le 2)
  have hD7 := hlog_bound k7 hk7 (hka_le 3)
  have hB2_card : B2.card ≤ 45 * (4 * Nat.log 2 M + 13) := by
    have h1 : B2.card ≤ I0.card * I2.card * (dyadicLadder3 k2).card * I0.card *
        I1.card * I0.card * I1.card * I0.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1; omega
  have hB1_card : B1.card ≤ 27 * (4 * Nat.log 2 M + 13) := by
    have h1 : B1.card ≤ I0.card * (dyadicLadder3 k1).card * I0.card * I1.card *
        I1.card * I0.card * I1.card * I0.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1] at h1; omega
  have hB4_card : B4.card ≤ 45 * (4 * Nat.log 2 M + 13) := by
    have h1 : B4.card ≤ I1.card * I0.card * I0.card * I2.card *
        (dyadicLadder3 k4).card * I0.card * I1.card * I0.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1; omega
  have hB3_card : B3.card ≤ 27 * (4 * Nat.log 2 M + 13) := by
    have h1 : B3.card ≤ I1.card * I0.card * I0.card * (dyadicLadder3 k3).card *
        I0.card * I1.card * I1.card * I0.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1] at h1; omega
  have hB6_card : B6.card ≤ 45 * (4 * Nat.log 2 M + 13) := by
    have h1 : B6.card ≤ I1.card * I0.card * I1.card * I0.card *
        I0.card * I2.card * (dyadicLadder3 k6).card * I0.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1; omega
  have hB5_card : B5.card ≤ 27 * (4 * Nat.log 2 M + 13) := by
    have h1 : B5.card ≤ I1.card * I0.card * I1.card * I0.card *
        I0.card * (dyadicLadder3 k5).card * I0.card * I1.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1] at h1; omega
  have hB0_card : B0.card ≤ 45 * (4 * Nat.log 2 M + 13) := by
    have h1 : B0.card ≤ (dyadicLadder3 k0).card * I0.card * I1.card * I0.card *
        I1.card * I0.card * I0.card * I2.card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1; omega
  have hB7_card : B7.card ≤ 27 * (4 * Nat.log 2 M + 13) := by
    have h1 : B7.card ≤ I0.card * I1.card * I1.card * I0.card *
        I1.card * I0.card * I0.card * (dyadicLadder3 k7).card := card_mkOctBox_le _ _ _ _ _ _ _ _
    rw [card_I0, card_I1] at h1; omega
  have hI_card : I.card ≤ 1152 * Nat.log 2 M + 3744 := by
    have u1 := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5 ∪ B0) B7
    have u2 := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5) B0
    have u3 := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6) B5
    have u4 := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3) B6
    have u5 := Finset.card_union_le (B2 ∪ B1 ∪ B4) B3
    have u6 := Finset.card_union_le (B2 ∪ B1) B4
    have u7 := Finset.card_union_le B2 B1
    change (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5 ∪ B0 ∪ B7).card ≤ 1152 * Nat.log 2 M + 3744
    omega
  exact ⟨I.image (evalOct t), hravel, hcard_img.trans hI_card⟩

/-- Any group containing a nontrivial `B₂` octagon is not diffuse. -/
theorem b2Octagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ) :
    ¬ Collision.Diffuse H := by
  intro hdiff
  -- Step 1: if the odd generator `s (longIdx j + 3)` is trivial, then so are `longIdx j + 2`
  -- and `longIdx j + 1`.
  have hodd_step : ∀ j : ZMod 4, s (longIdx j + 3) = 1 →
      s (longIdx j + 2) = 1 ∧ s (longIdx j + 1) = 1 := by
    intro j hj
    have hcs := h.conj_short j
    rw [hj] at hcs
    have hzpow : s (longIdx j + 2) ^ γ j = 1 :=
      mul_left_cancel (a := s (longIdx j + 1)) (by simpa using hcs.symm)
    have hz1 : s (longIdx j + 2) = 1 :=
      eq_one_of_zpow_eq_one_of_diffuse (h.gamma_ne_zero j) hzpow
    have hcl := h.conj_long j
    rw [hj, hz1] at hcl
    have hwpow : s (longIdx j + 1) ^ α j = 1 :=
      mul_left_cancel (a := s (longIdx j)) (by simpa using hcl.symm)
    have hw1 : s (longIdx j + 1) = 1 :=
      eq_one_of_zpow_eq_one_of_diffuse (h.alpha_ne_zero j) hwpow
    exact ⟨hz1, hw1⟩
  -- Step 2: if any odd generator `s (longIdx j + 3)` is trivial, all eight generators are trivial.
  have hodd_all : ∀ j : ZMod 4, s (longIdx j + 3) = 1 → ∀ i : ZMod 8, s i = 1 := by
    intro j hj
    have hshift : ∀ k : ZMod 4, longIdx k + 1 = longIdx (k - 1) + 3 := by
      intro k; fin_cases k <;> decide
    have hstep_j : ∀ k : ZMod 4, s (longIdx k + 3) = 1 → s (longIdx (k - 1) + 3) = 1 := by
      intro k hk
      rw [← hshift k]
      exact (hodd_step k hk).2
    have h1 : s (longIdx (j - 1) + 3) = 1 := hstep_j j hj
    have h2 : s (longIdx (j - 2) + 3) = 1 := by
      rw [show j - 2 = j - 1 - 1 by ring]; exact hstep_j (j - 1) h1
    have h3 : s (longIdx (j - 3) + 3) = 1 := by
      rw [show j - 3 = j - 2 - 1 by ring]; exact hstep_j (j - 2) h2
    have hall_odd : ∀ k : ZMod 4, s (longIdx k + 3) = 1 := by
      intro k
      have hcases : k = j ∨ k = j - 1 ∨ k = j - 2 ∨ k = j - 3 := by
        fin_cases j <;> fin_cases k <;>
          (try exact Or.inl rfl) <;>
          (try exact Or.inr (Or.inl rfl)) <;>
          (try exact Or.inr (Or.inr (Or.inl rfl))) <;>
          exact Or.inr (Or.inr (Or.inr rfl))
      rcases hcases with rfl | rfl | rfl | rfl
      · exact hj
      · exact h1
      · exact h2
      · exact h3
    intro i
    have hcover : ∃ k : ZMod 4, i = longIdx k + 3 ∨ i = longIdx k + 2 := by
      fin_cases i
      · exact ⟨3, Or.inr rfl⟩
      · exact ⟨3, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨2, Or.inr rfl⟩
      · exact ⟨2, Or.inl rfl⟩
    rcases hcover with ⟨k, rfl | rfl⟩
    · exact hall_odd k
    · exact (hodd_step k (hall_odd k)).1
  -- Step 3: if an even generator `s (longIdx j)` is trivial, then so is `s (longIdx j + 1)`.
  have heven_to_odd : ∀ j : ZMod 4, s (longIdx j) = 1 → s (longIdx j + 1) = 1 := by
    intro j hj
    have hcl := h.conj_long j
    rw [hj, mul_one, mul_inv_cancel, one_mul] at hcl
    have hwz : Commute (s (longIdx j + 1)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]
      exact h.comm_adj (longIdx j + 1)
    have hvz : Commute (s (longIdx j + 3)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]
      exact (h.comm_adj (longIdx j + 2)).symm
    -- Conjugate `1 = w^(α j) * z^(β j)` by `v = s (longIdx j + 3)`.
    have hconj1 : s (longIdx j + 3) * (s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j) *
        (s (longIdx j + 3))⁻¹ = 1 := by
      rw [← hcl]; simp
    have hconj_w : s (longIdx j + 3) * s (longIdx j + 1) ^ α j * (s (longIdx j + 3))⁻¹ =
        s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ (α j * γ j) := by
      have h1 : s (longIdx j + 3) * s (longIdx j + 1) ^ α j * (s (longIdx j + 3))⁻¹ =
          (s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹) ^ α j := conj_zpow.symm
      rw [h1, h.conj_short j, (hwz.zpow_right (γ j)).mul_zpow, ← zpow_mul, mul_comm (γ j) (α j)]
    have hconj_z : s (longIdx j + 3) * s (longIdx j + 2) ^ β j * (s (longIdx j + 3))⁻¹ =
        s (longIdx j + 2) ^ β j := by
      rw [(hvz.zpow_right (β j)).eq]; simp
    have hprod : (s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j) *
        s (longIdx j + 2) ^ (α j * γ j) = 1 := by
      calc
        (s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j) * s (longIdx j + 2) ^ (α j * γ j)
            = s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ (α j * γ j) *
                s (longIdx j + 2) ^ β j := by
              rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm (β j) (α j * γ j)]
        _ = (s (longIdx j + 3) * s (longIdx j + 1) ^ α j * (s (longIdx j + 3))⁻¹) *
              (s (longIdx j + 3) * s (longIdx j + 2) ^ β j * (s (longIdx j + 3))⁻¹) := by
              rw [hconj_w, hconj_z]
        _ = s (longIdx j + 3) * (s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j) *
              (s (longIdx j + 3))⁻¹ := by simp [mul_assoc]
        _ = 1 := hconj1
    rw [← hcl, one_mul] at hprod
    have hz1 : s (longIdx j + 2) = 1 :=
      eq_one_of_zpow_eq_one_of_diffuse (mul_ne_zero (h.alpha_ne_zero j) (h.gamma_ne_zero j)) hprod
    rw [hz1, one_zpow, mul_one] at hcl
    exact eq_one_of_zpow_eq_one_of_diffuse (h.alpha_ne_zero j) hcl.symm
  -- Therefore all eight generators are nontrivial and hence have infinite order.
  have hall_ne : ∀ i : ZMod 8, s i ≠ 1 := by
    intro i hi
    rcases h.nontrivial with ⟨j, hj⟩
    apply hj
    have hcover : ∃ k : ZMod 4, i = longIdx k + 3 ∨ i = longIdx k := by
      fin_cases i
      · exact ⟨0, Or.inr rfl⟩
      · exact ⟨3, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨2, Or.inr rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨3, Or.inr rfl⟩
      · exact ⟨2, Or.inl rfl⟩
    rcases hcover with ⟨k, rfl | rfl⟩
    · exact hodd_all k hi j
    · have h1 := heven_to_odd k hi
      have hshift : longIdx k + 1 = longIdx (k - 1) + 3 := by fin_cases k <;> decide
      rw [hshift] at h1
      exact hodd_all (k - 1) h1 j
  have hinf : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1 := fun i n hn hpow =>
    hall_ne i (eq_one_of_zpow_eq_one_of_diffuse hn hpow)
  rcases b2Octagon_exists_ravel h hinf with ⟨A, hA, _⟩
  exact not_diffuse_of_isRavel hA hdiff

end Collision.HexGen.Proof
