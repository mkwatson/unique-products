module

public import Order.HigherRank.Octagon.Bending
public import Order.HigherRank.Octagon.Ladder

/-!
# The `B₂` octagon criterion

Proves `Collision.HexGen.Proof.b2Octagon_exists_ravel` and `b2Octagon_not_diffuse` (Theorem 8):
any group containing a nontrivial `B₂` octagon fails to be diffuse, and when all eight generators
have infinite order it contains an explicit ravel of cardinality at most `1152 * Nat.log 2 M + 3744`
where `M = max_j max(|α j|, |γ j|)`. Passing to sixth powers `t i = s i ^ 6` ensures every
bending half-step satisfies `k_i ≥ 3`, and evaluating `evalOct t` on eight extended dyadic boxes
in `{v₇ = 0} ∪ {v₃ = 0}` covers every point by either a linear ladder step or a Heisenberg /
step-3 Borel bend around the cycle `B₂ → B₁ → B₄ → B₃ → B₆ → B₅ → B₀ → B₇ → B₂`.
-/

@[expose] public section

namespace Collision.HexGen.Proof

/-- Eight integer coordinates `(v₀, ..., v₇)` indexing `(t₀, ..., t₇)`. -/
structure OctCoord where
  (v0 v1 v2 v3 v4 v5 v6 v7 : ℤ)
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
  exact ⟨by rintro ⟨_, _, _, _, _, _, _, _, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact h,
    fun h => ⟨_, _, _, _, _, _, _, _, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private lemma card_mkOctBox_le (S0 S1 S2 S3 S4 S5 S6 S7 : Finset ℤ) :
    (mkOctBox S0 S1 S2 S3 S4 S5 S6 S7).card ≤
      S0.card * S1.card * S2.card * S3.card * S4.card * S5.card * S6.card * S7.card :=
  Finset.card_image_le.trans (by simp [Finset.card_product, mul_assoc])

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
  rcases ht' with rfl | rfl | rfl <;> exact mem_dyadicLadder3_of_abs_le_three hk (by omega)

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
  · have h := Int.natAbs_of_nonneg hk
    rcases hr with rfl | rfl
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  · have h := Int.ofNat_natAbs_of_nonpos hk.le
    rcases hr with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩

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

/-! ### Bend dispatch helpers -/

private lemma evalOct_heis_bend {H : Type*} [Group H] {t : ZMod 8 → H} {I : Finset OctCoord}
    {p : OctCoord} (pp pm : OctCoord) {L R u v w : H} {k' p₀ q₀ r ε : ℤ}
    (huw : Commute u w) (hvw : Commute v w) (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ (2 * k'))
    (hwk : w ^ (2 * k') ≠ 1) (hε : ε = 1 ∨ ε = -1)
    (hp : evalOct t p = L * (u ^ p₀ * v ^ q₀ * w ^ r) * R)
    (hpp : evalOct t pp = L * (u ^ (p₀ + 1) * v ^ (q₀ + ε) * w ^ (r - ε * k')) * R)
    (hpm : evalOct t pm = L * (u ^ (p₀ - 1) * v ^ (q₀ - ε) * w ^ (r - ε * k')) * R)
    (hppI : pp ∈ I) (hpmI : pm ∈ I) :
    ∃ pp ∈ I, ∃ pm ∈ I, evalOct t pp ≠ evalOct t p ∧
      evalOct t p * (evalOct t pp)⁻¹ * evalOct t p = evalOct t pm := by
  have hb := heisenberg_bending huw hvw hcomm hwk p₀ q₀ r ε hε
  obtain ⟨hne, hmid⟩ := midpoint_sandwich L R _ _ _ hb.1 hb.2
  exact ⟨pp, hppI, pm, hpmI, by rwa [hpp, hp], by rwa [hp, hpp, hpm]⟩

private lemma evalOct_step3_bend {H : Type*} [Group H] {t : ZMod 8 → H} {I : Finset OctCoord}
    {p : OctCoord} (pp pm : OctCoord) {L R u w z v : H} {k β γ a c d ε : ℤ}
    (huw : Commute u w) (huz : Commute u z) (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ) (hvu : v * u * v⁻¹ = u * w ^ (2 * k) * z ^ β)
    (hzd : 2 * β = (2 * k) * γ) (hw2k : w ^ (2 * k) ≠ 1) (hε : ε = 1 ∨ ε = -1)
    (hp : evalOct t p = L * (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) * R)
    (hpp : evalOct t pp = L * (u ^ (a + 1) * z ^ c * v ^ (d + ε)) * R)
    (hpm : evalOct t pm = L * (u ^ (a - 1) * z ^ c * v ^ (d - ε)) * R)
    (hppI : pp ∈ I) (hpmI : pm ∈ I) :
    ∃ pp ∈ I, ∃ pm ∈ I, evalOct t pp ≠ evalOct t p ∧
      evalOct t p * (evalOct t pp)⁻¹ * evalOct t p = evalOct t pm := by
  have hb := step3_bending huw huz hwz hvz hvw hvu hzd hw2k a c d ε hε
  obtain ⟨hne, hmid⟩ := midpoint_sandwich L R _ _ _ hb.1 hb.2
  exact ⟨pp, hppI, pm, hpmI, by rwa [hpp, hp], by rwa [hp, hpp, hpm]⟩

private lemma evalOct_step3_bend_rev {H : Type*} [Group H] {t : ZMod 8 → H} {I : Finset OctCoord}
    {p : OctCoord} (pp pm : OctCoord) {L R u w z v : H} {k β γ a c d ε : ℤ}
    (huw : Commute u w) (huz : Commute u z) (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ) (hvu : v * u * v⁻¹ = u * w ^ (2 * k) * z ^ β)
    (hzd : 2 * β = (2 * k) * γ) (hw2k : w ^ (2 * k) ≠ 1) (hε : ε = 1 ∨ ε = -1)
    (hp : evalOct t p = L * (v ^ d * z ^ c * w ^ (-ε * k) * u ^ a) * R)
    (hpp : evalOct t pp = L * (v ^ (d + ε) * z ^ c * u ^ (a - 1)) * R)
    (hpm : evalOct t pm = L * (v ^ (d - ε) * z ^ c * u ^ (a + 1)) * R)
    (hppI : pp ∈ I) (hpmI : pm ∈ I) :
    ∃ pp ∈ I, ∃ pm ∈ I, evalOct t pp ≠ evalOct t p ∧
      evalOct t p * (evalOct t pp)⁻¹ * evalOct t p = evalOct t pm := by
  have hb := step3_bending_rev huw huz hwz hvz hvw hvu hzd hw2k a c d ε hε
  obtain ⟨hne, hmid⟩ := midpoint_sandwich L R _ _ _ hb.1 hb.2
  exact ⟨pp, hppI, pm, hpmI, by rwa [hpp, hp], by rwa [hp, hpp, hpm]⟩

/-! ### Contiguous sandwiches on `{v₇ = 0}` and `{v₃ = 0}` -/

private lemma triple_rev {H : Type*} [Group H] {a b c : H}
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) (x y z : ℤ) :
    c ^ z * b ^ y * a ^ x = a ^ x * b ^ y * c ^ z := by
  rw [(hbc.zpow_zpow y z).symm.eq, mul_assoc, (hac.zpow_zpow x z).symm.eq,
    ← mul_assoc, (hab.zpow_zpow x y).symm.eq]

private lemma evalOct_sandwich_1 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c01 : Commute (t 0) (t 1)) (c02 : Commute (t 0) (t 2)) (c12 : Commute (t 1) (t 2))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      1 * (t 0 ^ v0 * t 1 ^ v1 * t 2 ^ v2 * t 3 ^ v3) *
        (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
  simp only [evalOct, zpow_zero, one_mul, mul_one]
  rw [triple_rev c01 c02 c12 v0 v1 v2]; simp only [mul_assoc]

private lemma evalOct_sandwich_2 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c01 : Commute (t 0) (t 1)) (c02 : Commute (t 0) (t 2))
    (c12 : Commute (t 1) (t 2)) (c23 : Commute (t 2) (t 3))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      t 0 ^ v0 * (t 1 ^ v1 * t 3 ^ v3 * t 2 ^ v2) *
        (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
  rw [evalOct_sandwich_1 c01 c02 c12, one_mul]; simp only [mul_assoc]
  congr 2; rw [← mul_assoc (t 2 ^ v2), (c23.zpow_zpow v2 v3).eq, mul_assoc]

private lemma evalOct_sandwich_3 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c02 : Commute (t 0) (t 2)) (c12 : Commute (t 1) (t 2))
    (c45 : Commute (t 4) (t 5)) (c46 : Commute (t 4) (t 6)) (c56 : Commute (t 5) (t 6))
    (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩ =
      (t 1 ^ v1 * t 0 ^ v0) * (t 2 ^ v2 * t 3 ^ v3 * t 4 ^ v4 * t 5 ^ v5) * t 6 ^ v6 := by
  have hL : t 2 ^ v2 * t 1 ^ v1 * t 0 ^ v0 = t 1 ^ v1 * t 0 ^ v0 * t 2 ^ v2 := by
    rw [(c12.zpow_zpow v1 v2).symm.eq, mul_assoc, (c02.zpow_zpow v0 v2).symm.eq, ← mul_assoc]
  have hR : t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4 = t 4 ^ v4 * t 5 ^ v5 * t 6 ^ v6 :=
    triple_rev c45 c46 c56 v4 v5 v6
  calc evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩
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
    rw [triple_rev c45 c46 c56 v4 v5 v6, (c45.zpow_zpow v4 v5).eq]
  calc evalOct t ⟨v0, v1, v2, v3, v4, v5, v6, 0⟩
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
  congr 4; rw [← mul_assoc (t 6 ^ v6), (c56.zpow_zpow v5 v6).symm.eq, mul_assoc]

private lemma evalOct_sandwich_0 {H : Type*} [Group H] {t : ZMod 8 → H}
    (c70 : Commute (t 7) (t 0)) (v0 v1 v2 v4 v5 v6 v7 : ℤ) :
    evalOct t ⟨v0, v1, v2, 0, v4, v5, v6, v7⟩ =
      t 2 ^ v2 * (t 1 ^ v1 * t 7 ^ v7 * t 0 ^ v0) * (t 6 ^ v6 * t 5 ^ v5 * t 4 ^ v4) := by
  simp only [evalOct, zpow_zero, mul_one, mul_assoc]
  congr 2; rw [← mul_assoc (t 0 ^ v0), (c70.zpow_zpow v7 v0).symm.eq, mul_assoc]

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
  let t : ZMod 8 → H := fun i => s i ^ (6 : ℕ)
  let α' : ZMod 4 → ℤ := fun j => 6 * α j
  let β' : ZMod 4 → ℤ := fun j => 36 * β j
  let γ' : ZMod 4 → ℤ := fun j => 6 * γ j
  have ht : IsB2Octagon t α' β' γ' := scale_six_isB2Octagon h hinf
  have htinf : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → t i ^ n ≠ 1 := fun i n hn => by
    change (s i ^ (6 : ℕ)) ^ n ≠ 1
    rw [← zpow_natCast, ← zpow_mul]; exact hinf i (6 * n) (by omega)
  let ka : ZMod 4 → ℤ := fun j => 3 * α j
  let kg : ZMod 4 → ℤ := fun j => 3 * γ j
  have hka_ge3 : ∀ j : ZMod 4, 3 ≤ (ka j).natAbs := fun j => by
    have : 1 ≤ (α j).natAbs := Int.natAbs_pos.mpr (h.alpha_ne_zero j)
    change 3 ≤ (3 * α j).natAbs; rw [Int.natAbs_mul]; change 3 ≤ 3 * (α j).natAbs; omega
  have hkg_ge3 : ∀ j : ZMod 4, 3 ≤ (kg j).natAbs := fun j => by
    have : 1 ≤ (γ j).natAbs := Int.natAbs_pos.mpr (h.gamma_ne_zero j)
    change 3 ≤ (3 * γ j).natAbs; rw [Int.natAbs_mul]; change 3 ≤ 3 * (γ j).natAbs; omega
  let k0 := (kg 3).natAbs; let k1 := (ka 0).natAbs; let k2 := (kg 0).natAbs; let k3 := (ka 1).natAbs
  let k4 := (kg 1).natAbs; let k5 := (ka 2).natAbs; let k6 := (kg 2).natAbs; let k7 := (ka 3).natAbs
  have hk0 : 3 ≤ k0 := hkg_ge3 3; have hk1 : 3 ≤ k1 := hka_ge3 0
  have hk2 : 3 ≤ k2 := hkg_ge3 0; have hk3 : 3 ≤ k3 := hka_ge3 1
  have hk4 : 3 ≤ k4 := hkg_ge3 1; have hk5 : 3 ≤ k5 := hka_ge3 2
  have hk6 : 3 ≤ k6 := hkg_ge3 2; have hk7 : 3 ≤ k7 := hka_ge3 3
  -- Commutativity and conjugation relations unpacked on `t`.
  have c01 : Commute (t 0) (t 1) := by convert ht.comm_adj 0; decide
  have c12 : Commute (t 1) (t 2) := by convert ht.comm_adj 1; decide
  have c23 : Commute (t 2) (t 3) := by convert ht.comm_adj 2; decide
  have c34 : Commute (t 3) (t 4) := by convert ht.comm_adj 3; decide
  have c45 : Commute (t 4) (t 5) := by convert ht.comm_adj 4; decide
  have c56 : Commute (t 5) (t 6) := by convert ht.comm_adj 5; decide
  have c67 : Commute (t 6) (t 7) := by convert ht.comm_adj 6; decide
  have c70 : Commute (t 7) (t 0) := by convert ht.comm_adj 7; decide
  have c02 : Commute (t 0) (t 2) := by convert ht.comm_long 0 <;> decide
  have c24 : Commute (t 2) (t 4) := by convert ht.comm_long 1 <;> decide
  have c46 : Commute (t 4) (t 6) := by convert ht.comm_long 2 <;> decide
  have c60 : Commute (t 6) (t 0) := by convert ht.comm_long 3 <;> decide
  have hzd : ∀ j : ZMod 4, 2 * β' j = (2 * ka j) * (2 * kg j) := fun j => by
    have := ht.zero_drift j; simp only [α', γ', ka, kg] at this ⊢; linarith
  have hcs : ∀ j : ZMod 4, t (longIdx j + 3) * t (longIdx j + 1) * (t (longIdx j + 3))⁻¹ =
      t (longIdx j + 1) * t (longIdx j + 2) ^ (2 * kg j) := fun j => by
    simpa only [γ', kg, show 6 * γ j = 2 * (3 * γ j) by ring] using ht.conj_short j
  have hcl : ∀ j : ZMod 4, t (longIdx j + 3) * t (longIdx j) * (t (longIdx j + 3))⁻¹ =
      t (longIdx j) * t (longIdx j + 1) ^ (2 * ka j) * t (longIdx j + 2) ^ β' j := fun j => by
    simpa only [α', ka, show 6 * α j = 2 * (3 * α j) by ring] using ht.conj_long j
  have hcs0 : t 3 * t 1 * (t 3)⁻¹ = t 1 * t 2 ^ (2 * kg 0) := by convert hcs 0 <;> decide
  have hcl0 : t 3 * t 0 * (t 3)⁻¹ = t 0 * t 1 ^ (2 * ka 0) * t 2 ^ β' 0 := by convert hcl 0 <;> decide
  have hcs1 : t 5 * t 3 * (t 5)⁻¹ = t 3 * t 4 ^ (2 * kg 1) := by convert hcs 1 <;> decide
  have hcl1 : t 5 * t 2 * (t 5)⁻¹ = t 2 * t 3 ^ (2 * ka 1) * t 4 ^ β' 1 := by convert hcl 1 <;> decide
  have hcs2 : t 7 * t 5 * (t 7)⁻¹ = t 5 * t 6 ^ (2 * kg 2) := by convert hcs 2 <;> decide
  have hcl2 : t 7 * t 4 * (t 7)⁻¹ = t 4 * t 5 ^ (2 * ka 2) * t 6 ^ β' 2 := by convert hcl 2 <;> decide
  have hcs3 : t 1 * t 7 * (t 1)⁻¹ = t 7 * t 0 ^ (2 * kg 3) := by convert hcs 3 <;> decide
  have hcl3 : t 1 * t 6 * (t 1)⁻¹ = t 6 * t 7 ^ (2 * ka 3) * t 0 ^ β' 3 := by convert hcl 3 <;> decide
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
  have hI_nonempty : I.Nonempty := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, by
    have : (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : OctCoord) ∈ B2 := mem_mkOctBox.mpr
      ⟨zero_mem_I0, zero_mem_I2, I1_subset_dyadicLadder3 hk2 zero_mem_I1, zero_mem_I0,
        zero_mem_I1, zero_mem_I0, zero_mem_I1, zero_mem_I0⟩
    simp [I, this]⟩
  -- Every point of `I` has midpoint partners in `I`.
  have hcov : ∀ p ∈ I, ∃ pp ∈ I, ∃ pm ∈ I,
      evalOct t pp ≠ evalOct t p ∧
      evalOct t p * (evalOct t pp)⁻¹ * evalOct t p = evalOct t pm := by
    intro p hp
    have mB2 : ∀ q ∈ B2, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))))
    have mB1 : ∀ q ∈ B1, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))))
    have mB4 : ∀ q ∈ B4, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq)))))
    have mB3 : ∀ q ∈ B3, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))
    have mB6 : ∀ q ∈ B6, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    have mB5 : ∀ q ∈ B5, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hq))
    have mB0 : ∀ q ∈ B0, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inr hq)
    have mB7 : ∀ q ∈ B7, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inr hq
    simp only [I, Finset.mem_union] at hp
    rcases hp with (((((((hB2 | hB1) | hB4) | hB3) | hB6) | hB5) | hB0) | hB7)
    · -- Box B2 → linear step in `v2` or Heisenberg bend `v2 → 0` into B1.
      rcases mem_mkOctBox.mp hB2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv0 := mem_I0.mp h0; have hv3 := mem_I0.mp h3
      have hv5 := mem_I0.mp h5; have hv7 := mem_I0.mp h7
      by_cases hbd : p.v2 = (k2 : ℤ) ∨ p.v2 = -(k2 : ℤ)
      · rcases exists_sign_cancel (-kg 0) p.v2 (by simpa [k2] using hbd) with ⟨ε, hε, hzero⟩
        exact evalOct_heis_bend ⟨0, p.v1 + 1, 0, ε, p.v4, 0, p.v6, 0⟩
          ⟨0, p.v1 - 1, 0, -ε, p.v4, 0, p.v6, 0⟩ (k' := -kg 0) (p₀ := p.v1) (q₀ := 0) (r := p.v2)
          c12 c23.symm (by simpa [mul_neg] using commutator_swap (comm_of_conj_mul_zpow c12 hcs0))
          (htinf 2 _ (by have := h.gamma_ne_zero 0; simp only [kg]; omega)) hε
          (by rw [show p = ⟨0, p.v1, p.v2, 0, p.v4, 0, p.v6, 0⟩ by cases p; simp_all]
              exact evalOct_sandwich_2 c01 c02 c12 c23 ..)
          (by rw [evalOct_sandwich_2 c01 c02 c12 c23, zero_add, hzero])
          (by rw [evalOct_sandwich_2 c01 c02 c12 c23, zero_sub, hzero])
          (mB1 _ (mem_mkOctBox.mpr ⟨zero_mem_I0, (I2_add_pm_one_mem_dyadicLadder3 hk1 h1 (Or.inl rfl)).1,
            zero_mem_I0, (pm_one_mem_I1 hε).1, h4, zero_mem_I0, h6, zero_mem_I0⟩))
          (mB1 _ (mem_mkOctBox.mpr ⟨zero_mem_I0, (I2_add_pm_one_mem_dyadicLadder3 hk1 h1 (Or.inl rfl)).2,
            zero_mem_I0, (pm_one_mem_I1 hε).2, h4, zero_mem_I0, h6, zero_mem_I0⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk2 h2 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (1 : H)
          (t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4)
          (t 2) p.v2 d (htinf 2 d hd)
        exact ⟨{ p with v2 := p.v2 + d }, mB2 _ (mem_mkOctBox.mpr ⟨h0, h1, hadd, h3, h4, h5, h6, h7⟩),
          { p with v2 := p.v2 - d }, mB2 _ (mem_mkOctBox.mpr ⟨h0, h1, hsub, h3, h4, h5, h6, h7⟩),
          by simpa only [evalOct, one_mul, mul_assoc] using hs.1,
          by simpa only [evalOct, one_mul, mul_assoc] using hs.2⟩
    · -- Box B1 → linear step in `v1` or step-3 bend `v1 → 0` into B4.
      rcases mem_mkOctBox.mp hB1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv0 := mem_I0.mp h0; have hv2 := mem_I0.mp h2
      have hv5 := mem_I0.mp h5; have hv7 := mem_I0.mp h7
      by_cases hbd : p.v1 = (k1 : ℤ) ∨ p.v1 = -(k1 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 0) p.v1 hbd with ⟨ε, hε, hv1eq⟩
        exact evalOct_step3_bend ⟨1, 0, 0, p.v3 + ε, p.v4, 0, p.v6, 0⟩
          ⟨-1, 0, 0, p.v3 - ε, p.v4, 0, p.v6, 0⟩ (k := ka 0) (a := 0) (c := 0) (d := p.v3)
          c01 c02 c12 c23.symm hcs0 hcl0 (hzd 0)
          (htinf 1 _ (by have := h.alpha_ne_zero 0; simp only [ka]; omega)) hε
          (by rw [show p = ⟨0, -ε * ka 0, 0, p.v3, p.v4, 0, p.v6, 0⟩ by cases p; simp_all]
              exact evalOct_sandwich_1 c01 c02 c12 ..)
          (by simp only [evalOct_sandwich_1 c01 c02 c12, zero_add, zpow_zero, mul_one])
          (by simp only [evalOct_sandwich_1 c01 c02 c12, zero_sub, zpow_zero, mul_one])
          (mB4 _ (mem_mkOctBox.mpr ⟨one_mem_I1, zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h3 hε).1,
            I1_subset_dyadicLadder3 hk4 h4, zero_mem_I0, h6, zero_mem_I0⟩))
          (mB4 _ (mem_mkOctBox.mpr ⟨neg_one_mem_I1, zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h3 hε).2,
            I1_subset_dyadicLadder3 hk4 h4, zero_mem_I0, h6, zero_mem_I0⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk1 h1 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.v2)
          (t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4)
          (t 1) p.v1 d (htinf 1 d hd)
        exact ⟨{ p with v1 := p.v1 + d }, mB1 _ (mem_mkOctBox.mpr ⟨h0, hadd, h2, h3, h4, h5, h6, h7⟩),
          { p with v1 := p.v1 - d }, mB1 _ (mem_mkOctBox.mpr ⟨h0, hsub, h2, h3, h4, h5, h6, h7⟩),
          by simpa only [evalOct, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_assoc] using hs.2⟩
    · -- Box B4 → linear step in `v4` or Heisenberg bend `v4 → 0` into B3.
      rcases mem_mkOctBox.mp hB4 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv1 := mem_I0.mp h1; have hv2 := mem_I0.mp h2
      have hv5 := mem_I0.mp h5; have hv7 := mem_I0.mp h7
      by_cases hbd : p.v4 = (k4 : ℤ) ∨ p.v4 = -(k4 : ℤ)
      · rcases exists_sign_cancel (-kg 1) p.v4 (by simpa [k4] using hbd) with ⟨ε, hε, hzero⟩
        exact evalOct_heis_bend ⟨p.v0, 0, 0, p.v3 + 1, 0, ε, p.v6, 0⟩
          ⟨p.v0, 0, 0, p.v3 - 1, 0, -ε, p.v6, 0⟩ (k' := -kg 1) (p₀ := p.v3) (q₀ := 0) (r := p.v4)
          c34 c45.symm (by simpa [mul_neg] using commutator_swap (comm_of_conj_mul_zpow c34 hcs1))
          (htinf 4 _ (by have := h.gamma_ne_zero 1; simp only [kg]; omega)) hε
          (by rw [show p = ⟨p.v0, 0, 0, p.v3, p.v4, 0, p.v6, 0⟩ by cases p; simp_all]
              exact evalOct_sandwich_4 c45 c46 c56 ..)
          (by rw [evalOct_sandwich_4 c45 c46 c56, zero_add, hzero])
          (by rw [evalOct_sandwich_4 c45 c46 c56, zero_sub, hzero])
          (mB3 _ (mem_mkOctBox.mpr ⟨h0, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk3 h3 (Or.inl rfl)).1,
            zero_mem_I0, (pm_one_mem_I1 hε).1, h6, zero_mem_I0⟩))
          (mB3 _ (mem_mkOctBox.mpr ⟨h0, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk3 h3 (Or.inl rfl)).2,
            zero_mem_I0, (pm_one_mem_I1 hε).2, h6, zero_mem_I0⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk4 h4 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow
          (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5)
          (1 : H) (t 4) p.v4 d (htinf 4 d hd)
        exact ⟨{ p with v4 := p.v4 + d }, mB4 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, hadd, h5, h6, h7⟩),
          { p with v4 := p.v4 - d }, mB4 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, hsub, h5, h6, h7⟩),
          by simpa only [evalOct, mul_one, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_one, mul_assoc] using hs.2⟩
    · -- Box B3 → linear step in `v3` or step-3 bend `v3 → 0` into B6.
      rcases mem_mkOctBox.mp hB3 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv1 := mem_I0.mp h1; have hv2 := mem_I0.mp h2
      have hv4 := mem_I0.mp h4; have hv7 := mem_I0.mp h7
      by_cases hbd : p.v3 = (k3 : ℤ) ∨ p.v3 = -(k3 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 1) p.v3 hbd with ⟨ε, hε, hv3eq⟩
        exact evalOct_step3_bend ⟨p.v0, 0, 1, 0, 0, p.v5 + ε, p.v6, 0⟩
          ⟨p.v0, 0, -1, 0, 0, p.v5 - ε, p.v6, 0⟩ (k := ka 1) (a := 0) (c := 0) (d := p.v5)
          c23 c24 c34 c45.symm hcs1 hcl1 (hzd 1)
          (htinf 3 _ (by have := h.alpha_ne_zero 1; simp only [ka]; omega)) hε
          (by rw [show p = ⟨p.v0, 0, 0, -ε * ka 1, 0, p.v5, p.v6, 0⟩ by cases p; simp_all]
              exact evalOct_sandwich_3 c02 c12 c45 c46 c56 ..)
          (by simp only [evalOct_sandwich_3 c02 c12 c45 c46 c56, zero_add, zpow_zero, mul_one])
          (by simp only [evalOct_sandwich_3 c02 c12 c45 c46 c56, zero_sub, zpow_zero, mul_one])
          (mB6 _ (mem_mkOctBox.mpr ⟨h0, zero_mem_I0, one_mem_I1, zero_mem_I0, zero_mem_I0,
            (I1_add_pm_one_mem_I2 h5 hε).1, I1_subset_dyadicLadder3 hk6 h6, zero_mem_I0⟩))
          (mB6 _ (mem_mkOctBox.mpr ⟨h0, zero_mem_I0, neg_one_mem_I1, zero_mem_I0, zero_mem_I0,
            (I1_add_pm_one_mem_I2 h5 hε).2, I1_subset_dyadicLadder3 hk6 h6, zero_mem_I0⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk3 h3 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0)
          (t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 3) p.v3 d (htinf 3 d hd)
        exact ⟨{ p with v3 := p.v3 + d }, mB3 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, hadd, h4, h5, h6, h7⟩),
          { p with v3 := p.v3 - d }, mB3 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, hsub, h4, h5, h6, h7⟩),
          by simpa only [evalOct, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_assoc] using hs.2⟩
    · -- Box B6 → linear step in `v6` or Heisenberg bend `v6 → 0` into B5.
      rcases mem_mkOctBox.mp hB6 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv1 := mem_I0.mp h1; have hv3 := mem_I0.mp h3
      have hv4 := mem_I0.mp h4; have hv7 := mem_I0.mp h7
      by_cases hbd : p.v6 = (k6 : ℤ) ∨ p.v6 = -(k6 : ℤ)
      · rcases exists_sign_cancel (kg 2) p.v6 hbd with ⟨ε, hε, hzero⟩
        exact evalOct_heis_bend ⟨p.v0, 0, p.v2, 0, 0, p.v5 + ε, 0, 1⟩
          ⟨p.v0, 0, p.v2, 0, 0, p.v5 - ε, 0, -1⟩ (k' := kg 2) (p₀ := 0) (q₀ := p.v5) (r := p.v6)
          c67.symm c56 (comm_of_conj_mul_zpow c56 hcs2)
          (htinf 6 _ (by have := h.gamma_ne_zero 2; simp only [kg]; omega)) hε
          (by rw [show p = ⟨p.v0, 0, p.v2, 0, 0, p.v5, p.v6, 0⟩ by cases p; simp_all]
              exact evalOct_sandwich_6 c56 ..)
          (by rw [evalOct_sandwich_6 c56, zero_add, hzero])
          (by rw [evalOct_sandwich_6 c56, zero_sub, hzero])
          (mB5 _ (mem_mkOctBox.mpr ⟨h0, zero_mem_I0, h2, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk5 h5 hε).1, zero_mem_I0, one_mem_I1⟩))
          (mB5 _ (mem_mkOctBox.mpr ⟨h0, zero_mem_I0, h2, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk5 h5 hε).2, zero_mem_I0, neg_one_mem_I1⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk6 h6 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7)
          (t 5 ^ p.v5 * t 4 ^ p.v4) (t 6) p.v6 d (htinf 6 d hd)
        exact ⟨{ p with v6 := p.v6 + d }, mB6 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, h4, h5, hadd, h7⟩),
          { p with v6 := p.v6 - d }, mB6 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, h4, h5, hsub, h7⟩),
          by simpa only [evalOct, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_assoc] using hs.2⟩
    · -- Box B5 → linear step in `v5` or reversed step-3 bend `v5 → 0` into B0.
      rcases mem_mkOctBox.mp hB5 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv1 := mem_I0.mp h1; have hv3 := mem_I0.mp h3
      have hv4 := mem_I0.mp h4; have hv6 := mem_I0.mp h6
      by_cases hbd : p.v5 = (k5 : ℤ) ∨ p.v5 = -(k5 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 2) p.v5 hbd with ⟨ε, hε, hv5eq⟩
        exact evalOct_step3_bend_rev ⟨p.v0, 0, p.v2, 0, -1, 0, 0, p.v7 + ε⟩
          ⟨p.v0, 0, p.v2, 0, 1, 0, 0, p.v7 - ε⟩ (k := ka 2) (a := 0) (c := 0) (d := p.v7)
          c45 c46 c56 c67.symm hcs2 hcl2 (hzd 2)
          (htinf 5 _ (by have := h.alpha_ne_zero 2; simp only [ka]; omega)) hε
          (by rw [show p = ⟨p.v0, 0, p.v2, 0, 0, -ε * ka 2, 0, p.v7⟩ by cases p; simp_all]
              exact evalOct_sandwich_5 ..)
          (by simp only [evalOct_sandwich_5, zero_sub, zpow_zero, mul_one])
          (by simp only [evalOct_sandwich_5, zero_add, zpow_zero, mul_one])
          (mB0 _ (mem_mkOctBox.mpr ⟨I1_subset_dyadicLadder3 hk0 h0, zero_mem_I0, h2, zero_mem_I0,
            neg_one_mem_I1, zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h7 hε).1⟩))
          (mB0 _ (mem_mkOctBox.mpr ⟨I1_subset_dyadicLadder3 hk0 h0, zero_mem_I0, h2, zero_mem_I0,
            one_mem_I1, zero_mem_I0, zero_mem_I0, (I1_add_pm_one_mem_I2 h7 hε).2⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk5 h5 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow
          (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6)
          (t 4 ^ p.v4) (t 5) p.v5 d (htinf 5 d hd)
        exact ⟨{ p with v5 := p.v5 + d }, mB5 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, h4, hadd, h6, h7⟩),
          { p with v5 := p.v5 - d }, mB5 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, h4, hsub, h6, h7⟩),
          by simpa only [evalOct, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_assoc] using hs.2⟩
    · -- Box B0 → linear step in `v0` or Heisenberg bend `v0 → 0` into B7.
      rcases mem_mkOctBox.mp hB0 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv1 := mem_I0.mp h1; have hv3 := mem_I0.mp h3
      have hv5 := mem_I0.mp h5; have hv6 := mem_I0.mp h6
      by_cases hbd : p.v0 = (k0 : ℤ) ∨ p.v0 = -(k0 : ℤ)
      · rcases exists_sign_cancel (kg 3) p.v0 hbd with ⟨ε, hε, hzero⟩
        exact evalOct_heis_bend ⟨0, 1, p.v2, 0, p.v4, 0, 0, p.v7 + ε⟩
          ⟨0, -1, p.v2, 0, p.v4, 0, 0, p.v7 - ε⟩ (k' := kg 3) (p₀ := 0) (q₀ := p.v7) (r := p.v0)
          c01.symm c70 (comm_of_conj_mul_zpow c70 hcs3)
          (htinf 0 _ (by have := h.gamma_ne_zero 3; simp only [kg]; omega)) hε
          (by rw [show p = ⟨p.v0, 0, p.v2, 0, p.v4, 0, 0, p.v7⟩ by cases p; simp_all]
              exact evalOct_sandwich_0 c70 ..)
          (by rw [evalOct_sandwich_0 c70, zero_add, hzero])
          (by rw [evalOct_sandwich_0 c70, zero_sub, hzero])
          (mB7 _ (mem_mkOctBox.mpr ⟨zero_mem_I0, one_mem_I1, h2, zero_mem_I0, h4, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk7 h7 hε).1⟩))
          (mB7 _ (mem_mkOctBox.mpr ⟨zero_mem_I0, neg_one_mem_I1, h2, zero_mem_I0, h4, zero_mem_I0, zero_mem_I0,
            (I2_add_pm_one_mem_dyadicLadder3 hk7 h7 hε).2⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk0 h0 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1)
          (t 3 ^ p.v3 * t 7 ^ p.v7 * t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 0) p.v0 d (htinf 0 d hd)
        exact ⟨{ p with v0 := p.v0 + d }, mB0 _ (mem_mkOctBox.mpr ⟨hadd, h1, h2, h3, h4, h5, h6, h7⟩),
          { p with v0 := p.v0 - d }, mB0 _ (mem_mkOctBox.mpr ⟨hsub, h1, h2, h3, h4, h5, h6, h7⟩),
          by simpa only [evalOct, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_assoc] using hs.2⟩
    · -- Box B7 → linear step in `v7` or reversed step-3 bend `v7 → 0` into B2.
      rcases mem_mkOctBox.mp hB7 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hv0 := mem_I0.mp h0; have hv3 := mem_I0.mp h3
      have hv5 := mem_I0.mp h5; have hv6 := mem_I0.mp h6
      by_cases hbd : p.v7 = (k7 : ℤ) ∨ p.v7 = -(k7 : ℤ)
      · rcases exists_sign_eq_neg_mul (ka 3) p.v7 hbd with ⟨ε, hε, hv7eq⟩
        exact evalOct_step3_bend_rev ⟨0, p.v1 + ε, p.v2, 0, p.v4, 0, -1, 0⟩
          ⟨0, p.v1 - ε, p.v2, 0, p.v4, 0, 1, 0⟩ (k := ka 3) (a := 0) (c := 0) (d := p.v1)
          c67 c60 c70 c01.symm hcs3 hcl3 (hzd 3)
          (htinf 7 _ (by have := h.alpha_ne_zero 3; simp only [ka]; omega)) hε
          (by rw [show p = ⟨0, p.v1, p.v2, 0, p.v4, 0, 0, -ε * ka 3⟩ by cases p; simp_all]
              exact evalOct_sandwich_7 ..)
          (by simp only [evalOct_sandwich_7, zero_sub, zpow_zero, mul_one])
          (by simp only [evalOct_sandwich_7, zero_add, zpow_zero, mul_one])
          (mB2 _ (mem_mkOctBox.mpr ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 h1 hε).1,
            I1_subset_dyadicLadder3 hk2 h2, zero_mem_I0, h4, zero_mem_I0, neg_one_mem_I1, zero_mem_I0⟩))
          (mB2 _ (mem_mkOctBox.mpr ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 h1 hε).2,
            I1_subset_dyadicLadder3 hk2 h2, zero_mem_I0, h4, zero_mem_I0, one_mem_I1, zero_mem_I0⟩))
      · push Not at hbd
        rcases dyadicLadder3_midpoint hk7 h7 hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.v2 * t 1 ^ p.v1 * t 0 ^ p.v0 * t 3 ^ p.v3)
          (t 6 ^ p.v6 * t 5 ^ p.v5 * t 4 ^ p.v4) (t 7) p.v7 d (htinf 7 d hd)
        exact ⟨{ p with v7 := p.v7 + d }, mB7 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, h4, h5, h6, hadd⟩),
          { p with v7 := p.v7 - d }, mB7 _ (mem_mkOctBox.mpr ⟨h0, h1, h2, h3, h4, h5, h6, hsub⟩),
          by simpa only [evalOct, mul_assoc] using hs.1,
          by simpa only [evalOct, mul_assoc] using hs.2⟩
  obtain ⟨hravel, hcard_img⟩ := isRavel_image_of_midpoints I hI_nonempty (evalOct t) hcov
  -- Cardinality bound: `|I| ≤ 288 * (4 * Nat.log 2 M + 13) = 1152 * Nat.log 2 M + 3744`.
  set M := Finset.univ.sup fun j : ZMod 4 => max (α j).natAbs (γ j).natAbs
  have hMpos : 1 ≤ M := Nat.succ_le_of_lt ((Int.natAbs_pos.mpr (h.alpha_ne_zero 0)).trans_le
    ((le_max_left _ _).trans
      (Finset.le_sup (f := fun j : ZMod 4 => max (α j).natAbs (γ j).natAbs) (Finset.mem_univ 0))))
  have hlog : ∀ k : ℕ, 3 ≤ k → k ≤ 3 * M → (dyadicLadder3 k).card ≤ 4 * Nat.log 2 M + 13 :=
    fun k hk hkle => by
      have h4 : Nat.log 2 k ≤ Nat.log 2 M + 2 := calc
        Nat.log 2 k ≤ Nat.log 2 (2 * (2 * M)) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 (2 * M) + 1 := by
            rw [mul_comm 2 (2 * M), Nat.log_mul_base (by norm_num) (by omega)]
        _ = Nat.log 2 M + 2 := by
            rw [mul_comm 2 M, Nat.log_mul_base (by norm_num) (by omega)]
      have := dyadicLadder3_card_le hk; omega
  have hka_le : ∀ j : ZMod 4, (ka j).natAbs ≤ 3 * M := fun j => by
    have hm : (α j).natAbs ≤ M := (le_max_left _ _).trans
      (Finset.le_sup (f := fun i : ZMod 4 => max (α i).natAbs (γ i).natAbs) (Finset.mem_univ j))
    change (3 * α j).natAbs ≤ 3 * M; rw [Int.natAbs_mul]; change 3 * (α j).natAbs ≤ 3 * M; omega
  have hkg_le : ∀ j : ZMod 4, (kg j).natAbs ≤ 3 * M := fun j => by
    have hm : (γ j).natAbs ≤ M := (le_max_right _ _).trans
      (Finset.le_sup (f := fun i : ZMod 4 => max (α i).natAbs (γ i).natAbs) (Finset.mem_univ j))
    change (3 * γ j).natAbs ≤ 3 * M; rw [Int.natAbs_mul]; change 3 * (γ j).natAbs ≤ 3 * M; omega
  have hD0 := hlog k0 hk0 (hkg_le 3); have hD1 := hlog k1 hk1 (hka_le 0)
  have hD2 := hlog k2 hk2 (hkg_le 0); have hD3 := hlog k3 hk3 (hka_le 1)
  have hD4 := hlog k4 hk4 (hkg_le 1); have hD5 := hlog k5 hk5 (hka_le 2)
  have hD6 := hlog k6 hk6 (hkg_le 2); have hD7 := hlog k7 hk7 (hka_le 3)
  have hB2_c : B2.card ≤ 45 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; omega)
  have hB1_c : B1.card ≤ 27 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1]; omega)
  have hB4_c : B4.card ≤ 45 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; omega)
  have hB3_c : B3.card ≤ 27 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1]; omega)
  have hB6_c : B6.card ≤ 45 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; omega)
  have hB5_c : B5.card ≤ 27 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1]; omega)
  have hB0_c : B0.card ≤ 45 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; omega)
  have hB7_c : B7.card ≤ 27 * (4 * Nat.log 2 M + 13) :=
    (card_mkOctBox_le ..).trans (by rw [card_I0, card_I1]; omega)
  have hI_card : I.card ≤ 1152 * Nat.log 2 M + 3744 := by
    have := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5 ∪ B0) B7
    have := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5) B0
    have := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6) B5
    have := Finset.card_union_le (B2 ∪ B1 ∪ B4 ∪ B3) B6
    have := Finset.card_union_le (B2 ∪ B1 ∪ B4) B3
    have := Finset.card_union_le (B2 ∪ B1) B4
    have := Finset.card_union_le B2 B1
    change (B2 ∪ B1 ∪ B4 ∪ B3 ∪ B6 ∪ B5 ∪ B0 ∪ B7).card ≤ 1152 * Nat.log 2 M + 3744
    omega
  exact ⟨I.image (evalOct t), hravel, hcard_img.trans hI_card⟩

/-- Any group containing a nontrivial `B₂` octagon is not diffuse. -/
theorem b2Octagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ) :
    ¬ Collision.Diffuse H := by
  intro hdiff
  have hodd_step : ∀ j : ZMod 4, s (longIdx j + 3) = 1 →
      s (longIdx j + 2) = 1 ∧ s (longIdx j + 1) = 1 := fun j hj => by
    have hcs := h.conj_short j; rw [hj] at hcs
    have hz1 : s (longIdx j + 2) = 1 := eq_one_of_zpow_eq_one_of_diffuse (h.gamma_ne_zero j)
      (mul_left_cancel (a := s (longIdx j + 1)) (by simpa using hcs.symm))
    have hcl := h.conj_long j; rw [hj, hz1] at hcl
    have hw1 : s (longIdx j + 1) = 1 := eq_one_of_zpow_eq_one_of_diffuse (h.alpha_ne_zero j)
      (mul_left_cancel (a := s (longIdx j)) (by simpa using hcl.symm))
    exact ⟨hz1, hw1⟩
  have hshift : ∀ k : ZMod 4, longIdx k + 1 = longIdx (k - 1) + 3 := fun k => by fin_cases k <;> decide
  have hodd_all : ∀ j : ZMod 4, s (longIdx j + 3) = 1 → ∀ i : ZMod 8, s i = 1 := fun j hj => by
    have hnat : ∀ n : ℕ, s (longIdx (j - (n : ZMod 4)) + 3) = 1 := fun n => by
      induction n with
      | zero => simpa using hj
      | succ n ih =>
        rw [show j - ((n + 1 : ℕ) : ZMod 4) = (j - (n : ZMod 4)) - 1 by push_cast; ring, ← hshift]
        exact (hodd_step _ ih).2
    have hall_odd : ∀ k : ZMod 4, s (longIdx k + 3) = 1 := fun k => by
      simpa [ZMod.natCast_zmod_val] using hnat (j - k).val
    intro i
    fin_cases i
    · exact (hodd_step 3 (hall_odd 3)).1
    · exact hall_odd 3
    · exact (hodd_step 0 (hall_odd 0)).1
    · exact hall_odd 0
    · exact (hodd_step 1 (hall_odd 1)).1
    · exact hall_odd 1
    · exact (hodd_step 2 (hall_odd 2)).1
    · exact hall_odd 2
  have heven_to_odd : ∀ j : ZMod 4, s (longIdx j) = 1 → s (longIdx j + 1) = 1 := fun j hj => by
    have hcl := h.conj_long j; rw [hj, mul_one, mul_inv_cancel, one_mul] at hcl
    have hwz : Commute (s (longIdx j + 1)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]; exact h.comm_adj _
    have hvz : Commute (s (longIdx j + 3)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]; exact (h.comm_adj _).symm
    have hconj_w : s (longIdx j + 3) * s (longIdx j + 1) ^ α j * (s (longIdx j + 3))⁻¹ =
        s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ (α j * γ j) := by
      rw [← conj_zpow, h.conj_short j, (hwz.zpow_right (γ j)).mul_zpow, ← zpow_mul, mul_comm (γ j)]
    have hprod : s (longIdx j + 2) ^ (α j * γ j) = 1 := by
      have h1 : (s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j) *
          s (longIdx j + 2) ^ (α j * γ j) = 1 := calc
        _ = (s (longIdx j + 3) * s (longIdx j + 1) ^ α j * (s (longIdx j + 3))⁻¹) *
            (s (longIdx j + 3) * s (longIdx j + 2) ^ β j * (s (longIdx j + 3))⁻¹) := by
            rw [hconj_w, (hvz.zpow_right (β j)).eq, mul_inv_cancel_right,
              mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm (β j)]
        _ = s (longIdx j + 3) * (s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j) *
            (s (longIdx j + 3))⁻¹ := by simp [mul_assoc]
        _ = 1 := by rw [← hcl]; simp
      simpa [← hcl] using h1
    have hz1 : s (longIdx j + 2) = 1 :=
      eq_one_of_zpow_eq_one_of_diffuse (mul_ne_zero (h.alpha_ne_zero j) (h.gamma_ne_zero j)) hprod
    rw [hz1, one_zpow, mul_one] at hcl
    exact eq_one_of_zpow_eq_one_of_diffuse (h.alpha_ne_zero j) hcl.symm
  have hall_ne : ∀ i : ZMod 8, s i ≠ 1 := fun i hi => by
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
    · exact hodd_all (k - 1) (hshift k ▸ heven_to_odd k hi) j
  rcases b2Octagon_exists_ravel h (fun i n hn hpow => hall_ne i (eq_one_of_zpow_eq_one_of_diffuse hn hpow)) with
    ⟨A, hA, _⟩
  exact not_diffuse_of_isRavel hA hdiff

end Collision.HexGen.Proof