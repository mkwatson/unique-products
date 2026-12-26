module
public import Order.HigherRank.Bending
public import Order.HigherRank.Ladder

/-!
# Heisenberg hexagon criterion

Proves `heisenbergHexagon_exists_ravel` and `heisenbergHexagon_not_diffuse`: any group containing a
nontrivial Heisenberg hexagon fails to be diffuse, and when all six generators have infinite order
it contains an explicit ravel of size at most `920 * Nat.log 2 M + 1610` where `M = max_i |m i|`.
Passing to fourth powers `t i = s i ^ 4` makes every commutator exponent `4 * m i` even with
half-step `k i ≥ 2`, and evaluating `evalHex t` on six dyadic boxes in `{x = 0} ∪ {a = 0}`
covers every point by either a linear ladder step or a Heisenberg bend into the next box.
-/

@[expose] public section
namespace HigherRank.Proof

/-- Six integer coordinates `(a, c, b, x, z, y)` indexing `(t₀, t₁, t₂, t₃, t₄, t₅)`. -/
structure Coord where
  (a c b x z y : ℤ)
  deriving DecidableEq

/-- Cartesian box of six integer finsets in `Coord`. -/
def mkBox (Sa Sc Sb Sx Sz Sy : Finset ℤ) : Finset Coord :=
  (Sa ×ˢ Sc ×ˢ Sb ×ˢ Sx ×ˢ Sz ×ˢ Sy).image fun p =>
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

lemma mem_mkBox {Sa Sc Sb Sx Sz Sy : Finset ℤ} {p : Coord} :
    p ∈ mkBox Sa Sc Sb Sx Sz Sy ↔
      p.a ∈ Sa ∧ p.c ∈ Sc ∧ p.b ∈ Sb ∧ p.x ∈ Sx ∧ p.z ∈ Sz ∧ p.y ∈ Sy := by
  cases p
  simp only [mkBox, Finset.mem_image, Finset.mem_product, Prod.exists, Coord.mk.injEq]
  exact ⟨by rintro ⟨_, _, _, _, _, _, h, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact h,
    fun h => ⟨_, _, _, _, _, _, h, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

lemma card_mkBox_le (Sa Sc Sb Sx Sz Sy : Finset ℤ) :
    (mkBox Sa Sc Sb Sx Sz Sy).card ≤
      Sa.card * Sc.card * Sb.card * Sx.card * Sz.card * Sy.card :=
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

private lemma zero_mem_I0 : (0 : ℤ) ∈ I0 := by simp [I0]
private lemma one_mem_I1 : (1 : ℤ) ∈ I1 := by decide
private lemma neg_one_mem_I1 : (-1 : ℤ) ∈ I1 := by decide
private lemma zero_mem_I2 : (0 : ℤ) ∈ I2 := by simp [I2]

private lemma pm_one_mem_I1 {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε ∈ I1 ∧ -ε ∈ I1 := by
  rcases hε with rfl | rfl <;> decide

private lemma I1_add_pm_one_mem_I2 {t ε : ℤ} (ht : t ∈ I1) (hε : ε = 1 ∨ ε = -1) :
    t + ε ∈ I2 ∧ t - ε ∈ I2 := by
  have ht' : t = -1 ∨ t = 0 ∨ t = 1 := by simpa [I1] using ht
  rcases ht' with rfl | rfl | rfl <;> rcases hε with rfl | rfl <;> decide

private lemma I2_subset_dyadicLadder {k : ℕ} (hk : 2 ≤ k) {t : ℤ} (ht : t ∈ I2) :
    t ∈ dyadicLadder k := by
  obtain ⟨hm2, hm1, h0, h1, h2, -, -⟩ := dyadicLadder_contains_core hk
  have ht' : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by simpa [I2] using ht
  rcases ht' with rfl | rfl | rfl | rfl | rfl <;> assumption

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

/-- Evaluation map `Φ(a, c, b, x, z, y) = t₂^b t₀^a t₁^c t₃^x t₅^y t₄^z`. -/
def evalHex {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) : H :=
  t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z

private lemma evalHex_bend {H : Type*} [Group H] {t : ZMod 6 → H} {I : Finset Coord}
    {p : Coord} (pp pm : Coord) {L R u v w : H} {k' p₀ q₀ r ε : ℤ}
    (huw : Commute u w) (hvw : Commute v w) (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ (2 * k'))
    (hwk : w ^ (2 * k') ≠ 1) (hε : ε = 1 ∨ ε = -1)
    (hp : evalHex t p = L * (u ^ p₀ * v ^ q₀ * w ^ r) * R)
    (hpp : evalHex t pp = L * (u ^ (p₀ + 1) * v ^ (q₀ + ε) * w ^ (r - ε * k')) * R)
    (hpm : evalHex t pm = L * (u ^ (p₀ - 1) * v ^ (q₀ - ε) * w ^ (r - ε * k')) * R)
    (hppI : pp ∈ I) (hpmI : pm ∈ I) :
    ∃ pp ∈ I, ∃ pm ∈ I, evalHex t pp ≠ evalHex t p ∧
      evalHex t p * (evalHex t pp)⁻¹ * evalHex t p = evalHex t pm := by
  have hb := heisenberg_bending huw hvw hcomm hwk p₀ q₀ r ε hε
  obtain ⟨hne, hmid⟩ := midpoint_sandwich L R _ _ _ hb.1 hb.2
  exact ⟨pp, hppI, pm, hpmI, by rwa [hpp, hp], by rwa [hp, hpp, hpm]⟩

/-! ### Contiguous Heisenberg sandwiches on `{x = 0}` and `{a = 0}` -/

private lemma evalHex_sandwich_H0 {H : Type*} [Group H] {t : ZMod 6 → H}
    (c01 : Commute (t 0) (t 1)) (c50 : Commute (t 5) (t 0)) (a c b z y : ℤ) :
    evalHex t ⟨a, c, b, 0, z, y⟩ = t 2 ^ b * (t 1 ^ c * t 5 ^ y * t 0 ^ a) * t 4 ^ z := by
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]
  rw [← mul_assoc (t 0 ^ a) (t 1 ^ c), (c01.zpow_zpow a c).eq, mul_assoc (t 1 ^ c),
    ← mul_assoc (t 0 ^ a) (t 5 ^ y), (c50.zpow_zpow y a).symm.eq]
  simp only [mul_assoc]

private lemma evalHex_sandwich_H1 {H : Type*} [Group H] {t : ZMod 6 → H} (a c b z y : ℤ) :
    evalHex t ⟨a, c, b, 0, z, y⟩ = 1 * (t 2 ^ b * t 0 ^ a * t 1 ^ c) * (t 5 ^ y * t 4 ^ z) := by
  simp only [evalHex, zpow_zero, one_mul, mul_one, mul_assoc]

private lemma evalHex_sandwich_H4 {H : Type*} [Group H] {t : ZMod 6 → H} (c b x z y : ℤ) :
    evalHex t ⟨0, c, b, x, z, y⟩ = (t 2 ^ b * t 1 ^ c) * (t 3 ^ x * t 5 ^ y * t 4 ^ z) * 1 := by
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]

private lemma evalHex_sandwich_H5 {H : Type*} [Group H] {t : ZMod 6 → H}
    (c01 : Commute (t 0) (t 1)) (c45 : Commute (t 4) (t 5)) (a c b z y : ℤ) :
    evalHex t ⟨a, c, b, 0, z, y⟩ = (t 2 ^ b * t 1 ^ c) * (t 0 ^ a * t 4 ^ z * t 5 ^ y) * 1 := by
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]
  rw [← mul_assoc (t 0 ^ a) (t 1 ^ c), (c01.zpow_zpow a c).eq, mul_assoc (t 1 ^ c),
    (c45.zpow_zpow z y).symm.eq]

private lemma evalHex_sandwich_H2 {H : Type*} [Group H] {t : ZMod 6 → H}
    (c12 : Commute (t 1) (t 2)) (c23 : Commute (t 2) (t 3)) (c b x z y : ℤ) :
    evalHex t ⟨0, c, b, x, z, y⟩ = 1 * (t 1 ^ c * t 3 ^ x * t 2 ^ b) * (t 5 ^ y * t 4 ^ z) := by
  simp only [evalHex, zpow_zero, one_mul, mul_one, mul_assoc]
  rw [← mul_assoc (t 2 ^ b) (t 1 ^ c), (c12.zpow_zpow c b).symm.eq, mul_assoc (t 1 ^ c),
    ← mul_assoc (t 2 ^ b) (t 3 ^ x), (c23.zpow_zpow b x).eq]
  simp only [mul_assoc]

private lemma evalHex_sandwich_H3 {H : Type*} [Group H] {t : ZMod 6 → H}
    (c12 : Commute (t 1) (t 2)) (c34 : Commute (t 3) (t 4)) (c45 : Commute (t 4) (t 5))
    (c b x z y : ℤ) :
    evalHex t ⟨0, c, b, x, z, y⟩ = t 1 ^ c * (t 2 ^ b * t 4 ^ z * t 3 ^ x) * t 5 ^ y := by
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]
  rw [← mul_assoc (t 2 ^ b) (t 1 ^ c), (c12.zpow_zpow c b).symm.eq, mul_assoc (t 1 ^ c),
    (c45.zpow_zpow z y).symm.eq, ← mul_assoc (t 3 ^ x) (t 4 ^ z), (c34.zpow_zpow x z).eq]
  simp only [mul_assoc]

/-- **Quantitative Heisenberg Hexagon Criterion.** Every infinite-order Heisenberg hexagon in `H`
forces an explicit six-box ravel of cardinality at most `920 * Nat.log 2 M + 1610`. -/
theorem heisenbergHexagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : IsHeisenbergHexagon s m)
    (hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (Finset.univ.sup fun i : ZMod 6 => (m i).natAbs) + 1610 := by
  classical
  let t : ZMod 6 → H := fun i => s i ^ (4 : ℤ)
  let k' : ZMod 6 → ℤ := fun i => 2 * m i
  let k : ZMod 6 → ℕ := fun i => (k' i).natAbs
  have hadj : ∀ i : ZMod 6, Commute (t i) (t (i + 1)) := fun i => (h.comm_adj i).zpow_zpow 4 4
  have hdist : ∀ i : ZMod 6,
      t (i - 1) * t (i + 1) * (t (i - 1))⁻¹ * (t (i + 1))⁻¹ = t i ^ (2 * k' i) := fun i => by
    have hs := heisenberg_scale_four (by simpa [sub_add_cancel] using h.comm_adj (i - 1))
      (h.comm_adj i).symm (h.comm_dist2 i)
    simpa only [t, show 4 * m i = 2 * k' i by simp only [k']; ring] using hs
  have hdist_rev : ∀ i : ZMod 6,
      t (i + 1) * t (i - 1) * (t (i + 1))⁻¹ * (t (i - 1))⁻¹ = t i ^ (2 * (-k' i)) := fun i => by
    simpa [mul_neg] using commutator_swap (hdist i)
  have htinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → t i ^ n ≠ 1 := fun i n hn => by
    change (s i ^ (4 : ℤ)) ^ n ≠ 1
    rw [← zpow_mul]; exact hinf i (4 * n) (by omega)
  have hk_ge2 : ∀ i : ZMod 6, 2 ≤ k i := fun i => by
    have : 1 ≤ (m i).natAbs := Int.natAbs_pos.mpr (h.exp_ne_zero i)
    change 2 ≤ (2 * m i).natAbs; rw [Int.natAbs_mul]; change 2 ≤ 2 * (m i).natAbs; omega
  have hk'_ne : ∀ i : ZMod 6, k' i ≠ 0 := fun i => mul_ne_zero two_ne_zero (h.exp_ne_zero i)
  have c01 : Commute (t 0) (t 1) := by convert hadj 0; decide
  have c12 : Commute (t 1) (t 2) := by convert hadj 1; decide
  have c23 : Commute (t 2) (t 3) := by convert hadj 2; decide
  have c34 : Commute (t 3) (t 4) := by convert hadj 3; decide
  have c45 : Commute (t 4) (t 5) := by convert hadj 4; decide
  have c50 : Commute (t 5) (t 0) := by convert hadj 5; decide
  -- Six dyadic boxes on `{x = 0} ∪ {a = 0}`.
  let Ba := mkBox (dyadicLadder (k 0)) I0 I2 I0 I2 I0
  let Bb := mkBox I0 I1 (dyadicLadder (k 2)) I0 I2 I1
  let Bz := mkBox I0 I2 I0 I1 (dyadicLadder (k 4)) I1
  let Bx := mkBox I0 I2 I0 (dyadicLadder (k 3)) I0 I2
  let By := mkBox I0 I2 I1 I0 I1 (dyadicLadder (k 5))
  let Bc := mkBox I1 (dyadicLadder (k 1)) I1 I0 I2 I0
  let I : Finset Coord := Ba ∪ Bb ∪ Bz ∪ Bx ∪ By ∪ Bc
  have hI_nonempty : I.Nonempty := ⟨⟨0, 0, 0, 0, 0, 0⟩, by
    have : (⟨0, 0, 0, 0, 0, 0⟩ : Coord) ∈ Ba := mem_mkBox.mpr
      ⟨(dyadicLadder_contains_core (hk_ge2 0)).2.2.1, zero_mem_I0, zero_mem_I2,
        zero_mem_I0, zero_mem_I2, zero_mem_I0⟩
    simp [I, this]⟩
  -- Every element in `I` is covered by either a linear ladder step or a bend into the next box.
  have hcov : ∀ p ∈ I, ∃ pp ∈ I, ∃ pm ∈ I,
      evalHex t pp ≠ evalHex t p ∧
      evalHex t p * (evalHex t pp)⁻¹ * evalHex t p = evalHex t pm := by
    intro p hp
    simp only [I, Finset.mem_union] at hp
    rcases hp with (((((hBa | hBb) | hBz) | hBx) | hBy) | hBc)
    · -- Box Ba → linear step in `a` or bend `a` via H₀ into Bb.
      rcases mem_mkBox.mp hBa with ⟨ha, hc, hb, hx, hz, hy⟩
      have h0c : p.c = 0 := by simpa [I0] using hc
      have h0x : p.x = 0 := by simpa [I0] using hx
      have h0y : p.y = 0 := by simpa [I0] using hy
      by_cases hbd : p.a = (k 0 : ℤ) ∨ p.a = -(k 0 : ℤ)
      · rcases exists_sign_cancel (-k' 0) p.a (by simpa [k] using hbd) with ⟨ε, hε, hzero⟩
        exact evalHex_bend ⟨0, 1, p.b, 0, p.z, ε⟩ ⟨0, -1, p.b, 0, p.z, -ε⟩
          (k' := -k' 0) (p₀ := 0) (q₀ := 0) (r := p.a)
          c01.symm c50 (by convert hdist_rev 0 <;> decide)
          (htinf 0 _ (by have := hk'_ne 0; omega)) hε
          (by rw [show p = ⟨p.a, 0, p.b, 0, p.z, 0⟩ by cases p; simp_all]
              exact evalHex_sandwich_H0 c01 c50 ..)
          (by rw [evalHex_sandwich_H0 c01 c50, zero_add, zero_add, hzero])
          (by rw [evalHex_sandwich_H0 c01 c50, zero_sub, zero_sub, hzero])
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, one_mem_I1, I2_subset_dyadicLadder (hk_ge2 2) hb,
              zero_mem_I0, hz, (pm_one_mem_I1 hε).1⟩))))))
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, neg_one_mem_I1, I2_subset_dyadicLadder (hk_ge2 2) hb,
              zero_mem_I0, hz, (pm_one_mem_I1 hε).2⟩))))))
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 0) ha hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.b)
          (t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z) (t 0) p.a d (htinf 0 d hd)
        exact ⟨{ p with a := p.a + d }, by simp [I, Ba, mem_mkBox, hadd, hc, hb, hx, hz, hy],
          { p with a := p.a - d }, by simp [I, Ba, mem_mkBox, hsub, hc, hb, hx, hz, hy],
          by simpa only [evalHex, mul_assoc] using hs.1,
          by simpa only [evalHex, mul_assoc] using hs.2⟩
    · -- Box Bb → linear step in `b` or bend `b` via H₂ into Bz.
      rcases mem_mkBox.mp hBb with ⟨ha, hc, hb, hx, hz, hy⟩
      have h0a : p.a = 0 := by simpa [I0] using ha
      have h0x : p.x = 0 := by simpa [I0] using hx
      by_cases hbd : p.b = (k 2 : ℤ) ∨ p.b = -(k 2 : ℤ)
      · rcases exists_sign_cancel (k' 2) p.b hbd with ⟨ε, hε, hzero⟩
        exact evalHex_bend ⟨0, p.c + 1, 0, ε, p.z, p.y⟩ ⟨0, p.c - 1, 0, -ε, p.z, p.y⟩
          (k' := k' 2) (p₀ := p.c) (q₀ := 0) (r := p.b)
          c12 c23.symm (by convert hdist 2 <;> decide)
          (htinf 2 _ (by have := hk'_ne 2; omega)) hε
          (by rw [show p = ⟨0, p.c, p.b, 0, p.z, p.y⟩ by cases p; simp_all]
              exact evalHex_sandwich_H2 c12 c23 ..)
          (by rw [evalHex_sandwich_H2 c12 c23, zero_add, hzero])
          (by rw [evalHex_sandwich_H2 c12 c23, zero_sub, hzero])
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 hc (Or.inl rfl)).1, zero_mem_I0,
              (pm_one_mem_I1 hε).1, I2_subset_dyadicLadder (hk_ge2 4) hz, hy⟩)))))
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 hc (Or.inl rfl)).2, zero_mem_I0,
              (pm_one_mem_I1 hε).2, I2_subset_dyadicLadder (hk_ge2 4) hz, hy⟩)))))
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 2) hb hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (1 : H)
          (t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z) (t 2) p.b d (htinf 2 d hd)
        exact ⟨{ p with b := p.b + d }, by simp [I, Bb, mem_mkBox, ha, hc, hadd, hx, hz, hy],
          { p with b := p.b - d }, by simp [I, Bb, mem_mkBox, ha, hc, hsub, hx, hz, hy],
          by simpa only [evalHex, one_mul, mul_assoc] using hs.1,
          by simpa only [evalHex, one_mul, mul_assoc] using hs.2⟩
    · -- Box Bz → linear step in `z` or bend `z` via H₄ into Bx.
      rcases mem_mkBox.mp hBz with ⟨ha, hc, hb, hx, hz, hy⟩
      have h0a : p.a = 0 := by simpa [I0] using ha
      have h0b : p.b = 0 := by simpa [I0] using hb
      by_cases hbd : p.z = (k 4 : ℤ) ∨ p.z = -(k 4 : ℤ)
      · rcases exists_sign_cancel (k' 4) p.z hbd with ⟨ε, hε, hzero⟩
        exact evalHex_bend ⟨0, p.c, 0, p.x + 1, 0, p.y + ε⟩ ⟨0, p.c, 0, p.x - 1, 0, p.y - ε⟩
          (k' := k' 4) (p₀ := p.x) (q₀ := p.y) (r := p.z)
          c34 c45.symm (by convert hdist 4 <;> decide)
          (htinf 4 _ (by have := hk'_ne 4; omega)) hε
          (by rw [show p = ⟨0, p.c, 0, p.x, p.z, p.y⟩ by cases p; simp_all]
              exact evalHex_sandwich_H4 ..)
          (by rw [evalHex_sandwich_H4, hzero])
          (by rw [evalHex_sandwich_H4, hzero])
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, hc, zero_mem_I0,
              I2_subset_dyadicLadder (hk_ge2 3) (I1_add_pm_one_mem_I2 hx (Or.inl rfl)).1,
              zero_mem_I0, (I1_add_pm_one_mem_I2 hy hε).1⟩))))
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, hc, zero_mem_I0,
              I2_subset_dyadicLadder (hk_ge2 3) (I1_add_pm_one_mem_I2 hx (Or.inl rfl)).2,
              zero_mem_I0, (I1_add_pm_one_mem_I2 hy hε).2⟩))))
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 4) hz hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y)
          (1 : H) (t 4) p.z d (htinf 4 d hd)
        exact ⟨{ p with z := p.z + d }, by simp [I, Bz, mem_mkBox, ha, hc, hb, hx, hadd, hy],
          { p with z := p.z - d }, by simp [I, Bz, mem_mkBox, ha, hc, hb, hx, hsub, hy],
          by simpa only [evalHex, mul_one, mul_assoc] using hs.1,
          by simpa only [evalHex, mul_one, mul_assoc] using hs.2⟩
    · -- Box Bx → linear step in `x` or bend `x` via H₃ into By.
      rcases mem_mkBox.mp hBx with ⟨ha, hc, hb, hx, hz, hy⟩
      have h0a : p.a = 0 := by simpa [I0] using ha
      have h0b : p.b = 0 := by simpa [I0] using hb
      have h0z : p.z = 0 := by simpa [I0] using hz
      by_cases hbd : p.x = (k 3 : ℤ) ∨ p.x = -(k 3 : ℤ)
      · rcases exists_sign_cancel (k' 3) p.x hbd with ⟨ε, hε, hzero⟩
        exact evalHex_bend ⟨0, p.c, 1, 0, ε, p.y⟩ ⟨0, p.c, -1, 0, -ε, p.y⟩
          (k' := k' 3) (p₀ := 0) (q₀ := 0) (r := p.x)
          c23 c34.symm (by convert hdist 3 <;> decide)
          (htinf 3 _ (by have := hk'_ne 3; omega)) hε
          (by rw [show p = ⟨0, p.c, 0, p.x, 0, p.y⟩ by cases p; simp_all]
              exact evalHex_sandwich_H3 c12 c34 c45 ..)
          (by rw [evalHex_sandwich_H3 c12 c34 c45, zero_add, zero_add, hzero])
          (by rw [evalHex_sandwich_H3 c12 c34 c45, zero_sub, zero_sub, hzero])
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, hc, one_mem_I1, zero_mem_I0, (pm_one_mem_I1 hε).1,
              I2_subset_dyadicLadder (hk_ge2 5) hy⟩)))
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inr
            (mem_mkBox.mpr ⟨zero_mem_I0, hc, neg_one_mem_I1, zero_mem_I0, (pm_one_mem_I1 hε).2,
              I2_subset_dyadicLadder (hk_ge2 5) hy⟩)))
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 3) hx hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c)
          (t 5 ^ p.y * t 4 ^ p.z) (t 3) p.x d (htinf 3 d hd)
        exact ⟨{ p with x := p.x + d }, by simp [I, Bx, mem_mkBox, ha, hc, hb, hadd, hz, hy],
          { p with x := p.x - d }, by simp [I, Bx, mem_mkBox, ha, hc, hb, hsub, hz, hy],
          by simpa only [evalHex, mul_assoc] using hs.1,
          by simpa only [evalHex, mul_assoc] using hs.2⟩
    · -- Box By → linear step in `y` or bend `y` via H₅ into Bc.
      rcases mem_mkBox.mp hBy with ⟨ha, hc, hb, hx, hz, hy⟩
      have h0a : p.a = 0 := by simpa [I0] using ha
      have h0x : p.x = 0 := by simpa [I0] using hx
      by_cases hbd : p.y = (k 5 : ℤ) ∨ p.y = -(k 5 : ℤ)
      · rcases exists_sign_cancel (-k' 5) p.y (by simpa [k] using hbd) with ⟨ε, hε, hzero⟩
        exact evalHex_bend ⟨1, p.c, p.b, 0, p.z + ε, 0⟩ ⟨-1, p.c, p.b, 0, p.z - ε, 0⟩
          (k' := -k' 5) (p₀ := 0) (q₀ := p.z) (r := p.y)
          c50.symm c45 (by convert hdist_rev 5 <;> decide)
          (htinf 5 _ (by have := hk'_ne 5; omega)) hε
          (by rw [show p = ⟨0, p.c, p.b, 0, p.z, p.y⟩ by cases p; simp_all]
              exact evalHex_sandwich_H5 c01 c45 ..)
          (by rw [evalHex_sandwich_H5 c01 c45, zero_add, hzero])
          (by rw [evalHex_sandwich_H5 c01 c45, zero_sub, hzero])
          (Finset.mem_union_right _
            (mem_mkBox.mpr ⟨one_mem_I1, I2_subset_dyadicLadder (hk_ge2 1) hc, hb, zero_mem_I0,
              (I1_add_pm_one_mem_I2 hz hε).1, zero_mem_I0⟩))
          (Finset.mem_union_right _
            (mem_mkBox.mpr ⟨neg_one_mem_I1, I2_subset_dyadicLadder (hk_ge2 1) hc, hb, zero_mem_I0,
              (I1_add_pm_one_mem_I2 hz hε).2, zero_mem_I0⟩))
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 5) hy hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x)
          (t 4 ^ p.z) (t 5) p.y d (htinf 5 d hd)
        exact ⟨{ p with y := p.y + d }, by simp [I, By, mem_mkBox, ha, hc, hb, hx, hz, hadd],
          { p with y := p.y - d }, by simp [I, By, mem_mkBox, ha, hc, hb, hx, hz, hsub],
          by simpa only [evalHex, mul_assoc] using hs.1,
          by simpa only [evalHex, mul_assoc] using hs.2⟩
    · -- Box Bc → linear step in `c` or bend `c` via H₁ into Ba.
      rcases mem_mkBox.mp hBc with ⟨ha, hc, hb, hx, hz, hy⟩
      have h0x : p.x = 0 := by simpa [I0] using hx
      have h0y : p.y = 0 := by simpa [I0] using hy
      by_cases hbd : p.c = (k 1 : ℤ) ∨ p.c = -(k 1 : ℤ)
      · rcases exists_sign_cancel (-k' 1) p.c (by simpa [k] using hbd) with ⟨ε, hε, hzero⟩
        exact evalHex_bend ⟨p.a + ε, 0, p.b + 1, 0, p.z, 0⟩ ⟨p.a - ε, 0, p.b - 1, 0, p.z, 0⟩
          (k' := -k' 1) (p₀ := p.b) (q₀ := p.a) (r := p.c)
          c12.symm c01 (by convert hdist_rev 1 <;> decide)
          (htinf 1 _ (by have := hk'_ne 1; omega)) hε
          (by rw [show p = ⟨p.a, p.c, p.b, 0, p.z, 0⟩ by cases p; simp_all]
              exact evalHex_sandwich_H1 ..)
          (by rw [evalHex_sandwich_H1, hzero])
          (by rw [evalHex_sandwich_H1, hzero])
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (mem_mkBox.mpr ⟨I2_subset_dyadicLadder (hk_ge2 0) (I1_add_pm_one_mem_I2 ha hε).1,
              zero_mem_I0, (I1_add_pm_one_mem_I2 hb (Or.inl rfl)).1, zero_mem_I0, hz, zero_mem_I0⟩))))))
          (by simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (mem_mkBox.mpr ⟨I2_subset_dyadicLadder (hk_ge2 0) (I1_add_pm_one_mem_I2 ha hε).2,
              zero_mem_I0, (I1_add_pm_one_mem_I2 hb (Or.inl rfl)).2, zero_mem_I0, hz, zero_mem_I0⟩))))))
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 1) hc hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hs := midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a)
          (t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z) (t 1) p.c d (htinf 1 d hd)
        exact ⟨{ p with c := p.c + d }, by simp [I, Bc, mem_mkBox, ha, hadd, hb, hx, hz, hy],
          { p with c := p.c - d }, by simp [I, Bc, mem_mkBox, ha, hsub, hb, hx, hz, hy],
          by simpa only [evalHex, mul_assoc] using hs.1,
          by simpa only [evalHex, mul_assoc] using hs.2⟩
  obtain ⟨hravel, hcard_img⟩ := isRavel_image_of_midpoints I hI_nonempty (evalHex t) hcov
  -- Cardinality bound: `|I| ≤ 230 * (4 * Nat.log 2 M + 7) = 920 * Nat.log 2 M + 1610`.
  set M := Finset.univ.sup fun i : ZMod 6 => (m i).natAbs
  have hMpos : 1 ≤ M := Nat.succ_le_of_lt ((Int.natAbs_pos.mpr (h.exp_ne_zero 0)).trans_le
    (Finset.le_sup (f := fun i : ZMod 6 => (m i).natAbs) (Finset.mem_univ 0)))
  have hD : ∀ i : ZMod 6, (dyadicLadder (k i)).card ≤ 4 * Nat.log 2 M + 7 := fun i => by
    have hmi : (m i).natAbs ≤ M :=
      Finset.le_sup (f := fun j : ZMod 6 => (m j).natAbs) (Finset.mem_univ i)
    have hki_le : k i ≤ 2 * M := by
      change (2 * m i).natAbs ≤ 2 * M; rw [Int.natAbs_mul]; change 2 * (m i).natAbs ≤ 2 * M; omega
    have hlog : Nat.log 2 (k i) ≤ Nat.log 2 M + 1 :=
      (Nat.log_mono_right hki_le).trans_eq (by rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)])
    have := dyadicLadder_card_le (hk_ge2 i); omega
  have hBa_c : Ba.card ≤ 25 * (4 * Nat.log 2 M + 7) :=
    (card_mkBox_le ..).trans (by rw [card_I0, card_I2]; have := hD 0; omega)
  have hBb_c : Bb.card ≤ 45 * (4 * Nat.log 2 M + 7) :=
    (card_mkBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; have := hD 2; omega)
  have hBz_c : Bz.card ≤ 45 * (4 * Nat.log 2 M + 7) :=
    (card_mkBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; have := hD 4; omega)
  have hBx_c : Bx.card ≤ 25 * (4 * Nat.log 2 M + 7) :=
    (card_mkBox_le ..).trans (by rw [card_I0, card_I2]; have := hD 3; omega)
  have hBy_c : By.card ≤ 45 * (4 * Nat.log 2 M + 7) :=
    (card_mkBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; have := hD 5; omega)
  have hBc_c : Bc.card ≤ 45 * (4 * Nat.log 2 M + 7) :=
    (card_mkBox_le ..).trans (by rw [card_I0, card_I1, card_I2]; have := hD 1; omega)
  have hI_card : I.card ≤ 920 * Nat.log 2 M + 1610 := by
    have := Finset.card_union_le (Ba ∪ Bb ∪ Bz ∪ Bx ∪ By) Bc
    have := Finset.card_union_le (Ba ∪ Bb ∪ Bz ∪ Bx) By
    have := Finset.card_union_le (Ba ∪ Bb ∪ Bz) Bx
    have := Finset.card_union_le (Ba ∪ Bb) Bz
    have := Finset.card_union_le Ba Bb
    change (Ba ∪ Bb ∪ Bz ∪ Bx ∪ By ∪ Bc).card ≤ 920 * Nat.log 2 M + 1610
    omega
  exact ⟨I.image (evalHex t), hravel, hcard_img.trans hI_card⟩

/-- Any group containing a nontrivial Heisenberg hexagon is not diffuse. -/
theorem heisenbergHexagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : IsHeisenbergHexagon s m) :
    ¬ Diffuse H := by
  intro hdiff
  have htf := diffuse_torsionFree hdiff
  have hstep : ∀ j : ZMod 6, s j = 1 → s (j - 1) = 1 := fun j hj => by
    have hc := h.comm_dist2 (j - 1)
    rw [show (j - 1) + 1 = j by ring, hj] at hc
    exact htf _ _ (h.exp_ne_zero _) (by simpa using hc.symm)
  have hall_ne : ∀ i : ZMod 6, s i ≠ 1 := fun i hi => by
    have hnat : ∀ k : ℕ, s (i - (k : ZMod 6)) = 1 := fun k => by
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        rw [show i - ((k + 1 : ℕ) : ZMod 6) = (i - (k : ZMod 6)) - 1 by push_cast; ring]
        exact hstep _ ih
    rcases h.nontrivial with ⟨j, hj⟩
    exact hj (by simpa [ZMod.natCast_zmod_val] using hnat (i - j).val)
  rcases heisenbergHexagon_exists_ravel h (fun i n hn hpow => hall_ne i (htf _ n hn hpow)) with
    ⟨A, hA, _⟩
  exact not_diffuse_of_isRavel hA hdiff

end HigherRank.Proof
end