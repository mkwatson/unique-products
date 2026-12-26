module
public import Order.HigherRank.Bending
public import Order.HigherRank.Ladder

/-!
# Heisenberg hexagon criterion (`heisenbergHexagon_exists_ravel` and `heisenbergHexagon_not_diffuse`)

Given six infinite-order elements `s : ZMod 6 → H` forming a Heisenberg hexagon with nonzero
exponents `m : ZMod 6 → ℤ`, fourth-power scaling `t i = s i ^ 4` yields even commutator exponents
`4 * m i = ±2 * k i` with `k i = 2 * |m i| ≥ 2`. On the union of the two hyperplanes `{x = 0}` and
`{a = 0}`, all six Heisenberg subgroups appear as contiguous middle sandwiches in
`evalHex t (a, c, b, x, z, y) = t₂^b t₀^a t₁^c t₃^x t₅^y t₄^z`, so six dyadic boxes cover every
element by either a linear step along its ladder coordinate or a Heisenberg bend into the next box.
-/

@[expose] public section
namespace HigherRank.Proof

/-- Six integer coordinates `(a, c, b, x, z, y)` indexing `(t₀, t₁, t₂, t₃, t₄, t₅)`. -/
structure Coord where
  a : ℤ
  c : ℤ
  b : ℤ
  x : ℤ
  z : ℤ
  y : ℤ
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
  constructor
  · rintro ⟨a, c, b, x, z, y, ⟨ha, hc, hb, hx, hz, hy⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨ha, hc, hb, hx, hz, hy⟩
  · rintro ⟨ha, hc, hb, hx, hz, hy⟩
    exact ⟨_, _, _, _, _, _, ⟨ha, hc, hb, hx, hz, hy⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma card_mkBox_le (Sa Sc Sb Sx Sz Sy : Finset ℤ) :
    (mkBox Sa Sc Sb Sx Sz Sy).card ≤
      Sa.card * Sc.card * Sb.card * Sx.card * Sz.card * Sy.card := by
  calc
    (mkBox Sa Sc Sb Sx Sz Sy).card
        ≤ (Sa ×ˢ Sc ×ˢ Sb ×ˢ Sx ×ˢ Sz ×ˢ Sy).card := Finset.card_image_le
    _ = Sa.card * Sc.card * Sb.card * Sx.card * Sz.card * Sy.card := by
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

private lemma pm_one_mem_I1 {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ε ∈ I1 ∧ -ε ∈ I1 := by
  rcases hε with rfl | rfl <;> decide

private lemma I1_add_pm_one_mem_I2 {t ε : ℤ} (ht : t ∈ I1) (hε : ε = 1 ∨ ε = -1) :
    t + ε ∈ I2 ∧ t - ε ∈ I2 := by
  have ht' : t = -1 ∨ t = 0 ∨ t = 1 := by simpa [I1] using ht
  rcases ht' with rfl | rfl | rfl <;> rcases hε with rfl | rfl <;> decide

private lemma I2_subset_dyadicLadder {k : ℕ} (hk : 2 ≤ k) {t : ℤ} (ht : t ∈ I2) :
    t ∈ dyadicLadder k := by
  have hc := dyadicLadder_contains_core hk
  have ht' : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by simpa [I2] using ht
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2.1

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

/-- Evaluation map `Φ(a, c, b, x, z, y) = t₂^b t₀^a t₁^c t₃^x t₅^y t₄^z`. -/
def evalHex {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) : H :=
  t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z

private lemma evalHex_step_a {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) (d : ℤ)
    (hd : t 0 ^ d ≠ 1) :
    evalHex t { p with a := p.a + d } ≠ evalHex t p ∧
      evalHex t p * (evalHex t { p with a := p.a + d })⁻¹ * evalHex t p =
        evalHex t { p with a := p.a - d } := by
  simpa only [evalHex, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.b) (t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z)
      (t 0) p.a d hd

private lemma evalHex_step_c {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) (d : ℤ)
    (hd : t 1 ^ d ≠ 1) :
    evalHex t { p with c := p.c + d } ≠ evalHex t p ∧
      evalHex t p * (evalHex t { p with c := p.c + d })⁻¹ * evalHex t p =
        evalHex t { p with c := p.c - d } := by
  simpa only [evalHex, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a) (t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z)
      (t 1) p.c d hd

private lemma evalHex_step_b {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) (d : ℤ)
    (hd : t 2 ^ d ≠ 1) :
    evalHex t { p with b := p.b + d } ≠ evalHex t p ∧
      evalHex t p * (evalHex t { p with b := p.b + d })⁻¹ * evalHex t p =
        evalHex t { p with b := p.b - d } := by
  simpa only [evalHex, one_mul, mul_assoc] using
    midpoint_middle_zpow (1 : H) (t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z)
      (t 2) p.b d hd

private lemma evalHex_step_x {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) (d : ℤ)
    (hd : t 3 ^ d ≠ 1) :
    evalHex t { p with x := p.x + d } ≠ evalHex t p ∧
      evalHex t p * (evalHex t { p with x := p.x + d })⁻¹ * evalHex t p =
        evalHex t { p with x := p.x - d } := by
  simpa only [evalHex, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c) (t 5 ^ p.y * t 4 ^ p.z)
      (t 3) p.x d hd

private lemma evalHex_step_z {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) (d : ℤ)
    (hd : t 4 ^ d ≠ 1) :
    evalHex t { p with z := p.z + d } ≠ evalHex t p ∧
      evalHex t p * (evalHex t { p with z := p.z + d })⁻¹ * evalHex t p =
        evalHex t { p with z := p.z - d } := by
  simpa only [evalHex, mul_one, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x * t 5 ^ p.y) (1 : H)
      (t 4) p.z d hd

private lemma evalHex_step_y {H : Type*} [Group H] (t : ZMod 6 → H) (p : Coord) (d : ℤ)
    (hd : t 5 ^ d ≠ 1) :
    evalHex t { p with y := p.y + d } ≠ evalHex t p ∧
      evalHex t p * (evalHex t { p with y := p.y + d })⁻¹ * evalHex t p =
        evalHex t { p with y := p.y - d } := by
  simpa only [evalHex, mul_assoc] using
    midpoint_middle_zpow (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c * t 3 ^ p.x) (t 4 ^ p.z)
      (t 5) p.y d hd

/-! ### Contiguous Heisenberg sandwiches on `{x = 0}` and `{a = 0}` -/

private lemma evalHex_sandwich_H0 {H : Type*} [Group H] {t : ZMod 6 → H}
    (hadj : ∀ i : ZMod 6, Commute (t i) (t (i + 1))) (a c b z y : ℤ) :
    evalHex t ⟨a, c, b, 0, z, y⟩ = t 2 ^ b * (t 1 ^ c * t 5 ^ y * t 0 ^ a) * t 4 ^ z := by
  have c01 : Commute (t 0) (t 1) := by simpa [show (0 + 1 : ZMod 6) = 1 by decide] using hadj 0
  have c50 : Commute (t 5) (t 0) := by simpa [show (5 + 1 : ZMod 6) = 0 by decide] using hadj 5
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]
  rw [← mul_assoc (t 0 ^ a) (t 1 ^ c), (c01.zpow_zpow a c).eq, mul_assoc (t 1 ^ c)]
  rw [← mul_assoc (t 0 ^ a) (t 5 ^ y), (c50.zpow_zpow y a).symm.eq]
  simp only [mul_assoc]

private lemma evalHex_sandwich_H1 {H : Type*} [Group H] {t : ZMod 6 → H} (a c b z y : ℤ) :
    evalHex t ⟨a, c, b, 0, z, y⟩ = 1 * (t 2 ^ b * t 0 ^ a * t 1 ^ c) * (t 5 ^ y * t 4 ^ z) := by
  simp only [evalHex, zpow_zero, one_mul, mul_one, mul_assoc]

private lemma evalHex_sandwich_H5 {H : Type*} [Group H] {t : ZMod 6 → H}
    (hadj : ∀ i : ZMod 6, Commute (t i) (t (i + 1))) (a c b z y : ℤ) :
    evalHex t ⟨a, c, b, 0, z, y⟩ = (t 2 ^ b * t 1 ^ c) * (t 0 ^ a * t 4 ^ z * t 5 ^ y) * 1 := by
  have c01 : Commute (t 0) (t 1) := by simpa [show (0 + 1 : ZMod 6) = 1 by decide] using hadj 0
  have c45 : Commute (t 4) (t 5) := by simpa [show (4 + 1 : ZMod 6) = 5 by decide] using hadj 4
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]
  rw [← mul_assoc (t 0 ^ a) (t 1 ^ c), (c01.zpow_zpow a c).eq, mul_assoc (t 1 ^ c)]
  rw [(c45.zpow_zpow z y).symm.eq]

private lemma evalHex_sandwich_H2 {H : Type*} [Group H] {t : ZMod 6 → H}
    (hadj : ∀ i : ZMod 6, Commute (t i) (t (i + 1))) (c b x z y : ℤ) :
    evalHex t ⟨0, c, b, x, z, y⟩ = 1 * (t 1 ^ c * t 3 ^ x * t 2 ^ b) * (t 5 ^ y * t 4 ^ z) := by
  have c12 : Commute (t 1) (t 2) := by simpa [show (1 + 1 : ZMod 6) = 2 by decide] using hadj 1
  have c23 : Commute (t 2) (t 3) := by simpa [show (2 + 1 : ZMod 6) = 3 by decide] using hadj 2
  simp only [evalHex, zpow_zero, one_mul, mul_one, mul_assoc]
  rw [← mul_assoc (t 2 ^ b) (t 1 ^ c), (c12.zpow_zpow c b).symm.eq, mul_assoc (t 1 ^ c)]
  rw [← mul_assoc (t 2 ^ b) (t 3 ^ x), (c23.zpow_zpow b x).eq]
  simp only [mul_assoc]

private lemma evalHex_sandwich_H3 {H : Type*} [Group H] {t : ZMod 6 → H}
    (hadj : ∀ i : ZMod 6, Commute (t i) (t (i + 1))) (c b x z y : ℤ) :
    evalHex t ⟨0, c, b, x, z, y⟩ = t 1 ^ c * (t 2 ^ b * t 4 ^ z * t 3 ^ x) * t 5 ^ y := by
  have c12 : Commute (t 1) (t 2) := by simpa [show (1 + 1 : ZMod 6) = 2 by decide] using hadj 1
  have c34 : Commute (t 3) (t 4) := by simpa [show (3 + 1 : ZMod 6) = 4 by decide] using hadj 3
  have c45 : Commute (t 4) (t 5) := by simpa [show (4 + 1 : ZMod 6) = 5 by decide] using hadj 4
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]
  rw [← mul_assoc (t 2 ^ b) (t 1 ^ c), (c12.zpow_zpow c b).symm.eq, mul_assoc (t 1 ^ c)]
  rw [(c45.zpow_zpow z y).symm.eq]
  rw [← mul_assoc (t 3 ^ x) (t 4 ^ z), (c34.zpow_zpow x z).eq]
  simp only [mul_assoc]

private lemma evalHex_sandwich_H4 {H : Type*} [Group H] {t : ZMod 6 → H} (c b x z y : ℤ) :
    evalHex t ⟨0, c, b, x, z, y⟩ = (t 2 ^ b * t 1 ^ c) * (t 3 ^ x * t 5 ^ y * t 4 ^ z) * 1 := by
  simp only [evalHex, zpow_zero, mul_one, mul_assoc]

/-- **Quantitative Heisenberg Hexagon Criterion.** Every infinite-order Heisenberg hexagon in `H`
forces an explicit six-box ravel of cardinality at most `920 * Nat.log 2 M + 1610`. -/
theorem heisenbergHexagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : IsHeisenbergHexagon s m)
    (hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (Finset.univ.sup fun i : ZMod 6 => (m i).natAbs) + 1610 := by
  classical
  -- Fourth-power scaling: t i = s i ^ 4, commutator exponent 4 * m i = 2 * (2 * m i).
  let t : ZMod 6 → H := fun i => s i ^ (4 : ℤ)
  let k' : ZMod 6 → ℤ := fun i => 2 * m i
  let k : ZMod 6 → ℕ := fun i => (k' i).natAbs
  have hadj : ∀ i : ZMod 6, Commute (t i) (t (i + 1)) := fun i =>
    (h.comm_adj i).zpow_zpow 4 4
  have hdist : ∀ i : ZMod 6,
      t (i - 1) * t (i + 1) * (t (i - 1))⁻¹ * (t (i + 1))⁻¹ = t i ^ (2 * k' i) := by
    intro i
    have h1 : Commute (s (i - 1)) (s i) := by simpa [sub_add_cancel] using h.comm_adj (i - 1)
    have h2 : Commute (s (i + 1)) (s i) := (h.comm_adj i).symm
    have hs := heisenberg_scale_four h1 h2 (h.comm_dist2 i)
    have hexp : 4 * m i = 2 * k' i := by simp only [k']; ring
    simpa only [t, hexp] using hs
  have htinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → t i ^ n ≠ 1 := by
    intro i n hn
    change (s i ^ (4 : ℤ)) ^ n ≠ 1
    rw [← zpow_mul]
    exact hinf i (4 * n) (by omega)
  have hk_ge2 : ∀ i : ZMod 6, 2 ≤ k i := by
    intro i
    have hm : m i ≠ 0 := h.exp_ne_zero i
    have : 1 ≤ (m i).natAbs := Int.natAbs_pos.mpr hm
    change 2 ≤ (2 * m i).natAbs
    rw [Int.natAbs_mul]
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2]
    omega
  have hk'_ne : ∀ i : ZMod 6, k' i ≠ 0 := fun i => by
    have := h.exp_ne_zero i; simp only [k']; omega
  -- Six dyadic boxes on `{x = 0} ∪ {a = 0}`.
  let Ba := mkBox (dyadicLadder (k 0)) I0 I2 I0 I2 I0
  let Bb := mkBox I0 I1 (dyadicLadder (k 2)) I0 I2 I1
  let Bz := mkBox I0 I2 I0 I1 (dyadicLadder (k 4)) I1
  let Bx := mkBox I0 I2 I0 (dyadicLadder (k 3)) I0 I2
  let By := mkBox I0 I2 I1 I0 I1 (dyadicLadder (k 5))
  let Bc := mkBox I1 (dyadicLadder (k 1)) I1 I0 I2 I0
  let I : Finset Coord := Ba ∪ Bb ∪ Bz ∪ Bx ∪ By ∪ Bc
  have hI_nonempty : I.Nonempty := by
    refine ⟨⟨0, 0, 0, 0, 0, 0⟩, ?_⟩
    have h0Ba : (⟨0, 0, 0, 0, 0, 0⟩ : Coord) ∈ Ba := by
      rw [mem_mkBox]
      exact ⟨(dyadicLadder_contains_core (hk_ge2 0)).2.2.1, zero_mem_I0, zero_mem_I2,
        zero_mem_I0, zero_mem_I2, zero_mem_I0⟩
    simp only [I, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0Ba))))
  -- Commutativity helpers between adjacent generators.
  have c01 : Commute (t 0) (t 1) := by simpa [show (0 + 1 : ZMod 6) = 1 by decide] using hadj 0
  have c12 : Commute (t 1) (t 2) := by simpa [show (1 + 1 : ZMod 6) = 2 by decide] using hadj 1
  have c23 : Commute (t 2) (t 3) := by simpa [show (2 + 1 : ZMod 6) = 3 by decide] using hadj 2
  have c34 : Commute (t 3) (t 4) := by simpa [show (3 + 1 : ZMod 6) = 4 by decide] using hadj 3
  have c45 : Commute (t 4) (t 5) := by simpa [show (4 + 1 : ZMod 6) = 5 by decide] using hadj 4
  have c50 : Commute (t 5) (t 0) := by simpa [show (5 + 1 : ZMod 6) = 0 by decide] using hadj 5
  -- Every element in `I` is covered by either a linear ladder step or a bend into the next box.
  have hcov : ∀ p ∈ I, ∃ pp ∈ I, ∃ pm ∈ I,
      evalHex t pp ≠ evalHex t p ∧
      evalHex t p * (evalHex t pp)⁻¹ * evalHex t p = evalHex t pm := by
    intro p hp
    have mem_Ba : ∀ q ∈ Ba, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
    have mem_Bb : ∀ q ∈ Bb, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))
    have mem_Bz : ∀ q ∈ Bz, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    have mem_Bx : ∀ q ∈ Bx, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hq))
    have mem_By : ∀ q ∈ By, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inl (Or.inr hq)
    have mem_Bc : ∀ q ∈ Bc, q ∈ I := fun q hq => by
      simp only [I, Finset.mem_union]; exact Or.inr hq
    simp only [I, Finset.mem_union] at hp
    rcases hp with (((((hBa | hBb) | hBz) | hBx) | hBy) | hBc)
    · -- Box Ba → linear step in `a` or bend `a` via H₀ into Bb.
      rcases mem_mkBox.mp hBa with ⟨ha, hc, hb, hx, hz, hy⟩
      rw [mem_I0] at hc hx hy
      by_cases hbd : p.a = (k 0 : ℤ) ∨ p.a = -(k 0 : ℤ)
      · have hbd' : p.a = ((-k' 0).natAbs : ℤ) ∨ p.a = -((-k' 0).natAbs : ℤ) := by
          simpa [k] using hbd
        rcases exists_sign_cancel (-k' 0) p.a hbd' with ⟨ε, hε, hzero⟩
        have hcomm0 : t 1 * t 5 * (t 1)⁻¹ * (t 5)⁻¹ = t 0 ^ (2 * (-k' 0)) := by
          have := commutator_swap (hdist 0)
          simpa [show (0 - 1 : ZMod 6) = 5 by decide, show (0 + 1 : ZMod 6) = 1 by decide,
            mul_neg] using this
        have hbend := midpoint_sandwich (t 2 ^ p.b) (t 4 ^ p.z) _ _ _
          (heisenberg_bending c01.symm c50 hcomm0
            (htinf 0 (2 * (-k' 0)) (by have := hk'_ne 0; omega)) 0 0 p.a ε hε).1
          (heisenberg_bending c01.symm c50 hcomm0
            (htinf 0 (2 * (-k' 0)) (by have := hk'_ne 0; omega)) 0 0 p.a ε hε).2
        let pp : Coord := ⟨0, 1, p.b, 0, p.z, ε⟩
        let pm : Coord := ⟨0, -1, p.b, 0, p.z, -ε⟩
        have hp_eq : evalHex t p = t 2 ^ p.b * (t 1 ^ (0 : ℤ) * t 5 ^ (0 : ℤ) * t 0 ^ p.a) * t 4 ^ p.z := by
          have : p = ⟨p.a, 0, p.b, 0, p.z, 0⟩ := by cases p; simp_all
          rw [this, evalHex_sandwich_H0 hadj]
        have hpp_eq : evalHex t pp =
            t 2 ^ p.b * (t 1 ^ ((0 : ℤ) + 1) * t 5 ^ ((0 : ℤ) + ε) * t 0 ^ (p.a - ε * (-k' 0))) * t 4 ^ p.z := by
          simp only [pp, zero_add, hzero, evalHex_sandwich_H0 hadj]
        have hpm_eq : evalHex t pm =
            t 2 ^ p.b * (t 1 ^ ((0 : ℤ) - 1) * t 5 ^ ((0 : ℤ) - ε) * t 0 ^ (p.a - ε * (-k' 0))) * t 4 ^ p.z := by
          simp only [pm, zero_sub, hzero, evalHex_sandwich_H0 hadj]
        refine ⟨pp, mem_Bb _ (mem_mkBox.mpr ?_), pm, mem_Bb _ (mem_mkBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, one_mem_I1, I2_subset_dyadicLadder (hk_ge2 2) hb,
            zero_mem_I0, hz, (pm_one_mem_I1 hε).1⟩
        · exact ⟨zero_mem_I0, neg_one_mem_I1, I2_subset_dyadicLadder (hk_ge2 2) hb,
            zero_mem_I0, hz, (pm_one_mem_I1 hε).2⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 0) ha hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalHex_step_a t p d (htinf 0 d hd)
        refine ⟨{ p with a := p.a + d }, mem_Ba _ (mem_mkBox.mpr ?_),
          { p with a := p.a - d }, mem_Ba _ (mem_mkBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨hadd, by simpa [mem_I0] using hc, hb, by simpa [mem_I0] using hx, hz,
            by simpa [mem_I0] using hy⟩
        · exact ⟨hsub, by simpa [mem_I0] using hc, hb, by simpa [mem_I0] using hx, hz,
            by simpa [mem_I0] using hy⟩
    · -- Box Bb → linear step in `b` or bend `b` via H₂ into Bz.
      rcases mem_mkBox.mp hBb with ⟨ha, hc, hb, hx, hz, hy⟩
      rw [mem_I0] at ha hx
      by_cases hbd : p.b = (k 2 : ℤ) ∨ p.b = -(k 2 : ℤ)
      · rcases exists_sign_cancel (k' 2) p.b hbd with ⟨ε, hε, hzero⟩
        have hcomm2 : t 1 * t 3 * (t 1)⁻¹ * (t 3)⁻¹ = t 2 ^ (2 * k' 2) := by
          simpa [show (2 - 1 : ZMod 6) = 1 by decide, show (2 + 1 : ZMod 6) = 3 by decide] using
            hdist 2
        have hbend := midpoint_sandwich (1 : H) (t 5 ^ p.y * t 4 ^ p.z) _ _ _
          (heisenberg_bending c12 c23.symm hcomm2
            (htinf 2 (2 * k' 2) (by have := hk'_ne 2; omega)) p.c 0 p.b ε hε).1
          (heisenberg_bending c12 c23.symm hcomm2
            (htinf 2 (2 * k' 2) (by have := hk'_ne 2; omega)) p.c 0 p.b ε hε).2
        let pp : Coord := ⟨0, p.c + 1, 0, ε, p.z, p.y⟩
        let pm : Coord := ⟨0, p.c - 1, 0, -ε, p.z, p.y⟩
        have hp_eq : evalHex t p =
            1 * (t 1 ^ p.c * t 3 ^ (0 : ℤ) * t 2 ^ p.b) * (t 5 ^ p.y * t 4 ^ p.z) := by
          have : p = ⟨0, p.c, p.b, 0, p.z, p.y⟩ := by cases p; simp_all
          rw [this, evalHex_sandwich_H2 hadj]
        have hpp_eq : evalHex t pp =
            1 * (t 1 ^ (p.c + 1) * t 3 ^ ((0 : ℤ) + ε) * t 2 ^ (p.b - ε * k' 2)) *
              (t 5 ^ p.y * t 4 ^ p.z) := by
          simp only [pp, zero_add, hzero, evalHex_sandwich_H2 hadj]
        have hpm_eq : evalHex t pm =
            1 * (t 1 ^ (p.c - 1) * t 3 ^ ((0 : ℤ) - ε) * t 2 ^ (p.b - ε * k' 2)) *
              (t 5 ^ p.y * t 4 ^ p.z) := by
          simp only [pm, zero_sub, hzero, evalHex_sandwich_H2 hadj]
        refine ⟨pp, mem_Bz _ (mem_mkBox.mpr ?_), pm, mem_Bz _ (mem_mkBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 hc (Or.inl rfl)).1, zero_mem_I0,
            (pm_one_mem_I1 hε).1, I2_subset_dyadicLadder (hk_ge2 4) hz, hy⟩
        · exact ⟨zero_mem_I0, (I1_add_pm_one_mem_I2 hc (Or.inl rfl)).2, zero_mem_I0,
            (pm_one_mem_I1 hε).2, I2_subset_dyadicLadder (hk_ge2 4) hz, hy⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 2) hb hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalHex_step_b t p d (htinf 2 d hd)
        refine ⟨{ p with b := p.b + d }, mem_Bb _ (mem_mkBox.mpr ?_),
          { p with b := p.b - d }, mem_Bb _ (mem_mkBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, hadd, by simpa [mem_I0] using hx, hz, hy⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, hsub, by simpa [mem_I0] using hx, hz, hy⟩
    · -- Box Bz → linear step in `z` or bend `z` via H₄ into Bx.
      rcases mem_mkBox.mp hBz with ⟨ha, hc, hb, hx, hz, hy⟩
      rw [mem_I0] at ha hb
      by_cases hbd : p.z = (k 4 : ℤ) ∨ p.z = -(k 4 : ℤ)
      · rcases exists_sign_cancel (k' 4) p.z hbd with ⟨ε, hε, hzero⟩
        have hcomm4 : t 3 * t 5 * (t 3)⁻¹ * (t 5)⁻¹ = t 4 ^ (2 * k' 4) := by
          simpa [show (4 - 1 : ZMod 6) = 3 by decide, show (4 + 1 : ZMod 6) = 5 by decide] using
            hdist 4
        have hbend := midpoint_sandwich (t 2 ^ (0 : ℤ) * t 1 ^ p.c) (1 : H) _ _ _
          (heisenberg_bending c34 c45.symm hcomm4
            (htinf 4 (2 * k' 4) (by have := hk'_ne 4; omega)) p.x p.y p.z ε hε).1
          (heisenberg_bending c34 c45.symm hcomm4
            (htinf 4 (2 * k' 4) (by have := hk'_ne 4; omega)) p.x p.y p.z ε hε).2
        let pp : Coord := ⟨0, p.c, 0, p.x + 1, 0, p.y + ε⟩
        let pm : Coord := ⟨0, p.c, 0, p.x - 1, 0, p.y - ε⟩
        have hp_eq : evalHex t p =
            (t 2 ^ (0 : ℤ) * t 1 ^ p.c) * (t 3 ^ p.x * t 5 ^ p.y * t 4 ^ p.z) * 1 := by
          have : p = ⟨0, p.c, 0, p.x, p.z, p.y⟩ := by cases p; simp_all
          rw [this, evalHex_sandwich_H4]
        have hpp_eq : evalHex t pp =
            (t 2 ^ (0 : ℤ) * t 1 ^ p.c) *
              (t 3 ^ (p.x + 1) * t 5 ^ (p.y + ε) * t 4 ^ (p.z - ε * k' 4)) * 1 := by
          simp only [pp, hzero, evalHex_sandwich_H4]
        have hpm_eq : evalHex t pm =
            (t 2 ^ (0 : ℤ) * t 1 ^ p.c) *
              (t 3 ^ (p.x - 1) * t 5 ^ (p.y - ε) * t 4 ^ (p.z - ε * k' 4)) * 1 := by
          simp only [pm, hzero, evalHex_sandwich_H4]
        refine ⟨pp, mem_Bx _ (mem_mkBox.mpr ?_), pm, mem_Bx _ (mem_mkBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, hc, zero_mem_I0,
            I2_subset_dyadicLadder (hk_ge2 3) (I1_add_pm_one_mem_I2 hx (Or.inl rfl)).1,
            zero_mem_I0, (I1_add_pm_one_mem_I2 hy hε).1⟩
        · exact ⟨zero_mem_I0, hc, zero_mem_I0,
            I2_subset_dyadicLadder (hk_ge2 3) (I1_add_pm_one_mem_I2 hx (Or.inl rfl)).2,
            zero_mem_I0, (I1_add_pm_one_mem_I2 hy hε).2⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 4) hz hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalHex_step_z t p d (htinf 4 d hd)
        refine ⟨{ p with z := p.z + d }, mem_Bz _ (mem_mkBox.mpr ?_),
          { p with z := p.z - d }, mem_Bz _ (mem_mkBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, by simpa [mem_I0] using hb, hx, hadd, hy⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, by simpa [mem_I0] using hb, hx, hsub, hy⟩
    · -- Box Bx → linear step in `x` or bend `x` via H₃ into By.
      rcases mem_mkBox.mp hBx with ⟨ha, hc, hb, hx, hz, hy⟩
      rw [mem_I0] at ha hb hz
      by_cases hbd : p.x = (k 3 : ℤ) ∨ p.x = -(k 3 : ℤ)
      · rcases exists_sign_cancel (k' 3) p.x hbd with ⟨ε, hε, hzero⟩
        have hcomm3 : t 2 * t 4 * (t 2)⁻¹ * (t 4)⁻¹ = t 3 ^ (2 * k' 3) := by
          simpa [show (3 - 1 : ZMod 6) = 2 by decide, show (3 + 1 : ZMod 6) = 4 by decide] using
            hdist 3
        have hbend := midpoint_sandwich (t 1 ^ p.c) (t 5 ^ p.y) _ _ _
          (heisenberg_bending c23 c34.symm hcomm3
            (htinf 3 (2 * k' 3) (by have := hk'_ne 3; omega)) 0 0 p.x ε hε).1
          (heisenberg_bending c23 c34.symm hcomm3
            (htinf 3 (2 * k' 3) (by have := hk'_ne 3; omega)) 0 0 p.x ε hε).2
        let pp : Coord := ⟨0, p.c, 1, 0, ε, p.y⟩
        let pm : Coord := ⟨0, p.c, -1, 0, -ε, p.y⟩
        have hp_eq : evalHex t p =
            t 1 ^ p.c * (t 2 ^ (0 : ℤ) * t 4 ^ (0 : ℤ) * t 3 ^ p.x) * t 5 ^ p.y := by
          have : p = ⟨0, p.c, 0, p.x, 0, p.y⟩ := by cases p; simp_all
          rw [this, evalHex_sandwich_H3 hadj]
        have hpp_eq : evalHex t pp =
            t 1 ^ p.c * (t 2 ^ ((0 : ℤ) + 1) * t 4 ^ ((0 : ℤ) + ε) * t 3 ^ (p.x - ε * k' 3)) *
              t 5 ^ p.y := by
          simp only [pp, zero_add, hzero, evalHex_sandwich_H3 hadj]
        have hpm_eq : evalHex t pm =
            t 1 ^ p.c * (t 2 ^ ((0 : ℤ) - 1) * t 4 ^ ((0 : ℤ) - ε) * t 3 ^ (p.x - ε * k' 3)) *
              t 5 ^ p.y := by
          simp only [pm, zero_sub, hzero, evalHex_sandwich_H3 hadj]
        refine ⟨pp, mem_By _ (mem_mkBox.mpr ?_), pm, mem_By _ (mem_mkBox.mpr ?_), ?_, ?_⟩
        · exact ⟨zero_mem_I0, hc, one_mem_I1, zero_mem_I0, (pm_one_mem_I1 hε).1,
            I2_subset_dyadicLadder (hk_ge2 5) hy⟩
        · exact ⟨zero_mem_I0, hc, neg_one_mem_I1, zero_mem_I0, (pm_one_mem_I1 hε).2,
            I2_subset_dyadicLadder (hk_ge2 5) hy⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 3) hx hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalHex_step_x t p d (htinf 3 d hd)
        refine ⟨{ p with x := p.x + d }, mem_Bx _ (mem_mkBox.mpr ?_),
          { p with x := p.x - d }, mem_Bx _ (mem_mkBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, by simpa [mem_I0] using hb, hadd,
            by simpa [mem_I0] using hz, hy⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, by simpa [mem_I0] using hb, hsub,
            by simpa [mem_I0] using hz, hy⟩
    · -- Box By → linear step in `y` or bend `y` via H₅ into Bc.
      rcases mem_mkBox.mp hBy with ⟨ha, hc, hb, hx, hz, hy⟩
      rw [mem_I0] at ha hx
      by_cases hbd : p.y = (k 5 : ℤ) ∨ p.y = -(k 5 : ℤ)
      · have hbd' : p.y = ((-k' 5).natAbs : ℤ) ∨ p.y = -((-k' 5).natAbs : ℤ) := by
          simpa [k] using hbd
        rcases exists_sign_cancel (-k' 5) p.y hbd' with ⟨ε, hε, hzero⟩
        have hcomm5 : t 0 * t 4 * (t 0)⁻¹ * (t 4)⁻¹ = t 5 ^ (2 * (-k' 5)) := by
          have := commutator_swap (hdist 5)
          simpa [show (5 - 1 : ZMod 6) = 4 by decide, show (5 + 1 : ZMod 6) = 0 by decide,
            mul_neg] using this
        have hbend := midpoint_sandwich (t 2 ^ p.b * t 1 ^ p.c) (1 : H) _ _ _
          (heisenberg_bending c50.symm c45 hcomm5
            (htinf 5 (2 * (-k' 5)) (by have := hk'_ne 5; omega)) 0 p.z p.y ε hε).1
          (heisenberg_bending c50.symm c45 hcomm5
            (htinf 5 (2 * (-k' 5)) (by have := hk'_ne 5; omega)) 0 p.z p.y ε hε).2
        let pp : Coord := ⟨1, p.c, p.b, 0, p.z + ε, 0⟩
        let pm : Coord := ⟨-1, p.c, p.b, 0, p.z - ε, 0⟩
        have hp_eq : evalHex t p =
            (t 2 ^ p.b * t 1 ^ p.c) * (t 0 ^ (0 : ℤ) * t 4 ^ p.z * t 5 ^ p.y) * 1 := by
          have : p = ⟨0, p.c, p.b, 0, p.z, p.y⟩ := by cases p; simp_all
          rw [this, evalHex_sandwich_H5 hadj]
        have hpp_eq : evalHex t pp =
            (t 2 ^ p.b * t 1 ^ p.c) *
              (t 0 ^ ((0 : ℤ) + 1) * t 4 ^ (p.z + ε) * t 5 ^ (p.y - ε * (-k' 5))) * 1 := by
          simp only [pp, zero_add, hzero, evalHex_sandwich_H5 hadj]
        have hpm_eq : evalHex t pm =
            (t 2 ^ p.b * t 1 ^ p.c) *
              (t 0 ^ ((0 : ℤ) - 1) * t 4 ^ (p.z - ε) * t 5 ^ (p.y - ε * (-k' 5))) * 1 := by
          simp only [pm, zero_sub, hzero, evalHex_sandwich_H5 hadj]
        refine ⟨pp, mem_Bc _ (mem_mkBox.mpr ?_), pm, mem_Bc _ (mem_mkBox.mpr ?_), ?_, ?_⟩
        · exact ⟨one_mem_I1, I2_subset_dyadicLadder (hk_ge2 1) hc, hb, zero_mem_I0,
            (I1_add_pm_one_mem_I2 hz hε).1, zero_mem_I0⟩
        · exact ⟨neg_one_mem_I1, I2_subset_dyadicLadder (hk_ge2 1) hc, hb, zero_mem_I0,
            (I1_add_pm_one_mem_I2 hz hε).2, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 5) hy hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalHex_step_y t p d (htinf 5 d hd)
        refine ⟨{ p with y := p.y + d }, mem_By _ (mem_mkBox.mpr ?_),
          { p with y := p.y - d }, mem_By _ (mem_mkBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, hb, by simpa [mem_I0] using hx, hz, hadd⟩
        · exact ⟨by simpa [mem_I0] using ha, hc, hb, by simpa [mem_I0] using hx, hz, hsub⟩
    · -- Box Bc → linear step in `c` or bend `c` via H₁ into Ba.
      rcases mem_mkBox.mp hBc with ⟨ha, hc, hb, hx, hz, hy⟩
      rw [mem_I0] at hx hy
      by_cases hbd : p.c = (k 1 : ℤ) ∨ p.c = -(k 1 : ℤ)
      · have hbd' : p.c = ((-k' 1).natAbs : ℤ) ∨ p.c = -((-k' 1).natAbs : ℤ) := by
          simpa [k] using hbd
        rcases exists_sign_cancel (-k' 1) p.c hbd' with ⟨ε, hε, hzero⟩
        have hcomm1 : t 2 * t 0 * (t 2)⁻¹ * (t 0)⁻¹ = t 1 ^ (2 * (-k' 1)) := by
          have := commutator_swap (hdist 1)
          simpa [show (1 - 1 : ZMod 6) = 0 by decide, show (1 + 1 : ZMod 6) = 2 by decide,
            mul_neg] using this
        have hbend := midpoint_sandwich (1 : H) (t 5 ^ (0 : ℤ) * t 4 ^ p.z) _ _ _
          (heisenberg_bending c12.symm c01 hcomm1
            (htinf 1 (2 * (-k' 1)) (by have := hk'_ne 1; omega)) p.b p.a p.c ε hε).1
          (heisenberg_bending c12.symm c01 hcomm1
            (htinf 1 (2 * (-k' 1)) (by have := hk'_ne 1; omega)) p.b p.a p.c ε hε).2
        let pp : Coord := ⟨p.a + ε, 0, p.b + 1, 0, p.z, 0⟩
        let pm : Coord := ⟨p.a - ε, 0, p.b - 1, 0, p.z, 0⟩
        have hp_eq : evalHex t p =
            1 * (t 2 ^ p.b * t 0 ^ p.a * t 1 ^ p.c) * (t 5 ^ (0 : ℤ) * t 4 ^ p.z) := by
          have : p = ⟨p.a, p.c, p.b, 0, p.z, 0⟩ := by cases p; simp_all
          rw [this, evalHex_sandwich_H1]
        have hpp_eq : evalHex t pp =
            1 * (t 2 ^ (p.b + 1) * t 0 ^ (p.a + ε) * t 1 ^ (p.c - ε * (-k' 1))) *
              (t 5 ^ (0 : ℤ) * t 4 ^ p.z) := by
          simp only [pp, hzero, evalHex_sandwich_H1]
        have hpm_eq : evalHex t pm =
            1 * (t 2 ^ (p.b - 1) * t 0 ^ (p.a - ε) * t 1 ^ (p.c - ε * (-k' 1))) *
              (t 5 ^ (0 : ℤ) * t 4 ^ p.z) := by
          simp only [pm, hzero, evalHex_sandwich_H1]
        refine ⟨pp, mem_Ba _ (mem_mkBox.mpr ?_), pm, mem_Ba _ (mem_mkBox.mpr ?_), ?_, ?_⟩
        · exact ⟨I2_subset_dyadicLadder (hk_ge2 0) (I1_add_pm_one_mem_I2 ha hε).1, zero_mem_I0,
            (I1_add_pm_one_mem_I2 hb (Or.inl rfl)).1, zero_mem_I0, hz, zero_mem_I0⟩
        · exact ⟨I2_subset_dyadicLadder (hk_ge2 0) (I1_add_pm_one_mem_I2 ha hε).2, zero_mem_I0,
            (I1_add_pm_one_mem_I2 hb (Or.inl rfl)).2, zero_mem_I0, hz, zero_mem_I0⟩
        · rw [hpp_eq, hp_eq]; exact hbend.1
        · rw [hp_eq, hpp_eq, hpm_eq]; exact hbend.2
      · push Not at hbd
        rcases dyadicLadder_midpoint (hk_ge2 1) hc hbd.1 hbd.2 with ⟨d, hd, hadd, hsub⟩
        have hstep := evalHex_step_c t p d (htinf 1 d hd)
        refine ⟨{ p with c := p.c + d }, mem_Bc _ (mem_mkBox.mpr ?_),
          { p with c := p.c - d }, mem_Bc _ (mem_mkBox.mpr ?_), hstep.1, hstep.2⟩
        · exact ⟨ha, hadd, hb, by simpa [mem_I0] using hx, hz, by simpa [mem_I0] using hy⟩
        · exact ⟨ha, hsub, hb, by simpa [mem_I0] using hx, hz, by simpa [mem_I0] using hy⟩
  obtain ⟨hravel, hcard_img⟩ := isRavel_image_of_midpoints I hI_nonempty (evalHex t) hcov
  -- Cardinality bound: `|I| ≤ 230 * (4 * Nat.log 2 M + 7) = 920 * Nat.log 2 M + 1610`.
  set M := Finset.univ.sup fun i : ZMod 6 => (m i).natAbs
  have hMpos : 1 ≤ M := by
    have h0 : 1 ≤ (m 0).natAbs := Int.natAbs_pos.mpr (h.exp_ne_zero 0)
    exact h0.trans (Finset.le_sup (f := fun i : ZMod 6 => (m i).natAbs) (Finset.mem_univ 0))
  have hD_le : ∀ i : ZMod 6, (dyadicLadder (k i)).card ≤ 4 * Nat.log 2 M + 7 := by
    intro i
    have hki_le : k i ≤ 2 * M := by
      have hmi : (m i).natAbs ≤ M :=
        Finset.le_sup (f := fun j : ZMod 6 => (m j).natAbs) (Finset.mem_univ i)
      change (2 * m i).natAbs ≤ 2 * M
      rw [Int.natAbs_mul]
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [h2]
      omega
    have hlog_le : Nat.log 2 (k i) ≤ Nat.log 2 M + 1 := by
      calc
        Nat.log 2 (k i) ≤ Nat.log 2 (2 * M) := Nat.log_mono_right hki_le
        _ = Nat.log 2 M + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hbase := dyadicLadder_card_le (hk_ge2 i)
    omega
  have hBa_card : Ba.card ≤ 25 * (4 * Nat.log 2 M + 7) := by
    have h1 : Ba.card ≤ (dyadicLadder (k 0)).card * I0.card * I2.card * I0.card * I2.card * I0.card :=
      card_mkBox_le _ _ _ _ _ _
    rw [card_I0, card_I2] at h1
    have h2 := hD_le 0; omega
  have hBb_card : Bb.card ≤ 45 * (4 * Nat.log 2 M + 7) := by
    have h1 : Bb.card ≤ I0.card * I1.card * (dyadicLadder (k 2)).card * I0.card * I2.card * I1.card :=
      card_mkBox_le _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1
    have h2 := hD_le 2; omega
  have hBz_card : Bz.card ≤ 45 * (4 * Nat.log 2 M + 7) := by
    have h1 : Bz.card ≤ I0.card * I2.card * I0.card * I1.card * (dyadicLadder (k 4)).card * I1.card :=
      card_mkBox_le _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1
    have h2 := hD_le 4; omega
  have hBx_card : Bx.card ≤ 25 * (4 * Nat.log 2 M + 7) := by
    have h1 : Bx.card ≤ I0.card * I2.card * I0.card * (dyadicLadder (k 3)).card * I0.card * I2.card :=
      card_mkBox_le _ _ _ _ _ _
    rw [card_I0, card_I2] at h1
    have h2 := hD_le 3; omega
  have hBy_card : By.card ≤ 45 * (4 * Nat.log 2 M + 7) := by
    have h1 : By.card ≤ I0.card * I2.card * I1.card * I0.card * I1.card * (dyadicLadder (k 5)).card :=
      card_mkBox_le _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1
    have h2 := hD_le 5; omega
  have hBc_card : Bc.card ≤ 45 * (4 * Nat.log 2 M + 7) := by
    have h1 : Bc.card ≤ I1.card * (dyadicLadder (k 1)).card * I1.card * I0.card * I2.card * I0.card :=
      card_mkBox_le _ _ _ _ _ _
    rw [card_I0, card_I1, card_I2] at h1
    have h2 := hD_le 1; omega
  have hI_card : I.card ≤ 920 * Nat.log 2 M + 1610 := by
    have u1 := Finset.card_union_le (Ba ∪ Bb ∪ Bz ∪ Bx ∪ By) Bc
    have u2 := Finset.card_union_le (Ba ∪ Bb ∪ Bz ∪ Bx) By
    have u3 := Finset.card_union_le (Ba ∪ Bb ∪ Bz) Bx
    have u4 := Finset.card_union_le (Ba ∪ Bb) Bz
    have u5 := Finset.card_union_le Ba Bb
    change (Ba ∪ Bb ∪ Bz ∪ Bx ∪ By ∪ Bc).card ≤ 920 * Nat.log 2 M + 1610
    omega
  exact ⟨I.image (evalHex t), hravel, hcard_img.trans hI_card⟩

/-- Any group containing a nontrivial Heisenberg hexagon is not diffuse. -/
theorem heisenbergHexagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : IsHeisenbergHexagon s m) :
    ¬ Diffuse H := by
  intro hdiff
  have htf := diffuse_torsionFree hdiff
  have hstep : ∀ j : ZMod 6, s j = 1 → s (j - 1) = 1 := by
    intro j hj
    have hpow : s (j - 1) ^ m (j - 1) = 1 := by
      have hc := h.comm_dist2 (j - 1)
      rw [show (j - 1) + 1 = j by ring, hj] at hc
      simpa using hc.symm
    exact htf (s (j - 1)) (m (j - 1)) (h.exp_ne_zero (j - 1)) hpow
  have hall_ne : ∀ i : ZMod 6, s i ≠ 1 := by
    intro i hi
    have hnat : ∀ k : ℕ, s (i - (k : ZMod 6)) = 1 := by
      intro k
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        have hsub : i - ((k + 1 : ℕ) : ZMod 6) = (i - (k : ZMod 6)) - 1 := by
          push_cast; ring
        rw [hsub]
        exact hstep _ ih
    rcases h.nontrivial with ⟨j, hj⟩
    apply hj
    have hval := hnat (i - j).val
    rw [ZMod.natCast_zmod_val, sub_sub_cancel] at hval
    exact hval
  have hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1 := fun i n hn hpow =>
    hall_ne i (htf (s i) n hn hpow)
  rcases heisenbergHexagon_exists_ravel h hinf with ⟨A, hA, _⟩
  exact not_diffuse_of_isRavel hA hdiff

end HigherRank.Proof
end
