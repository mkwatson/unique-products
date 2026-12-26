module

public import Order.HigherRank.Octagon.Generalization
public import Mathlib.Tactic.Ring

/-!
# Midpoint ravels, Heisenberg bending, and step-3 zero-drift Borel bending

Establishes the midpoint characterization of `Collision.IsRavel`, bi-invariance of midpoint
triples, step-2 Heisenberg bending, step-3 zero-drift Borel bending (both forward and reversed
factor orders), and the power-conjugation formulas driving both sixth-power scaling and the
distortion barrier.
-/

@[expose] public section

namespace Collision.HexGen.Proof

/-! ### Midpoint characterization of ravels -/

/-- A midpoint witness `x * y⁻¹ * x = z` with `y, z ∈ A` and `y ≠ x` prevents `x` from being
extremal in `A`. -/
lemma not_isExtremal_of_midpoint {H : Type*} [Group H] {A : Finset H} {x y z : H}
    (hy : y ∈ A) (hz : z ∈ A) (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    ¬ Collision.IsExtremal A x := by
  rintro ⟨_, hext⟩
  have hg : y * x⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  rcases hext (y * x⁻¹) hg with h1 | h2
  · apply h1
    simpa [mul_assoc] using hy
  · apply h2
    have : (y * x⁻¹)⁻¹ * x = z := by simpa [mul_inv_rev, mul_assoc] using hmid
    rw [this]
    exact hz

/-- If every element of a finite nonempty index set `I` has midpoint partners under `Φ : α → H`,
then the image `I.image Φ` is a `Collision.IsRavel` of cardinality at most `I.card`. -/
lemma isRavel_image_of_midpoints {α H : Type*} [Group H] [DecidableEq H]
    (I : Finset α) (hne : I.Nonempty) (Φ : α → H)
    (hcov : ∀ x ∈ I, ∃ xp ∈ I, ∃ xm ∈ I, Φ xp ≠ Φ x ∧ Φ x * (Φ xp)⁻¹ * Φ x = Φ xm) :
    Collision.IsRavel (I.image Φ) ∧ (I.image Φ).card ≤ I.card := by
  refine ⟨Collision.isRavel_iff_no_isExtremal.mpr ⟨hne.image Φ, ?_⟩, Finset.card_image_le⟩
  intro a ha
  rcases Finset.mem_image.mp ha.1 with ⟨x, hx, rfl⟩
  rcases hcov x hx with ⟨xp, hxp, xm, hxm, hne', hmid⟩
  exact not_isExtremal_of_midpoint (Finset.mem_image_of_mem Φ hxp)
    (Finset.mem_image_of_mem Φ hxm) hne' hmid ha

/-- Any group containing a ravel is not diffuse. -/
lemma not_diffuse_of_isRavel {H : Type*} [Group H] {A : Finset H} (hA : Collision.IsRavel A) :
    ¬ Collision.Diffuse H :=
  fun hd => (Collision.diffuse_iff_forall_not_isRavel.mp hd) A hA

/-- In a diffuse group, any element with a nonzero trivial power equals `1`. -/
lemma eq_one_of_zpow_eq_one_of_diffuse {H : Type*} [Group H] [Collision.Diffuse H]
    {g : H} {n : ℤ} (hn : n ≠ 0) (hgn : g ^ n = 1) : g = 1 := by
  have hkpos : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hgk : g ^ n.natAbs = 1 := by
    cases n with
    | ofNat m => simpa using hgn
    | negSucc m =>
      have : (g ^ (m + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using hgn
      simpa using inv_eq_one.mp this
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hkpos (Commute.one_right g)
    (by simpa [one_pow] using hgk)

/-- The midpoint relation is invariant under simultaneous left and right multiplication. -/
lemma midpoint_sandwich {H : Type*} [Group H] (L R x y z : H)
    (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    L * y * R ≠ L * x * R ∧
      (L * x * R) * (L * y * R)⁻¹ * (L * x * R) = L * z * R := by
  constructor
  · intro h
    exact hne (mul_left_cancel (mul_right_cancel h))
  · calc
      (L * x * R) * (L * y * R)⁻¹ * (L * x * R)
          = L * (x * y⁻¹ * x) * R := by simp [mul_inv_rev, mul_assoc]
      _ = L * z * R := by rw [hmid]

/-- A linear step `w^r ↦ w^(r ± d)` inside any contiguous middle position `L * w^r * R`. -/
lemma midpoint_middle_zpow {H : Type*} [Group H] (L R w : H) (r d : ℤ) (hd : w ^ d ≠ 1) :
    L * w ^ (r + d) * R ≠ L * w ^ r * R ∧
      (L * w ^ r * R) * (L * w ^ (r + d) * R)⁻¹ * (L * w ^ r * R) = L * w ^ (r - d) * R := by
  apply midpoint_sandwich
  · intro h
    apply hd
    rw [zpow_add] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  · rw [← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    ring

/-- Taking inverses preserves the midpoint relation `x * y⁻¹ * x = z`. -/
lemma midpoint_inv {H : Type*} [Group H] {x y z : H}
    (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    y⁻¹ ≠ x⁻¹ ∧ x⁻¹ * (y⁻¹)⁻¹ * x⁻¹ = z⁻¹ := by
  refine ⟨fun h => hne (inv_injective h), ?_⟩
  have h := congrArg Inv.inv hmid
  simpa [mul_inv_rev, mul_assoc] using h

/-! ### Step-2 Heisenberg bending -/

/-- Swapping the arguments of a commutator inverts the commutator. -/
lemma commutator_swap {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    v * u * v⁻¹ * u⁻¹ = w ^ (-e) := by
  have hinv := congrArg Inv.inv hcomm
  simpa [mul_inv_rev, mul_assoc, zpow_neg] using hinv

/-- Rewriting a conjugation relation `v * w * v⁻¹ = w * z ^ e` as a commutator `[v, w] = z ^ e`
when `w` and `z` commute. -/
lemma comm_of_conj_mul_zpow {H : Type*} [Group H] {v w z : H} {e : ℤ}
    (hwz : Commute w z) (hconj : v * w * v⁻¹ = w * z ^ e) :
    v * w * v⁻¹ * w⁻¹ = z ^ e := by
  calc
    v * w * v⁻¹ * w⁻¹ = (w * z ^ e) * w⁻¹ := by rw [hconj]
    _ = z ^ e * w * w⁻¹ := by rw [(hwz.zpow_right e).eq]
    _ = z ^ e := by simp [mul_assoc]

private lemma heisenberg_uv_eq {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    u * v = w ^ e * v * u := by
  calc
    u * v = (u * v * u⁻¹ * v⁻¹) * v * u := by simp [mul_assoc]
    _ = w ^ e * v * u := by rw [hcomm]

private lemma heisenberg_inv_v_inv_u {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    v⁻¹ * u⁻¹ = u⁻¹ * v⁻¹ * w ^ (-e) := by
  have h := congrArg Inv.inv (heisenberg_uv_eq hcomm)
  simpa [mul_inv_rev, mul_assoc, zpow_neg] using h

private lemma heisenberg_v_inv_u {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hvw : Commute v w) (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    v * u⁻¹ = u⁻¹ * v * w ^ e := by
  have huv := heisenberg_uv_eq hcomm
  calc
    v * u⁻¹ = u⁻¹ * (u * v) * u⁻¹ := by simp
    _ = u⁻¹ * (w ^ e * v * u) * u⁻¹ := by rw [huv]
    _ = u⁻¹ * (w ^ e * v) := by simp [mul_assoc]
    _ = u⁻¹ * (v * w ^ e) := by rw [(hvw.zpow_right e).eq]
    _ = u⁻¹ * v * w ^ e := by simp [mul_assoc]

/-- **Heisenberg Bending.** In a discrete Heisenberg triple `[u, v] = w^(2k)` with
`[u, w] = [v, w] = 1` and `w^(2k) ≠ 1`, stepping `(p, q)` by `±(1, ε)` bends the central coordinate
from `r` to `r - ε * k`. -/
theorem heisenberg_bending {H : Type*} [Group H] {u v w : H} {k : ℤ}
    (huw : Commute u w) (hvw : Commute v w)
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ (2 * k))
    (hwk : w ^ (2 * k) ≠ 1)
    (p q r ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k) ≠ u ^ p * v ^ q * w ^ r ∧
      (u ^ p * v ^ q * w ^ r) * (u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k))⁻¹ *
        (u ^ p * v ^ q * w ^ r) =
        u ^ (p - 1) * v ^ (q - ε) * w ^ (r - ε * k) := by
  constructor
  · intro heq
    have heq' : u ^ p * (u * v ^ ε * v ^ q) * w ^ (r - ε * k) =
        u ^ p * (w ^ (ε * k) * v ^ q) * w ^ (r - ε * k) := by
      have h1 : u ^ (p + 1) = u ^ p * u := by rw [zpow_add, zpow_one]
      have h2 : v ^ (q + ε) = v ^ ε * v ^ q := by rw [add_comm, zpow_add]
      have h3 : w ^ r = w ^ (ε * k) * w ^ (r - ε * k) := by rw [← zpow_add]; ring_nf
      have h4 : v ^ q * w ^ (ε * k) = w ^ (ε * k) * v ^ q := (hvw.zpow_zpow q (ε * k)).eq
      calc
        u ^ p * (u * v ^ ε * v ^ q) * w ^ (r - ε * k)
            = u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k) := by rw [h1, h2]; simp [mul_assoc]
        _ = u ^ p * v ^ q * w ^ r := heq
        _ = u ^ p * (v ^ q * w ^ (ε * k)) * w ^ (r - ε * k) := by rw [h3]; simp [mul_assoc]
        _ = u ^ p * (w ^ (ε * k) * v ^ q) * w ^ (r - ε * k) := by rw [h4]
    have hcancel : u * v ^ ε = w ^ (ε * k) :=
      mul_right_cancel (mul_left_cancel (mul_right_cancel heq'))
    have huv : u * v = v * u := by
      apply mul_right_cancel (b := v ^ ε)
      calc
        u * v * v ^ ε = u * (v ^ ε * v) := by
          rw [mul_assoc, (Commute.zpow_self v ε).symm.eq]
        _ = (u * v ^ ε) * v := by rw [mul_assoc]
        _ = w ^ (ε * k) * v := by rw [hcancel]
        _ = v * w ^ (ε * k) := (hvw.zpow_right (ε * k)).symm.eq
        _ = v * (u * v ^ ε) := by rw [hcancel]
        _ = v * u * v ^ ε := by rw [mul_assoc]
    apply hwk
    rw [← hcomm, huv]
    simp [mul_assoc]
  · have hcu' : ∀ (a b : ℤ) (z : H), w ^ a * (u ^ b * z) = u ^ b * (w ^ a * z) := fun a b z => by
      rw [← mul_assoc, (huw.zpow_zpow b a).symm.eq, mul_assoc]
    have hcv' : ∀ (a b : ℤ) (z : H), w ^ a * (v ^ b * z) = v ^ b * (w ^ a * z) := fun a b z => by
      rw [← mul_assoc, (hvw.zpow_zpow b a).symm.eq, mul_assoc]
    have hpull : (u ^ p * v ^ q * w ^ r) * (u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k))⁻¹ *
        (u ^ p * v ^ q * w ^ r) =
        (u ^ p * v ^ (-ε) * u⁻¹ * v ^ q) * w ^ (r + ε * k) := by
      have hw1 : w ^ r * w ^ (-(r - ε * k)) = w ^ (ε * k) := by
        rw [← zpow_add]; congr 1; ring
      have hw2 : w ^ (ε * k) * w ^ r = w ^ (r + ε * k) := by
        rw [← zpow_add]; congr 1; ring
      have hv1 : v ^ q * v ^ (-(q + ε)) = v ^ (-ε) := by
        rw [← zpow_add]; congr 1; ring
      have hu1 : u ^ (-(p + 1)) * u ^ p = u⁻¹ := by
        rw [← zpow_add, show -(p + 1) + p = -1 by ring, zpow_neg_one]
      calc
        (u ^ p * v ^ q * w ^ r) * (u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k))⁻¹ *
            (u ^ p * v ^ q * w ^ r)
            = u ^ p * v ^ q * (w ^ r * w ^ (-(r - ε * k))) *
              v ^ (-(q + ε)) * u ^ (-(p + 1)) * u ^ p * v ^ q * w ^ r := by
                simp only [mul_inv_rev, ← zpow_neg, mul_assoc]
        _ = u ^ p * v ^ q * w ^ (ε * k) *
              v ^ (-(q + ε)) * u ^ (-(p + 1)) * u ^ p * v ^ q * w ^ r := by rw [hw1]
        _ = u ^ p * v ^ q * v ^ (-(q + ε)) * u ^ (-(p + 1)) * u ^ p * v ^ q *
              (w ^ (ε * k) * w ^ r) := by
                simp only [mul_assoc, hcv', hcu']
        _ = u ^ p * (v ^ q * v ^ (-(q + ε))) * (u ^ (-(p + 1)) * u ^ p) * v ^ q *
              w ^ (r + ε * k) := by rw [hw2]; simp only [mul_assoc]
        _ = (u ^ p * v ^ (-ε) * u⁻¹ * v ^ q) * w ^ (r + ε * k) := by rw [hv1, hu1]
    rw [hpull]
    rcases hε with rfl | rfl
    · have hswap := heisenberg_inv_v_inv_u hcomm
      have hu' : u ^ p * u⁻¹ = u ^ (p - 1) := by rw [zpow_sub_one]
      have hv' : v⁻¹ * v ^ q = v ^ (q - 1) := by
        rw [← zpow_neg_one, ← zpow_add]; congr 1; ring
      have hw' : w ^ (-(2 * k)) * w ^ (r + 1 * k) = w ^ (r - 1 * k) := by
        rw [← zpow_add]; congr 1; ring
      calc
        u ^ p * v ^ (-1 : ℤ) * u⁻¹ * v ^ q * w ^ (r + 1 * k)
            = u ^ p * (v⁻¹ * u⁻¹) * v ^ q * w ^ (r + 1 * k) := by
              rw [zpow_neg_one, mul_assoc (u ^ p)]
        _ = u ^ p * (u⁻¹ * v⁻¹ * w ^ (-(2 * k))) * v ^ q * w ^ (r + 1 * k) := by rw [hswap]
        _ = (u ^ p * u⁻¹) * (v⁻¹ * v ^ q) * (w ^ (-(2 * k)) * w ^ (r + 1 * k)) := by
              simp only [mul_assoc, hcv']
        _ = u ^ (p - 1) * v ^ (q - 1) * w ^ (r - 1 * k) := by rw [hu', hv', hw']
    · have hswap := heisenberg_v_inv_u hvw hcomm
      have hu' : u ^ p * u⁻¹ = u ^ (p - 1) := by rw [zpow_sub_one]
      have hv' : v * v ^ q = v ^ (q - (-1)) := by
        rw [show v * v ^ q = v ^ (1 : ℤ) * v ^ q by rw [zpow_one], ← zpow_add]
        congr 1; ring
      have hw' : w ^ (2 * k) * w ^ (r + (-1) * k) = w ^ (r - (-1) * k) := by
        rw [← zpow_add]; congr 1; ring
      calc
        u ^ p * v ^ (-(-1 : ℤ)) * u⁻¹ * v ^ q * w ^ (r + (-1) * k)
            = u ^ p * (v * u⁻¹) * v ^ q * w ^ (r + (-1) * k) := by
              rw [neg_neg, zpow_one, mul_assoc (u ^ p)]
        _ = u ^ p * (u⁻¹ * v * w ^ (2 * k)) * v ^ q * w ^ (r + (-1) * k) := by rw [hswap]
        _ = (u ^ p * u⁻¹) * (v * v ^ q) * (w ^ (2 * k) * w ^ (r + (-1) * k)) := by
              simp only [mul_assoc, hcv']
        _ = u ^ (p - 1) * v ^ (q - (-1)) * w ^ (r - (-1) * k) := by rw [hu', hv', hw']

/-! ### Step-3 zero-drift Borel bending -/

private lemma conj_zpow_of_mul_zpow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvw : v * w * v⁻¹ = w * z ^ γ) (m : ℤ) :
    v * w ^ m * v⁻¹ = w ^ m * z ^ (m * γ) := by
  have h1 : v * w ^ m * v⁻¹ = (v * w * v⁻¹) ^ m := conj_zpow.symm
  rw [h1, hvw, (hwz.zpow_right γ).mul_zpow, ← zpow_mul, mul_comm γ m]

private lemma inv_conj_w {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) :
    v⁻¹ * w * v = w * z ^ (-γ) := by
  calc
    v⁻¹ * w * v = v⁻¹ * (w * z ^ γ) * z ^ (-γ) * v := by
      simp only [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = v⁻¹ * (v * w * v⁻¹) * z ^ (-γ) * v := by rw [hvw]
    _ = w * v⁻¹ * z ^ (-γ) * v := by simp [mul_assoc]
    _ = w * (z ^ (-γ) * v⁻¹) * v := by
      rw [mul_assoc w, (hvz.inv_left.zpow_right (-γ)).eq]
    _ = w * z ^ (-γ) := by simp [mul_assoc]

private lemma inv_conj_w_zpow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) (m : ℤ) :
    v⁻¹ * w ^ m * v = w ^ m * z ^ (-(m * γ)) := by
  have h1 : v⁻¹ * w ^ m * v = (v⁻¹ * w * v) ^ m := by
    simpa [inv_inv] using (conj_zpow (a := v⁻¹) (b := w) (i := m)).symm
  rw [h1, inv_conj_w hvz hvw, (hwz.zpow_right (-γ)).mul_zpow, ← zpow_mul]
  congr 2; ring

private lemma inv_conj_u {H : Type*} [Group H] {u w z v : H} {k β γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ)
    (hvu : v * u * v⁻¹ = u * w ^ (2 * k) * z ^ β)
    (hzd : 2 * β = (2 * k) * γ) :
    v⁻¹ * u * v = u * w ^ (-(2 * k)) * z ^ β := by
  have hβ : β = k * γ := by linarith
  have hconj : v * (u * w ^ (-(2 * k)) * z ^ β) * v⁻¹ = u := by
    have h1 : v * (u * w ^ (-(2 * k)) * z ^ β) * v⁻¹ =
        (v * u * v⁻¹) * (v * w ^ (-(2 * k)) * v⁻¹) * (v * z ^ β * v⁻¹) := by
      simp [mul_assoc]
    rw [h1, hvu, conj_zpow_of_mul_zpow hwz hvw (-(2 * k))]
    have hzfix : v * z ^ β * v⁻¹ = z ^ β := by
      rw [(hvz.zpow_right β).eq]; simp
    rw [hzfix]
    have hzw : z ^ β * w ^ (-(2 * k)) = w ^ (-(2 * k)) * z ^ β :=
      (hwz.zpow_zpow (-(2 * k)) β).symm.eq
    calc
      u * w ^ (2 * k) * z ^ β * (w ^ (-(2 * k)) * z ^ (-(2 * k) * γ)) * z ^ β
          = u * w ^ (2 * k) * (z ^ β * w ^ (-(2 * k))) * z ^ (-(2 * k) * γ) * z ^ β := by
              simp only [mul_assoc]
      _ = u * (w ^ (2 * k) * w ^ (-(2 * k))) * (z ^ β * z ^ (-(2 * k) * γ) * z ^ β) := by
              rw [hzw]; simp only [mul_assoc]
      _ = u * 1 * z ^ (β + -(2 * k) * γ + β) := by
              rw [← zpow_add, add_neg_cancel, zpow_zero, ← zpow_add, ← zpow_add]
      _ = u := by
              rw [show β + -(2 * k) * γ + β = 0 by linarith, zpow_zero, mul_one, mul_one]
  calc
    v⁻¹ * u * v = v⁻¹ * (v * (u * w ^ (-(2 * k)) * z ^ β) * v⁻¹) * v := by rw [hconj]
    _ = u * w ^ (-(2 * k)) * z ^ β := by simp [mul_assoc]

/-- **Lemma 1 (Step-3 Zero-Drift Borel Bending).** In a step-3 Borel block with
`v w v⁻¹ = w z^γ`, `v u v⁻¹ = u w^(2k) z^β`, zero-drift relation `2β = (2k)γ`, and `w^(2k) ≠ 1`,
bending `w^(-εk) → 1` shifts `(u^a, v^d) ↦ (u^(a±1), v^(d±ε))` while leaving `z^c` unchanged. -/
theorem step3_bending {H : Type*} [Group H] {u w z v : H} {k β γ : ℤ}
    (huw : Commute u w) (huz : Commute u z) (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ)
    (hvu : v * u * v⁻¹ = u * w ^ (2 * k) * z ^ β)
    (hzd : 2 * β = (2 * k) * γ)
    (hw2k : w ^ (2 * k) ≠ 1)
    (a c d ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    u ^ (a + 1) * z ^ c * v ^ (d + ε) ≠ u ^ a * w ^ (-ε * k) * z ^ c * v ^ d ∧
      (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) *
        (u ^ (a + 1) * z ^ c * v ^ (d + ε))⁻¹ *
        (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) =
        u ^ (a - 1) * z ^ c * v ^ (d - ε) := by
  have hβ : β = k * γ := by linarith
  constructor
  · intro heq
    have hzc_v : z ^ c * v ^ d = v ^ d * z ^ c := (hvz.zpow_zpow d c).symm.eq
    have hzc_ve : v ^ (d + ε) * z ^ c = z ^ c * v ^ (d + ε) := (hvz.zpow_zpow (d + ε) c).eq
    have h1 : u ^ a * (u * v ^ ε) * v ^ d * z ^ c = u ^ a * w ^ (-ε * k) * v ^ d * z ^ c := by
      calc
        u ^ a * (u * v ^ ε) * v ^ d * z ^ c
            = u ^ (a + 1) * (v ^ (d + ε) * z ^ c) := by
                rw [zpow_add, zpow_one, add_comm d ε, zpow_add]; simp only [mul_assoc]
        _ = u ^ (a + 1) * z ^ c * v ^ (d + ε) := by rw [hzc_ve]; simp only [mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * z ^ c * v ^ d := heq
        _ = u ^ a * w ^ (-ε * k) * (z ^ c * v ^ d) := by simp only [mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * v ^ d * z ^ c := by rw [hzc_v]; simp only [mul_assoc]
    have hcancel : u * v ^ ε = w ^ (-ε * k) :=
      mul_left_cancel (mul_right_cancel (mul_right_cancel h1))
    have hve : v ^ ε = u⁻¹ * w ^ (-ε * k) := by
      calc
        v ^ ε = u⁻¹ * (u * v ^ ε) := by simp
        _ = u⁻¹ * w ^ (-ε * k) := by rw [hcancel]
    have hcomm_ve_w : Commute (v ^ ε) w := by
      rw [hve]
      exact huw.inv_left.mul_left (Commute.zpow_left rfl (-ε * k))
    have hcomm_ve_u : Commute (v ^ ε) u := by
      rw [hve]
      exact (Commute.inv_left rfl).mul_left (huw.symm.zpow_left (-ε * k))
    have hcomm_v_w : Commute v w := by
      rcases hε with rfl | rfl
      · simpa using hcomm_ve_w
      · simpa using hcomm_ve_w.inv_left
    have hcomm_v_u : Commute v u := by
      rcases hε with rfl | rfl
      · simpa using hcomm_ve_u
      · simpa using hcomm_ve_u.inv_left
    have hzg : z ^ γ = 1 := by
      have hvw1 : v * w * v⁻¹ = w := by rw [hcomm_v_w.eq]; simp
      rw [hvw1] at hvw
      exact mul_left_cancel (hvw.symm.trans (mul_one w).symm)
    have hzb : z ^ β = 1 := by
      rw [hβ, mul_comm k γ, zpow_mul, hzg, one_zpow]
    have hvu1 : v * u * v⁻¹ = u := by rw [hcomm_v_u.eq]; simp
    rw [hvu1, hzb, mul_one] at hvu
    exact hw2k (mul_left_cancel (hvu.symm.trans (mul_one u).symm))
  · have hcz_u : ∀ m n : ℤ, z ^ m * u ^ n = u ^ n * z ^ m := fun m n =>
      (huz.zpow_zpow n m).symm.eq
    have hcz_w : ∀ m n : ℤ, z ^ m * w ^ n = w ^ n * z ^ m := fun m n =>
      (hwz.zpow_zpow n m).symm.eq
    have hcz_v : ∀ m n : ℤ, z ^ m * v ^ n = v ^ n * z ^ m := fun m n =>
      (hvz.zpow_zpow n m).symm.eq
    have hcw_u : ∀ m n : ℤ, w ^ m * u ^ n = u ^ n * w ^ m := fun m n =>
      (huw.zpow_zpow n m).symm.eq
    -- Pull `z^c` to the right and cancel `v^d` and `u^a` in the middle.
    have hpull : (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) *
        (u ^ (a + 1) * z ^ c * v ^ (d + ε))⁻¹ *
        (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) =
        u ^ a * w ^ (-ε * k) * (v ^ (-ε) * u⁻¹ * v ^ ε) *
          (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) * z ^ c * v ^ (d - ε) := by
      have hv1 : v ^ d * v ^ (-(d + ε)) = v ^ (-ε) := by rw [← zpow_add]; congr 1; ring
      have hv2 : v ^ (-ε) * v ^ d = v ^ (d - ε) := by rw [← zpow_add]; congr 1; ring
      have hu1 : u ^ (-(a + 1)) * u ^ a = u⁻¹ := by
        rw [← zpow_add, show -(a + 1) + a = -1 by ring, zpow_neg_one]
      have hz1 : z ^ c * z ^ (-c) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      have hvv : v ^ ε * v ^ (-ε) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      have hmid_step :
          u ^ a * w ^ (-ε * k) * z ^ c * v ^ d *
            (v ^ (-(d + ε)) * z ^ (-c) * u ^ (-(a + 1))) *
            (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) =
          u ^ a * w ^ (-ε * k) * v ^ (-ε) * u⁻¹ * w ^ (-ε * k) * z ^ c * v ^ d := by
        calc
          u ^ a * w ^ (-ε * k) * z ^ c * v ^ d *
              (v ^ (-(d + ε)) * z ^ (-c) * u ^ (-(a + 1))) *
              (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d)
              = u ^ a * w ^ (-ε * k) * z ^ c * (v ^ d * v ^ (-(d + ε))) * z ^ (-c) *
                (u ^ (-(a + 1)) * u ^ a) * w ^ (-ε * k) * z ^ c * v ^ d := by
                  simp only [mul_assoc]
          _ = u ^ a * w ^ (-ε * k) * (z ^ c * v ^ (-ε)) * z ^ (-c) * u⁻¹ *
                w ^ (-ε * k) * z ^ c * v ^ d := by rw [hv1, hu1]; simp only [mul_assoc]
          _ = u ^ a * w ^ (-ε * k) * v ^ (-ε) * (z ^ c * z ^ (-c)) * u⁻¹ *
                w ^ (-ε * k) * z ^ c * v ^ d := by rw [hcz_v]; simp only [mul_assoc]
          _ = u ^ a * w ^ (-ε * k) * v ^ (-ε) * u⁻¹ * w ^ (-ε * k) * z ^ c * v ^ d := by
                rw [hz1, mul_one]
      have hins : v ^ (-ε) * u⁻¹ * w ^ (-ε * k) * z ^ c * v ^ d =
          (v ^ (-ε) * u⁻¹ * v ^ ε) * (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) *
            (v ^ (-ε) * z ^ c) * v ^ d := by
        calc
          v ^ (-ε) * u⁻¹ * w ^ (-ε * k) * z ^ c * v ^ d
              = v ^ (-ε) * u⁻¹ * (v ^ ε * v ^ (-ε)) * w ^ (-ε * k) * (v ^ ε * v ^ (-ε)) *
                  z ^ c * v ^ d := by rw [hvv, mul_one, mul_one]
          _ = (v ^ (-ε) * u⁻¹ * v ^ ε) * (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) *
                (v ^ (-ε) * z ^ c) * v ^ d := by simp only [mul_assoc]
      calc
        (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) *
            (u ^ (a + 1) * z ^ c * v ^ (d + ε))⁻¹ *
            (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d)
            = u ^ a * w ^ (-ε * k) * z ^ c * v ^ d *
              (v ^ (-(d + ε)) * z ^ (-c) * u ^ (-(a + 1))) *
              (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) := by
                simp only [mul_inv_rev, ← zpow_neg, mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * (v ^ (-ε) * u⁻¹ * w ^ (-ε * k) * z ^ c * v ^ d) := by
              rw [hmid_step]; simp only [mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * ((v ^ (-ε) * u⁻¹ * v ^ ε) *
              (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) * (v ^ (-ε) * z ^ c) * v ^ d) := by rw [hins]
        _ = u ^ a * w ^ (-ε * k) * (v ^ (-ε) * u⁻¹ * v ^ ε) *
              (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) * z ^ c * v ^ (d - ε) := by
              rw [← hcz_v, ← hv2]; simp only [mul_assoc]
    rw [hpull]
    have hcz_u_inv : ∀ m : ℤ, z ^ m * u⁻¹ = u⁻¹ * z ^ m := fun m => by
      simpa [zpow_neg_one] using hcz_u m (-1)
    have hcw_u_inv : ∀ m : ℤ, w ^ m * u⁻¹ = u⁻¹ * w ^ m := fun m => by
      simpa [zpow_neg_one] using hcw_u m (-1)
    rcases hε with rfl | rfl
    · have hu_conj : v ^ (-1 : ℤ) * u⁻¹ * v ^ (1 : ℤ) = u⁻¹ * w ^ (2 * k) * z ^ (-β) := by
        have hinv := congrArg Inv.inv (inv_conj_u hwz hvz hvw hvu hzd)
        have h1 : v⁻¹ * u⁻¹ * v = z ^ (-β) * w ^ (2 * k) * u⁻¹ := by
          simpa [mul_inv_rev, mul_assoc, ← zpow_neg] using hinv
        calc
          v ^ (-1 : ℤ) * u⁻¹ * v ^ (1 : ℤ) = v⁻¹ * u⁻¹ * v := by rw [zpow_neg_one, zpow_one]
          _ = z ^ (-β) * w ^ (2 * k) * u⁻¹ := h1
          _ = w ^ (2 * k) * (z ^ (-β) * u⁻¹) := by rw [hcz_w, mul_assoc]
          _ = (w ^ (2 * k) * u⁻¹) * z ^ (-β) := by rw [hcz_u_inv, mul_assoc]
          _ = u⁻¹ * w ^ (2 * k) * z ^ (-β) := by rw [hcw_u_inv]
      have hw_conj : v ^ (-1 : ℤ) * w ^ (-(1 : ℤ) * k) * v ^ (1 : ℤ) =
          w ^ (-k) * z ^ β := by
        rw [zpow_neg_one, zpow_one, neg_one_mul, inv_conj_w_zpow hwz hvz hvw (-k)]
        congr 2; linarith
      rw [hu_conj, hw_conj, neg_one_mul]
      have hw_cancel : w ^ (-k) * w ^ (2 * k) * w ^ (-k) = 1 := by
        rw [← zpow_add, ← zpow_add, show -k + 2 * k + -k = 0 by ring, zpow_zero]
      have hz_cancel : z ^ (-β) * z ^ β = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
      have hu_sub : u ^ a * u⁻¹ = u ^ (a - 1) := by rw [zpow_sub_one]
      calc
        u ^ a * w ^ (-k) * (u⁻¹ * w ^ (2 * k) * z ^ (-β)) * (w ^ (-k) * z ^ β) * z ^ c *
            v ^ (d - 1)
            = u ^ a * (w ^ (-k) * u⁻¹) * w ^ (2 * k) * (z ^ (-β) * w ^ (-k)) * z ^ β * z ^ c *
              v ^ (d - 1) := by simp only [mul_assoc]
        _ = (u ^ a * u⁻¹) * (w ^ (-k) * w ^ (2 * k) * w ^ (-k)) * (z ^ (-β) * z ^ β) * z ^ c *
              v ^ (d - 1) := by
              rw [hcw_u_inv, hcz_w]; simp only [mul_assoc]
        _ = u ^ (a - 1) * z ^ c * v ^ (d - 1) := by
              rw [hu_sub, hw_cancel, hz_cancel, mul_one, mul_one]
    · have hu_conj : v ^ (-(-1 : ℤ)) * u⁻¹ * v ^ (-1 : ℤ) = u⁻¹ * w ^ (-(2 * k)) * z ^ (-β) := by
        have hinv := congrArg Inv.inv hvu
        have h1 : v * u⁻¹ * v⁻¹ = z ^ (-β) * w ^ (-(2 * k)) * u⁻¹ := by
          simpa [mul_inv_rev, mul_assoc, ← zpow_neg] using hinv
        calc
          v ^ (-(-1 : ℤ)) * u⁻¹ * v ^ (-1 : ℤ) = v * u⁻¹ * v⁻¹ := by
            rw [neg_neg, zpow_one, zpow_neg_one]
          _ = z ^ (-β) * w ^ (-(2 * k)) * u⁻¹ := h1
          _ = w ^ (-(2 * k)) * (z ^ (-β) * u⁻¹) := by rw [hcz_w, mul_assoc]
          _ = (w ^ (-(2 * k)) * u⁻¹) * z ^ (-β) := by rw [hcz_u_inv, mul_assoc]
          _ = u⁻¹ * w ^ (-(2 * k)) * z ^ (-β) := by rw [hcw_u_inv]
      have hw_conj : v ^ (-(-1 : ℤ)) * w ^ (-(-1 : ℤ) * k) * v ^ (-1 : ℤ) =
          w ^ k * z ^ β := by
        have h1 : v ^ (-(-1 : ℤ)) * w ^ (-(-1 : ℤ) * k) * v ^ (-1 : ℤ) = v * w ^ k * v⁻¹ := by
          rw [neg_neg, zpow_one, one_mul, zpow_neg_one]
        rw [h1, conj_zpow_of_mul_zpow hwz hvw k, hβ]
      rw [hu_conj, hw_conj, neg_neg, one_mul]
      have hw_cancel : w ^ k * w ^ (-(2 * k)) * w ^ k = 1 := by
        rw [← zpow_add, ← zpow_add, show k + -(2 * k) + k = 0 by ring, zpow_zero]
      have hz_cancel : z ^ (-β) * z ^ β = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
      have hu_sub : u ^ a * u⁻¹ = u ^ (a - 1) := by rw [zpow_sub_one]
      calc
        u ^ a * w ^ k * (u⁻¹ * w ^ (-(2 * k)) * z ^ (-β)) * (w ^ k * z ^ β) * z ^ c *
            v ^ (d - -1)
            = u ^ a * (w ^ k * u⁻¹) * w ^ (-(2 * k)) * (z ^ (-β) * w ^ k) * z ^ β * z ^ c *
              v ^ (d - -1) := by simp only [mul_assoc]
        _ = (u ^ a * u⁻¹) * (w ^ k * w ^ (-(2 * k)) * w ^ k) * (z ^ (-β) * z ^ β) * z ^ c *
              v ^ (d - -1) := by
              rw [hcw_u_inv, hcz_w]; simp only [mul_assoc]
        _ = u ^ (a - 1) * z ^ c * v ^ (d - -1) := by
              rw [hu_sub, hw_cancel, hz_cancel, mul_one, mul_one]

/-- Reversed-order step-3 zero-drift Borel bending (obtained by applying inversion to
`step3_bending`): on `v^d * z^c * w^(-εk) * u^a`, bending `w^(-εk) → 1` shifts
`(v^d, u^a) ↦ (v^(d±ε), u^(a∓1))` while leaving `z^c` unchanged. -/
theorem step3_bending_rev {H : Type*} [Group H] {u w z v : H} {k β γ : ℤ}
    (huw : Commute u w) (huz : Commute u z) (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ)
    (hvu : v * u * v⁻¹ = u * w ^ (2 * k) * z ^ β)
    (hzd : 2 * β = (2 * k) * γ)
    (hw2k : w ^ (2 * k) ≠ 1)
    (a c d ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    v ^ (d + ε) * z ^ c * u ^ (a - 1) ≠ v ^ d * z ^ c * w ^ (-ε * k) * u ^ a ∧
      (v ^ d * z ^ c * w ^ (-ε * k) * u ^ a) *
        (v ^ (d + ε) * z ^ c * u ^ (a - 1))⁻¹ *
        (v ^ d * z ^ c * w ^ (-ε * k) * u ^ a) =
        v ^ (d - ε) * z ^ c * u ^ (a + 1) := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  obtain ⟨hne, hmid⟩ :=
    midpoint_inv
      (step3_bending huw huz hwz hvz hvw hvu hzd hw2k (-a) (-c) (-d) (-ε) hε').1
      (step3_bending huw huz hwz hvz hvw hvu hzd hw2k (-a) (-c) (-d) (-ε) hε').2
  have hinv_M : (u ^ (-a) * w ^ (-(-ε) * k) * z ^ (-c) * v ^ (-d))⁻¹ =
      v ^ d * z ^ c * w ^ (-ε * k) * u ^ a := by
    simp only [mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc, neg_mul]
  have hinv_Mp : (u ^ (-a + 1) * z ^ (-c) * v ^ (-d + -ε))⁻¹ =
      v ^ (d + ε) * z ^ c * u ^ (a - 1) := by
    simp only [mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc]
    congr 1
    · congr 1; ring
    · congr 2; ring
  have hinv_Mm : (u ^ (-a - 1) * z ^ (-c) * v ^ (-d - -ε))⁻¹ =
      v ^ (d - ε) * z ^ c * u ^ (a + 1) := by
    simp only [mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc]
    congr 1
    · congr 1; ring
    · congr 2; ring
  rw [hinv_M, hinv_Mp] at hne
  rw [hinv_M, hinv_Mp, hinv_Mm] at hmid
  exact ⟨hne, hmid⟩

/-! ### Power conjugation laws for scaling and distortion -/

/-- Natural-power Heisenberg conjugation: `v^q * w^p * (v^q)⁻¹ = w^p * z^(p * q * γ)`. -/
lemma heisenberg_conj_pow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) (p q : ℕ) :
    v ^ q * w ^ p * (v ^ q)⁻¹ = w ^ p * z ^ ((p * q : ℤ) * γ) := by
  have h1 : ∀ n : ℕ, v ^ n * w * (v ^ n)⁻¹ = w * z ^ ((n : ℤ) * γ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        v ^ (n + 1) * w * (v ^ (n + 1))⁻¹
            = v * (v ^ n * w * (v ^ n)⁻¹) * v⁻¹ := by
              rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
        _ = v * (w * z ^ ((n : ℤ) * γ)) * v⁻¹ := by rw [ih]
        _ = (v * w * v⁻¹) * (v * z ^ ((n : ℤ) * γ) * v⁻¹) := by simp [mul_assoc]
        _ = (w * z ^ γ) * z ^ ((n : ℤ) * γ) := by
              rw [hvw, (hvz.zpow_right ((n : ℤ) * γ)).eq]; simp
        _ = w * z ^ (((n + 1 : ℕ) : ℤ) * γ) := by
              rw [mul_assoc, ← zpow_add]; congr 2; push_cast; ring
  have h2 : v ^ q * w ^ p * (v ^ q)⁻¹ = (v ^ q * w * (v ^ q)⁻¹) ^ p := conj_pow.symm
  rw [h2, h1 q, (hwz.zpow_right ((q : ℤ) * γ)).mul_pow, ← zpow_natCast (z ^ _), ← zpow_mul]
  congr 2; ring

/-- Natural-power step-3 zero-drift conjugation:
when `2β = αγ`, `v^q * u^p * (v^q)⁻¹ = u^p * w^(p * q * α) * z^(p * q^2 * β)`. -/
lemma step3_conj_pow {H : Type*} [Group H] {u w z v : H} {α β γ : ℤ}
    (huw : Commute u w) (huz : Commute u z) (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ)
    (hvu : v * u * v⁻¹ = u * w ^ α * z ^ β)
    (hzd : 2 * β = α * γ) (p q : ℕ) :
    v ^ q * u ^ p * (v ^ q)⁻¹ =
      u ^ p * w ^ ((p * q : ℤ) * α) * z ^ ((p : ℤ) * (q : ℤ) ^ 2 * β) := by
  have h1 : ∀ n : ℕ, v ^ n * u * (v ^ n)⁻¹ =
      u * w ^ ((n : ℤ) * α) * z ^ ((n : ℤ) ^ 2 * β) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hzw : z ^ β * w ^ ((n : ℤ) * α) = w ^ ((n : ℤ) * α) * z ^ β :=
        (hwz.zpow_zpow ((n : ℤ) * α) β).symm.eq
      calc
        v ^ (n + 1) * u * (v ^ (n + 1))⁻¹
            = v * (v ^ n * u * (v ^ n)⁻¹) * v⁻¹ := by
              rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
        _ = v * (u * w ^ ((n : ℤ) * α) * z ^ ((n : ℤ) ^ 2 * β)) * v⁻¹ := by rw [ih]
        _ = (v * u * v⁻¹) * (v * w ^ ((n : ℤ) * α) * v⁻¹) *
              (v * z ^ ((n : ℤ) ^ 2 * β) * v⁻¹) := by simp [mul_assoc]
        _ = (u * w ^ α * z ^ β) * (w ^ ((n : ℤ) * α) * z ^ ((n : ℤ) * α * γ)) *
              z ^ ((n : ℤ) ^ 2 * β) := by
              rw [hvu, conj_zpow_of_mul_zpow hwz hvw ((n : ℤ) * α),
                (hvz.zpow_right ((n : ℤ) ^ 2 * β)).eq]
              simp
        _ = u * (w ^ α * w ^ ((n : ℤ) * α)) *
              (z ^ β * z ^ ((n : ℤ) * α * γ) * z ^ ((n : ℤ) ^ 2 * β)) := by
              simp only [mul_assoc]
              rw [← mul_assoc (z ^ β), hzw]
              simp only [mul_assoc]
        _ = u * w ^ (((n + 1 : ℕ) : ℤ) * α) * z ^ (((n + 1 : ℕ) : ℤ) ^ 2 * β) := by
              rw [← zpow_add, ← zpow_add, ← zpow_add]
              congr 2
              · congr 1; push_cast; ring
              · push_cast
                have h2b : (n : ℤ) * α * γ = (n : ℤ) * (2 * β) := by
                  rw [mul_assoc, ← hzd]
                rw [h2b]; ring
  have h2 : v ^ q * u ^ p * (v ^ q)⁻¹ = (v ^ q * u * (v ^ q)⁻¹) ^ p := conj_pow.symm
  have hcuw : Commute u (w ^ ((q : ℤ) * α)) := huw.zpow_right _
  have hcuz : Commute (u * w ^ ((q : ℤ) * α)) (z ^ ((q : ℤ) ^ 2 * β)) :=
    (huz.zpow_right _).mul_left ((hwz.zpow_left _).zpow_right _)
  rw [h2, h1 q, hcuz.mul_pow, hcuw.mul_pow, ← zpow_natCast (w ^ _), ← zpow_mul,
    ← zpow_natCast (z ^ _), ← zpow_mul]
  congr 1
  · congr 2; ring
  · congr 1; ring

/-- Sixth-power scaling of a `B₂` octagon: replacing `s i` by `t i = s i ^ 6` multiplies `α, γ`
by `6`, multiplies `β` by `36` (preserving `2 * β' = α' * γ'`), and makes every half-step
`k_i ≥ 3`. -/
lemma scale_six_isB2Octagon {H : Type*} [Group H]
    {s : ZMod 8 → H} {α β γ : ZMod 4 → ℤ} (h : IsB2Octagon s α β γ)
    (hinf : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    IsB2Octagon (fun i => s i ^ (6 : ℕ))
      (fun j => 6 * α j) (fun j => 36 * β j) (fun j => 6 * γ j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (h.comm_adj i).pow_pow 6 6
  · intro j
    exact (h.comm_long j).pow_pow 6 6
  · intro j
    have hwz : Commute (s (longIdx j + 1)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]
      exact h.comm_adj (longIdx j + 1)
    have hvz : Commute (s (longIdx j + 3)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]
      exact (h.comm_adj (longIdx j + 2)).symm
    have hp := heisenberg_conj_pow hwz hvz (h.conj_short j) 6 6
    rw [hp, ← zpow_natCast (s (longIdx j + 2)), ← zpow_mul]
    congr 2; ring
  · intro j
    have huw : Commute (s (longIdx j)) (s (longIdx j + 1)) := h.comm_adj (longIdx j)
    have huz : Commute (s (longIdx j)) (s (longIdx j + 2)) := h.comm_long j
    have hwz : Commute (s (longIdx j + 1)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]
      exact h.comm_adj (longIdx j + 1)
    have hvz : Commute (s (longIdx j + 3)) (s (longIdx j + 2)) := by
      rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]
      exact (h.comm_adj (longIdx j + 2)).symm
    have hp := step3_conj_pow huw huz hwz hvz (h.conj_short j) (h.conj_long j)
      (h.zero_drift j) 6 6
    rw [hp, ← zpow_natCast (s (longIdx j + 1)), ← zpow_mul,
      ← zpow_natCast (s (longIdx j + 2)), ← zpow_mul]
    congr 1
    · congr 2; ring
    · congr 1; ring
  · intro j
    have := h.zero_drift j
    linarith
  · intro j
    exact mul_ne_zero (by norm_num) (h.alpha_ne_zero j)
  · intro j
    exact mul_ne_zero (by norm_num) (h.gamma_ne_zero j)
  · refine ⟨0, ?_⟩
    simpa [zpow_natCast] using hinf 0 6 (by norm_num)

end Collision.HexGen.Proof
