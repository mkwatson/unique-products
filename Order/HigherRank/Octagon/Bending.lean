module

public import Order.HigherRank.Bending
public import Order.HigherRank.Octagon.Generalization
public import Mathlib.Tactic.Ring

/-!
# Midpoint ravels, Heisenberg bending, and step-3 zero-drift Borel bending

Proves `Collision.HexGen.Proof.step3_bending` (Lemma 9) and its reversed-order companion
`step3_bending_rev`, together with the power-conjugation laws `heisenberg_conj_pow`,
`step3_conj_pow`, and `scale_six_isB2Octagon`, while reusing midpoint sandwiching and Heisenberg
bending from `Order.HigherRank.Bending`. In a step-3 Borel block with zero drift `2β = (2k)γ`,
conjugating `u⁻¹` and `w^(-εk)` by `v^(-ε)` cancels the central `z^β` drift identically, shifting
`(u^a, v^d)` by `±(1, ε)` and clearing `w^(-εk)` without changing `z^c`.
-/

@[expose] public section

namespace Collision.HexGen.Proof

export HigherRank.Proof (midpoint_sandwich midpoint_middle_zpow commutator_swap heisenberg_bending)

/-! ### Midpoint characterization of ravels -/

/-- A midpoint witness `x * y⁻¹ * x = z` with `y, z ∈ A` and `y ≠ x` prevents `x` from being
extremal in `A`. -/
lemma not_isExtremal_of_midpoint {H : Type*} [Group H] {A : Finset H} {x y z : H}
    (hy : y ∈ A) (hz : z ∈ A) (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    ¬ Collision.IsExtremal A x := by
  rintro ⟨_, hext⟩
  rcases hext (y * x⁻¹) (fun h => hne (mul_inv_eq_one.mp h)) with h1 | h2
  · exact h1 (by simpa [mul_assoc] using hy)
  · exact h2 (by simpa [mul_inv_rev, mul_assoc, hmid] using hz)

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
  have hgk : g ^ n.natAbs = 1 := by
    cases n with
    | ofNat m => simpa using hgn
    | negSucc m => exact inv_eq_one.mp (by simpa [zpow_negSucc] using hgn)
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (Int.natAbs_ne_zero.mpr hn)
    (Commute.one_right g) (by simpa [one_pow] using hgk)

/-- Taking inverses preserves the midpoint relation `x * y⁻¹ * x = z`. -/
lemma midpoint_inv {H : Type*} [Group H] {x y z : H}
    (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    y⁻¹ ≠ x⁻¹ ∧ x⁻¹ * (y⁻¹)⁻¹ * x⁻¹ = z⁻¹ :=
  ⟨fun h => hne (inv_injective h), by simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hmid⟩

/-- Rewriting a conjugation relation `v * w * v⁻¹ = w * z ^ e` as a commutator `[v, w] = z ^ e`
when `w` and `z` commute. -/
lemma comm_of_conj_mul_zpow {H : Type*} [Group H] {v w z : H} {e : ℤ}
    (hwz : Commute w z) (hconj : v * w * v⁻¹ = w * z ^ e) :
    v * w * v⁻¹ * w⁻¹ = z ^ e := by
  rw [hconj, (hwz.zpow_right e).eq]; simp [mul_assoc]

/-! ### Step-3 zero-drift Borel bending -/

private lemma conj_zpow_of_mul_zpow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvw : v * w * v⁻¹ = w * z ^ γ) (m : ℤ) :
    v * w ^ m * v⁻¹ = w ^ m * z ^ (m * γ) := by
  rw [← conj_zpow, hvw, (hwz.zpow_right γ).mul_zpow, ← zpow_mul, mul_comm γ m]

private lemma inv_conj_w {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) :
    v⁻¹ * w * v = w * z ^ (-γ) := by
  calc v⁻¹ * w * v = v⁻¹ * (w * z ^ γ) * z ^ (-γ) * v := by
        simp only [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = v⁻¹ * (v * w * v⁻¹) * z ^ (-γ) * v := by rw [hvw]
    _ = w * (v⁻¹ * z ^ (-γ)) * v := by simp [mul_assoc]
    _ = w * z ^ (-γ) := by rw [(hvz.inv_left.zpow_right (-γ)).eq]; simp [mul_assoc]

private lemma inv_conj_w_zpow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) (m : ℤ) :
    v⁻¹ * w ^ m * v = w ^ m * z ^ (-(m * γ)) := by
  have h1 : v⁻¹ * w ^ m * v = (v⁻¹ * w * v) ^ m := by
    simpa [inv_inv] using (conj_zpow (a := v⁻¹) (b := w) (i := m)).symm
  rw [h1, inv_conj_w hvz hvw, (hwz.zpow_right (-γ)).mul_zpow, ← zpow_mul]; congr 2; ring

private lemma inv_conj_u {H : Type*} [Group H] {u w z v : H} {k β γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z)
    (hvw : v * w * v⁻¹ = w * z ^ γ)
    (hvu : v * u * v⁻¹ = u * w ^ (2 * k) * z ^ β)
    (hzd : 2 * β = (2 * k) * γ) :
    v⁻¹ * u * v = u * w ^ (-(2 * k)) * z ^ β := by
  have hconj : v * (u * w ^ (-(2 * k)) * z ^ β) * v⁻¹ = u := by
    have h1 : v * (u * w ^ (-(2 * k)) * z ^ β) * v⁻¹ =
        (v * u * v⁻¹) * (v * w ^ (-(2 * k)) * v⁻¹) * (v * z ^ β * v⁻¹) := by simp [mul_assoc]
    rw [h1, hvu, conj_zpow_of_mul_zpow hwz hvw (-(2 * k)), (hvz.zpow_right β).eq]
    simp only [mul_inv_cancel_right]
    calc u * w ^ (2 * k) * z ^ β * (w ^ (-(2 * k)) * z ^ (-(2 * k) * γ)) * z ^ β
        = u * (w ^ (2 * k) * w ^ (-(2 * k))) * (z ^ β * z ^ (-(2 * k) * γ) * z ^ β) := by
            simp only [mul_assoc, ← mul_assoc (z ^ β) (w ^ (-(2 * k))),
              (hwz.zpow_zpow (-(2 * k)) β).symm.eq]
      _ = u := by
            rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one, ← zpow_add, ← zpow_add,
              show β + -(2 * k) * γ + β = 0 by linarith, zpow_zero, mul_one]
  simpa [mul_assoc] using congrArg (fun t => v⁻¹ * t * v) hconj.symm

/-- **Lemma 9 (Step-3 Zero-Drift Borel Bending).** In a step-3 Borel block with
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
    have hcancel : u * v ^ ε = w ^ (-ε * k) := by
      have h1 : u ^ a * (u * v ^ ε) * v ^ d * z ^ c = u ^ a * w ^ (-ε * k) * v ^ d * z ^ c := by
        calc u ^ a * (u * v ^ ε) * v ^ d * z ^ c
            = u ^ (a + 1) * (v ^ (d + ε) * z ^ c) := by
                rw [zpow_add, zpow_one, add_comm d ε, zpow_add]; simp only [mul_assoc]
          _ = u ^ a * w ^ (-ε * k) * z ^ c * v ^ d := by
                rw [(hvz.zpow_zpow (d + ε) c).eq, ← mul_assoc, heq]
          _ = u ^ a * w ^ (-ε * k) * v ^ d * z ^ c := by
                rw [mul_assoc (u ^ a * w ^ (-ε * k)), (hvz.zpow_zpow d c).symm.eq, ← mul_assoc]
      exact mul_left_cancel (mul_right_cancel (mul_right_cancel h1))
    have hve : v ^ ε = u⁻¹ * w ^ (-ε * k) := by rw [← hcancel]; simp
    have hcomm_ve_w : Commute (v ^ ε) w :=
      hve ▸ huw.inv_left.mul_left (Commute.zpow_left rfl _)
    have hcomm_ve_u : Commute (v ^ ε) u :=
      hve ▸ (Commute.inv_left rfl).mul_left (huw.symm.zpow_left _)
    have hcomm_vw : Commute v w := by
      rcases hε with rfl | rfl
      · simpa using hcomm_ve_w
      · simpa using hcomm_ve_w.inv_left
    have hcomm_vu : Commute v u := by
      rcases hε with rfl | rfl
      · simpa using hcomm_ve_u
      · simpa using hcomm_ve_u.inv_left
    have hzg : z ^ γ = 1 := by
      rw [hcomm_vw.eq, mul_inv_cancel_right] at hvw
      exact mul_left_cancel (hvw.symm.trans (mul_one w).symm)
    have hzb : z ^ β = 1 := by rw [hβ, mul_comm k γ, zpow_mul, hzg, one_zpow]
    rw [hcomm_vu.eq, mul_inv_cancel_right, hzb, mul_one] at hvu
    exact hw2k (mul_left_cancel (hvu.symm.trans (mul_one u).symm))
  · have hcz_u : ∀ m : ℤ, z ^ m * u⁻¹ = u⁻¹ * z ^ m := fun m => by
      simpa [zpow_neg_one] using (huz.zpow_zpow (-1) m).symm.eq
    have hcw_u : ∀ m : ℤ, w ^ m * u⁻¹ = u⁻¹ * w ^ m := fun m => by
      simpa [zpow_neg_one] using (huw.zpow_zpow (-1) m).symm.eq
    have hcz_w : ∀ m n : ℤ, z ^ m * w ^ n = w ^ n * z ^ m := fun m n =>
      (hwz.zpow_zpow n m).symm.eq
    have hcz_v : ∀ m n : ℤ, z ^ m * v ^ n = v ^ n * z ^ m := fun m n =>
      (hvz.zpow_zpow n m).symm.eq
    have hu_conj : v ^ (-ε) * u⁻¹ * v ^ ε = u⁻¹ * w ^ (ε * (2 * k)) * z ^ (-β) := by
      have hreorder : ∀ m : ℤ, z ^ (-β) * w ^ m * u⁻¹ = u⁻¹ * w ^ m * z ^ (-β) := fun m => by
        rw [hcz_w, mul_assoc, hcz_u, ← mul_assoc, hcw_u]
      rcases hε with rfl | rfl
      · have hinv := congrArg Inv.inv (inv_conj_u hwz hvz hvw hvu hzd)
        have h1 : v ^ (-1 : ℤ) * u⁻¹ * v ^ (1 : ℤ) = z ^ (-β) * w ^ (2 * k) * u⁻¹ := by
          simpa [mul_inv_rev, mul_assoc, ← zpow_neg, zpow_neg_one, zpow_one] using hinv
        rw [h1, one_mul, hreorder]
      · have hinv := congrArg Inv.inv hvu
        have h1 : v ^ (-(-1 : ℤ)) * u⁻¹ * v ^ (-1 : ℤ) = z ^ (-β) * w ^ (-(2 * k)) * u⁻¹ := by
          simpa [mul_inv_rev, mul_assoc, ← zpow_neg, zpow_neg_one, zpow_one] using hinv
        rw [h1, neg_one_mul, hreorder]
    have hw_conj : v ^ (-ε) * w ^ (-ε * k) * v ^ ε = w ^ (-ε * k) * z ^ β := by
      rcases hε with rfl | rfl
      · rw [zpow_neg_one, zpow_one, neg_one_mul, inv_conj_w_zpow hwz hvz hvw (-k)]
        congr 2; linarith
      · rw [neg_neg, zpow_one, zpow_neg_one, one_mul, conj_zpow_of_mul_zpow hwz hvw k, hβ]
    have hv1 : v ^ d * v ^ (-(d + ε)) = v ^ (-ε) := by rw [← zpow_add]; congr 1; ring
    have hv2 : v ^ (-ε) * v ^ d = v ^ (d - ε) := by rw [← zpow_add]; congr 1; ring
    have hu1 : u ^ (-(a + 1)) * u ^ a = u⁻¹ := by
      rw [← zpow_add, show -(a + 1) + a = -1 by ring, zpow_neg_one]
    have hpull : (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) *
        (u ^ (a + 1) * z ^ c * v ^ (d + ε))⁻¹ *
        (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) =
        u ^ a * w ^ (-ε * k) * (v ^ (-ε) * u⁻¹ * v ^ ε) *
          (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) * z ^ c * v ^ (d - ε) := by
      have hz1 : z ^ c * z ^ (-c) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      have hvv : v ^ ε * v ^ (-ε) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      calc (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d) * (u ^ (a + 1) * z ^ c * v ^ (d + ε))⁻¹ *
            (u ^ a * w ^ (-ε * k) * z ^ c * v ^ d)
          = u ^ a * w ^ (-ε * k) * z ^ c * (v ^ d * v ^ (-(d + ε))) * z ^ (-c) *
              (u ^ (-(a + 1)) * u ^ a) * w ^ (-ε * k) * z ^ c * v ^ d := by
            simp only [mul_inv_rev, ← zpow_neg, mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * v ^ (-ε) * (z ^ c * z ^ (-c)) * u⁻¹ *
              w ^ (-ε * k) * z ^ c * v ^ d := by
            rw [hv1, hu1, mul_assoc (u ^ a * w ^ (-ε * k)), hcz_v]; simp only [mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * (v ^ (-ε) * u⁻¹ * (v ^ ε * v ^ (-ε)) *
              w ^ (-ε * k) * (v ^ ε * v ^ (-ε)) * z ^ c * v ^ d) := by
            rw [hz1, hvv]; simp only [mul_one, mul_assoc]
        _ = u ^ a * w ^ (-ε * k) * (v ^ (-ε) * u⁻¹ * v ^ ε) *
              (v ^ (-ε) * w ^ (-ε * k) * v ^ ε) * z ^ c * v ^ (d - ε) := by
            simp only [mul_assoc]; rw [← mul_assoc (v ^ (-ε)) (z ^ c), ← hcz_v,
              mul_assoc (z ^ c), hv2]
    rw [hpull, hu_conj, hw_conj]
    have hw_cancel : w ^ (-ε * k) * w ^ (ε * (2 * k)) * w ^ (-ε * k) = 1 := by
      rw [← zpow_add, ← zpow_add, show -ε * k + ε * (2 * k) + -ε * k = 0 by ring, zpow_zero]
    have hz_cancel : z ^ (-β) * z ^ β = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
    calc u ^ a * w ^ (-ε * k) * (u⁻¹ * w ^ (ε * (2 * k)) * z ^ (-β)) *
          (w ^ (-ε * k) * z ^ β) * z ^ c * v ^ (d - ε)
        = (u ^ a * u⁻¹) * (w ^ (-ε * k) * w ^ (ε * (2 * k)) * w ^ (-ε * k)) *
            (z ^ (-β) * z ^ β) * z ^ c * v ^ (d - ε) := by
          simp only [mul_assoc]
          rw [← mul_assoc (w ^ (-ε * k)) u⁻¹, hcw_u, mul_assoc u⁻¹,
            ← mul_assoc (z ^ (-β)) (w ^ (-ε * k)), hcz_w]
          simp only [mul_assoc]
      _ = u ^ (a - 1) * z ^ c * v ^ (d - ε) := by
          rw [zpow_sub_one, hw_cancel, hz_cancel, mul_one, mul_one]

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
  have hb := step3_bending huw huz hwz hvz hvw hvu hzd hw2k (-a) (-c) (-d) (-ε) hε'
  obtain ⟨hne, hmid⟩ := midpoint_inv hb.1 hb.2
  have h1 : (u ^ (-a) * w ^ (-(-ε) * k) * z ^ (-c) * v ^ (-d))⁻¹ =
      v ^ d * z ^ c * w ^ (-ε * k) * u ^ a := by
    simp only [mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc, neg_mul]
  have h2 : (u ^ (-a + 1) * z ^ (-c) * v ^ (-d + -ε))⁻¹ =
      v ^ (d + ε) * z ^ c * u ^ (a - 1) := by
    simp only [mul_inv_rev, ← zpow_neg, mul_assoc,
      show -(-d + -ε) = d + ε by ring, show -(-c) = c by ring, show -(-a + 1) = a - 1 by ring]
  have h3 : (u ^ (-a - 1) * z ^ (-c) * v ^ (-d - -ε))⁻¹ =
      v ^ (d - ε) * z ^ c * u ^ (a + 1) := by
    simp only [mul_inv_rev, ← zpow_neg, mul_assoc,
      show -(-d - -ε) = d - ε by ring, show -(-c) = c by ring, show -(-a - 1) = a + 1 by ring]
  rw [h1, h2] at hne; rw [h1, h2, h3] at hmid
  exact ⟨hne, hmid⟩

/-! ### Power conjugation laws for scaling and distortion -/

/-- Natural-power Heisenberg conjugation: `v^q * w^p * (v^q)⁻¹ = w^p * z^(p * q * γ)`. -/
lemma heisenberg_conj_pow {H : Type*} [Group H] {v w z : H} {γ : ℤ}
    (hwz : Commute w z) (hvz : Commute v z) (hvw : v * w * v⁻¹ = w * z ^ γ) (p q : ℕ) :
    v ^ q * w ^ p * (v ^ q)⁻¹ = w ^ p * z ^ ((p * q : ℤ) * γ) := by
  have h1 : ∀ n : ℕ, v ^ n * w * (v ^ n)⁻¹ = w * z ^ ((n : ℤ) * γ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc v ^ (n + 1) * w * (v ^ (n + 1))⁻¹
          = v * (v ^ n * w * (v ^ n)⁻¹) * v⁻¹ := by rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
        _ = (v * w * v⁻¹) * (v * z ^ ((n : ℤ) * γ) * v⁻¹) := by rw [ih]; simp [mul_assoc]
        _ = w * z ^ (((n + 1 : ℕ) : ℤ) * γ) := by
            rw [hvw, (hvz.zpow_right _).eq, mul_inv_cancel_right, mul_assoc, ← zpow_add]
            congr 2; push_cast; ring
  rw [← conj_pow, h1 q, (hwz.zpow_right _).mul_pow, ← zpow_natCast (z ^ _), ← zpow_mul]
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
      u * w ^ ((n : ℤ) * α) * z ^ ((n : ℤ) ^ 2 * β) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc v ^ (n + 1) * u * (v ^ (n + 1))⁻¹
          = v * (v ^ n * u * (v ^ n)⁻¹) * v⁻¹ := by rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
        _ = (v * u * v⁻¹) * (v * w ^ ((n : ℤ) * α) * v⁻¹) *
              (v * z ^ ((n : ℤ) ^ 2 * β) * v⁻¹) := by rw [ih]; simp [mul_assoc]
        _ = (u * w ^ α * z ^ β) * (w ^ ((n : ℤ) * α) * z ^ ((n : ℤ) * α * γ)) *
              z ^ ((n : ℤ) ^ 2 * β) := by
            rw [hvu, conj_zpow_of_mul_zpow hwz hvw, (hvz.zpow_right _).eq, mul_inv_cancel_right]
        _ = u * (w ^ α * w ^ ((n : ℤ) * α)) *
              (z ^ β * z ^ ((n : ℤ) * α * γ) * z ^ ((n : ℤ) ^ 2 * β)) := by
            simp only [mul_assoc, ← mul_assoc (z ^ β) (w ^ ((n : ℤ) * α)),
              (hwz.zpow_zpow ((n : ℤ) * α) β).symm.eq]
        _ = u * w ^ (((n + 1 : ℕ) : ℤ) * α) * z ^ (((n + 1 : ℕ) : ℤ) ^ 2 * β) := by
            rw [← zpow_add, ← zpow_add, ← zpow_add]
            congr 2
            · congr 1; push_cast; ring
            · push_cast; rw [mul_assoc, ← hzd]; ring
  have hcuz : Commute (u * w ^ ((q : ℤ) * α)) (z ^ ((q : ℤ) ^ 2 * β)) :=
    (huz.zpow_right _).mul_left ((hwz.zpow_left _).zpow_right _)
  rw [← conj_pow, h1 q, hcuz.mul_pow, (huw.zpow_right _).mul_pow,
    ← zpow_natCast (w ^ _), ← zpow_mul, ← zpow_natCast (z ^ _), ← zpow_mul]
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
  have hwz : ∀ j : ZMod 4, Commute (s (longIdx j + 1)) (s (longIdx j + 2)) := fun j => by
    rw [show longIdx j + 2 = (longIdx j + 1) + 1 by ring]; exact h.comm_adj _
  have hvz : ∀ j : ZMod 4, Commute (s (longIdx j + 3)) (s (longIdx j + 2)) := fun j => by
    rw [show longIdx j + 3 = (longIdx j + 2) + 1 by ring]; exact (h.comm_adj _).symm
  refine ⟨fun i => (h.comm_adj i).pow_pow 6 6, fun j => (h.comm_long j).pow_pow 6 6,
    fun j => ?_, fun j => ?_, fun j => by linarith [h.zero_drift j],
    fun j => mul_ne_zero (by norm_num) (h.alpha_ne_zero j),
    fun j => mul_ne_zero (by norm_num) (h.gamma_ne_zero j),
    ⟨0, by simpa [zpow_natCast] using hinf 0 6 (by norm_num)⟩⟩
  · rw [heisenberg_conj_pow (hwz j) (hvz j) (h.conj_short j) 6 6,
      ← zpow_natCast (s (longIdx j + 2)), ← zpow_mul]; congr 2; ring
  · rw [step3_conj_pow (h.comm_adj _) (h.comm_long j) (hwz j) (hvz j) (h.conj_short j)
      (h.conj_long j) (h.zero_drift j) 6 6, ← zpow_natCast (s (longIdx j + 1)), ← zpow_mul,
      ← zpow_natCast (s (longIdx j + 2)), ← zpow_mul]
    congr 1 <;> [congr 2; congr 1] <;> ring

end Collision.HexGen.Proof