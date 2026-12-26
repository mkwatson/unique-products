module
public import Order.HigherRank.Criterion
public import Mathlib.Tactic.Ring

/-!
# Midpoint ravels and Heisenberg bending

Establishes the midpoint criterion for ravels, bi-invariance of midpoint triples, torsion-freeness
of diffuse groups, power scaling of Heisenberg commutators, and Lemma 3 (Heisenberg bending,
`HigherRank.Proof.heisenberg_bending`). In a discrete Heisenberg triple `[u, v] = w ^ (2 * k)`
with central `w`, stepping `(p, q)` by `±(1, ε)` bends the central coordinate from `r` to
`r - ε * k`, which is proved by commuting central powers past `u, v` and applying a single signed
swap identity for `v ^ (-ε) * u⁻¹`.
-/

@[expose] public section
namespace HigherRank.Proof

/-- A midpoint witness `x * y⁻¹ * x = z` with `y, z ∈ A` and `y ≠ x` prevents `x` from being
extremal in `A`. -/
lemma not_isExtremal_of_midpoint {H : Type*} [Group H] {A : Finset H} {x y z : H}
    (hy : y ∈ A) (hz : z ∈ A) (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    ¬ IsExtremal A x := by
  rintro ⟨_, hext⟩
  rcases hext (y * x⁻¹) (fun h => hne (mul_inv_eq_one.mp h)) with h1 | h2
  · exact h1 (by simpa [mul_assoc] using hy)
  · exact h2 (by simpa [mul_inv_rev, mul_assoc, hmid] using hz)

/-- If every element of a finite nonempty index set `I` has midpoint partners under `Φ : α → H`,
then the image `I.image Φ` is a ravel of cardinality at most `I.card`. -/
lemma isRavel_image_of_midpoints {α H : Type*} [Group H] [DecidableEq H]
    (I : Finset α) (hne : I.Nonempty) (Φ : α → H)
    (hcov : ∀ x ∈ I, ∃ xp ∈ I, ∃ xm ∈ I, Φ xp ≠ Φ x ∧ Φ x * (Φ xp)⁻¹ * Φ x = Φ xm) :
    IsRavel (I.image Φ) ∧ (I.image Φ).card ≤ I.card := by
  refine ⟨⟨hne.image Φ, ?_⟩, Finset.card_image_le⟩
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases hcov x hx with ⟨xp, hxp, xm, hxm, hne', hmid⟩
  exact not_isExtremal_of_midpoint (Finset.mem_image_of_mem Φ hxp)
    (Finset.mem_image_of_mem Φ hxm) hne' hmid

/-- Any group containing a ravel is not diffuse. -/
lemma not_diffuse_of_isRavel {H : Type*} [Group H] {A : Finset H} (hA : IsRavel A) :
    ¬ Diffuse H := fun hd =>
  let ⟨a, ha⟩ := hd A hA.1
  hA.2 a ha.1 ha

/-- Every diffuse group is torsion-free. -/
lemma diffuse_torsionFree {H : Type*} [Group H] (hdiff : Diffuse H) :
    ∀ g : H, ∀ n : ℤ, n ≠ 0 → g ^ n = 1 → g = 1 := by
  classical
  intro g n hn hgn
  by_contra hg
  have hkpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hgk : g ^ n.natAbs = 1 := by
    cases n with
    | ofNat m => simpa using hgn
    | negSucc m => exact inv_eq_one.mp (by simpa [zpow_negSucc] using hgn)
  let S : Finset H := (Finset.range n.natAbs).image (g ^ ·)
  rcases hdiff S ⟨1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, pow_zero g⟩⟩ with
    ⟨_, haS, hext⟩
  rcases Finset.mem_image.mp haS with ⟨i, hi, rfl⟩
  have hilt : i < n.natAbs := Finset.mem_range.mp hi
  rcases hext g hg with h1 | h2
  · apply h1
    refine Finset.mem_image.mpr ⟨(i + 1) % n.natAbs, Finset.mem_range.mpr (Nat.mod_lt _ hkpos), ?_⟩
    by_cases hlt : i + 1 < n.natAbs
    · rw [Nat.mod_eq_of_lt hlt, pow_succ']
    · have heq : i + 1 = n.natAbs := by omega
      rw [heq, Nat.mod_self, pow_zero, ← pow_succ', heq, hgk]
  · apply h2
    by_cases hi0 : i = 0
    · subst hi0
      refine Finset.mem_image.mpr ⟨n.natAbs - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_zero, mul_one]
      exact eq_inv_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hkpos, hgk])
    · refine Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
      conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), pow_succ']
      simp

/-- The midpoint relation is invariant under simultaneous left and right multiplication. -/
lemma midpoint_sandwich {H : Type*} [Group H] (L R x y z : H)
    (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    L * y * R ≠ L * x * R ∧
      (L * x * R) * (L * y * R)⁻¹ * (L * x * R) = L * z * R :=
  ⟨fun h => hne (mul_left_cancel (mul_right_cancel h)), by
    simpa [mul_inv_rev, mul_assoc] using congrArg (fun t => L * t * R) hmid⟩

/-- A linear step `w^r ↦ w^(r ± d)` inside any contiguous middle position `L * w^r * R`. -/
lemma midpoint_middle_zpow {H : Type*} [Group H] (L R w : H) (r d : ℤ) (hd : w ^ d ≠ 1) :
    L * w ^ (r + d) * R ≠ L * w ^ r * R ∧
      (L * w ^ r * R) * (L * w ^ (r + d) * R)⁻¹ * (L * w ^ r * R) = L * w ^ (r - d) * R := by
  apply midpoint_sandwich
  · intro h
    rw [zpow_add] at h
    exact hd (mul_left_cancel (h.trans (mul_one _).symm))
  · rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring

/-- Swapping the arguments of a commutator inverts the commutator. -/
lemma commutator_swap {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    v * u * v⁻¹ * u⁻¹ = w ^ (-e) := by
  simpa [mul_inv_rev, mul_assoc, zpow_neg] using congrArg Inv.inv hcomm

private lemma heisenberg_uv_eq {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    u * v = w ^ e * v * u := by
  rw [← hcomm]; simp [mul_assoc]

private lemma heisenberg_zpow_inv_u {H : Type*} [Group H] {u v w : H} {e ε : ℤ}
    (hvw : Commute v w) (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) (hε : ε = 1 ∨ ε = -1) :
    v ^ (-ε) * u⁻¹ = u⁻¹ * v ^ (-ε) * w ^ (-ε * e) := by
  have huv := heisenberg_uv_eq hcomm
  rcases hε with rfl | rfl
  · simpa [mul_inv_rev, mul_assoc, zpow_neg] using congrArg Inv.inv huv
  · calc v ^ (-(-1 : ℤ)) * u⁻¹ = u⁻¹ * (u * v) * u⁻¹ := by simp
      _ = u⁻¹ * (w ^ e * v * u) * u⁻¹ := by rw [huv]
      _ = u⁻¹ * (v * w ^ e) := by rw [← (hvw.zpow_right e).eq]; simp [mul_assoc]
      _ = u⁻¹ * v ^ (-(-1 : ℤ)) * w ^ (-(-1 : ℤ) * e) := by simp [mul_assoc]

/-- **Lemma 3 (Heisenberg Bending).** In a discrete Heisenberg triple `[u, v] = w^(2k)` with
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
  have hcu' : ∀ (a b : ℤ) (z : H), w ^ a * (u ^ b * z) = u ^ b * (w ^ a * z) := fun a b z => by
    rw [← mul_assoc, (huw.zpow_zpow b a).symm.eq, mul_assoc]
  have hcv' : ∀ (a b : ℤ) (z : H), w ^ a * (v ^ b * z) = v ^ b * (w ^ a * z) := fun a b z => by
    rw [← mul_assoc, (hvw.zpow_zpow b a).symm.eq, mul_assoc]
  constructor
  · intro heq
    have hcancel : u * v ^ ε = w ^ (ε * k) := by
      have h3 : w ^ r = w ^ (ε * k) * w ^ (r - ε * k) := by rw [← zpow_add]; ring_nf
      have h : u ^ p * (u * v ^ ε * v ^ q) * w ^ (r - ε * k) =
          u ^ p * (w ^ (ε * k) * v ^ q) * w ^ (r - ε * k) := by
        calc u ^ p * (u * v ^ ε * v ^ q) * w ^ (r - ε * k)
            = u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k) := by
                rw [zpow_add, zpow_one, add_comm q ε, zpow_add]; simp [mul_assoc]
          _ = u ^ p * v ^ q * w ^ r := heq
          _ = u ^ p * (w ^ (ε * k) * v ^ q) * w ^ (r - ε * k) := by
                rw [h3, mul_assoc (u ^ p), ← mul_assoc (v ^ q), (hvw.zpow_zpow q (ε * k)).eq]
                simp [mul_assoc]
      exact mul_right_cancel (mul_left_cancel (mul_right_cancel h))
    have huv : u * v = v * u := mul_right_cancel (b := v ^ ε) <| by
      calc u * v * v ^ ε = (u * v ^ ε) * v := by
            rw [mul_assoc, (Commute.zpow_self v ε).symm.eq, mul_assoc]
        _ = v * (u * v ^ ε) := by rw [hcancel, (hvw.zpow_right (ε * k)).symm.eq]
        _ = v * u * v ^ ε := by rw [mul_assoc]
    exact hwk (by rw [← hcomm, huv]; simp [mul_assoc])
  · have hswap := heisenberg_zpow_inv_u hvw hcomm hε
    have hw1 : w ^ r * w ^ (-(r - ε * k)) = w ^ (ε * k) := by rw [← zpow_add]; congr 1; ring
    have hw2 : w ^ (ε * k) * w ^ r = w ^ (r + ε * k) := by rw [← zpow_add]; congr 1; ring
    have hw3 : w ^ (-ε * (2 * k)) * w ^ (r + ε * k) = w ^ (r - ε * k) := by
      rw [← zpow_add]; congr 1; ring
    have hv1 : v ^ q * v ^ (-(q + ε)) = v ^ (-ε) := by rw [← zpow_add]; congr 1; ring
    have hv2 : v ^ (-ε) * v ^ q = v ^ (q - ε) := by rw [← zpow_add]; congr 1; ring
    have hu1 : u ^ (-(p + 1)) * u ^ p = u⁻¹ := by
      rw [← zpow_add, show -(p + 1) + p = -1 by ring, zpow_neg_one]
    calc (u ^ p * v ^ q * w ^ r) * (u ^ (p + 1) * v ^ (q + ε) * w ^ (r - ε * k))⁻¹ *
          (u ^ p * v ^ q * w ^ r)
        = u ^ p * v ^ q * (w ^ r * w ^ (-(r - ε * k))) *
            v ^ (-(q + ε)) * u ^ (-(p + 1)) * u ^ p * v ^ q * w ^ r := by
          simp only [mul_inv_rev, ← zpow_neg, mul_assoc]
      _ = u ^ p * (v ^ q * v ^ (-(q + ε))) * (u ^ (-(p + 1)) * u ^ p) * v ^ q *
            (w ^ (ε * k) * w ^ r) := by rw [hw1]; simp only [mul_assoc, hcv', hcu']
      _ = u ^ p * (v ^ (-ε) * u⁻¹) * v ^ q * w ^ (r + ε * k) := by
          rw [hv1, hu1, hw2]; simp only [mul_assoc]
      _ = (u ^ p * u⁻¹) * (v ^ (-ε) * v ^ q) * (w ^ (-ε * (2 * k)) * w ^ (r + ε * k)) := by
          rw [hswap]; simp only [mul_assoc, hcv']
      _ = u ^ (p - 1) * v ^ (q - ε) * w ^ (r - ε * k) := by rw [zpow_sub_one, hv2, hw3]

/-- Commutator scaling for natural powers in a Heisenberg triple:
`[u^a, v^b] = w^(a * b * e)`. -/
lemma heisenberg_commutator_pow {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (huw : Commute u w) (hvw : Commute v w)
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) (a b : ℕ) :
    u ^ a * v ^ b * (u ^ a)⁻¹ * (v ^ b)⁻¹ = w ^ ((a * b : ℤ) * e) := by
  have hconj1 : u * v * u⁻¹ = v * w ^ e := by
    rw [(hvw.zpow_right e).eq, ← hcomm]; simp [mul_assoc]
  have hconjb : u * v ^ b * u⁻¹ = v ^ b * w ^ ((b : ℤ) * e) := by
    rw [← conj_pow, hconj1, (hvw.zpow_right e).mul_pow, ← zpow_natCast (w ^ e), ← zpow_mul,
      mul_comm]
  have hv_conj : (v ^ b)⁻¹ * u * v ^ b = u * w ^ ((b : ℤ) * e) := by
    have h := congrArg (fun t => (v ^ b)⁻¹ * t * u) hconjb
    rw [(huw.zpow_right _).eq]
    simpa [mul_assoc] using h
  have hv_conja : (v ^ b)⁻¹ * u ^ a * v ^ b = u ^ a * w ^ ((a * b : ℤ) * e) := by
    have h1 : (v ^ b)⁻¹ * u ^ a * v ^ b = ((v ^ b)⁻¹ * u * v ^ b) ^ a := by
      simpa [inv_inv] using (conj_pow (a := (v ^ b)⁻¹) (b := u) (i := a)).symm
    rw [h1, hv_conj, (huw.zpow_right _).mul_pow, ← zpow_natCast (w ^ _), ← zpow_mul]
    congr 2; ring
  have hmul : u ^ a * v ^ b = v ^ b * u ^ a * w ^ ((a * b : ℤ) * e) := by
    simpa [mul_assoc] using congrArg (v ^ b * ·) hv_conja
  have hca : w ^ ((a * b : ℤ) * e) * (u ^ a)⁻¹ = (u ^ a)⁻¹ * w ^ ((a * b : ℤ) * e) :=
    ((huw.pow_left a).inv_left.zpow_right _).symm.eq
  have hcb : w ^ ((a * b : ℤ) * e) * (v ^ b)⁻¹ = (v ^ b)⁻¹ * w ^ ((a * b : ℤ) * e) :=
    ((hvw.pow_left b).inv_left.zpow_right _).symm.eq
  rw [hmul, mul_assoc (v ^ b * u ^ a), hca, ← mul_assoc, mul_assoc (v ^ b), mul_inv_cancel,
    mul_one, mul_assoc, hcb, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Quadratic fourth-power scaling of a Heisenberg triple: `[u^4, v^4] = (w^4)^(4e)`. -/
lemma heisenberg_scale_four {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (huw : Commute u w) (hvw : Commute v w)
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    (u ^ (4 : ℤ)) * (v ^ (4 : ℤ)) * (u ^ (4 : ℤ))⁻¹ * (v ^ (4 : ℤ))⁻¹ =
      (w ^ (4 : ℤ)) ^ (4 * e) := by
  have h := heisenberg_commutator_pow huw hvw hcomm 4 4
  rw [← zpow_mul, show (4 : ℤ) * (4 * e) = (((4 : ℕ) : ℤ) * ((4 : ℕ) : ℤ)) * e by ring]
  simpa using h

end HigherRank.Proof
end