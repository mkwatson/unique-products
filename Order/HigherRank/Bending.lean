module
public import Order.HigherRank.Criterion
public import Mathlib.Tactic.Ring

/-!
# Midpoint ravels and Lemma 1 (Heisenberg bending)

Establishes the midpoint characterization of ravels, bi-invariance of midpoint triples,
torsion-freeness of diffuse groups, quadratic commutator scaling, and Lemma 1 (Heisenberg bending).
-/

@[expose] public section
namespace HigherRank.Proof

/-- A midpoint witness `x * y⁻¹ * x = z` with `y, z ∈ A` and `y ≠ x` prevents `x` from being
extremal in `A`. -/
lemma not_isExtremal_of_midpoint {H : Type*} [Group H] {A : Finset H} {x y z : H}
    (hy : y ∈ A) (hz : z ∈ A) (hne : y ≠ x) (hmid : x * y⁻¹ * x = z) :
    ¬ IsExtremal A x := by
  rintro ⟨_, hext⟩
  have hg : y * x⁻¹ ≠ 1 := by
    intro h
    exact hne (mul_inv_eq_one.mp h)
  rcases hext (y * x⁻¹) hg with h1 | h2
  · apply h1
    simpa [mul_assoc] using hy
  · apply h2
    have : (y * x⁻¹)⁻¹ * x = z := by
      simpa [mul_inv_rev, mul_assoc] using hmid
    rw [this]
    exact hz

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
    ¬ Diffuse H := by
  intro hd
  rcases hd A hA.1 with ⟨a, ha⟩
  exact hA.2 a ha.1 ha

/-- Every diffuse group is torsion-free. -/
lemma diffuse_torsionFree {H : Type*} [Group H] (hdiff : Diffuse H) :
    ∀ g : H, ∀ n : ℤ, n ≠ 0 → g ^ n = 1 → g = 1 := by
  classical
  intro g n hn hgn
  by_contra hg
  have hkpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hgk : g ^ n.natAbs = 1 := by
    cases n with
    | ofNat m =>
      simpa using hgn
    | negSucc m =>
      have : (g ^ (m + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using hgn
      simpa using inv_eq_one.mp this
  let S : Finset H := (Finset.range n.natAbs).image (fun i => g ^ i)
  have hS : S.Nonempty := ⟨g ^ 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, rfl⟩⟩
  rcases hdiff S hS with ⟨a, haS, hext⟩
  rcases Finset.mem_image.mp haS with ⟨i, hi, rfl⟩
  have hilt : i < n.natAbs := Finset.mem_range.mp hi
  rcases hext g hg with h1 | h2
  · apply h1
    by_cases hlt : i + 1 < n.natAbs
    · refine Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hlt, ?_⟩
      rw [pow_succ']
    · have heq : i + 1 = n.natAbs := by omega
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, ?_⟩
      rw [pow_zero, ← pow_succ', heq, hgk]
  · apply h2
    by_cases hi0 : i = 0
    · subst hi0
      refine Finset.mem_image.mpr ⟨n.natAbs - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_zero, mul_one]
      have hsub : n.natAbs = (n.natAbs - 1) + 1 := by omega
      have hmul : g * g ^ (n.natAbs - 1) = 1 := by
        rw [← pow_succ', ← hsub, hgk]
      exact eq_inv_of_mul_eq_one_right hmul
    · refine Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hsub : i = (i - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ']
      simp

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
          = L * (x * y⁻¹ * x) * R := by
            simp [mul_inv_rev, mul_assoc]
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

/-- Swapping the arguments of a commutator inverts the commutator. -/
lemma commutator_swap {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    v * u * v⁻¹ * u⁻¹ = w ^ (-e) := by
  have hinv := congrArg Inv.inv hcomm
  simpa [mul_inv_rev, mul_assoc, zpow_neg] using hinv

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

/-- **Lemma 1 (Heisenberg Bending).** In a discrete Heisenberg triple `[u, v] = w^(2k)` with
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
  · have hcu : ∀ a b : ℤ, w ^ a * u ^ b = u ^ b * w ^ a := fun a b =>
      (huw.zpow_zpow b a).symm.eq
    have hcv : ∀ a b : ℤ, w ^ a * v ^ b = v ^ b * w ^ a := fun a b =>
      (hvw.zpow_zpow b a).symm.eq
    have hcu' : ∀ (a b : ℤ) (z : H), w ^ a * (u ^ b * z) = u ^ b * (w ^ a * z) := fun a b z => by
      rw [← mul_assoc, hcu a b, mul_assoc]
    have hcv' : ∀ (a b : ℤ) (z : H), w ^ a * (v ^ b * z) = v ^ b * (w ^ a * z) := fun a b z => by
      rw [← mul_assoc, hcv a b, mul_assoc]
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
        _ = (u ^ p * v ^ (-ε) * u⁻¹ * v ^ q) * w ^ (r + ε * k) := by
              rw [hv1, hu1]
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

/-- Commutator scaling for natural powers in a Heisenberg triple:
`[u^a, v^b] = w^(a * b * e)`. -/
lemma heisenberg_commutator_pow {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (huw : Commute u w) (hvw : Commute v w)
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) (a b : ℕ) :
    u ^ a * v ^ b * (u ^ a)⁻¹ * (v ^ b)⁻¹ = w ^ ((a * b : ℤ) * e) := by
  have huv : u * v = v * u * w ^ e := by
    calc
      u * v = w ^ e * v * u := heisenberg_uv_eq hcomm
      _ = v * w ^ e * u := by rw [(hvw.zpow_right e).symm.eq]
      _ = v * (w ^ e * u) := by rw [mul_assoc]
      _ = v * (u * w ^ e) := by rw [(huw.zpow_right e).symm.eq]
      _ = v * u * w ^ e := by rw [mul_assoc]
  have h1 : ∀ n : ℕ, u * v ^ n = v ^ n * u * w ^ ((n : ℤ) * e) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        u * v ^ (n + 1) = (u * v ^ n) * v := by rw [pow_succ, mul_assoc]
        _ = v ^ n * (u * v) * w ^ ((n : ℤ) * e) := by
            rw [ih, mul_assoc, (hvw.zpow_right ((n : ℤ) * e)).symm.eq]
            simp only [mul_assoc]
        _ = v ^ n * (v * u * w ^ e) * w ^ ((n : ℤ) * e) := by rw [huv]
        _ = v ^ (n + 1) * u * (w ^ e * w ^ ((n : ℤ) * e)) := by
            rw [pow_succ]; simp only [mul_assoc]
        _ = v ^ (n + 1) * u * w ^ (((n + 1 : ℕ) : ℤ) * e) := by
            rw [← zpow_add]; congr 2; push_cast; ring
  have h2 : ∀ m : ℕ, u ^ m * v ^ b = v ^ b * u ^ m * w ^ ((m * b : ℤ) * e) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        u ^ (m + 1) * v ^ b = u * (u ^ m * v ^ b) := by rw [pow_succ', mul_assoc]
        _ = u * (v ^ b * u ^ m * w ^ ((m * b : ℤ) * e)) := by rw [ih]
        _ = (u * v ^ b) * u ^ m * w ^ ((m * b : ℤ) * e) := by simp only [mul_assoc]
        _ = (v ^ b * u * w ^ ((b : ℤ) * e)) * u ^ m * w ^ ((m * b : ℤ) * e) := by rw [h1 b]
        _ = v ^ b * u * u ^ m * (w ^ ((b : ℤ) * e) * w ^ ((m * b : ℤ) * e)) := by
            have hcm : w ^ ((b : ℤ) * e) * u ^ m = u ^ m * w ^ ((b : ℤ) * e) :=
              ((huw.pow_left m).zpow_right ((b : ℤ) * e)).symm.eq
            calc
              v ^ b * u * w ^ ((b : ℤ) * e) * u ^ m * w ^ ((m * b : ℤ) * e)
                  = v ^ b * u * (w ^ ((b : ℤ) * e) * u ^ m) * w ^ ((m * b : ℤ) * e) := by
                      simp only [mul_assoc]
              _ = v ^ b * u * (u ^ m * w ^ ((b : ℤ) * e)) * w ^ ((m * b : ℤ) * e) := by rw [hcm]
              _ = v ^ b * u * u ^ m * (w ^ ((b : ℤ) * e) * w ^ ((m * b : ℤ) * e)) := by
                      simp only [mul_assoc]
        _ = v ^ b * u ^ (m + 1) * w ^ ((((m + 1 : ℕ) : ℤ) * b) * e) := by
            rw [pow_succ', ← zpow_add]
            have hexp : (b : ℤ) * e + (m : ℤ) * (b : ℤ) * e = ((m + 1 : ℕ) : ℤ) * (b : ℤ) * e := by
              push_cast; ring
            rw [hexp]
            simp only [mul_assoc]
  have hca : w ^ ((a * b : ℤ) * e) * (u ^ a)⁻¹ = (u ^ a)⁻¹ * w ^ ((a * b : ℤ) * e) :=
    ((huw.pow_left a).inv_left.zpow_right ((a * b : ℤ) * e)).symm.eq
  have hcb : w ^ ((a * b : ℤ) * e) * (v ^ b)⁻¹ = (v ^ b)⁻¹ * w ^ ((a * b : ℤ) * e) :=
    ((hvw.pow_left b).inv_left.zpow_right ((a * b : ℤ) * e)).symm.eq
  calc
    u ^ a * v ^ b * (u ^ a)⁻¹ * (v ^ b)⁻¹
        = v ^ b * u ^ a * (w ^ ((a * b : ℤ) * e) * (u ^ a)⁻¹) * (v ^ b)⁻¹ := by
            rw [h2 a]; simp only [mul_assoc]
    _ = v ^ b * u ^ a * (u ^ a)⁻¹ * (w ^ ((a * b : ℤ) * e) * (v ^ b)⁻¹) := by
            rw [hca]; simp only [mul_assoc]
    _ = v ^ b * u ^ a * (u ^ a)⁻¹ * (v ^ b)⁻¹ * w ^ ((a * b : ℤ) * e) := by
            rw [hcb]; simp only [mul_assoc]
    _ = w ^ ((a * b : ℤ) * e) := by simp [mul_assoc]

/-- Quadratic fourth-power scaling of a Heisenberg triple: `[u^4, v^4] = (w^4)^(4e)`. -/
lemma heisenberg_scale_four {H : Type*} [Group H] {u v w : H} {e : ℤ}
    (huw : Commute u w) (hvw : Commute v w)
    (hcomm : u * v * u⁻¹ * v⁻¹ = w ^ e) :
    (u ^ (4 : ℤ)) * (v ^ (4 : ℤ)) * (u ^ (4 : ℤ))⁻¹ * (v ^ (4 : ℤ))⁻¹ =
      (w ^ (4 : ℤ)) ^ (4 * e) := by
  have h := heisenberg_commutator_pow huw hvw hcomm 4 4
  have hpow : w ^ ((((4 : ℕ) : ℤ) * ((4 : ℕ) : ℤ)) * e) = (w ^ (4 : ℤ)) ^ (4 * e) := by
    rw [← zpow_mul]
    congr 1
    ring
  have h4u : u ^ (4 : ℤ) = u ^ (4 : ℕ) := by norm_cast
  have h4v : v ^ (4 : ℤ) = v ^ (4 : ℕ) := by norm_cast
  rw [h4u, h4v, h, hpow]

end HigherRank.Proof
end
