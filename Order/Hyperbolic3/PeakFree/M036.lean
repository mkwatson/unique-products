/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.AxisGap
public import Order.Hyperbolic3.M036.Certificate
public import Order.Hyperbolic3.M036.Frame

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bridge to `π₁(m036(-3, 2))` and low-depth obstruction

This file proves Theorems 11 and 12 of `UPMech`:

* `UPMech.M036.m036_peakFree_of_cover` (Theorem 11): any verified boundary covering
  `Boundary.Cover H pool` (with `Boundary.Full M pool`) certifies `IsPeakFree (sl2Pairing m036Subgroup)`.
* `UPMech.M036.m036_not_depthOne_peakFree` (Theorem 12): `m036Subgroup` fails both depth-1
  peak-freeness and `AxisGap`, witnessed at the explicit rational boundary point `t = -i`,
  `u = 1/4 - 3/4 i`.
-/

@[expose] public section

namespace UPMech.M036

open Complex Matrix Finset UPMech UPMech.Game UPMech.Hierarchy UPMech.SL2 UPMech.AxisGap

noncomputable section

/-! ### Part 1: Theorem 11 (`m036` bridge from `Boundary.Cover` to `IsPeakFree`) -/

/-- Explicit matrix entries of `m036SL2 g`. -/
private lemma m036SL2_coe (g : Five.G) :
    (m036SL2 g).1 = !![(M036.Rep.ρ g).a, (M036.Rep.ρ g).b;
      (M036.Rep.ρ g).c, (M036.Rep.ρ g).d] := rfl

/-- Convert `Boundary.Mat` to `SL2C` agrees with `Boundary.act` on `ℂ × ℂ`. -/
private lemma sl2Act_m036SL2 (g : Five.G) (v : ℂ × ℂ) :
    sl2Act (m036SL2 g) v = Boundary.act (M036.Rep.ρ g) v := by
  apply Prod.ext <;> simp [sl2Act, m036SL2_coe, Boundary.act]

/-- Pullback of `sl2Pairing m036Subgroup` to `Five.G` given injectivity of `M036.Rep.ρ`. -/
private def m036ModelPairing (M : Boundary.Model) (hρ : M.ρ = M036.Rep.ρ) :
    SeparatingPairing Five.G (ℂ × ℂ) :=
  (sl2Pairing m036Subgroup).pullback m036SL2.rangeRestrict (by
    intro g₁ g₂ heq
    have hval : m036SL2 g₁ = m036SL2 g₂ := congrArg Subtype.val heq
    have hmat : M036.Rep.ρ g₁ = M036.Rep.ρ g₂ := by
      have h00 := congrArg (fun X : SL2C ↦ X.1 0 0) hval
      have h01 := congrArg (fun X : SL2C ↦ X.1 0 1) hval
      have h10 := congrArg (fun X : SL2C ↦ X.1 1 0) hval
      have h11 := congrArg (fun X : SL2C ↦ X.1 1 1) hval
      simp only [m036SL2_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h00 h01 h10 h11
      exact Character.same h00 h01 h10 h11
    exact M.inj (by rw [hρ]; exact hmat))

private lemma m036ModelPairing_act (M : Boundary.Model) (hρ : M.ρ = M036.Rep.ρ)
    (g : Five.G) (v : ℂ × ℂ) :
    (m036ModelPairing M hρ).act g v = Boundary.atG M g v := by
  change sl2Act (m036SL2 g) v = Boundary.act (M.ρ g) v
  rw [hρ, sl2Act_m036SL2]

private lemma m036ModelPairing_ω (M : Boundary.Model) (hρ : M.ρ = M036.Rep.ρ)
    (u v : ℂ × ℂ) :
    (m036ModelPairing M hρ).ω u v = Boundary.wedge u v := rfl

/-- Transport `PeakClosed` backwards along a `Boundary.Change`. -/
private lemma peakClosed_of_change [DecidableEq Five.G] (M : Boundary.Model)
    (hρ : M.ρ = M036.Rep.ρ) {g h : Five.G} (e : Boundary.Change M g h)
    {p q : Boundary.Vec} {S' T' : Finset Five.G}
    (hc : PeakClosed (m036ModelPairing M hρ) (e.R p) (e.R q) S' T') :
    ∀ {S T : Finset Five.G}, S' = S.image e.σ → T' = T.image e.σ →
      PeakClosed (m036ModelPairing M hρ) p q S T := by
  induction hc with
  | prune x' y' hx' hy' hgt =>
    intro S T hS hT
    subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    refine PeakClosed.prune x y hx hy ?_
    simp only [m036ModelPairing_act, m036ModelPairing_ω] at hgt ⊢
    rw [e.cov, e.cov, e.det, e.det] at hgt
    exact lt_of_mul_lt_mul_left hgt e.pos.le
  | branch x' y' hx' hy' _ ih =>
    intro S T hS hT
    subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    refine PeakClosed.branch x y hx hy fun k hk ht hs ↦ ?_
    have hσk : e.σ k ≠ 1 := fun h1 ↦ hk (e.σ.injective (h1.trans (map_one e.σ).symm))
    have ht' : ∀ t' ∈ T.image e.σ,
        ‖(m036ModelPairing M hρ).ω ((m036ModelPairing M hρ).act (e.σ k * e.σ x) (e.R p))
          ((m036ModelPairing M hρ).act t' (e.R q))‖ ≤
          ‖(m036ModelPairing M hρ).ω (e.R p) (e.R q)‖ := by
      intro t' ht'
      obtain ⟨t, htm, rfl⟩ := mem_image.mp ht'
      simp only [m036ModelPairing_act, m036ModelPairing_ω, ← map_mul, e.cov, e.det]
      exact mul_le_mul_of_nonneg_left (by simpa [m036ModelPairing_act, m036ModelPairing_ω] using ht t htm)
        e.pos.le
    have hs' : ∀ s' ∈ S.image e.σ,
        ‖(m036ModelPairing M hρ).ω ((m036ModelPairing M hρ).act s' (e.R p))
          ((m036ModelPairing M hρ).act (e.σ k * e.σ y) (e.R q))‖ ≤
          ‖(m036ModelPairing M hρ).ω (e.R p) (e.R q)‖ := by
      intro s' hs'
      obtain ⟨s, hsm, rfl⟩ := mem_image.mp hs'
      simp only [m036ModelPairing_act, m036ModelPairing_ω, ← map_mul, e.cov, e.det]
      exact mul_le_mul_of_nonneg_left (by simpa [m036ModelPairing_act, m036ModelPairing_ω] using hs s hsm)
        e.pos.le
    refine ih (e.σ k) hσk ht' hs' ?_ ?_
    · rw [image_insert, map_mul]
    · rw [image_insert, map_mul]

/-- Transport `PeakClosed` backwards under nonzero vector rescaling. -/
private lemma peakClosed_of_rescale [DecidableEq Five.G] (M : Boundary.Model)
    (hρ : M.ρ = M036.Rep.ρ) {c d : ℂ} (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    {p q : Boundary.Vec} {S T : Finset Five.G}
    (hc : PeakClosed (m036ModelPairing M hρ) (Boundary.scale c p) (Boundary.scale d q) S T) :
    PeakClosed (m036ModelPairing M hρ) p q S T := by
  have hcd : 0 < ‖c‖ * ‖d‖ := mul_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hd0)
  induction hc with
  | prune x y hx hy hgt =>
    refine PeakClosed.prune x y hx hy ?_
    simp only [m036ModelPairing_act, m036ModelPairing_ω, Boundary.scale_act, Boundary.scale_wedge,
      norm_mul] at hgt ⊢
    exact lt_of_mul_lt_mul_left hgt hcd.le
  | branch x y hx hy _ ih =>
    refine PeakClosed.branch x y hx hy fun k hk ht hs ↦ ?_
    refine ih k hk (fun t htm ↦ ?_) (fun s hsm ↦ ?_)
    · simp only [m036ModelPairing_act, m036ModelPairing_ω, Boundary.scale_act, Boundary.scale_wedge,
        norm_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [m036ModelPairing_act, m036ModelPairing_ω] using ht t htm) hcd.le
    · simp only [m036ModelPairing_act, m036ModelPairing_ω, Boundary.scale_act, Boundary.scale_wedge,
        norm_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [m036ModelPairing_act, m036ModelPairing_ω] using hs s hsm) hcd.le

/-- Transport `PeakClosed` backwards under swapping `(p, q) ↔ (q, p)` and `(S, T) ↔ (T, S)`. -/
private lemma peakClosed_of_swap [DecidableEq Five.G] (M : Boundary.Model)
    (hρ : M.ρ = M036.Rep.ρ) {p q : Boundary.Vec} {S T : Finset Five.G}
    (hc : PeakClosed (m036ModelPairing M hρ) q p T S) :
    PeakClosed (m036ModelPairing M hρ) p q S T := by
  induction hc with
  | prune y x hy hx hgt =>
    refine PeakClosed.prune x y hx hy ?_
    simp only [m036ModelPairing_act, m036ModelPairing_ω] at hgt ⊢
    rwa [Boundary.flip (Boundary.atG M x p), Boundary.flip p q, norm_neg, norm_neg] at hgt
  | branch y x hy hx _ ih =>
    refine PeakClosed.branch x y hx hy fun k hk ht hs ↦ ?_
    refine ih k hk (fun s hsm ↦ ?_) (fun t htm ↦ ?_)
    · simp only [m036ModelPairing_act, m036ModelPairing_ω]
      rw [Boundary.flip (Boundary.atG M s p), Boundary.flip p q, norm_neg, norm_neg]
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using hs s hsm
    · simp only [m036ModelPairing_act, m036ModelPairing_ω]
      rw [Boundary.flip (Boundary.atG M (k * x) p), Boundary.flip p q, norm_neg, norm_neg]
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using ht t htm

/-- Convert any verified `Boundary.Closed` tree into `PeakClosed` on every superset `(S, T)`
containing `{1, H.a}`. -/
private lemma peakClosed_of_boundaryClosed (M : Boundary.Model)
    (hρ : M.ρ = M036.Rep.ρ) (H : Boundary.Frame M) (pool : Finset Five.G)
    (hfull : Boundary.Full M pool) {p q : Boundary.Vec} {K L : ℝ}
    (hk : Boundary.Cap q (Boundary.atG M H.a q) ‖Boundary.wedge p q‖ K)
    (hl : Boundary.Cap p (Boundary.atG M H.a p) ‖Boundary.wedge p q‖ L)
    {U V : Finset Five.G} (hc : Boundary.Closed M pool p q K L U V) :
    ∀ {S T : Finset Five.G}, U ⊆ S → V ⊆ T →
      (1 : Five.G) ∈ S → H.a ∈ S → (1 : Five.G) ∈ T → H.a ∈ T →
      @PeakClosed _ _ _ (Classical.decEq Five.G) (m036ModelPairing M hρ) p q S T := by
  let _ : DecidableEq Five.G := Classical.decEq Five.G
  induction hc with
  | prune x y hx hy deny =>
    intro S T hUS hVT _ _ _ _
    exact PeakClosed.prune x y (hUS hx) (hVT hy)
      (by simpa [m036ModelPairing_act, m036ModelPairing_ω] using deny)
  | weaken hleft hright _ ih =>
    intro S T hUS hVT h1S haS h1T haT
    exact ih (hleft.trans hUS) (hright.trans hVT) h1S haS h1T haT
  | @branch U V i j hi hj lim pos valid small _ ih =>
    intro S T hUS hVT h1S haS h1T haT
    refine PeakClosed.branch i j (hUS hi) (hVT hj) fun k hk_ne ht hs ↦ ?_
    have ht' : ∀ t ∈ T, ‖Boundary.wedge (Boundary.atG M (k * i) p) (Boundary.atG M t q)‖ ≤
        ‖Boundary.wedge p q‖ := fun t htm ↦ by
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using ht t htm
    have hs' : ∀ s ∈ S, ‖Boundary.wedge (Boundary.atG M s p) (Boundary.atG M (k * j) q)‖ ≤
        ‖Boundary.wedge p q‖ := fun s hsm ↦ by
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using hs s hsm
    have hsize_ki : Boundary.size (Boundary.atG M (k * i) p) ≤ K := by
      apply hk.bound
      · simpa [Boundary.at_one] using ht' 1 h1T
      · exact ht' H.a haT
    have hsize_kj : Boundary.size (Boundary.atG M (k * j) q) ≤ L := by
      apply hl.bound
      · rw [Boundary.flip, norm_neg]; simpa [Boundary.at_one] using hs' 1 h1S
      · rw [Boundary.flip, norm_neg]; exact hs' H.a haS
    have hposs : Boundary.Possible M p q K L U V (k * i) (k * j) :=
      ⟨hsize_ki, hsize_kj, fun z hz ↦ ht' z (hVT hz), fun z hz ↦ hs' z (hUS hz)⟩
    have hF_le : Boundary.F (M.ρ k) ≤ lim := by
      have hki' : Boundary.size (Boundary.act (M.ρ k) (Boundary.atG M i p)) ≤ K := by
        change Boundary.size (Boundary.atG M k (Boundary.atG M i p)) ≤ K
        rwa [← Boundary.at_mul]
      have hkj' : Boundary.size (Boundary.act (M.ρ k) (Boundary.atG M j q)) ≤ L := by
        change Boundary.size (Boundary.atG M k (Boundary.atG M j q)) ≤ L
        rwa [← Boundary.at_mul]
      exact le_of_mul_le_mul_right
        ((Boundary.ceiling (M.ρ k) (Boundary.atG M i p) (Boundary.atG M j q) K L hki' hkj').trans valid)
        pos
    have hk_pool : k ∈ pool := hfull k hk_ne (hF_le.trans small)
    exact ih k hk_pool hk_ne hF_le hposs
      (insert_subset_insert _ hUS) (insert_subset_insert _ hVT)
      (mem_insert_of_mem h1S) (mem_insert_of_mem haS)
      (mem_insert_of_mem h1T) (mem_insert_of_mem haT)

/-- **Theorem 11 (`m036` bridge)**: any verified boundary covering `Boundary.Cover H pool` for
`M036.Rep.ρ` (with `Boundary.Full M pool`) certifies the coordinate-free criterion
`IsPeakFree (sl2Pairing m036Subgroup)`. -/
theorem m036_peakFree_of_cover (M : Boundary.Model) (hρ : M.ρ = M036.Rep.ρ)
    (H : Boundary.Frame M) (pool : Finset Five.G)
    (hfull : Boundary.Full M pool) (hcov : Boundary.Cover H pool) :
    IsPeakFree (sl2Pairing m036Subgroup) := by
  letI : DecidableEq Five.G := Classical.decEq Five.G
  letI : DecidableEq m036Subgroup := Classical.decEq m036Subgroup
  -- Step 1: prove `IsPeakFree (m036ModelPairing M hρ)`.
  have hpfM : IsPeakFree (m036ModelPairing M hρ) := by
    intro g₀ p q hbad
    have hnz : Boundary.wedge p q ≠ 0 := hbad.2.1
    have hne : Boundary.wedge (Boundary.atG M g₀ p) q ≠ Boundary.wedge p (Boundary.atG M g₀ q) := by
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using hbad.2.2.1
    have hl : ‖Boundary.wedge (Boundary.atG M g₀ p) q‖ ≤ ‖Boundary.wedge p q‖ := by
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using hbad.2.2.2.1
    have hr : ‖Boundary.wedge p (Boundary.atG M g₀ q)‖ ≤ ‖Boundary.wedge p q‖ := by
      simpa [m036ModelPairing_act, m036ModelPairing_ω] using hbad.2.2.2.2
    have hshort : Boundary.Short M g₀ :=
      Boundary.short M g₀ (Boundary.sharp _ _ _ _ (Boundary.cross M g₀ p q) hne hl hr)
    obtain ⟨e₁⟩ := H.partner g₀ hshort
    -- Transfer `(g₀, p, q)` to `(H.a, p₁, q₁)`.
    let p₁ := e₁.R p
    let q₁ := e₁.R q
    have himg : ({1, H.a} : Finset Five.G) = ({1, g₀} : Finset Five.G).image e₁.σ := by
      simp [image_insert, map_one, e₁.send]
    refine peakClosed_of_change M hρ e₁ ?_ himg himg
    have hnz₁ : Boundary.wedge p₁ q₁ ≠ 0 :=
      norm_pos_iff.mp (by dsimp only [p₁, q₁]; rw [e₁.det]; exact mul_pos e₁.pos (norm_pos_iff.mpr hnz))
    have hl₁ : ‖Boundary.wedge (Boundary.atG M H.a p₁) q₁‖ ≤ ‖Boundary.wedge p₁ q₁‖ := by
      dsimp only [p₁, q₁]
      have hcov := e₁.cov g₀ p
      rw [e₁.send] at hcov
      rw [hcov, e₁.det, e₁.det]
      exact mul_le_mul_of_nonneg_left hl e₁.pos.le
    have hr₁ : ‖Boundary.wedge p₁ (Boundary.atG M H.a q₁)‖ ≤ ‖Boundary.wedge p₁ q₁‖ := by
      dsimp only [p₁, q₁]
      have hcov := e₁.cov g₀ q
      rw [e₁.send] at hcov
      rw [hcov, e₁.det, e₁.det]
      exact mul_le_mul_of_nonneg_left hr e₁.pos.le
    -- Both coordinates of `p₁` and `q₁` are nonzero since `1 < ‖H.l‖`.
    have hL1 : 1 < ‖H.l‖ := by linarith [H.big]
    have hnoexp : ∀ {c d : ℂ}, 1 < ‖c‖ → d ≠ 0 → ¬ ‖c * d‖ ≤ ‖d‖ := fun ha hb ↦ by
      rw [norm_mul]; exact not_le.mpr (by simpa using mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hb))
    have hp1_ne : p₁.1 ≠ 0 := fun h0 ↦ by
      have he : Boundary.wedge p₁ (Boundary.atG M H.a q₁) = H.l * Boundary.wedge p₁ q₁ := by
        simp [Boundary.atG, H.matrix, Boundary.act, Boundary.diag, Boundary.wedge, h0]; ring
      rw [he] at hr₁; exact hnoexp hL1 hnz₁ hr₁
    have hp2_ne : p₁.2 ≠ 0 := fun h0 ↦ by
      have he : Boundary.wedge (Boundary.atG M H.a p₁) q₁ = H.l * Boundary.wedge p₁ q₁ := by
        simp [Boundary.atG, H.matrix, Boundary.act, Boundary.diag, Boundary.wedge, h0]; ring
      rw [he] at hl₁; exact hnoexp hL1 hnz₁ hl₁
    have hq1_ne : q₁.1 ≠ 0 := fun h0 ↦ by
      have he : Boundary.wedge (Boundary.atG M H.a p₁) q₁ = H.l * Boundary.wedge p₁ q₁ := by
        simp [Boundary.atG, H.matrix, Boundary.act, Boundary.diag, Boundary.wedge, h0]; ring
      rw [he] at hl₁; exact hnoexp hL1 hnz₁ hl₁
    have hq2_ne : q₁.2 ≠ 0 := fun h0 ↦ by
      have he : Boundary.wedge p₁ (Boundary.atG M H.a q₁) = H.l * Boundary.wedge p₁ q₁ := by
        simp [Boundary.atG, H.matrix, Boundary.act, Boundary.diag, Boundary.wedge, h0]; ring
      rw [he] at hr₁; exact hnoexp hL1 hnz₁ hr₁
    -- Helper: close any normalized rays `(1, t), (u, 1)` with `t ≠ 0`, `‖t * u‖ ≤ 1`, and the left bound.
    have hclose_rays : ∀ (t u : ℂ), t ≠ 0 → ‖t * u‖ ≤ 1 →
        ‖Boundary.wedge (Boundary.atG M H.a (1, t)) (u, 1)‖ ≤ ‖Boundary.wedge (1, t) (u, 1)‖ →
        PeakClosed (m036ModelPairing M hρ) (1, t) (u, 1) {1, H.a} {1, H.a} := by
      intro t u ht_ne htu hleft_tu
      have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
      obtain ⟨k, hlow, hhigh⟩ := exists_mem_Ico_zpow (inv_pos.mpr ht_pos) hL1
      obtain ⟨e₂, d, hd_norm, hd_R⟩ := H.powers k
      have hd_pos : 0 < ‖d‖ := by rw [hd_norm]; exact zpow_pos (by linarith) _
      have hd_ne : d ≠ 0 := norm_pos_iff.mp hd_pos
      have himg₂ : ({1, H.a} : Finset Five.G) = ({1, H.a} : Finset Five.G).image e₂.σ := by
        simp [image_insert, map_one, e₂.send]
      refine peakClosed_of_change M hρ e₂ ?_ himg₂ himg₂
      -- Rescale `e₂.R (1, t) = (1, d * t)` and `e₂.R (u, 1) = (u, d) = d • (u / d, 1)`.
      have hRp : e₂.R (1, t) = (1, d * t) := hd_R (1, t)
      have hRq : Boundary.scale d⁻¹ (e₂.R (u, 1)) = (u / d, 1) := by
        rw [hd_R (u, 1)]; apply Prod.ext <;> simp [Boundary.scale, div_eq_mul_inv, mul_comm, hd_ne]
      rw [hRp]
      refine peakClosed_of_rescale M hρ one_ne_zero (inv_ne_zero hd_ne) ?_
      have hsc1 : Boundary.scale (1 : ℂ) (1, d * t) = (1, d * t) := by
        apply Prod.ext <;> simp [Boundary.scale]
      rw [hsc1, hRq]
      set t' : ℂ := d * t
      set u' : ℂ := u / d
      have ht'_le : ‖t'‖ ≤ 1 := by
        dsimp only [t']; rw [norm_mul, hd_norm]
        simpa [ht_pos.ne'] using mul_le_mul_of_nonneg_right hlow ht_pos.le
      have hl_t' : 1 ≤ ‖H.l‖ * ‖t'‖ := by
        dsimp only [t']; rw [norm_mul, hd_norm]
        rw [zpow_add₀ (by linarith : ‖H.l‖ ≠ 0), zpow_one] at hhigh
        have hkey := (inv_lt_iff_one_lt_mul₀ ht_pos).mp hhigh
        linarith
      have htu' : ‖t' * u'‖ ≤ 1 := by
        have : t' * u' = t * u := by dsimp only [t', u']; field_simp [hd_ne]
        rw [this]; exact htu
      have hleft' : ‖Boundary.wedge (Boundary.atG M H.a (1, t')) (u', 1)‖ ≤
          ‖Boundary.wedge (1, t') (u', 1)‖ := by
        have h1 : (1, t') = e₂.R (1, t) := hRp.symm
        have h2 : (u', 1) = Boundary.scale d⁻¹ (e₂.R (u, 1)) := hRq.symm
        have hcov2 := e₂.cov H.a (1, t)
        rw [e₂.send] at hcov2
        rw [h1, h2, hcov2]
        have h1s : Boundary.scale (1 : ℂ) (e₂.R (Boundary.atG M H.a (1, t))) =
            e₂.R (Boundary.atG M H.a (1, t)) := by apply Prod.ext <;> simp [Boundary.scale]
        have h2s : Boundary.scale (1 : ℂ) (e₂.R (1, t)) = e₂.R (1, t) := by
          apply Prod.ext <;> simp [Boundary.scale]
        calc ‖Boundary.wedge (e₂.R (Boundary.atG M H.a (1, t))) (Boundary.scale d⁻¹ (e₂.R (u, 1)))‖
            = ‖1 * d⁻¹ * Boundary.wedge (e₂.R (Boundary.atG M H.a (1, t))) (e₂.R (u, 1))‖ := by
              rw [← Boundary.scale_wedge (1 : ℂ) d⁻¹, h1s]
          _ = ‖d⁻¹‖ * (e₂.c * ‖Boundary.wedge (Boundary.atG M H.a (1, t)) (u, 1)‖) := by
              rw [one_mul, norm_mul, e₂.det]
          _ ≤ ‖d⁻¹‖ * (e₂.c * ‖Boundary.wedge (1, t) (u, 1)‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleft_tu e₂.pos.le) (norm_nonneg _)
          _ = ‖1 * d⁻¹ * Boundary.wedge (e₂.R (1, t)) (e₂.R (u, 1))‖ := by
              rw [one_mul, norm_mul, e₂.det]
          _ = ‖Boundary.wedge (e₂.R (1, t)) (Boundary.scale d⁻¹ (e₂.R (u, 1)))‖ := by
              rw [← Boundary.scale_wedge (1 : ℂ) d⁻¹, h2s]
      have hreg : Boundary.Region t' u' := by
        have hht' : 649 / 1000 ≤ ‖t'‖ := by nlinarith [H.big, H.small, norm_nonneg t']
        have hhu' : ‖u'‖ ≤ 1541 / 1000 := by
          rw [norm_mul] at htu'
          nlinarith [H.big, H.small, mul_le_mul_of_nonneg_left htu' (norm_nonneg H.l),
            mul_le_mul_of_nonneg_right hl_t' (norm_nonneg u')]
        refine ⟨hht', ht'_le, ?_, hhu', htu'⟩
        have he : H.l = Boundary.wedge (Boundary.atG M H.a (1, t')) (u', 1) + H.μ * (t' * u') := by
          simp [Boundary.atG, H.matrix, Boundary.act, Boundary.diag, Boundary.wedge]; ring
        have hk_tri := norm_add_le (Boundary.wedge (Boundary.atG M H.a (1, t')) (u', 1)) (H.μ * (t' * u'))
        rw [← he, norm_mul] at hk_tri
        have hr_tri : ‖Boundary.wedge (1, t') (u', 1)‖ ≤ 1 + ‖t' * u'‖ := by
          simpa [Boundary.wedge] using norm_sub_le (1 : ℂ) (t' * u')
        have hμ_le : ‖H.μ‖ ≤ 7 / 10 := by
          have h := congrArg norm H.inv
          rw [norm_mul, norm_one] at h
          nlinarith [H.big, norm_nonneg H.μ]
        have hlo := mul_le_mul_of_nonneg_right hμ_le (norm_nonneg (t' * u'))
        have hhi : ‖t' * u'‖ ≤ ‖u'‖ := by
          rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right ht'_le (norm_nonneg u')
        linarith [H.big]
      rcases hcov t' u' hreg with hL_deny | hR_deny | ⟨K, L, hCapK, hCapL, hClosed⟩
      · exact PeakClosed.prune H.a 1 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
          (by simpa [m036ModelPairing_act, m036ModelPairing_ω, Boundary.at_one] using hL_deny)
      · exact PeakClosed.prune 1 H.a (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
          (by simpa [m036ModelPairing_act, m036ModelPairing_ω, Boundary.at_one] using hR_deny)
      · exact peakClosed_of_boundaryClosed M hρ H pool hfull hCapK hCapL hClosed
          Subset.rfl Subset.rfl (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    -- Normalize `(p₁, q₁)` to `(1, t), (u, 1)` and swap if `1 < ‖t * u‖`.
    set t : ℂ := p₁.2 / p₁.1
    set u : ℂ := q₁.1 / q₁.2
    have ht_ne : t ≠ 0 := div_ne_zero hp2_ne hp1_ne
    have hu_ne : u ≠ 0 := div_ne_zero hq1_ne hq2_ne
    have hsp : Boundary.scale p₁.1⁻¹ p₁ = (1, t) := by
      apply Prod.ext <;> simp [Boundary.scale, t, div_eq_mul_inv, mul_comm, hp1_ne]
    have hsq : Boundary.scale q₁.2⁻¹ q₁ = (u, 1) := by
      apply Prod.ext <;> simp [Boundary.scale, u, div_eq_mul_inv, mul_comm, hq2_ne]
    refine peakClosed_of_rescale M hρ (inv_ne_zero hp1_ne) (inv_ne_zero hq2_ne) ?_
    rw [hsp, hsq]
    have hl_tu : ‖Boundary.wedge (Boundary.atG M H.a (1, t)) (u, 1)‖ ≤ ‖Boundary.wedge (1, t) (u, 1)‖ := by
      rw [← hsp, ← hsq]
      simp only [Boundary.scale_act, Boundary.scale_wedge, norm_mul]
      exact mul_le_mul_of_nonneg_left hl₁ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hr_tu : ‖Boundary.wedge (1, t) (Boundary.atG M H.a (u, 1))‖ ≤ ‖Boundary.wedge (1, t) (u, 1)‖ := by
      rw [← hsp, ← hsq]
      simp only [Boundary.scale_act, Boundary.scale_wedge, norm_mul]
      exact mul_le_mul_of_nonneg_left hr₁ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    by_cases htu : ‖t * u‖ ≤ 1
    · exact hclose_rays t u ht_ne htu hl_tu
    · refine peakClosed_of_swap M hρ ?_
      refine peakClosed_of_rescale M hρ (inv_ne_zero hu_ne) (inv_ne_zero ht_ne) ?_
      have hs1 : Boundary.scale u⁻¹ (u, 1) = (1, u⁻¹) := by
        apply Prod.ext <;> simp [Boundary.scale, hu_ne]
      have hs2 : Boundary.scale t⁻¹ (1, t) = (t⁻¹, 1) := by
        apply Prod.ext <;> simp [Boundary.scale, ht_ne]
      rw [hs1, hs2]
      have htu' : ‖u⁻¹ * t⁻¹‖ ≤ 1 := by
        rw [← mul_inv_rev, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge htu)
      have hl' : ‖Boundary.wedge (Boundary.atG M H.a (1, u⁻¹)) (t⁻¹, 1)‖ ≤
          ‖Boundary.wedge (1, u⁻¹) (t⁻¹, 1)‖ := by
        rw [← hs1, ← hs2]
        simp only [Boundary.scale_act, Boundary.scale_wedge, norm_mul]
        rw [Boundary.flip (1, t) (Boundary.atG M H.a (u, 1)), Boundary.flip (1, t) (u, 1),
          norm_neg, norm_neg]
        exact mul_le_mul_of_nonneg_left hr_tu (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact hclose_rays u⁻¹ t⁻¹ (inv_ne_zero hu_ne) htu' hl'
  -- Step 2: transport `IsPeakFree` from `Five.G` to `m036Subgroup` via the inverse isomorphism.
  have hbij : Function.Bijective m036SL2.rangeRestrict := by
    refine ⟨?_, m036SL2.rangeRestrict_surjective⟩
    intro g₁ g₂ heq
    have hval : m036SL2 g₁ = m036SL2 g₂ := congrArg Subtype.val heq
    have hmat : M036.Rep.ρ g₁ = M036.Rep.ρ g₂ := by
      have h00 := congrArg (fun X : SL2C ↦ X.1 0 0) hval
      have h01 := congrArg (fun X : SL2C ↦ X.1 0 1) hval
      have h10 := congrArg (fun X : SL2C ↦ X.1 1 0) hval
      have h11 := congrArg (fun X : SL2C ↦ X.1 1 1) hval
      simp only [m036SL2_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h00 h01 h10 h11
      exact Character.same h00 h01 h10 h11
    exact M.inj (by rw [hρ]; exact hmat)
  let eIso : Five.G ≃* m036Subgroup := MulEquiv.ofBijective m036SL2.rangeRestrict hbij
  have hpull := UPMech.Hierarchy.peakFree_of_injective (m036ModelPairing M hρ)
    eIso.symm.toMonoidHom eIso.symm.injective hpfM
  -- The double pullback `((sl2Pairing m036Subgroup).pullback eIso).pullback eIso.symm` has the
  -- exact same action and pairing as `sl2Pairing m036Subgroup`.
  have hact_eq : ∀ (x : m036Subgroup) (v : ℂ × ℂ),
      ((m036ModelPairing M hρ).pullback eIso.symm.toMonoidHom eIso.symm.injective).act x v =
        (sl2Pairing m036Subgroup).act x v := by
    intro x v
    change sl2Act (m036SL2.rangeRestrict (eIso.symm x)).1 v = sl2Act x.1 v
    have : m036SL2.rangeRestrict (eIso.symm x) = x := eIso.apply_symm_apply x
    rw [this]
  have hω_eq : ∀ u v : ℂ × ℂ,
      ((m036ModelPairing M hρ).pullback eIso.symm.toMonoidHom eIso.symm.injective).ω u v =
        (sl2Pairing m036Subgroup).ω u v := fun _ _ ↦ rfl
  have htrans : ∀ {p q : ℂ × ℂ} {S T : Finset m036Subgroup},
      PeakClosed ((m036ModelPairing M hρ).pullback eIso.symm.toMonoidHom eIso.symm.injective) p q S T →
      PeakClosed (sl2Pairing m036Subgroup) p q S T := by
    intro p q S T hc
    induction hc with
    | prune x y hx hy hgt =>
      exact PeakClosed.prune x y hx hy (by rw [hω_eq, hω_eq, hact_eq, hact_eq] at hgt; exact hgt)
    | branch x y hx hy _ ih =>
      refine PeakClosed.branch x y hx hy fun k hk ht hs ↦ ?_
      refine ih k hk (fun t htm ↦ ?_) (fun s hsm ↦ ?_)
      · rw [hω_eq, hω_eq, hact_eq, hact_eq]; exact ht t htm
      · rw [hω_eq, hω_eq, hact_eq, hact_eq]; exact hs s hsm
  intro g p q hbad
  refine htrans (hpull g p q ⟨hbad.1, ?_, ?_, ?_, ?_⟩)
  · rw [hω_eq]; exact hbad.2.1
  · rw [hω_eq, hω_eq, hact_eq, hact_eq]; exact hbad.2.2.1
  · rw [hω_eq, hω_eq, hact_eq]; exact hbad.2.2.2.1
  · rw [hω_eq, hω_eq, hact_eq]; exact hbad.2.2.2.2

/-! ### Part 2: Theorem 12 (`m036` low-depth obstruction at `t = -i, u = 1/4 - 3/4 i`) -/

/-- `m036Subgroup` has no element of order `2` unconditionally, via `M036.Rep.ρ_sq_eq_one`. -/
lemma m036Subgroup_noOrderTwo : NoOrderTwo m036Subgroup := by
  rintro ⟨_, ⟨g, rfl⟩⟩ hsq
  have hmul : Character.mul (M036.Rep.ρ g) (M036.Rep.ρ g) = Character.idM := by
    have hval : m036SL2 (g * g) = 1 := by
      rw [map_mul]
      exact congrArg Subtype.val hsq
    have h00 := congrArg (fun X : SL2C ↦ X.1 0 0) hval
    have h01 := congrArg (fun X : SL2C ↦ X.1 0 1) hval
    have h10 := congrArg (fun X : SL2C ↦ X.1 1 0) hval
    have h11 := congrArg (fun X : SL2C ↦ X.1 1 1) hval
    simp only [m036SL2_coe, M036.Rep.ρ_mul_mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      at h00 h01 h10 h11
    exact Character.same h00 h01 h10 h11
  have hid := M036.Rep.ρ_sq_eq_one g hmul
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m036SL2_coe, hid, Character.idM, Boundary.diag]

end -- end noncomputable section for computable rational interval arithmetic

/-! #### Verified rational interval arithmetic for the 10 explicit determinant bounds -/

private abbrev QIv := ℚ × ℚ
private abbrev QCIv := QIv × QIv

private def inIv (x : ℝ) (I : QIv) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)
private def inCIv (z : ℂ) (C : QCIv) : Prop := inIv z.re C.1 ∧ inIv z.im C.2

private def ivAdd (a b : QIv) : QIv := (a.1 + b.1, a.2 + b.2)
private def ivSub (a b : QIv) : QIv := (a.1 - b.2, a.2 - b.1)
private def ivNeg (a : QIv) : QIv := (-a.2, -a.1)
private def ivMul (a b : QIv) : QIv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
private def ivSqHi (a : QIv) : ℚ := max (a.1 * a.1) (a.2 * a.2)

private def civPt (re im : ℚ) : QCIv := ((re, re), (im, im))
private def civAdd (u v : QCIv) : QCIv := (ivAdd u.1 v.1, ivAdd u.2 v.2)
private def civSub (u v : QCIv) : QCIv := (ivSub u.1 v.1, ivSub u.2 v.2)
private def civNeg (u : QCIv) : QCIv := (ivNeg u.1, ivNeg u.2)
private def civMul (u v : QCIv) : QCIv :=
  (ivSub (ivMul u.1 v.1) (ivMul u.2 v.2), ivAdd (ivMul u.1 v.2) (ivMul u.2 v.1))
private def civNsqHi (u : QCIv) : ℚ := ivSqHi u.1 + ivSqHi u.2

private lemma inIv_add {x y : ℝ} {a b : QIv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x + y) (ivAdd a b) := by
  simp only [inIv, ivAdd, Rat.cast_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma inIv_sub {x y : ℝ} {a b : QIv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x - y) (ivSub a b) := by
  simp only [inIv, ivSub, Rat.cast_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma inIv_neg {x : ℝ} {a : QIv} (hx : inIv x a) : inIv (-x) (ivNeg a) := by
  simp only [inIv, ivNeg, Rat.cast_neg]; constructor <;> linarith [hx.1, hx.2]

private lemma inIv_mul {x y : ℝ} {a b : QIv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x * y) (ivMul a b) := by
  simp only [inIv, ivMul, Rat.cast_min, Rat.cast_max, Rat.cast_mul, le_max_iff, min_le_iff]
  have h1 : (a.1 : ℝ) ≤ x := hx.1
  have h2 : x ≤ (a.2 : ℝ) := hx.2
  have h3 : (b.1 : ℝ) ≤ y := hy.1
  have h4 : y ≤ (b.2 : ℝ) := hy.2
  constructor
  · by_cases hy0 : 0 ≤ y
    · have : (a.1 : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right h1 hy0
      by_cases ha0 : 0 ≤ (a.1 : ℝ)
      · left; left; linarith [mul_le_mul_of_nonneg_left h3 ha0]
      · left; right; linarith [mul_le_mul_of_nonpos_left h4 (le_of_not_ge ha0)]
    · have : (a.2 : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right h2 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.2 : ℝ)
      · right; left; linarith [mul_le_mul_of_nonneg_left h3 ha0]
      · right; right; linarith [mul_le_mul_of_nonpos_left h4 (le_of_not_ge ha0)]
  · by_cases hy0 : 0 ≤ y
    · have : x * y ≤ (a.2 : ℝ) * y := mul_le_mul_of_nonneg_right h2 hy0
      by_cases ha0 : 0 ≤ (a.2 : ℝ)
      · right; right; linarith [mul_le_mul_of_nonneg_left h4 ha0]
      · right; left; linarith [mul_le_mul_of_nonpos_left h3 (le_of_not_ge ha0)]
    · have : x * y ≤ (a.1 : ℝ) * y := mul_le_mul_of_nonpos_right h1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.1 : ℝ)
      · left; right; linarith [mul_le_mul_of_nonneg_left h4 ha0]
      · left; left; linarith [mul_le_mul_of_nonpos_left h3 (le_of_not_ge ha0)]

private lemma sq_le_ivSqHi {x : ℝ} {a : QIv} (hx : inIv x a) : x * x ≤ (ivSqHi a : ℝ) := by
  simp only [ivSqHi, Rat.cast_max, Rat.cast_mul, le_max_iff]
  by_cases h0 : 0 ≤ x
  · right; nlinarith [hx.2]
  · left; nlinarith [hx.1]

private lemma inCIv_pt (re im : ℚ) : inCIv ⟨(re : ℝ), (im : ℝ)⟩ (civPt re im) :=
  ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

private lemma inCIv_add {u v : ℂ} {U V : QCIv} (hu : inCIv u U) (hv : inCIv v V) :
    inCIv (u + v) (civAdd U V) :=
  ⟨inIv_add hu.1 hv.1, inIv_add hu.2 hv.2⟩

private lemma inCIv_sub {u v : ℂ} {U V : QCIv} (hu : inCIv u U) (hv : inCIv v V) :
    inCIv (u - v) (civSub U V) :=
  ⟨inIv_sub hu.1 hv.1, inIv_sub hu.2 hv.2⟩

private lemma inCIv_neg {u : ℂ} {U : QCIv} (hu : inCIv u U) : inCIv (-u) (civNeg U) :=
  ⟨inIv_neg hu.1, inIv_neg hu.2⟩

private lemma inCIv_mul {u v : ℂ} {U V : QCIv} (hu : inCIv u U) (hv : inCIv v V) :
    inCIv (u * v) (civMul U V) := by
  simp only [inCIv, civMul, mul_re, mul_im]
  exact ⟨inIv_sub (inIv_mul hu.1 hv.1) (inIv_mul hu.2 hv.2),
    inIv_add (inIv_mul hu.1 hv.2) (inIv_mul hu.2 hv.1)⟩

private lemma normSq_le_of_inCIv {u : ℂ} {U : QCIv} {B : ℚ}
    (hu : inCIv u U) (hB : civNsqHi U ≤ B) : Complex.normSq u ≤ (B : ℝ) := by
  have h1 : Complex.normSq u ≤ (civNsqHi U : ℝ) := by
    rw [Complex.normSq_apply]
    simp only [civNsqHi, Rat.cast_add]
    exact add_le_add (sq_le_ivSqHi hu.1) (sq_le_ivSqHi hu.2)
  exact h1.trans (Rat.cast_le.mpr hB)

private structure QMat where
  a : QCIv
  b : QCIv
  c : QCIv
  d : QCIv

private def inMat (M : Boundary.Mat) (Q : QMat) : Prop :=
  inCIv M.a Q.a ∧ inCIv M.b Q.b ∧ inCIv M.c Q.c ∧ inCIv M.d Q.d

private def qMatMul (A B : QMat) : QMat :=
  ⟨civAdd (civMul A.a B.a) (civMul A.b B.c),
   civAdd (civMul A.a B.b) (civMul A.b B.d),
   civAdd (civMul A.c B.a) (civMul A.d B.c),
   civAdd (civMul A.c B.b) (civMul A.d B.d)⟩

private def qMatAdj (A : QMat) : QMat :=
  ⟨A.d, civNeg A.b, civNeg A.c, A.a⟩

private def qAct (A : QMat) (v : QCIv × QCIv) : QCIv × QCIv :=
  (civAdd (civMul A.a v.1) (civMul A.b v.2), civAdd (civMul A.c v.1) (civMul A.d v.2))

private def qWedge (u v : QCIv × QCIv) : QCIv :=
  civSub (civMul u.1 v.2) (civMul u.2 v.1)

private lemma inMat_mul {A B : Boundary.Mat} {QA QB : QMat}
    (hA : inMat A QA) (hB : inMat B QB) : inMat (Character.mul A B) (qMatMul QA QB) :=
  ⟨inCIv_add (inCIv_mul hA.1 hB.1) (inCIv_mul hA.2.1 hB.2.2.1),
   inCIv_add (inCIv_mul hA.1 hB.2.1) (inCIv_mul hA.2.1 hB.2.2.2),
   inCIv_add (inCIv_mul hA.2.2.1 hB.1) (inCIv_mul hA.2.2.2 hB.2.2.1),
   inCIv_add (inCIv_mul hA.2.2.1 hB.2.1) (inCIv_mul hA.2.2.2 hB.2.2.2)⟩

private lemma inMat_adj {A : Boundary.Mat} {QA : QMat} (hA : inMat A QA) :
    inMat (Character.adj A) (qMatAdj QA) :=
  ⟨hA.2.2.2, inCIv_neg hA.2.1, inCIv_neg hA.2.2.1, hA.1⟩

private lemma inVec_act {A : Boundary.Mat} {QA : QMat} {v : ℂ × ℂ} {QV : QCIv × QCIv}
    (hA : inMat A QA) (hv : inCIv v.1 QV.1 ∧ inCIv v.2 QV.2) :
    inCIv (Boundary.act A v).1 (qAct QA QV).1 ∧ inCIv (Boundary.act A v).2 (qAct QA QV).2 :=
  ⟨inCIv_add (inCIv_mul hA.1 hv.1) (inCIv_mul hA.2.1 hv.2),
   inCIv_add (inCIv_mul hA.2.2.1 hv.1) (inCIv_mul hA.2.2.2 hv.2)⟩

private lemma inCIv_wedge {u v : ℂ × ℂ} {QU QV : QCIv × QCIv}
    (hu : inCIv u.1 QU.1 ∧ inCIv u.2 QU.2) (hv : inCIv v.1 QV.1 ∧ inCIv v.2 QV.2) :
    inCIv (Boundary.wedge u v) (qWedge QU QV) :=
  inCIv_sub (inCIv_mul hu.1 hv.2) (inCIv_mul hu.2 hv.1)

/-! #### Explicit rational boxes for `M036.Rep` constants `l, μ, b0, c0, t` -/

private def boxT : QCIv := ((1 / 2, 1 / 2), (866 / 1000, 867 / 1000))
private def boxL : QCIv := ((35 / 100, 36 / 100), (149 / 100, 150 / 100))
private def boxMu : QCIv := ((14 / 100, 15 / 100), (-64 / 100, -63 / 100))
private def boxB0 : QCIv := ((-33 / 100, -32 / 100), (2 / 100, 3 / 100))
private def boxC0 : QCIv := ((10 / 100, 11 / 100), (-114 / 100, -113 / 100))
private def boxA : QMat := ⟨boxL, civPt 0 0, civPt 0 0, boxMu⟩
private def boxB : QMat := ⟨boxB0, boxC0, boxC0, civSub boxT boxB0⟩
private def boxP : QCIv × QCIv := (civPt 1 0, civPt 0 (-1))
private def boxQ : QCIv × QCIv := (civPt (1 / 4) (-3 / 4), civPt 1 0)

private lemma sqrt3_iv : (1732 : ℝ) / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1732 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1733 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt6_iv : (2449 : ℝ) / 1000 < Real.sqrt 6 ∧ Real.sqrt 6 < 2450 / 1000 := by
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2449 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2450 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt21_iv : (45825 : ℝ) / 10000 < Real.sqrt 21 ∧ Real.sqrt 21 < 45826 / 10000 := by
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 45825 / 10000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 45826 / 10000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma pRe_iv : (203 : ℝ) / 1000 < M036.Rep.pRe ∧ M036.Rep.pRe < 204 / 1000 := by
  obtain ⟨hlo, hhi⟩ := sqrt21_iv
  have hnn : 0 ≤ M036.Rep.pRe := Real.sqrt_nonneg _
  constructor <;> nlinarith [M036.Rep.pRe_sq]

private lemma pIm_iv : (2131 : ℝ) / 1000 < M036.Rep.pIm ∧ M036.Rep.pIm < 2132 / 1000 := by
  obtain ⟨hlo, hhi⟩ := sqrt21_iv
  have hnn : 0 ≤ M036.Rep.pIm := Real.sqrt_nonneg _
  constructor <;> nlinarith [M036.Rep.pIm_sq]

private lemma inCIv_t : inCIv M036.Rep.t boxT := by
  obtain ⟨s3l, s3h⟩ := sqrt3_iv
  refine ⟨⟨by norm_num [M036.Rep.t, boxT], by norm_num [M036.Rep.t, boxT]⟩,
    ⟨by simp [M036.Rep.t, boxT]; linarith, by simp [M036.Rep.t, boxT]; linarith⟩⟩

private lemma inCIv_l : inCIv M036.Rep.l boxL := by
  obtain ⟨s3l, s3h⟩ := sqrt3_iv
  obtain ⟨rl, rh⟩ := pRe_iv
  obtain ⟨il, ih⟩ := pIm_iv
  have hre : M036.Rep.l.re = (1 / 2 + M036.Rep.pRe) / 2 := by simp [M036.Rep.l, M036.Rep.t, M036.Rep.w0]
  have him : M036.Rep.l.im = (Real.sqrt 3 / 2 + M036.Rep.pIm) / 2 := by
    simp [M036.Rep.l, M036.Rep.t, M036.Rep.w0]
  refine ⟨⟨by simp [boxL]; linarith, by simp [boxL]; linarith⟩,
    ⟨by simp [boxL]; linarith, by simp [boxL]; linarith⟩⟩

private lemma inCIv_mu : inCIv M036.Rep.μ boxMu := by
  obtain ⟨s3l, s3h⟩ := sqrt3_iv
  obtain ⟨rl, rh⟩ := pRe_iv
  obtain ⟨il, ih⟩ := pIm_iv
  have hre : M036.Rep.μ.re = (1 / 2 - M036.Rep.pRe) / 2 := by simp [M036.Rep.μ, M036.Rep.t, M036.Rep.w0]
  have him : M036.Rep.μ.im = (Real.sqrt 3 / 2 - M036.Rep.pIm) / 2 := by
    simp [M036.Rep.μ, M036.Rep.t, M036.Rep.w0]
  refine ⟨⟨by simp [boxMu]; linarith, by simp [boxMu]; linarith⟩,
    ⟨by simp [boxMu]; linarith, by simp [boxMu]; linarith⟩⟩

private lemma inCIv_b0 : inCIv M036.Rep.b0 boxB0 := by
  obtain ⟨s3l, s3h⟩ := sqrt3_iv
  obtain ⟨rl, rh⟩ := pRe_iv
  obtain ⟨il, ih⟩ := pIm_iv
  obtain ⟨s21l, s21h⟩ := sqrt21_iv
  -- `w0 * b0 = 1 - t - μ * t`, so `b0 = (1 - t - μ * t) * conj(w0) / normSq(w0)`.
  have hnsq : Complex.normSq M036.Rep.w0 = Real.sqrt 21 := by
    rw [Complex.normSq_apply]
    simp only [M036.Rep.w0]
    nlinarith [M036.Rep.pRe_sq, M036.Rep.pIm_sq]
  have hnum : M036.Rep.b0 * (Real.sqrt 21 : ℂ) =
      (1 - M036.Rep.t - M036.Rep.μ * M036.Rep.t) * starRingEnd ℂ M036.Rep.w0 := by
    have heq := M036.Rep.b0_eq
    rw [M036.Rep.l_sub_μ] at heq
    have hmul : M036.Rep.w0 * starRingEnd ℂ M036.Rep.w0 = (Real.sqrt 21 : ℂ) := by
      rw [Complex.mul_conj, hnsq]
    calc M036.Rep.b0 * (Real.sqrt 21 : ℂ)
        = (M036.Rep.w0 * M036.Rep.b0) * starRingEnd ℂ M036.Rep.w0 := by rw [← hmul]; ring
      _ = (1 - M036.Rep.t - M036.Rep.μ * M036.Rep.t) * starRingEnd ℂ M036.Rep.w0 := by rw [heq]
  have hre_eq := congrArg Complex.re hnum
  have him_eq := congrArg Complex.im hnum
  have hμre : M036.Rep.μ.re = (1 / 2 - M036.Rep.pRe) / 2 := by simp [M036.Rep.μ, M036.Rep.t, M036.Rep.w0]
  have hμim : M036.Rep.μ.im = (Real.sqrt 3 / 2 - M036.Rep.pIm) / 2 := by
    simp [M036.Rep.μ, M036.Rep.t, M036.Rep.w0]
  simp only [mul_re, mul_im, sub_re, sub_im, one_re, one_im, conj_re, conj_im,
    ofReal_re, ofReal_im, mul_zero, sub_zero, add_zero, M036.Rep.t, M036.Rep.w0,
    hμre, hμim] at hre_eq him_eq
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [boxB0, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  · nlinarith [M036.Rep.pRe_sq, M036.Rep.pIm_sq, M036.Rep.pRe_mul_pIm]
  · nlinarith [M036.Rep.pRe_sq, M036.Rep.pIm_sq, M036.Rep.pRe_mul_pIm]
  · nlinarith [M036.Rep.pRe_sq, M036.Rep.pIm_sq, M036.Rep.pRe_mul_pIm]
  · nlinarith [M036.Rep.pRe_sq, M036.Rep.pIm_sq, M036.Rep.pRe_mul_pIm]

private lemma inCIv_c0 : inCIv M036.Rep.c0 boxC0 := by
  obtain ⟨s6l, s6h⟩ := sqrt6_iv
  obtain ⟨rl, rh⟩ := pRe_iv
  obtain ⟨il, ih⟩ := pIm_iv
  obtain ⟨s21l, s21h⟩ := sqrt21_iv
  have hnsq : Complex.normSq M036.Rep.w0 = Real.sqrt 21 := by
    rw [Complex.normSq_apply]
    simp only [M036.Rep.w0]
    nlinarith [M036.Rep.pRe_sq, M036.Rep.pIm_sq]
  have hnum : M036.Rep.c0 * (Real.sqrt 21 : ℂ) =
      (Real.sqrt 6 : ℂ) * starRingEnd ℂ M036.Rep.w0 := by
    have hmul : M036.Rep.w0 * starRingEnd ℂ M036.Rep.w0 = (Real.sqrt 21 : ℂ) := by
      rw [Complex.mul_conj, hnsq]
    have hcw : M036.Rep.w0 * M036.Rep.c0 = (Real.sqrt 6 : ℂ) := by
      dsimp only [M036.Rep.c0]
      rw [M036.Rep.l_sub_μ]
      exact mul_div_cancel₀ _ M036.Rep.w0_ne_zero
    calc M036.Rep.c0 * (Real.sqrt 21 : ℂ)
        = (M036.Rep.w0 * M036.Rep.c0) * starRingEnd ℂ M036.Rep.w0 := by rw [← hmul]; ring
      _ = (Real.sqrt 6 : ℂ) * starRingEnd ℂ M036.Rep.w0 := by rw [hcw]
  have hre_eq := congrArg Complex.re hnum
  have him_eq := congrArg Complex.im hnum
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
    mul_zero, sub_zero, add_zero, zero_mul, M036.Rep.w0] at hre_eq him_eq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [boxC0, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] <;>
    nlinarith

private lemma inMat_matA : inMat M036.Rep.matA boxA :=
  ⟨inCIv_l,
    ⟨⟨by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt],
      by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt]⟩,
     ⟨by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt],
      by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt]⟩⟩,
    ⟨⟨by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt],
      by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt]⟩,
     ⟨by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt],
      by norm_num [M036.Rep.matA, Boundary.diag, boxA, civPt]⟩⟩,
    inCIv_mu⟩

private lemma inMat_matB : inMat M036.Rep.matB boxB :=
  ⟨inCIv_b0, inCIv_c0, inCIv_c0, inCIv_sub inCIv_t inCIv_b0⟩

private def boxAB : QMat := qMatMul boxA boxB
private def boxBAi : QMat := qMatAdj boxAB

private lemma check_all_10_bounds :
    civNsqHi (qWedge (qAct boxA boxP) boxQ) ≤ 25 / 8 ∧
    civNsqHi (qWedge boxP (qAct boxA boxQ)) ≤ 25 / 8 ∧
    civNsqHi (qWedge (qAct (qMatMul boxAB boxA) boxP) boxQ) ≤ 25 / 8 ∧
    civNsqHi (qWedge (qAct (qMatMul boxAB boxA) boxP) (qAct boxA boxQ)) ≤ 25 / 8 ∧
    civNsqHi (qWedge boxP (qAct boxAB boxQ)) ≤ 25 / 8 ∧
    civNsqHi (qWedge (qAct boxA boxP) (qAct boxAB boxQ)) ≤ 25 / 8 ∧
    civNsqHi (qWedge (qAct boxBAi boxP) boxQ) ≤ 25 / 8 ∧
    civNsqHi (qWedge (qAct boxBAi boxP) (qAct boxA boxQ)) ≤ 25 / 8 ∧
    civNsqHi (qWedge boxP (qAct (qMatMul boxBAi boxA) boxQ)) ≤ 25 / 8 ∧
    civNsqHi (qWedge (qAct boxA boxP) (qAct (qMatMul boxBAi boxA) boxQ)) ≤ 25 / 8 := by
  norm_num [boxAB, boxBAi, boxA, boxB, boxP, boxQ, boxT, boxL, boxMu, boxB0, boxC0,
    qMatMul, qMatAdj, qAct, qWedge, civNsqHi, civAdd, civSub, civNeg, civMul, civPt,
    ivAdd, ivSub, ivNeg, ivMul, ivSqHi]

private lemma check_cross_sep :
    (qWedge boxP (qAct boxA boxQ)).1.2 < (qWedge (qAct boxA boxP) boxQ).1.1 := by
  norm_num [boxA, boxP, boxQ, boxL, boxMu, qAct, qWedge, civAdd, civSub, civMul, civPt,
    ivAdd, ivSub, ivMul]

noncomputable section

/-- **Theorem 12 (`m036` low-depth obstruction)**: `π₁(m036(-3, 2))` fails both depth-1
peak-freeness and `AxisGap` (witnessed at a single explicit rational boundary point). -/
theorem m036_not_depthOne_peakFree :
    ¬ IsDepthPeakFree (sl2Pairing m036Subgroup) 1 ∧ ¬ AxisGap m036Subgroup := by
  let _ : DecidableEq m036Subgroup := Classical.decEq m036Subgroup
  have hnot1 : ¬ IsDepthPeakFree (sl2Pairing m036Subgroup) 1 := by
    let gA0 : Five.G := Proof.gen Witness.M44.r Witness.M44.s false
    let gB0 : Five.G := Proof.gen Witness.M44.r Witness.M44.s true
    let gA : m036Subgroup := m036SL2.rangeRestrict gA0
    let gH1 : m036Subgroup := m036SL2.rangeRestrict (gA0 * gB0)
    let gH2 : m036Subgroup := gH1⁻¹
    let p : ℂ × ℂ := (⟨1, 0⟩, ⟨0, -1⟩)
    let q : ℂ × ℂ := (⟨1 / 4, -3 / 4⟩, ⟨1, 0⟩)
    have hP_in : inCIv p.1 boxP.1 ∧ inCIv p.2 boxP.2 :=
      ⟨by simpa [p, boxP] using inCIv_pt 1 0, by simpa [p, boxP] using inCIv_pt 0 (-1)⟩
    have hQ_in : inCIv q.1 boxQ.1 ∧ inCIv q.2 boxQ.2 :=
      ⟨by simpa [q, boxQ] using inCIv_pt (1 / 4) (-3 / 4), by simpa [q, boxQ] using inCIv_pt 1 0⟩
    have hD_sq : Complex.normSq (Boundary.wedge p q) = 25 / 8 := by
      have hw : Boundary.wedge p q = ⟨7 / 4, 1 / 4⟩ := by
        apply Complex.ext <;> simp [p, q, Boundary.wedge] <;> norm_num
      rw [hw, Complex.normSq_apply]; norm_num
    have hle_of_nsq : ∀ z : ℂ, Complex.normSq z ≤ ((25 / 8 : ℚ) : ℝ) →
        ‖z‖ ≤ ‖sl2Wedge p q‖ := by
      intro z hz
      have hsq : ‖z‖ ^ 2 ≤ ‖sl2Wedge p q‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm]
        change Complex.normSq z ≤ Complex.normSq (Boundary.wedge p q)
        rw [hD_sq]
        norm_num at hz ⊢
        exact hz
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hρA : M036.Rep.ρ gA0 = M036.Rep.matA := M036.Rep.ρ_gen_a
    have hρB : M036.Rep.ρ gB0 = M036.Rep.matB := M036.Rep.ρ_gen_b
    have hρAB : M036.Rep.ρ (gA0 * gB0) = Character.mul M036.Rep.matA M036.Rep.matB := by
      rw [M036.Rep.ρ_mul_mat, hρA, hρB]
    have hρBAi : M036.Rep.ρ (gA0 * gB0)⁻¹ = Character.adj (Character.mul M036.Rep.matA M036.Rep.matB) := by
      rw [M036.Rep.ρ_inv_mat, hρAB]
    have hAB_in : inMat (Character.mul M036.Rep.matA M036.Rep.matB) boxAB :=
      inMat_mul inMat_matA inMat_matB
    have hBAi_in : inMat (Character.adj (Character.mul M036.Rep.matA M036.Rep.matB)) boxBAi :=
      inMat_adj hAB_in
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := check_all_10_bounds
    -- Verify `IsBadTriple (sl2Pairing m036Subgroup) gA p q`.
    have hgA_ne : gA ≠ 1 := by
      intro h1
      have h00 : (m036SL2 gA0).1 0 0 = 1 := by
        have h := congrArg (fun x : m036Subgroup ↦ x.1.1 0 0) h1
        simpa [gA] using h
      rw [m036SL2_coe, hρA] at h00
      simp only [M036.Rep.matA, Boundary.diag, Matrix.of_apply, Matrix.cons_val_zero] at h00
      have hn : ‖M036.Rep.l‖ = 1 := by rw [h00, norm_one]
      linarith [M036.Rep.l_norm_big]
    have hD_ne : sl2Wedge p q ≠ 0 := by
      intro h0
      have : Complex.normSq (Boundary.wedge p q) = 0 := by
        change Complex.normSq (sl2Wedge p q) = 0; rw [h0, map_zero]
      linarith [hD_sq]
    have hcross_ne : sl2Wedge (sl2Act gA.1 p) q ≠ sl2Wedge p (sl2Act gA.1 q) := by
      intro heq
      have h1 : sl2Wedge (sl2Act gA.1 p) q = Boundary.wedge (Boundary.act M036.Rep.matA p) q := by
        change sl2Wedge (sl2Act (m036SL2 gA0) p) q = _
        rw [sl2Act_m036SL2, hρA]; rfl
      have h2 : sl2Wedge p (sl2Act gA.1 q) = Boundary.wedge p (Boundary.act M036.Rep.matA q) := by
        change sl2Wedge p (sl2Act (m036SL2 gA0) q) = _
        rw [sl2Act_m036SL2, hρA]; rfl
      rw [h1, h2] at heq
      have h1_in := inCIv_wedge (inVec_act inMat_matA hP_in) hQ_in
      have h2_in := inCIv_wedge hP_in (inVec_act inMat_matA hQ_in)
      have hre1 : ((qWedge (qAct boxA boxP) boxQ).1.1 : ℝ) ≤
          (Boundary.wedge (Boundary.act M036.Rep.matA p) q).re := h1_in.1.1
      have hre2 : (Boundary.wedge p (Boundary.act M036.Rep.matA q)).re ≤
          ((qWedge boxP (qAct boxA boxQ)).1.2 : ℝ) := h2_in.1.2
      have hsepR : ((qWedge boxP (qAct boxA boxQ)).1.2 : ℝ) <
          ((qWedge (qAct boxA boxP) boxQ).1.1 : ℝ) := Rat.cast_lt.mpr check_cross_sep
      have hre_eq := congrArg Complex.re heq
      linarith
    have hAp_q : ‖sl2Wedge (sl2Act gA.1 p) q‖ ≤ ‖sl2Wedge p q‖ := by
      have : sl2Wedge (sl2Act gA.1 p) q = Boundary.wedge (Boundary.act M036.Rep.matA p) q := by
        change sl2Wedge (sl2Act (m036SL2 gA0) p) q = _; rw [sl2Act_m036SL2, hρA]; rfl
      rw [this]
      exact hle_of_nsq _ (normSq_le_of_inCIv (inCIv_wedge (inVec_act inMat_matA hP_in) hQ_in) hb1)
    have hp_Aq : ‖sl2Wedge p (sl2Act gA.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
      have : sl2Wedge p (sl2Act gA.1 q) = Boundary.wedge p (Boundary.act M036.Rep.matA q) := by
        change sl2Wedge p (sl2Act (m036SL2 gA0) q) = _; rw [sl2Act_m036SL2, hρA]; rfl
      rw [this]
      exact hle_of_nsq _ (normSq_le_of_inCIv (inCIv_wedge hP_in (inVec_act inMat_matA hQ_in)) hb2)
    have hbad : IsBadTriple (sl2Pairing m036Subgroup) gA p q :=
      ⟨hgA_ne, hD_ne, hcross_ne, hAp_q, hp_Aq⟩
    have hgH1_ne : gH1 ≠ 1 := by
      intro h1
      have h01 : (m036SL2 (gA0 * gB0)).1 0 1 = 0 := by
        have h := congrArg (fun x : m036Subgroup ↦ x.1.1 0 1) h1
        simpa [gH1] using h
      rw [m036SL2_coe, hρAB] at h01
      simp only [Character.mul, M036.Rep.matA, M036.Rep.matB, Boundary.diag,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero] at h01
      have hl0 : M036.Rep.l ≠ 0 := norm_pos_iff.mp (by linarith [M036.Rep.l_norm_big])
      exact mul_ne_zero hl0 M036.Rep.c0_ne_zero h01
    have hgH2_ne : gH2 ≠ 1 := fun h1 ↦ hgH1_ne (inv_eq_one.mp h1)
    -- Refute `IsDepthPeakFree (sl2Pairing m036Subgroup) 1`.
    intro hpf1
    have hclosed := hpf1 gA p q hbad
    cases hclosed with
    | prune x y hx hy hgt =>
      exact not_peakClosedDepth_zero_of_isBadTriple (sl2Pairing m036Subgroup) hbad
        (PeakClosedDepth.prune x y hx hy hgt)
    | branch x y hx hy hsteps =>
      have hno_depth0 : ∀ h : m036Subgroup,
          (∀ t ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act (h * x).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖) →
          (∀ s ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act s.1 p) (sl2Act (h * y).1 q)‖ ≤ ‖sl2Wedge p q‖) →
          ¬ PeakClosedDepth (sl2Pairing m036Subgroup) p q 0
              (insert (h * x) {1, gA}) (insert (h * y) {1, gA}) := by
        intro h ht hs h0
        cases h0 with
        | prune a b ha hb hgt =>
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | ha'
          · rcases hb with rfl | hb'
            · change ‖sl2Wedge p q‖ < ‖sl2Wedge (sl2Act (h * x).1 p) (sl2Act (h * y).1 q)‖ at hgt
              rw [Subgroup.coe_mul, Subgroup.coe_mul, sl2Act_mul, sl2Act_mul, sl2Wedge_inv] at hgt
              exact not_peakClosedDepth_zero_of_isBadTriple (sl2Pairing m036Subgroup) hbad
                (PeakClosedDepth.prune x y hx hy hgt)
            · exact hgt.not_ge (ht b (by simpa using hb'))
          · rcases hb with rfl | hb'
            · exact hgt.not_ge (hs a (by simpa using ha'))
            · exact not_peakClosedDepth_zero_of_isBadTriple (sl2Pairing m036Subgroup) hbad
                (PeakClosedDepth.prune a b (by simpa using ha') (by simpa using hb') hgt)
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · -- Cell `(1, 1)`: mate `gA`.
        have ht : ∀ t ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act (gA * 1).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro t ht'; simp only [mem_insert, mem_singleton] at ht'
          rcases ht' with rfl | rfl
          · simpa using hAp_q
          · rw [mul_one, sl2Wedge_inv]
        have hs : ∀ s ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act s.1 p) (sl2Act (gA * 1).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro s hs'; simp only [mem_insert, mem_singleton] at hs'
          rcases hs' with rfl | rfl
          · simpa using hp_Aq
          · rw [mul_one, sl2Wedge_inv]
        exact hno_depth0 gA ht hs (hsteps gA hgA_ne ht hs)
      · -- Cell `(1, gA)`: mate `gH2 = (a * b)⁻¹`.
        have hH2_act : sl2Act gH2.1 = Boundary.act (Character.adj (Character.mul M036.Rep.matA M036.Rep.matB)) := by
          funext v
          have : gH2 = m036SL2.rangeRestrict (gA0 * gB0)⁻¹ := by
            dsimp only [gH2, gH1]; exact (map_inv m036SL2.rangeRestrict _).symm
          rw [this]
          change sl2Act (m036SL2 (gA0 * gB0)⁻¹) v = _
          rw [sl2Act_m036SL2, hρBAi]
        have hH2A_act : sl2Act (gH2 * gA).1 =
            Boundary.act (Character.mul (Character.adj (Character.mul M036.Rep.matA M036.Rep.matB)) M036.Rep.matA) := by
          funext v
          have : (gH2 * gA).1 = m036SL2 ((gA0 * gB0)⁻¹ * gA0) := by
            change (m036SL2 (gA0 * gB0))⁻¹ * m036SL2 gA0 = m036SL2 ((gA0 * gB0)⁻¹ * gA0)
            rw [← map_inv, ← map_mul]
          rw [this, sl2Act_m036SL2, M036.Rep.ρ_mul_mat, hρBAi, hρA]
        have hA_act : sl2Act gA.1 = Boundary.act M036.Rep.matA := by
          funext v; change sl2Act (m036SL2 gA0) v = _; rw [sl2Act_m036SL2, hρA]
        have ht : ∀ t ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act (gH2 * 1).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro t ht'; simp only [mem_insert, mem_singleton] at ht'
          rcases ht' with rfl | rfl
          · simp only [mul_one, OneMemClass.coe_one, sl2Act_one, hH2_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv (inCIv_wedge (inVec_act hBAi_in hP_in) hQ_in) hb7)
          · simp only [mul_one, hH2_act, hA_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv
              (inCIv_wedge (inVec_act hBAi_in hP_in) (inVec_act inMat_matA hQ_in)) hb8)
        have hs : ∀ s ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act s.1 p) (sl2Act (gH2 * gA).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro s hs'; simp only [mem_insert, mem_singleton] at hs'
          rcases hs' with rfl | rfl
          · simp only [OneMemClass.coe_one, sl2Act_one, hH2A_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv
              (inCIv_wedge hP_in (inVec_act (inMat_mul hBAi_in inMat_matA) hQ_in)) hb9)
          · simp only [hA_act, hH2A_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv
              (inCIv_wedge (inVec_act inMat_matA hP_in)
                (inVec_act (inMat_mul hBAi_in inMat_matA) hQ_in)) hb10)
        exact hno_depth0 gH2 ht hs (hsteps gH2 hgH2_ne ht hs)
      · -- Cell `(gA, 1)`: mate `gH1 = a * b`.
        have hH1_act : sl2Act gH1.1 = Boundary.act (Character.mul M036.Rep.matA M036.Rep.matB) := by
          funext v; change sl2Act (m036SL2 (gA0 * gB0)) v = _; rw [sl2Act_m036SL2, hρAB]
        have hH1A_act : sl2Act (gH1 * gA).1 =
            Boundary.act (Character.mul (Character.mul M036.Rep.matA M036.Rep.matB) M036.Rep.matA) := by
          funext v
          have : (gH1 * gA).1 = m036SL2 ((gA0 * gB0) * gA0) := by
            change m036SL2 (gA0 * gB0) * m036SL2 gA0 = m036SL2 (gA0 * gB0 * gA0)
            rw [← map_mul]
          rw [this, sl2Act_m036SL2, M036.Rep.ρ_mul_mat, hρAB, hρA]
        have hA_act : sl2Act gA.1 = Boundary.act M036.Rep.matA := by
          funext v; change sl2Act (m036SL2 gA0) v = _; rw [sl2Act_m036SL2, hρA]
        have ht : ∀ t ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act (gH1 * gA).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro t ht'; simp only [mem_insert, mem_singleton] at ht'
          rcases ht' with rfl | rfl
          · simp only [OneMemClass.coe_one, sl2Act_one, hH1A_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv
              (inCIv_wedge (inVec_act (inMat_mul hAB_in inMat_matA) hP_in) hQ_in) hb3)
          · simp only [hH1A_act, hA_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv
              (inCIv_wedge (inVec_act (inMat_mul hAB_in inMat_matA) hP_in)
                (inVec_act inMat_matA hQ_in)) hb4)
        have hs : ∀ s ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act s.1 p) (sl2Act (gH1 * 1).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro s hs'; simp only [mem_insert, mem_singleton] at hs'
          rcases hs' with rfl | rfl
          · simp only [mul_one, OneMemClass.coe_one, sl2Act_one, hH1_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv (inCIv_wedge hP_in (inVec_act hAB_in hQ_in)) hb5)
          · simp only [mul_one, hA_act, hH1_act]
            exact hle_of_nsq _ (normSq_le_of_inCIv
              (inCIv_wedge (inVec_act inMat_matA hP_in) (inVec_act hAB_in hQ_in)) hb6)
        exact hno_depth0 gH1 ht hs (hsteps gH1 hgH1_ne ht hs)
      · -- Cell `(gA, gA)`: mate `gA⁻¹`.
        have ht : ∀ t ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act (gA⁻¹ * gA).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro t ht'; simp only [inv_mul_cancel, mem_insert, mem_singleton] at ht' ⊢
          rcases ht' with rfl | rfl
          · simp
          · simpa using hp_Aq
        have hs : ∀ s ∈ ({1, gA} : Finset m036Subgroup),
            ‖sl2Wedge (sl2Act s.1 p) (sl2Act (gA⁻¹ * gA).1 q)‖ ≤ ‖sl2Wedge p q‖ := by
          intro s hs'; simp only [inv_mul_cancel, mem_insert, mem_singleton] at hs' ⊢
          rcases hs' with rfl | rfl
          · simp
          · simpa using hAp_q
        exact hno_depth0 gA⁻¹ ht hs (hsteps gA⁻¹ (fun h1 ↦ hgA_ne (inv_eq_one.mp h1)) ht hs)
  exact ⟨hnot1, fun hgap ↦
    hnot1 (UPMech.AxisGap.sl2C_depthOne_of_axisGap m036Subgroup m036Subgroup_noOrderTwo hgap).1⟩

end -- end noncomputable section

end UPMech.M036
end
