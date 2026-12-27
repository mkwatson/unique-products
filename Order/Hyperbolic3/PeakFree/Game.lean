/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.Statement

import Mathlib.Data.Finset.Max

/-!
# General bilinear peak-refutation game (`IsPeakFree` and Depth 0)

This file proves the first two headline theorems of `UPMech`:

* `UPMech.Game.uniqueProds_of_peakFree` (Theorem 1): `NoOrderTwo G → IsPeakFree P → UniqueProds G`.
* `UPMech.Game.diffuse_of_depthZero_peakFree` (Theorem 2):
  `NoOrderTwo G → IsDepthPeakFree P 0 → Collision.Diffuse G`.
-/

@[expose] public section

namespace UPMech.Game

open Complex Finset UPMech

variable {G Z : Type*} [Group G]

/-! ### Pairing shift identities -/

/-- Shifting the left group action onto the right argument via invariance of `ω`. -/
lemma ω_shift (P : SeparatingPairing G Z) (g h : G) (u v : Z) :
    P.ω (P.act g u) (P.act h v) = P.ω u (P.act (g⁻¹ * h) v) := by
  calc
    P.ω (P.act g u) (P.act h v)
        = P.ω (P.act g⁻¹ (P.act g u)) (P.act g⁻¹ (P.act h v)) := (P.ω_inv g⁻¹ _ _).symm
    _ = P.ω u (P.act (g⁻¹ * h) v) := by
      rw [← P.act_mul, inv_mul_cancel, P.act_one, ← P.act_mul]

/-- Right-shifting `P.ω (P.act g u) v = P.ω u (P.act g⁻¹ v)`. -/
lemma ω_shift_one (P : SeparatingPairing G Z) (g : G) (u v : Z) :
    P.ω (P.act g u) v = P.ω u (P.act g⁻¹ v) := by
  simpa [P.act_one] using ω_shift P g 1 u v

/-! ### Simultaneous-mate obstruction for `¬ UniqueProds` -/

/-- Failure of `UniqueProds G` produces nonempty finite sets `X, Y` satisfying `Fails X Y`. -/
lemma exists_fails_of_not_uniqueProds (hnu : ¬ UniqueProds G) :
    ∃ X Y : Finset G, Fails X Y := by
  classical
  by_contra hno
  apply hnu
  constructor
  intro A B hA hB
  by_contra hbad
  apply hno
  refine ⟨A.image Inv.inv, B, hA.image _, hB, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  have hnu_ay : ¬ UniqueMul A B a y := fun hu ↦ hbad ⟨a, ha, y, hy, hu⟩
  unfold UniqueMul at hnu_ay
  push Not at hnu_ay
  obtain ⟨c, d, hc, hd, heq, hne⟩ := hnu_ay
  refine ⟨c⁻¹ * a, fun h1 ↦ hne (inv_mul_eq_one.mp h1) ?_, ?_, ?_⟩
  · rw [inv_mul_eq_one.mp h1] at heq
    exact mul_left_cancel heq
  · rw [mul_inv_cancel_right]
    exact mem_image.mpr ⟨c, hc, rfl⟩
  · rw [mul_assoc, ← heq, inv_mul_cancel_left]
    exact hd

/-! ### Soundness and monotonicity of `PeakClosed` -/

/-- `PeakClosed` is monotone under enlarging the active subsets `(S, T)`. -/
lemma peakClosed_mono [DecidableEq G] (P : SeparatingPairing G Z) {p q : Z}
    {U V S T : Finset G} (hUS : U ⊆ S) (hVT : V ⊆ T)
    (h : PeakClosed P p q U V) : PeakClosed P p q S T := by
  induction h generalizing S T with
  | prune x y hx hy hgt =>
    exact PeakClosed.prune x y (hUS hx) (hVT hy) hgt
  | branch x y hx hy hsteps ih =>
    refine PeakClosed.branch x y (hUS hx) (hVT hy) fun g hg ht hs ↦ ?_
    exact ih g hg (fun t htv ↦ ht t (hVT htv)) (fun s hsu ↦ hs s (hUS hsu))
      (insert_subset_insert _ hUS) (insert_subset_insert _ hVT)

/-- Soundness of the simultaneous-mate refutation game: a closed configuration `(S, T)` cannot embed
inside a bounded `Fails` peak `(X, Y)`. -/
lemma peakClosed_sound [DecidableEq G] (P : SeparatingPairing G Z) {p q : Z}
    {X Y S T : Finset G}
    (hclosed : PeakClosed P p q S T)
    (hfails : Fails X Y)
    (htop : ∀ x ∈ X, ∀ y ∈ Y, ‖P.ω (P.act x p) (P.act y q)‖ ≤ ‖P.ω p q‖)
    (hSX : S ⊆ X) (hTY : T ⊆ Y) : False := by
  induction hclosed with
  | prune x y hx hy hgt =>
    exact hgt.not_ge (htop x (hSX hx) y (hTY hy))
  | branch x y hx hy hsteps ih =>
    obtain ⟨h, hh, hhx, hhy⟩ := hfails.2.2 x (hSX hx) y (hTY hy)
    exact ih h hh
      (fun t ht ↦ htop (h * x) hhx t (hTY ht))
      (fun s hs ↦ htop s (hSX hs) (h * y) hhy)
      (insert_subset hhx hSX) (insert_subset hhy hTY)

/-! ### Theorem 1: `IsPeakFree → UniqueProds` -/

/-- **Theorem 1 (`C → UniqueProds`)**: any group with no element of order `2` admitting a
peak-free separating pairing has the unique product property. -/
theorem uniqueProds_of_peakFree (P : SeparatingPairing G Z)
    (h2 : NoOrderTwo G) (hpf : IsPeakFree P) : UniqueProds G := by
  classical
  by_contra hnu
  obtain ⟨X, Y, hX, hY, hfail⟩ := exists_fails_of_not_uniqueProds hnu
  let Ssep : Finset G := (X ×ˢ Y).image fun z ↦ z.1⁻¹ * z.2
  obtain ⟨v, w, hsep⟩ := P.separates Ssep
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hbest⟩ :=
    Finset.exists_max_image (X ×ˢ Y) (fun z ↦ ‖P.ω (P.act z.1 v) (P.act z.2 w)‖) (hX.product hY)
  obtain ⟨hx₀, hy₀⟩ := mem_product.mp hxy₀
  obtain ⟨g, hg, hgx₀, hgy₀⟩ := hfail x₀ hx₀ y₀ hy₀
  let p : Z := P.act x₀ v
  let q : Z := P.act y₀ w
  have hhigh : ∀ a ∈ X, ∀ b ∈ Y, ‖P.ω (P.act a v) (P.act b w)‖ ≤ ‖P.ω p q‖ :=
    fun a ha b hb ↦ hbest (a, b) (mem_product.mpr ⟨ha, hb⟩)
  have hne_cross : P.ω (P.act g p) q ≠ P.ω p (P.act g q) := by
    dsimp only [p, q]
    rw [← P.act_mul, ← P.act_mul, ω_shift, ω_shift]
    refine hsep _ (mem_image.mpr ⟨(g * x₀, y₀), mem_product.mpr ⟨hgx₀, hy₀⟩, rfl⟩)
      _ (mem_image.mpr ⟨(x₀, g * y₀), mem_product.mpr ⟨hx₀, hgy₀⟩, rfl⟩) ?_
    intro heq
    rw [mul_inv_rev, mul_assoc] at heq
    have hgi : g⁻¹ = g := mul_right_cancel (mul_left_cancel heq)
    have hsq : g * g = 1 := by
      calc g * g = g⁻¹ * g := by rw [hgi]
        _ = 1 := inv_mul_cancel g
    exact hg (h2 g hsq)
  have hle₁ : ‖P.ω (P.act g p) q‖ ≤ ‖P.ω p q‖ := by
    dsimp only [p, q]
    rw [← P.act_mul]
    exact hhigh (g * x₀) hgx₀ y₀ hy₀
  have hle₂ : ‖P.ω p (P.act g q)‖ ≤ ‖P.ω p q‖ := by
    dsimp only [p, q]
    rw [← P.act_mul]
    exact hhigh x₀ hx₀ (g * y₀) hgy₀
  have hnz : P.ω p q ≠ 0 := by
    intro h0
    rw [h0, norm_zero, norm_le_zero_iff] at hle₁ hle₂
    exact hne_cross (hle₁.trans hle₂.symm)
  have hbad : IsBadTriple P g p q := ⟨hg, hnz, hne_cross, hle₁, hle₂⟩
  have hclosed : PeakClosed P p q {1, g} {1, g} := hpf g p q hbad
  let U : Finset G := X.image (· * x₀⁻¹)
  let V : Finset G := Y.image (· * y₀⁻¹)
  have hU (a : G) : a ∈ U ↔ a * x₀ ∈ X := by
    constructor
    · intro ha
      obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
      simpa using hc
    · intro ha
      exact mem_image.mpr ⟨a * x₀, ha, by simp⟩
  have hV (b : G) : b ∈ V ↔ b * y₀ ∈ Y := by
    constructor
    · intro hb
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
      simpa using hc
    · intro hb
      exact mem_image.mpr ⟨b * y₀, hb, by simp⟩
  have h1U : (1 : G) ∈ U := (hU 1).mpr (by simpa using hx₀)
  have hgU : g ∈ U := (hU g).mpr hgx₀
  have h1V : (1 : G) ∈ V := (hV 1).mpr (by simpa using hy₀)
  have hgV : g ∈ V := (hV g).mpr hgy₀
  have hFailsUV : Fails U V := by
    refine ⟨⟨1, h1U⟩, ⟨1, h1V⟩, fun a ha b hb ↦ ?_⟩
    obtain ⟨k, hk, hka, hkb⟩ := hfail (a * x₀) ((hU a).mp ha) (b * y₀) ((hV b).mp hb)
    exact ⟨k, hk, (hU _).mpr (by rwa [mul_assoc]), (hV _).mpr (by rwa [mul_assoc])⟩
  have htopUV : ∀ a ∈ U, ∀ b ∈ V, ‖P.ω (P.act a p) (P.act b q)‖ ≤ ‖P.ω p q‖ := by
    intro a ha b hb
    dsimp only [p, q]
    rw [← P.act_mul, ← P.act_mul]
    exact hhigh _ ((hU a).mp ha) _ ((hV b).mp hb)
  exact peakClosed_sound P hclosed hFailsUV htopUV
    (insert_subset h1U (singleton_subset_iff.mpr hgU))
    (insert_subset h1V (singleton_subset_iff.mpr hgV))

/-! ### Theorem 2: Depth 0 characterization and `IsDepthPeakFree · 0 → Diffuse` -/

/-- A bad triple cannot close at depth `0` on `{1, g} × {1, g}`, because all four cells have
modulus at most `‖ω p q‖`. -/
lemma not_peakClosedDepth_zero_of_isBadTriple [DecidableEq G]
    (P : SeparatingPairing G Z) {g : G} {p q : Z} (hbad : IsBadTriple P g p q) :
    ¬ PeakClosedDepth P p q 0 {1, g} {1, g} := by
  intro h0
  cases h0 with
  | prune x y hx hy hgt =>
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [P.act_one, P.act_one] at hgt
      exact lt_irrefl _ hgt
    · rw [P.act_one] at hgt
      exact hgt.not_ge hbad.2.2.2.2
    · rw [P.act_one] at hgt
      exact hgt.not_ge hbad.2.2.2.1
    · rw [P.ω_inv] at hgt
      exact lt_irrefl _ hgt

/-- Depth-`0` peak-freeness is equivalent to the complete absence of bad triples. -/
theorem isDepthPeakFree_zero_iff_no_badTriple (P : SeparatingPairing G Z) :
    IsDepthPeakFree P 0 ↔ ∀ g : G, ∀ p q : Z, ¬ IsBadTriple P g p q := by
  classical
  constructor
  · intro h0 g p q hbad
    exact not_peakClosedDepth_zero_of_isBadTriple P hbad (h0 g p q hbad)
  · intro hno g p q hbad
    exact (hno g p q hbad).elim

/-- **Theorem 2 (`C_0 → Diffuse`)**: depth-`0` peak-freeness (no bad triples) implies diffuseness
for any group with no element of order `2`. -/
theorem diffuse_of_depthZero_peakFree (P : SeparatingPairing G Z)
    (h2 : NoOrderTwo G) (h0 : IsDepthPeakFree P 0) : Collision.Diffuse G := by
  have hno := (isDepthPeakFree_zero_iff_no_badTriple P).mp h0
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨v, w, hsep⟩ := P.separates A
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun x ↦ ‖P.ω v (P.act x w)‖) hA
  refine ⟨a, Collision.isExtremal_iff.mpr ⟨ha, fun g h₁ h₂ ↦ ?_⟩⟩
  by_contra hg
  let p : Z := v
  let q : Z := P.act a w
  have hle₁ : ‖P.ω (P.act g p) q‖ ≤ ‖P.ω p q‖ := by
    dsimp only [p, q]
    rw [ω_shift_one, ← P.act_mul]
    exact hmax (g⁻¹ * a) h₂
  have hle₂ : ‖P.ω p (P.act g q)‖ ≤ ‖P.ω p q‖ := by
    dsimp only [p, q]
    rw [← P.act_mul]
    exact hmax (g * a) h₁
  have hne_ga : g⁻¹ * a ≠ g * a := by
    intro heq
    have hgi : g⁻¹ = g := mul_right_cancel heq
    have hsq : g * g = 1 := by
      calc g * g = g⁻¹ * g := by rw [hgi]
        _ = 1 := inv_mul_cancel g
    exact hg (h2 g hsq)
  have hne_cross : P.ω (P.act g p) q ≠ P.ω p (P.act g q) := by
    dsimp only [p, q]
    rw [ω_shift_one, ← P.act_mul, ← P.act_mul]
    exact hsep (g⁻¹ * a) h₂ (g * a) h₁ hne_ga
  have hnz : P.ω p q ≠ 0 := by
    intro h0'
    rw [h0', norm_zero, norm_le_zero_iff] at hle₁ hle₂
    exact hne_cross (hle₁.trans hle₂.symm)
  exact hno g p q ⟨hg, hnz, hne_cross, hle₁, hle₂⟩

end UPMech.Game
end
