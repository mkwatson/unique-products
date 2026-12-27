/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.Game

/-!
# Depth hierarchy and subgroup pullback for `IsPeakFree`

This file proves Theorems 3, 4, and 5 of `UPMech`:

* `UPMech.Hierarchy.peakFree_of_depthPeakFree` (Theorem 3)
* `UPMech.Hierarchy.depthPeakFree_mono` (Theorem 4)
* `UPMech.Hierarchy.peakFree_of_injective` (Theorem 5)

It also provides the bounded-depth pullback and image-transport helpers used by `UpMech.M036`.
-/

@[expose] public section

namespace UPMech.Hierarchy

open Finset UPMech

variable {G H Z : Type*} [Group G] [Group H]

/-! ### Theorems 3 and 4: Depth hierarchy -/

/-- Any bounded-depth refutation tree forgets its depth bound to give `PeakClosed`. -/
lemma peakClosed_of_peakClosedDepth [DecidableEq G] (P : SeparatingPairing G Z)
    {p q : Z} {k : ℕ} {S T : Finset G} (h : PeakClosedDepth P p q k S T) :
    PeakClosed P p q S T := by
  induction h with
  | prune x y hx hy hgt =>
    exact PeakClosed.prune x y hx hy hgt
  | branch x y hx hy _ ih =>
    exact PeakClosed.branch x y hx hy ih

/-- `PeakClosedDepth` is monotone in the depth bound `k`. -/
lemma peakClosedDepth_mono [DecidableEq G] (P : SeparatingPairing G Z)
    {p q : Z} {k l : ℕ} (hkl : k ≤ l) {S T : Finset G}
    (h : PeakClosedDepth P p q k S T) : PeakClosedDepth P p q l S T := by
  induction h generalizing l with
  | prune x y hx hy hgt =>
    exact PeakClosedDepth.prune x y hx hy hgt
  | @branch n S T x y hx hy _ ih =>
    cases l with
    | zero => omega
    | succ m =>
      refine PeakClosedDepth.branch x y hx hy fun g hg ht hs ↦ ?_
      exact ih g hg ht hs (Nat.le_of_succ_le_succ hkl)

/-- **Theorem 3 (Hierarchy inclusion)**: every bounded-depth peak-free pairing is peak-free. -/
theorem peakFree_of_depthPeakFree (P : SeparatingPairing G Z) (k : ℕ)
    (hk : IsDepthPeakFree P k) : IsPeakFree P := by
  classical
  intro g p q hbad
  exact peakClosed_of_peakClosedDepth P (hk g p q hbad)

/-- **Theorem 4 (Depth monotonicity)**: `IsDepthPeakFree` is monotone in the depth bound `k`. -/
theorem depthPeakFree_mono (P : SeparatingPairing G Z) {k l : ℕ} (hkl : k ≤ l)
    (hk : IsDepthPeakFree P k) : IsDepthPeakFree P l := by
  classical
  intro g p q hbad
  exact peakClosedDepth_mono P hkl (hk g p q hbad)

/-! ### Theorem 5: Pullback along injective group homomorphisms -/

/-- Pullback of `PeakClosed` along an injective group homomorphism `f : H →* G`. -/
lemma peakClosed_pullback [DecidableEq G] [DecidableEq H]
    (P : SeparatingPairing G Z) (f : H →* G) (hf : Function.Injective f)
    {p q : Z} {S' T' : Finset G} (h : PeakClosed P p q S' T') :
    ∀ {S T : Finset H}, S' = S.image f → T' = T.image f →
      PeakClosed (P.pullback f hf) p q S T := by
  induction h with
  | prune x' y' hx' hy' hgt =>
    intro S T hS hT
    subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    exact PeakClosed.prune x y hx hy hgt
  | branch x' y' hx' hy' _ ih =>
    intro S T hS hT
    subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    refine PeakClosed.branch x y hx hy fun h hh ht hs ↦ ?_
    have hfh : f h ≠ 1 := fun heq ↦ hh (hf (heq.trans (map_one f).symm))
    have ht' : ∀ t' ∈ T.image f,
        ‖P.ω (P.act (f h * f x) p) (P.act t' q)‖ ≤ ‖P.ω p q‖ := by
      intro t' ht'
      obtain ⟨t, htm, rfl⟩ := mem_image.mp ht'
      rw [← map_mul]
      exact ht t htm
    have hs' : ∀ s' ∈ S.image f,
        ‖P.ω (P.act s' p) (P.act (f h * f y) q)‖ ≤ ‖P.ω p q‖ := by
      intro s' hs'
      obtain ⟨s, hsm, rfl⟩ := mem_image.mp hs'
      rw [← map_mul]
      exact hs s hsm
    refine ih (f h) hfh ht' hs' ?_ ?_
    · rw [image_insert, map_mul]
    · rw [image_insert, map_mul]

/-- Pullback of `PeakClosedDepth` along an injective group homomorphism `f : H →* G`. -/
lemma peakClosedDepth_pullback [DecidableEq G] [DecidableEq H]
    (P : SeparatingPairing G Z) (f : H →* G) (hf : Function.Injective f)
    {p q : Z} {k : ℕ} {S' T' : Finset G} (h : PeakClosedDepth P p q k S' T') :
    ∀ {S T : Finset H}, S' = S.image f → T' = T.image f →
      PeakClosedDepth (P.pullback f hf) p q k S T := by
  induction h with
  | prune x' y' hx' hy' hgt =>
    intro S T hS hT
    subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    exact PeakClosedDepth.prune x y hx hy hgt
  | branch x' y' hx' hy' _ ih =>
    intro S T hS hT
    subst hS; subst hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    refine PeakClosedDepth.branch x y hx hy fun h hh ht hs ↦ ?_
    have hfh : f h ≠ 1 := fun heq ↦ hh (hf (heq.trans (map_one f).symm))
    have ht' : ∀ t' ∈ T.image f,
        ‖P.ω (P.act (f h * f x) p) (P.act t' q)‖ ≤ ‖P.ω p q‖ := by
      intro t' ht'
      obtain ⟨t, htm, rfl⟩ := mem_image.mp ht'
      rw [← map_mul]
      exact ht t htm
    have hs' : ∀ s' ∈ S.image f,
        ‖P.ω (P.act s' p) (P.act (f h * f y) q)‖ ≤ ‖P.ω p q‖ := by
      intro s' hs'
      obtain ⟨s, hsm, rfl⟩ := mem_image.mp hs'
      rw [← map_mul]
      exact hs s hsm
    refine ih (f h) hfh ht' hs' ?_ ?_
    · rw [image_insert, map_mul]
    · rw [image_insert, map_mul]

/-- **Theorem 5 (Subgroup inheritance)**: `IsPeakFree` pulls back along injective group
homomorphisms. -/
theorem peakFree_of_injective (P : SeparatingPairing G Z) (f : H →* G)
    (hf : Function.Injective f) (hpf : IsPeakFree P) :
    IsPeakFree (P.pullback f hf) := by
  classical
  intro g p q hbad
  have hfg : f g ≠ 1 := fun heq ↦ hbad.1 (hf (heq.trans (map_one f).symm))
  have hbad' : IsBadTriple P (f g) p q := ⟨hfg, hbad.2⟩
  have hclosed := hpf (f g) p q hbad'
  have himg : ({1, f g} : Finset G) = ({1, g} : Finset H).image f := by
    simp [image_insert, map_one]
  exact peakClosed_pullback P f hf hclosed himg himg

end UPMech.Hierarchy
end
