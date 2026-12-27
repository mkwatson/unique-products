/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Basic

import Mathlib.Data.Finset.Max

/-!
# Universal combinatorial depth obstacles (`IsDepthObstacle`, `IsStepRavel`): Theorem 11

This file proves Theorem 11 (`pairingDepth_gt_of_isDepthObstacle`):
* `IsDepthObstacle 0 A ↔ Collision.IsRavel A`
* `IsStepRavel 1 A ↔ Collision.IsRavel A`
* `IsStepRavel (k + 1) A → IsDepthObstacle k A`
* `IsDepthObstacle k A → (k : ℕ∞) < pairingDepth G`
-/

@[expose] public section

universe u

namespace DepthInv.Obstacles

open Finset UPMech UPMech.Game DepthInv DepthInv.Basic

variable {G : Type u} [Group G]

/-- Every depth-`n` mate tree guarantees `s⁻¹ * t * a ∈ A` for all `s ∈ S` and `t ∈ T`. -/
private lemma hasMateTree_mem [DecidableEq G] {A : Finset G} {a : G} {n : ℕ}
    {S T : Finset G} (h : HasMateTree A a n S T) :
    ∀ s ∈ S, ∀ t ∈ T, s⁻¹ * t * a ∈ A := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

/-- A `HasMateTree` at depth `n` prevents `PeakClosedDepth` at depth `n` whenever `a` maximizes
`‖P.ω v (P.act x w)‖` over `x ∈ A`. -/
private lemma not_peakClosedDepth_of_hasMateTree [DecidableEq G] {Z : Type*}
    (P : SeparatingPairing G Z) {A : Finset G} {a : G} {v w : Z}
    (hmax : ∀ x ∈ A, ‖P.ω v (P.act x w)‖ ≤ ‖P.ω v (P.act a w)‖) :
    ∀ {n : ℕ} {S T : Finset G},
      PeakClosedDepth P v (P.act a w) n S T → HasMateTree A a n S T → False := by
  intro n S T hclosed htree
  induction hclosed with
  | prune x y hx hy hgt =>
    have hmem : x⁻¹ * y * a ∈ A := hasMateTree_mem htree x hx y hy
    have hle : ‖P.ω (P.act x v) (P.act y (P.act a w))‖ ≤ ‖P.ω v (P.act a w)‖ := by
      rw [ω_shift, ← P.act_mul]
      exact hmax _ hmem
    exact hgt.not_ge hle
  | branch x y hx hy _ ih =>
    obtain ⟨h, hh, hsub⟩ := htree.2 x hx y hy
    have hmem' := hasMateTree_mem hsub
    refine ih h hh (fun t htm ↦ ?_) (fun s hsm ↦ ?_) hsub
    · have hmem : (h * x)⁻¹ * t * a ∈ A :=
        hmem' (h * x) (mem_insert_self _ _) t (mem_insert_of_mem htm)
      rw [ω_shift, ← P.act_mul]
      exact hmax _ hmem
    · have hmem : s⁻¹ * (h * y) * a ∈ A :=
        hmem' s (mem_insert_of_mem hsm) (h * y) (mem_insert_self _ _)
      rw [ω_shift, ← P.act_mul]
      exact hmax _ hmem

/-- Constant-mate construction of a depth-`k` mate tree from a symmetric power progression of `g`.
-/
private lemma hasMateTree_of_zpow_bound [DecidableEq G] {A : Finset G} {a g : G} (hg : g ≠ 1)
    {m : ℕ} (hpow : ∀ j : ℤ, |j| ≤ (m : ℤ) → g ^ j * a ∈ A) :
    ∀ (k r : ℕ), r + k ≤ m →
      ∀ {S T : Finset G},
        (∀ s ∈ S, ∃ i : ℕ, i ≤ r ∧ s = g ^ i) →
        (∀ t ∈ T, ∃ j : ℕ, j ≤ r ∧ t = g ^ j) →
        HasMateTree A a k S T := by
  intro k
  induction k with
  | zero =>
    intro r hr S T hS hT s hs t ht
    obtain ⟨i, hi, rfl⟩ := hS s hs
    obtain ⟨j, hj, rfl⟩ := hT t ht
    have hinv : (g ^ i)⁻¹ * g ^ j = g ^ ((j : ℤ) - (i : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
      congr 1; omega
    rw [hinv]
    apply hpow
    have hle : |(j : ℤ) - (i : ℤ)| ≤ (r : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact hle.trans (by exact_mod_cast (show r ≤ m by omega))
  | succ k ih =>
    intro r hr S T hS hT
    refine ⟨?_, ?_⟩
    · intro s hs t ht
      obtain ⟨i, hi, rfl⟩ := hS s hs
      obtain ⟨j, hj, rfl⟩ := hT t ht
      have hinv : (g ^ i)⁻¹ * g ^ j = g ^ ((j : ℤ) - (i : ℤ)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        congr 1; omega
      rw [hinv]
      apply hpow
      have hle : |(j : ℤ) - (i : ℤ)| ≤ (r : ℤ) := by
        rw [abs_le]; constructor <;> omega
      exact hle.trans (by exact_mod_cast (show r ≤ m by omega))
    · intro x hx y hy
      refine ⟨g, hg, ih (r + 1) (by omega) ?_ ?_⟩
      · intro s hs
        rcases mem_insert.mp hs with rfl | hs'
        · obtain ⟨i, hi, rfl⟩ := hS x hx
          exact ⟨i + 1, by omega, by rw [pow_succ']⟩
        · obtain ⟨i, hi, rfl⟩ := hS s hs'
          exact ⟨i, by omega, rfl⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht'
        · obtain ⟨j, hj, rfl⟩ := hT y hy
          exact ⟨j + 1, by omega, by rw [pow_succ']⟩
        · obtain ⟨j, hj, rfl⟩ := hT t ht'
          exact ⟨j, by omega, rfl⟩

/-- **Theorem 11 (Universal pairing-independent combinatorial lower bound)**: `IsDepthObstacle 0`
and `IsStepRavel 1` both recover `Collision.IsRavel`, every `(k + 1)`-step ravel is a depth-`k`
obstacle, and any depth-`k` obstacle forces `(k : ℕ∞) < pairingDepth G`. -/
theorem pairingDepth_gt_of_isDepthObstacle :
    (∀ A : Finset G, IsDepthObstacle 0 A ↔ Collision.IsRavel A) ∧
    (∀ A : Finset G, IsStepRavel 1 A ↔ Collision.IsRavel A) ∧
    (∀ (k : ℕ) (A : Finset G), IsStepRavel (k + 1) A → IsDepthObstacle k A) ∧
    (∀ (k : ℕ) (A : Finset G), IsDepthObstacle k A → (k : ℕ∞) < pairingDepth G) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `IsDepthObstacle 0 A ↔ Collision.IsRavel A`
    intro A
    constructor
    · rintro ⟨hAne, hobs⟩
      refine ⟨hAne, fun a ha ↦ ?_⟩
      obtain ⟨g, hg, htree⟩ := hobs a ha
      refine ⟨g, hg, ?_, ?_⟩
      · simpa using htree 1 (by simp) g (by simp)
      · simpa using htree g (by simp) 1 (by simp)
    · rintro ⟨hAne, hrav⟩
      refine ⟨hAne, fun a ha ↦ ?_⟩
      obtain ⟨g, hg, hga, hgia⟩ := hrav a ha
      refine ⟨g, hg, fun s hs t ht ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · simpa using ha
      · simpa using hga
      · simpa using hgia
      · simpa using ha
  · -- Part 2: `IsStepRavel 1 A ↔ Collision.IsRavel A`
    intro A
    constructor
    · rintro ⟨hAne, hstep⟩
      refine ⟨hAne, fun a ha ↦ ?_⟩
      obtain ⟨g, hg, hpow⟩ := hstep a ha
      refine ⟨g, hg, ?_, ?_⟩
      · simpa using hpow 1 (by norm_num)
      · simpa using hpow (-1) (by norm_num)
    · rintro ⟨hAne, hrav⟩
      refine ⟨hAne, fun a ha ↦ ?_⟩
      obtain ⟨g, hg, hga, hgia⟩ := hrav a ha
      refine ⟨g, hg, fun j hj ↦ ?_⟩
      have hcases : j = -1 ∨ j = 0 ∨ j = 1 := by
        rw [abs_le] at hj; omega
      rcases hcases with rfl | rfl | rfl
      · simpa using hgia
      · simpa using ha
      · simpa using hga
  · -- Part 3: `IsStepRavel (k + 1) A → IsDepthObstacle k A`
    intro k A ⟨hAne, hstep⟩
    refine ⟨hAne, fun a ha ↦ ?_⟩
    obtain ⟨g, hg, hpow⟩ := hstep a ha
    refine ⟨g, hg, hasMateTree_of_zpow_bound hg hpow k 1 (by omega) ?_ ?_⟩
    · intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
  · -- Part 4: `IsDepthObstacle k A → (k : ℕ∞) < pairingDepth G`
    intro k A ⟨hAne, hobs⟩
    rw [lt_iff_not_ge, pairingDepth_le_coe_iff]
    rintro ⟨h2, Z, P, hpf⟩
    obtain ⟨v, w, hsep⟩ := P.separates A
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun x ↦ ‖P.ω v (P.act x w)‖) hAne
    obtain ⟨g, hg, htree⟩ := hobs a ha
    have hmem := hasMateTree_mem htree
    have hga : g * a ∈ A := by simpa using hmem 1 (by simp) g (by simp)
    have hgia : g⁻¹ * a ∈ A := by simpa using hmem g (by simp) 1 (by simp)
    let p : Z := v
    let q : Z := P.act a w
    have hle1 : ‖P.ω (P.act g p) q‖ ≤ ‖P.ω p q‖ := by
      dsimp only [p, q]
      rw [ω_shift_one, ← P.act_mul]
      exact hmax (g⁻¹ * a) hgia
    have hle2 : ‖P.ω p (P.act g q)‖ ≤ ‖P.ω p q‖ := by
      dsimp only [p, q]
      rw [← P.act_mul]
      exact hmax (g * a) hga
    have hne_ga : g⁻¹ * a ≠ g * a := by
      intro heq
      have hgi : g⁻¹ = g := mul_right_cancel heq
      have hsq : g * g = 1 := by
        calc g * g = g⁻¹ * g := by rw [hgi]
          _ = 1 := inv_mul_cancel g
      exact hg (h2 g hsq)
    have hcross : P.ω (P.act g p) q ≠ P.ω p (P.act g q) := by
      dsimp only [p, q]
      rw [ω_shift_one, ← P.act_mul, ← P.act_mul]
      exact hsep (g⁻¹ * a) hgia (g * a) hga hne_ga
    have hnz : P.ω p q ≠ 0 := by
      intro h0
      rw [h0, norm_zero, norm_le_zero_iff] at hle1 hle2
      exact hcross (hle1.trans hle2.symm)
    have hbad : IsBadTriple P g p q := ⟨hg, hnz, hcross, hle1, hle2⟩
    exact not_peakClosedDepth_of_hasMateTree P hmax (hpf g p q hbad) htree

end DepthInv.Obstacles
