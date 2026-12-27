/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Statement
public import Order.Hyperbolic3.Q7.TraceObstruction
public import Order.Hyperbolic3.Q7.Order
public import Order.Hyperbolic3.Q7.TraceGap
public import Order.Hyperbolic3.Q7.Ravel
public import Order.Hyperbolic3.Q7.DepthTwo
public import Order.Hyperbolic3.PeakFree.Game
public import Order.Hyperbolic3.PeakFree.Hierarchy
public import Order.Hyperbolic3.PeakFree.Family

/-!
# Certified proofs of all eight headline theorems

This module proves Theorems 7 and 8 and re-exports all eight frozen headline theorems of
`Depth1/Statement.lean` in the namespace `Depth1.Proved`, matching their exact types on
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace Depth1.Proved

open Complex Matrix UPMech Depth1

/-- **Theorem 1 (Single-element trace-square obstruction to depth 1)**. -/
theorem not_depthOne_of_trace_sq_lt_two (Γ : Subgroup SL2C)
    {g : SL2C} (hmem : g ∈ Γ) (hg : g ≠ 1) (htr : ‖Matrix.trace g.1‖ < 2)
    (hsq : Matrix.trace g.1 = 0 ∨ ‖Matrix.trace g.1 ^ 2 - 2‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 :=
  TraceObstruction.not_depthOne_of_trace_sq_lt_two Γ hmem hg htr hsq

/-- **Theorem 2 (Division quaternion algebra)**. -/
theorem r0_division :
    (∀ x : R0, r0Norm x = 0 → x = r0Zero) ∧ Function.Injective r0ToMat :=
  Order.r0_division

/-- **Theorem 3 (Trace gap, torsion-freeness, and discreteness of `q7Group`)**. -/
theorem q7Group_trace_gap :
    IsMulTorsionFree q7Group ∧ NoOrderTwo q7Group ∧
      (∀ g ∈ q7Group, g ≠ 1 → ‖Matrix.trace g.1‖ < 2 * Real.sqrt 2 →
        Matrix.trace g.1 = wbC ∨ Matrix.trace g.1 = -wbC) ∧
      (∀ g ∈ q7Group, g ≠ 1 → (1 / 4 : ℝ) ≤ sl2FrobSq (g.1 - 1)) :=
  TraceGap.q7Group_trace_gap

/-- **Theorem 4 (Non-diffuseness via a 12-element ravel)**. -/
theorem q7Group_not_diffuse :
    (∃ S : Finset q7Group, S.card = 12 ∧ Collision.IsRavel S) ∧ ¬ Collision.Diffuse q7Group :=
  Ravel.q7Group_not_diffuse

/-- **Theorem 5 (Failure of depth 0, depth 1, and `AxisGap`)**. -/
theorem q7Group_not_depthOne :
    ¬ IsDepthPeakFree (sl2Pairing q7Group) 1 ∧ ¬ AxisGap q7Group ∧
      ¬ IsDepthPeakFree (sl2Pairing q7Group) 0 :=
  Ravel.q7Group_not_depthOne

/-- **Theorem 6 (Depth-2 peak-freeness)**. -/
theorem q7Group_depthTwo_peakFree :
    IsDepthPeakFree (sl2Pairing q7Group) 2 :=
  DepthTwo.q7Group_depthTwo_peakFree

/-- **Theorem 7 (Non-diffuse arithmetic Kleinian group with exact depth-2 unique products)**. -/
theorem q7Group_uniqueProds_not_diffuse :
    IsMulTorsionFree q7Group ∧ UniqueProds q7Group ∧ ¬ Collision.Diffuse q7Group ∧
      IsDepthPeakFree (sl2Pairing q7Group) 2 ∧ ¬ IsDepthPeakFree (sl2Pairing q7Group) 1 := by
  have htg := q7Group_trace_gap
  have hd2 := q7Group_depthTwo_peakFree
  have hup : UniqueProds q7Group :=
    UPMech.Game.uniqueProds_of_peakFree (sl2Pairing q7Group) htg.2.1
      (UPMech.Hierarchy.peakFree_of_depthPeakFree (sl2Pairing q7Group) 2 hd2)
  exact ⟨htg.1, hup, q7Group_not_diffuse.2, hd2, q7Group_not_depthOne.1⟩

/-- **Theorem 8 (Presented image)**: `c6Hom.range ≤ q7Group` has `UniqueProds` and is not
diffuse. -/
theorem c6Hom_range_uniqueProds_not_diffuse :
    UniqueProds c6Hom.range ∧ ¬ Collision.Diffuse c6Hom.range := by
  have hup_q7 : UniqueProds q7Group := q7Group_uniqueProds_not_diffuse.2.1
  have hup_rng : UniqueProds c6Hom.range :=
    UPMech.Family.uniqueProds_of_injective c6Hom.range.subtype Subtype.val_injective hup_q7
  exact ⟨hup_rng, Ravel.c6Hom_range_not_diffuse⟩

end Depth1.Proved
end
