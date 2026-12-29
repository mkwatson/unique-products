/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement
public import Order.Depth.UPLaw.OrderAction
public import Order.Depth.UPLaw.TreeDiffuse
public import Order.Depth.UPLaw.DihedralPromislow
public import Order.Depth.UPLaw.DepthOneChar
public import Order.Depth.UPLaw.TraceRavel
public import Order.Depth.UPLaw.Barriers

/-!
# Certified proofs of all eight frozen headline theorems (`UPLaw.Proved`)

Every theorem in `UPLaw.Proved` matches the exact frozen statement of its counterpart in
`UPLaw/Statement.lean` (SHA-256 locked in `Statement.frozen.sha`) and depends only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

universe u v

namespace UPLaw.Proved

open Complex Matrix Finset UPMech DepthInv CubeUP KRDiffuse UPLaw

/-- **Theorem 1 (Exact order-preserving action law for `IsDepthObstacle`, `Diffuse`, `UniqueProds`,
and `pairingDepth`)**. -/
theorem orderAction_depthObstacle_and_pairingDepth
    {G : Type u} {X : Type v} [Group G] [LinearOrder X] [Nonempty X] [MulAction G X]
    (hmono : ∀ (g : G) {x y : X}, x ≤ y → g • x ≤ g • y) :
    (∀ (k : ℕ) (A : Finset G), DepthInv.IsDepthObstacle k A →
      ∃ x : X, ∃ B : Finset (MulAction.stabilizer G x), DepthInv.IsDepthObstacle k B) ∧
    (Collision.Diffuse G ↔ ∀ x : X, Collision.Diffuse (MulAction.stabilizer G x)) ∧
    (UniqueProds G ↔ ∀ x : X, UniqueProds (MulAction.stabilizer G x)) ∧
    (Countable G →
      DepthInv.pairingDepth G = ⨆ x : X, DepthInv.pairingDepth (MulAction.stabilizer G x)) :=
  UPLaw.OrderAction.orderAction_depthObstacle_and_pairingDepth hmono

/-- **Theorem 2 (Exact characterization and separation of `UniqueProds` and `Diffuse` for diffuse
actions, concentrated subgroups, diffuse-link tree actions, and free products)**. -/
theorem diffuseAction_and_tree_char_and_separation :
    (∀ {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V],
      CubeUP.IsWeaklyDiffuseAction G V →
      (Collision.Diffuse G ↔ ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v)) ∧
      (UniqueProds G ↔ ∀ v : V, UniqueProds (MulAction.stabilizer G v))) ∧
    (∀ {G : Type u} [Group G] (H : Subgroup G),
      IsConcentrated H →
      (Collision.Diffuse G ↔ Collision.Diffuse H) ∧
      (UniqueProds G ↔ UniqueProds H) ∧
      ((UniqueProds G ∧ ¬ Collision.Diffuse G) ↔ (UniqueProds H ∧ ¬ Collision.Diffuse H))) ∧
    (∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
      Collision.Diffuse (G ⧸ N) → IsConcentrated N) ∧
    (∀ {G : Type u} {X : Type v} [Group G] [LinearOrder X] [MulAction G X]
      (_hmono : ∀ (g : G) {x y : X}, x ≤ y → g • x ≤ g • y) (x : X),
      IsConcentrated (MulAction.stabilizer G x)) ∧
    (∀ {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V]
      (T : SimpleGraph V) (_hT : T.IsTree) (hact : CubeUP.IsInversionFreeGraphAction (G := G) T),
      (∀ v : V, letI := CubeUP.linkAction hact.1 v
        CubeUP.IsDiffuseAction (MulAction.stabilizer G v) {w : V // T.Adj v w}) →
      (Collision.Diffuse G ↔ ∀ v : V, Collision.Diffuse (MulAction.stabilizer G v)) ∧
      (UniqueProds G ↔ ∀ v : V, UniqueProds (MulAction.stabilizer G v)) ∧
      ((UniqueProds G ∧ ¬ Collision.Diffuse G) ↔
        (∀ v : V, UniqueProds (MulAction.stabilizer G v)) ∧
        (∃ v : V, ¬ Collision.Diffuse (MulAction.stabilizer G v)))) ∧
    (∀ {A B : Type u} [Group A] [Group B],
      (Collision.Diffuse (Monoid.Coprod A B) ↔ Collision.Diffuse A ∧ Collision.Diffuse B) ∧
      (UniqueProds (Monoid.Coprod A B) ↔ UniqueProds A ∧ UniqueProds B)) ∧
    (IsMulTorsionFree (Monoid.Coprod Depth1.q7Group Depth1.q7Group) ∧
      UniqueProds (Monoid.Coprod Depth1.q7Group Depth1.q7Group) ∧
      ¬ Collision.Diffuse (Monoid.Coprod Depth1.q7Group Depth1.q7Group)) :=
  UPLaw.TreeDiffuse.diffuseAction_and_tree_char_and_separation

/-- **Theorem 3 (Zero-separation collapse for virtually free / finite-stabilizer tree actions)**. -/
theorem virtuallyFree_tree_collapse
    {G : Type u} {V : Type v} [Group G] [MulAction G V] [Nonempty V]
    (T : SimpleGraph V) (hT : T.IsTree) (hact : CubeUP.IsInversionFreeGraphAction (G := G) T)
    (hfin : ∀ v : V, Finite (MulAction.stabilizer G v)) :
    (UniqueProds G ↔ Collision.Diffuse G) ∧
    (Collision.Diffuse G ↔ IsMulTorsionFree G) ∧
    (IsMulTorsionFree G ↔ ∀ v : V, MulAction.stabilizer G v = ⊥) ∧
    (UniqueProds G ↔ DepthInv.pairingDepth G = 0) :=
  UPLaw.TreeDiffuse.virtuallyFree_tree_collapse T hT hact hfin

/-- **Theorem 4 (Exact `DihedralGroup 0` obstruction law and sharp breakdown of Theorem 2 without
diffuse links on `UPMech.PromislowG`)**. -/
theorem dihedralInf_width_matching_and_promislow_tree_breakdown :
    (∀ {G : Type u} [Group G] (π : G →* DihedralGroup 0) (_hker : UniqueProds π.ker)
      (A B : Finset G), IUPLaw.IsNonUPPair A B →
      let U := A.image π
      let V := B.image π
      ∃ (hU0 : (dInfRotSlice U).Nonempty) (hU1 : (dInfReflSlice U).Nonempty)
        (hV0 : (dInfRotSlice V).Nonempty) (hV1 : (dInfReflSlice V).Nonempty),
        finsetWidth (dInfRotSlice U) hU0 = finsetWidth (dInfReflSlice U) hU1 ∧
        finsetWidth (dInfRotSlice V) hV0 = finsetWidth (dInfReflSlice V) hV1) ∧
    (∀ {G : Type u} [Group G] (π : G →* DihedralGroup 0) (_hker : Collision.Diffuse π.ker)
      (R : Finset G), Collision.IsRavel R →
      (dInfRotSlice (R.image π)).Nonempty ∧ (dInfReflSlice (R.image π)).Nonempty ∧
      ∃ a ∈ R, ∃ g : G, g ≠ 1 ∧ g * a ∈ R ∧ g⁻¹ * a ∈ R ∧
        dInfIsRefl (π g) = true ∧ g ^ 2 ∈ π.ker) ∧
    (letI := promislowLineAction;
      lineGraph.IsTree ∧
      CubeUP.IsInversionFreeGraphAction (G := UPMech.PromislowG) lineGraph ∧
      (∀ v : ℤ,
        Collision.IsLeftOrderable (MulAction.stabilizer UPMech.PromislowG v) ∧
        Collision.Diffuse (MulAction.stabilizer UPMech.PromislowG v)) ∧
      ¬ UniqueProds UPMech.PromislowG ∧
      ¬ Collision.Diffuse UPMech.PromislowG) :=
  UPLaw.DihedralPromislow.dihedralInf_width_matching_and_promislow_tree_breakdown

/-- **Theorem 5 (Exact 10-offset combinatorial characterization of
`DepthInv.IsDepthObstacle 1`)**. -/
theorem depthObstacle_one_iff_tenOffset
    {G : Type u} [Group G] (A : Finset G) :
    DepthInv.IsDepthObstacle 1 A ↔
      A.Nonempty ∧ ∀ a ∈ A, ∃ g h₁ h₂ : G,
        g ≠ 1 ∧ h₁ ≠ 1 ∧ h₂ ≠ 1 ∧
        g * a ∈ A ∧ g⁻¹ * a ∈ A ∧
        h₁ * g * a ∈ A ∧ g⁻¹ * h₁ * g * a ∈ A ∧ h₁⁻¹ * a ∈ A ∧ h₁⁻¹ * g * a ∈ A ∧
        h₂ * g⁻¹ * a ∈ A ∧ g * h₂ * g⁻¹ * a ∈ A ∧ h₂⁻¹ * a ∈ A ∧ h₂⁻¹ * g⁻¹ * a ∈ A :=
  UPLaw.DepthOneChar.depthObstacle_one_iff_tenOffset A

/-- **Theorem 6 (Multi-step ravel trace exclusion in torsion-free `SL(2, ℂ)` and `PSL(2, ℂ)`)**. -/
theorem sl2C_no_stepRavel_of_pow_trace_ge_two (m : ℕ) (hm : 1 ≤ m) :
    (∀ (Γ : Subgroup UPMech.SL2C), IsMulTorsionFree Γ →
      (∀ g : Γ, g ≠ 1 → ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (2 : ℝ) ≤ ‖Matrix.trace (g ^ j).1.1‖) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel m A) ∧
    (∀ (Γ : Subgroup PSL2C), IsMulTorsionFree Γ →
      (∀ g : UPMech.SL2C, (QuotientGroup.mk g : PSL2C) ∈ Γ →
        (QuotientGroup.mk g : PSL2C) ≠ 1 →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (2 : ℝ) ≤ ‖Matrix.trace (g ^ j).1‖) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel m A) :=
  UPLaw.TraceRavel.sl2C_no_stepRavel_of_pow_trace_ge_two m hm

/-- **Theorem 7 (Universal imaginary quadratic no-2-step-ravel law across all negative
discriminants `D < 0` with zero exceptions and sharp floor `√7`)**. -/
theorem quadInt_no_twoStepRavel_all_negDisc :
    (∀ D : ℤ, IsQuadDisc D → ∀ z : ℂ, IsQuadInt D z →
      z ≠ 0 → z ≠ 1 → z ≠ -1 →
      (2 : ℝ) ≤ ‖z‖ ∨ Real.sqrt 7 ≤ ‖z ^ 2 - 2‖) ∧
    (IsQuadDisc (-3) ∧ ∃ z : ℂ, IsQuadInt (-3) z ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧
      ‖z‖ = 1 ∧ ‖z ^ 2 - 2‖ = Real.sqrt 7) ∧
    (∀ D : ℤ, IsQuadDisc D → ∀ (Γ : Subgroup UPMech.SL2C), IsMulTorsionFree Γ →
      (∀ g : Γ, IsQuadInt D (Matrix.trace g.1.1)) →
      (∀ g : Γ, g ≠ 1 →
        (2 : ℝ) ≤ ‖Matrix.trace g.1.1‖ ∨ Real.sqrt 7 ≤ ‖Matrix.trace (g ^ 2).1.1‖) ∧
      (∀ A : Finset Γ, ¬ DepthInv.IsStepRavel 2 A)) ∧
    (∀ D : ℤ, IsQuadDisc D → ∀ (Γ : Subgroup PSL2C), IsMulTorsionFree Γ →
      (∀ g : UPMech.SL2C, (QuotientGroup.mk g : PSL2C) ∈ Γ → IsQuadInt D (Matrix.trace g.1)) →
      ∀ A : Finset Γ, ¬ DepthInv.IsStepRavel 2 A) ∧
    (IsMulTorsionFree UPMech.m036Subgroup ∧
      (∀ g : UPMech.m036Subgroup, IsQuadInt (-3) (Matrix.trace g.1.1)) ∧
      ¬ Collision.Diffuse UPMech.m036Subgroup ∧
      (∀ A : Finset UPMech.m036Subgroup, ¬ DepthInv.IsStepRavel 2 A)) ∧
    (IsMulTorsionFree Depth1.q7Group ∧
      (∀ g : Depth1.q7Group, IsQuadInt (-7) (Matrix.trace g.1.1)) ∧
      ¬ Collision.Diffuse Depth1.q7Group ∧
      UniqueProds Depth1.q7Group ∧
      (∀ A : Finset Depth1.q7Group, ¬ DepthInv.IsStepRavel 2 A)) :=
  UPLaw.TraceRavel.quadInt_no_twoStepRavel_all_negDisc

/-- **Theorem 8 (Sharpness barriers around Theorem 7: torsion, degree-4 `m159(2, 3)`, and
non-UP no-2-step-ravel on `PromislowG`)**. -/
theorem quadInt_sharpness_barriers_degree4_and_torsion :
    (∃ (Γ : Subgroup UPMech.SL2C),
      (∀ g : Γ, IsQuadInt (-3) (Matrix.trace g.1.1)) ∧
      ∃ A : Finset Γ, A.card = 3 ∧ DepthInv.IsStepRavel 2 A) ∧
    ((∃ g : IUPLaw.M159MatGroup, g ≠ 1 ∧
        ‖Matrix.trace g.1.1‖ = 1 ∧ ‖Matrix.trace (g ^ 2).1.1‖ = Real.sqrt 3 ∧
        ‖Matrix.trace g.1.1‖ < 2 ∧ ‖Matrix.trace (g ^ 2).1.1‖ < 2) ∧
      ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing IUPLaw.M159MatGroup) 1 ∧
      ¬ UniqueProds IUPLaw.M159MatGroup) ∧
    (IsMulTorsionFree UPMech.PromislowG ∧
      (∀ A : Finset UPMech.PromislowG, ¬ DepthInv.IsStepRavel 2 A) ∧
      ¬ UniqueProds UPMech.PromislowG) :=
  UPLaw.Barriers.quadInt_sharpness_barriers_degree4_and_torsion

end UPLaw.Proved
