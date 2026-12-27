/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Basic
public import Order.Depth.Inv.Obstacles
public import Order.Depth.Inv.TraceObstructions
public import Order.Depth.Inv.Counterexamples
public import Order.Depth.Inv.Schottky
public import Order.Depth.Inv.CyclicHierarchy

/-!
# Proved re-exports of all 15 frozen headline theorems

Every theorem in `DepthInv.Proved` matches the exact statement of its counterpart in
`Order/Depth/Inv/Statement.lean` (definitionally identical, proved without referencing any
placeholder declaration).
-/

@[expose] public section

universe u v w

namespace DepthInv.Proved

open Complex Matrix Finset UPMech DepthInv

/-! #### Part 1: Intrinsic certification depth as a genuine group invariant -/

/-- **Theorem 1 (Universe independence)**. -/
theorem hasPairingDepth_of_any_universe {G : Type u} [Group G] {Z : Type w}
    (P : SeparatingPairing G Z) (h2 : NoOrderTwo G) {k : ℕ}
    (hk : IsDepthPeakFree P k) :
    HasPairingDepth G k ∧ pairingDepth G ≤ (k : ℕ∞) :=
  DepthInv.Basic.hasPairingDepth_of_any_universe P h2 hk

/-- **Theorem 2 (Exact depth-0 characterization)**. -/
theorem pairingDepth_eq_zero_iff_diffuse (G : Type u) [Group G] :
    (pairingDepth G = 0 ↔ Collision.Diffuse G) ∧
    (HasPairingDepth G 0 ↔ Collision.Diffuse G) :=
  DepthInv.Basic.pairingDepth_eq_zero_iff_diffuse G

/-- **Theorem 3 (Unique-product soundness)**. -/
theorem uniqueProds_of_pairingDepth_lt_top {G : Type u} [Group G]
    (hfin : pairingDepth G < ⊤) : UniqueProds G :=
  DepthInv.Basic.uniqueProds_of_pairingDepth_lt_top hfin

/-- **Theorem 4 (Isomorphism invariance across universes)**. -/
theorem pairingDepth_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : pairingDepth G = pairingDepth H :=
  DepthInv.Basic.pairingDepth_congr e

/-- **Theorem 5 (Monotonicity under injective homomorphisms and subgroups)**. -/
theorem pairingDepth_le_of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) :
    pairingDepth H ≤ pairingDepth G :=
  DepthInv.Basic.pairingDepth_le_of_injective f hf

/-- **Theorem 6 (Direct-product stability with `ℤ`)**. -/
theorem pairingDepth_prod_int (G : Type u) [Group G] :
    pairingDepth (G × Multiplicative ℤ) = pairingDepth G :=
  DepthInv.Basic.pairingDepth_prod_int G

/-- **Theorem 7 (Finite-index behavior)**. -/
theorem pairingDepth_finiteIndex_jump :
    (∀ {G : Type u} [Group G] (K : Subgroup G), pairingDepth K ≤ pairingDepth G) ∧
    IsMulTorsionFree PromislowG ∧ promislowIndex2.Normal ∧ promislowIndex2.index = 2 ∧
    pairingDepth promislowIndex2 = 0 ∧ pairingDepth PromislowG = ⊤ :=
  DepthInv.Counterexamples.pairingDepth_finiteIndex_jump

/-- **Theorem 8 (2-torsion collapse counterexample)**. -/
theorem two_torsion_depthZero_collapse :
    (∀ (Z : Type) (P : SeparatingPairing (Multiplicative (ZMod 2)) Z),
      IsDepthPeakFree P 0) ∧
    (∃ (Z : Type) (_ : SeparatingPairing (Multiplicative (ZMod 2)) Z), True) ∧
    ¬ Collision.Diffuse (Multiplicative (ZMod 2)) ∧
    ¬ UniqueProds (Multiplicative (ZMod 2)) ∧
    pairingDepth (Multiplicative (ZMod 2)) = ⊤ :=
  DepthInv.Counterexamples.two_torsion_depthZero_collapse

/-- **Theorem 9 (Trivial infinity of `sl2Depth` on diffuse groups)**. -/
theorem sl2Depth_trivially_top_on_diffuse :
    Collision.IsLeftOrderable (FreeGroup (Fin 2) × Multiplicative ℤ) ∧
    Collision.Diffuse (FreeGroup (Fin 2) × Multiplicative ℤ) ∧
    pairingDepth (FreeGroup (Fin 2) × Multiplicative ℤ) = 0 ∧
    (∀ ρ : FreeGroup (Fin 2) × Multiplicative ℤ →* SL2C, ¬ Function.Injective ρ) ∧
    sl2Depth (FreeGroup (Fin 2) × Multiplicative ℤ) = ⊤ :=
  DepthInv.Counterexamples.sl2Depth_trivially_top_on_diffuse

/-- **Theorem 10 (`SL(2, ℂ)` depth comparison and representation symmetries)**. -/
theorem sl2Depth_and_symmetry :
    (∀ {G : Type u} [Group G], pairingDepth G ≤ sl2Depth G) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (f : H →* G),
      Function.Injective f → sl2Depth H ≤ sl2Depth G) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (_ : G ≃* H),
      sl2Depth G = sl2Depth H) ∧
    (∀ (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (Γ : Subgroup SL2C),
      sl2PairingDepth (sl2ConjSubgroup P Γ) = sl2PairingDepth Γ) ∧
    (∀ (Γ : Subgroup SL2C),
      sl2PairingDepth (sl2StarSubgroup Γ) = sl2PairingDepth Γ) ∧
    (∀ {G : Type u} [Group G] (ρ : G →* SL2C) (hρ : Function.Injective ρ)
      (χ : G →* ℤˣ) (hρχ : Function.Injective (sl2SignTwist ρ χ)) (k : ℕ),
      IsDepthPeakFree (sl2RepPairing (sl2SignTwist ρ χ) hρχ) k ↔
        IsDepthPeakFree (sl2RepPairing ρ hρ) k) :=
  DepthInv.Counterexamples.sl2Depth_and_symmetry

/-- **Theorem 11 (Universal pairing-independent combinatorial lower bound)**. -/
theorem pairingDepth_gt_of_isDepthObstacle {G : Type u} [Group G] :
    (∀ A : Finset G, IsDepthObstacle 0 A ↔ Collision.IsRavel A) ∧
    (∀ A : Finset G, IsStepRavel 1 A ↔ Collision.IsRavel A) ∧
    (∀ (k : ℕ) (A : Finset G), IsStepRavel (k + 1) A → IsDepthObstacle k A) ∧
    (∀ (k : ℕ) (A : Finset G), IsDepthObstacle k A → (k : ℕ∞) < pairingDepth G) :=
  DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle

/-! #### Part 2: Depth-1 and higher-depth obstructions in `SL(2, ℂ)` -/

/-- **Theorem 12 (Non-elementary discrete depth-1 counterexample)**. -/
theorem schottkyGroup_nonElementary_depthOne :
    Nonempty (FreeGroup (Fin 2) ≃* schottkyGroup) ∧
    IsMulTorsionFree schottkyGroup ∧
    IsDiscreteSL2 schottkyGroup ∧
    (∃ x ∈ schottkyGroup, ∃ y ∈ schottkyGroup, x * y ≠ y * x) ∧
    (∃ g ∈ schottkyGroup, g ≠ 1 ∧ ‖Matrix.trace g.1‖ < 2) ∧
    AxisGap schottkyGroup ∧
    IsDepthPeakFree (sl2Pairing schottkyGroup) 1 ∧
    ¬ IsDepthPeakFree (sl2Pairing schottkyGroup) 0 ∧
    sl2PairingDepth schottkyGroup = 1 :=
  DepthInv.Schottky.schottkyGroup_nonElementary_depthOne

/-- **Theorem 13 (General single-element multi-step trace obstruction)**. -/
theorem not_depthPeakFree_of_pow_trace_lt_two (Γ : Subgroup SL2C) (k : ℕ)
    {g : SL2C} (hmem : g ∈ Γ) (hg : g ≠ 1)
    (htr : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ‖Matrix.trace (g ^ j).1‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) k ∧ (k : ℕ∞) < sl2PairingDepth Γ :=
  DepthInv.TraceObstructions.not_depthPeakFree_of_pow_trace_lt_two Γ k hmem hg htr

/-- **Theorem 14 (Pure-trace two-element depth-1 obstruction)**. -/
theorem not_depthOne_of_two_elem_trace (Γ : Subgroup SL2C)
    {g h : SL2C} (hg_mem : g ∈ Γ) (hh_mem : h ∈ Γ) (hg : g ≠ 1) (hh : h ≠ 1)
    (htg : ‖Matrix.trace g.1‖ < 2)
    (htgh : ‖Matrix.trace (g * h).1‖ < 2)
    (htgih : ‖Matrix.trace (g⁻¹ * h).1‖ < 2)
    (hs : ∃ s : ℂ, s ^ 2 = Matrix.trace (g * h * g⁻¹ * h⁻¹).1 - 2 ∧
      ‖Matrix.trace h.1 + s‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 ∧ (1 : ℕ∞) < sl2PairingDepth Γ :=
  DepthInv.TraceObstructions.not_depthOne_of_two_elem_trace Γ hg_mem hh_mem hg hh
    htg htgh htgih hs

/-! #### Part 3: Strictness across every depth `k : ℕ` -/

/-- **Theorem 15 (Infinite strictness hierarchy at exact depth `k` for every `k : ℕ`)**. -/
theorem cycGroup_exact_sl2PairingDepth :
    (∀ k : ℕ,
      IsDiscreteSL2 (cycGroup k) ∧
      IsMulTorsionFree (cycGroup k) ∧
      Nonempty (Multiplicative ℤ ≃* cycGroup k) ∧
      IsDepthPeakFree (sl2Pairing (cycGroup k)) k ∧
      (1 ≤ k → ¬ IsDepthPeakFree (sl2Pairing (cycGroup k)) (k - 1)) ∧
      sl2PairingDepth (cycGroup k) = (k : ℕ∞) ∧
      pairingDepth (cycGroup k) = 0 ∧
      sl2Depth (cycGroup k) = 0) ∧
    Nonempty (Multiplicative ℤ ≃* UPMech.Extras.ellipticSubgroup) ∧
    sl2PairingDepth UPMech.Extras.ellipticSubgroup = ⊤ :=
  DepthInv.CyclicHierarchy.cycGroup_exact_sl2PairingDepth

end DepthInv.Proved
