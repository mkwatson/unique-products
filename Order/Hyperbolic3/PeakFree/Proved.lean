/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.Game
public import Order.Hyperbolic3.PeakFree.Hierarchy
public import Order.Hyperbolic3.PeakFree.SL2
public import Order.Hyperbolic3.PeakFree.AxisGap
public import Order.Hyperbolic3.PeakFree.M036
public import Order.Hyperbolic3.PeakFree.Barriers
public import Order.Hyperbolic3.PeakFree.Family

/-!
# Proved re-exports of all 17 frozen headline theorems

Every theorem in `UPMech.Proved` matches the exact statement of its counterpart in
`Statement.lean` (verified to be definitionally identical).
-/

@[expose] public section

namespace UPMech.Proved

open Complex Matrix Finset UPMech

variable {G H Z : Type*} [Group G] [Group H]

/-! #### Group 1: General Bilinear Peak-Refutation Criterion -/

/-- **Theorem 1 (`C → UniqueProds`)**. -/
theorem uniqueProds_of_peakFree (P : SeparatingPairing G Z)
    (h2 : NoOrderTwo G) (hpf : IsPeakFree P) : UniqueProds G :=
  UPMech.Game.uniqueProds_of_peakFree P h2 hpf

/-- **Theorem 2 (`C_0 → Diffuse`)**. -/
theorem diffuse_of_depthZero_peakFree (P : SeparatingPairing G Z)
    (h2 : NoOrderTwo G) (h0 : IsDepthPeakFree P 0) : Collision.Diffuse G :=
  UPMech.Game.diffuse_of_depthZero_peakFree P h2 h0

/-- **Theorem 3 (Hierarchy inclusion)**. -/
theorem peakFree_of_depthPeakFree (P : SeparatingPairing G Z) (k : ℕ)
    (hk : IsDepthPeakFree P k) : IsPeakFree P :=
  UPMech.Hierarchy.peakFree_of_depthPeakFree P k hk

/-- **Theorem 4 (Depth monotonicity)**. -/
theorem depthPeakFree_mono (P : SeparatingPairing G Z) {k l : ℕ} (hkl : k ≤ l)
    (hk : IsDepthPeakFree P k) : IsDepthPeakFree P l :=
  UPMech.Hierarchy.depthPeakFree_mono P hkl hk

/-- **Theorem 5 (Subgroup inheritance)**. -/
theorem peakFree_of_injective (P : SeparatingPairing G Z) (f : H →* G)
    (hf : Function.Injective f) (hpf : IsPeakFree P) :
    IsPeakFree (P.pullback f hf) :=
  UPMech.Hierarchy.peakFree_of_injective P f hf hpf

/-! #### Group 2: `SL(2, ℂ)` Specialization and Analytic Second-Step Axis-Gap Criterion -/

/-- **Theorem 6 (Depth-0 trace characterization)**. -/
theorem sl2C_depthZero_iff_trace_ge_two (Γ : Subgroup SL2C) (h2 : NoOrderTwo Γ) :
    IsDepthPeakFree (sl2Pairing Γ) 0 ↔
      ∀ g ∈ Γ, g ≠ 1 → (2 : ℝ) ≤ ‖Matrix.trace g.1‖ :=
  UPMech.SL2.sl2C_depthZero_iff_trace_ge_two Γ h2

/-- **Theorem 7 (Pure-trace axis-displacement identity and diagonal-scaling lower bound)**. -/
theorem axisDisp_eq_diag (g h P : SL2C) (lam : ℂ) (hlam : lam ≠ 0) (hne : lam ≠ lam⁻¹)
    (hdiag : (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹]) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := (P * h * P⁻¹).1
    axisDisp g lam h = ‖M 0 0‖ ^ 2 + ‖M 1 1‖ ^ 2 + 2 * ‖M 0 1 * M 1 0‖ ∧
      ∀ α : ℝ, 0 < α → axisDisp g lam h ≤ sl2FrobSq (scaleMat2 α M) :=
  UPMech.SL2.axisDisp_eq_diag g h P lam hlam hne hdiag

/-- **Theorem 8 (Second-step trace-and-axis obstruction)**. -/
theorem sl2C_second_step_obstruction (Γ : Subgroup SL2C) (h2 : NoOrderTwo Γ)
    (hnu : ¬ UniqueProds Γ) :
    ∃ g ∈ Γ, ∃ h ∈ Γ, g ≠ 1 ∧ h ≠ 1 ∧
      ‖Matrix.trace g.1‖ < 2 ∧
      ‖Matrix.trace h.1‖ * ‖Matrix.trace g.1‖ < 4 ∧
      ∀ lam : ℂ, 1 < ‖lam‖ → lam ^ 2 - Matrix.trace g.1 * lam + 1 = 0 →
        ‖Matrix.trace g.1‖ ^ 2 * axisDisp g lam h ≤ axisCeilingNum lam ∧
        (2 + ‖Matrix.trace g.1‖ * Real.sqrt (4 - ‖Matrix.trace g.1‖ ^ 2) <
            ‖Matrix.trace g.1 ^ 2 - 2‖ → h ≠ g ∧ h ≠ g⁻¹) :=
  UPMech.AxisGap.sl2C_second_step_obstruction Γ h2 hnu

/-- **Theorem 9 (Analytic Depth-1 UP Criterion)**. -/
theorem sl2C_depthOne_of_axisGap (Γ : Subgroup SL2C) (h2 : NoOrderTwo Γ)
    (hgap : AxisGap Γ) :
    IsDepthPeakFree (sl2Pairing Γ) 1 ∧ UniqueProds Γ :=
  UPMech.AxisGap.sl2C_depthOne_of_axisGap Γ h2 hgap

/-- **Theorem 10 (Strict separation of Depth 1 from Depth 0 below `‖tr‖ = 2`)**. -/
theorem axisGapExample_strictly_below_two :
    NoOrderTwo axisGapExample ∧ AxisGap axisGapExample ∧
      IsDepthPeakFree (sl2Pairing axisGapExample) 1 ∧
      ¬ IsDepthPeakFree (sl2Pairing axisGapExample) 0 :=
  UPMech.AxisGap.axisGapExample_strictly_below_two

/-! #### Group 3: Bridge to `π₁(m036(-3, 2))` and Low-Depth Obstruction -/

/-- **Theorem 11 (`m036` bridge)**. -/
theorem m036_peakFree_of_cover (M : Boundary.Model) (hρ : M.ρ = M036.Rep.ρ)
    (H : Boundary.Frame M) (pool : Finset Five.G)
    (hfull : Boundary.Full M pool) (hcov : Boundary.Cover H pool) :
    IsPeakFree (sl2Pairing m036Subgroup) :=
  UPMech.M036.m036_peakFree_of_cover M hρ H pool hfull hcov

/-- **Theorem 12 (`m036` low-depth obstruction)**. -/
theorem m036_not_depthOne_peakFree :
    ¬ IsDepthPeakFree (sl2Pairing m036Subgroup) 1 ∧ ¬ AxisGap m036Subgroup :=
  UPMech.M036.m036_not_depthOne_peakFree

/-! #### Group 4: Structural Barriers -/

/-- **Theorem 13 (Finite-index diffuse barrier)**. -/
theorem promislow_indexTwo_leftOrderable_not_uniqueProds :
    IsMulTorsionFree PromislowG ∧ promislowIndex2.Normal ∧ promislowIndex2.index = 2 ∧
      Collision.IsLeftOrderable promislowIndex2 ∧ Collision.Diffuse promislowIndex2 ∧
      ¬ UniqueProds PromislowG :=
  UPMech.Barriers.promislow_indexTwo_leftOrderable_not_uniqueProds

/-- **Theorem 14 (Invariant bi-order collapse barrier)**. -/
theorem leftOrderable_of_invariant_biOrder_index_two (K : Subgroup G)
    (h2 : NoOrderTwo G) (hN : K.Normal) (hidx : K.index = 2)
    (ord : LinearOrder K) (hleft : MulLeftStrictMono K)
    (hconj : ∀ (g : G) (x y : K), x < y →
      (⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩ : K) < ⟨g * y * g⁻¹, hN.conj_mem _ y.2 g⟩) :
    Collision.IsLeftOrderable G ∧ Collision.Diffuse G :=
  UPMech.Barriers.leftOrderable_of_invariant_biOrder_index_two K h2 hN hidx ord hleft hconj

/-- **Theorem 15 (Non-discrete barrier)**. -/
theorem not_depthOne_of_dense_sl2C (Γ : Subgroup SL2C)
    (hdense : ∀ M : SL2C, ∀ ε : ℝ, 0 < ε → ∃ h ∈ Γ, sl2FrobSq (h.1 - M.1) < ε)
    (hshort : ∃ g ∈ Γ, g ≠ 1 ∧ ‖Matrix.trace g.1‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 :=
  UPMech.Barriers.not_depthOne_of_dense_sl2C Γ hdense hshort

/-! #### Group 5: Families of Non-Diffuse `UniqueProds` Groups -/

/-- **Theorem 16 (Second closed hyperbolic 3-manifold)**. -/
theorem m036Cover3_nonDiffuse_of_up :
    m036Cover3.Normal ∧ m036Cover3.index = 3 ∧
      ¬ Collision.Diffuse m036Cover3 ∧
      (UniqueProds Witness.M44.GroupOfFilling → UniqueProds m036Cover3) :=
  UPMech.Family.m036Cover3_nonDiffuse_of_up

/-- **Theorem 17 (Infinite non-isomorphic family of non-diffuse UP groups)**. -/
theorem infinite_family_nonDiffuse_uniqueProds (G₀ : Type*) [Group G₀]
    (hup : UniqueProds G₀) (hnd : ¬ Collision.Diffuse G₀)
    (htr : ∀ φ : G₀ →* Multiplicative ℤ, φ = 1) :
    (∀ n : ℕ, UniqueProds (G₀ × (Fin n → Multiplicative ℤ))) ∧
    (∀ n : ℕ, ¬ Collision.Diffuse (G₀ × (Fin n → Multiplicative ℤ))) ∧
    (∀ m n : ℕ,
      Nonempty (G₀ × (Fin m → Multiplicative ℤ) ≃* G₀ × (Fin n → Multiplicative ℤ)) →
      m = n) :=
  UPMech.Family.infinite_family_nonDiffuse_uniqueProds G₀ hup hnd htr

end UPMech.Proved
end
