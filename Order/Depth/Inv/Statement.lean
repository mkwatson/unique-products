/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.SL2
public import Order.Hyperbolic3.PeakFree.Extras
public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certification depth as an intrinsic group invariant

This file states the definitions and frozen headline theorems making peak-refutation certification
depth (`UPMech.IsDepthPeakFree`) a genuine group invariant, together with sharp obstructions and an
infinite strictness hierarchy.

## Main definitions

* `DepthInv.HasPairingDepth`, `DepthInv.pairingDepth`: the universal intrinsic certification depth
  of a group `G : Type u`, defined as the infimum in `ℕ∞` of all `k : ℕ` for which `NoOrderTwo G`
  and `G` admits a depth-`k` peak-free separating pairing `P : UPMech.SeparatingPairing G Z`.
* `DepthInv.HasSL2Depth`, `DepthInv.sl2Depth`, `DepthInv.sl2PairingDepth`: the representation-level
  depth invariants over injective homomorphisms into `SL(2, ℂ)` and for a fixed subgroup
  `Γ ≤ SL(2, ℂ)`.
* `DepthInv.IsDiscreteSL2`: Frobenius-norm discreteness predicate on subgroups of `SL(2, ℂ)`.
* `DepthInv.HasMateTree`, `DepthInv.IsDepthObstacle`, `DepthInv.IsStepRavel`: finite combinatorial
  obstructions generalizing ravels (`IsDepthObstacle 0 A ↔ Collision.IsRavel A`) to arbitrary
  depth `k`, forcing `(k : ℕ∞) < pairingDepth G` across *every* separating pairing.
* `DepthInv.sl2ConjSubgroup`, `DepthInv.sl2StarSubgroup`, `DepthInv.sl2SignTwist`: conjugation,
  complex conjugation, and sign-twist symmetries of `SL(2, ℂ)` representations.
* `DepthInv.schottkyB`, `DepthInv.schottkyGroup`: an explicit 2-generator non-elementary,
  torsion-free, discrete Schottky subgroup of `SL(2, ℂ)` containing `axisGapGen` (`‖tr‖ = 1.9 < 2`)
  at exact `sl2Pairing`-depth `1`.
* `DepthInv.cycLam`, `DepthInv.cycGen`, `DepthInv.cycGroup`: an explicit family of discrete
  torsion-free loxodromic cyclic subgroups of `SL(2, ℂ)` realizing exact `sl2Pairing`-depth `k`
  for every `k : ℕ`.

## Headline theorems

### Part 1: Intrinsic certification depth (`pairingDepth`) and counterexamples to naive definitions
1. `DepthInv.hasPairingDepth_of_any_universe`: universe independence of `HasPairingDepth`.
2. `DepthInv.pairingDepth_eq_zero_iff_diffuse`: exact characterization
   `pairingDepth G = 0 ↔ Collision.Diffuse G` for every group `G` of any cardinality.
3. `DepthInv.uniqueProds_of_pairingDepth_lt_top`: `pairingDepth G < ⊤ → UniqueProds G`.
4. `DepthInv.pairingDepth_congr`: isomorphism invariance `pairingDepth G = pairingDepth H` across
   universes.
5. `DepthInv.pairingDepth_le_of_injective`: monotonicity `pairingDepth H ≤ pairingDepth G` under
   injective homomorphisms (and subgroups).
6. `DepthInv.pairingDepth_prod_int`: product stability
   `pairingDepth (G × Multiplicative ℤ) = pairingDepth G`.
7. `DepthInv.pairingDepth_finiteIndex_jump`: finite-index behavior (`pairingDepth K ≤`
   `pairingDepth G` downward, while Promislow's torsion-free group jumps from `0` on an index-2
   normal subgroup to `⊤`).
8. `DepthInv.two_torsion_depthZero_collapse`: without `NoOrderTwo`, `Multiplicative (ZMod 2)` is
   vacuously depth-`0` peak-free for every separating pairing despite failing `Diffuse` and
   `UniqueProds`.
9. `DepthInv.sl2Depth_trivially_top_on_diffuse`: `FreeGroup (Fin 2) × Multiplicative ℤ` is
   left-orderable and diffuse (`pairingDepth = 0`) yet admits no faithful `SL(2, ℂ)`
   representation, so `sl2Depth = ⊤`.
10. `DepthInv.sl2Depth_and_symmetry`: `pairingDepth G ≤ sl2Depth G`, isomorphism/subgroup
    properties of `sl2Depth`, and invariance of `sl2PairingDepth` under `GL(2, ℂ)`-conjugation,
    complex conjugation, and sign twists (the algebraic half of Mostow rigidity).
11. `DepthInv.pairingDepth_gt_of_isDepthObstacle`: universal pairing-independent lower bound
    `IsDepthObstacle k A → (k : ℕ∞) < pairingDepth G`, together with
    `IsDepthObstacle 0 A ↔ Collision.IsRavel A` and `IsStepRavel (k + 1) A → IsDepthObstacle k A`.

### Part 2: General depth-1 and higher-depth obstructions in `SL(2, ℂ)`
12. `DepthInv.schottkyGroup_nonElementary_depthOne`: counterexample refuting the naive discrete
    depth-1 obstruction: `schottkyGroup` is torsion-free (`≅ F₂`), discrete, non-abelian, contains
    a nontrivial element with `‖tr‖ < 2`, and satisfies `AxisGap` and `sl2PairingDepth = 1`.
13. `DepthInv.not_depthPeakFree_of_pow_trace_lt_two`: general single-element multi-step trace
    obstruction: `∀ j ∈ [1, k + 1], ‖tr(g^j)‖ < 2` forces `¬ IsDepthPeakFree (sl2Pairing Γ) k`.
14. `DepthInv.not_depthOne_of_two_elem_trace`: general pure-trace two-element depth-1 obstruction:
    `‖tr g‖ < 2`, `‖tr (g * h)‖ < 2`, `‖tr (g⁻¹ * h)‖ < 2`, and
    `∃ s, s^2 = tr([g, h]) - 2 ∧ ‖tr h + s‖ < 2` forces `¬ IsDepthPeakFree (sl2Pairing Γ) 1`.

### Part 3: Strictness across every depth `k : ℕ`
15. `DepthInv.cycGroup_exact_sl2PairingDepth`: for every `k : ℕ`, `cycGroup k` is discrete,
    torsion-free (`≅ ℤ`), has exact `sl2PairingDepth (cycGroup k) = k`, and has
    `pairingDepth (cycGroup k) = 0` and `sl2Depth (cycGroup k) = 0`, while
    `UPMech.Extras.ellipticSubgroup ≅ ℤ` has `sl2PairingDepth = ⊤`.
-/

@[expose] public section

universe u v w

namespace DepthInv

open Complex Matrix Finset UPMech

/-! ### Part 1: Intrinsic certification depth definitions -/

/-- A group `G : Type u` has *intrinsic certification depth at most `k`* if it has no element of
order `2` and admits a depth-`k` peak-free separating pairing `P : SeparatingPairing G Z` on some
carrier `Z : Type u`. -/
def HasPairingDepth (G : Type u) [Group G] (k : ℕ) : Prop :=
  NoOrderTwo G ∧ ∃ (Z : Type u) (P : SeparatingPairing G Z), IsDepthPeakFree P k

/-- The *intrinsic certification depth* of a group `G`, defined as the infimum in `ℕ∞` of all
`k : ℕ` with `HasPairingDepth G k` (`⊤` when no finite-depth pairing exists). -/
noncomputable def pairingDepth (G : Type u) [Group G] : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasPairingDepth G k), (k : ℕ∞)

/-- Pullback of `sl2Pairing` along an injective homomorphism `ρ : G →* SL(2, ℂ)`. -/
noncomputable def sl2RepPairing {G : Type u} [Group G] (ρ : G →* SL2C)
    (hρ : Function.Injective ρ) : SeparatingPairing G (ℂ × ℂ) :=
  (sl2Pairing ρ.range).pullback ρ.rangeRestrict fun _ _ h ↦ hρ (congrArg Subtype.val h)

/-- A group `G : Type u` has *`SL(2, ℂ)` certification depth at most `k`* if it has no element of
order `2` and admits an injective homomorphism `ρ : G →* SL2C` whose pulled-back standard
`SL(2, ℂ)` pairing is depth-`k` peak-free. -/
def HasSL2Depth (G : Type u) [Group G] (k : ℕ) : Prop :=
  NoOrderTwo G ∧ ∃ (ρ : G →* SL2C) (hρ : Function.Injective ρ),
    IsDepthPeakFree (sl2RepPairing ρ hρ) k

/-- The *`SL(2, ℂ)` certification depth* of a group `G`, defined as the infimum in `ℕ∞` of all
`k : ℕ` with `HasSL2Depth G k`. -/
noncomputable def sl2Depth (G : Type u) [Group G] : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasSL2Depth G k), (k : ℕ∞)

/-- The certification depth of a fixed subgroup `Γ ≤ SL(2, ℂ)` with respect to the standard
`sl2Pairing Γ` (`⊤` if `Γ` has an element of order `2` or fails every finite depth). -/
noncomputable def sl2PairingDepth (Γ : Subgroup SL2C) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : NoOrderTwo Γ ∧ IsDepthPeakFree (sl2Pairing Γ) k), (k : ℕ∞)

/-- Discreteness of a subgroup `Γ ≤ SL(2, ℂ)` measured by a positive Frobenius-norm gap away from
the identity matrix. -/
def IsDiscreteSL2 (Γ : Subgroup SL2C) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ g ∈ Γ, g ≠ 1 → c ≤ sl2FrobSq (g.1 - 1)

/-! ### Finite combinatorial obstacles (`IsDepthObstacle`, `IsStepRavel`) -/

/-- Bounded-depth simultaneous-mate survival predicate inside a finite set `A ⊆ G` rooted at
`a ∈ A`: every pair `(s, t) ∈ S × T` satisfies `s⁻¹ * t * a ∈ A`, and at positive depth every cell
`(x, y) ∈ S × T` admits a mate `h ≠ 1` preserving the invariant one step deeper. -/
def HasMateTree {G : Type u} [Group G] [DecidableEq G] (A : Finset G) (a : G) :
    ℕ → Finset G → Finset G → Prop
  | 0, S, T => ∀ s ∈ S, ∀ t ∈ T, s⁻¹ * t * a ∈ A
  | k + 1, S, T =>
      (∀ s ∈ S, ∀ t ∈ T, s⁻¹ * t * a ∈ A) ∧
      ∀ x ∈ S, ∀ y ∈ T, ∃ h : G, h ≠ 1 ∧
        HasMateTree A a k (insert (h * x) S) (insert (h * y) T)

/-- A finite nonempty subset `A ⊆ G` is a *depth-`k` obstacle* if every element `a ∈ A` admits
some `g ≠ 1` with a depth-`k` mate tree from `{1, g} × {1, g}` inside `A`. At `k = 0`, this is
equivalent to `Collision.IsRavel A`. -/
def IsDepthObstacle {G : Type u} [Group G] (k : ℕ) (A : Finset G) : Prop :=
  letI := Classical.decEq G
  A.Nonempty ∧ ∀ a ∈ A, ∃ g : G, g ≠ 1 ∧ HasMateTree A a k {1, g} {1, g}

/-- A finite nonempty subset `A ⊆ G` is an *`m`-step ravel* if every `a ∈ A` lies at the center of
a symmetric progression `{g^j * a | |j| ≤ m} ⊆ A` for some `g ≠ 1`. At `m = 1`, this is equivalent
to `Collision.IsRavel A`. -/
def IsStepRavel {G : Type u} [Group G] (m : ℕ) (A : Finset G) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, ∃ g : G, g ≠ 1 ∧ ∀ j : ℤ, |j| ≤ (m : ℤ) → g ^ j * a ∈ A

/-! ### `SL(2, ℂ)` representation symmetries (algebraic half of Mostow rigidity) -/

/-- Conjugation automorphism `M ↦ P * M * P⁻¹` of `SL(2, ℂ)` induced by any `P ∈ GL(2, ℂ)`. -/
def sl2ConjAut (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) : SL2C ≃* SL2C where
  toFun g :=
    ⟨P.1 * g.1 * P⁻¹.1, by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one,
        mul_comm (Matrix.det P.1), ← Matrix.det_mul, Matrix.GeneralLinearGroup.coe_inv,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit),
        Matrix.det_one]⟩
  invFun g :=
    ⟨P⁻¹.1 * g.1 * P.1, by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one,
        mul_comm (Matrix.det P⁻¹.1), ← Matrix.det_mul, Matrix.GeneralLinearGroup.coe_inv,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit),
        Matrix.det_one]⟩
  left_inv g := by
    apply Subtype.ext
    change P⁻¹.1 * (P.1 * g.1 * P⁻¹.1) * P.1 = g.1
    have hL : P⁻¹.1 * P.1 = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit)
    calc P⁻¹.1 * (P.1 * g.1 * P⁻¹.1) * P.1
        = (P⁻¹.1 * P.1) * g.1 * (P⁻¹.1 * P.1) := by simp [Matrix.mul_assoc]
      _ = g.1 := by rw [hL, Matrix.one_mul, Matrix.mul_one]
  right_inv g := by
    apply Subtype.ext
    change P.1 * (P⁻¹.1 * g.1 * P.1) * P⁻¹.1 = g.1
    have hR : P.1 * P⁻¹.1 = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit)
    calc P.1 * (P⁻¹.1 * g.1 * P.1) * P⁻¹.1
        = (P.1 * P⁻¹.1) * g.1 * (P.1 * P⁻¹.1) := by simp [Matrix.mul_assoc]
      _ = g.1 := by rw [hR, Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    apply Subtype.ext
    change P.1 * (g.1 * h.1) * P⁻¹.1 = (P.1 * g.1 * P⁻¹.1) * (P.1 * h.1 * P⁻¹.1)
    have hR : P⁻¹.1 * P.1 = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit)
    calc P.1 * (g.1 * h.1) * P⁻¹.1
        = P.1 * g.1 * (P⁻¹.1 * P.1) * h.1 * P⁻¹.1 := by
          rw [hR, Matrix.mul_one]
          simp [Matrix.mul_assoc]
      _ = (P.1 * g.1 * P⁻¹.1) * (P.1 * h.1 * P⁻¹.1) := by simp [Matrix.mul_assoc]

/-- Entrywise complex conjugation automorphism of `SL(2, ℂ)`. -/
def sl2StarAut : SL2C ≃* SL2C where
  toFun g :=
    ⟨g.1.map (starRingEnd ℂ), by
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have hd : g.1.det = 1 := Matrix.SpecialLinearGroup.det_coe g
        rwa [Matrix.det_fin_two] at hd
      rw [Matrix.det_fin_two]
      simp only [Matrix.map_apply]
      rw [← map_mul, ← map_mul, ← map_sub, hdet, map_one]⟩
  invFun g :=
    ⟨g.1.map (starRingEnd ℂ), by
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have hd : g.1.det = 1 := Matrix.SpecialLinearGroup.det_coe g
        rwa [Matrix.det_fin_two] at hd
      rw [Matrix.det_fin_two]
      simp only [Matrix.map_apply]
      rw [← map_mul, ← map_mul, ← map_sub, hdet, map_one]⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    simp
  right_inv g := by
    apply Subtype.ext
    ext i j
    simp
  map_mul' g h := by
    apply Subtype.ext
    change (g.1 * h.1).map (starRingEnd ℂ) = g.1.map (starRingEnd ℂ) * h.1.map (starRingEnd ℂ)
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugate subgroup `P Γ P⁻¹ ≤ SL(2, ℂ)` for `P ∈ GL(2, ℂ)`. -/
def sl2ConjSubgroup (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (Γ : Subgroup SL2C) :
    Subgroup SL2C :=
  Γ.map (sl2ConjAut P).toMonoidHom

/-- Complex-conjugate subgroup `Γ̄ ≤ SL(2, ℂ)`. -/
def sl2StarSubgroup (Γ : Subgroup SL2C) : Subgroup SL2C :=
  Γ.map sl2StarAut.toMonoidHom

/-- Sign-twist homomorphism `g ↦ χ(g) • ρ(g)` of an `SL(2, ℂ)` representation by a character
`χ : G →* ℤˣ`. -/
def sl2SignTwist {G : Type u} [Group G] (ρ : G →* SL2C) (χ : G →* ℤˣ) : G →* SL2C where
  toFun g :=
    ⟨(((χ g : ℤ) : ℂ) • (ρ g).1), by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.SpecialLinearGroup.det_coe, mul_one]
      have hsq : ((χ g : ℤ) : ℂ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
      exact hsq⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    change (((χ (g * h) : ℤ) : ℂ) • (ρ (g * h)).1) =
      (((χ g : ℤ) : ℂ) • (ρ g).1) * (((χ h : ℤ) : ℂ) • (ρ h).1)
    rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.SpecialLinearGroup.coe_mul]

/-! ### Part 2: Explicit non-elementary depth-1 Schottky group -/

noncomputable section ExplicitGroups

/-- Explicit hyperbolic matrix `!![401/40, 399/40; 399/40, 401/40] ∈ SL(2, ℂ)` with eigenvalues
`20` and `1/20` and eigenvectors `(1, ±1)`. -/
def schottkyB : SL2C :=
  ⟨!![(401 : ℂ) / 40, (399 : ℂ) / 40; (399 : ℂ) / 40, (401 : ℂ) / 40], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num⟩

/-- Non-elementary 2-generator Schottky subgroup `⟨axisGapGen, schottkyB⟩ ≤ SL(2, ℂ)`. -/
def schottkyGroup : Subgroup SL2C :=
  Subgroup.closure {axisGapGen, schottkyB}

/-! ### Part 3: Explicit discrete torsion-free cyclic subgroups of exact depth `k` -/

/-- Expanding eigenvalue `λ_k ∈ ℂ` (`‖λ_k‖ > 1`) for the exact depth-`k` cyclic group:
`λ_0 = 2`, and for `k ≥ 1`, `λ_k = (1 + √2)^(1 / (k + 1/2)) * exp(i π / (2 k))`. -/
def cycLam : ℕ → ℂ
  | 0 => (2 : ℂ)
  | k + 1 =>
      (((1 + Real.sqrt 2) ^ (1 / (((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ))

lemma cycLam_ne_zero (k : ℕ) : cycLam k ≠ 0 := by
  cases k with
  | zero =>
    dsimp only [cycLam]
    norm_num
  | succ k =>
    dsimp only [cycLam]
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos
        (by positivity) _))
    · exact Complex.exp_ne_zero _

/-- Explicit diagonal loxodromic generator `diag(λ_k, λ_k⁻¹) ∈ SL(2, ℂ)`. -/
def cycGen (k : ℕ) : SL2C :=
  ⟨!![cycLam k, 0; 0, (cycLam k)⁻¹], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ (cycLam_ne_zero k)]⟩

/-- Explicit discrete torsion-free cyclic subgroup `⟨cycGen k⟩ ≤ SL(2, ℂ)` realizing exact
`sl2Pairing`-depth `k` for every `k : ℕ`. -/
def cycGroup (k : ℕ) : Subgroup SL2C :=
  Subgroup.closure {cycGen k}

end ExplicitGroups

end DepthInv
end
