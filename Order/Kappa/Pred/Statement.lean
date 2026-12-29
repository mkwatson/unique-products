/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Capacity
public import Collision.Diffuse
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Statement: Trace-Gram Rigidity and the Collision Capacity Spectrum on Bianchi Lattices,
# Hexagon Elementary Groups, and Higher-Rank `SL_n(ℤ)` Subgroups

This file states fourteen headline theorems describing the collision capacity spectrum
`Collision.collisionCapacity` across three arithmetic families: Bianchi lattices
`PSL₂(𝒪_d)` and `SL₂(𝒪_d)`, the level-`N` elementary hexagon subgroups `E₃(N) ≤ SL₃(ℤ)`,
and higher-rank lattices `SL_n(ℤ)`.

All objects are defined explicitly on Mathlib's `Matrix.SpecialLinearGroup`, `Subgroup`,
`Subring`, `Subfield`, `QuotientGroup`, `Complex`, `Real.sqrt`, `Squarefree`,
`IsMulTorsionFree`, and the shared `Collision` library (`Collision.Diffuse`,
`Collision.collisionCapacity`).

## Main statements

### Part 1: Norm-Euclidean dichotomy for imaginary quadratic rings
* `KappaPred.bianchiRing_subTwo_iff_nonEuclidean`: for every squarefree `d ≥ 1`, every element
  `z ∈ 𝒪_d` with `‖z‖ < 2` lies in `{-1, 0, 1}` if and only if `d ∉ {1, 2, 3, 7, 11}`.

### Part 2: Trace-Gram rigidity and universal exact capacity law (`κ = τ`)
* `KappaPred.collisionCapacity_eq_finiteSubgroupCeiling_psl2` and
  `KappaPred.collisionCapacity_eq_finiteSubgroupCeiling_sl2`: over any subfield `K ⊆ ℂ` avoiding
  `√(-3), √5, √8, √12`, every subgroup `G ≤ PSL₂(K)` (resp. `G ≤ SL₂(K)`) whose sub-2 traces lie
  in `{-1, 0, 1}` satisfies `κ(G) = τ(G) ≤ 12` (resp. `κ(G) = τ(G) ≤ 24`), where `τ(G)` is the
  supremum of cardinalities of finite subgroups of `G`.
* `KappaPred.bianchi_subgroup_capacity_eq_tau`, `KappaPred.bianchi_subgroup_sl2_capacity_eq_tau`,
  and `KappaPred.bianchi_subgroup_diffuse_iff_torsionFree`: for every non-Euclidean squarefree
  `d ∉ {1, 2, 3, 7, 11}`, every subgroup `G` of `PSL₂(𝒪_d)` or `SL₂(𝒪_d)` satisfies `κ(G) = τ(G)`
  and is diffuse if and only if it is torsion-free.

### Part 3: Exact arithmetic capacity spectrum on three infinite families of Bianchi lattices
(Context: the finite-subgroup classification for Bianchi groups, including the non-embedding of
`C₂²` and `A₄` for `d ≡ 7 (mod 8)` and of `S₃` for `d ≡ 2 (mod 3)`, is classical; see Fine 1989
and Krämer 1985. The capacity equalities below combine that classification with Part 2.)
* `KappaPred.bianchi_capacity_mod24_eq_three` and `KappaPred.bianchi_mod24_diffuse_index_gap`:
  for every `d` with `d % 24 = 23`, `κ(PSL₂(𝒪_d)) = 3`, `κ(SL₂(𝒪_d)) = 6`, and every finite-index
  diffuse subgroup of `PSL₂(𝒪_d)` has index at least `6`.
* `KappaPred.bianchi_capacity_s3_family`: for every `m ≥ 1` and `d = 16 m² + 16 m + 7`,
  `κ(PSL₂(𝒪_d)) = 6` and `κ(SL₂(𝒪_d)) = 12`.
* `KappaPred.bianchi_capacity_a4_family`: for every `r : ℕ` and `d = 12 r² + 28 r + 19`,
  `κ(PSL₂(𝒪_d)) = 12` and `κ(SL₂(𝒪_d)) = 24`.

### Part 4: Contrast with hexagon elementary groups and higher-rank `SL_n(ℤ)` subgroups
* `KappaPred.e3_two_finiteSubgroupCeiling` and `KappaPred.e3_torsionFree_of_three_le`: the
  level-2 elementary subgroup `E₃(2) = ⟨eᵢⱼ(2)⟩ ≤ SL₃(ℤ)` (image of the universal hexagon group
  at level `2`) has `τ(E₃(2)) = 2` and `2 ≤ κ(E₃(2))`, whereas `E₃(N)` is torsion-free for all
  `N ≥ 3`.
* `KappaPred.collisionCapacity_sl3UnimodularParabolic`: the unimodular maximal parabolic
  `ℤ² ⋊ SL₂(ℤ) ≤ SL₃(ℤ)` has `κ = 6`.
* `KappaPred.exists_torsionFree_finiteIndex_sln_capacity_ge_two_pow`: for every `k : ℕ`,
  `SL_{3k}(ℤ)` contains a torsion-free finite-index subgroup `H` with `2^k ≤ κ(H)` (extending
  the `k = 1` torsion-free non-UP subgroup of `SL₃(ℤ)` certified in `SL3UP`).
-/

@[expose] public section

namespace KappaPred

open Collision Matrix

/-! ### Core definitions -/

/-- The torsion ceiling `τ(G)`: the supremum in `ℕ∞` of cardinalities of finite subgroups of `G`. -/
noncomputable def finiteSubgroupCeiling (G : Type*) [Group G] : ℕ∞ :=
  ⨆ (H : Subgroup G) (_ : Finite H), (Nat.card H : ℕ∞)

/-- The central involution `-I` in `SL₂(R)`. -/
def negOneSL2 (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) R), by rw [Matrix.det_neg, Matrix.det_one]; simp⟩

/-- The central subgroup `{I, -I} ≤ SL₂(R)`. -/
def negOneSubgroup (R : Type*) [CommRing R] : Subgroup (SpecialLinearGroup (Fin 2) R) :=
  Subgroup.zpowers (negOneSL2 R)

instance negOneSubgroup_normal (R : Type*) [CommRing R] : (negOneSubgroup R).Normal where
  conj_mem n hn g := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    have hcomm : g * negOneSL2 R = negOneSL2 R * g :=
      Subtype.ext (by
        change g.1 * (-(1 : Matrix (Fin 2) (Fin 2) R)) = (-(1 : Matrix (Fin 2) (Fin 2) R)) * g.1
        simp)
    have hpow : g * (negOneSL2 R) ^ k = (negOneSL2 R) ^ k * g :=
      (Commute.zpow_right hcomm k).eq
    rw [hpow, mul_inv_cancel_right]

/-- The projective special linear group `PSL₂(R) = SL₂(R) / {±I}`. -/
abbrev PSL2 (R : Type*) [CommRing R] : Type _ :=
  SpecialLinearGroup (Fin 2) R ⧸ negOneSubgroup R

/-- The generator `ω_d ∈ ℂ` of the imaginary quadratic order `𝒪_d`:
`(1 + √d · i) / 2` when `d ≡ 3 (mod 4)` and `√d · i` otherwise. -/
noncomputable def bianchiGen (d : ℕ) : ℂ :=
  if d % 4 = 3 then ((1 : ℂ) + (Real.sqrt (d : ℝ) : ℂ) * Complex.I) / 2
  else (Real.sqrt (d : ℝ) : ℂ) * Complex.I

/-- The imaginary quadratic order `𝒪_d = ℤ[ω_d] ⊆ ℂ`. When `d ≥ 1` is squarefree, this is the
ring of integers of `ℚ(√(-d))`. -/
noncomputable def bianchiRing (d : ℕ) : Subring ℂ :=
  Subring.closure {bianchiGen d}

/-- The Bianchi special linear group `SL₂(𝒪_d)`. -/
abbrev BianchiSL2 (d : ℕ) : Type :=
  SpecialLinearGroup (Fin 2) (bianchiRing d)

/-- The Bianchi projective special linear group `PSL₂(𝒪_d)`. -/
abbrev BianchiPSL2 (d : ℕ) : Type :=
  PSL2 (bianchiRing d)

/-- A subfield `K ⊆ ℂ` is a *rigid trace field* if it contains none of `√(-3)`, `√5`, `√8`,
or `√12`. -/
def IsRigidTraceField (K : Subfield ℂ) : Prop :=
  (∀ x ∈ K, x ^ 2 ≠ (-3 : ℂ)) ∧
  (∀ x ∈ K, x ^ 2 ≠ (5 : ℂ)) ∧
  (∀ x ∈ K, x ^ 2 ≠ (8 : ℂ)) ∧
  (∀ x ∈ K, x ^ 2 ≠ (12 : ℂ))

/-- A subgroup `G ≤ SL₂(K)` (`K : Subfield ℂ`) has *integral sub-2 traces* if every element of `G`
with complex trace norm strictly less than `2` has trace in `{-1, 0, 1}`. -/
def HasIntegralSubTwoTraces (K : Subfield ℂ) (G : Subgroup (SpecialLinearGroup (Fin 2) K)) : Prop :=
  ∀ g : G, ‖Matrix.trace (g.1.1.map (K.subtype : K →+* ℂ))‖ < 2 →
    Matrix.trace g.1.1 ∈ ({(-1 : K), 0, 1} : Set K)

/-- A subgroup `G ≤ PSL₂(K)` (`K : Subfield ℂ`) has *integral sub-2 traces* if every lift
`g ∈ SL₂(K)` of an element of `G` with complex trace norm strictly less than `2` has trace in
`{-1, 0, 1}`. -/
def HasIntegralSubTwoTracesPSL (K : Subfield ℂ) (G : Subgroup (PSL2 K)) : Prop :=
  ∀ g : SpecialLinearGroup (Fin 2) K, QuotientGroup.mk g ∈ G →
    ‖Matrix.trace (g.1.map (K.subtype : K →+* ℂ))‖ < 2 →
    Matrix.trace g.1 ∈ ({(-1 : K), 0, 1} : Set K)

/-- The elementary transvection `e_{i,j}(m) = I + m E_{i,j} ∈ SL₃(ℤ)` for `i ≠ j`. -/
def elemSL3 (i j : Fin 3) (h : i ≠ j) (m : ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨1 + Matrix.single i j m, by
    rw [Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The level-`N` elementary hexagon subgroup `E₃(N) = ⟨e_{i,j}(N) : i ≠ j⟩ ≤ SL₃(ℤ)`. -/
def E3 (N : ℕ) : Subgroup (SpecialLinearGroup (Fin 3) ℤ) :=
  Subgroup.closure { g | ∃ (i j : Fin 3) (h : i ≠ j), g = elemSL3 i j h (N : ℤ) }

/-- The unimodular maximal parabolic subgroup `ℤ² ⋊ SL₂(ℤ) ≤ SL₃(ℤ)` consisting of block lower
matrices with last column `(0, 0, 1)ᵀ`. -/
def SL3UnimodularParabolic : Subgroup (SpecialLinearGroup (Fin 3) ℤ) where
  carrier := { g | g.1 0 2 = 0 ∧ g.1 1 2 = 0 ∧ g.1 2 2 = 1 }
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · change (a.1 * b.1) _ 2 = _
      simp [Matrix.mul_apply, Fin.sum_univ_three, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  one_mem' := by simp
  inv_mem' {a} ha := by
    have hmul : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
    have h0 := congrFun (congrFun hmul 0) 2
    have h1 := congrFun (congrFun hmul 1) 2
    have h2 := congrFun (congrFun hmul 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ha.1, ha.2.1, ha.2.2,
      zero_mul, add_zero, one_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    have hdet : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 := by
      have hd := a.2
      rw [Matrix.det_fin_three] at hd
      simp only [ha.1, ha.2.1, ha.2.2] at hd
      linarith
    have hx0 : (a⁻¹).1 0 2 = 0 := by
      calc (a⁻¹).1 0 2
          = (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * (a⁻¹).1 0 2 := by rw [hdet, one_mul]
        _ = a.1 1 1 * (a.1 0 0 * (a⁻¹).1 0 2 + a.1 0 1 * (a⁻¹).1 1 2) -
            a.1 0 1 * (a.1 1 0 * (a⁻¹).1 0 2 + a.1 1 1 * (a⁻¹).1 1 2) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hx1 : (a⁻¹).1 1 2 = 0 := by
      calc (a⁻¹).1 1 2
          = (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * (a⁻¹).1 1 2 := by rw [hdet, one_mul]
        _ = a.1 0 0 * (a.1 1 0 * (a⁻¹).1 0 2 + a.1 1 1 * (a⁻¹).1 1 2) -
            a.1 1 0 * (a.1 0 0 * (a⁻¹).1 0 2 + a.1 0 1 * (a⁻¹).1 1 2) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hx2 : (a⁻¹).1 2 2 = 1 := by rw [hx0, hx1] at h2; linarith
    exact ⟨hx0, hx1, hx2⟩

end KappaPred
