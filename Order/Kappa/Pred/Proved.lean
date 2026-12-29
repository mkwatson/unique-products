/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.Statement
public import Order.Kappa.Pred.BianchiRing
public import Order.Kappa.Pred.CapacityLaw
public import Order.Kappa.Pred.BianchiFamilies
public import Order.Kappa.Pred.Minkowski
public import Order.Kappa.Pred.HigherRank

/-!
# Certified proofs of all 14 headline theorems (`KappaPred.Proved`)

Re-exports all fourteen frozen headline theorems from `KappaPred/Statement.lean` with
`rfl`-identical types in `namespace KappaPred.Proved`.
-/

@[expose] public section

namespace KappaPred.Proved

open Collision Matrix

/-! ### Part 1: Norm-Euclidean dichotomy for imaginary quadratic rings -/

/-- **Norm-Euclidean sub-2 trace dichotomy**: for every squarefree `d ≥ 1`, every element
`z ∈ 𝒪_d` with `‖z‖ < 2` belongs to `{-1, 0, 1}` if and only if `d ∉ {1, 2, 3, 7, 11}`. -/
theorem bianchiRing_subTwo_iff_nonEuclidean (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d) :
    (∀ z ∈ bianchiRing d, ‖z‖ < 2 → z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ)) ↔
      d ∉ ({1, 2, 3, 7, 11} : Set ℕ) :=
  BianchiRing.bianchiRing_subTwo_iff_nonEuclidean d hd hsq

/-! ### Part 2: Trace-Gram rigidity and universal exact capacity law (`κ = τ`) -/

/-- **Trace-Gram exact capacity law for `PSL₂(K)`**: over any rigid trace field `K ⊆ ℂ`, every
subgroup `G ≤ PSL₂(K)` with integral sub-2 traces satisfies `κ(G) = τ(G) ≤ 12`. -/
theorem collisionCapacity_eq_finiteSubgroupCeiling_psl2 (K : Subfield ℂ) (hK : IsRigidTraceField K)
    (G : Subgroup (PSL2 K)) (htr : HasIntegralSubTwoTracesPSL K G) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 12 :=
  TraceGram.collisionCapacity_eq_finiteSubgroupCeiling_psl2 K hK G htr

/-- **Trace-Gram exact capacity law for `SL₂(K)`**: over any rigid trace field `K ⊆ ℂ`, every
subgroup `G ≤ SL₂(K)` with integral sub-2 traces satisfies `κ(G) = τ(G) ≤ 24`. -/
theorem collisionCapacity_eq_finiteSubgroupCeiling_sl2 (K : Subfield ℂ) (hK : IsRigidTraceField K)
    (G : Subgroup (SpecialLinearGroup (Fin 2) K)) (htr : HasIntegralSubTwoTraces K G) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 24 :=
  TraceGram.collisionCapacity_eq_finiteSubgroupCeiling_sl2 K hK G htr

/-- **Exact capacity law for all subgroups of non-Euclidean Bianchi lattices `PSL₂(𝒪_d)`**: for
every squarefree `d ≥ 1` with `d ∉ {1, 2, 3, 7, 11}`, every subgroup `G ≤ PSL₂(𝒪_d)` satisfies
`κ(G) = τ(G) ≤ 12`. -/
theorem bianchi_subgroup_capacity_eq_tau (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d)
    (hne : d ∉ ({1, 2, 3, 7, 11} : Set ℕ)) (G : Subgroup (BianchiPSL2 d)) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 12 :=
  TraceGram.bianchi_subgroup_capacity_eq_tau d hd hsq hne G

/-- **Exact capacity law for all subgroups of non-Euclidean Bianchi lattices `SL₂(𝒪_d)`**: for
every squarefree `d ≥ 1` with `d ∉ {1, 2, 3, 7, 11}`, every subgroup `G ≤ SL₂(𝒪_d)` satisfies
`κ(G) = τ(G) ≤ 24`. -/
theorem bianchi_subgroup_sl2_capacity_eq_tau (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d)
    (hne : d ∉ ({1, 2, 3, 7, 11} : Set ℕ)) (G : Subgroup (BianchiSL2 d)) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 24 :=
  TraceGram.bianchi_subgroup_sl2_capacity_eq_tau d hd hsq hne G

/-- **Diffuseness equals torsion-freeness in non-Euclidean Bianchi lattices**: for every squarefree
`d ≥ 1` with `d ∉ {1, 2, 3, 7, 11}`, a subgroup `G ≤ PSL₂(𝒪_d)` is diffuse if and only if it is
torsion-free. -/
theorem bianchi_subgroup_diffuse_iff_torsionFree (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d)
    (hne : d ∉ ({1, 2, 3, 7, 11} : Set ℕ)) (G : Subgroup (BianchiPSL2 d)) :
    Collision.Diffuse G ↔ IsMulTorsionFree G :=
  TraceGram.bianchi_subgroup_diffuse_iff_torsionFree d hd hsq hne G

/-! ### Part 3: Exact capacity spectrum on three infinite families of Bianchi lattices -/

/-- **Infinite `κ = 3 / 6` Bianchi family**: for every `d : ℕ` with `d % 24 = 23`,
`κ(PSL₂(𝒪_d)) = 3` and `κ(SL₂(𝒪_d)) = 6`. -/
theorem bianchi_capacity_mod24_eq_three (d : ℕ) (hmod : d % 24 = 23) :
    Collision.collisionCapacity (BianchiPSL2 d) = 3 ∧
      Collision.collisionCapacity (BianchiSL2 d) = 6 :=
  BianchiFamilies.bianchi_capacity_mod24_eq_three d hmod

/-- **Strict separation `κ < δ` across the `d ≡ 23 (mod 24)` Bianchi family**: for every `d` with
`d % 24 = 23`, every finite-index diffuse subgroup `H ≤ PSL₂(𝒪_d)` has index at least `6`. -/
theorem bianchi_mod24_diffuse_index_gap (d : ℕ) (hmod : d % 24 = 23)
    (H : Subgroup (BianchiPSL2 d)) [H.FiniteIndex] [Collision.Diffuse H] :
    6 ≤ H.index :=
  BianchiFamilies.bianchi_mod24_diffuse_index_gap d hmod H

/-- **Infinite `κ = 6 / 12` Bianchi family**: for every `m ≥ 1` and `d = 16 m² + 16 m + 7`,
`κ(PSL₂(𝒪_d)) = 6` and `κ(SL₂(𝒪_d)) = 12`. -/
theorem bianchi_capacity_s3_family (m : ℕ) (hm : 1 ≤ m) :
    Collision.collisionCapacity (BianchiPSL2 (16 * m ^ 2 + 16 * m + 7)) = 6 ∧
      Collision.collisionCapacity (BianchiSL2 (16 * m ^ 2 + 16 * m + 7)) = 12 :=
  BianchiFamilies.bianchi_capacity_s3_family m hm

/-- **Infinite `κ = 12 / 24` Bianchi family**: for every `r : ℕ` and `d = 12 r² + 28 r + 19`,
`κ(PSL₂(𝒪_d)) = 12` and `κ(SL₂(𝒪_d)) = 24`. -/
theorem bianchi_capacity_a4_family (r : ℕ) :
    Collision.collisionCapacity (BianchiPSL2 (12 * r ^ 2 + 28 * r + 19)) = 12 ∧
      Collision.collisionCapacity (BianchiSL2 (12 * r ^ 2 + 28 * r + 19)) = 24 :=
  BianchiFamilies.bianchi_capacity_a4_family r

/-! ### Part 4: Contrast with hexagon elementary groups and higher-rank `SL_n(ℤ)` subgroups -/

/-- **Level-2 elementary hexagon group torsion ceiling**: `E₃(2) = ⟨e_{i,j}(2)⟩ ≤ SL₃(ℤ)` has
`τ(E₃(2)) = 2`, and consequently `2 ≤ κ(E₃(2))`. -/
theorem e3_two_finiteSubgroupCeiling :
    finiteSubgroupCeiling (E3 2) = 2 ∧ (2 : ℕ∞) ≤ Collision.collisionCapacity (E3 2) :=
  HigherRank.e3_two_finiteSubgroupCeiling

/-- **Sharp torsion-freeness threshold for `E₃(N)`**: for every `N ≥ 3`, the level-`N` elementary
subgroup `E₃(N) ≤ SL₃(ℤ)` is torsion-free. -/
theorem e3_torsionFree_of_three_le (N : ℕ) (hN : 3 ≤ N) :
    IsMulTorsionFree (E3 N) :=
  Minkowski.e3_torsionFree_of_three_le N hN

/-- **Exact capacity of the unimodular maximal parabolic in `SL₃(ℤ)`**:
`κ(ℤ² ⋊ SL₂(ℤ)) = 6`. -/
theorem collisionCapacity_sl3UnimodularParabolic :
    Collision.collisionCapacity SL3UnimodularParabolic = 6 :=
  HigherRank.collisionCapacity_sl3UnimodularParabolic

/-- **Exponential rank-growth of torsion-free finite-index capacity in `SL_{3k}(ℤ)`**: for every
`k : ℕ`, there exists a torsion-free finite-index subgroup `H ≤ SL_{3k}(ℤ)` with
`2 ^ k ≤ κ(H)`. -/
theorem exists_torsionFree_finiteIndex_sln_capacity_ge_two_pow (k : ℕ) :
    ∃ H : Subgroup (SpecialLinearGroup (Fin (3 * k)) ℤ),
      H.FiniteIndex ∧ IsMulTorsionFree H ∧ ((2 ^ k : ℕ) : ℕ∞) ≤ Collision.collisionCapacity H :=
  HigherRank.exists_torsionFree_finiteIndex_sln_capacity_ge_two_pow k

end KappaPred.Proved
