/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.RootSystem.Chain
public import Mathlib.LinearAlgebra.RootSystem.Finite.G2
public import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Definitions: The `G₂` dodecagon criterion, `G₂(ℤ)`, and the uniform rank-2 Chevalley criterion

This file defines the objects for:

1. **Unified symmetric step-3 zero-drift bending** (`step3_sym_bending` and
   `step3_sym_commutator_pow`), which simultaneously recovers `A₂` Heisenberg bending, `B₂`
   step-3 Borel bending, and `G₂` symmetric step-3 short-root bending (where
   `[u, v] = w^(2k) z₁^β₁ z₂^β₂` with `2β₁ = (2k)γ₁` and `2β₂ = (2k)γ₂` cancels both central drifts
   identically).
2. **The `G₂` dodecagon criterion** (`IsG2Dodecagon`, `G2DodecagonGroup`,
   `G2ChevalleyDodecagonGroup`), capturing all twelve root subgroups and the Chevalley commutator
   relations with the `1`, `2`, and `3` structure constants, proving non-diffuseness, explicit
   `O(log M)` ravels, and the `O(n^{3/4})` distortion barrier.
3. **The concrete split Chevalley group `G₂(ℤ)`** defined intrinsically as the automorphism group
   `G2 ℤ ≤ GL₈(ℤ)` of Zorn's integral split octonion algebra, together with its principal
   congruence subgroups `G2Gamma N`, proving that no finite-index subgroup of `G₂(ℤ)` is diffuse.
4. **The uniform rank-2 Chevalley criterion** (`IsChevalleyRootSystem`) on an arbitrary finite
   reduced crystallographic `RootPairing` from Mathlib: whenever a root pairing contains two roots
   `α, β` with `α + β` a root (in particular, for every irreducible root system of rank at least
   `2`), any Chevalley root-subgroup realization nontrivial on the rank-2 subsystem spanned by
   `α, β` obstructs diffuseness, forces explicit `O(log(M * d⁸))` ravels in every finite-index
   subgroup of index `d` (when the rank-2 root subgroups have infinite order), and obeys the
   distortion barrier.

All 19 headline theorems on these definitions are proved in the sibling modules under
`Order.HigherRank.Chevalley.*` (reusing `Order.HigherRank.RavelWhy`,
`Order.HigherRank.Octagon.HexGen`, and `Collision`) and re-exported in
`Order.HigherRank.Chevalley.Proved` (`namespace Collision.Chevalley.Proved`).
-/

@[expose] public section

namespace Collision.Chevalley

open Filter Finset Matrix

/-! ### Group length functions -/

/-- A nonnegative, symmetric, subadditive length function on a group `H`. This captures both word
metrics on finitely generated groups and orbital displacement `g ↦ dist (g • x₀) x₀` for any
isometric action of `H` on a metric space. -/
structure IsGroupLength {H : Type*} [Group H] (ℓ : H → ℝ) : Prop where
  map_one : ℓ 1 = 0
  nonneg : ∀ g : H, 0 ≤ ℓ g
  symm : ∀ g : H, ℓ g⁻¹ = ℓ g
  triangle : ∀ g h : H, ℓ (g * h) ≤ ℓ g + ℓ h

/-! ### The `G₂` dodecagon criterion -/

/-- The embedding `j ↦ 2 * j` from `ZMod 6` onto the even (long-root) indices of `ZMod 12`. -/
def longIdx12 (j : ZMod 6) : ZMod 12 :=
  (2 * j.val : ℕ)

/-- A `G₂` dodecagon in a group `H`: twelve elements `s : ZMod 12 → H` (even indices representing
long roots, odd indices representing short roots) with nonzero integer parameters
`lam, alpha, gamma : ZMod 6 → ℤ` and `beta1, beta2 : ZMod 6 → ℤ` satisfying:
* adjacent (`30°`), orthogonal (`90°`), and adjacent long-root (`60°`) commutation;
* short-short `60°` Heisenberg commutators `[s (2j - 1), s (2j + 1)] = s (2j) ^ gamma j`
  (structure constant `±3N` in `G₂(ℤ)`);
* long-long `120°` Heisenberg commutators `[s (2j - 2), s (2j + 2)] = s (2j) ^ lam j`
  (structure constant `±N` in `G₂(ℤ)`);
* short-short `120°` symmetric step-3 commutators
  `[s (2j - 1), s (2j + 3)] = s (2j + 1) ^ alpha j * s (2j) ^ beta1 j * s (2j + 2) ^ beta2 j`
  (structure constants `(±2N, ±3N², ∓3N²)` in `G₂(ℤ)`) with the symmetric zero-drift relations
  `2 * beta1 j = alpha j * gamma j` and `2 * beta2 j = -(alpha j * gamma (j + 1))`;
* nontriviality of at least one element. -/
structure IsG2Dodecagon {H : Type*} [Group H] (s : ZMod 12 → H)
    (lam alpha beta1 beta2 gamma : ZMod 6 → ℤ) : Prop where
  comm_adj : ∀ i : ZMod 12, Commute (s i) (s (i + 1))
  comm_long_adj : ∀ j : ZMod 6, Commute (s (longIdx12 j)) (s (longIdx12 j + 2))
  comm_orth : ∀ i : ZMod 12, Commute (s i) (s (i + 3))
  comm_short_adj : ∀ j : ZMod 6,
    s (longIdx12 j - 1) * s (longIdx12 j + 1) *
        (s (longIdx12 j - 1))⁻¹ * (s (longIdx12 j + 1))⁻¹ =
      s (longIdx12 j) ^ gamma j
  comm_long_dist2 : ∀ j : ZMod 6,
    s (longIdx12 j - 2) * s (longIdx12 j + 2) *
        (s (longIdx12 j - 2))⁻¹ * (s (longIdx12 j + 2))⁻¹ =
      s (longIdx12 j) ^ lam j
  comm_short_dist2 : ∀ j : ZMod 6,
    s (longIdx12 j - 1) * s (longIdx12 j + 3) *
        (s (longIdx12 j - 1))⁻¹ * (s (longIdx12 j + 3))⁻¹ =
      s (longIdx12 j + 1) ^ alpha j *
        s (longIdx12 j) ^ beta1 j *
        s (longIdx12 j + 2) ^ beta2 j
  zero_drift₁ : ∀ j : ZMod 6, 2 * beta1 j = alpha j * gamma j
  zero_drift₂ : ∀ j : ZMod 6, 2 * beta2 j = -(alpha j * gamma (j + 1))
  lam_ne_zero : ∀ j : ZMod 6, lam j ≠ 0
  alpha_ne_zero : ∀ j : ZMod 6, alpha j ≠ 0
  gamma_ne_zero : ∀ j : ZMod 6, gamma j ≠ 0
  nontrivial : ∃ i : ZMod 12, s i ≠ 1

/-- The defining relators of the universal `G₂` dodecagon group `G2DodecagonGroup` on twelve
generators indexed by `ZMod 12`. -/
def g2DodecagonRelators (lam alpha beta1 beta2 gamma : ZMod 6 → ℤ) : Set (FreeGroup (ZMod 12)) :=
  (Set.range fun i : ZMod 12 =>
    FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ * (FreeGroup.of (i + 1))⁻¹) ∪
  (Set.range fun j : ZMod 6 =>
    FreeGroup.of (longIdx12 j) * FreeGroup.of (longIdx12 j + 2) *
      (FreeGroup.of (longIdx12 j))⁻¹ * (FreeGroup.of (longIdx12 j + 2))⁻¹) ∪
  (Set.range fun i : ZMod 12 =>
    FreeGroup.of i * FreeGroup.of (i + 3) * (FreeGroup.of i)⁻¹ * (FreeGroup.of (i + 3))⁻¹) ∪
  (Set.range fun j : ZMod 6 =>
    FreeGroup.of (longIdx12 j - 1) * FreeGroup.of (longIdx12 j + 1) *
      (FreeGroup.of (longIdx12 j - 1))⁻¹ * (FreeGroup.of (longIdx12 j + 1))⁻¹ *
      (FreeGroup.of (longIdx12 j)) ^ (-gamma j)) ∪
  (Set.range fun j : ZMod 6 =>
    FreeGroup.of (longIdx12 j - 2) * FreeGroup.of (longIdx12 j + 2) *
      (FreeGroup.of (longIdx12 j - 2))⁻¹ * (FreeGroup.of (longIdx12 j + 2))⁻¹ *
      (FreeGroup.of (longIdx12 j)) ^ (-lam j)) ∪
  (Set.range fun j : ZMod 6 =>
    FreeGroup.of (longIdx12 j - 1) * FreeGroup.of (longIdx12 j + 3) *
      (FreeGroup.of (longIdx12 j - 1))⁻¹ * (FreeGroup.of (longIdx12 j + 3))⁻¹ *
      (FreeGroup.of (longIdx12 j + 2)) ^ (-beta2 j) *
      (FreeGroup.of (longIdx12 j)) ^ (-beta1 j) *
      (FreeGroup.of (longIdx12 j + 1)) ^ (-alpha j))

/-- The finitely presented universal `G₂` dodecagon group on twelve generators. -/
abbrev G2DodecagonGroup (lam alpha beta1 beta2 gamma : ZMod 6 → ℤ) : Type :=
  PresentedGroup (g2DodecagonRelators lam alpha beta1 beta2 gamma)

/-- The one-parameter `G₂(ℤ)` specialization of `G2DodecagonGroup` with Chevalley structure
constants `lam = N`, `alpha = -2N`, `beta1 = 3N²`, `beta2 = -3N²`, and `gamma = -3N`. -/
abbrev G2ChevalleyDodecagonGroup (N : ℤ) : Type :=
  G2DodecagonGroup (fun _ => N) (fun _ => -(2 * N)) (fun _ => 3 * N ^ 2)
    (fun _ => -(3 * N ^ 2)) (fun _ => -(3 * N))

/-! ### The split Chevalley group `G₂(ℤ)` via Zorn's integral split octonions -/

/-- Multiplication in Zorn's vector-matrix algebra (the split octonions) over a commutative ring
`R`, in coordinates `(a, u₀, u₁, u₂, v₀, v₁, v₂, d) : Fin 8 → R`:
`((a, u), (v, d)) * ((b, w), (z, e))` equals
`((ab + u·z, aw + eu - v × z), (bv + dz + u × w, de + v·w))`. -/
def zornMul {R : Type*} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R
  | ⟨0, _⟩ => x 0 * y 0 + x 1 * y 4 + x 2 * y 5 + x 3 * y 6
  | ⟨1, _⟩ => x 0 * y 1 + x 1 * y 7 - (x 5 * y 6 - x 6 * y 5)
  | ⟨2, _⟩ => x 0 * y 2 + x 2 * y 7 - (x 6 * y 4 - x 4 * y 6)
  | ⟨3, _⟩ => x 0 * y 3 + x 3 * y 7 - (x 4 * y 5 - x 5 * y 4)
  | ⟨4, _⟩ => x 4 * y 0 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2)
  | ⟨5, _⟩ => x 5 * y 0 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3)
  | ⟨6, _⟩ => x 6 * y 0 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1)
  | ⟨7, _⟩ => x 7 * y 7 + x 4 * y 1 + x 5 * y 2 + x 6 * y 3

private lemma zornMul_comp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : Fin 8 → R) :
    zornMul (f ∘ x) (f ∘ y) = f ∘ zornMul x y := by
  funext i
  fin_cases i <;> simp [zornMul, Function.comp_apply, map_add, map_sub, map_mul]

/-- The split Chevalley group `G₂(R)` defined intrinsically as the subgroup of `GL₈(R)` consisting
of `R`-linear automorphisms of Zorn's split octonion algebra over `R`. -/
def G2 (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 8) R) where
  carrier := {A | ∀ x y : Fin 8 → R,
    A.1.mulVec (zornMul x y) = zornMul (A.1.mulVec x) (A.1.mulVec y)}
  one_mem' x y := by simp
  mul_mem' {A B} hA hB x y := by
    change (A.1 * B.1).mulVec (zornMul x y) =
      zornMul ((A.1 * B.1).mulVec x) ((A.1 * B.1).mulVec y)
    rw [← Matrix.mulVec_mulVec, hB, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  inv_mem' {A} hA x y := by
    have hmul : A.1.mulVec (A⁻¹.1.mulVec (zornMul x y)) =
        A.1.mulVec (zornMul (A⁻¹.1.mulVec x) (A⁻¹.1.mulVec y)) := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hA,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
        Matrix.one_mulVec]
    have hinv := congrArg (A⁻¹.1.mulVec) hmul
    simpa [Matrix.mulVec_mulVec, Units.inv_mul] using hinv

/-- Reduction modulo `N` from `G₂(ℤ)` to `G₂(ℤ/Nℤ)`. -/
def g2ModNHom (N : ℕ) : G2 ℤ →* G2 (ZMod N) where
  toFun A :=
    ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) A.1, by
      intro x' y'
      obtain ⟨x, hx⟩ : ∃ x : Fin 8 → ℤ, (Int.castRingHom (ZMod N)) ∘ x = x' :=
        ⟨fun i => (ZMod.intCast_surjective (x' i)).choose,
          funext fun i => (ZMod.intCast_surjective (x' i)).choose_spec⟩
      obtain ⟨y, hy⟩ : ∃ y : Fin 8 → ℤ, (Int.castRingHom (ZMod N)) ∘ y = y' :=
        ⟨fun i => (ZMod.intCast_surjective (y' i)).choose,
          funext fun i => (ZMod.intCast_surjective (y' i)).choose_spec⟩
      subst hx hy
      have hmv : ∀ v : Fin 8 → ℤ,
          (A.1.1.map (Int.castRingHom (ZMod N))).mulVec ((Int.castRingHom (ZMod N)) ∘ v) =
            (Int.castRingHom (ZMod N)) ∘ (A.1.1.mulVec v) := fun v => by
        funext i
        simp [Matrix.mulVec, dotProduct, Function.comp_apply]
      change (A.1.1.map (Int.castRingHom (ZMod N))).mulVec
          (zornMul ((Int.castRingHom (ZMod N)) ∘ x) ((Int.castRingHom (ZMod N)) ∘ y)) =
        zornMul ((A.1.1.map (Int.castRingHom (ZMod N))).mulVec ((Int.castRingHom (ZMod N)) ∘ x))
          ((A.1.1.map (Int.castRingHom (ZMod N))).mulVec ((Int.castRingHom (ZMod N)) ∘ y))
      rw [zornMul_comp_map, hmv, hmv, hmv, zornMul_comp_map, A.2 x y]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)))
  map_mul' A B := by
    apply Subtype.ext
    exact map_mul (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))) A.1 B.1

/-- The principal congruence subgroup `G2Gamma N = ker(G₂(ℤ) → G₂(ℤ/Nℤ))`. -/
def G2Gamma (N : ℕ) : Subgroup (G2 ℤ) :=
  (g2ModNHom N).ker

/-! ### Uniform higher-rank Chevalley criterion on Mathlib `RootPairing` -/

/-- The set of root indices in `P` whose roots lie in the `ℤ`-span of `P.root α` and `P.root β`. -/
def rank2Span {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (α β : ι) : Set ι :=
  {r : ι | ∃ a b : ℤ, P.root r = a • P.root α + b • P.root β}

/-- A Chevalley root-subgroup system for a finite reduced crystallographic `RootPairing` `P` in a
group `H`: additive one-parameter subgroups `x : ι → ℤ → H` with integer Chevalley structure
constants `c₁₁, c₂₁, c₁₂ : ι → ι → ℤ` satisfying:
* antisymmetry `c₁₁ s r = -c₁₁ r s` whenever `α_r + α_s ∈ Φ`;
* commutation of `x r t` and `x s u` whenever `α_r ≠ ±α_s` and `α_r + α_s ∉ Φ`;
* step-2 Chevalley commutator `[x r t, x s u] = x k (c₁₁ r s * t * u)` when `α_r + α_s = α_k` is
  the sole positive combination;
* step-3 asymmetric Chevalley commutator (`B₂` short-long) with zero-drift law
  `2 * c₂₁ r s = c₁₁ r s * c₁₁ r k₁`;
* step-3 symmetric Chevalley commutator (`G₂` short-short `120°`) with both zero-drift laws
  `2 * c₂₁ r s = c₁₁ r s * c₁₁ r k₁` and `2 * c₁₂ r s = c₁₁ r s * c₁₁ s k₁`.

Note that the step-5 commutator (`3α_r + α_s ∈ Φ` in `G₂`) is not even required by the criterion,
making the hypothesis strictly weaker (hence the theorems strictly stronger) while being satisfied
by every split Chevalley group `G_Φ(ℤ)` and Steinberg group `St(Φ, ℤ)` of every type
`A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2`. -/
structure IsChevalleyRootSystem {ι R M N H : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Group H]
    (P : RootPairing ι R M N) (x : ι → ℤ → H) (c₁₁ c₂₁ c₁₂ : ι → ι → ℤ) : Prop where
  map_add : ∀ r : ι, ∀ t u : ℤ, x r (t + u) = x r t * x r u
  c₁₁_antisymm : ∀ r s : ι, P.root r + P.root s ∈ Set.range P.root → c₁₁ s r = -c₁₁ r s
  comm_of_add_notMem : ∀ r s : ι,
    P.root r ≠ P.root s → P.root r ≠ -P.root s → P.root r + P.root s ∉ Set.range P.root →
    ∀ t u : ℤ, Commute (x r t) (x s u)
  comm_step2 : ∀ r s k : ι,
    P.root r + P.root s = P.root k →
    2 • P.root r + P.root s ∉ Set.range P.root →
    P.root r + 2 • P.root s ∉ Set.range P.root →
    c₁₁ r s ≠ 0 ∧ ∀ t u : ℤ,
      x r t * x s u * (x r t)⁻¹ * (x s u)⁻¹ = x k (c₁₁ r s * t * u)
  comm_step3_left : ∀ r s k₁ k₂ : ι,
    P.root r + P.root s = P.root k₁ →
    2 • P.root r + P.root s = P.root k₂ →
    3 • P.root r + P.root s ∉ Set.range P.root →
    P.root r + 2 • P.root s ∉ Set.range P.root →
    c₁₁ r s ≠ 0 ∧ c₁₁ r k₁ ≠ 0 ∧ 2 * c₂₁ r s = c₁₁ r s * c₁₁ r k₁ ∧
      ∀ t u : ℤ, x r t * x s u * (x r t)⁻¹ * (x s u)⁻¹ =
        x k₁ (c₁₁ r s * t * u) * x k₂ (c₂₁ r s * t ^ 2 * u)
  comm_step3_sym : ∀ r s k₁ k₂ k₃ : ι,
    P.root r + P.root s = P.root k₁ →
    2 • P.root r + P.root s = P.root k₂ →
    P.root r + 2 • P.root s = P.root k₃ →
    3 • P.root r + P.root s ∉ Set.range P.root →
    P.root r + 3 • P.root s ∉ Set.range P.root →
    c₁₁ r s ≠ 0 ∧ c₁₁ r k₁ ≠ 0 ∧ c₁₁ s k₁ ≠ 0 ∧
      2 * c₂₁ r s = c₁₁ r s * c₁₁ r k₁ ∧ 2 * c₁₂ r s = c₁₁ r s * c₁₁ s k₁ ∧
      ∀ t u : ℤ, x r t * x s u * (x r t)⁻¹ * (x s u)⁻¹ =
        x k₁ (c₁₁ r s * t * u) * x k₂ (c₂₁ r s * t ^ 2 * u) * x k₃ (c₁₂ r s * t * u ^ 2)

end Collision.Chevalley
