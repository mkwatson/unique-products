/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Statement
public import Order.Hyperbolic3.Q7.Statement
public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.Set.Finite.Basic

/-!
# Strictness, Combinatorial Duality, and Non-Collapse of Intrinsic Certification Depth

This file states the definitions and frozen headline theorems resolving the structure of the
intrinsic certification depth invariant `DepthInv.pairingDepth` on groups.

## Main definitions

* `DepthStrict.finSuppSubgroup`: the restricted direct product (weak direct product) of copies of
  a group `G` indexed by `ι`, realized as the subgroup of finitely supported functions `ι → G`.
* `DepthStrict.shiftAut`: the index-shift automorphism action of `Multiplicative ℤ` on
  `finSuppSubgroup ℤ G`.
* `DepthStrict.wreathZ`: the restricted wreath product `G ≀ ℤ = (⨁_ℤ G) ⋊ ℤ` defined via Mathlib's
  `SemidirectProduct`.
* `DepthStrict.q7DirectSum`: the countable restricted direct sum `⨁_ℕ q7Group`.
* `DepthStrict.c6WreathZ`: the 4-generated restricted wreath product `(Depth1.c6Hom.range) ≀ ℤ`.

## Headline theorems

### Part 1: Exact combinatorial duality for `pairingDepth` and `IsPeakFree`
1. `DepthStrict.pairingDepth_le_iff_no_isDepthObstacle`: exact converse to `DepthInv` Theorem 11
   for countable groups: `HasPairingDepth G k` and `pairingDepth G ≤ k` are each equivalent to
   `NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A`.
2. `DepthStrict.uniqueProds_iff_exists_isPeakFree`: exact converse to `UPMech` Theorem 1 for
   countable groups: `UniqueProds G` is equivalent to `NoOrderTwo G` together with the existence
   of an unbounded peak-free separating pairing `IsPeakFree P`.

### Part 2: Structural laws for obstacles, direct products, and extensions
3. `DepthStrict.isDepthObstacle_prod`: superadditivity `IsDepthObstacle k A → IsDepthObstacle l B
   → IsDepthObstacle (k + l + 1) (A ×ˢ B)` for all groups, and
   `pairingDepth G + pairingDepth H ≤ pairingDepth (G × H)` for all countable groups.
4. `DepthStrict.isDepthObstacle_finFun_of_isRavel`: `UniqueProds` passes to finite direct powers
   `Fin n → G`, and any ravel `R` in `G` produces an explicit depth-`(n - 1)` obstacle in
   `Fin n → G`, forcing `(n : ℕ∞) ≤ pairingDepth (Fin n → G)`.
5. `DepthStrict.pairingDepth_extension_diffuse`: for any group homomorphism `π : E →* Q` into a
   diffuse group `Q`, depth-`k` obstacles exist in `E` if and only if they exist in `π.ker`, and
   for countable `E`, `pairingDepth E = pairingDepth π.ker` (generalizing `DepthInv` Theorem 6).
6. `DepthStrict.pairingDepth_prod_freeAbelian`: `pairingDepth (G × Multiplicative (ι →₀ ℤ)) =
   pairingDepth G` for arbitrary (possibly uncountable) `G` and `ι`.

### Part 3: Nontriviality and strict separation from `UniqueProds` / `IsPeakFree`
7. `DepthStrict.q7Group_intrinsic_depth_nontrivial`: `Depth1.q7Group` and its 3-generated
   presented image `Depth1.c6Hom.range` are torsion-free, non-diffuse, `UniqueProds` groups with
   `1 ≤ pairingDepth ≤ 2` (and `sl2PairingDepth Depth1.q7Group = 2`), refuting the `{0, ⊤}`
   collapse conjecture.
8. `DepthStrict.q7Group_powers_depth_obstacles`: for every `n : ℕ`, `Fin n → Depth1.q7Group` is
   torsion-free, countable, and `UniqueProds` with `(n : ℕ∞) ≤ pairingDepth` and an explicit
   `12 ^ (k + 1)`-element `IsDepthObstacle k` at `n = k + 1`; in particular
   `Depth1.q7Group × Depth1.q7Group` is a torsion-free `UniqueProds` group containing a
   144-element `IsDepthObstacle 1` and satisfying `2 ≤ pairingDepth`, refuting every bounded-depth
   collapse conjecture `UniqueProds G → pairingDepth G ≤ k`.
9. `DepthStrict.q7DirectSum_up_infinite_depth`: `q7DirectSum` is a countable torsion-free
   `UniqueProds` group admitting a peak-free separating pairing (`IsPeakFree`), yet containing an
   `IsDepthObstacle k` for every `k : ℕ` and satisfying `pairingDepth q7DirectSum = ⊤`.
10. `DepthStrict.c6WreathZ_fg_up_infinite_depth`: `c6WreathZ` is a 4-generated (`Group.FG`)
    torsion-free `UniqueProds` group admitting a peak-free separating pairing (`IsPeakFree`), yet
    containing an `IsDepthObstacle k` for every `k : ℕ` and satisfying `pairingDepth c6WreathZ = ⊤`
    (separating `pairingDepth < ⊤` from `IsPeakFree` and `UniqueProds` even among finitely
    generated torsion-free groups).
-/

@[expose] public section

universe u v

namespace DepthStrict

open Finset UPMech DepthInv

/-! ### Explicit group constructions -/

/-- The restricted direct product (weak direct product) of copies of `G` indexed by `ι`, defined
as the subgroup of `ι → G` consisting of functions equal to `1` outside a finite set. -/
def finSuppSubgroup (ι : Type v) (G : Type u) [Group G] : Subgroup (ι → G) where
  carrier := {f : ι → G | {i : ι | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, Set.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, mul_one])
  inv_mem' {f} hf := by
    refine hf.subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, ne_eq, inv_eq_one] at hi ⊢
    exact hi

/-- Shift automorphism of `finSuppSubgroup ℤ G` by `n ∈ Multiplicative ℤ`, sending
`f ↦ (i ↦ f (i - n.toAdd))`. -/
def shiftAut (G : Type u) [Group G] : Multiplicative ℤ →* MulAut (finSuppSubgroup ℤ G) where
  toFun n :=
    { toFun := fun f ↦
        ⟨fun i ↦ f.1 (i - n.toAdd), by
          change {i : ℤ | f.1 (i - n.toAdd) ≠ 1}.Finite
          have heq : {i : ℤ | f.1 (i - n.toAdd) ≠ 1} =
              (fun j : ℤ ↦ j + n.toAdd) '' {j : ℤ | f.1 j ≠ 1} := by
            ext i
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · intro hi
              exact ⟨i - n.toAdd, hi, sub_add_cancel i n.toAdd⟩
            · rintro ⟨j, hj, rfl⟩
              simpa [add_sub_cancel_right] using hj
          rw [heq]
          exact f.2.image _⟩
      invFun := fun f ↦
        ⟨fun i ↦ f.1 (i + n.toAdd), by
          change {i : ℤ | f.1 (i + n.toAdd) ≠ 1}.Finite
          have heq : {i : ℤ | f.1 (i + n.toAdd) ≠ 1} =
              (fun j : ℤ ↦ j - n.toAdd) '' {j : ℤ | f.1 j ≠ 1} := by
            ext i
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · intro hi
              exact ⟨i + n.toAdd, hi, add_sub_cancel_right i n.toAdd⟩
            · rintro ⟨j, hj, rfl⟩
              simpa [sub_add_cancel] using hj
          rw [heq]
          exact f.2.image _⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext i
        simp [add_sub_cancel_right]
      right_inv := fun f ↦ by
        apply Subtype.ext
        funext i
        simp [sub_add_cancel]
      map_mul' := fun f g ↦ by
        apply Subtype.ext
        funext i
        rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext i
    change f.1 (i - 0) = f.1 i
    simp
  map_mul' m n := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext i
    change f.1 (i - (m.toAdd + n.toAdd)) = f.1 ((i - m.toAdd) - n.toAdd)
    rw [sub_add_eq_sub_sub]

/-- Restricted wreath product `G ≀ ℤ = (⨁_ℤ G) ⋊ ℤ` via Mathlib's `SemidirectProduct`. -/
abbrev wreathZ (G : Type u) [Group G] : Type u :=
  SemidirectProduct (finSuppSubgroup ℤ G) (Multiplicative ℤ) (shiftAut G)

/-- The countable restricted direct sum `⨁_ℕ Depth1.q7Group`. -/
abbrev q7DirectSum : Type :=
  finSuppSubgroup ℕ Depth1.q7Group

/-- The 4-generated restricted wreath product `(Depth1.c6Hom.range) ≀ ℤ`. -/
abbrev c6WreathZ : Type :=
  wreathZ Depth1.c6Hom.range

end DepthStrict
