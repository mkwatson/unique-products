/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Strict.Duality
public import Order.Depth.Strict.Structural
public import Order.Depth.Strict.Separation

/-!
# Certified re-exports of all 10 frozen headline theorems

Every theorem in `DepthStrict.Proved` matches the exact statement of its counterpart in
`DepthStrict/Statement.lean` (definitionally identical, proved without referencing any
placeholder theorem in `DepthStrict/Statement.lean`).
-/

@[expose] public section

universe u v

namespace DepthStrict.Proved

open Finset UPMech DepthInv

/-! #### Part 1: Exact combinatorial duality for `pairingDepth` and `IsPeakFree` -/

/-- **Theorem 1 (Exact combinatorial duality for `pairingDepth`)**. -/
theorem pairingDepth_le_iff_no_isDepthObstacle (G : Type u) [Group G] [Countable G] (k : ℕ) :
    (HasPairingDepth G k ↔ NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A) ∧
    (pairingDepth G ≤ (k : ℕ∞) ↔ NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A) :=
  DepthStrict.Duality.pairingDepth_le_iff_no_isDepthObstacle G k

/-- **Theorem 2 (Exact characterization of unbounded `IsPeakFree`)**. -/
theorem uniqueProds_iff_exists_isPeakFree (G : Type u) [Group G] [Countable G] :
    UniqueProds G ↔
      NoOrderTwo G ∧ ∃ (Z : Type u) (P : SeparatingPairing G Z), IsPeakFree P :=
  DepthStrict.Duality.uniqueProds_iff_exists_isPeakFree G

/-! #### Part 2: Structural laws for obstacles, direct products, and extensions -/

/-- **Theorem 3 (Superadditivity under direct products)**. -/
theorem isDepthObstacle_prod :
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] {k l : ℕ}
      {A : Finset G} {B : Finset H},
      IsDepthObstacle k A → IsDepthObstacle l B →
      IsDepthObstacle (k + l + 1) (A ×ˢ B)) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] [Countable G] [Countable H],
      pairingDepth G + pairingDepth H ≤ pairingDepth (G × H)) :=
  DepthStrict.Structural.isDepthObstacle_prod

/-- **Theorem 4 (Arbitrary-depth obstacles in finite direct powers)**. -/
theorem isDepthObstacle_finFun_of_isRavel {G : Type u} [Group G] :
    (UniqueProds G → ∀ n : ℕ, UniqueProds (Fin n → G)) ∧
    (∀ (n : ℕ) (_ : 1 ≤ n) (R : Finset G), Collision.IsRavel R →
      IsDepthObstacle (n - 1) (Fintype.piFinset fun _ : Fin n ↦ R) ∧
      (n : ℕ∞) ≤ pairingDepth (Fin n → G)) :=
  DepthStrict.Structural.isDepthObstacle_finFun_of_isRavel

/-- **Theorem 5 (Extension invariance under diffuse quotients)**. -/
theorem pairingDepth_extension_diffuse {E : Type u} {Q : Type v} [Group E] [Group Q]
    (π : E →* Q) [Collision.Diffuse Q] :
    (∀ k : ℕ, (∃ A : Finset E, IsDepthObstacle k A) ↔
      (∃ B : Finset π.ker, IsDepthObstacle k B)) ∧
    (Countable E → pairingDepth E = pairingDepth π.ker) :=
  DepthStrict.Structural.pairingDepth_extension_diffuse π

/-- **Theorem 6 (Arbitrary-rank free-abelian product stability)**. -/
theorem pairingDepth_prod_freeAbelian (G : Type u) [Group G] (ι : Type v) :
    pairingDepth (G × Multiplicative (ι →₀ ℤ)) = pairingDepth G :=
  DepthStrict.Structural.pairingDepth_prod_freeAbelian G ι

/-! #### Part 3: Nontriviality and strict separation from `UniqueProds` / `IsPeakFree` -/

/-- **Theorem 7 (First certified groups with `1 ≤ pairingDepth < ⊤`)**. -/
theorem q7Group_intrinsic_depth_nontrivial :
    IsMulTorsionFree Depth1.q7Group ∧
    Countable Depth1.q7Group ∧
    UniqueProds Depth1.q7Group ∧
    ¬ Collision.Diffuse Depth1.q7Group ∧
    sl2PairingDepth Depth1.q7Group = 2 ∧
    (1 : ℕ∞) ≤ pairingDepth Depth1.q7Group ∧
    pairingDepth Depth1.q7Group ≤ 2 ∧
    UniqueProds Depth1.c6Hom.range ∧
    ¬ Collision.Diffuse Depth1.c6Hom.range ∧
    (1 : ℕ∞) ≤ pairingDepth Depth1.c6Hom.range ∧
    pairingDepth Depth1.c6Hom.range ≤ 2 :=
  DepthStrict.Separation.q7Group_intrinsic_depth_nontrivial

/-- **Theorem 8 (Explicit depth-`k` obstacles in `UniqueProds` groups and non-collapse)**. -/
theorem q7Group_powers_depth_obstacles :
    (∀ n : ℕ, IsMulTorsionFree (Fin n → Depth1.q7Group) ∧
      Countable (Fin n → Depth1.q7Group) ∧
      UniqueProds (Fin n → Depth1.q7Group)) ∧
    (∀ k : ℕ, ∃ A : Finset (Fin (k + 1) → Depth1.q7Group),
      IsDepthObstacle k A ∧ A.card = 12 ^ (k + 1)) ∧
    (∀ n : ℕ, (n : ℕ∞) ≤ pairingDepth (Fin n → Depth1.q7Group)) ∧
    (∃ A : Finset (Depth1.q7Group × Depth1.q7Group),
      IsDepthObstacle 1 A ∧ A.card = 144) ∧
    UniqueProds (Depth1.q7Group × Depth1.q7Group) ∧
    (2 : ℕ∞) ≤ pairingDepth (Depth1.q7Group × Depth1.q7Group) :=
  DepthStrict.Separation.q7Group_powers_depth_obstacles

/-- **Theorem 9 (Countable `UniqueProds` group with `IsPeakFree` yet `pairingDepth = ⊤`)**. -/
theorem q7DirectSum_up_infinite_depth :
    IsMulTorsionFree q7DirectSum ∧
    Countable q7DirectSum ∧
    UniqueProds q7DirectSum ∧
    (∃ (Z : Type) (P : SeparatingPairing q7DirectSum Z), IsPeakFree P) ∧
    (∀ k : ℕ, ∃ A : Finset q7DirectSum, IsDepthObstacle k A) ∧
    pairingDepth q7DirectSum = ⊤ :=
  DepthStrict.Separation.q7DirectSum_up_infinite_depth

/-- **Theorem 10 (4-generated torsion-free `UniqueProds` group with `IsPeakFree` yet
`pairingDepth = ⊤`)**. -/
theorem c6WreathZ_fg_up_infinite_depth :
    Group.FG c6WreathZ ∧
    (∃ S : Finset c6WreathZ, S.card ≤ 4 ∧ Subgroup.closure (S : Set c6WreathZ) = ⊤) ∧
    IsMulTorsionFree c6WreathZ ∧
    Countable c6WreathZ ∧
    UniqueProds c6WreathZ ∧
    (∃ (Z : Type) (P : SeparatingPairing c6WreathZ Z), IsPeakFree P) ∧
    (∀ k : ℕ, ∃ A : Finset c6WreathZ, IsDepthObstacle k A) ∧
    pairingDepth c6WreathZ = ⊤ :=
  DepthStrict.Separation.c6WreathZ_fg_up_infinite_depth

end DepthStrict.Proved
