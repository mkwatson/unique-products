/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
import Collision.Units
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Ring

/-!
# Promislow's Group and Automatic Twisted Unitarity of `ab`-Symmetric Units

This module proves the first two Promislow headline theorems frozen in `Statement.lean`:

* `Units0.Proved.promislow_torsionFree`: `PromislowGroup` is torsion-free.
* `Units0.Proved.abSymmetric_unit_gardamDual_mul`: over every commutative integral domain `K`,
  every `ab`-symmetric unit `α` in `K[P]` (with arbitrary inverse in `K[P]`) automatically
  satisfies `gardamDual α * α = single (genY ^ j) c` for some `c : Kˣ` and `j : ℤ`.

The key mechanism is the exact ring anti-involution `thetaStar` on `K[P]` satisfying
`gardamDual α = single genY⁻¹ 1 * thetaStar α` on `ab`-symmetric elements, paired with the
left-orderable index-2 subgroup `H = {g ∈ P | g.ca = g.cb} ≅ ℤ² ⋊_{-I} ℤ`.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra Units0

/-! ### 1. Torsion-freeness of `PromislowGroup` -/

/-- Power of a pure translation in `PromislowGroup`. -/
lemma promislow_trans_pow (x y z : ℤ) (n : ℕ) :
    (⟨x, y, z, false, false⟩ : PromislowGroup) ^ n = ⟨n * x, n * y, n * z, false, false⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (⟨0, 0, 0, false, false⟩ : PromislowGroup) = _
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    change PromislowGroup.mul _ _ = _
    simp only [PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle, Bool.xor_false]
    refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> push_cast <;> ring

/-- **Promislow's group is torsion-free.** -/
theorem promislow_torsionFree : IsMulTorsionFree PromislowGroup := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hne hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  rcases g with ⟨x, y, z, ca, cb⟩
  apply hne
  have hpow2 : ((⟨x, y, z, ca, cb⟩ : PromislowGroup) ^ 2) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have hsq : (⟨x, y, z, ca, cb⟩ : PromislowGroup) ^ 2 =
      match ca, cb with
      | false, false => ⟨2 * x, 2 * y, 2 * z, false, false⟩
      | true, false => ⟨2 * x + 1, 0, 0, false, false⟩
      | false, true => ⟨0, 2 * y + 1, 0, false, false⟩
      | true, true => ⟨0, 0, 2 * z + 1, false, false⟩ := by
    rw [sq]
    change PromislowGroup.mul _ _ = _
    cases ca <;> cases cb <;>
      simp only [PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle] <;>
      (refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega)
  cases ca <;> cases cb
  · rw [promislow_trans_pow] at hpow
    have hx : (n : ℤ) * x = 0 := congrArg PromislowGroup.x hpow
    have hy : (n : ℤ) * y = 0 := congrArg PromislowGroup.y hpow
    have hz : (n : ℤ) * z = 0 := congrArg PromislowGroup.z hpow
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl
    · exact (mul_eq_zero.mp hx).resolve_left hnZ
    · exact (mul_eq_zero.mp hy).resolve_left hnZ
    · exact (mul_eq_zero.mp hz).resolve_left hnZ
  · rw [hsq, promislow_trans_pow] at hpow2
    have hy : (n : ℤ) * (2 * y + 1) = 0 := congrArg PromislowGroup.y hpow2
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    have : 2 * y + 1 = 0 := (mul_eq_zero.mp hy).resolve_left hnZ
    omega
  · rw [hsq, promislow_trans_pow] at hpow2
    have hx : (n : ℤ) * (2 * x + 1) = 0 := congrArg PromislowGroup.x hpow2
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    have : 2 * x + 1 = 0 := (mul_eq_zero.mp hx).resolve_left hnZ
    omega
  · rw [hsq, promislow_trans_pow] at hpow2
    have hz : (n : ℤ) * (2 * z + 1) = 0 := congrArg PromislowGroup.z hpow2
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    have : 2 * z + 1 = 0 := (mul_eq_zero.mp hz).resolve_left hnZ
    omega

/-! ### 2. Exact anti-involution `thetaStar` and index-2 subgroup `Index2Sub` -/

/-- Group anti-involution underlying `θ*(a) = -a⁻¹, θ*(b) = -b`. -/
def thetaMap : PromislowGroup → PromislowGroup
  | ⟨i, j, k, false, false⟩ => ⟨-i, j, -k, false, false⟩
  | ⟨i, j, k, true, false⟩ => ⟨-i - 1, -j, k, true, false⟩
  | ⟨i, j, k, false, true⟩ => ⟨i, j, k, false, true⟩
  | ⟨i, j, k, true, true⟩ => ⟨i, 1 - j, -1 - k, true, true⟩

/-- Sign character for `θ*`: `+1` on `ca = cb`, `-1` on `ca ≠ cb`. -/
def thetaSign (g : PromislowGroup) : ℤ :=
  if g.ca = g.cb then 1 else -1

/-- The `ab`-symmetry involution on `PromislowGroup`. -/
def abSymMap : PromislowGroup → PromislowGroup
  | ⟨i, j, k, false, false⟩ => ⟨1 - i, 1 - j, k, false, false⟩
  | ⟨i, j, k, true, false⟩ => ⟨-i, -1 - j, k, true, false⟩
  | ⟨i, j, k, false, true⟩ => ⟨1 - i, -j, k, false, true⟩
  | ⟨i, j, k, true, true⟩ => ⟨-i, -j, k, true, true⟩

/-- Inverse permutation of `PromislowGroup.gardamDualMap`. -/
def gardamDualMapInv : PromislowGroup → PromislowGroup
  | ⟨i, j, k, false, false⟩ => ⟨i + 1, -j, -k, false, false⟩
  | ⟨i, j, k, true, false⟩ => ⟨i + 1, j, k, true, false⟩
  | ⟨i, j, k, false, true⟩ => ⟨i, j + 1, k, false, true⟩
  | ⟨i, j, k, true, true⟩ => ⟨i, -j, -k - 1, true, true⟩

private lemma gardamDualMap_leftInv (g : PromislowGroup) :
    gardamDualMapInv (PromislowGroup.gardamDualMap g) = g := by
  rcases g with ⟨i, j, k, a, b⟩
  cases a <;> cases b <;> simp only [PromislowGroup.gardamDualMap, gardamDualMapInv] <;>
    (refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega)

private lemma gardamDualMap_rightInv (g : PromislowGroup) :
    PromislowGroup.gardamDualMap (gardamDualMapInv g) = g := by
  rcases g with ⟨i, j, k, a, b⟩
  cases a <;> cases b <;> simp only [PromislowGroup.gardamDualMap, gardamDualMapInv] <;>
    (refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega)

private lemma thetaMap_invol (g : PromislowGroup) : thetaMap (thetaMap g) = g := by
  rcases g with ⟨i, j, k, a, b⟩
  cases a <;> cases b <;> simp only [thetaMap] <;>
    (refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega)

private lemma thetaMap_mul (p q : PromislowGroup) :
    thetaMap (p * q) = thetaMap q * thetaMap p := by
  rcases p with ⟨x₁, y₁, z₁, a₁, b₁⟩
  rcases q with ⟨x₂, y₂, z₂, a₂, b₂⟩
  change thetaMap (PromislowGroup.mul _ _) = PromislowGroup.mul _ _
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp only [PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle, thetaMap,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] <;>
    (refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega)

private lemma thetaSign_mul (p q : PromislowGroup) :
    thetaSign (p * q) = thetaSign q * thetaSign p := by
  rcases p with ⟨_, _, _, a₁, b₁⟩
  rcases q with ⟨_, _, _, a₂, b₂⟩
  change thetaSign (PromislowGroup.mul _ _) = _
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [thetaSign, PromislowGroup.mul]

private lemma thetaSign_thetaMap (g : PromislowGroup) :
    thetaSign (thetaMap g) = thetaSign g := by
  rcases g with ⟨_, _, _, a, b⟩
  cases a <;> cases b <;> simp [thetaSign, thetaMap]

private lemma abSymMap_invol (g : PromislowGroup) : abSymMap (abSymMap g) = g := by
  rcases g with ⟨i, j, k, a, b⟩
  cases a <;> cases b <;> simp only [abSymMap] <;>
    (refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega)

/-- Characterization of `IsAbSymmetric` via `abSymMap`. -/
lemma isAbSymmetric_iff {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup) :
    PromislowGroup.IsAbSymmetric α ↔ ∀ g : PromislowGroup, α.coeff (abSymMap g) = α.coeff g := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ ⟨i, j, k, a, b⟩
    cases a <;> cases b
    · exact h1 i j k
    · exact h3 i j k
    · exact h2 i j k
    · exact h4 i j k
  · intro h
    exact ⟨fun i j k => h ⟨i, j, k, false, false⟩,
      fun i j k => h ⟨i, j, k, true, false⟩,
      fun i j k => h ⟨i, j, k, false, true⟩,
      fun i j k => h ⟨i, j, k, true, true⟩⟩

/-- Exact ring anti-involution `θ* : K[P] → K[P]`. -/
noncomputable def thetaStar {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup) :
    MonoidAlgebra K PromislowGroup :=
  α.coeff.sum fun g r => MonoidAlgebra.single (thetaMap g) ((thetaSign g : K) * r)

private lemma coeff_thetaStar {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup)
    (g : PromislowGroup) :
    (thetaStar α).coeff g = (thetaSign g : K) * α.coeff (thetaMap g) := by
  classical
  dsimp only [thetaStar, Finsupp.sum]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : thetaMap g ∈ α.coeff.support
  · rw [Finset.sum_eq_single (thetaMap g)]
    · rw [thetaMap_invol, ite_eq_left rfl, thetaSign_thetaMap]
    · intro b _ hne
      have hne' : thetaMap b ≠ g := fun heq => hne (by rw [← heq, thetaMap_invol])
      rw [ite_eq_right hne']
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : α.coeff (thetaMap g) = 0 := by simpa [Finsupp.mem_support_iff] using hm
      rw [h0, mul_zero]
    · intro b hb
      have hne : thetaMap b ≠ g := fun heq => hm (heq ▸ by rwa [thetaMap_invol])
      rw [ite_eq_right hne]

/-- Coefficient formula for `PromislowGroup.gardamDual`. -/
lemma coeff_gardamDual {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup)
    (g : PromislowGroup) :
    (PromislowGroup.gardamDual α).coeff g =
      (PromislowGroup.gardamDualSign (gardamDualMapInv g) : K) *
        α.coeff (gardamDualMapInv g) := by
  classical
  dsimp only [PromislowGroup.gardamDual, Finsupp.sum]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : gardamDualMapInv g ∈ α.coeff.support
  · rw [Finset.sum_eq_single (gardamDualMapInv g)]
    · rw [gardamDualMap_rightInv, ite_eq_left rfl]
    · intro b _ hne
      have hne' : PromislowGroup.gardamDualMap b ≠ g := fun heq =>
        hne (by rw [← heq, gardamDualMap_leftInv])
      rw [ite_eq_right hne']
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : α.coeff (gardamDualMapInv g) = 0 := by simpa [Finsupp.mem_support_iff] using hm
      rw [h0, mul_zero]
    · intro b hb
      have hne : PromislowGroup.gardamDualMap b ≠ g := fun heq =>
        hm (heq ▸ by rwa [gardamDualMap_leftInv])
      rw [ite_eq_right hne]

private lemma thetaStar_one {K : Type*} [CommRing K] :
    thetaStar (1 : MonoidAlgebra K PromislowGroup) = 1 := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_thetaStar, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hg : (1 : PromislowGroup) = g
  · subst hg
    have h1 : thetaMap (1 : PromislowGroup) = 1 := rfl
    have h2 : thetaSign (1 : PromislowGroup) = 1 := rfl
    rw [h1, h2]; simp
  · have hne : (1 : PromislowGroup) ≠ thetaMap g := fun h => by
      apply hg
      have := congrArg thetaMap h
      rw [thetaMap_invol] at this
      exact this
    rw [ite_eq_right hne, ite_eq_right hg, mul_zero]

private lemma thetaStar_invol {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup) :
    thetaStar (thetaStar α) = α := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_thetaStar, coeff_thetaStar, thetaMap_invol, thetaSign_thetaMap, ← mul_assoc]
  have hsq : (thetaSign g : K) * (thetaSign g : K) = 1 := by
    dsimp only [thetaSign]; split_ifs <;> simp
  rw [hsq, one_mul]

private lemma thetaStar_mul {K : Type*} [CommRing K] (α β : MonoidAlgebra K PromislowGroup) :
    thetaStar (α * β) = thetaStar β * thetaStar α := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  have hmul_sum : ∀ (u v : MonoidAlgebra K PromislowGroup) (x : PromislowGroup),
      (u * v).coeff x =
        ∑ a ∈ u.coeff.support, ∑ b ∈ v.coeff.support,
          if a * b = x then u.coeff a * v.coeff b else 0 := by
    intro u v x
    rw [MonoidAlgebra.mul_def]
    simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [coeff_thetaStar, hmul_sum, hmul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (thetaMap p.2, thetaMap p.1))
    (fun p => (thetaMap p.2, thetaMap p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finsupp.mem_support_iff] at hp ⊢
    refine ⟨?_, ?_⟩ <;> rw [coeff_thetaStar, thetaMap_invol, thetaSign_thetaMap]
    · intro h0
      have hsq : (thetaSign p.2 : K) * ((thetaSign p.2 : K) * β.coeff p.2) = 0 := by
        rw [h0, mul_zero]
      have h1 : (thetaSign p.2 : K) * (thetaSign p.2 : K) = 1 := by
        dsimp only [thetaSign]; split_ifs <;> simp
      rw [← mul_assoc, h1, one_mul] at hsq; exact hp.2 hsq
    · intro h0
      have hsq : (thetaSign p.1 : K) * ((thetaSign p.1 : K) * α.coeff p.1) = 0 := by
        rw [h0, mul_zero]
      have h1 : (thetaSign p.1 : K) * (thetaSign p.1 : K) = 1 := by
        dsimp only [thetaSign]; split_ifs <;> simp
      rw [← mul_assoc, h1, one_mul] at hsq; exact hp.1 hsq
  · intro p hp
    simp only [Finset.mem_product, Finsupp.mem_support_iff] at hp ⊢
    rw [coeff_thetaStar, coeff_thetaStar] at hp
    exact ⟨fun h0 => hp.2 (by rw [h0, mul_zero]), fun h0 => hp.1 (by rw [h0, mul_zero])⟩
  · intro p _; exact Prod.ext (thetaMap_invol p.1) (thetaMap_invol p.2)
  · intro p _; exact Prod.ext (thetaMap_invol p.1) (thetaMap_invol p.2)
  · intro p _
    rw [coeff_thetaStar, coeff_thetaStar, thetaMap_invol, thetaMap_invol,
      thetaSign_thetaMap, thetaSign_thetaMap]
    by_cases h : p.1 * p.2 = thetaMap g
    · have h' : thetaMap p.2 * thetaMap p.1 = g := by rw [← thetaMap_mul, h, thetaMap_invol]
      simp only [h, h', ↓reduceIte]
      have hsg : (thetaSign g : K) = (thetaSign p.2 : K) * (thetaSign p.1 : K) := by
        have : g = thetaMap (p.1 * p.2) := by rw [h, thetaMap_invol]
        rw [this, thetaSign_thetaMap, thetaSign_mul, Int.cast_mul]
      rw [hsg]; ring
    · have h' : thetaMap p.2 * thetaMap p.1 ≠ g := fun heq =>
        h (by rw [← heq, ← thetaMap_mul, thetaMap_invol])
      simp only [h, h', ↓reduceIte, mul_zero]

private lemma gardamDual_eq_of_isAbSymmetric {K : Type*} [CommRing K]
    (α : MonoidAlgebra K PromislowGroup) (hsym : PromislowGroup.IsAbSymmetric α) :
    PromislowGroup.gardamDual α =
      MonoidAlgebra.single PromislowGroup.genY⁻¹ 1 * thetaStar α := by
  have hsym' := (isAbSymmetric_iff α).mp hsym
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_gardamDual, MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul, coeff_thetaStar]
  rcases g with ⟨i, j, k, a, b⟩
  cases a <;> cases b
  · have h1 : PromislowGroup.genY * ⟨i, j, k, false, false⟩ = ⟨i, j + 1, k, false, false⟩ := by
      change PromislowGroup.mul _ _ = _
      simp [PromislowGroup.genY, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle]
      omega
    rw [h1]
    have h2 : thetaMap ⟨i, j + 1, k, false, false⟩ =
        abSymMap (gardamDualMapInv ⟨i, j, k, false, false⟩) := by
      simp only [thetaMap, abSymMap, gardamDualMapInv]
      refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega
    rw [h2, hsym']
    simp [PromislowGroup.gardamDualSign, gardamDualMapInv, thetaSign]
  · have h1 : PromislowGroup.genY * ⟨i, j, k, false, true⟩ = ⟨i, j + 1, k, false, true⟩ := by
      change PromislowGroup.mul _ _ = _
      simp [PromislowGroup.genY, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle]
      omega
    rw [h1]
    simp [PromislowGroup.gardamDualSign, gardamDualMapInv, thetaMap, thetaSign]
  · have h1 : PromislowGroup.genY * ⟨i, j, k, true, false⟩ = ⟨i, j + 1, k, true, false⟩ := by
      change PromislowGroup.mul _ _ = _
      simp [PromislowGroup.genY, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle]
      omega
    rw [h1]
    have h2 : thetaMap ⟨i, j + 1, k, true, false⟩ =
        abSymMap (gardamDualMapInv ⟨i, j, k, true, false⟩) := by
      simp only [thetaMap, abSymMap, gardamDualMapInv]
      refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega
    rw [h2, hsym']
    simp [PromislowGroup.gardamDualSign, gardamDualMapInv, thetaSign]
  · have h1 : PromislowGroup.genY * ⟨i, j, k, true, true⟩ = ⟨i, j + 1, k, true, true⟩ := by
      change PromislowGroup.mul _ _ = _
      simp [PromislowGroup.genY, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle]
      omega
    rw [h1]
    have h2 : thetaMap ⟨i, j + 1, k, true, true⟩ =
        gardamDualMapInv ⟨i, j, k, true, true⟩ := by
      simp only [thetaMap, gardamDualMapInv]
      refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega
    rw [h2]
    simp [PromislowGroup.gardamDualSign, gardamDualMapInv, thetaSign]

/-- For `ab`-symmetric `α`, the product `thetaStar α * α` vanishes outside the index-2 subgroup
`{g | g.ca = g.cb}` over every commutative ring `K` (including characteristic `2`). -/
private lemma coeff_thetaStar_mul_eq_zero_of_ne {K : Type*} [CommRing K]
    (α : MonoidAlgebra K PromislowGroup) (hsym : PromislowGroup.IsAbSymmetric α)
    (g : PromislowGroup) (hg : g.ca ≠ g.cb) :
    (thetaStar α * α).coeff g = 0 := by
  classical
  have hsym' := (isAbSymmetric_iff α).mp hsym
  let S : Finset (PromislowGroup × PromislowGroup) :=
    (α.coeff.support ×ˢ α.coeff.support).filter fun p => thetaMap p.1 * p.2 = g
  have hsum_eq :
      (thetaStar α * α).coeff g =
        ∑ p ∈ S, (thetaSign p.1 : K) * α.coeff p.1 * α.coeff p.2 := by
    rw [MonoidAlgebra.mul_def]
    simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun x => (thetaMap x.1, x.2)) (fun p => (thetaMap p.1, p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff]
      rw [coeff_thetaStar] at hx
      refine ⟨⟨fun h0 => hx.1.1 (by rw [h0, mul_zero]), hx.1.2⟩, ?_⟩
      rw [thetaMap_invol]; exact hx.2
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff]
      refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
      rw [coeff_thetaStar, thetaMap_invol, thetaSign_thetaMap]
      intro h0
      have hsq : (thetaSign p.1 : K) * ((thetaSign p.1 : K) * α.coeff p.1) = 0 := by
        rw [h0, mul_zero]
      have h1' : (thetaSign p.1 : K) * (thetaSign p.1 : K) = 1 := by
        dsimp only [thetaSign]; split_ifs <;> simp
      rw [← mul_assoc, h1', one_mul] at hsq
      exact hp.1.1 hsq
    · intro x _; exact Prod.ext (thetaMap_invol x.1) rfl
    · intro p _; exact Prod.ext (thetaMap_invol p.1) rfl
    · intro x _
      rw [coeff_thetaStar, thetaSign_thetaMap]
  rw [hsum_eq]
  -- Split `S` into `S_pos` (`p.1.ca = p.1.cb`) and `S_neg` (`p.1.ca ≠ p.1.cb`),
  -- avoiding division by 2.
  let S_pos := S.filter fun p => p.1.ca = p.1.cb
  let S_neg := S.filter fun p => p.1.ca ≠ p.1.cb
  have hsplit :
      ∑ p ∈ S, (thetaSign p.1 : K) * α.coeff p.1 * α.coeff p.2 =
      (∑ p ∈ S_pos, (thetaSign p.1 : K) * α.coeff p.1 * α.coeff p.2) +
      (∑ p ∈ S_neg, (thetaSign p.1 : K) * α.coeff p.1 * α.coeff p.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1.ca = p.1.cb)]
  rw [hsplit]
  -- Define the pairing involution `φ` depending on whether `g` is in the `b`-coset or `a`-coset.
  let φ : PromislowGroup × PromislowGroup → PromislowGroup × PromislowGroup :=
    if g.ca = false then fun p => (p.2, p.1)
    else fun p => (abSymMap p.2, abSymMap p.1)
  have hφ_invol : ∀ p, φ (φ p) = p := by
    rintro ⟨p₁, p₂⟩
    dsimp only [φ]
    split_ifs
    · rfl
    · exact Prod.ext (abSymMap_invol p₁) (abSymMap_invol p₂)
  have hφ_prod : ∀ p, thetaMap p.1 * p.2 = g → thetaMap (φ p).1 * (φ p).2 = g := by
    rintro ⟨⟨x₁, y₁, z₁, a₁, b₁⟩, ⟨x₂, y₂, z₂, a₂, b₂⟩⟩ hp
    rcases g with ⟨gx, gy, gz, ga, gb⟩
    dsimp only [φ]
    change PromislowGroup.mul (thetaMap _) _ = _ at hp
    cases ga <;> cases gb
    · exact (hg rfl).elim
    · simp only [↓reduceIte]
      change PromislowGroup.mul (thetaMap _) _ = _
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [thetaMap, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle] at hp ⊢
      all_goals
        try (cases congrArg PromislowGroup.ca hp)
        try (cases congrArg PromislowGroup.cb hp)
      all_goals
        have hx := congrArg PromislowGroup.x hp
        have hy := congrArg PromislowGroup.y hp
        have hz := congrArg PromislowGroup.z hp
        dsimp only at hx hy hz
        refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega
    · simp only [Bool.true_eq_false, ↓reduceIte]
      change PromislowGroup.mul (thetaMap _) _ = _
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [thetaMap, abSymMap, PromislowGroup.mul, PromislowGroup.act,
          PromislowGroup.cocycle] at hp ⊢
      all_goals
        try (cases congrArg PromislowGroup.ca hp)
        try (cases congrArg PromislowGroup.cb hp)
      all_goals
        have hx := congrArg PromislowGroup.x hp
        have hy := congrArg PromislowGroup.y hp
        have hz := congrArg PromislowGroup.z hp
        dsimp only at hx hy hz
        refine PromislowGroup.ext ?_ ?_ ?_ rfl rfl <;> dsimp only <;> omega
    · exact (hg rfl).elim
  have hφ_flip : ∀ p, thetaMap p.1 * p.2 = g →
      (p.1.ca = p.1.cb ↔ (φ p).1.ca ≠ (φ p).1.cb) := by
    rintro ⟨⟨_, _, _, a₁, b₁⟩, ⟨_, _, _, a₂, b₂⟩⟩ hp
    rcases g with ⟨_, _, _, ga, gb⟩
    dsimp only [φ]
    change PromislowGroup.mul (thetaMap _) _ = _ at hp
    cases ga <;> cases gb
    · exact (hg rfl).elim
    · cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp [thetaMap, PromislowGroup.mul] at hp ⊢
    · cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp [thetaMap, abSymMap, PromislowGroup.mul] at hp ⊢
    · exact (hg rfl).elim
  have hφ_coeff : ∀ p, α.coeff (φ p).1 * α.coeff (φ p).2 = α.coeff p.1 * α.coeff p.2 := by
    rintro ⟨p₁, p₂⟩
    dsimp only [φ]
    split_ifs
    · exact mul_comm _ _
    · rw [hsym' p₂, hsym' p₁, mul_comm]
  have hφ_mem_S : ∀ p ∈ S, φ p ∈ S := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hp ⊢
    refine ⟨?_, hφ_prod p hp.2⟩
    dsimp only [φ]
    split_ifs
    · exact ⟨hp.1.2, hp.1.1⟩
    · rw [hsym' p.2, hsym' p.1]; exact ⟨hp.1.2, hp.1.1⟩
  have hneg_eq :
      ∑ p ∈ S_neg, (thetaSign p.1 : K) * α.coeff p.1 * α.coeff p.2 =
      - ∑ p ∈ S_pos, (thetaSign p.1 : K) * α.coeff p.1 * α.coeff p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' φ φ ?_ ?_ (fun p _ => hφ_invol p) (fun p _ => hφ_invol p) ?_
    · intro p hp
      simp only [S_neg, S_pos, Finset.mem_filter] at hp ⊢
      refine ⟨hφ_mem_S p hp.1, ?_⟩
      have hfl := hφ_flip p (Finset.mem_filter.mp hp.1).2
      have hfl2 := hφ_flip (φ p) (hφ_prod p (Finset.mem_filter.mp hp.1).2)
      rw [hφ_invol] at hfl2
      exact hfl2.mpr hp.2
    · intro p hp
      simp only [S_pos, S_neg, Finset.mem_filter] at hp ⊢
      exact ⟨hφ_mem_S p hp.1, (hφ_flip p (Finset.mem_filter.mp hp.1).2).mp hp.2⟩
    · intro p hp
      have hpos : (φ p).1.ca = (φ p).1.cb := by
        have h1 := (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        have hfl2 := hφ_flip (φ p) (hφ_prod p (Finset.mem_filter.mp h1).2)
        rw [hφ_invol] at hfl2
        exact hfl2.mpr h2
      have hneg : p.1.ca ≠ p.1.cb := (Finset.mem_filter.mp hp).2
      have hs1 : (thetaSign p.1 : K) = -1 := by simp [thetaSign, hneg]
      have hs2 : (thetaSign (φ p).1 : K) = 1 := by simp [thetaSign, hpos]
      rw [hs1, hs2, mul_assoc, mul_assoc, hφ_coeff p]
      ring
  rw [hneg_eq, add_neg_cancel]

/-- The index-2 subgroup `H = {g ∈ PromislowGroup | g.ca = g.cb} ≅ ℤ² ⋊_{-I} ℤ`. -/
def Index2Sub : Subgroup PromislowGroup where
  carrier := { g | g.ca = g.cb }
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨_, _, _, a₁, b₁⟩ ⟨_, _, _, a₂, b₂⟩ h₁ h₂
    change a₁ = b₁ at h₁
    change a₂ = b₂ at h₂
    change xor a₁ a₂ = xor b₁ b₂
    rw [h₁, h₂]
  inv_mem' := by
    rintro ⟨_, _, _, a, b⟩ h
    exact h

/-- Projection `π : Index2Sub → ℤ` given by `2 * z + (if ca then 1 else 0)`. -/
private def index2Proj (h : Index2Sub) : ℤ :=
  2 * h.1.z + if h.1.ca then 1 else 0

private lemma index2Proj_mul (h₁ h₂ : Index2Sub) :
    index2Proj (h₁ * h₂) = index2Proj h₁ + index2Proj h₂ := by
  rcases h₁ with ⟨⟨x₁, y₁, z₁, a₁, b₁⟩, hab₁⟩
  rcases h₂ with ⟨⟨x₂, y₂, z₂, a₂, b₂⟩, hab₂⟩
  change a₁ = b₁ at hab₁
  change a₂ = b₂ at hab₂
  subst hab₁; subst hab₂
  change index2Proj ⟨PromislowGroup.mul _ _, _⟩ = _
  cases a₁ <;> cases a₂ <;>
    simp [index2Proj, PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle] <;> omega

/-- Strict left-invariant total order on `Index2Sub`: lexicographic on
`(π(h₁⁻¹ * h₂), (h₁⁻¹ * h₂).x, (h₁⁻¹ * h₂).y)`. -/
private def index2Pos (h : Index2Sub) : Prop :=
  0 < index2Proj h ∨
    (index2Proj h = 0 ∧ (0 < h.1.x ∨ (h.1.x = 0 ∧ 0 < h.1.y)))

private lemma index2Pos_mul {h₁ h₂ : Index2Sub} (hp₁ : index2Pos h₁) (hp₂ : index2Pos h₂) :
    index2Pos (h₁ * h₂) := by
  have hproj := index2Proj_mul h₁ h₂
  rcases hp₁ with h1 | ⟨h1, h1xy⟩ <;> rcases hp₂ with h2 | ⟨h2, h2xy⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · right
    refine ⟨by omega, ?_⟩
    rcases h₁ with ⟨⟨x₁, y₁, z₁, a₁, b₁⟩, hab₁⟩
    rcases h₂ with ⟨⟨x₂, y₂, z₂, a₂, b₂⟩, hab₂⟩
    change a₁ = b₁ at hab₁; change a₂ = b₂ at hab₂
    subst hab₁; subst hab₂
    have ha1 : a₁ = false := by
      cases a₁ with
      | false => rfl
      | true => simp [index2Proj] at h1; omega
    have ha2 : a₂ = false := by
      cases a₂ with
      | false => rfl
      | true => simp [index2Proj] at h2; omega
    subst ha1; subst ha2
    change 0 < (PromislowGroup.mul _ _).x ∨
      ((PromislowGroup.mul _ _).x = 0 ∧ 0 < (PromislowGroup.mul _ _).y)
    simp only [PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle, add_zero]
    dsimp only at h1xy h2xy ⊢
    rcases h1xy with hx1 | ⟨hx1, hy1⟩ <;> rcases h2xy with hx2 | ⟨hx2, hy2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩

private lemma index2Pos_trichotomy (h : Index2Sub) :
    h = 1 ∨ index2Pos h ∨ index2Pos h⁻¹ := by
  rcases h with ⟨⟨x, y, z, a, b⟩, hab⟩
  change a = b at hab; subst hab
  have hinv_proj : index2Proj (⟨⟨x, y, z, a, a⟩, rfl⟩ : Index2Sub)⁻¹ =
      -index2Proj ⟨⟨x, y, z, a, a⟩, rfl⟩ := by
    have h0 := index2Proj_mul (⟨⟨x, y, z, a, a⟩, rfl⟩ : Index2Sub)
      (⟨⟨x, y, z, a, a⟩, rfl⟩ : Index2Sub)⁻¹
    rw [mul_inv_cancel] at h0
    have h1 : index2Proj (1 : Index2Sub) = 0 := by
      change index2Proj ⟨⟨0, 0, 0, false, false⟩, rfl⟩ = 0
      simp [index2Proj]
    omega
  by_cases hp : 0 < index2Proj ⟨⟨x, y, z, a, a⟩, rfl⟩
  · exact Or.inr (Or.inl (Or.inl hp))
  · by_cases hn : index2Proj ⟨⟨x, y, z, a, a⟩, rfl⟩ < 0
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have h0 : index2Proj ⟨⟨x, y, z, a, a⟩, rfl⟩ = 0 := by omega
      have ha : a = false := by
        cases a with
        | false => rfl
        | true => simp [index2Proj] at h0; omega
      subst ha
      have hz : z = 0 := by simp [index2Proj] at h0; omega
      subst hz
      have hinv_eq : (⟨⟨x, y, 0, false, false⟩, rfl⟩ : Index2Sub)⁻¹ =
          ⟨⟨-x, -y, 0, false, false⟩, rfl⟩ := by
        apply Subtype.ext
        change PromislowGroup.inv _ = _
        simp [PromislowGroup.inv, PromislowGroup.act, PromislowGroup.cocycle]
      by_cases hx : 0 < x
      · exact Or.inr (Or.inl (Or.inr ⟨h0, Or.inl hx⟩))
      · by_cases hxn : x < 0
        · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
          rw [hinv_eq]; exact Or.inl (by dsimp only; omega)
        · have hx0 : x = 0 := by omega
          subst hx0
          by_cases hy : 0 < y
          · exact Or.inr (Or.inl (Or.inr ⟨h0, Or.inr ⟨rfl, hy⟩⟩))
          · by_cases hyn : y < 0
            · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
              rw [hinv_eq]; exact Or.inr ⟨by simp, by dsimp only; omega⟩
            · have hy0 : y = 0 := by omega
              subst hy0
              exact Or.inl rfl

private lemma index2Pos_not_one : ¬ index2Pos (1 : Index2Sub) := by
  change ¬ index2Pos ⟨⟨0, 0, 0, false, false⟩, rfl⟩
  simp [index2Pos, index2Proj]

/-- Left-invariant strict linear order on `Index2Sub`, witnessing `UniqueProds Index2Sub`. -/
private instance : UniqueProds Index2Sub := by
  classical
  let lt : Index2Sub → Index2Sub → Prop := fun a b => index2Pos (a⁻¹ * b)
  have hlt_trans : ∀ a b c, lt a b → lt b c → lt a c := fun a b c h1 h2 => by
    have : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
    dsimp only [lt]
    rw [this]
    exact index2Pos_mul h1 h2
  have hlt_irrefl : ∀ a, ¬ lt a a := fun a h => by
    simp only [lt, inv_mul_cancel] at h
    exact index2Pos_not_one h
  have hlt_total : ∀ a b, a ≠ b → lt a b ∨ lt b a := fun a b hne => by
    rcases index2Pos_trichotomy (a⁻¹ * b) with h1 | h2 | h3
    · exfalso; exact hne (eq_of_inv_mul_eq_one h1)
    · exact Or.inl h2
    · right
      have : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
      dsimp only [lt]
      rw [← this]
      exact h3
  have hlt_mul_left : ∀ c a b, lt a b → lt (c * a) (c * b) := fun c a b h => by
    have : (c * a)⁻¹ * (c * b) = a⁻¹ * b := by group
    dsimp only [lt]
    rw [this]
    exact h
  -- For each `a ∈ A`, `a * b_max` is maximal in `a * B`; pick `a_max ∈ A` maximizing `a * b_max`.
  -- If `a * b = a_max * b_max`, left-invariance gives `a * b ≤ a * b_max ≤ a_max * b_max`,
  -- forcing `b = b_max` and `a = a_max`.
  refine ⟨fun {A B} hA hB => ?_⟩
  -- Find maximum of any nonempty finset under `lt`.
  have hex_max : ∀ (S : Finset Index2Sub), S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, x ≠ m → lt x m := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | cons a s has ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨m, hm, hmax⟩ := ih hs
        have hne : a ≠ m := fun h => has (h ▸ hm)
        rcases hlt_total a m hne with ham | hma
        · refine ⟨m, Finset.mem_cons_of_mem hm, fun x hx hxm => ?_⟩
          rcases Finset.mem_cons.mp hx with rfl | hxs
          · exact ham
          · exact hmax x hxs hxm
        · refine ⟨a, Finset.mem_cons_self _ _, fun x hx hxa => ?_⟩
          rcases Finset.mem_cons.mp hx with rfl | hxs
          · exact (hxa rfl).elim
          · by_cases hxm : x = m
            · exact hxm ▸ hma
            · exact hlt_trans x m a (hmax x hxs hxm) hma
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_cons_self _ _, fun x hx hne => (hne (Finset.mem_singleton.mp hx)).elim⟩
  obtain ⟨bmax, hbmax, hbmax_lt⟩ := hex_max B hB
  let S : Finset Index2Sub := A.image (· * bmax)
  have hS : S.Nonempty := hA.image _
  obtain ⟨m, hmS, hmax_lt⟩ := hex_max S hS
  obtain ⟨amax, hamax, rfl⟩ := Finset.mem_image.mp hmS
  refine ⟨amax, hamax, bmax, hbmax, ?_⟩
  intro a b ha hb heq
  have hle1 : b = bmax ∨ lt (a * b) (a * bmax) := by
    by_cases hbb : b = bmax
    · exact Or.inl hbb
    · exact Or.inr (hlt_mul_left a b bmax (hbmax_lt b hb hbb))
  have hle2 : a * bmax = amax * bmax ∨ lt (a * bmax) (amax * bmax) := by
    by_cases haa : a * bmax = amax * bmax
    · exact Or.inl haa
    · exact Or.inr (hmax_lt (a * bmax) (Finset.mem_image.mpr ⟨a, ha, rfl⟩) haa)
  rcases hle1 with rfl | h1
  · exact ⟨mul_right_cancel heq, rfl⟩
  · exfalso
    rcases hle2 with h2 | h2
    · rw [heq, ← h2] at h1
      exact hlt_irrefl _ h1
    · have h3 := hlt_trans _ _ _ h1 h2
      rw [heq] at h3
      exact hlt_irrefl _ h3

/-! ### Headline theorem 2: Automatic twisted unitarity of `ab`-symmetric units -/

/-- **Automatic twisted unitarity of `ab`-symmetric units in `K[P]`.** -/
theorem abSymmetric_unit_gardamDual_mul {K : Type*} [CommRing K] [IsDomain K]
    (α : MonoidAlgebra K PromislowGroup)
    (hsym : PromislowGroup.IsAbSymmetric α) (hu : IsUnit α) :
    ∃ (c : Kˣ) (j : ℤ),
      PromislowGroup.gardamDual α * α = MonoidAlgebra.single (PromislowGroup.genY ^ j) (c : K) := by
  classical
  -- Step 1: `w = thetaStar α * α` is a unit in `K[P]` supported inside `Index2Sub`.
  obtain ⟨u, rfl⟩ := hu
  set a : MonoidAlgebra K PromislowGroup := (u : MonoidAlgebra K PromislowGroup)
  set b : MonoidAlgebra K PromislowGroup :=
    ((u⁻¹ : (MonoidAlgebra K PromislowGroup)ˣ) : MonoidAlgebra K PromislowGroup)
  have hab : a * b = 1 := u.mul_inv
  have hba : b * a = 1 := u.inv_mul
  let w : MonoidAlgebra K PromislowGroup := thetaStar a * a
  let winv : MonoidAlgebra K PromislowGroup := b * thetaStar b
  have hw_mul : w * winv = 1 := by
    dsimp only [w, winv]
    calc thetaStar a * a * (b * thetaStar b)
        = thetaStar a * (a * b) * thetaStar b := by simp only [mul_assoc]
      _ = thetaStar a * 1 * thetaStar b := by rw [hab]
      _ = thetaStar a * thetaStar b := by rw [mul_one]
      _ = thetaStar (b * a) := (thetaStar_mul b a).symm
      _ = thetaStar 1 := by rw [hba]
      _ = 1 := thetaStar_one
  have hwinv_mul : winv * w = 1 := by
    dsimp only [w, winv]
    calc b * thetaStar b * (thetaStar a * a)
        = b * (thetaStar b * thetaStar a) * a := by simp only [mul_assoc]
      _ = b * thetaStar (a * b) * a := by rw [← thetaStar_mul]
      _ = b * 1 * a := by rw [hab, thetaStar_one]
      _ = 1 := by rw [mul_one, hba]
  have hw_supp : ∀ g : PromislowGroup, g ∉ Index2Sub → w.coeff g = 0 := fun g hg =>
    coeff_thetaStar_mul_eq_zero_of_ne a hsym g hg
  -- Step 2: Project `w` and `winv` onto `K[Index2Sub]`, getting a unit `wH` in `K[Index2Sub]`.
  let proj : MonoidAlgebra K PromislowGroup → MonoidAlgebra K Index2Sub := fun f =>
    f.coeff.sum fun g r => if hg : g ∈ Index2Sub then MonoidAlgebra.single ⟨g, hg⟩ r else 0
  let incl : MonoidAlgebra K Index2Sub →+* MonoidAlgebra K PromislowGroup :=
    MonoidAlgebra.mapDomainRingHom K Index2Sub.subtype
  have hcoeff_proj : ∀ (f : MonoidAlgebra K PromislowGroup) (h : Index2Sub),
      (proj f).coeff h = f.coeff h.1 := by
    intro f h
    dsimp only [proj, Finsupp.sum]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hm : h.1 ∈ f.coeff.support
    · rw [Finset.sum_eq_single h.1]
      · rw [dite_eq_left h.2, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro g _ hne
        by_cases hg : g ∈ Index2Sub
        · rw [dite_eq_left hg, MonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right (fun heq => hne (congrArg Subtype.val heq))]
        · rw [dite_eq_right hg, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · intro hn; exact (hn hm).elim
    · rw [Finset.sum_eq_zero]
      · exact (by simpa [Finsupp.mem_support_iff] using hm : f.coeff h.1 = 0).symm
      · intro g hg
        by_cases hgm : g ∈ Index2Sub
        · rw [dite_eq_left hgm, MonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right (fun heq => hm (congrArg Subtype.val heq ▸ hg))]
        · rw [dite_eq_right hgm, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hincl_proj_w : incl (proj w) = w := by
    apply MonoidAlgebra.coeff_injective
    ext g
    change Finsupp.mapDomain Index2Sub.subtype (proj w).coeff g = w.coeff g
    by_cases hg : g ∈ Index2Sub
    · have := Finsupp.mapDomain_apply_of_injective Subtype.val_injective (proj w).coeff ⟨g, hg⟩
      simpa [hcoeff_proj w ⟨g, hg⟩] using this
    · rw [hw_supp g hg]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hg hx)
  -- Since `w` is supported in `Index2Sub`, `proj (w * f) = proj w * proj f` and
  -- `proj (f * w) = proj f * proj w` for EVERY `f ∈ K[P]`.
  have hproj_mul_left : ∀ f : MonoidAlgebra K PromislowGroup, proj (w * f) = proj w * proj f := by
    intro f
    apply MonoidAlgebra.coeff_injective
    ext h
    rw [hcoeff_proj, MonoidAlgebra.mul_def, MonoidAlgebra.mul_def]
    simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun q => (q.1.1, q.2.1)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
        hcoeff_proj] at hq ⊢
      exact ⟨hq.1, congrArg Subtype.val hq.2⟩
    · intro q₁ _ q₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finsupp.mem_support_iff] at hp
      have hp1 : p.1 ∈ Index2Sub := by
        by_contra hnot
        exact hp.1.1 (hw_supp p.1 hnot)
      have hp2 : p.2 ∈ Index2Sub := by
        have : p.2 = p.1⁻¹ * h.1 := eq_inv_mul_of_mul_eq hp.2
        rw [this]
        exact Index2Sub.mul_mem (Index2Sub.inv_mem hp1) h.2
      refine ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finsupp.mem_support_iff, hcoeff_proj]
      exact ⟨hp.1, Subtype.ext hp.2⟩
    · intro q _
      rw [hcoeff_proj, hcoeff_proj]
  have hproj_mul_right : ∀ f : MonoidAlgebra K PromislowGroup, proj (f * w) = proj f * proj w := by
    intro f
    apply MonoidAlgebra.coeff_injective
    ext h
    rw [hcoeff_proj, MonoidAlgebra.mul_def, MonoidAlgebra.mul_def]
    simp only [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun q => (q.1.1, q.2.1)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
        hcoeff_proj] at hq ⊢
      exact ⟨hq.1, congrArg Subtype.val hq.2⟩
    · intro q₁ _ q₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finsupp.mem_support_iff] at hp
      have hp2 : p.2 ∈ Index2Sub := by
        by_contra hnot
        exact hp.1.2 (hw_supp p.2 hnot)
      have hp1 : p.1 ∈ Index2Sub := by
        have : p.1 = h.1 * p.2⁻¹ := eq_mul_inv_of_mul_eq hp.2
        rw [this]
        exact Index2Sub.mul_mem h.2 (Index2Sub.inv_mem hp2)
      refine ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finsupp.mem_support_iff, hcoeff_proj]
      exact ⟨hp.1, Subtype.ext hp.2⟩
    · intro q _
      rw [hcoeff_proj, hcoeff_proj]
  have hproj_one : proj (1 : MonoidAlgebra K PromislowGroup) = 1 := by
    apply MonoidAlgebra.coeff_injective
    ext h
    rw [hcoeff_proj, MonoidAlgebra.one_def, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hh : (1 : Index2Sub) = h
    · subst hh; simp
    · have hne : (1 : PromislowGroup) ≠ h.1 := fun heq => hh (Subtype.ext heq)
      rw [ite_eq_right hne, ite_eq_right hh]
  let wUnit : (MonoidAlgebra K Index2Sub)ˣ :=
    Units.mk (proj w) (proj winv)
      (by rw [← hproj_mul_left, hw_mul, hproj_one])
      (by rw [← hproj_mul_right, hwinv_mul, hproj_one])
  -- Step 3: Since `Index2Sub` has `UniqueProds`, `wUnit` is a trivial monomial `single h c`.
  have htriv := Collision.hasTrivialUnits_of_uniqueProds K Index2Sub wUnit
  obtain ⟨h, c, hwH⟩ := htriv
  have hw_single : w = MonoidAlgebra.single h.1 (c : K) := by
    rw [← hincl_proj_w]
    change incl (wUnit : MonoidAlgebra K Index2Sub) = _
    rw [hwH]
    simp [incl]
  -- Step 4: `thetaStar w = w` forces `thetaMap h.1 = h.1`, hence `h.1 = genY ^ j`.
  have hw_selfadj : thetaStar w = w := by
    dsimp only [w]
    rw [thetaStar_mul, thetaStar_invol]
  have hfixed : thetaMap h.1 = h.1 := by
    have hc_eq := congrArg (fun z : MonoidAlgebra K PromislowGroup => z.coeff h.1) hw_selfadj
    rw [hw_single, coeff_thetaStar, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_apply] at hc_eq
    by_contra hne
    rw [ite_eq_right (Ne.symm hne), mul_zero] at hc_eq
    exact c.ne_zero hc_eq.symm
  rcases h with ⟨⟨hx, hy, hz, ha, hb⟩, hab⟩
  change ha = hb at hab; subst hab
  have hha : ha = false := by
    cases ha
    · rfl
    · simp only [thetaMap] at hfixed
      have := congrArg PromislowGroup.y hfixed
      dsimp only at this
      omega
  subst hha
  have hhx : hx = 0 := by
    simp only [thetaMap] at hfixed
    have := congrArg PromislowGroup.x hfixed
    dsimp only at this
    omega
  have hhz : hz = 0 := by
    simp only [thetaMap] at hfixed
    have := congrArg PromislowGroup.z hfixed
    dsimp only at this
    omega
  subst hhx; subst hhz
  -- Step 5: Multiply on the left by `single genY⁻¹ 1` to get
  -- `gardamDual u * u = single (genY ^ (hy - 1)) c`.
  have hgenY_zpow : ∀ n : ℤ, PromislowGroup.genY ^ n = ⟨0, n, 0, false, false⟩ := by
    intro n
    have hnat : ∀ k : ℕ, PromislowGroup.genY ^ k = ⟨0, k, 0, false, false⟩ := fun k => by
      simpa [PromislowGroup.genY] using promislow_trans_pow 0 1 0 k
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      rw [zpow_negSucc, hnat (k + 1)]
      change PromislowGroup.inv _ = _
      simp only [PromislowGroup.inv, PromislowGroup.act, PromislowGroup.cocycle]
      refine PromislowGroup.ext rfl ?_ rfl rfl rfl
      dsimp only
      omega
  refine ⟨c, hy - 1, ?_⟩
  rw [gardamDual_eq_of_isAbSymmetric _ hsym, mul_assoc]
  change MonoidAlgebra.single PromislowGroup.genY⁻¹ 1 * w = _
  rw [hw_single, MonoidAlgebra.single_mul_single, one_mul, hgenY_zpow (hy - 1)]
  congr 1
  change PromislowGroup.mul (PromislowGroup.inv PromislowGroup.genY) _ = _
  simp only [PromislowGroup.genY, PromislowGroup.inv, PromislowGroup.mul, PromislowGroup.act,
    PromislowGroup.cocycle]
  refine PromislowGroup.ext rfl ?_ rfl rfl rfl
  dsimp only
  omega

end Units0.Proved
