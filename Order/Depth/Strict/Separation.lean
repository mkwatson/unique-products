/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Strict.Statement

import Order.Depth.Strict.Duality
import Order.Depth.Strict.Structural
import Order.Depth.Inv.Basic
import Order.Depth.Inv.Obstacles
import Order.Hyperbolic3.Q7.Proved
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Finiteness

/-!
# Nontriviality and strict separation from `UniqueProds` / `IsPeakFree`: Theorems 7 to 10

This file proves Part 3 of `DepthStrict`, reusing `Depth1.Proved`, `DepthInv`, and `Collision`
directly:

* Theorem 7 (`q7Group_intrinsic_depth_nontrivial`): `1 ≤ pairingDepth ≤ 2` for `Depth1.q7Group`
  and `Depth1.c6Hom.range` (and `sl2PairingDepth Depth1.q7Group = 2`).
* Theorem 8 (`q7Group_powers_depth_obstacles`): `Fin (k + 1) → Depth1.q7Group` has `UniqueProds`,
  `(k + 1 : ℕ∞) ≤ pairingDepth`, and an explicit `12 ^ (k + 1)`-element `IsDepthObstacle k`;
  in particular `Depth1.q7Group × Depth1.q7Group` has a 144-element `IsDepthObstacle 1`.
* Theorem 9 (`q7DirectSum_up_infinite_depth`): `q7DirectSum` is torsion-free, countable,
  `UniqueProds`, and admits an `IsPeakFree` pairing, yet has an `IsDepthObstacle k` for every `k`
  and `pairingDepth q7DirectSum = ⊤`.
* Theorem 10 (`c6WreathZ_fg_up_infinite_depth`): `c6WreathZ` is 4-generated (`Group.FG`),
  torsion-free, countable, `UniqueProds`, and admits an `IsPeakFree` pairing, yet has an
  `IsDepthObstacle k` for every `k` and `pairingDepth c6WreathZ = ⊤`.
-/

@[expose] public section

namespace DepthStrict.Separation

open Finset UPMech DepthInv DepthInv.Basic DepthInv.Obstacles DepthStrict.Duality
  DepthStrict.Structural

/-! ### Helper instances and embeddings -/

/-- `Depth1.ZW` is countable. -/
private lemma countable_zw : Countable Depth1.ZW :=
  Function.Injective.countable (f := fun x : Depth1.ZW ↦ (x.u, x.v)) fun a b h ↦ by
    cases a; cases b; simp at h; simp [h]

/-- `Depth1.R0` is countable. -/
private lemma countable_r0 : Countable Depth1.R0 := by
  have _ : Countable Depth1.ZW := countable_zw
  exact Function.Injective.countable
    (f := fun x : Depth1.R0 ↦ (x.c0, x.c1, x.c2, x.c3)) fun a b h ↦ by
      cases a; cases b; simp at h; simp [h]

/-- `Depth1.q7Group` is countable, via the injective matrix embedding `r0ToMat`. -/
private lemma countable_q7Group : Countable Depth1.q7Group := by
  have _ : Countable Depth1.R0 := countable_r0
  have hinj : Function.Injective (fun M : Depth1.q7Group ↦ M.2.choose) := by
    intro M N h
    have hmat : M.1.1 = N.1.1 :=
      M.2.choose_spec.2.2.symm.trans ((congrArg Depth1.r0ToMat h).trans N.2.choose_spec.2.2)
    exact Subtype.ext (Subtype.ext hmat)
  exact hinj.countable

/-- Any restricted direct product of a countable group over a countable index type is countable. -/
private lemma countable_finSuppSubgroup {ι G : Type*} [Group G] [Countable ι] [Countable G] :
    Countable (finSuppSubgroup ι G) := by
  classical
  let toFinsetPairs (f : finSuppSubgroup ι G) : Finset (ι × G) :=
    f.2.toFinset.image fun i ↦ (i, f.1 i)
  have hinj : Function.Injective toFinsetPairs := by
    intro f g heq
    apply Subtype.ext
    funext i
    by_cases hf : f.1 i = 1
    · by_cases hg : g.1 i = 1
      · rw [hf, hg]
      · have hmem : (i, g.1 i) ∈ toFinsetPairs g :=
          mem_image.mpr ⟨i, g.2.mem_toFinset.mpr hg, rfl⟩
        rw [← heq] at hmem
        obtain ⟨j, hj, hij⟩ := mem_image.mp hmem
        have hji : j = i := congrArg Prod.fst hij
        subst hji
        exact (f.2.mem_toFinset.mp hj hf).elim
    · have hmem : (i, f.1 i) ∈ toFinsetPairs f :=
        mem_image.mpr ⟨i, f.2.mem_toFinset.mpr hf, rfl⟩
      rw [heq] at hmem
      obtain ⟨j, _, hij⟩ := mem_image.mp hmem
      have hji : j = i := congrArg Prod.fst hij
      subst hji
      exact (congrArg Prod.snd hij).symm
  exact hinj.countable

/-- Pointwise torsion-freeness of a function group `ι → G`. -/
private lemma isMulTorsionFree_pi {ι G : Type*} [Group G] [IsMulTorsionFree G] :
    IsMulTorsionFree (ι → G) where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    funext i
    have hcomm_i : Commute (a i) (b i) := congrFun hab i
    have hpow_i : (a i) ^ n = (b i) ^ n := congrFun hpow i
    exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn hcomm_i hpow_i

/-- Torsion-freeness passes to subgroups. -/
private lemma isMulTorsionFree_subgroup {G : Type*} [Group G] [IsMulTorsionFree G]
    (K : Subgroup G) : IsMulTorsionFree K where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    apply Subtype.ext
    have hcomm : Commute a.1 b.1 := congrArg Subtype.val hab
    have hpow' : a.1 ^ n = b.1 ^ n := by
      simpa using congrArg Subtype.val hpow
    exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn hcomm hpow'

/-- Single-coordinate element `single i g ∈ finSuppSubgroup ι G`. -/
private def finSuppSingle {ι G : Type*} [Group G] [DecidableEq ι] (i : ι) (g : G) :
    finSuppSubgroup ι G :=
  ⟨fun j ↦ if j = i then g else 1,
    (Set.finite_singleton i).subset fun j hj ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
      exact hj.1⟩

private lemma finSuppSingle_one {ι G : Type*} [Group G] [DecidableEq ι] (i : ι) :
    finSuppSingle i (1 : G) = 1 := by
  apply Subtype.ext
  funext j
  simp [finSuppSingle]

private lemma finSuppSingle_mul {ι G : Type*} [Group G] [DecidableEq ι] (i : ι) (g h : G) :
    finSuppSingle i (g * h) = finSuppSingle i g * finSuppSingle i h := by
  apply Subtype.ext
  funext j
  by_cases hji : j = i <;> simp [finSuppSingle, hji]

/-- Embedding `Fin n → G` into `finSuppSubgroup ℕ G` on the first `n` coordinates. -/
private def finToFinSuppNat {G : Type*} [Group G] (n : ℕ) :
    (Fin n → G) →* finSuppSubgroup ℕ G where
  toFun f :=
    ⟨fun k ↦ if h : k < n then f ⟨k, h⟩ else 1,
      (Finset.range n).finite_toSet.subset fun k hk ↦ by
        simp only [Set.mem_ofPred_eq] at hk
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        exact hk (by simp [hge])⟩
  map_one' := by
    apply Subtype.ext
    funext k
    change (if h : k < n then (1 : Fin n → G) ⟨k, h⟩ else 1) = 1
    split_ifs <;> rfl
  map_mul' f g := by
    apply Subtype.ext
    funext k
    change (if h : k < n then f ⟨k, h⟩ * g ⟨k, h⟩ else 1) =
      (if h : k < n then f ⟨k, h⟩ else 1) * (if h : k < n then g ⟨k, h⟩ else 1)
    split_ifs <;> simp

private lemma finToFinSuppNat_injective {G : Type*} [Group G] (n : ℕ) :
    Function.Injective (finToFinSuppNat (G := G) n) := by
  intro f g heq
  funext i
  have hi := congrFun (congrArg Subtype.val heq) i.1
  simpa [finToFinSuppNat, i.2] using hi

/-- Embedding `Fin n → G` into `finSuppSubgroup ℤ G` on the coordinates `0, ..., n - 1`. -/
private def finToFinSuppInt {G : Type*} [Group G] (n : ℕ) :
    (Fin n → G) →* finSuppSubgroup ℤ G where
  toFun f :=
    ⟨fun z ↦ if h : 0 ≤ z ∧ z.toNat < n then f ⟨z.toNat, h.2⟩ else 1,
      ((Finset.range n).image (fun k : ℕ ↦ (k : ℤ))).finite_toSet.subset fun z hz ↦ by
        simp only [Set.mem_ofPred_eq] at hz
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        by_contra hnot
        apply hz
        have hcond : ¬ (0 ≤ z ∧ z.toNat < n) := by
          rintro ⟨h0, hlt⟩
          exact hnot ⟨z.toNat, hlt, Int.toNat_of_nonneg h0⟩
        simp [hcond]⟩
  map_one' := by
    apply Subtype.ext
    funext z
    change (if h : 0 ≤ z ∧ z.toNat < n then (1 : Fin n → G) ⟨z.toNat, h.2⟩ else 1) = 1
    split_ifs <;> rfl
  map_mul' f g := by
    apply Subtype.ext
    funext z
    change (if h : 0 ≤ z ∧ z.toNat < n then f ⟨z.toNat, h.2⟩ * g ⟨z.toNat, h.2⟩ else 1) =
      (if h : 0 ≤ z ∧ z.toNat < n then f ⟨z.toNat, h.2⟩ else 1) *
        (if h : 0 ≤ z ∧ z.toNat < n then g ⟨z.toNat, h.2⟩ else 1)
    split_ifs <;> simp

private lemma finToFinSuppInt_injective {G : Type*} [Group G] (n : ℕ) :
    Function.Injective (finToFinSuppInt (G := G) n) := by
  intro f g heq
  funext i
  have hi := congrFun (congrArg Subtype.val heq) (i.1 : ℤ)
  have hcond : (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ).toNat < n :=
    ⟨Int.natCast_nonneg _, by simp [i.2]⟩
  simpa [finToFinSuppInt, hcond] using hi

/-- Polymorphic helper for infinite-depth direct sums `finSuppSubgroup ℕ G` of a non-diffuse
countable torsion-free `UniqueProds` group `G`. -/
private lemma finSuppNat_up_infinite_depth {G : Type} [Group G] [IsMulTorsionFree G] [Countable G]
    [UniqueProds G] {R : Finset G} (hR : Collision.IsRavel R) :
    IsMulTorsionFree (finSuppSubgroup ℕ G) ∧
    Countable (finSuppSubgroup ℕ G) ∧
    UniqueProds (finSuppSubgroup ℕ G) ∧
    (∃ (Z : Type) (P : SeparatingPairing (finSuppSubgroup ℕ G) Z), IsPeakFree P) ∧
    (∀ k : ℕ, ∃ A : Finset (finSuppSubgroup ℕ G), IsDepthObstacle k A) ∧
    pairingDepth (finSuppSubgroup ℕ G) = ⊤ := by
  have _ : IsMulTorsionFree (ℕ → G) := isMulTorsionFree_pi
  have htf : IsMulTorsionFree (finSuppSubgroup ℕ G) := isMulTorsionFree_subgroup _
  have hcnt : Countable (finSuppSubgroup ℕ G) := countable_finSuppSubgroup
  have _ := hcnt
  have hup : UniqueProds (finSuppSubgroup ℕ G) := uniqueProds_finSuppSubgroup
  have hpf : ∃ (Z : Type) (P : SeparatingPairing (finSuppSubgroup ℕ G) Z), IsPeakFree P :=
    ((DepthStrict.Duality.uniqueProds_iff_exists_isPeakFree (finSuppSubgroup ℕ G)).mp hup).2
  have hobs : ∀ k : ℕ, ∃ A : Finset (finSuppSubgroup ℕ G), IsDepthObstacle k A := by
    intro k
    let A : Finset (Fin (k + 1) → G) := Fintype.piFinset fun _ : Fin (k + 1) ↦ R
    have h4 :=
      (DepthStrict.Structural.isDepthObstacle_finFun_of_isRavel (G := G)).2
        (k + 1) (Nat.succ_pos k) R hR
    have h4obs : IsDepthObstacle k A := h4.1
    let emb : (Fin (k + 1) → G) →* finSuppSubgroup ℕ G := finToFinSuppNat (k + 1)
    have hemb : Function.Injective emb := finToFinSuppNat_injective (k + 1)
    exact ⟨A.map ⟨emb, hemb⟩, isDepthObstacle_map emb hemb h4obs⟩
  have htop : pairingDepth (finSuppSubgroup ℕ G) = ⊤ := by
    rw [pairingDepth_eq_top_iff]
    intro k hk
    obtain ⟨A, hA⟩ := hobs k
    have hgt := (DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle
      (G := finSuppSubgroup ℕ G)).2.2.2 k A hA
    exact hgt.not_ge ((pairingDepth_le_coe_iff k).mpr hk)
  exact ⟨htf, hcnt, hup, hpf, hobs, htop⟩

/-- Polymorphic helper for infinite-depth restricted wreath products `wreathZ H` of a non-diffuse
countable torsion-free `UniqueProds` group `H`. -/
private lemma wreathZ_up_infinite_depth {H : Type} [Group H] [IsMulTorsionFree H] [Countable H]
    [UniqueProds H] (hnotdiff : ¬ Collision.Diffuse H) :
    IsMulTorsionFree (wreathZ H) ∧
    Countable (wreathZ H) ∧
    UniqueProds (wreathZ H) ∧
    (∃ (Z : Type) (P : SeparatingPairing (wreathZ H) Z), IsPeakFree P) ∧
    (∀ k : ℕ, ∃ A : Finset (wreathZ H), IsDepthObstacle k A) ∧
    pairingDepth (wreathZ H) = ⊤ := by
  have _ : Countable (finSuppSubgroup ℤ H) := countable_finSuppSubgroup
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have hcnt : Countable (wreathZ H) :=
    Function.Injective.countable (f := fun x : wreathZ H ↦ (x.left, x.right)) fun a b h ↦
      SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have _ := hcnt
  let π : wreathZ H →* Multiplicative ℤ := SemidirectProduct.rightHom
  have hker_equiv : finSuppSubgroup ℤ H ≃* π.ker :=
    { toFun := fun f ↦ ⟨SemidirectProduct.inl f, by simp [π, MonoidHom.mem_ker]⟩
      invFun := fun x ↦ x.1.left
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        exact SemidirectProduct.ext rfl (Eq.symm hx)
      map_mul' := fun f g ↦ by
        apply Subtype.ext
        simp }
  have _ : UniqueProds (finSuppSubgroup ℤ H) := uniqueProds_finSuppSubgroup
  have _ : UniqueProds π.ker :=
    UPMech.Family.uniqueProds_of_injective hker_equiv.symm.toMonoidHom
      hker_equiv.symm.injective inferInstance
  have _ : UniqueProds (Multiplicative ℤ) := inferInstance
  have hup : UniqueProds (wreathZ H) := uniqueProds_of_hom π
  have htf : IsMulTorsionFree (wreathZ H) := by
    have _ : IsMulTorsionFree (ℤ → H) := isMulTorsionFree_pi
    have _ : IsMulTorsionFree (finSuppSubgroup ℤ H) := isMulTorsionFree_subgroup _
    refine ⟨fun {n} hn {a b} hab hpow ↦ ?_⟩
    have hπeq : π a = π b := by
      have hcomm : Commute (π a) (π b) := hab.map π
      have hpowπ : (π a) ^ n = (π b) ^ n := by rw [← map_pow, ← map_pow, hpow]
      exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn hcomm hpowπ
    have hab_inv : (a * b⁻¹) ^ n = 1 := by
      have hcomm : Commute a b⁻¹ := hab.inv_right
      rw [hcomm.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hker_mem : a * b⁻¹ ∈ π.ker := by
      simp [MonoidHom.mem_ker, map_mul, map_inv, hπeq]
    have hleft_pow : (hker_equiv.symm ⟨a * b⁻¹, hker_mem⟩) ^ n = 1 := by
      rw [← map_pow, ← map_one hker_equiv.symm]
      congr 1
      apply Subtype.ext
      simpa using hab_inv
    have hleft_one : hker_equiv.symm ⟨a * b⁻¹, hker_mem⟩ = 1 :=
      IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (Commute.one_right _)
        (by simpa using hleft_pow)
    have h1 : (⟨a * b⁻¹, hker_mem⟩ : π.ker) = 1 := by
      apply hker_equiv.symm.injective
      simpa using hleft_one
    exact mul_inv_eq_one.mp (congrArg Subtype.val h1)
  have hpf : ∃ (Z : Type) (P : SeparatingPairing (wreathZ H) Z), IsPeakFree P :=
    ((DepthStrict.Duality.uniqueProds_iff_exists_isPeakFree (wreathZ H)).mp hup).2
  have hrav_ex : ∃ R : Finset H, Collision.IsRavel R := by
    by_contra hnone
    push Not at hnone
    exact hnotdiff (Collision.diffuse_iff_forall_not_isRavel.mpr hnone)
  obtain ⟨R, hR⟩ := hrav_ex
  have hobs : ∀ k : ℕ, ∃ A : Finset (wreathZ H), IsDepthObstacle k A := by
    intro k
    have h4 :=
      (DepthStrict.Structural.isDepthObstacle_finFun_of_isRavel (G := H)).2
        (k + 1) (Nat.succ_pos k) R hR
    have h4obs : IsDepthObstacle k (Fintype.piFinset fun _ : Fin (k + 1) ↦ R) := h4.1
    let emb : (Fin (k + 1) → H) →* wreathZ H :=
      SemidirectProduct.inl.comp (finToFinSuppInt (k + 1))
    have hemb : Function.Injective emb :=
      SemidirectProduct.inl_injective.comp (finToFinSuppInt_injective (k + 1))
    exact ⟨(Fintype.piFinset fun _ : Fin (k + 1) ↦ R).map ⟨emb, hemb⟩,
      isDepthObstacle_map emb hemb h4obs⟩
  have htop : pairingDepth (wreathZ H) = ⊤ := by
    rw [pairingDepth_eq_top_iff]
    intro k hk
    obtain ⟨A, hA⟩ := hobs k
    have hgt := (DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle
      (G := wreathZ H)).2.2.2 k A hA
    exact hgt.not_ge ((pairingDepth_le_coe_iff k).mpr hk)
  exact ⟨htf, hcnt, hup, hpf, hobs, htop⟩

/-! ### Part 1: Theorem 7 (`q7Group_intrinsic_depth_nontrivial`) -/

/-- **Theorem 7 (First certified groups with `1 ≤ pairingDepth < ⊤`)**: `Depth1.q7Group` and its
3-generated presented image `Depth1.c6Hom.range` are torsion-free, non-diffuse, `UniqueProds`
groups with `1 ≤ pairingDepth ≤ 2` (and exact `sl2PairingDepth Depth1.q7Group = 2`). -/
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
    pairingDepth Depth1.c6Hom.range ≤ 2 := by
  have htg := Depth1.Proved.q7Group_trace_gap
  have hup := Depth1.Proved.q7Group_uniqueProds_not_diffuse
  have hnd1 := Depth1.Proved.q7Group_not_depthOne
  have hd2 := Depth1.Proved.q7Group_depthTwo_peakFree
  have hc6 := Depth1.Proved.c6Hom_range_uniqueProds_not_diffuse
  have h2q7 : NoOrderTwo Depth1.q7Group := htg.2.1
  have hsl2 : sl2PairingDepth Depth1.q7Group = 2 := by
    apply le_antisymm
    · exact (sl2PairingDepth_le_coe_iff Depth1.q7Group 2).mpr ⟨h2q7, hd2⟩
    · have hnot1 : ¬ sl2PairingDepth Depth1.q7Group ≤ ((1 : ℕ) : ℕ∞) := by
        rw [sl2PairingDepth_le_coe_iff]
        rintro ⟨_, h1⟩
        exact hnd1.1 h1
      exact enat_succ_le_of_lt (m := 1) (lt_of_not_ge hnot1)
  have hpd_q7_le : pairingDepth Depth1.q7Group ≤ 2 :=
    (DepthInv.Basic.hasPairingDepth_of_any_universe (sl2Pairing Depth1.q7Group) h2q7 hd2).2
  have hpd_q7_ge : (1 : ℕ∞) ≤ pairingDepth Depth1.q7Group := by
    have hne0 : pairingDepth Depth1.q7Group ≠ 0 := fun h0 ↦
      hup.2.2.1 ((DepthInv.Basic.pairingDepth_eq_zero_iff_diffuse Depth1.q7Group).1.mp h0)
    exact enat_succ_le_of_lt (m := 0) (pos_iff_ne_zero.mpr hne0)
  have hpd_c6_le : pairingDepth Depth1.c6Hom.range ≤ 2 :=
    (DepthInv.Basic.pairingDepth_le_of_injective Depth1.c6Hom.range.subtype
      Subtype.val_injective).trans hpd_q7_le
  have hpd_c6_ge : (1 : ℕ∞) ≤ pairingDepth Depth1.c6Hom.range := by
    have hne0 : pairingDepth Depth1.c6Hom.range ≠ 0 := fun h0 ↦
      hc6.2 ((DepthInv.Basic.pairingDepth_eq_zero_iff_diffuse Depth1.c6Hom.range).1.mp h0)
    exact enat_succ_le_of_lt (m := 0) (pos_iff_ne_zero.mpr hne0)
  exact ⟨htg.1, countable_q7Group, hup.2.1, hup.2.2.1, hsl2, hpd_q7_ge, hpd_q7_le,
    hc6.1, hc6.2, hpd_c6_ge, hpd_c6_le⟩

/-! ### Part 2: Theorem 8 (`q7Group_powers_depth_obstacles`) -/

/-- **Theorem 8 (Explicit depth-`k` obstacles in `UniqueProds` groups and non-collapse)**: for
every `n : ℕ`, `Fin n → Depth1.q7Group` is torsion-free, countable, and `UniqueProds` with
`(n : ℕ∞) ≤ pairingDepth` and an explicit `12 ^ (k + 1)`-element `IsDepthObstacle k` at
`n = k + 1`; in particular `Depth1.q7Group × Depth1.q7Group` has `UniqueProds`, contains a
144-element `IsDepthObstacle 1`, and satisfies `2 ≤ pairingDepth`. -/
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
    (2 : ℕ∞) ≤ pairingDepth (Depth1.q7Group × Depth1.q7Group) := by
  have h7 := q7Group_intrinsic_depth_nontrivial
  have _ : IsMulTorsionFree Depth1.q7Group := h7.1
  have _ : Countable Depth1.q7Group := h7.2.1
  have _ : UniqueProds Depth1.q7Group := h7.2.2.1
  obtain ⟨R, hRcard, hRrav⟩ := Depth1.Proved.q7Group_not_diffuse.1
  have hRobs0 : IsDepthObstacle 0 R :=
    ((DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle (G := Depth1.q7Group)).1 R).mpr hRrav
  have hprod_obs : IsDepthObstacle 1 (R ×ˢ R) := by
    simpa using DepthStrict.Structural.isDepthObstacle_prod.1 hRobs0 hRobs0
  have hprod_gt : ((1 : ℕ) : ℕ∞) < pairingDepth (Depth1.q7Group × Depth1.q7Group) :=
    (DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle
      (G := Depth1.q7Group × Depth1.q7Group)).2.2.2 1 (R ×ˢ R) hprod_obs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨isMulTorsionFree_pi, inferInstance, uniqueProds_finFun n⟩
  · intro k
    have h4 :=
      (DepthStrict.Structural.isDepthObstacle_finFun_of_isRavel (G := Depth1.q7Group)).2
        (k + 1) (Nat.succ_pos k) R hRrav
    have h4obs : IsDepthObstacle k (Fintype.piFinset fun _ : Fin (k + 1) ↦ R) := h4.1
    refine ⟨Fintype.piFinset fun _ : Fin (k + 1) ↦ R, h4obs, ?_⟩
    rw [Fintype.card_piFinset]
    simp [hRcard]
  · intro n
    cases n with
    | zero => exact zero_le
    | succ k =>
      exact ((DepthStrict.Structural.isDepthObstacle_finFun_of_isRavel (G := Depth1.q7Group)).2
        (k + 1) (Nat.succ_pos k) R hRrav).2
  · refine ⟨R ×ˢ R, hprod_obs, ?_⟩
    rw [Finset.card_product, hRcard]
  · exact uniqueProds_prod
  · exact enat_succ_le_of_lt (m := 1) hprod_gt

/-! ### Part 3: Theorem 9 (`q7DirectSum_up_infinite_depth`) -/

/-- **Theorem 9 (Countable `UniqueProds` group with `IsPeakFree` yet `pairingDepth = ⊤`)**:
`q7DirectSum` is torsion-free, countable, `UniqueProds`, and admits an unbounded peak-free
separating pairing (`IsPeakFree`), yet contains a depth-`k` obstacle for every `k : ℕ` and has
`pairingDepth q7DirectSum = ⊤`. -/
theorem q7DirectSum_up_infinite_depth :
    IsMulTorsionFree q7DirectSum ∧
    Countable q7DirectSum ∧
    UniqueProds q7DirectSum ∧
    (∃ (Z : Type) (P : SeparatingPairing q7DirectSum Z), IsPeakFree P) ∧
    (∀ k : ℕ, ∃ A : Finset q7DirectSum, IsDepthObstacle k A) ∧
    pairingDepth q7DirectSum = ⊤ := by
  have h7 := q7Group_intrinsic_depth_nontrivial
  have _ : IsMulTorsionFree Depth1.q7Group := h7.1
  have _ : Countable Depth1.q7Group := h7.2.1
  have _ : UniqueProds Depth1.q7Group := h7.2.2.1
  obtain ⟨R, -, hRrav⟩ := Depth1.Proved.q7Group_not_diffuse.1
  exact finSuppNat_up_infinite_depth hRrav

/-! ### Part 4: Theorem 10 (`c6WreathZ_fg_up_infinite_depth`) -/

/-- Every element of `finSuppSubgroup ℤ H` is a finite product of single-coordinate elements. -/
private lemma finSuppSubgroup_eq_prod_single {H : Type*} [Group H]
    (f : finSuppSubgroup ℤ H) :
    f ∈ Subgroup.closure {x : finSuppSubgroup ℤ H | ∃ (i : ℤ) (h : H), x = finSuppSingle i h} := by
  let S : Subgroup (finSuppSubgroup ℤ H) :=
    Subgroup.closure {x : finSuppSubgroup ℤ H | ∃ (i : ℤ) (h : H), x = finSuppSingle i h}
  have hmem : ∀ (I : Finset ℤ) (g : finSuppSubgroup ℤ H),
      (∀ i : ℤ, g.1 i ≠ 1 → i ∈ I) → g ∈ S := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro g hg
      have hg1 : g = 1 := by
        apply Subtype.ext
        funext i
        by_contra hne
        exact notMem_empty i (hg i hne)
      rw [hg1]
      exact S.one_mem
    | @insert a I ha ih =>
      intro g hg
      let g' : finSuppSubgroup ℤ H := finSuppSingle a (g.1 a)⁻¹ * g
      have hg'_supp : ∀ i : ℤ, g'.1 i ≠ 1 → i ∈ I := by
        intro i hi
        by_cases hia : i = a
        · subst hia
          exfalso
          apply hi
          change (if i = i then (g.1 i)⁻¹ else 1) * g.1 i = 1
          simp
        · have hgi : g.1 i ≠ 1 := by
            intro h1
            apply hi
            change (if i = a then (g.1 a)⁻¹ else 1) * g.1 i = 1
            simp [hia, h1]
          exact (mem_insert.mp (hg i hgi)).resolve_left hia
      have hg'_mem : g' ∈ S := ih g' hg'_supp
      have hsingle : finSuppSingle a (g.1 a) ∈ S :=
        Subgroup.subset_closure ⟨a, g.1 a, rfl⟩
      have heq : g = finSuppSingle a (g.1 a) * g' := by
        dsimp only [g']
        rw [← mul_assoc, ← finSuppSingle_mul, mul_inv_cancel, finSuppSingle_one, one_mul]
      rw [heq]
      exact S.mul_mem hsingle hg'_mem
  exact hmem f.2.toFinset f fun i hi ↦ f.2.mem_toFinset.mpr hi

/-- **Theorem 10 (4-generated torsion-free `UniqueProds` group with `IsPeakFree` yet
`pairingDepth = ⊤`)**: the restricted wreath product `c6WreathZ = (Depth1.c6Hom.range) ≀ ℤ` is
4-generated (`Group.FG`), torsion-free, countable, `UniqueProds`, and admits an unbounded
peak-free separating pairing (`IsPeakFree`), yet contains a depth-`k` obstacle for every `k : ℕ`
and has `pairingDepth c6WreathZ = ⊤`. -/
theorem c6WreathZ_fg_up_infinite_depth :
    Group.FG c6WreathZ ∧
    (∃ S : Finset c6WreathZ, S.card ≤ 4 ∧ Subgroup.closure (S : Set c6WreathZ) = ⊤) ∧
    IsMulTorsionFree c6WreathZ ∧
    Countable c6WreathZ ∧
    UniqueProds c6WreathZ ∧
    (∃ (Z : Type) (P : SeparatingPairing c6WreathZ Z), IsPeakFree P) ∧
    (∀ k : ℕ, ∃ A : Finset c6WreathZ, IsDepthObstacle k A) ∧
    pairingDepth c6WreathZ = ⊤ := by
  classical
  have h7 := q7Group_intrinsic_depth_nontrivial
  have _ : IsMulTorsionFree Depth1.q7Group := h7.1
  have _ : Countable Depth1.q7Group := h7.2.1
  have _ : IsMulTorsionFree Depth1.c6Hom.range := isMulTorsionFree_subgroup _
  have _ : Countable Depth1.c6Hom.range := inferInstance
  have _ : UniqueProds Depth1.c6Hom.range := h7.2.2.2.2.2.2.2.1
  have hnotdiffH : ¬ Collision.Diffuse Depth1.c6Hom.range := h7.2.2.2.2.2.2.2.2.1
  -- 4-generation of `c6WreathZ`.
  let genH (g : Depth1.C6Gen) : Depth1.c6Hom.range :=
    ⟨Depth1.c6Hom (PresentedGroup.of g), ⟨PresentedGroup.of g, rfl⟩⟩
  let t : c6WreathZ := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  let ga : c6WreathZ := SemidirectProduct.inl (finSuppSingle 0 (genH .a))
  let gb : c6WreathZ := SemidirectProduct.inl (finSuppSingle 0 (genH .b))
  let gc : c6WreathZ := SemidirectProduct.inl (finSuppSingle 0 (genH .c))
  let S : Finset c6WreathZ := {t, ga, gb, gc}
  have hScard : S.card ≤ 4 := by
    calc S.card ≤ ({ga, gb, gc} : Finset c6WreathZ).card + 1 := card_insert_le _ _
      _ ≤ ({gb, gc} : Finset c6WreathZ).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ ({gc} : Finset c6WreathZ).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hStop : Subgroup.closure (S : Set c6WreathZ) = ⊤ := by
    let K : Subgroup c6WreathZ := Subgroup.closure (S : Set c6WreathZ)
    have htK : t ∈ K := Subgroup.subset_closure (by simp [S])
    have hinr_mem : ∀ m : Multiplicative ℤ, SemidirectProduct.inr m ∈ K := by
      intro m
      have hpow : SemidirectProduct.inr m = t ^ m.toAdd := by
        dsimp only [t]
        rw [← map_zpow]
        congr 1
        exact Multiplicative.toAdd.injective (by simp)
      rw [hpow]
      exact K.zpow_mem htK _
    have hgen0 : ∀ h : Depth1.c6Hom.range, SemidirectProduct.inl (finSuppSingle 0 h) ∈ K := by
      let φ : Depth1.c6Hom.range →* c6WreathZ :=
        SemidirectProduct.inl.comp
          { toFun := finSuppSingle 0
            map_one' := finSuppSingle_one 0
            map_mul' := finSuppSingle_mul 0 }
      rintro ⟨y, x, rfl⟩
      have hx_mem :
          x ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := Depth1.c6Rels))) := by
        let Ggen : Subgroup Depth1.C6Pres :=
          Subgroup.closure (Set.range (PresentedGroup.of (rels := Depth1.c6Rels)))
        change x ∈ Ggen
        induction x using QuotientGroup.induction_on with
        | H w =>
          induction w using FreeGroup.induction_on with
          | one => exact Ggen.one_mem
          | of g =>
            exact Subgroup.subset_closure ⟨g, rfl⟩
          | inv_of g _ =>
            exact Ggen.inv_mem (Subgroup.subset_closure ⟨g, rfl⟩)
          | mul _ _ ih1 ih2 =>
            exact Ggen.mul_mem ih1 ih2
      have hle : Subgroup.closure (Set.range (PresentedGroup.of (rels := Depth1.c6Rels))) ≤
          K.comap (φ.comp Depth1.c6Hom.rangeRestrict) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩
        change SemidirectProduct.inl (finSuppSingle 0 (genH g)) ∈ K
        cases g
        · exact Subgroup.subset_closure (by simp [S, ga])
        · exact Subgroup.subset_closure (by simp [S, gb])
        · exact Subgroup.subset_closure (by simp [S, gc])
      exact hle hx_mem
    have hsingle_mem : ∀ (i : ℤ) (h : Depth1.c6Hom.range),
        SemidirectProduct.inl (finSuppSingle i h) ∈ K := by
      intro i h
      have hconj : (SemidirectProduct.inr (Multiplicative.ofAdd i) : c6WreathZ) *
          SemidirectProduct.inl (finSuppSingle 0 h) *
          (SemidirectProduct.inr (Multiplicative.ofAdd i) : c6WreathZ)⁻¹ =
          SemidirectProduct.inl (finSuppSingle i h) := by
        apply SemidirectProduct.ext
        · apply Subtype.ext
          funext j
          simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
            SemidirectProduct.left_inr, SemidirectProduct.left_inl,
            SemidirectProduct.right_inr, SemidirectProduct.right_inl,
            SemidirectProduct.mul_right, one_mul, mul_one, inv_one, map_one]
          change (if j - i = 0 then h else 1) = if j = i then h else 1
          have : j - i = 0 ↔ j = i := sub_eq_zero
          simp [this]
        · simp
      rw [← hconj]
      exact K.mul_mem (K.mul_mem (hinr_mem _) (hgen0 h)) (K.inv_mem (hinr_mem _))
    have hinl_mem : ∀ f : finSuppSubgroup ℤ Depth1.c6Hom.range, SemidirectProduct.inl f ∈ K := by
      intro f
      have hf := finSuppSubgroup_eq_prod_single f
      have hle : Subgroup.closure
          {x : finSuppSubgroup ℤ Depth1.c6Hom.range |
            ∃ (i : ℤ) (h : Depth1.c6Hom.range), x = finSuppSingle i h} ≤
          K.comap SemidirectProduct.inl := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, h, rfl⟩
        exact hsingle_mem i h
      exact hle hf
    rw [eq_top_iff]
    intro x _
    have hx : x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right :=
      SemidirectProduct.ext (by simp) (by simp)
    rw [hx]
    exact K.mul_mem (hinl_mem x.left) (hinr_mem x.right)
  have hfg : Group.FG c6WreathZ := Group.fg_iff.mpr ⟨(S : Set c6WreathZ), hStop, S.finite_toSet⟩
  have hw := wreathZ_up_infinite_depth (H := Depth1.c6Hom.range) hnotdiffH
  exact ⟨hfg, ⟨S, hScard, hStop⟩, hw⟩

end DepthStrict.Separation
