/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Abelianization and Non-Isomorphism of `IvanovGroup m`

This module computes the exact finite abelianization `Abelianization (IvanovGroup m)` for every
`m ≥ 1` (`ℤ/m × ℤ/(m(m+1))` for odd `m`, `ℤ/(m/2) × ℤ/(2m(m+1))` for even `m`), proves its
cardinality is `m²(m+1)`, deduces that `Hom(IvanovGroup m, ℤ)` is trivial and that distinct
`m₁ ≠ m₂ ≥ 1` yield non-isomorphic groups, and records that the generators `u, s` are nontrivial
in `IvanovGroup m` for every `m ≥ 2`.
-/

namespace Ivanov.Proof

open Classify

/-! ### Section 1: Evaluating `ivanovPosRel m` and `ivanovNegRel m` in any abelian group -/

private lemma freeGroup_lift_append {n : ℕ} {A : Type*} [Group A]
    (f : Fin n → A) (w₁ w₂ : Word n) :
    FreeGroup.lift f (FreeGroup.mk (w₁ ++ w₂)) =
      FreeGroup.lift f (FreeGroup.mk w₁) * FreeGroup.lift f (FreeGroup.mk w₂) := by
  rw [show FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ from rfl, map_mul]

private lemma freeGroup_lift_g0 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [g0]) = f 0 := by
  change FreeGroup.lift f (FreeGroup.of (0 : Fin 2)) = f 0
  exact FreeGroup.lift_apply_of

private lemma freeGroup_lift_G0 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [G0]) = (f 0)⁻¹ := by
  change FreeGroup.lift f ((FreeGroup.of (0 : Fin 2))⁻¹) = (f 0)⁻¹
  rw [map_inv, FreeGroup.lift_apply_of]

private lemma freeGroup_lift_g1 {A : Type*} [Group A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk [g1]) = f 1 := by
  change FreeGroup.lift f (FreeGroup.of (1 : Fin 2)) = f 1
  exact FreeGroup.lift_apply_of

private lemma freeGroup_lift_repeatWord_g0 {A : Type*} [Group A] (f : Fin 2 → A) (k : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (repeatWord [g0] k)) = (f 0) ^ k := by
  induction k with
  | zero => simp [repeatWord, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ k ih =>
    rw [repeatWord, freeGroup_lift_append, ih, freeGroup_lift_g0, pow_succ']

private lemma freeGroup_lift_repeatWord_G0 {A : Type*} [Group A] (f : Fin 2 → A) (k : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (repeatWord [G0] k)) = (f 0)⁻¹ ^ k := by
  induction k with
  | zero => simp [repeatWord, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ k ih =>
    rw [repeatWord, freeGroup_lift_append, ih, freeGroup_lift_G0, pow_succ']

private lemma freeGroup_lift_ivanovPosRel {A : Type*} [CommGroup A] (f : Fin 2 → A) (m : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (ivanovPosRel m)) = (f 0) ^ (m * (m + 1) / 2) * (f 1) ^ m := by
  induction m with
  | zero => simp [ivanovPosRel, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ m ih =>
    have hstep : ivanovPosRel (m + 1) =
        ivanovPosRel m ++ (repeatWord [g0] (m + 1) ++ [g1]) := by
      simp [ivanovPosRel, List.range_succ]
    rw [hstep, freeGroup_lift_append, freeGroup_lift_append, ih, freeGroup_lift_repeatWord_g0,
      freeGroup_lift_g1]
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [mul_mul_mul_comm, ← pow_add, ← pow_succ, htri]

private lemma freeGroup_lift_ivanovNegRel {A : Type*} [CommGroup A] (f : Fin 2 → A) (m : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (ivanovNegRel m)) =
      (f 0)⁻¹ ^ (m * (m + 1) / 2) * (f 1) ^ m := by
  induction m with
  | zero => simp [ivanovNegRel, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ m ih =>
    have hstep : ivanovNegRel (m + 1) =
        ivanovNegRel m ++ (repeatWord [G0] (m + 1) ++ [g1]) := by
      simp [ivanovNegRel, List.range_succ]
    rw [hstep, freeGroup_lift_append, freeGroup_lift_append, ih, freeGroup_lift_repeatWord_G0,
      freeGroup_lift_g1]
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [mul_mul_mul_comm, ← pow_add, ← pow_succ, htri]

/-- Universal property of `IvanovGroup m` into a commutative group `A`. -/
private def ivanovToCommGroup {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (hpos : a ^ (m * (m + 1) / 2) * b ^ m = 1)
    (hneg : a⁻¹ ^ (m * (m + 1) / 2) * b ^ m = 1) :
    IvanovGroup m →* A :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i.1 = 0 then a else b) (by
    intro r hr
    rcases hr with ⟨w, hw, rfl⟩
    simp only [ivanovRels, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [freeGroup_lift_ivanovPosRel]
      simpa using hpos
    · rw [freeGroup_lift_ivanovNegRel]
      simpa using hneg)

private lemma ivanovToCommGroup_of0 {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (hpos : a ^ (m * (m + 1) / 2) * b ^ m = 1)
    (hneg : a⁻¹ ^ (m * (m + 1) / 2) * b ^ m = 1) :
    ivanovToCommGroup m a b hpos hneg (PresentedGroup.of (0 : Fin 2)) = a := by
  simp [ivanovToCommGroup]

private lemma ivanovToCommGroup_of1 {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (hpos : a ^ (m * (m + 1) / 2) * b ^ m = 1)
    (hneg : a⁻¹ ^ (m * (m + 1) / 2) * b ^ m = 1) :
    ivanovToCommGroup m a b hpos hneg (PresentedGroup.of (1 : Fin 2)) = b := by
  simp [ivanovToCommGroup]

private lemma ivanovAb_rel_pos (m : ℕ) :
    (Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))) ^
        (m * (m + 1) / 2) *
      (Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))) ^ m =
      1 := by
  let φ : FreeGroup (Fin 2) →* Abelianization (IvanovGroup m) :=
    (Abelianization.of (G := IvanovGroup m)).comp (PresentedGroup.mk (relSet (ivanovRels m)))
  have h1 : φ = FreeGroup.lift (fun i : Fin 2 ↦
      Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) i)) := by
    ext i; rfl
  have hrel : FreeGroup.mk (ivanovPosRel m) ∈ relSet (ivanovRels m) :=
    ⟨ivanovPosRel m, by simp [ivanovRels], rfl⟩
  have hzero : φ (FreeGroup.mk (ivanovPosRel m)) = 1 := by
    change Abelianization.of (PresentedGroup.mk (relSet (ivanovRels m))
      (FreeGroup.mk (ivanovPosRel m))) = 1
    have : PresentedGroup.mk (relSet (ivanovRels m)) (FreeGroup.mk (ivanovPosRel m)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
    rw [this, map_one]
  rw [h1, freeGroup_lift_ivanovPosRel] at hzero
  exact hzero

private lemma ivanovAb_rel_neg (m : ℕ) :
    (Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2)))⁻¹ ^
        (m * (m + 1) / 2) *
      (Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))) ^ m =
      1 := by
  let φ : FreeGroup (Fin 2) →* Abelianization (IvanovGroup m) :=
    (Abelianization.of (G := IvanovGroup m)).comp (PresentedGroup.mk (relSet (ivanovRels m)))
  have h1 : φ = FreeGroup.lift (fun i : Fin 2 ↦
      Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) i)) := by
    ext i; rfl
  have hrel : FreeGroup.mk (ivanovNegRel m) ∈ relSet (ivanovRels m) :=
    ⟨ivanovNegRel m, by simp [ivanovRels], rfl⟩
  have hzero : φ (FreeGroup.mk (ivanovNegRel m)) = 1 := by
    change Abelianization.of (PresentedGroup.mk (relSet (ivanovRels m))
      (FreeGroup.mk (ivanovNegRel m))) = 1
    have : PresentedGroup.mk (relSet (ivanovRels m)) (FreeGroup.mk (ivanovNegRel m)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
    rw [this, map_one]
  rw [h1, freeGroup_lift_ivanovNegRel] at hzero
  exact hzero

private lemma ivanovAb_ext {A : Type*} [CommGroup A] {m : ℕ}
    {f g : Abelianization (IvanovGroup m) →* A}
    (h0 : f (Abelianization.of (PresentedGroup.of (0 : Fin 2))) =
      g (Abelianization.of (PresentedGroup.of (0 : Fin 2))))
    (h1 : f (Abelianization.of (PresentedGroup.of (1 : Fin 2))) =
      g (Abelianization.of (PresentedGroup.of (1 : Fin 2)))) :
    f = g := by
  apply Abelianization.hom_ext
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Construct a `ZMod a →+ Additive A` from `x : A` with `x ^ a = 1`. -/
private def zmodAddHom {A : Type*} [CommGroup A] (a : ℕ) (x : A) (hx : x ^ a = 1) :
    ZMod a →+ Additive A :=
  ZMod.lift a
    ⟨{ toFun := fun z : ℤ ↦ Additive.ofMul (x ^ z)
       map_zero' := by simp
       map_add' := fun z₁ z₂ ↦ by simp [zpow_add] },
     by
       change Additive.ofMul (x ^ (a : ℤ)) = Additive.ofMul (1 : A)
       rw [zpow_natCast, hx]⟩

private lemma zmodAddHom_coe {A : Type*} [CommGroup A] (a : ℕ) (x : A) (hx : x ^ a = 1) (c : ℤ) :
    Additive.toMul (zmodAddHom a x hx (c : ZMod a)) = x ^ c := by
  simp [zmodAddHom, ZMod.lift_coe]

/-- Construct `Multiplicative (ZMod a × ZMod b) →* A` from `x ^ a = 1` and `y ^ b = 1`. -/
private def zmodProdHom {A : Type*} [CommGroup A] (a b : ℕ) (x y : A)
    (hx : x ^ a = 1) (hy : y ^ b = 1) :
    Multiplicative (ZMod a × ZMod b) →* A where
  toFun p :=
    Additive.toMul (zmodAddHom a x hx (Multiplicative.toAdd p).1) *
      Additive.toMul (zmodAddHom b y hy (Multiplicative.toAdd p).2)
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, map_add, toMul_add]
    ac_rfl

private lemma zmodProdHom_apply_int {A : Type*} [CommGroup A] (a b : ℕ) (x y : A)
    (hx : x ^ a = 1) (hy : y ^ b = 1) (c d : ℤ) :
    zmodProdHom a b x y hx hy (Multiplicative.ofAdd ((c : ZMod a), (d : ZMod b))) =
      x ^ c * y ^ d := by
  simp only [zmodProdHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zmodAddHom_coe]

private def mulEquivOfHoms {G H : Type*} [Group G] [Group H]
    (toF : G →* H) (invF : H →* G)
    (hl : invF.comp toF = MonoidHom.id G) (hr : toF.comp invF = MonoidHom.id H) :
    G ≃* H where
  toFun := toF
  invFun := invF
  left_inv x := DFunLike.congr_fun hl x
  right_inv y := DFunLike.congr_fun hr y
  map_mul' := toF.map_mul

/-! ### Section 2: Exact abelianization for odd and even `m` -/

private def ivanovAbEquivOdd (m : ℕ) (hm : Odd m) :
    Abelianization (IvanovGroup m) ≃* Multiplicative (ZMod m × ZMod (m * (m + 1))) := by
  let k : ℕ := (m + 1) / 2
  have hk2 : 2 * k = m + 1 := by obtain ⟨t, rfl⟩ := hm; dsimp [k]; omega
  have hT : m * (m + 1) / 2 = m * k := by
    rw [← hk2, show m * (2 * k) = 2 * (m * k) by ring, Nat.mul_div_cancel_left _ (by decide)]
  let a : Multiplicative (ZMod m × ZMod (m * (m + 1))) :=
    Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod (m * (m + 1))))
  let b : Multiplicative (ZMod m × ZMod (m * (m + 1))) :=
    Multiplicative.ofAdd ((1 : ZMod m), (-(k : ℤ) : ZMod (m * (m + 1))))
  have hpos : a ^ (m * (m + 1) / 2) * b ^ m = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_add, Prod.smul_fst,
        Prod.fst_zero, smul_zero, zero_add]
      simp [nsmul_eq_mul]
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero]
      simp only [nsmul_eq_mul, mul_one, Int.cast_natCast, mul_neg, Nat.cast_mul]
      ring
  have hneg : a⁻¹ ^ (m * (m + 1) / 2) * b ^ m = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, Prod.fst_add,
        Prod.smul_fst, Prod.fst_neg, Prod.fst_zero, neg_zero, smul_zero, zero_add]
      simp [nsmul_eq_mul]
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, Prod.snd_add,
        Prod.smul_snd, Prod.snd_neg, Prod.snd_zero]
      simp only [nsmul_eq_mul, mul_neg, mul_one, Int.cast_natCast, Nat.cast_mul]
      have hcast : (m * k : ZMod (m * (m + 1))) + (m * k : ZMod (m * (m + 1))) = 0 := by
        have hnat : (m * k + m * k : ℕ) = m * (m + 1) := by rw [← hk2]; ring
        have h0 : ((m * k + m * k : ℕ) : ZMod (m * (m + 1))) = 0 := by
          rw [hnat, ZMod.natCast_self]
        push_cast at h0
        exact h0
      calc
        -((m : ZMod (m * (m + 1))) * (k : ZMod (m * (m + 1)))) +
            -((m : ZMod (m * (m + 1))) * (k : ZMod (m * (m + 1)))) =
          -(((m : ZMod (m * (m + 1))) * (k : ZMod (m * (m + 1)))) +
            ((m : ZMod (m * (m + 1))) * (k : ZMod (m * (m + 1))))) := by ring
        _ = 0 := by rw [hcast, neg_zero]
  let toF : Abelianization (IvanovGroup m) →* Multiplicative (ZMod m × ZMod (m * (m + 1))) :=
    Abelianization.lift (ivanovToCommGroup m a b hpos hneg)
  let u := Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))
  let s := Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))
  have hrel_pos : u ^ (m * k) * s ^ m = 1 := by rw [← hT]; exact ivanovAb_rel_pos m
  have hrel_neg : u⁻¹ ^ (m * k) * s ^ m = 1 := by rw [← hT]; exact ivanovAb_rel_neg m
  let v := u ^ k * s
  have hv_ord : v ^ m = 1 := by
    dsimp [v]
    rw [mul_pow, ← pow_mul, mul_comm k m]
    exact hrel_pos
  have hu_ord : u ^ (m * (m + 1)) = 1 := by
    have h1 : m * (m + 1) = m * k + m * k := by rw [← hk2]; ring
    rw [h1, pow_add]
    have h2 : u ^ (m * k) = (s ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hrel_pos
    have h3 : u⁻¹ ^ (m * k) = (s ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hrel_neg
    have h4 : u ^ (m * k) * u ^ (m * k) = u ^ (m * k) * (u⁻¹ ^ (m * k))⁻¹ := by
      rw [inv_pow, inv_inv]
    rw [h4, h2, h3, mul_inv_cancel]
  let invF : Multiplicative (ZMod m × ZMod (m * (m + 1))) →* Abelianization (IvanovGroup m) :=
    zmodProdHom m (m * (m + 1)) v u hv_ord hu_ord
  refine mulEquivOfHoms toF invF ?_ ?_
  · apply ivanovAb_ext
    · change invF (toF u) = u
      have htu : toF u = a := by simp [toF, u, ivanovToCommGroup_of0]
      rw [htu]
      have ha_eq : a = Multiplicative.ofAdd
          (((0 : ℤ) : ZMod m), ((1 : ℤ) : ZMod (m * (m + 1)))) := by simp [a]
      rw [ha_eq]
      simpa [invF] using zmodProdHom_apply_int m (m * (m + 1)) v u hv_ord hu_ord 0 1
    · change invF (toF s) = s
      have hts : toF s = b := by simp [toF, s, ivanovToCommGroup_of1]
      rw [hts]
      have hb_eq : b = Multiplicative.ofAdd
          (((1 : ℤ) : ZMod m), ((-(k : ℤ) : ℤ) : ZMod (m * (m + 1)))) := by simp [b]
      rw [hb_eq]
      have h1 := zmodProdHom_apply_int m (m * (m + 1)) v u hv_ord hu_ord 1 (-(k : ℤ))
      change invF _ = s
      rw [show invF _ = v ^ (1 : ℤ) * u ^ (-(k : ℤ)) from h1, zpow_one, zpow_neg, zpow_natCast]
      dsimp [v]
      rw [mul_comm (u ^ k) s, mul_assoc, mul_inv_cancel, mul_one]
  · apply MonoidHom.ext
    intro p
    rcases hp : Multiplicative.toAdd p with ⟨x, y⟩
    have hp_eq : p = Multiplicative.ofAdd (x, y) := by rw [← hp]; rfl
    rw [hp_eq]
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective y
    change toF (invF (Multiplicative.ofAdd ((c : ZMod m), (d : ZMod (m * (m + 1)))))) =
      Multiplicative.ofAdd ((c : ZMod m), (d : ZMod (m * (m + 1))))
    rw [show invF (Multiplicative.ofAdd ((c : ZMod m), (d : ZMod (m * (m + 1))))) =
      v ^ c * u ^ d from zmodProdHom_apply_int m (m * (m + 1)) v u hv_ord hu_ord c d]
    have htu : toF u = a := by simp [toF, u, ivanovToCommGroup_of0]
    have hts : toF s = b := by simp [toF, s, ivanovToCommGroup_of1]
    have htv : toF v = Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod (m * (m + 1)))) := by
      dsimp [v]
      rw [map_mul, map_pow, htu, hts]
      apply Multiplicative.toAdd.injective
      apply Prod.ext <;> simp [a, b]
    rw [map_mul, map_zpow, map_zpow, htv, htu]
    apply Multiplicative.toAdd.injective
    apply Prod.ext <;> simp [a]

private def ivanovAbEquivEven (m : ℕ) (hm : Even m) :
    Abelianization (IvanovGroup m) ≃* Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 1))) := by
  let h : ℕ := m / 2
  have hh2 : 2 * h = m := by obtain ⟨t, rfl⟩ := hm; dsimp [h]; omega
  have hT : m * (m + 1) / 2 = h * (m + 1) := by
    rw [← hh2, show 2 * h * (2 * h + 1) = 2 * (h * (2 * h + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  let a : Multiplicative (ZMod h × ZMod (2 * m * (m + 1))) :=
    Multiplicative.ofAdd ((1 : ZMod h), (-2 : ZMod (2 * m * (m + 1))))
  let b : Multiplicative (ZMod h × ZMod (2 * m * (m + 1))) :=
    Multiplicative.ofAdd ((0 : ZMod h), ((m + 1 : ℕ) : ZMod (2 * m * (m + 1))))
  have hpos : a ^ (m * (m + 1) / 2) * b ^ m = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_add, Prod.smul_fst,
        Prod.fst_zero]
      simp [nsmul_eq_mul]
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_add, Prod.smul_snd,
        Prod.snd_zero]
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm_eq : (m : ZMod (2 * m * (m + 1))) = 2 * (h : ZMod (2 * m * (m + 1))) := by
        have := congrArg (Nat.cast (R := ZMod (2 * m * (m + 1)))) hh2.symm
        simpa [Nat.cast_mul] using this
      rw [hm_eq]; ring
  have hneg : a⁻¹ ^ (m * (m + 1) / 2) * b ^ m = 1 := by
    rw [hT]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, Prod.fst_add,
        Prod.smul_fst, Prod.fst_neg, Prod.fst_zero]
      simp [nsmul_eq_mul]
    · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, Prod.snd_add,
        Prod.smul_snd, Prod.snd_neg, Prod.snd_zero]
      simp only [nsmul_eq_mul, neg_neg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm_eq : (m : ZMod (2 * m * (m + 1))) = 2 * (h : ZMod (2 * m * (m + 1))) := by
        have := congrArg (Nat.cast (R := ZMod (2 * m * (m + 1)))) hh2.symm
        simpa [Nat.cast_mul] using this
      have h0 : ((2 * m * (m + 1) : ℕ) : ZMod (2 * m * (m + 1))) = 0 := ZMod.natCast_self _
      push_cast at h0
      calc
        (h : ZMod (2 * m * (m + 1))) * ((m : ZMod (2 * m * (m + 1))) + 1) * 2 +
            (m : ZMod (2 * m * (m + 1))) * ((m : ZMod (2 * m * (m + 1))) + 1) =
          (2 * (h : ZMod (2 * m * (m + 1))) + (m : ZMod (2 * m * (m + 1)))) *
            ((m : ZMod (2 * m * (m + 1))) + 1) := by ring
        _ = 2 * (m : ZMod (2 * m * (m + 1))) * ((m : ZMod (2 * m * (m + 1))) + 1) := by
          rw [← hm_eq]; ring
        _ = 0 := h0
  let toF : Abelianization (IvanovGroup m) →* Multiplicative (ZMod h × ZMod (2 * m * (m + 1))) :=
    Abelianization.lift (ivanovToCommGroup m a b hpos hneg)
  let u := Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))
  let s := Abelianization.of (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))
  have hrel_pos : u ^ (h * (m + 1)) * s ^ m = 1 := by rw [← hT]; exact ivanovAb_rel_pos m
  have hrel_neg : u⁻¹ ^ (h * (m + 1)) * s ^ m = 1 := by rw [← hT]; exact ivanovAb_rel_neg m
  let v := u ^ (m + 1) * s ^ 2
  let w := u ^ h * s
  have hv_ord : v ^ h = 1 := by
    dsimp [v]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m + 1) h, hh2]
    exact hrel_pos
  have hs_ord : s ^ (2 * m) = 1 := by
    have hmul : (u ^ (h * (m + 1)) * s ^ m) * (u⁻¹ ^ (h * (m + 1)) * s ^ m) = 1 := by
      rw [hrel_pos, hrel_neg, mul_one]
    have hcancel : (u ^ (h * (m + 1)) * s ^ m) * (u⁻¹ ^ (h * (m + 1)) * s ^ m) = s ^ (2 * m) := by
      rw [two_mul, pow_add, inv_pow,
        show u ^ (h * (m + 1)) * s ^ m * ((u ^ (h * (m + 1)))⁻¹ * s ^ m) =
          (u ^ (h * (m + 1)) * (u ^ (h * (m + 1)))⁻¹) * (s ^ m * s ^ m) by ac_rfl,
        mul_inv_cancel, one_mul]
    exact hcancel.symm.trans hmul
  have hu_ord : u ^ (m * (m + 1)) = 1 := by
    have h2 : u ^ (h * (m + 1)) = (s ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hrel_pos
    have h3 : u⁻¹ ^ (h * (m + 1)) = (s ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hrel_neg
    have h1 : m * (m + 1) = h * (m + 1) + h * (m + 1) := by rw [← hh2]; ring
    rw [h1, pow_add]
    have h4 : u ^ (h * (m + 1)) * u ^ (h * (m + 1)) =
        u ^ (h * (m + 1)) * (u⁻¹ ^ (h * (m + 1)))⁻¹ := by
      rw [inv_pow, inv_inv]
    rw [h4, h2, h3, mul_inv_cancel]
  have hw_ord : w ^ (2 * m * (m + 1)) = 1 := by
    dsimp [w]
    rw [mul_pow, ← pow_mul]
    have h1 : h * (2 * m * (m + 1)) = (m * (m + 1)) * (2 * h) := by ring
    have h2 : 2 * m * (m + 1) = (2 * m) * (m + 1) := by ring
    rw [h1, pow_mul, hu_ord, one_pow, one_mul, h2, pow_mul, hs_ord, one_pow]
  let invF : Multiplicative (ZMod h × ZMod (2 * m * (m + 1))) →* Abelianization (IvanovGroup m) :=
    zmodProdHom h (2 * m * (m + 1)) v w hv_ord hw_ord
  refine mulEquivOfHoms toF invF ?_ ?_
  · apply ivanovAb_ext
    · change invF (toF u) = u
      have htu : toF u = a := by simp [toF, u, ivanovToCommGroup_of0]
      rw [htu]
      have h1 := zmodProdHom_apply_int h (2 * m * (m + 1)) v w hv_ord hw_ord 1 (-2)
      have ha_eq : a = Multiplicative.ofAdd
          (((1 : ℤ) : ZMod h), ((-2 : ℤ) : ZMod (2 * m * (m + 1)))) := by simp [a]
      rw [ha_eq, show invF _ = v ^ (1 : ℤ) * w ^ (-2 : ℤ) from h1]
      dsimp [v, w]
      rw [zpow_one, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        mul_pow, ← pow_mul, mul_comm h 2, hh2, mul_inv_rev]
      rw [show (u ^ (m + 1) * s ^ 2) * ((s ^ 2)⁻¹ * (u ^ m)⁻¹) =
        u ^ m * u * (u ^ m)⁻¹ * (s ^ 2 * (s ^ 2)⁻¹) by rw [pow_succ]; ac_rfl]
      rw [mul_inv_cancel, mul_one, mul_comm (u ^ m) u, mul_assoc, mul_inv_cancel, mul_one]
    · change invF (toF s) = s
      have hts : toF s = b := by simp [toF, s, ivanovToCommGroup_of1]
      rw [hts]
      have h1 := zmodProdHom_apply_int h (2 * m * (m + 1)) v w hv_ord hw_ord 0 (m + 1 : ℕ)
      have hb_eq : b = Multiplicative.ofAdd
          (((0 : ℤ) : ZMod h), (((m + 1 : ℕ) : ℤ) : ZMod (2 * m * (m + 1)))) := by simp [b]
      rw [hb_eq, show invF _ = v ^ (0 : ℤ) * w ^ ((m + 1 : ℕ) : ℤ) from h1]
      rw [zpow_zero, one_mul, zpow_natCast]
      dsimp [w]
      rw [mul_pow, ← pow_mul, pow_succ, ← mul_assoc, hrel_pos, one_mul]
  · apply MonoidHom.ext
    intro p
    rcases hp : Multiplicative.toAdd p with ⟨x, y⟩
    have hp_eq : p = Multiplicative.ofAdd (x, y) := by rw [← hp]; rfl
    rw [hp_eq]
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective y
    change toF (invF (Multiplicative.ofAdd ((c : ZMod h), (d : ZMod (2 * m * (m + 1)))))) =
      Multiplicative.ofAdd ((c : ZMod h), (d : ZMod (2 * m * (m + 1))))
    rw [show invF (Multiplicative.ofAdd ((c : ZMod h), (d : ZMod (2 * m * (m + 1))))) =
      v ^ c * w ^ d from zmodProdHom_apply_int h (2 * m * (m + 1)) v w hv_ord hw_ord c d]
    have htu : toF u = a := by simp [toF, u, ivanovToCommGroup_of0]
    have hts : toF s = b := by simp [toF, s, ivanovToCommGroup_of1]
    have htv : toF v = Multiplicative.ofAdd ((1 : ZMod h), (0 : ZMod (2 * m * (m + 1)))) := by
      dsimp [v]
      rw [map_mul, map_pow, map_pow, htu, hts]
      apply Multiplicative.toAdd.injective
      apply Prod.ext
      · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, Prod.fst_add, Prod.smul_fst]
        simp only [nsmul_eq_mul, mul_one, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
        have hm0 : (m : ZMod h) = 0 := by rw [← hh2]; push_cast; simp
        rw [hm0, zero_add]
      · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, Prod.snd_add, Prod.smul_snd]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    have htw : toF w = Multiplicative.ofAdd ((0 : ZMod h), (1 : ZMod (2 * m * (m + 1)))) := by
      dsimp [w]
      rw [map_mul, map_pow, htu, hts]
      apply Multiplicative.toAdd.injective
      apply Prod.ext
      · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, Prod.fst_add, Prod.smul_fst]
        simp [nsmul_eq_mul]
      · simp only [a, b, toAdd_mul, toAdd_pow, toAdd_ofAdd, Prod.snd_add, Prod.smul_snd]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hm_eq : (m : ZMod (2 * m * (m + 1))) = 2 * (h : ZMod (2 * m * (m + 1))) := by
          have := congrArg (Nat.cast (R := ZMod (2 * m * (m + 1)))) hh2.symm
          simpa [Nat.cast_mul] using this
        rw [hm_eq]; ring
    rw [map_mul, map_zpow, map_zpow, htv, htw]
    apply Multiplicative.toAdd.injective
    apply Prod.ext <;> simp

/-! ### Section 3: Cardinality, generator nontriviality, and Headline 6 -/

public lemma ivanovGroup_gens_ne_one {m : ℕ} (hm : 2 ≤ m) :
    PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2) ≠ 1 ∧
    PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2) ≠ 1 := by
  rcases Nat.even_or_odd m with hev | hodd
  · let e := ivanovAbEquivEven m hev
    have hmod_gt : 2 < 2 * m * (m + 1) := by nlinarith
    have hmp1_lt : m + 1 < 2 * m * (m + 1) := by nlinarith
    have h0 : e (Abelianization.of
        (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))) =
        Multiplicative.ofAdd ((1 : ZMod (m / 2)), (-2 : ZMod (2 * m * (m + 1)))) := by
      simp [e, ivanovAbEquivEven, mulEquivOfHoms, ivanovToCommGroup_of0]
    have h1 : e (Abelianization.of
        (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))) =
        Multiplicative.ofAdd ((0 : ZMod (m / 2)), ((m + 1 : ℕ) : ZMod (2 * m * (m + 1)))) := by
      simp [e, ivanovAbEquivEven, mulEquivOfHoms, ivanovToCommGroup_of1]
    constructor
    · intro hu
      have htriv : e (Abelianization.of
          (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))) = 1 := by
        rw [hu, map_one, map_one]
      rw [h0] at htriv
      have hsnd : (-2 : ZMod (2 * m * (m + 1))) = 0 :=
        congrArg (fun p ↦ (Multiplicative.toAdd p).2) htriv
      have htwo : ((2 : ℕ) : ZMod (2 * m * (m + 1))) = 0 := by
        have := neg_eq_zero.mp hsnd; simpa using this
      have hdvd : (2 * m * (m + 1)) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * m * (m + 1))).mp htwo
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    · intro hs
      have htriv : e (Abelianization.of
          (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))) = 1 := by
        rw [hs, map_one, map_one]
      rw [h1] at htriv
      have hsnd : ((m + 1 : ℕ) : ZMod (2 * m * (m + 1))) = 0 :=
        congrArg (fun p ↦ (Multiplicative.toAdd p).2) htriv
      have hdvd : (2 * m * (m + 1)) ∣ (m + 1) :=
        (ZMod.natCast_eq_zero_iff (m + 1) (2 * m * (m + 1))).mp hsnd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  · let e := ivanovAbEquivOdd m hodd
    have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hodd; omega
    have h0 : e (Abelianization.of
        (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))) =
        Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod (m * (m + 1)))) := by
      simp [e, ivanovAbEquivOdd, mulEquivOfHoms, ivanovToCommGroup_of0]
    have h1 : e (Abelianization.of
        (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))) =
        Multiplicative.ofAdd ((1 : ZMod m), (-((m + 1) / 2 : ℤ) : ZMod (m * (m + 1)))) := by
      simp [e, ivanovAbEquivOdd, mulEquivOfHoms, ivanovToCommGroup_of1]
    constructor
    · intro hu
      have htriv : e (Abelianization.of
          (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))) = 1 := by
        rw [hu, map_one, map_one]
      rw [h0] at htriv
      have hsnd : ((1 : ℕ) : ZMod (m * (m + 1))) = 0 := by
        simpa using congrArg (fun p ↦ (Multiplicative.toAdd p).2) htriv
      have hdvd := (ZMod.natCast_eq_zero_iff 1 (m * (m + 1))).mp hsnd
      have := Nat.le_of_dvd (by decide) hdvd
      nlinarith
    · intro hs
      have htriv : e (Abelianization.of
          (PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2))) = 1 := by
        rw [hs, map_one, map_one]
      rw [h1] at htriv
      have hfst : ((1 : ℕ) : ZMod m) = 0 := by
        simpa using congrArg (fun p ↦ (Multiplicative.toAdd p).1) htriv
      have hdvd := (ZMod.natCast_eq_zero_iff 1 m).mp hfst
      have := Nat.le_of_dvd (by decide) hdvd
      omega

/-- Headline 6: exact abelianization, finiteness, cardinality `m²(m+1)`, trivial `Hom(-, ℤ)`,
pairwise non-isomorphism, and concrete `H₁` for `G₂₀` and `G₂₈`. -/
public theorem ivanovGroup_abelianization_and_infinite_nonIsomorphic :
    (∀ m : ℕ, 1 ≤ m →
      (Odd m →
        Nonempty (Abelianization (IvanovGroup m) ≃*
          Multiplicative (ZMod m × ZMod (m * (m + 1))))) ∧
      (Even m →
        Nonempty (Abelianization (IvanovGroup m) ≃*
          Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 1))))) ∧
      Finite (Abelianization (IvanovGroup m)) ∧
      Nat.card (Abelianization (IvanovGroup m)) = m ^ 2 * (m + 1) ∧
      (∀ φ : IvanovGroup m →* Multiplicative ℤ, φ = 1)) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≠ m₂ →
      IsEmpty (IvanovGroup m₁ ≃* IvanovGroup m₂)) ∧
    Nonempty (Abelianization IvanovGroup20 ≃* Multiplicative (ZMod 10 × ZMod 840)) ∧
    Nonempty (Abelianization IvanovGroup28 ≃* Multiplicative (ZMod 14 × ZMod 1624)) := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      (Odd m →
        Nonempty (Abelianization (IvanovGroup m) ≃*
          Multiplicative (ZMod m × ZMod (m * (m + 1))))) ∧
      (Even m →
        Nonempty (Abelianization (IvanovGroup m) ≃*
          Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 1))))) ∧
      Finite (Abelianization (IvanovGroup m)) ∧
      Nat.card (Abelianization (IvanovGroup m)) = m ^ 2 * (m + 1) ∧
      (∀ φ : IvanovGroup m →* Multiplicative ℤ, φ = 1) := by
    intro m hm
    have hfin_card : Finite (Abelianization (IvanovGroup m)) ∧
        Nat.card (Abelianization (IvanovGroup m)) = m ^ 2 * (m + 1) := by
      rcases Nat.even_or_odd m with hev | hodd
      · have hpos1 : 0 < m / 2 := by obtain ⟨t, rfl⟩ := hev; omega
        have hpos2 : 0 < 2 * m * (m + 1) := by positivity
        have : NeZero (m / 2) := ⟨by omega⟩
        have : NeZero (2 * m * (m + 1)) := ⟨by omega⟩
        let e := ivanovAbEquivEven m hev
        refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_⟩
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
        simp only [Fintype.card_of_bijective Multiplicative.toAdd.bijective,
          Fintype.card_prod, ZMod.card]
        obtain ⟨t, rfl⟩ := hev
        have hdiv : (t + t) / 2 = t := by omega
        rw [hdiv]; ring
      · have hpos1 : 0 < m := by omega
        have hpos2 : 0 < m * (m + 1) := by positivity
        have : NeZero m := ⟨by omega⟩
        have : NeZero (m * (m + 1)) := ⟨by omega⟩
        let e := ivanovAbEquivOdd m hodd
        refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_⟩
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
        simp only [Fintype.card_of_bijective Multiplicative.toAdd.bijective,
          Fintype.card_prod, ZMod.card]
        ring
    refine ⟨fun hodd ↦ ⟨ivanovAbEquivOdd m hodd⟩,
      fun hev ↦ ⟨ivanovAbEquivEven m hev⟩,
      hfin_card.1, hfin_card.2, ?_⟩
    intro φ
    have : Finite (Abelianization (IvanovGroup m)) := hfin_card.1
    apply MonoidHom.ext
    intro x
    let ψ : Abelianization (IvanovGroup m) →* Multiplicative ℤ := Abelianization.lift φ
    have hfx : φ x = ψ (Abelianization.of x) := by simp [ψ]
    rw [hfx, MonoidHom.one_apply]
    have hord : 0 < orderOf (Abelianization.of x) := orderOf_pos (Abelianization.of x)
    have hpow : (ψ (Abelianization.of x)) ^ orderOf (Abelianization.of x) = 1 := by
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    have hadd : (orderOf (Abelianization.of x) : ℤ) *
        Multiplicative.toAdd (ψ (Abelianization.of x)) = 0 := by
      have h1 := congrArg Multiplicative.toAdd hpow
      simpa [nsmul_eq_mul] using h1
    have hzero : Multiplicative.toAdd (ψ (Abelianization.of x)) = 0 := by
      rcases mul_eq_zero.mp hadd with hne | hz
      · omega
      · exact hz
    exact Multiplicative.toAdd.injective (by simpa using hzero)
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro m₁ m₂ hm₁ hm₂ hne
    refine ⟨fun e ↦ hne ?_⟩
    let eAb : Abelianization (IvanovGroup m₁) ≃* Abelianization (IvanovGroup m₂) :=
      mulEquivOfHoms (Abelianization.map e.toMonoidHom) (Abelianization.map e.symm.toMonoidHom)
        (by apply Abelianization.hom_ext; apply MonoidHom.ext; intro x; simp)
        (by apply Abelianization.hom_ext; apply MonoidHom.ext; intro x; simp)
    have hcard : Nat.card (Abelianization (IvanovGroup m₁)) =
        Nat.card (Abelianization (IvanovGroup m₂)) := Nat.card_congr eAb.toEquiv
    rw [(hmain m₁ hm₁).2.2.2.1, (hmain m₂ hm₂).2.2.2.1] at hcard
    have hmono : ∀ a b : ℕ, a < b → a ^ 2 * (a + 1) < b ^ 2 * (b + 1) := fun a b hab ↦ by
      have h1 : a ^ 2 < b ^ 2 := by nlinarith
      have h2 : a + 1 < b + 1 := by omega
      nlinarith
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd hcard (ne_of_lt (hmono m₁ m₂ hlt))
    · rfl
    · exact absurd hcard.symm (ne_of_lt (hmono m₂ m₁ hgt))
  · exact ⟨ivanovAbEquivEven 20 ⟨10, rfl⟩⟩
  · exact ⟨ivanovAbEquivEven 28 ⟨14, rfl⟩⟩

end Ivanov.Proof
