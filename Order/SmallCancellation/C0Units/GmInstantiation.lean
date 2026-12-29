/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.C0Units.TwoCycleRigidity
public import Order.SmallCancellation.C0Units.PieceBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Instantiation on `G_m`, Sharpness at `m = 2`, and Half-Girth Support Barrier

This module proves Headlines 5 and 6 of `C0Units2/Statement.lean`:

1. `gm_weightedC7_and_allTranslates_no_unit_sharp_at_two`:
   * Weighted `C'_{sWeight}(1/6)` with weighted girth `m` for all `m ≥ 7`.
   * Classical `C'(1/6)` with girth `m(m + 3)/2` for all `m ≥ 20`.
   * All-domain, all-translate nonexistence of zero divisors and nontrivial units on
     `(g A_m, B_m h)` for all `m ≥ 3`, by instantiating `TwoCycleRigidity`.
   * Exact sharpness at `m = 2`: explicit 5-term units `α * β = single g₀ 1` on `(A_2, B_2)` in
     both `(ZMod 2)[Gm2]` (characteristic `2`) and `ℂ[Gm2]` (characteristic `0`).
2. `gm_twoSidedUnitSupport_diameterBarrier`:
   * For every `m ≥ 2`, the Strojnowski difference sets `X_m = A_m⁻¹ * A_m` and
     `Y_m = B_m * B_m⁻¹` contain `1`, have zero unique products in both `X_m * Y_m` and
     `Y_m * X_m`, and lie inside both `B_{sWeight}(m / 2)` and `B(m(m + 3) / 4)`.
   * For every `λ > 0`, some `G_m` (`m ≥ 20`) satisfies classical `C'(λ)` and admits such a
     two-sided unit support inside the half-girth word ball `B(m(m + 3) / 4)`.
-/

@[expose] public section

namespace C0Units2.GmInstantiation

open C0Units2 C0Units2.VK Classify Ivanov Ivanov.Proof Finset MonoidAlgebra

/-! ### Section 1: Two-cycle block structure and separation on `G_m` -/

private def gmU (m : ℕ) : PresGroup (gmRels m) := evalWord (gmRels m) [g0]
private def gmS (m : ℕ) : PresGroup (gmRels m) := evalWord (gmRels m) [g1]
private def gmP (m : ℕ) (i : ZMod m) : ℕ := i.val + 1
private def gmQ (m : ℕ) (j : ZMod m) : ℕ := j.val + 1
private def gmX (m : ℕ) (i : ZMod m) : PresGroup (gmRels m) :=
  evalWord (gmRels m) (gmPrefixWord i.val)
private def gmY (m : ℕ) (j : ZMod m) : PresGroup (gmRels m) :=
  evalWord (gmRels m) (gmSuffixWord j.val)

private lemma evalWord_rel_mem {n : ℕ} {R : List (Word n)} {r : Word n} (hr : r ∈ R) :
    evalWord R r = 1 :=
  (QuotientGroup.eq_one_iff (FreeGroup.mk r)).mpr
    (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

private lemma gmPrefixWord_succ (k : ℕ) :
    gmPrefixWord (k + 1) = gmPrefixWord k ++ (repeatWord [g0] (k + 1) ++ [g1]) := by
  unfold gmPrefixWord posRelWord
  rw [List.range_succ, List.map_append, List.flatMap_append]
  simp

private lemma gmNegPrefix_succ (k : ℕ) :
    negRelWord [g0] [g1] ((List.range (k + 1)).map (· + 1)) =
      negRelWord [g0] [g1] ((List.range k).map (· + 1)) ++
        (repeatWord [G0] (k + 1) ++ [g1]) := by
  unfold negRelWord
  rw [List.range_succ, List.map_append, List.flatMap_append]
  have hinv : wordInv [g0] = [G0] := rfl
  simp [hinv]

private lemma wordInv_repeatWord_G0 (k : ℕ) :
    wordInv (repeatWord [G0] k) = repeatWord [g0] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatWord, wordInv_append, ih, show wordInv [G0] = [g0] from rfl]
    clear ih
    induction k with
    | zero => rfl
    | succ k ih' =>
      rw [repeatWord, repeatWord, List.append_assoc, ih']

private lemma gmSuffixWord_succ (k : ℕ) :
    gmSuffixWord (k + 1) = [G1] ++ repeatWord [g0] (k + 1) ++ gmSuffixWord k := by
  unfold gmSuffixWord
  rw [gmNegPrefix_succ, wordInv_append, wordInv_append, wordInv_repeatWord_G0]
  have hinv : wordInv [g1] = [G1] := rfl
  rw [hinv, List.append_assoc]

private lemma evalWord_gmPrefixWord_succ (m k : ℕ) :
    evalWord (gmRels m) (gmPrefixWord (k + 1)) =
      evalWord (gmRels m) (gmPrefixWord k) * gmU m ^ (k + 1) * gmS m := by
  rw [gmPrefixWord_succ, evalWord_append, evalWord_append, evalWord_repeatWord, mul_assoc]
  rfl

private lemma evalWord_gmSuffixWord_succ (m k : ℕ) :
    evalWord (gmRels m) (gmSuffixWord (k + 1)) =
      (gmS m)⁻¹ * gmU m ^ (k + 1) * evalWord (gmRels m) (gmSuffixWord k) := by
  rw [gmSuffixWord_succ, evalWord_append, evalWord_append, evalWord_repeatWord]
  have hG1 : evalWord (gmRels m) [G1] = (gmS m)⁻¹ := by
    have : [G1] = wordInv [g1] := rfl
    rw [this, evalWord_wordInv]; rfl
  rw [hG1]; rfl

private lemma evalWord_gmPrefixWord_self (m : ℕ) :
    evalWord (gmRels m) (gmPrefixWord m) = 1 :=
  evalWord_rel_mem (by simp [gmRels, gmPrefixWord])

private lemma evalWord_gmSuffixWord_self (m : ℕ) :
    evalWord (gmRels m) (gmSuffixWord m) = 1 := by
  unfold gmSuffixWord
  rw [evalWord_wordInv, evalWord_rel_mem (by simp [gmRels]), inv_one]

private lemma gmX_add_one {m : ℕ} (hm : 1 ≤ m) (i : ZMod m) :
    gmX m (i + 1) = gmX m i * gmU m ^ (gmP m i) * gmS m := by
  have _ : NeZero m := ⟨by omega⟩
  unfold gmX gmP
  by_cases hlt : i.val + 1 < m
  · have hcast : ((i.val + 1 : ℕ) : ZMod m) = i + 1 := by
      simp [Nat.cast_add]
    have hval : (i + 1).val = i.val + 1 := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    rw [hval, evalWord_gmPrefixWord_succ]
  · have heq : i.val + 1 = m := by have := ZMod.val_lt i; omega
    have h0 : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod m) = (0 : ZMod m) := by
        rw [heq]; exact ZMod.natCast_self m
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    rw [h0, ZMod.val_zero]
    have h1 := evalWord_gmPrefixWord_succ m i.val
    have hself : evalWord (gmRels m) (gmPrefixWord (i.val + 1)) = 1 := by
      rw [heq]; exact evalWord_gmPrefixWord_self m
    rw [hself] at h1
    have h0' : evalWord (gmRels m) (gmPrefixWord 0) = 1 := evalWord_nil _
    rw [h0']
    exact h1

private lemma gmY_add_one {m : ℕ} (hm : 1 ≤ m) (j : ZMod m) :
    gmY m (j + 1) = (gmS m)⁻¹ * gmU m ^ (gmQ m j) * gmY m j := by
  have _ : NeZero m := ⟨by omega⟩
  unfold gmY gmQ
  by_cases hlt : j.val + 1 < m
  · have hcast : ((j.val + 1 : ℕ) : ZMod m) = j + 1 := by
      simp [Nat.cast_add]
    have hval : (j + 1).val = j.val + 1 := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    rw [hval, evalWord_gmSuffixWord_succ]
  · have heq : j.val + 1 = m := by have := ZMod.val_lt j; omega
    have h0 : j + 1 = 0 := by
      have : ((j.val + 1 : ℕ) : ZMod m) = (0 : ZMod m) := by
        rw [heq]; exact ZMod.natCast_self m
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    rw [h0, ZMod.val_zero]
    have h1 := evalWord_gmSuffixWord_succ m j.val
    have hself : evalWord (gmRels m) (gmSuffixWord (j.val + 1)) = 1 := by
      rw [heq]; exact evalWord_gmSuffixWord_self m
    rw [hself] at h1
    have h0' : evalWord (gmRels m) (gmSuffixWord 0) = 1 := evalWord_nil _
    rw [h0']
    exact h1

private lemma gm_hglue {m : ℕ} (hm : 1 ≤ m) (i j : ZMod m) :
    gmX m (i + 1) * gmY m (j + 1) = gmX m i * gmU m ^ (gmP m i + gmQ m j) * gmY m j := by
  rw [gmX_add_one hm i, gmY_add_one hm j, pow_add]
  group

/-! ### Section 2: Exact abelianization separation `gm_hsep` for all `m ≥ 1` -/

private def tri0 (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma tri0_zero : tri0 0 = 0 := rfl

private lemma tri0_succ (k : ℕ) : tri0 (k + 1) = tri0 k + (k + 1) := by
  unfold tri0
  have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma two_mul_tri0 (k : ℕ) : 2 * tri0 k = k * (k + 1) := by
  unfold tri0
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

private lemma tri0_mono : Monotone tri0 :=
  monotone_nat_of_le_succ fun k ↦ by rw [tri0_succ]; omega

private lemma freeGroup_lift_gmPrefixWord {A : Type*} [CommGroup A]
    (f : Fin 2 → A) (k : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (gmPrefixWord k)) = f 0 ^ tri0 k * f 1 ^ k := by
  induction k with
  | zero => simp [gmPrefixWord, posRelWord, tri0_zero, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ k ih =>
    rw [gmPrefixWord_succ,
      show ∀ u v : Word 2, FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v from
        fun _ _ ↦ rfl,
      map_mul,
      show ∀ u v : Word 2, FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v from
        fun _ _ ↦ rfl,
      map_mul, ih, freeGroup_mk_repeatWord, map_pow]
    have hg0 : FreeGroup.lift f (FreeGroup.mk [g0]) = f 0 := FreeGroup.lift_apply_of
    have hg1 : FreeGroup.lift f (FreeGroup.mk [g1]) = f 1 := FreeGroup.lift_apply_of
    rw [hg0, hg1, tri0_succ]
    simp only [pow_add, pow_one]
    ac_rfl

private lemma freeGroup_lift_gmNegPrefix {A : Type*} [CommGroup A]
    (f : Fin 2 → A) (k : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (negRelWord [g0] [g1] ((List.range k).map (· + 1)))) =
      (f 0)⁻¹ ^ tri0 k * f 1 ^ k := by
  induction k with
  | zero => simp [negRelWord, tri0_zero, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ k ih =>
    rw [gmNegPrefix_succ,
      show ∀ u v : Word 2, FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v from
        fun _ _ ↦ rfl,
      map_mul,
      show ∀ u v : Word 2, FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v from
        fun _ _ ↦ rfl,
      map_mul, ih, freeGroup_mk_repeatWord, map_pow]
    have hG0 : FreeGroup.lift f (FreeGroup.mk [G0]) = (f 0)⁻¹ := by
      change FreeGroup.lift f (FreeGroup.of (0 : Fin 2))⁻¹ = (f 0)⁻¹
      rw [map_inv, FreeGroup.lift_apply_of]
    have hg1 : FreeGroup.lift f (FreeGroup.mk [g1]) = f 1 := FreeGroup.lift_apply_of
    rw [hG0, hg1, tri0_succ]
    simp only [pow_add, pow_one]
    ac_rfl

private def gmToComm {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (hpos : a ^ tri0 m * b ^ m = 1) (hneg : a⁻¹ ^ tri0 m * b ^ m = 1) :
    PresGroup (gmRels m) →* A :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i.1 = 0 then a else b) (by
    intro r hr
    rcases hr with ⟨w, hw, rfl⟩
    simp only [gmRels, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have h1 := freeGroup_lift_gmPrefixWord (fun i : Fin 2 ↦ if i.1 = 0 then a else b) m
      simpa [gmPrefixWord] using h1.trans hpos
    · have h1 := freeGroup_lift_gmNegPrefix (fun i : Fin 2 ↦ if i.1 = 0 then a else b) m
      simpa using h1.trans hneg)

private lemma gmToComm_eval {A : Type*} [CommGroup A] (m : ℕ) (a b : A)
    (hpos : a ^ tri0 m * b ^ m = 1) (hneg : a⁻¹ ^ tri0 m * b ^ m = 1)
    (i j : ZMod m) (k : ℕ) :
    gmToComm m a b hpos hneg (gmX m i * gmU m ^ k * gmY m j) =
      a ^ (tri0 i.val + tri0 j.val + k) * b ^ i.val * (b ^ j.val)⁻¹ := by
  have hx : gmToComm m a b hpos hneg (gmX m i) = a ^ tri0 i.val * b ^ i.val := by
    unfold gmX evalWord gmToComm
    change FreeGroup.lift (fun t : Fin 2 ↦ if t.1 = 0 then a else b)
      (FreeGroup.mk (gmPrefixWord i.val)) = _
    rw [freeGroup_lift_gmPrefixWord]; simp
  have hy : gmToComm m a b hpos hneg (gmY m j) = a ^ tri0 j.val * (b ^ j.val)⁻¹ := by
    unfold gmY gmSuffixWord evalWord gmToComm
    change FreeGroup.lift (fun t : Fin 2 ↦ if t.1 = 0 then a else b)
      (FreeGroup.mk (wordInv (negRelWord [g0] [g1] ((List.range j.val).map (· + 1))))) = _
    rw [freeGroup_mk_wordInv, map_inv, freeGroup_lift_gmNegPrefix]
    simp [mul_inv_rev, inv_pow]
    ac_rfl
  have hu : gmToComm m a b hpos hneg (gmU m) = a := by
    unfold gmU evalWord gmToComm
    change FreeGroup.lift (fun t : Fin 2 ↦ if t.1 = 0 then a else b) (FreeGroup.of 0) = a
    simp
  rw [map_mul, map_mul, map_pow, hx, hy, hu, pow_add, pow_add]
  ac_rfl

/-- Exact separation of the `m²(m + 1)` interior-plus-corner products `x i * u ^ k * y j`
(`0 ≤ k < p i + q j`) in `G_m` for every `m ≥ 1`. -/
private lemma gm_hsep {m : ℕ} (hm : 1 ≤ m) :
    ∀ (i₁ j₁ : ZMod m) (k₁ : ℕ) (i₂ j₂ : ZMod m) (k₂ : ℕ),
      k₁ < gmP m i₁ + gmQ m j₁ → k₂ < gmP m i₂ + gmQ m j₂ →
      gmX m i₁ * gmU m ^ k₁ * gmY m j₁ = gmX m i₂ * gmU m ^ k₂ * gmY m j₂ →
      i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have _ : NeZero m := ⟨by omega⟩
  set N := 2 * m * (m + 1)
  have hN_pos : 0 < N := by positivity
  -- Homomorphism 1: `u ↦ 2`, `s ↦ -(m + 1)` into `Multiplicative (ZMod (2 * m * (m + 1)))`.
  let a₁ : Multiplicative (ZMod N) := Multiplicative.ofAdd (2 : ZMod N)
  let b₁ : Multiplicative (ZMod N) := Multiplicative.ofAdd (-((m + 1 : ℕ) : ZMod N))
  have hpos1 : a₁ ^ tri0 m * b₁ ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [a₁, b₁, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, smul_neg, nsmul_eq_mul]
    have h2t : (tri0 m : ZMod N) * (2 : ZMod N) = ((m * (m + 1) : ℕ) : ZMod N) := by
      rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) from rfl, ← Nat.cast_mul, mul_comm,
        two_mul_tri0 m]
    rw [h2t, Nat.cast_mul]
    ring
  have hneg1 : a₁⁻¹ ^ tri0 m * b₁ ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [a₁, b₁, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, smul_neg,
      nsmul_eq_mul]
    have h2t : (tri0 m : ZMod N) * (2 : ZMod N) = ((m * (m + 1) : ℕ) : ZMod N) := by
      rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) from rfl, ← Nat.cast_mul, mul_comm,
        two_mul_tri0 m]
    rw [h2t]
    have hzero : ((N : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
    have h2 : -(↑(m * (m + 1)) : ZMod N) + -(↑m * ↑(m + 1)) = -((N : ℕ) : ZMod N) := by
      simp only [N, Nat.cast_mul]; ring
    rw [h2, hzero, neg_zero]
  let φ₁ := gmToComm m a₁ b₁ hpos1 hneg1
  -- Homomorphism 2: `u ↦ 0`, `s ↦ 1` into `Multiplicative (ZMod m)`.
  let a₂ : Multiplicative (ZMod m) := Multiplicative.ofAdd (0 : ZMod m)
  let b₂ : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m)
  have hpos2 : a₂ ^ tri0 m * b₂ ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    simp [a₂, b₂]
  have hneg2 : a₂⁻¹ ^ tri0 m * b₂ ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    simp [a₂, b₂]
  let φ₂ := gmToComm m a₂ b₂ hpos2 hneg2
  intro i₁ j₁ k₁ i₂ j₂ k₂ hk₁ hk₂ heq
  -- Step 1: `φ₂` forces `i₁ - j₁ = i₂ - j₂`.
  have hdiff : i₁ - j₁ = i₂ - j₂ := by
    have h := congrArg (fun g ↦ Multiplicative.toAdd (φ₂ g)) heq
    rw [gmToComm_eval, gmToComm_eval] at h
    simpa [a₂, b₂, sub_eq_add_neg, ZMod.natCast_zmod_val] using h
  set c : ℕ := (i₁ - j₁).val
  have hc_lt : c < m := ZMod.val_lt _
  -- Step 2: define shifted natural coordinate `coord i j k`.
  let coord : ZMod m → ZMod m → ℕ → ℕ := fun i j k ↦
    if j.val ≤ i.val then tri0 i.val + tri0 j.val + k else tri0 m + tri0 i.val + tri0 j.val + k
  -- Verify `coord` lies in `[tri0 c, tri0 c + m * (m + 1))` and matches `φ₁`.
  have hcoord_prop : ∀ (i j : ZMod m) (k : ℕ), i - j = i₁ - j₁ → k < gmP m i + gmQ m j →
      (tri0 c ≤ coord i j k ∧ coord i j k < tri0 c + m * (m + 1)) ∧
      ((2 * coord i j k : ℤ) - ((m + 1 : ℕ) : ℤ) * (c : ℤ) : ZMod N) =
        Multiplicative.toAdd (φ₁ (gmX m i * gmU m ^ k * gmY m j)) := by
    intro i j k hij hk
    have hi_lt : i.val < m := ZMod.val_lt i
    have hj_lt : j.val < m := ZMod.val_lt j
    have hc_eq : (i - j).val = c := by rw [hij]
    have hphi : Multiplicative.toAdd (φ₁ (gmX m i * gmU m ^ k * gmY m j)) =
        ((2 * (tri0 i.val + tri0 j.val + k : ℕ) : ℤ) -
          ((m + 1 : ℕ) : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) : ZMod N) := by
      rw [gmToComm_eval]
      simp only [a₁, b₁, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, smul_neg, nsmul_eq_mul]
      push_cast; ring
    rw [hphi]
    by_cases hji : j.val ≤ i.val
    · have hc_sub : c = i.val - j.val := by
        rw [← hc_eq]
        have hcast : ((i.val - j.val : ℕ) : ZMod m) = i - j := by
          rw [Nat.cast_sub hji, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      have hcoord_eq : coord i j k = tri0 i.val + tri0 j.val + k :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hji h)
      rw [hcoord_eq]
      constructor
      · constructor
        · have : tri0 c ≤ tri0 i.val := tri0_mono (by omega)
          omega
        · have h1 : tri0 (i.val + 1) ≤ tri0 m := tri0_mono (by omega)
          have h2 : tri0 (j.val + 1) ≤ tri0 (m - c) := tri0_mono (by omega)
          have hs1 := tri0_succ i.val
          have hs2 := tri0_succ j.val
          have hlt1 : tri0 i.val + tri0 j.val + k < tri0 m + tri0 (m - c) := by
            unfold gmP gmQ at hk; omega
          have hmc : tri0 (m - c) ≤ tri0 m + tri0 c := by
            have := tri0_mono (show m - c ≤ m by omega); omega
          have h2tm := two_mul_tri0 m
          omega
      · have hZ : ((2 * (tri0 i.val + tri0 j.val + k : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) * (c : ℤ)) =
            (2 * (tri0 i.val + tri0 j.val + k : ℕ) : ℤ) -
              ((m + 1 : ℕ) : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) := by
          have hcZ : (c : ℤ) = (i.val : ℤ) - (j.val : ℤ) := by omega
          rw [hcZ]
        have hcast := congrArg (fun z : ℤ ↦ (z : ZMod N)) hZ
        simpa using hcast
    · have hij_lt : i.val < j.val := by omega
      have hc_sub : c = i.val + m - j.val := by
        rw [← hc_eq]
        have hcast : ((i.val + m - j.val : ℕ) : ZMod m) = i - j := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      have hcoord_eq : coord i j k = tri0 m + tri0 i.val + tri0 j.val + k :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hji)
      rw [hcoord_eq]
      constructor
      · constructor
        · have : tri0 c ≤ tri0 m := tri0_mono (by omega)
          omega
        · have h1 : tri0 (i.val + 1) ≤ tri0 c := tri0_mono (by omega)
          have h2 : tri0 (j.val + 1) ≤ tri0 m := tri0_mono (by omega)
          have hs1 := tri0_succ i.val
          have hs2 := tri0_succ j.val
          have h2tm := two_mul_tri0 m
          unfold gmP gmQ at hk
          omega
      · have hZ : (2 * (tri0 m + tri0 i.val + tri0 j.val + k : ℕ) : ℤ) -
            ((m + 1 : ℕ) : ℤ) * (c : ℤ) =
            (2 * (tri0 i.val + tri0 j.val + k : ℕ) : ℤ) -
            ((m + 1 : ℕ) : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) := by
          have h2tm : (2 * tri0 m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
            exact_mod_cast two_mul_tri0 m
          have hcZ : (c : ℤ) = (i.val : ℤ) + (m : ℤ) - (j.val : ℤ) := by omega
          rw [hcZ]; push_cast; linarith
        have hcast := congrArg (fun z : ℤ ↦ (z : ZMod N)) hZ
        simpa using hcast
  obtain ⟨hbd1, hphi1⟩ := hcoord_prop i₁ j₁ k₁ rfl hk₁
  obtain ⟨hbd2, hphi2⟩ := hcoord_prop i₂ j₂ k₂ hdiff.symm hk₂
  have hmod_eq : ((2 * coord i₁ j₁ k₁ : ℤ) : ZMod N) = ((2 * coord i₂ j₂ k₂ : ℤ) : ZMod N) := by
    have h1 : ((2 * coord i₁ j₁ k₁ : ℤ) - ((m + 1 : ℕ) : ℤ) * (c : ℤ) : ZMod N) =
        ((2 * coord i₂ j₂ k₂ : ℤ) - ((m + 1 : ℕ) : ℤ) * (c : ℤ) : ZMod N) := by
      rw [hphi1, hphi2, heq]
    exact sub_left_inj.mp h1
  have hcoord_eq : coord i₁ j₁ k₁ = coord i₂ j₂ k₂ := by
    have hsub0 : (((2 * (coord i₁ j₁ k₁ : ℤ) - 2 * (coord i₂ j₂ k₂ : ℤ)) : ℤ) : ZMod N) = 0 := by
      rw [Int.cast_sub, hmod_eq, sub_self]
    have hdvd : (N : ℤ) ∣ (2 * (coord i₁ j₁ k₁ : ℤ) - 2 * (coord i₂ j₂ k₂ : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
    obtain ⟨q, hq⟩ := hdvd
    have hN_eq : (N : ℤ) = 2 * ((m * (m + 1) : ℕ) : ℤ) := by
      simp only [N]; push_cast; ring
    rw [hN_eq] at hq
    have hdvd2 : (coord i₁ j₁ k₁ : ℤ) - (coord i₂ j₂ k₂ : ℤ) = ((m * (m + 1) : ℕ) : ℤ) * q := by
      linarith
    have hq0 : q = 0 := by
      by_contra hne
      have habs : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      have hprod : ((m * (m + 1) : ℕ) : ℤ) ≤ |((m * (m + 1) : ℕ) : ℤ) * q| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        nlinarith
      rw [← hdvd2] at hprod
      have hlt_abs : |(coord i₁ j₁ k₁ : ℤ) - (coord i₂ j₂ k₂ : ℤ)| < ((m * (m + 1) : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      linarith
    rw [hq0, mul_zero] at hdvd2
    omega
  -- Step 3: injectivity of `coord` within the fixed coset `c = (i - j).val`.
  have hcaseA_lt : ∀ (i j : ZMod m) (k : ℕ), i - j = i₁ - j₁ → j.val ≤ i.val →
      k < gmP m i + gmQ m j → coord i j k < tri0 m + tri0 (m - c) := by
    intro i j k hij hji hk
    have hi_lt := ZMod.val_lt i
    have hc_eq : c = i.val - j.val := by
      have hcast : ((i.val - j.val : ℕ) : ZMod m) = i - j := by
        rw [Nat.cast_sub hji, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hv : (i - j).val = i.val - j.val := by
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [← hv, hij]
    have h1 : tri0 (i.val + 1) ≤ tri0 m := tri0_mono (by omega)
    have h2 : tri0 (j.val + 1) ≤ tri0 (m - c) := tri0_mono (by omega)
    have hs1 := tri0_succ i.val; have hs2 := tri0_succ j.val
    change (if j.val ≤ i.val then tri0 i.val + tri0 j.val + k else _) < _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hji h)]; unfold gmP gmQ at hk; omega
  have hcaseB_ge : ∀ (i j : ZMod m) (k : ℕ), i - j = i₁ - j₁ → ¬ j.val ≤ i.val →
      tri0 m + tri0 (m - c) ≤ coord i j k := by
    intro i j k hij hnot
    have hj_lt := ZMod.val_lt j
    have hc_eq : c = i.val + m - j.val := by
      have hcast : ((i.val + m - j.val : ℕ) : ZMod m) = i - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hv : (i - j).val = i.val + m - j.val := by
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [← hv, hij]
    have h2 : tri0 (m - c) ≤ tri0 j.val := tri0_mono (by omega)
    change _ ≤ (if j.val ≤ i.val then _ else tri0 m + tri0 i.val + tri0 j.val + k)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]; omega
  have hi1_lt := ZMod.val_lt i₁
  have hj1_lt := ZMod.val_lt j₁
  have hi2_lt := ZMod.val_lt i₂
  have hj2_lt := ZMod.val_lt j₂
  by_cases h1 : j₁.val ≤ i₁.val <;> by_cases h2 : j₂.val ≤ i₂.val
  · have hc1 : c = i₁.val - j₁.val := by
      have hcast : ((i₁.val - j₁.val : ℕ) : ZMod m) = i₁ - j₁ := by
        rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [show c = (i₁ - j₁).val from rfl, ← hcast, ZMod.val_natCast_of_lt (by omega)]
    have hc2 : c = i₂.val - j₂.val := by
      have hcast : ((i₂.val - j₂.val : ℕ) : ZMod m) = i₂ - j₂ := by
        rw [Nat.cast_sub h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [show c = (i₁ - j₁).val from rfl, hdiff, ← hcast, ZMod.val_natCast_of_lt (by omega)]
    have hce : tri0 i₁.val + tri0 j₁.val + k₁ = tri0 i₂.val + tri0 j₂.val + k₂ := by
      simpa [coord, h1, h2] using hcoord_eq
    have hj_eq : j₁.val = j₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha : tri0 (i₁.val + 1) ≤ tri0 i₂.val := tri0_mono (by omega)
        have hb : tri0 (j₁.val + 1) ≤ tri0 j₂.val := tri0_mono (by omega)
        have hs1 := tri0_succ i₁.val; have hs2 := tri0_succ j₁.val
        unfold gmP gmQ at hk₁; omega
      · have ha : tri0 (i₂.val + 1) ≤ tri0 i₁.val := tri0_mono (by omega)
        have hb : tri0 (j₂.val + 1) ≤ tri0 j₁.val := tri0_mono (by omega)
        have hs1 := tri0_succ i₂.val; have hs2 := tri0_succ j₂.val
        unfold gmP gmQ at hk₂; omega
    have hi_eq : i₁.val = i₂.val := by omega
    have hi : i₁ = i₂ := by
      rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, hi_eq]
    have hj : j₁ = j₂ := by
      rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, hj_eq]
    exact ⟨hi, hj, by rw [hi_eq, hj_eq] at hce; omega⟩
  · have ha := hcaseA_lt i₁ j₁ k₁ rfl h1 hk₁
    have hb := hcaseB_ge i₂ j₂ k₂ hdiff.symm h2
    omega
  · have ha := hcaseA_lt i₂ j₂ k₂ hdiff.symm h2 hk₂
    have hb := hcaseB_ge i₁ j₁ k₁ rfl h1
    omega
  · have hc1 : c = i₁.val + m - j₁.val := by
      have hcast : ((i₁.val + m - j₁.val : ℕ) : ZMod m) = i₁ - j₁ := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
          add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [show c = (i₁ - j₁).val from rfl, ← hcast, ZMod.val_natCast_of_lt (by omega)]
    have hc2 : c = i₂.val + m - j₂.val := by
      have hcast : ((i₂.val + m - j₂.val : ℕ) : ZMod m) = i₂ - j₂ := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
          add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [show c = (i₁ - j₁).val from rfl, hdiff, ← hcast, ZMod.val_natCast_of_lt (by omega)]
    have hce : tri0 i₁.val + tri0 j₁.val + k₁ = tri0 i₂.val + tri0 j₂.val + k₂ := by
      have h0 : tri0 m + tri0 i₁.val + tri0 j₁.val + k₁ =
          tri0 m + tri0 i₂.val + tri0 j₂.val + k₂ := by
        simpa [coord, h1, h2] using hcoord_eq
      omega
    have hi_eq : i₁.val = i₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha : tri0 (i₁.val + 1) ≤ tri0 i₂.val := tri0_mono (by omega)
        have hb : tri0 (j₁.val + 1) ≤ tri0 j₂.val := tri0_mono (by omega)
        have hs1 := tri0_succ i₁.val; have hs2 := tri0_succ j₁.val
        unfold gmP gmQ at hk₁; omega
      · have ha : tri0 (i₂.val + 1) ≤ tri0 i₁.val := tri0_mono (by omega)
        have hb : tri0 (j₂.val + 1) ≤ tri0 j₁.val := tri0_mono (by omega)
        have hs1 := tri0_succ i₂.val; have hs2 := tri0_succ j₂.val
        unfold gmP gmQ at hk₂; omega
    have hj_eq : j₁.val = j₂.val := by omega
    have hi : i₁ = i₂ := by
      rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, hi_eq]
    have hj : j₁ = j₂ := by
      rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, hj_eq]
    exact ⟨hi, hj, by rw [hi_eq, hj_eq] at hce; omega⟩

private lemma gmBlockA_eq_blockA {m : ℕ} (hm : 1 ≤ m) :
    gmBlockA m = blockA (gmX m) (gmU m) (gmP m) := by
  have _ : NeZero m := ⟨by omega⟩
  ext g
  simp only [gmBlockA, Set.mem_image, Set.mem_ofPred_eq, gmBlockAList, List.mem_flatMap,
    List.mem_range, List.mem_map, blockA]
  constructor
  · rintro ⟨w, ⟨i, hi, r, hr, rfl⟩, rfl⟩
    refine ⟨(i : ZMod m), r, ?_, ?_⟩
    · unfold gmP; rw [ZMod.val_natCast_of_lt hi]; omega
    · unfold gmX gmU
      rw [ZMod.val_natCast_of_lt hi, evalWord_append, evalWord_repeatWord]
  · rintro ⟨i, r, hr, rfl⟩
    refine ⟨gmPrefixWord i.val ++ repeatWord [g0] r, ⟨i.val, ZMod.val_lt i, r, ?_, rfl⟩, ?_⟩
    · unfold gmP at hr; omega
    · rw [evalWord_append, evalWord_repeatWord]; rfl

private lemma gmBlockB_eq_blockB {m : ℕ} (hm : 1 ≤ m) :
    gmBlockB m = blockB (gmY m) (gmU m) (gmQ m) := by
  have _ : NeZero m := ⟨by omega⟩
  ext g
  simp only [gmBlockB, Set.mem_image, Set.mem_ofPred_eq, gmBlockBList, List.mem_flatMap,
    List.mem_range, List.mem_map, blockB]
  constructor
  · rintro ⟨w, ⟨j, hj, t, ht, rfl⟩, rfl⟩
    refine ⟨(j : ZMod m), t, ?_, ?_⟩
    · unfold gmQ; rw [ZMod.val_natCast_of_lt hj]; omega
    · unfold gmY gmU
      rw [ZMod.val_natCast_of_lt hj, evalWord_append, evalWord_repeatWord]
  · rintro ⟨j, t, ht, rfl⟩
    refine ⟨repeatWord [g0] t ++ gmSuffixWord j.val, ⟨j.val, ZMod.val_lt j, t, ?_, rfl⟩, ?_⟩
    · unfold gmQ at ht; omega
    · rw [evalWord_append, evalWord_repeatWord]; rfl

/-! ### Section 3: Exact 5-term sharpness witnesses at `m = 2` (char `2` and char `0`) -/

private lemma gm2_blockA_nodup :
    let u := gmU 2; let x := gmX 2
    ([x 0, x 0 * u, x 1, x 1 * u, x 1 * u ^ 2] : List Gm2).Nodup := by
  have hsep := gm_hsep (m := 2) (by decide)
  have hne : ∀ (i₁ i₂ : ZMod 2) (r₁ r₂ : ℕ), r₁ ≤ gmP 2 i₁ → r₂ ≤ gmP 2 i₂ →
      (i₁ ≠ i₂ ∨ r₁ ≠ r₂) → gmX 2 i₁ * gmU 2 ^ r₁ ≠ gmX 2 i₂ * gmU 2 ^ r₂ := by
    intro i₁ i₂ r₁ r₂ hr₁ hr₂ hdisj heq
    have hmul : gmX 2 i₁ * gmU 2 ^ r₁ * gmY 2 0 = gmX 2 i₂ * gmU 2 ^ r₂ * gmY 2 0 :=
      congrArg (· * gmY 2 0) heq
    have hq0 : gmQ 2 0 = 1 := rfl
    obtain ⟨hi, _, hr⟩ := hsep i₁ 0 r₁ i₂ 0 r₂ (by omega) (by omega) hmul
    rcases hdisj with h | h <;> exact h (by assumption)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hp0 : gmP 2 0 = 1 := rfl
  have hp1 : gmP 2 1 = 2 := rfl
  have h12 : gmX 2 0 ≠ gmX 2 0 * gmU 2 := by
    simpa using hne 0 0 0 1 (by omega) (by omega) (Or.inr (by decide))
  have h13 : gmX 2 0 ≠ gmX 2 1 := by
    simpa using hne 0 1 0 0 (by omega) (by omega) (Or.inl h01)
  have h14 : gmX 2 0 ≠ gmX 2 1 * gmU 2 := by
    simpa using hne 0 1 0 1 (by omega) (by omega) (Or.inl h01)
  have h15 : gmX 2 0 ≠ gmX 2 1 * gmU 2 ^ 2 := by
    simpa using hne 0 1 0 2 (by omega) (by omega) (Or.inl h01)
  have h23 : gmX 2 0 * gmU 2 ≠ gmX 2 1 := by
    simpa using hne 0 1 1 0 (by omega) (by omega) (Or.inl h01)
  have h24 : gmX 2 0 * gmU 2 ≠ gmX 2 1 * gmU 2 := by
    simpa using hne 0 1 1 1 (by omega) (by omega) (Or.inl h01)
  have h25 : gmX 2 0 * gmU 2 ≠ gmX 2 1 * gmU 2 ^ 2 := by
    simpa using hne 0 1 1 2 (by omega) (by omega) (Or.inl h01)
  have h34 : gmX 2 1 ≠ gmX 2 1 * gmU 2 := by
    simpa using hne 1 1 0 1 (by omega) (by omega) (Or.inr (by decide))
  have h35 : gmX 2 1 ≠ gmX 2 1 * gmU 2 ^ 2 := by
    simpa using hne 1 1 0 2 (by omega) (by omega) (Or.inr (by decide))
  have h45 : gmX 2 1 * gmU 2 ≠ gmX 2 1 * gmU 2 ^ 2 := by
    simpa using hne 1 1 1 2 (by omega) (by omega) (Or.inr (by decide))
  simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

private lemma gm2_blockB_nodup :
    let u := gmU 2; let y := gmY 2
    ([y 0, u * y 0, y 1, u * y 1, u ^ 2 * y 1] : List Gm2).Nodup := by
  have hsep := gm_hsep (m := 2) (by decide)
  have hne : ∀ (j₁ j₂ : ZMod 2) (t₁ t₂ : ℕ), t₁ ≤ gmQ 2 j₁ → t₂ ≤ gmQ 2 j₂ →
      (j₁ ≠ j₂ ∨ t₁ ≠ t₂) → gmU 2 ^ t₁ * gmY 2 j₁ ≠ gmU 2 ^ t₂ * gmY 2 j₂ := by
    intro j₁ j₂ t₁ t₂ ht₁ ht₂ hdisj heq
    have hmul : gmX 2 0 * gmU 2 ^ t₁ * gmY 2 j₁ = gmX 2 0 * gmU 2 ^ t₂ * gmY 2 j₂ := by
      rw [mul_assoc, heq, ← mul_assoc]
    have hp0 : gmP 2 0 = 1 := rfl
    obtain ⟨_, hj, ht⟩ := hsep 0 j₁ t₁ 0 j₂ t₂ (by omega) (by omega) hmul
    rcases hdisj with h | h <;> exact h (by assumption)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hq0 : gmQ 2 0 = 1 := rfl
  have hq1 : gmQ 2 1 = 2 := rfl
  have h12 : gmY 2 0 ≠ gmU 2 * gmY 2 0 := by
    simpa using hne 0 0 0 1 (by omega) (by omega) (Or.inr (by decide))
  have h13 : gmY 2 0 ≠ gmY 2 1 := by
    simpa using hne 0 1 0 0 (by omega) (by omega) (Or.inl h01)
  have h14 : gmY 2 0 ≠ gmU 2 * gmY 2 1 := by
    simpa using hne 0 1 0 1 (by omega) (by omega) (Or.inl h01)
  have h15 : gmY 2 0 ≠ gmU 2 ^ 2 * gmY 2 1 := by
    simpa using hne 0 1 0 2 (by omega) (by omega) (Or.inl h01)
  have h23 : gmU 2 * gmY 2 0 ≠ gmY 2 1 := by
    simpa using hne 0 1 1 0 (by omega) (by omega) (Or.inl h01)
  have h24 : gmU 2 * gmY 2 0 ≠ gmU 2 * gmY 2 1 := by
    simpa using hne 0 1 1 1 (by omega) (by omega) (Or.inl h01)
  have h25 : gmU 2 * gmY 2 0 ≠ gmU 2 ^ 2 * gmY 2 1 := by
    simpa using hne 0 1 1 2 (by omega) (by omega) (Or.inl h01)
  have h34 : gmY 2 1 ≠ gmU 2 * gmY 2 1 := by
    simpa using hne 1 1 0 1 (by omega) (by omega) (Or.inr (by decide))
  have h35 : gmY 2 1 ≠ gmU 2 ^ 2 * gmY 2 1 := by
    simpa using hne 1 1 0 2 (by omega) (by omega) (Or.inr (by decide))
  have h45 : gmU 2 * gmY 2 1 ≠ gmU 2 ^ 2 * gmY 2 1 := by
    simpa using hne 1 1 1 2 (by omega) (by omega) (Or.inr (by decide))
  simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

private lemma support_sum_five_single {R G : Type*} [Ring R] [DecidableEq G]
    {g₁ g₂ g₃ g₄ g₅ : G} {r₁ r₂ r₃ r₄ r₅ : R}
    (hnodup : ([g₁, g₂, g₃, g₄, g₅] : List G).Nodup)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hr₄ : r₄ ≠ 0) (hr₅ : r₅ ≠ 0) :
    (MonoidAlgebra.single g₁ r₁ + MonoidAlgebra.single g₂ r₂ + MonoidAlgebra.single g₃ r₃ +
      MonoidAlgebra.single g₄ r₄ + MonoidAlgebra.single g₅ r₅).coeff.support =
      {g₁, g₂, g₃, g₄, g₅} ∧
    ({g₁, g₂, g₃, g₄, g₅} : Finset G).card = 5 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩
  constructor
  · ext z
    simp only [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hz1 : g₁ = z
    · subst hz1
      simp [Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, hr₁]
    · by_cases hz2 : g₂ = z
      · subst hz2
        simp [h12, Ne.symm h23, Ne.symm h24, Ne.symm h25, hr₂]
      · by_cases hz3 : g₃ = z
        · subst hz3
          simp [h13, h23, Ne.symm h34, Ne.symm h35, hr₃]
        · by_cases hz4 : g₄ = z
          · subst hz4
            simp [h14, h24, h34, Ne.symm h45, hr₄]
          · by_cases hz5 : g₅ = z
            · subst hz5; simp [h15, h25, h35, h45, hr₅]
            · simp [hz1, hz2, hz3, hz4, hz5, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hz4,
                Ne.symm hz5]
  · rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]),
      Finset.card_singleton]

private lemma gm2_sharpness_zmod2 :
    ∃ α β : MonoidAlgebra (ZMod 2) Gm2,
      (α.coeff.support : Set Gm2) ⊆ gmBlockA 2 ∧
      (β.coeff.support : Set Gm2) ⊆ gmBlockB 2 ∧
      α.coeff.support.card = 5 ∧ β.coeff.support.card = 5 ∧
      (α * β).coeff.support.card = 1 := by
  classical
  set u := gmU 2; set x := gmX 2; set y := gmY 2
  let α : MonoidAlgebra (ZMod 2) Gm2 :=
    single (x 0) 1 + single (x 0 * u) 1 + single (x 1) 1 + single (x 1 * u) 1 +
      single (x 1 * u ^ 2) 1
  let β : MonoidAlgebra (ZMod 2) Gm2 :=
    single (y 0) 1 + single (u * y 0) 1 + single (y 1) 1 + single (u * y 1) 1 +
      single (u ^ 2 * y 1) 1
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  have ⟨hsuppα, hcardα⟩ :=
    support_sum_five_single (R := ZMod 2) gm2_blockA_nodup h1ne0 h1ne0 h1ne0 h1ne0 h1ne0
  have ⟨hsuppβ, hcardβ⟩ :=
    support_sum_five_single (R := ZMod 2) gm2_blockB_nodup h1ne0 h1ne0 h1ne0 h1ne0 h1ne0
  -- Four corner gluing equations in `Gm2`.
  have hg00 : x 0 * u ^ 2 * y 0 = x 1 * y 1 := (gm_hglue (by decide : 1 ≤ 2) 0 0).symm
  have hg10 : x 1 * u ^ 3 * y 0 = x 0 * y 1 := (gm_hglue (by decide : 1 ≤ 2) 1 0).symm
  have hg01 : x 0 * u ^ 3 * y 1 = x 1 * y 0 := (gm_hglue (by decide : 1 ≤ 2) 0 1).symm
  have hg11 : x 1 * u ^ 4 * y 1 = x 0 * y 0 := (gm_hglue (by decide : 1 ≤ 2) 1 1).symm
  have hprod : α * β = single (x 1 * u ^ 2 * y 1) 1 := by
    have hmul_s : ∀ g₁ g₂ : Gm2,
        (single g₁ (1 : ZMod 2)) * (single g₂ (1 : ZMod 2)) = single (g₁ * g₂) 1 := by
      intro g₁ g₂; simp [MonoidAlgebra.single_mul_single]
    have h2z : ∀ z : MonoidAlgebra (ZMod 2) Gm2, z + z = 0 := by
      intro z
      apply MonoidAlgebra.coeff_injective; ext g
      have hchar : ∀ c : ZMod 2, c + c = 0 := by decide
      simp [hchar]
    -- Expand `α * β` into 25 monomials and group canceling pairs using `hg00..hg11`.
    have hexp : α * β =
        (single (x 0 * y 0) 1 + single (x 1 * u ^ 4 * y 1) 1) +
        (single (x 0 * u * y 0) 1 + single (x 0 * u * y 0) 1) +
        (single (x 0 * u ^ 2 * y 0) 1 + single (x 1 * y 1) 1) +
        (single (x 0 * y 1) 1 + single (x 1 * u ^ 3 * y 0) 1) +
        (single (x 0 * u * y 1) 1 + single (x 0 * u * y 1) 1) +
        (single (x 0 * u ^ 2 * y 1) 1 + single (x 0 * u ^ 2 * y 1) 1) +
        (single (x 0 * u ^ 3 * y 1) 1 + single (x 1 * y 0) 1) +
        (single (x 1 * u * y 0) 1 + single (x 1 * u * y 0) 1) +
        (single (x 1 * u ^ 2 * y 0) 1 + single (x 1 * u ^ 2 * y 0) 1) +
        (single (x 1 * u * y 1) 1 + single (x 1 * u * y 1) 1) +
        (single (x 1 * u ^ 2 * y 1) 1 + single (x 1 * u ^ 2 * y 1) 1) +
        (single (x 1 * u ^ 3 * y 1) 1 + single (x 1 * u ^ 3 * y 1) 1) +
        single (x 1 * u ^ 2 * y 1) 1 := by
      simp only [α, β, add_mul, mul_add, hmul_s]
      have ha1 : x 0 * (u * y 0) = x 0 * u * y 0 := by group
      have ha2 : x 0 * u * (u * y 0) = x 0 * u ^ 2 * y 0 := by rw [pow_two]; group
      have ha3 : x 0 * (u * y 1) = x 0 * u * y 1 := by group
      have ha4 : x 0 * (u ^ 2 * y 1) = x 0 * u ^ 2 * y 1 := by group
      have ha5 : x 0 * u * (u * y 1) = x 0 * u ^ 2 * y 1 := by rw [pow_two]; group
      have ha6 : x 0 * u * (u ^ 2 * y 1) = x 0 * u ^ 3 * y 1 := by rw [pow_succ']; group
      have ha7 : x 1 * (u * y 0) = x 1 * u * y 0 := by group
      have ha8 : x 1 * u * (u * y 0) = x 1 * u ^ 2 * y 0 := by rw [pow_two]; group
      have ha9 : x 1 * u ^ 2 * (u * y 0) = x 1 * u ^ 3 * y 0 := by rw [pow_succ]; group
      have ha10 : x 1 * (u * y 1) = x 1 * u * y 1 := by group
      have ha11 : x 1 * (u ^ 2 * y 1) = x 1 * u ^ 2 * y 1 := by group
      have ha12 : x 1 * u * (u * y 1) = x 1 * u ^ 2 * y 1 := by rw [pow_two]; group
      have ha13 : x 1 * u * (u ^ 2 * y 1) = x 1 * u ^ 3 * y 1 := by rw [pow_succ']; group
      have ha14 : x 1 * u ^ 2 * (u * y 1) = x 1 * u ^ 3 * y 1 := by rw [pow_succ]; group
      have ha15 : x 1 * u ^ 2 * (u ^ 2 * y 1) = x 1 * u ^ 4 * y 1 := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; group
      rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15]
      abel
    rw [hexp, hg00, hg10, hg01, hg11]
    simp [h2z]
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gmBlockA_eq_blockA (by decide), hsuppα]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by decide, by simp⟩
    · exact ⟨0, 1, by decide, by simp⟩
    · exact ⟨1, 0, by decide, by simp⟩
    · exact ⟨1, 1, by decide, by simp⟩
    · exact ⟨1, 2, by decide, by simp⟩
  · rw [gmBlockB_eq_blockB (by decide), hsuppβ]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by decide, by simp⟩
    · exact ⟨0, 1, by decide, by simp⟩
    · exact ⟨1, 0, by decide, by simp⟩
    · exact ⟨1, 1, by decide, by simp⟩
    · exact ⟨1, 2, by decide, by simp⟩
  · rw [hsuppα]; exact hcardα
  · rw [hsuppβ]; exact hcardβ
  · rw [hprod, MonoidAlgebra.coeff_single]; simp [h1ne0]

private lemma gm2_sharpness_complex :
    ∃ α β : MonoidAlgebra ℂ Gm2,
      (α.coeff.support : Set Gm2) ⊆ gmBlockA 2 ∧
      (β.coeff.support : Set Gm2) ⊆ gmBlockB 2 ∧
      α.coeff.support.card = 5 ∧ β.coeff.support.card = 5 ∧
      (α * β).coeff.support.card = 1 := by
  classical
  set u := gmU 2; set x := gmX 2; set y := gmY 2
  -- Primitive 8th root of unity `ζ = (1 + I) / √2` satisfying `ζ ^ 2 = I`.
  let r2 : ℝ := Real.sqrt 2
  have hr2_sq : r2 * r2 = 2 := Real.mul_self_sqrt (by norm_num)
  let ζ : ℂ := ⟨1 / r2, 1 / r2⟩
  have hζ_sq : ζ * ζ = Complex.I := by
    apply Complex.ext
    · simp only [ζ, Complex.mul_re, Complex.I_re]; ring
    · simp only [ζ, Complex.mul_im, Complex.I_im]
      have hne : r2 ≠ 0 := by intro h; rw [h, mul_zero] at hr2_sq; norm_num at hr2_sq
      field_simp [hne]
      linarith
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hζ_sq; exact Complex.I_ne_zero hζ_sq.symm
  let a : ℂ := ζ * Complex.I
  let b : ℂ := ζ
  have ha_ne : a ≠ 0 := mul_ne_zero hζ_ne Complex.I_ne_zero
  have hb_ne : b ≠ 0 := hζ_ne
  have hab : a * b = -1 := by
    calc a * b = (ζ * ζ) * Complex.I := by ring
      _ = Complex.I * Complex.I := by rw [hζ_sq]
      _ = -1 := Complex.I_mul_I
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hnI_ne : -(Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr hI_ne
  let α : MonoidAlgebra ℂ Gm2 :=
    single (x 0) 1 + single (x 0 * u) Complex.I +
      single (x 1) a + single (x 1 * u) (a * Complex.I) + single (x 1 * u ^ 2) (-a)
  let β : MonoidAlgebra ℂ Gm2 :=
    single (y 0) 1 + single (u * y 0) (-Complex.I) +
      single (y 1) b + single (u * y 1) (-b * Complex.I) + single (u ^ 2 * y 1) (-b)
  have ⟨hsuppα, hcardα⟩ :=
    support_sum_five_single (R := ℂ) gm2_blockA_nodup one_ne_zero hI_ne ha_ne
      (mul_ne_zero ha_ne hI_ne) (neg_ne_zero.mpr ha_ne)
  have ⟨hsuppβ, hcardβ⟩ :=
    support_sum_five_single (R := ℂ) gm2_blockB_nodup one_ne_zero hnI_ne hb_ne
      (mul_ne_zero (neg_ne_zero.mpr hb_ne) hI_ne) (neg_ne_zero.mpr hb_ne)
  have hg00 : x 0 * u ^ 2 * y 0 = x 1 * y 1 := (gm_hglue (by decide : 1 ≤ 2) 0 0).symm
  have hg10 : x 1 * u ^ 3 * y 0 = x 0 * y 1 := (gm_hglue (by decide : 1 ≤ 2) 1 0).symm
  have hg01 : x 0 * u ^ 3 * y 1 = x 1 * y 0 := (gm_hglue (by decide : 1 ≤ 2) 0 1).symm
  have hg11 : x 1 * u ^ 4 * y 1 = x 0 * y 0 := (gm_hglue (by decide : 1 ≤ 2) 1 1).symm
  have hprod : α * β = single (x 1 * u ^ 2 * y 1) 1 := by
    have ha1 : x 0 * (u * y 0) = x 0 * u * y 0 := by group
    have ha2 : x 0 * u * (u * y 0) = x 0 * u ^ 2 * y 0 := by rw [pow_two]; group
    have ha3 : x 0 * (u * y 1) = x 0 * u * y 1 := by group
    have ha4 : x 0 * (u ^ 2 * y 1) = x 0 * u ^ 2 * y 1 := by group
    have ha5 : x 0 * u * (u * y 1) = x 0 * u ^ 2 * y 1 := by rw [pow_two]; group
    have ha6 : x 0 * u * (u ^ 2 * y 1) = x 0 * u ^ 3 * y 1 := by rw [pow_succ']; group
    have ha7 : x 1 * (u * y 0) = x 1 * u * y 0 := by group
    have ha8 : x 1 * u * (u * y 0) = x 1 * u ^ 2 * y 0 := by rw [pow_two]; group
    have ha9 : x 1 * u ^ 2 * (u * y 0) = x 1 * u ^ 3 * y 0 := by rw [pow_succ]; group
    have ha10 : x 1 * (u * y 1) = x 1 * u * y 1 := by group
    have ha11 : x 1 * (u ^ 2 * y 1) = x 1 * u ^ 2 * y 1 := by group
    have ha12 : x 1 * u * (u * y 1) = x 1 * u ^ 2 * y 1 := by rw [pow_two]; group
    have ha13 : x 1 * u * (u ^ 2 * y 1) = x 1 * u ^ 3 * y 1 := by rw [pow_succ']; group
    have ha14 : x 1 * u ^ 2 * (u * y 1) = x 1 * u ^ 3 * y 1 := by rw [pow_succ]; group
    have ha15 : x 1 * u ^ 2 * (u ^ 2 * y 1) = x 1 * u ^ 4 * y 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; group
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    have hc1 : (1 : ℂ) * 1 + (-a) * (-b) = 0 := by linear_combination hab
    have hc2 : (1 : ℂ) * (-Complex.I) + Complex.I * 1 = 0 := by ring
    have hc3 : Complex.I * (-Complex.I) + a * b = 0 := by linear_combination -hI2 + hab
    have hc4 : (1 : ℂ) * b + (-a) * (-Complex.I) = 0 := by
      simp only [a, b]; linear_combination ζ * hI2
    have hc5 : (1 : ℂ) * (-b * Complex.I) + Complex.I * b = 0 := by ring
    have hc6 : (1 : ℂ) * (-b) + Complex.I * (-b * Complex.I) = 0 := by
      linear_combination -b * hI2
    have hc7 : Complex.I * (-b) + a * 1 = 0 := by simp only [a, b]; ring
    have hc8 : a * (-Complex.I) + (a * Complex.I) * 1 = 0 := by ring
    have hc9 : (a * Complex.I) * (-Complex.I) + (-a) * 1 = 0 := by linear_combination -a * hI2
    have hc10 : a * (-b * Complex.I) + (a * Complex.I) * b = 0 := by ring
    have hc11 : a * (-b) + (a * Complex.I) * (-b * Complex.I) + (-a) * b = 1 := by
      linear_combination -a * b * hI2 - hab
    have hc12 : (a * Complex.I) * (-b) + (-a) * (-b * Complex.I) = 0 := by ring
    simp only [α, β, add_mul, mul_add, MonoidAlgebra.single_mul_single]
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      hg00, hg10, hg01, hg11]
    have hmerge : ∀ (g : Gm2) (r s : ℂ), single g r + single g s = single g (r + s) :=
      fun g r s ↦ (MonoidAlgebra.single_add g r s).symm
    calc
      _ = (single (x 0 * y 0) (1 * 1) + single (x 0 * y 0) ((-a) * (-b))) +
          (single (x 0 * u * y 0) (1 * -Complex.I) + single (x 0 * u * y 0) (Complex.I * 1)) +
          (single (x 1 * y 1) (Complex.I * -Complex.I) + single (x 1 * y 1) (a * b)) +
          (single (x 0 * y 1) (1 * b) + single (x 0 * y 1) ((-a) * -Complex.I)) +
          (single (x 0 * u * y 1) (1 * (-b * Complex.I)) +
            single (x 0 * u * y 1) (Complex.I * b)) +
          (single (x 0 * u ^ 2 * y 1) (1 * -b) +
            single (x 0 * u ^ 2 * y 1) (Complex.I * (-b * Complex.I))) +
          (single (x 1 * y 0) (Complex.I * -b) + single (x 1 * y 0) (a * 1)) +
          (single (x 1 * u * y 0) (a * -Complex.I) +
            single (x 1 * u * y 0) (a * Complex.I * 1)) +
          (single (x 1 * u ^ 2 * y 0) (a * Complex.I * -Complex.I) +
            single (x 1 * u ^ 2 * y 0) (-a * 1)) +
          (single (x 1 * u * y 1) (a * (-b * Complex.I)) +
            single (x 1 * u * y 1) (a * Complex.I * b)) +
          (single (x 1 * u ^ 2 * y 1) (a * -b) +
            single (x 1 * u ^ 2 * y 1) (a * Complex.I * (-b * Complex.I)) +
            single (x 1 * u ^ 2 * y 1) (-a * b)) +
          (single (x 1 * u ^ 3 * y 1) (a * Complex.I * -b) +
            single (x 1 * u ^ 3 * y 1) (-a * (-b * Complex.I))) := by
            abel
      _ = single (x 1 * u ^ 2 * y 1) 1 := by
            simp only [hmerge, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12,
              MonoidAlgebra.single_zero, add_zero, zero_add]
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gmBlockA_eq_blockA (by decide), hsuppα]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by decide, by simp⟩
    · exact ⟨0, 1, by decide, by simp⟩
    · exact ⟨1, 0, by decide, by simp⟩
    · exact ⟨1, 1, by decide, by simp⟩
    · exact ⟨1, 2, by decide, by simp⟩
  · rw [gmBlockB_eq_blockB (by decide), hsuppβ]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by decide, by simp⟩
    · exact ⟨0, 1, by decide, by simp⟩
    · exact ⟨1, 0, by decide, by simp⟩
    · exact ⟨1, 1, by decide, by simp⟩
    · exact ⟨1, 2, by decide, by simp⟩
  · rw [hsuppα]; exact hcardα
  · rw [hsuppβ]; exact hcardβ
  · rw [hprod, MonoidAlgebra.coeff_single]; simp

/-! ### Section 4: `gm_weightedC7_and_allTranslates_no_unit_sharp_at_two` -/

/-- Headline 5: weighted `C(7)` / classical `C'(1/6)` on `G_m`, all-domain all-translate
two-cycle rigidity for `m ≥ 3`, and exact char-2 / char-0 sharpness at `m = 2`. -/
theorem gm_weightedC7_and_allTranslates_no_unit_sharp_at_two :
    (∀ m : ℕ, 7 ≤ m →
      SatisfiesWeightedCPrime sWeight (gmRels m) (1 / 6) ∧
      ∀ r ∈ gmRels m, wordWeight sWeight r = m) ∧
    (∀ m : ℕ, 20 ≤ m →
      SatisfiesWeightedCPrime (fun _ => 1) (gmRels m) (1 / 6) ∧
      ∀ r ∈ gmRels m, wordWeight (fun _ => 1) r = m * (m + 3) / 2) ∧
    (∀ (m : ℕ), 3 ≤ m →
      ∀ (R : Type*) [CommRing R] [IsDomain R]
        (g h : PresGroup (gmRels m))
        (α β : MonoidAlgebra R (PresGroup (gmRels m))),
        α ≠ 0 → β ≠ 0 →
        (α.coeff.support : Set (PresGroup (gmRels m))) ⊆ (g * ·) '' gmBlockA m →
        (β.coeff.support : Set (PresGroup (gmRels m))) ⊆ (· * h) '' gmBlockB m →
        α * β ≠ 0 ∧
        ((2 ≤ α.coeff.support.card ∨ 2 ≤ β.coeff.support.card) →
          2 ≤ (α * β).coeff.support.card)) ∧
    (∃ α β : MonoidAlgebra (ZMod 2) Gm2,
      (α.coeff.support : Set Gm2) ⊆ gmBlockA 2 ∧
      (β.coeff.support : Set Gm2) ⊆ gmBlockB 2 ∧
      α.coeff.support.card = 5 ∧ β.coeff.support.card = 5 ∧
      (α * β).coeff.support.card = 1) ∧
    (∃ α β : MonoidAlgebra ℂ Gm2,
      (α.coeff.support : Set Gm2) ⊆ gmBlockA 2 ∧
      (β.coeff.support : Set Gm2) ⊆ gmBlockB 2 ∧
      α.coeff.support.card = 5 ∧ β.coeff.support.card = 5 ∧
      (α * β).coeff.support.card = 1) := by
  refine ⟨fun m hm ↦ gmRels_weightedCPrime_sWeight m hm,
    fun m hm ↦ gmRels_cPrime_of_bound m (by omega) (1 / 6) (by
      have hq : (20 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      nlinarith),
    ?_, gm2_sharpness_zmod2, gm2_sharpness_complex⟩
  intro m hm R _ _ g h α β hα hβ hsuppA hsuppB
  have _ : NeZero m := ⟨by omega⟩
  rw [gmBlockA_eq_blockA (by omega)] at hsuppA
  rw [gmBlockB_eq_blockB (by omega)] at hsuppB
  have h1ne2 : (1 : ZMod m) ≠ (2 : ZMod m) := by
    intro heq
    have h10 : (1 : ZMod m) = 0 := by linear_combination -heq
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h10)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hp1 : 2 ≤ gmP m (1 : ZMod m) := by
    unfold gmP; rw [show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm,
      ZMod.val_natCast_of_lt (by omega)]
  have hp2 : 2 ≤ gmP m (2 : ZMod m) := by
    unfold gmP; rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from Nat.cast_ofNat.symm,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  exact TwoCycleRigidity.twoCycleBlock_polynomialRigidity_no_unit_or_zd m hm
    (gmU m) (gmX m) (gmY m) (gmP m) (gmQ m)
    (fun i ↦ by unfold gmP; omega)
    (fun j ↦ by unfold gmQ; omega)
    (gm_hglue (by omega))
    (gm_hsep (by omega))
    ⟨0, 0, by unfold gmP; simp, by unfold gmQ; simp⟩
    ⟨1, 2, h1ne2, hp1, hp2⟩
    ⟨1, 2, h1ne2, hp1, hp2⟩
    g h α β hα hβ hsuppA hsuppB

/-! ### Section 5: Half-Girth Support-Only Diameter Barrier -/

private lemma inWeightedBall_inv {n : ℕ} {ω : Fin n → ℕ} {R : List (Word n)} {r : ℕ}
    {g : PresGroup R} (h : InWeightedBall ω R r g) : InWeightedBall ω R r g⁻¹ := by
  obtain ⟨w, hw, hwt⟩ := h
  exact ⟨wordInv w, by rw [evalWord_wordInv, hw], by rwa [WeightedMap.wordWeight_wordInv]⟩

/-- Any difference `(evalWord R (r.take k₁))⁻¹ * evalWord R (r.take k₂)` between two vertices on
a relator cycle `r ∈ R` lies in the half-weight ball `B_ω(wordWeight ω r / 2)`. -/
private lemma cycle_diff_inWeightedBall_half {n : ℕ} (ω : Fin n → ℕ) {R : List (Word n)}
    {r : Word n} (hr : r ∈ R) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ r.length) (hk₂ : k₂ ≤ r.length) :
    InWeightedBall ω R (wordWeight ω r / 2)
      ((evalWord R (r.take k₁))⁻¹ * evalWord R (r.take k₂)) := by
  suffices hle : ∀ a b : ℕ, a ≤ b → b ≤ r.length →
      InWeightedBall ω R (wordWeight ω r / 2)
        ((evalWord R (r.take a))⁻¹ * evalWord R (r.take b)) by
    rcases le_total k₁ k₂ with h | h
    · exact hle k₁ k₂ h hk₂
    · have hinv := inWeightedBall_inv (hle k₂ k₁ h hk₁)
      simpa [mul_inv_rev] using hinv
  intro a b hab hb
  let mid : Word n := (r.drop a).take (b - a)
  let comp : Word n := r.drop b ++ r.take a
  have htake_b : r.take b = r.take a ++ mid := by
    have h1 : r.take b = (r.take b).take a ++ (r.take b).drop a := (List.take_append_drop a _).symm
    rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at h1
    exact h1
  have hr_split : r = r.take a ++ mid ++ r.drop b := by
    rw [← htake_b, List.take_append_drop]
  have hmid_ev : evalWord R mid = (evalWord R (r.take a))⁻¹ * evalWord R (r.take b) := by
    rw [htake_b, evalWord_append]; group
  have hcomp_ev : evalWord R (wordInv comp) =
      (evalWord R (r.take a))⁻¹ * evalWord R (r.take b) := by
    have htriv : evalWord R r = 1 := evalWord_rel_mem hr
    rw [hr_split, evalWord_append, evalWord_append] at htriv
    rw [evalWord_wordInv, show comp = r.drop b ++ r.take a from rfl, evalWord_append, mul_inv_rev,
      ← hmid_ev]
    calc (evalWord R (r.take a))⁻¹ * (evalWord R (r.drop b))⁻¹
        = (evalWord R (r.take a))⁻¹ * (evalWord R (r.take a) * evalWord R mid *
            evalWord R (r.drop b)) * (evalWord R (r.drop b))⁻¹ := by rw [htriv, mul_one]
      _ = evalWord R mid := by group
  have hwt_sum : wordWeight ω mid + wordWeight ω (wordInv comp) = wordWeight ω r := by
    rw [WeightedMap.wordWeight_wordInv, show comp = r.drop b ++ r.take a from rfl,
      WeightedMap.wordWeight_append]
    conv_rhs => rw [hr_split, WeightedMap.wordWeight_append, WeightedMap.wordWeight_append]
    omega
  by_cases hhalf : wordWeight ω mid ≤ wordWeight ω r / 2
  · exact ⟨mid, hmid_ev, hhalf⟩
  · exact ⟨wordInv comp, hcomp_ev, by omega⟩

private lemma gmPrefixWord_prefix_gmPosRel {m i : ℕ} (hi : i ≤ m) :
    gmPrefixWord i <+: gmPosRel m := by
  have hsplit : m = i + (m - i) := (Nat.add_sub_cancel' hi).symm
  unfold gmPrefixWord gmPosRel posRelWord
  conv_rhs => rw [hsplit, List.range_add, List.map_append, List.flatMap_append]
  exact List.prefix_append _ _

private lemma repeatWord_add {n : ℕ} (w : Word n) (a b : ℕ) :
    repeatWord w (a + b) = repeatWord w a ++ repeatWord w b := by
  induction a with
  | zero => simp [repeatWord]
  | succ a ih => rw [Nat.succ_add, repeatWord, repeatWord, List.append_assoc, ih]

private lemma gmPrefixWord_repeat_prefix_gmPosRel {m i r : ℕ} (hi : i < m) (hr : r ≤ i + 1) :
    gmPrefixWord i ++ repeatWord [g0] r <+: gmPosRel m := by
  have h1 : gmPrefixWord (i + 1) <+: gmPosRel m := gmPrefixWord_prefix_gmPosRel (by omega)
  have h2 : gmPrefixWord i ++ repeatWord [g0] r <+: gmPrefixWord (i + 1) := by
    rw [gmPrefixWord_succ]
    refine List.prefix_append_right_inj (gmPrefixWord i) |>.mpr ?_
    have hsub : i + 1 = r + (i + 1 - r) := (Nat.add_sub_cancel' hr).symm
    have hrep : repeatWord [g0] (i + 1) = repeatWord [g0] r ++ repeatWord [g0] (i + 1 - r) := by
      conv_lhs => rw [hsub]
      exact repeatWord_add [g0] r (i + 1 - r)
    rw [hrep, List.append_assoc]
    exact List.prefix_append _ _
  exact h2.trans h1

private lemma gmNegPrefix_repeat_prefix_gmNegRel {m j t : ℕ} (hj : j < m) (ht : t ≤ j + 1) :
    negRelWord [g0] [g1] ((List.range j).map (· + 1)) ++ repeatWord [G0] t <+: gmNegRel m := by
  have h1 : negRelWord [g0] [g1] ((List.range (j + 1)).map (· + 1)) <+: gmNegRel m := by
    have hsplit : m = (j + 1) + (m - (j + 1)) := (Nat.add_sub_cancel' (by omega)).symm
    unfold gmNegRel negRelWord
    conv_rhs => rw [hsplit, List.range_add, List.map_append, List.flatMap_append]
    exact List.prefix_append _ _
  have h2 : negRelWord [g0] [g1] ((List.range j).map (· + 1)) ++ repeatWord [G0] t <+:
      negRelWord [g0] [g1] ((List.range (j + 1)).map (· + 1)) := by
    rw [gmNegPrefix_succ]
    refine List.prefix_append_right_inj _ |>.mpr ?_
    have hsub : j + 1 = t + (j + 1 - t) := (Nat.add_sub_cancel' ht).symm
    have hrep : repeatWord [G0] (j + 1) = repeatWord [G0] t ++ repeatWord [G0] (j + 1 - t) := by
      conv_lhs => rw [hsub]
      exact repeatWord_add [G0] t (j + 1 - t)
    rw [hrep, List.append_assoc]
    exact List.prefix_append _ _
  exact h2.trans h1

private lemma gmBlock_no_uniqueProduct {m : ℕ} (hm : 2 ≤ m)
    [DecidableEq (PresGroup (gmRels m))] :
    ∀ a ∈ (gmBlockAList m).toFinset.image (evalWord (gmRels m)),
      ∀ b ∈ (gmBlockBList m).toFinset.image (evalWord (gmRels m)),
        ¬ IsUniqueProduct
          ((gmBlockAList m).toFinset.image (evalWord (gmRels m)))
          ((gmBlockBList m).toFinset.image (evalWord (gmRels m))) a b := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hadd1_ne : ∀ i : ZMod m, i + 1 ≠ i := fun i heq ↦
    h1ne0 (add_left_cancel (heq.trans (add_zero i).symm))
  have hsub1_ne : ∀ i : ZMod m, i - 1 ≠ i := fun i heq ↦
    hadd1_ne (i - 1) (by simpa [sub_add_cancel] using heq.symm)
  set A : Finset (PresGroup (gmRels m)) := (gmBlockAList m).toFinset.image (evalWord (gmRels m))
  set B : Finset (PresGroup (gmRels m)) := (gmBlockBList m).toFinset.image (evalWord (gmRels m))
  have hmemA : ∀ g, g ∈ A ↔ g ∈ blockA (gmX m) (gmU m) (gmP m) := fun g ↦ by
    rw [← gmBlockA_eq_blockA (by omega)]
    simp [A, gmBlockA]
  have hmemB : ∀ g, g ∈ B ↔ g ∈ blockB (gmY m) (gmU m) (gmQ m) := fun g ↦ by
    rw [← gmBlockB_eq_blockB (by omega)]
    simp [B, gmBlockB]
  have hsep := gm_hsep (m := m) (by omega)
  have hneA : ∀ (i₁ i₂ : ZMod m) (r₁ r₂ : ℕ), r₁ ≤ gmP m i₁ → r₂ ≤ gmP m i₂ →
      (i₁ ≠ i₂ ∨ r₁ ≠ r₂) → gmX m i₁ * gmU m ^ r₁ ≠ gmX m i₂ * gmU m ^ r₂ := by
    intro i₁ i₂ r₁ r₂ hr₁ hr₂ hdisj heq
    have hmul : gmX m i₁ * gmU m ^ r₁ * gmY m 0 = gmX m i₂ * gmU m ^ r₂ * gmY m 0 :=
      congrArg (· * gmY m 0) heq
    have hq0 : 1 ≤ gmQ m 0 := by unfold gmQ; omega
    obtain ⟨hi, _, hr⟩ := hsep i₁ 0 r₁ i₂ 0 r₂ (by omega) (by omega) hmul
    rcases hdisj with h | h <;> exact h (by assumption)
  intro a ha b hb hup
  obtain ⟨i, r, hr, rfl⟩ := (hmemA a).mp ha
  obtain ⟨j, t, ht, rfl⟩ := (hmemB b).mp hb
  by_cases hrt1 : 1 ≤ r ∧ t < gmQ m j
  · let a' := gmX m i * gmU m ^ (r - 1)
    let b' := gmU m ^ (t + 1) * gmY m j
    have ha' : a' ∈ A := (hmemA _).mpr ⟨i, r - 1, by omega, rfl⟩
    have hb' : b' ∈ B := (hmemB _).mpr ⟨j, t + 1, by omega, rfl⟩
    have hmul : a' * b' = (gmX m i * gmU m ^ r) * (gmU m ^ t * gmY m j) := by
      have hrt : r - 1 + (t + 1) = r + t := by omega
      simp only [a', b']
      calc gmX m i * gmU m ^ (r - 1) * (gmU m ^ (t + 1) * gmY m j)
          = gmX m i * (gmU m ^ (r - 1) * gmU m ^ (t + 1)) * gmY m j := by group
        _ = gmX m i * gmU m ^ (r + t) * gmY m j := by rw [← pow_add, hrt]
        _ = gmX m i * (gmU m ^ r * gmU m ^ t) * gmY m j := by rw [pow_add]
        _ = gmX m i * gmU m ^ r * (gmU m ^ t * gmY m j) := by group
    obtain ⟨heqA, _⟩ := hup.2.2 a' ha' b' hb' hmul
    exact hneA i i (r - 1) r (by omega) hr (Or.inr (by omega)) heqA
  · by_cases hrt2 : r < gmP m i ∧ 1 ≤ t
    · let a' := gmX m i * gmU m ^ (r + 1)
      let b' := gmU m ^ (t - 1) * gmY m j
      have ha' : a' ∈ A := (hmemA _).mpr ⟨i, r + 1, by omega, rfl⟩
      have hb' : b' ∈ B := (hmemB _).mpr ⟨j, t - 1, by omega, rfl⟩
      have hmul : a' * b' = (gmX m i * gmU m ^ r) * (gmU m ^ t * gmY m j) := by
        have hrt : r + 1 + (t - 1) = r + t := by omega
        simp only [a', b']
        calc gmX m i * gmU m ^ (r + 1) * (gmU m ^ (t - 1) * gmY m j)
            = gmX m i * (gmU m ^ (r + 1) * gmU m ^ (t - 1)) * gmY m j := by group
          _ = gmX m i * gmU m ^ (r + t) * gmY m j := by rw [← pow_add, hrt]
          _ = gmX m i * (gmU m ^ r * gmU m ^ t) * gmY m j := by rw [pow_add]
          _ = gmX m i * gmU m ^ r * (gmU m ^ t * gmY m j) := by group
      obtain ⟨heqA, _⟩ := hup.2.2 a' ha' b' hb' hmul
      exact hneA i i (r + 1) r (by omega) hr (Or.inr (by omega)) heqA
    · have hp_pos : 1 ≤ gmP m i := by unfold gmP; omega
      have hq_pos : 1 ≤ gmQ m j := by unfold gmQ; omega
      have hcorner : (r = 0 ∧ t = 0) ∨ (r = gmP m i ∧ t = gmQ m j) := by omega
      rcases hcorner with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let a' := gmX m (i - 1) * gmU m ^ gmP m (i - 1)
        let b' := gmU m ^ gmQ m (j - 1) * gmY m (j - 1)
        have ha' : a' ∈ A := (hmemA _).mpr ⟨i - 1, gmP m (i - 1), le_refl _, rfl⟩
        have hb' : b' ∈ B := (hmemB _).mpr ⟨j - 1, gmQ m (j - 1), le_refl _, rfl⟩
        have hmul : a' * b' = (gmX m i * gmU m ^ 0) * (gmU m ^ 0 * gmY m j) := by
          have hg := gm_hglue (by omega : 1 ≤ m) (i - 1) (j - 1)
          rw [sub_add_cancel, sub_add_cancel] at hg
          simp only [a', b', pow_zero, mul_one, one_mul, mul_assoc,
            ← mul_assoc (gmU m ^ gmP m (i - 1)), ← pow_add]
          simpa [mul_assoc] using hg.symm
        obtain ⟨heqA, _⟩ := hup.2.2 a' ha' b' hb' hmul
        exact hneA (i - 1) i (gmP m (i - 1)) 0 (le_refl _) (by omega) (Or.inl (hsub1_ne i)) heqA
      · let a' := gmX m (i + 1) * gmU m ^ 0
        let b' := gmU m ^ 0 * gmY m (j + 1)
        have ha' : a' ∈ A := (hmemA _).mpr ⟨i + 1, 0, by omega, rfl⟩
        have hb' : b' ∈ B := (hmemB _).mpr ⟨j + 1, 0, by omega, rfl⟩
        have hmul : a' * b' = (gmX m i * gmU m ^ gmP m i) * (gmU m ^ gmQ m j * gmY m j) := by
          have hg := gm_hglue (by omega : 1 ≤ m) i j
          simp only [a', b', pow_zero, mul_one, one_mul, mul_assoc,
            ← mul_assoc (gmU m ^ gmP m i), ← pow_add]
          simpa [mul_assoc] using hg
        obtain ⟨heqA, _⟩ := hup.2.2 a' ha' b' hb' hmul
        exact hneA (i + 1) i 0 (gmP m i) (by omega) (le_refl _) (Or.inl (hadd1_ne i)) heqA

/-- Core Strojnowski half-girth barrier for `G_m` (`m ≥ 2`). -/
private lemma gm_twoSidedBarrier_for_m (m : ℕ) (hm : 2 ≤ m) :
    ∃ X Y : Finset (PresGroup (gmRels m)),
      (1 : PresGroup (gmRels m)) ∈ X ∧ (1 : PresGroup (gmRels m)) ∈ Y ∧
      (∀ x ∈ X, ∀ y ∈ Y, ¬ IsUniqueProduct X Y x y) ∧
      (∀ y ∈ Y, ∀ x ∈ X, ¬ IsUniqueProduct Y X y x) ∧
      (∀ z, z ∈ X ∨ z ∈ Y →
        InWeightedBall sWeight (gmRels m) (m / 2) z ∧
        InWeightedBall (fun _ => 1) (gmRels m) (m * (m + 3) / 4) z) := by
  classical
  let A : Finset (PresGroup (gmRels m)) := (gmBlockAList m).toFinset.image (evalWord (gmRels m))
  let B : Finset (PresGroup (gmRels m)) := (gmBlockBList m).toFinset.image (evalWord (gmRels m))
  let X : Finset (PresGroup (gmRels m)) := A.biUnion fun a₁ ↦ A.image fun a₂ ↦ a₁⁻¹ * a₂
  let Y : Finset (PresGroup (gmRels m)) := B.biUnion fun b₁ ↦ B.image fun b₂ ↦ b₁ * b₂⁻¹
  have h1A : (1 : PresGroup (gmRels m)) ∈ A := by
    refine Finset.mem_image.mpr ⟨[], ?_, evalWord_nil _⟩
    rw [List.mem_toFinset]
    simp only [gmBlockAList, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨0, by omega, 0, by omega, rfl⟩
  have h1B : (1 : PresGroup (gmRels m)) ∈ B := by
    refine Finset.mem_image.mpr ⟨[], ?_, evalWord_nil _⟩
    rw [List.mem_toFinset]
    simp only [gmBlockBList, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨0, by omega, 0, by omega, rfl⟩
  have hnoUP := gmBlock_no_uniqueProduct hm
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨1, h1A, Finset.mem_image.mpr ⟨1, h1A, by simp⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨1, h1B, Finset.mem_image.mpr ⟨1, h1B, by simp⟩⟩
  · intro x hx y hy hup
    obtain ⟨a₁, ha₁, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b₁, hb₁, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hy'
    apply hnoUP a₂ ha₂ b₁ hb₁
    refine ⟨ha₂, hb₁, fun a₂' ha₂' b₁' hb₁' heq ↦ ?_⟩
    have hx'm : a₁⁻¹ * a₂' ∈ X :=
      Finset.mem_biUnion.mpr ⟨a₁, ha₁, Finset.mem_image.mpr ⟨a₂', ha₂', rfl⟩⟩
    have hy'm : b₁' * b₂⁻¹ ∈ Y :=
      Finset.mem_biUnion.mpr ⟨b₁', hb₁', Finset.mem_image.mpr ⟨b₂, hb₂, rfl⟩⟩
    have hmul : (a₁⁻¹ * a₂') * (b₁' * b₂⁻¹) = (a₁⁻¹ * a₂) * (b₁ * b₂⁻¹) := by
      calc a₁⁻¹ * a₂' * (b₁' * b₂⁻¹) = a₁⁻¹ * (a₂' * b₁') * b₂⁻¹ := by group
        _ = a₁⁻¹ * (a₂ * b₁) * b₂⁻¹ := by rw [heq]
        _ = a₁⁻¹ * a₂ * (b₁ * b₂⁻¹) := by group
    obtain ⟨h1, h2⟩ := hup.2.2 _ hx'm _ hy'm hmul
    exact ⟨mul_left_cancel h1, mul_right_cancel h2⟩
  · intro y hy x hx hup
    obtain ⟨b₁, hb₁, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨a₁, ha₁, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hx'
    apply hnoUP a₁ ha₁ b₂ hb₂
    refine ⟨ha₁, hb₂, fun a₁' ha₁' b₂' hb₂' heq ↦ ?_⟩
    have hy'm : b₁ * (b₂')⁻¹ ∈ Y :=
      Finset.mem_biUnion.mpr ⟨b₁, hb₁, Finset.mem_image.mpr ⟨b₂', hb₂', rfl⟩⟩
    have hx'm : (a₁')⁻¹ * a₂ ∈ X :=
      Finset.mem_biUnion.mpr ⟨a₁', ha₁', Finset.mem_image.mpr ⟨a₂, ha₂, rfl⟩⟩
    have hmul : (b₁ * (b₂')⁻¹) * ((a₁')⁻¹ * a₂) = (b₁ * b₂⁻¹) * (a₁⁻¹ * a₂) := by
      calc b₁ * (b₂')⁻¹ * ((a₁')⁻¹ * a₂) = b₁ * (a₁' * b₂')⁻¹ * a₂ := by group
        _ = b₁ * (a₁ * b₂)⁻¹ * a₂ := by rw [heq]
        _ = b₁ * b₂⁻¹ * (a₁⁻¹ * a₂) := by group
    obtain ⟨h1, h2⟩ := hup.2.2 _ hy'm _ hx'm hmul
    exact ⟨inv_injective (mul_right_cancel h2), inv_injective (mul_left_cancel h1)⟩
  · intro z hz
    have hpos_mem : gmPosRel m ∈ gmRels m := by simp [gmRels_eq]
    have hneg_mem : gmNegRel m ∈ gmRels m := by simp [gmRels_eq]
    have hpos_wt1 : wordWeight (fun _ => 1) (gmPosRel m) / 2 = m * (m + 3) / 4 := by
      rw [WeightedMap.wordWeight_one, gmPosRel_length, Nat.div_div_eq_div_mul]
    have hneg_wt1 : wordWeight (fun _ => 1) (gmNegRel m) / 2 = m * (m + 3) / 4 := by
      rw [WeightedMap.wordWeight_one, gmNegRel_length, Nat.div_div_eq_div_mul]
    rcases hz with hzX | hzY
    · obtain ⟨a₁, ha₁, hz'⟩ := Finset.mem_biUnion.mp hzX
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hz'
      have hprefA : ∀ a ∈ A, ∃ k ≤ (gmPosRel m).length,
          a = evalWord (gmRels m) ((gmPosRel m).take k) := by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
        rw [List.mem_toFinset] at hw
        simp only [gmBlockAList, List.mem_flatMap, List.mem_range, List.mem_map] at hw
        obtain ⟨i, hi, r, hr, rfl⟩ := hw
        have hpre := gmPrefixWord_repeat_prefix_gmPosRel hi (by omega : r ≤ i + 1)
        obtain ⟨t, ht⟩ := hpre
        refine ⟨(gmPrefixWord i ++ repeatWord [g0] r).length,
          by rw [← ht]; simp [List.length_append], ?_⟩
        rw [← ht, List.take_left]
      obtain ⟨k₁, hk₁, rfl⟩ := hprefA a₁ ha₁
      obtain ⟨k₂, hk₂, rfl⟩ := hprefA a₂ ha₂
      refine ⟨?_, ?_⟩
      · have h := cycle_diff_inWeightedBall_half sWeight hpos_mem k₁ k₂ hk₁ hk₂
        rwa [gmPosRel_sWeight] at h
      · have h := cycle_diff_inWeightedBall_half (fun _ => 1) hpos_mem k₁ k₂ hk₁ hk₂
        rwa [hpos_wt1] at h
    · obtain ⟨b₁, hb₁, hz'⟩ := Finset.mem_biUnion.mp hzY
      obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hz'
      have hprefB : ∀ b ∈ B, ∃ k ≤ (gmNegRel m).length,
          b = (evalWord (gmRels m) ((gmNegRel m).take k))⁻¹ := by
        intro b hb
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        rw [List.mem_toFinset] at hw
        simp only [gmBlockBList, List.mem_flatMap, List.mem_range, List.mem_map] at hw
        obtain ⟨j, hj, t, ht, rfl⟩ := hw
        have hpre := gmNegPrefix_repeat_prefix_gmNegRel hj (by omega : t ≤ j + 1)
        obtain ⟨s, hs⟩ := hpre
        let pref := negRelWord [g0] [g1] ((List.range j).map (· + 1)) ++ repeatWord [G0] t
        refine ⟨pref.length, by rw [← hs]; simp [pref, List.length_append], ?_⟩
        have htake : (gmNegRel m).take pref.length = pref := by rw [← hs, List.take_left]
        rw [htake, ← evalWord_wordInv]
        have hinv : wordInv pref = repeatWord [g0] t ++ gmSuffixWord j := by
          simp only [pref, wordInv_append, wordInv_repeatWord_G0, gmSuffixWord]
        rw [hinv]
      obtain ⟨k₁, hk₁, rfl⟩ := hprefB b₁ hb₁
      obtain ⟨k₂, hk₂, rfl⟩ := hprefB b₂ hb₂
      rw [inv_inv]
      refine ⟨?_, ?_⟩
      · have h := cycle_diff_inWeightedBall_half sWeight hneg_mem k₁ k₂ hk₁ hk₂
        rwa [gmNegRel_sWeight] at h
      · have h := cycle_diff_inWeightedBall_half (fun _ => 1) hneg_mem k₁ k₂ hk₁ hk₂
        rwa [hneg_wt1] at h

/-- Headline 6: exact half-girth support-only van Kampen barrier in `C'(λ)` (`∀ λ > 0`) and
weighted `C(m)`. -/
theorem gm_twoSidedUnitSupport_diameterBarrier :
    (∀ m : ℕ, 2 ≤ m →
      ∃ X Y : Finset (PresGroup (gmRels m)),
        (1 : PresGroup (gmRels m)) ∈ X ∧ (1 : PresGroup (gmRels m)) ∈ Y ∧
        (∀ x ∈ X, ∀ y ∈ Y, ¬ IsUniqueProduct X Y x y) ∧
        (∀ y ∈ Y, ∀ x ∈ X, ¬ IsUniqueProduct Y X y x) ∧
        (∀ z, z ∈ X ∨ z ∈ Y →
          InWeightedBall sWeight (gmRels m) (m / 2) z ∧
          InWeightedBall (fun _ => 1) (gmRels m) (m * (m + 3) / 4) z)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 20 ≤ m ∧
        SatisfiesWeightedCPrime (fun _ => 1) (gmRels m) lam ∧
        ∃ X Y : Finset (PresGroup (gmRels m)),
          (1 : PresGroup (gmRels m)) ∈ X ∧ (1 : PresGroup (gmRels m)) ∈ Y ∧
          (∀ x ∈ X, ∀ y ∈ Y, ¬ IsUniqueProduct X Y x y) ∧
          (∀ y ∈ Y, ∀ x ∈ X, ¬ IsUniqueProduct Y X y x) ∧
          (∀ z, z ∈ X ∨ z ∈ Y →
            InWeightedBall (fun _ => 1) (gmRels m) (m * (m + 3) / 4) z)) := by
  refine ⟨gm_twoSidedBarrier_for_m, ?_⟩
  intro lam hlam
  let m : ℕ := max 20 (Nat.ceil (4 / lam) + 1)
  have hm20 : 20 ≤ m := le_max_left _ _
  have hm_ceil : (4 / lam : ℚ) < (m : ℚ) := by
    have h1 : (Nat.ceil (4 / lam) : ℚ) < (Nat.ceil (4 / lam) + 1 : ℕ) := by push_cast; linarith
    have h2 : (4 / lam : ℚ) ≤ (Nat.ceil (4 / lam) : ℚ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (4 / lam) + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast le_max_right 20 (Nat.ceil (4 / lam) + 1)
    linarith
  have hbound : 4 * ((m : ℚ) - 1) < lam * ((m : ℚ) * ((m : ℚ) + 3)) := by
    have h4lt : (4 : ℚ) < lam * (m : ℚ) := (div_lt_iff₀ hlam).mp hm_ceil |> fun h ↦ by linarith
    have hm_pos : (0 : ℚ) < (m : ℚ) := by
      have h20q : (20 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm20
      linarith
    nlinarith
  have hcp := (gmRels_cPrime_of_bound m (by omega) lam hbound).1
  obtain ⟨X, Y, h1X, h1Y, hXY, hYX, hball⟩ := gm_twoSidedBarrier_for_m m (by omega)
  exact ⟨m, hm20, hcp, X, Y, h1X, h1Y, hXY, hYX, fun z hz ↦ (hball z hz).2⟩

end C0Units2.GmInstantiation
