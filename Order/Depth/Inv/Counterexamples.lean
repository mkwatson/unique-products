/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Basic
public import Order.Hyperbolic3.PeakFree.Barriers

import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples, finite-index jump, and `SL(2, ℂ)` symmetries: Theorems 7–10

This file proves Theorems 7, 8, 9, and 10:

* Theorem 7 (`pairingDepth_finiteIndex_jump`): subgroup monotonicity vs. index-2 jump from `0` to
  `⊤` on `PromislowG`.
* Theorem 8 (`two_torsion_depthZero_collapse`): 2-torsion collapse of `IsDepthPeakFree · 0` on
  `Multiplicative (ZMod 2)` without `NoOrderTwo`.
* Theorem 9 (`sl2Depth_trivially_top_on_diffuse`): `FreeGroup (Fin 2) × Multiplicative ℤ` is
  left-orderable and diffuse (`pairingDepth = 0`) yet has no faithful `SL(2, ℂ)` representation
  (`sl2Depth = ⊤`).
* Theorem 10 (`sl2Depth_and_symmetry`): `pairingDepth ≤ sl2Depth`, invariance/monotonicity of
  `sl2Depth`, and invariance of `sl2PairingDepth` under `GL(2, ℂ)` conjugation, complex
  conjugation, and sign twists.
-/

@[expose] public section

universe u v

namespace DepthInv.Counterexamples

open Complex Matrix Finset UPMech UPMech.Game UPMech.Hierarchy UPMech.SL2 DepthInv DepthInv.Basic

/-! ### Theorem 7: Finite-index behavior and Promislow's group -/

/-- **Theorem 7 (Finite-index behavior)**: passing to a subgroup (in particular of finite index)
never increases `pairingDepth`, whereas passing up by index `2` can jump from `0` to `⊤` even for
torsion-free groups (witnessed by Promislow's group `PromislowG` and its index-2 left-orderable
normal subgroup `promislowIndex2`). -/
theorem pairingDepth_finiteIndex_jump :
    (∀ {G : Type u} [Group G] (K : Subgroup G), pairingDepth K ≤ pairingDepth G) ∧
    IsMulTorsionFree PromislowG ∧ promislowIndex2.Normal ∧ promislowIndex2.index = 2 ∧
    pairingDepth promislowIndex2 = 0 ∧ pairingDepth PromislowG = ⊤ := by
  obtain ⟨htf, hN, hidx, _, hdiff, hnu⟩ :=
    UPMech.Barriers.promislow_indexTwo_leftOrderable_not_uniqueProds
  refine ⟨fun K ↦ DepthInv.Basic.pairingDepth_le_of_injective K.subtype Subtype.val_injective,
    htf, hN, hidx, ?_, ?_⟩
  · exact (DepthInv.Basic.pairingDepth_eq_zero_iff_diffuse promislowIndex2).1.mpr hdiff
  · by_contra hne
    exact hnu (DepthInv.Basic.uniqueProds_of_pairingDepth_lt_top (lt_top_iff_ne_top.mpr hne))

/-! ### Theorem 8: 2-torsion collapse counterexample -/

/-- **Theorem 8 (2-torsion collapse counterexample)**: without `NoOrderTwo`, `Multiplicative
(ZMod 2)` satisfies `IsDepthPeakFree P 0` for *every* separating pairing `P` despite failing both
`Collision.Diffuse` and `UniqueProds`, whereas `pairingDepth (Multiplicative (ZMod 2)) = ⊤`. -/
theorem two_torsion_depthZero_collapse :
    (∀ (Z : Type) (P : SeparatingPairing (Multiplicative (ZMod 2)) Z),
      IsDepthPeakFree P 0) ∧
    (∃ (Z : Type) (_ : SeparatingPairing (Multiplicative (ZMod 2)) Z), True) ∧
    ¬ Collision.Diffuse (Multiplicative (ZMod 2)) ∧
    ¬ UniqueProds (Multiplicative (ZMod 2)) ∧
    pairingDepth (Multiplicative (ZMod 2)) = ⊤ := by
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hx_ne : x ≠ 1 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact one_ne_zero h1
  have hx_sq : x * x = 1 := by
    apply Multiplicative.toAdd.injective
    change (1 : ZMod 2) + 1 = 0
    decide
  have hinv_self : ∀ g : Multiplicative (ZMod 2), g⁻¹ = g := by
    intro g
    apply Multiplicative.toAdd.injective
    change -g.toAdd = g.toAdd
    generalize g.toAdd = a
    fin_cases a <;> rfl
  have hnot_no2 : ¬ NoOrderTwo (Multiplicative (ZMod 2)) :=
    fun h2 ↦ hx_ne (h2 x hx_sq)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z P
    rw [isDepthPeakFree_zero_iff_no_badTriple]
    intro g p q hbad
    apply hbad.2.2.1
    rw [ω_shift_one, hinv_self g]
  · refine ⟨Multiplicative (ZMod 2),
      { act := fun g z ↦ g * z
        act_one := one_mul
        act_mul := fun g h z ↦ mul_assoc g h z
        ω := fun u v ↦ ((u⁻¹ * v).toAdd.val : ℂ)
        ω_inv := fun g u v ↦ by simp [mul_assoc]
        separates := fun _ ↦ ⟨1, 1, fun g _ h _ hne heq ↦ by
          apply hne
          have hv : g.toAdd.val = h.toAdd.val := by
            have hnat : ((g.toAdd.val : ℕ) : ℂ) = ((h.toAdd.val : ℕ) : ℂ) := by
              simpa using heq
            exact Nat.cast_injective hnat
          exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hv)⟩ }, trivial⟩
  · intro hdiff
    have _ := hdiff
    exact hnot_no2 noOrderTwo_of_isMulTorsionFree
  · intro hup
    let A : Finset (Multiplicative (ZMod 2)) := {1, x}
    have hAne : A.Nonempty := ⟨1, by simp [A]⟩
    obtain ⟨a, ha, b, hb, huniq⟩ := hup.uniqueMul_of_nonempty hAne hAne
    have hax : a * x ∈ A := by
      simp only [A, mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · right; simp
      · left; exact hx_sq
    have hxb : x * b ∈ A := by
      simp only [A, mem_insert, mem_singleton] at hb ⊢
      rcases hb with rfl | rfl
      · right; simp
      · left; exact hx_sq
    have hprod : (a * x) * (x * b) = a * b := by
      rw [mul_assoc, ← mul_assoc x x b, hx_sq, one_mul]
    have heq := (huniq hax hxb hprod).1
    exact hx_ne (mul_left_cancel (heq.trans (mul_one a).symm))
  · rw [pairingDepth_eq_top_iff]
    intro k ⟨h2, _⟩
    exact hnot_no2 h2

/-! ### Theorem 9: `F₂ × ℤ` is left-orderable and diffuse yet has no faithful `SL(2, ℂ)` rep -/

section FreeGroupOrderable

/-- Piecewise-linear strictly monotone bijection `[0, 4) → [0, 4)` on `ℚ` stretching `[0, 1)` to
`[0, 3)` and compressing `[1, 4)` to `[3, 4)`. -/
private def plFwd (t : ℚ) : ℚ :=
  if t < 1 then 3 * t else 3 + (t - 1) / 3

/-- Inverse of `plFwd` on `[0, 4)`. -/
private def plInv (s : ℚ) : ℚ :=
  if s < 3 then s / 3 else 1 + 3 * (s - 3)

private lemma plFwd_mem {t : ℚ} (h0 : 0 ≤ t) (h4 : t < 4) : 0 ≤ plFwd t ∧ plFwd t < 4 := by
  dsimp only [plFwd]
  split_ifs <;> constructor <;> linarith

private lemma plInv_mem {s : ℚ} (h0 : 0 ≤ s) (h4 : s < 4) : 0 ≤ plInv s ∧ plInv s < 4 := by
  dsimp only [plInv]
  split_ifs <;> constructor <;> linarith

private lemma plInv_plFwd {t : ℚ} : plInv (plFwd t) = t := by
  dsimp only [plFwd, plInv]
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · linarith
  · linarith

private lemma plFwd_plInv {s : ℚ} : plFwd (plInv s) = s := by
  dsimp only [plFwd, plInv]
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · linarith
  · linarith

private lemma plFwd_strictMono : StrictMono plFwd := by
  intro a b hab
  dsimp only [plFwd]
  split_ifs <;> linarith

/-- Explicit `4`-periodic piecewise-linear order-automorphism `α : ℚ ≃o ℚ` expanding
`(4k + 2, 4k + 3)` to `(4k + 1, 4k + 4)` and compressing `(4k + 3, 4k + 6)` into
`(4k + 4, 4k + 5)`. -/
private def pingAlphaFun (x : ℚ) : ℚ :=
  let k : ℤ := ⌊(x - 2) / 4⌋
  4 * (k : ℚ) + 1 + plFwd ((x - 2) - 4 * (k : ℚ))

private def pingAlphaInvFun (y : ℚ) : ℚ :=
  let k : ℤ := ⌊(y - 1) / 4⌋
  4 * (k : ℚ) + 2 + plInv ((y - 1) - 4 * (k : ℚ))

private lemma rem4_bounds (z : ℚ) :
    0 ≤ z - 4 * (⌊z / 4⌋ : ℚ) ∧ z - 4 * (⌊z / 4⌋ : ℚ) < 4 := by
  have h1 : (⌊z / 4⌋ : ℚ) ≤ z / 4 := Int.floor_le (z / 4)
  have h2 : z / 4 < (⌊z / 4⌋ : ℚ) + 1 := Int.lt_floor_add_one (z / 4)
  constructor <;> linarith

private lemma floor_div4_eq {z : ℚ} {k : ℤ} (h0 : 0 ≤ z - 4 * (k : ℚ))
    (h4 : z - 4 * (k : ℚ) < 4) : ⌊z / 4⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor <;> linarith

private lemma pingAlphaInv_pingAlpha (x : ℚ) : pingAlphaInvFun (pingAlphaFun x) = x := by
  dsimp only [pingAlphaFun, pingAlphaInvFun]
  set k : ℤ := ⌊(x - 2) / 4⌋
  set t : ℚ := (x - 2) - 4 * (k : ℚ)
  have ht := rem4_bounds (x - 2)
  have hf := plFwd_mem ht.1 ht.2
  have hsub : 4 * (k : ℚ) + 1 + plFwd t - 1 - 4 * (k : ℚ) = plFwd t := by ring
  have hfl : ⌊(4 * (k : ℚ) + 1 + plFwd t - 1) / 4⌋ = k :=
    floor_div4_eq (by linarith) (by linarith)
  rw [hfl]
  have hsub2 : 4 * (k : ℚ) + 1 + plFwd t - 1 - 4 * (k : ℚ) = plFwd t := by ring
  rw [hsub2, plInv_plFwd]
  dsimp only [t]
  ring

private lemma pingAlpha_pingAlphaInv (y : ℚ) : pingAlphaFun (pingAlphaInvFun y) = y := by
  dsimp only [pingAlphaFun, pingAlphaInvFun]
  set k : ℤ := ⌊(y - 1) / 4⌋
  set s : ℚ := (y - 1) - 4 * (k : ℚ)
  have hs := rem4_bounds (y - 1)
  have hi := plInv_mem hs.1 hs.2
  have hfl : ⌊(4 * (k : ℚ) + 2 + plInv s - 2) / 4⌋ = k :=
    floor_div4_eq (by linarith) (by linarith)
  rw [hfl]
  have hsub2 : 4 * (k : ℚ) + 2 + plInv s - 2 - 4 * (k : ℚ) = plInv s := by ring
  rw [hsub2, plFwd_plInv]
  dsimp only [s]
  ring

private lemma pingAlpha_strictMono : StrictMono pingAlphaFun := by
  intro x y hxy
  dsimp only [pingAlphaFun]
  set kx : ℤ := ⌊(x - 2) / 4⌋
  set ky : ℤ := ⌊(y - 2) / 4⌋
  have hle : kx ≤ ky := Int.floor_mono (by linarith)
  have hx := rem4_bounds (x - 2)
  have hy := rem4_bounds (y - 2)
  have hfx := plFwd_mem hx.1 hx.2
  have hfy := plFwd_mem hy.1 hy.2
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq]
    have hlt_t : x - 2 - 4 * (ky : ℚ) < y - 2 - 4 * (ky : ℚ) := by linarith
    have := plFwd_strictMono hlt_t
    linarith
  · have hstep : (kx : ℚ) + 1 ≤ (ky : ℚ) := by exact_mod_cast hlt
    linarith

private def pingAlpha : ℚ ≃o ℚ where
  toFun := pingAlphaFun
  invFun := pingAlphaInvFun
  left_inv := pingAlphaInv_pingAlpha
  right_inv := pingAlpha_pingAlphaInv
  map_rel_iff' := pingAlpha_strictMono.le_iff_le

/-- Second ping-pong generator `β(x) = α(x - 1) + 1` in `ℚ ≃o ℚ`. -/
private def pingBeta : ℚ ≃o ℚ :=
  ((OrderIso.addRight (-1 : ℚ)).trans pingAlpha).trans (OrderIso.addRight (1 : ℚ))

/-- The four pairwise disjoint `4`-periodic open interval families `I_r = ⋃ k, (4k + r, 4k + r + 1)`
indexed by `r : Fin 4`. -/
private def pingReg (r : Fin 4) (x : ℚ) : Prop :=
  ∃ k : ℤ, 4 * (k : ℚ) + (r.val : ℚ) < x ∧ x < 4 * (k : ℚ) + (r.val : ℚ) + 1

private lemma pingReg_disjoint {r₁ r₂ : Fin 4} (hne : r₁ ≠ r₂) {x : ℚ}
    (h1 : pingReg r₁ x) (h2 : pingReg r₂ x) : False := by
  obtain ⟨k₁, hl1, hu1⟩ := h1
  obtain ⟨k₂, hl2, hu2⟩ := h2
  have hdiff : (4 * k₁ + (r₁.val : ℤ) : ℤ) = 4 * k₂ + (r₂.val : ℤ) := by
    have h1' : ((4 * k₁ + (r₁.val : ℤ) : ℤ) : ℚ) < x ∧
        x < ((4 * k₁ + (r₁.val : ℤ) + 1 : ℤ) : ℚ) := by push_cast; exact ⟨hl1, hu1⟩
    have h2' : ((4 * k₂ + (r₂.val : ℤ) : ℤ) : ℚ) < x ∧
        x < ((4 * k₂ + (r₂.val : ℤ) + 1 : ℤ) : ℚ) := by push_cast; exact ⟨hl2, hu2⟩
    have hlt1 : (4 * k₁ + (r₁.val : ℤ) : ℤ) < 4 * k₂ + (r₂.val : ℤ) + 1 := by
      exact_mod_cast h1'.1.trans h2'.2
    have hlt2 : (4 * k₂ + (r₂.val : ℤ) : ℤ) < 4 * k₁ + (r₁.val : ℤ) + 1 := by
      exact_mod_cast h2'.1.trans h1'.2
    omega
  have hr : r₁.val = r₂.val := by omega
  exact hne (Fin.ext hr)

private lemma pingReg_nonempty (r : Fin 4) : ∃ x : ℚ, pingReg r x :=
  ⟨(r.val : ℚ) + 1 / 2, 0, by simp, by simp; norm_num⟩

private lemma pingReg_add_one {r : Fin 4} {x : ℚ} (hx : pingReg r x) :
    pingReg ⟨(r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ (x + 1) := by
  obtain ⟨k, hl, hu⟩ := hx
  fin_cases r
  · exact ⟨k, by simp at hl ⊢; linarith, by simp at hu ⊢; linarith⟩
  · exact ⟨k, by simp at hl ⊢; linarith, by simp at hu ⊢; linarith⟩
  · exact ⟨k, by simp at hl ⊢; linarith, by simp at hu ⊢; linarith⟩
  · refine ⟨k + 1, ?_, ?_⟩
    · simp only [Nat.reduceAdd, Nat.mod_self, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_one]
      simp at hl; linarith
    · simp only [Nat.reduceAdd, Nat.mod_self, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_one]
      simp at hu; linarith

private lemma pingReg_sub_one {r : Fin 4} {x : ℚ} (hx : pingReg r x) :
    pingReg ⟨(r.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ (x - 1) := by
  obtain ⟨k, hl, hu⟩ := hx
  fin_cases r
  · refine ⟨k - 1, ?_, ?_⟩
    · simp only [zero_add, Nat.reduceMod, Nat.cast_ofNat, Int.cast_sub, Int.cast_one]
      simp at hl; linarith
    · simp only [zero_add, Nat.reduceMod, Nat.cast_ofNat, Int.cast_sub, Int.cast_one]
      simp at hu; linarith
  · exact ⟨k, by simp at hl ⊢; linarith, by simp at hu ⊢; linarith⟩
  · exact ⟨k, by simp at hl ⊢; linarith, by simp at hu ⊢; linarith⟩
  · exact ⟨k, by simp at hl ⊢; linarith, by simp at hu ⊢; linarith⟩

/-- `pingAlpha` maps `I_3 ∪ I_0 ∪ I_1` into `I_0`. -/
private lemma pingAlpha_maps {r : Fin 4} (hr : r ≠ 2) {x : ℚ} (hx : pingReg r x) :
    pingReg 0 (pingAlpha x) := by
  obtain ⟨k, hl, hu⟩ := hx
  have hcase : ∃ m : ℤ, 4 * (m : ℚ) + 3 < x ∧ x < 4 * (m : ℚ) + 6 := by
    fin_cases r
    · refine ⟨k - 1, ?_, ?_⟩ <;> (simp at hl hu; push_cast; linarith)
    · refine ⟨k - 1, ?_, ?_⟩ <;> (simp at hl hu; push_cast; linarith)
    · exact (hr rfl).elim
    · refine ⟨k, ?_, ?_⟩ <;> (simp at hl hu; linarith)
  obtain ⟨m, hml, hmu⟩ := hcase
  have hfl : ⌊(x - 2) / 4⌋ = m := floor_div4_eq (by linarith) (by linarith)
  change pingReg 0 (pingAlphaFun x)
  dsimp only [pingAlphaFun]
  rw [hfl]
  have ht1 : ¬ (x - 2 - 4 * (m : ℚ) < 1) := by linarith
  dsimp only [plFwd]
  rw [ite_eq_right fun h ↦ (ht1 h).elim]
  refine ⟨m + 1, ?_, ?_⟩
  · simp; linarith
  · simp; linarith

/-- `pingAlpha⁻¹` maps `I_1 ∪ I_2 ∪ I_3` into `I_2`. -/
private lemma pingAlpha_inv_maps {r : Fin 4} (hr : r ≠ 0) {x : ℚ} (hx : pingReg r x) :
    pingReg 2 (pingAlpha.symm x) := by
  obtain ⟨k, hl, hu⟩ := hx
  have hcase : 4 * (k : ℚ) + 1 < x ∧ x < 4 * (k : ℚ) + 4 := by
    fin_cases r
    · exact (hr rfl).elim
    · simp at hl hu; constructor <;> linarith
    · simp at hl hu; constructor <;> linarith
    · simp at hl hu; constructor <;> linarith
  have hfl : ⌊(x - 1) / 4⌋ = k := floor_div4_eq (by linarith) (by linarith)
  change pingReg 2 (pingAlphaInvFun x)
  dsimp only [pingAlphaInvFun]
  rw [hfl]
  have hs : x - 1 - 4 * (k : ℚ) < 3 := by linarith
  dsimp only [plInv]
  simp only [hs, ↓reduceIte]
  refine ⟨k, ?_, ?_⟩
  · simp; linarith
  · simp; linarith

/-- `pingBeta` maps `I_0 ∪ I_1 ∪ I_2` into `I_1`. -/
private lemma pingBeta_maps {r : Fin 4} (hr : r ≠ 3) {x : ℚ} (hx : pingReg r x) :
    pingReg 1 (pingBeta x) := by
  have hsub := pingReg_sub_one hx
  have hne2 : (⟨(r.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ 2 := by
    fin_cases r <;> simp_all
  have ha := pingAlpha_maps hne2 hsub
  have hadd := pingReg_add_one ha
  simpa [pingBeta, sub_eq_add_neg] using hadd

/-- `pingBeta⁻¹` maps `I_2 ∪ I_3 ∪ I_0` into `I_3`. -/
private lemma pingBeta_inv_maps {r : Fin 4} (hr : r ≠ 1) {x : ℚ} (hx : pingReg r x) :
    pingReg 3 (pingBeta.symm x) := by
  have hsub := pingReg_sub_one hx
  have hne0 : (⟨(r.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ 0 := by
    fin_cases r <;> simp_all
  have ha := pingAlpha_inv_maps hne0 hsub
  have hadd := pingReg_add_one ha
  simpa [pingBeta, sub_eq_add_neg] using hadd

/-- Target region of a signed generator `(i, b) : Fin 2 × Bool`. -/
private def letterTarget : Fin 2 × Bool → Fin 4
  | (⟨0, _⟩, true) => 0
  | (⟨0, _⟩, false) => 2
  | (⟨1, _⟩, true) => 1
  | (⟨1, _⟩, false) => 3

/-- Forbidden input region of a signed generator `(i, b)` (the target of its inverse). -/
private def letterForbid : Fin 2 × Bool → Fin 4
  | (⟨0, _⟩, true) => 2
  | (⟨0, _⟩, false) => 0
  | (⟨1, _⟩, true) => 3
  | (⟨1, _⟩, false) => 1

/-- Wrapper around `ℚ ≃o ℚ` with the standard composition group structure `(f * g) x = f (g x)`. -/
@[ext]
private structure RatAut where
  iso : ℚ ≃o ℚ

private instance : Group RatAut where
  mul f g := ⟨g.iso.trans f.iso⟩
  one := ⟨OrderIso.refl ℚ⟩
  inv f := ⟨f.iso.symm⟩
  mul_assoc f g h := by ext x; rfl
  one_mul f := by ext x; rfl
  mul_one f := by ext x; rfl
  inv_mul_cancel f := by
    apply RatAut.ext; ext x; exact f.iso.symm_apply_apply x

/-- Homomorphism `FreeGroup (Fin 2) →* RatAut` sending `0 ↦ pingAlpha`, `1 ↦ pingBeta`. -/
private def freeToOrderIso : FreeGroup (Fin 2) →* RatAut :=
  FreeGroup.lift fun i ↦ if i = 0 then ⟨pingAlpha⟩ else ⟨pingBeta⟩

/-- Evaluate a single signed letter of `FreeGroup (Fin 2)` in `RatAut`. -/
private lemma freeToOrderIso_eval_letter (l : Fin 2 × Bool) {r : Fin 4}
    (hr : r ≠ letterForbid l) {x : ℚ} (hx : pingReg r x) :
    pingReg (letterTarget l) ((freeToOrderIso (FreeGroup.mk [l])).iso x) := by
  rcases l with ⟨i, b⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> cases b
  · have hmk : freeToOrderIso (FreeGroup.mk [(0, false)]) = (⟨pingAlpha⟩ : RatAut)⁻¹ := by
      have : FreeGroup.mk [(0, false)] = (FreeGroup.of (0 : Fin 2))⁻¹ := rfl
      rw [this, map_inv, freeToOrderIso, FreeGroup.lift_apply_of]
      simp
    rw [hmk]
    exact pingAlpha_inv_maps hr hx
  · have hmk : freeToOrderIso (FreeGroup.mk [(0, true)]) = ⟨pingAlpha⟩ := by
      have : FreeGroup.mk [(0, true)] = FreeGroup.of (0 : Fin 2) := rfl
      rw [this, freeToOrderIso, FreeGroup.lift_apply_of]
      simp
    rw [hmk]
    exact pingAlpha_maps hr hx
  · have hmk : freeToOrderIso (FreeGroup.mk [(1, false)]) = (⟨pingBeta⟩ : RatAut)⁻¹ := by
      have : FreeGroup.mk [(1, false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
      rw [this, map_inv, freeToOrderIso, FreeGroup.lift_apply_of]
      simp
    rw [hmk]
    exact pingBeta_inv_maps hr hx
  · have hmk : freeToOrderIso (FreeGroup.mk [(1, true)]) = ⟨pingBeta⟩ := by
      have : FreeGroup.mk [(1, true)] = FreeGroup.of (1 : Fin 2) := rfl
      rw [this, freeToOrderIso, FreeGroup.lift_apply_of]
      simp
    rw [hmk]
    exact pingBeta_maps hr hx

private lemma letterTarget_ne_forbid {l₁ l₂ : Fin 2 × Bool}
    (h : l₁.1 = l₂.1 → l₁.2 = l₂.2) :
    letterTarget l₂ ≠ letterForbid l₁ := by
  rcases l₁ with ⟨i₁, b₁⟩
  rcases l₂ with ⟨i₂, b₂⟩
  have h1 : i₁ = 0 ∨ i₁ = 1 := by omega
  have h2 : i₂ = 0 ∨ i₂ = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    cases b₁ <;> cases b₂ <;> simp_all [letterTarget, letterForbid]

/-- Ping-pong induction on nonempty reduced words of `FreeGroup (Fin 2)`. -/
private lemma freeToOrderIso_word_maps :
    ∀ (L : List (Fin 2 × Bool)), FreeGroup.IsReduced L → ∀ (hne : L ≠ []),
      ∀ {r : Fin 4}, r ≠ letterForbid (L.getLast hne) →
      ∀ {x : ℚ}, pingReg r x →
      pingReg (letterTarget (L.head hne)) ((freeToOrderIso (FreeGroup.mk L)).iso x) := by
  intro L
  induction L with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons l₁ rest ih =>
    intro hred _ r hr x hx
    cases rest with
    | nil =>
      exact freeToOrderIso_eval_letter l₁ hr hx
    | cons l₂ tail =>
      have hred_cons : (l₁.1 = l₂.1 → l₁.2 = l₂.2) ∧ FreeGroup.IsReduced (l₂ :: tail) := by
        simpa [FreeGroup.IsReduced] using hred
      have hne_tail : l₂ :: tail ≠ [] := List.cons_ne_nil _ _
      have hlast : (l₁ :: l₂ :: tail).getLast (List.cons_ne_nil _ _) =
          (l₂ :: tail).getLast hne_tail := rfl
      rw [hlast] at hr
      have hmid := ih hred_cons.2 hne_tail hr hx
      have hne_f : letterTarget l₂ ≠ letterForbid l₁ := letterTarget_ne_forbid hred_cons.1
      have hsplit : FreeGroup.mk (l₁ :: l₂ :: tail) =
          FreeGroup.mk [l₁] * FreeGroup.mk (l₂ :: tail) := rfl
      rw [hsplit, map_mul]
      exact freeToOrderIso_eval_letter l₁ hne_f hmid

/-- `freeToOrderIso : FreeGroup (Fin 2) →* RatAut` is injective. -/
private lemma freeToOrderIso_injective : Function.Injective freeToOrderIso := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  let L := FreeGroup.toWord w
  have hL_ne : L ≠ [] := fun hemp ↦ hne (FreeGroup.toWord_eq_nil_iff.mp hemp)
  have hred : FreeGroup.IsReduced L :=
    FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w)
  -- Among the 4 regions `Fin 4`, pick one avoiding `letterForbid (last)` and `letterTarget (head)`.
  have hex : ∃ r : Fin 4, r ≠ letterForbid (L.getLast hL_ne) ∧ r ≠ letterTarget (L.head hL_ne) := by
    generalize letterForbid (L.getLast hL_ne) = r₁
    generalize letterTarget (L.head hL_ne) = r₂
    fin_cases r₁ <;> fin_cases r₂
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨r, hrf, hrt⟩ := hex
  obtain ⟨x, hx⟩ := pingReg_nonempty r
  have hmaps := freeToOrderIso_word_maps L hred hL_ne hrf hx
  rw [FreeGroup.mk_toWord, hw] at hmaps
  exact pingReg_disjoint hrt hx hmaps

/-- `RatAut` is left-orderable via lexicographic evaluation on an enumeration of `ℚ`. -/
private lemma isLeftOrderable_orderIso_rat : Collision.IsLeftOrderable RatAut := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let lt : RatAut → RatAut → Prop := fun f g ↦
    ∃ n : ℕ, (∀ m < n, f.iso (e m) = g.iso (e m)) ∧ f.iso (e n) < g.iso (e n)
  have hlt_irr : ∀ f, ¬ lt f f := by
    rintro f ⟨n, _, hlt⟩
    exact lt_irrefl _ hlt
  have hlt_trans : ∀ f g h, lt f g → lt g h → lt f h := by
    rintro f g h ⟨n₁, heq₁, hlt₁⟩ ⟨n₂, heq₂, hlt₂⟩
    rcases lt_trichotomy n₁ n₂ with h12 | rfl | h21
    · refine ⟨n₁, fun m hm ↦ (heq₁ m hm).trans (heq₂ m (hm.trans h12)), ?_⟩
      rwa [← heq₂ n₁ h12]
    · exact ⟨n₁, fun m hm ↦ (heq₁ m hm).trans (heq₂ m hm), hlt₁.trans hlt₂⟩
    · refine ⟨n₂, fun m hm ↦ (heq₁ m (hm.trans h21)).trans (heq₂ m hm), ?_⟩
      rwa [heq₁ n₂ h21]
  have hlt_asym : ∀ f g, lt f g → ¬ lt g f := fun f g h1 h2 ↦ hlt_irr f (hlt_trans f g f h1 h2)
  have hlt_tri : ∀ f g, f ≠ g → lt f g ∨ lt g f := by
    intro f g hne
    have hex : ∃ n : ℕ, f.iso (e n) ≠ g.iso (e n) := by
      by_contra hall
      push Not at hall
      apply hne
      cases f; cases g; congr 1
      ext q
      obtain ⟨n, rfl⟩ := he q
      exact hall n
    let n := Nat.find hex
    have hmin : ∀ m < n, f.iso (e m) = g.iso (e m) := fun m hm ↦ by
      by_contra hne'
      exact Nat.find_min hex hm hne'
    have hspec : f.iso (e n) ≠ g.iso (e n) := Nat.find_spec hex
    rcases lt_or_gt_of_ne hspec with h1 | h2
    · exact Or.inl ⟨n, hmin, h1⟩
    · exact Or.inr ⟨n, fun m hm ↦ (hmin m hm).symm, h2⟩
  let le : RatAut → RatAut → Prop := fun f g ↦ f = g ∨ lt f g
  let instLO : LinearOrder RatAut :=
    { le := le
      lt := lt
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun f g h hfg hgh ↦ by
        rcases hfg with rfl | hfg'
        · exact hgh
        · rcases hgh with rfl | hgh'
          · exact Or.inr hfg'
          · exact Or.inr (hlt_trans f g h hfg' hgh')
      le_antisymm := fun f g hfg hgf ↦ by
        rcases hfg with rfl | hfg'
        · rfl
        · rcases hgf with rfl | hgf'
          · rfl
          · exact (hlt_asym f g hfg' hgf').elim
      le_total := fun f g ↦ by
        by_cases h : f = g
        · exact Or.inl (Or.inl h)
        · rcases hlt_tri f g h with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2)
      lt_iff_le_not_ge := fun f g ↦ by
        constructor
        · intro h
          refine ⟨Or.inr h, fun hge ↦ ?_⟩
          rcases hge with rfl | h'
          · exact hlt_irr _ h
          · exact hlt_asym _ _ h h'
        · rintro ⟨rfl | h, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · exact h
      min := fun a b ↦ @ite _ (le a b) (Classical.decRel le a b) a b
      max := fun a b ↦ @ite _ (le a b) (Classical.decRel le a b) b a
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl
      toDecidableLE := Classical.decRel le }
  refine ⟨instLO, ⟨fun h f g hfg ↦ ?_⟩⟩
  obtain ⟨n, heq, hlt⟩ := hfg
  refine ⟨n, fun m hm ↦ ?_, ?_⟩
  · change h.iso (f.iso (e m)) = h.iso (g.iso (e m))
    rw [heq m hm]
  · change h.iso (f.iso (e n)) < h.iso (g.iso (e n))
    exact h.iso.strictMono hlt

/-- `FreeGroup (Fin 2)` is left-orderable. -/
private lemma isLeftOrderable_freeGroup_fin2 : Collision.IsLeftOrderable (FreeGroup (Fin 2)) :=
  isLeftOrderable_orderIso_rat.of_injective freeToOrderIso freeToOrderIso_injective

/-- Product of two left-orderable groups is left-orderable (lexicographic product order). -/
private lemma isLeftOrderable_prod {G H : Type*} [Group G] [Group H]
    (hG : Collision.IsLeftOrderable G) (hH : Collision.IsLeftOrderable H) :
    Collision.IsLeftOrderable (G × H) := by
  classical
  obtain ⟨instG, monoG⟩ := hG
  obtain ⟨instH, monoH⟩ := hH
  let lt : G × H → G × H → Prop := fun x y ↦ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
  let le : G × H → G × H → Prop := fun x y ↦ x = y ∨ lt x y
  have hlt_irr : ∀ x, ¬ lt x x := by
    rintro x (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hlt_trans : ∀ x y z, lt x y → lt y z → lt x z := by
    rintro x y z (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩
  let instLO : LinearOrder (G × H) :=
    { le := le
      lt := lt
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | h1
        · exact hyz
        · rcases hyz with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (hlt_trans x y z h1 h2)
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | h1
        · rfl
        · rcases hyx with rfl | h2
          · rfl
          · exact (hlt_irr x (hlt_trans x y x h1 h2)).elim
      le_total := fun x y ↦ by
        rcases lt_trichotomy x.1 y.1 with h1 | e1 | h1
        · exact Or.inl (Or.inr (Or.inl h1))
        · rcases lt_trichotomy x.2 y.2 with h2 | e2 | h2
          · exact Or.inl (Or.inr (Or.inr ⟨e1, h2⟩))
          · exact Or.inl (Or.inl (Prod.ext e1 e2))
          · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, h2⟩))
        · exact Or.inr (Or.inr (Or.inl h1))
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · intro h
          refine ⟨Or.inr h, fun hge ↦ ?_⟩
          rcases hge with rfl | h'
          · exact hlt_irr _ h
          · exact hlt_irr _ (hlt_trans _ _ _ h h')
        · rintro ⟨rfl | h, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · exact h
      min := fun a b ↦ @ite _ (le a b) (Classical.decRel le a b) a b
      max := fun a b ↦ @ite _ (le a b) (Classical.decRel le a b) b a
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl
      toDecidableLE := Classical.decRel le }
  refine ⟨instLO, ⟨fun a x y hxy ↦ ?_⟩⟩
  rcases hxy with h1 | ⟨e1, h2⟩
  · exact Or.inl (mul_lt_mul_right h1 a.1)
  · exact Or.inr ⟨by simp [e1], mul_lt_mul_right h2 a.2⟩

/-- In `M₂(ℂ)`, every matrix commuting with a non-scalar matrix `Z` is a linear combination
`α • 1 + β • Z`, so any two matrices commuting with `Z` commute with each other. -/
private lemma mat2_commute_of_commute_nonscalar {Z A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hns : Z 0 1 ≠ 0 ∨ Z 1 0 ≠ 0 ∨ Z 0 0 ≠ Z 1 1)
    (hAZ : A * Z = Z * A) (hBZ : B * Z = Z * B) : A * B = B * A := by
  have hspan : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * Z = Z * M →
      ∃ α β : ℂ, M = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + β • Z := by
    intro M hMZ
    have h00 : M 0 1 * Z 1 0 = Z 0 1 * M 1 0 := by
      have h := congrFun (congrFun hMZ 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination h
    have h01 : (M 0 0 - M 1 1) * Z 0 1 = M 0 1 * (Z 0 0 - Z 1 1) := by
      have h := congrFun (congrFun hMZ 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination h
    have h10 : (M 0 0 - M 1 1) * Z 1 0 = M 1 0 * (Z 0 0 - Z 1 1) := by
      have h := congrFun (congrFun hMZ 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination -h
    rcases hns with h01_ne | h10_ne | hdiag_ne
    · refine ⟨M 0 0 - (M 0 1 / Z 0 1) * Z 0 0, M 0 1 / Z 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero, zero_add,
        ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, not_false_eq_true]
      · ring
      · field_simp [h01_ne]
      · field_simp [h01_ne]; linear_combination -h00
      · field_simp [h01_ne]; linear_combination -h01
    · refine ⟨M 0 0 - (M 1 0 / Z 1 0) * Z 0 0, M 1 0 / Z 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero, zero_add,
        ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, not_false_eq_true]
      · ring
      · field_simp [h10_ne]; linear_combination h00
      · field_simp [h10_ne]
      · field_simp [h10_ne]; linear_combination -h10
    · by_cases hz01 : Z 0 1 ≠ 0
      · refine ⟨M 0 0 - (M 0 1 / Z 0 1) * Z 0 0, M 0 1 / Z 0 1, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero, zero_add,
          ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, not_false_eq_true]
        · ring
        · field_simp [hz01]
        · field_simp [hz01]; linear_combination -h00
        · field_simp [hz01]; linear_combination -h01
      · push Not at hz01
        by_cases hz10 : Z 1 0 ≠ 0
        · refine ⟨M 0 0 - (M 1 0 / Z 1 0) * Z 0 0, M 1 0 / Z 1 0, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero, zero_add,
            ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, not_false_eq_true]
          · ring
          · field_simp [hz10]; linear_combination h00
          · field_simp [hz10]
          · field_simp [hz10]; linear_combination -h10
        · push Not at hz10
          have hsub : Z 0 0 - Z 1 1 ≠ 0 := sub_ne_zero.mpr hdiag_ne
          have hm01 : M 0 1 = 0 := by
            rw [hz01, mul_zero] at h01
            exact (mul_eq_zero.mp h01.symm).resolve_right hsub
          have hm10 : M 1 0 = 0 := by
            rw [hz10, mul_zero] at h10
            exact (mul_eq_zero.mp h10.symm).resolve_right hsub
          let β := (M 0 0 - M 1 1) / (Z 0 0 - Z 1 1)
          refine ⟨M 0 0 - β * Z 0 0, β, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero, zero_add,
            ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, not_false_eq_true,
            hz01, hz10, hm01, hm10]
          · ring
          · dsimp only [β]; field_simp [hsub]; ring
  obtain ⟨α₁, β₁, hA⟩ := hspan A hAZ
  obtain ⟨α₂, β₂, hB⟩ := hspan B hBZ
  rw [hA, hB]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 9 (Trivial infinity of `sl2Depth` on diffuse groups)**: `FreeGroup (Fin 2) ×
Multiplicative ℤ` is left-orderable and diffuse (`pairingDepth = 0`), yet admits no injective
homomorphism into `SL(2, ℂ)`, so `sl2Depth` evaluates to `⊤`. -/
theorem sl2Depth_trivially_top_on_diffuse :
    Collision.IsLeftOrderable (FreeGroup (Fin 2) × Multiplicative ℤ) ∧
    Collision.Diffuse (FreeGroup (Fin 2) × Multiplicative ℤ) ∧
    pairingDepth (FreeGroup (Fin 2) × Multiplicative ℤ) = 0 ∧
    (∀ ρ : FreeGroup (Fin 2) × Multiplicative ℤ →* SL2C, ¬ Function.Injective ρ) ∧
    sl2Depth (FreeGroup (Fin 2) × Multiplicative ℤ) = ⊤ := by
  have hloZ : Collision.IsLeftOrderable (Multiplicative ℤ) :=
    ⟨inferInstance, ⟨fun a b c hbc ↦ by
      change a.toAdd + b.toAdd < a.toAdd + c.toAdd
      have hlt : b.toAdd < c.toAdd := hbc
      omega⟩⟩
  have hlo : Collision.IsLeftOrderable (FreeGroup (Fin 2) × Multiplicative ℤ) :=
    isLeftOrderable_prod isLeftOrderable_freeGroup_fin2 hloZ
  have hdiff : Collision.Diffuse (FreeGroup (Fin 2) × Multiplicative ℤ) := hlo.diffuse
  have hpd0 : pairingDepth (FreeGroup (Fin 2) × Multiplicative ℤ) = 0 :=
    (DepthInv.Basic.pairingDepth_eq_zero_iff_diffuse _).1.mpr hdiff
  have hno_inj : ∀ ρ : FreeGroup (Fin 2) × Multiplicative ℤ →* SL2C, ¬ Function.Injective ρ := by
    intro ρ hρ
    let x0 : FreeGroup (Fin 2) := FreeGroup.of 0
    let x1 : FreeGroup (Fin 2) := FreeGroup.of 1
    let z1 : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    let A : SL2C := ρ (x0, 1)
    let B : SL2C := ρ (x1, 1)
    let Z : SL2C := ρ (1, z1)
    have hAZ : A.1 * Z.1 = Z.1 * A.1 := by
      have h1 : (x0, (1 : Multiplicative ℤ)) * (1, z1) = (1, z1) * (x0, 1) := by
        ext <;> simp
      have h2 := congrArg (fun g ↦ (ρ g).1) h1
      simpa only [map_mul, Matrix.SpecialLinearGroup.coe_mul] using h2
    have hBZ : B.1 * Z.1 = Z.1 * B.1 := by
      have h1 : (x1, (1 : Multiplicative ℤ)) * (1, z1) = (1, z1) * (x1, 1) := by
        ext <;> simp
      have h2 := congrArg (fun g ↦ (ρ g).1) h1
      simpa only [map_mul, Matrix.SpecialLinearGroup.coe_mul] using h2
    have hZsq : Z * Z ≠ 1 := by
      intro h1
      have h2 : ρ ((1, z1) * (1, z1)) = ρ 1 := by
        rw [map_mul, map_one]; exact h1
      have h3 := congrArg (fun p : FreeGroup (Fin 2) × Multiplicative ℤ ↦ p.2.toAdd) (hρ h2)
      change z1.toAdd + z1.toAdd = 0 at h3
      dsimp only [z1] at h3
      norm_num at h3
    have hns : Z.1 0 1 ≠ 0 ∨ Z.1 1 0 ≠ 0 ∨ Z.1 0 0 ≠ Z.1 1 1 := by
      by_contra hsc
      push Not at hsc
      obtain ⟨h01, h10, hdiag⟩ := hsc
      have hdet := sl2_det Z
      rw [h01, h10, mul_zero, sub_zero, ← hdiag] at hdet
      apply hZsq
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← hdiag, hdet]
    have hAB : A * B = B * A := Subtype.ext (mat2_commute_of_commute_nonscalar hns hAZ hBZ)
    have hcomm : (x0 * x1, (1 : Multiplicative ℤ)) = (x1 * x0, 1) := by
      apply hρ
      have hL : (x0 * x1, (1 : Multiplicative ℤ)) = (x0, 1) * (x1, 1) := by ext <;> simp
      have hR : (x1 * x0, (1 : Multiplicative ℤ)) = (x1, 1) * (x0, 1) := by ext <;> simp
      rw [hL, hR, map_mul, map_mul]
      exact hAB
    have hx01 : x0 * x1 = x1 * x0 := congrArg Prod.fst hcomm
    -- Show `FreeGroup.of 0 * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0` via `toWord`.
    have hne_word : FreeGroup.toWord (x0 * x1) ≠ FreeGroup.toWord (x1 * x0) := by
      have h1 : FreeGroup.toWord (x0 * x1) = [(0, true), (1, true)] := by
        change FreeGroup.toWord (FreeGroup.mk [(0, true), (1, true)]) = _
        rw [FreeGroup.toWord_mk]
        rfl
      have h2 : FreeGroup.toWord (x1 * x0) = [(1, true), (0, true)] := by
        change FreeGroup.toWord (FreeGroup.mk [(1, true), (0, true)]) = _
        rw [FreeGroup.toWord_mk]
        rfl
      rw [h1, h2]
      decide
    exact hne_word (congrArg FreeGroup.toWord hx01)
  have htop : sl2Depth (FreeGroup (Fin 2) × Multiplicative ℤ) = ⊤ := by
    rw [sl2Depth_eq_top_iff]
    rintro k ⟨_, ρ, hρ, _⟩
    exact hno_inj ρ hρ
  exact ⟨hlo, hdiff, hpd0, hno_inj, htop⟩

end FreeGroupOrderable

/-! ### Theorem 10: `SL(2, ℂ)` depth comparison and representation symmetries -/

section SL2Symmetries

/-- Linear action of `GL(2, ℂ)` on `ℂ²`. -/
private def gl2Act (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (P.1 0 0 * v.1 + P.1 0 1 * v.2, P.1 1 0 * v.1 + P.1 1 1 * v.2)

private lemma gl2Act_conj (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (g : SL2C) (v : ℂ × ℂ) :
    gl2Act P⁻¹ (sl2Act (sl2ConjAut P g) v) = sl2Act g (gl2Act P⁻¹ v) := by
  have hL : P⁻¹.1 * P.1 = 1 := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit)
  have h00 : P⁻¹.1 0 0 * P.1 0 0 + P⁻¹.1 0 1 * P.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hL 0) 0
  have h01 : P⁻¹.1 0 0 * P.1 0 1 + P⁻¹.1 0 1 * P.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hL 0) 1
  have h10 : P⁻¹.1 1 0 * P.1 0 0 + P⁻¹.1 1 1 * P.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hL 1) 0
  have h11 : P⁻¹.1 1 0 * P.1 0 1 + P⁻¹.1 1 1 * P.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hL 1) 1
  have hmul : P⁻¹.1 * (P.1 * g.1 * P⁻¹.1) = g.1 * P⁻¹.1 := by
    calc P⁻¹.1 * (P.1 * g.1 * P⁻¹.1) = (P⁻¹.1 * P.1) * g.1 * P⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = g.1 * P⁻¹.1 := by rw [hL, Matrix.one_mul]
  have e00 := congrFun (congrFun hmul 0) 0
  have e01 := congrFun (congrFun hmul 0) 1
  have e10 := congrFun (congrFun hmul 1) 0
  have e11 := congrFun (congrFun hmul 1) 1
  change (P⁻¹.1 * (P.1 * g.1 * P⁻¹.1)) 0 0 = (g.1 * P⁻¹.1) 0 0 at e00
  change (P⁻¹.1 * (P.1 * g.1 * P⁻¹.1)) 0 1 = (g.1 * P⁻¹.1) 0 1 at e01
  change (P⁻¹.1 * (P.1 * g.1 * P⁻¹.1)) 1 0 = (g.1 * P⁻¹.1) 1 0 at e10
  change (P⁻¹.1 * (P.1 * g.1 * P⁻¹.1)) 1 1 = (g.1 * P⁻¹.1) 1 1 at e11
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  apply Prod.ext <;> dsimp only [gl2Act, sl2Act, sl2ConjAut]
  · change P⁻¹.1 0 0 * ((P.1 * g.1 * P⁻¹.1) 0 0 * v.1 + (P.1 * g.1 * P⁻¹.1) 0 1 * v.2) +
        P⁻¹.1 0 1 * ((P.1 * g.1 * P⁻¹.1) 1 0 * v.1 + (P.1 * g.1 * P⁻¹.1) 1 1 * v.2) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination v.1 * e00 + v.2 * e01
  · change P⁻¹.1 1 0 * ((P.1 * g.1 * P⁻¹.1) 0 0 * v.1 + (P.1 * g.1 * P⁻¹.1) 0 1 * v.2) +
        P⁻¹.1 1 1 * ((P.1 * g.1 * P⁻¹.1) 1 0 * v.1 + (P.1 * g.1 * P⁻¹.1) 1 1 * v.2) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination v.1 * e10 + v.2 * e11

private lemma sl2Wedge_gl2Act (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (u v : ℂ × ℂ) :
    sl2Wedge (gl2Act P u) (gl2Act P v) = Matrix.det P.1 * sl2Wedge u v := by
  rw [Matrix.det_fin_two]
  dsimp only [sl2Wedge, gl2Act]
  ring

private lemma sl2Pairing_conj_le (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (Γ : Subgroup SL2C) :
    sl2PairingDepth (sl2ConjSubgroup P Γ) ≤ sl2PairingDepth Γ := by
  refine le_iInf fun k ↦ le_iInf fun ⟨h2, hk⟩ ↦ ?_
  rw [sl2PairingDepth_le_coe_iff]
  let e : sl2ConjSubgroup P Γ →* Γ :=
    { toFun := fun g ↦ ⟨(sl2ConjAut P).symm g.1, by
        rcases g.2 with ⟨x, hx, hxe⟩
        simpa [← hxe] using hx⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have he_inj : Function.Injective e := fun a b hab ↦
    Subtype.ext ((sl2ConjAut P).symm.injective (congrArg Subtype.val hab))
  have h2' : NoOrderTwo (sl2ConjSubgroup P Γ) := noOrderTwo_of_injective e he_inj h2
  refine ⟨h2', ?_⟩
  have hpb : IsDepthPeakFree ((sl2Pairing Γ).pullback e he_inj) k :=
    isDepthPeakFree_pullback (sl2Pairing Γ) e he_inj hk
  have hdet_ne : Matrix.det P⁻¹.1 ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp P⁻¹.isUnit
    exact hu.ne_zero
  have hdet_pos : 0 < ‖Matrix.det P⁻¹.1‖ := norm_pos_iff.mpr hdet_ne
  let ι : ℂ × ℂ → ℂ × ℂ := gl2Act P⁻¹
  have hact : ∀ (g : sl2ConjSubgroup P Γ) (v : ℂ × ℂ),
      ι ((sl2Pairing (sl2ConjSubgroup P Γ)).act g v) =
        ((sl2Pairing Γ).pullback e he_inj).act g (ι v) := by
    intro g v
    change gl2Act P⁻¹ (sl2Act g.1 v) = sl2Act ((sl2ConjAut P).symm g.1) (gl2Act P⁻¹ v)
    have h1 := gl2Act_conj P ((sl2ConjAut P).symm g.1) v
    simpa using h1
  have hnorm : ∀ u v a b : ℂ × ℂ,
      ‖sl2Wedge u v‖ ≤ ‖sl2Wedge a b‖ ↔ ‖sl2Wedge (ι u) (ι v)‖ ≤ ‖sl2Wedge (ι a) (ι b)‖ := by
    intro u v a b
    dsimp only [ι]
    rw [sl2Wedge_gl2Act, sl2Wedge_gl2Act, norm_mul, norm_mul, mul_le_mul_iff_right₀ hdet_pos]
  let _ : DecidableEq (sl2ConjSubgroup P Γ) := Classical.decEq _
  intro g p q hbad
  have hbad' : IsBadTriple ((sl2Pairing Γ).pullback e he_inj) g (ι p) (ι q) := by
    refine ⟨hbad.1, ?_, ?_, ?_, ?_⟩
    · change sl2Wedge (ι p) (ι q) ≠ 0
      dsimp only [ι]; rw [sl2Wedge_gl2Act]
      exact mul_ne_zero hdet_ne hbad.2.1
    · change sl2Wedge (((sl2Pairing Γ).pullback e he_inj).act g (ι p)) (ι q) ≠
        sl2Wedge (ι p) (((sl2Pairing Γ).pullback e he_inj).act g (ι q))
      rw [← hact, ← hact]
      dsimp only [ι]
      rw [sl2Wedge_gl2Act, sl2Wedge_gl2Act]
      intro heq
      exact hbad.2.2.1 (mul_left_cancel₀ hdet_ne heq)
    · change ‖sl2Wedge (((sl2Pairing Γ).pullback e he_inj).act g (ι p)) (ι q)‖ ≤
        ‖sl2Wedge (ι p) (ι q)‖
      rw [← hact]
      exact (hnorm _ _ _ _).mp hbad.2.2.2.1
    · change ‖sl2Wedge (ι p) (((sl2Pairing Γ).pullback e he_inj).act g (ι q))‖ ≤
        ‖sl2Wedge (ι p) (ι q)‖
      rw [← hact]
      exact (hnorm _ _ _ _).mp hbad.2.2.2.2
  exact peakClosedDepth_of_equivariant (sl2Pairing (sl2ConjSubgroup P Γ))
    ((sl2Pairing Γ).pullback e he_inj) ι hact hnorm (hpb g (ι p) (ι q) hbad')

private lemma sl2Pairing_star_le (Γ : Subgroup SL2C) :
    sl2PairingDepth (sl2StarSubgroup Γ) ≤ sl2PairingDepth Γ := by
  refine le_iInf fun k ↦ le_iInf fun ⟨h2, hk⟩ ↦ ?_
  rw [sl2PairingDepth_le_coe_iff]
  let e : sl2StarSubgroup Γ →* Γ :=
    { toFun := fun g ↦ ⟨sl2StarAut g.1, by
        rcases g.2 with ⟨x, hx, hxe⟩
        have hinv : sl2StarAut (sl2StarAut x) = x := sl2StarAut.left_inv x
        change sl2StarAut x = g.1 at hxe
        rw [← hxe, hinv]
        exact hx⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have he_inj : Function.Injective e := fun a b hab ↦
    Subtype.ext (sl2StarAut.injective (congrArg Subtype.val hab))
  have h2' : NoOrderTwo (sl2StarSubgroup Γ) := noOrderTwo_of_injective e he_inj h2
  refine ⟨h2', ?_⟩
  have hpb : IsDepthPeakFree ((sl2Pairing Γ).pullback e he_inj) k :=
    isDepthPeakFree_pullback (sl2Pairing Γ) e he_inj hk
  let ι : ℂ × ℂ → ℂ × ℂ := fun v ↦ (star v.1, star v.2)
  have hact : ∀ (g : sl2StarSubgroup Γ) (v : ℂ × ℂ),
      ι ((sl2Pairing (sl2StarSubgroup Γ)).act g v) =
        ((sl2Pairing Γ).pullback e he_inj).act g (ι v) := by
    intro g v
    change (star (g.1.1 0 0 * v.1 + g.1.1 0 1 * v.2), star (g.1.1 1 0 * v.1 + g.1.1 1 1 * v.2)) =
      ((sl2StarAut g.1).1 0 0 * star v.1 + (sl2StarAut g.1).1 0 1 * star v.2,
        (sl2StarAut g.1).1 1 0 * star v.1 + (sl2StarAut g.1).1 1 1 * star v.2)
    have h00 : (sl2StarAut g.1).1 0 0 = star (g.1.1 0 0) := rfl
    have h01 : (sl2StarAut g.1).1 0 1 = star (g.1.1 0 1) := rfl
    have h10 : (sl2StarAut g.1).1 1 0 = star (g.1.1 1 0) := rfl
    have h11 : (sl2StarAut g.1).1 1 1 = star (g.1.1 1 1) := rfl
    rw [h00, h01, h10, h11]
    apply Prod.ext <;> simp [mul_comm]
  have hω : ∀ u v : ℂ × ℂ, sl2Wedge (ι u) (ι v) = star (sl2Wedge u v) := by
    intro u v
    simp [ι, sl2Wedge]
  have hnorm : ∀ u v a b : ℂ × ℂ,
      ‖sl2Wedge u v‖ ≤ ‖sl2Wedge a b‖ ↔ ‖sl2Wedge (ι u) (ι v)‖ ≤ ‖sl2Wedge (ι a) (ι b)‖ := by
    intro u v a b
    rw [hω, hω, norm_star, norm_star]
  let _ : DecidableEq (sl2StarSubgroup Γ) := Classical.decEq _
  intro g p q hbad
  have hbad' : IsBadTriple ((sl2Pairing Γ).pullback e he_inj) g (ι p) (ι q) := by
    refine ⟨hbad.1, ?_, ?_, ?_, ?_⟩
    · change sl2Wedge (ι p) (ι q) ≠ 0
      rw [hω]; exact star_ne_zero.mpr hbad.2.1
    · change sl2Wedge (((sl2Pairing Γ).pullback e he_inj).act g (ι p)) (ι q) ≠
        sl2Wedge (ι p) (((sl2Pairing Γ).pullback e he_inj).act g (ι q))
      rw [← hact, ← hact, hω, hω]
      exact fun heq ↦ hbad.2.2.1 (star_injective heq)
    · change ‖sl2Wedge (((sl2Pairing Γ).pullback e he_inj).act g (ι p)) (ι q)‖ ≤
        ‖sl2Wedge (ι p) (ι q)‖
      rw [← hact]
      exact (hnorm _ _ _ _).mp hbad.2.2.2.1
    · change ‖sl2Wedge (ι p) (((sl2Pairing Γ).pullback e he_inj).act g (ι q))‖ ≤
        ‖sl2Wedge (ι p) (ι q)‖
      rw [← hact]
      exact (hnorm _ _ _ _).mp hbad.2.2.2.2
  exact peakClosedDepth_of_equivariant (sl2Pairing (sl2StarSubgroup Γ))
    ((sl2Pairing Γ).pullback e he_inj) ι hact hnorm (hpb g (ι p) (ι q) hbad')

/-- Transport of `PeakClosedDepth` between two pairings on `G` with identical moduli at `(p, q)`. -/
private lemma peakClosedDepth_of_norm_eq {G : Type u} {Z : Type*} [Group G] [DecidableEq G]
    (P₁ P₂ : SeparatingPairing G Z) {p q : Z}
    (hnorm : ∀ x y : G, ‖P₁.ω (P₁.act x p) (P₁.act y q)‖ = ‖P₂.ω (P₂.act x p) (P₂.act y q)‖)
    (h0 : ‖P₁.ω p q‖ = ‖P₂.ω p q‖)
    {k : ℕ} {S T : Finset G} (h : PeakClosedDepth P₁ p q k S T) :
    PeakClosedDepth P₂ p q k S T := by
  induction h with
  | prune x y hx hy hgt =>
    refine PeakClosedDepth.prune x y hx hy ?_
    rwa [← h0, ← hnorm x y]
  | branch x y hx hy _ ih =>
    refine PeakClosedDepth.branch x y hx hy fun h hh ht hs ↦ ?_
    exact ih h hh
      (fun t htm ↦ by rw [h0, hnorm]; exact ht t htm)
      (fun s hsm ↦ by rw [h0, hnorm]; exact hs s hsm)

private lemma sl2SignTwist_imp {G : Type u} [Group G] (ρ : G →* SL2C) (hρ : Function.Injective ρ)
    (χ : G →* ℤˣ) (hρχ : Function.Injective (sl2SignTwist ρ χ)) (k : ℕ)
    (hk : IsDepthPeakFree (sl2RepPairing ρ hρ) k) :
    IsDepthPeakFree (sl2RepPairing (sl2SignTwist ρ χ) hρχ) k := by
  let _ : DecidableEq G := Classical.decEq G
  have hact_twist : ∀ (g : G) (v : ℂ × ℂ),
      sl2Act (sl2SignTwist ρ χ g) v =
        (((χ g : ℤ) : ℂ) * (sl2Act (ρ g) v).1, ((χ g : ℤ) : ℂ) * (sl2Act (ρ g) v).2) := by
    intro g v
    have hent : ∀ i j, (sl2SignTwist ρ χ g).1 i j = ((χ g : ℤ) : ℂ) * (ρ g).1 i j := fun i j ↦ rfl
    apply Prod.ext <;> simp only [sl2Act, hent] <;> ring
  have hsign_norm : ∀ g : G, ‖((χ g : ℤ) : ℂ)‖ = 1 := fun g ↦ by
    rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
  have hsign_ne : ∀ g : G, ((χ g : ℤ) : ℂ) ≠ 0 := fun g ↦
    norm_pos_iff.mp (by rw [hsign_norm g]; norm_num)
  intro g p q hbad
  have hnorm_eq : ∀ x y : G,
      ‖(sl2RepPairing ρ hρ).ω ((sl2RepPairing ρ hρ).act x p) ((sl2RepPairing ρ hρ).act y q)‖ =
      ‖(sl2RepPairing (sl2SignTwist ρ χ) hρχ).ω
        ((sl2RepPairing (sl2SignTwist ρ χ) hρχ).act x p)
        ((sl2RepPairing (sl2SignTwist ρ χ) hρχ).act y q)‖ := by
    intro x y
    change ‖sl2Wedge (sl2Act (ρ x) p) (sl2Act (ρ y) q)‖ =
      ‖sl2Wedge (sl2Act (sl2SignTwist ρ χ x) p) (sl2Act (sl2SignTwist ρ χ y) q)‖
    rw [hact_twist x, hact_twist y, sl2Wedge_smul, norm_mul, norm_mul, hsign_norm, hsign_norm,
      one_mul, one_mul]
  have hbad' : IsBadTriple (sl2RepPairing ρ hρ) g p q := by
    refine ⟨hbad.1, hbad.2.1, ?_, ?_, ?_⟩
    · intro heq
      apply hbad.2.2.1
      change sl2Wedge (sl2Act (sl2SignTwist ρ χ g) p) q =
        sl2Wedge p (sl2Act (sl2SignTwist ρ χ g) q)
      rw [hact_twist g p, hact_twist g q]
      have h1 : sl2Wedge (((χ g : ℤ) : ℂ) * (sl2Act (ρ g) p).1,
          ((χ g : ℤ) : ℂ) * (sl2Act (ρ g) p).2) q =
          ((χ g : ℤ) : ℂ) * sl2Wedge (sl2Act (ρ g) p) q := by
        simpa using sl2Wedge_smul ((χ g : ℤ) : ℂ) 1 (sl2Act (ρ g) p) q
      have h2 : sl2Wedge p (((χ g : ℤ) : ℂ) * (sl2Act (ρ g) q).1,
          ((χ g : ℤ) : ℂ) * (sl2Act (ρ g) q).2) =
          ((χ g : ℤ) : ℂ) * sl2Wedge p (sl2Act (ρ g) q) := by
        simpa using sl2Wedge_smul 1 ((χ g : ℤ) : ℂ) p (sl2Act (ρ g) q)
      rw [h1, h2]
      exact congrArg (((χ g : ℤ) : ℂ) * ·) heq
    · have h := hnorm_eq g 1
      simp only [SeparatingPairing.act_one] at h
      rw [h]; exact hbad.2.2.2.1
    · have h := hnorm_eq 1 g
      simp only [SeparatingPairing.act_one] at h
      rw [h]; exact hbad.2.2.2.2
  exact peakClosedDepth_of_norm_eq (sl2RepPairing ρ hρ)
    (sl2RepPairing (sl2SignTwist ρ χ) hρχ) hnorm_eq rfl (hk g p q hbad')

private lemma sl2Depth_le_of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) : sl2Depth H ≤ sl2Depth G := by
  refine le_iInf fun k ↦ le_iInf fun ⟨h2, ρ, hρ, hk⟩ ↦ ?_
  rw [sl2Depth_le_coe_iff]
  refine ⟨noOrderTwo_of_injective f hf h2, ρ.comp f, hρ.comp hf, ?_⟩
  have hpb : IsDepthPeakFree ((sl2RepPairing ρ hρ).pullback f hf) k :=
    isDepthPeakFree_pullback (sl2RepPairing ρ hρ) f hf hk
  exact isDepthPeakFree_of_equivariant (sl2RepPairing (ρ.comp f) (hρ.comp hf))
    ((sl2RepPairing ρ hρ).pullback f hf) id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpb

/-- **Theorem 10 (`SL(2, ℂ)` depth comparison and representation symmetries)**:
`pairingDepth G ≤ sl2Depth G`, `sl2Depth` is isomorphism-invariant and subgroup-monotone, and
`sl2PairingDepth` is invariant under `GL(2, ℂ)` conjugation, entrywise complex conjugation, and
sign twists (the algebraic half of Mostow rigidity). -/
theorem sl2Depth_and_symmetry :
    (∀ {G : Type u} [Group G], pairingDepth G ≤ sl2Depth G) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (f : H →* G),
      Function.Injective f → sl2Depth H ≤ sl2Depth G) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (_ : G ≃* H),
      sl2Depth G = sl2Depth H) ∧
    (∀ (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (Γ : Subgroup SL2C),
      sl2PairingDepth (sl2ConjSubgroup P Γ) = sl2PairingDepth Γ) ∧
    (∀ (Γ : Subgroup SL2C),
      sl2PairingDepth (sl2StarSubgroup Γ) = sl2PairingDepth Γ) ∧
    (∀ {G : Type u} [Group G] (ρ : G →* SL2C) (hρ : Function.Injective ρ)
      (χ : G →* ℤˣ) (hρχ : Function.Injective (sl2SignTwist ρ χ)) (k : ℕ),
      IsDepthPeakFree (sl2RepPairing (sl2SignTwist ρ χ) hρχ) k ↔
        IsDepthPeakFree (sl2RepPairing ρ hρ) k) := by
  refine ⟨?_, fun f hf ↦ sl2Depth_le_of_injective f hf, ?_, ?_, ?_, ?_⟩
  · intro G _
    refine le_iInf fun k ↦ le_iInf fun ⟨h2, ρ, hρ, hk⟩ ↦ ?_
    exact (DepthInv.Basic.hasPairingDepth_of_any_universe (sl2RepPairing ρ hρ) h2 hk).2
  · intro G H _ _ e
    exact le_antisymm (sl2Depth_le_of_injective e.toMonoidHom e.injective)
      (sl2Depth_le_of_injective e.symm.toMonoidHom e.symm.injective)
  · intro P Γ
    apply le_antisymm (sl2Pairing_conj_le P Γ)
    have hinv : sl2ConjSubgroup P⁻¹ (sl2ConjSubgroup P Γ) = Γ := by
      ext g
      simp only [sl2ConjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have : sl2ConjAut P⁻¹ (sl2ConjAut P x) = x := by
          apply Subtype.ext
          change P⁻¹.1 * (P.1 * x.1 * P⁻¹.1) * P.1 = x.1
          have hL : P⁻¹.1 * P.1 = 1 := by
            rw [Matrix.GeneralLinearGroup.coe_inv]
            exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit)
          calc P⁻¹.1 * (P.1 * x.1 * P⁻¹.1) * P.1
              = (P⁻¹.1 * P.1) * x.1 * (P⁻¹.1 * P.1) := by simp [Matrix.mul_assoc]
            _ = x.1 := by rw [hL, Matrix.one_mul, Matrix.mul_one]
        rwa [this]
      · intro hg
        refine ⟨sl2ConjAut P g, ⟨g, hg, rfl⟩, ?_⟩
        apply Subtype.ext
        change P⁻¹.1 * (P.1 * g.1 * P⁻¹.1) * P.1 = g.1
        have hL : P⁻¹.1 * P.1 = 1 := by
          rw [Matrix.GeneralLinearGroup.coe_inv]
          exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit)
        calc P⁻¹.1 * (P.1 * g.1 * P⁻¹.1) * P.1
            = (P⁻¹.1 * P.1) * g.1 * (P⁻¹.1 * P.1) := by simp [Matrix.mul_assoc]
          _ = g.1 := by rw [hL, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hinv]
    exact sl2Pairing_conj_le P⁻¹ (sl2ConjSubgroup P Γ)
  · intro Γ
    apply le_antisymm (sl2Pairing_star_le Γ)
    have hinv : sl2StarSubgroup (sl2StarSubgroup Γ) = Γ := by
      ext g
      simp only [sl2StarSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have : sl2StarAut (sl2StarAut x) = x := sl2StarAut.left_inv x
        rwa [this]
      · intro hg
        exact ⟨sl2StarAut g, ⟨g, hg, rfl⟩, sl2StarAut.left_inv g⟩
    conv_lhs => rw [← hinv]
    exact sl2Pairing_star_le (sl2StarSubgroup Γ)
  · intro G _ ρ hρ χ hρχ k
    constructor
    · intro hk
      have hback : sl2SignTwist (sl2SignTwist ρ χ) χ = ρ := by
        ext g i j
        change ((χ g : ℤ) : ℂ) * (((χ g : ℤ) : ℂ) * (ρ g).1 i j) = (ρ g).1 i j
        rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
      have hback_inj : Function.Injective (sl2SignTwist (sl2SignTwist ρ χ) χ) := by
        rwa [hback]
      have h1 := sl2SignTwist_imp (sl2SignTwist ρ χ) hρχ χ hback_inj k hk
      exact isDepthPeakFree_of_equivariant (sl2RepPairing ρ hρ)
        (sl2RepPairing (sl2SignTwist (sl2SignTwist ρ χ) χ) hback_inj) id
        (fun g v ↦ by
          change sl2Act (ρ g) v = sl2Act (sl2SignTwist (sl2SignTwist ρ χ) χ g) v
          rw [hback])
        (fun _ _ ↦ rfl) h1
    · exact sl2SignTwist_imp ρ hρ χ hρχ k

end SL2Symmetries

end DepthInv.Counterexamples

