/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.H4Data
public import Order.Units.CharZero.KernelLRAT
public import Order.Units.CharZero.Univ2LRAT
import Collision.Units
import Mathlib.Tactic.Ring

/-!
# Structural and Combinatorial Theorems for `H4 = F(3, 4)`

This module proves all five headline theorems on Dietrich–Lee–Nies–Vinyals's virtually Heisenberg
Fibonacci group `H4 = F(3, 4)` frozen in `Statement.lean`:

* `Units0.Proved.h4_torsionFree`: `H4` is torsion-free.
* `Units0.Proved.h4_not_uniqueProds`: `H4` fails `UniqueProds` (certified via the explicit
  `27 × 17` witness in `Units0.Proved.H4Data`).
* `Units0.Proved.h4_no_Z3_embedding`: `H4` contains no `ℤ³` subgroup.
* `Units0.Proved.h4_no_promislow_embedding`: `H4` contains no copy of `PromislowGroup`.
* `Units0.Proved.h4_ball2_unit_free`: over every nontrivial semiring `R` without zero divisors,
  `R[H4]` has no nontrivial unit with both supports inside `H4.h4Ball 2` (size `29`), kernel-checked
  via `KernelLRAT.checkProof` on the `901`-step trimmed RUP proof in `H4Data`.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra Units0

/-! ### 1. Torsion-freeness of `H4` -/

private lemma h4_even_pow (u v w : ℤ) (n : ℕ) :
    (⟨false, u, v, w⟩ : H4) ^ n = ⟨false, n * u, n * v, n * w + n * (n - 1) * u * v⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (⟨false, 0, 0, 0⟩ : H4) = _
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    change H4.mul _ _ = _
    simp only [H4.mul, Bool.false_eq_true, ↓reduceIte]
    refine H4.ext rfl ?_ ?_ ?_ <;> dsimp only <;> push_cast <;> ring

private lemma h4_even_zpow (u v w : ℤ) (k : ℤ) :
    (⟨false, u, v, w⟩ : H4) ^ k = ⟨false, k * u, k * v, k * w + k * (k - 1) * u * v⟩ := by
  cases k with
  | ofNat n => simpa using h4_even_pow u v w n
  | negSucc n =>
    rw [zpow_negSucc, h4_even_pow]
    change H4.inv _ = _
    simp only [H4.inv, Bool.false_eq_true, ↓reduceIte, Int.negSucc_eq]
    refine H4.ext rfl ?_ ?_ ?_ <;> dsimp only <;> push_cast <;> ring

/-- **`H4` is torsion-free.** -/
theorem h4_torsionFree : IsMulTorsionFree H4 := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hne hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  rcases g with ⟨e, u, v, w⟩
  apply hne
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  cases e
  · rw [h4_even_pow] at hpow
    have hu : (n : ℤ) * u = 0 := congrArg H4.u hpow
    have hv : (n : ℤ) * v = 0 := congrArg H4.v hpow
    have hu0 : u = 0 := (mul_eq_zero.mp hu).resolve_left hnZ
    have hv0 : v = 0 := (mul_eq_zero.mp hv).resolve_left hnZ
    subst hu0; subst hv0
    have hw : (n : ℤ) * w + (n : ℤ) * ((n : ℤ) - 1) * 0 * 0 = 0 := congrArg H4.w hpow
    simp only [mul_zero, add_zero] at hw
    have hw0 : w = 0 := (mul_eq_zero.mp hw).resolve_left hnZ
    subst hw0; rfl
  · have hpow2 : ((⟨true, u, v, w⟩ : H4) ^ 2) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
    have hsq : (⟨true, u, v, w⟩ : H4) ^ 2 = ⟨false, 0, 0, 2 * w + 1 - 2 * v * u⟩ := by
      rw [sq]
      change H4.mul _ _ = _
      simp only [H4.mul, ↓reduceIte]
      refine H4.ext rfl ?_ ?_ ?_ <;> dsimp only <;> ring
    rw [hsq, h4_even_pow] at hpow2
    have hw : (n : ℤ) * (2 * w + 1 - 2 * v * u) + (n : ℤ) * ((n : ℤ) - 1) * 0 * 0 = 0 :=
      congrArg H4.w hpow2
    simp only [mul_zero, add_zero] at hw
    have hodd : 2 * w + 1 - 2 * v * u = 0 := (mul_eq_zero.mp hw).resolve_left hnZ
    have hodd' : 2 * (w - v * u) + 1 = 0 := by linarith
    omega

/-! ### 2. Failure of `UniqueProds` on `H4` -/

/-- Decidable check that every product in `A * B` has at least two representations. -/
private def checkNonUP (A B : List H4) : Bool :=
  !A.isEmpty && !B.isEmpty &&
  A.all fun a => B.all fun b =>
    A.any fun a' => B.any fun b' =>
      decide ((a', b') ≠ (a, b) ∧ a' * b' = a * b)

private lemma h4_witness_nonUP : checkNonUP H4Data.h4WitnessA H4Data.h4WitnessB = true := by
  decide +kernel

/-- **`H4` fails the unique product property** (`arXiv:2603.22640`, Prop. 7.1). -/
theorem h4_not_uniqueProds : ¬ UniqueProds H4 := by
  intro hup
  have hchk := h4_witness_nonUP
  dsimp only [checkNonUP] at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hAne, hBne⟩, hall⟩
  let A : Finset H4 := H4Data.h4WitnessA.toFinset
  let B : Finset H4 := H4Data.h4WitnessB.toFinset
  have hA : A.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hAne
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  have hB : B.Nonempty := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hBne
    exact ⟨b, List.mem_toFinset.mpr hb⟩
  obtain ⟨a, ha, b, hb, huniq⟩ := hup.uniqueMul_of_nonempty hA hB
  obtain ⟨a', ha', b', hb', hpne, heq⟩ :=
    hall a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
  have ⟨h1, h2⟩ := huniq (List.mem_toFinset.mpr ha') (List.mem_toFinset.mpr hb') heq
  exact hpne (Prod.ext h1 h2)

/-! ### 3. No `ℤ³` or `PromislowGroup` embedding into `H4` -/

private lemma h4_sq_even (g : H4) : (g ^ 2).e = false := by
  rcases g with ⟨e, u, v, w⟩
  rw [sq]
  change (H4.mul _ _).e = false
  cases e <;> simp [H4.mul]

private lemma h4_even_comm_det {g₁ g₂ : H4} (he₁ : g₁.e = false) (he₂ : g₂.e = false)
    (hcomm : g₁ * g₂ = g₂ * g₁) : g₁.v * g₂.u = g₂.v * g₁.u := by
  rcases g₁ with ⟨e₁, u₁, v₁, w₁⟩
  rcases g₂ with ⟨e₂, u₂, v₂, w₂⟩
  subst he₁; subst he₂
  change H4.mul _ _ = H4.mul _ _ at hcomm
  simp only [H4.mul, Bool.false_eq_true, ↓reduceIte] at hcomm
  have hw := congrArg H4.w hcomm
  dsimp only at hw ⊢
  linarith

/-- **`H4` contains no `ℤ³` subgroup** (`arXiv:2603.22640`, Lemma 7.2). -/
theorem h4_no_Z3_embedding :
    ¬ ∃ f : (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) →* H4,
      Function.Injective f := by
  rintro ⟨f, hfinj⟩
  -- Pass to squares `g₁, g₂, g₃` in the index-2 Heisenberg subgroup `{e = false}`.
  let e₁ : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd 2, 1, 1)
  let e₂ : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd 2, 1)
  let e₃ : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ := (1, 1, Multiplicative.ofAdd 2)
  have he₁_sq : e₁ = (Multiplicative.ofAdd 1, 1, 1) ^ 2 := by decide
  have he₂_sq : e₂ = (1, Multiplicative.ofAdd 1, 1) ^ 2 := by decide
  have he₃_sq : e₃ = (1, 1, Multiplicative.ofAdd 1) ^ 2 := by decide
  let g₁ := f e₁; let g₂ := f e₂; let g₃ := f e₃
  have hg₁e : g₁.e = false := by
    dsimp only [g₁]; rw [he₁_sq, map_pow]; exact h4_sq_even _
  have hg₂e : g₂.e = false := by
    dsimp only [g₂]; rw [he₂_sq, map_pow]; exact h4_sq_even _
  have hg₃e : g₃.e = false := by
    dsimp only [g₃]; rw [he₃_sq, map_pow]; exact h4_sq_even _
  have hcomm12 : g₁ * g₂ = g₂ * g₁ := by
    dsimp only [g₁, g₂]; rw [← map_mul, ← map_mul]; congr 1
  have hcomm13 : g₁ * g₃ = g₃ * g₁ := by
    dsimp only [g₁, g₃]; rw [← map_mul, ← map_mul]; congr 1
  have hcomm23 : g₂ * g₃ = g₃ * g₂ := by
    dsimp only [g₂, g₃]; rw [← map_mul, ← map_mul]; congr 1
  -- Helper: any nontrivial integer combination `(c₁, c₂, c₃)` with `g₁^c₁ * g₂^c₂ * g₃^c₃ = 1`
  -- contradicts injectivity of `f`.
  have hcontra : ∀ (c₁ c₂ c₃ : ℤ), (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      g₁ ^ c₁ * g₂ ^ c₂ * g₃ ^ c₃ = 1 → False := by
    intro c₁ c₂ c₃ hne hprod
    have hmap : f (e₁ ^ c₁ * e₂ ^ c₂ * e₃ ^ c₃) = f 1 := by
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_one]; exact hprod
    have heq := hfinj hmap
    have h1 : (e₁ ^ c₁ * e₂ ^ c₂ * e₃ ^ c₃).1 = Multiplicative.ofAdd (2 * c₁) := by
      simp [e₁, e₂, e₃, ← ofAdd_zsmul]; ring
    have h2 : (e₁ ^ c₁ * e₂ ^ c₂ * e₃ ^ c₃).2.1 = Multiplicative.ofAdd (2 * c₂) := by
      simp [e₁, e₂, e₃, ← ofAdd_zsmul]; ring
    have h3 : (e₁ ^ c₁ * e₂ ^ c₂ * e₃ ^ c₃).2.2 = Multiplicative.ofAdd (2 * c₃) := by
      simp [e₁, e₂, e₃, ← ofAdd_zsmul]; ring
    have hc1 : 2 * c₁ = 0 := Multiplicative.ofAdd.injective (h1.symm.trans (congrArg Prod.fst heq))
    have hc2 : 2 * c₂ = 0 :=
      Multiplicative.ofAdd.injective (h2.symm.trans (congrArg (fun p => p.2.1) heq))
    have hc3 : 2 * c₃ = 0 :=
      Multiplicative.ofAdd.injective (h3.symm.trans (congrArg (fun p => p.2.2) heq))
    omega
  -- Helper: for any two commuting even elements `x, y`, there is a nontrivial `(a, b)` with
  -- `x^a * y^b` central (`e = false, u = 0, v = 0`).
  have hkill_uv : ∀ (x y : H4), x.e = false → y.e = false → x * y = y * x →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
        (x ^ a * y ^ b).e = false ∧ (x ^ a * y ^ b).u = 0 ∧ (x ^ a * y ^ b).v = 0 := by
    intro x y hxe hye hxy
    have hdet := h4_even_comm_det hxe hye hxy
    rcases x with ⟨ex, ux, vx, wx⟩; rcases y with ⟨ey, uy, vy, wy⟩
    subst hxe; subst hye
    dsimp only at hdet
    have hpow_mul : ∀ a b : ℤ,
        ((⟨false, ux, vx, wx⟩ : H4) ^ a * (⟨false, uy, vy, wy⟩ : H4) ^ b).e = false ∧
        ((⟨false, ux, vx, wx⟩ : H4) ^ a * (⟨false, uy, vy, wy⟩ : H4) ^ b).u = a * ux + b * uy ∧
        ((⟨false, ux, vx, wx⟩ : H4) ^ a * (⟨false, uy, vy, wy⟩ : H4) ^ b).v = a * vx + b * vy := by
      intro a b
      rw [h4_even_zpow, h4_even_zpow]
      change (H4.mul _ _).e = _ ∧ (H4.mul _ _).u = _ ∧ (H4.mul _ _).v = _
      simp [H4.mul]
    by_cases hux : ux = 0
    · by_cases hvx : vx = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        obtain ⟨he, hu, hv⟩ := hpow_mul 1 0
        exact ⟨he, by rw [hu, hux]; ring, by rw [hv, hvx]; ring⟩
      · refine ⟨-vy, vx, Or.inr hvx, ?_⟩
        obtain ⟨he, hu, hv⟩ := hpow_mul (-vy) vx
        refine ⟨he, ?_, ?_⟩
        · rw [hux] at hdet; rw [hu, hux]; linarith
        · rw [hv]; ring
    · refine ⟨-uy, ux, Or.inr hux, ?_⟩
      obtain ⟨he, hu, hv⟩ := hpow_mul (-uy) ux
      refine ⟨he, ?_, ?_⟩
      · rw [hu]; ring
      · rw [hv]; linarith
  -- If `g₁` is central (`g₁.u = 0 ∧ g₁.v = 0`), pair it with a central combo of `(g₂, g₃)`.
  -- Otherwise `g₁.u ≠ 0 ∨ g₁.v ≠ 0`, so `hkill_b` yields nonzero second exponents.
  have hcentral_zpow : ∀ (h : H4) (k : ℤ), h.e = false → h.u = 0 → h.v = 0 →
      h ^ k = ⟨false, 0, 0, k * h.w⟩ := by
    intro h k he hu hv
    rcases h with ⟨e, u, v, w⟩; subst he; subst hu; subst hv
    rw [h4_even_zpow]; simp
  by_cases hg1c : g₁.u = 0 ∧ g₁.v = 0
  · obtain ⟨c, d, hcd, h2e, h2u, h2v⟩ := hkill_uv g₂ g₃ hg₂e hg₃e hcomm23
    set h₂ := g₂ ^ c * g₃ ^ d
    have hw1 : g₁.w ≠ 0 := by
      intro h0
      apply hcontra 1 0 0 (Or.inl one_ne_zero)
      rw [zpow_one, zpow_zero, mul_one, zpow_zero, mul_one]
      exact H4.ext hg₁e hg1c.1 hg1c.2 h0
    have hkill : g₁ ^ (-h₂.w) * h₂ ^ g₁.w = 1 := by
      rw [hcentral_zpow g₁ (-h₂.w) hg₁e hg1c.1 hg1c.2, hcentral_zpow h₂ g₁.w h2e h2u h2v]
      change H4.mul _ _ = ⟨false, 0, 0, 0⟩
      simp only [H4.mul, Bool.false_eq_true, ↓reduceIte]
      refine H4.ext rfl (by simp) (by simp) (by dsimp only; ring)
    have hprod1 : g₁ ^ (-h₂.w) * g₂ ^ (c * g₁.w) * g₃ ^ (d * g₁.w) = 1 := by
      have hcomm_cd : g₂ ^ c * g₃ ^ d = g₃ ^ d * g₂ ^ c :=
        (Commute.zpow_zpow hcomm23 c d)
      have h2pow : h₂ ^ g₁.w = g₂ ^ (c * g₁.w) * g₃ ^ (d * g₁.w) := by
        dsimp only [h₂]
        rw [Commute.mul_zpow hcomm_cd g₁.w, ← zpow_mul, ← zpow_mul]
      rw [mul_assoc, ← h2pow]; exact hkill
    apply hcontra (-h₂.w) (c * g₁.w) (d * g₁.w) ?_ hprod1
    rcases hcd with hc | hd
    · exact Or.inr (Or.inl (mul_ne_zero hc hw1))
    · exact Or.inr (Or.inr (mul_ne_zero hd hw1))
  · -- `g₁.u ≠ 0 ∨ g₁.v ≠ 0`: construct central `h₁ = g₁^a * g₂^b` with `b ≠ 0` and
    -- central `h₂ = g₁^c * g₃^d` with `d ≠ 0`.
    have hkill_b : ∀ (y : H4), y.e = false → g₁ * y = y * g₁ →
        ∃ a b : ℤ, b ≠ 0 ∧ (g₁ ^ a * y ^ b).e = false ∧
          (g₁ ^ a * y ^ b).u = 0 ∧ (g₁ ^ a * y ^ b).v = 0 := by
      intro y hye hcomm
      have hdet := h4_even_comm_det hg₁e hye hcomm
      rcases h1 : g₁ with ⟨e₁', u₁, v₁, w₁⟩
      rcases y with ⟨ey, uy, vy, wy⟩
      rw [h1] at hg₁e hg1c hdet
      dsimp only at hg₁e hg1c hdet; subst hg₁e; subst hye
      by_cases hu1 : u₁ = 0
      · have hv1 : v₁ ≠ 0 := fun h => hg1c ⟨hu1, h⟩
        refine ⟨-vy, v₁, hv1, ?_⟩
        rw [h4_even_zpow, h4_even_zpow]
        change (H4.mul _ _).e = _ ∧ (H4.mul _ _).u = _ ∧ (H4.mul _ _).v = _
        simp only [H4.mul, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_, ?_⟩
        · rw [hu1] at hdet; rw [hu1]; linarith
        · ring
      · refine ⟨-uy, u₁, hu1, ?_⟩
        rw [h4_even_zpow, h4_even_zpow]
        change (H4.mul _ _).e = _ ∧ (H4.mul _ _).u = _ ∧ (H4.mul _ _).v = _
        simp only [H4.mul, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_, ?_⟩
        · ring
        · linarith
    obtain ⟨a, b, hb, h1e, h1u, h1v⟩ := hkill_b g₂ hg₂e hcomm12
    obtain ⟨c, d, hd, h2e, h2u, h2v⟩ := hkill_b g₃ hg₃e hcomm13
    set h₁ := g₁ ^ a * g₂ ^ b
    set h₂ := g₁ ^ c * g₃ ^ d
    have hw1 : h₁.w ≠ 0 := by
      intro h0
      apply hcontra a b 0 (Or.inr (Or.inl hb))
      rw [zpow_zero, mul_one]
      exact H4.ext h1e h1u h1v h0
    have hkill : h₁ ^ (-h₂.w) * h₂ ^ h₁.w = 1 := by
      rw [hcentral_zpow h₁ (-h₂.w) h1e h1u h1v, hcentral_zpow h₂ h₁.w h2e h2u h2v]
      change H4.mul _ _ = ⟨false, 0, 0, 0⟩
      simp only [H4.mul, Bool.false_eq_true, ↓reduceIte]
      refine H4.ext rfl (by simp) (by simp) (by dsimp only; ring)
    have hcomm_ab : g₁ ^ a * g₂ ^ b = g₂ ^ b * g₁ ^ a := Commute.zpow_zpow hcomm12 a b
    have hcomm_cd : g₁ ^ c * g₃ ^ d = g₃ ^ d * g₁ ^ c := Commute.zpow_zpow hcomm13 c d
    have h1pow : h₁ ^ (-h₂.w) = g₁ ^ (a * -h₂.w) * g₂ ^ (b * -h₂.w) := by
      dsimp only [h₁]
      rw [Commute.mul_zpow hcomm_ab (-h₂.w), ← zpow_mul, ← zpow_mul]
    have h2pow : h₂ ^ h₁.w = g₁ ^ (c * h₁.w) * g₃ ^ (d * h₁.w) := by
      dsimp only [h₂]
      rw [Commute.mul_zpow hcomm_cd h₁.w, ← zpow_mul, ← zpow_mul]
    have hcomm_21 : g₂ ^ (b * -h₂.w) * g₁ ^ (c * h₁.w) = g₁ ^ (c * h₁.w) * g₂ ^ (b * -h₂.w) :=
      (Commute.zpow_zpow hcomm12 (c * h₁.w) (b * -h₂.w)).symm
    have hprod1 :
        g₁ ^ (a * -h₂.w + c * h₁.w) * g₂ ^ (b * -h₂.w) * g₃ ^ (d * h₁.w) = 1 := by
      calc g₁ ^ (a * -h₂.w + c * h₁.w) * g₂ ^ (b * -h₂.w) * g₃ ^ (d * h₁.w)
          = (g₁ ^ (a * -h₂.w) * (g₁ ^ (c * h₁.w) * g₂ ^ (b * -h₂.w))) * g₃ ^ (d * h₁.w) := by
            rw [zpow_add]; simp only [mul_assoc]
        _ = (g₁ ^ (a * -h₂.w) * (g₂ ^ (b * -h₂.w) * g₁ ^ (c * h₁.w))) * g₃ ^ (d * h₁.w) := by
            rw [hcomm_21]
        _ = (g₁ ^ (a * -h₂.w) * g₂ ^ (b * -h₂.w)) * (g₁ ^ (c * h₁.w) * g₃ ^ (d * h₁.w)) := by
            simp only [mul_assoc]
        _ = h₁ ^ (-h₂.w) * h₂ ^ h₁.w := by rw [← h1pow, ← h2pow]
        _ = 1 := hkill
    exact hcontra _ _ _ (Or.inr (Or.inr (mul_ne_zero hd hw1))) hprod1

/-- **`H4` contains no copy of Promislow's group `P`**. -/
theorem h4_no_promislow_embedding :
    ¬ ∃ f : PromislowGroup →* H4, Function.Injective f := by
  rintro ⟨f, hfinj⟩
  let emb : (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) →* PromislowGroup :=
    { toFun := fun p => ⟨Multiplicative.toAdd p.1, Multiplicative.toAdd p.2.1,
        Multiplicative.toAdd p.2.2, false, false⟩
      map_one' := rfl
      map_mul' := fun p q => by
        change (⟨_, _, _, false, false⟩ : PromislowGroup) = PromislowGroup.mul _ _
        simp [PromislowGroup.mul, PromislowGroup.act, PromislowGroup.cocycle] }
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ heq
    have hx := congrArg PromislowGroup.x heq
    have hy := congrArg PromislowGroup.y heq
    have hz := congrArg PromislowGroup.z heq
    exact Prod.ext (Multiplicative.toAdd.injective hx)
      (Prod.ext (Multiplicative.toAdd.injective hy) (Multiplicative.toAdd.injective hz))
  exact h4_no_Z3_embedding ⟨f.comp emb, hfinj.comp hemb_inj⟩

/-! ### 4. All-domain unit-freedom of `H4.h4Ball 2` (size `29`) -/

/-- Collision-safe `Nat` key `< 65536` for single-pass `PTrie` fibre grouping on `H4`. -/
private def h4Key (g : H4) : Nat :=
  let b := (if g.e then 1 else 0) + (if g.u < 0 then 2 else 0) +
    (if g.v < 0 then 4 else 0) + (if g.w < 0 then 8 else 0)
  (b + 16 * (g.u.natAbs + 6 * (g.v.natAbs + 6 * g.w.natAbs))) % 65536

private lemma h4Key_lt (g : H4) : h4Key g < 2 ^ KernelLRAT.trieFuel :=
  Nat.mod_lt _ (by decide)

private lemma h4_ball2_kernel_lrat :
    KernelLRAT.checkProofShards
      [H4Data.h4Ball2ProofTreeA, H4Data.h4Ball2ProofTreeB,
        H4Data.h4Ball2ProofTreeC, H4Data.h4Ball2ProofTreeD]
      (encodeUniv2Shallow (1 : H4) (· * ·) h4Key (H4.h4Ball 2) (H4.h4Ball 2)
        H4Data.h4Ball2ProdsTree) = true := by
  decide +kernel

/-- **Exact combinatorial threshold on `H4`**: over every nontrivial semiring `R` without zero
divisors (in particular every field of characteristic `0` and `ℤ`), `R[H4]` has no nontrivial
unit with both supports in `H4.h4Ball 2` (size `29`). -/
theorem h4_ball2_unit_free {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R H4)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R H4).coeff.support, g ∈ H4.h4Ball 2)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R H4)ˣ) : MonoidAlgebra R H4).coeff.support,
      g ∈ H4.h4Ball 2) :
    ∃ (g : H4) (r : Rˣ), (u : MonoidAlgebra R H4) = MonoidAlgebra.single g (r : R) := by
  have hcard1 : (u : MonoidAlgebra R H4).coeff.support.card = 1 :=
    no_unit_of_checkProofShards_univ2 h4Key h4Key_lt (H4.h4Ball 2) (H4.h4Ball 2)
      H4Data.h4Ball2ProdsTree
      [H4Data.h4Ball2ProofTreeA, H4Data.h4Ball2ProofTreeB,
        H4Data.h4Ball2ProofTreeC, H4Data.h4Ball2ProofTreeD]
      h4_ball2_kernel_lrat u hA hB
  -- Convert `card = 1` to `∃ g r, u = single g r`.
  classical
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
  have hcoeff : ∀ x : H4, x ≠ g → (u : MonoidAlgebra R H4).coeff x = 0 := by
    intro x hx
    by_contra hnz
    have hmem : x ∈ (u : MonoidAlgebra R H4).coeff.support := Finsupp.mem_support_iff.mpr hnz
    rw [hg, Finset.mem_singleton] at hmem
    exact hx hmem
  have hu : (u : MonoidAlgebra R H4) =
      MonoidAlgebra.single g ((u : MonoidAlgebra R H4).coeff g) := by
    apply MonoidAlgebra.coeff_injective
    ext x
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hx : g = x
    · subst hx; simp
    · simp [hx, hcoeff x (Ne.symm hx)]
  have hmul₁ : (u : MonoidAlgebra R H4).coeff g *
      ((u⁻¹ : (MonoidAlgebra R H4)ˣ) : MonoidAlgebra R H4).coeff g⁻¹ = 1 := by
    have h1 := congrArg (fun z : MonoidAlgebra R H4 => z.coeff 1) u.mul_inv
    rw [hu, MonoidAlgebra.coeff_single_mul_apply, mul_one, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    exact h1
  have hmul₂ : ((u⁻¹ : (MonoidAlgebra R H4)ˣ) : MonoidAlgebra R H4).coeff g⁻¹ *
      (u : MonoidAlgebra R H4).coeff g = 1 := by
    have h1 := congrArg (fun z : MonoidAlgebra R H4 => z.coeff 1) u.inv_mul
    rw [hu, MonoidAlgebra.coeff_mul_single_apply, one_mul, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    exact h1
  exact ⟨g, Units.mk _ _ hmul₁ hmul₂, hu⟩

end Units0.Proved
