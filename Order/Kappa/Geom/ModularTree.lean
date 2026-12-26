module

public import Collision
public import Order.Kappa.CoprodWord
public import Order.Kappa.Modular
public import Order.Kappa.Geom.BassSerreTree
public import Order.Kappa.Geom.TreeAction
public import Order.Kappa.Geom.Statement

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Exact collision capacity and diffuse-index bounds for `SL₂(ℤ)` and `GL₂(ℤ)`

This file establishes `SL₂(ℤ) / {±I} ≃* C₂ ∗ C₃` via the Euclidean algorithm and a sign/`L¹`-norm
ping-pong on `ℤ²`, extends it to a surjective homomorphism `GL₂(ℤ) →* (C₂ ∗ C₃) ⋊_σ C₂` with
kernel `{±I}`, and applies the tree-action law on `KappaGeom.Proved.bsGraph` to prove:

* `KappaGeom.Proved.collisionCapacity_sl2_int`: `κ(SL₂(ℤ)) = 6`.
* `KappaGeom.Proved.twelve_le_index_of_diffuse_sl2_int`: every finite-index diffuse subgroup of
  `SL₂(ℤ)` has index at least `12`.
* `KappaGeom.Proved.collisionCapacity_gl2_int`: `κ(GL₂(ℤ)) = 12`.
* `KappaGeom.Proved.twentyfour_le_index_of_diffuse_gl2_int`: every finite-index diffuse subgroup of
  `GL₂(ℤ)` has index at least `24`.
-/

@[expose] public section

namespace KappaGeom.Proved

open Collision Finset SimpleGraph Kappa.CoprodWord
open scoped Pointwise

/-! ### Isomorphism `SL₂(ℤ) / {±I} ≃* C₂ ∗ C₃` and homomorphism `GL₂(ℤ) →* PGLModel` -/

section LinearModular

/-- The order-4 generator `S = [[0, -1], [1, 0]] ∈ SL₂(ℤ)`. -/
def matS : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by decide⟩

/-- The order-6 generator `U = [[1, -1], [1, 0]] ∈ SL₂(ℤ)` (`U^3 = -I`). -/
def matU : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, -1; 1, 0], by decide⟩

/-- The parabolic transvection `T = [[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def matT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

/-- The reflection `J = [[0, 1], [1, 0]] ∈ GL₂(ℤ)` (`det J = -1`, `J^2 = I`). -/
def matJ : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  Units.mk !![0, 1; 1, 0] !![0, 1; 1, 0] (by decide) (by decide)

/-- The central subgroup `{I, -I} ≤ SL₂(ℤ)`. -/
def negOneSubSL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {1, -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

instance : negOneSubSL.Normal where
  conj_mem := by
    rintro n (rfl | rfl) g
    · simp [negOneSubSL]
    · right
      apply Subtype.ext
      simp [Matrix.SpecialLinearGroup.coe_neg]

lemma psl_mk_eq_one_iff (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (QuotientGroup.mk M : _ ⧸ negOneSubSL) = 1 ↔ M = 1 ∨ M = -1 := by
  change (M : _ ⧸ negOneSubSL) = ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : _ ⧸ negOneSubSL) ↔ _
  exact mk_eq_mk_one_iff negOneSubSL M

lemma matS_sq : matS * matS = -1 := by decide
lemma matU_cube : matU * matU * matU = -1 := by decide
lemma matU_mul_matS : matU * matS = -matT := by decide

lemma matT_zpow (n : ℤ) : (matT ^ n).1 = !![1, n; 0, 1] := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [zpow_add, zpow_one, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matT]
    ring
  | pred k ih =>
    have hinv : (matT⁻¹).1 = !![1, -1; 0, 1] := by
      let matTinv : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, -1; 0, 1], by decide⟩
      have hmul : matT * matTinv = 1 := by decide
      have : matT⁻¹ = matTinv := (eq_inv_of_mul_eq_one_right hmul).symm
      exact congrArg Subtype.val this
    rw [zpow_sub, zpow_one, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    ring

lemma c2_cases (x : C2) : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hy : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hy (Multiplicative.toAdd x) with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

lemma c3_cases (x : C3) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 3) ∨ x = Multiplicative.ofAdd (2 : ZMod 3) := by
  have hy : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hy (Multiplicative.toAdd x) with h | h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; right; exact Multiplicative.toAdd.injective (by simpa using h)

/-- Homomorphism `C₂ ∗ C₃ →* SL₂(ℤ) ⧸ {±I}` sending the generators to `S` and `U`. -/
noncomputable def coprodToPSL : G0 →* Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ negOneSubSL :=
  Monoid.Coprod.lift
    { toFun := fun a ↦
        if a = 1 then 1 else QuotientGroup.mk matS
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hS2 : (QuotientGroup.mk matS : _ ⧸ negOneSubSL) * QuotientGroup.mk matS = 1 := by
          rw [← QuotientGroup.mk_mul, matS_sq]
          exact (psl_mk_eq_one_iff (-1)).mpr (Or.inr rfl)
        rcases c2_cases a with rfl | rfl <;> rcases c2_cases b with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
            decide
          have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : C2) := by decide
          simp [h11, hne, hS2] }
    { toFun := fun b ↦
        if b = 1 then 1
        else if b = Multiplicative.ofAdd (1 : ZMod 3) then QuotientGroup.mk matU
        else QuotientGroup.mk (matU * matU)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hU3 : (QuotientGroup.mk matU : _ ⧸ negOneSubSL) *
            QuotientGroup.mk (matU * matU) = 1 := by
          rw [← QuotientGroup.mk_mul, ← mul_assoc, matU_cube]
          exact (psl_mk_eq_one_iff (-1)).mpr (Or.inr rfl)
        have hU3' : (QuotientGroup.mk (matU * matU) : _ ⧸ negOneSubSL) *
            QuotientGroup.mk matU = 1 := by
          rw [← QuotientGroup.mk_mul, matU_cube]
          exact (psl_mk_eq_one_iff (-1)).mpr (Or.inr rfl)
        have hU4 : (QuotientGroup.mk (matU * matU) : _ ⧸ negOneSubSL) *
            QuotientGroup.mk (matU * matU) = QuotientGroup.mk matU := by
          rw [← QuotientGroup.mk_mul]
          apply QuotientGroup.eq.mpr
          have hmul : (matU * matU * (matU * matU)) * (matU * matU) = 1 := by decide
          have : (matU * matU * (matU * matU))⁻¹ * matU = -1 := by
            have hinv : (matU * matU * (matU * matU))⁻¹ = matU * matU :=
              (eq_inv_of_mul_eq_one_right hmul).symm
            rw [hinv]; decide
          rw [this]; exact Or.inr rfl
        have h1ne : Multiplicative.ofAdd (1 : ZMod 3) ≠ (1 : C3) := by decide
        have h2ne : Multiplicative.ofAdd (2 : ZMod 3) ≠ (1 : C3) := by decide
        have h2ne1 : Multiplicative.ofAdd (2 : ZMod 3) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
          decide
        rcases c3_cases a with rfl | rfl | rfl <;> rcases c3_cases b with rfl | rfl | rfl
        · simp
        · simp [h1ne]
        · simp [h2ne, h2ne1]
        · simp [h1ne]
        · have h12 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) =
              Multiplicative.ofAdd (2 : ZMod 3) := by decide
          simp [h12, h1ne, h2ne, h2ne1, QuotientGroup.mk_mul]
        · have h12 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (2 : ZMod 3) = 1 := by
            decide
          simp only [h12, ↓reduceIte, h1ne, h2ne, h2ne1]
          exact hU3.symm
        · simp [h2ne, h2ne1]
        · have h21 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) = 1 := by
            decide
          simp only [h21, ↓reduceIte, h1ne, h2ne, h2ne1]
          exact hU3'.symm
        · have h22 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (2 : ZMod 3) =
              Multiplicative.ofAdd (1 : ZMod 3) := by decide
          simp only [h22, ↓reduceIte, h1ne, h2ne, h2ne1]
          exact hU4.symm }

/-- Surjectivity of `coprodToPSL`: Euclidean algorithm on the bottom-left entry of `SL₂(ℤ)`. -/
lemma coprodToPSL_surjective : Function.Surjective coprodToPSL := by
  have hS_mem : (QuotientGroup.mk matS : _ ⧸ negOneSubSL) ∈ coprodToPSL.range := by
    refine ⟨Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : C2) := by decide
    simp [coprodToPSL, hne]
  have hU_mem : (QuotientGroup.mk matU : _ ⧸ negOneSubSL) ∈ coprodToPSL.range := by
    refine ⟨Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)), ?_⟩
    have hne : Multiplicative.ofAdd (1 : ZMod 3) ≠ (1 : C3) := by decide
    simp [coprodToPSL, hne]
  have hT_mem : (QuotientGroup.mk matT : _ ⧸ negOneSubSL) ∈ coprodToPSL.range := by
    have heq : (QuotientGroup.mk matT : _ ⧸ negOneSubSL) =
        QuotientGroup.mk matU * QuotientGroup.mk matS := by
      rw [← QuotientGroup.mk_mul, matU_mul_matS]
      apply QuotientGroup.eq.mpr
      have : matT⁻¹ * (-matT) = -1 := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
        rfl
      rw [this]; exact Or.inr rfl
    rw [heq]
    exact coprodToPSL.range.mul_mem hU_mem hS_mem
  have hall : ∀ n : ℕ, ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (M.1 1 0).natAbs ≤ n → (QuotientGroup.mk M : _ ⧸ negOneSubSL) ∈ coprodToPSL.range := by
    intro n
    induction n with
    | zero =>
      intro M hM
      have hc : M.1 1 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hM)
      have hdet := M.2
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hMeq : M = matT ^ (M.1 0 1) := by
          apply Subtype.ext
          rw [matT_zpow]
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
        rw [hMeq, QuotientGroup.mk_zpow]
        exact coprodToPSL.range.zpow_mem hT_mem _
      · have hMeq : -M = matT ^ (-M.1 0 1) := by
          apply Subtype.ext
          rw [Matrix.SpecialLinearGroup.coe_neg, matT_zpow]
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
        have hq : (QuotientGroup.mk M : _ ⧸ negOneSubSL) = QuotientGroup.mk (-M) := by
          apply QuotientGroup.eq.mpr
          have : M⁻¹ * (-M) = -1 := by
            apply Subtype.ext
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
              Matrix.mul_neg, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
            rfl
          rw [this]; exact Or.inr rfl
        rw [hq, hMeq, QuotientGroup.mk_zpow]
        exact coprodToPSL.range.zpow_mem hT_mem _
    | succ n ih =>
      intro M hM
      by_cases hc : M.1 1 0 = 0
      · exact ih M (by rw [hc]; simp)
      set a : ℤ := M.1 0 0
      set c : ℤ := M.1 1 0
      set q : ℤ := a / c
      set r : ℤ := a % c
      have hdiv : a - q * c = r := by
        have := Int.mul_ediv_add_emod a c
        linarith
      have hr_lt : r.natAbs < c.natAbs := by
        have hr0 : 0 ≤ r := Int.emod_nonneg a hc
        have hr1 : r < (c.natAbs : ℤ) := Int.emod_lt a hc
        omega
      set M' : Matrix.SpecialLinearGroup (Fin 2) ℤ := matS * matT ^ (-q) * M
      have hM'_c : M'.1 1 0 = r := by
        have hST : (matS * matT ^ (-q)).1 = !![0, -1; 1, -q] := by
          rw [Matrix.SpecialLinearGroup.coe_mul, matT_zpow]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
        have hcalc : M'.1 1 0 = a - q * c := by
          change ((matS * matT ^ (-q)).1 * M.1) 1 0 = a - q * c
          rw [hST]
          simp [Matrix.mul_apply, Fin.sum_univ_two, a, c]
          ring
        rw [hcalc, hdiv]
      have hM'_mem : (QuotientGroup.mk M' : _ ⧸ negOneSubSL) ∈ coprodToPSL.range :=
        ih M' (by rw [hM'_c]; omega)
      have hM_eq : (QuotientGroup.mk M : _ ⧸ negOneSubSL) =
          (QuotientGroup.mk matT ^ q) * (QuotientGroup.mk matS)⁻¹ * QuotientGroup.mk M' := by
        rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
          ← QuotientGroup.mk_mul]
        congr 1
        simp only [M']
        group
      rw [hM_eq]
      exact coprodToPSL.range.mul_mem
        (coprodToPSL.range.mul_mem (coprodToPSL.range.zpow_mem hT_mem q)
          (coprodToPSL.range.inv_mem hS_mem))
        hM'_mem
  intro q
  induction q using QuotientGroup.induction_on with
  | H M => exact hall (M.1 1 0).natAbs M le_rfl

/-- Concrete matrix lift of a letter in `C₂ ⊕ C₃` into `SL₂(ℤ)`. -/
def letterSL : C2 ⊕ C3 → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | .inl a => if a = 1 then 1 else matS
  | .inr b =>
      if b = 1 then 1
      else if b = Multiplicative.ofAdd (1 : ZMod 3) then matU
      else matU * matU

/-- Product of concrete `SL₂(ℤ)` lifts along a list of letters. -/
def listSL (l : List (C2 ⊕ C3)) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  (l.map letterSL).prod

lemma mk_listSL_eq_coprodToPSL (l : List (C2 ⊕ C3)) :
    (QuotientGroup.mk (listSL l) : _ ⧸ negOneSubSL) =
      coprodToPSL (l.map evalLetter).prod := by
  induction l with
  | nil => simp [listSL]
  | cons c t ih =>
    have hcons : listSL (c :: t) = letterSL c * listSL t := by simp [listSL]
    rw [hcons, List.map_cons, List.prod_cons, QuotientGroup.mk_mul, map_mul, ih]
    congr 1
    cases c with
    | inl a =>
      by_cases ha : a = 1 <;> simp [letterSL, evalLetter, coprodToPSL, ha]
    | inr b =>
      by_cases hb1 : b = 1
      · simp [letterSL, evalLetter, coprodToPSL, hb1]
      · by_cases hb2 : b = Multiplicative.ofAdd (1 : ZMod 3) <;>
          simp [letterSL, evalLetter, coprodToPSL, hb1, hb2]

/-- Action of `SL₂(ℤ)` on `ℤ × ℤ`. -/
def actZ2 (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M.1 0 0 * v.1 + M.1 0 1 * v.2, M.1 1 0 * v.1 + M.1 1 1 * v.2)

lemma actZ2_mul (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    actZ2 (M₁ * M₂) v = actZ2 M₁ (actZ2 M₂ v) := by
  ext <;>
    simp [actZ2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- `L¹` norm of an integer vector. -/
def l1Z2 (v : ℤ × ℤ) : ℕ := v.1.natAbs + v.2.natAbs

lemma pingPong_S (v : ℤ × ℤ) (hv : 0 < v.1 * v.2) :
    (actZ2 matS v).1 * (actZ2 matS v).2 < 0 ∧ l1Z2 (actZ2 matS v) = l1Z2 v := by
  have h : actZ2 matS v = (-v.2, v.1) := by
    ext <;> simp [actZ2, matS]
  rw [h]
  refine ⟨by nlinarith, ?_⟩
  simp [l1Z2, add_comm]

lemma pingPong_U (v : ℤ × ℤ) (hv : v.1 * v.2 < 0) :
    0 < (actZ2 matU v).1 * (actZ2 matU v).2 ∧ l1Z2 v < l1Z2 (actZ2 matU v) := by
  have h : actZ2 matU v = (v.1 - v.2, v.1) := by
    ext <;> simp [actZ2, matU]
    ring
  rw [h]
  refine ⟨by nlinarith [sq_nonneg v.1], ?_⟩
  simp only [l1Z2]
  rcases lt_or_gt_of_ne (show v.1 ≠ 0 by intro h0; simp [h0] at hv) with hx | hx
  · have hy : 0 < v.2 := by nlinarith
    omega
  · have hy : v.2 < 0 := by nlinarith
    omega

lemma pingPong_U2 (v : ℤ × ℤ) (hv : v.1 * v.2 < 0) :
    0 < (actZ2 (matU * matU) v).1 * (actZ2 (matU * matU) v).2 ∧
      l1Z2 v < l1Z2 (actZ2 (matU * matU) v) := by
  have hU2 : (matU * matU).1 = !![0, -1; 1, -1] := by decide
  have h : actZ2 (matU * matU) v = (-v.2, v.1 - v.2) := by
    rw [actZ2, hU2]
    ext
    · simp
    · simp; ring
  rw [h]
  refine ⟨by nlinarith [sq_nonneg v.2], ?_⟩
  simp only [l1Z2]
  rcases lt_or_gt_of_ne (show v.1 ≠ 0 by intro h0; simp [h0] at hv) with hx | hx
  · have hy : 0 < v.2 := by nlinarith
    omega
  · have hy : v.2 < 0 := by nlinarith
    omega

/-- **Ping-pong invariant on `ℤ²`**: every nonempty alternating list of nontrivial letters in
`C₂ ⊕ C₃` maps the positive/negative quadrant according to its boundary sides and strictly
increases `L¹` norm whenever it contains a `C₃` letter. -/
lemma pingPong_list (l : List (C2 ⊕ C3)) (hne : l ≠ [])
    (hnt : ∀ c ∈ l, isNonTriv c)
    (halt : l.IsChain (fun x y ↦ side x ≠ side y))
    (v : ℤ × ℤ)
    (hv_inl : ∀ a : C2, l.getLast? = some (.inl a) → 0 < v.1 * v.2)
    (hv_inr : ∀ b : C3, l.getLast? = some (.inr b) → v.1 * v.2 < 0) :
    (∀ a : C2, l.head? = some (.inl a) → (actZ2 (listSL l) v).1 * (actZ2 (listSL l) v).2 < 0) ∧
    (∀ b : C3, l.head? = some (.inr b) → 0 < (actZ2 (listSL l) v).1 * (actZ2 (listSL l) v).2) ∧
    l1Z2 v ≤ l1Z2 (actZ2 (listSL l) v) ∧
    ((∃ b : C3, Sum.inr b ∈ l) → l1Z2 v < l1Z2 (actZ2 (listSL l) v)) := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons c rest ih =>
    cases rest with
    | nil =>
      cases c with
      | inl a =>
        have ha : a ≠ 1 := hnt (.inl a) (List.mem_cons_self ..)
        have hpos : 0 < v.1 * v.2 := hv_inl a rfl
        have heval : listSL [.inl a] = matS := by simp [listSL, letterSL, ha]
        rw [heval]
        obtain ⟨hsign, hnorm⟩ := pingPong_S v hpos
        refine ⟨fun _ _ ↦ hsign, fun _ h ↦ by simp at h, by omega, ?_⟩
        rintro ⟨b, hb⟩; simp at hb
      | inr b =>
        have hb : b ≠ 1 := hnt (.inr b) (List.mem_cons_self ..)
        have hneg : v.1 * v.2 < 0 := hv_inr b rfl
        by_cases hb1 : b = Multiplicative.ofAdd (1 : ZMod 3)
        · have heval : listSL [.inr b] = matU := by simp [listSL, letterSL, hb1]
          rw [heval]
          obtain ⟨hsign, hnorm⟩ := pingPong_U v hneg
          exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ hsign, hnorm.le, fun _ ↦ hnorm⟩
        · have heval : listSL [.inr b] = matU * matU := by simp [listSL, letterSL, hb, hb1]
          rw [heval]
          obtain ⟨hsign, hnorm⟩ := pingPong_U2 v hneg
          exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ hsign, hnorm.le, fun _ ↦ hnorm⟩
    | cons d t =>
      have hnt_rest : ∀ x ∈ (d :: t), isNonTriv x := fun x hx ↦
        hnt x (List.mem_cons_of_mem _ hx)
      have ⟨hcd, halt_rest⟩ := List.isChain_cons_cons.mp halt
      have hgl : (c :: d :: t).getLast? = (d :: t).getLast? := by simp
      have ih' := ih (List.cons_ne_nil d t) hnt_rest halt_rest
        (fun a ha ↦ hv_inl a (hgl.trans ha)) (fun b hb ↦ hv_inr b (hgl.trans hb))
      set u := actZ2 (listSL (d :: t)) v
      have hstep : actZ2 (listSL (c :: d :: t)) v = actZ2 (letterSL c) u := by
        simp [listSL, actZ2_mul, u]
      rw [hstep]
      cases c with
      | inl a =>
        cases d with
        | inl _ => simp [side] at hcd
        | inr b =>
          have ha : a ≠ 1 := hnt (.inl a) (List.mem_cons_self ..)
          have hpos : 0 < u.1 * u.2 := ih'.2.1 b rfl
          have hlt_u : l1Z2 v < l1Z2 u := ih'.2.2.2 ⟨b, List.mem_cons_self ..⟩
          have hlS : letterSL (.inl a) = matS := by simp [letterSL, ha]
          rw [hlS]
          obtain ⟨hsign, hnorm⟩ := pingPong_S u hpos
          exact ⟨fun _ _ ↦ hsign, fun _ h ↦ by simp at h, by omega, fun _ ↦ by omega⟩
      | inr b =>
        cases d with
        | inr _ => simp [side] at hcd
        | inl a =>
          have hb : b ≠ 1 := hnt (.inr b) (List.mem_cons_self ..)
          have hneg : u.1 * u.2 < 0 := ih'.1 a rfl
          have hle_u : l1Z2 v ≤ l1Z2 u := ih'.2.2.1
          by_cases hb1 : b = Multiplicative.ofAdd (1 : ZMod 3)
          · have hlU : letterSL (.inr b) = matU := by simp [letterSL, hb1]
            rw [hlU]
            obtain ⟨hsign, hnorm⟩ := pingPong_U u hneg
            exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ hsign, by omega, fun _ ↦ by omega⟩
          · have hlU2 : letterSL (.inr b) = matU * matU := by simp [letterSL, hb, hb1]
            rw [hlU2]
            obtain ⟨hsign, hnorm⟩ := pingPong_U2 u hneg
            exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ hsign, by omega, fun _ ↦ by omega⟩

/-- Injectivity of `coprodToPSL` via the `ℤ²` ping-pong invariant. -/
lemma coprodToPSL_injective : Function.Injective coprodToPSL := by
  rw [injective_iff_map_eq_one]
  intro x hx
  set w := toWord x
  by_cases hnil : w.toList = []
  · have hweq : toWord x = emptyWord := ReducedWord.ext hnil
    rw [← ofWord_toWord x, hweq]; rfl
  exfalso
  have hmk : (QuotientGroup.mk (listSL w.toList) : _ ⧸ negOneSubSL) = 1 := by
    rw [mk_listSL_eq_coprodToPSL]
    change coprodToPSL (ofWord w) = 1
    rw [ofWord_toWord, hx]
  have hmem : listSL w.toList = 1 ∨ listSL w.toList = -1 := (psl_mk_eq_one_iff _).mp hmk
  have hact_id : ∀ v : ℤ × ℤ,
      l1Z2 (actZ2 (listSL w.toList) v) = l1Z2 v ∧
      (actZ2 (listSL w.toList) v).1 * (actZ2 (listSL w.toList) v).2 = v.1 * v.2 := by
    intro v
    rcases hmem with h1 | hneg
    · rw [h1]
      have : actZ2 1 v = v := by ext <;> simp [actZ2]
      rw [this]; exact ⟨rfl, rfl⟩
    · rw [hneg]
      have : actZ2 (-1) v = (-v.1, -v.2) := by
        ext <;> simp [actZ2, Matrix.SpecialLinearGroup.coe_neg]
      rw [this]
      exact ⟨by simp [l1Z2], by ring⟩
  rcases hgl : w.toList.getLast? with _ | last
  · exact hnil (List.getLast?_eq_none_iff.mp hgl)
  cases last with
  | inr b =>
    have hpp := pingPong_list w.toList hnil w.nontriv w.alt (1, -1)
      (fun _ h ↦ by rw [hgl] at h; simp at h) (fun _ _ ↦ by decide)
    have hmem_b : Sum.inr b ∈ w.toList := List.mem_of_getLast? hgl
    have hlt := hpp.2.2.2 ⟨b, hmem_b⟩
    have heq := (hact_id (1, -1)).1
    omega
  | inl a =>
    have hpp := pingPong_list w.toList hnil w.nontriv w.alt (1, 1)
      (fun _ _ ↦ by decide) (fun _ h ↦ by rw [hgl] at h; simp at h)
    by_cases hhas_inr : ∃ b : C3, Sum.inr b ∈ w.toList
    · have hlt := hpp.2.2.2 hhas_inr
      have heq := (hact_id (1, 1)).1
      omega
    · rcases hhd : w.toList.head? with _ | hd
      · exact hnil (List.head?_eq_none_iff.mp hhd)
      cases hd with
      | inr b => exact hhas_inr ⟨b, List.mem_of_head? hhd⟩
      | inl a₀ =>
        have hlt := hpp.1 a₀ hhd
        have heq := (hact_id (1, 1)).2
        linarith

/-- The group isomorphism `PSL₂(ℤ) = SL₂(ℤ) ⧸ {±I} ≃* C₂ ∗ C₃`. -/
noncomputable def pslEquivG0 :
    (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ negOneSubSL) ≃* G0 :=
  (MulEquiv.ofBijective coprodToPSL ⟨coprodToPSL_injective, coprodToPSL_surjective⟩).symm

/-- The canonical surjection `SL₂(ℤ) →* C₂ ∗ C₃` with kernel `{±I}`. -/
noncomputable def sl2ToG0 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* G0 :=
  pslEquivG0.toMonoidHom.comp (QuotientGroup.mk' negOneSubSL)

lemma sl2ToG0_surjective : Function.Surjective sl2ToG0 :=
  pslEquivG0.surjective.comp (QuotientGroup.mk'_surjective negOneSubSL)

lemma sl2ToG0_eq_one_iff (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2ToG0 M = 1 ↔ M = 1 ∨ M = -1 := by
  simp only [sl2ToG0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _
    pslEquivG0.injective, QuotientGroup.mk'_apply]
  exact psl_mk_eq_one_iff M

lemma sl2ToG0_neg (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : sl2ToG0 (-M) = sl2ToG0 M := by
  have hneg : -M = M * (-1) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_one]
  rw [hneg, map_mul, (sl2ToG0_eq_one_iff (-1)).mpr (Or.inr rfl), mul_one]

/-- Conjugation by `J = [[0, 1], [1, 0]]` on `SL₂(ℤ)`. -/
def conjJ (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨(matJ : Matrix (Fin 2) (Fin 2) ℤ) * M.1 * (matJ : Matrix (Fin 2) (Fin 2) ℤ), by
    rw [Matrix.det_mul, Matrix.det_mul, M.2]
    have hdetJ : Matrix.det (matJ : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by decide
    rw [hdetJ]; ring⟩

lemma conjJ_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    conjJ (A * B) = conjJ A * conjJ B := by
  apply Subtype.ext
  have hJ2 : (matJ : Matrix (Fin 2) (Fin 2) ℤ) * (matJ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide
  change (matJ : Matrix (Fin 2) (Fin 2) ℤ) * (A.1 * B.1) * (matJ : Matrix (Fin 2) (Fin 2) ℤ) =
    ((matJ : Matrix (Fin 2) (Fin 2) ℤ) * A.1 * (matJ : Matrix (Fin 2) (Fin 2) ℤ)) *
      ((matJ : Matrix (Fin 2) (Fin 2) ℤ) * B.1 * (matJ : Matrix (Fin 2) (Fin 2) ℤ))
  calc
    (matJ : Matrix _ _ ℤ) * (A.1 * B.1) * (matJ : Matrix _ _ ℤ)
        = (matJ : Matrix _ _ ℤ) * A.1 * 1 * B.1 * (matJ : Matrix _ _ ℤ) := by
            simp [Matrix.mul_assoc]
    _ = (matJ : Matrix _ _ ℤ) * A.1 * ((matJ : Matrix _ _ ℤ) * (matJ : Matrix _ _ ℤ)) *
          B.1 * (matJ : Matrix _ _ ℤ) := by rw [hJ2]
    _ = ((matJ : Matrix _ _ ℤ) * A.1 * (matJ : Matrix _ _ ℤ)) *
          ((matJ : Matrix _ _ ℤ) * B.1 * (matJ : Matrix _ _ ℤ)) := by
        simp [Matrix.mul_assoc]

lemma conjJ_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : conjJ (-A) = -(conjJ A) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg]
  change (matJ : Matrix (Fin 2) (Fin 2) ℤ) * (-A).1 * (matJ : Matrix (Fin 2) (Fin 2) ℤ) =
    -((matJ : Matrix (Fin 2) (Fin 2) ℤ) * A.1 * (matJ : Matrix (Fin 2) (Fin 2) ℤ))
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul]

lemma conjJ_one : conjJ 1 = 1 := by decide
lemma conjJ_S : conjJ matS = -matS := by decide
lemma conjJ_U : conjJ matU = -(matU * matU) := by decide
lemma conjJ_U2 : conjJ (matU * matU) = -matU := by decide

/-- Conjugation by `J` intertwines `sl2ToG0` with the involution `sigmaG0`. -/
lemma sl2ToG0_conjJ (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2ToG0 (conjJ M) = sigmaG0 (sl2ToG0 M) := by
  have hgen : ∀ x : G0, ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      coprodToPSL x = QuotientGroup.mk A → sl2ToG0 (conjJ A) = sigmaG0 x := by
    intro x
    induction x using Monoid.Coprod.induction_on with
    | inl a =>
      intro A hA
      rcases c2_cases a with rfl | rfl
      · have hA1 : A = 1 ∨ A = -1 := by
          rw [map_one] at hA; exact (psl_mk_eq_one_iff A).mp hA.symm
        rw [sigmaG0_inl, inv_one, map_one]
        rcases hA1 with rfl | rfl
        · rw [conjJ_one, map_one]
        · rw [conjJ_neg, sl2ToG0_neg, conjJ_one, map_one]
      · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : C2) := by decide
        have hq : (QuotientGroup.mk matS : _ ⧸ negOneSubSL) = QuotientGroup.mk A := by
          simpa [coprodToPSL, hne] using hA
        have hAS : A = matS ∨ A = -matS := by
          rcases QuotientGroup.eq.mp hq with h1 | hneg
          · left; exact (inv_mul_eq_one.mp h1).symm
          · right
            calc
              A = matS * (matS⁻¹ * A) := by group
              _ = matS * (-1) := by rw [hneg]
              _ = -matS := by decide
        have hconj_eq : sl2ToG0 (conjJ A) = sl2ToG0 matS := by
          rcases hAS with rfl | rfl
          · rw [conjJ_S, sl2ToG0_neg]
          · rw [conjJ_neg, conjJ_S, neg_neg]
        rw [hconj_eq, sigmaG0_inl]
        have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
          decide
        rw [hinv]
        apply pslEquivG0.symm.injective
        simp [sl2ToG0, pslEquivG0, coprodToPSL, hne]
    | inr b =>
      intro A hA
      have h1ne : Multiplicative.ofAdd (1 : ZMod 3) ≠ (1 : C3) := by decide
      have h2ne : Multiplicative.ofAdd (2 : ZMod 3) ≠ (1 : C3) := by decide
      have h2ne1 : Multiplicative.ofAdd (2 : ZMod 3) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
        decide
      rcases c3_cases b with rfl | rfl | rfl
      · have hA1 : A = 1 ∨ A = -1 := by
          rw [map_one] at hA; exact (psl_mk_eq_one_iff A).mp hA.symm
        rw [sigmaG0_inr, inv_one, map_one]
        rcases hA1 with rfl | rfl
        · rw [conjJ_one, map_one]
        · rw [conjJ_neg, sl2ToG0_neg, conjJ_one, map_one]
      · have hq : (QuotientGroup.mk matU : _ ⧸ negOneSubSL) = QuotientGroup.mk A := by
          simpa [coprodToPSL, h1ne] using hA
        have hAU : A = matU ∨ A = -matU := by
          rcases QuotientGroup.eq.mp hq with h1 | hneg
          · left; exact (inv_mul_eq_one.mp h1).symm
          · right
            calc
              A = matU * (matU⁻¹ * A) := by group
              _ = matU * (-1) := by rw [hneg]
              _ = -matU := by decide
        have hconj_eq : sl2ToG0 (conjJ A) = sl2ToG0 (matU * matU) := by
          rcases hAU with rfl | rfl
          · rw [conjJ_U, sl2ToG0_neg]
          · rw [conjJ_neg, conjJ_U, neg_neg]
        rw [hconj_eq, sigmaG0_inr]
        have hinv : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (2 : ZMod 3) := by
          decide
        rw [hinv]
        apply pslEquivG0.symm.injective
        simp [sl2ToG0, pslEquivG0, coprodToPSL, h2ne, h2ne1]
      · have hq : (QuotientGroup.mk (matU * matU) : _ ⧸ negOneSubSL) = QuotientGroup.mk A := by
          simpa [coprodToPSL, h2ne, h2ne1] using hA
        have hAU : A = matU * matU ∨ A = -(matU * matU) := by
          rcases QuotientGroup.eq.mp hq with h1 | hneg
          · left; exact (inv_mul_eq_one.mp h1).symm
          · right
            calc
              A = (matU * matU) * ((matU * matU)⁻¹ * A) := by group
              _ = (matU * matU) * (-1) := by rw [hneg]
              _ = -(matU * matU) := by decide
        have hconj_eq : sl2ToG0 (conjJ A) = sl2ToG0 matU := by
          rcases hAU with rfl | rfl
          · rw [conjJ_U2, sl2ToG0_neg]
          · rw [conjJ_neg, conjJ_U2, neg_neg]
        rw [hconj_eq, sigmaG0_inr]
        have hinv : (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) := by
          decide
        rw [hinv]
        apply pslEquivG0.symm.injective
        simp [sl2ToG0, pslEquivG0, coprodToPSL, h1ne]
    | mul x y ihx ihy =>
      intro A hA
      obtain ⟨Ax, hAx⟩ := QuotientGroup.mk_surjective (coprodToPSL x)
      obtain ⟨Ay, hAy⟩ := QuotientGroup.mk_surjective (coprodToPSL y)
      have hq : (QuotientGroup.mk (Ax * Ay) : _ ⧸ negOneSubSL) = QuotientGroup.mk A := by
        rw [QuotientGroup.mk_mul, hAx, hAy, ← map_mul, hA]
      have hA_eq : A = Ax * Ay ∨ A = -(Ax * Ay) := by
        rcases QuotientGroup.eq.mp hq with h1 | hneg
        · left; exact (inv_mul_eq_one.mp h1).symm
        · right
          calc
            A = (Ax * Ay) * ((Ax * Ay)⁻¹ * A) := by group
            _ = (Ax * Ay) * (-1) := by rw [hneg]
            _ = -(Ax * Ay) := by
                apply Subtype.ext
                rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
                  Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      have hconj_eq : sl2ToG0 (conjJ A) = sl2ToG0 (conjJ (Ax * Ay)) := by
        rcases hA_eq with rfl | rfl
        · rfl
        · rw [conjJ_neg, sl2ToG0_neg]
      rw [hconj_eq, conjJ_mul, map_mul, map_mul, ihx Ax hAx.symm, ihy Ay hAy.symm]
  exact hgen (sl2ToG0 M) M (by
    change coprodToPSL (pslEquivG0 (QuotientGroup.mk M)) = QuotientGroup.mk M
    exact pslEquivG0.symm_apply_apply (QuotientGroup.mk M))

/-- Auxiliary extraction of the `SL₂(ℤ)` part of an element of `GL₂(ℤ)`. -/
def gl2ToSLPart (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  if h : Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) = 1 then
    ⟨M, h⟩
  else
    ⟨(M : Matrix (Fin 2) (Fin 2) ℤ) * (matJ : Matrix (Fin 2) (Fin 2) ℤ), by
      have hdetu : Matrix.GeneralLinearGroup.det M = 1 ∨ Matrix.GeneralLinearGroup.det M = -1 :=
        Int.units_eq_one_or (Matrix.GeneralLinearGroup.det M)
      have hdet_neg : Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
        rcases hdetu with h1 | hneg
        · exact (h (congrArg Units.val h1)).elim
        · exact congrArg Units.val hneg
      have hdetJ : Matrix.det (matJ : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by decide
      rw [Matrix.det_mul, hdet_neg, hdetJ]; ring⟩

/-- Determinant sign bit of `M ∈ GL₂(ℤ)` (`false` if `det M = 1`, `true` if `det M = -1`). -/
def gl2Flip (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Bool :=
  decide (Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1)

/-- The canonical surjection `GL₂(ℤ) →* PGLModel = (C₂ ∗ C₃) ⋊_σ C₂` with kernel `{±I}`. -/
noncomputable def gl2ToPGL : Matrix.GeneralLinearGroup (Fin 2) ℤ →* PGLModel where
  toFun M := ⟨sl2ToG0 (gl2ToSLPart M), gl2Flip M⟩
  map_one' := by
    have h1 : Matrix.det ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = 1 := Matrix.det_one
    apply PGLModel.ext
    · have hpart : gl2ToSLPart 1 = 1 := by
        apply Subtype.ext; simp [gl2ToSLPart]
      rw [PGLModel.one_g, hpart, map_one]
    · simp [gl2Flip]
  map_mul' M₁ M₂ := by
    have hdet_eq : ∀ M : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
        Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) = -1 := fun M ↦ by
      rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det M) with h1 | hneg
      · exact Or.inl (congrArg Units.val h1)
      · exact Or.inr (congrArg Units.val hneg)
    have hJ2 :
        (matJ : Matrix (Fin 2) (Fin 2) ℤ) * (matJ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      decide
    have hdet_mul : Matrix.det ((M₁ * M₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.det (M₁ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.det (M₂ : Matrix (Fin 2) (Fin 2) ℤ) :=
      Matrix.det_mul _ _
    rcases hdet_eq M₁ with h1 | h1 <;> rcases hdet_eq M₂ with h2 | h2
    · have h12 : Matrix.det ((M₁ * M₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = 1 := by rw [hdet_mul, h1, h2]; ring
      apply PGLModel.ext
      · change sl2ToG0 (gl2ToSLPart (M₁ * M₂)) =
            sl2ToG0 (gl2ToSLPart M₁) * (if gl2Flip M₁ then _ else sl2ToG0 (gl2ToSLPart M₂))
        have hf1 : gl2Flip M₁ = false := by simp [gl2Flip, h1]
        simp only [hf1, Bool.false_eq_true, ↓reduceIte, ← map_mul]
        apply congrArg sl2ToG0; apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [gl2ToSLPart, h1, h2, h12, ↓reduceDIte]
        exact Units.val_mul M₁ M₂
      · simp [gl2Flip, h1, h2]
    · have h12 : Matrix.det ((M₁ * M₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = -1 := by rw [hdet_mul, h1, h2]; ring
      apply PGLModel.ext
      · change sl2ToG0 (gl2ToSLPart (M₁ * M₂)) =
            sl2ToG0 (gl2ToSLPart M₁) * (if gl2Flip M₁ then _ else sl2ToG0 (gl2ToSLPart M₂))
        have hf1 : gl2Flip M₁ = false := by simp [gl2Flip, h1]
        simp only [hf1, Bool.false_eq_true, ↓reduceIte, ← map_mul]
        apply congrArg sl2ToG0; apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [gl2ToSLPart, h1, h2, h12, show (-1 : ℤ) ≠ 1 by decide, ↓reduceDIte]
        rw [Units.val_mul, Matrix.mul_assoc]
      · simp [gl2Flip, h1, h2]
    · have h12 : Matrix.det ((M₁ * M₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = -1 := by rw [hdet_mul, h1, h2]; ring
      apply PGLModel.ext
      · change sl2ToG0 (gl2ToSLPart (M₁ * M₂)) =
            sl2ToG0 (gl2ToSLPart M₁) *
              (if gl2Flip M₁ then sigmaG0 (sl2ToG0 (gl2ToSLPart M₂)) else _)
        have hf1 : gl2Flip M₁ = true := by simp [gl2Flip, h1]
        simp only [hf1, ↓reduceIte, ← sl2ToG0_conjJ, ← map_mul]
        apply congrArg sl2ToG0; apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [gl2ToSLPart, h1, h2, h12, show (-1 : ℤ) ≠ 1 by decide, ↓reduceDIte, conjJ]
        rw [Units.val_mul]
        set A : Matrix (Fin 2) (Fin 2) ℤ := M₁.val
        set B : Matrix (Fin 2) (Fin 2) ℤ := M₂.val
        set J : Matrix (Fin 2) (Fin 2) ℤ := matJ.val
        calc
          A * B * J = A * 1 * B * J := by simp
          _ = A * (J * J) * B * J := by rw [hJ2]
          _ = (A * J) * (J * B * J) := by simp [Matrix.mul_assoc]
      · simp [gl2Flip, h1, h2]
    · have h12 : Matrix.det ((M₁ * M₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = 1 := by rw [hdet_mul, h1, h2]; ring
      apply PGLModel.ext
      · change sl2ToG0 (gl2ToSLPart (M₁ * M₂)) =
            sl2ToG0 (gl2ToSLPart M₁) *
              (if gl2Flip M₁ then sigmaG0 (sl2ToG0 (gl2ToSLPart M₂)) else _)
        have hf1 : gl2Flip M₁ = true := by simp [gl2Flip, h1]
        simp only [hf1, ↓reduceIte, ← sl2ToG0_conjJ, ← map_mul]
        apply congrArg sl2ToG0; apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [gl2ToSLPart, h1, h2, h12, show (-1 : ℤ) ≠ 1 by decide, ↓reduceDIte, conjJ]
        rw [Units.val_mul]
        set A : Matrix (Fin 2) (Fin 2) ℤ := M₁.val
        set B : Matrix (Fin 2) (Fin 2) ℤ := M₂.val
        set J : Matrix (Fin 2) (Fin 2) ℤ := matJ.val
        calc
          A * B = A * 1 * B * 1 := by simp
          _ = A * (J * J) * B * (J * J) := by rw [hJ2]
          _ = (A * J) * (J * (B * J) * J) := by simp [Matrix.mul_assoc]
      · simp [gl2Flip, h1, h2]

/-- Canonical embedding `SL₂(ℤ) →* GL₂(ℤ)`. -/
def sl2ToGL2 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ where
  toFun A := Units.mk A.1 (A⁻¹).1 (by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl)
    (by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl)
  map_one' := by ext i j; rfl
  map_mul' A B := by ext i j; rfl

lemma gl2ToPGL_sl2ToGL2 (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    gl2ToPGL (sl2ToGL2 A) = ⟨sl2ToG0 A, false⟩ := by
  have hdet : Matrix.det ((sl2ToGL2 A : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 := A.2
  apply PGLModel.ext
  · change sl2ToG0 (gl2ToSLPart (sl2ToGL2 A)) = sl2ToG0 A
    congr 1; apply Subtype.ext; simp [gl2ToSLPart, sl2ToGL2]
  · simp [gl2ToPGL, gl2Flip, hdet]

lemma gl2ToPGL_matJ : gl2ToPGL matJ = ⟨1, true⟩ := by
  have hdet : Matrix.det (matJ : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by decide
  have hJ2 : (matJ : Matrix (Fin 2) (Fin 2) ℤ) * (matJ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide
  apply PGLModel.ext
  · change sl2ToG0 (gl2ToSLPart matJ) = 1
    have h1 : gl2ToSLPart matJ = 1 := by
      apply Subtype.ext; simp [gl2ToSLPart, hdet, hJ2]
    rw [h1, map_one]
  · simp [gl2ToPGL, gl2Flip, hdet]

lemma gl2ToPGL_surjective : Function.Surjective gl2ToPGL := by
  rintro ⟨g, b⟩
  obtain ⟨A, rfl⟩ := sl2ToG0_surjective g
  cases b with
  | false => exact ⟨sl2ToGL2 A, gl2ToPGL_sl2ToGL2 A⟩
  | true =>
    refine ⟨sl2ToGL2 A * matJ, ?_⟩
    rw [map_mul, gl2ToPGL_sl2ToGL2, gl2ToPGL_matJ]
    apply PGLModel.ext <;> simp

lemma gl2ToPGL_eq_one_iff (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    gl2ToPGL M = 1 ↔ M = 1 ∨ M = -1 := by
  constructor
  · intro h
    have hflip : gl2Flip M = false := congrArg PGLModel.flip h
    have hdet : Matrix.det (M : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      simpa [gl2Flip] using hflip
    have hg : sl2ToG0 (gl2ToSLPart M) = 1 := congrArg PGLModel.g h
    rcases (sl2ToG0_eq_one_iff _).mp hg with h1 | hneg
    · left
      have hval := congrArg Subtype.val h1
      simp only [gl2ToSLPart, hdet, ↓reduceDIte] at hval
      exact Units.ext hval
    · right
      have hval := congrArg Subtype.val hneg
      simp only [gl2ToSLPart, hdet, ↓reduceDIte, Matrix.SpecialLinearGroup.coe_neg] at hval
      exact Units.ext hval
  · rintro (rfl | rfl)
    · exact map_one gl2ToPGL
    · have hdet_mat : Matrix.det (-1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide
      have hdet : Matrix.det ((-1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) = 1 := hdet_mat
      apply PGLModel.ext
      · change sl2ToG0 (gl2ToSLPart (-1)) = 1
        have hpart : gl2ToSLPart (-1) = -1 := by
          apply Subtype.ext
          simp only [gl2ToSLPart, hdet, ↓reduceDIte, Matrix.SpecialLinearGroup.coe_neg]
          rfl
        rw [hpart]
        exact (sl2ToG0_eq_one_iff (-1)).mpr (Or.inr rfl)
      · change gl2Flip (-1) = false
        simp [gl2Flip, hdet_mat]

/-! ### Exact capacity and diffuse-index bounds for `SL₂(ℤ)` and `GL₂(ℤ)` -/

/-- Pullback of a tree action along a group homomorphism preserves
`IsTreeActionWithoutInversions`. -/
lemma isTreeAction_compHom {G H V : Type*} [Group G] [Group H] [MulAction H V]
    {T : SimpleGraph V} (hact : IsTreeActionWithoutInversions (G := H) T) (f : G →* H) :
    letI : MulAction G V := MulAction.compHom V f
    IsTreeActionWithoutInversions (G := G) T := by
  let _ : MulAction G V := MulAction.compHom V f
  exact ⟨hact.1, fun g _ _ hadj ↦ hact.2.1 (f g) hadj, fun g _ _ hadj ↦ hact.2.2 (f g) hadj⟩

/-- If `f : G →* H` is surjective with kernel `{1, neg}` (of order `2`, i.e., `neg ≠ 1`) and
`K ≤ H` is finite, then `K.comap f` is finite of cardinality `2 * Nat.card K`. -/
lemma natCard_comap_two_to_one {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hsurj : Function.Surjective f) (neg : G) (hneg_ne : neg ≠ 1)
    (hker : ∀ g : G, f g = 1 ↔ g = 1 ∨ g = neg)
    (K : Subgroup H) [Finite K] :
    Nat.card (K.comap f) = 2 * Nat.card K ∧ Finite (K.comap f) := by
  classical
  let s : H → G := fun h ↦ (hsurj h).choose
  have hs : ∀ h : H, f (s h) = h := fun h ↦ (hsurj h).choose_spec
  have hneg_mul : ∀ g : G, f (g * neg) = f g := fun g ↦ by
    rw [map_mul, (hker neg).mpr (Or.inr rfl), mul_one]
  let e : K × Bool ≃ K.comap f :=
    { toFun := fun ⟨k, b⟩ ↦
        ⟨if b then s k.1 * neg else s k.1, by
          change f (if b then s k.1 * neg else s k.1) ∈ K
          cases b <;> simp [hneg_mul, hs, k.2]⟩
      invFun := fun g ↦
        (⟨f g.1, g.2⟩, decide (g.1 ≠ s (f g.1)))
      left_inv := fun ⟨k, b⟩ ↦ by
        cases b
        · simp [hs]
        · apply Prod.ext
          · apply Subtype.ext; simp [hneg_mul, hs]
          · simp [hneg_mul, hs, hneg_ne]
      right_inv := fun g ↦ by
        apply Subtype.ext
        have hdiff : f ((s (f g.1))⁻¹ * g.1) = 1 := by
          rw [map_mul, map_inv, hs, inv_mul_cancel]
        rcases (hker _).mp hdiff with h1 | h2
        · have hg : g.1 = s (f g.1) := (inv_mul_eq_one.mp h1).symm
          change (if decide (g.1 ≠ s (f g.1)) then s (f g.1) * neg else s (f g.1)) = g.1
          rw [← hg]
          simp
        · have hg : g.1 = s (f g.1) * neg := by
            calc
              g.1 = s (f g.1) * ((s (f g.1))⁻¹ * g.1) := by group
              _ = s (f g.1) * neg := by rw [h2]
          have hne : g.1 ≠ s (f g.1) := by
            intro heq
            have hmul_eq : s (f g.1) * neg = s (f g.1) * 1 := by
              calc
                s (f g.1) * neg = g.1 := hg.symm
                _ = s (f g.1) := heq
                _ = s (f g.1) * 1 := (mul_one _).symm
            exact hneg_ne (mul_left_cancel hmul_eq)
          change (if decide (g.1 ≠ s (f g.1)) then s (f g.1) * neg else s (f g.1)) = g.1
          simp only [decide_eq_true hne, ↓reduceIte]
          exact hg.symm }
  have hfin : Finite (K.comap f) := Finite.of_equiv _ e
  refine ⟨?_, hfin⟩
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [Nat.card_congr e.symm, Nat.card_prod, hbool, mul_comm]

/-- Conjugate stabilizers in a group action have equal cardinality and finiteness. -/
lemma natCard_stabilizer_smul {G V : Type*} [Group G] [MulAction G V] (g : G) (v : V) :
    Nat.card (MulAction.stabilizer G (g • v)) = Nat.card (MulAction.stabilizer G v) ∧
    (Finite (MulAction.stabilizer G v) → Finite (MulAction.stabilizer G (g • v))) := by
  let e : MulAction.stabilizer G v ≃ MulAction.stabilizer G (g • v) :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, by
        change (g * x.1 * g⁻¹) • (g • v) = g • v
        rw [mul_smul, mul_smul, inv_smul_smul, x.2]⟩
      invFun := fun y ↦ ⟨g⁻¹ * y.1 * g, by
        change (g⁻¹ * y.1 * g) • v = v
        rw [mul_smul, mul_smul, y.2, inv_smul_smul]⟩
      left_inv := fun ⟨x, _⟩ ↦ by apply Subtype.ext; group
      right_inv := fun ⟨y, _⟩ ↦ by apply Subtype.ext; group }
  exact ⟨Nat.card_congr e.symm, fun h ↦ Finite.of_equiv _ e⟩

/-- The `SL₂(ℤ)` action on `bsGraph` has vertex stabilizers of order `4` (on `inl`) and `6`
(on `inr`). -/
lemma sl2_stabilizer_orders :
    letI : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) BSVert :=
      MulAction.compHom BSVert (gl2ToPGL.comp sl2ToGL2)
    (∀ v : BSVert, Finite (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) v)) ∧
    (∀ q : G0 ⧸ H2,
      Nat.card (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (.inl q : BSVert)) = 4) ∧
    (∀ q : G0 ⧸ H3,
      Nat.card (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (.inr q : BSVert)) = 6) := by
  let _ : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) BSVert :=
    MulAction.compHom BSVert (gl2ToPGL.comp sl2ToGL2)
  have hneg_ne : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ≠ 1 := by decide
  have : Finite H2 := Nat.finite_of_card_ne_zero (by rw [natCard_H2]; omega)
  have : Finite H3 := Nat.finite_of_card_ne_zero (by rw [natCard_H3]; omega)
  have hstab1 : MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsRoot =
      H2.comap sl2ToG0 := by
    ext A
    change gl2ToPGL (sl2ToGL2 A) • bsRoot = bsRoot ↔ sl2ToG0 A ∈ H2
    rw [gl2ToPGL_sl2ToGL2]
    simp [bsRoot, show sl2ToG0 A • ((1 : G0) : G0 ⧸ H2) = (sl2ToG0 A : G0 ⧸ H2) from by
      change ((sl2ToG0 A * 1 : G0) : G0 ⧸ H2) = _; rw [mul_one], mk_eq_mk_one_iff]
  have hstab2 : MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsBaseR =
      H3.comap sl2ToG0 := by
    ext A
    change gl2ToPGL (sl2ToGL2 A) • bsBaseR = bsBaseR ↔ sl2ToG0 A ∈ H3
    rw [gl2ToPGL_sl2ToGL2]
    simp [bsBaseR, show sl2ToG0 A • ((1 : G0) : G0 ⧸ H3) = (sl2ToG0 A : G0 ⧸ H3) from by
      change ((sl2ToG0 A * 1 : G0) : G0 ⧸ H3) = _; rw [mul_one], mk_eq_mk_one_iff]
  have hcard1 :=
    natCard_comap_two_to_one sl2ToG0 sl2ToG0_surjective (-1) hneg_ne sl2ToG0_eq_one_iff H2
  have hcard2 :=
    natCard_comap_two_to_one sl2ToG0 sl2ToG0_surjective (-1) hneg_ne sl2ToG0_eq_one_iff H3
  rw [natCard_H2] at hcard1
  rw [natCard_H3] at hcard2
  have h1_card :
      Nat.card (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsRoot) = 4 := by
    rw [hstab1]; exact hcard1.1
  have h1_fin : Finite (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsRoot) := by
    rw [hstab1]; exact hcard1.2
  have h2_card :
      Nat.card (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsBaseR) = 6 := by
    rw [hstab2]; exact hcard2.1
  have h2_fin : Finite (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsBaseR) := by
    rw [hstab2]; exact hcard2.2
  have hinl : ∀ q : G0 ⧸ H2, ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      A • bsRoot = .inl q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨A, rfl⟩ := sl2ToG0_surjective x
      refine ⟨A, ?_⟩
      change gl2ToPGL (sl2ToGL2 A) • bsRoot = .inl (sl2ToG0 A : G0 ⧸ H2)
      rw [gl2ToPGL_sl2ToGL2]
      simp [bsRoot, show sl2ToG0 A • ((1 : G0) : G0 ⧸ H2) = (sl2ToG0 A : G0 ⧸ H2) from by
        change ((sl2ToG0 A * 1 : G0) : G0 ⧸ H2) = _; rw [mul_one]]
  have hinr : ∀ q : G0 ⧸ H3, ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      A • bsBaseR = .inr q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨A, rfl⟩ := sl2ToG0_surjective x
      refine ⟨A, ?_⟩
      change gl2ToPGL (sl2ToGL2 A) • bsBaseR = .inr (sl2ToG0 A : G0 ⧸ H3)
      rw [gl2ToPGL_sl2ToGL2]
      simp [bsBaseR, show sl2ToG0 A • ((1 : G0) : G0 ⧸ H3) = (sl2ToG0 A : G0 ⧸ H3) from by
        change ((sl2ToG0 A * 1 : G0) : G0 ⧸ H3) = _; rw [mul_one]]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    cases v with
    | inl q =>
      obtain ⟨A, hA⟩ := hinl q
      rw [← hA]; exact (natCard_stabilizer_smul A _).2 h1_fin
    | inr q =>
      obtain ⟨A, hA⟩ := hinr q
      rw [← hA]; exact (natCard_stabilizer_smul A _).2 h2_fin
  · intro q
    obtain ⟨A, hA⟩ := hinl q
    rw [← hA, (natCard_stabilizer_smul A _).1, h1_card]
  · intro q
    obtain ⟨A, hA⟩ := hinr q
    rw [← hA, (natCard_stabilizer_smul A _).1, h2_card]

/-- The `GL₂(ℤ)` action on `bsGraph` has vertex stabilizers of order `8` (on `inl`) and `12`
(on `inr`). -/
lemma gl2_stabilizer_orders :
    letI : MulAction (Matrix.GeneralLinearGroup (Fin 2) ℤ) BSVert :=
      MulAction.compHom BSVert gl2ToPGL
    (∀ v : BSVert, Finite (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) v)) ∧
    (∀ q : G0 ⧸ H2,
      Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ)
        (.inl q : BSVert)) = 8) ∧
    (∀ q : G0 ⧸ H3,
      Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ)
        (.inr q : BSVert)) = 12) := by
  let _ : MulAction (Matrix.GeneralLinearGroup (Fin 2) ℤ) BSVert :=
    MulAction.compHom BSVert gl2ToPGL
  have hneg_ne : (-1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) ≠ 1 := by
    intro h
    have hval := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦
      (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    norm_num at hval
  have : Finite (MulAction.stabilizer PGLModel bsRoot) := pglModel_stab_root.2
  have : Finite (MulAction.stabilizer PGLModel bsBaseR) := pglModel_stab_baseR.2
  have hstab1 : MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsRoot =
      (MulAction.stabilizer PGLModel bsRoot).comap gl2ToPGL := rfl
  have hstab2 : MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsBaseR =
      (MulAction.stabilizer PGLModel bsBaseR).comap gl2ToPGL := rfl
  have hcard1 := natCard_comap_two_to_one gl2ToPGL gl2ToPGL_surjective (-1) hneg_ne
    gl2ToPGL_eq_one_iff (MulAction.stabilizer PGLModel bsRoot)
  have hcard2 := natCard_comap_two_to_one gl2ToPGL gl2ToPGL_surjective (-1) hneg_ne
    gl2ToPGL_eq_one_iff (MulAction.stabilizer PGLModel bsBaseR)
  rw [pglModel_stab_root.1] at hcard1
  rw [pglModel_stab_baseR.1] at hcard2
  have h1_card :
      Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsRoot) = 8 := by
    rw [hstab1]; exact hcard1.1
  have h1_fin : Finite (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsRoot) := by
    rw [hstab1]; exact hcard1.2
  have h2_card :
      Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsBaseR) = 12 := by
    rw [hstab2]; exact hcard2.1
  have h2_fin : Finite (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsBaseR) := by
    rw [hstab2]; exact hcard2.2
  have hinl : ∀ q : G0 ⧸ H2, ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      M • bsRoot = .inl q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨M, hM⟩ := gl2ToPGL_surjective ⟨x, false⟩
      refine ⟨M, ?_⟩
      change gl2ToPGL M • bsRoot = .inl (x : G0 ⧸ H2)
      rw [hM]
      simp [bsRoot, show x • ((1 : G0) : G0 ⧸ H2) = (x : G0 ⧸ H2) from by
        change ((x * 1 : G0) : G0 ⧸ H2) = _; rw [mul_one]]
  have hinr : ∀ q : G0 ⧸ H3, ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      M • bsBaseR = .inr q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨M, hM⟩ := gl2ToPGL_surjective ⟨x, false⟩
      refine ⟨M, ?_⟩
      change gl2ToPGL M • bsBaseR = .inr (x : G0 ⧸ H3)
      rw [hM]
      simp [bsBaseR, show x • ((1 : G0) : G0 ⧸ H3) = (x : G0 ⧸ H3) from by
        change ((x * 1 : G0) : G0 ⧸ H3) = _; rw [mul_one]]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    cases v with
    | inl q =>
      obtain ⟨M, hM⟩ := hinl q
      rw [← hM]; exact (natCard_stabilizer_smul M _).2 h1_fin
    | inr q =>
      obtain ⟨M, hM⟩ := hinr q
      rw [← hM]; exact (natCard_stabilizer_smul M _).2 h2_fin
  · intro q
    obtain ⟨M, hM⟩ := hinl q
    rw [← hM, (natCard_stabilizer_smul M _).1, h1_card]
  · intro q
    obtain ⟨M, hM⟩ := hinr q
    rw [← hM, (natCard_stabilizer_smul M _).1, h2_card]

/-- The collision capacity of `SL₂(ℤ) ≅ C₄ *_{C₂} C₆` equals `6`. -/
theorem collisionCapacity_sl2_int :
    Collision.collisionCapacity (Matrix.SpecialLinearGroup (Fin 2) ℤ) = 6 := by
  let _ : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) BSVert :=
    MulAction.compHom BSVert (gl2ToPGL.comp sl2ToGL2)
  have : Nonempty BSVert := ⟨bsRoot⟩
  have hact := isTreeAction_compHom pglModel_treeAction (gl2ToPGL.comp sl2ToGL2)
  obtain ⟨hfin, hinl, hinr⟩ := sl2_stabilizer_orders
  rw [collisionCapacity_eq_iSup_card_stabilizer_of_treeAction bsGraph hact hfin]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun v ↦ ?_
    cases v with
    | inl q => rw [hinl q]; exact Nat.cast_le.mpr (by decide)
    | inr q => rw [hinr q]; exact le_rfl
  · calc
      (6 : ℕ∞) = (Nat.card (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ)
          bsBaseR) : ℕ∞) := by rw [bsBaseR, hinr ((1 : G0) : G0 ⧸ H3)]; rfl
      _ ≤ _ := le_iSup (fun v : BSVert ↦ (Nat.card
          (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) v) : ℕ∞)) bsBaseR

/-- Every finite-index diffuse subgroup of `SL₂(ℤ)` has index at least `12`, strictly separating
`κ(SL₂(ℤ)) = 6 < 12 ≤ δ(SL₂(ℤ))`. -/
theorem twelve_le_index_of_diffuse_sl2_int
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [H.FiniteIndex] [Collision.Diffuse H] :
    12 ≤ H.index := by
  let _ : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) BSVert :=
    MulAction.compHom BSVert (gl2ToPGL.comp sl2ToGL2)
  obtain ⟨hfin, hinl, hinr⟩ := sl2_stabilizer_orders
  have : Finite (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsRoot) :=
    hfin bsRoot
  have : Finite (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsBaseR) :=
    hfin bsBaseR
  let _ : Fintype (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsRoot) :=
    Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsBaseR) :=
    Fintype.ofFinite _
  have hdvd4 : 4 ∣ H.index := by
    have h := Kappa.card_dvd_index_of_torsionFree H
      (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsRoot).subtype
      Subtype.val_injective
    rwa [← Nat.card_eq_fintype_card, bsRoot, hinl ((1 : G0) : G0 ⧸ H2)] at h
  have hdvd6 : 6 ∣ H.index := by
    have h := Kappa.card_dvd_index_of_torsionFree H
      (MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ) bsBaseR).subtype
      Subtype.val_injective
    rwa [← Nat.card_eq_fintype_card, bsBaseR, hinr ((1 : G0) : G0 ⧸ H3)] at h
  have hdvd12 : 12 ∣ H.index := by
    have hlcm : Nat.lcm 4 6 ∣ H.index := Nat.lcm_dvd hdvd4 hdvd6
    rwa [show Nat.lcm 4 6 = 12 by decide] at hlcm
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hdvd12

/-- The collision capacity of `GL₂(ℤ) ≅ D₄ *_{C₂²} D₆` equals `12`, an amalgamated linear group
whose quotient `PGL₂(ℤ) ≅ C₂² *_{C₂} S₃` is not a free product. -/
theorem collisionCapacity_gl2_int :
    Collision.collisionCapacity (Matrix.GeneralLinearGroup (Fin 2) ℤ) = 12 := by
  let _ : MulAction (Matrix.GeneralLinearGroup (Fin 2) ℤ) BSVert :=
    MulAction.compHom BSVert gl2ToPGL
  have : Nonempty BSVert := ⟨bsRoot⟩
  have hact := isTreeAction_compHom pglModel_treeAction gl2ToPGL
  obtain ⟨hfin, hinl, hinr⟩ := gl2_stabilizer_orders
  rw [collisionCapacity_eq_iSup_card_stabilizer_of_treeAction bsGraph hact hfin]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun v ↦ ?_
    cases v with
    | inl q => rw [hinl q]; exact Nat.cast_le.mpr (by decide)
    | inr q => rw [hinr q]; exact le_rfl
  · calc
      (12 : ℕ∞) = (Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ)
          bsBaseR) : ℕ∞) := by rw [bsBaseR, hinr ((1 : G0) : G0 ⧸ H3)]; rfl
      _ ≤ _ := le_iSup (fun v : BSVert ↦ (Nat.card
          (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) v) : ℕ∞)) bsBaseR

/-- Every finite-index diffuse subgroup of `GL₂(ℤ)` has index at least `24`, strictly separating
`κ(GL₂(ℤ)) = 12 < 24 ≤ δ(GL₂(ℤ))`. -/
theorem twentyfour_le_index_of_diffuse_gl2_int
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ)) [H.FiniteIndex] [Collision.Diffuse H] :
    24 ≤ H.index := by
  let _ : MulAction (Matrix.GeneralLinearGroup (Fin 2) ℤ) BSVert :=
    MulAction.compHom BSVert gl2ToPGL
  obtain ⟨hfin, hinl, hinr⟩ := gl2_stabilizer_orders
  have : Finite (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsRoot) :=
    hfin bsRoot
  have : Finite (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsBaseR) :=
    hfin bsBaseR
  let _ : Fintype (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsRoot) :=
    Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsBaseR) :=
    Fintype.ofFinite _
  have hdvd8 : 8 ∣ H.index := by
    have h := Kappa.card_dvd_index_of_torsionFree H
      (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsRoot).subtype
      Subtype.val_injective
    rwa [← Nat.card_eq_fintype_card, bsRoot, hinl ((1 : G0) : G0 ⧸ H2)] at h
  have hdvd12 : 12 ∣ H.index := by
    have h := Kappa.card_dvd_index_of_torsionFree H
      (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) ℤ) bsBaseR).subtype
      Subtype.val_injective
    rwa [← Nat.card_eq_fintype_card, bsBaseR, hinr ((1 : G0) : G0 ⧸ H3)] at h
  have hdvd24 : 24 ∣ H.index := by
    have hlcm : Nat.lcm 8 12 ∣ H.index := Nat.lcm_dvd hdvd8 hdvd12
    rwa [show Nat.lcm 8 12 = 24 by decide] at hlcm
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hdvd24

end LinearModular

end KappaGeom.Proved
