module

public import Order.Flagship2.TwoGlide

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Multi-glide failure of `UniqueProds` in arbitrary rank `ℤⁿ`

This file generalizes the two-glide construction in `Flagship2.TwoGlide` to an arbitrary finite
list of coset-separated glides `[g₁, …, g_d]` acting on a lattice chart `F : LatticeChart U G`,
together with a dimension-generic box-corner return-cycle lemma for `Fin d → ℤ`.

## Main results

* `UnitGen.MultiGlide.not_uniqueProds_of_glides`: if a nonempty list of glides `gs` is
  coset-separated (`AllSep gs`) and every core point `y ∈ multiCore gs` admits a return cycle
  into the `2^d` corner outputs `multiCorners gs`, then `¬ UniqueProds G`.
* `UnitGen.MultiGlide.hasReturnCycle_of_box`: any vector `y` lying inside the scaled
  parallelotope `c + ∑ᵢ [-1, 1] · 2 uᵢ` admits a return cycle into the `2^d` box corners.
-/

@[expose] public section

namespace UnitGen.MultiGlide

open Finset Flagship2.TwoGlide
open scoped Pointwise

section IteratedGlides

variable {G U : Type*} [Group G] [AddCommGroup U] {F : LatticeChart U G}

private theorem hasProduct_wrap [DecidableEq G] {A B C D : Finset G} {x l r : G}
    (p : HasProduct A B x) (hl : l ∈ C) (hr : r ∈ D) :
    HasProduct (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := p
  exact ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, by simp only [mul_assoc]⟩

private theorem isRepeated_wrap [DecidableEq G] {A B C D : Finset G} {x l r : G}
    (p : IsRepeated A B x) (hl : l ∈ C) (hr : r ∈ D) :
    IsRepeated (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl, h, hne⟩ := p
  refine ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, _, mul_mem_mul hl hc, _, mul_mem_mul hd hr,
    by simp only [mul_assoc], ?_, fun e ↦ hne (mul_left_cancel e)⟩
  rw [← h]; simp only [mul_assoc]

private theorem isRepeated_mul_left [DecidableEq G] {A B C : Finset G} {x l : G}
    (p : IsRepeated A B x) (hl : l ∈ C) : IsRepeated (C * A) B (l * x) := by
  simpa using isRepeated_wrap p hl (show (1 : G) ∈ (1 : Finset G) from mem_singleton_self _)

private theorem isRepeated_cross [DecidableEq G] {A B C D : Finset G} {x y l r m n : G}
    (p : HasProduct A B x) (q : HasProduct A B y)
    (hl : l ∈ C) (hr : r ∈ D) (hm : m ∈ C) (hn : n ∈ D)
    (hsep : ∀ a ∈ A, ∀ c ∈ A, l * a ≠ m * c) (heq : l * x * r = m * y * n) :
    IsRepeated (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := p
  obtain ⟨c, hc, d, hd, rfl⟩ := q
  refine ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, _, mul_mem_mul hm hc, _, mul_mem_mul hd hn,
    by simp only [mul_assoc], ?_, hsep _ ha _ hc⟩
  rw [heq]; simp only [mul_assoc]

private theorem closed_walk_finset (L : List U) (x : U) :
    ∃ P : Finset U, x ∈ P ∧ ∀ p ∈ P, p = x + L.sum ∨ ∃ d ∈ L, p + d ∈ P := by
  classical
  induction L generalizing x with
  | nil => exact ⟨{x}, by simp⟩
  | cons d L ih =>
    obtain ⟨P, hx, hP⟩ := ih (x + d)
    refine ⟨insert x P, mem_insert_self .., ?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact .inr ⟨d, by simp, mem_insert_of_mem hx⟩
    rcases hP _ hp with he | ⟨t, ht, hm⟩
    · exact .inl (by simpa [add_assoc] using he)
    exact .inr ⟨t, by simp [ht], mem_insert_of_mem hm⟩

private theorem exists_padding_finset (R : U → Prop) (Y : Finset U)
    (h : ∀ y ∈ Y, HasReturnCycle R y) :
    ∃ P : Finset U, P.Nonempty ∧ ∀ p ∈ P, ∀ y ∈ Y, ∃ q ∈ P, R (p + y - q) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | @insert y Y _ ih =>
    obtain ⟨P, hp, hP⟩ := ih (fun z hz ↦ h z (mem_insert_of_mem hz))
    obtain ⟨L, hne, hsum, hR⟩ := h y (mem_insert_self ..)
    obtain ⟨t, T, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨S, ht, hS⟩ := closed_walk_finset T t
    let Q := insert (0 : U) S
    have hq0 : (0 : U) ∈ Q := mem_insert_self ..
    have hstep (q : U) (hq : q ∈ Q) : ∃ d ∈ t :: T, q + d ∈ Q := by
      have hstart : ∃ d ∈ t :: T, (0 : U) + d ∈ Q :=
        ⟨t, by simp, by rw [zero_add]; exact mem_insert_of_mem ht⟩
      rcases mem_insert.mp hq with rfl | hh
      · exact hstart
      rcases hS _ hh with he | ⟨d, hd, hq'⟩
      · rw [he, show t + T.sum = 0 from hsum]; exact hstart
      exact ⟨d, by simp [hd], mem_insert_of_mem hq'⟩
    refine ⟨P + Q, hp.add ⟨_, hq0⟩, ?_⟩
    intro x hx z hz
    obtain ⟨p, hp', q, hq', rfl⟩ := mem_add.mp hx
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨d, hd, hd'⟩ := hstep q hq'
      exact ⟨_, add_mem_add hp' hd',
        by rw [show p + q + z - (p + (q + d)) = z - d by abel]; exact hR d hd⟩
    obtain ⟨p', hp'', he⟩ := hP p hp' z hz
    exact ⟨_, add_mem_add hp'' hq',
      by rw [show p + q + z - (p' + q) = p + z - p' by abel]; exact he⟩

private theorem not_uniqueProds_of_padded {A B : Finset G} (Y : Finset U)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hguard : GuardedBy A B (fun x ↦ ∃ y ∈ Y, x = F.f y))
    (hcyc : ∀ y ∈ Y, HasReturnCycle (fun z ↦ IsRepeated A B (F.f z)) y) :
    ¬ UniqueProds G := by
  classical
  obtain ⟨P, hPne, hP⟩ := exists_padding_finset _ _ hcyc
  intro hup
  obtain ⟨x, hx, b, hb, huniq⟩ := hup.uniqueMul_of_nonempty ((hPne.image F.f).mul hA) hB
  obtain ⟨w, hw, a, ha, rfl⟩ := mem_mul.mp hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hrep : IsRepeated (P.image F.f * A) B (F.f p * a * b) := by
    rw [mul_assoc]
    rcases hguard _ ha _ hb with hr | ⟨y, hy, he⟩
    · exact isRepeated_mul_left hr (mem_image_of_mem _ hp)
    obtain ⟨q, hq, hr'⟩ := hP p hp y hy
    rw [he, ← F.map_add, show p + y = q + (p + y - q) by abel, F.map_add]
    exact isRepeated_mul_left hr' (mem_image_of_mem _ hq)
  obtain ⟨_, ha', _, hb', _, hc', _, hd', he1, he2, hne⟩ := hrep
  exact hne ((huniq ha' hb' he1).1.trans (huniq hc' hd' he2).1.symm)

/-! ### Single-glide step identities (reusing `Glide` definitions) -/

private theorem leftEven_mem [DecidableEq G] (g : Glide F) {Y : Finset U} {t : U} (ht : t ∈ Y)
    (i : Bool) : g.leftEven t i ∈ g.leftSet Y :=
  mem_biUnion.mpr ⟨t, ht, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩

private theorem leftOdd_mem [DecidableEq G] (g : Glide F) {Y : Finset U} {t : U} (ht : t ∈ Y)
    (i : Bool) : g.leftOdd t i ∈ g.leftSet Y :=
  mem_biUnion.mpr ⟨t, ht, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩

private theorem rightEven_mem [DecidableEq G] (g : Glide F) (i : Bool) :
    g.rightEven i ∈ g.rightSet :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

private theorem rightOdd_mem [DecidableEq G] (g : Glide F) (i : Bool) :
    g.rightOdd i ∈ g.rightSet :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

private theorem odd_cancel (g : Glide F) (t y : U) (i j : Bool) :
    g.leftEven t i * F.f y * g.rightOdd j = g.leftOdd y j * F.f t * g.rightEven i := by
  unfold Glide.leftEven Glide.leftOdd Glide.rightOdd Glide.rightEven
  rw [← mul_assoc, ← F.map_add, ← F.map_add, mul_assoc _ g.b (F.f t), g.act t,
    ← mul_assoc (F.f (y + g.oddShift j)) (F.f (g.s t)) g.b, mul_assoc _ g.b,
    g.act (g.evenShift i)]
  simp only [← mul_assoc, ← F.map_add, map_add]
  congr 2
  abel

private theorem even_even_eq (g : Glide F) (t y : U) (i j : Bool) :
    g.leftEven t i * F.f y * g.rightEven j =
      F.f (g.s t + y + (g.s (g.evenShift i) + g.evenShift j)) := by
  unfold Glide.leftEven Glide.rightEven
  rw [← F.map_add, ← F.map_add, map_add]
  congr 1
  abel

private theorem odd_odd_eq (g : Glide F) (t y : U) (i j : Bool) :
    g.leftOdd y j * F.f t * g.rightOdd i =
      F.f (g.s t + y + (g.oddShift j + g.s (g.oddShift i) + g.w)) := by
  unfold Glide.leftOdd Glide.rightOdd
  rw [mul_assoc _ g.b, g.act, ← mul_assoc (F.f (y + g.oddShift j)) (F.f (g.s t)) g.b,
    mul_assoc _ g.b, ← mul_assoc g.b, g.act, mul_assoc _ g.b, g.sq]
  simp only [← F.map_add]
  congr 1
  abel

private theorem even_cancel (g : Glide F) (t y : U) (j : Bool) :
    g.leftEven t (!j) * F.f y * g.rightEven j =
      g.leftOdd y j * F.f t * g.rightOdd (!j) := by
  rw [even_even_eq, odd_odd_eq]
  congr 2
  cases j <;> simp [Glide.evenShift, Glide.oddShift, g.fix, g.flip] <;> abel

private theorem corner_eq (g : Glide F) (t y : U) (j : Bool) :
    g.leftEven t (!j) * F.f y * g.rightEven j =
      F.f (g.s t + y + g.w + (g.oddShift j + g.oddShift j)) := by
  rw [even_even_eq]
  congr 1
  cases j <;> simp [Glide.oddShift, Glide.evenShift, g.fix, g.flip] <;> abel

private theorem pair_repeated [DecidableEq G] (g : Glide F) {A B : Finset G} {Y : Finset U}
    {t y : U} (ht : t ∈ Y) (hy : y ∈ Y) (hsep : g.Sep A)
    (hhit : ∀ z ∈ Y, HasProduct A B (F.f z)) (j : Bool) :
    IsRepeated (g.leftSet Y * A) (B * g.rightSet)
      (g.leftEven t (!j) * F.f y * g.rightEven j) :=
  isRepeated_cross (hhit y hy) (hhit t ht) (leftEven_mem g ht _) (rightEven_mem g _)
    (leftOdd_mem g hy _) (rightOdd_mem g _) (hsep _ _) (even_cancel g _ _ _)

private theorem step_guard [DecidableEq G] [DecidableEq U] (g : Glide F) {A B : Finset G}
    {Y : Finset U} (hsep : g.Sep A) (hhit : ∀ z ∈ Y, HasProduct A B (F.f z))
    (hold : GuardedBy A B (fun x ↦ ∃ y ∈ Y, x = F.f y)) :
    GuardedBy (g.leftSet Y * A) (B * g.rightSet)
      (fun x ↦ ∃ y ∈ g.nextCore Y, x = F.f y) := by
  intro a ha b hb
  obtain ⟨l, hl, x, hx, rfl⟩ := mem_mul.mp ha
  obtain ⟨w, hw, r, hr, rfl⟩ := mem_mul.mp hb
  rw [mul_assoc, ← mul_assoc x, ← mul_assoc]
  rcases hold _ hx _ hw with hrep | ⟨y, hy, he⟩
  · exact .inl (isRepeated_wrap hrep hl hr)
  rw [he]
  obtain ⟨t, ht, hl'⟩ := mem_biUnion.mp hl
  have hp := pair_repeated g ht hy hsep hhit
  have hq (i j) := isRepeated_cross (hhit y hy) (hhit t ht) (leftEven_mem g ht i)
    (rightOdd_mem g j) (leftOdd_mem g hy j) (rightEven_mem g i) (hsep _ _) (odd_cancel g t y i j)
  have hq' (i j) := isRepeated_cross (hhit t ht) (hhit y hy) (leftEven_mem g hy i)
    (rightOdd_mem g j) (leftOdd_mem g ht j) (rightEven_mem g i) (hsep _ _) (odd_cancel g y t i j)
  rcases mem_union.mp hl' with hi | hi <;> obtain ⟨i, _, rfl⟩ := mem_image.mp hi <;>
    rcases mem_union.mp hr with hj | hj <;> obtain ⟨j, _, rfl⟩ := mem_image.mp hj
  · by_cases hij : i = !j
    · subst i; exact .inl (hp j)
    right
    rw [even_even_eq]
    refine ⟨_, mem_biUnion.mpr ⟨_, ht, mem_biUnion.mpr ⟨_, hy, ?_⟩⟩, rfl⟩
    cases i <;> cases j <;> first | contradiction | (simp [Glide.evenShift, g.fix, g.flip]; done) |
      (simp [Glide.evenShift, g.fix, g.flip]; abel_nf; simp)
  · exact .inl (hq i j)
  · rw [← odd_cancel]; exact .inl (hq' j i)
  · by_cases hij : j = !i
    · subst j; rw [← even_cancel]; exact .inl (pair_repeated g hy ht hsep hhit i)
    right
    rw [odd_odd_eq]
    refine ⟨_, mem_biUnion.mpr ⟨_, hy, mem_biUnion.mpr ⟨_, ht, ?_⟩⟩, rfl⟩
    cases i <;> cases j <;> first | contradiction | simp [Glide.oddShift, g.flip]

private theorem step_hasProduct [DecidableEq G] [DecidableEq U] (g : Glide F) {A B : Finset G}
    {Y : Finset U} (hhit : ∀ z ∈ Y, HasProduct A B (F.f z)) :
    ∀ z ∈ g.nextCore Y, HasProduct (g.leftSet Y * A) (B * g.rightSet) (F.f z) := by
  intro z hz
  simp only [Glide.nextCore, mem_biUnion, mem_insert, mem_singleton] at hz
  rcases hz with ⟨t, ht, y, hy, rfl | rfl | rfl⟩
  · have h := hasProduct_wrap (hhit y hy) (leftEven_mem g ht false) (rightEven_mem g false)
    simpa [even_even_eq, Glide.evenShift, g.flip] using h
  · have h := hasProduct_wrap (hhit t ht) (leftOdd_mem g hy true) (rightOdd_mem g true)
    simpa [odd_odd_eq, Glide.oddShift, g.flip] using h
  · have h := hasProduct_wrap (hhit y hy) (leftEven_mem g ht true) (rightEven_mem g true)
    simpa [even_even_eq, Glide.evenShift, g.fix, g.flip, add_assoc, add_left_comm, add_comm] using h

private theorem step_shift_repeated [DecidableEq G] (g : Glide F) {A B : Finset G} {Y : Finset U}
    {t y : U} (ht : t ∈ Y) (hrep : IsRepeated A B (F.f y)) (j : Bool) :
    IsRepeated (g.leftSet Y * A) (B * g.rightSet)
      (F.f (g.s t + y + g.w + (g.oddShift j + g.oddShift j))) := by
  rw [← corner_eq]
  exact isRepeated_wrap hrep (leftEven_mem g ht _) (rightEven_mem g _)

private theorem step_corner_repeated [DecidableEq G] (g : Glide F) {A B : Finset G} {Y : Finset U}
    {t y : U} (ht : t ∈ Y) (hy : y ∈ Y) (hsep : g.Sep A)
    (hhit : ∀ z ∈ Y, HasProduct A B (F.f z)) (j : Bool) :
    IsRepeated (g.leftSet Y * A) (B * g.rightSet)
      (F.f (g.s t + y + g.w + (g.oddShift j + g.oddShift j))) := by
  rw [← corner_eq]
  exact pair_repeated g ht hy hsep hhit j

/-! ### Iterated multi-glide construction -/

/-- Iterated boundary core for a list of glides. -/
def multiCore [DecidableEq U] : List (Glide F) → Finset U
  | [] => {0}
  | g :: rest => g.nextCore (multiCore rest)

/-- Iterated left factor set for a list of glides. -/
def multiLeft [DecidableEq G] [DecidableEq U] : List (Glide F) → Finset G
  | [] => {1}
  | g :: rest => g.leftSet (multiCore rest) * multiLeft rest

/-- Iterated right factor set for a list of glides. -/
def multiRight [DecidableEq G] : List (Glide F) → Finset G
  | [] => {1}
  | g :: rest => multiRight rest * g.rightSet

/-- Iterated `2^d` corner outputs `∑ g_i.w ± 2 g_i.u` for a list of glides. -/
def multiCorners [DecidableEq U] : List (Glide F) → Finset U
  | [] => {0}
  | g :: rest =>
    (multiCorners rest).biUnion fun c ↦
      {c + g.w + (g.u + g.u), c + g.w + (-g.u + -g.u)}

/-- Inductive coset-separation condition for a list of glides. -/
def AllSep [DecidableEq G] [DecidableEq U] : List (Glide F) → Prop
  | [] => True
  | g :: rest => g.Sep (multiLeft rest) ∧ AllSep rest

/-- `Glide.nextCore` depends only on `g.w`, `g.s`, and `Y` (never on `g.u` or `g.b`). -/
theorem nextCore_congr [DecidableEq U] {g₁ g₂ : Glide F}
    (hw : g₁.w = g₂.w) (hs : g₁.s = g₂.s) {Y₁ Y₂ : Finset U} (hY : Y₁ = Y₂) :
    g₁.nextCore Y₁ = g₂.nextCore Y₂ := by
  subst hY
  unfold Glide.nextCore
  rw [hw, hs]

/-- `Glide.core` depends only on `g.w` and `g.s`. -/
theorem core_congr [DecidableEq U] {g₁ g₂ : Glide F}
    (hw : g₁.w = g₂.w) (hs : g₁.s = g₂.s) :
    g₁.core = g₂.core :=
  nextCore_congr hw hs rfl

/-- `multiCore` depends only on the `w` and `s` fields of each glide. -/
theorem multiCore_congr [DecidableEq U] :
    ∀ {gs₁ gs₂ : List (Glide F)},
      List.Forall₂ (fun g₁ g₂ ↦ g₁.w = g₂.w ∧ g₁.s = g₂.s) gs₁ gs₂ →
      multiCore gs₁ = multiCore gs₂
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ⟨hw, hs⟩ ht => nextCore_congr hw hs (multiCore_congr ht)

theorem zero_mem_multiCore [DecidableEq U] (gs : List (Glide F)) : (0 : U) ∈ multiCore gs := by
  induction gs with
  | nil => simp [multiCore]
  | cons g rest ih =>
    simp only [multiCore, Glide.nextCore, mem_biUnion, mem_insert, mem_singleton]
    exact ⟨0, ih, 0, ih, .inl (by simp)⟩

theorem multi_hasProduct [DecidableEq G] [DecidableEq U] (gs : List (Glide F)) :
    ∀ z ∈ multiCore gs, HasProduct (multiLeft gs) (multiRight gs) (F.f z) := by
  induction gs with
  | nil =>
    intro z hz
    rw [multiCore, mem_singleton] at hz
    subst hz
    exact ⟨1, by simp [multiLeft], 1, by simp [multiRight], by simp [F.map_zero]⟩
  | cons g rest ih =>
    exact step_hasProduct g ih

theorem multi_guard [DecidableEq G] [DecidableEq U] (gs : List (Glide F)) (hsep : AllSep gs) :
    GuardedBy (multiLeft gs) (multiRight gs) (fun x ↦ ∃ y ∈ multiCore gs, x = F.f y) := by
  induction gs with
  | nil =>
    intro a ha b hb
    simp only [multiLeft, multiRight, mem_singleton] at ha hb
    subst ha; subst hb
    exact .inr ⟨0, by simp [multiCore], by simp [F.map_zero]⟩
  | cons g rest ih =>
    exact step_guard g hsep.1 (multi_hasProduct rest) (ih hsep.2)

theorem multi_corners_repeated [DecidableEq G] [DecidableEq U] (gs : List (Glide F))
    (hne : gs ≠ []) (hsep : AllSep gs) :
    ∀ c ∈ multiCorners gs, IsRepeated (multiLeft gs) (multiRight gs) (F.f c) := by
  induction gs with
  | nil => exact (hne rfl).elim
  | cons g rest ih =>
    intro c hc
    simp only [multiCorners, mem_biUnion, mem_insert, mem_singleton] at hc
    obtain ⟨c₀, hc₀, rfl | rfl⟩ := hc
    · cases rest with
      | nil =>
        simp only [multiCorners, mem_singleton] at hc₀
        subst hc₀
        have h0 : (0 : U) ∈ multiCore ([] : List (Glide F)) := zero_mem_multiCore []
        have hrep := step_corner_repeated g h0 h0 hsep.1 (multi_hasProduct []) true
        simpa [multiLeft, multiRight, Glide.oddShift] using hrep
      | cons h rest' =>
        have h0 := zero_mem_multiCore (h :: rest')
        have hc₀_rep := ih (List.cons_ne_nil h rest') hsep.2 c₀ hc₀
        have hrep := step_shift_repeated g h0 hc₀_rep true
        simpa [multiLeft, multiRight, Glide.oddShift] using hrep
    · cases rest with
      | nil =>
        simp only [multiCorners, mem_singleton] at hc₀
        subst hc₀
        have h0 : (0 : U) ∈ multiCore ([] : List (Glide F)) := zero_mem_multiCore []
        have hrep := step_corner_repeated g h0 h0 hsep.1 (multi_hasProduct []) false
        simpa [multiLeft, multiRight, Glide.oddShift] using hrep
      | cons h rest' =>
        have h0 := zero_mem_multiCore (h :: rest')
        have hc₀_rep := ih (List.cons_ne_nil h rest') hsep.2 c₀ hc₀
        have hrep := step_shift_repeated g h0 hc₀_rep false
        simpa [multiLeft, multiRight, Glide.oddShift] using hrep

/-- **Multi-glide non-UP criterion**: if a nonempty coset-separated list of glides encloses its
entire core in return cycles of its repeated corners, then `G` fails `UniqueProds`. -/
theorem not_uniqueProds_of_glides [DecidableEq G] [DecidableEq U] (gs : List (Glide F))
    (hne : gs ≠ []) (hsep : AllSep gs)
    (hcyc : ∀ y ∈ multiCore gs, HasReturnCycle (fun z ↦ z ∈ multiCorners gs) y) :
    ¬ UniqueProds G := by
  obtain ⟨a, ha, b, hb, _⟩ := multi_hasProduct gs 0 (zero_mem_multiCore gs)
  refine not_uniqueProds_of_padded (F := F) (multiCore gs) ⟨a, ha⟩ ⟨b, hb⟩
    (multi_guard gs hsep) fun y hy ↦ ?_
  obtain ⟨L, hLne, hLsum, hLmem⟩ := hcyc y hy
  exact ⟨L, hLne, hLsum, fun d hd ↦ multi_corners_repeated gs hne hsep _ (hLmem d hd)⟩

end IteratedGlides

/-! ### Dimension-generic box return-cycle lemma -/

section BoxReturnCycle

/-- Corner of the `d`-dimensional box `c + ∑ i, ± (u i + u i)` indexed by `σ : Fin d → Bool`. -/
def boxCorner {d : ℕ} (c : Fin d → ℤ) (u : Fin d → Fin d → ℤ) (σ : Fin d → Bool) : Fin d → ℤ :=
  c + ∑ i : Fin d, if σ i then u i + u i else -u i + -u i

/-- **Box return-cycle lemma**: if `K • (y - c) = ∑ i, α i • (u i + u i)` with `0 < K` and
`|α i| ≤ K` for all `i : Fin d`, then `y` admits a return cycle into the `2^d` box corners
`boxCorner c u σ`. -/
theorem hasReturnCycle_of_box {d : ℕ} {c : Fin d → ℤ} {u : Fin d → Fin d → ℤ}
    {y : Fin d → ℤ} {K : ℤ} {α : Fin d → ℤ}
    (hK : 0 < K) (hα : ∀ i, -K ≤ α i ∧ α i ≤ K)
    (hspan : K • (y - c) = ∑ i : Fin d, α i • (u i + u i))
    {R : (Fin d → ℤ) → Prop} (hR : ∀ σ : Fin d → Bool, R (boxCorner c u σ)) :
    HasReturnCycle R y := by
  classical
  let wt (i : Fin d) (b : Bool) : ℕ := if b then (K + α i).toNat else (K - α i).toNat
  have hwt_pos : ∀ i : Fin d, wt i true + wt i false = (2 * K).toNat := fun i ↦ by
    have ⟨hlo, hhi⟩ := hα i
    dsimp [wt]; omega
  have hwt_int : ∀ (i : Fin d) (b : Bool),
      (wt i b : ℤ) = if b then K + α i else K - α i := fun i b ↦ by
    have ⟨hlo, hhi⟩ := hα i
    cases b <;> dsimp [wt] <;> omega
  let W (σ : Fin d → Bool) : ℕ := ∏ i : Fin d, wt i (σ i)
  -- Helper: `∑ σ : Fin d → Bool, ∏ i, f i (σ i) = ∏ i, (f i true + f i false)`.
  have hprod_sum : ∀ {M : Type} [CommSemiring M] (f : Fin d → Bool → M),
      ∑ σ : Fin d → Bool, ∏ i : Fin d, f i (σ i) = ∏ i : Fin d, (f i true + f i false) := by
    intro M _ f
    rw [← Fintype.prod_sum (fun i b ↦ f i b)]
    congr 1
    funext i
    simp
  have hW_sum : ∑ σ : Fin d → Bool, W σ = ((2 * K).toNat) ^ d := by
    calc ∑ σ : Fin d → Bool, W σ
        = ∏ i : Fin d, (wt i true + wt i false) := hprod_sum wt
      _ = ∏ _i : Fin d, (2 * K).toNat := Finset.prod_congr rfl fun i _ ↦ hwt_pos i
      _ = ((2 * K).toNat) ^ d := by simp
  have hW_pos : 0 < ∑ σ : Fin d → Bool, W σ := by
    rw [hW_sum]
    exact Nat.pow_pos (by omega)
  -- Build the zero-sum displacement list by replicating `(y - boxCorner c u σ)` `W σ` times.
  let L : List (Fin d → ℤ) :=
    (Finset.univ : Finset (Fin d → Bool)).toList.flatMap fun σ ↦
      List.replicate (W σ) (y - boxCorner c u σ)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro hnil
    have hlen := congrArg List.length hnil
    simp only [L, List.length_flatMap, List.length_replicate, List.length_nil] at hlen
    have hsum_eq : (List.map W (Finset.univ : Finset (Fin d → Bool)).toList).sum =
        ∑ σ : Fin d → Bool, W σ := by
      simp
    rw [hsum_eq] at hlen
    omega
  · -- Prove `L.sum = 0` coordinatewise!
    have hflat_sum : ∀ (xs : List (Fin d → Bool)),
        (xs.flatMap fun σ ↦ List.replicate (W σ) (y - boxCorner c u σ)).sum =
          (xs.map fun σ ↦ (W σ : ℤ) • (y - boxCorner c u σ)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons σ t ih =>
        simp only [List.flatMap_cons, List.sum_append, List.sum_replicate, natCast_zsmul,
          List.map_cons, List.sum_cons, ih]
    have hsumL : L.sum = ∑ σ : Fin d → Bool, (W σ : ℤ) • (y - boxCorner c u σ) := by
      rw [hflat_sum]
      simp
    rw [hsumL]
    -- Expand `∑ σ, W σ • (y - c - ∑ i, sign(σ i) • 2 u_i) = 0`.
    have hsum_int : (∑ σ : Fin d → Bool, (W σ : ℤ)) = (2 * K) ^ d := by
      have : (∑ σ : Fin d → Bool, (W σ : ℤ)) = ((∑ σ : Fin d → Bool, W σ : ℕ) : ℤ) := by
        push_cast; rfl
      rw [this, hW_sum]
      have h2K : ((2 * K).toNat : ℤ) = 2 * K := by omega
      push_cast; rw [h2K]
    -- For each `j`, `∑ σ, (W σ : ℤ) * (if σ j then 1 else -1) = (2 K)^(d - 1) * (2 α j)`.
    have hcoord_sum : ∀ j : Fin d,
        (∑ σ : Fin d → Bool, (W σ : ℤ) • (if σ j then u j + u j else -u j + -u j)) =
          ((2 * K) ^ (d - 1) * (2 * α j)) • (u j + u j) := by
      intro j
      have hsign : ∀ σ : Fin d → Bool,
          (W σ : ℤ) • (if σ j then u j + u j else -u j + -u j) =
            ((W σ : ℤ) * (if σ j then (1 : ℤ) else -1)) • (u j + u j) := fun σ ↦ by
        cases hσ : σ j
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, mul_neg, mul_one]
          ext r; simp; ring
        · simp
      simp_rw [hsign, ← Finset.sum_smul]
      congr 1
      let g (i : Fin d) (b : Bool) : ℤ :=
        (wt i b : ℤ) * (if i = j then (if b then 1 else -1) else 1)
      have hg_prod : ∀ σ : Fin d → Bool,
          (W σ : ℤ) * (if σ j then (1 : ℤ) else -1) = ∏ i : Fin d, g i (σ i) := fun σ ↦ by
        dsimp [W, g]
        push_cast
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      simp_rw [hg_prod]
      rw [hprod_sum g]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i true + g i false) (Finset.mem_univ j)]
      have hgj : g j true + g j false = 2 * α j := by
        simp only [g, ↓reduceIte, Bool.false_eq_true, hwt_int]; ring
      have hgi : ∀ i ∈ Finset.univ.erase j, g i true + g i false = 2 * K := fun i hi ↦ by
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [g, hij, ↓reduceIte, Bool.false_eq_true, mul_one, hwt_int]; ring
      rw [hgj, Finset.prod_congr rfl hgi, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, mul_comm]
    -- Combine!
    have hsplit : ∀ σ : Fin d → Bool,
        (W σ : ℤ) • (y - boxCorner c u σ) =
          (W σ : ℤ) • (y - c) -
          ∑ j : Fin d, (W σ : ℤ) • (if σ j then u j + u j else -u j + -u j) := fun σ ↦ by
      unfold boxCorner
      rw [sub_add_eq_sub_sub, smul_sub, Finset.smul_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_int]
    rw [Finset.sum_comm]
    simp_rw [hcoord_sum]
    by_cases hd0 : d = 0
    · subst hd0; ext i; exact Fin.elim0 i
    · have hd_eq : (2 * K) ^ d = (2 * K) ^ (d - 1) * (2 * K) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
      rw [hd_eq]
      have h1 : ((2 * K) ^ (d - 1) * (2 * K)) • (y - c) =
          (2 * (2 * K) ^ (d - 1)) • (K • (y - c)) := by
        rw [smul_smul]; congr 1; ring
      have h2 : ∑ j : Fin d, ((2 * K) ^ (d - 1) * (2 * α j)) • (u j + u j) =
          (2 * (2 * K) ^ (d - 1)) • ∑ j : Fin d, α j • (u j + u j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]; congr 1; ring
      rw [h1, h2, hspan, sub_self]
  · intro z hz
    simp only [L, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_replicate] at hz
    obtain ⟨σ, _, rfl⟩ := hz
    simpa only [sub_sub_cancel] using hR σ

end BoxReturnCycle

end UnitGen.MultiGlide
