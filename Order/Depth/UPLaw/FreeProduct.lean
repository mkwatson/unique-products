/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.TreeDeps
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Van der Waerden Normal Form, Torsion-Freeness, and Bass–Serre Tree for Free Products

Proves injectivity of `Monoid.Coprod.inl` and `Monoid.Coprod.inr`, preservation of
`IsMulTorsionFree`, and `CubeUP.WeaklyDiffuse.uniqueProds_coprod` via the Bass–Serre tree action.
-/

@[expose] public section

universe u v

namespace CubeUP.WeaklyDiffuse

open Finset UPMech CubeUP CubeUP.PeakGame CubeUP.SimplicialTree


/-! ### Part 3: Free products `Monoid.Coprod G H` via van der Waerden normal form -/

section FreeProduct

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Alternating reduced words in `G ⊕ H`: every letter is nontrivial and no two consecutive
letters come from the same factor. -/
def IsReducedWord : List (G ⊕ H) → Prop
  | [] => True
  | [Sum.inl g] => g ≠ 1
  | [Sum.inr h] => h ≠ 1
  | Sum.inl g :: Sum.inr h :: rest => g ≠ 1 ∧ IsReducedWord (Sum.inr h :: rest)
  | Sum.inr h :: Sum.inl g :: rest => h ≠ 1 ∧ IsReducedWord (Sum.inl g :: rest)
  | Sum.inl _ :: Sum.inl _ :: _ => False
  | Sum.inr _ :: Sum.inr _ :: _ => False

/-- Alternating reduced words in `G ⊕ H`, bundled with the reducedness predicate. -/
abbrev AltWord (G : Type u) (H : Type v) [Group G] [Group H] :=
  {w : List (G ⊕ H) // IsReducedWord w}

open scoped Classical in
/-- Left multiplication of a reduced alternating word list by `g : G` with cancellation. -/
noncomputable def mulLeftGList (g : G) : List (G ⊕ H) → List (G ⊕ H)
  | [] => if g = 1 then [] else [Sum.inl g]
  | Sum.inl g' :: rest => if g * g' = 1 then rest else Sum.inl (g * g') :: rest
  | Sum.inr h :: rest => if g = 1 then Sum.inr h :: rest else Sum.inl g :: Sum.inr h :: rest

open scoped Classical in
/-- Left multiplication of a reduced alternating word list by `h : H` with cancellation. -/
noncomputable def mulLeftHList (h : H) : List (G ⊕ H) → List (G ⊕ H)
  | [] => if h = 1 then [] else [Sum.inr h]
  | Sum.inr h' :: rest => if h * h' = 1 then rest else Sum.inr (h * h') :: rest
  | Sum.inl g :: rest => if h = 1 then Sum.inl g :: rest else Sum.inr h :: Sum.inl g :: rest

lemma isReducedWord_mulLeftGList (g : G) {l : List (G ⊕ H)} (hr : IsReducedWord l) :
    IsReducedWord (mulLeftGList g l) := by
  classical
  cases l with
  | nil =>
    by_cases hg : g = 1
    · simp [mulLeftGList, hg, IsReducedWord]
    · simp [mulLeftGList, hg, IsReducedWord]
  | cons x rest =>
    cases x with
    | inl g' =>
      by_cases hgg : g * g' = 1
      · simp only [mulLeftGList, hgg, ↓reduceIte]
        cases rest with
        | nil => trivial
        | cons y ys => cases y with | inl _ => exact False.elim hr | inr _ => exact hr.2
      · simp only [mulLeftGList, hgg, ↓reduceIte]
        cases rest with
        | nil => exact hgg
        | cons y ys => cases y with | inl _ => exact False.elim hr | inr _ => exact ⟨hgg, hr.2⟩
    | inr h' =>
      by_cases hg : g = 1
      · simp only [mulLeftGList, hg, ↓reduceIte]; exact hr
      · simp only [mulLeftGList, hg, ↓reduceIte]; exact ⟨hg, hr⟩

lemma isReducedWord_mulLeftHList (h : H) {l : List (G ⊕ H)} (hr : IsReducedWord l) :
    IsReducedWord (mulLeftHList h l) := by
  classical
  cases l with
  | nil =>
    by_cases hh : h = 1
    · simp [mulLeftHList, hh, IsReducedWord]
    · simp [mulLeftHList, hh, IsReducedWord]
  | cons x rest =>
    cases x with
    | inr h' =>
      by_cases hhh : h * h' = 1
      · simp only [mulLeftHList, hhh, ↓reduceIte]
        cases rest with
        | nil => trivial
        | cons y ys => cases y with | inr _ => exact False.elim hr | inl _ => exact hr.2
      · simp only [mulLeftHList, hhh, ↓reduceIte]
        cases rest with
        | nil => exact hhh
        | cons y ys => cases y with | inr _ => exact False.elim hr | inl _ => exact ⟨hhh, hr.2⟩
    | inl g' =>
      by_cases hh : h = 1
      · simp only [mulLeftHList, hh, ↓reduceIte]; exact hr
      · simp only [mulLeftHList, hh, ↓reduceIte]; exact ⟨hh, hr⟩

/-- Left multiplication action of `g : G` on alternating reduced words `AltWord G H`. -/
noncomputable def mulLeftG (g : G) (w : AltWord G H) : AltWord G H :=
  ⟨mulLeftGList g w.1, isReducedWord_mulLeftGList g w.2⟩

/-- Left multiplication action of `h : H` on alternating reduced words `AltWord G H`. -/
noncomputable def mulLeftH (h : H) (w : AltWord G H) : AltWord G H :=
  ⟨mulLeftHList h w.1, isReducedWord_mulLeftHList h w.2⟩

lemma mulLeftG_one (w : AltWord G H) : mulLeftG (1 : G) w = w := by
  classical
  apply Subtype.ext
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [mulLeftG, mulLeftGList]
  | cons x rest =>
    cases x with
    | inl g' =>
      have hg' : g' ≠ 1 := by
        cases rest with
        | nil => exact hl
        | cons y _ => cases y with | inl _ => exact False.elim hl | inr _ => exact hl.1
      simp [mulLeftG, mulLeftGList, hg']
    | inr h' => simp [mulLeftG, mulLeftGList]

lemma mulLeftH_one (w : AltWord G H) : mulLeftH (1 : H) w = w := by
  classical
  apply Subtype.ext
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [mulLeftH, mulLeftHList]
  | cons x rest =>
    cases x with
    | inr h' =>
      have hh' : h' ≠ 1 := by
        cases rest with
        | nil => exact hl
        | cons y _ => cases y with | inr _ => exact False.elim hl | inl _ => exact hl.1
      simp [mulLeftH, mulLeftHList, hh']
    | inl g' => simp [mulLeftH, mulLeftHList]

lemma mulLeftG_mul (g₁ g₂ : G) (w : AltWord G H) :
    mulLeftG (g₁ * g₂) w = mulLeftG g₁ (mulLeftG g₂ w) := by
  classical
  apply Subtype.ext
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    by_cases h2 : g₂ = 1
    · subst h2; simp [mulLeftG, mulLeftGList]
    · by_cases h12 : g₁ * g₂ = 1
      · simp [mulLeftG, mulLeftGList, h2, h12]
      · simp [mulLeftG, mulLeftGList, h2, h12]
  | cons x rest =>
    cases x with
    | inl g' =>
      have hrest : ∀ y ys, rest = y :: ys → ∃ h', y = Sum.inr h' := by
        intro y ys heq; subst heq; cases y with
        | inl _ => exact False.elim hl
        | inr h' => exact ⟨h', rfl⟩
      by_cases h2 : g₂ * g' = 1
      · have h12 : g₁ * g₂ * g' = g₁ := by rw [mul_assoc, h2, mul_one]
        cases rest with
        | nil => simp [mulLeftG, mulLeftGList, h2, h12]
        | cons y ys =>
          obtain ⟨h', rfl⟩ := hrest y ys rfl
          simp [mulLeftG, mulLeftGList, h2, h12]
      · by_cases h12 : g₁ * g₂ * g' = 1
        · have h12' : g₁ * (g₂ * g') = 1 := by rwa [← mul_assoc]
          simp [mulLeftG, mulLeftGList, h2, h12, h12']
        · have h12' : g₁ * (g₂ * g') ≠ 1 := by rwa [← mul_assoc]
          simp [mulLeftG, mulLeftGList, h2, h12', mul_assoc]
    | inr h' =>
      by_cases h2 : g₂ = 1
      · subst h2; simp [mulLeftG, mulLeftGList]
      · by_cases h12 : g₁ * g₂ = 1
        · simp [mulLeftG, mulLeftGList, h2, h12]
        · simp [mulLeftG, mulLeftGList, h2, h12]

lemma mulLeftH_mul (h₁ h₂ : H) (w : AltWord G H) :
    mulLeftH (h₁ * h₂) w = mulLeftH h₁ (mulLeftH h₂ w) := by
  classical
  apply Subtype.ext
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    by_cases h2 : h₂ = 1
    · subst h2; simp [mulLeftH, mulLeftHList]
    · by_cases h12 : h₁ * h₂ = 1
      · simp [mulLeftH, mulLeftHList, h2, h12]
      · simp [mulLeftH, mulLeftHList, h2, h12]
  | cons x rest =>
    cases x with
    | inr h' =>
      have hrest : ∀ y ys, rest = y :: ys → ∃ g', y = Sum.inl g' := by
        intro y ys heq; subst heq; cases y with
        | inr _ => exact False.elim hl
        | inl g' => exact ⟨g', rfl⟩
      by_cases h2 : h₂ * h' = 1
      · have h12 : h₁ * h₂ * h' = h₁ := by rw [mul_assoc, h2, mul_one]
        cases rest with
        | nil => simp [mulLeftH, mulLeftHList, h2, h12]
        | cons y ys =>
          obtain ⟨g', rfl⟩ := hrest y ys rfl
          simp [mulLeftH, mulLeftHList, h2, h12]
      · by_cases h12 : h₁ * h₂ * h' = 1
        · have h12' : h₁ * (h₂ * h') = 1 := by rwa [← mul_assoc]
          simp [mulLeftH, mulLeftHList, h2, h12, h12']
        · have h12' : h₁ * (h₂ * h') ≠ 1 := by rwa [← mul_assoc]
          simp [mulLeftH, mulLeftHList, h2, h12', mul_assoc]
    | inl g' =>
      by_cases h2 : h₂ = 1
      · subst h2; simp [mulLeftH, mulLeftHList]
      · by_cases h12 : h₁ * h₂ = 1
        · simp [mulLeftH, mulLeftHList, h2, h12]
        · simp [mulLeftH, mulLeftHList, h2, h12]

/-- Permutation representation of `G` on `AltWord G H` by left multiplication. -/
noncomputable def permG : G →* Equiv.Perm (AltWord G H) where
  toFun g :=
    { toFun := mulLeftG g
      invFun := mulLeftG g⁻¹
      left_inv := fun w ↦ by rw [← mulLeftG_mul, inv_mul_cancel, mulLeftG_one]
      right_inv := fun w ↦ by rw [← mulLeftG_mul, mul_inv_cancel, mulLeftG_one] }
  map_one' := Equiv.Perm.ext fun w ↦ mulLeftG_one w
  map_mul' g₁ g₂ := Equiv.Perm.ext fun w ↦ mulLeftG_mul g₁ g₂ w

/-- Permutation representation of `H` on `AltWord G H` by left multiplication. -/
noncomputable def permH : H →* Equiv.Perm (AltWord G H) where
  toFun h :=
    { toFun := mulLeftH h
      invFun := mulLeftH h⁻¹
      left_inv := fun w ↦ by rw [← mulLeftH_mul, inv_mul_cancel, mulLeftH_one]
      right_inv := fun w ↦ by rw [← mulLeftH_mul, mul_inv_cancel, mulLeftH_one] }
  map_one' := Equiv.Perm.ext fun w ↦ mulLeftH_one w
  map_mul' h₁ h₂ := Equiv.Perm.ext fun w ↦ mulLeftH_mul h₁ h₂ w

lemma permG_apply (g : G) (w : AltWord G H) : permG g w = mulLeftG g w := rfl

lemma permH_apply (h : H) (w : AltWord G H) : permH h w = mulLeftH h w := rfl

/-- Van der Waerden left action of `Monoid.Coprod G H` on reduced alternating words. -/
noncomputable def coprodAct : Monoid.Coprod G H →* Equiv.Perm (AltWord G H) :=
  Monoid.Coprod.lift permG permH

lemma coprodAct_inl (g : G) : coprodAct (H := H) (Monoid.Coprod.inl g) = permG g := by
  simp [coprodAct]

lemma coprodAct_inr (h : H) : coprodAct (G := G) (Monoid.Coprod.inr h) = permH h := by
  simp [coprodAct]

/-- Evaluate a word in `List (G ⊕ H)` inside `Monoid.Coprod G H`. -/
def evalWord : List (G ⊕ H) → Monoid.Coprod G H
  | [] => 1
  | Sum.inl g :: rest => Monoid.Coprod.inl g * evalWord rest
  | Sum.inr h :: rest => Monoid.Coprod.inr h * evalWord rest

lemma evalWord_mulLeftG (g : G) (w : AltWord G H) :
    evalWord (mulLeftG g w).1 = Monoid.Coprod.inl g * evalWord w.1 := by
  classical
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    by_cases hg : g = 1
    · subst hg; simp [mulLeftG, mulLeftGList, evalWord]
    · simp [mulLeftG, mulLeftGList, evalWord, hg]
  | cons x rest =>
    cases x with
    | inl g' =>
      by_cases hgg : g * g' = 1
      · simp only [mulLeftG, mulLeftGList, hgg, ↓reduceIte, evalWord, ← mul_assoc, ← map_mul,
          map_one, one_mul]
      · simp only [mulLeftG, mulLeftGList, hgg, ↓reduceIte, evalWord, map_mul, mul_assoc]
    | inr h' =>
      by_cases hg : g = 1
      · subst hg; simp [mulLeftG, mulLeftGList, evalWord]
      · simp [mulLeftG, mulLeftGList, evalWord, hg]

lemma evalWord_mulLeftH (h : H) (w : AltWord G H) :
    evalWord (mulLeftH h w).1 = Monoid.Coprod.inr h * evalWord w.1 := by
  classical
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    by_cases hh : h = 1
    · subst hh; simp [mulLeftH, mulLeftHList, evalWord]
    · simp [mulLeftH, mulLeftHList, evalWord, hh]
  | cons x rest =>
    cases x with
    | inr h' =>
      by_cases hhh : h * h' = 1
      · simp only [mulLeftH, mulLeftHList, hhh, ↓reduceIte, evalWord, ← mul_assoc, ← map_mul,
          map_one, one_mul]
      · simp only [mulLeftH, mulLeftHList, hhh, ↓reduceIte, evalWord, map_mul, mul_assoc]
    | inl g' =>
      by_cases hh : h = 1
      · subst hh; simp [mulLeftH, mulLeftHList, evalWord]
      · simp [mulLeftH, mulLeftHList, evalWord, hh]

lemma evalWord_coprodAct (x : Monoid.Coprod G H) (w : AltWord G H) :
    evalWord (coprodAct x w).1 = x * evalWord w.1 := by
  revert w
  refine Monoid.Coprod.induction_on (motive := fun x ↦ ∀ w : AltWord G H,
    evalWord (coprodAct x w).1 = x * evalWord w.1) x ?_ ?_ ?_
  · intro g w
    rw [coprodAct_inl]
    exact evalWord_mulLeftG g w
  · intro h w
    rw [coprodAct_inr]
    exact evalWord_mulLeftH h w
  · intro x y ihx ihy w
    rw [map_mul, Equiv.Perm.mul_apply, ihx, ihy, mul_assoc]

/-- Canonical normal form `toAltWord : Monoid.Coprod G H → AltWord G H`. -/
noncomputable def toAltWord (x : Monoid.Coprod G H) : AltWord G H :=
  coprodAct x ⟨[], trivial⟩

lemma evalWord_toAltWord (x : Monoid.Coprod G H) : evalWord (toAltWord x).1 = x := by
  simpa [toAltWord, evalWord] using evalWord_coprodAct x ⟨[], trivial⟩

lemma toAltWord_evalWord (w : AltWord G H) : toAltWord (evalWord w.1) = w := by
  classical
  rcases w with ⟨l, hl⟩
  induction l with
  | nil => simp [toAltWord, evalWord]
  | cons x rest ih =>
    have hrest : IsReducedWord rest := by
      cases x <;> cases rest with
      | nil => trivial
      | cons y ys =>
        cases y <;> first | exact False.elim hl | exact hl.2
    have h1 := ih hrest
    dsimp only [toAltWord] at h1 ⊢
    cases x with
    | inl g =>
      simp only [evalWord, map_mul, Equiv.Perm.mul_apply, h1]
      rw [coprodAct_inl]
      cases rest with
      | nil =>
        have hg : g ≠ 1 := hl
        rw [permG_apply]; apply Subtype.ext; simp [mulLeftG, mulLeftGList, hg]
      | cons y ys =>
        cases y with
        | inl _ => exact False.elim hl
        | inr h' =>
          have hg : g ≠ 1 := hl.1
          rw [permG_apply]; apply Subtype.ext; simp [mulLeftG, mulLeftGList, hg]
    | inr h =>
      simp only [evalWord, map_mul, Equiv.Perm.mul_apply, h1]
      rw [coprodAct_inr]
      cases rest with
      | nil =>
        have hh : h ≠ 1 := hl
        rw [permH_apply]; apply Subtype.ext; simp [mulLeftH, mulLeftHList, hh]
      | cons y ys =>
        cases y with
        | inr _ => exact False.elim hl
        | inl g' =>
          have hh : h ≠ 1 := hl.1
          rw [permH_apply]; apply Subtype.ext; simp [mulLeftH, mulLeftHList, hh]

lemma toAltWord_inl_eq (g : G) (hg : g ≠ 1) :
    (toAltWord (H := H) (Monoid.Coprod.inl g)).1 = [Sum.inl g] := by
  have h : Monoid.Coprod.inl (N := H) g = evalWord [Sum.inl g] := by simp [evalWord]
  rw [h, toAltWord_evalWord ⟨[Sum.inl g], hg⟩]

lemma toAltWord_inr_eq (h : H) (hh : h ≠ 1) :
    (toAltWord (G := G) (Monoid.Coprod.inr h)).1 = [Sum.inr h] := by
  have heq : Monoid.Coprod.inr (M := G) h = evalWord [Sum.inr h] := by simp [evalWord]
  rw [heq, toAltWord_evalWord ⟨[Sum.inr h], hh⟩]

lemma inl_injective : Function.Injective (Monoid.Coprod.inl : G →* Monoid.Coprod G H) := by
  intro g₁ g₂ h
  have h0 := congrArg (fun x ↦ (toAltWord x).1) h
  have h_one : (toAltWord (G := G) (H := H) 1).1 = [] := by
    have := toAltWord_evalWord (G := G) (H := H) ⟨[], trivial⟩
    simpa [evalWord] using congrArg Subtype.val this
  by_cases h1 : g₁ = 1 <;> by_cases h2 : g₂ = 1
  · rw [h1, h2]
  · rw [h1, map_one, h_one, toAltWord_inl_eq g₂ h2] at h0; cases h0
  · rw [h2, map_one, h_one, toAltWord_inl_eq g₁ h1] at h0; cases h0
  · rw [toAltWord_inl_eq g₁ h1, toAltWord_inl_eq g₂ h2] at h0; simpa using h0

lemma inr_injective : Function.Injective (Monoid.Coprod.inr : H →* Monoid.Coprod G H) := by
  intro h₁ h₂ h
  have h0 := congrArg (fun x ↦ (toAltWord x).1) h
  have h_one : (toAltWord (G := G) (H := H) 1).1 = [] := by
    have := toAltWord_evalWord (G := G) (H := H) ⟨[], trivial⟩
    simpa [evalWord] using congrArg Subtype.val this
  by_cases h1 : h₁ = 1 <;> by_cases h2 : h₂ = 1
  · rw [h1, h2]
  · rw [h1, map_one, h_one, toAltWord_inr_eq h₂ h2] at h0; cases h0
  · rw [h2, map_one, h_one, toAltWord_inr_eq h₁ h1] at h0; cases h0
  · rw [toAltWord_inr_eq h₁ h1, toAltWord_inr_eq h₂ h2] at h0; simpa using h0

/-- Torsion-freeness of `Monoid.Coprod G H` from torsion-freeness of `G` and `H`. -/
theorem isMulTorsionFree_coprod (hG : IsMulTorsionFree G) (hH : IsMulTorsionFree H) :
    IsMulTorsionFree (Monoid.Coprod G H) := by
  classical
  -- Prove by strong induction on `(toAltWord x).1.length` that `x ≠ 1 → ∀ n ≥ 1, x ^ n ≠ 1`.
  have hno_tors : ∀ (m : ℕ) (x : Monoid.Coprod G H), (toAltWord x).1.length = m →
      x ≠ 1 → ∀ n : ℕ, 1 ≤ n → x ^ n ≠ 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hm hx n hn hxn
      rcases hw : toAltWord x with ⟨l, hl⟩
      cases l with
      | nil =>
        have hx1 : x = 1 := by rw [← evalWord_toAltWord x, hw]; rfl
        exact hx hx1
      | cons a rest =>
        cases rest with
        | nil =>
          cases a with
          | inl g =>
            have hx_eq : x = Monoid.Coprod.inl g := by
              rw [← evalWord_toAltWord x, hw]; simp [evalWord]
            rw [hx_eq, ← map_pow] at hxn
            have hgn : g ^ n = 1 ^ n := by
              rw [one_pow]; exact inl_injective (hxn.trans (map_one _).symm)
            have hg1 : g = 1 :=
              hG.eq_of_pow_eq_pow_of_commute (by omega) (Commute.one_right g) hgn
            exact hl hg1
          | inr h =>
            have hx_eq : x = Monoid.Coprod.inr h := by
              rw [← evalWord_toAltWord x, hw]; simp [evalWord]
            rw [hx_eq, ← map_pow] at hxn
            have hhn : h ^ n = 1 ^ n := by
              rw [one_pow]; exact inr_injective (hxn.trans (map_one _).symm)
            have hh1 : h = 1 :=
              hH.eq_of_pow_eq_pow_of_commute (by omega) (Commute.one_right h) hhn
            exact hl hh1
        | cons b rest' =>
          -- Length ≥ 2: check if first and last letter are from the same factor.
          have hne_nil : b :: rest' ≠ [] := List.cons_ne_nil _ _
          let lastL : G ⊕ H := (a :: b :: rest').getLast (List.cons_ne_nil _ _)
          let initL : List (G ⊕ H) := (a :: b :: rest').dropLast
          have hdecomp : a :: b :: rest' = initL ++ [lastL] :=
            (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
          -- Case 1: opposite-side endpoints give reduced powers of length `n * l.length`.
          have hred_append : ∀ l₁ l₂ : List (G ⊕ H), IsReducedWord l₁ → IsReducedWord l₂ →
              (h1 : l₁ ≠ []) → (h2 : l₂ ≠ []) →
              (∀ g₁ g₂, l₁.getLast h1 = Sum.inl g₁ → l₂.head h2 = Sum.inl g₂ → False) →
              (∀ h₁ h₂, l₁.getLast h1 = Sum.inr h₁ → l₂.head h2 = Sum.inr h₂ → False) →
              IsReducedWord (l₁ ++ l₂) := by
            intro l₁
            induction l₁ with
            | nil => intro _ _ _ h1; exact (h1 rfl).elim
            | cons c cs ih1 =>
              intro l₂ hr₁ hr₂ _ h2 hnoG hnoH
              cases cs with
              | nil =>
                cases l₂ with
                | nil => exact (h2 rfl).elim
                | cons d ds =>
                  cases c with
                  | inl g =>
                    cases d with
                    | inl g' => exact (hnoG g g' rfl rfl).elim
                    | inr h' => exact ⟨hr₁, hr₂⟩
                  | inr h =>
                    cases d with
                    | inr h' => exact (hnoH h h' rfl rfl).elim
                    | inl g' => exact ⟨hr₁, hr₂⟩
              | cons c' cs' =>
                have hcs_ne : c' :: cs' ≠ [] := List.cons_ne_nil _ _
                have hcs_red : IsReducedWord (c' :: cs') := by
                  cases c <;> cases c' <;> first | exact False.elim hr₁ | exact hr₁.2
                have hrec := ih1 l₂ hcs_red hr₂ hcs_ne h2
                  (fun g₁ g₂ h1' h2' ↦ hnoG g₁ g₂ (by simpa using h1') h2')
                  (fun h₁ h₂ h1' h2' ↦ hnoH h₁ h₂ (by simpa using h1') h2')
                cases c <;> cases c' <;> first | exact False.elim hr₁ | exact ⟨hr₁.1, hrec⟩
          have heval_append : ∀ l₁ l₂ : List (G ⊕ H),
              evalWord (l₁ ++ l₂) = evalWord l₁ * evalWord l₂ := by
            intro l₁ l₂
            induction l₁ with
            | nil => simp [evalWord]
            | cons c cs ih1 => cases c <;> simp [evalWord, ih1, mul_assoc]
          have hcyc_pow : (∀ g₁ g₂, lastL = Sum.inl g₁ → a = Sum.inl g₂ → False) →
              (∀ h₁ h₂, lastL = Sum.inr h₁ → a = Sum.inr h₂ → False) → False := by
            intro hnoG hnoH
            have hpow_red : ∀ k : ℕ, 1 ≤ k →
                ∃ (lk : List (G ⊕ H)) (hlk : lk ≠ []), IsReducedWord lk ∧
                  lk.head hlk = a ∧ lk.getLast hlk = lastL ∧
                  evalWord lk = x ^ k := by
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hk0 : k = 0
                · subst hk0
                  refine ⟨a :: b :: rest', List.cons_ne_nil _ _, hl, rfl, rfl, ?_⟩
                  rw [pow_one, ← evalWord_toAltWord x, hw]
                · obtain ⟨lk, hlk_ne, hlk_red, hlk_hd, hlk_last, hlk_ev⟩ := ihk (by omega)
                  have hred := hred_append lk (a :: b :: rest') hlk_red hl hlk_ne
                    (List.cons_ne_nil _ _)
                    (fun g₁ g₂ h1' h2' ↦ hnoG g₁ g₂ (hlk_last.symm.trans h1') h2')
                    (fun h₁ h₂ h1' h2' ↦ hnoH h₁ h₂ (hlk_last.symm.trans h1') h2')
                  have hne_app : lk ++ (a :: b :: rest') ≠ [] := by simp
                  refine ⟨lk ++ (a :: b :: rest'), hne_app, hred, ?_, ?_, ?_⟩
                  · rw [List.head_append_of_ne_nil hlk_ne]; exact hlk_hd
                  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  · rw [heval_append, hlk_ev, pow_succ, ← evalWord_toAltWord x, hw]
            obtain ⟨ln, hln_ne, hln_red, _, _, hln_ev⟩ := hpow_red n hn
            have h1 := toAltWord_evalWord ⟨ln, hln_red⟩
            rw [hln_ev, hxn] at h1
            have hnil : ln = [] := (congrArg Subtype.val h1).symm
            exact hln_ne hnil
          -- Case 2: first and last from the SAME side → conjugate by `a⁻¹` to strictly shorten!
          cases ha : a with
          | inl g₁ =>
            cases hl_last : lastL with
            | inr h₂ =>
              exact hcyc_pow (fun _ _ h _ ↦ by rw [hl_last] at h; cases h)
                (fun _ _ _ h ↦ by rw [ha] at h; cases h)
            | inl g₂ =>
              let s : Monoid.Coprod G H := Monoid.Coprod.inl g₁
              let x' := s⁻¹ * x * s
              have hx'_ne : x' ≠ 1 := fun h1 ↦ hx (by
                have := congrArg (fun z ↦ s * z * s⁻¹) h1
                simpa [x', mul_assoc] using this)
              have hx'_pow : x' ^ n = 1 := by
                change (s⁻¹ * x * s) ^ n = 1
                rw [show s⁻¹ * x * s = s⁻¹ * x * (s⁻¹)⁻¹ by simp, conj_pow, hxn, mul_one,
                  inv_inv, inv_mul_cancel]
              -- Show `(toAltWord x').1.length < m`!
              have hrest_red : IsReducedWord (b :: rest') := by
                cases b with
                | inl _ => rw [ha] at hl; exact False.elim hl
                | inr _ => rw [ha] at hl; exact hl.2
              have hmid_ne : b :: rest' ≠ [] := List.cons_ne_nil _ _
              have hmid_last : (b :: rest').getLast hmid_ne = Sum.inl g₂ := by
                simpa [lastL] using hl_last
              let mid := (b :: rest').dropLast
              have hmid_split : b :: rest' = mid ++ [Sum.inl g₂] := by
                have := List.dropLast_append_getLast hmid_ne
                rw [hmid_last] at this
                exact this.symm
              have hx_eq : x = s * evalWord mid * Monoid.Coprod.inl g₂ := by
                have hw1 : (toAltWord x).1 = a :: b :: rest' := congrArg Subtype.val hw
                rw [← evalWord_toAltWord x, hw1, ha]
                change Monoid.Coprod.inl g₁ * evalWord (b :: rest') = _
                rw [hmid_split, heval_append, mul_assoc]; simp [evalWord, s]
              have hx'_eq : x' = evalWord mid * Monoid.Coprod.inl (g₂ * g₁) := by
                dsimp only [x']; rw [hx_eq, map_mul]; simp [s, mul_assoc]
              have hmid_red : IsReducedWord mid := by
                have hpref : ∀ (u v : List (G ⊕ H)), IsReducedWord (u ++ v) → IsReducedWord u := by
                  intro u
                  induction u with
                  | nil => intro _ _; trivial
                  | cons c cs ihu =>
                    intro v hrv
                    cases cs with
                    | nil =>
                      cases v with
                      | nil => simpa using hrv
                      | cons d ds =>
                        cases c <;> cases d <;> first | exact False.elim hrv | exact hrv.1
                    | cons c' cs' =>
                      cases c <;> cases c' <;>
                        first | exact False.elim hrv | exact ⟨hrv.1, ihu v hrv.2⟩
                exact hpref mid [Sum.inl g₂] (hmid_split ▸ hrest_red)
              have hm2 : 2 ≤ m := by
                have h1 : (a :: b :: rest').length = m :=
                  (congrArg (fun w : AltWord G H ↦ w.1.length) hw).symm.trans hm
                simp at h1; omega
              have hlen_mid : mid.length = m - 2 := by
                have h1 : (a :: b :: rest').length = m :=
                  (congrArg (fun w : AltWord G H ↦ w.1.length) hw).symm.trans hm
                have h2 : (b :: rest').length = mid.length + 1 := by
                  rw [hmid_split, List.length_append]; simp
                simp at h1 h2; omega
              by_cases hgg : g₂ * g₁ = 1
              · rw [hgg, map_one, mul_one] at hx'_eq
                have hlen' : (toAltWord x').1.length = mid.length := by
                  rw [hx'_eq, toAltWord_evalWord ⟨mid, hmid_red⟩]
                exact ih mid.length (by omega) x' hlen' hx'_ne n hn hx'_pow
              · have hmid_ne_nil : mid ≠ [] := by
                  intro h0; rw [h0] at hmid_split
                  cases b with
                  | inl _ => rw [ha] at hl; exact False.elim hl
                  | inr _ => simp at hmid_split
                have hmid_last_r : ∃ h', mid.getLast hmid_ne_nil = Sum.inr h' := by
                  have hlast_adj : ∀ (u : List (G ⊕ H)) (hu : u ≠ []),
                      IsReducedWord (u ++ [Sum.inl g₂]) → ∃ h', u.getLast hu = Sum.inr h' := by
                    intro u
                    induction u with
                    | nil => intro hu; exact (hu rfl).elim
                    | cons c cs ihu =>
                      intro _ hru
                      cases cs with
                      | nil =>
                        cases c with
                        | inl _ => exact False.elim hru
                        | inr h' => exact ⟨h', rfl⟩
                      | cons c' cs' =>
                        have hsub : IsReducedWord ((c' :: cs') ++ [Sum.inl g₂]) := by
                          cases c <;> cases c' <;> first | exact False.elim hru | exact hru.2
                        simpa using ihu (List.cons_ne_nil _ _) hsub
                  exact hlast_adj mid hmid_ne_nil (hmid_split ▸ hrest_red)
                obtain ⟨h', hh'⟩ := hmid_last_r
                have hred_x' : IsReducedWord (mid ++ [Sum.inl (g₂ * g₁)]) :=
                  hred_append mid [Sum.inl (g₂ * g₁)] hmid_red hgg hmid_ne_nil
                    (List.cons_ne_nil _ _) (fun _ _ h1' _ ↦ by rw [hh'] at h1'; cases h1')
                    (fun _ _ _ h2' ↦ by cases h2')
                have hx'_ev : x' = evalWord (mid ++ [Sum.inl (g₂ * g₁)]) := by
                  rw [heval_append, hx'_eq]; simp [evalWord]
                have hlen' : (toAltWord x').1.length = mid.length + 1 := by
                  rw [hx'_ev, toAltWord_evalWord ⟨_, hred_x'⟩, List.length_append]; simp
                exact ih (mid.length + 1) (by omega) x' hlen' hx'_ne n hn hx'_pow
          | inr h₁ =>
            cases hl_last : lastL with
            | inl g₂ =>
              exact hcyc_pow (fun _ _ _ h ↦ by rw [ha] at h; cases h)
                (fun _ _ h _ ↦ by rw [hl_last] at h; cases h)
            | inr h₂ =>
              let s : Monoid.Coprod G H := Monoid.Coprod.inr h₁
              let x' := s⁻¹ * x * s
              have hx'_ne : x' ≠ 1 := fun h1 ↦ hx (by
                have := congrArg (fun z ↦ s * z * s⁻¹) h1
                simpa [x', mul_assoc] using this)
              have hx'_pow : x' ^ n = 1 := by
                change (s⁻¹ * x * s) ^ n = 1
                rw [show s⁻¹ * x * s = s⁻¹ * x * (s⁻¹)⁻¹ by simp, conj_pow, hxn, mul_one,
                  inv_inv, inv_mul_cancel]
              have hrest_red : IsReducedWord (b :: rest') := by
                cases b with
                | inr _ => rw [ha] at hl; exact False.elim hl
                | inl _ => rw [ha] at hl; exact hl.2
              have hmid_ne : b :: rest' ≠ [] := List.cons_ne_nil _ _
              have hmid_last : (b :: rest').getLast hmid_ne = Sum.inr h₂ := by
                simpa [lastL] using hl_last
              let mid := (b :: rest').dropLast
              have hmid_split : b :: rest' = mid ++ [Sum.inr h₂] := by
                have := List.dropLast_append_getLast hmid_ne
                rw [hmid_last] at this
                exact this.symm
              have hx_eq : x = s * evalWord mid * Monoid.Coprod.inr h₂ := by
                have hw1 : (toAltWord x).1 = a :: b :: rest' := congrArg Subtype.val hw
                rw [← evalWord_toAltWord x, hw1, ha]
                change Monoid.Coprod.inr h₁ * evalWord (b :: rest') = _
                rw [hmid_split, heval_append, mul_assoc]; simp [evalWord, s]
              have hx'_eq : x' = evalWord mid * Monoid.Coprod.inr (h₂ * h₁) := by
                dsimp only [x']; rw [hx_eq, map_mul]; simp [s, mul_assoc]
              have hmid_red : IsReducedWord mid := by
                have hpref : ∀ (u v : List (G ⊕ H)), IsReducedWord (u ++ v) → IsReducedWord u := by
                  intro u
                  induction u with
                  | nil => intro _ _; trivial
                  | cons c cs ihu =>
                    intro v hrv
                    cases cs with
                    | nil =>
                      cases v with
                      | nil => simpa using hrv
                      | cons d ds =>
                        cases c <;> cases d <;> first | exact False.elim hrv | exact hrv.1
                    | cons c' cs' =>
                      cases c <;> cases c' <;>
                        first | exact False.elim hrv | exact ⟨hrv.1, ihu v hrv.2⟩
                exact hpref mid [Sum.inr h₂] (hmid_split ▸ hrest_red)
              have hm2 : 2 ≤ m := by
                have h1 : (a :: b :: rest').length = m :=
                  (congrArg (fun w : AltWord G H ↦ w.1.length) hw).symm.trans hm
                simp at h1; omega
              have hlen_mid : mid.length = m - 2 := by
                have h1 : (a :: b :: rest').length = m :=
                  (congrArg (fun w : AltWord G H ↦ w.1.length) hw).symm.trans hm
                have h2 : (b :: rest').length = mid.length + 1 := by
                  rw [hmid_split, List.length_append]; simp
                simp at h1 h2; omega
              by_cases hhh : h₂ * h₁ = 1
              · rw [hhh, map_one, mul_one] at hx'_eq
                have hlen' : (toAltWord x').1.length = mid.length := by
                  rw [hx'_eq, toAltWord_evalWord ⟨mid, hmid_red⟩]
                exact ih mid.length (by omega) x' hlen' hx'_ne n hn hx'_pow
              · have hmid_ne_nil : mid ≠ [] := by
                  intro h0; rw [h0] at hmid_split
                  cases b with
                  | inr _ => rw [ha] at hl; exact False.elim hl
                  | inl _ => simp at hmid_split
                have hmid_last_l : ∃ g', mid.getLast hmid_ne_nil = Sum.inl g' := by
                  have hlast_adj : ∀ (u : List (G ⊕ H)) (hu : u ≠ []),
                      IsReducedWord (u ++ [Sum.inr h₂]) → ∃ g', u.getLast hu = Sum.inl g' := by
                    intro u
                    induction u with
                    | nil => intro hu; exact (hu rfl).elim
                    | cons c cs ihu =>
                      intro _ hru
                      cases cs with
                      | nil =>
                        cases c with
                        | inr _ => exact False.elim hru
                        | inl g' => exact ⟨g', rfl⟩
                      | cons c' cs' =>
                        have hsub : IsReducedWord ((c' :: cs') ++ [Sum.inr h₂]) := by
                          cases c <;> cases c' <;> first | exact False.elim hru | exact hru.2
                        simpa using ihu (List.cons_ne_nil _ _) hsub
                  exact hlast_adj mid hmid_ne_nil (hmid_split ▸ hrest_red)
                obtain ⟨g', hg'⟩ := hmid_last_l
                have hred_x' : IsReducedWord (mid ++ [Sum.inr (h₂ * h₁)]) :=
                  hred_append mid [Sum.inr (h₂ * h₁)] hmid_red hhh hmid_ne_nil
                    (List.cons_ne_nil _ _) (fun _ _ _ h2' ↦ by cases h2')
                    (fun _ _ h1' _ ↦ by rw [hg'] at h1'; cases h1')
                have hx'_ev : x' = evalWord (mid ++ [Sum.inr (h₂ * h₁)]) := by
                  rw [heval_append, hx'_eq]; simp [evalWord]
                have hlen' : (toAltWord x').1.length = mid.length + 1 := by
                  rw [hx'_ev, toAltWord_evalWord ⟨_, hred_x'⟩, List.length_append]; simp
                exact ih (mid.length + 1) (by omega) x' hlen' hx'_ne n hn hx'_pow
  refine ⟨fun {n} hn {x y} hcomm hpow ↦ ?_⟩
  have hdiv : (x * y⁻¹) ^ n = 1 := by
    rw [(hcomm.inv_right).mul_pow, inv_pow, hpow, mul_inv_cancel]
  by_contra hne
  have hxy : x * y⁻¹ ≠ 1 := fun h1 ↦ hne (mul_inv_eq_one.mp h1)
  exact hno_tors (toAltWord (x * y⁻¹)).1.length (x * y⁻¹) rfl hxy n (Nat.pos_of_ne_zero hn) hdiv


end FreeProduct


section FreeProduct

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Bass–Serre tree of `Monoid.Coprod G H`: vertices are left cosets of `G` and `H`, edges link
`x G` and `x H` for each `x : Monoid.Coprod G H`. -/
private abbrev BSG (G : Type u) (H : Type v) [Group G] [Group H] :=
  Monoid.Coprod G H ⧸ (Monoid.Coprod.inl : G →* Monoid.Coprod G H).range

private abbrev BSH (G : Type u) (H : Type v) [Group G] [Group H] :=
  Monoid.Coprod G H ⧸ (Monoid.Coprod.inr : H →* Monoid.Coprod G H).range

private abbrev BSVert (G : Type u) (H : Type v) [Group G] [Group H] :=
  BSG G H ⊕ BSH G H

private def bsAdj : BSVert G H → BSVert G H → Prop
  | Sum.inl u, Sum.inr v => ∃ x : Monoid.Coprod G H, (x : BSG G H) = u ∧ (x : BSH G H) = v
  | Sum.inr v, Sum.inl u => ∃ x : Monoid.Coprod G H, (x : BSG G H) = u ∧ (x : BSH G H) = v
  | _, _ => False

private def bsGraph : SimpleGraph (BSVert G H) where
  Adj := bsAdj
  symm := ⟨by
    rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by
    rintro (u | v) h <;> exact h⟩

private instance : MulAction (Monoid.Coprod G H) (BSVert G H) where
  smul x
    | Sum.inl u => Sum.inl (x • u)
    | Sum.inr v => Sum.inr (x • v)
  one_smul := by rintro (u | v) <;> exact congrArg _ (one_smul _ _)
  mul_smul := by rintro x y (u | v) <;> exact congrArg _ (mul_smul x y _)

private lemma bsGraph_act :
    IsInversionFreeGraphAction (G := Monoid.Coprod G H) (bsGraph (G := G) (H := H)) := by
  refine ⟨?_, ?_⟩
  · rintro g (u | v) (u' | v') h
    · exact h
    · rcases h with ⟨x, rfl, rfl⟩
      exact ⟨g * x, rfl, rfl⟩
    · rcases h with ⟨x, rfl, rfl⟩
      exact ⟨g * x, rfl, rfl⟩
    · exact h
  · rintro g (u | v) (u' | v') h ⟨h1, _⟩
    · exact h
    · cases h1
    · cases h1
    · exact h

/-- Triviality of edge stabilizers in `bsGraph`: any element fixing two adjacent vertices is `1`. -/
private lemma bsGraph_edge_stab_trivial (g : Monoid.Coprod G H) {p q : BSVert G H}
    (hpq : (bsGraph (G := G) (H := H)).Adj p q) (hp : g • p = p) (hq : g • q = q) : g = 1 := by
  classical
  have hdisj : ∀ z : Monoid.Coprod G H,
      z ∈ (Monoid.Coprod.inl : G →* Monoid.Coprod G H).range →
      z ∈ (Monoid.Coprod.inr : H →* Monoid.Coprod G H).range → z = 1 := by
    rintro z ⟨a, rfl⟩ ⟨b, hb⟩
    by_cases ha : a = 1
    · subst ha; simp
    · by_cases hb' : b = 1
      · subst hb'; rw [map_one] at hb; exact hb.symm
      · exfalso
        have h1 := congrArg (fun t ↦ (toAltWord t).1) hb
        rw [toAltWord_inr_eq b hb', toAltWord_inl_eq a ha] at h1
        cases h1
  have hmain : ∀ (x : Monoid.Coprod G H),
      g • (x : BSG G H) = (x : BSG G H) → g • (x : BSH G H) = (x : BSH G H) → g = 1 := by
    intro x h1 h2
    have hm1 : x⁻¹ * g * x ∈ (Monoid.Coprod.inl : G →* Monoid.Coprod G H).range := by
      have hq1 : ((g * x : Monoid.Coprod G H) : BSG G H) = (x : BSG G H) := h1
      have := QuotientGroup.eq.mp hq1.symm
      simpa [mul_assoc] using this
    have hm2 : x⁻¹ * g * x ∈ (Monoid.Coprod.inr : H →* Monoid.Coprod G H).range := by
      have hq2 : ((g * x : Monoid.Coprod G H) : BSH G H) = (x : BSH G H) := h2
      have := QuotientGroup.eq.mp hq2.symm
      simpa [mul_assoc] using this
    have hconj1 := hdisj _ hm1 hm2
    calc g = x * (x⁻¹ * g * x) * x⁻¹ := by group
      _ = x * 1 * x⁻¹ := by rw [hconj1]
      _ = 1 := by group
  cases p with
  | inl u =>
    cases q with
    | inl _ => exact False.elim hpq
    | inr v =>
      obtain ⟨x, rfl, rfl⟩ := hpq
      exact hmain x (Sum.inl.inj hp) (Sum.inr.inj hq)
  | inr v =>
    cases q with
    | inr _ => exact False.elim hpq
    | inl u =>
      obtain ⟨x, rfl, rfl⟩ := hpq
      exact hmain x (Sum.inl.inj hq) (Sum.inr.inj hp)

/-- `bsGraph` is a tree (`SimpleGraph.IsTree`). -/
private lemma bsGraph_isTree : (bsGraph (G := G) (H := H)).IsTree := by
  classical
  -- Step 1: Connectedness (every vertex reaches `o = Sum.inl 1` by induction on `toAltWord`).
  let o : BSVert G H := Sum.inl ((1 : Monoid.Coprod G H) : BSG G H)
  have hreach_word : ∀ l : List (G ⊕ H),
      (bsGraph (G := G) (H := H)).Reachable o (Sum.inl (evalWord l : BSG G H)) ∧
      (bsGraph (G := G) (H := H)).Reachable o (Sum.inr (evalWord l : BSH G H)) := by
    intro l
    have h12 : ∀ x : Monoid.Coprod G H,
        (bsGraph (G := G) (H := H)).Adj (Sum.inl (x : BSG G H)) (Sum.inr (x : BSH G H)) :=
      fun x ↦ ⟨x, rfl, rfl⟩
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨SimpleGraph.Reachable.refl o, (h12 1).reachable⟩
    | append_singleton l c ih =>
      have heval_app : ∀ l₁ l₂ : List (G ⊕ H),
          evalWord (l₁ ++ l₂) = evalWord l₁ * evalWord l₂ := by
        intro l₁ l₂; induction l₁ with
        | nil => simp [evalWord]
        | cons a as iha => cases a <;> simp [evalWord, iha, mul_assoc]
      rw [heval_app]
      cases c with
      | inl g =>
        have hcos : ((evalWord l * evalWord ([Sum.inl g] : List (G ⊕ H)) :
            Monoid.Coprod G H) : BSG G H) = (evalWord l : BSG G H) := by
          symm
          apply QuotientGroup.eq.mpr
          simp only [evalWord, mul_one, inv_mul_cancel_left]
          exact ⟨g, rfl⟩
        have hr1 : (bsGraph (G := G) (H := H)).Reachable o
            (Sum.inl (evalWord l * evalWord ([Sum.inl g] : List (G ⊕ H)) : BSG G H)) := by
          rw [hcos]; exact ih.1
        exact ⟨hr1, hr1.trans (h12 _).reachable⟩
      | inr h =>
        have hcos : ((evalWord l * evalWord ([Sum.inr h] : List (G ⊕ H)) :
            Monoid.Coprod G H) : BSH G H) = (evalWord l : BSH G H) := by
          symm
          apply QuotientGroup.eq.mpr
          simp only [evalWord, mul_one, inv_mul_cancel_left]
          exact ⟨h, rfl⟩
        have hr2 : (bsGraph (G := G) (H := H)).Reachable o
            (Sum.inr (evalWord l * evalWord ([Sum.inr h] : List (G ⊕ H)) : BSH G H)) := by
          rw [hcos]; exact ih.2
        exact ⟨hr2.trans (h12 _).symm.reachable, hr2⟩
  have hconn : (bsGraph (G := G) (H := H)).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hto : ∀ z : BSVert G H, (bsGraph (G := G) (H := H)).Reachable o z := by
      rintro (u | v)
      · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
        have := (hreach_word (toAltWord x).1).1
        rwa [evalWord_toAltWord] at this
      · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
        have := (hreach_word (toAltWord x).1).2
        rwa [evalWord_toAltWord] at this
    exact (hto u).symm.trans (hto v)
  -- Step 2: Acyclicity via edge-label reduction (no backtracking gives non-cancelling word).
  have hacyc : (bsGraph (G := G) (H := H)).IsAcyclic := by
    intro v p hp
    -- Extract edge elements `e_i : G * H` along the cycle `p` (`p.length ≥ 3`, even).
    -- Between consecutive edges sharing a `G`-vertex (resp. `H`-vertex), `e_i⁻¹ * e_{i+1}`
    -- lies in `G \ {1}` (resp. `H \ {1}`) because `p` has no backtracking (`IsCycle`),
    -- giving a nonempty reduced alternating word equal to `1`.
    -- Prove by induction on a walk `w : Walk a b` whose consecutive darts are not
    -- reverses of each other (`∀ i, d_{i+1} ≠ d_i.symm`), that if `w` starts with edge `x₀` and
    -- ends with edge `x_n` (with `w.length ≥ 1`), then `x₀⁻¹ * x_n` has a reduced word of length
    -- `w.length - 1` whose first letter has type determined by `a` (if `w.length ≥ 2`)!
    let edgeSpec : BSVert G H → BSVert G H → Monoid.Coprod G H → Prop
      | Sum.inl u, Sum.inr v', x => (x : BSG G H) = u ∧ (x : BSH G H) = v'
      | Sum.inr v', Sum.inl u, x => (x : BSG G H) = u ∧ (x : BSH G H) = v'
      | _, _, _ => False
    have hunique_edge : ∀ {a b : BSVert G H}, (bsGraph (G := G) (H := H)).Adj a b →
        ∃! x : Monoid.Coprod G H, edgeSpec a b x := by
      rintro (u | v') (u' | v'') h
      · exact False.elim h
      · have h' := h; rcases h with ⟨x, hx1, hx2⟩
        refine ⟨x, ⟨hx1, hx2⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
        have h1 : (y * x⁻¹) • (Sum.inl u : BSVert G H) = Sum.inl u := by
          rw [← hx1]; apply congrArg Sum.inl
          change ((y * x⁻¹ * x : Monoid.Coprod G H) : BSG G H) = (x : BSG G H)
          rw [inv_mul_cancel_right]; exact hy1.trans hx1.symm
        have h2 : (y * x⁻¹) • (Sum.inr v'' : BSVert G H) = Sum.inr v'' := by
          rw [← hx2]; apply congrArg Sum.inr
          change ((y * x⁻¹ * x : Monoid.Coprod G H) : BSH G H) = (x : BSH G H)
          rw [inv_mul_cancel_right]; exact hy2.trans hx2.symm
        exact mul_inv_eq_one.mp (bsGraph_edge_stab_trivial (y * x⁻¹) h' h1 h2)
      · have h' := h; rcases h with ⟨x, hx1, hx2⟩
        refine ⟨x, ⟨hx1, hx2⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
        have h1 : (y * x⁻¹) • (Sum.inr v' : BSVert G H) = Sum.inr v' := by
          rw [← hx2]; apply congrArg Sum.inr
          change ((y * x⁻¹ * x : Monoid.Coprod G H) : BSH G H) = (x : BSH G H)
          rw [inv_mul_cancel_right]; exact hy2.trans hx2.symm
        have h2 : (y * x⁻¹) • (Sum.inl u' : BSVert G H) = Sum.inl u' := by
          rw [← hx1]; apply congrArg Sum.inl
          change ((y * x⁻¹ * x : Monoid.Coprod G H) : BSG G H) = (x : BSG G H)
          rw [inv_mul_cancel_right]; exact hy1.trans hx1.symm
        exact mul_inv_eq_one.mp (bsGraph_edge_stab_trivial (y * x⁻¹) h' h1 h2)
      · exact False.elim h
    let edgeEl : ∀ {a b : BSVert G H}, (bsGraph (G := G) (H := H)).Adj a b → Monoid.Coprod G H :=
      fun h ↦ (hunique_edge h).choose
    have hedge_spec : ∀ {a b : BSVert G H} (h : (bsGraph (G := G) (H := H)).Adj a b),
        edgeSpec a b (edgeEl h) :=
      fun h ↦ (hunique_edge h).choose_spec.1
    -- Induction on a non-backtracking walk `w : Walk a b` (in particular, any trail):
    -- for a walk `cons h₁ rest` with `rest` non-backtracking and `w.IsTrail`,
    -- `edgeEl h₁⁻¹ * edgeEl h_last` has reduced word of length `rest.length`.
    have htrail_word : ∀ {a b : BSVert G H} (w : (bsGraph (G := G) (H := H)).Walk a b),
        w.IsTrail → ∀ {a₀ : BSVert G H} (h₀ : (bsGraph (G := G) (H := H)).Adj a₀ a),
        (SimpleGraph.Walk.cons h₀ w).IsTrail →
        ∃ l : List (G ⊕ H), IsReducedWord l ∧ l.length = w.length ∧
          (∀ hne : l ≠ [], match a with
            | Sum.inl _ => ∃ g, l.head hne = Sum.inl g
            | Sum.inr _ => ∃ h, l.head hne = Sum.inr h) ∧
          match b with
          | Sum.inl u => ((edgeEl h₀ * evalWord l : Monoid.Coprod G H) : BSG G H) = u ∧
              (∀ hne : l ≠ [], ∃ h, l.getLast hne = Sum.inr h)
          | Sum.inr u => ((edgeEl h₀ * evalWord l : Monoid.Coprod G H) : BSH G H) = u ∧
              (∀ hne : l ≠ [], ∃ g, l.getLast hne = Sum.inl g) := by
      intro a b w
      induction w with
      | @nil u =>
        intro _ a₀ h₀ _
        refine ⟨[], trivial, rfl, fun hne ↦ (hne rfl).elim, ?_⟩
        have hs := hedge_spec h₀
        rcases a₀ with a₀ | a₀ <;> rcases u with u | u
        · exact False.elim hs
        · exact ⟨by simpa [evalWord] using hs.2, fun hne ↦ (hne rfl).elim⟩
        · exact ⟨by simpa [evalWord] using hs.1, fun hne ↦ (hne rfl).elim⟩
        · exact False.elim hs
      | @cons a c b h₁ rest ih =>
        intro htr a₀ h₀ htr0
        have htr_rest : rest.IsTrail := SimpleGraph.Walk.IsTrail.of_cons htr
        obtain ⟨l, hl_red, hl_len, hl_hd, hl_end⟩ := ih htr_rest h₁ htr
        -- Compare `x₀ = edgeEl h₀` and `x₁ = edgeEl h₁`: they share vertex `a`, and are distinct
        -- because `(cons h₀ (cons h₁ rest)).IsTrail` forbids `h₁ = h₀.symm`!
        have hx_ne : edgeEl h₀ ≠ edgeEl h₁ := by
          intro heq
          have hs0 := hedge_spec h₀
          have hs1 := hedge_spec h₁
          have ha0c : a₀ = c := by
            rcases a₀ with a₀ | a₀ <;> rcases a with a | a <;> rcases c with c | c
            · exact False.elim hs0
            · exact False.elim hs0
            · dsimp only [edgeSpec] at hs0 hs1
              rw [heq] at hs0; exact congrArg Sum.inl (hs0.1.symm.trans hs1.1)
            · exact False.elim hs1
            · exact False.elim hs1
            · dsimp only [edgeSpec] at hs0 hs1
              rw [heq] at hs0; exact congrArg Sum.inr (hs0.2.symm.trans hs1.2)
            · exact False.elim hs0
            · exact False.elim hs0
          subst ha0c
          have hnd := htr0.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inl (Sym2.eq_swap))
        cases a with
        | inl u =>
          have hs0 := hedge_spec h₀
          have hs1 := hedge_spec h₁
          have hu0 : (edgeEl h₀ : BSG G H) = u := by
            cases a₀ with | inl _ => exact False.elim hs0 | inr _ => exact hs0.1
          have hu1 : (edgeEl h₁ : BSG G H) = u := by
            cases c with | inl _ => exact False.elim hs1 | inr _ => exact hs1.1
          have hmem :
              (edgeEl h₀)⁻¹ * edgeEl h₁ ∈ (Monoid.Coprod.inl : G →* Monoid.Coprod G H).range :=
            QuotientGroup.eq.mp (hu0.trans hu1.symm)
          obtain ⟨g, hg⟩ := hmem
          have hg_ne : g ≠ 1 := fun h1 ↦ hx_ne (by
            have : (edgeEl h₀)⁻¹ * edgeEl h₁ = 1 := by rw [← hg, h1, map_one]
            exact inv_mul_eq_one.mp this)
          have hred' : IsReducedWord (Sum.inl g :: l) := by
            cases l with
            | nil => exact hg_ne
            | cons d ds =>
              have hc_r : ∃ v', c = Sum.inr v' := by
                cases c with | inl _ => exact False.elim hs1 | inr v' => exact ⟨v', rfl⟩
              obtain ⟨v', rfl⟩ := hc_r
              obtain ⟨h', hh'⟩ := hl_hd (List.cons_ne_nil _ _)
              have : d = Sum.inr h' := hh'
              subst this; exact ⟨hg_ne, hl_red⟩
          have hprod : edgeEl h₀ * evalWord (Sum.inl g :: l) = edgeEl h₁ * evalWord l := by
            simp only [evalWord, hg]; group
          refine ⟨Sum.inl g :: l, hred', by simp [hl_len], fun _ ↦ ⟨g, rfl⟩, ?_⟩
          cases b with
          | inl u' =>
            refine ⟨by rw [hprod]; exact hl_end.1, fun _ ↦ ?_⟩
            cases l with
            | nil =>
              cases c with
              | inl _ => exact False.elim hs1
              | inr _ => cases rest with | cons _ _ => simp at hl_len
            | cons d ds =>
              simpa using hl_end.2 (List.cons_ne_nil _ _)
          | inr u' =>
            refine ⟨by rw [hprod]; exact hl_end.1, fun _ ↦ ?_⟩
            cases l with
            | nil => exact ⟨g, rfl⟩
            | cons d ds => simpa using hl_end.2 (List.cons_ne_nil _ _)
        | inr u =>
          have hs0 := hedge_spec h₀
          have hs1 := hedge_spec h₁
          have hu0 : (edgeEl h₀ : BSH G H) = u := by
            cases a₀ with | inr _ => exact False.elim hs0 | inl _ => exact hs0.2
          have hu1 : (edgeEl h₁ : BSH G H) = u := by
            cases c with | inr _ => exact False.elim hs1 | inl _ => exact hs1.2
          have hmem :
              (edgeEl h₀)⁻¹ * edgeEl h₁ ∈ (Monoid.Coprod.inr : H →* Monoid.Coprod G H).range :=
            QuotientGroup.eq.mp (hu0.trans hu1.symm)
          obtain ⟨h, hh⟩ := hmem
          have hh_ne : h ≠ 1 := fun h1 ↦ hx_ne (by
            have : (edgeEl h₀)⁻¹ * edgeEl h₁ = 1 := by rw [← hh, h1, map_one]
            exact inv_mul_eq_one.mp this)
          have hred' : IsReducedWord (Sum.inr h :: l) := by
            cases l with
            | nil => exact hh_ne
            | cons d ds =>
              have hc_l : ∃ v', c = Sum.inl v' := by
                cases c with | inr _ => exact False.elim hs1 | inl v' => exact ⟨v', rfl⟩
              obtain ⟨v', rfl⟩ := hc_l
              obtain ⟨g', hg'⟩ := hl_hd (List.cons_ne_nil _ _)
              have : d = Sum.inl g' := hg'
              subst this; exact ⟨hh_ne, hl_red⟩
          have hprod : edgeEl h₀ * evalWord (Sum.inr h :: l) = edgeEl h₁ * evalWord l := by
            simp only [evalWord, hh]; group
          refine ⟨Sum.inr h :: l, hred', by simp [hl_len], fun _ ↦ ⟨h, rfl⟩, ?_⟩
          cases b with
          | inr u' =>
            refine ⟨by rw [hprod]; exact hl_end.1, fun _ ↦ ?_⟩
            cases l with
            | nil =>
              cases c with
              | inr _ => exact False.elim hs1
              | inl _ => cases rest with | cons _ _ => simp at hl_len
            | cons d ds =>
              simpa using hl_end.2 (List.cons_ne_nil _ _)
          | inl u' =>
            refine ⟨by rw [hprod]; exact hl_end.1, fun _ ↦ ?_⟩
            cases l with
            | nil => exact ⟨h, rfl⟩
            | cons d ds => simpa using hl_end.2 (List.cons_ne_nil _ _)
    -- Apply `htrail_word` to the cycle `p = cons h₀ rest`!
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons v c _ h₀ rest =>
      obtain ⟨l, hl_red, hl_len, hl_hd, hl_end⟩ :=
        htrail_word rest (SimpleGraph.Walk.IsTrail.of_cons hp.isTrail) h₀ hp.isTrail
      have hl_ne : l ≠ [] := by
        intro hnil
        have hlen := hp.three_le_length
        simp at hlen
        simp [hnil] at hl_len
        omega
      -- `edgeEl h₀ * evalWord l` is in the same `v`-coset as `edgeEl h₀`, so `evalWord l` lies
      -- in `v`'s factor, contradicting `l.length = rest.length ≥ 2`.
      cases v with
      | inl u =>
        have hs0 := hedge_spec h₀
        have hu0 : (edgeEl h₀ : BSG G H) = u := by
          cases c with | inl _ => exact False.elim hs0 | inr _ => exact hs0.1
        have hmem : evalWord l ∈ (Monoid.Coprod.inl : G →* Monoid.Coprod G H).range := by
          have := QuotientGroup.eq.mp (hu0.trans hl_end.1.symm)
          simpa [mul_assoc] using this
        obtain ⟨g, hg⟩ := hmem
        have h1 : toAltWord (evalWord l) = toAltWord (Monoid.Coprod.inl g) := by rw [hg]
        rw [toAltWord_evalWord ⟨l, hl_red⟩] at h1
        have hlen1 : l.length ≤ 1 := by
          have hlen_eq := congrArg (fun t : AltWord G H ↦ t.1.length) h1
          dsimp only at hlen_eq
          by_cases hg1 : g = 1
          · subst hg1; rw [map_one] at hlen_eq
            have h0 : (toAltWord (G := G) (H := H) 1).1 = [] := by
              simpa [evalWord] using congrArg Subtype.val
                (toAltWord_evalWord (G := G) (H := H) ⟨[], trivial⟩)
            rw [h0, List.length_nil] at hlen_eq; omega
          · rw [toAltWord_inl_eq g hg1, List.length_singleton] at hlen_eq; omega
        have hlen3 := hp.three_le_length
        simp at hlen3; omega
      | inr u =>
        have hs0 := hedge_spec h₀
        have hu0 : (edgeEl h₀ : BSH G H) = u := by
          cases c with | inr _ => exact False.elim hs0 | inl _ => exact hs0.2
        have hmem : evalWord l ∈ (Monoid.Coprod.inr : H →* Monoid.Coprod G H).range := by
          have := QuotientGroup.eq.mp (hu0.trans hl_end.1.symm)
          simpa [mul_assoc] using this
        obtain ⟨h, hh⟩ := hmem
        have h1 : toAltWord (evalWord l) = toAltWord (Monoid.Coprod.inr h) := by rw [hh]
        rw [toAltWord_evalWord ⟨l, hl_red⟩] at h1
        have hlen1 : l.length ≤ 1 := by
          have hlen_eq := congrArg (fun t : AltWord G H ↦ t.1.length) h1
          dsimp only at hlen_eq
          by_cases hh1 : h = 1
          · subst hh1; rw [map_one] at hlen_eq
            have h0 : (toAltWord (G := G) (H := H) 1).1 = [] := by
              simpa [evalWord] using congrArg Subtype.val
                (toAltWord_evalWord (G := G) (H := H) ⟨[], trivial⟩)
            rw [h0, List.length_nil] at hlen_eq; omega
          · rw [toAltWord_inr_eq h hh1, List.length_singleton] at hlen_eq; omega
        have hlen3 := hp.three_le_length
        simp at hlen3; omega
  exact ⟨hconn, hacyc⟩

private lemma uniqueProds_of_injective_hom {K₁ : Type u} {K₂ : Type v}
    [Group K₁] [Group K₂] (f : K₁ →* K₂) (hf : Function.Injective f) (hK2 : UniqueProds K₂) :
    UniqueProds K₁ := by
  classical
  refine ⟨fun {A B} hA hB ↦ ?_⟩
  obtain ⟨a', ha', b', hb', hu⟩ := hK2.uniqueMul_of_nonempty (hA.image f) (hB.image f)
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb'
  refine ⟨a₀, ha₀, b₀, hb₀, fun {a b} ha hb hab ↦ ?_⟩
  have hp := hu (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb)
    (by rw [← map_mul, hab, map_mul])
  exact ⟨hf hp.1, hf hp.2⟩

/-- Every vertex stabilizer of `bsGraph` has `UniqueProds` when `G` and `H` do. -/
private lemma bsGraph_stab_uniqueProds (hG : UniqueProds G) (hH : UniqueProds H) (p : BSVert G H) :
    UniqueProds (MulAction.stabilizer (Monoid.Coprod G H) p) := by
  cases p with
  | inl u =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    -- `stabilizer (Sum.inl x)` embeds into `G` via `g ↦ inl⁻¹ (x⁻¹ * g * x)`!
    have hconj : ∀ g : MulAction.stabilizer (Monoid.Coprod G H)
        (Sum.inl (x : BSG G H) : BSVert G H),
        ∃ a : G, Monoid.Coprod.inl a = x⁻¹ * g.1 * x := by
      intro g
      have h1 : ((g.1 * x : Monoid.Coprod G H) : BSG G H) = (x : BSG G H) := Sum.inl.inj g.2
      have hmem := QuotientGroup.eq.mp h1.symm
      simpa [mul_assoc] using hmem
    let φ : MulAction.stabilizer (Monoid.Coprod G H)
        (Sum.inl (x : BSG G H) : BSVert G H) →* G :=
      { toFun := fun g ↦ (hconj g).choose
        map_one' := inl_injective (by rw [(hconj 1).choose_spec]; simp)
        map_mul' := fun g₁ g₂ ↦ inl_injective (by
          rw [map_mul, (hconj (g₁ * g₂)).choose_spec, (hconj g₁).choose_spec,
            (hconj g₂).choose_spec]
          change x⁻¹ * (g₁.1 * g₂.1) * x = (x⁻¹ * g₁.1 * x) * (x⁻¹ * g₂.1 * x); group) }
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ heq
      have h1 : x⁻¹ * g₁.1 * x = x⁻¹ * g₂.1 * x := by
        rw [← (hconj g₁).choose_spec, ← (hconj g₂).choose_spec]; exact congrArg _ heq
      apply Subtype.ext
      calc g₁.1 = x * (x⁻¹ * g₁.1 * x) * x⁻¹ := by group
        _ = x * (x⁻¹ * g₂.1 * x) * x⁻¹ := by rw [h1]
        _ = g₂.1 := by group
    exact uniqueProds_of_injective_hom φ hφ_inj hG
  | inr v =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
    have hconj : ∀ g : MulAction.stabilizer (Monoid.Coprod G H)
        (Sum.inr (x : BSH G H) : BSVert G H),
        ∃ b : H, Monoid.Coprod.inr b = x⁻¹ * g.1 * x := by
      intro g
      have h1 : ((g.1 * x : Monoid.Coprod G H) : BSH G H) = (x : BSH G H) := Sum.inr.inj g.2
      have hmem := QuotientGroup.eq.mp h1.symm
      simpa [mul_assoc] using hmem
    let φ : MulAction.stabilizer (Monoid.Coprod G H)
        (Sum.inr (x : BSH G H) : BSVert G H) →* H :=
      { toFun := fun g ↦ (hconj g).choose
        map_one' := inr_injective (by rw [(hconj 1).choose_spec]; simp)
        map_mul' := fun g₁ g₂ ↦ inr_injective (by
          rw [map_mul, (hconj (g₁ * g₂)).choose_spec, (hconj g₁).choose_spec,
            (hconj g₂).choose_spec]
          change x⁻¹ * (g₁.1 * g₂.1) * x = (x⁻¹ * g₁.1 * x) * (x⁻¹ * g₂.1 * x); group) }
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ heq
      have h1 : x⁻¹ * g₁.1 * x = x⁻¹ * g₂.1 * x := by
        rw [← (hconj g₁).choose_spec, ← (hconj g₂).choose_spec]; exact congrArg _ heq
      apply Subtype.ext
      calc g₁.1 = x * (x⁻¹ * g₁.1 * x) * x⁻¹ := by group
        _ = x * (x⁻¹ * g₂.1 * x) * x⁻¹ := by rw [h1]
        _ = g₂.1 := by group
    exact uniqueProds_of_injective_hom φ hφ_inj hH

/-- **Free product of `UniqueProds` groups has `UniqueProds`**, proved via its Bass–Serre tree
action and `UniqueProds.toTwoUniqueProds_of_group`. -/
theorem uniqueProds_coprod (hG : UniqueProds G) (hH : UniqueProds H) :
    UniqueProds (Monoid.Coprod G H) := by
  classical
  let T := bsGraph (G := G) (H := H)
  have hT : T.IsTree := bsGraph_isTree
  have hact : IsInversionFreeGraphAction (G := Monoid.Coprod G H) T := bsGraph_act
  let o : BSVert G H := Sum.inl ((1 : Monoid.Coprod G H) : BSG G H)
  -- Helper: if `k₁ ≠ 1` fixes `p₁`, `k₂ ≠ 1` fixes `p₂`, and `p₁, p₂` are distinct on `[x, y]`
  -- with `p₁` closer to `x` than `p₂`, then `d(k₂ • x, k₁ • y) = d(x, y) + 2 d(p₁, p₂) > d(x, y)`.
  have hfar : ∀ (x y p₁ p₂ : BSVert G H) (k₁ k₂ : Monoid.Coprod G H),
      p₁ ∈ (treePath T hT x y).support → p₂ ∈ (treePath T hT x y).support →
      treeDist T hT x p₁ < treeDist T hT x p₂ →
      k₁ ≠ 1 → k₁ • p₁ = p₁ → k₂ ≠ 1 → k₂ • p₂ = p₂ →
      treeDist T hT x y < treeDist T hT (k₂ • x) (k₁ • y) := by
    intro x y p₁ p₂ k₁ k₂ hp₁ hp₂ hlt hk₁ hp1fix hk₂ hp2fix
    have hp12 : p₁ ≠ p₂ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    have hsp1 := treeDist_split T hT hp₁
    have hsp2 := treeDist_split T hT hp₂
    -- `p₁` lies on `[x, p₂]` and `p₂` lies on `[p₁, y]`, so `d(x, p₂) = d(x, p₁) + d(p₁, p₂)`!
    have hp1_on_xp2 : p₁ ∈ (treePath T hT x p₂).support := by
      have hsp := SimpleGraph.Walk.take_spec (treePath T hT x y) hp₂
      rw [← hsp, SimpleGraph.Walk.support_append, List.mem_append] at hp₁
      rcases hp₁ with hl | hr
      · have ht := treePath_unique T hT _ ((treePath_isPath T hT x y).takeUntil hp₂)
        rwa [← ht]
      · have hd := treePath_unique T hT _ ((treePath_isPath T hT x y).dropUntil hp₂)
        have hcons : ((treePath T hT x y).dropUntil p₂ hp₂).support =
            p₂ :: ((treePath T hT x y).dropUntil p₂ hp₂).support.tail :=
          walk_support_cons_tail T _
        have hm : p₁ ∈ (treePath T hT p₂ y).support := by
          rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr
        have := treeDist_split T hT hm; omega
    have hdxp2 := treeDist_split T hT hp1_on_xp2
    have hpos12 : 0 < treeDist T hT p₁ p₂ :=
      Nat.pos_of_ne_zero (mt (treeDist_eq_zero_iff T hT p₁ p₂).mp hp12)
    -- Step A: `k₂ • x` is separated from `p₁` by `p₂`!
    have hk2x_ne : p₂ ≠ k₂ • x := fun h ↦ by
      have := treeDist_smul T hT hact.1 k₂ p₂ x
      rw [hp2fix, ← h, treeDist_self, treeDist_symm] at this; omega
    have hpx_ne : p₂ ≠ x := fun h ↦ by rw [← h, treeDist_self] at hlt; omega
    have hdir_k2x : treeDir T hT p₂ (k₂ • x) hk2x_ne ≠ treeDir T hT p₂ p₁ hp12.symm := by
      intro heq
      have h1 : treeDir T hT p₂ x hpx_ne = treeDir T hT p₂ p₁ hp12.symm := by
        have hp1_rev : p₁ ∈ (treePath T hT p₂ x).support := by
          rwa [← treePath_reverse T hT x p₂, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact (treeDir_eq_of_mem T hT hpx_ne hp12.symm hp1_rev).symm
      have hsm := treeDir_smul T hT hact.1 k₂ hpx_ne
      have heq_w : k₂ • (treeDir T hT p₂ x hpx_ne).1 = (treeDir T hT p₂ x hpx_ne).1 := by
        have hv1 : (treeDir T hT (k₂ • p₂) (k₂ • x)
            (fun h ↦ hpx_ne ((MulAction.toPerm k₂).injective h))).1 =
            (treeDir T hT p₂ (k₂ • x) hk2x_ne).1 := by
          have : treeDir T hT (k₂ • p₂) (k₂ • x)
              (fun h ↦ hpx_ne ((MulAction.toPerm k₂).injective h)) =
              ⟨(treeDir T hT p₂ (k₂ • x) hk2x_ne).1,
                by rw [hp2fix]; exact (treeDir T hT p₂ (k₂ • x) hk2x_ne).2⟩ := by
            rw [treeDir_eq_iff]; dsimp only; rw [hp2fix]; exact treeDir_mem T hT hk2x_ne
          exact congrArg Subtype.val this
        rw [hsm, hv1, heq, h1]
      exact hk₂ (bsGraph_edge_stab_trivial k₂ (treeDir T hT p₂ x hpx_ne).2 hp2fix heq_w)
    have hp2_on : p₂ ∈ (treePath T hT (k₂ • x) p₁).support ∧
        treeDist T hT (k₂ • x) p₁ = treeDist T hT (k₂ • x) p₂ + treeDist T hT p₂ p₁ :=
      mem_path_of_dir_ne T hT hk2x_ne hp12.symm hdir_k2x
    -- Step B: `k₁ • y` is separated from `k₂ • x` by `p₁`!
    have hk2x_ne_p1 : p₁ ≠ k₂ • x := fun h ↦ by
      have h2 := hp2_on.2
      rw [← h, treeDist_self, treeDist_symm T hT p₂ p₁] at h2
      have hpos : 0 < treeDist T hT p₁ p₂ :=
        Nat.pos_of_ne_zero (mt (treeDist_eq_zero_iff T hT p₁ p₂).mp hp12)
      omega
    have hdir_p1_k2x : treeDir T hT p₁ (k₂ • x) hk2x_ne_p1 = treeDir T hT p₁ p₂ hp12 := by
      have hp2_rev : p₂ ∈ (treePath T hT p₁ (k₂ • x)).support := by
        rw [← treePath_reverse T hT (k₂ • x) p₁, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hp2_on.1
      exact (treeDir_eq_of_mem T hT hk2x_ne_p1 hp12 hp2_rev).symm
    have hpy_ne : p₁ ≠ y := fun h ↦ by rw [← h] at hsp2; omega
    have hk1y_ne : p₁ ≠ k₁ • y := fun h ↦ by
      have := treeDist_smul T hT hact.1 k₁ p₁ y
      rw [hp1fix, ← h, treeDist_self] at this
      exact hpy_ne ((treeDist_eq_zero_iff T hT p₁ y).mp this.symm)
    have hdir_k1y : treeDir T hT p₁ (k₁ • y) hk1y_ne ≠ treeDir T hT p₁ p₂ hp12 := by
      intro heq
      have hp2_on_p1y : p₂ ∈ (treePath T hT p₁ y).support := by
        have hsp := SimpleGraph.Walk.take_spec (treePath T hT x y) hp₁
        rw [← hsp, SimpleGraph.Walk.support_append, List.mem_append] at hp₂
        rcases hp₂ with hl | hr
        · have ht := treePath_unique T hT _ ((treePath_isPath T hT x y).takeUntil hp₁)
          rw [ht] at hl; have := treeDist_split T hT hl; omega
        · have hd := treePath_unique T hT _ ((treePath_isPath T hT x y).dropUntil hp₁)
          have hcons : ((treePath T hT x y).dropUntil p₁ hp₁).support =
              p₁ :: ((treePath T hT x y).dropUntil p₁ hp₁).support.tail :=
            walk_support_cons_tail T _
          rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr
      have h1 : treeDir T hT p₁ y hpy_ne = treeDir T hT p₁ p₂ hp12 :=
        (treeDir_eq_of_mem T hT hpy_ne hp12 hp2_on_p1y).symm
      have hsm := treeDir_smul T hT hact.1 k₁ hpy_ne
      have heq_w : k₁ • (treeDir T hT p₁ y hpy_ne).1 = (treeDir T hT p₁ y hpy_ne).1 := by
        have hv1 : (treeDir T hT (k₁ • p₁) (k₁ • y)
            (fun h ↦ hpy_ne ((MulAction.toPerm k₁).injective h))).1 =
            (treeDir T hT p₁ (k₁ • y) hk1y_ne).1 := by
          have : treeDir T hT (k₁ • p₁) (k₁ • y)
              (fun h ↦ hpy_ne ((MulAction.toPerm k₁).injective h)) =
              ⟨(treeDir T hT p₁ (k₁ • y) hk1y_ne).1,
                by rw [hp1fix]; exact (treeDir T hT p₁ (k₁ • y) hk1y_ne).2⟩ := by
            rw [treeDir_eq_iff]; dsimp only; rw [hp1fix]; exact treeDir_mem T hT hk1y_ne
          exact congrArg Subtype.val this
        rw [hsm, hv1, heq, h1]
      exact hk₁ (bsGraph_edge_stab_trivial k₁ (treeDir T hT p₁ y hpy_ne).2 hp1fix heq_w)
    have hp1_on := mem_path_of_dir_ne T hT hk2x_ne_p1 hk1y_ne (hdir_p1_k2x.symm ▸ hdir_k1y.symm)
    rw [hp1_on.2, hp2_on.2]
    have hd1 : treeDist T hT (k₂ • x) p₂ = treeDist T hT x p₂ := by
      have := treeDist_smul T hT hact.1 k₂ x p₂; rwa [hp2fix] at this
    have hd2 : treeDist T hT p₁ (k₁ • y) = treeDist T hT p₁ y := by
      have := treeDist_smul T hT hact.1 k₁ p₁ y; rwa [hp1fix] at this
    rw [hd1, hd2, treeDist_symm T hT p₂ p₁]
    omega
  -- Now prove `UniqueProds (Monoid.Coprod G H)` by maximizing `treeDist (a⁻¹ • o) (b • o)`!
  refine ⟨fun {A B} hA hB ↦ ?_⟩
  obtain ⟨⟨a₀, b₀⟩, hab₀, hmax⟩ :=
    Finset.exists_max_image (A ×ˢ B) (fun p ↦ treeDist T hT (p.1⁻¹ • o) (p.2 • o)) (hA.product hB)
  have ha₀A : a₀ ∈ A := (Finset.mem_product.mp hab₀).1
  have hb₀B : b₀ ∈ B := (Finset.mem_product.mp hab₀).2
  let D : ℕ := treeDist T hT (a₀⁻¹ • o) (b₀ • o)
  let x₀ : BSVert G H := a₀⁻¹ • o
  let y₀ : BSVert G H := b₀ • o
  by_cases huniq0 : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀ ∧ b = b₀
  · exact ⟨a₀, ha₀A, b₀, hb₀B, fun {a b} ha hb hab ↦ huniq0 a ha b hb hab⟩
  push Not at huniq0
  obtain ⟨a', ha'A, b', hb'B, hab', hne'⟩ := huniq0
  let k₀ : Monoid.Coprod G H := a₀⁻¹ * a'
  have hk₀_ne : k₀ ≠ 1 := by
    intro h1
    have ha_eq : a' = a₀ := (inv_mul_eq_one.mp h1).symm
    have hb_eq : b' = b₀ := mul_left_cancel (ha_eq ▸ hab')
    exact hne' ha_eq hb_eq
  have ha'_eq : a' = a₀ * k₀ := by dsimp only [k₀]; group
  have hb'_eq : b' = k₀⁻¹ * b₀ := by
    have : a₀ * (k₀ * b') = a₀ * b₀ := by rw [← mul_assoc, ← ha'_eq, hab']
    have := mul_left_cancel this
    calc b' = k₀⁻¹ * (k₀ * b') := by group
      _ = k₀⁻¹ * b₀ := by rw [this]
  -- `k₀` satisfies `d(x₀, k₀ • y₀) ≤ D` and `d(x₀, k₀⁻¹ • y₀) ≤ D`, so it fixes `p ∈ [x₀, y₀]`.
  have hd_k0 : treeDist T hT x₀ (k₀ • y₀) ≤ D := by
    have := hmax (a', b₀) (Finset.mem_product.mpr ⟨ha'A, hb₀B⟩)
    have hsm : treeDist T hT (a'⁻¹ • o) (b₀ • o) = treeDist T hT x₀ (k₀ • y₀) := by
      have heq : a'⁻¹ • o = k₀⁻¹ • x₀ := by dsimp only [x₀]; rw [ha'_eq, mul_inv_rev, mul_smul]
      rw [heq]
      have hinv := treeDist_smul T hT hact.1 k₀ (k₀⁻¹ • x₀) y₀
      rw [smul_inv_smul] at hinv
      exact hinv.symm
    rwa [← hsm]
  have hd_k0i : treeDist T hT x₀ (k₀⁻¹ • y₀) ≤ D := by
    have := hmax (a₀, b') (Finset.mem_product.mpr ⟨ha₀A, hb'B⟩)
    simpa [x₀, y₀, hb'_eq, mul_smul] using this
  obtain ⟨p, hp_on, hp_fix⟩ := exists_fixed_on_path_of_dist_le T hT hact k₀ x₀ y₀ hd_k0 hd_k0i
  -- Work inside the vertex stabilizer `Hp = stabilizer p` (which has `TwoUniqueProds`)!
  let Hp := MulAction.stabilizer (Monoid.Coprod G H) p
  have hUpHp : UniqueProds Hp := bsGraph_stab_uniqueProds hG hH p
  have h2UpHp : TwoUniqueProds Hp := UniqueProds.toTwoUniqueProds_of_group
  let Ap : Finset Hp :=
    (A.filter fun a ↦ a₀⁻¹ * a ∈ Hp).attach.image fun u ↦
      ⟨a₀⁻¹ * u.1, ((Finset.mem_filter (p := fun a ↦ a₀⁻¹ * a ∈ Hp)).mp u.2).2⟩
  let Bp : Finset Hp :=
    (B.filter fun b ↦ b * b₀⁻¹ ∈ Hp).attach.image fun v ↦
      ⟨v.1 * b₀⁻¹, ((Finset.mem_filter (p := fun b ↦ b * b₀⁻¹ ∈ Hp)).mp v.2).2⟩
  have h1Ap : (1 : Hp) ∈ Ap := by
    have hf : a₀ ∈ A.filter fun a ↦ a₀⁻¹ * a ∈ Hp :=
      Finset.mem_filter.mpr ⟨ha₀A, by rw [inv_mul_cancel]; exact Hp.one_mem⟩
    exact Finset.mem_image.mpr ⟨⟨a₀, hf⟩, Finset.mem_attach _ _, Subtype.ext (inv_mul_cancel a₀)⟩
  have hkAp : (⟨k₀, hp_fix⟩ : Hp) ∈ Ap := by
    have hf : a' ∈ A.filter fun a ↦ a₀⁻¹ * a ∈ Hp := Finset.mem_filter.mpr ⟨ha'A, hp_fix⟩
    exact Finset.mem_image.mpr ⟨⟨a', hf⟩, Finset.mem_attach _ _, rfl⟩
  have h1Bp : (1 : Hp) ∈ Bp := by
    have hf : b₀ ∈ B.filter fun b ↦ b * b₀⁻¹ ∈ Hp :=
      Finset.mem_filter.mpr ⟨hb₀B, by rw [mul_inv_cancel]; exact Hp.one_mem⟩
    exact Finset.mem_image.mpr ⟨⟨b₀, hf⟩, Finset.mem_attach _ _, Subtype.ext (mul_inv_cancel b₀)⟩
  have hki_mem : k₀⁻¹ ∈ Hp := Hp.inv_mem hp_fix
  have hkiBp : (⟨k₀⁻¹, hki_mem⟩ : Hp) ∈ Bp := by
    have hbm : b' * b₀⁻¹ = k₀⁻¹ := by rw [hb'_eq]; group
    have hf : b' ∈ B.filter fun b ↦ b * b₀⁻¹ ∈ Hp :=
      Finset.mem_filter.mpr ⟨hb'B, by rw [hbm]; exact hki_mem⟩
    exact Finset.mem_image.mpr ⟨⟨b', hf⟩, Finset.mem_attach _ _, Subtype.ext hbm⟩
  have hAp_card : 2 ≤ Ap.card :=
    Finset.one_lt_card.mpr
      ⟨1, h1Ap, ⟨k₀, hp_fix⟩, hkAp, fun h ↦ hk₀_ne (congrArg Subtype.val h.symm)⟩
  have hBp_card : 2 ≤ Bp.card :=
    Finset.one_lt_card.mpr ⟨1, h1Bp, ⟨k₀⁻¹, hki_mem⟩, hkiBp,
      fun h ↦ hk₀_ne (inv_eq_one.mp (congrArg Subtype.val h.symm))⟩
  have hbig : 1 < Ap.card * Bp.card :=
    lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul hAp_card hBp_card)
  obtain ⟨⟨h₁, m₁⟩, hm1, ⟨h₂, m₂⟩, hm2, hpair_ne, hu₁, hu₂⟩ := h2UpHp.uniqueMul_of_one_lt_card hbig
  have hval_ne : h₁ * m₁ ≠ h₂ * m₂ := by
    intro heq
    have := hu₁ (Finset.mem_product.mp hm2).1 (Finset.mem_product.mp hm2).2 heq.symm
    exact hpair_ne (Prod.ext this.1.symm this.2.symm)
  -- At least one of `c₁ = h₁ * m₁` and `c₂ = h₂ * m₂` preserves full distance `d(x₀, c • y₀) = D`!
  have hfull_dist : ∀ c₁ c₂ : Hp, c₁ ≠ c₂ →
      treeDist T hT x₀ (c₁.1 • y₀) = D ∨ treeDist T hT x₀ (c₂.1 • y₀) = D := by
    intro c₁ c₂ hcne
    by_cases hpx : p = x₀
    · left
      have h1 := treeDist_smul T hT hact.1 c₁.1 p y₀
      rw [c₁.2] at h1; rw [← hpx, h1, hpx]
    · by_cases hpy : p = y₀
      · left; rw [← hpy, c₁.2, hpy]
      · have hpc_ne : ∀ c : Hp, p ≠ c.1 • y₀ := fun c h ↦
            hpy ((MulAction.toPerm c.1).injective (c.2.trans h))
        have hdist_c : ∀ c : Hp,
            treeDir T hT p (c.1 • y₀) (hpc_ne c) ≠ treeDir T hT p x₀ hpx →
            treeDist T hT x₀ (c.1 • y₀) = D := by
          intro c hne_d
          have hmem := mem_path_of_dir_ne T hT hpx (hpc_ne c) hne_d.symm
          rw [hmem.2]
          have h1 := treeDist_smul T hT hact.1 c.1 p y₀
          rw [c.2] at h1
          rw [h1, ← treeDist_split T hT hp_on]
        by_contra hneither; push Not at hneither
        have hd1 : treeDir T hT p (c₁.1 • y₀) (hpc_ne c₁) = treeDir T hT p x₀ hpx := by
          by_contra hne; exact hneither.1 (hdist_c c₁ hne)
        have hd2 : treeDir T hT p (c₂.1 • y₀) (hpc_ne c₂) = treeDir T hT p x₀ hpx := by
          by_contra hne; exact hneither.2 (hdist_c c₂ hne)
        have hsm1 := treeDir_smul T hT hact.1 c₁.1 hpy
        have hsm2 := treeDir_smul T hT hact.1 c₂.1 hpy
        have hsame : (c₁.1⁻¹ * c₂.1) • (treeDir T hT p y₀ hpy).1 = (treeDir T hT p y₀ hpy).1 := by
          have heq1 : c₁.1 • (treeDir T hT p y₀ hpy).1 = (treeDir T hT p x₀ hpx).1 := by
            have hv1 : (treeDir T hT (c₁.1 • p) (c₁.1 • y₀)
                (fun h ↦ hpy ((MulAction.toPerm c₁.1).injective h))).1 =
                (treeDir T hT p (c₁.1 • y₀) (hpc_ne c₁)).1 := by
              have : treeDir T hT (c₁.1 • p) (c₁.1 • y₀)
                  (fun h ↦ hpy ((MulAction.toPerm c₁.1).injective h)) =
                  ⟨(treeDir T hT p (c₁.1 • y₀) (hpc_ne c₁)).1,
                    by rw [c₁.2]; exact (treeDir T hT p (c₁.1 • y₀) (hpc_ne c₁)).2⟩ := by
                rw [treeDir_eq_iff]; dsimp only; rw [c₁.2]; exact treeDir_mem T hT (hpc_ne c₁)
              exact congrArg Subtype.val this
            rw [hsm1, hv1, hd1]
          have heq2 : c₂.1 • (treeDir T hT p y₀ hpy).1 = (treeDir T hT p x₀ hpx).1 := by
            have hv2 : (treeDir T hT (c₂.1 • p) (c₂.1 • y₀)
                (fun h ↦ hpy ((MulAction.toPerm c₂.1).injective h))).1 =
                (treeDir T hT p (c₂.1 • y₀) (hpc_ne c₂)).1 := by
              have : treeDir T hT (c₂.1 • p) (c₂.1 • y₀)
                  (fun h ↦ hpy ((MulAction.toPerm c₂.1).injective h)) =
                  ⟨(treeDir T hT p (c₂.1 • y₀) (hpc_ne c₂)).1,
                    by rw [c₂.2]; exact (treeDir T hT p (c₂.1 • y₀) (hpc_ne c₂)).2⟩ := by
                rw [treeDir_eq_iff]; dsimp only; rw [c₂.2]; exact treeDir_mem T hT (hpc_ne c₂)
              exact congrArg Subtype.val this
            rw [hsm2, hv2, hd2]
          rw [mul_smul, heq2, ← heq1, inv_smul_smul]
        have hfix_diff : (c₁.1⁻¹ * c₂.1) • p = p := by
          rw [mul_smul, c₂.2]
          calc c₁.1⁻¹ • p = c₁.1⁻¹ • (c₁.1 • p) := by rw [c₁.2]
            _ = p := inv_smul_smul _ _
        have heq12 := inv_mul_eq_one.mp (bsGraph_edge_stab_trivial (c₁.1⁻¹ * c₂.1)
          (treeDir T hT p y₀ hpy).2 hfix_diff hsame)
        exact hcne (Subtype.ext heq12)
  have hpick : ∃ h ∈ Ap, ∃ m ∈ Bp,
      UniqueMul Ap Bp h m ∧ treeDist T hT x₀ ((h * m).1 • y₀) = D := by
    rcases hfull_dist (h₁ * m₁) (h₂ * m₂) hval_ne with hd | hd
    · exact ⟨h₁, (Finset.mem_product.mp hm1).1, m₁, (Finset.mem_product.mp hm1).2, hu₁, hd⟩
    · exact ⟨h₂, (Finset.mem_product.mp hm2).1, m₂, (Finset.mem_product.mp hm2).2, hu₂, hd⟩
  obtain ⟨h, hhAp, m, hmBp, hum, hdistD⟩ := hpick
  obtain ⟨⟨a₁, ha₁f⟩, _, hheq⟩ := Finset.mem_image.mp hhAp
  obtain ⟨⟨b₁, hb₁f⟩, _, hmeq⟩ := Finset.mem_image.mp hmBp
  have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁f).1
  have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁f).1
  have ha₁_eq : a₁ = a₀ * h.1 := by
    have : a₀⁻¹ * a₁ = h.1 := congrArg Subtype.val hheq
    rw [← this]; group
  have hb₁_eq : b₁ = m.1 * b₀ := by
    have : b₁ * b₀⁻¹ = m.1 := congrArg Subtype.val hmeq
    rw [← this]; group
  let x₁ : BSVert G H := a₁⁻¹ • o
  let y₁ : BSVert G H := b₁ • o
  have hx₁_eq : x₁ = h.1⁻¹ • x₀ := by dsimp only [x₁, x₀]; rw [ha₁_eq, mul_inv_rev, mul_smul]
  have hy₁_eq : y₁ = m.1 • y₀ := by dsimp only [y₁, y₀]; rw [hb₁_eq, mul_smul]
  have hd_x1y1 : treeDist T hT x₁ y₁ = D := by
    rw [hx₁_eq, hy₁_eq]
    have := treeDist_smul T hT hact.1 h.1 (h.1⁻¹ • x₀) (m.1 • y₀)
    rw [smul_inv_smul, ← mul_smul] at this
    exact this.symm.trans hdistD
  have hp_on_1 : p ∈ (treePath T hT x₁ y₁).support := by
    obtain ⟨u, hux, huy, huxy⟩ := exists_treeMedian T hT p x₁ y₁
    have hsp1 := treeDist_split T hT hux
    have hsp2 := treeDist_split T hT huy
    have hsp3 := treeDist_split T hT huxy
    have hd_px1 : treeDist T hT p x₁ = treeDist T hT p x₀ := by
      rw [hx₁_eq]
      have := treeDist_smul T hT hact.1 h.1⁻¹ p x₀
      have hi : h.1⁻¹ • p = p := by
        calc h.1⁻¹ • p = h.1⁻¹ • (h.1 • p) := by rw [h.2]
          _ = p := inv_smul_smul _ _
      rwa [hi] at this
    have hd_py1 : treeDist T hT p y₁ = treeDist T hT p y₀ := by
      rw [hy₁_eq]
      have := treeDist_smul T hT hact.1 m.1 p y₀
      rwa [m.2] at this
    have hsp0 := treeDist_split T hT hp_on
    rw [treeDist_symm T hT x₀ p] at hsp0
    rw [treeDist_symm T hT x₁ u] at hsp3
    change D = treeDist T hT p x₀ + treeDist T hT p y₀ at hsp0
    have hpu0 : treeDist T hT p u = 0 := by omega
    exact ((treeDist_eq_zero_iff T hT p u).mp hpu0) ▸ huxy
  -- Show `(a₁, b₁)` is a unique product in `A × B`!
  refine ⟨a₁, ha₁A, b₁, hb₁B, fun {a b} ha hb hab ↦ ?_⟩
  by_contra hnot_eq
  let r : Monoid.Coprod G H := a₁⁻¹ * a
  have hr_ne : r ≠ 1 := by
    intro h1
    have ha_e : a = a₁ := (inv_mul_eq_one.mp h1).symm
    have hb_e : b = b₁ := mul_left_cancel (ha_e ▸ hab)
    exact hnot_eq ⟨ha_e, hb_e⟩
  have ha_eq : a = a₁ * r := by dsimp only [r]; group
  have hb_eq : b = r⁻¹ * b₁ := by
    have : a₁ * (r * b) = a₁ * b₁ := by rw [← mul_assoc, ← ha_eq, hab]
    have := mul_left_cancel this
    calc b = r⁻¹ * (r * b) := by group
      _ = r⁻¹ * b₁ := by rw [this]
  have hd_r : treeDist T hT x₁ (r • y₁) ≤ D := by
    have := hmax (a, b₁) (Finset.mem_product.mpr ⟨ha, hb₁B⟩)
    have hsm : treeDist T hT (a⁻¹ • o) (b₁ • o) = treeDist T hT x₁ (r • y₁) := by
      have heq : a⁻¹ • o = r⁻¹ • x₁ := by dsimp only [x₁]; rw [ha_eq, mul_inv_rev, mul_smul]
      rw [heq]
      have hinv := treeDist_smul T hT hact.1 r (r⁻¹ • x₁) y₁
      rw [smul_inv_smul] at hinv
      exact hinv.symm
    rwa [← hsm]
  have hd_ri : treeDist T hT x₁ (r⁻¹ • y₁) ≤ D := by
    have := hmax (a₁, b) (Finset.mem_product.mpr ⟨ha₁A, hb⟩)
    simpa [x₁, y₁, hb_eq, mul_smul] using this
  obtain ⟨q, hq_on, hq_fix⟩ := exists_fixed_on_path_of_dist_le T hT hact r x₁ y₁
    (by rw [hd_x1y1]; exact hd_r) (by rw [hd_x1y1]; exact hd_ri)
  have hqp : q = p := by
    by_contra hne_qp
    have hlt_or_gt : treeDist T hT x₁ p < treeDist T hT x₁ q ∨
        treeDist T hT x₁ q < treeDist T hT x₁ p := by
      rcases lt_trichotomy (treeDist T hT x₁ p) (treeDist T hT x₁ q) with h1 | heq | h2
      · exact Or.inl h1
      · -- Two points on `[x₁, y₁]` at equal distance from `x₁` must coincide!
        exfalso
        obtain ⟨u, hup, huq, hupq⟩ := exists_treeMedian T hT x₁ p q
        have hsp_p := treeDist_split T hT hp_on_1
        have hsp_q := treeDist_split T hT hq_on
        have hsp_up := treeDist_split T hT hup
        have hsp_uq := treeDist_split T hT huq
        have hsp_pq := treeDist_split T hT hupq
        -- Both `p` and `q` lie on `[x₁, y₁]`, so `u` is one of them!
        have hsp_1 := SimpleGraph.Walk.take_spec (treePath T hT x₁ y₁) hp_on_1
        rw [← hsp_1, SimpleGraph.Walk.support_append, List.mem_append] at hq_on
        rcases hq_on with hl | hr_
        · have ht := treePath_unique T hT _ ((treePath_isPath T hT x₁ y₁).takeUntil hp_on_1)
          rw [ht] at hl
          have := treeDist_split T hT hl
          exact hne_qp ((treeDist_eq_zero_iff T hT q p).mp (by omega))
        · have hd := treePath_unique T hT _ ((treePath_isPath T hT x₁ y₁).dropUntil hp_on_1)
          have hcons : ((treePath T hT x₁ y₁).dropUntil p hp_on_1).support =
              p :: ((treePath T hT x₁ y₁).dropUntil p hp_on_1).support.tail :=
            walk_support_cons_tail T _
          have hm : q ∈ (treePath T hT p y₁).support := by
            rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr_
          have := treeDist_split T hT hm
          exact hne_qp ((treeDist_eq_zero_iff T hT p q).mp (by omega)).symm
      · exact Or.inr h2
    rcases hlt_or_gt with hp_lt_q | hq_lt_p
    · -- `p` closer to `x₁` than `q`: pick `m' ∈ Bp` with `m' ≠ m`.
      obtain ⟨m', hm'Bp, hm'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < Bp.card) m
      obtain ⟨⟨b₂, hb₂f⟩, _, hm'eq⟩ := Finset.mem_image.mp hm'Bp
      have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp hb₂f).1
      have hb₂_eq : b₂ = m'.1 * b₀ := by
        have : b₂ * b₀⁻¹ = m'.1 := congrArg Subtype.val hm'eq
        rw [← this]; group
      let s₂ : Monoid.Coprod G H := m'.1 * m.1⁻¹
      have hs₂_ne : s₂ ≠ 1 := fun h1 ↦ hm'_ne (Subtype.ext (mul_inv_eq_one.mp h1))
      have hs₂_fix : s₂ • p = p := by
        dsimp only [s₂]; rw [mul_smul]
        have hi : m.1⁻¹ • p = p := by
          calc m.1⁻¹ • p = m.1⁻¹ • (m.1 • p) := by rw [m.2]
            _ = p := inv_smul_smul _ _
        rw [hi, m'.2]
      have hgt := hfar x₁ y₁ p q s₂ r⁻¹ hp_on_1 hq_on hp_lt_q hs₂_ne hs₂_fix
        (inv_ne_one.mpr hr_ne) (by calc r⁻¹ • q = r⁻¹ • (r • q) := by rw [hq_fix]
          _ = q := inv_smul_smul _ _)
      have hle_max := hmax (a, b₂) (Finset.mem_product.mpr ⟨ha, hb₂B⟩)
      have heq_a : a⁻¹ • o = r⁻¹ • x₁ := by
        dsimp only [x₁]; rw [ha_eq, mul_inv_rev, mul_smul]
      have heq_b2 : b₂ • o = s₂ • y₁ := by
        dsimp only [s₂, y₁]; rw [hb₂_eq, hb₁_eq, ← mul_smul]
        congr 1; group
      rw [heq_a, heq_b2] at hle_max
      rw [hd_x1y1] at hgt
      exact not_lt_of_ge hle_max hgt
    · -- `q` closer to `x₁` than `p`: pick `h' ∈ Ap` with `h' ≠ h`.
      obtain ⟨h', hh'Ap, hh'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < Ap.card) h
      obtain ⟨⟨a₂, ha₂f⟩, _, hh'eq⟩ := Finset.mem_image.mp hh'Ap
      have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂f).1
      have ha₂_eq : a₂ = a₀ * h'.1 := by
        have : a₀⁻¹ * a₂ = h'.1 := congrArg Subtype.val hh'eq
        rw [← this]; group
      let s₁ : Monoid.Coprod G H := h'.1⁻¹ * h.1
      have hs₁_ne : s₁ ≠ 1 := fun h1 ↦ hh'_ne (Subtype.ext (inv_mul_eq_one.mp h1))
      have hs₁_fix : s₁ • p = p := by
        dsimp only [s₁]; rw [mul_smul, h.2]
        calc h'.1⁻¹ • p = h'.1⁻¹ • (h'.1 • p) := by rw [h'.2]
          _ = p := inv_smul_smul _ _
      have hgt := hfar x₁ y₁ q p r⁻¹ s₁ hq_on hp_on_1 hq_lt_p
        (inv_ne_one.mpr hr_ne) (by calc r⁻¹ • q = r⁻¹ • (r • q) := by rw [hq_fix]
          _ = q := inv_smul_smul _ _) hs₁_ne hs₁_fix
      have hle_max := hmax (a₂, b) (Finset.mem_product.mpr ⟨ha₂A, hb⟩)
      have heq_a2 : a₂⁻¹ • o = s₁ • x₁ := by
        dsimp only [s₁, x₁]; rw [ha₂_eq, ha₁_eq, mul_inv_rev, mul_inv_rev, ← mul_smul]
        congr 1; group
      have heq_b : b • o = r⁻¹ • y₁ := by dsimp only [y₁]; rw [hb_eq, mul_smul]
      rw [heq_a2, heq_b] at hle_max
      rw [hd_x1y1] at hgt
      exact not_lt_of_ge hle_max hgt
  -- Now `q = p`, so `r ∈ Hp`, contradicting uniqueness of `(h, m)` in `Ap × Bp`!
  subst hqp
  let rH : Hp := ⟨r, hq_fix⟩
  have hhr_mem : h * rH ∈ Ap := by
    have hf : a ∈ A.filter fun u ↦ a₀⁻¹ * u ∈ Hp := by
      refine Finset.mem_filter.mpr ⟨ha, ?_⟩
      have heq : a₀⁻¹ * a = (h * rH).1 := by rw [ha_eq, ha₁_eq]; change _ = h.1 * r; group
      rw [heq]; exact (h * rH).2
    refine Finset.mem_image.mpr ⟨⟨a, hf⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext; change a₀⁻¹ * a = h.1 * r; rw [ha_eq, ha₁_eq]; group
  have hrm_mem : rH⁻¹ * m ∈ Bp := by
    have hf : b ∈ B.filter fun v ↦ v * b₀⁻¹ ∈ Hp := by
      refine Finset.mem_filter.mpr ⟨hb, ?_⟩
      have heq : b * b₀⁻¹ = (rH⁻¹ * m).1 := by rw [hb_eq, hb₁_eq]; change _ = r⁻¹ * m.1; group
      rw [heq]; exact (rH⁻¹ * m).2
    refine Finset.mem_image.mpr ⟨⟨b, hf⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext; change b * b₀⁻¹ = r⁻¹ * m.1; rw [hb_eq, hb₁_eq]; group
  have hprod_eq : (h * rH) * (rH⁻¹ * m) = h * m := by group
  have heq_pair := hum hhr_mem hrm_mem hprod_eq
  have hr1 : rH = 1 := mul_left_cancel (heq_pair.1.trans (mul_one h).symm)
  exact hr_ne (congrArg Subtype.val hr1)

end FreeProduct


end CubeUP.WeaklyDiffuse
