/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Collision.Units
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Diffuseness of Free Groups and the Free-Ball Girth Unit-Exclusion Theorem

Reusing `Collision.Diffuse` from `Collision`, we prove:

* `Units.freeGroup_diffuse`: every free group `FreeGroup α` is diffuse, hence satisfies
  `UniqueProds` and `TwoUniqueProds`.
* `Units.no_unit_of_free_ball_inj`: if a homomorphism `φ : FreeGroup α →* G` is injective on
  reduced words of length at most `2 * r`, then over every nontrivial semiring `R` without zero
  divisors, `MonoidAlgebra R G` has no nontrivial unit with both supports inside `φ '' B(r)`.
-/

@[expose] public section

namespace Units

open FreeGroup MonoidAlgebra

section FreeGroupDiffuse

variable {α : Type*}

private def cancels (x y : α × Bool) : Prop :=
  x.1 = y.1 ∧ x.2 = !y.2

private lemma cancels_symm {x y : α × Bool} (h : cancels x y) : cancels y x :=
  ⟨h.1.symm, by cases hx : x.2 <;> cases hy : y.2 <;> simp_all [cancels]⟩

private def invLit (x : α × Bool) : α × Bool := (x.1, !x.2)

private lemma invLit_invLit (x : α × Bool) : invLit (invLit x) = x := by
  rcases x with ⟨a, b⟩; cases b <;> rfl

private lemma cancels_iff_eq_invLit {x y : α × Bool} : cancels x y ↔ x = invLit y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases b <;> cases d <;> simp [cancels, invLit]

private lemma invRev_cons_eq (x : α × Bool) (xs : List (α × Bool)) :
    invRev (x :: xs) = invRev xs ++ [invLit x] := by
  simp [invRev, invLit]

private lemma invRev_append_eq (w₁ w₂ : List (α × Bool)) :
    invRev (w₁ ++ w₂) = invRev w₂ ++ invRev w₁ := by
  simp [invRev]

private lemma getLast?_invRev {w : List (α × Bool)} {a : α × Bool} :
    (invRev w).getLast? = some a ↔ w.head? = some (invLit a) := by
  rw [invRev, List.getLast?_reverse, List.head?_map]
  cases w.head? with
  | none => simp
  | some b =>
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a2 <;> cases b2 <;> simp [invLit]

private lemma longest_common_prefix :
    ∀ (p v : List (α × Bool)),
      ∃ q p' r : List (α × Bool),
        p = q ++ p' ∧ v = q ++ r ∧
        (∀ a b, p'.head? = some a → r.head? = some b → a ≠ b)
  | [], v => ⟨[], [], v, rfl, rfl, fun _ _ ha _ => by simp at ha⟩
  | p, [] => ⟨[], p, [], rfl, rfl, fun _ _ _ hb => by simp at hb⟩
  | x :: ps, y :: vs => by
    classical
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨q, p', r, hp, hv, hne⟩ := longest_common_prefix ps vs
      exact ⟨x :: q, p', r, by simp [hp], by simp [hv], hne⟩
    · exact ⟨[], x :: ps, y :: vs, rfl, rfl, fun a b ha hb => by
        have hax : x = a := Option.some.inj ha
        have hby : y = b := Option.some.inj hb
        subst hax; subst hby; exact hxy⟩

section WithDecidableEq

variable [DecidableEq α]

private lemma length_reduce_le (w : List (α × Bool)) : (reduce w).length ≤ w.length := by
  induction w with
  | nil => simp [reduce]
  | cons x xs ih =>
    rw [reduce.cons]
    cases hr : reduce xs with
    | nil => simp
    | cons y ys =>
      rw [hr] at ih
      dsimp only
      split_ifs <;> simp at ih ⊢ <;> omega

private lemma reduce_cons_of_no_cancel {x : α × Bool} {xs : List (α × Bool)}
    (hxs : reduce xs = xs)
    (hnc : ∀ y, xs.head? = some y → ¬ cancels x y) :
    reduce (x :: xs) = x :: xs := by
  rw [reduce.cons, hxs]
  cases xs with
  | nil => rfl
  | cons y ys =>
    have h := hnc y rfl
    simp only [cancels] at h
    dsimp only
    exact ite_eq_right h

private lemma reduce_tail_of_cons {x : α × Bool} {xs : List (α × Bool)}
    (h : reduce (x :: xs) = x :: xs) :
    reduce xs = xs ∧ (∀ y, xs.head? = some y → ¬ cancels x y) := by
  have h1 := h
  rw [reduce.cons] at h1
  have hle := length_reduce_le xs
  cases hr : reduce xs with
  | nil =>
    rw [hr] at h1
    dsimp only at h1
    injection h1 with _ hxs
    exact ⟨hxs, by rw [← hxs]; simp⟩
  | cons y ys =>
    rw [hr] at h1 hle
    dsimp only at h1
    split_ifs at h1 with hc
    · have hlen := congrArg List.length h1
      simp at hlen hle
      omega
    · injection h1 with _ hxs
      refine ⟨hxs, ?_⟩
      intro z hz
      rw [← hxs] at hz
      have hyz : y = z := Option.some.inj hz
      subst hyz
      exact hc

private lemma reduce_append_of_no_cancel {w₁ w₂ : List (α × Bool)}
    (h₁ : reduce w₁ = w₁) (h₂ : reduce w₂ = w₂)
    (hadj : ∀ a b, w₁.getLast? = some a → w₂.head? = some b → ¬ cancels a b) :
    reduce (w₁ ++ w₂) = w₁ ++ w₂ := by
  induction w₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    have ⟨hxs, hncx⟩ := reduce_tail_of_cons h₁
    cases xs with
    | nil =>
      exact reduce_cons_of_no_cancel h₂ (fun b hb => hadj x b rfl hb)
    | cons y ys =>
      have hsub := ih hxs (fun a b ha hb => hadj a b (by rwa [List.getLast?_cons_cons]) hb)
      exact reduce_cons_of_no_cancel hsub (fun b hb => by
        have hby : y = b := Option.some.inj hb
        subst hby
        exact hncx y rfl)

private lemma reduce_left_of_append {w₁ w₂ : List (α × Bool)}
    (h : reduce (w₁ ++ w₂) = w₁ ++ w₂) :
    reduce w₁ = w₁ ∧ reduce w₂ = w₂ ∧
    (∀ a b, w₁.getLast? = some a → w₂.head? = some b → ¬ cancels a b) := by
  induction w₁ with
  | nil => exact ⟨rfl, h, fun _ _ ha _ => by simp at ha⟩
  | cons x xs ih =>
    have ⟨htail, hncx⟩ := reduce_tail_of_cons h
    have ⟨hxs, hw₂, hadj⟩ := ih htail
    cases xs with
    | nil =>
      refine ⟨rfl, hw₂, fun a b ha hb => ?_⟩
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      exact hncx b (by simpa using hb)
    | cons y ys =>
      refine ⟨reduce_cons_of_no_cancel hxs (fun z hz => by
        simp only [List.head?_cons, Option.some.injEq] at hz; subst hz
        exact hncx y rfl), hw₂, fun a b ha hb => hadj a b (by simpa using ha) hb⟩

private lemma cyclic_decomp :
    ∀ (n : ℕ) (u : List (α × Bool)), u.length = n → reduce u = u → u ≠ [] →
      ∃ p c : List (α × Bool),
        u = p ++ c ++ invRev p ∧ c ≠ [] ∧
        (∀ a b, c.head? = some a → c.getLast? = some b → ¬ cancels a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hlen hred hne
    cases hu : u with
    | nil => exact (hne hu).elim
    | cons x xs =>
      cases hxs : xs.reverse with
      | nil =>
        have : xs = [] := List.reverse_eq_nil_iff.mp hxs
        subst this
        refine ⟨[], [x], by simp [invRev], by simp, fun a b ha hb => ?_⟩
        have hax : x = a := Option.some.inj ha
        have hbx : x = b := Option.some.inj hb
        subst hax; subst hbx
        intro ⟨_, h2⟩; cases hx : x.2 <;> simp [hx] at h2
      | cons y yr =>
        have hxs_eq : xs = yr.reverse ++ [y] := by
          have := congrArg List.reverse hxs
          simpa using this
        have hu_eq : u = x :: (yr.reverse ++ [y]) := by rw [hu, hxs_eq]
        by_cases hc : cancels x y
        · have hy_eq : y = invLit x := cancels_iff_eq_invLit.mp (cancels_symm hc)
          have hmid_ne : yr.reverse ≠ [] := by
            intro h0
            rw [hu_eq, h0, List.nil_append, hy_eq] at hred
            have ⟨_, hnc⟩ := reduce_tail_of_cons hred
            exact hnc (invLit x) rfl (cancels_iff_eq_invLit.mpr (invLit_invLit x).symm)
          have hmid_red : reduce yr.reverse = yr.reverse := by
            rw [hu_eq] at hred
            have ⟨h1, _⟩ := reduce_tail_of_cons hred
            exact (reduce_left_of_append h1).1
          have hmid_len : yr.reverse.length < n := by
            rw [hu_eq] at hlen; simp only [List.length_cons, List.length_append] at hlen; omega
          obtain ⟨p, c, hpc, hcne, hcyc⟩ :=
            ih yr.reverse.length hmid_len yr.reverse rfl hmid_red hmid_ne
          refine ⟨x :: p, c, ?_, hcne, hcyc⟩
          rw [← hu, hu_eq, hpc, hy_eq, invRev_cons_eq]
          simp [List.append_assoc]
        · refine ⟨[], u, ?_, hne, fun a b ha hb => ?_⟩
          · rw [← hu]; simp [invRev]
          · rw [hu_eq] at ha hb
            simp only [List.head?_cons, Option.some.injEq] at ha
            have hb' : b = y := by
              have : (x :: (yr.reverse ++ [y])).getLast? = some y := by
                rw [show x :: (yr.reverse ++ [y]) = (x :: yr.reverse) ++ [y] from rfl,
                  List.getLast?_append_of_ne_nil _ (by simp)]
                rfl
              rw [this] at hb; exact (Option.some.inj hb).symm
            subst ha; subst hb'
            exact hc

private lemma freeGroup_max_mul_len_gt (g a : FreeGroup α) (hg : g ≠ 1) :
    a.toWord.length < (g * a).toWord.length ∨ a.toWord.length < (g⁻¹ * a).toWord.length := by
  set u := g.toWord
  set v := a.toWord
  have hu_red : reduce u = u := reduce_toWord g
  have hv_red : reduce v = v := reduce_toWord a
  have hu_ne : u ≠ [] := fun h => hg (toWord_eq_nil_iff.mp h)
  obtain ⟨p, c, hu_eq, hc_ne, hcyc⟩ := cyclic_decomp u.length u rfl hu_red hu_ne
  have hu_red' : reduce (p ++ c ++ invRev p) = p ++ c ++ invRev p := hu_eq ▸ hu_red
  have ⟨hpc_red, _, _⟩ := reduce_left_of_append hu_red'
  have ⟨hp_red, _, _⟩ := reduce_left_of_append hpc_red
  have huinv_eq : invRev u = p ++ invRev c ++ invRev p := by
    rw [hu_eq, invRev_append_eq, invRev_append_eq, invRev_invRev, List.append_assoc]
  have huinv_red : reduce (p ++ invRev c ++ invRev p) = p ++ invRev c ++ invRev p := by
    rw [← huinv_eq, reduce_invRev, hu_red]
  have ⟨hpcinv_red, _, _⟩ := reduce_left_of_append huinv_red
  obtain ⟨q, p', r, hp_eq, hv_eq, hdiff⟩ := longest_common_prefix p v
  have hv_red' : reduce (q ++ r) = q ++ r := hv_eq ▸ hv_red
  have ⟨_, hr_red, _⟩ := reduce_left_of_append hv_red'
  have hga_word : (g * a).toWord = reduce (p ++ c ++ invRev p' ++ r) := by
    rw [toWord_mul]
    change reduce (u ++ v) = _
    rw [hu_eq, hv_eq]
    have hpinv : invRev p = invRev p' ++ invRev q := by rw [hp_eq, invRev_append_eq]
    rw [hpinv]
    have hassoc : p ++ c ++ (invRev p' ++ invRev q) ++ (q ++ r) =
        (p ++ c ++ invRev p') ++ (invRev q ++ q) ++ r := by simp [List.append_assoc]
    calc reduce (p ++ c ++ (invRev p' ++ invRev q) ++ (q ++ r))
      _ = reduce ((p ++ c ++ invRev p') ++ (invRev q ++ q) ++ r) := by rw [hassoc]
      _ = reduce (reduce ((p ++ c ++ invRev p') ++ (invRev q ++ q)) ++ reduce r) :=
          reduce_append_reduce_reduce.symm
      _ = reduce (reduce (reduce (p ++ c ++ invRev p') ++ reduce (invRev q ++ q)) ++ reduce r) :=
          congrArg (fun x => reduce (x ++ reduce r)) reduce_append_reduce_reduce.symm
      _ = reduce (reduce (p ++ c ++ invRev p') ++ reduce r) := by
          rw [reduce_invRev_left_cancel, List.append_nil, reduce.idem]
      _ = reduce (p ++ c ++ invRev p' ++ r) := reduce_append_reduce_reduce
  have hginva_word : (g⁻¹ * a).toWord = reduce (p ++ invRev c ++ invRev p' ++ r) := by
    rw [toWord_mul, toWord_inv]
    change reduce (invRev u ++ v) = _
    rw [huinv_eq, hv_eq]
    have hpinv : invRev p = invRev p' ++ invRev q := by rw [hp_eq, invRev_append_eq]
    rw [hpinv]
    have hassoc : p ++ invRev c ++ (invRev p' ++ invRev q) ++ (q ++ r) =
        (p ++ invRev c ++ invRev p') ++ (invRev q ++ q) ++ r := by simp [List.append_assoc]
    calc reduce (p ++ invRev c ++ (invRev p' ++ invRev q) ++ (q ++ r))
      _ = reduce ((p ++ invRev c ++ invRev p') ++ (invRev q ++ q) ++ r) := by rw [hassoc]
      _ = reduce (reduce ((p ++ invRev c ++ invRev p') ++ (invRev q ++ q)) ++ reduce r) :=
          reduce_append_reduce_reduce.symm
      _ = reduce (reduce (reduce (p ++ invRev c ++ invRev p') ++
            reduce (invRev q ++ q)) ++ reduce r) :=
          congrArg (fun x => reduce (x ++ reduce r)) reduce_append_reduce_reduce.symm
      _ = reduce (reduce (p ++ invRev c ++ invRev p') ++ reduce r) := by
          rw [reduce_invRev_left_cancel, List.append_nil, reduce.idem]
      _ = reduce (p ++ invRev c ++ invRev p' ++ r) := reduce_append_reduce_reduce
  cases hp' : p' with
  | cons x xs =>
    left
    have hpc_p' : reduce (p ++ c ++ invRev p') = p ++ c ++ invRev p' := by
      have hpinv : invRev p = invRev p' ++ invRev q := by rw [hp_eq, invRev_append_eq]
      rw [hpinv, ← List.append_assoc] at hu_red'
      exact (reduce_left_of_append hu_red').1
    have hno_seam : ∀ a' b', (p ++ c ++ invRev p').getLast? = some a' → r.head? = some b' →
        ¬ cancels a' b' := by
      intro a' b' ha' hb'
      have hpinv_ne : invRev p' ≠ [] := by rw [hp', invRev_cons_eq]; simp
      rw [List.getLast?_append_of_ne_nil _ hpinv_ne] at ha'
      have hheadp' : p'.head? = some (invLit a') := getLast?_invRev.mp ha'
      intro hcan
      have : invLit a' = b' := by
        have := cancels_iff_eq_invLit.mp (cancels_symm hcan)
        exact this.symm
      exact hdiff (invLit a') b' hheadp' hb' this
    have hfull := reduce_append_of_no_cancel hpc_p' hr_red hno_seam
    rw [hga_word, hfull, hv_eq, hp_eq, hp']
    have hclen : 0 < c.length := List.length_pos_of_ne_nil hc_ne
    simp [invRev]
    omega
  | nil =>
    have hpq : p = q := by simpa [hp'] using hp_eq
    have hnil : invRev ([] : List (α × Bool)) = [] := rfl
    rw [hp', hnil, List.append_nil] at hga_word hginva_word
    cases hr : r with
    | nil =>
      left
      rw [hga_word, hr, List.append_nil, hpc_red, hv_eq, ← hpq, hr, List.append_nil]
      have hclen : 0 < c.length := List.length_pos_of_ne_nil hc_ne
      simp; omega
    | cons y ys =>
      have hclast : ∃ l, c.getLast? = some l :=
        Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hc_ne)
      obtain ⟨l, hl⟩ := hclast
      by_cases hcan : cancels l y
      · right
        have hno_seam : ∀ a' b', (p ++ invRev c).getLast? = some a' → (y :: ys).head? = some b' →
            ¬ cancels a' b' := by
          intro a' b' ha' hb'
          simp only [List.head?_cons, Option.some.injEq] at hb'
          subst hb'
          have hcinv_ne : invRev c ≠ [] := by simp [invRev, hc_ne]
          rw [List.getLast?_append_of_ne_nil _ hcinv_ne] at ha'
          have hchead : c.head? = some (invLit a') := getLast?_invRev.mp ha'
          intro hcan'
          have ha'_eq : invLit a' = y := (cancels_iff_eq_invLit.mp (cancels_symm hcan')).symm
          rw [ha'_eq] at hchead
          exact hcyc y l hchead hl (cancels_symm hcan)
        have hfull := reduce_append_of_no_cancel hpcinv_red (hr ▸ hr_red) hno_seam
        rw [hginva_word, hr, hfull, hv_eq, ← hpq, hr]
        have hclen : 0 < c.length := List.length_pos_of_ne_nil hc_ne
        simp [invRev]; omega
      · left
        have hno_seam : ∀ a' b', (p ++ c).getLast? = some a' → (y :: ys).head? = some b' →
            ¬ cancels a' b' := by
          intro a' b' ha' hb'
          simp only [List.head?_cons, Option.some.injEq] at hb'
          subst hb'
          rw [List.getLast?_append_of_ne_nil _ hc_ne, hl] at ha'
          injection ha' with h
          subst h
          exact hcan
        have hfull := reduce_append_of_no_cancel hpc_red (hr ▸ hr_red) hno_seam
        rw [hga_word, hr, hfull, hv_eq, ← hpq, hr]
        have hclen : 0 < c.length := List.length_pos_of_ne_nil hc_ne
        simp; omega

end WithDecidableEq

/-- Every free group `FreeGroup α` is diffuse (`Collision.Diffuse`). -/
instance freeGroup_diffuse : Collision.Diffuse (FreeGroup α) where
  exists_isExtremal A hA := by
    classical
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun x => x.toWord.length) hA
    refine ⟨a, ha, fun g hg => ?_⟩
    rcases freeGroup_max_mul_len_gt g a hg with h1 | h2
    · left; intro hmem; have := hmax (g * a) hmem; omega
    · right; intro hmem; have := hmax (g⁻¹ * a) hmem; omega

/-- Every free group `FreeGroup α` has the unique product property (`UniqueProds`). -/
instance freeGroup_uniqueProds : UniqueProds (FreeGroup α) :=
  Collision.Diffuse.toUniqueProds

/-- **Free-Ball Girth Unit-Exclusion Theorem.**
If a group homomorphism `φ : FreeGroup α →* G` is injective on reduced words of length at most
`2 * r`, then for every nontrivial semiring `R` without zero divisors, `MonoidAlgebra R G` has no
nontrivial unit with both supports inside `φ '' B(r)`. -/
theorem no_unit_of_free_ball_inj {R G : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [DecidableEq α] [Group G] (φ : FreeGroup α →* G) (r : ℕ)
    (hinj : Set.InjOn φ { w : FreeGroup α | w.toWord.length ≤ 2 * r }) :
    ∀ u : (MonoidAlgebra R G)ˣ,
      (∀ g ∈ (u : MonoidAlgebra R G).coeff.support,
        ∃ w : FreeGroup α, w.toWord.length ≤ r ∧ φ w = g) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support,
        ∃ w : FreeGroup α, w.toWord.length ≤ r ∧ φ w = g) →
      (u : MonoidAlgebra R G).coeff.support.card = 1 := by
  classical
  intro u hA hB
  set x : MonoidAlgebra R G := (u : MonoidAlgebra R G)
  set y : MonoidAlgebra R G := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)
  have hxy : x * y = 1 := u.mul_inv
  have hx0 : x ≠ 0 := u.ne_zero
  have hy0 : y ≠ 0 := (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero
  have hAx : x.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => hx0 (coeff_injective (h0.trans coeff_zero.symm))
  have hAy : y.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => hy0 (coeff_injective (h0.trans coeff_zero.symm))
  by_contra hne1
  have hcardx : 0 < x.coeff.support.card := Finset.card_pos.mpr hAx
  have hcardy : 0 < y.coeff.support.card := Finset.card_pos.mpr hAy
  choose liftA hliftA_len hliftA_eq using hA
  choose liftB hliftB_len hliftB_eq using hB
  let A' : Finset (FreeGroup α) := x.coeff.support.attach.image (fun p => liftA p.1 p.2)
  let B' : Finset (FreeGroup α) := y.coeff.support.attach.image (fun p => liftB p.1 p.2)
  have hA'_card : A'.card = x.coeff.support.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
      apply Subtype.ext
      change a₁ = a₂
      rw [← hliftA_eq a₁ ha₁, ← hliftA_eq a₂ ha₂]
      exact congrArg φ heq
  have hB'_card : B'.card = y.coeff.support.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
      apply Subtype.ext
      change b₁ = b₂
      rw [← hliftB_eq b₁ hb₁, ← hliftB_eq b₂ hb₂]
      exact congrArg φ heq
  have hbig : 1 < A'.card * B'.card := by
    rw [hA'_card, hB'_card, Nat.one_lt_mul_iff]
    exact ⟨hcardx, hcardy, Or.inl (by omega)⟩
  have h2 : TwoUniqueProds (FreeGroup α) := UniqueProds.toTwoUniqueProds_of_group
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hu₁, hu₂⟩ := h2.uniqueMul_of_one_lt_card hbig
  have hlen_prod : ∀ w₁ ∈ A', ∀ w₂ ∈ B', (w₁ * w₂).toWord.length ≤ 2 * r := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hw₂
    dsimp only
    have hsub := toWord_mul_sublist (liftA a ha) (liftB b hb)
    have hle := hsub.length_le
    rw [List.length_append] at hle
    have := hliftA_len a ha
    have := hliftB_len b hb
    omega
  have hforced : ∀ p ∈ A' ×ˢ B', UniqueMul A' B' p.1 p.2 → φ (p.1 * p.2) = 1 := by
    intro p hp huniq
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hp
    obtain ⟨⟨a, ha⟩, _, hp1⟩ := Finset.mem_image.mp hw₁
    obtain ⟨⟨b, hb⟩, _, hp2⟩ := Finset.mem_image.mp hw₂
    have hφ1 : φ p.1 = a := by rw [← hp1]; exact hliftA_eq a ha
    have hφ2 : φ p.2 = b := by rw [← hp2]; exact hliftB_eq b hb
    have huniqG : UniqueMul x.coeff.support y.coeff.support a b := by
      intro a' b' ha' hb' heq
      have hw₁' : liftA a' ha' ∈ A' := Finset.mem_image.mpr ⟨⟨a', ha'⟩, Finset.mem_attach _ _, rfl⟩
      have hw₂' : liftB b' hb' ∈ B' := Finset.mem_image.mpr ⟨⟨b', hb'⟩, Finset.mem_attach _ _, rfl⟩
      have hφeq : φ (liftA a' ha' * liftB b' hb') = φ (p.1 * p.2) := by
        rw [_root_.map_mul, _root_.map_mul, hliftA_eq a' ha', hliftB_eq b' hb', hφ1, hφ2, heq]
      have hprod_eq : liftA a' ha' * liftB b' hb' = p.1 * p.2 :=
        hinj (hlen_prod _ hw₁' _ hw₂') (hlen_prod _ hw₁ _ hw₂) hφeq
      obtain ⟨h1, h2⟩ := huniq hw₁' hw₂' hprod_eq
      exact ⟨by rw [← hliftA_eq a' ha', h1, hφ1], by rw [← hliftB_eq b' hb', h2, hφ2]⟩
    have hcoeff := coeff_mul_mul_of_uniqueMul huniqG
    have hnz : x.coeff a * y.coeff b ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    have hab1 : a * b = 1 := by
      by_contra hne
      rw [hxy, one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hcoeff
      exact hnz hcoeff.symm
    rw [_root_.map_mul, hφ1, hφ2, hab1]
  have heq_φ : φ (p₂.1 * p₂.2) = φ (p₁.1 * p₁.2) :=
    (hforced p₂ hp₂ hu₂).trans (hforced p₁ hp₁ hu₁).symm
  obtain ⟨hp₁1, hp₁2⟩ := Finset.mem_product.mp hp₁
  obtain ⟨hp₂1, hp₂2⟩ := Finset.mem_product.mp hp₂
  have heq : p₂.1 * p₂.2 = p₁.1 * p₁.2 :=
    hinj (hlen_prod _ hp₂1 _ hp₂2) (hlen_prod _ hp₁1 _ hp₁2) heq_φ
  obtain ⟨h1, h2⟩ := hu₁ hp₂1 hp₂2 heq
  exact hpne (Prod.ext h1.symm h2.symm)

end FreeGroupDiffuse

end Units
