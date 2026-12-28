/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI

/-!
# Reduced-word normal forms and ping-pong for binary free products

Connects Mathlib's binary free product `Monoid.Coprod G H` to `Monoid.CoprodI` and its reduced-word
normal form `Monoid.CoprodI.Word`, giving:

* `Z2Z.CoprodWord.coprodEquivCoprodI`: canonical `MulEquiv` to the `Bool`-indexed coproduct.
* `Z2Z.CoprodWord.pingPong_injective`: the Klein ping-pong criterion for injectivity of a
  homomorphism `Monoid.Coprod G H →* K`.
* Non-triviality lemmas for alternating reduced words used in universal obstructions.
-/

@[expose] public section

namespace Z2Z.CoprodWord

universe u

open Monoid

/-- The `Bool`-indexed family sending `true ↦ G` and `false ↦ H` (same universe). -/
@[reducible]
def BoolFamily (G H : Type u) : Bool → Type u
  | true => G
  | false => H

instance instGroupBoolFamily (G H : Type u) [Group G] [Group H] :
    ∀ b : Bool, Group (BoolFamily G H b)
  | true => inferInstanceAs (Group G)
  | false => inferInstanceAs (Group H)

/-- Canonical isomorphism `Monoid.Coprod G H ≃* Monoid.CoprodI (BoolFamily G H)`. -/
def coprodEquivCoprodI (G H : Type u) [Group G] [Group H] :
    Monoid.Coprod G H ≃* Monoid.CoprodI (BoolFamily G H) :=
  let toF : Monoid.Coprod G H →* Monoid.CoprodI (BoolFamily G H) :=
    Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := BoolFamily G H) (i := true))
      (Monoid.CoprodI.of (M := BoolFamily G H) (i := false))
  let invF : Monoid.CoprodI (BoolFamily G H) →* Monoid.Coprod G H :=
    Monoid.CoprodI.lift fun b => match b with
      | true => Monoid.Coprod.inl
      | false => Monoid.Coprod.inr
  { toFun := toF
    invFun := invF
    left_inv := fun x => by
      have h : invF.comp toF = MonoidHom.id _ := by
        apply Monoid.Coprod.hom_ext <;> ext y <;> simp [toF, invF]
      exact DFunLike.congr_fun h x
    right_inv := fun x => by
      have h : toF.comp invF = MonoidHom.id _ := by
        apply Monoid.CoprodI.ext_hom
        intro b; cases b <;> ext y <;> simp [toF, invF]
      exact DFunLike.congr_fun h x
    map_mul' := toF.map_mul' }

@[simp]
lemma coprodEquivCoprodI_inl {G H : Type u} [Group G] [Group H] (g : G) :
    coprodEquivCoprodI G H (Monoid.Coprod.inl g) =
      Monoid.CoprodI.of (M := BoolFamily G H) (i := true) g :=
  rfl

@[simp]
lemma coprodEquivCoprodI_inr {G H : Type u} [Group G] [Group H] (h : H) :
    coprodEquivCoprodI G H (Monoid.Coprod.inr h) =
      Monoid.CoprodI.of (M := BoolFamily G H) (i := false) h :=
  rfl

lemma coprodEquivCoprodI_symm_of_true {G H : Type u} [Group G] [Group H] (g : G) :
    (coprodEquivCoprodI G H).symm (Monoid.CoprodI.of (M := BoolFamily G H) (i := true) g) =
      Monoid.Coprod.inl g := by
  apply (coprodEquivCoprodI G H).injective
  simp

lemma coprodEquivCoprodI_symm_of_false {G H : Type u} [Group G] [Group H] (h : H) :
    (coprodEquivCoprodI G H).symm (Monoid.CoprodI.of (M := BoolFamily G H) (i := false) h) =
      Monoid.Coprod.inr h := by
  apply (coprodEquivCoprodI G H).injective
  simp

/-- Convert an element of `Monoid.Coprod G H` to its unique reduced word. -/
noncomputable def toWord {G H : Type u} [Group G] [Group H] (x : Monoid.Coprod G H) :
    Monoid.CoprodI.Word (BoolFamily G H) :=
  letI : ∀ b : Bool, DecidableEq (BoolFamily G H b) := fun _ => Classical.decEq _
  Monoid.CoprodI.Word.equiv (coprodEquivCoprodI G H x)

/-- Evaluate a reduced word back to `Monoid.Coprod G H`. -/
def ofWord {G H : Type u} [Group G] [Group H] (w : Monoid.CoprodI.Word (BoolFamily G H)) :
    Monoid.Coprod G H :=
  (coprodEquivCoprodI G H).symm w.prod

lemma ofWord_toWord {G H : Type u} [Group G] [Group H] (x : Monoid.Coprod G H) :
    ofWord (toWord x) = x := by
  dsimp only [ofWord, toWord]
  letI : ∀ b : Bool, DecidableEq (BoolFamily G H b) := fun _ => Classical.decEq _
  change (coprodEquivCoprodI G H).symm
    (Monoid.CoprodI.Word.equiv.symm (Monoid.CoprodI.Word.equiv (coprodEquivCoprodI G H x))) = x
  rw [Equiv.symm_apply_apply, MulEquiv.symm_apply_apply]

lemma toWord_ofWord {G H : Type u} [Group G] [Group H]
    (w : Monoid.CoprodI.Word (BoolFamily G H)) :
    toWord (ofWord w) = w := by
  dsimp only [ofWord, toWord]
  rw [MulEquiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ w

lemma toWord_eq_empty_iff {G H : Type u} [Group G] [Group H] {x : Monoid.Coprod G H} :
    toWord x = Monoid.CoprodI.Word.empty ↔ x = 1 := by
  constructor
  · intro h
    have hx := congrArg ofWord h
    rw [ofWord_toWord] at hx
    simpa [ofWord, Monoid.CoprodI.Word.prod_empty] using hx
  · rintro rfl
    have h := toWord_ofWord (G := G) (H := H) Monoid.CoprodI.Word.empty
    simpa [ofWord, Monoid.CoprodI.Word.prod_empty] using h

lemma ofWord_ne_one_of_toList_ne_nil {G H : Type u} [Group G] [Group H]
    (w : Monoid.CoprodI.Word (BoolFamily G H)) (hne : w.toList ≠ []) :
    ofWord w ≠ 1 := by
  intro h1
  have h2 := toWord_eq_empty_iff.mpr h1
  rw [toWord_ofWord] at h2
  exact hne (by simpa [Monoid.CoprodI.Word.empty] using congrArg Monoid.CoprodI.Word.toList h2)

lemma map_ofWord_cons_true {G H : Type u} {K : Type*} [Group G] [Group H] [Group K]
    (f : Monoid.Coprod G H →* K) (g : G) (w : Monoid.CoprodI.Word (BoolFamily G H))
    (hw : w.fstIdx ≠ some true) (hg : g ≠ 1) :
    f (ofWord (Monoid.CoprodI.Word.cons (i := true) g w hw hg)) =
      f (Monoid.Coprod.inl g) * f (ofWord w) := by
  simp only [ofWord, Monoid.CoprodI.Word.prod_cons, map_mul]
  rw [coprodEquivCoprodI_symm_of_true]

lemma map_ofWord_cons_false {G H : Type u} {K : Type*} [Group G] [Group H] [Group K]
    (f : Monoid.Coprod G H →* K) (h : H) (w : Monoid.CoprodI.Word (BoolFamily G H))
    (hw : w.fstIdx ≠ some false) (hh : h ≠ 1) :
    f (ofWord (Monoid.CoprodI.Word.cons (i := false) h w hw hh)) =
      f (Monoid.Coprod.inr h) * f (ofWord w) := by
  simp only [ofWord, Monoid.CoprodI.Word.prod_cons, map_mul]
  rw [coprodEquivCoprodI_symm_of_false]

/-- Any non-empty alternating list of nontrivial letters in `G` and `H` evaluates to a nontrivial
element of `Monoid.Coprod G H`. -/
lemma prod_ne_one_of_alternating {G H : Type u} [Group G] [Group H]
    (l : List (Σ b : Bool, BoolFamily G H b))
    (hne : l ≠ [])
    (hne1 : ∀ x ∈ l, x.2 ≠ 1)
    (hchain : l.IsChain (fun a b => a.1 ≠ b.1)) :
    (l.map fun x => match x with
      | ⟨true, g⟩ => Monoid.Coprod.inl g
      | ⟨false, h⟩ => Monoid.Coprod.inr h).prod ≠ 1 := by
  let w : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l, hne1, hchain⟩
  have hof : ofWord w = (l.map fun x => match x with
      | ⟨true, g⟩ => Monoid.Coprod.inl g
      | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
    apply (coprodEquivCoprodI G H).injective
    simp only [ofWord, Monoid.CoprodI.Word.prod, map_list_prod,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    rcases x with ⟨b, m⟩
    cases b <;> simp
  rw [← hof]
  exact ofWord_ne_one_of_toList_ne_nil w hne

/-- In `Monoid.Coprod G H`, `inl u` and `inr r` do not commute when `u ≠ 1` and `r ≠ 1`. -/
lemma inl_mul_inr_ne_inr_mul_inl {G H : Type u} [Group G] [Group H]
    {u : G} {r : H} (hu : u ≠ 1) (hr : r ≠ 1) :
    Monoid.Coprod.inl u * Monoid.Coprod.inr r ≠
      Monoid.Coprod.inr r * Monoid.Coprod.inl u := by
  intro h
  have h1 : Monoid.Coprod.inl u * Monoid.Coprod.inr r *
      Monoid.Coprod.inl u⁻¹ * Monoid.Coprod.inr r⁻¹ = 1 := by
    calc Monoid.Coprod.inl u * Monoid.Coprod.inr r *
          Monoid.Coprod.inl u⁻¹ * Monoid.Coprod.inr r⁻¹
        = (Monoid.Coprod.inr r * Monoid.Coprod.inl u) *
          Monoid.Coprod.inl u⁻¹ * Monoid.Coprod.inr r⁻¹ := by rw [h]
      _ = Monoid.Coprod.inr r * (Monoid.Coprod.inl u * Monoid.Coprod.inl u⁻¹) *
          Monoid.Coprod.inr r⁻¹ := by simp only [mul_assoc]
      _ = Monoid.Coprod.inr r * Monoid.Coprod.inr r⁻¹ := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let l : List (Σ b : Bool, BoolFamily G H b) :=
    [⟨true, u⟩, ⟨false, r⟩, ⟨true, u⁻¹⟩, ⟨false, r⁻¹⟩]
  have hne := prod_ne_one_of_alternating l (by simp [l])
    (by
      intro x hx
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hu
      · exact hr
      · exact inv_ne_one.mpr hu
      · exact inv_ne_one.mpr hr)
    (by simp [l])
  apply hne
  simpa [l, mul_assoc] using h1

/-- In `Monoid.Coprod G H`, `[inl u, inr r * inl v * (inr r)⁻¹] ≠ 1` whenever `u ≠ 1`, `v ≠ 1`,
`r ≠ 1`. -/
lemma comm_inl_conj_ne_one {G H : Type u} [Group G] [Group H]
    {u v : G} {r : H} (hu : u ≠ 1) (hv : v ≠ 1) (hr : r ≠ 1) :
    let a : Monoid.Coprod G H := Monoid.Coprod.inl u
    let b : Monoid.Coprod G H :=
      Monoid.Coprod.inr r * Monoid.Coprod.inl v * (Monoid.Coprod.inr r)⁻¹
    a * b * a⁻¹ * b⁻¹ ≠ 1 := by
  intro a b
  let l : List (Σ b : Bool, BoolFamily G H b) :=
    [⟨true, u⟩, ⟨false, r⟩, ⟨true, v⟩, ⟨false, r⁻¹⟩,
     ⟨true, u⁻¹⟩, ⟨false, r⟩, ⟨true, v⁻¹⟩, ⟨false, r⁻¹⟩]
  have hne := prod_ne_one_of_alternating l (by simp [l])
    (by
      intro x hx
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu
      · exact hr
      · exact hv
      · exact inv_ne_one.mpr hr
      · exact inv_ne_one.mpr hu
      · exact hr
      · exact inv_ne_one.mpr hv
      · exact inv_ne_one.mpr hr)
    (by simp [l])
  have heq : a * b * a⁻¹ * b⁻¹ =
      (l.map fun x => match x with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
    simp only [a, b, l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [heq]
  exact hne

/-- In `Monoid.Coprod G H`, the double commutator `[inl u, [inl u, inr r * inl u * (inr r)⁻¹]]`
is nontrivial whenever `u ≠ 1`, `u * u ≠ 1`, and `r ≠ 1`. -/
lemma double_comm_inl_ne_one {G H : Type u} [Group G] [Group H]
    {u : G} {r : H} (hu : u ≠ 1) (hu2 : u * u ≠ 1) (hr : r ≠ 1) :
    let a : Monoid.Coprod G H := Monoid.Coprod.inl u
    let b : Monoid.Coprod G H :=
      Monoid.Coprod.inr r * Monoid.Coprod.inl u * (Monoid.Coprod.inr r)⁻¹
    let c : Monoid.Coprod G H := a * b * a⁻¹ * b⁻¹
    a * c * a⁻¹ * c⁻¹ ≠ 1 := by
  intro a b c
  let l : List (Σ b : Bool, BoolFamily G H b) :=
    [⟨true, u * u⟩, ⟨false, r⟩, ⟨true, u⟩, ⟨false, r⁻¹⟩,
     ⟨true, u⁻¹⟩, ⟨false, r⟩, ⟨true, u⁻¹⟩, ⟨false, r⁻¹⟩,
     ⟨true, u⁻¹⟩, ⟨false, r⟩, ⟨true, u⟩, ⟨false, r⁻¹⟩,
     ⟨true, u⟩, ⟨false, r⟩, ⟨true, u⁻¹⟩, ⟨false, r⁻¹⟩,
     ⟨true, u⁻¹⟩]
  have hne := prod_ne_one_of_alternating l (by simp [l])
    (by
      intro x hx
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu2
      · exact hr
      · exact hu
      · exact inv_ne_one.mpr hr
      · exact inv_ne_one.mpr hu
      · exact hr
      · exact inv_ne_one.mpr hu
      · exact inv_ne_one.mpr hr
      · exact inv_ne_one.mpr hu
      · exact hr
      · exact hu
      · exact inv_ne_one.mpr hr
      · exact hu
      · exact hr
      · exact inv_ne_one.mpr hu
      · exact inv_ne_one.mpr hr
      · exact inv_ne_one.mpr hu)
    (by simp [l])
  have heq : a * c * a⁻¹ * c⁻¹ =
      (l.map fun x => match x with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
    simp only [a, b, c, l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [heq]
  exact hne

/-- Symmetric version: `[inr r, [inr r, inl u * inr r * (inl u)⁻¹]] ≠ 1` whenever `r ≠ 1`,
`r * r ≠ 1`, and `u ≠ 1`. -/
lemma double_comm_inr_ne_one {G H : Type u} [Group G] [Group H]
    {u : G} {r : H} (hu : u ≠ 1) (hr : r ≠ 1) (hr2 : r * r ≠ 1) :
    let a : Monoid.Coprod G H := Monoid.Coprod.inr r
    let b : Monoid.Coprod G H :=
      Monoid.Coprod.inl u * Monoid.Coprod.inr r * (Monoid.Coprod.inl u)⁻¹
    let c : Monoid.Coprod G H := a * b * a⁻¹ * b⁻¹
    a * c * a⁻¹ * c⁻¹ ≠ 1 := by
  intro a b c
  have h := double_comm_inl_ne_one (G := H) (H := G) hr hr2 hu
  intro heq
  apply h
  have hswap := congrArg (Monoid.Coprod.swap G H) heq
  simpa [a, b, c, map_mul, map_inv, Monoid.Coprod.swap] using hswap

/-- The length-32 alternating Bruhat-cell commutator word `[δ, β]` is nontrivial in
`Monoid.Coprod G H` whenever `u₀ ≠ 1`, `u₁ ≠ 1`, `r ≠ 1`. -/
lemma bruhat_comm_ne_one {G H : Type u} [Group G] [Group H]
    {u₀ u₁ : G} {r : H} (hu₀ : u₀ ≠ 1) (hu₁ : u₁ ≠ 1) (hr : r ≠ 1) :
    let y₀ : Monoid.Coprod G H := Monoid.Coprod.inl u₀
    let β : Monoid.Coprod G H :=
      Monoid.Coprod.inr r * Monoid.Coprod.inl u₁ * (Monoid.Coprod.inr r)⁻¹
    let γ : Monoid.Coprod G H := y₀ * β * y₀⁻¹
    let δ : Monoid.Coprod G H := γ * β * γ⁻¹
    δ * β * δ⁻¹ * β⁻¹ ≠ 1 := by
  intro y₀ β γ δ
  let l : List (Σ b : Bool, BoolFamily G H b) :=
    [⟨true, u₀⟩, ⟨false, r⟩, ⟨true, u₁⟩, ⟨false, r⁻¹⟩, ⟨true, u₀⁻¹⟩,
     ⟨false, r⟩, ⟨true, u₁⟩, ⟨false, r⁻¹⟩,
     ⟨true, u₀⟩, ⟨false, r⟩, ⟨true, u₁⁻¹⟩, ⟨false, r⁻¹⟩, ⟨true, u₀⁻¹⟩,
     ⟨false, r⟩, ⟨true, u₁⟩, ⟨false, r⁻¹⟩,
     ⟨true, u₀⟩, ⟨false, r⟩, ⟨true, u₁⟩, ⟨false, r⁻¹⟩, ⟨true, u₀⁻¹⟩,
     ⟨false, r⟩, ⟨true, u₁⁻¹⟩, ⟨false, r⁻¹⟩,
     ⟨true, u₀⟩, ⟨false, r⟩, ⟨true, u₁⁻¹⟩, ⟨false, r⁻¹⟩, ⟨true, u₀⁻¹⟩,
     ⟨false, r⟩, ⟨true, u₁⁻¹⟩, ⟨false, r⁻¹⟩]
  have hne := prod_ne_one_of_alternating l (by simp [l])
    (by
      intro x hx
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hu₀ | exact hu₁ | exact hr |
        exact inv_ne_one.mpr hu₀ | exact inv_ne_one.mpr hu₁ | exact inv_ne_one.mpr hr)
    (by simp [l])
  have heq : δ * β * δ⁻¹ * β⁻¹ =
      (l.map fun x => match x with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
    simp only [y₀, β, γ, δ, l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [heq]
  exact hne

/-- **Klein ping-pong lemma for `Monoid.Coprod G H`**:
Suppose `K` acts on `X` with disjoint subsets `A, B ⊆ X`, `x₀ ∈ B`, such that:
* every `g ∈ G \ {1}` sends `B` into `A`,
* every `h ∈ H \ {1}` sends `A` into `B`,
* `G` has at least 3 elements (`∀ g, ∃ g₀, g₀ ≠ 1 ∧ g₀ * g ≠ 1`), and
* `f ∘ inr` is nontrivial on `H \ {1}`.
Then `f : Monoid.Coprod G H →* K` is injective. -/
theorem pingPong_injective {G H : Type u} {K X : Type*} [Group G] [Group H] [Group K]
    (f : Monoid.Coprod G H →* K) (act : K → X → X)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ k₁ k₂ x, act (k₁ * k₂) x = act k₁ (act k₂ x))
    (A B : Set X) (hdisj : Disjoint A B)
    (x₀ : X) (hx₀ : x₀ ∈ B)
    (hGA : ∀ g : G, g ≠ 1 → ∀ x ∈ B, act (f (Monoid.Coprod.inl g)) x ∈ A)
    (hHB : ∀ h : H, h ≠ 1 → ∀ x ∈ A, act (f (Monoid.Coprod.inr h)) x ∈ B)
    (hG_three : ∀ g : G, ∃ g₀ : G, g₀ ≠ 1 ∧ g₀ * g ≠ 1)
    (hH_inj : ∀ h : H, h ≠ 1 → f (Monoid.Coprod.inr h) ≠ 1) :
    Function.Injective f := by
  have hEnds : ∀ (w : Monoid.CoprodI.Word (BoolFamily G H)),
      (∃ (hne : w.toList ≠ []), (w.toList.getLast hne).1 = true) →
      (w.fstIdx = some true → act (f (ofWord w)) x₀ ∈ A) ∧
      (w.fstIdx = some false → act (f (ofWord w)) x₀ ∈ B) := by
    intro w
    refine Monoid.CoprodI.Word.consRecOn w ?_ ?_
    · rintro ⟨hne, _⟩
      exact (hne rfl).elim
    · intro b m tail hne hm ih hlast
      cases b
      · have htail_ne : tail.toList ≠ [] := by
          rcases hlast with ⟨_, hlast'⟩
          intro hte
          simp [Monoid.CoprodI.Word.cons, hte] at hlast'
        have htail_fst : tail.fstIdx = some true := by
          rcases hlist : tail.toList with _ | ⟨hd, tl⟩
          · exact (htail_ne hlist).elim
          · cases hdb : hd.1
            · exfalso
              apply hne
              simp [Monoid.CoprodI.Word.fstIdx, hlist, hdb]
            · simp [Monoid.CoprodI.Word.fstIdx, hlist, hdb]
        have htail_last : ∃ (hne' : tail.toList ≠ []), (tail.toList.getLast hne').1 = true := by
          rcases hlast with ⟨_, hlast'⟩
          refine ⟨htail_ne, ?_⟩
          simpa [Monoid.CoprodI.Word.cons, List.getLast_cons htail_ne] using hlast'
        have htail_A : act (f (ofWord tail)) x₀ ∈ A := (ih htail_last).1 htail_fst
        refine ⟨?_, ?_⟩
        · intro hfst
          rw [Monoid.CoprodI.Word.fstIdx_cons] at hfst
          exact (by simp at hfst)
        · intro _
          rw [map_ofWord_cons_false, hact_mul]
          exact hHB m hm _ htail_A
      · refine ⟨?_, ?_⟩
        · intro _
          rw [map_ofWord_cons_true, hact_mul]
          by_cases hte : tail.toList = []
          · have htail_eq : tail = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hte
            rw [htail_eq]
            have h1 : f (ofWord (Monoid.CoprodI.Word.empty :
                Monoid.CoprodI.Word (BoolFamily G H))) = 1 := by
              simp [ofWord, Monoid.CoprodI.Word.prod_empty]
            rw [h1, hact_one]
            exact hGA m hm x₀ hx₀
          · have htail_fst : tail.fstIdx = some false := by
              rcases hlist : tail.toList with _ | ⟨hd, tl⟩
              · exact (hte hlist).elim
              · cases hdb : hd.1
                · simp [Monoid.CoprodI.Word.fstIdx, hlist, hdb]
                · exfalso
                  apply hne
                  simp [Monoid.CoprodI.Word.fstIdx, hlist, hdb]
            have htail_last : ∃ (hne' : tail.toList ≠ []),
                (tail.toList.getLast hne').1 = true := by
              rcases hlast with ⟨_, hlast'⟩
              refine ⟨hte, ?_⟩
              simpa [Monoid.CoprodI.Word.cons, List.getLast_cons hte] using hlast'
            have htail_B : act (f (ofWord tail)) x₀ ∈ B := (ih htail_last).2 htail_fst
            exact hGA m hm _ htail_B
        · intro hfst
          rw [Monoid.CoprodI.Word.fstIdx_cons] at hfst
          exact (by simp at hfst)
  have hTT_ne_one : ∀ (w : Monoid.CoprodI.Word (BoolFamily G H)),
      w.fstIdx = some true →
      (∃ (hne : w.toList ≠ []), (w.toList.getLast hne).1 = true) →
      f (ofWord w) ≠ 1 := by
    intro w hfst hlast h1
    have hA : act (f (ofWord w)) x₀ ∈ A := (hEnds w hlast).1 hfst
    rw [h1, hact_one] at hA
    exact Set.disjoint_left.mp hdisj hA hx₀
  -- Helper: evaluate a reduced word built from a raw list to the product in `Monoid.Coprod G H`.
  have hof_list : ∀ (w : Monoid.CoprodI.Word (BoolFamily G H)),
      ofWord w = (w.toList.map fun x => match x with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
    intro w
    apply (coprodEquivCoprodI G H).injective
    simp only [ofWord, Monoid.CoprodI.Word.prod, map_list_prod,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    rcases x with ⟨b, m⟩
    cases b <;> simp
  rw [injective_iff_map_eq_one]
  intro z hz
  by_contra hz1
  set w := toWord z with hw_def
  have hw_of : ofWord w = z := ofWord_toWord z
  have hne_list : w.toList ≠ [] := by
    intro hnil
    apply hz1
    rw [← toWord_eq_empty_iff]
    exact Monoid.CoprodI.Word.ext hnil
  cases hfst_eq : w.toList with
  | nil => exact hne_list hfst_eq
  | cons hd tl =>
    have hne_cons : hd :: tl ≠ [] := List.cons_ne_nil hd tl
    have hchain_w : (hd :: tl).IsChain (fun a b => a.1 ≠ b.1) := hfst_eq ▸ w.chain_ne
    have hne1_w : ∀ x ∈ hd :: tl, x.2 ≠ 1 := fun x hx => w.ne_one x (hfst_eq ▸ hx)
    have hz_prod : z = ((hd :: tl).map fun x => match x with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
      rw [← hw_of, hof_list, hfst_eq]
    rcases hlast_b : ((hd :: tl).getLast hne_cons).1 with _ | _
    · -- Last letter is `false`
      rcases hd with ⟨b_hd, m_hd⟩
      cases b_hd
      · -- First letter is `false`, last letter is `false`
        cases tl with
        | nil =>
          have hm_ne : m_hd ≠ 1 := hne1_w ⟨false, m_hd⟩ (by simp)
          have hz_eq : z = Monoid.Coprod.inr m_hd := by
            simpa using hz_prod
          rw [hz_eq] at hz
          exact hH_inj m_hd hm_ne hz
        | cons hd2 tl2 =>
          obtain ⟨g₀, hg₀, _⟩ := hG_three 1
          have hg₀_inv : g₀⁻¹ ≠ 1 := inv_ne_one.mpr hg₀
          let l' : List (Σ b : Bool, BoolFamily G H b) :=
            ⟨true, g₀⟩ :: (⟨false, m_hd⟩ :: hd2 :: tl2) ++ [⟨true, g₀⁻¹⟩]
          have hl'_ne1 : ∀ x ∈ l', x.2 ≠ 1 := by
            intro x hx
            simp only [l', List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | rfl | rfl | hx | rfl
            · exact hg₀
            · exact hne1_w ⟨false, m_hd⟩ (by simp)
            · exact hne1_w x (by simp)
            · exact hne1_w x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            · exact hg₀_inv
          have hl'_chain : l'.IsChain (fun a b => a.1 ≠ b.1) := by
            have h1 : ((⟨false, m_hd⟩ :: hd2 :: tl2) ++
                ([⟨true, g₀⁻¹⟩] : List (Σ b : Bool, BoolFamily G H b))).IsChain
                (fun a b => a.1 ≠ b.1) := by
              rw [List.isChain_append]
              refine ⟨hchain_w, List.isChain_singleton _, ?_⟩
              intro x hx y hy
              have hget : ((⟨false, m_hd⟩ :: hd2 :: tl2).getLast hne_cons).1 = false := hlast_b
              rw [List.getLast?_eq_some_getLast hne_cons] at hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hx hy
              intro heq
              exact Bool.false_ne_true (hget.symm.trans heq)
            exact List.isChain_cons.mpr ⟨by simp, h1⟩
          let w' : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l', hl'_ne1, hl'_chain⟩
          have hof_w' : ofWord w' = Monoid.Coprod.inl g₀ * z * (Monoid.Coprod.inl g₀)⁻¹ := by
            rw [hof_list, hz_prod]
            simp [w', l', map_inv, mul_assoc]
          have hf_w' : f (ofWord w') = 1 := by
            rw [hof_w', map_mul, map_mul, map_inv, hz, mul_one, mul_inv_cancel]
          exact hTT_ne_one w' (by simp [w', l', Monoid.CoprodI.Word.fstIdx])
            ⟨List.cons_ne_nil _ _, by simp [w', l']⟩ hf_w'
      · -- First letter is `true`, last letter is `false` (so `tl ≠ []`!)
        have htl_ne : tl ≠ [] := by
          intro hnil
          subst hnil
          simp at hlast_b
        obtain ⟨g₀, hg₀, hg₀m⟩ := hG_three m_hd
        have hg₀_inv : g₀⁻¹ ≠ 1 := inv_ne_one.mpr hg₀
        let l' : List (Σ b : Bool, BoolFamily G H b) :=
          ⟨true, g₀ * m_hd⟩ :: tl ++ [⟨true, g₀⁻¹⟩]
        have hl'_ne1 : ∀ x ∈ l', x.2 ≠ 1 := by
          intro x hx
          simp only [l', List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | hx | rfl
          · exact hg₀m
          · exact hne1_w x (List.mem_cons_of_mem _ hx)
          · exact hg₀_inv
        have hl'_chain : l'.IsChain (fun a b => a.1 ≠ b.1) := by
          have hchain_tl : tl.IsChain (fun a b => a.1 ≠ b.1) := (List.isChain_cons.mp hchain_w).2
          have hhead_tl : ∀ y ∈ tl.head?, (true : Bool) ≠ y.1 :=
            (List.isChain_cons.mp hchain_w).1
          have hlast_tl : (tl.getLast htl_ne).1 = false := by
            simpa [List.getLast_cons htl_ne] using hlast_b
          have h1 : (tl ++ ([⟨true, g₀⁻¹⟩] : List (Σ b : Bool, BoolFamily G H b))).IsChain
              (fun a b => a.1 ≠ b.1) := by
            rw [List.isChain_append]
            refine ⟨hchain_tl, List.isChain_singleton _, ?_⟩
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast htl_ne] at hx
            simp only [Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx hy
            simp [hlast_tl]
          have hhead_app : (tl ++ ([⟨true, g₀⁻¹⟩] : List (Σ b : Bool, BoolFamily G H b))).head? =
              tl.head? := by
            cases tl with
            | nil => exact (htl_ne rfl).elim
            | cons a as => rfl
          exact List.isChain_cons.mpr ⟨by simpa [hhead_app] using hhead_tl, h1⟩
        let w' : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l', hl'_ne1, hl'_chain⟩
        have hof_w' : ofWord w' = Monoid.Coprod.inl g₀ * z * (Monoid.Coprod.inl g₀)⁻¹ := by
          rw [hof_list, hz_prod]
          simp [w', l', map_mul, map_inv, mul_assoc]
        have hf_w' : f (ofWord w') = 1 := by
          rw [hof_w', map_mul, map_mul, map_inv, hz, mul_one, mul_inv_cancel]
        exact hTT_ne_one w' (by simp [w', l', Monoid.CoprodI.Word.fstIdx])
          ⟨List.cons_ne_nil _ _, by simp [w', l']⟩ hf_w'
    · -- Last letter is `true`
      rcases hd with ⟨b_hd, m_hd⟩
      cases b_hd
      · -- First letter is `false`, last letter is `true`!
        -- Split off the last letter `⟨true, m_last⟩` using `dropLast`!
        have hlast_eq : (⟨false, m_hd⟩ :: tl).dropLast ++
            [(⟨false, m_hd⟩ :: tl).getLast hne_cons] = ⟨false, m_hd⟩ :: tl :=
          List.dropLast_append_getLast hne_cons
        set init := (⟨false, m_hd⟩ :: tl).dropLast
        set lst := (⟨false, m_hd⟩ :: tl).getLast hne_cons
        have hinit_ne : init ≠ [] := by
          intro hnil
          rw [hnil, List.nil_append] at hlast_eq
          have h1 : lst = ⟨false, m_hd⟩ := by
            simpa using congrArg List.head? hlast_eq
          rw [h1] at hlast_b
          simp at hlast_b
        have hinit_head : init.head? = some ⟨false, m_hd⟩ := by
          cases hinit : init with
          | nil => exact (hinit_ne hinit).elim
          | cons a as =>
            rw [hinit] at hlast_eq
            have h1 := congrArg List.head? hlast_eq
            simpa using h1
        rcases hlst_eq : lst with ⟨b_lst, m_lst⟩
        rw [hlst_eq] at hlast_b
        dsimp at hlast_b
        subst hlast_b
        -- Choose `g₀ ≠ 1` with `g₀ * m_lst⁻¹ ≠ 1`, so `m_lst * g₀⁻¹ ≠ 1`.
        obtain ⟨g₀, hg₀, hg₀l⟩ := hG_three m_lst⁻¹
        have hml_g₀ : m_lst * g₀⁻¹ ≠ 1 := by
          intro h1
          apply hg₀l
          have := congrArg Inv.inv h1
          simpa using this
        let l' : List (Σ b : Bool, BoolFamily G H b) :=
          ⟨true, g₀⟩ :: (init ++ [⟨true, m_lst * g₀⁻¹⟩])
        have hchain_split :
            (init ++ ([⟨true, m_lst⟩] : List (Σ b : Bool, BoolFamily G H b))).IsChain
              (fun a b => a.1 ≠ b.1) := by
          rw [← hlst_eq, hlast_eq]
          exact hchain_w
        have hchain_init : init.IsChain (fun a b => a.1 ≠ b.1) :=
          (List.isChain_append.mp hchain_split).1
        have hrel_init_lst : ∀ x ∈ init.getLast?, x.1 ≠ true := by
          intro x hx
          exact (List.isChain_append.mp hchain_split).2.2 x hx ⟨true, m_lst⟩ (by simp)
        have hl'_ne1 : ∀ x ∈ l', x.2 ≠ 1 := by
          intro x hx
          simp only [l', List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | hx | rfl
          · exact hg₀
          · apply hne1_w x
            rw [← hlast_eq]
            exact List.mem_append_left _ hx
          · exact hml_g₀
        have hl'_chain : l'.IsChain (fun a b => a.1 ≠ b.1) := by
          have h1 : (init ++ ([⟨true, m_lst * g₀⁻¹⟩] : List (Σ b : Bool, BoolFamily G H b))).IsChain
              (fun a b => a.1 ≠ b.1) := by
            rw [List.isChain_append]
            refine ⟨hchain_init, List.isChain_singleton _, ?_⟩
            intro x hx y hy
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact hrel_init_lst x hx
          have hhead_app :
              (init ++ ([⟨true, m_lst * g₀⁻¹⟩] : List (Σ b : Bool, BoolFamily G H b))).head? =
              some ⟨false, m_hd⟩ := by
            cases hinit : init with
            | nil => exact (hinit_ne hinit).elim
            | cons a as =>
              rw [hinit] at hinit_head
              simpa using hinit_head
          exact List.isChain_cons.mpr ⟨by rw [hhead_app]; simp, h1⟩
        let w' : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l', hl'_ne1, hl'_chain⟩
        have hof_w' : ofWord w' = Monoid.Coprod.inl g₀ * z * (Monoid.Coprod.inl g₀)⁻¹ := by
          rw [hof_list, hz_prod, ← hlast_eq, hlst_eq]
          simp [w', l', map_mul, map_inv, mul_assoc]
        have hf_w' : f (ofWord w') = 1 := by
          rw [hof_w', map_mul, map_mul, map_inv, hz, mul_one, mul_inv_cancel]
        exact hTT_ne_one w' (by simp [w', l', Monoid.CoprodI.Word.fstIdx])
          ⟨List.cons_ne_nil _ _, by simp [w', l']⟩ hf_w'
      · -- First letter is `true`, last letter is `true`: direct contradiction!
        have hfst : w.fstIdx = some true := by
          simp [Monoid.CoprodI.Word.fstIdx, hfst_eq]
        have hlast : ∃ (hne : w.toList ≠ []), (w.toList.getLast hne).1 = true :=
          ⟨hne_list, by simpa [hfst_eq] using hlast_b⟩
        rw [← hw_of] at hz
        exact hTT_ne_one w hfst hlast hz

end Z2Z.CoprodWord
