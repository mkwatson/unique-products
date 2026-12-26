/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.HigherRank.Chevalley.Statement
public import Order.HigherRank.Octagon.Generalization
public import Mathlib.LinearAlgebra.RootSystem.Finite.G2
public import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Root-pairing irreducibility lemma and rank-2 subsystem classification

Proves:
* `exists_root_add_mem_of_isIrreducible` (Headline 13): every finite reduced crystallographic
  irreducible `RootPairing` of rank at least `2` contains two roots `α, β` with `α + β ∈ Φ`.
* `rank2_classification`: whenever `P.root α + P.root β ∈ Set.range P.root` in a finite reduced
  crystallographic `RootPairing`, `rank2Span P α β` is an exact `A₂` (6 roots), `B₂` (8 roots),
  or `G₂` (12 roots) closed subsystem with explicit cyclic root indexing.
-/

@[expose] public section

namespace Collision.Chevalley.Proof

open Set Submodule

/-! ### Headline 13: Irreducible root pairings of rank ≥ 2 have `α + β ∈ Φ` -/

/-- Every finite reduced crystallographic irreducible root pairing of rank at least `2` contains
two roots whose sum is a root (Headline 13). -/
theorem exists_root_add_mem_of_isIrreducible {ι R M N : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (hrank : ∃ i j : ι, P.root i ≠ P.root j ∧ P.root i ≠ -P.root j) :
    ∃ α β : ι, P.root α + P.root β ∈ Set.range P.root := by
  have : NeZero (2 : R) := ⟨by norm_num⟩
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  by_contra hno
  push Not at hno
  obtain ⟨i, j, hij, hijn⟩ := hrank
  have htop : Submodule.span R (P.root '' ({i} : Set ι)) = ⊤ := by
    apply P.span_root_image_eq_top_of_forall_orthogonal {i} (Set.singleton_nonempty i)
    intro k hk m hm
    have hmi : m = i := Set.mem_singleton_iff.mp hm
    subst hmi
    have hki : k ≠ m := by
      rintro rfl
      exact hk (Submodule.subset_span ⟨k, Set.mem_singleton k, rfl⟩)
    have hkin : P.root k ≠ -P.root m := by
      intro hneg
      apply hk
      have hm_mem : P.root m ∈ Submodule.span R (P.root '' ({m} : Set ι)) :=
        Submodule.subset_span ⟨m, Set.mem_singleton m, rfl⟩
      rw [hneg]
      exact Submodule.neg_mem _ hm_mem
    have hsub : P.root k - P.root m ∉ Set.range P.root := by
      have hrefl : P.root (P.reflectionPerm m m) = -P.root m := by
        simp [RootPairing.root_reflectionPerm]
      rw [sub_eq_add_neg, ← hrefl]
      exact hno k (P.reflectionPerm m m)
    have hpair : P.pairing k m = 0 :=
      P.pairing_eq_zero_of_add_notMem_of_sub_notMem hki hkin (hno k m) hsub
    exact (P.isOrthogonal_iff_pairing_eq_zero).mpr hpair
  have hj_mem : P.root j ∈ Submodule.span R ({P.root i} : Set M) := by
    rw [← Set.image_singleton, htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj_mem
  have hij' : i ≠ j := fun h => hij (congrArg P.root h)
  have hli : LinearIndependent R ![P.root i, P.root j] :=
    RootPairing.IsReduced.linearIndependent P hij' hijn
  have hcomb :
      ∑ t : Fin 2, (![c, -1] : Fin 2 → R) t • (![P.root i, P.root j] : Fin 2 → M) t = 0 := by
    simp [Fin.sum_univ_two, hc]
  have hzero := (Fintype.linearIndependent_iff.mp hli ![c, -1] hcomb) 1
  simp at hzero

/-! ### Explicit cyclic rank-2 subsystem structures -/

/-- An exact closed `A₂` rank-2 subsystem inside `P` with `rank2Span P α β = Set.range f`. -/
structure IsRank2A2 {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (α β : ι) (f : ZMod 6 → ι) : Prop where
  mem_span : ∀ i : ZMod 6, f i ∈ rank2Span P α β
  surj_span : ∀ r ∈ rank2Span P α β, ∃ i : ZMod 6, r = f i
  adj : ∀ i : ZMod 6,
    P.root (f i) ≠ P.root (f (i + 1)) ∧ P.root (f i) ≠ -P.root (f (i + 1)) ∧
      P.root (f i) + P.root (f (i + 1)) ∉ Set.range P.root
  dist2 : ∀ i : ZMod 6,
    P.root (f (i - 1)) + P.root (f (i + 1)) = P.root (f i) ∧
      2 • P.root (f (i - 1)) + P.root (f (i + 1)) ∉ Set.range P.root ∧
      P.root (f (i - 1)) + 2 • P.root (f (i + 1)) ∉ Set.range P.root

/-- An exact closed `B₂` rank-2 subsystem inside `P` with `rank2Span P α β = Set.range f`. -/
structure IsRank2B2 {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (α β : ι) (f : ZMod 8 → ι) : Prop where
  mem_span : ∀ i : ZMod 8, f i ∈ rank2Span P α β
  surj_span : ∀ r ∈ rank2Span P α β, ∃ i : ZMod 8, r = f i
  adj : ∀ i : ZMod 8,
    P.root (f i) ≠ P.root (f (i + 1)) ∧ P.root (f i) ≠ -P.root (f (i + 1)) ∧
      P.root (f i) + P.root (f (i + 1)) ∉ Set.range P.root
  long_orth : ∀ j : ZMod 4,
    P.root (f (Collision.HexGen.longIdx j)) ≠ P.root (f (Collision.HexGen.longIdx j + 2)) ∧
      P.root (f (Collision.HexGen.longIdx j)) ≠ -P.root (f (Collision.HexGen.longIdx j + 2)) ∧
      P.root (f (Collision.HexGen.longIdx j)) + P.root (f (Collision.HexGen.longIdx j + 2)) ∉ Set.range P.root
  short_short : ∀ j : ZMod 4,
    P.root (f (Collision.HexGen.longIdx j + 3)) + P.root (f (Collision.HexGen.longIdx j + 1)) = P.root (f (Collision.HexGen.longIdx j + 2)) ∧
      2 • P.root (f (Collision.HexGen.longIdx j + 3)) + P.root (f (Collision.HexGen.longIdx j + 1)) ∉ Set.range P.root ∧
      P.root (f (Collision.HexGen.longIdx j + 3)) + 2 • P.root (f (Collision.HexGen.longIdx j + 1)) ∉ Set.range P.root
  short_long : ∀ j : ZMod 4,
    P.root (f (Collision.HexGen.longIdx j + 3)) + P.root (f (Collision.HexGen.longIdx j)) = P.root (f (Collision.HexGen.longIdx j + 1)) ∧
      2 • P.root (f (Collision.HexGen.longIdx j + 3)) + P.root (f (Collision.HexGen.longIdx j)) = P.root (f (Collision.HexGen.longIdx j + 2)) ∧
      3 • P.root (f (Collision.HexGen.longIdx j + 3)) + P.root (f (Collision.HexGen.longIdx j)) ∉ Set.range P.root ∧
      P.root (f (Collision.HexGen.longIdx j + 3)) + 2 • P.root (f (Collision.HexGen.longIdx j)) ∉ Set.range P.root

/-- An exact closed `G₂` rank-2 subsystem inside `P` with `rank2Span P α β = Set.range f`. -/
structure IsRank2G2 {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (α β : ι) (f : ZMod 12 → ι) : Prop where
  mem_span : ∀ i : ZMod 12, f i ∈ rank2Span P α β
  surj_span : ∀ r ∈ rank2Span P α β, ∃ i : ZMod 12, r = f i
  adj : ∀ i : ZMod 12,
    P.root (f i) ≠ P.root (f (i + 1)) ∧ P.root (f i) ≠ -P.root (f (i + 1)) ∧
      P.root (f i) + P.root (f (i + 1)) ∉ Set.range P.root
  long_adj : ∀ j : ZMod 6,
    P.root (f (longIdx12 j)) ≠ P.root (f (longIdx12 j + 2)) ∧
      P.root (f (longIdx12 j)) ≠ -P.root (f (longIdx12 j + 2)) ∧
      P.root (f (longIdx12 j)) + P.root (f (longIdx12 j + 2)) ∉ Set.range P.root
  orth : ∀ i : ZMod 12,
    P.root (f i) ≠ P.root (f (i + 3)) ∧ P.root (f i) ≠ -P.root (f (i + 3)) ∧
      P.root (f i) + P.root (f (i + 3)) ∉ Set.range P.root
  short_adj : ∀ j : ZMod 6,
    P.root (f (longIdx12 j - 1)) + P.root (f (longIdx12 j + 1)) = P.root (f (longIdx12 j)) ∧
      2 • P.root (f (longIdx12 j - 1)) + P.root (f (longIdx12 j + 1)) ∉ Set.range P.root ∧
      P.root (f (longIdx12 j - 1)) + 2 • P.root (f (longIdx12 j + 1)) ∉ Set.range P.root
  long_dist2 : ∀ j : ZMod 6,
    P.root (f (longIdx12 j - 2)) + P.root (f (longIdx12 j + 2)) = P.root (f (longIdx12 j)) ∧
      2 • P.root (f (longIdx12 j - 2)) + P.root (f (longIdx12 j + 2)) ∉ Set.range P.root ∧
      P.root (f (longIdx12 j - 2)) + 2 • P.root (f (longIdx12 j + 2)) ∉ Set.range P.root
  short_dist2 : ∀ j : ZMod 6,
    P.root (f (longIdx12 j - 1)) + P.root (f (longIdx12 j + 3)) = P.root (f (longIdx12 j + 1)) ∧
      2 • P.root (f (longIdx12 j - 1)) + P.root (f (longIdx12 j + 3)) = P.root (f (longIdx12 j)) ∧
      P.root (f (longIdx12 j - 1)) + 2 • P.root (f (longIdx12 j + 3)) =
        P.root (f (longIdx12 j + 2)) ∧
      3 • P.root (f (longIdx12 j - 1)) + P.root (f (longIdx12 j + 3)) ∉ Set.range P.root ∧
      P.root (f (longIdx12 j - 1)) + 3 • P.root (f (longIdx12 j + 3)) ∉ Set.range P.root

/-! ### Decidable integer coordinate tables for `A₂`, `B₂`, and `G₂` -/

private def a2Coords : ZMod 6 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (1, 1)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (-1, 0)
  | ⟨4, _⟩ => (-1, -1)
  | ⟨5, _⟩ => (0, -1)

private def isA2Coord (a b : ℤ) : Bool :=
  (a == 1 && b == 0) || (a == 1 && b == 1) || (a == 0 && b == 1) ||
  (a == -1 && b == 0) || (a == -1 && b == -1) || (a == 0 && b == -1)

private def b2Coords : ZMod 8 → ℤ × ℤ
  | ⟨0, _⟩ => (1, -1)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1, 1)
  | ⟨3, _⟩ => (0, 1)
  | ⟨4, _⟩ => (-1, 1)
  | ⟨5, _⟩ => (-1, 0)
  | ⟨6, _⟩ => (-1, -1)
  | ⟨7, _⟩ => (0, -1)

private def isB2Coord (a b : ℤ) : Bool :=
  (a == 1 && b == -1) || (a == 1 && b == 0) || (a == 1 && b == 1) || (a == 0 && b == 1) ||
  (a == -1 && b == 1) || (a == -1 && b == 0) || (a == -1 && b == -1) || (a == 0 && b == -1)

private def g2Coords : ZMod 12 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 1)
  | ⟨2, _⟩ => (3, 2)
  | ⟨3, _⟩ => (2, 1)
  | ⟨4, _⟩ => (3, 1)
  | ⟨5, _⟩ => (1, 0)
  | ⟨6, _⟩ => (0, -1)
  | ⟨7, _⟩ => (-1, -1)
  | ⟨8, _⟩ => (-3, -2)
  | ⟨9, _⟩ => (-2, -1)
  | ⟨10, _⟩ => (-3, -1)
  | ⟨11, _⟩ => (-1, 0)

private def isG2Coord (a b : ℤ) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 1) || (a == 3 && b == 2) || (a == 2 && b == 1) ||
  (a == 3 && b == 1) || (a == 1 && b == 0) || (a == 0 && b == -1) || (a == -1 && b == -1) ||
  (a == -3 && b == -2) || (a == -2 && b == -1) || (a == -3 && b == -1) || (a == -1 && b == 0)

private lemma a2_int_classify (a b : ℤ)
    (h1 : -3 ≤ 2 * a - b ∧ 2 * a - b ≤ 3)
    (h2 : -3 ≤ -a + 2 * b ∧ -a + 2 * b ≤ 3)
    (h3 : -3 ≤ a + b ∧ a + b ≤ 3) :
    (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = -2 ∧ b = -1) ∨
    (a = 1 ∧ b = 2) ∨ (a = -1 ∧ b = -2) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨
    isA2Coord a b = true := by
  have ha : -3 ≤ a ∧ a ≤ 3 := by omega
  have hb : -3 ≤ b ∧ b ≤ 3 := by omega
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  interval_cases a <;> interval_cases b <;>
    first
    | omega
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private lemma b2_int_classify (a b : ℤ)
    (h1 : -3 ≤ 2 * a ∧ 2 * a ≤ 3) (h2 : -3 ≤ 2 * b ∧ 2 * b ≤ 3) :
    (a = 0 ∧ b = 0) ∨ isB2Coord a b = true := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by omega
  have hb : -1 ≤ b ∧ b ≤ 1 := by omega
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  interval_cases a <;> interval_cases b <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (by decide)

/-! ### Elementary `RootPairing` helpers -/

private lemma rank2Span_eq_of_basis_change {ι R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} {α β α' β' : ι}
    (hα' : α' ∈ rank2Span P α β) (hβ' : β' ∈ rank2Span P α β)
    (hα : α ∈ rank2Span P α' β') (hβ : β ∈ rank2Span P α' β') :
    rank2Span P α β = rank2Span P α' β' := by
  ext r
  rcases hα' with ⟨a1, b1, ha'⟩
  rcases hβ' with ⟨a2, b2, hb'⟩
  rcases hα with ⟨c1, d1, ha⟩
  rcases hβ with ⟨c2, d2, hb⟩
  constructor
  · rintro ⟨a, b, hr⟩
    refine ⟨a * c1 + b * c2, a * d1 + b * d2, ?_⟩
    rw [hr, ha, hb]
    module
  · rintro ⟨a, b, hr⟩
    refine ⟨a * a1 + b * a2, a * b1 + b * b2, ?_⟩
    rw [hr, ha', hb']
    module

private lemma transfer_B2 {ι R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} {α β α' β' : ι}
    (hspan : rank2Span P α β = rank2Span P α' β')
    {f : ZMod 8 → ι} (h : IsRank2B2 P α' β' f) : IsRank2B2 P α β f where
  mem_span i := hspan ▸ h.mem_span i
  surj_span r hr := h.surj_span r (hspan ▸ hr)
  adj := h.adj
  long_orth := h.long_orth
  short_short := h.short_short
  short_long := h.short_long

private lemma transfer_G2 {ι R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} {α β α' β' : ι}
    (hspan : rank2Span P α β = rank2Span P α' β')
    {f : ZMod 12 → ι} (h : IsRank2G2 P α' β' f) : IsRank2G2 P α β f where
  mem_span i := hspan ▸ h.mem_span i
  surj_span r hr := h.surj_span r (hspan ▸ hr)
  adj := h.adj
  long_adj := h.long_adj
  orth := h.orth
  short_adj := h.short_adj
  long_dist2 := h.long_dist2
  short_dist2 := h.short_dist2

private lemma zsmul_linearIndependent {ι R M N : Type*}
    [CommRing R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} {α β : ι}
    (hli : LinearIndependent R ![P.root α, P.root β])
    {a₁ b₁ a₂ b₂ : ℤ}
    (heq : a₁ • P.root α + b₁ • P.root β = a₂ • P.root α + b₂ • P.root β) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hcast : ∀ (n : ℤ) (v : M), (n : R) • v = n • v := fun n v => Int.cast_smul_eq_zsmul R n v
  have h0 : ∑ t : Fin 2, (![((a₁ - a₂ : ℤ) : R), ((b₁ - b₂ : ℤ) : R)] : Fin 2 → R) t •
      (![P.root α, P.root β] : Fin 2 → M) t = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hcast]
    rw [sub_smul, sub_smul,
      show a₁ • P.root α - a₂ • P.root α + (b₁ • P.root β - b₂ • P.root β) =
        (a₁ • P.root α + b₁ • P.root β) - (a₂ • P.root α + b₂ • P.root β) by abel,
      heq, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp hli _ h0
  have h1 : ((a₁ - a₂ : ℤ) : R) = 0 := by simpa using hcoeff 0
  have h2 : ((b₁ - b₂ : ℤ) : R) = 0 := by simpa using hcoeff 1
  exact ⟨sub_eq_zero.mp (Int.cast_eq_zero.mp h1), sub_eq_zero.mp (Int.cast_eq_zero.mp h2)⟩

section Helpers

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]

private lemma pairingIn_abs_le_three_of_ne {r s : ι}
    (h1 : P.root r ≠ P.root s) (h2 : P.root r ≠ -P.root s) :
    -3 ≤ P.pairingIn ℤ r s ∧ P.pairingIn ℤ r s ≤ 3 := by
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' r s h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

private lemma root_reflection_eq {ι R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (i j : ι) :
    P.root (P.reflectionPerm i j) = P.root j - P.pairingIn ℤ j i • P.root i := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
    ← P.algebraMap_pairingIn ℤ, algebraMap_int_eq]
  simp [Int.cast_smul_eq_zsmul]

/-! ### Case `A₂` -/

private lemma build_A2 {α β : ι}
    (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hp : P.pairingIn ℤ α β = -1) (hq : P.pairingIn ℤ β α = -1)
    (h21 : 2 • P.root α + P.root β ∉ Set.range P.root)
    (h12 : P.root α + 2 • P.root β ∉ Set.range P.root) :
    ∃ f : ZMod 6 → ι, IsRank2A2 P α β f := by
  classical
  have hli : LinearIndependent R ![P.root α, P.root β] :=
    P.linearIndependent_of_add_mem_range_root' hsum
  obtain ⟨γ, hγ⟩ := hsum
  have hγ' : P.root γ = P.root α + P.root β := hγ
  let rNeg : ι → ι := fun i => P.reflectionPerm i i
  have hrNeg : ∀ i : ι, P.root (rNeg i) = -P.root i := fun i => by
    simp [rNeg, RootPairing.root_reflectionPerm]
  have h1m1 : P.root α - P.root β ∉ Set.range P.root := by
    rintro ⟨k, hk⟩
    have hpair : P.pairingIn ℤ k β = -3 := by
      have hk' : P.root k = (1 : ℤ) • P.root α + (-1 : ℤ) • P.root β := by rw [hk]; module
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hk', hp]; simp
    have hrefl := root_reflection_eq P β k
    rw [hk, hpair] at hrefl
    apply h12
    exact ⟨P.reflectionPerm β k, by rw [hrefl]; module⟩
  have hcoords : ∀ r : ι, ∀ a b : ℤ, P.root r = a • P.root α + b • P.root β →
      isA2Coord a b = true := by
    intro r a b hr
    by_cases h1 : P.root r = P.root α
    · rcases zsmul_linearIndependent hli (a₂ := 1) (b₂ := 0)
        (hr.symm.trans (by rw [h1]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h1n : P.root r = -P.root α
    · rcases zsmul_linearIndependent hli (a₂ := -1) (b₂ := 0)
        (hr.symm.trans (by rw [h1n]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h2 : P.root r = P.root β
    · rcases zsmul_linearIndependent hli (a₂ := 0) (b₂ := 1)
        (hr.symm.trans (by rw [h2]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h2n : P.root r = -P.root β
    · rcases zsmul_linearIndependent hli (a₂ := 0) (b₂ := -1)
        (hr.symm.trans (by rw [h2n]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h3 : P.root r = P.root γ
    · rcases zsmul_linearIndependent hli (a₂ := 1) (b₂ := 1)
        (hr.symm.trans (by rw [h3, hγ']; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h3n : P.root r = -P.root γ
    · rcases zsmul_linearIndependent hli (a₂ := -1) (b₂ := -1)
        (hr.symm.trans (by rw [h3n, hγ']; module)) with ⟨rfl, rfl⟩
      decide
    have hpa : P.pairingIn ℤ r α = 2 * a - b := by
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hr, hq]; simp; ring
    have hpb : P.pairingIn ℤ r β = -a + 2 * b := by
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hr, hp]; simp; ring
    have hγ_eq : γ = P.reflectionPerm β α := by
      apply P.root.injective
      rw [hγ', root_reflection_eq P, hp]; module
    have hpg : P.pairingIn ℤ r γ = a + b := by
      rw [hγ_eq, P.pairingIn_reflectionPerm]
      have hrr : P.root (P.reflectionPerm β r) = a • P.root α + (a - b) • P.root β := by
        rw [root_reflection_eq P, hr, hpb]; module
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hrr, hq]; simp; ring
    have hba := pairingIn_abs_le_three_of_ne h1 h1n
    have hbb := pairingIn_abs_le_three_of_ne h2 h2n
    have hbg := pairingIn_abs_le_three_of_ne h3 h3n
    rcases a2_int_classify a b (by omega) (by omega) (by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · simp only [zero_smul, add_zero] at hr; exact absurd hr (P.ne_zero r)
    · exact absurd ⟨r, by rw [hr]; module⟩ h21
    · exact absurd ⟨rNeg r, by rw [hrNeg, hr]; module⟩ h21
    · exact absurd ⟨r, by rw [hr]; module⟩ h12
    · exact absurd ⟨rNeg r, by rw [hrNeg, hr]; module⟩ h12
    · exact absurd ⟨r, by rw [hr]; module⟩ h1m1
    · exact absurd ⟨rNeg r, by rw [hrNeg, hr]; module⟩ h1m1
    · exact h
  let f : ZMod 6 → ι
    | ⟨0, _⟩ => α
    | ⟨1, _⟩ => γ
    | ⟨2, _⟩ => β
    | ⟨3, _⟩ => rNeg α
    | ⟨4, _⟩ => rNeg γ
    | ⟨5, _⟩ => rNeg β
  have hf : ∀ i : ZMod 6,
      P.root (f i) = (a2Coords i).1 • P.root α + (a2Coords i).2 • P.root β := by
    intro i; fin_cases i <;> (dsimp [f, a2Coords]; simp [hγ', hrNeg]; try module)
  have hnot_mem : ∀ a b : ℤ, isA2Coord a b = false →
      a • P.root α + b • P.root β ∉ Set.range P.root := by
    rintro a b hfalse ⟨r, hr⟩
    have := hcoords r a b hr
    rw [hfalse] at this; exact Bool.noConfusion this
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨(a2Coords i).1, (a2Coords i).2, hf i⟩
  · rintro r ⟨a, b, hr⟩
    have htr := hcoords r a b hr
    have hdec : (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) ∨
        (a = -1 ∧ b = 0) ∨ (a = -1 ∧ b = -1) ∨ (a = 0 ∧ b = -1) := by
      simpa [isA2Coord, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using htr
    rcases hdec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, P.root.injective (hr.trans (hf 0).symm)⟩
    · exact ⟨1, P.root.injective (hr.trans (hf 1).symm)⟩
    · exact ⟨2, P.root.injective (hr.trans (hf 2).symm)⟩
    · exact ⟨3, P.root.injective (hr.trans (hf 3).symm)⟩
    · exact ⟨4, P.root.injective (hr.trans (hf 4).symm)⟩
    · exact ⟨5, P.root.injective (hr.trans (hf 5).symm)⟩
  · intro i
    have hne1 : a2Coords i ≠ a2Coords (i + 1) := by revert i; decide
    have hne2 : (a2Coords i).1 ≠ -(a2Coords (i + 1)).1 ∨
        (a2Coords i).2 ≠ -(a2Coords (i + 1)).2 := by revert i; decide
    have hns : isA2Coord ((a2Coords i).1 + (a2Coords (i + 1)).1)
        ((a2Coords i).2 + (a2Coords (i + 1)).2) = false := by revert i; decide
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [hf i, hf (i + 1)] at heq
      have h := zsmul_linearIndependent hli heq
      exact hne1 (Prod.ext h.1 h.2)
    · intro heq; rw [hf i, hf (i + 1)] at heq
      have heq' : (a2Coords i).1 • P.root α + (a2Coords i).2 • P.root β =
          (-(a2Coords (i + 1)).1) • P.root α + (-(a2Coords (i + 1)).2) • P.root β := by
        rw [heq]; module
      have h := zsmul_linearIndependent hli heq'
      rcases hne2 with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
    · rw [hf i, hf (i + 1),
        show (a2Coords i).1 • P.root α + (a2Coords i).2 • P.root β +
            ((a2Coords (i + 1)).1 • P.root α + (a2Coords (i + 1)).2 • P.root β) =
          ((a2Coords i).1 + (a2Coords (i + 1)).1) • P.root α +
          ((a2Coords i).2 + (a2Coords (i + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns
  · intro i
    have hsum1 : (a2Coords (i - 1)).1 + (a2Coords (i + 1)).1 = (a2Coords i).1 ∧
        (a2Coords (i - 1)).2 + (a2Coords (i + 1)).2 = (a2Coords i).2 := by revert i; decide
    have hns1 : isA2Coord (2 * (a2Coords (i - 1)).1 + (a2Coords (i + 1)).1)
        (2 * (a2Coords (i - 1)).2 + (a2Coords (i + 1)).2) = false := by revert i; decide
    have hns2 : isA2Coord ((a2Coords (i - 1)).1 + 2 * (a2Coords (i + 1)).1)
        ((a2Coords (i - 1)).2 + 2 * (a2Coords (i + 1)).2) = false := by revert i; decide
    refine ⟨?_, ?_, ?_⟩
    · rw [hf (i - 1), hf (i + 1), hf i, ← hsum1.1, ← hsum1.2]; module
    · rw [hf (i - 1), hf (i + 1),
        show 2 • ((a2Coords (i - 1)).1 • P.root α + (a2Coords (i - 1)).2 • P.root β) +
            ((a2Coords (i + 1)).1 • P.root α + (a2Coords (i + 1)).2 • P.root β) =
          (2 * (a2Coords (i - 1)).1 + (a2Coords (i + 1)).1) • P.root α +
          (2 * (a2Coords (i - 1)).2 + (a2Coords (i + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns1
    · rw [hf (i - 1), hf (i + 1),
        show ((a2Coords (i - 1)).1 • P.root α + (a2Coords (i - 1)).2 • P.root β) +
            2 • ((a2Coords (i + 1)).1 • P.root α + (a2Coords (i + 1)).2 • P.root β) =
          ((a2Coords (i - 1)).1 + 2 * (a2Coords (i + 1)).1) • P.root α +
          ((a2Coords (i - 1)).2 + 2 * (a2Coords (i + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns2

/-! ### Case `B₂` -/

private lemma build_B2 {α β : ι}
    (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hp : P.pairingIn ℤ α β = 0) (hq : P.pairingIn ℤ β α = 0) :
    ∃ f : ZMod 8 → ι, IsRank2B2 P α β f := by
  classical
  have hli : LinearIndependent R ![P.root α, P.root β] :=
    P.linearIndependent_of_add_mem_range_root' hsum
  obtain ⟨γ, hγ⟩ := hsum
  have hγ' : P.root γ = P.root α + P.root β := hγ
  let rNeg : ι → ι := fun i => P.reflectionPerm i i
  have hrNeg : ∀ i : ι, P.root (rNeg i) = -P.root i := fun i => by
    simp [rNeg, RootPairing.root_reflectionPerm]
  let δ : ι := P.reflectionPerm β γ
  have hδ' : P.root δ = P.root α - P.root β := by
    have hpb : P.pairingIn ℤ γ β = 2 := by
      have h1 : P.root γ = (1 : ℤ) • P.root α + (1 : ℤ) • P.root β := by rw [hγ']; module
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul h1, hp]; simp
    rw [root_reflection_eq P, hγ', hpb]; module
  have hcoords : ∀ r : ι, ∀ a b : ℤ, P.root r = a • P.root α + b • P.root β →
      isB2Coord a b = true := by
    intro r a b hr
    by_cases h1 : P.root r = P.root α
    · rcases zsmul_linearIndependent hli (a₂ := 1) (b₂ := 0)
        (hr.symm.trans (by rw [h1]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h1n : P.root r = -P.root α
    · rcases zsmul_linearIndependent hli (a₂ := -1) (b₂ := 0)
        (hr.symm.trans (by rw [h1n]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h2 : P.root r = P.root β
    · rcases zsmul_linearIndependent hli (a₂ := 0) (b₂ := 1)
        (hr.symm.trans (by rw [h2]; module)) with ⟨rfl, rfl⟩
      decide
    by_cases h2n : P.root r = -P.root β
    · rcases zsmul_linearIndependent hli (a₂ := 0) (b₂ := -1)
        (hr.symm.trans (by rw [h2n]; module)) with ⟨rfl, rfl⟩
      decide
    have hpa : P.pairingIn ℤ r α = 2 * a := by
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hr, hq]; simp; ring
    have hpb : P.pairingIn ℤ r β = 2 * b := by
      rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hr, hp]; simp; ring
    have hba := pairingIn_abs_le_three_of_ne h1 h1n
    have hbb := pairingIn_abs_le_three_of_ne h2 h2n
    rcases b2_int_classify a b (by omega) (by omega) with ⟨rfl, rfl⟩ | h
    · simp only [zero_smul, add_zero] at hr; exact absurd hr (P.ne_zero r)
    · exact h
  let f : ZMod 8 → ι
    | ⟨0, _⟩ => δ
    | ⟨1, _⟩ => α
    | ⟨2, _⟩ => γ
    | ⟨3, _⟩ => β
    | ⟨4, _⟩ => rNeg δ
    | ⟨5, _⟩ => rNeg α
    | ⟨6, _⟩ => rNeg γ
    | ⟨7, _⟩ => rNeg β
  have hf : ∀ i : ZMod 8,
      P.root (f i) = (b2Coords i).1 • P.root α + (b2Coords i).2 • P.root β := by
    intro i; fin_cases i <;> (dsimp [f, b2Coords]; simp [hγ', hδ', hrNeg]; try module)
  have hnot_mem : ∀ a b : ℤ, isB2Coord a b = false →
      a • P.root α + b • P.root β ∉ Set.range P.root := by
    rintro a b hfalse ⟨r, hr⟩
    have := hcoords r a b hr
    rw [hfalse] at this; exact Bool.noConfusion this
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨(b2Coords i).1, (b2Coords i).2, hf i⟩
  · rintro r ⟨a, b, hr⟩
    have hdec : (a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) ∨
        (a = -1 ∧ b = 1) ∨ (a = -1 ∧ b = 0) ∨ (a = -1 ∧ b = -1) ∨ (a = 0 ∧ b = -1) := by
      simpa [isB2Coord, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using
        hcoords r a b hr
    rcases hdec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, P.root.injective (hr.trans (hf 0).symm)⟩
    · exact ⟨1, P.root.injective (hr.trans (hf 1).symm)⟩
    · exact ⟨2, P.root.injective (hr.trans (hf 2).symm)⟩
    · exact ⟨3, P.root.injective (hr.trans (hf 3).symm)⟩
    · exact ⟨4, P.root.injective (hr.trans (hf 4).symm)⟩
    · exact ⟨5, P.root.injective (hr.trans (hf 5).symm)⟩
    · exact ⟨6, P.root.injective (hr.trans (hf 6).symm)⟩
    · exact ⟨7, P.root.injective (hr.trans (hf 7).symm)⟩
  · intro i
    have hne1 : b2Coords i ≠ b2Coords (i + 1) := by revert i; decide
    have hne2 : (b2Coords i).1 ≠ -(b2Coords (i + 1)).1 ∨
        (b2Coords i).2 ≠ -(b2Coords (i + 1)).2 := by revert i; decide
    have hns : isB2Coord ((b2Coords i).1 + (b2Coords (i + 1)).1)
        ((b2Coords i).2 + (b2Coords (i + 1)).2) = false := by revert i; decide
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [hf i, hf (i + 1)] at heq
      have h := zsmul_linearIndependent hli heq; exact hne1 (Prod.ext h.1 h.2)
    · intro heq; rw [hf i, hf (i + 1)] at heq
      have heq' : (b2Coords i).1 • P.root α + (b2Coords i).2 • P.root β =
          (-(b2Coords (i + 1)).1) • P.root α + (-(b2Coords (i + 1)).2) • P.root β := by
        rw [heq]; module
      have h := zsmul_linearIndependent hli heq'
      rcases hne2 with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
    · rw [hf i, hf (i + 1),
        show (b2Coords i).1 • P.root α + (b2Coords i).2 • P.root β +
            ((b2Coords (i + 1)).1 • P.root α + (b2Coords (i + 1)).2 • P.root β) =
          ((b2Coords i).1 + (b2Coords (i + 1)).1) • P.root α +
          ((b2Coords i).2 + (b2Coords (i + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns
  · intro j
    have hne1 : b2Coords (Collision.HexGen.longIdx j) ≠ b2Coords (Collision.HexGen.longIdx j + 2) := by revert j; decide
    have hne2 : (b2Coords (Collision.HexGen.longIdx j)).1 ≠ -(b2Coords (Collision.HexGen.longIdx j + 2)).1 ∨
        (b2Coords (Collision.HexGen.longIdx j)).2 ≠ -(b2Coords (Collision.HexGen.longIdx j + 2)).2 := by revert j; decide
    have hns : isB2Coord ((b2Coords (Collision.HexGen.longIdx j)).1 + (b2Coords (Collision.HexGen.longIdx j + 2)).1)
        ((b2Coords (Collision.HexGen.longIdx j)).2 + (b2Coords (Collision.HexGen.longIdx j + 2)).2) = false := by revert j; decide
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [hf (Collision.HexGen.longIdx j), hf (Collision.HexGen.longIdx j + 2)] at heq
      have h := zsmul_linearIndependent hli heq; exact hne1 (Prod.ext h.1 h.2)
    · intro heq; rw [hf (Collision.HexGen.longIdx j), hf (Collision.HexGen.longIdx j + 2)] at heq
      have heq' : (b2Coords (Collision.HexGen.longIdx j)).1 • P.root α + (b2Coords (Collision.HexGen.longIdx j)).2 • P.root β =
          (-(b2Coords (Collision.HexGen.longIdx j + 2)).1) • P.root α +
          (-(b2Coords (Collision.HexGen.longIdx j + 2)).2) • P.root β := by rw [heq]; module
      have h := zsmul_linearIndependent hli heq'
      rcases hne2 with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
    · rw [hf (Collision.HexGen.longIdx j), hf (Collision.HexGen.longIdx j + 2),
        show (b2Coords (Collision.HexGen.longIdx j)).1 • P.root α + (b2Coords (Collision.HexGen.longIdx j)).2 • P.root β +
            ((b2Coords (Collision.HexGen.longIdx j + 2)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 2)).2 • P.root β) =
          ((b2Coords (Collision.HexGen.longIdx j)).1 + (b2Coords (Collision.HexGen.longIdx j + 2)).1) • P.root α +
          ((b2Coords (Collision.HexGen.longIdx j)).2 + (b2Coords (Collision.HexGen.longIdx j + 2)).2) • P.root β by module]
      exact hnot_mem _ _ hns
  · intro j
    have hsum1 : (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j + 1)).1 =
          (b2Coords (Collision.HexGen.longIdx j + 2)).1 ∧
        (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j + 1)).2 =
          (b2Coords (Collision.HexGen.longIdx j + 2)).2 := by revert j; decide
    have hns1 : isB2Coord (2 * (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j + 1)).1)
        (2 * (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j + 1)).2) = false := by
      revert j; decide
    have hns2 : isB2Coord ((b2Coords (Collision.HexGen.longIdx j + 3)).1 + 2 * (b2Coords (Collision.HexGen.longIdx j + 1)).1)
        ((b2Coords (Collision.HexGen.longIdx j + 3)).2 + 2 * (b2Coords (Collision.HexGen.longIdx j + 1)).2) = false := by
      revert j; decide
    refine ⟨?_, ?_, ?_⟩
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j + 1), hf (Collision.HexGen.longIdx j + 2), ← hsum1.1, ← hsum1.2]
      module
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j + 1),
        show 2 • ((b2Coords (Collision.HexGen.longIdx j + 3)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 3)).2 • P.root β) +
            ((b2Coords (Collision.HexGen.longIdx j + 1)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 1)).2 • P.root β) =
          (2 * (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j + 1)).1) • P.root α +
          (2 * (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns1
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j + 1),
        show ((b2Coords (Collision.HexGen.longIdx j + 3)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 3)).2 • P.root β) +
            2 • ((b2Coords (Collision.HexGen.longIdx j + 1)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 1)).2 • P.root β) =
          ((b2Coords (Collision.HexGen.longIdx j + 3)).1 + 2 * (b2Coords (Collision.HexGen.longIdx j + 1)).1) • P.root α +
          ((b2Coords (Collision.HexGen.longIdx j + 3)).2 + 2 * (b2Coords (Collision.HexGen.longIdx j + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns2
  · intro j
    have hsum1 : (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j)).1 =
          (b2Coords (Collision.HexGen.longIdx j + 1)).1 ∧
        (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j)).2 =
          (b2Coords (Collision.HexGen.longIdx j + 1)).2 := by revert j; decide
    have hsum2 : 2 * (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j)).1 =
          (b2Coords (Collision.HexGen.longIdx j + 2)).1 ∧
        2 * (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j)).2 =
          (b2Coords (Collision.HexGen.longIdx j + 2)).2 := by revert j; decide
    have hns1 : isB2Coord (3 * (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j)).1)
        (3 * (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j)).2) = false := by
      revert j; decide
    have hns2 : isB2Coord ((b2Coords (Collision.HexGen.longIdx j + 3)).1 + 2 * (b2Coords (Collision.HexGen.longIdx j)).1)
        ((b2Coords (Collision.HexGen.longIdx j + 3)).2 + 2 * (b2Coords (Collision.HexGen.longIdx j)).2) = false := by
      revert j; decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j), hf (Collision.HexGen.longIdx j + 1), ← hsum1.1, ← hsum1.2]
      module
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j), hf (Collision.HexGen.longIdx j + 2), ← hsum2.1, ← hsum2.2]
      module
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j),
        show 3 • ((b2Coords (Collision.HexGen.longIdx j + 3)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 3)).2 • P.root β) +
            ((b2Coords (Collision.HexGen.longIdx j)).1 • P.root α + (b2Coords (Collision.HexGen.longIdx j)).2 • P.root β) =
          (3 * (b2Coords (Collision.HexGen.longIdx j + 3)).1 + (b2Coords (Collision.HexGen.longIdx j)).1) • P.root α +
          (3 * (b2Coords (Collision.HexGen.longIdx j + 3)).2 + (b2Coords (Collision.HexGen.longIdx j)).2) • P.root β by module]
      exact hnot_mem _ _ hns1
    · rw [hf (Collision.HexGen.longIdx j + 3), hf (Collision.HexGen.longIdx j),
        show ((b2Coords (Collision.HexGen.longIdx j + 3)).1 • P.root α +
              (b2Coords (Collision.HexGen.longIdx j + 3)).2 • P.root β) +
            2 • ((b2Coords (Collision.HexGen.longIdx j)).1 • P.root α + (b2Coords (Collision.HexGen.longIdx j)).2 • P.root β) =
          ((b2Coords (Collision.HexGen.longIdx j + 3)).1 + 2 * (b2Coords (Collision.HexGen.longIdx j)).1) • P.root α +
          ((b2Coords (Collision.HexGen.longIdx j + 3)).2 + 2 * (b2Coords (Collision.HexGen.longIdx j)).2) • P.root β by module]
      exact hnot_mem _ _ hns2

/-! ### Case `G₂` -/

private lemma build_G2 {α β : ι}
    (hq : P.pairingIn ℤ β α = -3) :
    ∃ f : ZMod 12 → ι, IsRank2G2 P α β f := by
  classical
  let : P.EmbeddedG2 := ⟨β, α, hq⟩
  have hli : LinearIndependent R ![P.root α, P.root β] :=
    RootPairing.EmbeddedG2.linearIndependent_short_long P
  have hp : P.pairingIn ℤ α β = -1 := RootPairing.EmbeddedG2.pairingIn_short_long P
  let rNeg : ι → ι := fun i => P.reflectionPerm i i
  have hrNeg : ∀ i : ι, P.root (rNeg i) = -P.root i := fun i => by
    simp [rNeg, RootPairing.root_reflectionPerm]
  let r11 := RootPairing.EmbeddedG2.shortAddLong P
  let r21 := RootPairing.EmbeddedG2.twoShortAddLong P
  let r31 := RootPairing.EmbeddedG2.threeShortAddLong P
  let r32 := RootPairing.EmbeddedG2.threeShortAddTwoLong P
  have hr11 : P.root r11 = (1 : ℤ) • P.root α + (1 : ℤ) • P.root β := by
    have h := RootPairing.EmbeddedG2.shortAddLongRoot_eq P
    change P.root r11 = P.root α + P.root β at h
    rw [h]; module
  have hr21 : P.root r21 = (2 : ℤ) • P.root α + (1 : ℤ) • P.root β := by
    have h := RootPairing.EmbeddedG2.twoShortAddLongRoot_eq P
    change P.root r21 = (2 : R) • P.root α + P.root β at h
    rw [h, show (2 : R) = ((2 : ℤ) : R) by norm_num, Int.cast_smul_eq_zsmul]; module
  have hr31 : P.root r31 = (3 : ℤ) • P.root α + (1 : ℤ) • P.root β := by
    have h := RootPairing.EmbeddedG2.threeShortAddLongRoot_eq P
    change P.root r31 = (3 : R) • P.root α + P.root β at h
    rw [h, show (3 : R) = ((3 : ℤ) : R) by norm_num, Int.cast_smul_eq_zsmul]; module
  have hr32 : P.root r32 = (3 : ℤ) • P.root α + (2 : ℤ) • P.root β := by
    have h := RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq P
    change P.root r32 = (3 : R) • P.root α + (2 : R) • P.root β at h
    rw [h, show (3 : R) = ((3 : ℤ) : R) by norm_num, show (2 : R) = ((2 : ℤ) : R) by norm_num,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  have hcoords : ∀ r : ι, ∀ a b : ℤ, P.root r = a • P.root α + b • P.root β →
      isG2Coord a b = true := by
    intro r a b hr
    have hmem : P.root r ∈ RootPairing.EmbeddedG2.allRoots P := by
      by_contra hnot
      have horth := RootPairing.EmbeddedG2.isOrthogonal_short_and_long P hnot
      have hp1 : P.pairingIn ℤ r α = 0 := by
        have h0 : P.pairing r α = 0 := horth.1.1
        rw [← P.algebraMap_pairingIn ℤ] at h0
        exact (FaithfulSMul.algebraMap_injective ℤ R) (by simpa using h0)
      have hp2 : P.pairingIn ℤ r β = 0 := by
        have h0 : P.pairing r β = 0 := horth.2.1
        rw [← P.algebraMap_pairingIn ℤ] at h0
        exact (FaithfulSMul.algebraMap_injective ℤ R) (by simpa using h0)
      have hpa : P.pairingIn ℤ r α = 2 * a - 3 * b := by
        rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hr, hq]; simp; ring
      have hpb : P.pairingIn ℤ r β = -a + 2 * b := by
        rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul hr, hp]; simp; ring
      have hab : a = 0 ∧ b = 0 := by omega
      rw [hab.1, hab.2] at hr
      simp only [zero_smul, add_zero] at hr
      exact P.ne_zero r hr
    rw [RootPairing.EmbeddedG2.allRoots_eq_map_allCoeffs] at hmem
    simp only [List.mem_map, RootPairing.EmbeddedG2.allCoeffs, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨v, hv, heq⟩
    have heq' : a • P.root α + b • P.root β = v 0 • P.root α + v 1 • P.root β := by
      rw [← hr, ← heq, Fintype.linearCombination_apply]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rcases zsmul_linearIndependent hli heq' with ⟨rfl, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  let f : ZMod 12 → ι
    | ⟨0, _⟩ => β
    | ⟨1, _⟩ => r11
    | ⟨2, _⟩ => r32
    | ⟨3, _⟩ => r21
    | ⟨4, _⟩ => r31
    | ⟨5, _⟩ => α
    | ⟨6, _⟩ => rNeg β
    | ⟨7, _⟩ => rNeg r11
    | ⟨8, _⟩ => rNeg r32
    | ⟨9, _⟩ => rNeg r21
    | ⟨10, _⟩ => rNeg r31
    | ⟨11, _⟩ => rNeg α
  have hf : ∀ i : ZMod 12,
      P.root (f i) = (g2Coords i).1 • P.root α + (g2Coords i).2 • P.root β := by
    intro i
    fin_cases i <;> (dsimp [f, g2Coords]; simp [hr11, hr21, hr31, hr32, hrNeg]; try module)
  have hnot_mem : ∀ a b : ℤ, isG2Coord a b = false →
      a • P.root α + b • P.root β ∉ Set.range P.root := by
    rintro a b hfalse ⟨r, hr⟩
    have := hcoords r a b hr
    rw [hfalse] at this; exact Bool.noConfusion this
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨(g2Coords i).1, (g2Coords i).2, hf i⟩
  · rintro r ⟨a, b, hr⟩
    have hdec : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = -1) ∨
        (a = -3 ∧ b = -2) ∨ (a = -2 ∧ b = -1) ∨ (a = -3 ∧ b = -1) ∨ (a = -1 ∧ b = 0) := by
      simpa [isG2Coord, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using
        hcoords r a b hr
    rcases hdec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, P.root.injective (hr.trans (hf 0).symm)⟩
    · exact ⟨1, P.root.injective (hr.trans (hf 1).symm)⟩
    · exact ⟨2, P.root.injective (hr.trans (hf 2).symm)⟩
    · exact ⟨3, P.root.injective (hr.trans (hf 3).symm)⟩
    · exact ⟨4, P.root.injective (hr.trans (hf 4).symm)⟩
    · exact ⟨5, P.root.injective (hr.trans (hf 5).symm)⟩
    · exact ⟨6, P.root.injective (hr.trans (hf 6).symm)⟩
    · exact ⟨7, P.root.injective (hr.trans (hf 7).symm)⟩
    · exact ⟨8, P.root.injective (hr.trans (hf 8).symm)⟩
    · exact ⟨9, P.root.injective (hr.trans (hf 9).symm)⟩
    · exact ⟨10, P.root.injective (hr.trans (hf 10).symm)⟩
    · exact ⟨11, P.root.injective (hr.trans (hf 11).symm)⟩
  · intro i
    have hne1 : g2Coords i ≠ g2Coords (i + 1) := by revert i; decide
    have hne2 : (g2Coords i).1 ≠ -(g2Coords (i + 1)).1 ∨
        (g2Coords i).2 ≠ -(g2Coords (i + 1)).2 := by revert i; decide
    have hns : isG2Coord ((g2Coords i).1 + (g2Coords (i + 1)).1)
        ((g2Coords i).2 + (g2Coords (i + 1)).2) = false := by revert i; decide
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [hf i, hf (i + 1)] at heq
      have h := zsmul_linearIndependent hli heq; exact hne1 (Prod.ext h.1 h.2)
    · intro heq; rw [hf i, hf (i + 1)] at heq
      have heq' : (g2Coords i).1 • P.root α + (g2Coords i).2 • P.root β =
          (-(g2Coords (i + 1)).1) • P.root α + (-(g2Coords (i + 1)).2) • P.root β := by
        rw [heq]; module
      have h := zsmul_linearIndependent hli heq'
      rcases hne2 with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
    · rw [hf i, hf (i + 1),
        show (g2Coords i).1 • P.root α + (g2Coords i).2 • P.root β +
            ((g2Coords (i + 1)).1 • P.root α + (g2Coords (i + 1)).2 • P.root β) =
          ((g2Coords i).1 + (g2Coords (i + 1)).1) • P.root α +
          ((g2Coords i).2 + (g2Coords (i + 1)).2) • P.root β by module]
      exact hnot_mem _ _ hns
  · intro j
    have hne1 : g2Coords (longIdx12 j) ≠ g2Coords (longIdx12 j + 2) := by revert j; decide
    have hne2 : (g2Coords (longIdx12 j)).1 ≠ -(g2Coords (longIdx12 j + 2)).1 ∨
        (g2Coords (longIdx12 j)).2 ≠ -(g2Coords (longIdx12 j + 2)).2 := by revert j; decide
    have hns : isG2Coord ((g2Coords (longIdx12 j)).1 + (g2Coords (longIdx12 j + 2)).1)
        ((g2Coords (longIdx12 j)).2 + (g2Coords (longIdx12 j + 2)).2) = false := by revert j; decide
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [hf (longIdx12 j), hf (longIdx12 j + 2)] at heq
      have h := zsmul_linearIndependent hli heq; exact hne1 (Prod.ext h.1 h.2)
    · intro heq; rw [hf (longIdx12 j), hf (longIdx12 j + 2)] at heq
      have heq' : (g2Coords (longIdx12 j)).1 • P.root α + (g2Coords (longIdx12 j)).2 • P.root β =
          (-(g2Coords (longIdx12 j + 2)).1) • P.root α +
          (-(g2Coords (longIdx12 j + 2)).2) • P.root β := by rw [heq]; module
      have h := zsmul_linearIndependent hli heq'
      rcases hne2 with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
    · rw [hf (longIdx12 j), hf (longIdx12 j + 2),
        show (g2Coords (longIdx12 j)).1 • P.root α + (g2Coords (longIdx12 j)).2 • P.root β +
            ((g2Coords (longIdx12 j + 2)).1 • P.root α +
              (g2Coords (longIdx12 j + 2)).2 • P.root β) =
          ((g2Coords (longIdx12 j)).1 + (g2Coords (longIdx12 j + 2)).1) • P.root α +
          ((g2Coords (longIdx12 j)).2 + (g2Coords (longIdx12 j + 2)).2) • P.root β by module]
      exact hnot_mem _ _ hns
  · intro i
    have hne1 : g2Coords i ≠ g2Coords (i + 3) := by revert i; decide
    have hne2 : (g2Coords i).1 ≠ -(g2Coords (i + 3)).1 ∨
        (g2Coords i).2 ≠ -(g2Coords (i + 3)).2 := by revert i; decide
    have hns : isG2Coord ((g2Coords i).1 + (g2Coords (i + 3)).1)
        ((g2Coords i).2 + (g2Coords (i + 3)).2) = false := by revert i; decide
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [hf i, hf (i + 3)] at heq
      have h := zsmul_linearIndependent hli heq; exact hne1 (Prod.ext h.1 h.2)
    · intro heq; rw [hf i, hf (i + 3)] at heq
      have heq' : (g2Coords i).1 • P.root α + (g2Coords i).2 • P.root β =
          (-(g2Coords (i + 3)).1) • P.root α + (-(g2Coords (i + 3)).2) • P.root β := by
        rw [heq]; module
      have h := zsmul_linearIndependent hli heq'
      rcases hne2 with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
    · rw [hf i, hf (i + 3),
        show (g2Coords i).1 • P.root α + (g2Coords i).2 • P.root β +
            ((g2Coords (i + 3)).1 • P.root α + (g2Coords (i + 3)).2 • P.root β) =
          ((g2Coords i).1 + (g2Coords (i + 3)).1) • P.root α +
          ((g2Coords i).2 + (g2Coords (i + 3)).2) • P.root β by module]
      exact hnot_mem _ _ hns
  · intro j
    have hsum1 : (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 1)).1 =
          (g2Coords (longIdx12 j)).1 ∧
        (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 1)).2 =
          (g2Coords (longIdx12 j)).2 := by revert j; decide
    have hns1 : isG2Coord (2 * (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 1)).1)
        (2 * (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 1)).2) = false := by
      revert j; decide
    have hns2 : isG2Coord ((g2Coords (longIdx12 j - 1)).1 + 2 * (g2Coords (longIdx12 j + 1)).1)
        ((g2Coords (longIdx12 j - 1)).2 + 2 * (g2Coords (longIdx12 j + 1)).2) = false := by
      revert j; decide
    refine ⟨?_, ?_, ?_⟩
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 1), hf (longIdx12 j), ← hsum1.1, ← hsum1.2]
      module
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 1),
        show 2 • ((g2Coords (longIdx12 j - 1)).1 • P.root α +
              (g2Coords (longIdx12 j - 1)).2 • P.root β) +
            ((g2Coords (longIdx12 j + 1)).1 • P.root α +
              (g2Coords (longIdx12 j + 1)).2 • P.root β) =
          (2 * (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 1)).1) • P.root α +
          (2 * (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 1)).2) • P.root β from by
            module
      ]
      exact hnot_mem _ _ hns1
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 1),
        show ((g2Coords (longIdx12 j - 1)).1 • P.root α +
              (g2Coords (longIdx12 j - 1)).2 • P.root β) +
            2 • ((g2Coords (longIdx12 j + 1)).1 • P.root α +
              (g2Coords (longIdx12 j + 1)).2 • P.root β) =
          ((g2Coords (longIdx12 j - 1)).1 + 2 * (g2Coords (longIdx12 j + 1)).1) • P.root α +
          ((g2Coords (longIdx12 j - 1)).2 + 2 * (g2Coords (longIdx12 j + 1)).2) • P.root β from by
            module
      ]
      exact hnot_mem _ _ hns2
  · intro j
    have hsum1 : (g2Coords (longIdx12 j - 2)).1 + (g2Coords (longIdx12 j + 2)).1 =
          (g2Coords (longIdx12 j)).1 ∧
        (g2Coords (longIdx12 j - 2)).2 + (g2Coords (longIdx12 j + 2)).2 =
          (g2Coords (longIdx12 j)).2 := by revert j; decide
    have hns1 : isG2Coord (2 * (g2Coords (longIdx12 j - 2)).1 + (g2Coords (longIdx12 j + 2)).1)
        (2 * (g2Coords (longIdx12 j - 2)).2 + (g2Coords (longIdx12 j + 2)).2) = false := by
      revert j; decide
    have hns2 : isG2Coord ((g2Coords (longIdx12 j - 2)).1 + 2 * (g2Coords (longIdx12 j + 2)).1)
        ((g2Coords (longIdx12 j - 2)).2 + 2 * (g2Coords (longIdx12 j + 2)).2) = false := by
      revert j; decide
    refine ⟨?_, ?_, ?_⟩
    · rw [hf (longIdx12 j - 2), hf (longIdx12 j + 2), hf (longIdx12 j), ← hsum1.1, ← hsum1.2]
      module
    · rw [hf (longIdx12 j - 2), hf (longIdx12 j + 2),
        show 2 • ((g2Coords (longIdx12 j - 2)).1 • P.root α +
              (g2Coords (longIdx12 j - 2)).2 • P.root β) +
            ((g2Coords (longIdx12 j + 2)).1 • P.root α +
              (g2Coords (longIdx12 j + 2)).2 • P.root β) =
          (2 * (g2Coords (longIdx12 j - 2)).1 + (g2Coords (longIdx12 j + 2)).1) • P.root α +
          (2 * (g2Coords (longIdx12 j - 2)).2 + (g2Coords (longIdx12 j + 2)).2) • P.root β from by
            module
      ]
      exact hnot_mem _ _ hns1
    · rw [hf (longIdx12 j - 2), hf (longIdx12 j + 2),
        show ((g2Coords (longIdx12 j - 2)).1 • P.root α +
              (g2Coords (longIdx12 j - 2)).2 • P.root β) +
            2 • ((g2Coords (longIdx12 j + 2)).1 • P.root α +
              (g2Coords (longIdx12 j + 2)).2 • P.root β) =
          ((g2Coords (longIdx12 j - 2)).1 + 2 * (g2Coords (longIdx12 j + 2)).1) • P.root α +
          ((g2Coords (longIdx12 j - 2)).2 + 2 * (g2Coords (longIdx12 j + 2)).2) • P.root β from by
            module
      ]
      exact hnot_mem _ _ hns2
  · intro j
    have hsum1 : (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 3)).1 =
          (g2Coords (longIdx12 j + 1)).1 ∧
        (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 3)).2 =
          (g2Coords (longIdx12 j + 1)).2 := by revert j; decide
    have hsum2 : 2 * (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 3)).1 =
          (g2Coords (longIdx12 j)).1 ∧
        2 * (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 3)).2 =
          (g2Coords (longIdx12 j)).2 := by revert j; decide
    have hsum3 : (g2Coords (longIdx12 j - 1)).1 + 2 * (g2Coords (longIdx12 j + 3)).1 =
          (g2Coords (longIdx12 j + 2)).1 ∧
        (g2Coords (longIdx12 j - 1)).2 + 2 * (g2Coords (longIdx12 j + 3)).2 =
          (g2Coords (longIdx12 j + 2)).2 := by revert j; decide
    have hns1 : isG2Coord (3 * (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 3)).1)
        (3 * (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 3)).2) = false := by
      revert j; decide
    have hns2 : isG2Coord ((g2Coords (longIdx12 j - 1)).1 + 3 * (g2Coords (longIdx12 j + 3)).1)
        ((g2Coords (longIdx12 j - 1)).2 + 3 * (g2Coords (longIdx12 j + 3)).2) = false := by
      revert j; decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 3), hf (longIdx12 j + 1), ← hsum1.1, ← hsum1.2]
      module
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 3), hf (longIdx12 j), ← hsum2.1, ← hsum2.2]
      module
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 3), hf (longIdx12 j + 2), ← hsum3.1, ← hsum3.2]
      module
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 3),
        show 3 • ((g2Coords (longIdx12 j - 1)).1 • P.root α +
              (g2Coords (longIdx12 j - 1)).2 • P.root β) +
            ((g2Coords (longIdx12 j + 3)).1 • P.root α +
              (g2Coords (longIdx12 j + 3)).2 • P.root β) =
          (3 * (g2Coords (longIdx12 j - 1)).1 + (g2Coords (longIdx12 j + 3)).1) • P.root α +
          (3 * (g2Coords (longIdx12 j - 1)).2 + (g2Coords (longIdx12 j + 3)).2) • P.root β from by
            module
      ]
      exact hnot_mem _ _ hns1
    · rw [hf (longIdx12 j - 1), hf (longIdx12 j + 3),
        show ((g2Coords (longIdx12 j - 1)).1 • P.root α +
              (g2Coords (longIdx12 j - 1)).2 • P.root β) +
            3 • ((g2Coords (longIdx12 j + 3)).1 • P.root α +
              (g2Coords (longIdx12 j + 3)).2 • P.root β) =
          ((g2Coords (longIdx12 j - 1)).1 + 3 * (g2Coords (longIdx12 j + 3)).1) • P.root α +
          ((g2Coords (longIdx12 j - 1)).2 + 3 * (g2Coords (longIdx12 j + 3)).2) • P.root β from by
            module
      ]
      exact hnot_mem _ _ hns2

/-! ### Complete rank-2 classification for any pair `α, β` with `α + β ∈ Φ` -/

/-- Whenever `P.root α + P.root β ∈ Set.range P.root` in a finite reduced crystallographic
`RootPairing`, `rank2Span P α β` is an exact `A₂`, `B₂`, or `G₂` rank-2 subsystem. -/
theorem rank2_classification {α β : ι}
    (hsum : P.root α + P.root β ∈ Set.range P.root) :
    (∃ f : ZMod 6 → ι, IsRank2A2 P α β f) ∨
      (∃ f : ZMod 8 → ι, IsRank2B2 P α β f) ∨
      (∃ f : ZMod 12 → ι, IsRank2G2 P α β f) := by
  have hli : LinearIndependent R ![P.root α, P.root β] :=
    P.linearIndependent_of_add_mem_range_root' hsum
  have hne : P.root α ≠ P.root β := by
    intro h
    have := zsmul_linearIndependent hli
      (by simpa using h : (1 : ℤ) • P.root α + (0 : ℤ) • P.root β =
        (0 : ℤ) • P.root α + (1 : ℤ) • P.root β)
    omega
  have hnen : P.root α ≠ -P.root β := by
    intro h
    have := zsmul_linearIndependent hli
      (by rw [h]; module : (1 : ℤ) • P.root α + (0 : ℤ) • P.root β =
        (0 : ℤ) • P.root α + (-1 : ℤ) • P.root β)
    omega
  obtain ⟨γ, hγ⟩ := hsum
  have hγ_ne_α : P.root γ ≠ P.root α := by
    intro h; rw [hγ] at h
    have : P.root β = 0 := add_left_cancel (h.trans (add_zero _).symm)
    exact P.ne_zero β this
  have hγ_nen_α : P.root γ ≠ -P.root α := by
    intro h; rw [hγ] at h
    have heq : (2 : ℤ) • P.root α + (1 : ℤ) • P.root β =
        (0 : ℤ) • P.root α + (0 : ℤ) • P.root β := by
      have h1 : (2 : ℤ) • P.root α + (1 : ℤ) • P.root β = P.root α + (P.root α + P.root β) := by
        module
      rw [h1, h]; module
    have := zsmul_linearIndependent hli heq
    omega
  have hγ_ne_β : P.root γ ≠ P.root β := by
    intro h; rw [hγ] at h
    have : P.root α = 0 := add_right_cancel (h.trans (zero_add _).symm)
    exact P.ne_zero α this
  have hγ_nen_β : P.root γ ≠ -P.root β := by
    intro h; rw [hγ] at h
    have heq : (1 : ℤ) • P.root α + (2 : ℤ) • P.root β =
        (0 : ℤ) • P.root α + (0 : ℤ) • P.root β := by
      have h1 : (1 : ℤ) • P.root α + (2 : ℤ) • P.root β = (P.root α + P.root β) + P.root β := by
        module
      rw [h1, h]; module
    have := zsmul_linearIndependent hli heq
    omega
  have hpair_γa : P.pairingIn ℤ γ α = 2 + P.pairingIn ℤ β α := by
    rw [P.pairingIn_eq_add_of_root_eq_add hγ]; simp
  have hpair_γb : P.pairingIn ℤ γ β = P.pairingIn ℤ α β + 2 := by
    rw [P.pairingIn_eq_add_of_root_eq_add hγ]; simp
  have hb_γa := pairingIn_abs_le_three_of_ne hγ_ne_α hγ_nen_α
  have hb_γb := pairingIn_abs_le_three_of_ne hγ_ne_β hγ_nen_β
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' α β hne hnen
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact Or.inr (Or.inl (build_B2 ⟨γ, hγ⟩ hp hq))
  · let γneg : ι := P.reflectionPerm γ γ
    have hγneg : P.root γneg = -P.root γ := by simp [γneg, RootPairing.root_reflectionPerm]
    have hq' : P.pairingIn ℤ γneg α = -3 := by
      simp only [γneg, RootPairing.pairingIn_reflectionPerm_self_left, hpair_γa, hq]
      norm_num
    have hspan : rank2Span P α β = rank2Span P α γneg :=
      rank2Span_eq_of_basis_change
        ⟨1, 0, by simp⟩ ⟨-1, -1, by rw [hγneg, hγ]; module⟩
        ⟨1, 0, by simp⟩ ⟨-1, -1, by rw [hγneg, hγ]; module⟩
    obtain ⟨f, hf⟩ := build_G2 hq'
    exact Or.inr (Or.inr ⟨f, transfer_G2 hspan hf⟩)
  · by_cases h21 : 2 • P.root α + P.root β ∈ Set.range P.root
    · obtain ⟨δ, hδ⟩ := h21
      let δneg : ι := P.reflectionPerm δ δ
      have hδneg : P.root δneg = -P.root δ := by simp [δneg, RootPairing.root_reflectionPerm]
      have hδ_pair : P.pairingIn ℤ δ α = 3 := by
        have h1 : P.root δ = (2 : ℤ) • P.root α + (1 : ℤ) • P.root β := by rw [hδ]; module
        rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul h1, hq]; simp
      have hq' : P.pairingIn ℤ δneg α = -3 := by
        simp only [δneg, RootPairing.pairingIn_reflectionPerm_self_left, hδ_pair]
      have hspan : rank2Span P α β = rank2Span P α δneg :=
        rank2Span_eq_of_basis_change
          ⟨1, 0, by simp⟩ ⟨-2, -1, by rw [hδneg, hδ]; module⟩
          ⟨1, 0, by simp⟩ ⟨-2, -1, by rw [hδneg, hδ]; module⟩
      obtain ⟨f, hf⟩ := build_G2 hq'
      exact Or.inr (Or.inr ⟨f, transfer_G2 hspan hf⟩)
    · by_cases h12 : P.root α + 2 • P.root β ∈ Set.range P.root
      · obtain ⟨δ, hδ⟩ := h12
        let δneg : ι := P.reflectionPerm δ δ
        have hδneg : P.root δneg = -P.root δ := by simp [δneg, RootPairing.root_reflectionPerm]
        have hδ_pair : P.pairingIn ℤ δ β = 3 := by
          have h1 : P.root δ = (1 : ℤ) • P.root α + (2 : ℤ) • P.root β := by rw [hδ]; module
          rw [P.pairingIn_eq_add_of_root_eq_smul_add_smul h1, hp]; simp
        have hq' : P.pairingIn ℤ δneg β = -3 := by
          simp only [δneg, RootPairing.pairingIn_reflectionPerm_self_left, hδ_pair]
        have hspan : rank2Span P α β = rank2Span P β δneg :=
          rank2Span_eq_of_basis_change
            ⟨0, 1, by simp⟩ ⟨-1, -2, by rw [hδneg, hδ]; module⟩
            ⟨-2, -1, by rw [hδneg, hδ]; module⟩ ⟨1, 0, by simp⟩
        obtain ⟨f, hf⟩ := build_G2 hq'
        exact Or.inr (Or.inr ⟨f, transfer_G2 hspan hf⟩)
      · exact Or.inl (build_A2 ⟨γ, hγ⟩ hp hq h21 h12)
  · omega
  · omega
  · have hsum' : P.root α + P.root γ ∈ Set.range P.root := by
      refine ⟨P.reflectionPerm α β, ?_⟩
      rw [root_reflection_eq P, hq, hγ]; module
    have hq' : P.pairingIn ℤ γ α = 0 := by omega
    have hp' : P.pairingIn ℤ α γ = 0 := by
      have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
      exact (P.pairingIn_eq_zero_iff (S := ℤ)).mp hq'
    have hspan : rank2Span P α β = rank2Span P α γ :=
      rank2Span_eq_of_basis_change
        ⟨1, 0, by simp⟩ ⟨1, 1, by rw [hγ]; module⟩
        ⟨1, 0, by simp⟩ ⟨-1, 1, by rw [hγ]; module⟩
    obtain ⟨f, hf⟩ := build_B2 hsum' hp' hq'
    exact Or.inr (Or.inl ⟨f, transfer_B2 hspan hf⟩)
  · have hsum' : P.root β + P.root γ ∈ Set.range P.root := by
      refine ⟨P.reflectionPerm β α, ?_⟩
      rw [root_reflection_eq P, hp, hγ]; module
    have hq' : P.pairingIn ℤ γ β = 0 := by omega
    have hp' : P.pairingIn ℤ β γ = 0 := by
      have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
      exact (P.pairingIn_eq_zero_iff (S := ℤ)).mp hq'
    have hspan : rank2Span P α β = rank2Span P β γ :=
      rank2Span_eq_of_basis_change
        ⟨0, 1, by simp⟩ ⟨1, 1, by rw [hγ]; module⟩
        ⟨-1, 1, by rw [hγ]; module⟩ ⟨1, 0, by simp⟩
    obtain ⟨f, hf⟩ := build_B2 hsum' hp' hq'
    exact Or.inr (Or.inl ⟨f, transfer_B2 hspan hf⟩)
  · omega
  · omega
  · exact Or.inr (Or.inr (build_G2 hq))
  · have hspan : rank2Span P α β = rank2Span P β α :=
      rank2Span_eq_of_basis_change ⟨0, 1, by simp⟩ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ ⟨1, 0, by simp⟩
    obtain ⟨f, hf⟩ := build_G2 hp
    exact Or.inr (Or.inr ⟨f, transfer_G2 hspan hf⟩)

end Helpers

end Collision.Chevalley.Proof
