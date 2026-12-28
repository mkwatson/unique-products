/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Hyperbolic3.PeakFree.Game
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Torsion

import Mathlib.Tactic.Group

/-!
# Combinatorial Peak-Free Pairings and Right-Angled Artin Group Definitions

This module defines `CubeUP.OrderedPairing`, `CubeUP.IsCombPeakFree`, `CubeUP.RAAG`, and
`CubeUP.IsBiOrderable`, together with soundness of combinatorial peak-freeness
(`CubeUP.PeakGame.uniqueProds_of_isCombPeakFree`) and basic bi-orderability constructors
(`CubeUP.SolvableBiOrder.biOrderOfPosCone`, `isBiOrderable_of_injective`,
`isLeftOrderable_of_isBiOrderable`).
-/

@[expose] public section

universe u v w

namespace CubeUP

/-- A `G`-action on a nonempty set `Z` equipped with a `G`-invariant pairing `μ : Z → Z → α`
taking values in a linearly ordered type `α`. -/
structure OrderedPairing (G : Type u) (Z : Type v) (α : Type w) [Group G] [LinearOrder α] where
  /-- Nonemptiness of the carrier `Z`. -/
  nonempty : Nonempty Z
  /-- Left action of `G` on `Z`. -/
  act : G → Z → Z
  /-- Identity acts trivially. -/
  act_one : ∀ z : Z, act 1 z = z
  /-- Action respects group multiplication. -/
  act_mul : ∀ g h : G, ∀ z : Z, act (g * h) z = act g (act h z)
  /-- `G`-invariant order-valued pairing on `Z × Z`. -/
  μ : Z → Z → α
  /-- Invariance of `μ` under the diagonal `G`-action. -/
  μ_inv : ∀ g : G, ∀ u v : Z, μ (act g u) (act g v) = μ u v

/-- A combinatorial bad triple `(g, p, q)` for `P`: `g ≠ 1` with both cross-values at most
`P.μ p q`. -/
def CombBadTriple {G : Type u} {Z : Type v} {α : Type w} [Group G] [LinearOrder α]
    (P : OrderedPairing G Z α) (g : G) (p q : Z) : Prop :=
  g ≠ 1 ∧ P.μ (P.act g p) q ≤ P.μ p q ∧ P.μ p (P.act g q) ≤ P.μ p q

/-- Well-founded simultaneous-mate peak-refutation game for an `OrderedPairing`. -/
inductive CombPeakClosed {G : Type u} {Z : Type v} {α : Type w}
    [Group G] [LinearOrder α] [DecidableEq G]
    (P : OrderedPairing G Z α) (p q : Z) : Finset G → Finset G → Prop
  | prune {S T : Finset G} (x y : G) (hx : x ∈ S) (hy : y ∈ T)
      (hgt : P.μ p q < P.μ (P.act x p) (P.act y q)) :
      CombPeakClosed P p q S T
  | branch {S T : Finset G} (x y : G) (hx : x ∈ S) (hy : y ∈ T)
      (hsteps : ∀ h : G, h ≠ 1 →
        (∀ t ∈ T, P.μ (P.act (h * x) p) (P.act t q) ≤ P.μ p q) →
        (∀ s ∈ S, P.μ (P.act s p) (P.act (h * y) q) ≤ P.μ p q) →
        CombPeakClosed P p q (insert (h * x) S) (insert (h * y) T)) :
      CombPeakClosed P p q S T

/-- Unbounded combinatorial peak-freeness: every bad triple closes in `CombPeakClosed`. -/
def IsCombPeakFree {G : Type u} {Z : Type v} {α : Type w} [Group G] [LinearOrder α]
    (P : OrderedPairing G Z α) : Prop :=
  letI := Classical.decEq G
  ∀ g : G, ∀ p q : Z, CombBadTriple P g p q → CombPeakClosed P p q {1, g} {1, g}

/-- Commutator relator set `{[u, v] | Γ.Adj u v}` of the Right-Angled Artin Group on `Γ`. -/
def raagRels {V : Type u} (Γ : SimpleGraph V) : Set (FreeGroup V) :=
  {g | ∃ u v : V, Γ.Adj u v ∧
    g = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

/-- The Right-Angled Artin Group `A_Γ` associated with an arbitrary simple graph `Γ`. -/
abbrev RAAG {V : Type u} (Γ : SimpleGraph V) : Type u :=
  PresentedGroup (raagRels Γ)

/-- A group `G` is *bi-orderable* if it admits a linear order that is both left- and
right-invariant. -/
def IsBiOrderable (G : Type u) [Group G] : Prop :=
  ∃ (_ : LinearOrder G), MulLeftStrictMono G ∧ MulRightStrictMono G

end CubeUP

namespace CubeUP.PeakGame

open Finset UPMech CubeUP

/-- Soundness of `CombPeakClosed`: a closed configuration `(S, T)` cannot embed inside a bounded
simultaneous-mate witness `(U, V)`. -/
lemma combPeakClosed_sound {G : Type u} {Z : Type v} {α : Type w}
    [Group G] [LinearOrder α] [DecidableEq G]
    (P : OrderedPairing G Z α) {p q : Z} {U V S T : Finset G}
    (hclosed : CombPeakClosed P p q S T)
    (hfails : UPMech.Fails U V)
    (htop : ∀ x ∈ U, ∀ y ∈ V, P.μ (P.act x p) (P.act y q) ≤ P.μ p q)
    (hSU : S ⊆ U) (hTV : T ⊆ V) : False := by
  induction hclosed with
  | prune x y hx hy hgt =>
    exact hgt.not_ge (htop x (hSU hx) y (hTV hy))
  | branch x y hx hy _ ih =>
    obtain ⟨h, hh, hhx, hhy⟩ := hfails.2.2 x (hSU hx) y (hTV hy)
    exact ih h hh
      (fun t ht ↦ htop (h * x) hhx t (hTV ht))
      (fun s hs ↦ htop s (hSU hs) (h * y) hhy)
      (insert_subset hhx hSU) (insert_subset hhy hTV)

/-- Every group with `UniqueProds` is torsion-free (`IsMulTorsionFree`). -/
lemma isMulTorsionFree_of_uniqueProds {G : Type u} [Group G] (hup : UniqueProds G) :
    IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    classical
    let g : G := a * b⁻¹
    have hgn : g ^ n = 1 := by
      have hcomm : Commute a b⁻¹ := hab.inv_right
      rw [hcomm.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hgpow_mod : ∀ m : ℕ, g ^ (m % n) = g ^ m := by
      intro m
      conv_rhs => rw [← Nat.div_add_mod m n]
      rw [pow_add, pow_mul, hgn, one_pow, one_mul]
    have hg1 : g = 1 := by
      by_contra hgne
      let A : Finset G := (range n).image fun k ↦ g ^ k
      have hAne : A.Nonempty :=
        ⟨1, mem_image.mpr ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hn), pow_zero g⟩⟩
      obtain ⟨x, hx, y, hy, huniq⟩ := hup.uniqueMul_of_nonempty hAne hAne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have hx' : g ^ ((i + 1) % n) ∈ A :=
        mem_image.mpr ⟨(i + 1) % n, mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)), rfl⟩
      have hy' : g ^ ((j + n - 1) % n) ∈ A :=
        mem_image.mpr ⟨(j + n - 1) % n, mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)), rfl⟩
      have hmul : g ^ ((i + 1) % n) * g ^ ((j + n - 1) % n) = g ^ i * g ^ j := by
        rw [hgpow_mod, hgpow_mod, ← pow_add, ← pow_add]
        have heq : i + 1 + (j + n - 1) = (i + j) + n := by omega
        rw [heq, pow_add, hgn, mul_one]
      have hsame := (huniq hx' hy' hmul).1
      rw [hgpow_mod, pow_succ'] at hsame
      exact hgne (mul_right_cancel (hsame.trans (one_mul (g ^ i)).symm))
    exact mul_inv_eq_one.mp hg1

/-- Unbounded combinatorial peak-freeness implies `UniqueProds G` and `IsMulTorsionFree G`. -/
theorem uniqueProds_of_isCombPeakFree {G : Type u} {Z : Type v} {α : Type w}
    [Group G] [LinearOrder α] (P : OrderedPairing G Z α) (hpf : IsCombPeakFree P) :
    UniqueProds G ∧ IsMulTorsionFree G := by
  classical
  have hup : UniqueProds G := by
    by_contra hnu
    obtain ⟨X, Y, hX, hY, hfail⟩ := UPMech.Game.exists_fails_of_not_uniqueProds hnu
    let z₀ : Z := Classical.choice P.nonempty
    obtain ⟨⟨x₀, y₀⟩, hxy₀, hbest⟩ :=
      Finset.exists_max_image (X ×ˢ Y) (fun z ↦ P.μ (P.act z.1 z₀) (P.act z.2 z₀))
        (hX.product hY)
    obtain ⟨hx₀, hy₀⟩ := mem_product.mp hxy₀
    obtain ⟨g, hg, hgx₀, hgy₀⟩ := hfail x₀ hx₀ y₀ hy₀
    let p : Z := P.act x₀ z₀
    let q : Z := P.act y₀ z₀
    have hhigh : ∀ a ∈ X, ∀ b ∈ Y, P.μ (P.act a z₀) (P.act b z₀) ≤ P.μ p q :=
      fun a ha b hb ↦ hbest (a, b) (mem_product.mpr ⟨ha, hb⟩)
    have hle₁ : P.μ (P.act g p) q ≤ P.μ p q := by
      dsimp only [p, q]
      rw [← P.act_mul]
      exact hhigh (g * x₀) hgx₀ y₀ hy₀
    have hle₂ : P.μ p (P.act g q) ≤ P.μ p q := by
      dsimp only [p, q]
      rw [← P.act_mul]
      exact hhigh x₀ hx₀ (g * y₀) hgy₀
    have hclosed : CombPeakClosed P p q {1, g} {1, g} := hpf g p q ⟨hg, hle₁, hle₂⟩
    let U : Finset G := X.image (· * x₀⁻¹)
    let V : Finset G := Y.image (· * y₀⁻¹)
    have hU (a : G) : a ∈ U ↔ a * x₀ ∈ X := by
      constructor
      · intro ha
        obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
        simpa using hc
      · intro ha
        exact mem_image.mpr ⟨a * x₀, ha, by simp⟩
    have hV (b : G) : b ∈ V ↔ b * y₀ ∈ Y := by
      constructor
      · intro hb
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
        simpa using hc
      · intro hb
        exact mem_image.mpr ⟨b * y₀, hb, by simp⟩
    have h1U : (1 : G) ∈ U := (hU 1).mpr (by simpa using hx₀)
    have hgU : g ∈ U := (hU g).mpr hgx₀
    have h1V : (1 : G) ∈ V := (hV 1).mpr (by simpa using hy₀)
    have hgV : g ∈ V := (hV g).mpr hgy₀
    have hFailsUV : UPMech.Fails U V := by
      refine ⟨⟨1, h1U⟩, ⟨1, h1V⟩, fun a ha b hb ↦ ?_⟩
      obtain ⟨k, hk, hka, hkb⟩ := hfail (a * x₀) ((hU a).mp ha) (b * y₀) ((hV b).mp hb)
      exact ⟨k, hk, (hU _).mpr (by rwa [mul_assoc]), (hV _).mpr (by rwa [mul_assoc])⟩
    have htopUV : ∀ a ∈ U, ∀ b ∈ V, P.μ (P.act a p) (P.act b q) ≤ P.μ p q := by
      intro a ha b hb
      dsimp only [p, q]
      rw [← P.act_mul, ← P.act_mul]
      exact hhigh _ ((hU a).mp ha) _ ((hV b).mp hb)
    exact combPeakClosed_sound P hclosed hFailsUV htopUV
      (insert_subset h1U (singleton_subset_iff.mpr hgU))
      (insert_subset h1V (singleton_subset_iff.mpr hgV))
  exact ⟨hup, isMulTorsionFree_of_uniqueProds hup⟩

end CubeUP.PeakGame

namespace CubeUP.SolvableBiOrder

open CubeUP

/-- Construct a bi-order (`LinearOrder G`, `MulLeftStrictMono G`, `MulRightStrictMono G`) from a
conjugation-invariant positive cone `P : Set G`. -/
noncomputable def biOrderOfPosCone {G : Type u} [Group G] (P : Set G)
    (h1 : (1 : G) ∉ P)
    (hmul : ∀ a b : G, a ∈ P → b ∈ P → a * b ∈ P)
    (hconj : ∀ g a : G, a ∈ P → g * a * g⁻¹ ∈ P)
    (htri : ∀ a : G, a ≠ 1 → a ∈ P ∨ a⁻¹ ∈ P) :
    {ord : LinearOrder G // @MulLeftStrictMono G _ ord.toLT ∧ @MulRightStrictMono G _ ord.toLT ∧
      ∀ x y : G, @LT.lt G ord.toLT x y ↔ x⁻¹ * y ∈ P} := by
  classical
  have hnot_both : ∀ a : G, a ∈ P → a⁻¹ ∉ P := fun a ha hia ↦
    h1 (by simpa [mul_inv_cancel] using hmul a a⁻¹ ha hia)
  let leR (a b : G) : Prop := a = b ∨ a⁻¹ * b ∈ P
  let ltR (a b : G) : Prop := a⁻¹ * b ∈ P
  have hlt_iff : ∀ a b : G, ltR a b ↔ leR a b ∧ ¬ leR b a := by
    intro a b
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (rfl | hba)
      · change _⁻¹ * _ ∈ P at hab
        rw [inv_mul_cancel] at hab; exact h1 hab
      · have heq : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
        exact hnot_both (a⁻¹ * b) hab (heq ▸ hba)
    · rintro ⟨rfl | hab, hnba⟩
      · exact (hnba (Or.inl rfl)).elim
      · exact hab
  let hord : LinearOrder G :=
    { le := leR
      lt := ltR
      le_refl := fun a ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · right
            have heq : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
            rw [heq]; exact hmul _ _ hab hbc
      lt_iff_le_not_ge := hlt_iff
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · have heq : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
            exact (hnot_both _ hab (heq ▸ hba)).elim
      le_total := fun a b ↦ by
        by_cases heq : a = b
        · exact Or.inl (Or.inl heq)
        · have hne : a⁻¹ * b ≠ 1 := fun h ↦ heq (inv_mul_eq_one.mp h)
          rcases htri (a⁻¹ * b) hne with hpos | hneg
          · exact Or.inl (Or.inr hpos)
          · right; right
            have hinv : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
            rwa [← hinv]
      toDecidableLE := Classical.decRel _ }
  refine ⟨hord, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
  · refine ⟨fun a b c hbc ↦ ?_⟩
    change (a * b)⁻¹ * (a * c) ∈ P
    have heq : (a * b)⁻¹ * (a * c) = b⁻¹ * c := by group
    rw [heq]; exact hbc
  · refine ⟨fun a b c hbc ↦ ?_⟩
    change (b * a)⁻¹ * (c * a) ∈ P
    have heq : (b * a)⁻¹ * (c * a) = a⁻¹ * (b⁻¹ * c) * a⁻¹⁻¹ := by group
    rw [heq]; exact hconj a⁻¹ _ hbc

/-- Bi-orderability pulls back along injective group homomorphisms. -/
lemma isBiOrderable_of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) (hG : IsBiOrderable G) :
    IsBiOrderable H := by
  obtain ⟨instLO, hL, hR⟩ := hG
  let ordH : LinearOrder H := LinearOrder.lift' f hf
  refine ⟨ordH, ⟨fun a b c hbc ↦ ?_⟩, ⟨fun a b c hbc ↦ ?_⟩⟩
  · change f (a * b) < f (a * c)
    rw [map_mul, map_mul]
    exact hL.elim (f a) (show f b < f c from hbc)
  · change f (b * a) < f (c * a)
    rw [map_mul, map_mul]
    exact hR.elim (f a) (show f b < f c from hbc)

/-- Every bi-orderable group is left-orderable (`Collision.IsLeftOrderable`). -/
lemma isLeftOrderable_of_isBiOrderable {G : Type u} [Group G] (hbi : IsBiOrderable G) :
    Collision.IsLeftOrderable G := by
  obtain ⟨instLO, hL, _⟩ := hbi
  exact ⟨instLO, hL⟩

end CubeUP.SolvableBiOrder
