/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.SmallCancellation.SignLaw.CubeDeps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weakly Diffuse Actions and Inversion-Free Simplicial Tree Actions

Provides `CubeUP.IsWeaklyDiffuseAction`, `CubeUP.IsDiffuseAction`,
`CubeUP.IsInversionFreeGraphAction`, `CubeUP.linkAction`, basic tree path utilities in
`CubeUP.SimplicialTree`, and the descent theorems
`CubeUP.WeaklyDiffuse.uniqueProds_of_isWeaklyDiffuseAction` and
`CubeUP.WeaklyDiffuse.isDiffuseAction_of_tree_link_diffuse`.
-/

@[expose] public section

universe u v

namespace CubeUP

/-- A `G`-action on `V` is *weakly diffuse* (Bowditch 2000, Linnell–Witte Morris 2014) if every
nonempty finite subset `A ⊆ V` contains an extremal point `a ∈ A`. -/
def IsWeaklyDiffuseAction (G : Type u) (V : Type v) [Group G] [MulAction G V] : Prop :=
  ∀ A : Finset V, A.Nonempty →
    ∃ a ∈ A, ∀ g : G, g • a ≠ a → g • a ∉ A ∨ g⁻¹ • a ∉ A

/-- A `G`-action on `V` is *diffuse* (Bowditch 2000) if every finite subset `A ⊆ V` of cardinality
at least `2` contains at least two distinct extremal points. -/
def IsDiffuseAction (G : Type u) (V : Type v) [Group G] [MulAction G V] : Prop :=
  ∀ A : Finset V, 2 ≤ A.card →
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧
      (∀ g : G, g • a₁ ≠ a₁ → g • a₁ ∉ A ∨ g⁻¹ • a₁ ∉ A) ∧
      (∀ g : G, g • a₂ ≠ a₂ → g • a₂ ∉ A ∨ g⁻¹ • a₂ ∉ A)

/-- Action of a group `G` by graph automorphisms on a simple graph `T` without edge inversions. -/
def IsGraphAutAction {G : Type u} {V : Type v} [Group G] [MulAction G V]
    (T : SimpleGraph V) : Prop :=
  ∀ (g : G) {u v : V}, T.Adj u v → T.Adj (g • u) (g • v)

/-- Action of `G` on a simple graph `T` by graph automorphisms with no edge inversions. -/
def IsInversionFreeGraphAction {G : Type u} {V : Type v} [Group G] [MulAction G V]
    (T : SimpleGraph V) : Prop :=
  IsGraphAutAction (G := G) T ∧ ∀ (g : G) {u v : V}, T.Adj u v → ¬ (g • u = v ∧ g • v = u)

/-- Induced left action of the vertex stabilizer `MulAction.stabilizer G v` on the link
`{w : V // T.Adj v w}` of `v` in a graph `T` under a graph-automorphism action. -/
@[instance_reducible]
def linkAction {G : Type u} {V : Type v} [Group G] [MulAction G V]
    {T : SimpleGraph V} (hact : IsGraphAutAction (G := G) T) (v : V) :
    MulAction (MulAction.stabilizer G v) {w : V // T.Adj v w} where
  smul g w := ⟨g.1 • w.1, by
    have h1 : T.Adj (g.1 • v) (g.1 • w.1) := hact g.1 w.2
    rwa [g.2] at h1⟩
  one_smul w := by
    apply Subtype.ext
    exact one_smul G w.1
  mul_smul g h w := by
    apply Subtype.ext
    exact mul_smul g.1 h.1 w.1

/-! ### Part 5: Frozen Headline Theorems (Statement Gate) -/


end CubeUP

namespace CubeUP.SimplicialTree

section TreePaths

variable {V : Type v} (T : SimpleGraph V) (hT : T.IsTree)

/-- Unique simple path between two vertices in a tree `T`. -/
noncomputable def treePath (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

/-- `treePath T hT u v` is a simple path. -/
lemma treePath_isPath (u v : V) : (treePath T hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- Uniqueness of simple paths in a tree. -/
lemma treePath_unique {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p = treePath T hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

/-- The unique path from `u` to `u` is `nil`. -/
lemma treePath_self (u : V) : treePath T hT u u = .nil :=
  (treePath_unique T hT .nil .nil).symm

/-- Reversing `treePath u v` yields `treePath v u`. -/
lemma treePath_reverse (u v : V) : (treePath T hT u v).reverse = treePath T hT v u :=
  treePath_unique T hT _ (treePath_isPath T hT u v).reverse

/-- For an edge `T.Adj a b`, `treePath a b` is the single-edge walk `cons hab nil`. -/
lemma treePath_of_adj {a b : V} (hab : T.Adj a b) :
    treePath T hT a b = SimpleGraph.Walk.cons hab .nil :=
  (treePath_unique T hT (SimpleGraph.Walk.cons hab .nil)
    (SimpleGraph.Walk.IsPath.cons .nil (by simp [T.ne_of_adj hab]))).symm

/-- If `b ∈ (treePath a v).support` and `a ≠ b`, then `a` is not in the support after `b`. -/
private lemma start_notMem_dropUntil [DecidableEq V] {a b v : V}
    (hne : a ≠ b) (hb : b ∈ (treePath T hT a v).support) :
    a ∉ ((treePath T hT a v).dropUntil b hb).support := by
  have hnd : (treePath T hT a v).support.Nodup := (treePath_isPath T hT a v).support_nodup
  have hsplit : (treePath T hT a v).support =
      ((treePath T hT a v).takeUntil b hb).support ++
        ((treePath T hT a v).dropUntil b hb).support.tail := by
    conv_lhs => rw [← SimpleGraph.Walk.take_spec (treePath T hT a v) hb]
    rw [SimpleGraph.Walk.support_append]
  rw [hsplit, List.nodup_append] at hnd
  intro ha
  have hhead : ((treePath T hT a v).dropUntil b hb).support =
      b :: ((treePath T hT a v).dropUntil b hb).support.tail := by
    cases (treePath T hT a v).dropUntil b hb <;> rfl
  rw [hhead, List.mem_cons] at ha
  exact hnd.2.2 a (SimpleGraph.Walk.start_mem_support _) a (ha.resolve_left hne) rfl

/-- If `b ∉ (treePath a u).support` and `b ∈ (treePath a v).support`, then
`(treePath a u).reverse.append (cons hab ((treePath a v).dropUntil b hv))` equals `treePath u v`. -/
private lemma treePath_through_edge [DecidableEq V] {a b u v : V} (hab : T.Adj a b)
    (hu : b ∉ (treePath T hT a u).support) (hv : b ∈ (treePath T hT a v).support) :
    (treePath T hT a u).reverse.append
      (SimpleGraph.Walk.cons hab ((treePath T hT a v).dropUntil b hv)) = treePath T hT u v := by
  let p₁ := (treePath T hT a u).reverse
  let p₂ := (treePath T hT a v).dropUntil b hv
  have hp₁ : p₁.IsPath := (treePath_isPath T hT a u).reverse
  have hp₂ : p₂.IsPath := (treePath_isPath T hT a v).dropUntil hv
  have hna : a ∉ p₂.support := start_notMem_dropUntil T hT (T.ne_of_adj hab) hv
  have hdisj : ∀ w ∈ p₁.support, w ∉ p₂.support := by
    intro w hw1 hw2
    have hw1' : w ∈ (treePath T hT a u).support := by
      simpa [p₁, SimpleGraph.Walk.support_reverse] using hw1
    let q1 := (treePath T hT a u).takeUntil w hw1'
    let q2 : T.Walk a w := SimpleGraph.Walk.cons hab (p₂.takeUntil w hw2)
    have hq2 : q2.IsPath := SimpleGraph.Walk.IsPath.cons (hp₂.takeUntil hw2)
      (fun ha ↦ hna (SimpleGraph.Walk.support_takeUntil_subset_support p₂ hw2 ha))
    have heq := (treePath_unique T hT q1 ((treePath_isPath T hT a u).takeUntil hw1')).trans
      (treePath_unique T hT q2 hq2).symm
    have hb_q2 : b ∈ q2.support := by simp [q2, SimpleGraph.Walk.start_mem_support]
    rw [← heq] at hb_q2
    exact hu (SimpleGraph.Walk.support_takeUntil_subset_support _ hw1' hb_q2)
  apply treePath_unique
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, by simpa using hp₂.support_nodup, fun x hx y hy hxy ↦ ?_⟩
  subst hxy
  exact hdisj x hx (by simpa using hy)

/-- If `b₁ ∉ treePath a₁ a₂` and `b₁ ∈ treePath a₁ b₂` for an edge `T.Adj a₂ b₂`, then `b₁ = b₂`. -/
private lemma eq_of_edge_sep_right {a₁ b₁ a₂ b₂ : V} (h2 : T.Adj a₂ b₂)
    (ha : b₁ ∉ (treePath T hT a₁ a₂).support) (hb : b₁ ∈ (treePath T hT a₁ b₂).support) :
    b₁ = b₂ := by
  classical
  by_cases hbin : b₂ ∈ (treePath T hT a₁ a₂).support
  · have heq := treePath_unique T hT ((treePath T hT a₁ a₂).takeUntil b₂ hbin)
      ((treePath_isPath T hT a₁ a₂).takeUntil hbin)
    rw [← heq] at hb
    exact (ha (SimpleGraph.Walk.support_takeUntil_subset_support _ hbin hb)).elim
  · let q := (treePath T hT a₁ a₂).append (SimpleGraph.Walk.cons h2 .nil)
    have hq : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨(treePath_isPath T hT a₁ a₂).support_nodup, by simp, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hy
      subst hy
      exact hbin hx
    rw [← treePath_unique T hT q hq, SimpleGraph.Walk.support_append] at hb
    simp only [List.mem_append, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.mem_singleton] at hb
    exact hb.resolve_left ha

end TreePaths


section TreeAut

variable {G : Type u} {V : Type v} [Group G] [MulAction G V]
variable (T : SimpleGraph V) (hT : T.IsTree) (hact : IsGraphAutAction (G := G) T)

/-- Graph automorphism `T ≃g T` induced by a group element `g : G`. -/
def graphAut (g : G) : T ≃g T where
  toFun v := g • v
  invFun v := g⁻¹ • v
  left_inv v := inv_smul_smul g v
  right_inv v := smul_inv_smul g v
  map_rel_iff' {u v} := by
    change T.Adj (g • u) (g • v) ↔ T.Adj u v
    constructor
    · intro h
      have h' := hact g⁻¹ h
      rwa [inv_smul_smul, inv_smul_smul] at h'
    · exact hact g

lemma treePath_map_aut (g : G) (u v : V) :
    (treePath T hT u v).map (graphAut T hact g).toHom =
      treePath T hT (g • u) (g • v) :=
  treePath_unique T hT _ ((treePath_isPath T hT u v).map (graphAut T hact g).injective)

end TreeAut

end CubeUP.SimplicialTree

namespace CubeUP.WeaklyDiffuse

open Finset UPMech CubeUP CubeUP.PeakGame CubeUP.SimplicialTree

/-! ### Part 1: Weakly diffuse actions with `UniqueProds` stabilizers -/

/-- **Theorem 7 Part 1**: a weakly diffuse `G`-action on a nonempty set `V` with `UniqueProds`
vertex stabilizers implies `UniqueProds G`. -/
theorem uniqueProds_of_isWeaklyDiffuseAction {G : Type u} {V : Type v}
    [Group G] [MulAction G V] [Nonempty V]
    (hwd : IsWeaklyDiffuseAction G V)
    (hstab : ∀ v : V, UniqueProds (MulAction.stabilizer G v)) :
    UniqueProds G := by
  classical
  let v₀ : V := Classical.choice ‹Nonempty V›
  refine ⟨fun {A B} hA hB ↦ ?_⟩
  let S : Finset V := (A ×ˢ B).image fun p ↦ (p.1 * p.2) • v₀
  have hSne : S.Nonempty := (hA.product hB).image _
  obtain ⟨w, hwS, hw_ext⟩ := hwd S hSne
  obtain ⟨⟨a₀, b₀⟩, hab₀, hw_eq⟩ := Finset.mem_image.mp hwS
  have ha₀A : a₀ ∈ A := (Finset.mem_product.mp hab₀).1
  have hb₀B : b₀ ∈ B := (Finset.mem_product.mp hab₀).2
  let H := MulAction.stabilizer G w
  let A' : Finset H :=
    (A.filter fun a ↦ a * a₀⁻¹ ∈ H).attach.image fun x ↦
      ⟨x.1 * a₀⁻¹, ((Finset.mem_filter (p := fun a ↦ a * a₀⁻¹ ∈ H)).mp x.2).2⟩
  let B' : Finset H :=
    (B.filter fun b ↦ a₀ * b * (a₀ * b₀)⁻¹ ∈ H).attach.image fun y ↦
      ⟨a₀ * y.1 * (a₀ * b₀)⁻¹,
        ((Finset.mem_filter (p := fun b ↦ a₀ * b * (a₀ * b₀)⁻¹ ∈ H)).mp y.2).2⟩
  have hA'_ne : A'.Nonempty := by
    have h1 : a₀ ∈ A.filter fun a ↦ a * a₀⁻¹ ∈ H :=
      Finset.mem_filter.mpr ⟨ha₀A, by rw [mul_inv_cancel]; exact H.one_mem⟩
    exact ⟨⟨a₀ * a₀⁻¹, (Finset.mem_filter.mp h1).2⟩,
      Finset.mem_image.mpr ⟨⟨a₀, h1⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hB'_ne : B'.Nonempty := by
    have h1 : b₀ ∈ B.filter fun b ↦ a₀ * b * (a₀ * b₀)⁻¹ ∈ H :=
      Finset.mem_filter.mpr ⟨hb₀B, by rw [mul_inv_cancel]; exact H.one_mem⟩
    exact ⟨⟨a₀ * b₀ * (a₀ * b₀)⁻¹, (Finset.mem_filter.mp h1).2⟩,
      Finset.mem_image.mpr ⟨⟨b₀, h1⟩, Finset.mem_attach _ _, rfl⟩⟩
  obtain ⟨h₀, hh₀, k₀, hk₀, huniqH⟩ := (hstab w).uniqueMul_of_nonempty hA'_ne hB'_ne
  obtain ⟨⟨a₁, ha₁f⟩, _, hh₀eq⟩ := Finset.mem_image.mp hh₀
  obtain ⟨⟨b₁, hb₁f⟩, _, hk₀eq⟩ := Finset.mem_image.mp hk₀
  have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁f).1
  have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁f).1
  have hh₀v : (h₀ : G) = a₁ * a₀⁻¹ := congrArg Subtype.val hh₀eq.symm
  have hk₀v : (k₀ : G) = a₀ * b₁ * (a₀ * b₀)⁻¹ := congrArg Subtype.val hk₀eq.symm
  have ha₁b₁_w : (a₁ * b₁) • v₀ = w := by
    have hprod : a₁ * b₁ = (h₀ : G) * (k₀ : G) * (a₀ * b₀) := by rw [hh₀v, hk₀v]; group
    rw [hprod, mul_smul, hw_eq, mul_smul, k₀.2, h₀.2]
  refine ⟨a₁, ha₁A, b₁, hb₁B, fun {a b} ha hb hab ↦ ?_⟩
  let g : G := a * a₁⁻¹
  have hga : g * a₁ = a := by dsimp only [g]; group
  have hgib : a₁⁻¹ * g⁻¹ * a₁ * b₁ = b := by
    have : g⁻¹ * (a₁ * b₁) = a₁ * b := by
      rw [← hab]; dsimp only [g]; group
    calc a₁⁻¹ * g⁻¹ * a₁ * b₁ = a₁⁻¹ * (g⁻¹ * (a₁ * b₁)) := by group
      _ = a₁⁻¹ * (a₁ * b) := by rw [this]
      _ = b := by group
  have hgwS : g • w ∈ S := by
    rw [← ha₁b₁_w, ← mul_smul, ← mul_assoc, hga]
    exact Finset.mem_image.mpr ⟨(a, b₁), Finset.mem_product.mpr ⟨ha, hb₁B⟩, rfl⟩
  have hgiwS : g⁻¹ • w ∈ S := by
    rw [← ha₁b₁_w, ← mul_smul]
    have hmul : g⁻¹ * (a₁ * b₁) = a₁ * b := by rw [← hgib]; group
    rw [hmul]
    exact Finset.mem_image.mpr ⟨(a₁, b), Finset.mem_product.mpr ⟨ha₁A, hb⟩, rfl⟩
  have hgH : g ∈ H := by
    by_contra hnot
    rcases hw_ext g hnot with h1 | h2
    · exact h1 hgwS
    · exact h2 hgiwS
  let gH : H := ⟨g, hgH⟩
  have ha_f : a ∈ A.filter fun x ↦ x * a₀⁻¹ ∈ H := by
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    have heq : a * a₀⁻¹ = (gH * h₀ : H) := by
      change a * a₀⁻¹ = g * (h₀ : G); rw [hh₀v]; dsimp only [g]; group
    rw [heq]; exact (gH * h₀).2
  have hb_f : b ∈ B.filter fun y ↦ a₀ * y * (a₀ * b₀)⁻¹ ∈ H := by
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    have heq : a₀ * b * (a₀ * b₀)⁻¹ = (h₀⁻¹ * gH⁻¹ * h₀ * k₀ : H) := by
      change a₀ * b * (a₀ * b₀)⁻¹ = (h₀ : G)⁻¹ * g⁻¹ * (h₀ : G) * (k₀ : G)
      rw [hh₀v, hk₀v, ← hgib]; group
    rw [heq]; exact (h₀⁻¹ * gH⁻¹ * h₀ * k₀).2
  let h : H := ⟨a * a₀⁻¹, (Finset.mem_filter.mp ha_f).2⟩
  let k : H := ⟨a₀ * b * (a₀ * b₀)⁻¹, (Finset.mem_filter.mp hb_f).2⟩
  have hhA' : h ∈ A' := Finset.mem_image.mpr ⟨⟨a, ha_f⟩, Finset.mem_attach _ _, rfl⟩
  have hkB' : k ∈ B' := Finset.mem_image.mpr ⟨⟨b, hb_f⟩, Finset.mem_attach _ _, rfl⟩
  have hhk : h * k = h₀ * k₀ := by
    apply Subtype.ext
    change (a * a₀⁻¹) * (a₀ * b * (a₀ * b₀)⁻¹) = (h₀ : G) * (k₀ : G)
    rw [hh₀v, hk₀v]
    have h1 : (a * a₀⁻¹) * (a₀ * b * (a₀ * b₀)⁻¹) = (a * b) * (a₀ * b₀)⁻¹ := by group
    have h2 : (a₁ * a₀⁻¹) * (a₀ * b₁ * (a₀ * b₀)⁻¹) = (a₁ * b₁) * (a₀ * b₀)⁻¹ := by group
    rw [h1, h2, hab]
  have hpair := huniqH hhA' hkB' hhk
  have ha_eq : a * a₀⁻¹ = a₁ * a₀⁻¹ := by
    have := congrArg Subtype.val hpair.1
    simpa [h, hh₀v] using this
  have hb_eq : a₀ * b * (a₀ * b₀)⁻¹ = a₀ * b₁ * (a₀ * b₀)⁻¹ := by
    have := congrArg Subtype.val hpair.2
    simpa [k, hk₀v] using this
  exact ⟨mul_right_cancel ha_eq, mul_left_cancel (mul_right_cancel hb_eq)⟩

/-! ### Part 2: Simplicial tree distance, directions, and Bowditch's diffuse link-action theorem -/

section TreeDiffuse

variable {G : Type u} {V : Type v} [Group G] [MulAction G V]
variable (T : SimpleGraph V) (hT : T.IsTree)

/-- Geodesic distance in a tree `T`, defined as the length of the unique simple path. -/
noncomputable def treeDist (u v : V) : ℕ :=
  (treePath T hT u v).length

lemma treeDist_self (u : V) : treeDist T hT u u = 0 := by
  simp [treeDist, treePath_self]

lemma walk_support_cons_tail {a b : V} (w : T.Walk a b) :
    w.support = a :: w.support.tail := by
  cases w <;> rfl

lemma treeDist_symm (u v : V) : treeDist T hT u v = treeDist T hT v u := by
  dsimp only [treeDist]
  rw [← treePath_reverse T hT u v, SimpleGraph.Walk.length_reverse]

lemma treeDist_eq_zero_iff (u v : V) : treeDist T hT u v = 0 ↔ u = v := by
  constructor
  · intro h; exact SimpleGraph.Walk.eq_of_length_eq_zero h
  · rintro rfl; exact treeDist_self T hT u

lemma treeDist_of_adj {u v : V} (h : T.Adj u v) : treeDist T hT u v = 1 := by
  simp [treeDist, treePath_of_adj T hT h]

lemma treeDist_smul (hact : IsGraphAutAction (G := G) T) (g : G) (u v : V) :
    treeDist T hT (g • u) (g • v) = treeDist T hT u v := by
  have hmap := congrArg SimpleGraph.Walk.length (treePath_map_aut T hT hact g u v)
  exact hmap.symm.trans (SimpleGraph.Walk.length_map _ _)

lemma treeDist_split {u v x : V} (hx : x ∈ (treePath T hT u v).support) :
    treeDist T hT u v = treeDist T hT u x + treeDist T hT x v := by
  classical
  have h1 : (treePath T hT u v).takeUntil x hx = treePath T hT u x :=
    treePath_unique T hT _ ((treePath_isPath T hT u v).takeUntil hx)
  have h2 : (treePath T hT u v).dropUntil x hx = treePath T hT x v :=
    treePath_unique T hT _ ((treePath_isPath T hT u v).dropUntil hx)
  dsimp only [treeDist]
  conv_lhs => rw [← SimpleGraph.Walk.take_spec (treePath T hT u v) hx]
  rw [SimpleGraph.Walk.length_append, h1, h2]

lemma treeDist_triangle (u v w : V) :
    treeDist T hT u w ≤ treeDist T hT u v + treeDist T hT v w := by
  classical
  let hwalk := (treePath T hT u v).append (treePath T hT v w)
  have hto := treePath_unique T hT hwalk.bypass hwalk.bypass_isPath
  dsimp only [treeDist]
  rw [← hto]
  exact le_trans (SimpleGraph.Walk.length_bypass_le_length hwalk)
    (by simp only [hwalk, SimpleGraph.Walk.length_append, le_refl])

/-- First step (direction in the link of `u`) along the unique simple path from `u` to `v ≠ u`. -/
noncomputable def treeDir (u v : V) (huv : u ≠ v) : {w : V // T.Adj u w} :=
  match treePath T hT u v with
  | .nil => absurd rfl huv
  | .cons hadj _ => ⟨_, hadj⟩

lemma treeDir_mem {u v : V} (huv : u ≠ v) :
    (treeDir T hT u v huv).1 ∈ (treePath T hT u v).support := by
  dsimp only [treeDir]
  cases treePath T hT u v with
  | nil => exact absurd rfl huv
  | cons hadj rest =>
    exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)

lemma treeDir_dist {u v : V} (huv : u ≠ v) :
    treeDist T hT (treeDir T hT u v huv).1 v + 1 = treeDist T hT u v := by
  have hm := treeDir_mem T hT huv
  have hsp := treeDist_split T hT hm
  rw [treeDist_of_adj T hT (treeDir T hT u v huv).2] at hsp
  omega

lemma treeDir_eq_iff {u v : V} (huv : u ≠ v) (w : {x : V // T.Adj u x}) :
    treeDir T hT u v huv = w ↔ w.1 ∈ (treePath T hT u v).support := by
  classical
  constructor
  · rintro rfl; exact treeDir_mem T hT huv
  · intro hw
    have hsplit : treePath T hT u v = SimpleGraph.Walk.cons w.2 (treePath T hT w.1 v) := by
      have h1 : (treePath T hT u v).takeUntil w.1 hw = SimpleGraph.Walk.cons w.2 .nil :=
        (treePath_unique T hT _ ((treePath_isPath T hT u v).takeUntil hw)).trans
          (treePath_of_adj T hT w.2)
      have h2 : (treePath T hT u v).dropUntil w.1 hw = treePath T hT w.1 v :=
        treePath_unique T hT _ ((treePath_isPath T hT u v).dropUntil hw)
      rw [← SimpleGraph.Walk.take_spec (treePath T hT u v) hw, h1, h2]
      rfl
    dsimp only [treeDir]
    rw [hsplit]

lemma treeDir_eq_of_mem {u v x : V} (huv : u ≠ v) (hux : u ≠ x)
    (hx : x ∈ (treePath T hT u v).support) :
    treeDir T hT u x hux = treeDir T hT u v huv := by
  classical
  symm
  rw [treeDir_eq_iff]
  have h1 : (treePath T hT u v).takeUntil x hx = treePath T hT u x :=
    treePath_unique T hT _ ((treePath_isPath T hT u v).takeUntil hx)
  exact SimpleGraph.Walk.support_takeUntil_subset_support (treePath T hT u v) hx
    (h1.symm ▸ treeDir_mem T hT hux)

lemma treeDir_smul (hact : IsGraphAutAction (G := G) T) (g : G) {u v : V} (huv : u ≠ v) :
    g • (treeDir T hT u v huv).1 =
      (treeDir T hT (g • u) (g • v) (fun h ↦ huv ((MulAction.toPerm g).injective h))).1 := by
  let w : {x : V // T.Adj (g • u) x} :=
    ⟨g • (treeDir T hT u v huv).1, hact g (treeDir T hT u v huv).2⟩
  have hmem : w.1 ∈ (treePath T hT (g • u) (g • v)).support := by
    have hmap := congrArg SimpleGraph.Walk.support (treePath_map_aut T hT hact g u v)
    exact hmap ▸ (by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map.mpr ⟨(treeDir T hT u v huv).1, treeDir_mem T hT huv, rfl⟩)
  exact (congrArg Subtype.val ((treeDir_eq_iff T hT _ w).mpr hmem)).symm

/-- Existence of the tree median `m ∈ [u, v] ∩ [u, w] ∩ [v, w]`. -/
lemma exists_treeMedian (u v w : V) :
    ∃ m : V, m ∈ (treePath T hT u v).support ∧
      m ∈ (treePath T hT u w).support ∧ m ∈ (treePath T hT v w).support := by
  classical
  have : Nonempty V := ⟨u⟩
  let p := treePath T hT u v
  let q := treePath T hT u w
  let S : Finset V := p.support.toFinset ∩ q.support.toFinset
  have hSne : S.Nonempty := ⟨u, Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p),
     List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q)⟩⟩
  obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S (fun x ↦ treeDist T hT u x) hSne
  have hmp : m ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).1
  have hmq : m ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hmS).2
  have hcons_tail : ∀ {a b : V} (r : T.Walk a b), r.support = a :: r.support.tail := by
    intro a b r; cases r <;> rfl
  have hmv_mw : ∀ z ∈ (p.dropUntil m hmp).support, z ∈ (q.dropUntil m hmq).support → z = m := by
    intro z hzp hzq
    have hzp' : z ∈ p.support := SimpleGraph.Walk.support_dropUntil_subset_support p hmp hzp
    have hzq' : z ∈ q.support := SimpleGraph.Walk.support_dropUntil_subset_support q hmq hzq
    have hle := hm_max z (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hzp', List.mem_toFinset.mpr hzq'⟩)
    have hsp := treeDist_split T hT hzp'
    have hsp2 : m ∈ (treePath T hT u z).support := by
      have h1 : (p.takeUntil m hmp).append ((p.dropUntil m hmp).takeUntil z hzp) =
          treePath T hT u z := by
        apply treePath_unique T hT
        have happ := SimpleGraph.Walk.take_spec p hmp
        have hnd : p.support.Nodup := (treePath_isPath T hT u v).support_nodup
        rw [← happ, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        have hnd2 := ((treePath_isPath T hT u v).dropUntil hmp |>.takeUntil hzp).support_nodup
        rw [hcons_tail _, List.nodup_cons] at hnd2
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
        refine ⟨hnd.1, hnd2.2, fun x hx y hy hxy ↦ ?_⟩
        have hy_sub : y ∈ (p.dropUntil m hmp).support :=
          SimpleGraph.Walk.support_takeUntil_subset_support _ hzp
            (by rw [hcons_tail _]; exact List.mem_cons_of_mem _ hy)
        have hy_ne : y ≠ m := fun h ↦ hnd2.1 (h ▸ hy)
        rw [hcons_tail (p.dropUntil m hmp), List.mem_cons] at hy_sub
        exact hnd.2.2 x hx y (hy_sub.resolve_left hy_ne) hxy
      rw [← h1, SimpleGraph.Walk.support_append, List.mem_append]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    have hsp3 := treeDist_split T hT hsp2
    have hdmz : treeDist T hT m z = 0 := by omega
    exact ((treeDist_eq_zero_iff T hT m z).mp hdmz).symm
  have hmr : m ∈ (treePath T hT v w).support := by
    let r : T.Walk v w := (p.dropUntil m hmp).reverse.append (q.dropUntil m hmq)
    have hr : r.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      have hnd1 := ((treePath_isPath T hT u v).dropUntil hmp).reverse.support_nodup
      have hnd2 := ((treePath_isPath T hT u w).dropUntil hmq).support_nodup
      rw [hcons_tail (q.dropUntil m hmq), List.nodup_cons] at hnd2
      refine ⟨hnd1, hnd2.2, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      have hx1 : x ∈ (p.dropUntil m hmp).support := by
        simpa [SimpleGraph.Walk.support_reverse] using hx
      have hy1 : x ∈ (q.dropUntil m hmq).support := by
        rw [hcons_tail (q.dropUntil m hmq)]; exact List.mem_cons_of_mem _ hy
      exact hnd2.1 (hmv_mw x hx1 hy1 ▸ hy)
    rw [← treePath_unique T hT r hr, SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)
  exact ⟨m, hmp, hmq, hmr⟩

/-- If `u` has distinct directions toward `v` and `w`, then `u ∈ [v, w]` and
`treeDist v w = treeDist v u + treeDist u w`. -/
lemma mem_path_of_dir_ne {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hne : treeDir T hT u v huv ≠ treeDir T hT u w huw) :
    u ∈ (treePath T hT v w).support ∧
      treeDist T hT v w = treeDist T hT v u + treeDist T hT u w := by
  obtain ⟨m, hmv, hmw, hmvw⟩ := exists_treeMedian T hT u v w
  have hum : u = m := by
    by_contra hne_m
    have h1 := treeDir_eq_of_mem T hT huv hne_m hmv
    have h2 := treeDir_eq_of_mem T hT huw hne_m hmw
    exact hne (h1.symm.trans h2)
  subst hum
  exact ⟨hmvw, treeDist_split T hT hmvw⟩

/-- Converse: if `x ∈ [u, v]` with `x ≠ u` and `x ≠ v`, then `treeDir x u ≠ treeDir x v`. -/
lemma dir_ne_of_mem_path {u v x : V} (hx : x ∈ (treePath T hT u v).support)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    treeDir T hT x u hxu ≠ treeDir T hT x v hxv := by
  intro heq
  let w := (treeDir T hT x u hxu).1
  have hwu : treeDist T hT w u + 1 = treeDist T hT x u := treeDir_dist T hT hxu
  have hwv : treeDist T hT w v + 1 = treeDist T hT x v := by
    have := treeDir_dist T hT hxv; rwa [← heq] at this
  have hsp := treeDist_split T hT hx
  have htri := treeDist_triangle T hT u w v
  rw [treeDist_symm T hT u w] at htri
  rw [treeDist_symm T hT u x] at hsp
  omega

/-- Key Tree Isometry Lemma: if `g` acts without edge inversions on `T` and satisfies
`treeDist c (g • a) ≤ treeDist c a` and `treeDist c (g⁻¹ • a) ≤ treeDist c a`, then `g` fixes
some vertex on the geodesic `[c, a]`. -/
lemma exists_fixed_on_path_of_dist_le (hact : IsInversionFreeGraphAction (G := G) T)
    (g : G) (c a : V)
    (h1 : treeDist T hT c (g • a) ≤ treeDist T hT c a)
    (h2 : treeDist T hT c (g⁻¹ • a) ≤ treeDist T hT c a) :
    ∃ u ∈ (treePath T hT c a).support, g • u = u := by
  classical
  let S : Finset V := (treePath T hT c a).support.toFinset
  have hSne : S.Nonempty := ⟨c, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)⟩
  obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image S (fun v ↦ treeDist T hT v (g • v)) hSne
  have hx_mem : x ∈ (treePath T hT c a).support := List.mem_toFinset.mp hxS
  by_cases hfix : g • x = x
  · exact ⟨x, hx_mem, hfix⟩
  exfalso
  have hgx_ne : x ≠ g • x := Ne.symm hfix
  have hgix_ne : x ≠ g⁻¹ • x := fun h ↦ hfix (by
    have h1 := congrArg (g • ·) h
    rwa [smul_inv_smul] at h1)
  -- Helper: if `s ∈ {g, g⁻¹}` moves `x` away from `c` and `s⁻¹` moves `x` away from `a`,
  -- then `treeDist c (s • a) = treeDist c a + treeDist x (s • x) > treeDist c a`.
  have hgrow : ∀ (s : G) (hsx : x ≠ s • x) (hsix : x ≠ s⁻¹ • x),
      (∀ hxc : x ≠ c, treeDir T hT x (s • x) hsx ≠ treeDir T hT x c hxc) →
      (∀ hxa : x ≠ a, treeDir T hT x (s⁻¹ • x) hsix ≠ treeDir T hT x a hxa) →
      treeDist T hT c a < treeDist T hT c (s • a) := by
    intro s hsx hsix hc_ok ha_ok
    have hcx_path : x ∈ (treePath T hT c (s • x)).support := by
      by_cases hxc : x = c
      · subst hxc; exact SimpleGraph.Walk.start_mem_support _
      · exact (mem_path_of_dir_ne T hT hxc hsx (hc_ok hxc).symm).1
    have hcx_dist : treeDist T hT c (s • x) = treeDist T hT c x + treeDist T hT x (s • x) :=
      treeDist_split T hT hcx_path
    have hsx_c_ne : s • x ≠ c := by
      intro heq
      have h0 : treeDist T hT c (s • x) = 0 := by rw [heq, treeDist_self]
      have hpos : 0 < treeDist T hT x (s • x) :=
        Nat.pos_of_ne_zero (mt (treeDist_eq_zero_iff T hT x (s • x)).mp hsx)
      omega
    have hdir_back : treeDir T hT (s • x) c hsx_c_ne = treeDir T hT (s • x) x hsx.symm := by
      have hx_rev : x ∈ (treePath T hT (s • x) c).support := by
        rwa [← treePath_reverse T hT c (s • x), SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact (treeDir_eq_of_mem T hT hsx_c_ne hsx.symm hx_rev).symm
    have hdir_sx_x : (treeDir T hT (s • x) x hsx.symm).1 =
        s • (treeDir T hT x (s⁻¹ • x) hsix).1 := by
      have hsm := treeDir_smul T hT hact.1 s hsix
      have heq : s • (s⁻¹ • x) = x := smul_inv_smul s x
      have hsub : treeDir T hT (s • x) (s • (s⁻¹ • x))
          (fun h ↦ hsix ((MulAction.toPerm s).injective h)) =
          treeDir T hT (s • x) x hsx.symm := by
        rw [treeDir_eq_iff]; rw [heq]; exact treeDir_mem T hT hsx.symm
      rw [hsm, hsub]
    have hcsa_dist : treeDist T hT c (s • a) =
        treeDist T hT c (s • x) + treeDist T hT (s • x) (s • a) := by
      by_cases hxa : x = a
      · subst hxa; simp [treeDist_self]
      · have hsxa : s • x ≠ s • a := fun h ↦ hxa ((MulAction.toPerm s).injective h)
        have hne_dir : treeDir T hT (s • x) c hsx_c_ne ≠ treeDir T hT (s • x) (s • a) hsxa := by
          rw [hdir_back]
          intro heq
          have hv := congrArg Subtype.val heq
          rw [hdir_sx_x] at hv
          have hsm := treeDir_smul T hT hact.1 s hxa
          have hsm' : s • (treeDir T hT x a hxa).1 = (treeDir T hT (s • x) (s • a) hsxa).1 := hsm
          rw [← hsm'] at hv
          exact ha_ok hxa (Subtype.ext ((MulAction.toPerm s).injective hv))
        exact (mem_path_of_dir_ne T hT hsx_c_ne hsxa hne_dir).2
    rw [hcsa_dist, hcx_dist, treeDist_smul T hT hact.1 s x a]
    have hsp := treeDist_split T hT hx_mem
    have hpos : 0 < treeDist T hT x (s • x) :=
      Nat.pos_of_ne_zero (mt (treeDist_eq_zero_iff T hT x (s • x)).mp hsx)
    omega
  let w₁ := treeDir T hT x (g • x) hgx_ne
  let w₂ := treeDir T hT x (g⁻¹ • x) hgix_ne
  by_cases hw : w₁ = w₂
  · -- `w₁ = w₂`: step along `y = w₁.1` strictly decreases `treeDist y (g • y)`, so `y ∉ [c, a]`.
    let y : V := w₁.1
    have hy_not : y ∉ (treePath T hT c a).support := by
      intro hy_mem
      have hle_min : treeDist T hT x (g • x) ≤ treeDist T hT y (g • y) :=
        hx_min y (List.mem_toFinset.mpr hy_mem)
      -- Show `treeDist y (g • y) + 2 = treeDist x (g • x)`.
      have hgx_y : treeDist T hT y (g • x) + 1 = treeDist T hT x (g • x) := treeDir_dist T hT hgx_ne
      have hgy_ne_x : g • y ≠ x := by
        intro hgyx
        have hgy_adj : T.Adj (g • x) x := by
          have h := hact.1 g w₁.2; rwa [hgyx] at h
        have hgxy : g • x = y := by
          have h1 : treeDist T hT x (g • x) = 1 := treeDist_of_adj T hT hgy_adj.symm
          have h2 : treeDist T hT y (g • x) = 0 := by omega
          exact ((treeDist_eq_zero_iff T hT y (g • x)).mp h2).symm
        exact hact.2 g w₁.2 ⟨hgxy, hgyx⟩
      have hgy_mem : g • y ∈ (treePath T hT (g • x) x).support := by
        have h1 : y ∈ (treePath T hT x (g⁻¹ • x)).support := by
          have : y = w₂.1 := congrArg Subtype.val hw
          rw [this]; exact treeDir_mem T hT hgix_ne
        have hact1 : IsGraphAutAction (G := G) T := hact.1
        have h2 : g • y ∈ (treePath T hT (g • x) (g • (g⁻¹ • x))).support := by
          have hmap := congrArg SimpleGraph.Walk.support (treePath_map_aut T hT hact1 g x (g⁻¹ • x))
          exact hmap ▸ (by
            rw [SimpleGraph.Walk.support_map]
            exact List.mem_map.mpr ⟨y, h1, rfl⟩)
        rwa [smul_inv_smul] at h2
      have hgy_mem_yx : g • y ∈ (treePath T hT (g • x) y).support := by
        have hsplit :=
          SimpleGraph.Walk.take_spec (treePath T hT x (g • x)) (treeDir_mem T hT hgx_ne)
        have htake : (treePath T hT x (g • x)).takeUntil y (treeDir_mem T hT hgx_ne) =
            SimpleGraph.Walk.cons w₁.2 .nil :=
          (treePath_unique T hT _ ((treePath_isPath T hT x (g • x)).takeUntil _)).trans
            (treePath_of_adj T hT w₁.2)
        have hdrop : (treePath T hT x (g • x)).dropUntil y (treeDir_mem T hT hgx_ne) =
            treePath T hT y (g • x) :=
          treePath_unique T hT _ ((treePath_isPath T hT x (g • x)).dropUntil _)
        rw [htake, hdrop] at hsplit
        rw [← treePath_reverse T hT x (g • x), SimpleGraph.Walk.support_reverse, List.mem_reverse,
          ← hsplit] at hgy_mem
        simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
          SimpleGraph.Walk.support_cons, List.mem_cons] at hgy_mem
        rw [← treePath_reverse T hT y (g • x), SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hgy_mem.resolve_left hgy_ne_x
      have hsp_gy := treeDist_split T hT hgy_mem_yx
      rw [treeDist_of_adj T hT (hact.1 g w₁.2), treeDist_symm T hT (g • x) y,
        treeDist_symm T hT (g • y) y] at hsp_gy
      omega
    have hlt := hgrow g hgx_ne hgix_ne
      (fun hxc heq ↦ hy_not (by
        have hmem := treeDir_mem T hT hxc
        have : y = (treeDir T hT x c hxc).1 := congrArg Subtype.val heq
        rw [this]
        have h1 : (treePath T hT c a).takeUntil x hx_mem = treePath T hT c x :=
          treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hx_mem)
        have hsub := SimpleGraph.Walk.support_takeUntil_subset_support (treePath T hT c a) hx_mem
        rw [h1, ← treePath_reverse T hT x c, SimpleGraph.Walk.support_reverse] at hsub
        exact hsub (List.mem_reverse.mpr hmem)))
      (fun hxa heq ↦ hy_not (by
        have hmem := treeDir_mem T hT hxa
        have : y = (treeDir T hT x a hxa).1 := congrArg Subtype.val (hw.trans heq)
        rw [this]
        have h2 : (treePath T hT c a).dropUntil x hx_mem = treePath T hT x a :=
          treePath_unique T hT _ ((treePath_isPath T hT c a).dropUntil hx_mem)
        exact SimpleGraph.Walk.support_dropUntil_subset_support (treePath T hT c a) hx_mem
          (h2.symm ▸ hmem)))
    omega
  · -- `w₁ ≠ w₂`: either `(g, g⁻¹)` or `(g⁻¹, g)` avoids both `treeDir x c` and `treeDir x a`.
    by_cases hcase :
        (∀ hxc : x ≠ c, w₁ ≠ treeDir T hT x c hxc) ∧
        (∀ hxa : x ≠ a, w₂ ≠ treeDir T hT x a hxa)
    · have hlt := hgrow g hgx_ne hgix_ne hcase.1 hcase.2
      omega
    · have hcase2 :
          (∀ hxc : x ≠ c, w₂ ≠ treeDir T hT x c hxc) ∧
          (∀ hxa : x ≠ a, w₁ ≠ treeDir T hT x a hxa) := by
        rw [not_and_or] at hcase
        push Not at hcase
        rcases hcase with ⟨hxc, hw1c⟩ | ⟨hxa, hw2a⟩
        · refine ⟨fun hxc' heq ↦ hw (hw1c.trans heq.symm), fun hxa heq ↦ ?_⟩
          exact dir_ne_of_mem_path T hT hx_mem hxc hxa (hw1c.symm.trans heq)
        · refine ⟨fun hxc heq ↦ ?_, fun hxa' heq ↦ hw (heq.trans hw2a.symm)⟩
          exact dir_ne_of_mem_path T hT hx_mem hxc hxa (heq.symm.trans hw2a)
      have hinv1 : g⁻¹⁻¹ = g := inv_inv g
      have hlt := hgrow g⁻¹ hgix_ne (by simpa using hgx_ne) hcase2.1 (by
        intro hxa heq
        have heq' : w₁ = treeDir T hT x a hxa := by
          have : treeDir T hT x (g⁻¹⁻¹ • x) (by simpa using hgx_ne) = w₁ := by
            rw [treeDir_eq_iff, inv_inv]; exact treeDir_mem T hT hgx_ne
          exact this.symm.trans heq
        exact hcase2.2 hxa heq')
      omega

/-- Unified extremal-endpoint construction from a center `c` of radius `R ≥ 1` for `A : Finset V`
with `∀ x ∈ A, treeDist c x ≤ R` and an extremal first direction `v₁ ∈ Dir(c, M)`. -/
private lemma exists_extremal_along_dir (hact : IsInversionFreeGraphAction (G := G) T)
    (hlink : ∀ v : V, letI := linkAction hact.1 v
      IsDiffuseAction (MulAction.stabilizer G v) {w : V // T.Adj v w})
    (A : Finset V) (c : V) (R : ℕ) (hR : 1 ≤ R)
    (hball : ∀ x ∈ A, treeDist T hT c x ≤ R)
    (v₁ : {w : V // T.Adj c w})
    (hv₁_nonempty : ∃ x ∈ A, treeDist T hT c x = R ∧ v₁.1 ∈ (treePath T hT c x).support)
    (hv₁_ext : ∀ g : MulAction.stabilizer G c,
      (linkAction hact.1 c).smul g v₁ ≠ v₁ →
      (∀ x ∈ A, treeDist T hT c x = R →
        ((linkAction hact.1 c).smul g v₁).1 ∉ (treePath T hT c x).support) ∨
      (∀ x ∈ A, treeDist T hT c x = R →
        ((linkAction hact.1 c).smul g⁻¹ v₁).1 ∉ (treePath T hT c x).support)) :
    ∃ a ∈ A, treeDist T hT c a = R ∧ v₁.1 ∈ (treePath T hT c a).support ∧
      ∀ g : G, g • a ≠ a → g • a ∉ A ∨ g⁻¹ • a ∉ A := by
  classical
  -- Inductively build vertices `v : Fin (R + 1) → V` with `v 0 = c`, `v 1 = v₁.1`, each step
  -- adjacent, `treeDist c (v j) = j`, `M_j = {x ∈ A | d(c, x) = R ∧ v j ∈ [c, x]}` nonempty,
  -- and for `1 ≤ j < R`, `v (j + 1)` extremal in `{v (j - 1)} ∪ Dir(v j, M_j)`.
  have hbuild : ∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hkR : k ≤ R),
      ∃ (seq : Fin (k + 1) → V)
        (_h0 : seq 0 = c)
        (_h1 : seq ⟨1, by omega⟩ = v₁.1)
        (hadj : ∀ j : Fin k, T.Adj (seq j.castSucc) (seq j.succ))
        (hdist : ∀ j : Fin (k + 1), treeDist T hT c (seq j) = j.val),
        (A.filter fun x ↦
          treeDist T hT c x = R ∧ seq ⟨k, by omega⟩ ∈ (treePath T hT c x).support).Nonempty ∧
        (∀ (j : Fin k) (_hj : 1 ≤ j.val) (g : MulAction.stabilizer G (seq j.castSucc)),
          g.1 • seq j.succ ≠ seq j.succ →
          (g.1 • seq j.succ ≠ seq ⟨j.val - 1, by omega⟩ ∧
            ∀ x ∈ A, treeDist T hT c x = R → seq j.castSucc ∈ (treePath T hT c x).support →
              g.1 • seq j.succ ∉ (treePath T hT (seq j.castSucc) x).support) ∨
          (g.1⁻¹ • seq j.succ ≠ seq ⟨j.val - 1, by omega⟩ ∧
            ∀ x ∈ A, treeDist T hT c x = R → seq j.castSucc ∈ (treePath T hT c x).support →
              g.1⁻¹ • seq j.succ ∉ (treePath T hT (seq j.castSucc) x).support)) := by
    intro k hk1 hkR
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨fun i ↦ if i.val = 0 then c else v₁.1, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · intro j; fin_cases j; exact v₁.2
        · intro j; fin_cases j
          · simp [treeDist_self]
          · simp [treeDist_of_adj T hT v₁.2]
        · obtain ⟨x, hxA, hxR, hxv⟩ := hv₁_nonempty
          exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hxR, by simpa using hxv⟩⟩
        · intro j hj; fin_cases j; simp at hj
      · obtain ⟨seq, h0, h1, hadj, hdist, hMne, hext⟩ := ih (by omega) (by omega)
        let vk := seq ⟨k, by omega⟩
        let Mk := A.filter fun x ↦ treeDist T hT c x = R ∧ vk ∈ (treePath T hT c x).support
        have hprev_adj : T.Adj vk (seq ⟨k - 1, by omega⟩) := by
          have := hadj ⟨k - 1, by omega⟩
          have heq1 : (⟨k - 1, by omega⟩ : Fin k).succ = ⟨k, by omega⟩ := by ext; simp; omega
          rw [heq1] at this; exact this.symm
        let vprev : {w : V // T.Adj vk w} := ⟨seq ⟨k - 1, by omega⟩, hprev_adj⟩
        have hne_vk : ∀ x ∈ Mk, vk ≠ x := by
          intro x hx hEq
          have hxR := (Finset.mem_filter.mp hx).2.1
          have hdk := hdist ⟨k, by omega⟩
          rw [← hEq] at hxR; dsimp only [vk] at hxR; omega
        let dirs : Finset {w : V // T.Adj vk w} :=
          Mk.attach.image fun x ↦ treeDir T hT vk x.1 (hne_vk x.1 x.2)
        let Dk : Finset {w : V // T.Adj vk w} := insert vprev dirs
        have hvprev_not : vprev ∉ dirs := by
          intro hin
          obtain ⟨⟨x, hxMk⟩, _, hdir_eq⟩ := Finset.mem_image.mp hin
          have hmem_x := (Finset.mem_filter.mp hxMk).2.2
          have hmem_prev : vprev.1 ∈ (treePath T hT vk x).support := by
            rw [← hdir_eq]; exact treeDir_mem T hT _
          have hsp_cx := treeDist_split T hT hmem_x
          have hsp_vx := treeDist_split T hT hmem_prev
          have htri := treeDist_triangle T hT c vprev.1 x
          have hdk := hdist ⟨k, by omega⟩
          have hdprev := hdist ⟨k - 1, by omega⟩
          rw [treeDist_of_adj T hT hprev_adj] at hsp_vx
          dsimp only [vk, vprev] at hdk hdprev hsp_cx hsp_vx htri
          omega
        have hdirs_ne : dirs.Nonempty := by
          obtain ⟨x, hx⟩ := hMne
          exact ⟨treeDir T hT vk x (hne_vk x hx),
            Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hDk_card : 2 ≤ Dk.card := by
          rw [Finset.card_insert_of_notMem hvprev_not]
          have := hdirs_ne.card_pos; omega
        have hlink_vk := hlink vk
        obtain ⟨d₁, hd₁, d₂, hd₂, hdne, hext₁, hext₂⟩ := hlink_vk Dk hDk_card
        have hex_next : ∃ vnext ∈ dirs,
            ∀ g : MulAction.stabilizer G vk,
              (linkAction hact.1 vk).smul g vnext ≠ vnext →
              (linkAction hact.1 vk).smul g vnext ∉ Dk ∨
              (linkAction hact.1 vk).smul g⁻¹ vnext ∉ Dk := by
          by_cases h1p : d₁ = vprev
          · have h2p : d₂ ≠ vprev := fun h ↦ hdne (h1p.trans h.symm)
            exact ⟨d₂, (Finset.mem_insert.mp hd₂).resolve_left h2p, hext₂⟩
          · exact ⟨d₁, (Finset.mem_insert.mp hd₁).resolve_left h1p, hext₁⟩
        obtain ⟨vnext, hvnext_dirs, hvnext_ext⟩ := hex_next
        obtain ⟨⟨x₀, hx₀Mk⟩, _, hvnext_eq⟩ := Finset.mem_image.mp hvnext_dirs
        -- Extend `seq` by appending `vnext.1` at index `k + 1`.
        let seq' : Fin (k + 2) → V := fun i ↦
          if hi : i.val < k + 1 then seq ⟨i.val, hi⟩ else vnext.1
        have hseq'_lt : ∀ i : Fin (k + 1), seq' i.castSucc = seq i := fun i ↦ by
          dsimp only [seq']; rw [dite_eq_left (by simp only [Fin.val_castSucc]; exact i.isLt)]; rfl
        have hseq'_last : seq' ⟨k + 1, by omega⟩ = vnext.1 := by
          dsimp only [seq']; rw [dite_eq_right (by omega)]
        have hvnext_on_x0 : vnext.1 ∈ (treePath T hT c x₀).support := by
          have hvk_on := (Finset.mem_filter.mp hx₀Mk).2.2
          have hvnext_on_vx0 : vnext.1 ∈ (treePath T hT vk x₀).support := by
            rw [← hvnext_eq]; exact treeDir_mem T hT _
          have hdrop : (treePath T hT c x₀).dropUntil vk hvk_on = treePath T hT vk x₀ :=
            treePath_unique T hT _ ((treePath_isPath T hT c x₀).dropUntil hvk_on)
          exact SimpleGraph.Walk.support_dropUntil_subset_support _ hvk_on
            (hdrop.symm ▸ hvnext_on_vx0)
        have hvnext_dist : treeDist T hT c vnext.1 = k + 1 := by
          have hvk_on := (Finset.mem_filter.mp hx₀Mk).2.2
          have hsp1 := treeDist_split T hT hvk_on
          have hsp2 := treeDist_split T hT hvnext_on_x0
          have hvnext_on_vx0 : vnext.1 ∈ (treePath T hT vk x₀).support := by
            rw [← hvnext_eq]; exact treeDir_mem T hT _
          have hsp3 := treeDist_split T hT hvnext_on_vx0
          have hdk := hdist ⟨k, by omega⟩
          rw [treeDist_of_adj T hT vnext.2] at hsp3
          dsimp only [vk] at hdk hsp1 hsp3
          omega
        refine ⟨seq', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (hseq'_lt 0).trans h0
        · exact (hseq'_lt ⟨1, by omega⟩).trans h1
        · intro j
          by_cases hjk : j.val < k
          · have h1 : seq' j.castSucc = seq (⟨j.val, hjk⟩ : Fin k).castSucc := by
              dsimp only [seq']
              rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega)]; rfl
            have h2 : seq' j.succ = seq (⟨j.val, hjk⟩ : Fin k).succ := by
              dsimp only [seq']
              rw [dite_eq_left (by simp only [Fin.val_succ]; omega)]; rfl
            rw [h1, h2]; exact hadj ⟨j.val, hjk⟩
          · have hjeq : j.val = k := by omega
            have h1 : seq' j.castSucc = vk := by
              dsimp only [seq']
              rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega)]
              congr 1; exact Fin.ext (by simp only [Fin.val_castSucc]; exact hjeq)
            have h2 : seq' j.succ = vnext.1 := by
              dsimp only [seq']; rw [dite_eq_right (by simp only [Fin.val_succ]; omega)]
            rw [h1, h2]; exact vnext.2
        · intro j
          by_cases hjk : j.val < k + 1
          · dsimp only [seq']; rw [dite_eq_left hjk]; exact hdist ⟨j.val, hjk⟩
          · have hjeq : j.val = k + 1 := by omega
            dsimp only [seq']; rw [dite_eq_right hjk, hvnext_dist, hjeq]
        · exact ⟨x₀, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx₀Mk).1, (Finset.mem_filter.mp hx₀Mk).2.1,
              by rw [hseq'_last]; exact hvnext_on_x0⟩⟩
        · intro j hj g hne
          by_cases hjk : j.val < k
          · let j' : Fin k := ⟨j.val, hjk⟩
            have hcast : seq' j.castSucc = seq j'.castSucc := by
              have : j.castSucc = j'.castSucc.castSucc := Fin.ext rfl
              rw [this, hseq'_lt]
            have hsucc : seq' j.succ = seq j'.succ := by
              have : j.succ = j'.succ.castSucc := Fin.ext rfl
              rw [this, hseq'_lt]
            have hprev : seq' ⟨j.val - 1, by omega⟩ = seq ⟨j'.val - 1, by omega⟩ := by
              have : (⟨j.val - 1, by omega⟩ : Fin (k + 2)) =
                  (⟨j'.val - 1, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              rw [this, hseq'_lt]
            let g' : MulAction.stabilizer G (seq j'.castSucc) := ⟨g.1, hcast ▸ g.2⟩
            have hne' : g'.1 • seq j'.succ ≠ seq j'.succ := by simpa [g', hsucc] using hne
            rcases hext j' hj g' hne' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine Or.inl ⟨fun hEq ↦ h1 (by rw [← hsucc, ← hprev]; exact hEq),
                fun x hxA hxR hmem hbad ↦ h2 x hxA hxR (hcast ▸ hmem) ?_⟩
              have hbad' : g'.1 • seq j'.succ ∈ (treePath T hT (seq' j.castSucc) x).support := by
                change g.1 • seq j'.succ ∈ _; rwa [← hsucc]
              exact Eq.mp
                (congrArg (fun u ↦ g'.1 • seq j'.succ ∈ (treePath T hT u x).support) hcast) hbad'
            · refine Or.inr ⟨fun hEq ↦ h1 (by rw [← hsucc, ← hprev]; exact hEq),
                fun x hxA hxR hmem hbad ↦ h2 x hxA hxR (hcast ▸ hmem) ?_⟩
              have hbad' :
                  (g'.1)⁻¹ • seq j'.succ ∈ (treePath T hT (seq' j.castSucc) x).support := by
                change g.1⁻¹ • seq j'.succ ∈ _; rwa [← hsucc]
              exact Eq.mp
                (congrArg (fun u ↦ (g'.1)⁻¹ • seq j'.succ ∈ (treePath T hT u x).support) hcast)
                hbad'
          · have hjeq : j.val = k := by omega
            have hcast : seq' j.castSucc = vk := by
              have : j.castSucc = (⟨k, by omega⟩ : Fin (k + 1)).castSucc :=
                Fin.ext (by simp only [Fin.val_castSucc]; exact hjeq)
              rw [this, hseq'_lt]
            have hsucc : seq' j.succ = vnext.1 := by
              have : j.succ = ⟨k + 1, by omega⟩ :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              rw [this, hseq'_last]
            have hprev : seq' ⟨j.val - 1, by omega⟩ = vprev.1 := by
              have : (⟨j.val - 1, by omega⟩ : Fin (k + 2)) =
                  (⟨k - 1, by omega⟩ : Fin (k + 1)).castSucc :=
                Fin.ext (by simp only [Fin.val_castSucc]; omega)
              rw [this, hseq'_lt]
            let gk : MulAction.stabilizer G vk := ⟨g.1, hcast ▸ g.2⟩
            have hne_vk' : (linkAction hact.1 vk).smul gk vnext ≠ vnext := fun h ↦
              hne (by rw [hsucc]; exact congrArg Subtype.val h)
            have hnot_Dk : ∀ (s : MulAction.stabilizer G vk),
                (linkAction hact.1 vk).smul s vnext ∉ Dk →
                s.1 • vnext.1 ≠ vprev.1 ∧
                  ∀ x ∈ A, treeDist T hT c x = R → vk ∈ (treePath T hT c x).support →
                    s.1 • vnext.1 ∉ (treePath T hT vk x).support := by
              intro s hsnot
              refine ⟨fun hEq ↦ hsnot (Finset.mem_insert.mpr (Or.inl (Subtype.ext hEq))), ?_⟩
              intro x hxA hxR hvkx hmem
              have hxMk : x ∈ Mk := Finset.mem_filter.mpr ⟨hxA, hxR, hvkx⟩
              have hdir_eq : treeDir T hT vk x (hne_vk x hxMk) =
                  (linkAction hact.1 vk).smul s vnext :=
                (treeDir_eq_iff T hT (hne_vk x hxMk) _).mpr hmem
              exact hsnot (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨⟨x, hxMk⟩, Finset.mem_attach _ _, hdir_eq⟩))
            rcases hvnext_ext gk hne_vk' with h1 | h2
            · obtain ⟨ha, hb⟩ := hnot_Dk gk h1
              refine Or.inl ⟨fun hEq ↦ ha (by rw [← hsucc, ← hprev]; exact hEq),
                fun x hxA hxR hmem hbad ↦ hb x hxA hxR (hcast ▸ hmem) ?_⟩
              have hbad' : gk.1 • vnext.1 ∈ (treePath T hT (seq' j.castSucc) x).support := by
                change g.1 • vnext.1 ∈ _; rwa [← hsucc]
              exact Eq.mp (congrArg (fun u ↦ gk.1 • vnext.1 ∈ (treePath T hT u x).support) hcast)
                hbad'
            · obtain ⟨ha, hb⟩ := hnot_Dk gk⁻¹ h2
              refine Or.inr ⟨fun hEq ↦ ha (by
                change g.1⁻¹ • vnext.1 = vprev.1; rw [← hsucc, ← hprev]; exact hEq),
                fun x hxA hxR hmem hbad ↦ hb x hxA hxR (hcast ▸ hmem) ?_⟩
              have hbad' : (gk⁻¹).1 • vnext.1 ∈ (treePath T hT (seq' j.castSucc) x).support := by
                change g.1⁻¹ • vnext.1 ∈ _; rwa [← hsucc]
              exact Eq.mp
                (congrArg (fun u ↦ (gk⁻¹).1 • vnext.1 ∈ (treePath T hT u x).support) hcast) hbad'
  obtain ⟨seq, h0, h1, hadj, hdist, hMne, hext⟩ := hbuild R hR le_rfl
  let a : V := seq ⟨R, by omega⟩
  obtain ⟨x_end, hx_end⟩ := hMne
  have ha_eq : a = x_end := by
    have hsp := treeDist_split T hT (Finset.mem_filter.mp hx_end).2.2
    have hR1 := (Finset.mem_filter.mp hx_end).2.1
    have hR2 := hdist ⟨R, by omega⟩
    dsimp only at hR2
    have h0d : treeDist T hT a x_end = 0 := by dsimp only [a]; omega
    exact (treeDist_eq_zero_iff T hT a x_end).mp h0d
  have haA : a ∈ A := ha_eq ▸ (Finset.mem_filter.mp hx_end).1
  have haR : treeDist T hT c a = R := hdist ⟨R, by omega⟩
  -- Show the geodesic `treePath c a` visits exactly `seq 0, seq 1, ..., seq R`.
  have hseq_on : ∀ j : Fin (R + 1), seq j ∈ (treePath T hT c a).support := by
    intro j
    have hwalk_len : ∀ (d : ℕ) (hd : d ≤ R),
        treeDist T hT (seq ⟨R - d, by omega⟩) a ≤ d := by
      intro d
      induction d with
      | zero =>
        intro _; simp [a, treeDist_self]
      | succ d ih =>
        intro hd
        have hadj_m := hadj ⟨R - (d + 1), by omega⟩
        have htri := treeDist_triangle T hT (seq ⟨R - (d + 1), by omega⟩)
          (seq ⟨R - d, by omega⟩) a
        have hstep_eq : (⟨R - (d + 1), by omega⟩ : Fin R).succ = ⟨R - d, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hcast_eq : (⟨R - (d + 1), by omega⟩ : Fin R).castSucc = ⟨R - (d + 1), by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc])
        rw [hcast_eq, hstep_eq] at hadj_m
        rw [treeDist_of_adj T hT hadj_m] at htri
        have ih' := ih (by omega)
        omega
    obtain ⟨m, hm1, hm2, hm3⟩ := exists_treeMedian T hT c (seq j) a
    have hsp1 := treeDist_split T hT hm1
    have hsp2 := treeDist_split T hT hm2
    have hsp3 := treeDist_split T hT hm3
    have hle := hwalk_len (R - j.val) (by omega)
    have hfin_eq : (⟨R - (R - j.val), by omega⟩ : Fin (R + 1)) = j :=
      Fin.ext (by have := j.isLt; dsimp only; omega)
    rw [hfin_eq] at hle
    have hdj := hdist j
    rw [treeDist_symm T hT (seq j) m] at hsp3
    have hdm : treeDist T hT m (seq j) = 0 := by omega
    have hmeq : m = seq j := (treeDist_eq_zero_iff T hT m (seq j)).mp hdm
    exact hmeq ▸ hm2
  have hv1_on : v₁.1 ∈ (treePath T hT c a).support := h1 ▸ hseq_on ⟨1, by omega⟩
  have hsupport_eq : ∀ u ∈ (treePath T hT c a).support, ∃ j : Fin (R + 1), seq j = u := by
    intro u hu
    have hsp := treeDist_split T hT hu
    have hle : treeDist T hT c u ≤ R := by omega
    refine ⟨⟨treeDist T hT c u, by omega⟩, ?_⟩
    -- Both `seq ⟨d, _⟩` and `u` lie on `[c, a]` at the same distance `d` from `c`, hence coincide!
    let j : Fin (R + 1) := ⟨treeDist T hT c u, by omega⟩
    have hj_on := hseq_on j
    have hdj := hdist j
    have htake1 : ((treePath T hT c a).takeUntil u hu).length = j.val := by
      rw [treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hu)]; rfl
    have htake2 : ((treePath T hT c a).takeUntil (seq j) hj_on).length = j.val := by
      rw [treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hj_on)]; exact hdj
    obtain ⟨m, hmu, hmj, hmuj⟩ := exists_treeMedian T hT c u (seq j)
    have hm_on : m ∈ (treePath T hT c a).support :=
      SimpleGraph.Walk.support_takeUntil_subset_support _ hu
        ((treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hu)).symm ▸ hmu)
    have hmu_sp := treeDist_split T hT hmu
    have hmj_sp := treeDist_split T hT hmj
    have hcm_le : treeDist T hT c m ≤ j.val := by dsimp only [j]; omega
    have hmu_eq : treeDist T hT m u = 0 := by
      by_contra hpos
      have hne : m ≠ u := fun h ↦ hpos (by rw [h, treeDist_self])
      have hmj_ne : m ≠ seq j := fun h ↦ by
        rw [hdj, ← h, treeDist_self, add_zero] at hmj_sp
        dsimp only [j] at hmj_sp; omega
      have hm_le_a : treeDist T hT c m + treeDist T hT m a = R := by
        rw [← treeDist_split T hT hm_on, haR]
      have h1_dir := dir_ne_of_mem_path T hT hmuj hne hmj_ne
      have hm_ne_a : m ≠ a := fun h ↦ by
        rw [h, haR] at hmu_sp; rw [h] at hpos; omega
      have hu_on_ma : u ∈ (treePath T hT m a).support := by
        have hdrop := treePath_unique T hT _ ((treePath_isPath T hT c a).dropUntil hm_on)
        rw [← hdrop]
        have hsp_ca := SimpleGraph.Walk.take_spec (treePath T hT c a) hm_on
        rw [← hsp_ca, SimpleGraph.Walk.support_append, List.mem_append] at hu
        rcases hu with h_left | h_right
        · have htake_m := treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hm_on)
          rw [htake_m] at h_left
          have h1 := treeDist_split T hT h_left
          rw [treeDist_symm T hT u m] at h1; omega
        · have hcons : ((treePath T hT c a).dropUntil m hm_on).support =
              m :: ((treePath T hT c a).dropUntil m hm_on).support.tail :=
            walk_support_cons_tail T _
          rw [hcons]; exact List.mem_cons_of_mem _ h_right
      have hj_on_ma : seq j ∈ (treePath T hT m a).support := by
        have hdrop := treePath_unique T hT _ ((treePath_isPath T hT c a).dropUntil hm_on)
        rw [← hdrop]
        have hsp_ca := SimpleGraph.Walk.take_spec (treePath T hT c a) hm_on
        rw [← hsp_ca, SimpleGraph.Walk.support_append, List.mem_append] at hj_on
        rcases hj_on with h_left | h_right
        · have htake_m := treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hm_on)
          rw [htake_m] at h_left
          have h1 := treeDist_split T hT h_left
          rw [treeDist_symm T hT (seq j) m] at h1
          have : treeDist T hT m (seq j) = 0 := by omega
          exact (hmj_ne ((treeDist_eq_zero_iff T hT m (seq j)).mp this)).elim
        · have hcons : ((treePath T hT c a).dropUntil m hm_on).support =
              m :: ((treePath T hT c a).dropUntil m hm_on).support.tail :=
            walk_support_cons_tail T _
          rw [hcons]; exact List.mem_cons_of_mem _ h_right
      have hd1 := treeDir_eq_of_mem T hT hm_ne_a hne hu_on_ma
      have hd2 := treeDir_eq_of_mem T hT hm_ne_a hmj_ne hj_on_ma
      exact h1_dir (hd1.trans hd2.symm)
    have hmu_eq' : m = u := (treeDist_eq_zero_iff T hT m u).mp hmu_eq
    have hmj_0 : treeDist T hT m (seq j) = 0 := by
      rw [hmu_eq']
      rw [hdj, hmu_eq'] at hmj_sp
      change treeDist T hT c u = treeDist T hT c u + treeDist T hT u (seq j) at hmj_sp
      omega
    exact ((treeDist_eq_zero_iff T hT m (seq j)).mp hmj_0).symm.trans hmu_eq'
  -- Now prove `a` is extremal in `A`!
  refine ⟨a, haA, haR, hv1_on, fun g hga ↦ ?_⟩
  by_contra hboth; push Not at hboth
  have hd1 : treeDist T hT c (g • a) ≤ treeDist T hT c a := by rw [haR]; exact hball _ hboth.1
  have hd2 : treeDist T hT c (g⁻¹ • a) ≤ treeDist T hT c a := by rw [haR]; exact hball _ hboth.2
  obtain ⟨u_fix, hu_on, hu_fix⟩ := exists_fixed_on_path_of_dist_le T hT hact g c a hd1 hd2
  -- Find the LARGEST `j : Fin (R + 1)` such that `g • seq j = seq j`.
  let fixSet : Finset (Fin (R + 1)) := Finset.univ.filter fun j ↦ g • seq j = seq j
  have hfix_ne : fixSet.Nonempty := by
    obtain ⟨j, rfl⟩ := hsupport_eq u_fix hu_on
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu_fix⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image fixSet (fun j ↦ j.val) hfix_ne
  have hj₀_fix : g • seq j₀ = seq j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_lt : j₀.val < R := by
    by_contra hge
    have heq : j₀ = ⟨R, by omega⟩ := Fin.ext (by have := j₀.isLt; dsimp only; omega)
    rw [heq] at hj₀_fix
    exact hga hj₀_fix
  let j : Fin R := ⟨j₀.val, hj₀_lt⟩
  have hnext_not_fix : g • seq j.succ ≠ seq j.succ := by
    intro hf
    have hle := hj₀_max j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    simp [j] at hle
  let gS : MulAction.stabilizer G (seq j.castSucc) := ⟨g, hj₀_fix⟩
  by_cases hj0 : j.val = 0
  · -- `g` fixes `c = seq 0`, contradicts `hv₁_ext`!
    have hcj : seq j.castSucc = c := by
      have : j.castSucc = 0 := Fin.ext (by simp [Fin.val_castSucc, hj0])
      rw [this, h0]
    have hnext1 : seq j.succ = v₁.1 := by
      have : j.succ = ⟨1, by omega⟩ := Fin.ext (by simp [Fin.val_succ, hj0])
      rw [this, h1]
    let gc : MulAction.stabilizer G c := ⟨g, hcj ▸ hj₀_fix⟩
    have hne_v1 : (linkAction hact.1 c).smul gc v₁ ≠ v₁ := fun h ↦
      hnext_not_fix (by rw [hnext1]; exact congrArg Subtype.val h)
    have hdist_ga : treeDist T hT c (g • a) = R := by
      have := treeDist_smul T hT hact.1 g c a
      rw [gc.2] at this; rw [this, haR]
    have hdist_gia : treeDist T hT c (g⁻¹ • a) = R := by
      have := treeDist_smul T hT hact.1 g⁻¹ c a
      have hgc : g • c = c := gc.2
      have hgi : g⁻¹ • c = c := by
        calc g⁻¹ • c = g⁻¹ • (g • c) := by rw [hgc]
          _ = c := inv_smul_smul g c
      rw [hgi] at this; rw [this, haR]
    have hm1 : ((linkAction hact.1 c).smul gc v₁).1 ∈ (treePath T hT c (g • a)).support := by
      change g • v₁.1 ∈ (treePath T hT c (g • a)).support
      have hact1 : IsGraphAutAction (G := G) T := hact.1
      have hgc : g • c = c := gc.2
      have hmem : g • v₁.1 ∈ (treePath T hT (g • c) (g • a)).support := by
        have hmap := congrArg SimpleGraph.Walk.support (treePath_map_aut T hT hact1 g c a)
        exact hmap ▸ (by
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map.mpr ⟨v₁.1, hv1_on, rfl⟩)
      rwa [hgc] at hmem
    have hm2 : ((linkAction hact.1 c).smul gc⁻¹ v₁).1 ∈ (treePath T hT c (g⁻¹ • a)).support := by
      change g⁻¹ • v₁.1 ∈ (treePath T hT c (g⁻¹ • a)).support
      have hact1 : IsGraphAutAction (G := G) T := hact.1
      have hgc : g • c = c := gc.2
      have hgi : g⁻¹ • c = c := by
        calc g⁻¹ • c = g⁻¹ • (g • c) := by rw [hgc]
          _ = c := inv_smul_smul g c
      have hmem : g⁻¹ • v₁.1 ∈ (treePath T hT (g⁻¹ • c) (g⁻¹ • a)).support := by
        have hmap := congrArg SimpleGraph.Walk.support (treePath_map_aut T hT hact1 g⁻¹ c a)
        exact hmap ▸ (by
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map.mpr ⟨v₁.1, hv1_on, rfl⟩)
      rwa [hgi] at hmem
    rcases hv₁_ext gc hne_v1 with hno1 | hno2
    · exact hno1 (g • a) hboth.1 hdist_ga hm1
    · exact hno2 (g⁻¹ • a) hboth.2 hdist_gia hm2
  · -- `1 ≤ j.val < R`: `g` fixes `vj = seq j.castSucc`, contradicts `hext j`!
    have hj1 : 1 ≤ j.val := by omega
    let vj := seq j.castSucc
    have hstep := hext j hj1 gS hnext_not_fix
    -- Show that for `s ∈ {g, g⁻¹}` (fixing `vj`), `s • seq j.succ` cannot satisfy the exclusion!
    have hnot_ext : ∀ (s : MulAction.stabilizer G vj), s.1 • a ∈ A →
        ¬ (s.1 • seq j.succ ≠ seq ⟨j.val - 1, by omega⟩ ∧
          ∀ x ∈ A, treeDist T hT c x = R → vj ∈ (treePath T hT c x).support →
            s.1 • seq j.succ ∉ (treePath T hT vj x).support) := by
      intro s hsaA ⟨hprev, hno⟩
      let vprev_pt := seq ⟨j.val - 1, by omega⟩
      have hvj_ne_c : vj ≠ c := fun h ↦ by
        have := hdist j.castSucc
        simp only [Fin.val_castSucc] at this
        rw [show seq j.castSucc = vj from rfl, h, treeDist_self] at this
        omega
      have hvj_ne_a : vj ≠ a := fun h ↦ by
        have := hdist j.castSucc
        simp only [Fin.val_castSucc] at this
        rw [show seq j.castSucc = vj from rfl, h, haR] at this
        omega
      have hvj_ne_sa : vj ≠ s.1 • a := fun h ↦
        hvj_ne_a ((MulAction.toPerm s.1).injective (s.2.trans h))
      -- Direction from `vj` to `c` is `vprev_pt`; to `s.1 • a` is `s.1 • seq j.succ`.
      have hdir_c : (treeDir T hT vj c hvj_ne_c).1 = vprev_pt := by
        have h1 : vprev_pt ∈ (treePath T hT vj c).support := by
          have hp1 := hseq_on ⟨j.val - 1, by omega⟩
          have hp2 := hseq_on j.castSucc
          have htake := treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hp2)
          rw [← treePath_reverse T hT c vj, SimpleGraph.Walk.support_reverse, List.mem_reverse,
            ← htake]
          have hsp := SimpleGraph.Walk.take_spec (treePath T hT c a) hp2
          rw [← hsp, SimpleGraph.Walk.support_append, List.mem_append] at hp1
          rcases hp1 with hl | hr
          · exact hl
          · have hdrop := treePath_unique T hT _ ((treePath_isPath T hT c a).dropUntil hp2)
            have hcons : ((treePath T hT c a).dropUntil vj hp2).support =
                vj :: ((treePath T hT c a).dropUntil vj hp2).support.tail :=
              walk_support_cons_tail T _
            have hm : vprev_pt ∈ (treePath T hT vj a).support := by
              rw [← hdrop, hcons]; exact List.mem_cons_of_mem _ hr
            have hsp1 := treeDist_split T hT hp2
            have hsp2 := treeDist_split T hT hm
            have hsp3 := treeDist_split T hT (hseq_on ⟨j.val - 1, by omega⟩)
            have hd1 := hdist j.castSucc
            have hd2 := hdist ⟨j.val - 1, by omega⟩
            dsimp only [vj, vprev_pt] at hsp1 hsp2 hsp3 hd1 hd2
            simp only [Fin.val_castSucc] at hd1
            omega
        have hadj_vp : T.Adj vj vprev_pt := by
          have hpred := hadj ⟨j.val - 1, by omega⟩
          have heq1 : (⟨j.val - 1, by omega⟩ : Fin R).succ = j.castSucc := by ext; simp; omega
          rw [heq1] at hpred; exact hpred.symm
        exact congrArg Subtype.val ((treeDir_eq_iff T hT hvj_ne_c ⟨vprev_pt, hadj_vp⟩).mpr h1)
      have hdir_a : (treeDir T hT vj a hvj_ne_a).1 = seq j.succ := by
        have hmem : seq j.succ ∈ (treePath T hT vj a).support := by
          have hp1 := hseq_on j.succ
          have hp2 := hseq_on j.castSucc
          have hdrop := treePath_unique T hT _ ((treePath_isPath T hT c a).dropUntil hp2)
          rw [← hdrop]
          have hsp := SimpleGraph.Walk.take_spec (treePath T hT c a) hp2
          rw [← hsp, SimpleGraph.Walk.support_append, List.mem_append] at hp1
          rcases hp1 with hl | hr
          · have htake := treePath_unique T hT _ ((treePath_isPath T hT c a).takeUntil hp2)
            rw [htake] at hl
            have hsp1 := treeDist_split T hT hl
            have hd1 := hdist j.castSucc
            have hd2 := hdist j.succ
            simp only [Fin.val_castSucc, Fin.val_succ] at hd1 hd2
            omega
          · have hcons : ((treePath T hT c a).dropUntil vj hp2).support =
                vj :: ((treePath T hT c a).dropUntil vj hp2).support.tail :=
              walk_support_cons_tail T _
            rw [hcons]; exact List.mem_cons_of_mem _ hr
        exact congrArg Subtype.val ((treeDir_eq_iff T hT hvj_ne_a ⟨seq j.succ, hadj j⟩).mpr hmem)
      have hmem_sa : s.1 • seq j.succ ∈ (treePath T hT vj (s.1 • a)).support := by
        have hsm := treeDir_smul T hT hact.1 s.1 hvj_ne_a
        rw [hdir_a] at hsm
        have h1 := treeDir_mem T hT (u := s.1 • vj) (v := s.1 • a)
          (fun h ↦ hvj_ne_a ((MulAction.toPerm s.1).injective h))
        rw [← hsm] at h1
        have hs2 : s.1 • vj = vj := s.2
        rwa [hs2] at h1
      have hdir_sa : (treeDir T hT vj (s.1 • a) hvj_ne_sa).1 = s.1 • seq j.succ := by
        have hadj_s : T.Adj vj (s.1 • seq j.succ) := by
          have := hact.1 s.1 (hadj j); rwa [s.2] at this
        have heq := (treeDir_eq_iff T hT hvj_ne_sa ⟨s.1 • seq j.succ, hadj_s⟩).mpr hmem_sa
        exact congrArg Subtype.val heq
      have hdir_ne : treeDir T hT vj c hvj_ne_c ≠ treeDir T hT vj (s.1 • a) hvj_ne_sa := fun h ↦
        hprev (by have := congrArg Subtype.val h; rw [hdir_c, hdir_sa] at this; exact this.symm)
      have hvj_on_csa := mem_path_of_dir_ne T hT hvj_ne_c hvj_ne_sa hdir_ne
      have hdist_sa : treeDist T hT c (s.1 • a) = R := by
        rw [hvj_on_csa.2]
        have hd_vja : treeDist T hT vj (s.1 • a) = treeDist T hT vj a := by
          have := treeDist_smul T hT hact.1 s.1 vj a; rwa [s.2] at this
        have hsp := treeDist_split T hT (hseq_on j.castSucc)
        change treeDist T hT c a = treeDist T hT c vj + treeDist T hT vj a at hsp
        rw [hd_vja]; omega
      exact hno (s.1 • a) hsaA hdist_sa hvj_on_csa.1 hmem_sa
    rcases hstep with h1 | h2
    · exact hnot_ext gS hboth.1 h1
    · exact hnot_ext gS⁻¹ hboth.2 h2

include hT in
/-- **Theorem 7 Part 2 (Bowditch 2000)**: an inversion-free tree action with diffuse link actions
is diffuse on vertices. -/
theorem isDiffuseAction_of_tree_link_diffuse
    (hact : IsInversionFreeGraphAction (G := G) T)
    (hlink : ∀ v : V, letI := linkAction hact.1 v
      IsDiffuseAction (MulAction.stabilizer G v) {w : V // T.Adj v w}) :
    IsDiffuseAction G V := by
  classical
  intro A hAcard
  -- Maximize `treeDist p.1 p.2` over `A ×ˢ A` to obtain diameter `D ≥ 1`.
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hdiam_max⟩ :=
    Finset.exists_max_image (A ×ˢ A) (fun p ↦ treeDist T hT p.1 p.2) (hAne.product hAne)
  have hx₀A : x₀ ∈ A := (Finset.mem_product.mp hxy₀).1
  have hy₀A : y₀ ∈ A := (Finset.mem_product.mp hxy₀).2
  let D : ℕ := treeDist T hT x₀ y₀
  have hD_pos : 1 ≤ D := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hle := hdiam_max (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
    dsimp only at hle
    have hpos : 0 < treeDist T hT u v :=
      Nat.pos_of_ne_zero (mt (treeDist_eq_zero_iff T hT u v).mp huv)
    omega
  -- Any vertex `c` at distance `k ≤ D` along `[x₀, y₀]` has `d(c, x₀) = k, d(c, y₀) = D - k`.
  have hex_on_path : ∀ k : ℕ, k ≤ D →
      ∃ c ∈ (treePath T hT x₀ y₀).support,
        treeDist T hT x₀ c = k ∧ treeDist T hT c y₀ = D - k := by
    intro k hk
    have hlen : (treePath T hT x₀ y₀).support.length = D + 1 :=
      SimpleGraph.Walk.length_support (treePath T hT x₀ y₀)
    let c : V := (treePath T hT x₀ y₀).support[k]'(by omega)
    have hc_mem : c ∈ (treePath T hT x₀ y₀).support := List.getElem_mem _
    have hsp := treeDist_split T hT hc_mem
    -- Show `treeDist x₀ c = k` by checking `(takeUntil c hc_mem).support` is `take (k + 1)`!
    have hdist_c : treeDist T hT x₀ c = k := by
      have hnd := (treePath_isPath T hT x₀ y₀).support_nodup
      have htake := treePath_unique T hT _ ((treePath_isPath T hT x₀ y₀).takeUntil hc_mem)
      dsimp only [treeDist]
      rw [← htake]
      have hsp_eq := SimpleGraph.Walk.take_spec (treePath T hT x₀ y₀) hc_mem
      have hlen_t := SimpleGraph.Walk.length_support ((treePath T hT x₀ y₀).takeUntil c hc_mem)
      have hidx : ((treePath T hT x₀ y₀).takeUntil c hc_mem).support.length - 1 = k := by
        have hsub_len : ((treePath T hT x₀ y₀).takeUntil c hc_mem).support.length ≤
            (treePath T hT x₀ y₀).support.length := by
          have hsup := congrArg SimpleGraph.Walk.support hsp_eq
          rw [SimpleGraph.Walk.support_append] at hsup
          rw [← hsup, List.length_append]; omega
        set m : ℕ := ((treePath T hT x₀ y₀).takeUntil c hc_mem).support.length - 1
        have h1 : ((treePath T hT x₀ y₀).takeUntil c hc_mem).support[m]'(by omega) = c := by
          have := SimpleGraph.Walk.getLast_support ((treePath T hT x₀ y₀).takeUntil c hc_mem)
          rw [← List.getLast_eq_getElem]
          exact this
        have hget : (treePath T hT x₀ y₀).support[m]'(by omega) = c := by
          have hsup := congrArg SimpleGraph.Walk.support hsp_eq
          rw [SimpleGraph.Walk.support_append] at hsup
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem (by omega), ← hsup, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), h1]
        exact (List.Nodup.getElem_inj_iff hnd).mp hget
      omega
    exact ⟨c, hc_mem, hdist_c, by omega⟩
  by_cases hEven : D % 2 = 0
  · -- **Even diameter `D = 2 * r` (`r ≥ 1`)**: unique center `c`, two extremal directions at `c`!
    let r : ℕ := D / 2
    have hr : 1 ≤ r := by omega
    have h2r : 2 * r = D := by omega
    obtain ⟨c, hc_on, hcx, hcy⟩ := hex_on_path r (by omega)
    have hball : ∀ z ∈ A, treeDist T hT c z ≤ r := by
      intro z hz
      obtain ⟨m, hmx, hmy, hmxy⟩ := exists_treeMedian T hT z x₀ y₀
      have h1 := treeDist_split T hT hmx
      have h2 := treeDist_split T hT hmy
      have h3 := treeDist_split T hT hmxy
      have hdx : treeDist T hT z x₀ ≤ D := hdiam_max (z, x₀) (Finset.mem_product.mpr ⟨hz, hx₀A⟩)
      have hdy : treeDist T hT z y₀ ≤ D := hdiam_max (z, y₀) (Finset.mem_product.mpr ⟨hz, hy₀A⟩)
      -- Since both `c` and `m` lie on `[x₀, y₀]`, `treeDist c m = |treeDist x₀ c - treeDist x₀ m|`!
      have hcm : treeDist T hT c m ≤
          max (treeDist T hT x₀ m) (treeDist T hT m y₀) - r := by
        -- Here `treeDist c z ≤ treeDist c m + treeDist m z`, `treeDist x₀ m + treeDist m y₀ = 2r`,
        -- and `treeDist c m` is bounded by `treeDist x₀ c - treeDist x₀ m` or
        -- `treeDist m y₀ - treeDist c y₀`.
        obtain ⟨u, huc, hum, hcm_u⟩ := exists_treeMedian T hT x₀ c m
        -- Actually we know directly from `c, m ∈ [x₀, y₀]`:
        -- Bound `treeDist c m + r ≤ max(d(x₀, m), d(m, y₀))`.
        have hcm_eq : treeDist T hT c m + treeDist T hT x₀ m = r ∨
            treeDist T hT c m + treeDist T hT m y₀ = r := by
          have hsp_cm := SimpleGraph.Walk.take_spec (treePath T hT x₀ y₀) hc_on
          rw [← hsp_cm, SimpleGraph.Walk.support_append, List.mem_append] at hmxy
          rcases hmxy with hl | hr_
          · left
            have ht := treePath_unique T hT _ ((treePath_isPath T hT x₀ y₀).takeUntil hc_on)
            rw [ht] at hl
            have := treeDist_split T hT hl
            rw [treeDist_symm T hT m c] at this; omega
          · right
            have hd := treePath_unique T hT _ ((treePath_isPath T hT x₀ y₀).dropUntil hc_on)
            have hcons : ((treePath T hT x₀ y₀).dropUntil c hc_on).support =
                c :: ((treePath T hT x₀ y₀).dropUntil c hc_on).support.tail :=
              walk_support_cons_tail T _
            have hm_cy : m ∈ (treePath T hT c y₀).support := by
              rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr_
            have := treeDist_split T hT hm_cy; omega
        omega
      have htri := treeDist_triangle T hT c m z
      rw [treeDist_symm T hT z m, treeDist_symm T hT m x₀] at h1
      rw [treeDist_symm T hT z m] at h2
      omega
    let M : Finset V := A.filter fun z ↦ treeDist T hT c z = r
    have hx₀M : x₀ ∈ M := Finset.mem_filter.mpr ⟨hx₀A, by rw [treeDist_symm]; exact hcx⟩
    have hy₀M : y₀ ∈ M := Finset.mem_filter.mpr ⟨hy₀A, by omega⟩
    have hne_c : ∀ z ∈ M, c ≠ z := fun z hz hEq ↦ by
      have := (Finset.mem_filter.mp hz).2; rw [← hEq, treeDist_self] at this; omega
    let dirs : Finset {w : V // T.Adj c w} :=
      M.attach.image fun z ↦ treeDir T hT c z.1 (hne_c z.1 z.2)
    have hdirs_card : 2 ≤ dirs.card := by
      have h1 : treeDir T hT c x₀ (hne_c x₀ hx₀M) ∈ dirs :=
        Finset.mem_image.mpr ⟨⟨x₀, hx₀M⟩, Finset.mem_attach _ _, rfl⟩
      have h2 : treeDir T hT c y₀ (hne_c y₀ hy₀M) ∈ dirs :=
        Finset.mem_image.mpr ⟨⟨y₀, hy₀M⟩, Finset.mem_attach _ _, rfl⟩
      have hne12 : treeDir T hT c x₀ (hne_c x₀ hx₀M) ≠ treeDir T hT c y₀ (hne_c y₀ hy₀M) :=
        dir_ne_of_mem_path T hT hc_on (hne_c x₀ hx₀M) (hne_c y₀ hy₀M)
      exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne12⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hext₁, hext₂⟩ := hlink c dirs hdirs_card
    have hmk : ∀ w ∈ dirs,
        (∀ g : MulAction.stabilizer G c,
          (linkAction hact.1 c).smul g w ≠ w →
          (linkAction hact.1 c).smul g w ∉ dirs ∨ (linkAction hact.1 c).smul g⁻¹ w ∉ dirs) →
        ∃ a ∈ A, treeDist T hT c a = r ∧ w.1 ∈ (treePath T hT c a).support ∧
          ∀ g : G, g • a ≠ a → g • a ∉ A ∨ g⁻¹ • a ∉ A := by
      intro w hw hext
      obtain ⟨⟨z₀, hz₀M⟩, _, rfl⟩ := Finset.mem_image.mp hw
      refine exists_extremal_along_dir T hT hact hlink A c r hr hball _
        ⟨z₀, (Finset.mem_filter.mp hz₀M).1, (Finset.mem_filter.mp hz₀M).2,
          treeDir_mem T hT _⟩ (fun g hg ↦ ?_)
      rcases hext g hg with h1 | h2
      · left; intro z hzA hzR hmem
        have hzM : z ∈ M := Finset.mem_filter.mpr ⟨hzA, hzR⟩
        have hdir : treeDir T hT c z (hne_c z hzM) = (linkAction hact.1 c).smul g _ :=
          (treeDir_eq_iff T hT _ _).mpr hmem
        exact h1 (Finset.mem_image.mpr ⟨⟨z, hzM⟩, Finset.mem_attach _ _, hdir⟩)
      · right; intro z hzA hzR hmem
        have hzM : z ∈ M := Finset.mem_filter.mpr ⟨hzA, hzR⟩
        have hdir : treeDir T hT c z (hne_c z hzM) = (linkAction hact.1 c).smul g⁻¹ _ :=
          (treeDir_eq_iff T hT _ _).mpr hmem
        exact h2 (Finset.mem_image.mpr ⟨⟨z, hzM⟩, Finset.mem_attach _ _, hdir⟩)
    obtain ⟨a₁, ha₁A, ha₁R, ha₁w, ha₁ext⟩ := hmk w₁ hw₁ hext₁
    obtain ⟨a₂, ha₂A, ha₂R, ha₂w, ha₂ext⟩ := hmk w₂ hw₂ hext₂
    have ha12_ne : a₁ ≠ a₂ := by
      intro heq; subst heq
      have hne_c1 : c ≠ a₁ := fun h ↦ by rw [← h, treeDist_self] at ha₁R; omega
      have h1 := (treeDir_eq_iff T hT hne_c1 w₁).mpr ha₁w
      have h2 := (treeDir_eq_iff T hT hne_c1 w₂).mpr ha₂w
      exact hwne (h1.symm.trans h2)
    exact ⟨a₁, ha₁A, a₂, ha₂A, ha12_ne, ha₁ext, ha₂ext⟩
  · -- Odd diameter `D = 2 * r + 1`: central edge `(c₁, c₂)` with `d(c₁, x₀) = r, d(c₂, y₀) = r`.
    let r : ℕ := D / 2
    have h2r1 : 2 * r + 1 = D := by omega
    obtain ⟨c₁, hc₁_on, hc₁x, hc₁y⟩ := hex_on_path r (by omega)
    obtain ⟨c₂, hc₂_on, hc₂x, hc₂y⟩ := hex_on_path (r + 1) (by omega)
    have hc12_adj : T.Adj c₁ c₂ := by
      -- Both lie on `[x₀, y₀]` at distances `r` and `r + 1`, so `treeDist c₁ c₂ = 1`!
      have hsp_c1 := SimpleGraph.Walk.take_spec (treePath T hT x₀ y₀) hc₁_on
      rw [← hsp_c1, SimpleGraph.Walk.support_append, List.mem_append] at hc₂_on
      have hc2_on_c1y : c₂ ∈ (treePath T hT c₁ y₀).support := by
        rcases hc₂_on with hl | hr_
        · have ht := treePath_unique T hT _ ((treePath_isPath T hT x₀ y₀).takeUntil hc₁_on)
          rw [ht] at hl; have := treeDist_split T hT hl; omega
        · have hd := treePath_unique T hT _ ((treePath_isPath T hT x₀ y₀).dropUntil hc₁_on)
          have hcons : ((treePath T hT x₀ y₀).dropUntil c₁ hc₁_on).support =
              c₁ :: ((treePath T hT x₀ y₀).dropUntil c₁ hc₁_on).support.tail :=
            walk_support_cons_tail T _
          rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr_
      have hsp := treeDist_split T hT hc2_on_c1y
      have hd1 : treeDist T hT c₁ c₂ = 1 := by omega
      cases hp : treePath T hT c₁ c₂ with
      | nil => simp [treeDist, hp] at hd1
      | @cons _ w _ hadj rest =>
        simp only [treeDist, hp, SimpleGraph.Walk.length_cons] at hd1
        have hlen0 : rest.length = 0 := by omega
        have hweq : w = c₂ := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        exact hweq ▸ hadj
    -- Every `z ∈ A` has `treeDist c₂ z ≤ r + 1`; if equal, `c₁ ∈ [c₂, z]`.
    have hside_info : ∀ (u v : V) (huv : T.Adj u v) (a₀ b₀ : V),
        a₀ ∈ A → b₀ ∈ A → treeDist T hT a₀ b₀ = 2 * r + 1 →
        u ∈ (treePath T hT a₀ b₀).support → v ∈ (treePath T hT a₀ b₀).support →
        treeDist T hT a₀ u = r → treeDist T hT v b₀ = r →
        (∀ z ∈ A, treeDist T hT v z ≤ r + 1) ∧
        (∀ z ∈ A, treeDist T hT v z = r + 1 → u ∈ (treePath T hT v z).support) := by
      intro u v huv a₀ b₀ ha₀ hb₀ hdab hu_on hv_on hdu hdv
      have hu_on_va : u ∈ (treePath T hT v a₀).support := by
        have hsp_v := SimpleGraph.Walk.take_spec (treePath T hT a₀ b₀) hv_on
        have hu_on' := hu_on
        rw [← hsp_v, SimpleGraph.Walk.support_append, List.mem_append] at hu_on'
        rcases hu_on' with hl | hr_
        · have ht := treePath_unique T hT _ ((treePath_isPath T hT a₀ b₀).takeUntil hv_on)
          rw [ht] at hl
          rwa [← treePath_reverse T hT a₀ v, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        · have hd := treePath_unique T hT _ ((treePath_isPath T hT a₀ b₀).dropUntil hv_on)
          have hcons : ((treePath T hT a₀ b₀).dropUntil v hv_on).support =
              v :: ((treePath T hT a₀ b₀).dropUntil v hv_on).support.tail :=
            walk_support_cons_tail T _
          have hm : u ∈ (treePath T hT v b₀).support := by
            rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr_
          have := treeDist_split T hT hm
          have := treeDist_split T hT hu_on
          have := treeDist_split T hT hv_on
          rw [treeDist_symm T hT v u] at *
          omega
      have hprop : ∀ z ∈ A, treeDist T hT v z ≤ r + 1 ∧
          (treeDist T hT v z = r + 1 → u ∈ (treePath T hT v z).support) := by
        intro z hz
        obtain ⟨m, hma, hmb, hmab⟩ := exists_treeMedian T hT z a₀ b₀
        have h1 := treeDist_split T hT hma
        have h2 := treeDist_split T hT hmb
        have h3 := treeDist_split T hT hmab
        have hza : treeDist T hT z a₀ ≤ 2 * r + 1 := by
          have := hdiam_max (z, a₀) (Finset.mem_product.mpr ⟨hz, ha₀⟩)
          dsimp only at this; omega
        have hzb : treeDist T hT z b₀ ≤ 2 * r + 1 := by
          have := hdiam_max (z, b₀) (Finset.mem_product.mpr ⟨hz, hb₀⟩)
          dsimp only at this; omega
        -- Split on whether `m` lies on `[a₀, u]` or on `[v, b₀]`!
        have hm_side : m ∈ (treePath T hT a₀ u).support ∨ m ∈ (treePath T hT v b₀).support := by
          have hsp_u := SimpleGraph.Walk.take_spec (treePath T hT a₀ b₀) hu_on
          rw [← hsp_u, SimpleGraph.Walk.support_append, List.mem_append] at hmab
          rcases hmab with hl | hr_
          · left
            have ht := treePath_unique T hT _ ((treePath_isPath T hT a₀ b₀).takeUntil hu_on)
            rwa [← ht]
          · have hd := treePath_unique T hT _ ((treePath_isPath T hT a₀ b₀).dropUntil hu_on)
            have hcons : ((treePath T hT a₀ b₀).dropUntil u hu_on).support =
                u :: ((treePath T hT a₀ b₀).dropUntil u hu_on).support.tail :=
              walk_support_cons_tail T _
            have hm_ub : m ∈ (treePath T hT u b₀).support := by
              rw [← hd, hcons]; exact List.mem_cons_of_mem _ hr_
            have huv_on_ub : v ∈ (treePath T hT u b₀).support := by
              have hsp_v := treeDist_split T hT hv_on
              have hsp_u2 := treeDist_split T hT hu_on
              have hsp_v2 := SimpleGraph.Walk.take_spec (treePath T hT a₀ b₀) hu_on
              rw [← hsp_v2, SimpleGraph.Walk.support_append, List.mem_append] at hv_on
              rcases hv_on with hvl | hvr
              · have ht := treePath_unique T hT _ ((treePath_isPath T hT a₀ b₀).takeUntil hu_on)
                rw [ht] at hvl; have := treeDist_split T hT hvl; omega
              · rw [← hd, hcons]; exact List.mem_cons_of_mem _ hvr
            have hdrop_v := treePath_unique T hT _ ((treePath_isPath T hT u b₀).dropUntil huv_on_ub)
            have hsp_ub := SimpleGraph.Walk.take_spec (treePath T hT u b₀) huv_on_ub
            rw [← hsp_ub, SimpleGraph.Walk.support_append, List.mem_append] at hm_ub
            rcases hm_ub with hml | hmr
            · have htake_v : (treePath T hT u b₀).takeUntil v huv_on_ub =
                  SimpleGraph.Walk.cons huv .nil :=
                (treePath_unique T hT _ ((treePath_isPath T hT u b₀).takeUntil huv_on_ub)).trans
                  (treePath_of_adj T hT huv)
              rw [htake_v] at hml
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hml
              rcases hml with rfl | rfl
              · exact Or.inl (SimpleGraph.Walk.end_mem_support _)
              · exact Or.inr (SimpleGraph.Walk.start_mem_support _)
            · right
              have hcons2 : ((treePath T hT u b₀).dropUntil v huv_on_ub).support =
                  v :: ((treePath T hT u b₀).dropUntil v huv_on_ub).support.tail :=
                walk_support_cons_tail T _
              rw [← hdrop_v, hcons2]; exact List.mem_cons_of_mem _ hmr
        rcases hm_side with hmu | hmv
        · have hsp_mu := treeDist_split T hT hmu
          have htri := treeDist_triangle T hT v u z
          have htri2 := treeDist_triangle T hT u m z
          rw [treeDist_of_adj T hT huv.symm] at htri
          rw [treeDist_symm T hT u m] at htri2
          rw [treeDist_symm T hT z m, treeDist_symm T hT m a₀] at h1
          rw [treeDist_symm T hT z m] at h2
          have hle : treeDist T hT v z ≤ r + 1 := by omega
          refine ⟨hle, fun heq ↦ ?_⟩
          -- Since `d(v, z) = r + 1` and `d(u, z) ≤ r`, `u` MUST lie on `[v, z]`!
          have huz : treeDist T hT u z ≤ r := by omega
          by_contra hu_not
          have hvz_ne : v ≠ z := fun h ↦ by rw [h, treeDist_self] at heq; omega
          have hvu_ne : v ≠ u := T.ne_of_adj huv.symm
          have hdir_ne : treeDir T hT v z hvz_ne ≠ ⟨u, huv.symm⟩ := fun h ↦
            hu_not ((treeDir_eq_iff T hT hvz_ne ⟨u, huv.symm⟩).mp h)
          have hdir_u : treeDir T hT v u hvu_ne = ⟨u, huv.symm⟩ :=
            (treeDir_eq_iff T hT hvu_ne ⟨u, huv.symm⟩).mpr (SimpleGraph.Walk.end_mem_support _)
          have := (mem_path_of_dir_ne T hT hvu_ne hvz_ne (hdir_u.symm ▸ hdir_ne.symm)).2
          rw [treeDist_of_adj T hT huv] at this; omega
        · have hsp_mv := treeDist_split T hT hmv
          have htri := treeDist_triangle T hT v m z
          rw [treeDist_symm T hT z m, treeDist_symm T hT m a₀] at h1
          rw [treeDist_symm T hT z m] at h2
          have hlt : treeDist T hT v z ≤ r := by omega
          exact ⟨by omega, fun heq ↦ by omega⟩
      exact ⟨fun z hz ↦ (hprop z hz).1, fun z hz ↦ (hprop z hz).2⟩
    have hside1 := hside_info c₁ c₂ hc12_adj x₀ y₀ hx₀A hy₀A h2r1.symm hc₁_on hc₂_on hc₁x (by omega)
    have hc2_on_rev : c₂ ∈ (treePath T hT y₀ x₀).support := by
      rwa [← treePath_reverse T hT x₀ y₀, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hc1_on_rev : c₁ ∈ (treePath T hT y₀ x₀).support := by
      rwa [← treePath_reverse T hT x₀ y₀, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hside2 := hside_info c₂ c₁ hc12_adj.symm y₀ x₀ hy₀A hx₀A
      (by rw [treeDist_symm]; exact h2r1.symm) hc2_on_rev hc1_on_rev
      (by rw [treeDist_symm]; omega) (by rw [treeDist_symm]; exact hc₁x)
    -- Extremal point `a₁` on the `c₁`-side (center `c₂`, radius `r + 1`, unique dir `c₁`)!
    obtain ⟨a₁, ha₁A, ha₁R, ha₁c1, ha₁ext⟩ :=
      exists_extremal_along_dir T hT hact hlink A c₂ (r + 1) (by omega) hside1.1 ⟨c₁, hc12_adj.symm⟩
        ⟨x₀, hx₀A, by rw [treeDist_symm]; exact hc₂x,
          hside1.2 x₀ hx₀A (by rw [treeDist_symm]; exact hc₂x)⟩
        (fun g hg ↦ Or.inl fun z hzA hzR hmem ↦ by
          have hz_ne : c₂ ≠ z := fun h ↦ by rw [h, treeDist_self] at hzR; omega
          have h1 := (treeDir_eq_iff T hT hz_ne ⟨c₁, hc12_adj.symm⟩).mpr (hside1.2 z hzA hzR)
          have h2 :=
            (treeDir_eq_iff T hT hz_ne ((linkAction hact.1 c₂).smul g ⟨c₁, hc12_adj.symm⟩)).mpr hmem
          exact hg (h2.symm.trans h1))
    -- Extremal point `a₂` on the `c₂`-side (center `c₁`, radius `r + 1`, unique dir `c₂`)!
    obtain ⟨a₂, ha₂A, ha₂R, ha₂c2, ha₂ext⟩ :=
      exists_extremal_along_dir T hT hact hlink A c₁ (r + 1) (by omega) hside2.1 ⟨c₂, hc12_adj⟩
        ⟨y₀, hy₀A, by omega, hside2.2 y₀ hy₀A (by omega)⟩
        (fun g hg ↦ Or.inl fun z hzA hzR hmem ↦ by
          have hz_ne : c₁ ≠ z := fun h ↦ by rw [h, treeDist_self] at hzR; omega
          have h1 := (treeDir_eq_iff T hT hz_ne ⟨c₂, hc12_adj⟩).mpr (hside2.2 z hzA hzR)
          have h2 :=
            (treeDir_eq_iff T hT hz_ne ((linkAction hact.1 c₁).smul g ⟨c₂, hc12_adj⟩)).mpr hmem
          exact hg (h2.symm.trans h1))
    have ha12_ne : a₁ ≠ a₂ := by
      intro heq; subst heq
      have hsp1 := treeDist_split T hT ha₁c1
      have hsp2 := treeDist_split T hT ha₂c2
      dsimp only at hsp1 hsp2
      rw [treeDist_of_adj T hT hc12_adj.symm] at hsp1
      rw [treeDist_of_adj T hT hc12_adj] at hsp2
      omega
    exact ⟨a₁, ha₁A, a₂, ha₂A, ha12_ne, ha₁ext, ha₂ext⟩

end TreeDiffuse

end CubeUP.WeaklyDiffuse
