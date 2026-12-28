/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Hyperbolic3.Q7.Proved

/-!
# Kourovka Notebook Problem 21.34

Clay asks whether some unique product group is not locally invariant orderable
(Kourovka Notebook, 21st edition, Problem 21.34). The arithmetic Kleinian group
`Depth1.q7Group` has unique products and is not diffuse, and a locally invariant
order makes a group diffuse.

The second fact is the easy direction of Linnell and Witte Morris, *Amenable groups
with a locally invariant order are locally indicable*, Groups Geom. Dyn. 8 (2014),
Proposition 6.2, which they credit to Chiswell, *Locally invariant orders on groups*,
Internat. J. Algebra Comput. 16 (2006), Lemma 1.2(2).

The three definitions `IsStrictPartialOrder`, `IsLocallyInvariantOrder`, and
`IsLocallyInvariantOrderable`, together with the statement of `kourovka_21_34`, are
copied verbatim (under namespace `K2134`) from `FormalConjectures/Kourovka/21_34.lean`
in `google-deepmind/formal-conjectures` PR #11526 (commit `ab1a884e`, Apache-2.0
license, Copyright 2026 The Formal Conjectures Authors).
-/

@[expose] public section

namespace K2134

/-- A strict partial order is an irreflexive transitive relation.
Copied verbatim from `google-deepmind/formal-conjectures` PR #11526
(`Kourovka/21_34.lean`). -/
def IsStrictPartialOrder {G : Type*} (lt : G → G → Prop) : Prop :=
  (∀ g, ¬ lt g g) ∧ ∀ a b c, lt a b → lt b c → lt a c

/-- A locally invariant order is a strict partial order such that, for every `g` and
every `h ≠ 1`, either `g < g * h` or `g < g * h⁻¹`.
Copied verbatim from `google-deepmind/formal-conjectures` PR #11526
(`Kourovka/21_34.lean`). -/
def IsLocallyInvariantOrder {G : Type*} [Group G] (lt : G → G → Prop) : Prop :=
  IsStrictPartialOrder lt ∧ ∀ g h : G, h ≠ 1 → lt g (g * h) ∨ lt g (g * h⁻¹)

/-- A group is locally invariant orderable if it admits a locally invariant order.
Copied verbatim from `google-deepmind/formal-conjectures` PR #11526
(`Kourovka/21_34.lean`). -/
def IsLocallyInvariantOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop, IsLocallyInvariantOrder lt

end K2134

namespace K2134.Proved

open K2134

/-- A nonempty finite set has a maximal element for any strict partial order. -/
private theorem exists_maximal_of_isStrictPartialOrder {α : Type*} {lt : α → α → Prop}
    (hspo : IsStrictPartialOrder lt) {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, ¬ lt m x := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]
        exact hspo.1 a⟩
    · obtain ⟨m, hm, hmax⟩ := ih ht
      by_cases hma : lt m a
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hax ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hspo.1 _ hax
        · exact hmax x hxt (hspo.2 m a x hma hax)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hmx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hma hmx
        · exact hmax x hxt hmx

/-- A locally invariant orderable group is diffuse. -/
theorem diffuse_of_isLocallyInvariantOrderable {G : Type*} [Group G]
    (h : IsLocallyInvariantOrderable G) : Collision.Diffuse G := by
  obtain ⟨lt, hspo, hlio⟩ := h
  have hspoInv : IsStrictPartialOrder (fun x y : G ↦ lt x⁻¹ y⁻¹) :=
    ⟨fun g ↦ hspo.1 g⁻¹, fun a b c ↦ hspo.2 a⁻¹ b⁻¹ c⁻¹⟩
  refine ⟨fun {A} hA ↦ ?_⟩
  obtain ⟨a, ha, hmax⟩ := exists_maximal_of_isStrictPartialOrder hspoInv hA
  refine ⟨a, ha, fun g hg ↦ ?_⟩
  rcases hlio a⁻¹ g hg with h₁ | h₂
  · exact Or.inr fun hmem ↦ hmax (g⁻¹ * a) hmem (by simpa [mul_inv_rev] using h₁)
  · exact Or.inl fun hmem ↦ hmax (g * a) hmem (by simpa [mul_inv_rev] using h₂)

/-- `Depth1.q7Group` has unique products and is not locally invariant orderable. -/
theorem q7Group_uniqueProds_not_isLocallyInvariantOrderable :
    UniqueProds Depth1.q7Group ∧ ¬ IsLocallyInvariantOrderable Depth1.q7Group :=
  let h := Depth1.Proved.q7Group_uniqueProds_not_diffuse
  ⟨h.2.1, fun hlio ↦ h.2.2.1 (diffuse_of_isLocallyInvariantOrderable hlio)⟩

/-- There exists a group with unique products that is not locally invariant orderable
(Kourovka Notebook Problem 21.34, A. Clay). -/
theorem kourovka_21_34 :
    ∃ (G : Type) (_ : Group G),
      UniqueProds G ∧ ¬ IsLocallyInvariantOrderable G :=
  ⟨Depth1.q7Group, inferInstance, q7Group_uniqueProds_not_isLocallyInvariantOrderable⟩

end K2134.Proved
end
