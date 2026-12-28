/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.Bipartite
import Mathlib.Tactic

/-!
# Classification of Pairwise Vertex-Link Intersection

This module proves `SignLaw.Proof.cycleLinks_pairwise_intersect_iff`: for nonempty cyclically
reduced words `r₁, r₂ : Word n` each using at least two distinct generators, every vertex link
of `r₁` intersects every vertex link of `r₂` if and only if `HasTwoMonoidLinkPattern r₁ r₂`
holds. Under `NoProperPower [r₁, r₂]` and lengths at least `3`, some generator has no pure link
in either relator.
-/

@[expose] public section

namespace SignLaw.Proof

open Classify Ivanov Finset

/-! ### Basic lemmas on `invLetter`, `cycleLinkAt`, and `IsCyclicallyReduced` -/

lemma invLetter_involutive {n : ℕ} (l : Fin n × Bool) : invLetter (invLetter l) = l := by
  rcases l with ⟨g, b⟩
  simp [invLetter]

lemma invLetter_ne_self {n : ℕ} (l : Fin n × Bool) : invLetter l ≠ l := by
  rcases l with ⟨g, b⟩
  cases b <;> simp [invLetter]

lemma invLetter_inj {n : ℕ} {x y : Fin n × Bool} (h : invLetter x = invLetter y) : x = y := by
  have := congrArg invLetter h
  simpa [invLetter_involutive] using this

lemma invLetter_eq_iff {n : ℕ} {x y : Fin n × Bool} :
    invLetter x = y ↔ x = invLetter y := by
  constructor <;> (intro h; subst h; simp [invLetter_involutive])

lemma isInvLetter_eq_false_iff_invLetter_ne {n : ℕ} {x y : Fin n × Bool} :
    isInvLetter x y = false ↔ invLetter x ≠ y := by
  rcases x with ⟨g₁, b₁⟩
  rcases y with ⟨g₂, b₂⟩
  unfold isInvLetter invLetter
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
  constructor
  · intro h hg hb
    rcases h with h1 | h2
    · exact h1 hg
    · exact h2 (by cases b₁ <;> cases b₂ <;> simp_all)
  · intro h
    by_cases hg : g₁ = g₂
    · right
      have hb := h hg
      cases b₁ <;> cases b₂ <;> simp_all
    · exact Or.inl hg

lemma cycleLinkAt_card_two {n : ℕ} {w : Word n} (hcr : IsCyclicallyReduced w)
    (i : ℕ) (hi : i < w.length) :
    (cycleLinkAt w i hi).card = 2 := by
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
  let p := (i + w.length - 1) % w.length
  have hp : p < w.length := Nat.mod_lt _ hpos
  have hp1 : (p + 1) % w.length = i := by
    have h1 : (p + 1) % w.length = (i + w.length - 1 + 1) % w.length := by
      dsimp [p]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show i + w.length - 1 + 1 = i + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hne : invLetter (w[p]'hp) ≠ w[i]'hi := by
    have hc := hcr p hp
    rw [isInvLetter_eq_false_iff_invLetter_ne] at hc
    simpa [hp1] using hc
  exact Finset.card_pair hne

lemma mem_cycleLinks_of_mem {n : ℕ} {w : Word n} {l : Fin n × Bool} (hl : l ∈ w) :
    (∃ σ ∈ cycleLinks w, l ∈ σ) ∧ (∃ σ ∈ cycleLinks w, invLetter l ∈ σ) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
  constructor
  · refine ⟨cycleLinkAt w i hi, ⟨i, hi, rfl⟩, ?_⟩
    simp [cycleLinkAt]
  · let j := (i + 1) % w.length
    have hj : j < w.length := Nat.mod_lt _ hpos
    have hjprev : (j + w.length - 1) % w.length = i := by
      by_cases hlt : i + 1 < w.length
      · have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hlt
        rw [hj_eq, show i + 1 + w.length - 1 = i + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have heq : i + 1 = w.length := by omega
        have hj_eq : j = 0 := by dsimp [j]; rw [heq, Nat.mod_self]
        rw [hj_eq, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    refine ⟨cycleLinkAt w j hj, ⟨j, hj, rfl⟩, ?_⟩
    simp only [cycleLinkAt, mem_insert, mem_singleton]
    left
    congr 2
    exact hjprev.symm

lemma mem_of_mem_cycleLink {n : ℕ} {w : Word n} {σ : Finset (Fin n × Bool)}
    (hσ : σ ∈ cycleLinks w) {l : Fin n × Bool} (hl : l ∈ σ) :
    l ∈ w ∨ invLetter l ∈ w := by
  rcases hσ with ⟨i, hi, rfl⟩
  simp only [cycleLinkAt, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl
  · right
    rw [invLetter_involutive]
    exact List.getElem_mem _
  · left
    exact List.getElem_mem hi

/-! ### Non-star and 4-element cover lemmas -/

lemma cycleLinks_not_star {n : ℕ} {w : Word n} (h2 : UsesTwoGens w) (v : Fin n × Bool) :
    ∃ σ ∈ cycleLinks w, v ∉ σ := by
  by_contra hall
  push Not at hall
  rcases h2 with ⟨l₁, hl₁, l₂, hl₂, hne⟩
  have hex : ∃ l ∈ w, l.1 ≠ v.1 := by
    by_cases h : l₁.1 = v.1
    · exact ⟨l₂, hl₂, fun h2' ↦ hne (h.trans h2'.symm)⟩
    · exact ⟨l₁, hl₁, h⟩
  obtain ⟨l, hl, hlg⟩ := hex
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hl
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi₀
  have hstep_back : ∀ (k : ℕ) (hk : k < w.length),
      w[k]'hk = invLetter v →
      w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ hpos) = invLetter v := by
    intro k hk hwk
    have hv := hall (cycleLinkAt w k hk) ⟨k, hk, rfl⟩
    simp only [cycleLinkAt, mem_insert, mem_singleton] at hv
    rcases hv with h1 | h2
    · exact invLetter_eq_iff.mp h1.symm
    · rw [hwk] at h2
      exact False.elim (invLetter_ne_self v h2.symm)
  have hprev₀ : w[(i₀ + w.length - 1) % w.length]'(Nat.mod_lt _ hpos) = invLetter v := by
    have hv := hall (cycleLinkAt w i₀ hi₀) ⟨i₀, hi₀, rfl⟩
    simp only [cycleLinkAt, mem_insert, mem_singleton] at hv
    rcases hv with h1 | h2
    · exact invLetter_eq_iff.mp h1.symm
    · rw [h2] at hlg; exact False.elim (hlg rfl)
  have hback : ∀ t : ℕ,
      w[(i₀ + (t + 1) * (w.length - 1)) % w.length]'(Nat.mod_lt _ hpos) = invLetter v := by
    intro t
    induction t with
    | zero =>
      have h1 : i₀ + (0 + 1) * (w.length - 1) = i₀ + w.length - 1 := by omega
      rw [h1]
      exact hprev₀
    | succ t ih =>
      set idx := (i₀ + (t + 1) * (w.length - 1)) % w.length
      have hidx : idx < w.length := Nat.mod_lt _ hpos
      have hnext := hstep_back idx hidx ih
      have hmod : (idx + w.length - 1) % w.length =
          (i₀ + (t + 2) * (w.length - 1)) % w.length := by
        have h1 : (idx + (w.length - 1)) % w.length =
            (i₀ + (t + 1) * (w.length - 1) + (w.length - 1)) % w.length := by
          dsimp [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : idx + w.length - 1 = idx + (w.length - 1) := by omega
        have h3 : i₀ + (t + 1) * (w.length - 1) + (w.length - 1) =
            i₀ + (t + 2) * (w.length - 1) := by ring
        rw [h2, h1, h3]
      simpa [hmod] using hnext
  have hat := hback (w.length - 1)
  have hidx_eq : (i₀ + (w.length - 1 + 1) * (w.length - 1)) % w.length = i₀ := by
    rw [show w.length - 1 + 1 = w.length by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi₀]
  have hwi₀ : w[i₀]'hi₀ = invLetter v := by simpa [hidx_eq] using hat
  rw [hwi₀] at hlg
  exact hlg rfl

lemma cycleLinks_not_subset_card_le_three {n : ℕ} {w : Word n} (h2 : UsesTwoGens w)
    (T : Finset (Fin n × Bool)) (hT : T.card ≤ 3) :
    ∃ σ ∈ cycleLinks w, ¬ (σ ⊆ T) := by
  rcases h2 with ⟨l₁, hl₁, l₂, hl₂, hne⟩
  let S : Finset (Fin n × Bool) := {l₁, invLetter l₁, l₂, invLetter l₂}
  have hcard : S.card = 4 := by
    have h1 : l₁ ≠ invLetter l₁ := (invLetter_ne_self l₁).symm
    have h2' : l₁ ≠ l₂ := fun h ↦ hne (congrArg Prod.fst h)
    have h3 : l₁ ≠ invLetter l₂ := fun h ↦
      hne (by simpa [invLetter] using congrArg Prod.fst h)
    have h4 : invLetter l₁ ≠ l₂ := fun h ↦
      hne (by simpa [invLetter] using congrArg Prod.fst h)
    have h5 : invLetter l₁ ≠ invLetter l₂ := fun h ↦ hne (by
      simpa [invLetter] using congrArg Prod.fst h)
    have h6 : l₂ ≠ invLetter l₂ := (invLetter_ne_self l₂).symm
    simp [S, h1, h2', h3, h4, h5, h6]
  have hnot_sub : ¬ (S ⊆ T) := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot_sub
  have hex : ∃ σ ∈ cycleLinks w, x ∈ σ := by
    simp only [S, mem_insert, mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    · exact (mem_cycleLinks_of_mem hl₁).1
    · exact (mem_cycleLinks_of_mem hl₁).2
    · exact (mem_cycleLinks_of_mem hl₂).1
    · exact (mem_cycleLinks_of_mem hl₂).2
  obtain ⟨σ, hσ, hxσ⟩ := hex
  exact ⟨σ, hσ, fun hsub ↦ hxT (hsub hxσ)⟩

/-! ### Pure cross-intersecting 2-uniform hypergraph lemma -/

private lemma cross_intersecting_subset_four {α : Type*} [DecidableEq α]
    (E₁ E₂ : Set (Finset α))
    (hne₁ : E₁.Nonempty) (hne₂ : E₂.Nonempty)
    (hcard₁ : ∀ e ∈ E₁, e.card = 2) (hcard₂ : ∀ f ∈ E₂, f.card = 2)
    (hinter : ∀ e ∈ E₁, ∀ f ∈ E₂, (e ∩ f).Nonempty)
    (hstar₁ : ∀ v : α, ∃ e ∈ E₁, v ∉ e)
    (hstar₂ : ∀ v : α, ∃ f ∈ E₂, v ∉ f)
    (h3₁ : ∀ T : Finset α, T.card ≤ 3 → ∃ e ∈ E₁, ¬ (e ⊆ T))
    (h3₂ : ∀ T : Finset α, T.card ≤ 3 → ∃ f ∈ E₂, ¬ (f ⊆ T)) :
    ∃ S : Finset α, S.card = 4 ∧ (∀ e ∈ E₁, e ⊆ S) ∧ (∀ f ∈ E₂, f ⊆ S) := by
  have exists_disjoint : ∀ (A B : Set (Finset α)),
      B.Nonempty →
      (∀ e ∈ A, e.card = 2) → (∀ f ∈ B, f.card = 2) →
      (∀ e ∈ A, ∀ f ∈ B, (e ∩ f).Nonempty) →
      (∀ v : α, ∃ e ∈ A, v ∉ e) →
      (∀ T : Finset α, T.card ≤ 3 → ∃ e ∈ A, ¬ (e ⊆ T)) →
      ∃ d₁ ∈ A, ∃ d₂ ∈ A, Disjoint d₁ d₂ := by
    intro A B hB hA2 hB2 hAB hAstar hA3
    obtain ⟨f, hf⟩ := hB
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hB2 f hf)
    obtain ⟨e₁, he₁, hx1⟩ := hAstar x
    obtain ⟨u₁, hu₁⟩ := hAB e₁ he₁ {x, y} hf
    rw [mem_inter, mem_insert, mem_singleton] at hu₁
    have hy1 : y ∈ e₁ := by
      rcases hu₁.2 with rfl | rfl
      · exact False.elim (hx1 hu₁.1)
      · exact hu₁.1
    obtain ⟨a₁, b₁, hab₁, he₁_eq⟩ := Finset.card_eq_two.mp (hA2 e₁ he₁)
    have he₁_pair : ∃ z, z ≠ x ∧ z ≠ y ∧ e₁ = {y, z} := by
      rw [he₁_eq, mem_insert, mem_singleton] at hy1
      rcases hy1 with rfl | rfl
      · exact ⟨b₁, fun h ↦ hx1 (by rw [he₁_eq, h]; simp), hab₁.symm, he₁_eq⟩
      · exact ⟨a₁, fun h ↦ hx1 (by rw [he₁_eq, h]; simp), hab₁, by
          rw [he₁_eq, Finset.pair_comm]⟩
    obtain ⟨z, hzx, hzy, he₁_eq'⟩ := he₁_pair
    obtain ⟨e₂, he₂, hy2⟩ := hAstar y
    obtain ⟨u₂, hu₂⟩ := hAB e₂ he₂ {x, y} hf
    rw [mem_inter, mem_insert, mem_singleton] at hu₂
    have hx2 : x ∈ e₂ := by
      rcases hu₂.2 with rfl | rfl
      · exact hu₂.1
      · exact False.elim (hy2 hu₂.1)
    obtain ⟨a₂, b₂, hab₂, he₂_eq⟩ := Finset.card_eq_two.mp (hA2 e₂ he₂)
    have he₂_pair : ∃ w, w ≠ x ∧ w ≠ y ∧ e₂ = {x, w} := by
      rw [he₂_eq, mem_insert, mem_singleton] at hx2
      rcases hx2 with rfl | rfl
      · exact ⟨b₂, hab₂.symm, fun h ↦ hy2 (by rw [he₂_eq, h]; simp), he₂_eq⟩
      · exact ⟨a₂, hab₂, fun h ↦ hy2 (by rw [he₂_eq, h]; simp), by
          rw [he₂_eq, Finset.pair_comm]⟩
    obtain ⟨w, hwx, hwy, he₂_eq'⟩ := he₂_pair
    by_cases hzw : z = w
    · subst hzw
      have hcardT : ({x, y, z} : Finset α).card ≤ 3 := by
        calc ({x, y, z} : Finset α).card
            ≤ ({y, z} : Finset α).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
      obtain ⟨e₃, he₃, hnsub⟩ := hA3 {x, y, z} hcardT
      obtain ⟨t, ht3, htT⟩ := Finset.not_subset.mp hnsub
      have htx : t ≠ x := fun h ↦ htT (by simp [h])
      have hty : t ≠ y := fun h ↦ htT (by simp [h])
      have htz : t ≠ z := fun h ↦ htT (by simp [h])
      obtain ⟨u₃, hu₃⟩ := hAB e₃ he₃ {x, y} hf
      rw [mem_inter, mem_insert, mem_singleton] at hu₃
      obtain ⟨a₃, b₃, hab₃, he₃_eq⟩ := Finset.card_eq_two.mp (hA2 e₃ he₃)
      rcases hu₃.2 with hx3_eq | hy3_eq
      · have he₃_pair : e₃ = {x, t} := by
          have hx3 : x ∈ e₃ := hx3_eq ▸ hu₃.1
          rw [he₃_eq, mem_insert, mem_singleton] at hx3 ht3
          rcases hx3 with rfl | rfl <;> rcases ht3 with rfl | rfl
          · exact False.elim (htx rfl)
          · exact he₃_eq
          · rw [he₃_eq, Finset.pair_comm]
          · exact False.elim (htx rfl)
        refine ⟨e₁, he₁, e₃, he₃, ?_⟩
        rw [he₁_eq', he₃_pair, Finset.disjoint_left]
        intro v hv1 hv3
        simp only [mem_insert, mem_singleton] at hv1 hv3
        rcases hv1 with rfl | rfl <;> rcases hv3 with h1 | h2 <;> simp_all
      · have he₃_pair : e₃ = {y, t} := by
          have hy3 : y ∈ e₃ := hy3_eq ▸ hu₃.1
          rw [he₃_eq, mem_insert, mem_singleton] at hy3 ht3
          rcases hy3 with rfl | rfl <;> rcases ht3 with rfl | rfl
          · exact False.elim (hty rfl)
          · exact he₃_eq
          · rw [he₃_eq, Finset.pair_comm]
          · exact False.elim (hty rfl)
        refine ⟨e₂, he₂, e₃, he₃, ?_⟩
        rw [he₂_eq', he₃_pair, Finset.disjoint_left]
        intro v hv2 hv3
        simp only [mem_insert, mem_singleton] at hv2 hv3
        rcases hv2 with rfl | rfl <;> rcases hv3 with h1 | h2 <;> simp_all
    · refine ⟨e₁, he₁, e₂, he₂, ?_⟩
      rw [he₁_eq', he₂_eq', Finset.disjoint_left]
      intro v hv1 hv2
      simp only [mem_insert, mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h1 | h2 <;> simp_all
  obtain ⟨d₁, hd₁, d₂, hd₂, hdisj₁⟩ :=
    exists_disjoint E₁ E₂ hne₂ hcard₁ hcard₂ hinter hstar₁ h3₁
  obtain ⟨c₁, hc₁, c₂, hc₂, hdisj₂⟩ :=
    exists_disjoint E₂ E₁ hne₁ hcard₂ hcard₁
      (fun f hf e he ↦ by rw [Finset.inter_comm]; exact hinter e he f hf) hstar₂ h3₂
  let S := d₁ ∪ d₂
  have hScard : S.card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj₁, hcard₁ d₁ hd₁, hcard₁ d₂ hd₂]
  have hsub₂ : ∀ f ∈ E₂, f ⊆ S := by
    intro f hf
    obtain ⟨p, hp⟩ := hinter d₁ hd₁ f hf
    obtain ⟨q, hq⟩ := hinter d₂ hd₂ f hf
    rw [mem_inter] at hp hq
    have hpq : p ≠ q := fun h ↦ (Finset.disjoint_left.mp hdisj₁ hp.1) (h ▸ hq.1)
    have hpair : {p, q} ⊆ f := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hp.2
      · exact hq.2
    have hfeq : f = {p, q} :=
      (Finset.eq_of_subset_of_card_le hpair (by rw [hcard₂ f hf, Finset.card_pair hpq])).symm
    rw [hfeq]
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_union_left d₂ hp.1
    · exact mem_union_right d₁ hq.1
  let S' := c₁ ∪ c₂
  have hS'card : S'.card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj₂, hcard₂ c₁ hc₁, hcard₂ c₂ hc₂]
  have hsub₁ : ∀ e ∈ E₁, e ⊆ S' := by
    intro e he
    obtain ⟨p, hp⟩ := hinter e he c₁ hc₁
    obtain ⟨q, hq⟩ := hinter e he c₂ hc₂
    rw [mem_inter] at hp hq
    have hpq : p ≠ q := fun h ↦ (Finset.disjoint_left.mp hdisj₂ hp.2) (h ▸ hq.2)
    have hpair : {p, q} ⊆ e := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hp.1
      · exact hq.1
    have heeq : e = {p, q} :=
      (Finset.eq_of_subset_of_card_le hpair (by rw [hcard₁ e he, Finset.card_pair hpq])).symm
    rw [heeq]
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_union_left c₂ hp.2
    · exact mem_union_right c₁ hq.2
  have hSS' : S = S' := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (hsub₁ d₁ hd₁) (hsub₁ d₂ hd₂)
    · rw [hScard, hS'card]
  exact ⟨S, hScard, fun e he ↦ hSS' ▸ hsub₁ e he, hsub₂⟩

/-! ### Two-coloring parity lemma for words on `{u, s}` -/

private lemma exists_cycle_transition {L : ℕ} (hL : 0 < L) (P : ℕ → Prop)
    (ht : ∃ i < L, P i) (hf : ∃ j < L, ¬ P j) :
    ∃ i < L, P ((i + L - 1) % L) ∧ ¬ P i := by
  by_contra hno
  push Not at hno
  obtain ⟨i₁, hi₁, hPi₁⟩ := ht
  obtain ⟨i₂, hi₂, hPi₂⟩ := hf
  have hall : ∀ k : ℕ, P ((i₁ + k) % L) := by
    intro k
    induction k with
    | zero => rwa [add_zero, Nat.mod_eq_of_lt hi₁]
    | succ k ih =>
      set idx := (i₁ + (k + 1)) % L
      have hidx : idx < L := Nat.mod_lt _ hL
      have hprev : (idx + L - 1) % L = (i₁ + k) % L := by
        have h1 : (idx + (L - 1)) % L = (i₁ + (k + 1) + (L - 1)) % L := by
          dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : idx + L - 1 = idx + (L - 1) := by omega
        have h3 : i₁ + (k + 1) + (L - 1) = (i₁ + k) + L := by omega
        rw [h2, h1, h3, Nat.add_mod_right]
      have hp : P ((idx + L - 1) % L) := hprev ▸ ih
      by_contra hnot
      exact hnot (hno idx hidx hp)
  have hreach := hall ((i₂ + L - i₁) % L)
  have hmod : (i₁ + (i₂ + L - i₁) % L) % L = i₂ := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i₁ + (i₂ + L - i₁) = i₂ + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi₂]
  rw [hmod] at hreach
  exact hPi₂ hreach

private lemma not_isPairMonotone_implies_both_links {n : ℕ} {w : Word n}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) {u s : Fin n} (hus : u ≠ s)
    (eu es : Bool) (hgen : ∀ l ∈ w, l.1 = u ∨ l.1 = s)
    (hnot : ¬ IsPairMonotone u s eu es w) :
    ({(u, eu), (s, es)} : Finset (Fin n × Bool)) ∈ cycleLinks w ∧
    ({(u, !eu), (s, !es)} : Finset (Fin n × Bool)) ∈ cycleLinks w := by
  have hpos : 0 < w.length := List.length_pos_iff.mpr hne
  let cls : (Fin n × Bool) → Prop := fun l ↦ l = (u, eu) ∨ l = (s, es)
  have hnot_cls : ∀ l ∈ w, ¬ cls l ↔ (l = (u, !eu) ∨ l = (s, !es)) := by
    intro l hl
    rcases l with ⟨g, b⟩
    rcases hgen (g, b) hl with rfl | rfl
    · cases eu <;> cases b <;> simp [cls, hus]
    · cases es <;> cases b <;> simp [cls, hus.symm]
  have hboth : (∃ (i : ℕ) (hi : i < w.length), cls (w[i]'hi)) ∧
      (∃ (j : ℕ) (hj : j < w.length), ¬ cls (w[j]'hj)) := by
    unfold IsPairMonotone at hnot
    push Not at hnot
    rcases hnot with ⟨⟨l₁, hl₁, h1u, h1s⟩, ⟨l₂, hl₂, h2u, h2s⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl₁
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl₂
    refine ⟨⟨i, hi, ?_⟩, ⟨j, hj, ?_⟩⟩
    · by_contra hnc
      rcases (hnot_cls _ hl₂).mp hnc with h | h
      · exact h2u h
      · exact h2s h
    · rintro (h | h)
      · exact h1u h
      · exact h1s h
  let P : ℕ → Prop := fun k ↦ cls (w[k % w.length]'(Nat.mod_lt _ hpos))
  have ht : ∃ i < w.length, P i := by
    obtain ⟨i, hi, hci⟩ := hboth.1
    exact ⟨i, hi, by simpa [P, Nat.mod_eq_of_lt hi] using hci⟩
  have hf : ∃ j < w.length, ¬ P j := by
    obtain ⟨j, hj, hcj⟩ := hboth.2
    exact ⟨j, hj, by simpa [P, Nat.mod_eq_of_lt hj] using hcj⟩
  have htr1 := exists_cycle_transition hpos P ht hf
  have htr2 := exists_cycle_transition hpos (fun k ↦ ¬ P k)
    hf (by obtain ⟨i, hi, h⟩ := ht; exact ⟨i, hi, not_not.mpr h⟩)
  constructor
  · obtain ⟨i, hi, hprev, hcur⟩ := htr2
    have hcur' : cls (w[i]'hi) := by
      have := not_not.mp hcur
      simpa [P, Nat.mod_eq_of_lt hi] using this
    set p := (i + w.length - 1) % w.length
    have hp : p < w.length := Nat.mod_lt _ hpos
    have hprev' : ¬ cls (w[p]'hp) := by
      simpa [P, p, Nat.mod_eq_of_lt hp] using hprev
    have hprev_mem := (hnot_cls _ (List.getElem_mem hp)).mp hprev'
    have hne_inv : invLetter (w[p]'hp) ≠ w[i]'hi := by
      have hp1 : (p + 1) % w.length = i := by
        have h1 : (p + 1) % w.length = (i + w.length - 1 + 1) % w.length := by
          dsimp [p]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i + w.length - 1 + 1 = i + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hc := hcr p hp
      rw [isInvLetter_eq_false_iff_invLetter_ne] at hc
      simpa [hp1] using hc
    refine ⟨i, hi, ?_⟩
    unfold cycleLinkAt
    change ({(u, eu), (s, es)} : Finset (Fin n × Bool)) = {invLetter (w[p]'hp), w[i]'hi}
    rcases hprev_mem with hpu | hps <;> rcases hcur' with hcu | hcs
    · rw [hpu, hcu] at hne_inv; simp [invLetter] at hne_inv
    · rw [hpu, hcs]; simp [invLetter]
    · rw [hps, hcu]; simp [invLetter, Finset.pair_comm]
    · rw [hps, hcs] at hne_inv; simp [invLetter] at hne_inv
  · obtain ⟨i, hi, hprev, hcur⟩ := htr1
    have hcur' : ¬ cls (w[i]'hi) := by
      simpa [P, Nat.mod_eq_of_lt hi] using hcur
    set p := (i + w.length - 1) % w.length
    have hp : p < w.length := Nat.mod_lt _ hpos
    have hprev' : cls (w[p]'hp) := by
      simpa [P, p, Nat.mod_eq_of_lt hp] using hprev
    have hcur_mem := (hnot_cls _ (List.getElem_mem hi)).mp hcur'
    have hne_inv : invLetter (w[p]'hp) ≠ w[i]'hi := by
      have hp1 : (p + 1) % w.length = i := by
        have h1 : (p + 1) % w.length = (i + w.length - 1 + 1) % w.length := by
          dsimp [p]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i + w.length - 1 + 1 = i + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hc := hcr p hp
      rw [isInvLetter_eq_false_iff_invLetter_ne] at hc
      simpa [hp1] using hc
    refine ⟨i, hi, ?_⟩
    unfold cycleLinkAt
    change ({(u, !eu), (s, !es)} : Finset (Fin n × Bool)) = {invLetter (w[p]'hp), w[i]'hi}
    rcases hprev' with hpu | hps <;> rcases hcur_mem with hcu | hcs
    · rw [hpu, hcu] at hne_inv; simp [invLetter] at hne_inv
    · rw [hpu, hcs]; simp [invLetter]
    · rw [hps, hcu]; simp [invLetter, Finset.pair_comm]
    · rw [hps, hcs] at hne_inv; simp [invLetter] at hne_inv

/-! ### Helper for alternating words and `NoProperPower` -/

lemma freeGroup_mk_repeatWord {n : ℕ} (w : Word n) (k : ℕ) :
    FreeGroup.mk (repeatWord w k) = (FreeGroup.mk w) ^ k := by
  induction k with
  | zero => simp [repeatWord, freeGroup_mk_nil]
  | succ k ih =>
    simp only [repeatWord, freeGroup_mk_append, ih, pow_succ']

lemma repeatWord_length {n : ℕ} (w : Word n) (k : ℕ) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih =>
    simp only [repeatWord, List.length_append, ih]
    ring

private lemma repeatWord_pair_getElem {n : ℕ} (a b : Fin n × Bool) (k i : ℕ)
    (hi : i < (repeatWord [a, b] k).length) :
    (repeatWord [a, b] k)[i]'hi = if i % 2 = 0 then a else b := by
  induction k generalizing i with
  | zero => simp [repeatWord] at hi
  | succ k ih =>
    simp only [repeatWord] at hi ⊢
    by_cases hlt : i < 2
    · rw [List.getElem_append_left (by simpa using hlt)]
      interval_cases i <;> rfl
    · rw [List.getElem_append_right (by simpa using (by omega : 2 ≤ i))]
      have hi' : i - 2 < (repeatWord [a, b] k).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        omega
      have h1 := ih (i - 2) hi'
      have hmod : (i - 2) % 2 = i % 2 := by omega
      simpa [hmod] using h1

private lemma hasPureLink_of_adj_eq {n : ℕ} {w : Word n} {i : ℕ} (hi : i < w.length)
    (heq : w[(i + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w[i]'hi) :
    HasPureLink w (w[i]'hi).1 := by
  refine ⟨i, hi, ?_⟩
  unfold cycleLinkAt
  rw [heq]
  rcases h : w[i]'hi with ⟨g, b⟩
  cases b <;> simp [invLetter, Finset.pair_comm]

private lemma proper_power_of_no_pure_links {n : ℕ} {w : Word n}
    (hlen : 3 ≤ w.length) {u s : Fin n} {eu es : Bool}
    (hmono : IsPairMonotone u s eu es w)
    (hnu : ¬ HasPureLink w u) (hns : ¬ HasPureLink w s) :
    ∃ (v : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ FreeGroup.mk w = v ^ k := by
  have hpos : 0 < w.length := by omega
  have hpair : ∃ (x y : Fin n × Bool), x.1 = u ∧ y.1 = s ∧ ∀ l ∈ w, l = x ∨ l = y := by
    rcases hmono with h | h
    · exact ⟨(u, eu), (s, es), rfl, rfl, h⟩
    · exact ⟨(u, !eu), (s, !es), rfl, rfl, h⟩
  obtain ⟨x, y, hxu, hys, hxy_mem⟩ := hpair
  have hne_adj : ∀ (i : ℕ) (hi : i < w.length),
      w[(i + w.length - 1) % w.length]'(Nat.mod_lt _ hpos) ≠ w[i]'hi := by
    intro i hi heq
    have hp := hasPureLink_of_adj_eq hi heq
    rcases hxy_mem _ (List.getElem_mem hi) with h | h
    · rw [h, hxu] at hp; exact hnu hp
    · rw [h, hys] at hp; exact hns hp
  let a := w[0]'(by omega)
  let b := w[1]'(by omega)
  have hab : a ≠ b := by
    have h := hne_adj 1 (by omega)
    have h0 : (1 + w.length - 1) % w.length = 0 := by
      rw [show 1 + w.length - 1 = w.length by omega, Nat.mod_self]
    simpa [a, b, h0] using h
  have hmem_ab : ∀ l ∈ w, l = a ∨ l = b := by
    have ha := hxy_mem a (List.getElem_mem _)
    have hb := hxy_mem b (List.getElem_mem _)
    intro l hl
    have h' := hxy_mem l hl
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases h' with h' | h' <;>
      simp_all
  have halt : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = if i % 2 = 0 then a else b := by
    intro i
    induction i with
    | zero => intro _; simp [a]
    | succ i ih =>
      intro hi
      have hi0 : i < w.length := by omega
      have hprev : (i + 1 + w.length - 1) % w.length = i := by
        rw [show i + 1 + w.length - 1 = i + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
      have hne := hne_adj (i + 1) hi
      simp only [hprev] at hne
      rw [ih hi0] at hne
      rcases hmem_ab (w[i + 1]'hi) (List.getElem_mem hi) with heq | heq
      · by_cases heven : i % 2 = 0
        · simp [heven, heq] at hne
        · have hmod : (i + 1) % 2 = 0 := by omega
          simp [hmod, heq]
      · by_cases heven : i % 2 = 0
        · have hmod : (i + 1) % 2 ≠ 0 := by omega
          simp [hmod, heq]
        · simp [heven, heq] at hne
  have heven_len : w.length % 2 = 0 := by
    have h0 := hne_adj 0 hpos
    have hlast : (0 + w.length - 1) % w.length = w.length - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    simp only [hlast] at h0
    rw [halt (w.length - 1) (by omega)] at h0
    by_contra hodd
    have : (w.length - 1) % 2 = 0 := by omega
    simp [this, a] at h0
  let k := w.length / 2
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hw_eq : w = repeatWord [a, b] k := by
    apply List.ext_getElem
    · rw [repeatWord_length]; simp [k]; omega
    · intro i hi1 hi2
      rw [halt i hi1, repeatWord_pair_getElem a b k i hi2]
  exact ⟨FreeGroup.mk [a, b], k, hk2, by rw [hw_eq, freeGroup_mk_repeatWord]⟩

/-! ### Helper for the `←` direction -/

private lemma hasPureLink_of_eq_pair {n : ℕ} {w : Word n} {u s : Fin n}
    {eu es : Bool} {i : ℕ} (hi : i < w.length)
    (hm : ∀ l ∈ w, l = (u, eu) ∨ l = (s, es)) :
    let σ := cycleLinkAt w i hi
    σ = {(u, true), (u, false)} ∧ HasPureLink w u ∨
    σ = {(s, true), (s, false)} ∧ HasPureLink w s ∨
    σ = {(u, !eu), (s, es)} ∨
    σ = {(u, eu), (s, !es)} := by
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
  set p := (i + w.length - 1) % w.length
  have hp : p < w.length := Nat.mod_lt _ hpos
  have hxp := hm _ (List.getElem_mem hp)
  have hyi := hm _ (List.getElem_mem hi)
  dsimp only
  rcases hxp with hx | hx <;> rcases hyi with hy | hy
  · left
    have hσ : cycleLinkAt w i hi = {(u, true), (u, false)} := by
      unfold cycleLinkAt
      change {invLetter (w[p]'hp), w[i]'hi} = _
      rw [hx, hy]
      cases eu <;> simp [invLetter, Finset.pair_comm]
    exact ⟨hσ, ⟨i, hi, hσ.symm⟩⟩
  · right; right; left
    unfold cycleLinkAt
    change {invLetter (w[p]'hp), w[i]'hi} = _
    rw [hx, hy]; simp [invLetter]
  · right; right; right
    unfold cycleLinkAt
    change {invLetter (w[p]'hp), w[i]'hi} = _
    rw [hx, hy]; simp [invLetter, Finset.pair_comm]
  · right; left
    have hσ : cycleLinkAt w i hi = {(s, true), (s, false)} := by
      unfold cycleLinkAt
      change {invLetter (w[p]'hp), w[i]'hi} = _
      rw [hx, hy]
      cases es <;> simp [invLetter, Finset.pair_comm]
    exact ⟨hσ, ⟨i, hi, hσ.symm⟩⟩

lemma linksPairwiseIntersect_of_pattern {n : ℕ} {r₁ r₂ : Word n}
    (hpat : HasTwoMonoidLinkPattern r₁ r₂) :
    LinksPairwiseIntersect r₁ r₂ := by
  rcases hpat with ⟨u, s, eu, es, hus, hm₁, hm₂, hpu, hps⟩
  have hcase : ∀ (a₁ b₁ a₂ b₂ : Bool),
      (∀ l ∈ r₁, l = (u, a₁) ∨ l = (s, b₁)) →
      (∀ l ∈ r₂, l = (u, a₂) ∨ l = (s, b₂)) →
      ((a₂ = !a₁ ∧ b₂ = b₁) ∨ (a₂ = a₁ ∧ b₂ = !b₁)) →
      LinksPairwiseIntersect r₁ r₂ := by
    intro a₁ b₁ a₂ b₂ h1 h2 hrel σ hσ τ hτ
    rcases hσ with ⟨i, hi, rfl⟩
    rcases hτ with ⟨j, hj, rfl⟩
    have hc₁ := hasPureLink_of_eq_pair hi h1
    have hc₂ := hasPureLink_of_eq_pair hj h2
    rcases hc₁ with ⟨hs1, hpu1⟩ | ⟨hs1, hps1⟩ | hs1 | hs1 <;>
      rcases hc₂ with ⟨hs2, hpu2⟩ | ⟨hs2, hps2⟩ | hs2 | hs2
    · rw [hs1, hs2]; exact ⟨(u, true), by simp⟩
    · exact False.elim (hpu ⟨hpu1, hps2⟩)
    · rw [hs1, hs2]; exact ⟨(u, !a₂), by cases a₂ <;> simp⟩
    · rw [hs1, hs2]; exact ⟨(u, a₂), by cases a₂ <;> simp⟩
    · exact False.elim (hps ⟨hps1, hpu2⟩)
    · rw [hs1, hs2]; exact ⟨(s, true), by simp⟩
    · rw [hs1, hs2]; exact ⟨(s, b₂), by cases b₂ <;> simp⟩
    · rw [hs1, hs2]; exact ⟨(s, !b₂), by cases b₂ <;> simp⟩
    · rw [hs1, hs2]; exact ⟨(u, !a₁), by cases a₁ <;> simp⟩
    · rw [hs1, hs2]; exact ⟨(s, b₁), by cases b₁ <;> simp⟩
    · rw [hs1, hs2]
      rcases hrel with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact ⟨(s, b₁), by simp⟩
      · rw [ha, hb]; exact ⟨(u, !a₁), by simp⟩
    · rw [hs1, hs2]
      rcases hrel with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact ⟨(u, !a₁), by simp⟩
      · rw [ha, hb]; exact ⟨(s, b₁), by simp⟩
    · rw [hs1, hs2]; exact ⟨(u, a₁), by cases a₁ <;> simp⟩
    · rw [hs1, hs2]; exact ⟨(s, !b₁), by cases b₁ <;> simp⟩
    · rw [hs1, hs2]
      rcases hrel with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact ⟨(u, a₁), by simp⟩
      · rw [ha, hb]; exact ⟨(s, !b₁), by simp⟩
    · rw [hs1, hs2]
      rcases hrel with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact ⟨(s, !b₁), by simp⟩
      · rw [ha, hb]; exact ⟨(u, a₁), by simp⟩
  rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
  · exact hcase eu es (!eu) es h1 h2 (Or.inl ⟨rfl, rfl⟩)
  · exact hcase eu es (!(!eu)) (!es) h1 h2 (Or.inr ⟨by simp, rfl⟩)
  · exact hcase (!eu) (!es) (!eu) es h1 h2 (Or.inr ⟨rfl, by simp⟩)
  · exact hcase (!eu) (!es) (!(!eu)) (!es) h1 h2 (Or.inl ⟨by simp, rfl⟩)

/-! ### Main theorem `cycleLinks_pairwise_intersect_iff` -/

/-- Exact classification of pairwise vertex-link intersection for nonempty cyclically reduced
words on `Fin n`, plus the `NoProperPower` consequence for lengths at least `3`. -/
theorem cycleLinks_pairwise_intersect_iff {n : ℕ} (r₁ r₂ : Word n)
    (hne₁ : r₁ ≠ []) (hne₂ : r₂ ≠ [])
    (hcr₁ : IsCyclicallyReduced r₁) (hcr₂ : IsCyclicallyReduced r₂)
    (h2₁ : UsesTwoGens r₁) (h2₂ : UsesTwoGens r₂) :
    (LinksPairwiseIntersect r₁ r₂ ↔ HasTwoMonoidLinkPattern r₁ r₂) ∧
    (NoProperPower [r₁, r₂] → 3 ≤ r₁.length → 3 ≤ r₂.length →
      LinksPairwiseIntersect r₁ r₂ →
      ∃ (u s : Fin n) (eu es : Bool),
        u ≠ s ∧
        IsPairMonotone u s eu es r₁ ∧
        IsPairMonotone u s (!eu) es r₂ ∧
        ¬ HasPureLink r₁ s ∧ ¬ HasPureLink r₂ s) := by
  have hiff : LinksPairwiseIntersect r₁ r₂ ↔ HasTwoMonoidLinkPattern r₁ r₂ := by
    constructor
    · intro hinter
      have hE₁_ne : (cycleLinks r₁).Nonempty :=
        ⟨cycleLinkAt r₁ 0 (List.length_pos_iff.mpr hne₁),
          0, List.length_pos_iff.mpr hne₁, rfl⟩
      have hE₂_ne : (cycleLinks r₂).Nonempty :=
        ⟨cycleLinkAt r₂ 0 (List.length_pos_iff.mpr hne₂),
          0, List.length_pos_iff.mpr hne₂, rfl⟩
      obtain ⟨S, hScard, hS₁, hS₂⟩ := cross_intersecting_subset_four
        (cycleLinks r₁) (cycleLinks r₂) hE₁_ne hE₂_ne
        (fun _ ⟨i, hi, heq⟩ ↦ heq ▸ cycleLinkAt_card_two hcr₁ i hi)
        (fun _ ⟨j, hj, heq⟩ ↦ heq ▸ cycleLinkAt_card_two hcr₂ j hj)
        hinter
        (cycleLinks_not_star h2₁) (cycleLinks_not_star h2₂)
        (cycleLinks_not_subset_card_le_three h2₁)
        (cycleLinks_not_subset_card_le_three h2₂)
      have ⟨l₁, hl₁, l₂, hl₂, hus_ne⟩ := h2₁
      let u := l₁.1
      let s := l₂.1
      have hus : u ≠ s := hus_ne
      let U : Finset (Fin n × Bool) := {(u, true), (u, false), (s, true), (s, false)}
      have hU_card : U.card = 4 := by
        simp [U, hus]
      have hU_sub : U ⊆ S := by
        intro x hx
        have hmem : ∃ σ ∈ cycleLinks r₁, x ∈ σ := by
          simp only [U, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rcases hl₁_eq : l₁ with ⟨g, b⟩
            cases b
            · have := (mem_cycleLinks_of_mem hl₁).2
              simpa [hl₁_eq, u, invLetter] using this
            · have := (mem_cycleLinks_of_mem hl₁).1
              simpa [hl₁_eq, u] using this
          · rcases hl₁_eq : l₁ with ⟨g, b⟩
            cases b
            · have := (mem_cycleLinks_of_mem hl₁).1
              simpa [hl₁_eq, u] using this
            · have := (mem_cycleLinks_of_mem hl₁).2
              simpa [hl₁_eq, u, invLetter] using this
          · rcases hl₂_eq : l₂ with ⟨g, b⟩
            cases b
            · have := (mem_cycleLinks_of_mem hl₂).2
              simpa [hl₂_eq, s, invLetter] using this
            · have := (mem_cycleLinks_of_mem hl₂).1
              simpa [hl₂_eq, s] using this
          · rcases hl₂_eq : l₂ with ⟨g, b⟩
            cases b
            · have := (mem_cycleLinks_of_mem hl₂).1
              simpa [hl₂_eq, s] using this
            · have := (mem_cycleLinks_of_mem hl₂).2
              simpa [hl₂_eq, s, invLetter] using this
        obtain ⟨σ, hσ, hxσ⟩ := hmem
        exact hS₁ σ hσ hxσ
      have hUS : U = S := Finset.eq_of_subset_of_card_le hU_sub (by rw [hU_card, hScard])
      have hgen₁ : ∀ l ∈ r₁, l.1 = u ∨ l.1 = s := by
        intro l hl
        obtain ⟨σ, hσ, hlσ⟩ := (mem_cycleLinks_of_mem hl).1
        have hlU : l ∈ U := hUS ▸ hS₁ σ hσ hlσ
        simp only [U, mem_insert, mem_singleton] at hlU
        rcases hlU with rfl | rfl | rfl | rfl <;> simp
      have hgen₂ : ∀ l ∈ r₂, l.1 = u ∨ l.1 = s := by
        intro l hl
        obtain ⟨τ, hτ, hlτ⟩ := (mem_cycleLinks_of_mem hl).1
        have hlU : l ∈ U := hUS ▸ hS₂ τ hτ hlτ
        simp only [U, mem_insert, mem_singleton] at hlU
        rcases hlU with rfl | rfl | rfl | rfl <;> simp
      have hnot_both_mono : ∀ (w : Word n), UsesTwoGens w →
          ¬ (IsPairMonotone u s true true w ∧ IsPairMonotone u s false true w) := by
        intro w ⟨a, ha, b, hb, hab⟩ ⟨hm1, hm2⟩
        have hconst : ∀ (x : Fin n × Bool), (∀ l ∈ w, l = x) → False := fun x hx ↦
          hab ((congrArg Prod.fst (hx a ha)).trans (congrArg Prod.fst (hx b hb)).symm)
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · refine hconst (s, true) fun l hl ↦ ?_
          rcases h1 l hl with rfl | rfl
          · rcases h2 _ hl with h | h <;> simp [hus] at h
          · rfl
        · refine hconst (u, true) fun l hl ↦ ?_
          rcases h1 l hl with rfl | rfl
          · rfl
          · rcases h2 _ hl with h | h <;> simp [hus.symm] at h
        · refine hconst (u, false) fun l hl ↦ ?_
          rcases h1 l hl with rfl | rfl
          · rfl
          · rcases h2 _ hl with h | h <;> simp [hus.symm] at h
        · refine hconst (s, false) fun l hl ↦ ?_
          rcases h1 l hl with rfl | rfl
          · rcases h2 _ hl with h | h <;> simp [hus] at h
          · rfl
      have hnot_both_fail_tt : ¬ (¬ IsPairMonotone u s true true r₁ ∧
          ¬ IsPairMonotone u s true true r₂) := by
        rintro ⟨hn1, hn2⟩
        have h1 := (not_isPairMonotone_implies_both_links hne₁ hcr₁ hus true true hgen₁ hn1).1
        have h2 := (not_isPairMonotone_implies_both_links hne₂ hcr₂ hus true true hgen₂ hn2).2
        obtain ⟨x, hx⟩ := hinter _ h1 _ h2
        simp only [mem_inter, mem_insert, mem_singleton, Bool.not_true] at hx
        rcases hx.1 with rfl | rfl <;> rcases hx.2 with h | h <;> simp_all
      have hnot_both_fail_ft : ¬ (¬ IsPairMonotone u s false true r₁ ∧
          ¬ IsPairMonotone u s false true r₂) := by
        rintro ⟨hn1, hn2⟩
        have h1 :=
          (not_isPairMonotone_implies_both_links hne₁ hcr₁ hus false true hgen₁ hn1).1
        have h2 :=
          (not_isPairMonotone_implies_both_links hne₂ hcr₂ hus false true hgen₂ hn2).2
        obtain ⟨x, hx⟩ := hinter _ h1 _ h2
        simp only [mem_inter, mem_insert, mem_singleton, Bool.not_false, Bool.not_true] at hx
        rcases hx.1 with rfl | rfl <;> rcases hx.2 with h | h <;> simp_all
      have hno_us : ¬ (HasPureLink r₁ u ∧ HasPureLink r₂ s) := by
        rintro ⟨h1, h2⟩
        obtain ⟨x, hx⟩ := hinter _ h1 _ h2
        simp only [mem_inter, mem_insert, mem_singleton] at hx
        rcases hx.1 with rfl | rfl <;> rcases hx.2 with h | h <;> simp_all
      have hno_su : ¬ (HasPureLink r₁ s ∧ HasPureLink r₂ u) := by
        rintro ⟨h1, h2⟩
        obtain ⟨x, hx⟩ := hinter _ h1 _ h2
        simp only [mem_inter, mem_insert, mem_singleton] at hx
        rcases hx.1 with rfl | rfl <;> rcases hx.2 with h | h <;> simp_all
      by_cases h1tt : IsPairMonotone u s true true r₁
      · have h1ft : ¬ IsPairMonotone u s false true r₁ :=
          fun h ↦ hnot_both_mono r₁ h2₁ ⟨h1tt, h⟩
        have h2ft : IsPairMonotone u s false true r₂ := by
          by_contra h2; exact hnot_both_fail_ft ⟨h1ft, h2⟩
        exact ⟨u, s, true, true, hus, h1tt, h2ft, hno_us, hno_su⟩
      · have h2tt : IsPairMonotone u s true true r₂ := by
          by_contra h2; exact hnot_both_fail_tt ⟨h1tt, h2⟩
        have h2ft : ¬ IsPairMonotone u s false true r₂ :=
          fun h ↦ hnot_both_mono r₂ h2₂ ⟨h2tt, h⟩
        have h1ft : IsPairMonotone u s false true r₁ := by
          by_contra h1; exact hnot_both_fail_ft ⟨h1, h2ft⟩
        exact ⟨u, s, false, true, hus, h1ft, h2tt, hno_us, hno_su⟩
    · exact linksPairwiseIntersect_of_pattern
  refine ⟨hiff, ?_⟩
  intro hnpp hlen₁ hlen₂ hinter
  obtain ⟨u, s, eu, es, hus, hm₁, hm₂, hno_us, hno_su⟩ := hiff.mp hinter
  by_cases hs_ok : ¬ HasPureLink r₁ s ∧ ¬ HasPureLink r₂ s
  · exact ⟨u, s, eu, es, hus, hm₁, hm₂, hs_ok.1, hs_ok.2⟩
  · by_cases hu_ok : ¬ HasPureLink r₁ u ∧ ¬ HasPureLink r₂ u
    · have hm₁' : IsPairMonotone s u es eu r₁ := by
        rcases hm₁ with h | h
        · left; intro l hl; exact (h l hl).symm
        · right; intro l hl; exact (h l hl).symm
      have hm₂' : IsPairMonotone s u (!es) eu r₂ := by
        rcases hm₂ with h | h
        · right; intro l hl; simpa [Bool.not_not] using (h l hl).symm
        · left; intro l hl; simpa [Bool.not_not] using (h l hl).symm
      exact ⟨s, u, es, eu, hus.symm, hm₁', hm₂', hu_ok.1, hu_ok.2⟩
    · exfalso
      have hsym₁ : r₁ ∈ Symmetrized [r₁, r₂] := by
        refine ⟨r₁, by simp, 0, Or.inl ?_⟩
        unfold rotateWord
        have : r₁.isEmpty = false := by
          cases r₁ with | nil => exact (hne₁ rfl).elim | cons _ _ => rfl
        simp [this]
      have hsym₂ : r₂ ∈ Symmetrized [r₁, r₂] := by
        refine ⟨r₂, by simp, 0, Or.inl ?_⟩
        unfold rotateWord
        have : r₂.isEmpty = false := by
          cases r₂ with | nil => exact (hne₂ rfl).elim | cons _ _ => rfl
        simp [this]
      by_cases h1s : HasPureLink r₁ s
      · have h2u : ¬ HasPureLink r₂ u := fun h ↦ hno_su ⟨h1s, h⟩
        have h1u : HasPureLink r₁ u := by
          by_contra h1u'; exact hu_ok ⟨h1u', h2u⟩
        have h2s : ¬ HasPureLink r₂ s := fun h ↦ hno_us ⟨h1u, h⟩
        obtain ⟨v, k, hk, hpow⟩ := proper_power_of_no_pure_links hlen₂ hm₂ h2u h2s
        exact hnpp r₂ hsym₂ v k hk hpow
      · have h2s : HasPureLink r₂ s := by
          by_contra h2s'; exact hs_ok ⟨h1s, h2s'⟩
        have h1u : ¬ HasPureLink r₁ u := fun h ↦ hno_us ⟨h, h2s⟩
        obtain ⟨v, k, hk, hpow⟩ := proper_power_of_no_pure_links hlen₁ hm₁ h1u h1s
        exact hnpp r₁ hsym₁ v k hk hpow

end SignLaw.Proof
end
