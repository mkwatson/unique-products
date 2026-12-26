module

public import Collision.Diffuse
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Index

import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Collision spectra, capacity, and the diffuse coset ceiling

This file develops the basic quantitative multiplicity invariants of a magma or group:
ordered representation counts `repCount`, the `k`-fold collision spectra `m1` and `m2`, and the
collision capacity `collisionCapacity`.

## Main definitions

* `Collision.repCount A B g`: the number of ordered pairs `(a, b) ∈ A × B` with `a * b = g`.
* `Collision.uniqueProdCount A B`: the number of elements of `A * B` with representation count `1`.
* `Collision.HasMinMult A B k`: `A` and `B` are nonempty and every `g ∈ A * B` satisfies
  `k ≤ repCount A B g`.
* `Collision.m1 G k`: the minimal cardinality of a finite nonempty `A ⊆ G` with `HasMinMult A A k`
  (`⊤` if none exists).
* `Collision.m2 G k`: the minimal value of `|A| + |B|` over finite nonempty `A, B ⊆ G` with
  `HasMinMult A B k` (`⊤` if none exists).
* `Collision.collisionCapacity G`: the supremum in `ℕ∞` of all `k : ℕ` with `m2 G k ≠ ⊤`.

## Main results

* `Collision.uniqueProds_iff_capacity_eq_one`: a nonempty magma satisfies `UniqueProds G` if and
  only if `collisionCapacity G = 1`.
* `Collision.collisionCapacity_le_of_injective`: collision capacity is monotone along injective
  mul-homomorphisms (in particular, subgroups).
* `Collision.exists_repCount_le_index_of_diffuse` and
  `Collision.collisionCapacity_le_index_of_diffuse`: if `H ≤ G` is a finite-index diffuse
  subgroup, then every product set `A * B` contains an element with `repCount A B g ≤ H.index`,
  and consequently `collisionCapacity G ≤ H.index`.
-/

@[expose] public section

namespace Collision

open Finset
open scoped Pointwise

/-! ### Representation counts and minimum multiplicity -/

section Mul

variable {G H : Type*} [Mul G] [Mul H]

open scoped Classical in
/-- The number of ordered representations of `g` as `a * b` with `a ∈ A` and `b ∈ B`. -/
noncomputable def repCount (A B : Finset G) (g : G) : ℕ :=
  ((A ×ˢ B).filter fun p ↦ p.1 * p.2 = g).card

/-- Evaluation of `repCount` using any explicit `DecidableEq` instance. -/
theorem repCount_eq_card_filter [DecidableEq G] (A B : Finset G) (g : G) :
    repCount A B g = ((A ×ˢ B).filter fun p ↦ p.1 * p.2 = g).card := by
  unfold repCount
  convert rfl

/-- Representation count vanishes when the left factor is empty. -/
@[simp]
theorem repCount_empty_left (B : Finset G) (g : G) : repCount ∅ B g = 0 := by
  simp [repCount]

/-- Representation count vanishes when the right factor is empty. -/
@[simp]
theorem repCount_empty_right (A : Finset G) (g : G) : repCount A ∅ g = 0 := by
  simp [repCount]

/-- An element `g` has positive representation count in `A × B` if and only if it is a product
`a * b` with `a ∈ A` and `b ∈ B`. -/
theorem repCount_pos_iff {A B : Finset G} {g : G} :
    0 < repCount A B g ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  classical
  rw [repCount_eq_card_filter, card_pos]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    rw [mem_filter, mem_product] at h
    exact ⟨a, h.1.1, b, h.1.2, h.2⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩

/-- An element `g` has representation count `0` in `A × B` if and only if no pair in `A × B`
multiplies to `g`. -/
theorem repCount_eq_zero_iff {A B : Finset G} {g : G} :
    repCount A B g = 0 ↔ ∀ a ∈ A, ∀ b ∈ B, a * b ≠ g := by
  have h := (repCount_pos_iff (A := A) (B := B) (g := g)).not
  simpa only [Nat.pos_iff_ne_zero, not_not, not_exists, not_and] using h

/-- The unique product `a * b` of two singletons `{a}` and `{b}` has representation count `1`. -/
@[simp]
theorem repCount_singleton (a b : G) : repCount {a} {b} (a * b) = 1 := by
  classical
  rw [repCount_eq_card_filter]
  have hfilt : (({a} : Finset G) ×ˢ ({b} : Finset G)).filter (fun p ↦ p.1 * p.2 = a * b) =
      {(a, b)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hy⟩, by rw [hx, hy]⟩⟩
  rw [hfilt, card_singleton]

/-- Representation count is monotone in both factor sets. -/
theorem repCount_mono {A A' B B' : Finset G} (hA : A ⊆ A') (hB : B ⊆ B') (g : G) :
    repCount A B g ≤ repCount A' B' g := by
  classical
  rw [repCount_eq_card_filter, repCount_eq_card_filter]
  exact card_le_card (filter_subset_filter _ (product_subset_product hA hB))

/-- If `a ∈ A`, `b ∈ B`, and `UniqueMul A B a b`, then `repCount A B (a * b) = 1`. -/
theorem repCount_eq_one_of_uniqueMul {A B : Finset G} {a b : G} (ha : a ∈ A) (hb : b ∈ B)
    (h : UniqueMul A B a b) : repCount A B (a * b) = 1 := by
  classical
  rw [repCount_eq_card_filter]
  have hfilt : (A ×ˢ B).filter (fun p ↦ p.1 * p.2 = a * b) = {(a, b)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact h hx hy hxy
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨ha, hb⟩, rfl⟩
  rw [hfilt, card_singleton]

/-- `repCount A B g = 1` if and only if `g = a * b` for a unique pair `(a, b) ∈ A × B`. -/
theorem repCount_eq_one_iff {A B : Finset G} {g : G} :
    repCount A B g = 1 ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = g ∧ UniqueMul A B a b := by
  classical
  constructor
  · intro h1
    rw [repCount_eq_card_filter] at h1
    obtain ⟨⟨a, b⟩, hab⟩ := card_eq_one.mp h1
    have hmem : (a, b) ∈ (A ×ˢ B).filter fun p ↦ p.1 * p.2 = g := by
      rw [hab]
      exact mem_singleton_self _
    rw [mem_filter, mem_product] at hmem
    refine ⟨a, hmem.1.1, b, hmem.1.2, hmem.2, fun x y hx hy hxy ↦ ?_⟩
    have hxy_mem : (x, y) ∈ (A ×ˢ B).filter fun p ↦ p.1 * p.2 = g :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy.trans hmem.2⟩
    rw [hab, mem_singleton] at hxy_mem
    exact Prod.mk.inj hxy_mem
  · rintro ⟨a, ha, b, hb, rfl, hu⟩
    exact repCount_eq_one_of_uniqueMul ha hb hu

/-- Representation count is invariant under injective `MulHom`s. -/
theorem repCount_map_of_injective (f : H →ₙ* G) (hf : Function.Injective f) (A B : Finset H)
    (h : H) : repCount (A.map ⟨f, hf⟩) (B.map ⟨f, hf⟩) (f h) = repCount A B h := by
  classical
  rw [repCount_eq_card_filter, repCount_eq_card_filter]
  symm
  refine card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨(mem_map' ⟨f, hf⟩).mpr hp.1.1, (mem_map' ⟨f, hf⟩).mpr hp.1.2⟩,
      by rw [← map_mul, hp.2]⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    exact Prod.ext (hf heq.1) (hf heq.2)
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp.1.1
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hp.1.2
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hf ?_⟩, rfl⟩
    rw [map_mul]
    exact hp.2

open scoped Classical in
/-- The number of uniquely represented products in `A * B`. -/
noncomputable def uniqueProdCount (A B : Finset G) : ℕ :=
  ((A * B).filter fun g ↦ repCount A B g = 1).card

/-- There are no unique products when the left factor is empty. -/
@[simp]
theorem uniqueProdCount_empty_left (B : Finset G) : uniqueProdCount ∅ B = 0 := by
  classical
  simp [uniqueProdCount]

/-- There are no unique products when the right factor is empty. -/
@[simp]
theorem uniqueProdCount_empty_right (A : Finset G) : uniqueProdCount A ∅ = 0 := by
  classical
  simp [uniqueProdCount]

/-- Two singletons `{a}` and `{b}` have exactly one uniquely represented product. -/
@[simp]
theorem uniqueProdCount_singleton (a b : G) : uniqueProdCount {a} {b} = 1 := by
  classical
  unfold uniqueProdCount
  have hmul : ({a} : Finset G) * ({b} : Finset G) = {a * b} := by simp
  rw [hmul, filter_singleton, ite_eq_left (repCount_singleton a b), card_singleton]

open scoped Classical in
/-- `HasMinMult A B k` asserts that `A` and `B` are nonempty and every product `g ∈ A * B` has
at least `k` ordered representations in `A × B`. -/
def HasMinMult (A B : Finset G) (k : ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ ∀ g ∈ A * B, k ≤ repCount A B g

namespace HasMinMult

variable {A B : Finset G} {k k' : ℕ}

/-- The left factor in `HasMinMult A B k` is nonempty. -/
theorem nonempty_left (h : HasMinMult A B k) : A.Nonempty :=
  h.1

/-- The right factor in `HasMinMult A B k` is nonempty. -/
theorem nonempty_right (h : HasMinMult A B k) : B.Nonempty :=
  h.2.1

open scoped Classical in
/-- Every product in `A * B` has representation count at least `k`. -/
theorem le_repCount (h : HasMinMult A B k) {g : G} (hg : g ∈ A * B) : k ≤ repCount A B g :=
  h.2.2 g hg

/-- Lowering the multiplicity threshold preserves `HasMinMult`. -/
theorem anti (h : HasMinMult A B k) (hkk' : k' ≤ k) : HasMinMult A B k' :=
  ⟨h.1, h.2.1, fun g hg ↦ hkk'.trans (h.2.2 g hg)⟩

/-- Any pair with minimum multiplicity at least `2` has zero unique products. -/
theorem uniqueProdCount_eq_zero (hk : 2 ≤ k) (h : HasMinMult A B k) :
    uniqueProdCount A B = 0 := by
  classical
  unfold uniqueProdCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro g hg
  have hge := hk.trans (h.2.2 g hg)
  omega

/-- Any pair with minimum multiplicity at least `2` refutes `UniqueProds`. -/
theorem not_uniqueProds (hk : 2 ≤ k) (h : HasMinMult A B k) : ¬ UniqueProds G := by
  intro hup
  obtain ⟨a, ha, b, hb, huniq⟩ := hup.uniqueMul_of_nonempty h.1 h.2.1
  have hge : 2 ≤ repCount A B (a * b) := by
    classical
    exact hk.trans (h.2.2 (a * b) (mul_mem_mul ha hb))
  have h1 : repCount A B (a * b) = 1 := repCount_eq_one_of_uniqueMul ha hb huniq
  omega

/-- `HasMinMult` pushes forward along injective `MulHom`s. -/
theorem map (f : H →ₙ* G) (hf : Function.Injective f) {A B : Finset H} {k : ℕ}
    (h : HasMinMult A B k) : HasMinMult (A.map ⟨f, hf⟩) (B.map ⟨f, hf⟩) k := by
  classical
  refine ⟨h.1.map, h.2.1.map, fun g hg ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hg
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  change k ≤ repCount (A.map ⟨f, hf⟩) (B.map ⟨f, hf⟩) (f a * f b)
  rw [← map_mul, repCount_map_of_injective f hf A B (a * b)]
  exact h.2.2 (a * b) (mul_mem_mul ha hb)

end HasMinMult

/-- A singleton pair `{a}, {a}` satisfies `HasMinMult {a} {a} k` for all `k ≤ 1`. -/
theorem hasMinMult_singleton (a : G) {k : ℕ} (hk : k ≤ 1) :
    HasMinMult ({a} : Finset G) {a} k := by
  classical
  refine ⟨singleton_nonempty a, singleton_nonempty a, fun g hg ↦ ?_⟩
  have hga : g = a * a := by simpa using hg
  subst hga
  rw [repCount_singleton]
  exact hk

/-! ### Collision spectra and capacity -/

/-- The symmetric `k`-fold collision number `m₁(G; k)`: the minimal cardinality of a finite
nonempty subset `A ⊆ G` with `HasMinMult A A k`, or `⊤` if no such subset exists. -/
noncomputable def m1 (G : Type*) [Mul G] (k : ℕ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A : Finset G, HasMinMult A A k ∧ (A.card : ℕ∞) = n }

/-- The two-sided `k`-fold collision number `m₂(G; k)`: the minimal value of `|A| + |B|` over
finite nonempty subsets `A, B ⊆ G` with `HasMinMult A B k`, or `⊤` if no such pair exists. -/
noncomputable def m2 (G : Type*) [Mul G] (k : ℕ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ A B : Finset G,
    HasMinMult A B k ∧ ((A.card + B.card : ℕ) : ℕ∞) = n }

/-- The collision capacity `κ(G)`: the supremum in `ℕ∞` of all `k : ℕ` for which
`m2 G k ≠ ⊤`. -/
noncomputable def collisionCapacity (G : Type*) [Mul G] : ℕ∞ :=
  sSup { k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ m2 G m ≠ ⊤ }

/-- Any witness `A` of `HasMinMult A A k` upper-bounds `m1 G k` by `A.card`. -/
theorem m1_le_of_hasMinMult {A : Finset G} {k : ℕ} (h : HasMinMult A A k) :
    m1 G k ≤ (A.card : ℕ∞) :=
  sInf_le ⟨A, h, rfl⟩

/-- Any witness `(A, B)` of `HasMinMult A B k` upper-bounds `m2 G k` by `A.card + B.card`. -/
theorem m2_le_of_hasMinMult {A B : Finset G} {k : ℕ} (h : HasMinMult A B k) :
    m2 G k ≤ ((A.card + B.card : ℕ) : ℕ∞) :=
  sInf_le ⟨A, B, h, rfl⟩

/-- When `m1 G k ≠ ⊤`, the infimum is attained by a finite nonempty subset `A ⊆ G`. -/
theorem exists_hasMinMult_eq_m1 {k : ℕ} (h : m1 G k ≠ ⊤) :
    ∃ A : Finset G, HasMinMult A A k ∧ (A.card : ℕ∞) = m1 G k := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hn]
  by_contra hno
  push Not at hno
  have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ m1 G k := by
    refine le_sInf ?_
    rintro _ ⟨A, hA, rfl⟩
    have hle : n ≤ A.card := by
      have := hn ▸ m1_le_of_hasMinMult hA
      exact_mod_cast this
    have hne : A.card ≠ n := fun heq ↦ hno A hA (by exact_mod_cast heq)
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hle hne.symm)
  rw [← hn] at hsucc
  have : n + 1 ≤ n := by exact_mod_cast hsucc
  omega

/-- The two-sided collision number is bounded above by twice the symmetric one. -/
theorem m2_le_two_mul_m1 (G : Type*) [Mul G] (k : ℕ) : m2 G k ≤ 2 * m1 G k := by
  by_cases htop : m1 G k = ⊤
  · simp [htop]
  · obtain ⟨A, hA, hAcard⟩ := exists_hasMinMult_eq_m1 htop
    calc
      m2 G k ≤ ((A.card + A.card : ℕ) : ℕ∞) := m2_le_of_hasMinMult hA
      _ = 2 * (A.card : ℕ∞) := by rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat]
      _ = 2 * m1 G k := by rw [hAcard]

/-- `m1 G` is monotone in the multiplicity threshold `k`. -/
theorem m1_mono (G : Type*) [Mul G] : Monotone (m1 G) := by
  intro k₁ k₂ hk
  refine sInf_le_sInf ?_
  rintro n ⟨A, hA, rfl⟩
  exact ⟨A, hA.anti hk, rfl⟩

/-- `m2 G` is monotone in the multiplicity threshold `k`. -/
theorem m2_mono (G : Type*) [Mul G] : Monotone (m2 G) := by
  intro k₁ k₂ hk
  refine sInf_le_sInf ?_
  rintro n ⟨A, B, hAB, rfl⟩
  exact ⟨A, B, hAB.anti hk, rfl⟩

/-- `m1 G k` is finite if and only if some finite nonempty subset `A ⊆ G` satisfies
`HasMinMult A A k`. -/
theorem m1_ne_top_iff {k : ℕ} : m1 G k ≠ ⊤ ↔ ∃ A : Finset G, HasMinMult A A k := by
  constructor
  · intro hne
    by_contra hempty
    push Not at hempty
    apply hne
    have hS : { n : ℕ∞ | ∃ A : Finset G,
        HasMinMult A A k ∧ (A.card : ℕ∞) = n } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hA _
      exact hempty A hA
    rw [m1, hS, sInf_empty]
  · rintro ⟨A, hA⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (m1_le_of_hasMinMult hA)

/-- `m2 G k` is finite if and only if some finite nonempty subsets `A, B ⊆ G` satisfy
`HasMinMult A B k`. -/
theorem m2_ne_top_iff {k : ℕ} : m2 G k ≠ ⊤ ↔ ∃ A B : Finset G, HasMinMult A B k := by
  constructor
  · intro hne
    by_contra hempty
    push Not at hempty
    apply hne
    have hS : { n : ℕ∞ | ∃ A B : Finset G, HasMinMult A B k ∧
        ((A.card + B.card : ℕ) : ℕ∞) = n } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A B hAB _
      exact hempty A B hAB
    rw [m2, hS, sInf_empty]
  · rintro ⟨A, B, hAB⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (m2_le_of_hasMinMult hAB)

/-- Injecting `H` into `G` can only decrease `m2`. -/
theorem m2_le_of_injective (f : H →ₙ* G) (hf : Function.Injective f) (k : ℕ) :
    m2 G k ≤ m2 H k := by
  refine sInf_le_sInf ?_
  rintro n ⟨A, B, hAB, rfl⟩
  refine ⟨A.map ⟨f, hf⟩, B.map ⟨f, hf⟩, hAB.map f hf, ?_⟩
  simp

/-- Collision capacity is monotone along injective `MulHom`s. -/
theorem collisionCapacity_le_of_injective (f : H →ₙ* G) (hf : Function.Injective f) :
    collisionCapacity H ≤ collisionCapacity G := by
  refine sSup_le_sSup ?_
  rintro k ⟨m, rfl, hm⟩
  exact ⟨m, rfl, ne_top_of_le_ne_top hm (m2_le_of_injective f hf m)⟩

/-- Every nonempty magma has collision capacity at least `1`. -/
theorem one_le_collisionCapacity (G : Type*) [Mul G] [Nonempty G] :
    (1 : ℕ∞) ≤ collisionCapacity G := by
  obtain ⟨a⟩ := ‹Nonempty G›
  refine le_sSup ⟨1, rfl, ?_⟩
  exact m2_ne_top_iff.mpr ⟨{a}, {a}, hasMinMult_singleton a le_rfl⟩

/-- Failing `UniqueProds` produces a nonempty pair with minimum multiplicity at least `2`. -/
theorem exists_hasMinMult_two_of_not_uniqueProds (h : ¬ UniqueProds G) :
    ∃ A B : Finset G, HasMinMult A B 2 := by
  classical
  have hnot : ¬ ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b := by
    intro hall
    exact h ⟨fun hA hB ↦ hall _ _ hA hB⟩
  push Not at hnot
  obtain ⟨A, B, hA, hB, hno⟩ := hnot
  refine ⟨A, B, hA, hB, fun g hg ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  have hnu : ¬ UniqueMul A B a b := hno a ha b hb
  unfold UniqueMul at hnu
  push Not at hnu
  obtain ⟨a', b', ha', hb', heq, hne⟩ := hnu
  have hne' : (a', b') ≠ (a, b) := fun hp ↦
    hne (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  have h1 : (a, b) ∈ (A ×ˢ B).filter fun p ↦ p.1 * p.2 = a * b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have h2 : (a', b') ∈ (A ×ˢ B).filter fun p ↦ p.1 * p.2 = a * b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, heq⟩
  rw [repCount_eq_card_filter]
  exact one_lt_card.mpr ⟨(a', b'), h2, (a, b), h1, hne'⟩

/-- Every magma without unique products has collision capacity at least `2`. -/
theorem two_le_collisionCapacity_of_not_uniqueProds (h : ¬ UniqueProds G) :
    (2 : ℕ∞) ≤ collisionCapacity G := by
  obtain ⟨A, B, hAB⟩ := exists_hasMinMult_two_of_not_uniqueProds h
  exact le_sSup ⟨2, rfl, m2_ne_top_iff.mpr ⟨A, B, hAB⟩⟩

/-- A nonempty magma has the unique product property if and only if its collision capacity
equals `1`. -/
theorem uniqueProds_iff_capacity_eq_one {G : Type*} [Mul G] [Nonempty G] :
    UniqueProds G ↔ collisionCapacity G = 1 := by
  constructor
  · intro hup
    refine le_antisymm ?_ (one_le_collisionCapacity G)
    refine sSup_le ?_
    rintro k ⟨m, rfl, hm⟩
    obtain ⟨A, B, hAB⟩ := m2_ne_top_iff.mp hm
    have hle : m ≤ 1 := by
      by_contra hgt
      exact hAB.not_uniqueProds (by omega) hup
    exact_mod_cast hle
  · intro hcap
    by_contra hnu
    have h2 : (2 : ℕ∞) ≤ collisionCapacity G :=
      two_le_collisionCapacity_of_not_uniqueProds hnu
    rw [hcap] at h2
    exact absurd h2 (by decide)

end Mul

/-! ### Diffuse coset ceiling -/

section CosetCeiling

variable {G : Type*} [Group G]

open scoped Classical in
/-- If `H ≤ G` is a finite-index diffuse subgroup and `A, B ⊆ G` are nonempty finite subsets,
then some product `g ∈ A * B` has at most `[G : H]` ordered representations in `A × B`. -/
theorem exists_repCount_le_index_of_diffuse (H : Subgroup G) [H.FiniteIndex] [Diffuse H]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ g ∈ A * B, repCount A B g ≤ H.index := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  let r : G := a₀ * b₀
  have hr : r ∈ A * B := mul_mem_mul ha₀ hb₀
  -- Pull back the slice `(A * B) ∩ (H * r)` to `H` and pick an extremal point.
  let W : Finset H :=
    (A * B).preimage (fun h : H ↦ (h : G) * r)
      (fun _ _ _ _ hxy ↦ Subtype.ext (mul_right_cancel hxy))
  have hW_mem (h : H) : h ∈ W ↔ (h : G) * r ∈ A * B := mem_preimage
  have hWne : W.Nonempty := ⟨1, (hW_mem 1).mpr (by simpa using hr)⟩
  obtain ⟨hstar, hstar_ext⟩ := Diffuse.exists_isExtremal hWne
  let g₀ : G := (hstar : G) * r
  have hg₀ : g₀ ∈ A * B := (hW_mem hstar).mp hstar_ext.1
  refine ⟨g₀, hg₀, ?_⟩
  let S : Finset (G × G) := (A ×ˢ B).filter fun p ↦ p.1 * p.2 = g₀
  change S.card ≤ H.index
  -- Distinct representations of `g₀` must lie in distinct left cosets of `H`.
  let φ : S → G ⧸ H := fun p ↦ ((p.1.1⁻¹ : G) : G ⧸ H)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨a₁, b₁⟩, hp₁⟩ ⟨⟨a₂, b₂⟩, hp₂⟩ hq
    have hp₁' := mem_filter.mp hp₁
    have hp₂' := mem_filter.mp hp₂
    have ha₁ : a₁ ∈ A := (mem_product.mp hp₁'.1).1
    have hb₁ : b₁ ∈ B := (mem_product.mp hp₁'.1).2
    have ha₂ : a₂ ∈ A := (mem_product.mp hp₂'.1).1
    have hb₂ : b₂ ∈ B := (mem_product.mp hp₂'.1).2
    have hm₁ : a₁ * b₁ = g₀ := hp₁'.2
    have hm₂ : a₂ * b₂ = g₀ := hp₂'.2
    have hmemH : a₁ * a₂⁻¹ ∈ H := by
      simpa [inv_inv] using QuotientGroup.eq.mp hq
    let u : H := ⟨a₁ * a₂⁻¹, hmemH⟩
    have hu₁ : u * hstar ∈ W := by
      rw [hW_mem]
      have heq : ((u * hstar : H) : G) * r = a₁ * b₂ := by
        calc
          (a₁ * a₂⁻¹) * (hstar : G) * r = (a₁ * a₂⁻¹) * g₀ := by rw [mul_assoc]
          _ = (a₁ * a₂⁻¹) * (a₂ * b₂) := by rw [← hm₂]
          _ = a₁ * b₂ := by rw [mul_assoc, inv_mul_cancel_left]
      rw [heq]
      exact mul_mem_mul ha₁ hb₂
    have hu₂ : u⁻¹ * hstar ∈ W := by
      rw [hW_mem]
      have heq : ((u⁻¹ * hstar : H) : G) * r = a₂ * b₁ := by
        calc
          (a₁ * a₂⁻¹)⁻¹ * (hstar : G) * r = (a₂ * a₁⁻¹) * g₀ := by
            rw [mul_inv_rev, inv_inv, mul_assoc]
          _ = (a₂ * a₁⁻¹) * (a₁ * b₁) := by rw [← hm₁]
          _ = a₂ * b₁ := by rw [mul_assoc, inv_mul_cancel_left]
      rw [heq]
      exact mul_mem_mul ha₂ hb₁
    have hu_one : u = 1 := hstar_ext.eq_one_of_mul_mem hu₁ hu₂
    have haeq : a₁ = a₂ := mul_inv_eq_one.mp (congrArg Subtype.val hu_one)
    subst haeq
    exact Subtype.ext (Prod.ext rfl (mul_left_cancel (hm₁.trans hm₂.symm)))
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hle : Nat.card S ≤ Nat.card (G ⧸ H) := Nat.card_le_card_of_injective φ hφ
  have hS : Nat.card S = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hS]
  exact hle

/-- **Diffuse coset ceiling**: if `H ≤ G` is a finite-index diffuse subgroup, then
`collisionCapacity G ≤ H.index`. -/
theorem collisionCapacity_le_index_of_diffuse (H : Subgroup G) [H.FiniteIndex] [Diffuse H] :
    collisionCapacity G ≤ (H.index : ℕ∞) := by
  refine sSup_le ?_
  rintro k ⟨m, rfl, hm⟩
  obtain ⟨A, B, hA, hB, hmult⟩ := m2_ne_top_iff.mp hm
  obtain ⟨g, hg, hle⟩ := exists_repCount_le_index_of_diffuse H hA hB
  exact_mod_cast (hmult g hg).trans hle

/-- Corollary for a finite-index left-orderable subgroup `H ≤ G`:
`collisionCapacity G ≤ H.index`. -/
theorem collisionCapacity_le_index_of_isLeftOrderable (H : Subgroup G) [H.FiniteIndex]
    (hH : IsLeftOrderable H) : collisionCapacity G ≤ (H.index : ℕ∞) := by
  have : Diffuse H := hH.diffuse
  exact collisionCapacity_le_index_of_diffuse H

end CosetCeiling

end Collision
