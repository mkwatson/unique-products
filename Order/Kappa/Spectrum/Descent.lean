module

public import Order.Kappa.Spectrum.Statement
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Extension Descent and Residual `p`-Group Floors

This module proves the six group-theoretic descent and residual `p`-group floor theorems from
`Order.Kappa.Spectrum.Statement`:
`min_m2_le_of_hom`, `min_mUnit_le_of_hom`, `m2_zmod_le_of_isPGroup`,
`mUnit_zmod_le_of_isPGroup`, `m2_zmod_le_of_isResiduallyPGroup`, and
`mUnit_zmod_le_of_isResiduallyPGroup`.
-/

@[expose] public section

namespace Spectrum.Proof

open Collision Finset
open scoped Pointwise

universe u v

/-! ### Helper lemmas for representation counts, translation, and isomorphisms -/

section Helpers

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Left and right translation of `(A, B)` in a group preserves representation counts. -/
private lemma repCount_translate (A B : Finset G) (x y g : G) :
    repCount (A.map (Equiv.mulLeft x).toEmbedding)
      (B.map (Equiv.mulRight y).toEmbedding) (x * g * y) = repCount A B g := by
  classical
  rw [repCount_eq_card_filter, repCount_eq_card_filter]
  symm
  refine card_bij (fun p _ ↦ (x * p.1, p.2 * y)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨mem_map.mpr ⟨a, hp.1.1, rfl⟩, mem_map.mpr ⟨b, hp.1.2, rfl⟩⟩, ?_⟩
    rw [mul_assoc, ← mul_assoc a, hp.2, ← mul_assoc]
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    exact Prod.ext (mul_left_cancel heq.1) (mul_right_cancel heq.2)
  · rintro ⟨a', b'⟩ hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp.1.1
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hp.1.2
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
    have h1 : x * (a * b) * y = x * g * y := by
      simpa [mul_assoc] using hp.2
    exact mul_left_cancel (mul_right_cancel h1)

/-- Left and right translation of `(A, B)` preserves `HasMinMult`. -/
private lemma hasMinMult_translate {A B : Finset G} {k : ℕ} (h : HasMinMult A B k) (x y : G) :
    HasMinMult (A.map (Equiv.mulLeft x).toEmbedding)
      (B.map (Equiv.mulRight y).toEmbedding) k := by
  classical
  refine ⟨h.1.map, h.2.1.map, fun g hg ↦ ?_⟩
  obtain ⟨a', ha', b', hb', rfl⟩ := mem_mul.mp hg
  obtain ⟨a, ha, rfl⟩ := mem_map.mp ha'
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hb'
  have heq : ((Equiv.mulLeft x).toEmbedding a) * ((Equiv.mulRight y).toEmbedding b) =
      x * (a * b) * y := by simp [mul_assoc]
  rw [heq, repCount_translate]
  exact h.2.2 (a * b) (mul_mem_mul ha hb)

/-- Left and right translation of `(A, B)` preserves `uniqueProdCount`. -/
private lemma uniqueProdCount_translate (A B : Finset G) (x y : G) :
    uniqueProdCount (A.map (Equiv.mulLeft x).toEmbedding)
      (B.map (Equiv.mulRight y).toEmbedding) = uniqueProdCount A B := by
  classical
  unfold uniqueProdCount
  symm
  refine card_bij (fun g _ ↦ x * g * y) ?_ ?_ ?_
  · intro g hg
    rw [mem_filter] at hg ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg.1
    refine ⟨?_, ?_⟩
    · have heq : x * (a * b) * y = (x * a) * (b * y) := by simp [mul_assoc]
      rw [heq]
      exact mul_mem_mul (mem_map.mpr ⟨a, ha, rfl⟩) (mem_map.mpr ⟨b, hb, rfl⟩)
    · rw [repCount_translate]
      exact hg.2
  · intro g₁ _ g₂ _ heq
    exact mul_left_cancel (mul_right_cancel heq)
  · intro g' hg'
    rw [mem_filter] at hg'
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mul.mp hg'.1
    obtain ⟨a, ha, rfl⟩ := mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hb'
    have heq : x * (a * b) * y =
        ((Equiv.mulLeft x).toEmbedding a) * ((Equiv.mulRight y).toEmbedding b) := by
      simp [mul_assoc]
    refine ⟨a * b, mem_filter.mpr ⟨mul_mem_mul ha hb, ?_⟩, heq⟩
    rw [← heq, repCount_translate] at hg'
    exact hg'.2

/-- `uniqueProdCount` is invariant under injective `MulHom`s. -/
private lemma uniqueProdCount_map_of_injective (f : H →ₙ* G) (hf : Function.Injective f)
    (A B : Finset H) :
    uniqueProdCount (A.map ⟨f, hf⟩) (B.map ⟨f, hf⟩) = uniqueProdCount A B := by
  classical
  unfold uniqueProdCount
  symm
  refine card_bij (fun h _ ↦ f h) ?_ ?_ ?_
  · intro h hh
    rw [mem_filter] at hh ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hh.1
    refine ⟨?_, ?_⟩
    · rw [map_mul]
      exact mul_mem_mul (mem_map.mpr ⟨a, ha, rfl⟩) (mem_map.mpr ⟨b, hb, rfl⟩)
    · rw [repCount_map_of_injective f hf A B]
      exact hh.2
  · intro h₁ _ h₂ _ heq
    exact hf heq
  · intro g hg
    rw [mem_filter] at hg
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mul.mp hg.1
    obtain ⟨a, ha, rfl⟩ := mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hb'
    refine ⟨a * b, mem_filter.mpr ⟨mul_mem_mul ha hb, ?_⟩, map_mul f a b⟩
    have hrc := hg.2
    dsimp only [Function.Embedding.coeFn_mk] at hrc
    rw [← map_mul, repCount_map_of_injective f hf A B] at hrc
    exact hrc

/-- Injecting `H` into `G` can only decrease `mUnit`. -/
private lemma mUnit_le_of_injective (f : H →ₙ* G) (hf : Function.Injective f) :
    mUnit G ≤ mUnit H := by
  refine sInf_le_sInf ?_
  rintro n ⟨A, B, hA, hB, huniq, rfl⟩
  refine ⟨A.map ⟨f, hf⟩, B.map ⟨f, hf⟩, by simpa using hA, by simpa using hB, ?_, by simp⟩
  rw [uniqueProdCount_map_of_injective f hf A B]
  exact huniq

/-- Multiplicative isomorphisms preserve `m2`. -/
private lemma m2_eq_of_mulEquiv (e : G ≃* H) (k : ℕ) : m2 G k = m2 H k :=
  le_antisymm
    (m2_le_of_injective e.symm.toMulHom e.symm.injective k)
    (m2_le_of_injective e.toMulHom e.injective k)

/-- Multiplicative isomorphisms preserve `mUnit`. -/
private lemma mUnit_eq_of_mulEquiv (e : G ≃* H) : mUnit G = mUnit H :=
  le_antisymm
    (mUnit_le_of_injective e.symm.toMulHom e.symm.injective)
    (mUnit_le_of_injective e.toMulHom e.injective)

/-- Pulling a pair `(A, B)` supported inside a subgroup `K` back to `K` preserves `HasMinMult`. -/
private lemma exists_in_subgroup_hasMinMult (K : Subgroup G) {A B : Finset G} {k : ℕ}
    (hAB : HasMinMult A B k) (hA : ∀ a ∈ A, a ∈ K) (hB : ∀ b ∈ B, b ∈ K) :
    ∃ A' B' : Finset K, HasMinMult A' B' k ∧ A'.card = A.card ∧ B'.card = B.card := by
  classical
  let A' : Finset K := A.preimage Subtype.val Subtype.val_injective.injOn
  let B' : Finset K := B.preimage Subtype.val Subtype.val_injective.injOn
  have hmapA : A'.map ⟨Subtype.val, Subtype.val_injective⟩ = A := by
    ext g
    simp only [A', mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hA g hg⟩, hg, rfl⟩⟩
  have hmapB : B'.map ⟨Subtype.val, Subtype.val_injective⟩ = B := by
    ext g
    simp only [B', mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hB g hg⟩, hg, rfl⟩⟩
  refine ⟨A', B', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hAB.1
    exact ⟨⟨a, hA a ha⟩, mem_preimage.mpr ha⟩
  · obtain ⟨b, hb⟩ := hAB.2.1
    exact ⟨⟨b, hB b hb⟩, mem_preimage.mpr hb⟩
  · intro x hx
    have hmul : (x : G) ∈ A * B := by
      have hx' : x ∈ A' * B' := by convert hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx'
      exact mul_mem_mul (mem_preimage.mp ha) (mem_preimage.mp hb)
    have hrc := repCount_map_of_injective K.subtype.toMulHom Subtype.val_injective A' B' x
    change repCount (A'.map ⟨Subtype.val, Subtype.val_injective⟩)
      (B'.map ⟨Subtype.val, Subtype.val_injective⟩) (x : G) = repCount A' B' x at hrc
    rw [hmapA, hmapB] at hrc
    rw [← hrc]
    apply hAB.2.2 (x : G)
    convert hmul
  · rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmapA]
  · rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmapB]

/-- Pulling a pair `(A, B)` supported inside a subgroup `K` back to `K` preserves
`uniqueProdCount` and cardinalities. -/
private lemma exists_in_subgroup_unit (K : Subgroup G) {A B : Finset G}
    (hA : ∀ a ∈ A, a ∈ K) (hB : ∀ b ∈ B, b ∈ K) :
    ∃ A' B' : Finset K,
      uniqueProdCount A' B' = uniqueProdCount A B ∧ A'.card = A.card ∧ B'.card = B.card := by
  classical
  let A' : Finset K := A.preimage Subtype.val Subtype.val_injective.injOn
  let B' : Finset K := B.preimage Subtype.val Subtype.val_injective.injOn
  have hmapA : A'.map ⟨Subtype.val, Subtype.val_injective⟩ = A := by
    ext g
    simp only [A', mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hA g hg⟩, hg, rfl⟩⟩
  have hmapB : B'.map ⟨Subtype.val, Subtype.val_injective⟩ = B := by
    ext g
    simp only [B', mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hB g hg⟩, hg, rfl⟩⟩
  refine ⟨A', B', ?_, ?_, ?_⟩
  · have hu := uniqueProdCount_map_of_injective K.subtype.toMulHom Subtype.val_injective A' B'
    change uniqueProdCount (A'.map ⟨Subtype.val, Subtype.val_injective⟩)
      (B'.map ⟨Subtype.val, Subtype.val_injective⟩) = uniqueProdCount A' B' at hu
    rw [hmapA, hmapB] at hu
    exact hu.symm
  · rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmapA]
  · rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmapB]

/-- If `A` and `B` are nonempty and `uniqueProdCount A B = 0`, then `|A| ≥ 2` and `|B| ≥ 2`. -/
private lemma two_le_card_of_uniqueProdCount_eq_zero {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hu : uniqueProdCount A B = 0) :
    2 ≤ A.card ∧ 2 ≤ B.card := by
  classical
  have hrep : ∀ g ∈ A * B, 2 ≤ repCount A B g := by
    intro g hg
    have hpos : 0 < repCount A B g := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
      exact repCount_pos_iff.mpr ⟨a, ha, b, hb, rfl⟩
    have hne1 : repCount A B g ≠ 1 := by
      intro h1
      have hmem : g ∈ (A * B).filter fun x ↦ repCount A B x = 1 := mem_filter.mpr ⟨hg, h1⟩
      have hcard : 0 < uniqueProdCount A B := card_pos.mpr ⟨g, hmem⟩
      omega
    omega
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h2 : 2 ≤ repCount A B (a * b) := hrep (a * b) (mul_mem_mul ha hb)
  rw [repCount_eq_card_filter] at h2
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
  rw [mem_filter, mem_product] at hp hq
  have hne1 : p.1 ≠ q.1 := by
    intro heq
    apply hpq
    refine Prod.ext heq ?_
    exact mul_left_cancel (by rw [hp.2, ← hq.2, heq] : p.1 * p.2 = p.1 * q.2)
  have hne2 : p.2 ≠ q.2 := by
    intro heq
    apply hpq
    refine Prod.ext ?_ heq
    exact mul_right_cancel (by rw [hp.2, ← hq.2, heq] : p.1 * p.2 = q.1 * p.2)
  exact ⟨one_lt_card.mpr ⟨p.1, hp.1.1, q.1, hq.1.1, hne1⟩,
    one_lt_card.mpr ⟨p.2, hp.1.2, q.2, hq.1.2, hne2⟩⟩

end Helpers

/-! ### Extension descent for `m2` and `mUnit` -/

section ExtensionDescent

variable {G : Type u} {Q : Type v} [Group G] [Group Q]

/-- **Extension descent for `m2`**: for any group homomorphism `φ : G →* Q` and any `k ≥ 2`,
`min (m2 φ.ker k) (m2 Q 2) ≤ m2 G k`. -/
theorem min_m2_le_of_hom (φ : G →* Q) {k : ℕ} (_hk : 2 ≤ k) :
    min (Collision.m2 φ.ker k) (Collision.m2 Q 2) ≤ Collision.m2 G k := by
  classical
  refine le_sInf ?_
  rintro n ⟨A, B, hAB, rfl⟩
  let Abar : Finset Q := A.image φ
  let Bbar : Finset Q := B.image φ
  by_cases hmultQ : ∀ q ∈ Abar * Bbar, 2 ≤ repCount Abar Bbar q
  · -- Quotient image already has minimum multiplicity at least 2.
    have hQ : HasMinMult Abar Bbar 2 := ⟨hAB.1.image φ, hAB.2.1.image φ, hmultQ⟩
    have hle : m2 Q 2 ≤ ((Abar.card + Bbar.card : ℕ) : ℕ∞) := m2_le_of_hasMinMult hQ
    have hcard : Abar.card + Bbar.card ≤ A.card + B.card :=
      Nat.add_le_add card_image_le card_image_le
    exact (min_le_right _ _).trans (hle.trans (by exact_mod_cast hcard))
  · -- A unique product `ā * b̄` in the quotient isolates a fiber pair in a single coset.
    push Not at hmultQ
    obtain ⟨q, hq, hlt2⟩ := hmultQ
    obtain ⟨abar, habar, bbar, hbbar, rfl⟩ := mem_mul.mp hq
    have hpos : 0 < repCount Abar Bbar (abar * bbar) :=
      repCount_pos_iff.mpr ⟨abar, habar, bbar, hbbar, rfl⟩
    have h1 : repCount Abar Bbar (abar * bbar) = 1 := by omega
    obtain ⟨a', ha', b', hb', hprod, huniq⟩ := repCount_eq_one_iff.mp h1
    let Af : Finset G := A.filter fun a ↦ φ a = a'
    let Bf : Finset G := B.filter fun b ↦ φ b = b'
    obtain ⟨a₀, ha₀A, ha₀φ⟩ := mem_image.mp ha'
    obtain ⟨b₀, hb₀B, hb₀φ⟩ := mem_image.mp hb'
    have hAf_ne : Af.Nonempty := ⟨a₀, mem_filter.mpr ⟨ha₀A, ha₀φ⟩⟩
    have hBf_ne : Bf.Nonempty := ⟨b₀, mem_filter.mpr ⟨hb₀B, hb₀φ⟩⟩
    have hfiber : HasMinMult Af Bf k := by
      refine ⟨hAf_ne, hBf_ne, fun g hg ↦ ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      have hsub : (A ×ˢ B).filter (fun p ↦ p.1 * p.2 = a * b) ⊆
          (Af ×ˢ Bf).filter (fun p ↦ p.1 * p.2 = a * b) := by
        rintro ⟨x, y⟩ hp
        rw [mem_filter, mem_product] at hp ⊢
        have hφxy : φ x * φ y = a' * b' := by
          rw [← map_mul, hp.2, map_mul, ha'.2, hb'.2]
        obtain ⟨hxφ, hyφ⟩ :=
          huniq (mem_image_of_mem φ hp.1.1) (mem_image_of_mem φ hp.1.2) hφxy
        exact ⟨⟨mem_filter.mpr ⟨hp.1.1, hxφ⟩, mem_filter.mpr ⟨hp.1.2, hyφ⟩⟩, hp.2⟩
      have hge : repCount A B (a * b) ≤ repCount Af Bf (a * b) := by
        rw [repCount_eq_card_filter, repCount_eq_card_filter]
        exact card_le_card hsub
      exact (hAB.2.2 (a * b) (mul_mem_mul ha'.1 hb'.1)).trans hge
    -- Translate `Af` on the left by `a₀⁻¹` and `Bf` on the right by `b₀⁻¹` into `φ.ker`.
    have htrans := hasMinMult_translate hfiber a₀⁻¹ b₀⁻¹
    have hAker : ∀ x ∈ Af.map (Equiv.mulLeft a₀⁻¹).toEmbedding, x ∈ φ.ker := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      change φ (a₀⁻¹ * a) = 1
      rw [map_mul, map_inv, ha₀φ, (mem_filter.mp ha).2, inv_mul_cancel]
    have hBker : ∀ y ∈ Bf.map (Equiv.mulRight b₀⁻¹).toEmbedding, y ∈ φ.ker := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      change φ (b * b₀⁻¹) = 1
      rw [map_mul, map_inv, hb₀φ, (mem_filter.mp hb).2, mul_inv_cancel]
    obtain ⟨Ak, Bk, hAkBk, hAk_card, hBk_card⟩ :=
      exists_in_subgroup_hasMinMult φ.ker htrans hAker hBker
    have hle : m2 φ.ker k ≤ ((Ak.card + Bk.card : ℕ) : ℕ∞) := m2_le_of_hasMinMult hAkBk
    have hcard : Ak.card + Bk.card ≤ A.card + B.card := by
      rw [hAk_card, hBk_card, card_map, card_map]
      exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
    exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))

/-- Translating a coset-contained pair `(Af, Bf)` with `|Af|, |Bf| ≥ 2` and `uniqueProdCount ≤ 1`
into `φ.ker` upper-bounds `mUnit φ.ker`. -/
private lemma mUnit_ker_le_of_coset_pair (φ : G →* Q) {Af Bf : Finset G}
    {abar bbar : Q} (hAf : ∀ a ∈ Af, φ a = abar) (hBf : ∀ b ∈ Bf, φ b = bbar)
    (hAf2 : 2 ≤ Af.card) (hBf2 : 2 ≤ Bf.card) (hu : uniqueProdCount Af Bf ≤ 1) :
    mUnit φ.ker ≤ ((Af.card + Bf.card : ℕ) : ℕ∞) := by
  classical
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < Af.card)
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (by omega : 0 < Bf.card)
  let At := Af.map (Equiv.mulLeft a₀⁻¹).toEmbedding
  let Bt := Bf.map (Equiv.mulRight b₀⁻¹).toEmbedding
  have hAker : ∀ x ∈ At, x ∈ φ.ker := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    change φ (a₀⁻¹ * a) = 1
    rw [map_mul, map_inv, hAf a₀ ha₀, hAf a ha, inv_mul_cancel]
  have hBker : ∀ y ∈ Bt, y ∈ φ.ker := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    change φ (b * b₀⁻¹) = 1
    rw [map_mul, map_inv, hBf b₀ hb₀, hBf b hb, mul_inv_cancel]
  obtain ⟨Ak, Bk, huK, hAk, hBk⟩ := exists_in_subgroup_unit φ.ker hAker hBker
  have hAk_eq : Ak.card = Af.card := by rw [hAk, card_map]
  have hBk_eq : Bk.card = Bf.card := by rw [hBk, card_map]
  have huK' : uniqueProdCount Ak Bk ≤ 1 := by
    rw [huK, uniqueProdCount_translate]
    exact hu
  have hle := mUnit_le (hAk_eq ▸ hAf2) (hBk_eq ▸ hBf2) huK'
  rwa [hAk_eq, hBk_eq] at hle

/-- **Extension descent for `mUnit`**: for any group homomorphism `φ : G →* Q`,
`min (mUnit φ.ker) (mUnit Q) ≤ mUnit G`. -/
theorem min_mUnit_le_of_hom (φ : G →* Q) :
    min (Collision.mUnit φ.ker) (Collision.mUnit Q) ≤ Collision.mUnit G := by
  classical
  refine le_sInf ?_
  rintro n ⟨A, B, hA2, hB2, hu, rfl⟩
  let Abar : Finset Q := A.image φ
  let Bbar : Finset Q := B.image φ
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hAbar_pos : 0 < Abar.card := card_pos.mpr (hAne.image φ)
  have hBbar_pos : 0 < Bbar.card := card_pos.mpr (hBne.image φ)
  by_cases hAbar2 : 2 ≤ Abar.card
  · by_cases hBbar2 : 2 ≤ Bbar.card
    · -- Case 4: `|Ā| ≥ 2` and `|B̄| ≥ 2`.
      by_cases huQ : uniqueProdCount Abar Bbar ≤ 1
      · have hle := mUnit_le hAbar2 hBbar2 huQ
        have hcard : Abar.card + Bbar.card ≤ A.card + B.card :=
          Nat.add_le_add card_image_le card_image_le
        exact (min_le_right _ _).trans (hle.trans (by exact_mod_cast hcard))
      · -- At least two distinct unique products in `Ā * B̄` give two disjoint fibers.
        have hge2 : 2 ≤ uniqueProdCount Abar Bbar := by omega
        obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ :=
          one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hge2)
        have hq₁_1 : repCount Abar Bbar q₁ = 1 := (mem_filter.mp hq₁).2
        have hq₂_1 : repCount Abar Bbar q₂ = 1 := (mem_filter.mp hq₂).2
        obtain ⟨a₁, ha₁, b₁, hb₁, hprod₁, huniq₁⟩ := repCount_eq_one_iff.mp hq₁_1
        obtain ⟨a₂, ha₂, b₂, hb₂, hprod₂, huniq₂⟩ := repCount_eq_one_iff.mp hq₂_1
        let Af₁ := A.filter fun a ↦ φ a = a₁
        let Bf₁ := B.filter fun b ↦ φ b = b₁
        let Af₂ := A.filter fun a ↦ φ a = a₂
        let Bf₂ := B.filter fun b ↦ φ b = b₂
        -- Each fiber preserves `repCount` for products in its image.
        have hrep_fiber : ∀ (a' b' : Q) (_ha' : a' ∈ Abar) (_hb' : b' ∈ Bbar),
            UniqueMul Abar Bbar a' b' →
            ∀ g ∈ (A.filter fun a ↦ φ a = a') * (B.filter fun b ↦ φ b = b'),
              repCount (A.filter fun a ↦ φ a = a') (B.filter fun b ↦ φ b = b') g =
                repCount A B g := by
          intro a' b' _ _ huniq g hg
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
          have haF := mem_filter.mp ha
          have hbF := mem_filter.mp hb
          refine le_antisymm (repCount_mono (filter_subset _ _) (filter_subset _ _) _) ?_
          rw [repCount_eq_card_filter, repCount_eq_card_filter]
          refine card_le_card ?_
          rintro ⟨x, y⟩ hp
          rw [mem_filter, mem_product] at hp ⊢
          have hφxy : φ x * φ y = a' * b' := by
            rw [← map_mul, hp.2, map_mul, haF.2, hbF.2]
          obtain ⟨hxφ, hyφ⟩ :=
            huniq (mem_image_of_mem φ hp.1.1) (mem_image_of_mem φ hp.1.2) hφxy
          exact ⟨⟨mem_filter.mpr ⟨hp.1.1, hxφ⟩, mem_filter.mpr ⟨hp.1.2, hyφ⟩⟩, hp.2⟩
        -- Since `q₁ ≠ q₂`, at least one of the two fibers has zero unique products.
        have hzero_or : uniqueProdCount Af₁ Bf₁ = 0 ∨ uniqueProdCount Af₂ Bf₂ = 0 := by
          by_contra hboth
          push Not at hboth
          obtain ⟨g₁, hg₁⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.1)
          obtain ⟨g₂, hg₂⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.2)
          rw [mem_filter] at hg₁ hg₂
          have hφ₁ : φ g₁ = q₁ := by
            obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg₁.1
            rw [map_mul, (mem_filter.mp ha).2, (mem_filter.mp hb).2, hprod₁]
          have hφ₂ : φ g₂ = q₂ := by
            obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg₂.1
            rw [map_mul, (mem_filter.mp ha).2, (mem_filter.mp hb).2, hprod₂]
          have hgne : g₁ ≠ g₂ := fun heq ↦ hqne (by rw [← hφ₁, ← hφ₂, heq])
          have hg₁A : g₁ ∈ (A * B).filter fun g ↦ repCount A B g = 1 := by
            refine mem_filter.mpr ⟨mul_subset_mul (filter_subset _ _) (filter_subset _ _) hg₁.1, ?_⟩
            rw [← hrep_fiber a₁ b₁ ha₁ hb₁ huniq₁ g₁ hg₁.1]
            exact hg₁.2
          have hg₂A : g₂ ∈ (A * B).filter fun g ↦ repCount A B g = 1 := by
            refine mem_filter.mpr ⟨mul_subset_mul (filter_subset _ _) (filter_subset _ _) hg₂.1, ?_⟩
            rw [← hrep_fiber a₂ b₂ ha₂ hb₂ huniq₂ g₂ hg₂.1]
            exact hg₂.2
          have hcard2 : 2 ≤ uniqueProdCount A B :=
            one_lt_card.mpr ⟨g₁, hg₁A, g₂, hg₂A, hgne⟩
          omega
        rcases hzero_or with h0 | h0
        · obtain ⟨x₁, hx₁A, hx₁φ⟩ := mem_image.mp ha₁
          obtain ⟨y₁, hy₁B, hy₁φ⟩ := mem_image.mp hb₁
          have hAf₁_ne : Af₁.Nonempty := ⟨x₁, mem_filter.mpr ⟨hx₁A, hx₁φ⟩⟩
          have hBf₁_ne : Bf₁.Nonempty := ⟨y₁, mem_filter.mpr ⟨hy₁B, hy₁φ⟩⟩
          obtain ⟨hAf2, hBf2⟩ := two_le_card_of_uniqueProdCount_eq_zero hAf₁_ne hBf₁_ne h0
          have hle := mUnit_ker_le_of_coset_pair φ
            (fun a ha ↦ (mem_filter.mp ha).2) (fun b hb ↦ (mem_filter.mp hb).2)
            hAf2 hBf2 (h0.le.trans (Nat.zero_le 1))
          have hcard : Af₁.card + Bf₁.card ≤ A.card + B.card :=
            Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
          exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))
        · obtain ⟨x₂, hx₂A, hx₂φ⟩ := mem_image.mp ha₂
          obtain ⟨y₂, hy₂B, hy₂φ⟩ := mem_image.mp hb₂
          have hAf₂_ne : Af₂.Nonempty := ⟨x₂, mem_filter.mpr ⟨hx₂A, hx₂φ⟩⟩
          have hBf₂_ne : Bf₂.Nonempty := ⟨y₂, mem_filter.mpr ⟨hy₂B, hy₂φ⟩⟩
          obtain ⟨hAf2, hBf2⟩ := two_le_card_of_uniqueProdCount_eq_zero hAf₂_ne hBf₂_ne h0
          have hle := mUnit_ker_le_of_coset_pair φ
            (fun a ha ↦ (mem_filter.mp ha).2) (fun b hb ↦ (mem_filter.mp hb).2)
            hAf2 hBf2 (h0.le.trans (Nat.zero_le 1))
          have hcard : Af₂.card + Bf₂.card ≤ A.card + B.card :=
            Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
          exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))
    · -- Case 3: `|Ā| ≥ 2` and `|B̄| = 1`.
      have hBbar1 : Bbar.card = 1 := by omega
      obtain ⟨bbar, hbbar_eq⟩ := card_eq_one.mp hBbar1
      have hBφ : ∀ b ∈ B, φ b = bbar := fun b hb ↦
        mem_singleton.mp (hbbar_eq ▸ mem_image_of_mem φ hb)
      obtain ⟨a₁, ha₁, a₂, ha₂, hane⟩ :=
        one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hAbar2)
      let Af₁ := A.filter fun a ↦ φ a = a₁
      let Af₂ := A.filter fun a ↦ φ a = a₂
      have hrep_left : ∀ (a' : Q) (g : G), g ∈ (A.filter fun a ↦ φ a = a') * B →
          repCount (A.filter fun a ↦ φ a = a') B g = repCount A B g := by
        intro a' g hg
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
        refine le_antisymm (repCount_mono (filter_subset _ _) Subset.rfl _) ?_
        rw [repCount_eq_card_filter, repCount_eq_card_filter]
        refine card_le_card ?_
        rintro ⟨x, y⟩ hp
        rw [mem_filter, mem_product] at hp ⊢
        have hxφ : φ x = a' := by
          have h1 : φ x * bbar = a' * bbar := by
            calc
              φ x * bbar = φ x * φ y := by rw [hBφ y hp.1.2]
              _ = φ (x * y) := (map_mul φ x y).symm
              _ = φ (a * b) := by rw [hp.2]
              _ = φ a * φ b := map_mul φ a b
              _ = a' * bbar := by rw [(mem_filter.mp ha).2, hBφ b hb]
          exact mul_right_cancel h1
        exact ⟨⟨mem_filter.mpr ⟨hp.1.1, hxφ⟩, hp.1.2⟩, hp.2⟩
      have hzero_or : uniqueProdCount Af₁ B = 0 ∨ uniqueProdCount Af₂ B = 0 := by
        by_contra hboth
        push Not at hboth
        obtain ⟨g₁, hg₁⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.1)
        obtain ⟨g₂, hg₂⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.2)
        rw [mem_filter] at hg₁ hg₂
        have hφ₁ : φ g₁ = a₁ * bbar := by
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg₁.1
          rw [map_mul, (mem_filter.mp ha).2, hBφ b hb]
        have hφ₂ : φ g₂ = a₂ * bbar := by
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg₂.1
          rw [map_mul, (mem_filter.mp ha).2, hBφ b hb]
        have hgne : g₁ ≠ g₂ := fun heq ↦
          hane (mul_right_cancel (by rw [← hφ₁, ← hφ₂, heq]))
        have hg₁A : g₁ ∈ (A * B).filter fun g ↦ repCount A B g = 1 := by
          refine mem_filter.mpr ⟨mul_subset_mul (filter_subset _ _) Subset.rfl hg₁.1, ?_⟩
          rw [← hrep_left a₁ g₁ hg₁.1]
          exact hg₁.2
        have hg₂A : g₂ ∈ (A * B).filter fun g ↦ repCount A B g = 1 := by
          refine mem_filter.mpr ⟨mul_subset_mul (filter_subset _ _) Subset.rfl hg₂.1, ?_⟩
          rw [← hrep_left a₂ g₂ hg₂.1]
          exact hg₂.2
        have hcard2 : 2 ≤ uniqueProdCount A B :=
          one_lt_card.mpr ⟨g₁, hg₁A, g₂, hg₂A, hgne⟩
        omega
      rcases hzero_or with h0 | h0
      · obtain ⟨x₁, hx₁A, hx₁φ⟩ := mem_image.mp ha₁
        have hAf₁_ne : Af₁.Nonempty := ⟨x₁, mem_filter.mpr ⟨hx₁A, hx₁φ⟩⟩
        obtain ⟨hAf2, _⟩ := two_le_card_of_uniqueProdCount_eq_zero hAf₁_ne hBne h0
        have hle := mUnit_ker_le_of_coset_pair φ
          (fun a ha ↦ (mem_filter.mp ha).2) hBφ hAf2 hB2 (h0.le.trans (Nat.zero_le 1))
        have hcard : Af₁.card + B.card ≤ A.card + B.card :=
          Nat.add_le_add_right (card_filter_le _ _) _
        exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))
      · obtain ⟨x₂, hx₂A, hx₂φ⟩ := mem_image.mp ha₂
        have hAf₂_ne : Af₂.Nonempty := ⟨x₂, mem_filter.mpr ⟨hx₂A, hx₂φ⟩⟩
        obtain ⟨hAf2, _⟩ := two_le_card_of_uniqueProdCount_eq_zero hAf₂_ne hBne h0
        have hle := mUnit_ker_le_of_coset_pair φ
          (fun a ha ↦ (mem_filter.mp ha).2) hBφ hAf2 hB2 (h0.le.trans (Nat.zero_le 1))
        have hcard : Af₂.card + B.card ≤ A.card + B.card :=
          Nat.add_le_add_right (card_filter_le _ _) _
        exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))
  · have hAbar1 : Abar.card = 1 := by omega
    obtain ⟨abar, habar_eq⟩ := card_eq_one.mp hAbar1
    have hAφ : ∀ a ∈ A, φ a = abar := fun a ha ↦
      mem_singleton.mp (habar_eq ▸ mem_image_of_mem φ ha)
    by_cases hBbar2 : 2 ≤ Bbar.card
    · -- Case 2: `|Ā| = 1` and `|B̄| ≥ 2`.
      obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ :=
        one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hBbar2)
      let Bf₁ := B.filter fun b ↦ φ b = b₁
      let Bf₂ := B.filter fun b ↦ φ b = b₂
      have hrep_right : ∀ (b' : Q) (g : G), g ∈ A * (B.filter fun b ↦ φ b = b') →
          repCount A (B.filter fun b ↦ φ b = b') g = repCount A B g := by
        intro b' g hg
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
        refine le_antisymm (repCount_mono Subset.rfl (filter_subset _ _) _) ?_
        rw [repCount_eq_card_filter, repCount_eq_card_filter]
        refine card_le_card ?_
        rintro ⟨x, y⟩ hp
        rw [mem_filter, mem_product] at hp ⊢
        have hyφ : φ y = b' := by
          have h1 : abar * φ y = abar * b' := by
            calc
              abar * φ y = φ x * φ y := by rw [hAφ x hp.1.1]
              _ = φ (x * y) := (map_mul φ x y).symm
              _ = φ (a * b) := by rw [hp.2]
              _ = φ a * φ b := map_mul φ a b
              _ = abar * b' := by rw [hAφ a ha, (mem_filter.mp hb).2]
          exact mul_left_cancel h1
        exact ⟨⟨hp.1.1, mem_filter.mpr ⟨hp.1.2, hyφ⟩⟩, hp.2⟩
      have hzero_or : uniqueProdCount A Bf₁ = 0 ∨ uniqueProdCount A Bf₂ = 0 := by
        by_contra hboth
        push Not at hboth
        obtain ⟨g₁, hg₁⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.1)
        obtain ⟨g₂, hg₂⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.2)
        rw [mem_filter] at hg₁ hg₂
        have hφ₁ : φ g₁ = abar * b₁ := by
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg₁.1
          rw [map_mul, hAφ a ha, (mem_filter.mp hb).2]
        have hφ₂ : φ g₂ = abar * b₂ := by
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg₂.1
          rw [map_mul, hAφ a ha, (mem_filter.mp hb).2]
        have hgne : g₁ ≠ g₂ := fun heq ↦
          hbne (mul_left_cancel (by rw [← hφ₁, ← hφ₂, heq]))
        have hg₁A : g₁ ∈ (A * B).filter fun g ↦ repCount A B g = 1 := by
          refine mem_filter.mpr ⟨mul_subset_mul Subset.rfl (filter_subset _ _) hg₁.1, ?_⟩
          rw [← hrep_right b₁ g₁ hg₁.1]
          exact hg₁.2
        have hg₂A : g₂ ∈ (A * B).filter fun g ↦ repCount A B g = 1 := by
          refine mem_filter.mpr ⟨mul_subset_mul Subset.rfl (filter_subset _ _) hg₂.1, ?_⟩
          rw [← hrep_right b₂ g₂ hg₂.1]
          exact hg₂.2
        have hcard2 : 2 ≤ uniqueProdCount A B :=
          one_lt_card.mpr ⟨g₁, hg₁A, g₂, hg₂A, hgne⟩
        omega
      rcases hzero_or with h0 | h0
      · obtain ⟨y₁, hy₁B, hy₁φ⟩ := mem_image.mp hb₁
        have hBf₁_ne : Bf₁.Nonempty := ⟨y₁, mem_filter.mpr ⟨hy₁B, hy₁φ⟩⟩
        obtain ⟨_, hBf2⟩ := two_le_card_of_uniqueProdCount_eq_zero hAne hBf₁_ne h0
        have hle := mUnit_ker_le_of_coset_pair φ
          hAφ (fun b hb ↦ (mem_filter.mp hb).2) hA2 hBf2 (h0.le.trans (Nat.zero_le 1))
        have hcard : A.card + Bf₁.card ≤ A.card + B.card :=
          Nat.add_le_add_left (card_filter_le _ _) _
        exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))
      · obtain ⟨y₂, hy₂B, hy₂φ⟩ := mem_image.mp hb₂
        have hBf₂_ne : Bf₂.Nonempty := ⟨y₂, mem_filter.mpr ⟨hy₂B, hy₂φ⟩⟩
        obtain ⟨_, hBf2⟩ := two_le_card_of_uniqueProdCount_eq_zero hAne hBf₂_ne h0
        have hle := mUnit_ker_le_of_coset_pair φ
          hAφ (fun b hb ↦ (mem_filter.mp hb).2) hA2 hBf2 (h0.le.trans (Nat.zero_le 1))
        have hcard : A.card + Bf₂.card ≤ A.card + B.card :=
          Nat.add_le_add_left (card_filter_le _ _) _
        exact (min_le_left _ _).trans (hle.trans (by exact_mod_cast hcard))
    · -- Case 1: `|Ā| = 1` and `|B̄| = 1`.
      have hBbar1 : Bbar.card = 1 := by omega
      obtain ⟨bbar, hbbar_eq⟩ := card_eq_one.mp hBbar1
      have hBφ : ∀ b ∈ B, φ b = bbar := fun b hb ↦
        mem_singleton.mp (hbbar_eq ▸ mem_image_of_mem φ hb)
      exact (min_le_left _ _).trans (mUnit_ker_le_of_coset_pair φ hAφ hBφ hA2 hB2 hu)

end ExtensionDescent

/-! ### Finite `p`-group floors -/

section FinitePGroup

/-- A nontrivial finite `p`-group has a normal subgroup isomorphic to `Multiplicative (ZMod p)`. -/
private lemma exists_normal_zmod_of_isPGroup {p : ℕ} [Fact p.Prime] {P : Type u} [Group P]
    [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    ∃ (K : Subgroup P) (_ : K.Normal), Nonempty (K ≃* Multiplicative (ZMod p)) ∧
      Nat.card (P ⧸ K) < Nat.card P := by
  have : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨⟨c, hc⟩, hcne⟩ := exists_ne (1 : Subgroup.center P)
  have hc1 : c ≠ 1 := fun h ↦ hcne (Subtype.ext h)
  obtain ⟨r, hr⟩ := hP.exists_orderOf_eq_pow c
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    exact hc1 (orderOf_eq_one_iff.mp hr)
  let z : P := c ^ p ^ (r - 1)
  have hz_center : z ∈ Subgroup.center P := Subgroup.pow_mem (Subgroup.center P) hc _
  have hz_ord : orderOf z = p := by
    have hdvd : p ^ (r - 1) ∣ p ^ r := pow_dvd_pow p (Nat.sub_le r 1)
    rw [orderOf_pow' c (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), hr,
      Nat.gcd_eq_right hdvd, Nat.pow_div (Nat.sub_le r 1) (Fact.out : p.Prime).pos,
      show r - (r - 1) = 1 by omega, pow_one]
  let K : Subgroup P := Subgroup.zpowers z
  have hKnorm : K.Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz_center)
  have hKcard : Nat.card K = p := by
    rw [Nat.card_zpowers, hz_ord]
  have hz_gen : ∀ x : K, x ∈ Subgroup.zpowers (⟨z, Subgroup.mem_zpowers z⟩ : K) := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    exact ⟨k, Subtype.ext (by simp)⟩
  have eK : K ≃* Multiplicative (ZMod p) :=
    (zmodMulEquivOfGenerator hz_gen hKcard).symm
  have hlt : Nat.card (P ⧸ K) < Nat.card P := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have hq_pos : 0 < Nat.card (P ⧸ K) := Nat.card_pos
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rw [hmul, hKcard]
    nlinarith
  exact ⟨K, hKnorm, ⟨eK⟩, hlt⟩

/-- In a trivial (subsingleton) group, `m2 G 2 = ⊤`. -/
private lemma m2_two_eq_top_of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    Collision.m2 G 2 = ⊤ := by
  by_contra hne
  obtain ⟨A, B, hAB⟩ := m2_ne_top_iff.mp hne
  have h0 := hAB.uniqueProdCount_eq_zero le_rfl
  obtain ⟨hA2, _⟩ := two_le_card_of_uniqueProdCount_eq_zero hAB.1 hAB.2.1 h0
  obtain ⟨a₁, _, a₂, _, hne⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hA2)
  exact hne (Subsingleton.elim a₁ a₂)

/-- In a trivial (subsingleton) group, `mUnit G = ⊤`. -/
private lemma mUnit_eq_top_of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    Collision.mUnit G = ⊤ := by
  by_contra hne
  obtain ⟨A, _, hA2, _, _⟩ := mUnit_ne_top_iff.mp hne
  obtain ⟨a₁, _, a₂, _, hne⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hA2)
  exact hne (Subsingleton.elim a₁ a₂)

/-- **Finite `p`-group floor for `m2`**: for every prime `p` and every finite `p`-group `P`,
`m2 (Multiplicative (ZMod p)) 2 ≤ m2 P 2`. -/
theorem m2_zmod_le_of_isPGroup {p : ℕ} [Fact p.Prime] {P : Type u} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    Collision.m2 (Multiplicative (ZMod p)) 2 ≤ Collision.m2 P 2 := by
  suffices h : ∀ n : ℕ, ∀ (P : Type u) [Group P] [Finite P], Nat.card P = n → IsPGroup p P →
      Collision.m2 (Multiplicative (ZMod p)) 2 ≤ Collision.m2 P 2 from h (Nat.card P) P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcard hP
    by_cases hsub : Subsingleton P
    · rw [m2_two_eq_top_of_subsingleton (G := P)]
      exact le_top
    · have : Nontrivial P := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨K, hKnorm, ⟨eK⟩, hlt⟩ := exists_normal_zmod_of_isPGroup hP
      have hdesc := min_m2_le_of_hom (QuotientGroup.mk' K) le_rfl
      have hker_eq : m2 (QuotientGroup.mk' K).ker 2 = m2 (Multiplicative (ZMod p)) 2 := by
        have eker : (QuotientGroup.mk' K).ker ≃* K :=
          MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
        exact m2_eq_of_mulEquiv (eker.trans eK) 2
      have hQ : m2 (Multiplicative (ZMod p)) 2 ≤ m2 (P ⧸ K) 2 :=
        ih (Nat.card (P ⧸ K)) (hcard ▸ hlt) (P ⧸ K) rfl (hP.to_quotient K)
      rw [hker_eq] at hdesc
      exact (le_min le_rfl hQ).trans hdesc

/-- **Finite `p`-group floor for `mUnit`**: for every prime `p` and every finite `p`-group `P`,
`mUnit (Multiplicative (ZMod p)) ≤ mUnit P`. -/
theorem mUnit_zmod_le_of_isPGroup {p : ℕ} [Fact p.Prime] {P : Type u} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    Collision.mUnit (Multiplicative (ZMod p)) ≤ Collision.mUnit P := by
  suffices h : ∀ n : ℕ, ∀ (P : Type u) [Group P] [Finite P], Nat.card P = n → IsPGroup p P →
      Collision.mUnit (Multiplicative (ZMod p)) ≤ Collision.mUnit P from h (Nat.card P) P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcard hP
    by_cases hsub : Subsingleton P
    · rw [mUnit_eq_top_of_subsingleton (G := P)]
      exact le_top
    · have : Nontrivial P := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨K, hKnorm, ⟨eK⟩, hlt⟩ := exists_normal_zmod_of_isPGroup hP
      have hdesc := min_mUnit_le_of_hom (QuotientGroup.mk' K)
      have hker_eq : mUnit (QuotientGroup.mk' K).ker = mUnit (Multiplicative (ZMod p)) := by
        have eker : (QuotientGroup.mk' K).ker ≃* K :=
          MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
        exact mUnit_eq_of_mulEquiv (eker.trans eK)
      have hQ : mUnit (Multiplicative (ZMod p)) ≤ mUnit (P ⧸ K) :=
        ih (Nat.card (P ⧸ K)) (hcard ▸ hlt) (P ⧸ K) rfl (hP.to_quotient K)
      rw [hker_eq] at hdesc
      exact (le_min le_rfl hQ).trans hdesc

end FinitePGroup

/-! ### Residual `p`-group floors -/

section ResiduallyPGroup

variable {G : Type u} [Group G]

/-- In a residually-(finite `p`-group), any finite set of nontrivial elements can be separated from
the identity simultaneously by a single normal subgroup of finite `p`-power index. -/
private lemma exists_normal_pQuotient_disjoint {p : ℕ}
    (hG : IsResiduallyPGroup p G) (D : Finset G) (h1 : (1 : G) ∉ D) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N) ∧
      ∀ d ∈ D, d ∉ N := by
  classical
  induction D using Finset.induction with
  | empty =>
    refine ⟨⊤, inferInstance, inferInstance, ?_, by simp⟩
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (⊤ : Subgroup G) x
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    exact (QuotientGroup.eq_one_iff (N := (⊤ : Subgroup G)) g).mpr trivial
  | @insert d D hd ih =>
    have hd1 : d ≠ 1 := fun heq ↦ h1 (heq ▸ mem_insert_self d D)
    have h1D : (1 : G) ∉ D := fun h ↦ h1 (mem_insert_of_mem h)
    obtain ⟨N₁, hN₁, hFin₁, hP₁, hsep₁⟩ := ih h1D
    obtain ⟨N₂, hN₂, hFin₂, hP₂, hsep₂⟩ := hG d hd1
    let N : Subgroup G := N₁ ⊓ N₂
    let ψ : G →* (G ⧸ N₁) × (G ⧸ N₂) :=
      MonoidHom.prod (QuotientGroup.mk' N₁) (QuotientGroup.mk' N₂)
    have hker : ψ.ker = N := by
      ext g
      simp [ψ, N, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    let ι : G ⧸ N →* (G ⧸ N₁) × (G ⧸ N₂) :=
      QuotientGroup.lift N ψ (fun g hg ↦ by rw [← hker] at hg; exact hg)
    have hι_inj : Function.Injective ι := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hg : g ∈ N := by
        rw [← hker, MonoidHom.mem_ker]
        exact hq
      exact (QuotientGroup.eq_one_iff g).mpr hg
    have hFinP : Finite ((G ⧸ N₁) × (G ⧸ N₂)) := inferInstance
    have hFinN : Finite (G ⧸ N) := Finite.of_injective ι hι_inj
    have hPP : IsPGroup p ((G ⧸ N₁) × (G ⧸ N₂)) := by
      rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := hP₁ x
      obtain ⟨b, hb⟩ := hP₂ y
      refine ⟨max a b, ?_⟩
      change (x ^ p ^ max a b, y ^ p ^ max a b) = (1, 1)
      refine Prod.ext ?_ ?_
      · dsimp only
        have hdvd : p ^ a ∣ p ^ max a b := pow_dvd_pow p (le_max_left a b)
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul, ha, one_pow]
      · dsimp only
        have hdvd : p ^ b ∣ p ^ max a b := pow_dvd_pow p (le_max_right a b)
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul, hb, one_pow]
    refine ⟨N, inferInstance, hFinN, hPP.of_injective ι hι_inj, fun x hx ↦ ?_⟩
    rcases mem_insert.mp hx with rfl | hxD
    · exact fun h ↦ hsep₂ h.2
    · exact fun h ↦ hsep₁ x hxD h.1

/-- Separating a finite set `S ⊆ G` by a finite `p`-group quotient. -/
private lemma exists_pQuotient_injOn {p : ℕ}
    (hG : IsResiduallyPGroup p G) (S : Finset G) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N) ∧
      Set.InjOn (QuotientGroup.mk' N) S := by
  classical
  let D : Finset G := ((S ×ˢ S).filter fun q ↦ q.1 ≠ q.2).image fun q ↦ q.1⁻¹ * q.2
  have h1D : (1 : G) ∉ D := by
    intro hmem
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := mem_image.mp hmem
    have hne : x ≠ y := (mem_filter.mp hxy).2
    exact hne (inv_mul_eq_one.mp heq)
  obtain ⟨N, hN, hFin, hP, hsep⟩ := exists_normal_pQuotient_disjoint hG D h1D
  refine ⟨N, hN, hFin, hP, fun x hx y hy heq ↦ ?_⟩
  by_contra hne
  have hmemD : x⁻¹ * y ∈ D :=
    mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
  have hmemN : x⁻¹ * y ∈ N := by
    have : QuotientGroup.mk' N (x⁻¹ * y) = 1 := by
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp this
  exact hsep (x⁻¹ * y) hmemD hmemN

/-- If `π : G →* Q` is injective on `A ∪ B ∪ (A * B)`, then `π` preserves `repCount` on `A * B`. -/
private lemma repCount_image_eq_of_injOn {Q : Type v} [Group Q] [DecidableEq G] [DecidableEq Q]
    (π : G →* Q) {A B : Finset G} (hinj : Set.InjOn π (A ∪ B ∪ A * B : Finset G))
    {g : G} (hg : g ∈ A * B) :
    repCount (A.image π) (B.image π) (π g) = repCount A B g := by
  classical
  rw [repCount_eq_card_filter, repCount_eq_card_filter]
  symm
  refine card_bij (fun p _ ↦ (π p.1, π p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨mem_image_of_mem π hp.1.1, mem_image_of_mem π hp.1.2⟩, by rw [← map_mul, hp.2]⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rw [mem_filter, mem_product] at hp₁ hp₂
    rw [Prod.mk.injEq] at heq
    have ha₁ : a₁ ∈ (A ∪ B ∪ A * B : Finset G) := by simp [hp₁.1.1]
    have ha₂ : a₂ ∈ (A ∪ B ∪ A * B : Finset G) := by simp [hp₂.1.1]
    have hb₁ : b₁ ∈ (A ∪ B ∪ A * B : Finset G) := by simp [hp₁.1.2]
    have hb₂ : b₂ ∈ (A ∪ B ∪ A * B : Finset G) := by simp [hp₂.1.2]
    exact Prod.ext (hinj ha₁ ha₂ heq.1) (hinj hb₁ hb₂ heq.2)
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp.1.1
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp.1.2
    have hab : a * b ∈ (A ∪ B ∪ A * B : Finset G) := by simp [mul_mem_mul ha hb]
    have hgS : g ∈ (A ∪ B ∪ A * B : Finset G) := by simp [hg]
    have heq : a * b = g := hinj hab hgS (by rw [map_mul]; exact hp.2)
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, heq⟩, rfl⟩

/-- **Residual `p`-group floor for `m2`**: for every prime `p` and every residually-(finite
`p`-group) `G`, `m2 (Multiplicative (ZMod p)) 2 ≤ m2 G 2`. -/
theorem m2_zmod_le_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime]
    (hG : IsResiduallyPGroup p G) :
    Collision.m2 (Multiplicative (ZMod p)) 2 ≤ Collision.m2 G 2 := by
  classical
  refine le_sInf ?_
  rintro n ⟨A, B, hAB, rfl⟩
  obtain ⟨N, hN, hFin, hP, hinj⟩ := exists_pQuotient_injOn hG (A ∪ B ∪ A * B)
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)
  let π := QuotientGroup.mk' N
  have hQ : HasMinMult (A.image π) (B.image π) 2 := by
    refine ⟨hAB.1.image π, hAB.2.1.image π, fun q hq ↦ ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp (by convert hq)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    rw [← map_mul, repCount_image_eq_of_injOn π hinj (mul_mem_mul ha hb)]
    exact hAB.2.2 (a * b) (by convert mul_mem_mul ha hb)
  have h1 : m2 (Multiplicative (ZMod p)) 2 ≤ m2 (G ⧸ N) 2 := m2_zmod_le_of_isPGroup hP
  have h2 : m2 (G ⧸ N) 2 ≤ (((A.image π).card + (B.image π).card : ℕ) : ℕ∞) :=
    m2_le_of_hasMinMult hQ
  have hcard : (A.image π).card + (B.image π).card ≤ A.card + B.card :=
    Nat.add_le_add card_image_le card_image_le
  exact h1.trans (h2.trans (by exact_mod_cast hcard))

/-- **Residual `p`-group floor for `mUnit`**: for every prime `p` and every residually-(finite
`p`-group) `G`, `mUnit (Multiplicative (ZMod p)) ≤ mUnit G`. -/
theorem mUnit_zmod_le_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime]
    (hG : IsResiduallyPGroup p G) :
    Collision.mUnit (Multiplicative (ZMod p)) ≤ Collision.mUnit G := by
  classical
  refine le_sInf ?_
  rintro n ⟨A, B, hA2, hB2, hu, rfl⟩
  obtain ⟨N, hN, hFin, hP, hinj⟩ := exists_pQuotient_injOn hG (A ∪ B ∪ A * B)
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)
  let π := QuotientGroup.mk' N
  have hinjA : Set.InjOn π A := hinj.mono (by intro x hx; simp [hx])
  have hinjB : Set.InjOn π B := hinj.mono (by intro x hx; simp [hx])
  have hAcard : (A.image π).card = A.card := card_image_of_injOn hinjA
  have hBcard : (B.image π).card = B.card := card_image_of_injOn hinjB
  have huQ : uniqueProdCount (A.image π) (B.image π) = uniqueProdCount A B := by
    unfold uniqueProdCount
    convert_to ((A.image π * B.image π).filter
        fun q ↦ repCount (A.image π) (B.image π) q = 1).card =
        ((A * B).filter fun g ↦ repCount A B g = 1).card
    symm
    refine card_bij (fun g _ ↦ π g) ?_ ?_ ?_
    · intro g hg
      rw [mem_filter] at hg ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg.1
      refine ⟨?_, ?_⟩
      · rw [map_mul]
        exact mul_mem_mul (mem_image_of_mem π ha) (mem_image_of_mem π hb)
      · rw [repCount_image_eq_of_injOn π hinj (mul_mem_mul ha hb)]
        exact hg.2
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1S : g₁ ∈ (A ∪ B ∪ A * B : Finset G) := by simp [(mem_filter.mp hg₁).1]
      have h2S : g₂ ∈ (A ∪ B ∪ A * B : Finset G) := by simp [(mem_filter.mp hg₂).1]
      exact hinj h1S h2S heq
    · intro q hq
      rw [mem_filter] at hq
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hq.1
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      refine ⟨a * b, mem_filter.mpr ⟨mul_mem_mul ha hb, ?_⟩, map_mul π a b⟩
      have hrc : repCount (A.image π) (B.image π) (π (a * b)) = 1 := by
        rw [map_mul]
        exact hq.2
      rwa [repCount_image_eq_of_injOn π hinj (mul_mem_mul ha hb)] at hrc
  have h1 : mUnit (Multiplicative (ZMod p)) ≤ mUnit (G ⧸ N) := mUnit_zmod_le_of_isPGroup hP
  have h2 : mUnit (G ⧸ N) ≤ (((A.image π).card + (B.image π).card : ℕ) : ℕ∞) :=
    mUnit_le (hAcard ▸ hA2) (hBcard ▸ hB2) (huQ ▸ hu)
  rw [hAcard, hBcard] at h2
  exact h1.trans h2

end ResiduallyPGroup

end Spectrum.Proof
end
