module

public import Order.Kappa.Promislow

/-!
# Asymmetric 12 × 12 non-UP witness for Promislow's group

This isolated data module certifies an asymmetric `12 × 12` pair `(A, B)` in `PromislowGroup`
satisfying `HasMinMult A B 2` via an explicit partner table `mate` checked in the faithful affine
model `Aff3`. This yields:

* `Kappa.m2_promislow_two_le`: `m2 PromislowGroup 2 ≤ 24` (strictly below `2 * m1 P 2 = 28`).
* `Kappa.collisionCapacity_promislow`: `collisionCapacity PromislowGroup = 2`.
-/

@[expose] public section

namespace Kappa

open Collision Finset KappaLaws
open scoped Pointwise

namespace PromislowWitness

/-- The 12 normal-form coordinates `(i, j, k, r)` for the left factor `A`. -/
def coordsA : Fin 12 → ℤ × ℤ × ℤ × Fin 4
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 0, 1)
  | 2 => (0, -1, 0, 2)
  | 3 => (0, 1, 0, 0)
  | 4 => (-1, 0, 0, 3)
  | 5 => (1, 0, 0, 2)
  | 6 => (0, -1, 0, 1)
  | 7 => (0, 0, -1, 1)
  | 8 => (-1, -1, -1, 1)
  | 9 => (0, -1, 0, 3)
  | 10 => (1, 0, 1, 0)
  | 11 => (0, 1, 1, 0)

/-- The 12 normal-form coordinates `(i, j, k, r)` for the right factor `B`. -/
def coordsB : Fin 12 → ℤ × ℤ × ℤ × Fin 4
  | 0 => (0, 0, 0, 0)
  | 1 => (-1, 0, 0, 1)
  | 2 => (0, 1, -1, 3)
  | 3 => (-1, 0, -1, 3)
  | 4 => (0, -1, 0, 0)
  | 5 => (1, -1, 0, 2)
  | 6 => (0, 0, -1, 1)
  | 7 => (-1, -1, 0, 1)
  | 8 => (-1, -1, -1, 1)
  | 9 => (0, -2, 0, 2)
  | 10 => (0, 0, -1, 0)
  | 11 => (-1, -1, -1, 0)

/-- Evaluate normal-form coordinates into `PromislowGroup`. -/
def evalP (c : ℤ × ℤ × ℤ × Fin 4) : PromislowGroup :=
  pNormal c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Evaluate normal-form coordinates directly into `Aff3`. -/
def evalAff (c : ℤ × ℤ × ℤ × Fin 4) : Aff3 :=
  match c.2.2.2 with
  | 0 => ⟨0, 2 * c.1, 2 * c.2.1, -2 * c.2.2.1⟩
  | 1 => ⟨1, 2 * c.1 + 1, 2 * c.2.1 + 1, -2 * c.2.2.1⟩
  | 2 => ⟨2, 2 * c.1, 2 * c.2.1 + 1, -2 * c.2.2.1 + 1⟩
  | 3 => ⟨3, 2 * c.1 + 1, 2 * c.2.1, -2 * c.2.2.1 - 1⟩

lemma promislowToAff_evalP (c : ℤ × ℤ × ℤ × Fin 4) :
    promislowToAff (evalP c) = evalAff c :=
  promislowToAff_pNormal c.1 c.2.1 c.2.2.1 c.2.2.2

/-- The 12 elements of `A` in `Aff3`. -/
def affA (i : Fin 12) : Aff3 := evalAff (coordsA i)

/-- The 12 elements of `B` in `Aff3`. -/
def affB (j : Fin 12) : Aff3 := evalAff (coordsB j)

/-- Explicit partner table mapping each `(i, j)` to a distinct `(i', j')` with the same product. -/
def mateRow : Fin 12 → Array (Fin 12 × Fin 12)
  | 0 => #[(1, 1), (2, 2), (4, 11), (4, 10), (6, 1), (5, 4),
           (7, 0), (8, 10), (8, 0), (2, 4), (7, 1), (8, 1)]
  | 1 => #[(6, 4), (3, 4), (9, 7), (4, 7), (5, 2), (10, 2),
           (10, 0), (3, 0), (11, 0), (11, 2), (10, 1), (11, 1)]
  | 2 => #[(3, 9), (8, 5), (3, 7), (6, 0), (8, 2), (4, 2),
           (4, 0), (9, 10), (9, 0), (9, 2), (4, 1), (6, 2)]
  | 3 => #[(7, 8), (4, 9), (7, 9), (8, 9), (4, 3), (5, 0),
           (7, 4), (11, 8), (8, 4), (2, 0), (7, 7), (8, 7)]
  | 4 => #[(2, 6), (6, 3), (2, 5), (5, 5), (11, 3), (8, 11),
           (8, 3), (1, 3), (7, 3), (7, 11), (0, 3), (0, 2)]
  | 5 => #[(3, 5), (7, 5), (11, 6), (10, 6), (7, 2), (6, 7),
           (6, 9), (9, 11), (6, 5), (9, 3), (11, 5), (10, 5)]
  | 6 => #[(10, 8), (8, 6), (9, 1), (11, 9), (7, 10), (5, 8),
           (10, 4), (0, 0), (11, 4), (5, 6), (10, 7), (11, 7)]
  | 7 => #[(0, 6), (0, 10), (9, 8), (4, 8), (3, 6), (5, 1),
           (10, 10), (3, 10), (11, 10), (3, 2), (9, 9), (3, 1)]
  | 8 => #[(0, 8), (0, 11), (9, 6), (4, 6), (3, 8), (2, 1),
           (10, 11), (3, 11), (11, 11), (3, 3), (9, 5), (4, 5)]
  | 9 => #[(2, 8), (10, 9), (2, 9), (5, 9), (10, 3), (0, 7),
           (0, 9), (1, 2), (0, 5), (1, 0), (2, 7), (5, 7)]
  | 10 => #[(1, 6), (1, 10), (1, 5), (9, 4), (6, 6), (5, 11),
            (5, 3), (6, 10), (2, 3), (2, 11), (7, 6), (0, 4)]
  | 11 => #[(1, 8), (1, 11), (1, 9), (4, 4), (6, 8), (5, 10),
            (1, 4), (6, 11), (0, 1), (2, 10), (1, 7), (8, 8)]

/-- Partner of `(i, j)` in the `12 × 12` witness. -/
def mate (i j : Fin 12) : Fin 12 × Fin 12 :=
  (mateRow i).getD j.val (0, 0)

lemma affA_injective : Function.Injective affA := by
  decide

lemma affB_injective : Function.Injective affB := by
  decide

lemma mate_ne (i j : Fin 12) : mate i j ≠ (i, j) := by
  decide +revert

lemma mate_mul (i j : Fin 12) :
    affA i * affB j = affA (mate i j).1 * affB (mate i j).2 := by
  decide +revert

open scoped Classical in
/-- The `12 × 12` witness left factor `A ⊆ PromislowGroup`. -/
noncomputable def witnessA : Finset PromislowGroup :=
  univ.image fun i : Fin 12 ↦ evalP (coordsA i)

open scoped Classical in
/-- The `12 × 12` witness right factor `B ⊆ PromislowGroup`. -/
noncomputable def witnessB : Finset PromislowGroup :=
  univ.image fun j : Fin 12 ↦ evalP (coordsB j)

open scoped Classical in
lemma hasMinMult_witness : HasMinMult witnessA witnessB 2 := by
  have hAne : witnessA.Nonempty :=
    ⟨evalP (coordsA 0),
      mem_image_of_mem (fun i : Fin 12 ↦ evalP (coordsA i)) (mem_univ (0 : Fin 12))⟩
  have hBne : witnessB.Nonempty :=
    ⟨evalP (coordsB 0),
      mem_image_of_mem (fun j : Fin 12 ↦ evalP (coordsB j)) (mem_univ (0 : Fin 12))⟩
  refine ⟨hAne, hBne, fun g hg ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨j, -, rfl⟩ := mem_image.mp hb
  let p₁ : PromislowGroup × PromislowGroup := (evalP (coordsA i), evalP (coordsB j))
  let p₂ : PromislowGroup × PromislowGroup :=
    (evalP (coordsA (mate i j).1), evalP (coordsB (mate i j).2))
  have hprod : p₂.1 * p₂.2 = p₁.1 * p₁.2 := by
    apply promislowToAff_injective
    rw [map_mul, map_mul, promislowToAff_evalP, promislowToAff_evalP,
      promislowToAff_evalP, promislowToAff_evalP]
    exact (mate_mul i j).symm
  have hne : p₂ ≠ p₁ := by
    intro heq
    have h1 : evalP (coordsA (mate i j).1) = evalP (coordsA i) := congrArg Prod.fst heq
    have h2 : evalP (coordsB (mate i j).2) = evalP (coordsB j) := congrArg Prod.snd heq
    have hi : (mate i j).1 = i := by
      apply affA_injective
      change evalAff (coordsA (mate i j).1) = evalAff (coordsA i)
      rw [← promislowToAff_evalP, ← promislowToAff_evalP, h1]
    have hj : (mate i j).2 = j := by
      apply affB_injective
      change evalAff (coordsB (mate i j).2) = evalAff (coordsB j)
      rw [← promislowToAff_evalP, ← promislowToAff_evalP, h2]
    exact mate_ne i j (Prod.ext hi hj)
  have hm₁ : p₁ ∈ (witnessA ×ˢ witnessB).filter fun p ↦ p.1 * p.2 = p₁.1 * p₁.2 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),
      mem_image_of_mem _ (mem_univ j)⟩, rfl⟩
  have hm₂ : p₂ ∈ (witnessA ×ˢ witnessB).filter fun p ↦ p.1 * p.2 = p₁.1 * p₁.2 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ (mate i j).1),
      mem_image_of_mem _ (mem_univ (mate i j).2)⟩, hprod⟩
  rw [repCount_eq_card_filter]
  exact one_lt_card.mpr ⟨p₂, hm₂, p₁, hm₁, hne⟩

end PromislowWitness

open scoped Classical in
/-- Asymmetric non-UP witness upper bound `m2 P 2 ≤ 24` (strictly below `2 * m1 P 2 = 28`). -/
theorem m2_promislow_two_le : m2 PromislowGroup 2 ≤ 24 := by
  have hle := m2_le_of_hasMinMult PromislowWitness.hasMinMult_witness
  have hA : PromislowWitness.witnessA.card ≤ 12 := by
    unfold PromislowWitness.witnessA
    exact card_image_le.trans (by simp)
  have hB : PromislowWitness.witnessB.card ≤ 12 := by
    unfold PromislowWitness.witnessB
    exact card_image_le.trans (by simp)
  refine hle.trans ?_
  have hsum : PromislowWitness.witnessA.card + PromislowWitness.witnessB.card ≤ 24 := by omega
  exact_mod_cast hsum

/-- **Exact capacity of Promislow's group**: `collisionCapacity PromislowGroup = 2`. -/
theorem collisionCapacity_promislow : collisionCapacity PromislowGroup = 2 := by
  refine le_antisymm collisionCapacity_promislow_le ?_
  exact le_sSup ⟨2, rfl, m2_ne_top_iff.mpr ⟨_, _, PromislowWitness.hasMinMult_witness⟩⟩

end Kappa
