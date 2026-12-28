/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.T4UP.CommFamily
public import Order.SmallCancellation.T4UP.PosNonUP
public import Order.SmallCancellation.T4UP.PosPieces
public import Order.SmallCancellation.T4UP.StarGraph
public import Order.SmallCancellation.Ivanov.Proved
public import Order.SmallCancellation.T4UP.Statement

/-!
# Classical `C'(λ)-T(4)` Small Cancellation Groups without Unique Products

This module exports the five main declarations in `namespace T4UP.Proved`:
`satisfiesT4_of_starGraph_bipartite`, `posT4Rels_smallCancellation_and_t4`,
`posT4Group_not_uniqueProds_and_abelianization`, `cPrime_t4_torsionFree_not_uniqueProds`, and
`commT4Group_h1Z2_cPrime_t4_not_uniqueProds`, together with standalone commutator results and
reductions parameterized by the `C'(1/8)` torsion theorem.
-/

@[expose] public section

namespace T4UP.Proved

open Classify Ivanov SignLaw

/-! ### Star-graph criterion and positive `T(4)` family -/

/-- If the simple Whitehead (star) graph `StarAdj R` is `2`-colorable, then `SatisfiesT R 4`
holds; in particular, every positive presentation satisfies `SatisfiesT R 4`. -/
lemma satisfiesT4_of_starGraph_bipartite {n : ℕ} (R : List (Word n)) :
    ((∃ c : Fin n × Bool → Bool, ∀ x y, StarAdj R x y → c x ≠ c y) →
      SatisfiesT R 4) ∧
    (IsPositiveRels R → SatisfiesT R 4) := by
  exact T4UP.Proof.satisfiesT4_of_starGraph_bipartite_proved R

/-- Small cancellation (`C'(λ)`, `C(p)`, `T(4)`), relator length `m(m + 2)`, `NoProperPower`, and
uniform piece-length bound `≤ 4m - 4` for `posT4Rels m`. -/
theorem posT4Rels_smallCancellation_and_t4 :
    (∀ m : ℕ, 1 ≤ m → IsPositiveRels (posT4Rels m) ∧ SatisfiesT (posT4Rels m) 4) ∧
    (∀ m : ℕ, 3 ≤ m →
      (posT4Rel1 m).length = m * (m + 2) ∧
      (posT4Rel2 m).length = m * (m + 2) ∧
      NoProperPower (posT4Rels m) ∧
      (∀ p : Word 2, IsPiece (posT4Rels m) p → p.length ≤ 4 * m - 4) ∧
      (∀ lam : ℚ, 4 * ((m : ℚ) - 1) < lam * ((m : ℚ) * ((m : ℚ) + 2)) →
        SatisfiesCPrime (posT4Rels m) lam) ∧
      (13 ≤ m → SatisfiesCPrime (posT4Rels m) (1 / 4)) ∧
      (21 ≤ m → SatisfiesCPrime (posT4Rels m) (1 / 6)) ∧
      (29 ≤ m → SatisfiesCPrime (posT4Rels m) (1 / 8)) ∧
      (∀ p : ℕ, 4 * (m - 1) * (p - 1) < m * (m + 2) → SatisfiesC (posT4Rels m) p)) := by
  exact T4UP.Proof.posT4Rels_smallCancellation_and_t4_proved

/-- Unconditional failure of `UniqueProds`, `Collision.Diffuse`, and `Collision.IsLeftOrderable`,
exact Smith normal form of `Abelianization (PosT4Group m)` of order `m²(m + 2)`, and pairwise
non-isomorphism for distinct `m ≥ 1`. -/
theorem posT4Group_not_uniqueProds_and_abelianization :
    (∀ m : ℕ, 1 ≤ m →
      ¬ UniqueProds (PosT4Group m) ∧
      ¬ Collision.Diffuse (PosT4Group m) ∧
      ¬ Collision.IsLeftOrderable (PosT4Group m) ∧
      (Odd m →
        Nonempty (Abelianization (PosT4Group m) ≃*
          Multiplicative (ZMod m × ZMod (m * (m + 2))))) ∧
      (Even m →
        Nonempty (Abelianization (PosT4Group m) ≃*
          Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 2))))) ∧
      Finite (Abelianization (PosT4Group m)) ∧
      Nat.card (Abelianization (PosT4Group m)) = m ^ 2 * (m + 2)) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≠ m₂ →
      IsEmpty (PosT4Group m₁ ≃* PosT4Group m₂)) ∧
    Nonempty (Abelianization PosT4Group13 ≃* Multiplicative (ZMod 13 × ZMod 195)) ∧
    Nonempty (Abelianization PosT4Group21 ≃* Multiplicative (ZMod 21 × ZMod 483)) ∧
    Nonempty (Abelianization PosT4Group29 ≃* Multiplicative (ZMod 29 × ZMod 899)) := by
  exact T4UP.Proof.posT4Group_not_uniqueProds_and_abelianization_proved

/-! ### Intermediate commutator results and parameterized reductions -/

/-- Unconditional `T(4)`, `H₁ ≃ ℤ²`, and failure of `UniqueProds`, `Collision.Diffuse`, and
`Collision.IsLeftOrderable` for `CommT4Group m` (`m ≥ 1`), plus the instances `m = 21, 29`. -/
theorem commT4Group_t4_h1Z2_not_uniqueProds :
    (∀ m : ℕ, 1 ≤ m →
      SatisfiesT (commT4Rels m) 4 ∧
      Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
      ¬ UniqueProds (CommT4Group m) ∧
      ¬ Collision.Diffuse (CommT4Group m) ∧
      ¬ Collision.IsLeftOrderable (CommT4Group m)) ∧
    Nonempty (Abelianization CommT4Group21 ≃* Multiplicative (ℤ × ℤ)) ∧
    Nonempty (Abelianization CommT4Group29 ≃* Multiplicative (ℤ × ℤ)) := by
  refine ⟨fun m hm ↦ ?_, ⟨T4UP.Proof.commT4AbEquiv 21⟩, ⟨T4UP.Proof.commT4AbEquiv 29⟩⟩
  obtain ⟨hUP, hD, hLO⟩ := T4UP.Proof.commT4Group_not_up m hm
  exact ⟨T4UP.Proof.commT4Rels_satisfiesT4 m, ⟨T4UP.Proof.commT4AbEquiv m⟩, hUP, hD, hLO⟩

/-- Unconditional small cancellation (`C'(λ)`), relator length `4m(m + 2)`, `NoProperPower`, and
uniform piece-length bound `≤ 16m - 15` for `commT4Rels m` (`m ≥ 3`). -/
theorem commT4Rels_smallCancellation (m : ℕ) (hm : 3 ≤ m) :
    (commT4Rel1 m).length = 4 * m * (m + 2) ∧
    (commT4Rel2 m).length = 4 * m * (m + 2) ∧
    NoProperPower (commT4Rels m) ∧
    (∀ p : Word 2, IsPiece (commT4Rels m) p → p.length ≤ 16 * m - 15) ∧
    (∀ lam : ℚ, ((16 * m - 15 : ℕ) : ℚ) < lam * ((4 * m * (m + 2) : ℕ) : ℚ) →
      SatisfiesCPrime (commT4Rels m) lam) ∧
    (13 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 4)) ∧
    (21 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 6)) ∧
    (29 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 8)) := by
  exact T4UP.Proof.commT4Rels_smallCancellation m hm

/-- Exact reduction of `cPrime_t4_torsionFree_not_uniqueProds` to the `C'(1/8)` torsion theorem. -/
theorem cPrime_t4_torsionFree_not_uniqueProds_of_torsion
    (htors : ∀ (R : List (Word 2)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 29 ≤ m →
      IsMulTorsionFree (PosT4Group m) ∧
      ¬ UniqueProds (PosT4Group m) ∧
      ¬ Collision.Diffuse (PosT4Group m) ∧
      ¬ Collision.IsLeftOrderable (PosT4Group m)) ∧
    (∀ (lam : ℚ) (p : ℕ), 0 < lam →
      ∃ m : ℕ,
        IsPositiveRels (posT4Rels m) ∧
        SatisfiesCPrime (posT4Rels m) lam ∧
        SatisfiesC (posT4Rels m) p ∧
        SatisfiesT (posT4Rels m) 4 ∧
        NoProperPower (posT4Rels m) ∧
        IsMulTorsionFree (PosT4Group m) ∧
        ¬ UniqueProds (PosT4Group m)) := by
  exact T4UP.Proof.cPrime_t4_torsionFree_not_uniqueProds_of_torsion htors

/-- Exact reduction of `commT4Group_h1Z2_cPrime_t4_not_uniqueProds` to the `C'(1/8)` torsion
theorem. -/
theorem commT4Group_h1Z2_cPrime_t4_not_uniqueProds_of_torsion
    (htors : ∀ (R : List (Word 2)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 1 ≤ m →
      SatisfiesT (commT4Rels m) 4 ∧
      Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
      ¬ UniqueProds (CommT4Group m) ∧
      ¬ Collision.Diffuse (CommT4Group m) ∧
      ¬ Collision.IsLeftOrderable (CommT4Group m)) ∧
    (∀ m : ℕ, 3 ≤ m →
      (commT4Rel1 m).length = 4 * m * (m + 2) ∧
      (commT4Rel2 m).length = 4 * m * (m + 2) ∧
      NoProperPower (commT4Rels m) ∧
      (∀ p : Word 2, IsPiece (commT4Rels m) p → p.length ≤ 16 * m - 15) ∧
      (∀ lam : ℚ, ((16 * m - 15 : ℕ) : ℚ) < lam * ((4 * m * (m + 2) : ℕ) : ℚ) →
        SatisfiesCPrime (commT4Rels m) lam) ∧
      (13 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 4)) ∧
      (21 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 6)) ∧
      (29 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 8))) ∧
    (∀ m : ℕ, 29 ≤ m → IsMulTorsionFree (CommT4Group m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 29 ≤ m ∧
        SatisfiesCPrime (commT4Rels m) lam ∧
        SatisfiesT (commT4Rels m) 4 ∧
        NoProperPower (commT4Rels m) ∧
        IsMulTorsionFree (CommT4Group m) ∧
        Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
        ¬ UniqueProds (CommT4Group m)) ∧
    Nonempty (Abelianization CommT4Group21 ≃* Multiplicative (ℤ × ℤ)) ∧
    Nonempty (Abelianization CommT4Group29 ≃* Multiplicative (ℤ × ℤ)) := by
  exact T4UP.Proof.commT4Group_h1Z2_cPrime_t4_not_uniqueProds_of_torsion htors

/-! ### Torsion-free `C'(λ)-T(4)` theorems -/

/-- Torsion-free positive `C'(λ)-C(p)-T(4)` groups without unique products (instantiated with
`Ivanov.Proved.cPrime_oneEighth_torsionFree_and_gens_nontrivial`). -/
theorem cPrime_t4_torsionFree_not_uniqueProds :
    (∀ m : ℕ, 29 ≤ m →
      IsMulTorsionFree (PosT4Group m) ∧
      ¬ UniqueProds (PosT4Group m) ∧
      ¬ Collision.Diffuse (PosT4Group m) ∧
      ¬ Collision.IsLeftOrderable (PosT4Group m)) ∧
    (∀ (lam : ℚ) (p : ℕ), 0 < lam →
      ∃ m : ℕ,
        IsPositiveRels (posT4Rels m) ∧
        SatisfiesCPrime (posT4Rels m) lam ∧
        SatisfiesC (posT4Rels m) p ∧
        SatisfiesT (posT4Rels m) 4 ∧
        NoProperPower (posT4Rels m) ∧
        IsMulTorsionFree (PosT4Group m) ∧
        ¬ UniqueProds (PosT4Group m)) := by
  exact T4UP.Proof.cPrime_t4_torsionFree_not_uniqueProds_of_torsion fun R lam hlam hcp hnpp ↦
    (Ivanov.Proved.cPrime_oneEighth_torsionFree_and_gens_nontrivial R lam hlam hcp hnpp).1

/-- Full commutator `C'(λ)-T(4)` family with `H₁ ≃ ℤ²` (instantiated with
`Ivanov.Proved.cPrime_oneEighth_torsionFree_and_gens_nontrivial`). -/
theorem commT4Group_h1Z2_cPrime_t4_not_uniqueProds :
    (∀ m : ℕ, 1 ≤ m →
      SatisfiesT (commT4Rels m) 4 ∧
      Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
      ¬ UniqueProds (CommT4Group m) ∧
      ¬ Collision.Diffuse (CommT4Group m) ∧
      ¬ Collision.IsLeftOrderable (CommT4Group m)) ∧
    (∀ m : ℕ, 3 ≤ m →
      (commT4Rel1 m).length = 4 * m * (m + 2) ∧
      (commT4Rel2 m).length = 4 * m * (m + 2) ∧
      NoProperPower (commT4Rels m) ∧
      (∀ p : Word 2, IsPiece (commT4Rels m) p → p.length ≤ 16 * m - 15) ∧
      (∀ lam : ℚ, ((16 * m - 15 : ℕ) : ℚ) < lam * ((4 * m * (m + 2) : ℕ) : ℚ) →
        SatisfiesCPrime (commT4Rels m) lam) ∧
      (13 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 4)) ∧
      (21 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 6)) ∧
      (29 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 8))) ∧
    (∀ m : ℕ, 29 ≤ m → IsMulTorsionFree (CommT4Group m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 29 ≤ m ∧
        SatisfiesCPrime (commT4Rels m) lam ∧
        SatisfiesT (commT4Rels m) 4 ∧
        NoProperPower (commT4Rels m) ∧
        IsMulTorsionFree (CommT4Group m) ∧
        Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
        ¬ UniqueProds (CommT4Group m)) ∧
    Nonempty (Abelianization CommT4Group21 ≃* Multiplicative (ℤ × ℤ)) ∧
    Nonempty (Abelianization CommT4Group29 ≃* Multiplicative (ℤ × ℤ)) := by
  exact T4UP.Proof.commT4Group_h1Z2_cPrime_t4_not_uniqueProds_of_torsion fun R lam hlam hcp hnpp ↦
    (Ivanov.Proved.cPrime_oneEighth_torsionFree_and_gens_nontrivial R lam hlam hcp hnpp).1

end T4UP.Proved
