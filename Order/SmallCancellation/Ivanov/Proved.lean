/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.Statement
public import Order.SmallCancellation.Ivanov.Greendlinger
public import Order.SmallCancellation.Ivanov.Torsion
public import Order.SmallCancellation.Ivanov.PieceBound
public import Order.SmallCancellation.Ivanov.NonUP
public import Order.SmallCancellation.Ivanov.Abelianization

/-!
# Classical Small Cancellation Groups without Unique Products

This module exports the seven main theorems in `namespace Ivanov.Proved`:

* `greendlinger_lemma`: Greendlinger's lemma for `C'(λ)` presentations (`λ ≤ 1/6`),
* `cPrime_oneEighth_torsionFree_and_gens_nontrivial`: torsion theorem for `C'(1/8)` presentations
  without proper powers,
* `ivanovRels_cPrime_and_noProperPower`: relator length `m(m+3)/2`, no proper powers, and piece
  bound `2m - 2` for `ivanovRels m` (`m ≥ 3`),
* `ivanovGroup_cPrime_not_uniqueProds`: failure of `UniqueProds`, `Diffuse`, and left-orderability
  for `IvanovGroup m` (`m ≥ 2`), and `C'(λ)` non-UP examples for every `λ > 0`,
* `kourovka_11_40_disproved`: negative answer to Kourovka Notebook Problem 11.40 for every `λ > 0`,
* `ivanovGroup_abelianization_and_infinite_nonIsomorphic`: finite abelianization of order
  `m²(m+1)`, trivial `Hom(G_m, ℤ)`, and pairwise non-isomorphism of `IvanovGroup m`,
* `ivanov_classify_cert_verified`: computable two-monoid certificate verification for `m = 20` and
  `m = 28`.
-/

@[expose] public section

namespace Ivanov.Proved

open Ivanov Classify

/-- Greendlinger's lemma (Lyndon and Schupp, Chapter V, Theorem 4.5): in a `C'(λ)` presentation
with `λ ≤ 1/6`, every nonempty cyclically reduced word equal to the identity contains, up to cyclic
permutation, more than `1 - 3λ` of some symmetrized relator. -/
theorem greendlinger_lemma {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam)
    (w : Word n) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (htriv : evalWord R w = 1) :
    ∃ r ∈ Symmetrized R, ∃ k : ℕ, ∃ α : Word n,
      α <+: rotateWord w k ∧ α <+: r ∧ (1 - 3 * lam) * (r.length : ℚ) < (α.length : ℚ) :=
  Proof.greendlinger_lemma R lam hlam hcp w hne hcr htriv

/-- Torsion theorem for small cancellation groups (Lyndon and Schupp, Chapter V, Theorem 10.1,
case `λ ≤ 1/8`): a `C'(λ)` presentation whose symmetrized relators are not proper powers defines a
torsion-free group, and if every relator has length at least 2, no generator is trivial. -/
theorem cPrime_oneEighth_torsionFree_and_gens_nontrivial {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (hlam : lam ≤ 1 / 8) (hcp : SatisfiesCPrime R lam) (hnpp : NoProperPower R) :
    IsMulTorsionFree (PresGroup R) ∧
    ((∀ r ∈ R, 2 ≤ r.length) →
      ∀ i : Fin n, PresentedGroup.of (rels := relSet R) i ≠ 1) :=
  Proof.cPrime_oneEighth_torsionFree_and_gens_nontrivial_of_greendlinger R lam hlam hcp hnpp
    (Proof.greendlinger_lemma R lam (hlam.trans (by norm_num)) hcp)

/-- The relators `u s u² s ⋯ uᵐ s` and `u⁻¹ s u⁻² s ⋯ u⁻ᵐ s` have length `m(m+3)/2`, are not
proper powers, and have pieces of length at most `2m - 2`; so the presentation is `C'(λ)` whenever
`4(m - 1) < λ m(m + 3)`, in particular `C'(1/6)` for `m ≥ 20` and `C'(1/8)` for `m ≥ 28`. -/
theorem ivanovRels_cPrime_and_noProperPower (m : ℕ) (hm : 3 ≤ m) :
    (ivanovPosRel m).length = m * (m + 3) / 2 ∧
    (ivanovNegRel m).length = m * (m + 3) / 2 ∧
    NoProperPower (ivanovRels m) ∧
    (∀ p : Word 2, IsPiece (ivanovRels m) p → p.length ≤ 2 * m - 2) ∧
    (∀ lam : ℚ, 4 * ((m : ℚ) - 1) < lam * ((m : ℚ) * ((m : ℚ) + 3)) →
      SatisfiesCPrime (ivanovRels m) lam) ∧
    (20 ≤ m → SatisfiesCPrime (ivanovRels m) (1 / 6)) ∧
    (28 ≤ m → SatisfiesCPrime (ivanovRels m) (1 / 8)) :=
  Proof.ivanovRels_cPrime_and_noProperPower m hm

/-- For every `λ > 0` some `G_m = ⟨u, s | u s u² s ⋯ uᵐ s, u⁻¹ s u⁻² s ⋯ u⁻ᵐ s⟩` has a
`C'(λ)` presentation without proper powers and fails to have unique products; for every `m ≥ 2`,
`G_m` is neither diffuse nor left-orderable. -/
theorem ivanovGroup_cPrime_not_uniqueProds :
    (∀ m : ℕ, 2 ≤ m →
      ¬ UniqueProds (IvanovGroup m) ∧
      ¬ Collision.Diffuse (IvanovGroup m) ∧
      ¬ Collision.IsLeftOrderable (IvanovGroup m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, SatisfiesCPrime (ivanovRels m) lam ∧ NoProperPower (ivanovRels m) ∧
        ¬ UniqueProds (IvanovGroup m)) :=
  Proof.ivanovGroup_cPrime_not_uniqueProds

/-- Negative answer to Kourovka Notebook Problem 11.40 (S. V. Ivanov): for every `λ > 0` there is a
torsion-free group with a finite `C'(λ)` presentation that does not have unique products. -/
theorem kourovka_11_40_disproved :
    (∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (IvanovGroup m) ∧ ¬ UniqueProds (IvanovGroup m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, SatisfiesCPrime (ivanovRels m) lam ∧ NoProperPower (ivanovRels m) ∧
        IsMulTorsionFree (IvanovGroup m) ∧ ¬ UniqueProds (IvanovGroup m)) :=
  Proof.kourovka_11_40_disproved_of_torsionFree fun R lam hlam hcp hnpp ↦
    (cPrime_oneEighth_torsionFree_and_gens_nontrivial R lam hlam hcp hnpp).1

/-- `H₁(G_m)` is finite of order `m²(m+1)`, so `G_m` has no homomorphism onto `ℤ`, and different
values of `m` give non-isomorphic groups. -/
theorem ivanovGroup_abelianization_and_infinite_nonIsomorphic :
    (∀ m : ℕ, 1 ≤ m →
      (Odd m →
        Nonempty (Abelianization (IvanovGroup m) ≃*
          Multiplicative (ZMod m × ZMod (m * (m + 1))))) ∧
      (Even m →
        Nonempty (Abelianization (IvanovGroup m) ≃*
          Multiplicative (ZMod (m / 2) × ZMod (2 * m * (m + 1))))) ∧
      Finite (Abelianization (IvanovGroup m)) ∧
      Nat.card (Abelianization (IvanovGroup m)) = m ^ 2 * (m + 1) ∧
      (∀ φ : IvanovGroup m →* Multiplicative ℤ, φ = 1)) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≠ m₂ →
      IsEmpty (IvanovGroup m₁ ≃* IvanovGroup m₂)) ∧
    Nonempty (Abelianization IvanovGroup20 ≃* Multiplicative (ZMod 10 × ZMod 840)) ∧
    Nonempty (Abelianization IvanovGroup28 ≃* Multiplicative (ZMod 14 × ZMod 1624)) :=
  Proof.ivanovGroup_abelianization_and_infinite_nonIsomorphic

/-- The two-monoid certificates for `m = 20` and `m = 28` pass the computable checker. -/
theorem ivanov_classify_cert_verified :
    (ivanovCert 20).check (ivanovRels 20) = true ∧
    (ivanovCert 28).check (ivanovRels 28) = true ∧
    ¬ UniqueProds IvanovGroup20 ∧
    ¬ UniqueProds IvanovGroup28 :=
  Proof.ivanov_classify_cert_verified

end Ivanov.Proved
