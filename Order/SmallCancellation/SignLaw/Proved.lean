/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.Bipartite
public import Order.SmallCancellation.SignLaw.CommPieces
public import Order.SmallCancellation.SignLaw.CommProperties
public import Order.SmallCancellation.SignLaw.CycleLinks
public import Order.SmallCancellation.Ivanov.Proved
public import Order.SmallCancellation.SignLaw.Statement

/-!
# Vertex-Link Rigidity and the Commutator `C'(λ)` Family

This module exports the five main theorems in `namespace SignLaw.Proved`:
`bipartite_graph_not_uniqueProds`, `bipartite_relator_links_not_uniqueProds`,
`cycleLinks_pairwise_intersect_iff`, `cPrime_evalWord_injective_on_signMonotone`, and
`commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds`, together with standalone
intermediate components and reductions parameterized by Greendlinger's lemma and the
`C'(1/8)` torsion theorem.
-/

@[expose] public section

namespace SignLaw.Proved

open Classify Ivanov SignLaw

/-! ### Graph criterion and vertex-link classification -/

/-- Two-component graph criterion for failure of `UniqueProds`, `Collision.Diffuse`, and
`Collision.IsLeftOrderable`. -/
theorem bipartite_graph_not_uniqueProds {G : Type*} [Group G]
    {VA VB : Type*} [Finite VA] [Finite VB] [Nonempty VA] [Nonempty VB]
    (φA : VA → G) (φB : VB → G)
    (hstep : ∀ (x : VA) (y : VB), ∃ (x' : VA) (y' : VB),
      (φA x)⁻¹ * φA x' = (φB y)⁻¹ * φB y' ∧ (φA x)⁻¹ * φA x' ≠ 1) :
    ¬ UniqueProds G ∧ ¬ Collision.Diffuse G ∧ ¬ Collision.IsLeftOrderable G :=
  SignLaw.Proof.bipartite_graph_not_uniqueProds φA φB hstep

/-- Exact combinatorial classification of pairwise vertex-link intersection for two cyclically
reduced relators each using at least two generators, plus the `NoProperPower` consequence. -/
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
        ¬ HasPureLink r₁ s ∧ ¬ HasPureLink r₂ s) :=
  SignLaw.Proof.cycleLinks_pairwise_intersect_iff r₁ r₂ hne₁ hne₂ hcr₁ hcr₂ h2₁ h2₂

/-! ### Intermediate components and parameterized reductions -/

/-- Unconditional first part of `bipartite_relator_links_not_uniqueProds`. -/
theorem bipartite_relator_links_not_uniqueProds_part1 {n : ℕ} (R : List (Word n))
    (r₁ r₂ : Word n) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hne₁ : r₁ ≠ []) (hne₂ : r₂ ≠ []) :
    (∀ σ ∈ cycleLinks r₁, ∀ τ ∈ cycleLinks r₂,
        ∃ l ∈ σ ∩ τ, evalLetter R l ≠ 1) →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R) :=
  SignLaw.Proof.bipartite_relator_links_not_uniqueProds_part1 R r₁ r₂ hr₁ hr₂ hne₁ hne₂

/-- Parameterized form of `bipartite_relator_links_not_uniqueProds` taking Greendlinger's lemma
explicitly as a hypothesis. -/
theorem bipartite_relator_links_not_uniqueProds_of_greendlinger
    (hgreen : SignLaw.Proof.GreendlingerProp)
    {n : ℕ} (R : List (Word n))
    (r₁ r₂ : Word n) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hne₁ : r₁ ≠ []) (hne₂ : r₂ ≠ []) :
    ((∀ σ ∈ cycleLinks r₁, ∀ τ ∈ cycleLinks r₂,
        ∃ l ∈ σ ∩ τ, evalLetter R l ≠ 1) →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R)) ∧
    (∀ lam : ℚ, lam ≤ 1 / 6 → SatisfiesCPrime R lam → (∀ r ∈ R, 2 ≤ r.length) →
      LinksPairwiseIntersect r₁ r₂ →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R)) :=
  SignLaw.Proof.bipartite_relator_links_not_uniqueProds_of_greendlinger
    hgreen R r₁ r₂ hr₁ hr₂ hne₁ hne₂

/-- Parameterized form of `cPrime_evalWord_injective_on_signMonotone` taking Greendlinger's lemma
explicitly as a hypothesis. -/
theorem cPrime_evalWord_injective_on_signMonotone_of_greendlinger
    (hgreen : SignLaw.Proof.GreendlingerProp)
    {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (ε : Fin n → Bool) (B : ℕ) (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam)
    (hsub : ∀ r ∈ Symmetrized R, ∀ u : Word n,
      IsSubword u r → (IsSignMonotone ε u ∨ IsSignMonotone (fun i ↦ !(ε i)) u) →
        u.length ≤ B)
    (hB : ∀ r ∈ R, (3 * B : ℚ) ≤ (1 - 3 * lam) * (r.length : ℚ))
    (w₁ w₂ : Word n) (h₁ : IsSignMonotone ε w₁) (h₂ : IsSignMonotone ε w₂)
    (heq : evalWord R w₁ = evalWord R w₂) :
    w₁ = w₂ :=
  SignLaw.Proof.cPrime_evalWord_injective_on_signMonotone_of_greendlinger
    hgreen R lam ε B hlam hcp hsub hB w₁ w₂ h₁ h₂ heq

/-- Unconditional Clause 1 of the commutator barrier theorem: relator lengths, `NoProperPower`,
piece bound `≤ 8 * m - 6`, and `SatisfiesCPrime` for all `m ≥ 3`. -/
theorem commBarrierRels_clause1 (m : ℕ) (hm : 3 ≤ m) :
    (∀ r ∈ commBarrierRels m, r.length = 2 * m * (m + 4)) ∧
    NoProperPower (commBarrierRels m) ∧
    (∀ p : Word 2, IsPiece (commBarrierRels m) p → p.length ≤ 8 * m - 6) ∧
    (∀ lam : ℚ, ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) →
      SatisfiesCPrime (commBarrierRels m) lam) ∧
    (20 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 6)) ∧
    (28 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 8)) :=
  SignLaw.Proof.commBarrierRels_clause1 m hm

/-- Unconditional Clause 2:
`Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ)`. -/
theorem commBarrierGroup_abelianization (m : ℕ) :
    Nonempty (Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ)) :=
  SignLaw.Proof.commBarrierGroup_abelianization m

/-- Unconditional Clause 3: every contiguous `ε`-monotone subword of every symmetrized relator of
`commBarrierRels m` (`m ≥ 1`) has length at most `5`. -/
theorem commBarrierRels_signMonotone_le_five (m : ℕ) (hm : 1 ≤ m) (ε : Fin 2 → Bool)
    (r : Word 2) (hr : r ∈ Symmetrized (commBarrierRels m)) (u : Word 2)
    (hsub : IsSubword u r) (hmono : IsSignMonotone ε u) :
    u.length ≤ 5 :=
  SignLaw.Proof.commBarrierRels_signMonotone_le_five m hm ε r hr u hsub hmono

/-- Unconditional Clause 5: for all `m ≥ 6`, `CommBarrierGroup m` fails `UniqueProds`,
`Collision.Diffuse`, and `Collision.IsLeftOrderable`. -/
theorem commBarrierGroup_clause5 {m : ℕ} (hm : 6 ≤ m) :
    ¬ UniqueProds (CommBarrierGroup m) ∧
    ¬ Collision.Diffuse (CommBarrierGroup m) ∧
    ¬ Collision.IsLeftOrderable (CommBarrierGroup m) :=
  SignLaw.Proof.commBarrierGroup_clause5 hm

/-- Parameterized form of `commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds` taking
Greendlinger's lemma and the `C'(1/8)` torsion theorem explicitly as hypotheses. -/
theorem commutatorBarrier_of_greendlinger_and_torsion
    (hgreen : SignLaw.Proof.GreendlingerProp)
    (htors : ∀ {n : ℕ} (R : List (Word n)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 3 ≤ m →
      (∀ r ∈ commBarrierRels m, r.length = 2 * m * (m + 4)) ∧
      NoProperPower (commBarrierRels m) ∧
      (∀ p : Word 2, IsPiece (commBarrierRels m) p → p.length ≤ 8 * m - 6) ∧
      (∀ lam : ℚ, ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) →
        SatisfiesCPrime (commBarrierRels m) lam) ∧
      (20 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 6)) ∧
      (28 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 8))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nonempty (Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ r ∈ Symmetrized (commBarrierRels m), ∀ u : Word 2,
        IsSubword u r → IsSignMonotone ε u → u.length ≤ 5) ∧
    (∀ m : ℕ, 20 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ w₁ w₂ : Word 2, IsSignMonotone ε w₁ → IsSignMonotone ε w₂ →
        evalWord (commBarrierRels m) w₁ = evalWord (commBarrierRels m) w₂ → w₁ = w₂) ∧
    (∀ m : ℕ, 20 ≤ m →
      ¬ UniqueProds (CommBarrierGroup m) ∧
      ¬ Collision.Diffuse (CommBarrierGroup m) ∧
      ¬ Collision.IsLeftOrderable (CommBarrierGroup m)) ∧
    (∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (CommBarrierGroup m) ∧
      (∀ (Z : Type) (α : Type) [LinearOrder α]
          (P : CubeUP.OrderedPairing (CommBarrierGroup m) Z α),
        ¬ CubeUP.IsCombPeakFree P) ∧
      (∀ (V : Type) (Γ : SimpleGraph V) (f : CommBarrierGroup m →* CubeUP.RAAG Γ),
        ¬ Function.Injective f)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 28 ≤ m ∧ SatisfiesCPrime (commBarrierRels m) lam ∧
        NoProperPower (commBarrierRels m) ∧ IsMulTorsionFree (CommBarrierGroup m) ∧
        ¬ UniqueProds (CommBarrierGroup m)) :=
  SignLaw.Proof.commutatorBarrier_of_greendlinger_and_torsion hgreen htors

/-! ### Main small-cancellation theorems -/

/-- Relator link-intersection specialization of `bipartite_graph_not_uniqueProds` (Part 2 uses
`Ivanov.Proved.greendlinger_lemma`). -/
theorem bipartite_relator_links_not_uniqueProds {n : ℕ} (R : List (Word n))
    (r₁ r₂ : Word n) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hne₁ : r₁ ≠ []) (hne₂ : r₂ ≠ []) :
    ((∀ σ ∈ cycleLinks r₁, ∀ τ ∈ cycleLinks r₂,
        ∃ l ∈ σ ∩ τ, evalLetter R l ≠ 1) →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R)) ∧
    (∀ lam : ℚ, lam ≤ 1 / 6 → SatisfiesCPrime R lam → (∀ r ∈ R, 2 ≤ r.length) →
      LinksPairwiseIntersect r₁ r₂ →
      ¬ UniqueProds (PresGroup R) ∧
      ¬ Collision.Diffuse (PresGroup R) ∧
      ¬ Collision.IsLeftOrderable (PresGroup R)) :=
  SignLaw.Proof.bipartite_relator_links_not_uniqueProds_of_greendlinger
    (fun R lam hlam hcp w hne hcr htriv ↦
      Ivanov.Proved.greendlinger_lemma R lam hlam hcp w hne hcr htriv)
    R r₁ r₂ hr₁ hr₂ hne₁ hne₂

/-- Injectivity of `evalWord R` on `ε`-monotone words under `C'(λ)` (`λ ≤ 1/6`) and bounded
monotone subwords (uses `Ivanov.Proved.greendlinger_lemma`). -/
theorem cPrime_evalWord_injective_on_signMonotone {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (ε : Fin n → Bool) (B : ℕ) (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam)
    (hsub : ∀ r ∈ Symmetrized R, ∀ u : Word n,
      IsSubword u r → (IsSignMonotone ε u ∨ IsSignMonotone (fun i ↦ !(ε i)) u) →
        u.length ≤ B)
    (hB : ∀ r ∈ R, (3 * B : ℚ) ≤ (1 - 3 * lam) * (r.length : ℚ))
    (w₁ w₂ : Word n) (h₁ : IsSignMonotone ε w₁) (h₂ : IsSignMonotone ε w₂)
    (heq : evalWord R w₁ = evalWord R w₂) :
    w₁ = w₂ :=
  SignLaw.Proof.cPrime_evalWord_injective_on_signMonotone_of_greendlinger
    (fun R lam hlam hcp w hne hcr htriv ↦
      Ivanov.Proved.greendlinger_lemma R lam hlam hcp w hne hcr htriv)
    R lam ε B hlam hcp hsub hB w₁ w₂ h₁ h₂ heq

/-- Full commutator barrier family theorem (uses `Ivanov.Proved.greendlinger_lemma` for Clause 4 and
`Ivanov.Proved.cPrime_oneEighth_torsionFree_and_gens_nontrivial` for torsion-freeness in Clauses 6 and
7). -/
theorem commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds :
    (∀ m : ℕ, 3 ≤ m →
      (∀ r ∈ commBarrierRels m, r.length = 2 * m * (m + 4)) ∧
      NoProperPower (commBarrierRels m) ∧
      (∀ p : Word 2, IsPiece (commBarrierRels m) p → p.length ≤ 8 * m - 6) ∧
      (∀ lam : ℚ, ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) →
        SatisfiesCPrime (commBarrierRels m) lam) ∧
      (20 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 6)) ∧
      (28 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 8))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nonempty (Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ r ∈ Symmetrized (commBarrierRels m), ∀ u : Word 2,
        IsSubword u r → IsSignMonotone ε u → u.length ≤ 5) ∧
    (∀ m : ℕ, 20 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ w₁ w₂ : Word 2, IsSignMonotone ε w₁ → IsSignMonotone ε w₂ →
        evalWord (commBarrierRels m) w₁ = evalWord (commBarrierRels m) w₂ → w₁ = w₂) ∧
    (∀ m : ℕ, 20 ≤ m →
      ¬ UniqueProds (CommBarrierGroup m) ∧
      ¬ Collision.Diffuse (CommBarrierGroup m) ∧
      ¬ Collision.IsLeftOrderable (CommBarrierGroup m)) ∧
    (∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (CommBarrierGroup m) ∧
      (∀ (Z : Type) (α : Type) [LinearOrder α]
          (P : CubeUP.OrderedPairing (CommBarrierGroup m) Z α),
        ¬ CubeUP.IsCombPeakFree P) ∧
      (∀ (V : Type) (Γ : SimpleGraph V) (f : CommBarrierGroup m →* CubeUP.RAAG Γ),
        ¬ Function.Injective f)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 28 ≤ m ∧ SatisfiesCPrime (commBarrierRels m) lam ∧
        NoProperPower (commBarrierRels m) ∧ IsMulTorsionFree (CommBarrierGroup m) ∧
        ¬ UniqueProds (CommBarrierGroup m)) :=
  SignLaw.Proof.commutatorBarrier_of_greendlinger_and_torsion
    (fun R lam hlam hcp w hne hcr htriv ↦
      Ivanov.Proved.greendlinger_lemma R lam hlam hcp w hne hcr htriv)
    (fun R lam hlam hcp hnpp ↦
      (Ivanov.Proved.cPrime_oneEighth_torsionFree_and_gens_nontrivial R lam hlam hcp hnpp).1)

end SignLaw.Proved
end
