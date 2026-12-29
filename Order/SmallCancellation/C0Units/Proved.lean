/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.C0Units.GmInstantiation
public import Order.SmallCancellation.C0Units.OptionBBarriers
public import Order.SmallCancellation.C0Units.PositiveDiag
public import Order.SmallCancellation.C0Units.Statement
public import Order.SmallCancellation.C0Units.TwoCycleRigidity
public import Order.SmallCancellation.C0Units.WeightedGirth

/-!
# Proved Main Theorems of `C0Units2`

Every declaration in `C0Units2.Proved` matches the corresponding statement in
`C0Units2/Statement.lean` definitionally and depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace C0Units2.Proved

open Classify Ivanov Finset MonoidAlgebra C0Units2

/-- Weighted multi-face Greendlinger exact girth theorem for `C'_ω(λ)` (`λ ≤ 1/6`). -/
theorem weightedCPrime_exact_girth {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n))
    (lam : ℚ) (hlam : lam ≤ 1 / 6) (hcp : SatisfiesWeightedCPrime ω R lam)
    (W : ℕ) (hW : ∀ r ∈ R, W ≤ wordWeight ω r) :
    (∀ w : Word n, w ≠ [] → IsCyclicallyReduced w → evalWord R w = 1 →
      W ≤ wordWeight ω w) ∧
    (0 < W → ∀ w : Word n, w ≠ [] → IsCyclicallyReduced w → wordWeight ω w = 0 →
      ∀ k : ℕ, 1 ≤ k → (evalWord R w) ^ k ≠ 1) :=
  C0Units2.VK.weightedCPrime_exact_girth ω R lam hlam hcp W hW

/-- Positive diagrammatic unique-products and trivial-units theorem for `C'_ω(λ)`
(`λ ≤ 1/6`). -/
theorem weightedCPrime_ball_and_diameter_uniqueProds_and_trivialUnits
    {n : ℕ} (ω : Fin n → ℕ) (R : List (Word n))
    (lam : ℚ) (hlam : lam ≤ 1 / 6) (hcp : SatisfiesWeightedCPrime ω R lam)
    (W : ℕ) (hW : ∀ r ∈ R, W ≤ wordWeight ω r)
    (A B : Finset (PresGroup R)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hreg :
      (∃ (g₀ h₀ : PresGroup R) (rA rB : ℕ),
        2 * rA + 2 * rB < W ∧
        (∀ a ∈ A, InWeightedBall ω R rA (g₀⁻¹ * a)) ∧
        (∀ b ∈ B, InWeightedBall ω R rB (b * h₀⁻¹))) ∨
      (∃ (dA dB : ℕ),
        HasLeftWeightedDiamLe ω R dA A ∧
        HasRightWeightedDiamLe ω R dB B ∧
        ((3 * dA < W ∧ 3 * dB < W) ∨
         (3 * dA < W ∧ dA + 2 * dB < W) ∨
         (3 * dB < W ∧ 2 * dA + dB < W)))) :
    (∃ a b, IsUniqueProduct A B a b) ∧
    (3 ≤ A.card + B.card →
      ∃ a₁ b₁ a₂ b₂, IsUniqueProduct A B a₁ b₁ ∧ IsUniqueProduct A B a₂ b₂ ∧
        a₁ * b₁ ≠ a₂ * b₂) ∧
    (∀ (R₀ : Type*) [Semiring R₀] [Nontrivial R₀] [NoZeroDivisors R₀],
      (∀ u v : MonoidAlgebra R₀ (PresGroup R),
        u ≠ 0 → v ≠ 0 → u.coeff.support ⊆ A → v.coeff.support ⊆ B → u * v ≠ 0) ∧
      (∀ u : (MonoidAlgebra R₀ (PresGroup R))ˣ,
        (u : MonoidAlgebra R₀ (PresGroup R)).coeff.support ⊆ A →
        ((u⁻¹ : (MonoidAlgebra R₀ (PresGroup R))ˣ) :
          MonoidAlgebra R₀ (PresGroup R)).coeff.support ⊆ B →
        ∃ (g : PresGroup R) (r : R₀ˣ),
          (u : MonoidAlgebra R₀ (PresGroup R)) = MonoidAlgebra.single g (r : R₀))) :=
  C0Units2.PositiveDiag.weightedCPrime_ball_and_diameter_uniqueProds_and_trivialUnits
    ω R lam hlam hcp W hW A B hA hB hreg

/-- Unique geodesics up to `< L/2` and tree-ball injectivity radius `< (L - 2)/2` for classical
`C'(λ)` (`λ ≤ 1/6`) presentations of girth `L`. -/
theorem cPrime_uniqueGeodesic_and_treeBall
    {n : ℕ} (R : List (Word n)) (lam : ℚ) (hlam : lam ≤ 1 / 6)
    (hcp : SatisfiesWeightedCPrime (fun _ => 1) R lam)
    (L : ℕ) (hL : ∀ r ∈ R, L ≤ r.length) :
    (∀ w₁ w₂ : Word n, w₁.length + w₂.length < L →
      evalWord R w₁ = evalWord R w₂ → FreeGroup.mk w₁ = FreeGroup.mk w₂) ∧
    (∀ (g₀ : PresGroup R) (r : ℕ), 2 * r + 2 < L →
      ∀ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → PresGroup R),
        Function.Injective c →
        (∀ i : Fin k, InWeightedBall (fun _ => 1) R r (g₀⁻¹ * c i)) →
        (∀ i : Fin k, ∃ l : Fin n × Bool,
          (c i)⁻¹ * c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = evalWord R [l]) →
        False) :=
  C0Units2.PositiveDiag.cPrime_uniqueGeodesic_and_treeBall R lam hlam hcp L hL

/-- Abstract two-cycle block-polynomial rigidity theorem over every integral domain `R`. -/
theorem twoCycleBlock_polynomialRigidity_no_unit_or_zd
    {R G : Type*} [CommRing R] [IsDomain R] [Group G]
    (m : ℕ) (hm : 3 ≤ m) (u : G)
    (x y : ZMod m → G) (p q : ZMod m → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hq : ∀ j, 1 ≤ q j)
    (hglue : ∀ i j : ZMod m, x (i + 1) * y (j + 1) = x i * u ^ (p i + q j) * y j)
    (hsep : ∀ i₁ j₁ k₁ i₂ j₂ k₂,
      k₁ < p i₁ + q j₁ → k₂ < p i₂ + q j₂ →
      x i₁ * u ^ k₁ * y j₁ = x i₂ * u ^ k₂ * y j₂ →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂)
    (hanchor : ∃ i₀ j₀ : ZMod m, p i₀ = 1 ∧ q j₀ = 1)
    (hge2A : ∃ i₁ i₂ : ZMod m, i₁ ≠ i₂ ∧ 2 ≤ p i₁ ∧ 2 ≤ p i₂)
    (hge2B : ∃ j₁ j₂ : ZMod m, j₁ ≠ j₂ ∧ 2 ≤ q j₁ ∧ 2 ≤ q j₂)
    (g h : G) (α β : MonoidAlgebra R G)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hsuppA : (α.coeff.support : Set G) ⊆ (g * ·) '' blockA x u p)
    (hsuppB : (β.coeff.support : Set G) ⊆ (· * h) '' blockB y u q) :
    α * β ≠ 0 ∧
    ((2 ≤ α.coeff.support.card ∨ 2 ≤ β.coeff.support.card) →
      2 ≤ (α * β).coeff.support.card) :=
  C0Units2.TwoCycleRigidity.twoCycleBlock_polynomialRigidity_no_unit_or_zd
    m hm u x y p q hp hq hglue hsep hanchor hge2A hge2B g h α β hα hβ hsuppA hsuppB

/-- Instantiation on `G_m` (`C(7)` / `C'(1/6)`) and exact sharpness at `m = 2` in both
characteristic `2` and characteristic `0`. -/
theorem gm_weightedC7_and_allTranslates_no_unit_sharp_at_two :
    (∀ m : ℕ, 7 ≤ m →
      SatisfiesWeightedCPrime sWeight (gmRels m) (1 / 6) ∧
      ∀ r ∈ gmRels m, wordWeight sWeight r = m) ∧
    (∀ m : ℕ, 20 ≤ m →
      SatisfiesWeightedCPrime (fun _ => 1) (gmRels m) (1 / 6) ∧
      ∀ r ∈ gmRels m, wordWeight (fun _ => 1) r = m * (m + 3) / 2) ∧
    (∀ (m : ℕ), 3 ≤ m →
      ∀ (R : Type*) [CommRing R] [IsDomain R]
        (g h : PresGroup (gmRels m))
        (α β : MonoidAlgebra R (PresGroup (gmRels m))),
        α ≠ 0 → β ≠ 0 →
        (α.coeff.support : Set (PresGroup (gmRels m))) ⊆ (g * ·) '' gmBlockA m →
        (β.coeff.support : Set (PresGroup (gmRels m))) ⊆ (· * h) '' gmBlockB m →
        α * β ≠ 0 ∧
        ((2 ≤ α.coeff.support.card ∨ 2 ≤ β.coeff.support.card) →
          2 ≤ (α * β).coeff.support.card)) ∧
    (∃ α β : MonoidAlgebra (ZMod 2) Gm2,
      (α.coeff.support : Set Gm2) ⊆ gmBlockA 2 ∧
      (β.coeff.support : Set Gm2) ⊆ gmBlockB 2 ∧
      α.coeff.support.card = 5 ∧ β.coeff.support.card = 5 ∧
      (α * β).coeff.support.card = 1) ∧
    (∃ α β : MonoidAlgebra ℂ Gm2,
      (α.coeff.support : Set Gm2) ⊆ gmBlockA 2 ∧
      (β.coeff.support : Set Gm2) ⊆ gmBlockB 2 ∧
      α.coeff.support.card = 5 ∧ β.coeff.support.card = 5 ∧
      (α * β).coeff.support.card = 1) :=
  C0Units2.GmInstantiation.gm_weightedC7_and_allTranslates_no_unit_sharp_at_two

/-- Exact half-girth support-only van Kampen barrier in `C'(λ)` (`∀ λ > 0`) and weighted
`C(m)`. -/
theorem gm_twoSidedUnitSupport_diameterBarrier :
    (∀ m : ℕ, 2 ≤ m →
      ∃ X Y : Finset (PresGroup (gmRels m)),
        (1 : PresGroup (gmRels m)) ∈ X ∧ (1 : PresGroup (gmRels m)) ∈ Y ∧
        (∀ x ∈ X, ∀ y ∈ Y, ¬ IsUniqueProduct X Y x y) ∧
        (∀ y ∈ Y, ∀ x ∈ X, ¬ IsUniqueProduct Y X y x) ∧
        (∀ z, z ∈ X ∨ z ∈ Y →
          InWeightedBall sWeight (gmRels m) (m / 2) z ∧
          InWeightedBall (fun _ => 1) (gmRels m) (m * (m + 3) / 4) z)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 20 ≤ m ∧
        SatisfiesWeightedCPrime (fun _ => 1) (gmRels m) lam ∧
        ∃ X Y : Finset (PresGroup (gmRels m)),
          (1 : PresGroup (gmRels m)) ∈ X ∧ (1 : PresGroup (gmRels m)) ∈ Y ∧
          (∀ x ∈ X, ∀ y ∈ Y, ¬ IsUniqueProduct X Y x y) ∧
          (∀ y ∈ Y, ∀ x ∈ X, ¬ IsUniqueProduct Y X y x) ∧
          (∀ z, z ∈ X ∨ z ∈ Y →
            InWeightedBall (fun _ => 1) (gmRels m) (m * (m + 3) / 4) z)) :=
  C0Units2.GmInstantiation.gm_twoSidedUnitSupport_diameterBarrier

/-- Algebraic barriers to non-amenable finite-index unit constructions. -/
theorem optionB_indexTwo_commonRightMultiple_and_locallyIndicable_barrier :
    (∀ {R G : Type*} [Ring R] [Nontrivial R] [Group G]
      (π : G →* Multiplicative (ZMod 2)) (t : G),
      π t = Multiplicative.ofAdd 1 →
      Collision.HasTrivialUnits R π.ker →
      NoZeroDivisors (MonoidAlgebra R π.ker) →
      ∀ (u : (MonoidAlgebra R G)ˣ) (a b c d : MonoidAlgebra R π.ker),
        2 ≤ (u : MonoidAlgebra R G).coeff.support.card →
        (u : MonoidAlgebra R G) =
          embedSubgroup π.ker a + embedSubgroup π.ker b * MonoidAlgebra.single t 1 →
        ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) =
          embedSubgroup π.ker c + embedSubgroup π.ker d * MonoidAlgebra.single t 1 →
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        a * d = -(b * MonoidAlgebra.mapDomain (elemConjHom π t) c) ∧
        a * d ≠ 0 ∧
        (∀ p a₀ b₀ : MonoidAlgebra R π.ker, a = p * a₀ → b = p * b₀ →
          ∃ (h : π.ker) (r : Rˣ), p = MonoidAlgebra.single h (r : R))) ∧
    (∀ (G : Type) [Group G], AmenUP.IsLocallyIndicable G →
      ∀ (R : Type*) [Semiring R] [Nontrivial R] [NoZeroDivisors R],
        Collision.HasTrivialUnits R G) :=
  C0Units2.OptionBBarriers.optionB_indexTwo_commonRightMultiple_and_locallyIndicable_barrier

end C0Units2.Proved
