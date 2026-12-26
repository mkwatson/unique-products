module

public import Order.HigherRank.Cocompact.Statement
public import Order.HigherRank.Cocompact.KleinCycle
public import Order.HigherRank.Cocompact.NetBarrier
public import Order.HigherRank.Cocompact.PSL2x2Algebra
public import Order.HigherRank.Cocompact.PSL2x2Ravel
public import Order.HigherRank.Cocompact.Rattaggi

/-!
# Diffuseness in cocompact higher-rank lattices: the headline theorems

Collects the fourteen headline theorems of the cocompact development in the namespace
`Collision.Cocompact.Proved`, stated in terms of the definitions of
`Order.HigherRank.Cocompact.Statement`. Each is a restatement of a theorem proved in one of the
files `KleinCycle`, `NetBarrier`, `PSL2x2Algebra`, `PSL2x2Ravel` and `Rattaggi`.
-/

@[expose] public section

namespace Collision.Cocompact.Proved

open Finset Matrix

/-! ### Part 1: The Klein-bottle cycle criterion -/

/-- Quantitative Klein-bottle cycle criterion: if `x : ZMod m → H` (`m ≥ 2`) is a Klein-bottle
cycle whose elements all have infinite order, then `H` contains an explicit ravel of cardinality
at most `1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2)`. -/
theorem kleinCycle_exists_ravel {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {x : ZMod m → H} {k : ZMod m → ℤ} (h : IsKleinCycle m x k)
    (hinf : ∀ i : ZMod m, ∀ n : ℤ, n ≠ 0 → x i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2) :=
  Proof.kleinCycle_exists_ravel hm h hinf

/-- Any group containing a nontrivial Klein-bottle cycle of length `m ≥ 2` is not diffuse. -/
theorem kleinCycle_not_diffuse {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {x : ZMod m → H} {k : ZMod m → ℤ} (h : IsKleinCycle m x k) :
    ¬ Collision.Diffuse H :=
  Proof.kleinCycle_not_diffuse hm h

/-- Any group receiving a homomorphism from `KleinCycleGroup m k` (`m ≥ 2`, `k i ≠ 0`) that is
nontrivial on at least one generator is not diffuse. -/
theorem kleinCycleGroup_hom_not_diffuse {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {k : ZMod m → ℤ} (hk : ∀ i : ZMod m, k i ≠ 0)
    (φ : KleinCycleGroup m k →* H) (hnt : ∃ i : ZMod m, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H :=
  Proof.kleinCycleGroup_hom_not_diffuse hm hk φ hnt

/-! ### Part 2: Rattaggi's `2`-dimensional `CAT(0)` lattice `Σ` and simple subgroup `Σ₀` -/

/-- Rattaggi's simple subgroup `Σ₀` contains an explicit `13`-element ravel arising from a
`4`-element Klein-bottle cycle `(a₁a₂⁻¹, b₄b₁⁻¹b₃b₄⁻¹, a₃⁻¹a₅, b₄b₃⁻¹b₂b₄⁻¹)` with exponents
`(2, 1, 2, 1)`. -/
theorem rattaggiSigma0_exists_ravel_13 :
    ∃ A : Finset RattaggiSigma0, Collision.IsRavel A ∧ A.card ≤ 13 :=
  Proof.rattaggiSigma0_exists_ravel_13

/-- Rattaggi's subgroup `Σ₀` is not diffuse. -/
theorem rattaggiSigma0_not_diffuse : ¬ Collision.Diffuse RattaggiSigma0 :=
  Proof.rattaggiSigma0_not_diffuse

/-- An infinite simple group that is not diffuse is not virtually diffuse: none of its finite-index
subgroups is diffuse. -/
theorem not_virtuallyDiffuse_of_infinite_simple {G : Type*} [Group G]
    [IsSimpleGroup G] [Infinite G] (hnd : ¬ Collision.Diffuse G) :
    ∀ H : Subgroup G, H.FiniteIndex → ¬ Collision.Diffuse H :=
  Proof.not_virtuallyDiffuse_of_infinite_simple hnd

/-! ### Part 3: The netness barrier -/

/-- Eigenvalue pairing under a Klein-bottle relation: over an algebraically closed field `K` of
characteristic `≠ 2`, if `g * h * g⁻¹ = h⁻¹` in `GLₙ(K)` and `h` has an eigenvalue `λ` with
`λ² ≠ 1`, then `g` has two opposite nonzero eigenvalues `μ` and `-μ`. -/
theorem klein_relation_opp_eigenvalues {K : Type*} [Field K] [IsAlgClosed K]
    (hchar : (2 : K) ≠ 0) {n : ℕ} (g h : GeneralLinearGroup (Fin n) K)
    (hrel : g * h * g⁻¹ = h⁻¹) {lam : K} (hlam2 : lam ^ 2 ≠ 1)
    (heig : ∃ v : Fin n → K, v ≠ 0 ∧ h.1.mulVec v = lam • v) :
    ∃ μ : K, μ ≠ 0 ∧
      (∃ u₁ : Fin n → K, u₁ ≠ 0 ∧ g.1.mulVec u₁ = μ • u₁) ∧
      (∃ u₂ : Fin n → K, u₂ ≠ 0 ∧ g.1.mulVec u₂ = (-μ) • u₂) :=
  Proof.klein_relation_opp_eigenvalues hchar g h hrel hlam2 heig

/-- Netness barrier: in any net subgroup `H ≤ GLₙ(ℂ)`, if `g, h ∈ H` satisfy the Klein-bottle
relation `g * h * g⁻¹ = h⁻¹`, then every eigenvalue of `h` equals `1`. -/
theorem net_no_semisimple_klein_relation {n : ℕ}
    {H : Subgroup (GeneralLinearGroup (Fin n) ℂ)} (hnet : IsNetMatrixGroup H)
    {g h : GeneralLinearGroup (Fin n) ℂ} (hg : g ∈ H) (hh : h ∈ H)
    (hrel : g * h * g⁻¹ = h⁻¹) {lam : ℂ}
    (heig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ h.1.mulVec v = lam • v) :
    lam = 1 :=
  Proof.net_no_semisimple_klein_relation hnet hg hh hrel heig

/-! ### Part 4: Breaking both barriers in `PSL₂(ℝ) × PSL₂(ℝ)` -/

/-- Division algebra property: `QuatOrder` has no nontrivial elements of reduced norm `0`. -/
theorem quatOrder_no_zero_norm (x : QuatOrder) (hx : x * star x = 0) : x = 0 :=
  Proof.quatOrder_no_zero_norm x hx

/-- The cocompact lattice `PSL2x2Lattice = 𝒪_D¹ / {±1}` is torsion-free. -/
theorem psl2x2Lattice_torsionFree : IsMulTorsionFree PSL2x2Lattice :=
  Proof.psl2x2Lattice_torsionFree

/-- Absence of Klein-bottle relations: `PSL2x2Lattice` contains no nontrivial elements satisfying
`g * h * g⁻¹ = h⁻¹`. -/
theorem psl2x2Lattice_no_klein_relation (g h : PSL2x2Lattice)
    (hrel : g * h * g⁻¹ = h⁻¹) : h = 1 :=
  Proof.psl2x2Lattice_no_klein_relation g h hrel

/-- Projective netness at both real places: for every `x ∈ QuatNormOne` and both real places
`sign ∈ {true, false}`, no two distinct complex eigenvalues of `quatToMatReal sign x.1.1` have a
root of unity as their ratio. -/
theorem quatNormOne_projectively_net (sign : Bool) (x : QuatNormOne)
    (lam μ : ℂ) (k : ℕ) (hk : 1 ≤ k)
    (hlam : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *ᵥ v = lam • v)
    (hμ : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      (quatToMatReal sign x.1.1).map (algebraMap ℝ ℂ) *ᵥ w = μ • w)
    (hratio : (lam / μ) ^ k = 1) :
    lam = μ :=
  Proof.quatNormOne_projectively_net sign x lam μ k hk hlam hμ hratio

/-- Breaking both barriers: the torsion-free, projectively net, zero-unipotent, zero-Klein-bottle
cocompact arithmetic lattice `PSL2x2Lattice ≤ PSL₂(ℝ) × PSL₂(ℝ)` contains an explicit ravel of
cardinality at most `1253`. -/
theorem psl2x2Lattice_exists_ravel :
    ∃ A : Finset PSL2x2Lattice, Collision.IsRavel A ∧ A.card ≤ 1253 :=
  Proof.psl2x2Lattice_exists_ravel

/-- Consequently, `PSL2x2Lattice` is not diffuse. -/
theorem psl2x2Lattice_not_diffuse : ¬ Collision.Diffuse PSL2x2Lattice :=
  Proof.psl2x2Lattice_not_diffuse

end Collision.Cocompact.Proved
