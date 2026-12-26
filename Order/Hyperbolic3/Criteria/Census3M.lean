module

public import Order.Hyperbolic3.Criteria.Statement
public import Order.Hyperbolic3.Criteria.TwoMonoid
public import Order.Hyperbolic3.Criteria.TraceExtremal
public import Order.Hyperbolic3.Criteria.HypBisector
public import Order.Hyperbolic3.Criteria.M016
public import Order.Hyperbolic3.Criteria.M036

/-!
# Two-monoid and complex-trace criteria for hyperbolic 3-manifold groups

Collects all 20 headline theorems in `namespace HyperbolicUP.Proved`, stated on the definitions
of `Order.Hyperbolic3.Criteria.Statement`.
-/

@[expose] public section

namespace HyperbolicUP.Proved

open Matrix

/-! ### Section 1: Two-Monoid and Orthogonal-Axes Non-UP Criteria -/

/-- **Two-Monoid Non-UP Theorem.** -/
theorem not_uniqueProds_of_twoMonoid {G : Type*} [Group G] {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    ¬ UniqueProds G :=
  Proof.not_uniqueProds_of_twoMonoid hu hs ps qs hps_ne hqs_ne hps hqs hpos hneg

/-- **Shifted Two-Monoid Non-UP Theorem for torsion-free groups.** -/
theorem not_uniqueProds_of_shifted_twoMonoid {G : Type*} [Group G] [IsMulTorsionFree G]
    {u s : G} (hu : u ≠ 1)
    (ps rs : List ℤ) (hps_ne : ps ≠ []) (hrs_ne : rs ≠ [])
    (hgap : ∀ p ∈ ps, ∀ r ∈ rs, r + 2 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (rs.map fun r ↦ u ^ r * s).prod = 1) :
    ¬ UniqueProds G :=
  Proof.not_uniqueProds_of_shifted_twoMonoid hu ps rs hps_ne hrs_ne hgap hpos hneg

/-- **Strong-Inversion / Automorphism Non-UP Criterion.** -/
theorem not_uniqueProds_of_involution {G : Type*} [Group G]
    (τ : G ≃* G) {u s : G} (hu : u ≠ 1) (hs : s ≠ 1)
    (hτu : τ u = u⁻¹) (hτs : τ s = s)
    (ps : List ℕ) (hps_ne : ps ≠ []) (hps : ∀ p ∈ ps, 1 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1) :
    ¬ UniqueProds G :=
  Proof.not_uniqueProds_of_involution τ hu hs hτu hτs ps hps_ne hps hpos

/-- **Orthogonal-Axes Non-UP Theorem for `SL₂(K)`.** -/
theorem not_uniqueProds_of_orthogonalAxes {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    {u s : Γ} (hu : u ≠ 1) (hs : s ≠ 1)
    (htr : (Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) ^ 2
      ≠ 4)
    (hortho :
      2 * Matrix.trace (((u * s : Γ) : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace ((u : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    (ps : List ℕ) (hps_ne : ps ≠ []) (hps : ∀ p ∈ ps, 1 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1) :
    ¬ UniqueProds Γ :=
  Proof.not_uniqueProds_of_orthogonalAxes h2 Γ hu hs htr hortho ps hps_ne hps hpos

/-! ### Section 2: Complex-Trace Extremal Principle, Diffuseness, and Exact `ℍⁿ` Threshold -/

/-- **Complex-Trace Extremal Principle for ravels in `SL₂(ℂ)`.** -/
theorem sl2C_ravel_trace_lt_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    {A : Finset Γ} (hA : Collision.IsRavel A) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 :=
  Proof.sl2C_ravel_trace_lt_two Γ hno2 hA

/-- **Complex-Trace Extremal Principle for `UniqueProds` in `SL₂(ℂ)`.** -/
theorem sl2C_not_uniqueProds_trace_lt_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (hnu : ¬ UniqueProds Γ) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 :=
  Proof.sl2C_not_uniqueProds_trace_lt_two Γ hno2 hnu

/-- **Sharp Complex-Trace Diffuseness Theorem for `SL₂(ℂ)`.** -/
theorem sl2C_diffuse_of_trace_ge_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    Collision.Diffuse Γ :=
  Proof.sl2C_diffuse_of_trace_ge_two Γ hno2 htr

/-- **Sharp Complex-Trace Unique-Product Corollary for `SL₂(ℂ)`.** -/
theorem sl2C_uniqueProds_of_trace_ge_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    UniqueProds Γ :=
  Proof.sl2C_uniqueProds_of_trace_ge_two Γ hno2 htr

/-- **Equivalence with hyperbolic complex length.** -/
theorem sl2C_trace_ge_two_iff_complexLength (ℓ θ : ℝ) :
    2 ≤ ‖2 * Complex.cosh (((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2)‖ ↔
      2 - Real.cos θ ≤ Real.cosh ℓ :=
  Proof.sl2C_trace_ge_two_iff_complexLength ℓ θ

/-- **Ultrametric Trace Diffuseness Theorem.** -/
theorem sl2_ultrametric_diffuse {K : Type*} [NormedField K] [IsUltrametricDist K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ, g ≠ 1 →
      1 < ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖) :
    Collision.Diffuse Γ :=
  Proof.sl2_ultrametric_diffuse Γ htr

/-- **Exact `ℍⁿ` Bisector Separation Theorem.** -/
theorem hypBisector_iff {n : ℕ} (hn : 1 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    HypBisectorSep n ℓ A ↔ 1 + (absRotation A) ^ 2 / 2 ≤ Real.cosh ℓ :=
  Proof.hypBisector_iff hn hℓ A

/-- **Explicit counterexample to the published converse of Kionke-Raimbault Proposition 4.5.** -/
theorem kr_prop45_counterexample :
    let ℓ := Real.log (2 + Real.sqrt 3)
    0 < ℓ ∧ HypBisectorSep 2 ℓ rot90 ∧ Real.cosh ℓ < 1 + absRotation rot90 :=
  Proof.kr_prop45_counterexample

/-! ### Section 3A: Closed Hyperbolic 3-Manifold `m016(-2, 3)` via Orthogonal Axes -/

/-- Both SnapPy defining relators of `π₁(m016(-2, 3))` hold in `M016MatGroup`. -/
theorem m016MatGroup_relators :
    let a := m016GenA
    let b := m016GenB
    a * b * b * a⁻¹ * a⁻¹ * b * a⁻¹ * a⁻¹ * b * b = 1 ∧
    a * b * b * a * b * a * a * a * b * a * b * b * a * b = 1 :=
  Proof.m016MatGroup_relators

/-- `M016MatGroup` fails `UniqueProds`. -/
theorem m016MatGroup_not_uniqueProds : ¬ UniqueProds M016MatGroup :=
  Proof.m016MatGroup_not_uniqueProds

/-! ### Section 3B: Index-5 Cyclic Cover `N₅` of `m036(-3, 2)` -/

/-- Both SnapPy defining relators of `π₁(m036(-3, 2))` hold in `M036MatGroup`. -/
theorem m036MatGroup_relators :
    let a := m036GenA
    let b := m036GenB
    a * a * b * a * a * b⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ = 1 ∧
    a * b * b * a * b * b * b * a * b * b * a * b * a * a * b = 1 :=
  Proof.m036MatGroup_relators

/-- Every nontrivial element of `M036MatCover5` has trace modulus at least `2` (and `M036MatCover5`
has no elements of order `2`). -/
theorem m036MatCover5_trace_ge_two :
    (∀ g : M036MatCover5, g ^ 2 = 1 → g = 1) ∧
    (∀ g : M036MatCover5, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖) :=
  Proof.m036MatCover5_trace_ge_two

/-- `M036MatCover5` is diffuse. -/
theorem m036MatCover5_diffuse : Collision.Diffuse M036MatCover5 :=
  Proof.m036MatCover5_diffuse

/-- `M036MatCover5` has the unique product property `UniqueProds`. -/
theorem m036MatCover5_uniqueProds : UniqueProds M036MatCover5 :=
  Proof.m036MatCover5_uniqueProds

/-- `M036MatCover5` is not left-orderable. -/
theorem m036MatCover5_not_isLeftOrderable : ¬ Collision.IsLeftOrderable M036MatCover5 :=
  Proof.m036MatCover5_not_isLeftOrderable

/-- Separation from both Bowditch and Kionke-Raimbault Proposition 4.5. -/
theorem m036MatCover5_fails_bowditch_and_kr :
    m036GenA * m036GenB⁻¹ ∈ M036MatCover5 ∧
    ‖Matrix.trace ((m036GenA * m036GenB⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)‖ = 2 ∧
    let ch : ℝ := 1 + Real.sqrt 3
    let ct : ℝ := 1 - Real.sqrt 3
    ch < 3 ∧ ch < 1 + Real.sqrt (2 - 2 * ct) ∧ 2 - ct ≤ ch :=
  Proof.m036MatCover5_fails_bowditch_and_kr

end HyperbolicUP.Proved
end
