module

public import Order.Kappa.Spectrum.Statement
public import Order.Kappa.Spectrum.Descent
public import Order.Kappa.Spectrum.ZMod
public import Order.Kappa.Spectrum.Residual
public import Order.Kappa.Spectrum.TwoMonoid

/-!
# Quantitative Collision Spectrum Laws: Residual Descent and Two-Monoid Minimality

Re-exports all 19 headline theorems in `namespace Spectrum.Proved`, built on top of `Collision`,
`Order.Uniform.Statement`, and `Order.Kappa.Spectrum.Statement`:

* Extension descent and finite/residual `p`-group floors (`Order.Kappa.Spectrum.Descent`).
* Hadamard determinant bound and dyadic midpoint upper bound on `ℤ/pℤ` (`Order.Kappa.Spectrum.ZMod`).
* Universal logarithmic floors for residually-`p` groups and `SL_n^k(ℤ_p)` (`Order.Kappa.Spectrum.Residual`).
* Quantitative two-monoid upper bound and exact inclusion-minimality (`Order.Kappa.Spectrum.TwoMonoid`).
-/

@[expose] public section

namespace Spectrum.Proved

open Collision Finset
open scoped Pointwise

universe u v

/-! ### Part 1: Extension descent and residual `p`-group floors -/

/-- **Extension descent for `m2`**: for any group homomorphism `φ : G →* Q` and any `k ≥ 2`,
`min (m2 φ.ker k) (m2 Q 2) ≤ m2 G k`. -/
theorem min_m2_le_of_hom {G : Type u} {Q : Type v} [Group G] [Group Q]
    (φ : G →* Q) {k : ℕ} (hk : 2 ≤ k) :
    min (Collision.m2 φ.ker k) (Collision.m2 Q 2) ≤ Collision.m2 G k :=
  Proof.min_m2_le_of_hom φ hk

/-- **Extension descent for `mUnit`**: for any group homomorphism `φ : G →* Q`,
`min (mUnit φ.ker) (mUnit Q) ≤ mUnit G`. -/
theorem min_mUnit_le_of_hom {G : Type u} {Q : Type v} [Group G] [Group Q]
    (φ : G →* Q) :
    min (Collision.mUnit φ.ker) (Collision.mUnit Q) ≤ Collision.mUnit G :=
  Proof.min_mUnit_le_of_hom φ

/-- **Finite `p`-group floor for `m2`**: for every prime `p` and every finite `p`-group `P`,
`m2 (Multiplicative (ZMod p)) 2 ≤ m2 P 2`. -/
theorem m2_zmod_le_of_isPGroup {p : ℕ} [Fact p.Prime] {P : Type u} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    Collision.m2 (Multiplicative (ZMod p)) 2 ≤ Collision.m2 P 2 :=
  Proof.m2_zmod_le_of_isPGroup hP

/-- **Finite `p`-group floor for `mUnit`**: for every prime `p` and every finite `p`-group `P`,
`mUnit (Multiplicative (ZMod p)) ≤ mUnit P`. -/
theorem mUnit_zmod_le_of_isPGroup {p : ℕ} [Fact p.Prime] {P : Type u} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    Collision.mUnit (Multiplicative (ZMod p)) ≤ Collision.mUnit P :=
  Proof.mUnit_zmod_le_of_isPGroup hP

/-- **Residual `p`-group floor for `m2`**: for every prime `p` and every residually-(finite
`p`-group) `G`, `m2 (Multiplicative (ZMod p)) 2 ≤ m2 G 2`. -/
theorem m2_zmod_le_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    (hG : IsResiduallyPGroup p G) :
    Collision.m2 (Multiplicative (ZMod p)) 2 ≤ Collision.m2 G 2 :=
  Proof.m2_zmod_le_of_isResiduallyPGroup hG

/-- **Residual `p`-group floor for `mUnit`**: for every prime `p` and every residually-(finite
`p`-group) `G`, `mUnit (Multiplicative (ZMod p)) ≤ mUnit G`. -/
theorem mUnit_zmod_le_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    (hG : IsResiduallyPGroup p G) :
    Collision.mUnit (Multiplicative (ZMod p)) ≤ Collision.mUnit G :=
  Proof.mUnit_zmod_le_of_isResiduallyPGroup hG

/-! ### Part 2: Sharp `Θ(log p)` collision spectrum on `ℤ/pℤ` -/

/-- **Hadamard determinant bound on `ℤ/pℤ`**: for every prime `p` and finite subsets
`A, B ⊆ Multiplicative (ZMod p)` with `|A| ≥ 2`, `|B| ≥ 2`, and at most one unique product in
`A * B`, we have `p ≤ 2 ^ (|A| + |B| - 2)`. -/
theorem prime_le_two_pow_of_unitSupport_zmod {p : ℕ} [Fact p.Prime]
    {A B : Finset (Multiplicative (ZMod p))}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hu : Collision.uniqueProdCount A B ≤ 1) :
    p ≤ 2 ^ (A.card + B.card - 2) :=
  Proof.prime_le_two_pow_of_unitSupport_zmod hA hB hu

/-- **Logarithmic lower bound on `mUnit (ℤ/pℤ)`**: for every prime `p`,
`⌈log₂ p⌉ + 2 ≤ mUnit (Multiplicative (ZMod p))`. -/
theorem clog_two_add_two_le_mUnit_zmod (p : ℕ) [Fact p.Prime] :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.mUnit (Multiplicative (ZMod p)) :=
  Proof.clog_two_add_two_le_mUnit_zmod p

/-- **Matching logarithmic upper bound on `m1 (ℤ/pℤ; 2)`**: for every prime `p`,
`m1 (Multiplicative (ZMod p)) 2 ≤ 4 ⌊log₂ p⌋ + 1`. -/
theorem m1_zmod_two_le_log (p : ℕ) [Fact p.Prime] :
    Collision.m1 (Multiplicative (ZMod p)) 2 ≤ ((4 * Nat.log 2 p + 1 : ℕ) : ℕ∞) :=
  Proof.m1_zmod_two_le_log p

/-- **Matching logarithmic upper bound on `m2 (ℤ/pℤ; 2)`**: for every prime `p`,
`m2 (Multiplicative (ZMod p)) 2 ≤ 8 ⌊log₂ p⌋ + 2`. -/
theorem m2_zmod_two_le_log (p : ℕ) [Fact p.Prime] :
    Collision.m2 (Multiplicative (ZMod p)) 2 ≤ ((8 * Nat.log 2 p + 2 : ℕ) : ℕ∞) :=
  Proof.m2_zmod_two_le_log p

/-! ### Part 3: Universal logarithmic floor for residually-`p` groups and `SL_n^k(ℤ_p)` -/

/-- **Universal logarithmic unit-defect lower bound for residually-`p` groups**: for every prime
`p` and every residually-(finite `p`-group) `G`, `⌈log₂ p⌉ + 2 ≤ mUnit G`. -/
theorem clog_two_add_two_le_mUnit_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsResiduallyPGroup p G) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.mUnit G :=
  Proof.clog_two_add_two_le_mUnit_of_isResiduallyPGroup hG

/-- **Universal logarithmic collision-spectrum lower bound for residually-`p` groups**: for every
prime `p`, every residually-(finite `p`-group) `G`, and every `k ≥ 2`,
`⌈log₂ p⌉ + 2 ≤ m2 G k`. -/
theorem clog_two_add_two_le_m2_of_isResiduallyPGroup {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsResiduallyPGroup p G) {k : ℕ} (hk : 2 ≤ k) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.m2 G k :=
  Proof.clog_two_add_two_le_m2_of_isResiduallyPGroup hG hk

/-- **Universal logarithmic unit-support lower bound for residually-`p` group rings**: over every
nontrivial semiring `R` without zero divisors and every residually-(finite `p`-group) `G`, every
nontrivial unit pair has total support at least `⌈log₂ p⌉ + 2`. -/
theorem clog_two_add_two_le_unitSupport_of_isResiduallyPGroup
    (R : Type u) {G : Type v} [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    {p : ℕ} [Fact p.Prime] (hG : IsResiduallyPGroup p G) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.unitSupport R G :=
  Proof.clog_two_add_two_le_unitSupport_of_isResiduallyPGroup R hG

/-- Every principal congruence subgroup `SL_n^k(ℤ_p)` (`k ≥ 1`) is residually a finite `p`-group. -/
theorem slnPadicGammaK_isResiduallyPGroup (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    IsResiduallyPGroup p (SLnPadicGammaK n p k) :=
  Proof.slnPadicGammaK_isResiduallyPGroup n p k hk

/-- **Logarithmic unit-defect and non-UP support floor for `SL_n^k(ℤ_p)`**: for every prime `p`,
every `n : ℕ`, and every `k ≥ 1`, `⌈log₂ p⌉ + 2 ≤ mUnit (SL_n^k(ℤ_p)) ≤ m2 (SL_n^k(ℤ_p); 2)`. -/
theorem clog_two_add_two_le_mUnit_slnPadicGammaK (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.mUnit (SLnPadicGammaK n p k) :=
  Proof.clog_two_add_two_le_mUnit_slnPadicGammaK n p k hk

/-- **Logarithmic group-ring unit-support floor for `SL_n^k(ℤ_p)`**: over every nontrivial
semiring `R` without zero divisors, every nontrivial unit pair in `R[SL_n^k(ℤ_p)]` (`k ≥ 1`) has
total support at least `⌈log₂ p⌉ + 2`. -/
theorem clog_two_add_two_le_unitSupport_slnPadicGammaK
    (R : Type u) [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.unitSupport R (SLnPadicGammaK n p k) :=
  Proof.clog_two_add_two_le_unitSupport_slnPadicGammaK R n p k hk

/-! ### Part 4: Quantitative two-monoid bound and exact inclusion-minimality -/

/-- **Quantitative Two-Monoid Witness Theorem**: under the two-monoid hypotheses, the explicit
prefix/suffix pair `(twoMonoidLeft u s ps, twoMonoidRight u s qs)` satisfies
`HasMinMult _ _ 2`. -/
theorem hasMinMult_twoMonoid {G : Type u} [Group G] {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    Collision.HasMinMult (twoMonoidLeft u s ps) (twoMonoidRight u s qs) 2 :=
  Proof.hasMinMult_twoMonoid hu hs ps qs hps_ne hqs_ne hps hqs hpos hneg

/-- **Quantitative Two-Monoid Upper Bound on `m2`**: any group admitting a two-monoid relation
pair `(ps, qs)` satisfies `m2 G 2 ≤ ∑ (pᵢ + 1) + ∑ (qⱼ + 1)`. -/
theorem m2_two_le_of_twoMonoid {G : Type u} [Group G] {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    Collision.m2 G 2 ≤ (((ps.map (· + 1)).sum + (qs.map (· + 1)).sum : ℕ) : ℕ∞) :=
  Proof.m2_two_le_of_twoMonoid hu hs ps qs hps_ne hqs_ne hps hqs hpos hneg

/-- **Exact Inclusion-Minimality of Generic Two-Monoid Supports**: if `1 ∈ ps`, `1 ∈ qs`, and
`(u, s, ps, qs)` has only canonical collisions on the prefix/suffix grid, then no proper nonempty
sub-pair `(A', B')` of `(twoMonoidLeft u s ps, twoMonoidRight u s qs)` satisfies
`HasMinMult A' B' 2`, so `|A'| + |B'| = ∑ (pᵢ + 1) + ∑ (qⱼ + 1)`. -/
theorem twoMonoid_inclusion_minimal {G : Type u} [Group G] {u s : G}
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (h1p : 1 ∈ ps) (h1q : 1 ∈ qs)
    (hcan : HasOnlyCanonicalCollisions u s ps qs
      (List.length_pos_of_ne_nil hps_ne) (List.length_pos_of_ne_nil hqs_ne))
    {A' B' : Finset G}
    (hA' : A' ⊆ twoMonoidLeft u s ps) (hB' : B' ⊆ twoMonoidRight u s qs)
    (hmin : Collision.HasMinMult A' B' 2) :
    A' = twoMonoidLeft u s ps ∧ B' = twoMonoidRight u s qs ∧
      A'.card + B'.card = (ps.map (· + 1)).sum + (qs.map (· + 1)).sum :=
  Proof.twoMonoid_inclusion_minimal ps qs hps_ne hqs_ne hps hqs h1p h1q hcan hA' hB' hmin

end Spectrum.Proved
end
