module

public import Order.HigherRank.H0Units.CharZeroTransfer
public import Order.HigherRank.H0Units.PadicClosure
public import Order.HigherRank.H0Units.Structural
public import Order.HigherRank.H0Units.WeightedFiltration
public import Order.HigherRank.H0Units.WitnessNonUP
public import Order.HigherRank.H0Units.WitnessSubgroup

/-!
# Zero divisors, `2`-adic closure, and unit obstructions for `H₀ ≤ SL₃(ℤ)`

Collects all twelve headline theorems in the namespace `H0Units.Proved`, stated on the
definitions of `Order.HigherRank.H0Units.Basic`.
-/

@[expose] public section

namespace H0Units.Proved

universe v

/-- `H₀` is a torsion-free finite-index subgroup of `SL₃(ℤ)` containing `Γ(4)` with index `4`. -/
theorem h0_finiteIndex_and_torsionFree :
    H0.FiniteIndex ∧ IsMulTorsionFree H0 ∧ ((Gamma 4).subgroupOf H0).index = 4 :=
  H0Units.h0_finiteIndex_and_torsionFree_proved

/-- The `2`-adic closure `H0Padic ≤ SL₃(ℤ₂)` is torsion-free. -/
theorem h0Padic_torsionFree : IsMulTorsionFree H0Padic :=
  H0Units.h0Padic_torsionFree_proved

/-- For every `k ≥ 2`, `H₀` and `H0Padic` have the same reduction modulo `2^k`. -/
theorem h0_dense_mod_pow_two (k : ℕ) (hk : 2 ≤ k) :
    H0.map (modPow2Hom k) = H0Padic.map (modPow2PadicHom k) :=
  H0Units.h0_dense_mod_pow_two_proved k hk

/-- Characteristic-`2` zero-divisor freedom for `H0Padic`. -/
theorem h0Padic_noZeroDivisors_char2 (k : Type*) [Field k] [CharP k 2] :
    NoZeroDivisors (MonoidAlgebra k H0Padic) :=
  H0Units.WeightedFiltration.h0Padic_noZeroDivisors_char2_proved k

/-- Characteristic-`2` zero-divisor freedom for `H₀`. -/
theorem h0_noZeroDivisors_char2 (k : Type*) [Field k] [CharP k 2] :
    NoZeroDivisors (MonoidAlgebra k H0) :=
  H0Units.WeightedFiltration.h0_noZeroDivisors_char2_proved k

/-- Characteristic-`0` zero-divisor freedom for `H0Padic`. -/
theorem h0Padic_noZeroDivisors_charZero (K : Type*) [Field K] [CharZero K] :
    NoZeroDivisors (MonoidAlgebra K H0Padic) :=
  H0Units.noZeroDivisors_charZero_of_charP 2 (by decide)
    (fun k _ _ => h0Padic_noZeroDivisors_char2 k) K

/-- Characteristic-`0` zero-divisor freedom for `H₀`. -/
theorem h0_noZeroDivisors_charZero (K : Type*) [Field K] [CharZero K] :
    NoZeroDivisors (MonoidAlgebra K H0) :=
  H0Units.noZeroDivisors_charZero_of_charP 2 (by decide)
    (fun k _ _ => h0_noZeroDivisors_char2 k) K

/-- Higher-rank non-UP / zero-divisor contrast for `H₀`. -/
theorem h0_nonUP_yet_noZeroDivisors :
    H0.FiniteIndex ∧
      IsMulTorsionFree H0 ∧
      ¬ UniqueProds H0 ∧
      NoZeroDivisors (MonoidAlgebra (ZMod 2) H0) ∧
      NoZeroDivisors (MonoidAlgebra ℚ H0) ∧
      NoZeroDivisors (MonoidAlgebra ℂ H0) :=
  ⟨h0_finiteIndex_and_torsionFree.1,
   h0_finiteIndex_and_torsionFree.2.1,
   H0Units.h0_not_uniqueProds_proved,
   h0_noZeroDivisors_char2 (ZMod 2),
   h0_noZeroDivisors_charZero ℚ,
   h0_noZeroDivisors_charZero ℂ⟩

/-- Every congruence homomorphism from `H₀` into a finite `ℓ`-group (`ℓ ≠ 2`) is trivial. -/
theorem h0_congruence_hom_to_oddPGroup_trivial
    {P : Type*} [Group P] [Finite P] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hP : IsPGroup ℓ P)
    (φ : H0 →* P)
    (hcong : ∃ M : ℕ, 1 ≤ M ∧ ∀ g : H0, (g : SL3Z) ∈ Gamma M → φ g = 1) :
    φ = 1 :=
  H0Units.h0_congruence_hom_to_oddPGroup_trivial_proved hℓ hℓ2 hP φ hcong

/-- Trivial units and exact capacity `κ(P) = 2` on the non-UP witness subgroup `P ≤ H₀`. -/
theorem witnessSubgroup_not_uniqueProds_and_hasTrivialUnits :
    ¬ UniqueProds witnessSubgroup ∧
      Collision.collisionCapacity witnessSubgroup = 2 ∧
      ∀ (R : Type v) [CommRing R] [IsDomain R], Collision.HasTrivialUnits R witnessSubgroup :=
  H0Units.WitnessSubgroup.witnessSubgroup_not_uniqueProds_and_hasTrivialUnits_proved

/-- Every abelian normal subgroup of `H₀` is trivial. -/
theorem h0_no_nontrivial_abelian_normal_subgroup
    (N : Subgroup H0) (hN : N.Normal) (hcomm : ∀ a b : N, a * b = b * a) :
    N = ⊥ :=
  H0Units.h0_no_nontrivial_abelian_normal_subgroup_proved N hN hcomm

/-- `H₀` admits no extension `1 → ℤⁿ → H₀ → *_{i : ι} C₂ → 1`. -/
theorem h0_no_universalCoxeter_extension
    (ι : Type*) (n : ℕ)
    (π : H0 →* Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) :
    IsEmpty (π.ker ≃* Multiplicative (Fin n → ℤ)) :=
  H0Units.h0_no_universalCoxeter_extension_proved ι n π

end H0Units.Proved
