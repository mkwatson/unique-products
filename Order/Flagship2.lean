module

public import Order.Flagship2.CharterBridge
public import Order.Flagship2.Reflection
public import Order.Flagship2.TwoGlide
public import Order.Flagship2.RotationCeiling
public import Order.Flagship2.WidthDescent

/-!
# Flagship Theorem 2: Universal unit-collision separation for hyperbolic `D_∞`-affine groups

Root module proving the headline theorem
`QuantitativeCollision.Proofs.flagship2_hyperbolic_dihedral_separation` on top of the `Collision`
library, uniformly across positive (`tr ≥ 6`) and negative (`tr ≤ -6`) hyperbolic traces.

## Module architecture

* `Order.Flagship2.CharterBridge`: bridges the `Charter` definitions to `Collision` and proves
  `uniqueProds_iff_capacity_eq_one`, `mUnit_le_unitSupport`, and `flagship1a_coset_ceiling`.
* `Order.Flagship2.Reflection`: torsion-free `GL₂(ℤ)` reflection normalization, trace identity
  `tr(σ_s σ_t) + 2 = 4 φ_s(y_t) φ_t(y_s)`, transversality, and linear independence of
  `-1`-eigenvectors.
* `Order.Flagship2.TwoGlide`: geometric two-glide construction proving `¬ UniqueProds G`.
* `Order.Flagship2.RotationCeiling`: extension closure of `Collision.IsLeftOrderable` and the index-2
  rotation subgroup ceiling `Collision.collisionCapacity G ≤ 2`.
* `Order.Flagship2.LaurentWidth`: directional widths in `k[ℤ²]`, transverse width comparison, and the
  parity-protected block determinant `Δ_r(f, g)`.
* `Order.Flagship2.DihedralPeel`: dihedral coordinates `Lattice × ℤ ≃ G`, adjugate blocks, alternating
  peeling, and single-coset monomials.
* `Order.Flagship2.CutInvariant`: UFD content, flag volumes, relative indices, stabilizing rays, and
  local cut margin bounds.
* `Order.Flagship2.WidthDescent`: width-gain inequality, strict meter growth, and
  `Collision.HasTrivialUnits R G` over every commutative integral domain `R`.
-/

@[expose] public section

namespace QuantitativeCollision.Proofs

open Flagship2

universe u v

/-- **Flagship 2 (Universal unit-collision separation for hyperbolic `D_∞`-affine groups).**
Every torsion-free extension `1 → L → G → D_∞ → 1` with `L ≃* ℤ²` whose two reflection
generators act on `L` by reflections `σ_s, σ_t ∈ GL₂(ℤ)` with `|tr(σ_s σ_t)| > 2` has
exact collision capacity `κ(G) = 2` (so `m_unit(G) < ⊤`), yet `R[G]` has only trivial units
(`u_R(G) = ⊤`) over every commutative integral domain `R`. -/
theorem flagship2_hyperbolic_dihedral_separation {G : Type u} [Group G]
    (htf : IsMulTorsionFree G)
    (π : G →* DihedralGroup 0) (_hsurj : Function.Surjective π)
    (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
    (a_s a_t : G) (hs : π a_s = DihedralGroup.sr 0) (ht : π a_t = DihedralGroup.sr 1)
    (hdet_s : (conjMatrix π.ker e a_s).det = -1)
    (hdet_t : (conjMatrix π.ker e a_t).det = -1)
    (hhyp : 2 < |(conjMatrix π.ker e a_s * conjMatrix π.ker e a_t).trace|) :
    QuantitativeCollision.collisionCapacity G = 2 ∧
      QuantitativeCollision.mUnit G ≠ ⊤ ∧
      ∀ (R : Type v) [CommRing R] [IsDomain R], QuantitativeCollision.unitSupport R G = ⊤ := by
  -- Step 1: Normalize both reflection lifts using torsion-freeness.
  obtain ⟨Ls, hMs⟩ := normalize_reflection htf π e a_s 0 hs hdet_s
  obtain ⟨Lt, hMt⟩ := normalize_reflection htf π e a_t 1 ht hdet_t
  have hhyp' : 2 < |(conjMatrix π.ker e Ls.gen * conjMatrix π.ker e Lt.gen).trace| := by
    rwa [hMs, hMt]
  -- Step 2: Deduce transversality (`tr ≠ -2`) and independent `-1`-eigenvectors (`tr ≠ 2`).
  have htrans : Transverse Ls.axis Lt.axis :=
    transverse_of_hyperbolic Ls.axis Lt.axis Ls.mat_eq Lt.mat_eq hhyp'
  have hflip : Ls.axis.flipVec.1 * Lt.axis.flipVec.2 -
      Ls.axis.flipVec.2 * Lt.axis.flipVec.1 ≠ 0 :=
    flipVec_det_ne_zero Ls.axis Lt.axis Ls.mat_eq Lt.mat_eq hhyp'
  -- Step 3: Two-glide failure of `UniqueProds`, giving `κ(G) ≥ 2` and `m_unit(G) < ⊤`.
  have hnonUP : ¬ UniqueProds G :=
    not_uniqueProds_of_reflectionLifts π e Ls Lt hflip
  have hge2 : (2 : ℕ∞) ≤ Collision.collisionCapacity G :=
    Collision.two_le_collisionCapacity_of_not_uniqueProds hnonUP
  have hmUnit : Collision.mUnit G ≠ ⊤ := fun htop ↦
    hnonUP (Collision.uniqueProds_iff_mUnit_eq_top.mpr htop)
  -- Step 4: Index-2 left-orderable rotation subgroup ceiling `κ(G) ≤ 2`.
  have hle2 : Collision.collisionCapacity G ≤ 2 :=
    collisionCapacity_le_two_of_dihedral π e a_s hs
  -- Step 5: Trivial units over every commutative integral domain via width descent.
  rw [collisionCapacity_eq, mUnit_eq]
  refine ⟨le_antisymm hle2 hge2, hmUnit, fun R _ _ ↦ ?_⟩
  rw [unitSupport_eq]
  exact Collision.hasTrivialUnits_iff_unitSupport_eq_top.mp
    (hasTrivialUnits_of_reflectionLifts π e Ls Lt htrans R)

end QuantitativeCollision.Proofs
