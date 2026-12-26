module

public import Order.Flagship2

/-!
# The four headline statements, written out

Each `example` restates a headline theorem with its hypotheses spelled out in terms of the
definitions in `Order.Flagship2.Charter`, and closes it with the theorem proved in
`Order.Flagship2`. This checks that the proofs establish exactly the displayed statements and
nothing weaker.
-/

@[expose] public section

namespace QuantitativeCollision.CharterMatch

universe u v

/-- A group has the unique product property exactly when its collision capacity is `1`. -/
example (G : Type u) [Group G] : UniqueProds G ↔ collisionCapacity G = 1 :=
  Proofs.uniqueProds_iff_capacity_eq_one G

/-- Over a commutative domain, `m_unit(G)` bounds the support of every nontrivial unit pair. -/
example (R : Type v) [CommRing R] [IsDomain R] (G : Type u) [Group G] :
    mUnit G ≤ unitSupport R G :=
  Proofs.mUnit_le_unitSupport R G

/-- A finite-index diffuse or left-orderable subgroup bounds the collision capacity. -/
example {G : Type u} [Group G] (H : Subgroup G) (hfin : H.index ≠ 0)
    (hH : Diffuse H ∨ LeftOrderable H) : collisionCapacity G ≤ (H.index : ℕ∞) :=
  Proofs.flagship1a_coset_ceiling H hfin hH

/-- Flagship 2: capacity exactly `2`, finite `m_unit`, and only trivial units over every
domain, for hyperbolic `D_∞`-affine groups. -/
example {G : Type u} [Group G] (htf : IsMulTorsionFree G)
    (π : G →* DihedralGroup 0) (hsurj : Function.Surjective π)
    (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
    (a_s a_t : G) (hs : π a_s = DihedralGroup.sr 0) (ht : π a_t = DihedralGroup.sr 1)
    (hdet_s : (conjMatrix π.ker e a_s).det = -1)
    (hdet_t : (conjMatrix π.ker e a_t).det = -1)
    (hhyp : 2 < |(conjMatrix π.ker e a_s * conjMatrix π.ker e a_t).trace|) :
    collisionCapacity G = 2 ∧ mUnit G ≠ ⊤ ∧
      ∀ (R : Type v) [CommRing R] [IsDomain R], unitSupport R G = ⊤ :=
  Proofs.flagship2_hyperbolic_dihedral_separation htf π hsurj e a_s a_t hs ht hdet_s hdet_t hhyp

end QuantitativeCollision.CharterMatch
