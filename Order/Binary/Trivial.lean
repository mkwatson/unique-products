module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Field.ZMod

/-! A UP group has only singleton supports for a pair of inverse units
over every nonzero ring without zero divisors. -/

@[expose] public section

namespace Cross
open MonoidAlgebra Finset

/-- Every two-sided unit over the binary field has singleton support. -/
def Trivial (G : Type*) [Group G] : Prop :=
  ∀ u v : MonoidAlgebra (ZMod 2) G, u * v = 1 → v * u = 1 → u.coeff.support.card = 1

theorem trivial {G R : Type*} [Group G] [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (h : UniqueProds G) (x y : MonoidAlgebra R G) (e : x * y = 1) :
    x.coeff.support.card = 1 ∧ y.coeff.support.card = 1 := by
  classical
  have ha : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0
    have : x = 0 := coeff_injective h0
    simp [this] at e)
  have hb : y.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0
    have : y = 0 := coeff_injective h0
    simp [this] at e)
  have forced (p : G × G) (hp : p ∈ x.coeff.support ×ˢ y.coeff.support)
      (u : UniqueMul x.coeff.support y.coeff.support p.1 p.2) : p.1 * p.2 = 1 := by
    obtain ⟨a, b⟩ := Finset.mem_product.mp hp
    have eq := coeff_mul_mul_of_uniqueMul u
    have nz := mul_ne_zero (Finsupp.mem_support_iff.mp a) (Finsupp.mem_support_iff.mp b)
    by_contra ne
    rw [e, one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm ne)] at eq
    exact nz eq.symm
  have h2 := UniqueProds.toTwoUniqueProds_of_group (G := G)
  by_contra bad
  have big : 1 < x.coeff.support.card * y.coeff.support.card := by
    rw [Nat.one_lt_mul_iff]
    exact ⟨card_pos.mpr ha, card_pos.mpr hb, by
      have := card_pos.mpr ha
      have := card_pos.mpr hb
      omega⟩
  obtain ⟨p, hp, q, hq, pq, up, uq⟩ := h2.uniqueMul_of_one_lt_card big
  have eq := (forced q hq uq).trans (forced p hp up).symm
  have me := Finset.mem_product.mp hq
  exact pq (Prod.ext (up me.1 me.2 eq).1.symm (up me.1 me.2 eq).2.symm)

end Cross
