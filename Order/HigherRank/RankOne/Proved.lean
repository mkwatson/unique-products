module

public import Order.HigherRank.RankOne.Ravel
public import Order.HigherRank.RankOne.Residual

/-!
# Rank one: `SL₂¹(ℤ₅)` is not diffuse, and two residually-`p` lemmas

The four headline theorems, in `namespace Collision.BW14.Proved`, on the standard axioms alone:

* `sl2PadicGamma1_five_exists_ravel` and `sl2PadicGamma1_five_not_diffuse`: the
  3-dimensional rank-1 uniform pro-`5` group `SL₂¹(ℤ₅)` contains an explicit 20-matrix ravel and is
  not diffuse.
* `isResiduallyP_exists_surj_zmod`: every nontrivial residually-`p` group surjects
  onto `Multiplicative (ZMod p)`.
* `biPrime_isMulTorsionFree`: every group that is simultaneously residually-`p` and
  residually-`q` for distinct primes `p ≠ q` is torsion-free.
-/

@[expose] public section

namespace Collision.BW14.Proved

/-- **Abelianization obstruction.** Every nontrivial residually-`p` group admits a
surjective homomorphism onto `ℤ/pℤ`. -/
theorem isResiduallyP_exists_surj_zmod {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsResiduallyP p G) [Nontrivial G] :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ :=
  Collision.BW14.Proof.isResiduallyP_exists_surj_zmod hp hG

/-- **Bi-prime torsion-freeness.** Every group that is simultaneously residually-`p`
and residually-`q` for two distinct primes `p ≠ q` is torsion-free. -/
theorem biPrime_isMulTorsionFree {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hGp : IsResiduallyP p G) (hGq : IsResiduallyP q G) :
    IsMulTorsionFree G :=
  Collision.BW14.Proof.biPrime_isMulTorsionFree hp hq hpq hGp hGq

/-- **`SL₂¹(ℤ₅)` is not diffuse.** The 3-dimensional
uniform pro-`5` group `SL₂¹(ℤ₅)` contains an explicit 20-matrix ravel (inside an index-5 cover of
the closed hyperbolic 3-manifold `m003(-4,3)`), and is therefore not diffuse. -/
theorem sl2PadicGamma1_five_exists_ravel [Fact (Nat.Prime 5)] :
    ∃ A : Finset (SL2PadicGamma1 5), Collision.IsRavel A ∧ A.card = 20 :=
  Collision.BW14.Proof.sl2PadicGamma1_five_exists_ravel

/-- Corollary: the uniform pro-`5` group `SL₂¹(ℤ₅)` is not diffuse. -/
theorem sl2PadicGamma1_five_not_diffuse [Fact (Nat.Prime 5)] :
    ¬ Collision.Diffuse (SL2PadicGamma1 5) :=
  Collision.BW14.Proof.sl2PadicGamma1_five_not_diffuse

end Collision.BW14.Proved
