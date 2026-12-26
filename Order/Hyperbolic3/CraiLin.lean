module

public import Order.Hyperbolic3.Statement
public import Order.Hyperbolic3.Weeks
public import Order.Hyperbolic3.M003
public import Order.Hyperbolic3.PadicTorsionFree
public import Order.Hyperbolic3.PadicEmbeddings
public import Order.Hyperbolic3.SL2Padic3Ravel
public import Order.Hyperbolic3.MinimalQuotient

/-!
# Closed hyperbolic 3-manifold groups without unique products and p-adic corollaries

Collects the 14 headline theorems in `namespace Collision.CraiLin.Proved`, stated on the
definitions of `Order.Hyperbolic3.Statement`.
-/

@[expose] public section

namespace Collision.CraiLin.Proved

/-- **Theorem 1a (Weeks manifold relators).** -/
theorem weeksGroup_relators :
    weeksGenA ^ 2 * weeksGenB ^ 2 * weeksGenA ^ 2 * weeksGenB⁻¹ * weeksGenA * weeksGenB⁻¹ = 1 ∧
    weeksGenA ^ 2 * weeksGenB ^ 2 * weeksGenA⁻¹ * weeksGenB * weeksGenA⁻¹ * weeksGenB ^ 2 = 1 :=
  Collision.CraiLin.Proof.weeksGroup_relators

/-- **Theorem 1b (Weeks manifold fails `UniqueProds`).** -/
theorem weeksGroup_not_uniqueProds : ¬ UniqueProds WeeksGroup :=
  Collision.CraiLin.Proof.weeksGroup_not_uniqueProds

/-- **Theorem 1c (Weeks manifold group is torsion-free).** -/
theorem weeksGroup_isMulTorsionFree : IsMulTorsionFree WeeksGroup :=
  Collision.CraiLin.Proof.weeksGroup_isMulTorsionFree

/-- **Theorem 2a (`m003(-4,3)` relators).** -/
theorem m003Group_relators :
    m003GenA * m003GenB * m003GenA * m003GenB * m003GenA⁻¹ * m003GenB ^ 2 * m003GenA⁻¹ *
        m003GenB = 1 ∧
    (m003GenA ^ 2 * m003GenB * m003GenA⁻¹ * m003GenB) ^ 3 * m003GenA ^ 2 * m003GenB⁻¹ = 1 :=
  Collision.CraiLin.Proof.m003Group_relators

/-- **Theorem 2b (`m003(-4,3)` fails `UniqueProds`).** -/
theorem m003Group_not_uniqueProds : ¬ UniqueProds M003Group :=
  Collision.CraiLin.Proof.m003Group_not_uniqueProds

/-- **Theorem 2c (`m003(-4,3)` group is torsion-free).** -/
theorem m003Group_isMulTorsionFree : IsMulTorsionFree M003Group :=
  Collision.CraiLin.Proof.m003Group_isMulTorsionFree

/-- **Corollary 3a (Failure of the saturable analogue of Craig–Linnell, split form).** -/
theorem sl2PadicIwahori_five_not_uniqueProds [Fact (Nat.Prime 5)] :
    ¬ UniqueProds (SL2PadicIwahori 5) :=
  Collision.CraiLin.Proof.sl2PadicIwahori_five_not_uniqueProds

/-- **Theorem 3b (Torsion-freeness of `SL2PadicIwahori 5`).** -/
theorem sl2PadicIwahori_five_isMulTorsionFree [Fact (Nat.Prime 5)] :
    IsMulTorsionFree (SL2PadicIwahori 5) :=
  Collision.CraiLin.Proof.sl2PadicIwahori_five_isMulTorsionFree

/-- **Theorem 3c (Index-5 uniform subgroup).** -/
theorem sl2PadicGamma1_five_normal_index_in_iwahori [Fact (Nat.Prime 5)] :
    ((SL2PadicGamma1 5).subgroupOf (SL2PadicIwahori 5)).Normal ∧
    ((SL2PadicGamma1 5).subgroupOf (SL2PadicIwahori 5)).index = 5 :=
  Collision.CraiLin.Proof.sl2PadicGamma1_five_normal_index_in_iwahori

/-- **Corollary 4a (Failure of the saturable analogue of Craig–Linnell, non-split form).** -/
theorem sl1QuatPadicGamma1_five_not_uniqueProds [Fact (Nat.Prime 5)] :
    ¬ UniqueProds SL1QuatPadicGamma1Five :=
  Collision.CraiLin.Proof.sl1QuatPadicGamma1_five_not_uniqueProds

/-- **Theorem 4b (Torsion-freeness of `SL1QuatPadicGamma1Five`).** -/
theorem sl1QuatPadicGamma1_five_isMulTorsionFree [Fact (Nat.Prime 5)] :
    IsMulTorsionFree SL1QuatPadicGamma1Five :=
  Collision.CraiLin.Proof.sl1QuatPadicGamma1_five_isMulTorsionFree

/-- **Theorem 5a (Dyadic non-diffuseness of `SL₂¹(ℤ₃)`).** -/
theorem sl2PadicGamma1_three_exists_ravel [Fact (Nat.Prime 3)] :
    ∃ A : Finset (SL2PadicGamma1 3), Collision.IsRavel A ∧ A.card = 22 :=
  Collision.CraiLin.Proof.sl2PadicGamma1_three_exists_ravel

/-- **Theorem 5b (Non-diffuseness of `SL₂¹(ℤ₃)`).** -/
theorem sl2PadicGamma1_three_not_diffuse [Fact (Nat.Prime 3)] :
    ¬ Collision.Diffuse (SL2PadicGamma1 3) :=
  Collision.CraiLin.Proof.sl2PadicGamma1_three_not_diffuse

/-- **Theorem 6 (Equal-scale and quotient non-UP reduction for minimal non-UP pairs).** -/
theorem minimal_nonUP_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)]
    (A B : Finset G) (hAB : NoUniqueProd A B)
    (hmin : ∀ A' B' : Finset G, NoUniqueProd A' B' → A.card + B.card ≤ A'.card + B'.card) :
    ((A.image (QuotientGroup.mk' N)).card = 1 ↔ (B.image (QuotientGroup.mk' N)).card = 1) ∧
    (1 < (A.image (QuotientGroup.mk' N)).card →
      NoUniqueProd (A.image (QuotientGroup.mk' N)) (B.image (QuotientGroup.mk' N))) :=
  Collision.CraiLin.Proof.minimal_nonUP_quotient N A B hAB hmin

end Collision.CraiLin.Proved
