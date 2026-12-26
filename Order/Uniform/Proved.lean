module

public import Order.Uniform.Statement
public import Order.Uniform.TorsionFree
public import Order.Uniform.SL2Three
public import Order.Uniform.OddSplit
public import Order.Uniform.TwoAdic
public import Order.Uniform.OddQuat

/-!
# Uniform pro-`p` groups and `p`-adic quaternion congruence subgroups without unique products

Re-exports all 13 headline theorems in `namespace Collision.Uniform.Proved` on the definitions of
`Order.Uniform.Statement` and `Collision`:

* Torsion-freeness of `SLnPadicGammaK` and `SL1QuatPadicGammaK` (`Order.Uniform.TorsionFree`).
* Failure of `UniqueProds` and `Collision.Diffuse` in the uniform pro-`p` groups `SL_n^k(ℤ_p)`
  (`n ≥ 2`; `k ≥ 1` for odd `p`, `k ≥ 2` for `p = 2`), witnessed by a 2-generated subgroup of
  `SL_2^k(ℤ_p)` (`Order.Uniform.OddSplit`, `Order.Uniform.SL2Three`, `Order.Uniform.TwoAdic`).
  Uniformity of `SL_n^k(ℤ_p)` is a standard paper fact (Dixon, du Sautoy, Mann, and Segal,
  *Analytic Pro-p Groups*, Theorem 5.2 with Proposition 4.31(ii) via the determinant).
* Failure of `UniqueProds` and `Collision.Diffuse` in the congruence subgroups `SL1QuatPadicGammaK`
  of the norm-one group of a `p`-adic quaternion division algebra (maximal order for odd `p` and
  `k ≥ 1`, Lipschitz order for `p = 2` and `k ≥ 2`) (`Order.Uniform.OddQuat`,
  `Order.Uniform.TwoAdic`).
-/

@[expose] public section

namespace Collision.Uniform.Proved

/-- Torsion-freeness of `SL_n^k(ℤ_p)`: for every `n`, prime `p`, and congruence depth `k` with
`k ≥ 1` for odd `p` or `k ≥ 2` for `p = 2`, the uniform pro-`p` group `SL_n^k(ℤ_p)` is
torsion-free. -/
theorem slnPadicGammaK_isMulTorsionFree (n p k : ℕ) [Fact p.Prime]
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    IsMulTorsionFree (SLnPadicGammaK n p k) :=
  Proof.slnPadicGammaK_isMulTorsionFree n p k hpk

/-- Torsion-freeness of `SL1QuatPadicGammaK p k a c`: for every prime `p`, parameters
`a, c ∈ ℤ_p`, and congruence depth `k` with `k ≥ 1` for odd `p` or `k ≥ 2` for `p = 2`, the
congruence subgroup `SL1QuatPadicGammaK p k a c` of the norm-one group of `QuatOrderPadic p a c`
is torsion-free. -/
theorem sl1QuatPadicGammaK_isMulTorsionFree (p k : ℕ) [Fact p.Prime] (a c : ℤ_[p])
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    IsMulTorsionFree (SL1QuatPadicGammaK p k a c) :=
  Proof.sl1QuatPadicGammaK_isMulTorsionFree p k a c hpk

/-- Refutation of the Craig-Linnell conjecture in `SL₂^k(ℤ_p)` for odd `p`: for every odd prime
`p` and every `k ≥ 1`, the uniform pro-`p` group `SL₂^k(ℤ_p)` fails `UniqueProds`. -/
theorem sl2PadicGammaK_odd_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ¬ UniqueProds (SLnPadicGammaK 2 p k) :=
  Proof.sl2PadicGammaK_odd_not_uniqueProds p k hp2 hk

/-- Refutation of the Craig-Linnell conjecture in `SL₂^k(ℤ₂)`: for every `k ≥ 2`, the uniform
pro-`2` group `SL₂^k(ℤ₂)` fails `UniqueProds`. -/
theorem sl2PadicGammaK_two_not_uniqueProds [Fact (Nat.Prime 2)] (k : ℕ) (hk : 2 ≤ k) :
    ¬ UniqueProds (SLnPadicGammaK 2 2 k) :=
  Proof.sl2PadicGammaK_two_not_uniqueProds k hk

/-- Refutation of the Craig-Linnell conjecture in `SL_n^k(ℤ_p)` for all `n ≥ 2` and all primes
`p`: for every `n ≥ 2`, every prime `p`, and every `k` with `k ≥ 1` for odd `p` or `k ≥ 2` for
`p = 2`, the uniform pro-`p` group `SL_n^k(ℤ_p)` fails `UniqueProds`. -/
theorem slnPadicGammaK_not_uniqueProds (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    ¬ UniqueProds (SLnPadicGammaK n p k) :=
  Proof.slnPadicGammaK_not_uniqueProds n p k hn hpk

/-- Non-diffuseness of `SL_n^k(ℤ_p)` for all `n ≥ 2` and all primes `p`: every uniform principal
congruence group `SL_n^k(ℤ_p)` (`n ≥ 2`, `k ≥ 1` for odd `p`, `k ≥ 2` for `p = 2`) fails
`Collision.Diffuse`. -/
theorem slnPadicGammaK_not_diffuse (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    ¬ Collision.Diffuse (SLnPadicGammaK n p k) :=
  Proof.slnPadicGammaK_not_diffuse n p k hn hpk

/-- Every uniform principal congruence group `SL₂^k(ℤ_p)` (`k ≥ 1` for odd `p`, `k ≥ 2` for
`p = 2`) contains a 2-generated subgroup `⟨u, s⟩` failing `UniqueProds`. -/
theorem exists_twoGen_subgroup_sl2PadicGammaK_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    ∃ u s : SLnPadicGammaK 2 p k,
      ¬ UniqueProds (Subgroup.closure ({u, s} : Set (SLnPadicGammaK 2 p k))) :=
  Proof.exists_twoGen_subgroup_sl2PadicGammaK_not_uniqueProds p k hpk

/-- The uniform pro-`5` group `SLnPadicGammaK 2 5 1` does not have the unique product property. -/
theorem sl2PadicGamma1_five_not_uniqueProds [Fact (Nat.Prime 5)] :
    ¬ UniqueProds (SLnPadicGammaK 2 5 1) :=
  Proof.sl2PadicGamma1_five_not_uniqueProds

/-- The uniform pro-`3` group `SLnPadicGammaK 2 3 1` does not have the unique product property. -/
theorem sl2PadicGamma1_three_not_uniqueProds [Fact (Nat.Prime 3)] :
    ¬ UniqueProds (SLnPadicGammaK 2 3 1) :=
  Proof.sl2PadicGamma1_three_not_uniqueProds

/-- Failure of `UniqueProds` in congruence subgroups of the norm-one group of a `p`-adic quaternion
division algebra (odd `p`): for every odd prime `p`, every `a ∈ ℤ_p` which is not a square modulo
`p` (so that `(a, p / ℚ_p)` is the `p`-adic quaternion division algebra `D_p`), and every `k ≥ 1`,
the congruence subgroup `SL1QuatPadicGammaK p k a (p : ℤ_[p])` fails `UniqueProds`. -/
theorem sl1QuatPadicGammaK_odd_not_uniqueProds (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a : ℤ_[p]) (ha : ¬ IsSquare (PadicInt.toZMod a)) (hk : 1 ≤ k) :
    ¬ UniqueProds (SL1QuatPadicGammaK p k a (p : ℤ_[p])) :=
  Proof.sl1QuatPadicGammaK_odd_not_uniqueProds p k hp2 a ha hk

/-- Failure of `UniqueProds` in congruence subgroups of the norm-one group of the Lipschitz order
in the `2`-adic quaternion division algebra: for every `k ≥ 2`,
`SL1QuatPadicGammaK 2 k (-1) (-1)` fails `UniqueProds`. -/
theorem sl1QuatPadicGammaK_two_not_uniqueProds [Fact (Nat.Prime 2)] (k : ℕ) (hk : 2 ≤ k) :
    ¬ UniqueProds (SL1QuatPadicGammaK 2 k (-1 : ℤ_[2]) (-1 : ℤ_[2])) :=
  Proof.sl1QuatPadicGammaK_two_not_uniqueProds k hk

/-- Non-diffuseness of congruence subgroups of the norm-one group of a `p`-adic quaternion
division algebra (odd `p`): for every odd prime `p`, non-square `a mod p`, and `k ≥ 1`,
`SL1QuatPadicGammaK p k a (p : ℤ_[p])` fails `Collision.Diffuse`. -/
theorem sl1QuatPadicGammaK_odd_not_diffuse (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a : ℤ_[p]) (ha : ¬ IsSquare (PadicInt.toZMod a)) (hk : 1 ≤ k) :
    ¬ Collision.Diffuse (SL1QuatPadicGammaK p k a (p : ℤ_[p])) :=
  Proof.sl1QuatPadicGammaK_odd_not_diffuse p k hp2 a ha hk

/-- Non-diffuseness of congruence subgroups of the norm-one group of the Lipschitz order in the
`2`-adic quaternion division algebra: for every `k ≥ 2`, `SL1QuatPadicGammaK 2 k (-1) (-1)` fails
`Collision.Diffuse`. -/
theorem sl1QuatPadicGammaK_two_not_diffuse [Fact (Nat.Prime 2)] (k : ℕ) (hk : 2 ≤ k) :
    ¬ Collision.Diffuse (SL1QuatPadicGammaK 2 k (-1 : ℤ_[2]) (-1 : ℤ_[2])) :=
  Proof.sl1QuatPadicGammaK_two_not_diffuse k hk

end Collision.Uniform.Proved
end
