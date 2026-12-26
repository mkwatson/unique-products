module

public import Order.HigherRank.RankOne.Basic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Residual-`p` structural lemmas

Two structural facts about residually-`p` groups:

* `isResiduallyP_exists_surj_zmod`: every nontrivial residually-`p` group surjects onto
  `Multiplicative (ZMod p)`.
* `biPrime_isMulTorsionFree`: every group that is residually-`p` and residually-`q` for distinct
  primes `p ≠ q` is torsion-free.

We also record `isResiduallyP_of_injective_prime`: for a prime `p`, residual-`p` passes to
subgroups. The primality hypothesis cannot be dropped (take `p = 6`, `G = ℤ/6ℤ`, `H = ℤ/2ℤ`).
-/

@[expose] public section

namespace Collision.BW14.Proof

open Subgroup

/-- Prime-hypothesis pullback of `IsResiduallyP` along an injective homomorphism. -/
theorem isResiduallyP_of_injective_prime {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hp : p.Prime) (hG : IsResiduallyP p G) (f : H →* G) (hf : Function.Injective f) :
    IsResiduallyP p H := by
  intro h hh
  have hfh : f h ≠ 1 := fun h1 => hh (hf (h1.trans (map_one f).symm))
  obtain ⟨N, hN, k, hidx, hmem⟩ := hG (f h) hfh
  have : N.Normal := hN
  have hMnorm : (N.comap f).Normal := hN.comap f
  have hcardQ : Nat.card (G ⧸ N) = p ^ k := by
    simpa [Subgroup.index] using hidx
  have : Finite (G ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero k hp.ne_zero)
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : φ.ker = N.comap f := by
    ext x
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  let e : H ⧸ N.comap f ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  have hcardM : (N.comap f).index = Nat.card φ.range := by
    change Nat.card (H ⧸ N.comap f) = Nat.card φ.range
    exact Nat.card_congr e.toEquiv
  have hdvd : (N.comap f).index ∣ p ^ k := by
    rw [hcardM, ← hcardQ]
    exact Subgroup.card_subgroup_dvd_card φ.range
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨N.comap f, hMnorm, m, hm, hmem⟩

/-- Every nontrivial residually-`p` group admits a surjective homomorphism
onto `Multiplicative (ZMod p)`. -/
theorem isResiduallyP_exists_surj_zmod {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsResiduallyP p G) [Nontrivial G] :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN, k, hidx, hgn⟩ := hG g hg
  have : N.Normal := hN
  have hcardQ : Nat.card (G ⧸ N) = p ^ k := by
    simpa [Subgroup.index] using hidx
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk, pow_zero] at hidx
    have htop : N = ⊤ := Subgroup.index_eq_one.mp hidx
    exact hgn (htop ▸ Subgroup.mem_top g)
  have : Finite (G ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero k hp.ne_zero)
  have hdvd : p ^ (k - 1) ∣ Nat.card (G ⧸ N) := by
    rw [hcardQ]
    exact pow_dvd_pow p (Nat.sub_le k 1)
  obtain ⟨K, hKcard⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  have hKidx : K.index = p := by
    have hmul : Nat.card K * K.index = Nat.card (G ⧸ N) := K.card_mul_index
    rw [hKcard, hcardQ] at hmul
    have hpow : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    rw [hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul
  have hKnorm : K.Normal := by
    have hmin_pk : (p ^ k).minFac = p := by
      have hne1 : p ^ k ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos))
      have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one
    have hmin : K.index = (Nat.card (G ⧸ N)).minFac := by
      rw [hKidx, hcardQ, hmin_pk]
    exact Subgroup.normal_of_index_eq_minFac_card hmin
  have : K.Normal := hKnorm
  have hcardP : Nat.card ((G ⧸ N) ⧸ K) = p := by
    simpa [Subgroup.index] using hKidx
  have : Finite ((G ⧸ N) ⧸ K) := Nat.finite_of_card_ne_zero (by rw [hcardP]; exact hp.ne_zero)
  have hcyc : IsCyclic ((G ⧸ N) ⧸ K) := isCyclic_of_prime_card hcardP
  let e1 : Multiplicative (ZMod (Nat.card ((G ⧸ N) ⧸ K))) ≃* ((G ⧸ N) ⧸ K) :=
    zmodCyclicMulEquiv hcyc
  let e2 : Multiplicative (ZMod (Nat.card ((G ⧸ N) ⧸ K))) ≃* Multiplicative (ZMod p) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcardP).toAddEquiv
  let e : ((G ⧸ N) ⧸ K) ≃* Multiplicative (ZMod p) := e1.symm.trans e2
  refine ⟨e.toMonoidHom.comp ((QuotientGroup.mk' K).comp (QuotientGroup.mk' N)), ?_⟩
  exact e.surjective.comp ((QuotientGroup.mk'_surjective K).comp (QuotientGroup.mk'_surjective N))

private lemma eq_one_of_pow_eq_one_of_isResiduallyP_coprime {G : Type*} [Group G] {r ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hrℓ : r ≠ ℓ) (hGr : IsResiduallyP r G)
    {x : G} (hx : x ^ ℓ = 1) : x = 1 := by
  by_contra hx1
  obtain ⟨N, hN, k, hidx, hxN⟩ := hGr x hx1
  have : N.Normal := hN
  have hcard : Nat.card (G ⧸ N) = r ^ k := by
    simpa [Subgroup.index] using hidx
  have : Finite (G ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero k hr.ne_zero)
  have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let qx : G ⧸ N := QuotientGroup.mk x
  have hqx_ne : qx ≠ 1 := by
    intro h1
    exact hxN ((QuotientGroup.eq_one_iff x).mp h1)
  have hqx_ℓ : qx ^ ℓ = 1 := by
    change (QuotientGroup.mk' N x) ^ ℓ = 1
    rw [← map_pow, hx, map_one]
  have hqx_rk : qx ^ (r ^ k) = 1 := by
    have hfc : Fintype.card (G ⧸ N) = r ^ k := by
      rw [← Nat.card_eq_fintype_card, hcard]
    rw [← hfc]
    exact pow_card_eq_one
  have hdvd1 : orderOf qx ∣ ℓ := orderOf_dvd_of_pow_eq_one hqx_ℓ
  have hdvd2 : orderOf qx ∣ r ^ k := orderOf_dvd_of_pow_eq_one hqx_rk
  have hcop : Nat.Coprime ℓ (r ^ k) :=
    ((Nat.coprime_primes hℓ hr).mpr hrℓ.symm).pow_right k
  have hord1 : orderOf qx = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
  exact hqx_ne (orderOf_eq_one_iff.mp hord1)

/-- Every group that is simultaneously residually-`p` and residually-`q`
for two distinct primes `p ≠ q` is torsion-free. -/
theorem biPrime_isMulTorsionFree {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hGp : IsResiduallyP p G) (hGq : IsResiduallyP q G) :
    IsMulTorsionFree G := by
  have hno : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1 := by
    intro g n hn hgn
    by_contra hg1
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hgn⟩
    set d := orderOf g
    have hd_pos : 0 < d := hfin.orderOf_pos
    have hd_gt : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Nat.ne_of_gt hd_pos, fun h1 => hg1 (orderOf_eq_one_iff.mp h1)⟩
    set ℓ := d.minFac
    have hℓ_prime : ℓ.Prime := Nat.minFac_prime (Nat.ne_of_gt hd_gt)
    have hℓ_dvd : ℓ ∣ d := Nat.minFac_dvd d
    set x := g ^ (d / ℓ)
    have hx_pow : x ^ ℓ = 1 := by
      dsimp [x]
      rw [← pow_mul, Nat.div_mul_cancel hℓ_dvd, pow_orderOf_eq_one]
    have hx_eq : x = 1 := by
      by_cases hℓp : p = ℓ
      · exact eq_one_of_pow_eq_one_of_isResiduallyP_coprime hq hℓ_prime (hℓp ▸ hpq.symm) hGq hx_pow
      · exact eq_one_of_pow_eq_one_of_isResiduallyP_coprime hp hℓ_prime hℓp hGp hx_pow
    have hdvd_div : d ∣ d / ℓ := orderOf_dvd_of_pow_eq_one hx_eq
    have hdiv_pos : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd hd_pos hℓ_dvd) hℓ_prime.pos
    have hle : d ≤ d / ℓ := Nat.le_of_dvd hdiv_pos hdvd_div
    have hlt : d / ℓ < d := Nat.div_lt_self hd_pos hℓ_prime.one_lt
    omega
  refine ⟨fun n hn a b hcomm hab => ?_⟩
  have hpow : (a * b⁻¹) ^ n = 1 := by
    rw [(hcomm.inv_right).mul_pow, inv_pow, hab, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hno (a * b⁻¹) n hn hpow)

end Collision.BW14.Proof
