module

public import Order.HigherRank.RankOne.Basic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Residual-`p` structural lemmas

Proves `isResiduallyP_of_injective_prime`, `isResiduallyP_exists_surj_zmod`, and
`biPrime_isMulTorsionFree`. Every nontrivial residually-`p` group surjects onto a nontrivial
finite `p`-group, which has a normal subgroup of index `p` by Sylow's theorem and hence maps onto
`Multiplicative (ZMod p)`. A group that is simultaneously residually-`p` and residually-`q` for
distinct primes `p ≠ q` has no elements of prime order `ℓ` (projecting to a `p`-group if `ℓ ≠ p`,
or a `q`-group if `ℓ = p`), and is therefore torsion-free.
-/

@[expose] public section

namespace Collision.BW14.Proof

open Subgroup

/-- Prime-hypothesis pullback of `IsResiduallyP` along an injective homomorphism. -/
theorem isResiduallyP_of_injective_prime {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hp : p.Prime) (hG : IsResiduallyP p G) (f : H →* G) (hf : Function.Injective f) :
    IsResiduallyP p H := by
  intro h hh
  obtain ⟨N, hN, k, hidx, hmem⟩ := hG (f h) (fun h1 => hh (hf (h1.trans (map_one f).symm)))
  have : N.Normal := hN
  have hcardQ : Nat.card (G ⧸ N) = p ^ k := by simpa [Subgroup.index] using hidx
  have : Finite (G ⧸ N) :=
    Nat.finite_of_card_ne_zero (hcardQ ▸ pow_ne_zero k hp.ne_zero)
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : φ.ker = N.comap f := by ext x; simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  let e : H ⧸ N.comap f ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  have hdvd : (N.comap f).index ∣ p ^ k := by
    rw [show (N.comap f).index = Nat.card φ.range from Nat.card_congr e.toEquiv, ← hcardQ]
    exact Subgroup.card_subgroup_dvd_card φ.range
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨N.comap f, hN.comap f, m, hm, hmem⟩

/-- Every nontrivial residually-`p` group admits a surjective homomorphism
onto `Multiplicative (ZMod p)`. -/
theorem isResiduallyP_exists_surj_zmod {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsResiduallyP p G) [Nontrivial G] :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN, k, hidx, hgn⟩ := hG g hg
  have : N.Normal := hN
  have hcardQ : Nat.card (G ⧸ N) = p ^ k := by simpa [Subgroup.index] using hidx
  have hk_pos : 0 < k := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hidx
    exact hgn ((Subgroup.index_eq_one.mp hidx) ▸ Subgroup.mem_top g)
  have : Finite (G ⧸ N) :=
    Nat.finite_of_card_ne_zero (hcardQ ▸ pow_ne_zero k hp.ne_zero)
  obtain ⟨K, hKcard⟩ := Sylow.exists_subgroup_card_pow_prime p
    (hcardQ ▸ pow_dvd_pow p (Nat.sub_le k 1))
  have hKidx : K.index = p := by
    have hmul := K.card_mul_index
    rw [hKcard, hcardQ, show p ^ k = p ^ (k - 1) * p by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul
  have : K.Normal := by
    have hmin_pk : (p ^ k).minFac = p := by
      have hmp : (p ^ k).minFac.Prime :=
        Nat.minFac_prime (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos)))
      exact (hp.eq_one_or_self_of_dvd _ (hmp.dvd_of_dvd_pow (Nat.minFac_dvd _))).resolve_left hmp.ne_one
    exact Subgroup.normal_of_index_eq_minFac_card (by rw [hKidx, hcardQ, hmin_pk])
  have hcardP : Nat.card ((G ⧸ N) ⧸ K) = p := by simpa [Subgroup.index] using hKidx
  have : Finite ((G ⧸ N) ⧸ K) := Nat.finite_of_card_ne_zero (hcardP ▸ hp.ne_zero)
  let e : ((G ⧸ N) ⧸ K) ≃* Multiplicative (ZMod p) :=
    (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardP)).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcardP).toAddEquiv)
  exact ⟨e.toMonoidHom.comp ((QuotientGroup.mk' K).comp (QuotientGroup.mk' N)),
    e.surjective.comp ((QuotientGroup.mk'_surjective K).comp (QuotientGroup.mk'_surjective N))⟩

private lemma eq_one_of_pow_eq_one_of_isResiduallyP_coprime {G : Type*} [Group G] {r ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hrℓ : r ≠ ℓ) (hGr : IsResiduallyP r G)
    {x : G} (hx : x ^ ℓ = 1) : x = 1 := by
  by_contra hx1
  obtain ⟨N, hN, k, hidx, hxN⟩ := hGr x hx1
  have : N.Normal := hN
  have hcard : Nat.card (G ⧸ N) = r ^ k := by simpa [Subgroup.index] using hidx
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero k hr.ne_zero)
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let qx : G ⧸ N := QuotientGroup.mk x
  have hqx_ℓ : qx ^ ℓ = 1 := by
    change (QuotientGroup.mk' N x) ^ ℓ = 1; rw [← map_pow, hx, map_one]
  have hqx_rk : qx ^ (r ^ k) = 1 := by
    rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hcop : Nat.Coprime ℓ (r ^ k) :=
    ((Nat.coprime_primes hℓ hr).mpr hrℓ.symm).pow_right k
  have hord1 : orderOf qx = 1 := Nat.eq_one_of_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hqx_ℓ)
      (orderOf_dvd_of_pow_eq_one hqx_rk))
  exact hxN ((QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hord1))

/-- Every group that is simultaneously residually-`p` and residually-`q`
for two distinct primes `p ≠ q` is torsion-free. -/
theorem biPrime_isMulTorsionFree {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hGp : IsResiduallyP p G) (hGq : IsResiduallyP q G) :
    IsMulTorsionFree G := by
  have hno : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1 := fun g n hn hgn => by
    by_contra hg1
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hgn⟩
    set d := orderOf g
    have hd_pos : 0 < d := hfin.orderOf_pos
    have hd_gt : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Nat.ne_of_gt hd_pos, fun h1 => hg1 (orderOf_eq_one_iff.mp h1)⟩
    set ℓ := d.minFac
    have hℓ_prime : ℓ.Prime := Nat.minFac_prime (Nat.ne_of_gt hd_gt)
    have hℓ_dvd : ℓ ∣ d := Nat.minFac_dvd d
    have hx_pow : (g ^ (d / ℓ)) ^ ℓ = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hℓ_dvd, pow_orderOf_eq_one]
    have hx_eq : g ^ (d / ℓ) = 1 := by
      by_cases hℓp : p = ℓ
      · exact eq_one_of_pow_eq_one_of_isResiduallyP_coprime hq hℓ_prime (hℓp ▸ hpq.symm) hGq hx_pow
      · exact eq_one_of_pow_eq_one_of_isResiduallyP_coprime hp hℓ_prime hℓp hGp hx_pow
    have hle : d ≤ d / ℓ := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd_pos hℓ_dvd) hℓ_prime.pos)
      (orderOf_dvd_of_pow_eq_one hx_eq)
    have hlt : d / ℓ < d := Nat.div_lt_self hd_pos hℓ_prime.one_lt
    omega
  refine ⟨fun n hn a b hcomm hab => mul_inv_eq_one.mp (hno (a * b⁻¹) n hn ?_)⟩
  rw [hcomm.inv_right.mul_pow, inv_pow, hab, mul_inv_cancel]

end Collision.BW14.Proof