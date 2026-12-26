module

public import Order.HigherRank.Cocompact.Statement
public import Order.HigherRank.Cocompact.Ladder

/-!
# The Klein-bottle cycle criterion and infinite simple non-virtual-diffuseness

Proves the three Klein-bottle cycle theorems:
* `kleinCycle_exists_ravel`
* `kleinCycle_not_diffuse`
* `kleinCycleGroup_hom_not_diffuse`

as well as `not_virtuallyDiffuse_of_infinite_simple`.
-/

@[expose] public section

open HigherRank.Proof (dyadicLadder)

namespace Collision.Cocompact.Proof

open Finset

/-- If `u * y * u⁻¹ = y⁻¹`, then `u * a * u⁻¹ = a⁻¹` for `a = y` and `a = y⁻¹`. -/
private lemma conj_inv_pm {H : Type*} [Group H] {u y : H}
    (h : u * y * u⁻¹ = y⁻¹) :
    u * y * u⁻¹ = y⁻¹ ∧ u * y⁻¹ * u⁻¹ = (y⁻¹)⁻¹ := by
  refine ⟨h, ?_⟩
  have hinv := congrArg Inv.inv h
  simpa [mul_assoc] using hinv

/-- From `u * a * u⁻¹ = a⁻¹` with `a^2 ≠ 1`, the step `g = u * a⁻¹` is nontrivial and satisfies
`g * a = u` and `g⁻¹ * a = u⁻¹`. -/
private lemma klein_boundary_step {H : Type*} [Group H] {u a : H}
    (hconj : u * a * u⁻¹ = a⁻¹) (ha2 : a * a ≠ 1) :
    u * a⁻¹ ≠ 1 ∧ (u * a⁻¹) * a = u ∧ (u * a⁻¹)⁻¹ * a = u⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have hua : u = a := mul_inv_eq_one.mp h1
    subst hua
    have heq : u = u⁻¹ := by simpa [mul_assoc] using hconj
    apply ha2
    calc u * u = u * u⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel u
  · simp [mul_assoc]
  · have hleft : a * u⁻¹ = u⁻¹ * a⁻¹ := by
      calc a * u⁻¹ = u⁻¹ * (u * a * u⁻¹) := by simp [mul_assoc]
        _ = u⁻¹ * a⁻¹ := by rw [hconj]
    calc (u * a⁻¹)⁻¹ * a = a * u⁻¹ * a := by simp [mul_assoc]
      _ = u⁻¹ * a⁻¹ * a := by rw [hleft]
      _ = u⁻¹ := by simp [mul_assoc]

/-- Quantitative Klein-bottle cycle criterion: if `x : ZMod m → H` (`m ≥ 2`) is a Klein-bottle
cycle whose elements all have infinite order, then `H` contains an explicit ravel of cardinality
at most `1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2)`. -/
theorem kleinCycle_exists_ravel {H : Type*} [Group H] {m : ℕ} [NeZero m] (_hm : 2 ≤ m)
    {x : ZMod m → H} {k : ZMod m → ℤ} (h : IsKleinCycle m x k)
    (hinf : ∀ i : ZMod m, ∀ n : ℤ, n ≠ 0 → x i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2) := by
  classical
  let arm : ZMod m → Finset H := fun i =>
    ((dyadicLadder (k i).natAbs).erase 0).image (fun t : ℤ => x i ^ t)
  let A : Finset H := insert (1 : H) (Finset.univ.biUnion arm)
  have hpos : ∀ i : ZMod m, 1 ≤ (k i).natAbs := fun i =>
    Int.natAbs_pos.mpr (h.exp_ne_zero i)
  have hmem_zpow : ∀ (i : ZMod m) (t : ℤ), t ∈ dyadicLadder (k i).natAbs → x i ^ t ∈ A := by
    intro i t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [A]
    · refine Finset.mem_insert_of_mem ?_
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩, rfl⟩
  have hcard : A.card ≤ 1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2) := by
    have h1 : A.card ≤ (Finset.univ.biUnion arm).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.biUnion arm).card ≤ ∑ i : ZMod m, (arm i).card :=
      Finset.card_biUnion_le
    have h3 : ∑ i : ZMod m, (arm i).card ≤
        ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.card_image_le.trans (dyadicLadder_erase_zero_card_le (hpos i))
    omega
  refine ⟨A, ⟨⟨1, Finset.mem_insert_self 1 _⟩, ?_⟩, hcard⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | hmem
  · refine ⟨x 0, ?_, ?_, ?_⟩
    · simpa using hinf 0 1 one_ne_zero
    · rw [mul_one]
      simpa using hmem_zpow 0 1 (dyadicLadder_contains_core (hpos 0)).2.2.1
    · rw [mul_one]
      simpa using hmem_zpow 0 (-1) (dyadicLadder_contains_core (hpos 0)).1
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨t, ht_er, rfl⟩ := Finset.mem_image.mp hi
    have ht : t ∈ dyadicLadder (k i).natAbs := Finset.mem_of_mem_erase ht_er
    by_cases hbd : t = ((k i).natAbs : ℤ) ∨ t = -((k i).natAbs : ℤ)
    · have hconj_i : x (i - 1) * x i ^ k i * (x (i - 1))⁻¹ = (x i ^ k i)⁻¹ := by
        simpa [sub_add_cancel] using h.conj_inv (i - 1)
      have hconj_t : x (i - 1) * x i ^ t * (x (i - 1))⁻¹ = (x i ^ t)⁻¹ := by
        have hpm := conj_inv_pm hconj_i
        rcases Int.natAbs_eq (k i) with hki | hki
        · rcases hbd with rfl | rfl
          · rw [← hki]; exact hpm.1
          · rw [← hki, zpow_neg]; exact hpm.2
        · rcases hbd with rfl | rfl
          · have : ((k i).natAbs : ℤ) = -k i := by omega
            rw [this, zpow_neg]; exact hpm.2
          · have : -((k i).natAbs : ℤ) = k i := by omega
            rw [this]; exact hpm.1
      have ha2 : x i ^ t * x i ^ t ≠ 1 := by
        rw [← zpow_add]
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht_er).1
        exact hinf i (t + t) (by omega)
      obtain ⟨hgne, hg1, hg2⟩ := klein_boundary_step hconj_t ha2
      refine ⟨x (i - 1) * (x i ^ t)⁻¹, hgne, ?_, ?_⟩
      · rw [hg1]
        simpa using hmem_zpow (i - 1) 1 (dyadicLadder_contains_core (hpos (i - 1))).2.2.1
      · rw [hg2]
        simpa using hmem_zpow (i - 1) (-1) (dyadicLadder_contains_core (hpos (i - 1))).1
    · push Not at hbd
      obtain ⟨d, hd, hadd, hsub⟩ := dyadicLadder_midpoint (hpos i) ht hbd.1 hbd.2
      refine ⟨x i ^ d, hinf i d hd, ?_, ?_⟩
      · rw [← zpow_add, add_comm]
        exact hmem_zpow i (t + d) hadd
      · rw [← zpow_neg, ← zpow_add, show -d + t = t - d by ring]
        exact hmem_zpow i (t - d) hsub

/-- In a torsion-free group, any nontrivial element has infinite order over `ℤ`. -/
private lemma zpow_ne_one_of_isMulTorsionFree {H : Type*} [Group H] [IsMulTorsionFree H]
    {g : H} (hg : g ≠ 1) {n : ℤ} (hn : n ≠ 0) : g ^ n ≠ 1 := by
  intro hgn
  have hnat : g ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with heq | heq
    · have : g ^ (n.natAbs : ℤ) = 1 := by rwa [← heq]
      simpa using this
    · have : g ^ (-(n.natAbs : ℤ)) = 1 := by rwa [← heq]
      rw [zpow_neg, zpow_natCast, inv_eq_one] at this
      exact this
  have h1 : g = 1 := IsMulTorsionFree.eq_of_pow_eq_pow_of_commute
    (Int.natAbs_ne_zero.mpr hn) (Commute.one_right g) (by simpa using hnat)
  exact hg h1

/-- Any group containing a nontrivial Klein-bottle cycle of length `m ≥ 2` is not diffuse. -/
theorem kleinCycle_not_diffuse {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {x : ZMod m → H} {k : ZMod m → ℤ} (h : IsKleinCycle m x k) :
    ¬ Collision.Diffuse H := by
  intro hdiff
  have : Collision.Diffuse H := hdiff
  have hne1 : ∀ i : ZMod m, x i ≠ 1 := by
    intro i hi
    have hstep : ∀ r : ℕ, x (i + (r : ZMod m)) = 1 := by
      intro r
      induction r with
      | zero => simpa using hi
      | succ r ih =>
        have hconj := h.conj_inv (i + (r : ZMod m))
        rw [ih, one_mul, inv_one, mul_one] at hconj
        have h2 : x (i + (r : ZMod m) + 1) ^ (2 * k (i + (r : ZMod m) + 1)) = 1 := by
          rw [two_mul, zpow_add]
          calc x (i + (r : ZMod m) + 1) ^ k (i + (r : ZMod m) + 1) *
                x (i + (r : ZMod m) + 1) ^ k (i + (r : ZMod m) + 1)
              = (x (i + (r : ZMod m) + 1) ^ k (i + (r : ZMod m) + 1))⁻¹ *
                x (i + (r : ZMod m) + 1) ^ k (i + (r : ZMod m) + 1) := by rw [← hconj]
            _ = 1 := inv_mul_cancel _
        have h2ne : 2 * k (i + (r : ZMod m) + 1) ≠ 0 := by
          have := h.exp_ne_zero (i + (r : ZMod m) + 1)
          omega
        by_contra hne
        have hne' : x (i + (r : ZMod m) + 1) ≠ 1 := by
          simpa [Nat.cast_add, add_assoc] using hne
        exact zpow_ne_one_of_isMulTorsionFree hne' h2ne h2
    obtain ⟨j, hj⟩ := h.nontrivial
    have hji : i + ((j - i).val : ZMod m) = j := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    exact hj (hji ▸ hstep (j - i).val)
  have hinf : ∀ i : ZMod m, ∀ n : ℤ, n ≠ 0 → x i ^ n ≠ 1 := fun i n hn =>
    zpow_ne_one_of_isMulTorsionFree (hne1 i) hn
  obtain ⟨A, hA, -⟩ := kleinCycle_exists_ravel hm h hinf
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff) A hA

/-- Any group receiving a homomorphism from `KleinCycleGroup m k` (`m ≥ 2`, `k i ≠ 0`) that is
nontrivial on at least one generator is not diffuse. -/
theorem kleinCycleGroup_hom_not_diffuse {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {k : ZMod m → ℤ} (hk : ∀ i : ZMod m, k i ≠ 0)
    (φ : KleinCycleGroup m k →* H) (hnt : ∃ i : ZMod m, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H := by
  refine kleinCycle_not_diffuse hm (x := fun i => φ (PresentedGroup.of i)) (k := k) ?_
  refine ⟨hk, fun i => ?_, hnt⟩
  have hrel_mem :
      FreeGroup.of i * FreeGroup.of (i + 1) ^ k (i + 1) * (FreeGroup.of i)⁻¹ *
        FreeGroup.of (i + 1) ^ k (i + 1) ∈ kleinCycleRelators m k :=
    ⟨i, rfl⟩
  have hmk : PresentedGroup.mk (kleinCycleRelators m k)
      (FreeGroup.of i * FreeGroup.of (i + 1) ^ k (i + 1) * (FreeGroup.of i)⁻¹ *
        FreeGroup.of (i + 1) ^ k (i + 1)) = (1 : KleinCycleGroup m k) :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel_mem)
  have hφ := congrArg φ hmk
  simp only [map_mul, map_zpow, map_inv, map_one] at hφ
  exact mul_eq_one_iff_eq_inv.mp hφ

/-- An infinite simple group that is not diffuse is not virtually diffuse: none of its finite-index
subgroups is diffuse. -/
theorem not_virtuallyDiffuse_of_infinite_simple {G : Type*} [Group G]
    [IsSimpleGroup G] [Infinite G] (hnd : ¬ Collision.Diffuse G) :
    ∀ H : Subgroup G, H.FiniteIndex → ¬ Collision.Diffuse H := by
  intro H hfi hdiffH
  have : H.FiniteIndex := hfi
  have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
  have hcore_ne_bot : H.normalCore ≠ ⊥ := by
    intro hbot
    have hfin : Finite (G ⧸ H.normalCore) := Subgroup.finite_quotient_of_finiteIndex
    have hfinG : Finite G :=
      Finite.of_equiv (G ⧸ H.normalCore)
        ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).toEquiv
    exact not_finite G
  have hcore_top : H.normalCore = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_left hcore_ne_bot
  have hH_top : H = ⊤ := top_le_iff.mp (hcore_top ▸ H.normalCore_le)
  have e : G ≃* H := (Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr hH_top.symm)
  exact hnd (e.diffuse_iff.mpr hdiffH)

end Collision.Cocompact.Proof
