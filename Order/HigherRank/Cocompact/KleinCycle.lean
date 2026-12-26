module

public import Order.HigherRank.Cocompact.Statement
public import Order.HigherRank.Cocompact.Ladder

/-!
# The Klein-bottle cycle criterion and non-virtual diffuseness

Proves that any group containing a nontrivial Klein-bottle cycle of length `m ≥ 2` is not diffuse
(`kleinCycle_not_diffuse`, `kleinCycleGroup_hom_not_diffuse`), with an explicit ravel of size at
most `1 + ∑ i, (4 * Nat.log 2 |k i| + 2)` when all cycle elements have infinite order
(`kleinCycle_exists_ravel`), and deduces that a non-diffuse infinite simple group is not virtually
diffuse (`not_virtuallyDiffuse_of_infinite_simple`). The ravel joins `1` to dyadic midpoint ladders
along each cycle element `x i`, using the Klein-bottle conjugation relation to reflect the boundary
endpoints `x i ^ (±|k i|)` onto `x (i - 1) ^ (±1)`.
-/

@[expose] public section

open HigherRank.Proof (dyadicLadder)

namespace Collision.Cocompact.Proof

open Finset

/-- If `u` conjugates `a` to `a⁻¹` and `a ^ 2 ≠ 1`, then `g = u * a⁻¹` is nontrivial and satisfies
`g * a = u` and `g⁻¹ * a = u⁻¹`. -/
lemma kleinBoundaryStep {H : Type*} [Group H] {u a : H}
    (hconj : u * a * u⁻¹ = a⁻¹) (ha2 : a * a ≠ 1) :
    u * a⁻¹ ≠ 1 ∧ (u * a⁻¹) * a = u ∧ (u * a⁻¹)⁻¹ * a = u⁻¹ := by
  refine ⟨?_, by simp [mul_assoc], ?_⟩
  · intro h1
    obtain rfl : u = a := mul_inv_eq_one.mp h1
    have heq : u = u⁻¹ := by simpa [mul_assoc] using hconj
    exact ha2 (by nth_rw 1 [heq]; exact inv_mul_cancel u)
  · have hleft : a * u⁻¹ = u⁻¹ * a⁻¹ := by
      calc a * u⁻¹ = u⁻¹ * (u * a * u⁻¹) := by group
        _ = u⁻¹ * a⁻¹ := by rw [hconj]
    calc (u * a⁻¹)⁻¹ * a = a * u⁻¹ * a := by group
      _ = u⁻¹ * a⁻¹ * a := by rw [hleft]
      _ = u⁻¹ := by group

/-- Conjugating `a⁻¹` by `u` when `u * a * u⁻¹ = a⁻¹`. -/
lemma conj_inv_of_conj_eq_inv {H : Type*} [Group H] {u a : H}
    (h : u * a * u⁻¹ = a⁻¹) : u * a⁻¹ * u⁻¹ = (a⁻¹)⁻¹ := by
  simpa [mul_assoc] using congrArg Inv.inv h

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
    · subst ht0; simp [A]
    · exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨i, mem_univ i, mem_image.mpr ⟨t, mem_erase.mpr ⟨ht0, ht⟩, rfl⟩⟩)
  have hcard : A.card ≤ 1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2) := by
    calc A.card ≤ (Finset.univ.biUnion arm).card + 1 := card_insert_le _ _
      _ ≤ (∑ i : ZMod m, (arm i).card) + 1 := by gcongr; exact card_biUnion_le
      _ ≤ (∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2)) + 1 := by
          gcongr with i; exact card_image_le.trans (card_erase_zero_dyadicLadder_le (hpos i))
      _ = 1 + ∑ i : ZMod m, (4 * Nat.log 2 (k i).natAbs + 2) := add_comm _ _
  refine ⟨A, ⟨⟨1, mem_insert_self 1 _⟩, ?_⟩, hcard⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | hmem
  · refine ⟨x 0, by simpa using hinf 0 1 one_ne_zero, ?_, ?_⟩
    · simpa using hmem_zpow 0 1 (core_mem_dyadicLadder (hpos 0)).2.2.1
    · simpa using hmem_zpow 0 (-1) (core_mem_dyadicLadder (hpos 0)).1
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hmem
    obtain ⟨t, ht_er, rfl⟩ := mem_image.mp hi
    have ht : t ∈ dyadicLadder (k i).natAbs := mem_of_mem_erase ht_er
    by_cases hbd : t = ((k i).natAbs : ℤ) ∨ t = -((k i).natAbs : ℤ)
    · have hconj_i : x (i - 1) * x i ^ k i * (x (i - 1))⁻¹ = (x i ^ k i)⁻¹ := by
        simpa [sub_add_cancel] using h.conj_inv (i - 1)
      have hconj_t : x (i - 1) * x i ^ t * (x (i - 1))⁻¹ = (x i ^ t)⁻¹ := by
        have hpm : t = k i ∨ t = -k i := by rcases Int.natAbs_eq (k i) with hk | hk <;> omega
        rcases hpm with rfl | rfl
        · exact hconj_i
        · rw [zpow_neg]; exact conj_inv_of_conj_eq_inv hconj_i
      have ha2 : x i ^ t * x i ^ t ≠ 1 := by
        rw [← zpow_add]
        exact hinf i (t + t) (by have := (mem_erase.mp ht_er).1; omega)
      obtain ⟨hgne, hg1, hg2⟩ := kleinBoundaryStep hconj_t ha2
      refine ⟨x (i - 1) * (x i ^ t)⁻¹, hgne, ?_, ?_⟩
      · rw [hg1]; simpa using hmem_zpow (i - 1) 1 (core_mem_dyadicLadder (hpos (i - 1))).2.2.1
      · rw [hg2]; simpa using hmem_zpow (i - 1) (-1) (core_mem_dyadicLadder (hpos (i - 1))).1
    · push Not at hbd
      obtain ⟨d, hd, hadd, hsub⟩ := exists_midpoint_dyadicLadder (hpos i) ht hbd.1 hbd.2
      refine ⟨x i ^ d, hinf i d hd, ?_, ?_⟩
      · rw [← zpow_add, add_comm]; exact hmem_zpow i (t + d) hadd
      · rw [← zpow_neg, ← zpow_add, neg_add_eq_sub]; exact hmem_zpow i (t - d) hsub

/-- In a torsion-free group, any nontrivial element has infinite order over `ℤ`. -/
private lemma zpow_ne_one_of_isMulTorsionFree {H : Type*} [Group H] [IsMulTorsionFree H]
    {g : H} (hg : g ≠ 1) {n : ℤ} (hn : n ≠ 0) : g ^ n ≠ 1 := by
  intro hgn
  have hnat : g ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with heq | heq
    · rw [heq, zpow_natCast] at hgn; exact hgn
    · rw [heq, zpow_neg, zpow_natCast, inv_eq_one] at hgn; exact hgn
  exact hg (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute
    (Int.natAbs_ne_zero.mpr hn) (Commute.one_right g) (by simpa using hnat))

/-- Any group containing a nontrivial Klein-bottle cycle of length `m ≥ 2` is not diffuse. -/
theorem kleinCycle_not_diffuse {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {x : ZMod m → H} {k : ZMod m → ℤ} (h : IsKleinCycle m x k) :
    ¬ Collision.Diffuse H := by
  intro hdiff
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
          nth_rw 1 [hconj]
          exact inv_mul_cancel _
        have h2ne : 2 * k (i + (r : ZMod m) + 1) ≠ 0 := by
          have := h.exp_ne_zero (i + (r : ZMod m) + 1); omega
        by_contra hne
        exact zpow_ne_one_of_isMulTorsionFree (by simpa [Nat.cast_add, add_assoc] using hne) h2ne h2
    obtain ⟨j, hj⟩ := h.nontrivial
    have hji : i + ((j - i).val : ZMod m) = j := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    exact hj (hji ▸ hstep (j - i).val)
  obtain ⟨A, hA, -⟩ := kleinCycle_exists_ravel hm h fun i n hn =>
    zpow_ne_one_of_isMulTorsionFree (hne1 i) hn
  exact Collision.diffuse_iff_forall_not_isRavel.mp hdiff A hA

/-- Any group receiving a homomorphism from `KleinCycleGroup m k` (`m ≥ 2`, `k i ≠ 0`) that is
nontrivial on at least one generator is not diffuse. -/
theorem kleinCycleGroup_hom_not_diffuse {H : Type*} [Group H] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {k : ZMod m → ℤ} (hk : ∀ i : ZMod m, k i ≠ 0)
    (φ : KleinCycleGroup m k →* H) (hnt : ∃ i : ZMod m, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H := by
  refine kleinCycle_not_diffuse hm (x := fun i => φ (PresentedGroup.of i)) (k := k)
    ⟨hk, fun i => ?_, hnt⟩
  have hmk : PresentedGroup.mk (kleinCycleRelators m k)
      (FreeGroup.of i * FreeGroup.of (i + 1) ^ k (i + 1) * (FreeGroup.of i)⁻¹ *
        FreeGroup.of (i + 1) ^ k (i + 1)) = (1 : KleinCycleGroup m k) :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  have hφ := congrArg φ hmk
  simp only [map_mul, map_zpow, map_inv, map_one] at hφ
  exact mul_eq_one_iff_eq_inv.mp hφ

/-- An infinite simple group that is not diffuse is not virtually diffuse: none of its finite-index
subgroups is diffuse. -/
theorem not_virtuallyDiffuse_of_infinite_simple {G : Type*} [Group G]
    [IsSimpleGroup G] [Infinite G] (hnd : ¬ Collision.Diffuse G) :
    ∀ H : Subgroup G, H.FiniteIndex → ¬ Collision.Diffuse H := by
  intro H hfi hdiffH
  have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
  have hcore_ne_bot : H.normalCore ≠ ⊥ := by
    intro hbot
    have : Finite (G ⧸ H.normalCore) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite G := Finite.of_equiv (G ⧸ H.normalCore)
      ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).toEquiv
    exact not_finite G
  have hH_top : H = ⊤ := top_le_iff.mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_left hcore_ne_bot ▸
      H.normalCore_le)
  exact hnd (((Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr hH_top.symm)).diffuse_iff.mpr
    hdiffH)

end Collision.Cocompact.Proof
