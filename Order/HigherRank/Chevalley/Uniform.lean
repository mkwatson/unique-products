/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.HigherRank.Chevalley.Dodecagon
public import Order.HigherRank.Chevalley.RootPairing
public import Order.HigherRank.Octagon.HexGen

/-!
# Uniform rank-2 Chevalley criterion

Reduces any `IsChevalleyRootSystem` on a finite reduced crystallographic `RootPairing` containing
two roots `α, β` with `α + β ∈ Φ` to an `A₂` Heisenberg hexagon, a `B₂` octagon, or a `G₂`
dodecagon, proving Headlines 14–17:
* `chevalley_not_diffuse`
* `chevalley_exists_ravel`
* `chevalley_finiteIndex_exists_ravel`
* `chevalley_finiteIndex_not_diffuse`
-/

@[expose] public section

namespace Collision.Chevalley.Proof

open Finset

/-! ### Finite-index pigeonhole power lemma -/

/-- For any finite-index subgroup `K ≤ H` and any `g : H`, there exists `1 ≤ d ≤ K.index` with
`g ^ d ∈ K`. -/
lemma exists_pow_mem_of_finiteIndex {H : Type*} [Group H]
    (K : Subgroup H) [K.FiniteIndex] (g : H) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ K.index ∧ g ^ d ∈ K := by
  classical
  have : Finite (H ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  have hcard : Fintype.card (H ⧸ K) = K.index := by
    rw [← Nat.card_eq_fintype_card]; rfl
  have hlt : Fintype.card (H ⧸ K) < Fintype.card (Fin (K.index + 1)) := by
    rw [hcard, Fintype.card_fin]; omega
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (K.index + 1) => ((g ^ k.val : H) : H ⧸ K)) hlt
  have hmem : ∀ u v : Fin (K.index + 1), u.val < v.val →
      ((g ^ u.val : H) : H ⧸ K) = ((g ^ v.val : H) : H ⧸ K) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ K.index ∧ g ^ d ∈ K := by
    intro u v huv hq
    have hmul : (g ^ u.val)⁻¹ * g ^ v.val ∈ K := QuotientGroup.eq.mp hq
    have hpow : (g ^ u.val)⁻¹ * g ^ v.val = g ^ (v.val - u.val) := by
      have hv : v.val = u.val + (v.val - u.val) := by omega
      conv_lhs => rw [hv, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hpow] at hmul
    exact ⟨v.val - u.val, by omega, by omega, hmul⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
  · exact hmem a b hlt' heq
  · exact hmem b a hgt' heq.symm

/-- For any finite-index subgroup `K ≤ H` and any finite family `g : α → H`, there exists
`1 ≤ D ≤ K.index ^ Fintype.card α` such that `g i ^ D ∈ K` for all `i : α`. -/
lemma exists_common_pow_mem_of_finiteIndex {α H : Type*} [Fintype α] [Group H]
    (K : Subgroup H) [K.FiniteIndex] (g : α → H) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ K.index ^ Fintype.card α ∧ ∀ i : α, g i ^ D ∈ K := by
  classical
  choose d hd1 hdle hdmem using fun i : α => exists_pow_mem_of_finiteIndex K (g i)
  refine ⟨∏ i : α, d i, ?_, ?_, ?_⟩
  · exact Finset.one_le_prod fun i _ => hd1 i
  · calc
      ∏ i : α, d i ≤ ∏ _i : α, K.index := Finset.prod_le_prod fun i _ => hdle i
      _ = K.index ^ Fintype.card α := by simp
  · intro i
    have hdvd : d i ∣ ∏ j : α, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rcases hdvd with ⟨q, hq⟩
    rw [hq, pow_mul]
    exact K.pow_mem (hdmem i) q

/-! ### Additive one-parameter subgroup helpers for `IsChevalleyRootSystem` -/

lemma chevalley_map_zero {ι R M N H : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Group H] {P : RootPairing ι R M N}
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂) (r : ι) : x r 0 = 1 := by
  have h0 := hX.map_add r 0 0
  rw [add_zero] at h0
  exact mul_left_cancel (h0.symm.trans (mul_one _).symm)

lemma chevalley_zpow {ι R M N H : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Group H] {P : RootPairing ι R M N}
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂) (r : ι) (t : ℤ) :
    x r t = (x r 1) ^ t := by
  let φ : Multiplicative ℤ →* H :=
    { toFun := fun n => x r (Multiplicative.toAdd n)
      map_one' := chevalley_map_zero hX r
      map_mul' := fun a b => hX.map_add r _ _ }
  have h1 : φ (Multiplicative.ofAdd t) = φ ((Multiplicative.ofAdd (1 : ℤ)) ^ t) := by
    congr 1
    change Multiplicative.ofAdd t = Multiplicative.ofAdd (t • (1 : ℤ))
    simp
  simpa [φ, map_zpow] using h1

lemma chevalley_zpow_mul {ι R M N H : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Group H] {P : RootPairing ι R M N}
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂) (r : ι) (D m : ℤ) :
    x r (D * m) = (x r D) ^ m := by
  rw [chevalley_zpow hX r (D * m), chevalley_zpow hX r D, ← zpow_mul]

/-! ### Scaling an `IsChevalleyRootSystem` on a rank-2 subsystem into a subgroup `K` -/

/-- Restricting a scaled `IsChevalleyRootSystem` on an `A₂` subsystem to `K` gives an
`IsHeisenbergHexagon` in `K`. -/
lemma isHeisenbergHexagon_of_rank2A2 {ι R M N H : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} {f : ZMod 6 → ι} (hA2 : IsRank2A2 P α β f)
    {K : Subgroup H} {D : ℤ} (hD : D ≠ 0)
    (hmem : ∀ i : ZMod 6, x (f i) D ∈ K)
    (hne : ∃ i : ZMod 6, x (f i) D ≠ 1) :
    HigherRank.IsHeisenbergHexagon (fun i : ZMod 6 => (⟨x (f i) D, hmem i⟩ : K))
      (fun i : ZMod 6 => D * c₁₁ (f (i - 1)) (f (i + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    change x (f i) D * x (f (i + 1)) D = x (f (i + 1)) D * x (f i) D
    have ha := hA2.adj i
    exact (hX.comm_of_add_notMem _ _ ha.1 ha.2.1 ha.2.2 D D).eq
  · intro i
    apply Subtype.ext
    have hd := hA2.dist2 i
    obtain ⟨hcne, hcomm⟩ := hX.comm_step2 _ _ _ hd.1 hd.2.1 hd.2.2
    have h1 := hcomm D D
    have hexp : c₁₁ (f (i - 1)) (f (i + 1)) * D * D =
        D * (D * c₁₁ (f (i - 1)) (f (i + 1))) := by ring
    rw [hexp, chevalley_zpow_mul hX] at h1
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using h1
  · intro i
    have hd := hA2.dist2 i
    exact mul_ne_zero hD (hX.comm_step2 _ _ _ hd.1 hd.2.1 hd.2.2).1
  · rcases hne with ⟨i, hi⟩
    exact ⟨i, fun h => hi (congrArg Subtype.val h)⟩

/-- Restricting a scaled `IsChevalleyRootSystem` on a `B₂` subsystem to `K` gives an
`IsB2Octagon` in `K`. -/
lemma isB2Octagon_of_rank2B2 {ι R M N H : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} {f : ZMod 8 → ι} (hB2 : IsRank2B2 P α β f)
    {K : Subgroup H} {D : ℤ} (hD : D ≠ 0)
    (hmem : ∀ i : ZMod 8, x (f i) D ∈ K)
    (hne : ∃ i : ZMod 8, x (f i) D ≠ 1) :
    Collision.HexGen.IsB2Octagon (fun i : ZMod 8 => (⟨x (f i) D, hmem i⟩ : K))
      (fun j : ZMod 4 => D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)))
      (fun j : ZMod 4 => D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)))
      (fun j : ZMod 4 => D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j + 1))) := by
  have hadj : ∀ i : ZMod 8, Commute (x (f i) D) (x (f (i + 1)) D) := fun i =>
    let ha := hB2.adj i
    hX.comm_of_add_notMem _ _ ha.1 ha.2.1 ha.2.2 D D
  have hlong : ∀ j : ZMod 4, Commute (x (f (Collision.HexGen.longIdx j)) D) (x (f (Collision.HexGen.longIdx j + 2)) D) := fun j =>
    let hl := hB2.long_orth j
    hX.comm_of_add_notMem _ _ hl.1 hl.2.1 hl.2.2 D D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Subtype.ext; exact (hadj i).eq
  · intro j
    apply Subtype.ext; exact (hlong j).eq
  · intro j
    apply Subtype.ext
    have hs := hB2.short_short j
    obtain ⟨_, hcomm⟩ := hX.comm_step2 _ _ _ hs.1 hs.2.1 hs.2.2
    have h1 := hcomm D D
    have hexp : c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j + 1)) * D * D =
        D * (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j + 1))) := by ring
    rw [hexp, chevalley_zpow_mul hX] at h1
    have hwz : Commute (x (f (Collision.HexGen.longIdx j + 1)) D) (x (f (Collision.HexGen.longIdx j + 2)) D) := by
      rw [show Collision.HexGen.longIdx j + 2 = (Collision.HexGen.longIdx j + 1) + 1 by ring]
      exact hadj (Collision.HexGen.longIdx j + 1)
    have hconj := conj_of_comm_zpow hwz h1
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using hconj
  · intro j
    apply Subtype.ext
    have hsl := hB2.short_long j
    obtain ⟨_, _, _, hcomm⟩ := hX.comm_step3_left _ _ _ _ hsl.1 hsl.2.1 hsl.2.2.1 hsl.2.2.2
    have h1 := hcomm D D
    have hexp1 : c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)) * D * D =
        D * (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) := by ring
    have hexp2 : c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)) * D ^ 2 * D =
        D * (D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) := by ring
    rw [hexp1, hexp2, chevalley_zpow_mul hX, chevalley_zpow_mul hX] at h1
    have huw : Commute (x (f (Collision.HexGen.longIdx j)) D) (x (f (Collision.HexGen.longIdx j + 1)) D) := hadj (Collision.HexGen.longIdx j)
    have huz : Commute (x (f (Collision.HexGen.longIdx j)) D) (x (f (Collision.HexGen.longIdx j + 2)) D) := hlong j
    have hconj : x (f (Collision.HexGen.longIdx j + 3)) D * x (f (Collision.HexGen.longIdx j)) D * (x (f (Collision.HexGen.longIdx j + 3)) D)⁻¹ =
        x (f (Collision.HexGen.longIdx j)) D * x (f (Collision.HexGen.longIdx j + 1)) D ^
          (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) *
        x (f (Collision.HexGen.longIdx j + 2)) D ^
          (D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) := by
      have hc : Commute (x (f (Collision.HexGen.longIdx j)) D)
          (x (f (Collision.HexGen.longIdx j + 1)) D ^ (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) *
            x (f (Collision.HexGen.longIdx j + 2)) D ^ (D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)))) :=
        (huw.zpow_right _).mul_right (huz.zpow_right _)
      calc
        x (f (Collision.HexGen.longIdx j + 3)) D * x (f (Collision.HexGen.longIdx j)) D * (x (f (Collision.HexGen.longIdx j + 3)) D)⁻¹
            = (x (f (Collision.HexGen.longIdx j + 3)) D * x (f (Collision.HexGen.longIdx j)) D * (x (f (Collision.HexGen.longIdx j + 3)) D)⁻¹ *
                (x (f (Collision.HexGen.longIdx j)) D)⁻¹) * x (f (Collision.HexGen.longIdx j)) D := by simp [mul_assoc]
        _ = (x (f (Collision.HexGen.longIdx j + 1)) D ^ (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) *
              x (f (Collision.HexGen.longIdx j + 2)) D ^ (D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)))) *
              x (f (Collision.HexGen.longIdx j)) D := by rw [h1]
        _ = x (f (Collision.HexGen.longIdx j)) D * x (f (Collision.HexGen.longIdx j + 1)) D ^
              (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) *
              x (f (Collision.HexGen.longIdx j + 2)) D ^
              (D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) := by
              rw [hc.symm.eq, mul_assoc]
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using hconj
  · intro j
    have hsl := hB2.short_long j
    have hzd := (hX.comm_step3_left _ _ _ _ hsl.1 hsl.2.1 hsl.2.2.1 hsl.2.2.2).2.2.1
    calc
      2 * (D ^ 2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)))
          = D ^ 2 * (2 * c₂₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))) := by ring
      _ = D ^ 2 * (c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)) *
            c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j + 1))) := by rw [hzd]
      _ = D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j)) *
            (D * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j + 1))) := by ring
  · intro j
    have hsl := hB2.short_long j
    exact mul_ne_zero hD (hX.comm_step3_left _ _ _ _ hsl.1 hsl.2.1 hsl.2.2.1 hsl.2.2.2).1
  · intro j
    have hsl := hB2.short_long j
    exact mul_ne_zero hD (hX.comm_step3_left _ _ _ _ hsl.1 hsl.2.1 hsl.2.2.1 hsl.2.2.2).2.1
  · rcases hne with ⟨i, hi⟩
    exact ⟨i, fun h => hi (congrArg Subtype.val h)⟩

/-- Restricting a scaled `IsChevalleyRootSystem` on a `G₂` subsystem to `K` gives an
`IsG2Dodecagon` in `K`. -/
lemma isG2Dodecagon_of_rank2G2 {ι R M N H : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} {f : ZMod 12 → ι} (hG2 : IsRank2G2 P α β f)
    {K : Subgroup H} {D : ℤ} (hD : D ≠ 0)
    (hmem : ∀ i : ZMod 12, x (f i) D ∈ K)
    (hne : ∃ i : ZMod 12, x (f i) D ≠ 1) :
    IsG2Dodecagon (fun i : ZMod 12 => (⟨x (f i) D, hmem i⟩ : K))
      (fun j : ZMod 6 => D * c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2)))
      (fun j : ZMod 6 => D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)))
      (fun j : ZMod 6 => D ^ 2 * c₂₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)))
      (fun j : ZMod 6 => D ^ 2 * c₁₂ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)))
      (fun j : ZMod 6 => D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    have ha := hG2.adj i
    exact (hX.comm_of_add_notMem _ _ ha.1 ha.2.1 ha.2.2 D D).eq
  · intro j
    apply Subtype.ext
    have hl := hG2.long_adj j
    exact (hX.comm_of_add_notMem _ _ hl.1 hl.2.1 hl.2.2 D D).eq
  · intro i
    apply Subtype.ext
    have ho := hG2.orth i
    exact (hX.comm_of_add_notMem _ _ ho.1 ho.2.1 ho.2.2 D D).eq
  · intro j
    apply Subtype.ext
    have hs := hG2.short_adj j
    obtain ⟨_, hcomm⟩ := hX.comm_step2 _ _ _ hs.1 hs.2.1 hs.2.2
    have h1 := hcomm D D
    have hexp : c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 1)) * D * D =
        D * (D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 1))) := by ring
    rw [hexp, chevalley_zpow_mul hX] at h1
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using h1
  · intro j
    apply Subtype.ext
    have hl := hG2.long_dist2 j
    obtain ⟨_, hcomm⟩ := hX.comm_step2 _ _ _ hl.1 hl.2.1 hl.2.2
    have h1 := hcomm D D
    have hexp : c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2)) * D * D =
        D * (D * c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2))) := by ring
    rw [hexp, chevalley_zpow_mul hX] at h1
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using h1
  · intro j
    apply Subtype.ext
    have hsd := hG2.short_dist2 j
    obtain ⟨_, _, _, _, _, hcomm⟩ :=
      hX.comm_step3_sym _ _ _ _ _ hsd.1 hsd.2.1 hsd.2.2.1 hsd.2.2.2.1 hsd.2.2.2.2
    have h1 := hcomm D D
    have hexp1 : c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) * D * D =
        D * (D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3))) := by ring
    have hexp2 : c₂₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) * D ^ 2 * D =
        D * (D ^ 2 * c₂₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3))) := by ring
    have hexp3 : c₁₂ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) * D * D ^ 2 =
        D * (D ^ 2 * c₁₂ (f (longIdx12 j - 1)) (f (longIdx12 j + 3))) := by ring
    rw [hexp1, hexp2, hexp3, chevalley_zpow_mul hX, chevalley_zpow_mul hX,
      chevalley_zpow_mul hX] at h1
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using h1
  · intro j
    have hsd := hG2.short_dist2 j
    have hzd :=
      (hX.comm_step3_sym _ _ _ _ _ hsd.1 hsd.2.1 hsd.2.2.1 hsd.2.2.2.1 hsd.2.2.2.2).2.2.2.1
    calc
      2 * (D ^ 2 * c₂₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)))
          = D ^ 2 * (2 * c₂₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3))) := by ring
      _ = D ^ 2 * (c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) *
            c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 1))) := by rw [hzd]
      _ = D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) *
            (D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 1))) := by ring
  · intro j
    have hsd := hG2.short_dist2 j
    have hzd :=
      (hX.comm_step3_sym _ _ _ _ _ hsd.1 hsd.2.1 hsd.2.2.1 hsd.2.2.2.1 hsd.2.2.2.2).2.2.2.2.1
    have hidx1 : longIdx12 (j + 1) - 1 = longIdx12 j + 1 := by
      rw [longIdx12_add_one]; ring
    have hidx2 : longIdx12 (j + 1) + 1 = longIdx12 j + 3 := by
      rw [longIdx12_add_one]; ring
    have hanti : c₁₁ (f (longIdx12 j + 3)) (f (longIdx12 j + 1)) =
        -c₁₁ (f (longIdx12 (j + 1) - 1)) (f (longIdx12 (j + 1) + 1)) := by
      rw [hidx1, hidx2]
      apply hX.c₁₁_antisymm
      refine ⟨f (longIdx12 (j + 1)), ?_⟩
      have hs := (hG2.short_adj (j + 1)).1
      rw [hidx1, hidx2] at hs
      exact hs.symm
    calc
      2 * (D ^ 2 * c₁₂ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)))
          = D ^ 2 * (2 * c₁₂ (f (longIdx12 j - 1)) (f (longIdx12 j + 3))) := by ring
      _ = D ^ 2 * (c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) *
            c₁₁ (f (longIdx12 j + 3)) (f (longIdx12 j + 1))) := by rw [hzd]
      _ = D ^ 2 * (c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) *
            (-c₁₁ (f (longIdx12 (j + 1) - 1)) (f (longIdx12 (j + 1) + 1)))) := by rw [hanti]
      _ = -(D * c₁₁ (f (longIdx12 j - 1)) (f (longIdx12 j + 3)) *
            (D * c₁₁ (f (longIdx12 (j + 1) - 1)) (f (longIdx12 (j + 1) + 1)))) := by ring
  · intro j
    have hl := hG2.long_dist2 j
    exact mul_ne_zero hD (hX.comm_step2 _ _ _ hl.1 hl.2.1 hl.2.2).1
  · intro j
    have hsd := hG2.short_dist2 j
    exact mul_ne_zero hD
      (hX.comm_step3_sym _ _ _ _ _ hsd.1 hsd.2.1 hsd.2.2.1 hsd.2.2.2.1 hsd.2.2.2.2).1
  · intro j
    have hs := hG2.short_adj j
    exact mul_ne_zero hD (hX.comm_step2 _ _ _ hs.1 hs.2.1 hs.2.2).1
  · rcases hne with ⟨i, hi⟩
    exact ⟨i, fun h => hi (congrArg Subtype.val h)⟩

/-- Long roots of a `G₂` rank-2 subsystem scaled into `K` form an `IsHeisenbergHexagon` in `K`. -/
lemma isHeisenbergHexagon_long_of_rank2G2 {ι R M N H : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} {f : ZMod 12 → ι} (hG2 : IsRank2G2 P α β f)
    {K : Subgroup H} {D : ℤ} (hD : D ≠ 0)
    (hmem : ∀ j : ZMod 6, x (f (longIdx12 j)) D ∈ K)
    (hne : ∃ j : ZMod 6, x (f (longIdx12 j)) D ≠ 1) :
    HigherRank.IsHeisenbergHexagon (fun j : ZMod 6 => (⟨x (f (longIdx12 j)) D, hmem j⟩ : K))
      (fun j : ZMod 6 => D * c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [longIdx12_add_one]
    have hl := hG2.long_adj j
    exact (hX.comm_of_add_notMem _ _ hl.1 hl.2.1 hl.2.2 D D).eq
  · intro j
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
    rw [longIdx12_sub_one, longIdx12_add_one]
    have hl := hG2.long_dist2 j
    obtain ⟨_, hcomm⟩ := hX.comm_step2 _ _ _ hl.1 hl.2.1 hl.2.2
    have h1 := hcomm D D
    have hexp : c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2)) * D * D =
        D * (D * c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2))) := by ring
    rw [hexp, chevalley_zpow_mul hX] at h1
    exact h1
  · intro j
    have hl := hG2.long_dist2 j
    exact mul_ne_zero hD (hX.comm_step2 _ _ _ hl.1 hl.2.1 hl.2.2).1
  · rcases hne with ⟨j, hj⟩
    exact ⟨j, fun h => hj (congrArg Subtype.val h)⟩

/-! ### Headlines 14–17: Uniform rank-2 Chevalley theorems -/

/-- **Uniform Rank-2 Chevalley Non-Diffuseness Criterion** (Headline 14). -/
theorem chevalley_not_diffuse {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hne : ∃ r ∈ rank2Span P α β, x r 1 ≠ 1) :
    ¬ Collision.Diffuse H := by
  intro hdiff
  have : Collision.Diffuse (⊤ : Subgroup H) := Collision.Diffuse.instSubgroup ⊤
  rcases hne with ⟨r₀, hr₀, hx₀⟩
  rcases rank2_classification hsum with ⟨f, hA2⟩ | ⟨f, hB2⟩ | ⟨f, hG2⟩
  · obtain ⟨i₀, rfl⟩ := hA2.surj_span r₀ hr₀
    exact heisenbergHexagon_not_diffuse
      (isHeisenbergHexagon_of_rank2A2 hX hA2 (K := ⊤) (D := 1) one_ne_zero
        (fun _ => Subgroup.mem_top _) ⟨i₀, hx₀⟩) inferInstance
  · obtain ⟨i₀, rfl⟩ := hB2.surj_span r₀ hr₀
    exact Collision.HexGen.Proved.b2Octagon_not_diffuse
      (isB2Octagon_of_rank2B2 hX hB2 (K := ⊤) (D := 1) one_ne_zero
        (fun _ => Subgroup.mem_top _) ⟨i₀, hx₀⟩) inferInstance
  · obtain ⟨i₀, rfl⟩ := hG2.surj_span r₀ hr₀
    exact g2Dodecagon_not_diffuse
      (isG2Dodecagon_of_rank2G2 hX hG2 (K := ⊤) (D := 1) one_ne_zero
        (fun _ => Subgroup.mem_top _) ⟨i₀, hx₀⟩) inferInstance

/-- **Uniform Finite-Index Quantitative Chevalley Ravel Criterion** (Headline 16). -/
theorem chevalley_finiteIndex_exists_ravel {ι R M N H : Type*}
    [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hinf : ∀ r ∈ rank2Span P α β, ∀ n : ℤ, n ≠ 0 → x r n ≠ 1)
    (K : Subgroup H) [K.FiniteIndex] :
    ∃ A : Finset K, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2
        ((Finset.univ.sup fun p : ι × ι => (c₁₁ p.1 p.2).natAbs) * K.index ^ 8) + 3744 := by
  classical
  set M := Finset.univ.sup fun p : ι × ι => (c₁₁ p.1 p.2).natAbs
  have hKpos : 1 ≤ K.index := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have hle_M : ∀ a b : ι, (c₁₁ a b).natAbs ≤ M := fun a b =>
    Finset.le_sup (f := fun p : ι × ι => (c₁₁ p.1 p.2).natAbs) (Finset.mem_univ (a, b))
  have hpow68 : K.index ^ 6 ≤ K.index ^ 8 := Nat.pow_le_pow_right hKpos (by omega)
  rcases rank2_classification hsum with ⟨f, hA2⟩ | ⟨f, hB2⟩ | ⟨f, hG2⟩
  · obtain ⟨D, hD1, hDle, hDmem⟩ :=
      exists_common_pow_mem_of_finiteIndex K (fun i : ZMod 6 => x (f i) 1)
    have hDle6 : D ≤ K.index ^ 6 := by simpa [ZMod.card] using hDle
    have hmem : ∀ i : ZMod 6, x (f i) (D : ℤ) ∈ K := fun i => by
      rw [chevalley_zpow hX, zpow_natCast]; exact hDmem i
    have hne : ∃ i : ZMod 6, x (f i) (D : ℤ) ≠ 1 :=
      ⟨0, hinf (f 0) (hA2.mem_span 0) (D : ℤ) (by omega)⟩
    have hhex := isHeisenbergHexagon_of_rank2A2 hX hA2 (K := K) (D := (D : ℤ))
      (by omega) hmem hne
    have hinfK : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → (⟨x (f i) (D : ℤ), hmem i⟩ : K) ^ n ≠ 1 := by
      intro i n hn heq
      have hv : x (f i) ((D : ℤ) * n) = 1 := by
        rw [chevalley_zpow_mul hX]
        simpa [Subgroup.coe_zpow] using congrArg Subtype.val heq
      exact hinf (f i) (hA2.mem_span i) ((D : ℤ) * n) (mul_ne_zero (by omega) hn) hv
    obtain ⟨A, hA, hcard⟩ := heisenbergHexagon_exists_ravel hhex hinfK
    have hsup : (Finset.univ.sup fun i : ZMod 6 =>
        ((D : ℤ) * c₁₁ (f (i - 1)) (f (i + 1))).natAbs) ≤ M * K.index ^ 8 := by
      apply Finset.sup_le
      intro i _
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      exact Nat.mul_le_mul (hle_M _ _) (hDle6.trans hpow68)
    have hlog := Nat.log_mono_right hsup (b := 2)
    exact ⟨A, hA, by omega⟩
  · obtain ⟨D, hD1, hDle, hDmem⟩ :=
      exists_common_pow_mem_of_finiteIndex K (fun i : ZMod 8 => x (f i) 1)
    have hDle8 : D ≤ K.index ^ 8 := by simpa [ZMod.card] using hDle
    have hmem : ∀ i : ZMod 8, x (f i) (D : ℤ) ∈ K := fun i => by
      rw [chevalley_zpow hX, zpow_natCast]; exact hDmem i
    have hne : ∃ i : ZMod 8, x (f i) (D : ℤ) ≠ 1 :=
      ⟨0, hinf (f 0) (hB2.mem_span 0) (D : ℤ) (by omega)⟩
    have hoct := isB2Octagon_of_rank2B2 hX hB2 (K := K) (D := (D : ℤ))
      (by omega) hmem hne
    have hinfK : ∀ i : ZMod 8, ∀ n : ℤ, n ≠ 0 → (⟨x (f i) (D : ℤ), hmem i⟩ : K) ^ n ≠ 1 := by
      intro i n hn heq
      have hv : x (f i) ((D : ℤ) * n) = 1 := by
        rw [chevalley_zpow_mul hX]
        simpa [Subgroup.coe_zpow] using congrArg Subtype.val heq
      exact hinf (f i) (hB2.mem_span i) ((D : ℤ) * n) (mul_ne_zero (by omega) hn) hv
    obtain ⟨A, hA, hcard⟩ := Collision.HexGen.Proved.b2Octagon_exists_ravel hoct hinfK
    have hsup : (Finset.univ.sup fun j : ZMod 4 =>
        max ((D : ℤ) * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j))).natAbs
          ((D : ℤ) * c₁₁ (f (Collision.HexGen.longIdx j + 3)) (f (Collision.HexGen.longIdx j + 1))).natAbs) ≤ M * K.index ^ 8 := by
      apply Finset.sup_le
      intro j _
      apply max_le
      · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul (hle_M _ _) hDle8
      · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul (hle_M _ _) hDle8
    have hlog := Nat.log_mono_right hsup (b := 2)
    exact ⟨A, hA, by omega⟩
  · obtain ⟨D, hD1, hDle, hDmem⟩ :=
      exists_common_pow_mem_of_finiteIndex K (fun j : ZMod 6 => x (f (longIdx12 j)) 1)
    have hDle6 : D ≤ K.index ^ 6 := by simpa [ZMod.card] using hDle
    have hmem : ∀ j : ZMod 6, x (f (longIdx12 j)) (D : ℤ) ∈ K := fun j => by
      rw [chevalley_zpow hX, zpow_natCast]; exact hDmem j
    have hne : ∃ j : ZMod 6, x (f (longIdx12 j)) (D : ℤ) ≠ 1 :=
      ⟨0, hinf (f (longIdx12 0)) (hG2.mem_span (longIdx12 0)) (D : ℤ) (by omega)⟩
    have hhex := isHeisenbergHexagon_long_of_rank2G2 hX hG2 (K := K) (D := (D : ℤ))
      (by omega) hmem hne
    have hinfK : ∀ j : ZMod 6, ∀ n : ℤ, n ≠ 0 →
        (⟨x (f (longIdx12 j)) (D : ℤ), hmem j⟩ : K) ^ n ≠ 1 := by
      intro j n hn heq
      have hv : x (f (longIdx12 j)) ((D : ℤ) * n) = 1 := by
        rw [chevalley_zpow_mul hX]
        simpa [Subgroup.coe_zpow] using congrArg Subtype.val heq
      exact hinf (f (longIdx12 j)) (hG2.mem_span (longIdx12 j)) ((D : ℤ) * n)
        (mul_ne_zero (by omega) hn) hv
    obtain ⟨A, hA, hcard⟩ := heisenbergHexagon_exists_ravel hhex hinfK
    have hsup : (Finset.univ.sup fun j : ZMod 6 =>
        ((D : ℤ) * c₁₁ (f (longIdx12 j - 2)) (f (longIdx12 j + 2))).natAbs) ≤ M * K.index ^ 8 := by
      apply Finset.sup_le
      intro j _
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      exact Nat.mul_le_mul (hle_M _ _) (hDle6.trans hpow68)
    have hlog := Nat.log_mono_right hsup (b := 2)
    exact ⟨A, hA, by omega⟩

/-- **Uniform Quantitative Chevalley Ravel Criterion** (Headline 15). -/
theorem chevalley_exists_ravel {ι R M N H : Type*}
    [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hinf : ∀ r ∈ rank2Span P α β, ∀ n : ℤ, n ≠ 0 → x r n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2
        (Finset.univ.sup fun p : ι × ι => (c₁₁ p.1 p.2).natAbs) + 3744 := by
  obtain ⟨A, hA, hcard⟩ := chevalley_finiteIndex_exists_ravel hX hsum hinf (⊤ : Subgroup H)
  have htop : (⊤ : Subgroup H).index = 1 := Subgroup.index_top
  rw [htop, one_pow, mul_one] at hcard
  refine ⟨A.map ⟨(⊤ : Subgroup H).subtype, Subtype.val_injective⟩,
    (Collision.isRavel_map_iff _ Subtype.val_injective).mpr hA, ?_⟩
  simpa using hcard

/-- **Uniform Failure of Virtual Diffuseness for Higher-Rank Split Chevalley Groups**
(Headline 17). -/
theorem chevalley_finiteIndex_not_diffuse {ι R M N H : Type*}
    [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Group H]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    {x : ι → ℤ → H} {c₁₁ c₂₁ c₁₂ : ι → ι → ℤ}
    (hX : IsChevalleyRootSystem P x c₁₁ c₂₁ c₁₂)
    {α β : ι} (hsum : P.root α + P.root β ∈ Set.range P.root)
    (hinf : ∃ r ∈ rank2Span P α β, ∀ n : ℤ, n ≠ 0 → x r n ≠ 1)
    (K : Subgroup H) [K.FiniteIndex] :
    ¬ Collision.Diffuse K := by
  rcases hinf with ⟨r₀, hr₀, hx₀⟩
  rcases rank2_classification hsum with ⟨f, hA2⟩ | ⟨f, hB2⟩ | ⟨f, hG2⟩
  · obtain ⟨i₀, rfl⟩ := hA2.surj_span r₀ hr₀
    obtain ⟨D, hD1, _, hDmem⟩ :=
      exists_common_pow_mem_of_finiteIndex K (fun i : ZMod 6 => x (f i) 1)
    have hmem : ∀ i : ZMod 6, x (f i) (D : ℤ) ∈ K := fun i => by
      rw [chevalley_zpow hX, zpow_natCast]; exact hDmem i
    exact heisenbergHexagon_not_diffuse
      (isHeisenbergHexagon_of_rank2A2 hX hA2 (K := K) (D := (D : ℤ))
        (by omega) hmem ⟨i₀, hx₀ (D : ℤ) (by omega)⟩)
  · obtain ⟨i₀, rfl⟩ := hB2.surj_span r₀ hr₀
    obtain ⟨D, hD1, _, hDmem⟩ :=
      exists_common_pow_mem_of_finiteIndex K (fun i : ZMod 8 => x (f i) 1)
    have hmem : ∀ i : ZMod 8, x (f i) (D : ℤ) ∈ K := fun i => by
      rw [chevalley_zpow hX, zpow_natCast]; exact hDmem i
    exact Collision.HexGen.Proved.b2Octagon_not_diffuse
      (isB2Octagon_of_rank2B2 hX hB2 (K := K) (D := (D : ℤ))
        (by omega) hmem ⟨i₀, hx₀ (D : ℤ) (by omega)⟩)
  · obtain ⟨i₀, rfl⟩ := hG2.surj_span r₀ hr₀
    obtain ⟨D, hD1, _, hDmem⟩ :=
      exists_common_pow_mem_of_finiteIndex K (fun i : ZMod 12 => x (f i) 1)
    have hmem : ∀ i : ZMod 12, x (f i) (D : ℤ) ∈ K := fun i => by
      rw [chevalley_zpow hX, zpow_natCast]; exact hDmem i
    exact g2Dodecagon_not_diffuse
      (isG2Dodecagon_of_rank2G2 hX hG2 (K := K) (D := (D : ℤ))
        (by omega) hmem ⟨i₀, hx₀ (D : ℤ) (by omega)⟩)

end Collision.Chevalley.Proof
