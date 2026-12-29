/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.Statement
public import Order.Kappa.Extensions

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# General helper lemmas for `finiteSubgroupCeiling` and `Collision.collisionCapacity`

Provides:
* `KappaPred.finiteSubgroupCeiling_le_collisionCapacity`: `τ(G) ≤ κ(G)` for every group `G`.
* `KappaPred.collisionCapacity_le_of_diffuse_ker`: if `π : G →* Q` has a diffuse kernel, then
  `κ(G) ≤ κ(Q)`.
* `KappaPred.finiteSubgroupCeiling_congr` and `KappaPred.collisionCapacity_congr`: invariance
  under `MulEquiv`.
* `KappaPred.hasMinMult_pi_two_pow`: `k`-fold product amplification `HasMinMult A B 2` gives
  `HasMinMult _ _ (2 ^ k)` in `Fin k → G`.
* `KappaPred.finiteSubgroupCeiling_sl2_eq_two_mul_psl2`: when `negOneSL2 R ≠ 1`,
  `τ(SL₂(R)) = 2 * τ(PSL₂(R))`.
-/

@[expose] public section

namespace KappaPred

open Collision Finset
open scoped Pointwise

/-! ### Basic `τ ≤ κ` and `MulEquiv` invariance -/

/-- Any finite subgroup `H ≤ G` satisfies `HasMinMult H H (Nat.card H)`. -/
theorem hasMinMult_of_finite_subgroup {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    ∃ A : Finset G, HasMinMult A A (Nat.card H) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let A : Finset G := Finset.univ.image (fun x : H ↦ (x : G))
  have hmem : ∀ g : G, g ∈ A ↔ g ∈ H := fun g ↦ by
    simp only [A, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
  have hAne : A.Nonempty := ⟨1, (hmem 1).mpr H.one_mem⟩
  refine ⟨A, hAne, hAne, fun g hg ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  have hgab : a * b ∈ H := H.mul_mem ((hmem a).mp ha) ((hmem b).mp hb)
  rw [repCount_eq_card_filter, Nat.card_eq_fintype_card]
  have hcard : Fintype.card H = A.card := by
    rw [← Finset.card_univ]
    exact (Finset.card_image_of_injective Finset.univ Subtype.val_injective).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun x : G ↦ (x, x⁻¹ * (a * b))) ?_ ?_
  · intro x hx
    have hxH : x ∈ H := (hmem x).mp hx
    have hyH : x⁻¹ * (a * b) ∈ H := H.mul_mem (H.inv_mem hxH) hgab
    rw [mem_coe, mem_filter, mem_product]
    exact ⟨⟨hx, (hmem _).mpr hyH⟩, by group⟩
  · intro x₁ _ x₂ _ h
    exact congrArg Prod.fst h

/-- For any group `G`, the torsion ceiling `τ(G)` is bounded above by `κ(G)`. -/
theorem finiteSubgroupCeiling_le_collisionCapacity (G : Type*) [Group G] :
    finiteSubgroupCeiling G ≤ Collision.collisionCapacity G := by
  refine iSup_le fun H ↦ iSup_le fun hfin ↦ ?_
  have _ : Finite H := hfin
  obtain ⟨A, hA⟩ := hasMinMult_of_finite_subgroup H
  exact le_sSup ⟨Nat.card H, rfl, m2_ne_top_iff.mpr ⟨A, A, hA⟩⟩

/-- Lower bound on `finiteSubgroupCeiling G` from a single finite subgroup `H ≤ G`. -/
theorem card_le_finiteSubgroupCeiling {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    (Nat.card H : ℕ∞) ≤ finiteSubgroupCeiling G :=
  le_iSup_of_le H (le_iSup_of_le inferInstance le_rfl)

/-- Lower bound on `collisionCapacity G` from a single finite subgroup `H ≤ G`. -/
theorem card_le_collisionCapacity_of_finite_subgroup {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] : (Nat.card H : ℕ∞) ≤ Collision.collisionCapacity G :=
  (card_le_finiteSubgroupCeiling H).trans (finiteSubgroupCeiling_le_collisionCapacity G)

/-- `finiteSubgroupCeiling` is monotone along injective group homomorphisms. -/
theorem finiteSubgroupCeiling_le_of_injective {H G : Type*} [Group H] [Group G]
    (f : H →* G) (hf : Function.Injective f) :
    finiteSubgroupCeiling H ≤ finiteSubgroupCeiling G := by
  refine iSup_le fun K ↦ iSup_le fun hfin ↦ ?_
  have _ : Finite K := hfin
  let e : K ≃* K.map f := Subgroup.equivMapOfInjective K f hf
  have _ : Finite (K.map f) := Finite.of_equiv K e.toEquiv
  have hcard : Nat.card K = Nat.card (K.map f) := Nat.card_congr e.toEquiv
  rw [hcard]
  exact card_le_finiteSubgroupCeiling (K.map f)

/-- `finiteSubgroupCeiling` is invariant under `MulEquiv`. -/
theorem finiteSubgroupCeiling_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    finiteSubgroupCeiling G = finiteSubgroupCeiling H :=
  le_antisymm (finiteSubgroupCeiling_le_of_injective e.toMonoidHom e.injective)
    (finiteSubgroupCeiling_le_of_injective e.symm.toMonoidHom e.symm.injective)

/-- `collisionCapacity` is invariant under `MulEquiv` (reusing `Kappa.collisionCapacity_congr`). -/
theorem collisionCapacity_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Collision.collisionCapacity G = Collision.collisionCapacity H :=
  Kappa.collisionCapacity_congr e

/-- Diffuse-kernel capacity bound (reusing `Kappa.collisionCapacity_le_of_diffuse_ker`). -/
theorem collisionCapacity_le_of_diffuse_ker {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) [Collision.Diffuse π.ker] :
    Collision.collisionCapacity G ≤ Collision.collisionCapacity Q :=
  Kappa.collisionCapacity_le_of_diffuse_ker π

/-- Representation count splits multiplicatively on Cartesian products
(reusing `Kappa.repCount_product`). -/
theorem repCount_product {G H : Type*} [Mul G] [Mul H]
    (A₁ B₁ : Finset G) (A₂ B₂ : Finset H) (g : G) (h : H) :
    repCount (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (g, h) = repCount A₁ B₁ g * repCount A₂ B₂ h :=
  Kappa.repCount_product A₁ B₁ A₂ B₂ g h

/-- `HasMinMult` is supermultiplicative on direct products (reusing `Kappa.hasMinMult_product`). -/
theorem hasMinMult_product {G H : Type*} [Mul G] [Mul H]
    {A₁ B₁ : Finset G} {A₂ B₂ : Finset H} {m n : ℕ}
    (h₁ : HasMinMult A₁ B₁ m) (h₂ : HasMinMult A₂ B₂ n) :
    HasMinMult (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (m * n) :=
  Kappa.hasMinMult_product h₁ h₂

/-- If `G` admits a `HasMinMult A B m` pair, then `Fin k → G` admits a `HasMinMult` pair with
multiplicity `m ^ k`. -/
theorem exists_hasMinMult_pi_pow {G : Type*} [Group G] {m : ℕ}
    (h : ∃ A B : Finset G, HasMinMult A B m) (k : ℕ) :
    ∃ A B : Finset (Fin k → G), HasMinMult A B (m ^ k) := by
  induction k with
  | zero =>
    refine ⟨{1}, {1}, hasMinMult_singleton (1 : Fin 0 → G) (by simp)⟩
  | succ k ih =>
    obtain ⟨A₀, B₀, h₀⟩ := h
    obtain ⟨Ak, Bk, hk⟩ := ih
    let e : (G × (Fin k → G)) ≃* (Fin (k + 1) → G) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (funext fun i ↦ rfl)
        right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun p q ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    have hprod : HasMinMult (A₀ ×ˢ Ak) (B₀ ×ˢ Bk) (m * m ^ k) :=
      hasMinMult_product h₀ hk
    rw [← pow_succ'] at hprod
    exact ⟨_, _, hprod.map e.toMulHom e.injective⟩

/-! ### `τ(SL₂(R)) = 2 * τ(PSL₂(R))` when `-I ≠ I` -/

/-- Elements of `negOneSubgroup R` are `1` or `negOneSL2 R`. -/
lemma mem_negOneSubgroup_iff {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    g ∈ negOneSubgroup R ↔ g = 1 ∨ g = negOneSL2 R := by
  have hsq : negOneSL2 R * negOneSL2 R = 1 := Subtype.ext (by
    change (-(1 : Matrix (Fin 2) (Fin 2) R)) * (-(1 : Matrix (Fin 2) (Fin 2) R)) = 1
    simp)
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [show m + m = 2 * m by ring, zpow_mul]
      have h2 : (negOneSL2 R) ^ (2 : ℤ) = 1 := by
        change (negOneSL2 R) ^ (2 : ℕ) = 1; rw [sq]; exact hsq
      rw [h2, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_one]
      have h2 : (negOneSL2 R) ^ (2 : ℤ) = 1 := by
        change (negOneSL2 R) ^ (2 : ℕ) = 1; rw [sq]; exact hsq
      rw [h2, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- When `negOneSL2 R ≠ 1`, the central subgroup `{±I}` has cardinality `2`. -/
lemma card_negOneSubgroup {R : Type*} [CommRing R] (hne : negOneSL2 R ≠ 1) :
    Nat.card (negOneSubgroup R) = 2 := by
  classical
  let e : Fin 2 ≃ negOneSubgroup R :=
    { toFun := fun i ↦ if i = 0 then ⟨1, Subgroup.one_mem _⟩
        else ⟨negOneSL2 R, Subgroup.mem_zpowers _⟩
      invFun := fun x ↦ if x.1 = 1 then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hne]
      right_inv := fun x ↦ by
        rcases (mem_negOneSubgroup_iff x.1).mp x.2 with h | h
        · apply Subtype.ext; simp [h]
        · apply Subtype.ext; simp [hne, h] }
  rw [← Nat.card_congr e]
  simp

/-- Whenever `negOneSL2 R ≠ 1`, `τ(SL₂(R)) = 2 * τ(PSL₂(R))`. -/
theorem finiteSubgroupCeiling_sl2_eq_two_mul_psl2 {R : Type*} [CommRing R]
    (hne : negOneSL2 R ≠ 1) :
    finiteSubgroupCeiling (Matrix.SpecialLinearGroup (Fin 2) R) =
      2 * finiteSubgroupCeiling (PSL2 R) := by
  let π : Matrix.SpecialLinearGroup (Fin 2) R →* PSL2 R :=
    QuotientGroup.mk' (negOneSubgroup R)
  have hker_card : Nat.card (negOneSubgroup R) = 2 := card_negOneSubgroup hne
  have _ : Finite (negOneSubgroup R) := Nat.finite_of_card_ne_zero (by omega)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun H ↦ iSup_le fun hfin ↦ ?_
    have _ : Finite H := hfin
    let Hbar : Subgroup (PSL2 R) := H.map π
    have hf_surj : Function.Surjective (fun x : H ↦ (⟨π x.1, ⟨x.1, x.2, rfl⟩⟩ : Hbar)) := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have _ : Finite Hbar := Finite.of_surjective _ hf_surj
    let φ : H →* Hbar :=
      { toFun := fun x ↦ ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
    have hcard_mul : Nat.card H = Nat.card Hbar * Nat.card φ.ker := by
      have e := QuotientGroup.quotientKerEquivOfSurjective φ hf_surj
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      rw [Nat.card_congr e.toEquiv] at h1
      exact h1
    have hker_le : Nat.card φ.ker ≤ 2 := by
      let emb : φ.ker → negOneSubgroup R := fun x ↦
        ⟨x.1.1, by
          have hx : π x.1.1 = 1 := congrArg Subtype.val x.2
          exact (QuotientGroup.eq_one_iff _).mp hx⟩
      have hemb : Function.Injective emb := fun x y h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : negOneSubgroup R → _) h))
      calc Nat.card φ.ker ≤ Nat.card (negOneSubgroup R) :=
            Nat.card_le_card_of_injective emb hemb
        _ = 2 := hker_card
    have hle : Nat.card H ≤ 2 * Nat.card Hbar := by
      rw [hcard_mul, mul_comm]
      exact Nat.mul_le_mul_right _ hker_le
    calc (Nat.card H : ℕ∞) ≤ ((2 * Nat.card Hbar : ℕ) : ℕ∞) := by exact_mod_cast hle
      _ = 2 * (Nat.card Hbar : ℕ∞) := by push_cast; rfl
      _ ≤ 2 * finiteSubgroupCeiling (PSL2 R) :=
          mul_le_mul_right (card_le_finiteSubgroupCeiling Hbar) 2
  · rw [finiteSubgroupCeiling, ENat.mul_iSup]
    refine iSup_le fun F ↦ ?_
    rw [ENat.mul_iSup]
    refine iSup_le fun hfin ↦ ?_
    have _ : Finite F := hfin
    let Ftilde : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) := F.comap π
    let ψ : Ftilde →* F :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨g, hq⟩, rfl⟩
    let ek : ψ.ker ≃ negOneSubgroup R :=
      { toFun := fun x ↦ ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2)⟩
        invFun := fun x ↦
          ⟨⟨x.1, by
            change QuotientGroup.mk x.1 ∈ F
            rw [(QuotientGroup.eq_one_iff _).mpr x.2]
            exact F.one_mem⟩,
            Subtype.ext (by
              change QuotientGroup.mk x.1 = 1
              exact (QuotientGroup.eq_one_iff _).mpr x.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Finite ψ.ker := Finite.of_equiv _ ek.symm
    have hq_equiv := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
    have _ : Finite (Ftilde ⧸ ψ.ker) := Finite.of_equiv F hq_equiv.symm.toEquiv
    have _ : Finite Ftilde := by
      let pair : (Ftilde ⧸ ψ.ker) × ψ.ker → Ftilde := fun p ↦ p.1.out * p.2.1
      refine Finite.of_surjective pair fun g ↦ ?_
      let q : Ftilde ⧸ ψ.ker := QuotientGroup.mk g
      have hm : q.out⁻¹ * g ∈ ψ.ker := QuotientGroup.eq.mp (Quotient.out_eq q)
      exact ⟨(q, ⟨q.out⁻¹ * g, hm⟩), by simp [pair]⟩
    have hcard_eq : Nat.card Ftilde = 2 * Nat.card F := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
      rw [Nat.card_congr hq_equiv.toEquiv, Nat.card_congr ek, hker_card, mul_comm] at h1
      exact h1
    calc 2 * (Nat.card F : ℕ∞) = ((2 * Nat.card F : ℕ) : ℕ∞) := by push_cast; rfl
      _ = (Nat.card Ftilde : ℕ∞) := by rw [hcard_eq]
      _ ≤ finiteSubgroupCeiling (Matrix.SpecialLinearGroup (Fin 2) R) :=
          card_le_finiteSubgroupCeiling Ftilde

end KappaPred
