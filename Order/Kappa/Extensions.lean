module

public import Collision.Capacity
public import Collision.Diffuse
public import Mathlib.GroupTheory.Index

import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group

/-!
# Extension and direct-product laws for collision capacity

This file establishes the functorial calculus for `Collision.m2` and `Collision.collisionCapacity`
under group homomorphisms and direct products:

* `Kappa.m2_eq_ker_of_uniqueProds` and `Kappa.collisionCapacity_eq_ker_of_uniqueProds`:
  exact invariance under homomorphisms into any `UniqueProds` group.
* `Kappa.collisionCapacity_le_index_mul_quotient` and
  `Kappa.collisionCapacity_le_of_diffuse_ker`: diffuse-subgroup extension ceilings.
* `Kappa.collisionCapacity_mul_le_prod` and
  `Kappa.collisionCapacity_prod_eq_of_diffuse_index`: supermultiplicativity and exact product
  formula when one factor attains its diffuse index.
-/

@[expose] public section

namespace Kappa

open Collision Finset
open scoped Pointwise

/-! ### Basic helper lemmas for `collisionCapacity` -/

/-- If `(k : ℕ∞) ≤ collisionCapacity G` in a nonempty magma, then `m2 G k ≠ ⊤`. -/
lemma m2_ne_top_of_le_collisionCapacity {G : Type*} [Mul G] [Nonempty G] {k : ℕ}
    (hk : (k : ℕ∞) ≤ collisionCapacity G) : m2 G k ≠ ⊤ := by
  by_contra htop
  cases k with
  | zero =>
    obtain ⟨a⟩ := ‹Nonempty G›
    exact (m2_ne_top_iff.mpr ⟨{a}, {a}, hasMinMult_singleton a (Nat.zero_le 1)⟩) htop
  | succ k =>
    have hle : collisionCapacity G ≤ (k : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨m, rfl, hm⟩
      have hmk : m ≤ k := by
        by_contra hgt
        have hge : k + 1 ≤ m := by omega
        exact hm (top_unique (htop ▸ m2_mono G hge))
      exact_mod_cast hmk
    have : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hk.trans hle
    have : k + 1 ≤ k := by exact_mod_cast this
    omega

open scoped Classical in
/-- If `collisionCapacity G ≤ (c : ℕ∞)`, then every product set `A * B` of nonempty finite subsets
of `G` contains an element of representation count at most `c`. -/
lemma exists_repCount_le_of_collisionCapacity_le {G : Type*} [Mul G] {c : ℕ}
    (hc : collisionCapacity G ≤ (c : ℕ∞)) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ g ∈ A * B, repCount A B g ≤ c := by
  by_contra hno
  push Not at hno
  have hmin : HasMinMult A B (c + 1) := ⟨hA, hB, fun g hg ↦ hno g hg⟩
  have hge : ((c + 1 : ℕ) : ℕ∞) ≤ collisionCapacity G :=
    le_sSup ⟨c + 1, rfl, m2_ne_top_iff.mpr ⟨A, B, hmin⟩⟩
  have hle : ((c + 1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) := hge.trans hc
  have : c + 1 ≤ c := by exact_mod_cast hle
  omega

/-- Isomorphic magmas have the same `m2` spectrum. -/
lemma m2_congr {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) (k : ℕ) :
    m2 G k = m2 H k :=
  le_antisymm (m2_le_of_injective e.symm.toMulHom e.symm.injective k)
    (m2_le_of_injective e.toMulHom e.injective k)

/-- Isomorphic magmas have the same collision capacity. -/
lemma collisionCapacity_congr {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) :
    collisionCapacity G = collisionCapacity H :=
  le_antisymm (collisionCapacity_le_of_injective e.toMulHom e.injective)
    (collisionCapacity_le_of_injective e.symm.toMulHom e.symm.injective)

/-! ### UP-quotient invariance -/

/-- **UP-quotient invariance for `m2`**: any homomorphism `φ : G →* Q` into a `UniqueProds` group
preserves the entire two-sided collision spectrum `m2 G k = m2 φ.ker k`. -/
theorem m2_eq_ker_of_uniqueProds {G Q : Type*} [Group G] [Group Q] [UniqueProds Q]
    (φ : G →* Q) (k : ℕ) : m2 G k = m2 φ.ker k := by
  classical
  refine le_antisymm (m2_le_of_injective φ.ker.subtype.toMulHom Subtype.val_injective k) ?_
  refine le_sInf ?_
  rintro _ ⟨A, B, ⟨hA, hB, hmult⟩, rfl⟩
  let AQ : Finset Q := A.image φ
  let BQ : Finset Q := B.image φ
  obtain ⟨qA, hqA, qB, hqB, huniq⟩ :=
    UniqueProds.uniqueMul_of_nonempty (hA.image φ) (hB.image φ)
  let A₁ : Finset G := A.filter fun a ↦ φ a = qA
  let B₁ : Finset G := B.filter fun b ↦ φ b = qB
  obtain ⟨a₀, ha₀, hφa₀⟩ := mem_image.mp hqA
  obtain ⟨b₀, hb₀, hφb₀⟩ := mem_image.mp hqB
  have ha₀₁ : a₀ ∈ A₁ := mem_filter.mpr ⟨ha₀, hφa₀⟩
  have hb₀₁ : b₀ ∈ B₁ := mem_filter.mpr ⟨hb₀, hφb₀⟩
  -- Pull back the translated fibers `a₀⁻¹ A₁` and `B₁ b₀⁻¹` into `φ.ker`.
  let A₀ : Finset φ.ker :=
    A₁.preimage (fun x : φ.ker ↦ a₀ * (x : G))
      (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel h))
  let B₀ : Finset φ.ker :=
    B₁.preimage (fun y : φ.ker ↦ (y : G) * b₀)
      (fun _ _ _ _ h ↦ Subtype.ext (mul_right_cancel h))
  have hA₀ne : A₀.Nonempty := ⟨1, mem_preimage.mpr (by simpa using ha₀₁)⟩
  have hB₀ne : B₀.Nonempty := ⟨1, mem_preimage.mpr (by simpa using hb₀₁)⟩
  have hA₀card : A₀.card ≤ A.card := by
    calc
      A₀.card ≤ A₁.card :=
        card_le_card_of_injOn (fun x : φ.ker ↦ a₀ * (x : G))
          (fun x hx ↦ mem_preimage (f := fun x : φ.ker ↦ a₀ * (x : G)) |>.mp hx)
          (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel h))
      _ ≤ A.card := card_filter_le _ _
  have hB₀card : B₀.card ≤ B.card := by
    calc
      B₀.card ≤ B₁.card :=
        card_le_card_of_injOn (fun y : φ.ker ↦ (y : G) * b₀)
          (fun y hy ↦ mem_preimage (f := fun y : φ.ker ↦ (y : G) * b₀) |>.mp hy)
          (fun _ _ _ _ h ↦ Subtype.ext (mul_right_cancel h))
      _ ≤ B.card := card_filter_le _ _
  have hmin : HasMinMult A₀ B₀ k := by
    refine ⟨hA₀ne, hB₀ne, fun z hz ↦ ?_⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := by
      have hz' : z ∈ A₀ * B₀ := by convert hz
      exact mem_mul.mp hz'
    have hx₀' : a₀ * (x₀ : G) ∈ A₁ :=
      (mem_preimage (f := fun x : φ.ker ↦ a₀ * (x : G))).mp hx₀
    have hy₀' : (y₀ : G) * b₀ ∈ B₁ :=
      (mem_preimage (f := fun y : φ.ker ↦ (y : G) * b₀)).mp hy₀
    have hprod_mem : a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀ ∈ A * B := by
      have heq : a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀ = (a₀ * (x₀ : G)) * ((y₀ : G) * b₀) := by
        simp [mul_assoc]
      rw [heq]
      exact mul_mem_mul (mem_filter.mp hx₀').1 (mem_filter.mp hy₀').1
    have hge : k ≤ repCount A B (a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀) :=
      hmult _ (by convert hprod_mem)
    refine hge.trans ?_
    rw [repCount_eq_card_filter, repCount_eq_card_filter]
    -- Every representation of `a₀ * (x₀ * y₀) * b₀` in `A × B` comes from `A₀ × B₀`.
    have heq : ((A₀ ×ˢ B₀).filter fun p ↦ p.1 * p.2 = x₀ * y₀).card =
        ((A ×ˢ B).filter fun p ↦ p.1 * p.2 = a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀).card := by
      refine card_bij (fun p _ ↦ (a₀ * (p.1 : G), (p.2 : G) * b₀)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        rw [mem_filter, mem_product] at hp ⊢
        refine ⟨⟨(mem_filter.mp (mem_preimage.mp hp.1.1)).1,
          (mem_filter.mp (mem_preimage.mp hp.1.2)).1⟩, ?_⟩
        have hval : (x : G) * (y : G) = ((x₀ * y₀ : φ.ker) : G) :=
          congrArg Subtype.val hp.2
        calc
          a₀ * (x : G) * ((y : G) * b₀) = a₀ * ((x : G) * (y : G)) * b₀ := by group
          _ = a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀ := by rw [hval]
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        rw [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext (mul_left_cancel h.1)) (Subtype.ext (mul_right_cancel h.2))
      · rintro ⟨a, b⟩ hp
        rw [mem_filter, mem_product] at hp
        have hφab : φ a * φ b = qA * qB := by
          calc
            φ a * φ b = φ (a * b) := (map_mul φ a b).symm
            _ = φ (a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀) := by rw [hp.2]
            _ = φ a₀ * φ ((x₀ * y₀ : φ.ker) : G) * φ b₀ := by rw [map_mul, map_mul]
            _ = qA * 1 * qB := by rw [hφa₀, hφb₀, (x₀ * y₀).2]
            _ = qA * qB := by rw [mul_one]
        obtain ⟨hφa, hφb⟩ := huniq (mem_image_of_mem φ hp.1.1) (mem_image_of_mem φ hp.1.2) hφab
        let x : φ.ker := ⟨a₀⁻¹ * a, by simp [MonoidHom.mem_ker, hφa₀, hφa]⟩
        let y : φ.ker := ⟨b * b₀⁻¹, by simp [MonoidHom.mem_ker, hφb₀, hφb]⟩
        have haA₁ : a ∈ A₁ := mem_filter.mpr ⟨hp.1.1, hφa⟩
        have hbB₁ : b ∈ B₁ := mem_filter.mpr ⟨hp.1.2, hφb⟩
        refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact mem_preimage.mpr (by simpa [x, mul_assoc] using haA₁)
        · exact mem_preimage.mpr (by simpa [y, mul_assoc] using hbB₁)
        · apply Subtype.ext
          change a₀⁻¹ * a * (b * b₀⁻¹) = ((x₀ * y₀ : φ.ker) : G)
          calc
            a₀⁻¹ * a * (b * b₀⁻¹) = a₀⁻¹ * (a * b) * b₀⁻¹ := by group
            _ = a₀⁻¹ * (a₀ * ((x₀ * y₀ : φ.ker) : G) * b₀) * b₀⁻¹ := by rw [hp.2]
            _ = ((x₀ * y₀ : φ.ker) : G) := by group
        · simp [x, y]
    exact heq.ge
  have hle : m2 φ.ker k ≤ ((A₀.card + B₀.card : ℕ) : ℕ∞) := m2_le_of_hasMinMult hmin
  refine hle.trans ?_
  exact_mod_cast Nat.add_le_add hA₀card hB₀card

/-- **UP-quotient invariance for `collisionCapacity`**: any homomorphism `φ : G →* Q` into a
`UniqueProds` group satisfies `collisionCapacity G = collisionCapacity φ.ker`. -/
theorem collisionCapacity_eq_ker_of_uniqueProds {G Q : Type*} [Group G] [Group Q] [UniqueProds Q]
    (φ : G →* Q) : collisionCapacity G = collisionCapacity φ.ker := by
  simp only [collisionCapacity, m2_eq_ker_of_uniqueProds φ]

/-! ### Diffuse-subgroup extension ceilings -/

/-- **Diffuse-subgroup extension ceiling**: if `φ : G →* Q` is a group homomorphism and
`D ≤ φ.ker` is a finite-index diffuse subgroup of the kernel, then
`collisionCapacity G ≤ D.index * collisionCapacity Q`. -/
theorem collisionCapacity_le_index_mul_quotient {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (D : Subgroup φ.ker) [D.FiniteIndex] [Diffuse D] :
    collisionCapacity G ≤ (D.index : ℕ∞) * collisionCapacity Q := by
  classical
  by_cases hQtop : collisionCapacity Q = ⊤
  · have hpos : (D.index : ℕ∞) ≠ 0 := by
      exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := D)
    rw [hQtop, ENat.mul_top hpos]
    exact le_top
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hQtop
    rw [← hc]
    refine sSup_le ?_
    rintro _ ⟨m, rfl, hm⟩
    obtain ⟨A, B, hA, hB, hmult⟩ := m2_ne_top_iff.mp hm
    -- Choose a low-multiplicity product `q₀ ∈ φ(A) * φ(B)`.
    let AQ : Finset Q := A.image φ
    let BQ : Finset Q := B.image φ
    obtain ⟨q₀, hq₀_mem, hq₀_le⟩ :=
      exists_repCount_le_of_collisionCapacity_le hc.ge (hA.image φ) (hB.image φ)
    obtain ⟨qA, hqA, qB, hqB, hqAB⟩ := mem_mul.mp hq₀_mem
    obtain ⟨a₀, ha₀, hφa₀⟩ := mem_image.mp hqA
    obtain ⟨b₀, hb₀, hφb₀⟩ := mem_image.mp hqB
    let r : G := a₀ * b₀
    have hr_mem : r ∈ A * B := mul_mem_mul ha₀ hb₀
    have hφr : φ r = q₀ := by
      calc
        φ r = φ a₀ * φ b₀ := map_mul φ a₀ b₀
        _ = qA * qB := by rw [hφa₀, hφb₀]
        _ = q₀ := hqAB
    -- Pull back the `D`-slice `(A * B) ∩ (D * r)` and pick an extremal point `hstar ∈ D`.
    let W : Finset D :=
      (A * B).preimage (fun d : D ↦ ((d : φ.ker) : G) * r)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (mul_right_cancel h)))
    have hW_mem (d : D) : d ∈ W ↔ ((d : φ.ker) : G) * r ∈ A * B := mem_preimage
    have hWne : W.Nonempty := ⟨1, (hW_mem 1).mpr (by simpa using hr_mem)⟩
    obtain ⟨hstar, hstar_ext⟩ := Diffuse.exists_isExtremal hWne
    let g₀ : G := ((hstar : φ.ker) : G) * r
    have hg₀_mem : g₀ ∈ A * B := (hW_mem hstar).mp hstar_ext.1
    have hφg₀ : φ g₀ = q₀ := by
      calc
        φ g₀ = φ ((hstar : φ.ker) : G) * φ r := map_mul φ _ _
        _ = 1 * q₀ := by rw [(hstar : φ.ker).2, hφr]
        _ = q₀ := one_mul q₀
    -- Map representations of `g₀` injectively into `(Q-fiber of q₀) × (φ.ker ⧸ D)`.
    let FQ : Finset (Q × Q) := (AQ ×ˢ BQ).filter fun p ↦ p.1 * p.2 = q₀
    let S : Finset (G × G) := (A ×ˢ B).filter fun p ↦ p.1 * p.2 = g₀
    have hbase : ∀ q : FQ, ∃ a ∈ A, φ a = q.1.1 := fun q ↦
      mem_image.mp (mem_product.mp (mem_filter.mp q.2).1).1
    let aBase : FQ → G := fun q ↦ (hbase q).choose
    have haBase_φ (q : FQ) : φ (aBase q) = q.1.1 := (hbase q).choose_spec.2
    let toFQ : S → FQ := fun p ↦
      ⟨(φ p.1.1, φ p.1.2), by
        have hp := mem_filter.mp p.2
        have hp1 := mem_product.mp hp.1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem φ hp1.1,
          mem_image_of_mem φ hp1.2⟩, ?_⟩
        rw [← map_mul, hp.2, hφg₀]⟩
    let toKer : S → φ.ker := fun p ↦
      ⟨p.1.1 * (aBase (toFQ p))⁻¹, by
        change φ (p.1.1 * (aBase (toFQ p))⁻¹) = 1
        rw [map_mul, map_inv, haBase_φ (toFQ p)]
        exact mul_inv_cancel (φ p.1.1)⟩
    let ψ : S → FQ × (φ.ker ⧸ D) := fun p ↦ (toFQ p, (((toKer p)⁻¹ : φ.ker) : φ.ker ⧸ D))
    have hψ : Function.Injective ψ := by
      rintro ⟨⟨a₁, b₁⟩, hp₁⟩ ⟨⟨a₂, b₂⟩, hp₂⟩ heq
      have hfq : toFQ ⟨(a₁, b₁), hp₁⟩ = toFQ ⟨(a₂, b₂), hp₂⟩ := congrArg Prod.fst heq
      have hq : (((toKer ⟨(a₁, b₁), hp₁⟩)⁻¹ : φ.ker) : φ.ker ⧸ D) =
          (((toKer ⟨(a₂, b₂), hp₂⟩)⁻¹ : φ.ker) : φ.ker ⧸ D) := congrArg Prod.snd heq
      have hp₁' := mem_filter.mp hp₁
      have hp₂' := mem_filter.mp hp₂
      have ha₁ : a₁ ∈ A := (mem_product.mp hp₁'.1).1
      have hb₁ : b₁ ∈ B := (mem_product.mp hp₁'.1).2
      have ha₂ : a₂ ∈ A := (mem_product.mp hp₂'.1).1
      have hb₂ : b₂ ∈ B := (mem_product.mp hp₂'.1).2
      have hm₁ : a₁ * b₁ = g₀ := hp₁'.2
      have hm₂ : a₂ * b₂ = g₀ := hp₂'.2
      have hmemD : toKer ⟨(a₁, b₁), hp₁⟩ * (toKer ⟨(a₂, b₂), hp₂⟩)⁻¹ ∈ D := by
        simpa [inv_inv] using QuotientGroup.eq.mp hq
      let u : D := ⟨toKer ⟨(a₁, b₁), hp₁⟩ * (toKer ⟨(a₂, b₂), hp₂⟩)⁻¹, hmemD⟩
      have hu_val : ((u : φ.ker) : G) = a₁ * a₂⁻¹ := by
        change (a₁ * (aBase (toFQ ⟨(a₁, b₁), hp₁⟩))⁻¹) *
            (a₂ * (aBase (toFQ ⟨(a₂, b₂), hp₂⟩))⁻¹)⁻¹ = a₁ * a₂⁻¹
        rw [hfq]
        group
      have hu₁ : u * hstar ∈ W := by
        rw [hW_mem]
        have heq1 : (((u * hstar : D) : φ.ker) : G) * r = a₁ * b₂ := by
          change ((u : φ.ker) : G) * ((hstar : φ.ker) : G) * r = a₁ * b₂
          rw [hu_val, mul_assoc]
          change (a₁ * a₂⁻¹) * g₀ = a₁ * b₂
          rw [← hm₂]
          group
        rw [heq1]
        exact mul_mem_mul ha₁ hb₂
      have hu₂ : u⁻¹ * hstar ∈ W := by
        rw [hW_mem]
        have heq2 : (((u⁻¹ * hstar : D) : φ.ker) : G) * r = a₂ * b₁ := by
          change ((u : φ.ker) : G)⁻¹ * ((hstar : φ.ker) : G) * r = a₂ * b₁
          rw [hu_val, mul_assoc]
          change (a₁ * a₂⁻¹)⁻¹ * g₀ = a₂ * b₁
          rw [← hm₁]
          group
        rw [heq2]
        exact mul_mem_mul ha₂ hb₁
      have hu1 : u = 1 := hstar_ext.eq_one_of_mul_mem hu₁ hu₂
      have ha_eq : a₁ = a₂ := by
        have h1 : ((u : φ.ker) : G) = 1 := congrArg (fun d : D ↦ ((d : φ.ker) : G)) hu1
        rw [hu_val] at h1
        exact mul_inv_eq_one.mp h1
      subst ha_eq
      exact Subtype.ext (Prod.ext rfl (mul_left_cancel (hm₁.trans hm₂.symm)))
    have : Finite (φ.ker ⧸ D) := Subgroup.finite_quotient_of_finiteIndex
    have hcard : Nat.card S ≤ Nat.card (FQ × (φ.ker ⧸ D)) :=
      Nat.card_le_card_of_injective ψ hψ
    have hS : Nat.card S = repCount A B g₀ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, repCount_eq_card_filter]
    have hRHS : Nat.card (FQ × (φ.ker ⧸ D)) = FQ.card * D.index := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe]
      rfl
    have hFQ : FQ.card ≤ c := by
      simpa [FQ, repCount_eq_card_filter] using hq₀_le
    have hm_le : m ≤ D.index * c := by
      have hm1 : m ≤ repCount A B g₀ := hmult g₀ hg₀_mem
      rw [hS, hRHS] at hcard
      calc
        m ≤ repCount A B g₀ := hm1
        _ ≤ FQ.card * D.index := hcard
        _ ≤ c * D.index := Nat.mul_le_mul_right D.index hFQ
        _ = D.index * c := Nat.mul_comm c D.index
    exact_mod_cast hm_le

/-- **Diffuse-kernel ceiling**: if `φ : G →* Q` has diffuse kernel, then
`collisionCapacity G ≤ collisionCapacity Q`, generalizing the diffuse coset ceiling to arbitrary
(possibly infinite) quotients. -/
theorem collisionCapacity_le_of_diffuse_ker {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) [Diffuse φ.ker] : collisionCapacity G ≤ collisionCapacity Q := by
  have hle := collisionCapacity_le_index_mul_quotient φ (⊤ : Subgroup φ.ker)
  simpa [Subgroup.index_top] using hle

/-! ### Direct-product laws -/

/-- Representation counts factor multiplicatively across direct products. -/
lemma repCount_product {G H : Type*} [Mul G] [Mul H] (A₁ B₁ : Finset G) (A₂ B₂ : Finset H)
    (g : G) (h : H) :
    repCount (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (g, h) = repCount A₁ B₁ g * repCount A₂ B₂ h := by
  classical
  rw [repCount_eq_card_filter, repCount_eq_card_filter, repCount_eq_card_filter, ← card_product]
  refine card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    rw [mem_filter, mem_product, mem_product, mem_product, Prod.mk_mul_mk, Prod.mk.injEq] at hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
    rfl
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
    rw [mem_product, mem_filter, mem_filter, mem_product, mem_product] at hp
    refine ⟨((a₁, a₂), (b₁, b₂)), ?_, rfl⟩
    rw [mem_filter, mem_product, mem_product, mem_product, Prod.mk_mul_mk, Prod.mk.injEq]
    exact ⟨⟨⟨hp.1.1.1, hp.2.1.1⟩, ⟨hp.1.1.2, hp.2.1.2⟩⟩, ⟨hp.1.2, hp.2.2⟩⟩

open scoped Classical in
/-- Product sets of witnesses multiply minimum multiplicity thresholds. -/
lemma hasMinMult_product {G H : Type*} [Mul G] [Mul H] {A₁ B₁ : Finset G} {A₂ B₂ : Finset H}
    {k₁ k₂ : ℕ} (h₁ : HasMinMult A₁ B₁ k₁) (h₂ : HasMinMult A₂ B₂ k₂) :
    HasMinMult (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (k₁ * k₂) := by
  refine ⟨h₁.1.product h₂.1, h₁.2.1.product h₂.2.1, fun x hx ↦ ?_⟩
  obtain ⟨⟨a₁, a₂⟩, ha, ⟨b₁, b₂⟩, hb, rfl⟩ :=
    (@mem_mul (G × H) (fun a b ↦ Classical.propDecidable (a = b)) _ _ _ _).mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
  change k₁ * k₂ ≤ repCount (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (a₁ * b₁, a₂ * b₂)
  rw [repCount_product]
  exact Nat.mul_le_mul (h₁.2.2 (a₁ * b₁) (mul_mem_mul ha₁ hb₁))
    (h₂.2.2 (a₂ * b₂) (mul_mem_mul ha₂ hb₂))

/-- If every natural number is at most `x : ℕ∞`, then `x = ⊤`. -/
private lemma enat_eq_top_of_forall_natCast_le {x : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ x) :
    x = ⊤ := by
  by_contra hne
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hne
  have hle := h (c + 1)
  rw [← hc] at hle
  have : c + 1 ≤ c := by exact_mod_cast hle
  omega

/-- **Direct-product supermultiplicativity**: for all groups `G` and `H`,
`collisionCapacity G * collisionCapacity H ≤ collisionCapacity (G × H)`. -/
theorem collisionCapacity_mul_le_prod (G H : Type*) [Group G] [Group H] :
    collisionCapacity G * collisionCapacity H ≤ collisionCapacity (G × H) := by
  have hpair : ∀ k₁ k₂ : ℕ, (k₁ : ℕ∞) ≤ collisionCapacity G → (k₂ : ℕ∞) ≤ collisionCapacity H →
      ((k₁ * k₂ : ℕ) : ℕ∞) ≤ collisionCapacity (G × H) := by
    intro k₁ k₂ hk₁ hk₂
    obtain ⟨A₁, B₁, h₁⟩ := m2_ne_top_iff.mp (m2_ne_top_of_le_collisionCapacity hk₁)
    obtain ⟨A₂, B₂, h₂⟩ := m2_ne_top_iff.mp (m2_ne_top_of_le_collisionCapacity hk₂)
    exact le_sSup ⟨k₁ * k₂, rfl, m2_ne_top_iff.mpr ⟨_, _, hasMinMult_product h₁ h₂⟩⟩
  cases hG : collisionCapacity G with
  | top =>
    have hHne : collisionCapacity H ≠ 0 := by
      have h1 := one_le_collisionCapacity H
      intro h0
      rw [h0] at h1
      exact absurd h1 (by decide)
    rw [ENat.top_mul hHne]
    have htop : collisionCapacity (G × H) = ⊤ :=
      enat_eq_top_of_forall_natCast_le fun n ↦ by
        have := hpair n 1 (by rw [hG]; exact le_top) (one_le_collisionCapacity H)
        simpa using this
    rw [htop]
  | coe a =>
    cases hH : collisionCapacity H with
    | top =>
      have hGne : (a : ℕ∞) ≠ 0 := by
        have h1 := one_le_collisionCapacity G
        rw [hG] at h1
        intro h0
        rw [h0] at h1
        exact absurd h1 (by decide)
      rw [ENat.mul_top hGne]
      have htop : collisionCapacity (G × H) = ⊤ :=
        enat_eq_top_of_forall_natCast_le fun n ↦ by
          have := hpair 1 n (one_le_collisionCapacity G) (by rw [hH]; exact le_top)
          simpa using this
      rw [htop]
    | coe b =>
      have := hpair a b hG.ge hH.ge
      simpa using this

/-- **Exact direct-product formula**: if `G` contains a finite-index diffuse subgroup `D` whose
index equals `collisionCapacity G`, then
`collisionCapacity (G × H) = collisionCapacity G * collisionCapacity H` for every group `H`. -/
theorem collisionCapacity_prod_eq_of_diffuse_index (G H : Type*) [Group G] [Group H]
    (D : Subgroup G) [D.FiniteIndex] [Diffuse D]
    (hD : collisionCapacity G = (D.index : ℕ∞)) :
    collisionCapacity (G × H) = collisionCapacity G * collisionCapacity H := by
  refine le_antisymm ?_ (collisionCapacity_mul_le_prod G H)
  -- Identify `G` with the kernel of `MonoidHom.snd G H`.
  let φ : G × H →* H := MonoidHom.snd G H
  let e : G ≃* φ.ker :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨g, h⟩, hh⟩ ↦ by
        have hh' : h = 1 := hh
        subst hh'
        rfl
      map_mul' := fun g₁ g₂ ↦ by ext <;> simp }
  let D' : Subgroup φ.ker := D.map e.toMonoidHom
  have hDe : D ≃* D' := e.subgroupMap D
  have : Diffuse D' := hDe.diffuse_iff.mp inferInstance
  have hindex : D'.index = D.index := Subgroup.index_map_equiv (e := e) D
  have : D'.FiniteIndex := ⟨by rw [hindex]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hle := collisionCapacity_le_index_mul_quotient φ D'
  rw [hindex, ← hD] at hle
  exact hle

end Kappa
