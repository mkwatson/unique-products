module

public import Collision
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group

/-!
# Index-2 left-orderable rotation subgroup and capacity ceiling

This file proves that left-orderability (`Collision.IsLeftOrderable`) is closed under arbitrary
group extensions and applies this to the index-2 rotation subgroup `H = π⁻¹(⟨r 1⟩)` of any
extension `1 → ℤ² → G → D_∞ → 1`, yielding `Collision.collisionCapacity G ≤ 2` via the
`Collision` coset ceiling.

## Main results

* `Flagship2.isLeftOrderable_of_hom`: if `q : H →* Q` has left-orderable kernel and codomain,
  then `H` is left-orderable.
* `Flagship2.rotSubgroup_index`: the rotation preimage `rotSubgroup π` has index `2` in `G`.
* `Flagship2.rotSubgroup_isLeftOrderable`: `rotSubgroup π` is left-orderable whenever
  `π.ker ≃* Multiplicative (Fin 2 → ℤ)`.
* `Flagship2.collisionCapacity_le_two_of_dihedral`: `Collision.collisionCapacity G ≤ 2`.
-/

@[expose] public section

namespace Flagship2

universe u

/-! ### Closure of `Collision.IsLeftOrderable` under group extensions -/

/-- `Multiplicative ℤ` is left-orderable under the usual order on `ℤ`. -/
theorem isLeftOrderable_multiplicative_int : Collision.IsLeftOrderable (Multiplicative ℤ) := by
  let _ : LinearOrder (Multiplicative ℤ) :=
    LinearOrder.lift' Multiplicative.toAdd Multiplicative.toAdd.injective
  refine ⟨inferInstance, ⟨fun a b c hbc ↦ ?_⟩⟩
  change Multiplicative.toAdd (a * b) < Multiplicative.toAdd (a * c)
  rw [toAdd_mul, toAdd_mul]
  have hbc' : Multiplicative.toAdd b < Multiplicative.toAdd c := hbc
  omega

/-- Left-orderability is closed under group extensions: if `q : H →* Q` has left-orderable
kernel `q.ker` and left-orderable codomain `Q`, then `H` is left-orderable. -/
theorem isLeftOrderable_of_hom {H Q : Type*} [Group H] [Group Q]
    (q : H →* Q) (hK : Collision.IsLeftOrderable q.ker) (hQ : Collision.IsLeftOrderable Q) :
    Collision.IsLeftOrderable H := by
  classical
  obtain ⟨instK, instMonoK⟩ := hK
  obtain ⟨instQ, instMonoQ⟩ := hQ
  have hmulK_le : ∀ a b c : q.ker, b ≤ c → a * b ≤ a * c := fun a b c hbc ↦ by
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · exact le_rfl
    · exact (mul_lt_mul_right hlt a).le
  let kerRel (x y : H) (h : q x = q y) : q.ker :=
    ⟨x⁻¹ * y, by change q (x⁻¹ * y) = 1; rw [map_mul, map_inv, h, inv_mul_cancel]⟩
  let ltH (x y : H) : Prop :=
    q x < q y ∨ ∃ h : q x = q y, (1 : q.ker) < kerRel x y h
  let leH (x y : H) : Prop :=
    q x < q y ∨ ∃ h : q x = q y, (1 : q.ker) ≤ kerRel x y h
  have hkerRel_mul : ∀ (x y z : H) (hxy : q x = q y) (hyz : q y = q z),
      kerRel x z (hxy.trans hyz) = kerRel x y hxy * kerRel y z hyz := by
    intro x y z hxy hyz
    apply Subtype.ext
    change x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z)
    group
  have hkerRel_self : ∀ x : H, kerRel x x rfl = 1 := fun x ↦
    Subtype.ext (inv_mul_cancel x)
  have hkerRel_inv : ∀ (x y : H) (h : q x = q y),
      kerRel y x h.symm = (kerRel x y h)⁻¹ := by
    intro x y h
    apply Subtype.ext
    change y⁻¹ * x = (x⁻¹ * y)⁻¹
    group
  have hle_refl : ∀ x : H, leH x x := fun x ↦ .inr ⟨rfl, by rw [hkerRel_self]⟩
  have hle_trans : ∀ x y z : H, leH x y → leH y z → leH x z := by
    intro x y z hxy hyz
    rcases hxy with h1 | ⟨e1, k1⟩ <;> rcases hyz with h2 | ⟨e2, k2⟩
    · exact .inl (h1.trans h2)
    · exact .inl (e2 ▸ h1)
    · exact .inl (e1.symm ▸ h2)
    · refine .inr ⟨e1.trans e2, ?_⟩
      rw [hkerRel_mul x y z e1 e2]
      have h1' := hmulK_le (kerRel x y e1) 1 (kerRel y z e2) k2
      rw [mul_one] at h1'
      exact k1.trans h1'
  have hle_antisymm : ∀ x y : H, leH x y → leH y x → x = y := by
    intro x y hxy hyx
    rcases hxy with h1 | ⟨e1, k1⟩ <;> rcases hyx with h2 | ⟨e2, k2⟩
    · exact (lt_asymm h1 h2).elim
    · exact (ne_of_lt h1 e2.symm).elim
    · exact (ne_of_lt h2 e1.symm).elim
    · rw [hkerRel_inv x y e1] at k2
      have h1' : kerRel x y e1 ≤ 1 := by
        simpa using hmulK_le (kerRel x y e1) 1 (kerRel x y e1)⁻¹ k2
      exact inv_mul_eq_one.mp (congrArg Subtype.val (le_antisymm h1' k1))
  have hle_total : ∀ x y : H, leH x y ∨ leH y x := by
    intro x y
    rcases lt_trichotomy (q x) (q y) with h | h | h
    · exact .inl (.inl h)
    · rcases le_total (1 : q.ker) (kerRel x y h) with hk | hk
      · exact .inl (.inr ⟨h, hk⟩)
      · refine .inr (.inr ⟨h.symm, ?_⟩)
        rw [hkerRel_inv x y h]
        simpa using hmulK_le (kerRel x y h)⁻¹ (kerRel x y h) 1 hk
    · exact .inr (.inl h)
  have hlt_iff : ∀ x y : H, ltH x y ↔ leH x y ∧ ¬ leH y x := by
    intro x y
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h with h1 | ⟨e, k⟩
        · exact .inl h1
        · exact .inr ⟨e, k.le⟩
      · intro hyx
        rcases h with h1 | ⟨e, k⟩ <;> rcases hyx with h2 | ⟨e2, k2⟩
        · exact lt_asymm h1 h2
        · exact ne_of_lt h1 e2.symm
        · exact ne_of_lt h2 e.symm
        · rw [hkerRel_inv x y e] at k2
          have h1' : kerRel x y e ≤ 1 := by
            simpa using hmulK_le (kerRel x y e) 1 (kerRel x y e)⁻¹ k2
          exact not_lt_of_ge h1' k
    · rintro ⟨hxy, hnyx⟩
      rcases hxy with h1 | ⟨e, k⟩
      · exact .inl h1
      · refine .inr ⟨e, lt_of_le_of_ne k fun heq ↦ hnyx (.inr ⟨e.symm, ?_⟩)⟩
        rw [hkerRel_inv x y e, ← heq, inv_one]
  let instH : LinearOrder H :=
    { le := leH
      lt := ltH
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      lt_iff_le_not_ge := hlt_iff
      toDecidableLE := Classical.decRel leH }
  refine ⟨instH, ⟨fun a b c hbc ↦ ?_⟩⟩
  rcases hbc with hq | ⟨eq, hk⟩
  · left
    rw [map_mul, map_mul]
    exact mul_lt_mul_right (α := Q) hq (q a)
  · right
    have eq' : q (a * b) = q (a * c) := by rw [map_mul, map_mul, eq]
    refine ⟨eq', ?_⟩
    have hsame : kerRel (a * b) (a * c) eq' = kerRel b c eq := by
      apply Subtype.ext
      change (a * b)⁻¹ * (a * c) = b⁻¹ * c
      group
    rw [hsame]
    exact hk

/-- `Multiplicative (Fin 2 → ℤ)` is left-orderable. -/
theorem isLeftOrderable_multiplicative_fin2_int :
    Collision.IsLeftOrderable (Multiplicative (Fin 2 → ℤ)) := by
  let proj0 : Multiplicative (Fin 2 → ℤ) →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x 0)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp [toAdd_mul, ofAdd_add] }
  let kerEmbed : proj0.ker →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x.1 1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp [toAdd_mul, ofAdd_add] }
  have hkerInj : Function.Injective kerEmbed := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i
    · have hx0 : Multiplicative.toAdd x 0 = 0 := Multiplicative.ofAdd.injective hx
      have hy0 : Multiplicative.toAdd y 0 = 0 := Multiplicative.ofAdd.injective hy
      exact hx0.trans hy0.symm
    · exact Multiplicative.ofAdd.injective hxy
  exact isLeftOrderable_of_hom proj0
    (Collision.IsLeftOrderable.of_injective kerEmbed hkerInj isLeftOrderable_multiplicative_int)
    isLeftOrderable_multiplicative_int

/-! ### Index-2 rotation subgroup of a `D_∞`-extension -/

/-- The rotation subgroup `π⁻¹({r k | k ∈ ℤ})` of a group mapped into `DihedralGroup 0`. -/
def rotSubgroup {G : Type u} [Group G] (π : G →* DihedralGroup 0) : Subgroup G where
  carrier := { g : G | ∃ k : ZMod 0, π g = DihedralGroup.r k }
  mul_mem' := by
    rintro a b ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    exact ⟨k₁ + k₂, by rw [map_mul, h₁, h₂]; rfl⟩
  one_mem' := ⟨0, map_one π⟩
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨-k, by rw [map_inv, hk]; rfl⟩

/-- Whenever `π` hits a reflection, the rotation subgroup has index `2`. -/
theorem rotSubgroup_index {G : Type u} [Group G] (π : G →* DihedralGroup 0)
    (a_s : G) (hs : π a_s = DihedralGroup.sr 0) :
    (rotSubgroup π).index = 2 := by
  let H := rotSubgroup π
  let side : G → Bool := fun g ↦
    match π g with
    | DihedralGroup.r _ => false
    | DihedralGroup.sr _ => true
  have hinv : ∀ g₁ g₂ : G, side g₁ = side g₂ ↔ g₁⁻¹ * g₂ ∈ H := by
    intro g₁ g₂
    change (match π g₁ with | DihedralGroup.r _ => false | DihedralGroup.sr _ => true) =
      (match π g₂ with | DihedralGroup.r _ => false | DihedralGroup.sr _ => true) ↔
      ∃ k : ZMod 0, π (g₁⁻¹ * g₂) = DihedralGroup.r k
    rw [map_mul, map_inv]
    cases h1 : π g₁ with
    | r a =>
      cases h2 : π g₂ with
      | r b =>
        simp only [true_iff]
        refine ⟨b - a, ?_⟩
        change DihedralGroup.r (-a + b) = DihedralGroup.r (b - a)
        congr 1
        ring
      | sr b =>
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro k hk
        change DihedralGroup.sr (b - -a) = DihedralGroup.r k at hk
        cases hk
    | sr a =>
      cases h2 : π g₂ with
      | r b =>
        simp only [Bool.true_eq_false, false_iff, not_exists]
        intro k hk
        change DihedralGroup.sr (a + b) = DihedralGroup.r k at hk
        cases hk
      | sr b =>
        simp only [true_iff]
        exact ⟨b - a, rfl⟩
  let qMap : G ⧸ H → Bool :=
    Quotient.lift side fun _ _ hrel ↦ (hinv _ _).mpr (QuotientGroup.leftRel_apply.mp hrel)
  have hbij : Function.Bijective qMap := by
    constructor
    · intro x y hxy
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep x
      obtain ⟨g₂, rfl⟩ := Quotient.exists_rep y
      exact QuotientGroup.eq.mpr ((hinv g₁ g₂).mp hxy)
    · intro b
      cases b
      · refine ⟨(1 : G), ?_⟩
        change side 1 = false
        simp only [side, map_one]
        rfl
      · refine ⟨(a_s : G), ?_⟩
        change side a_s = true
        simp [side, hs]
  have heq : Nat.card (G ⧸ H) = Nat.card Bool :=
    Nat.card_congr (Equiv.ofBijective qMap hbij)
  simpa [Subgroup.index] using heq

/-- The rotation subgroup of an extension `1 → ℤ² → G → D_∞ → 1` is left-orderable. -/
theorem rotSubgroup_isLeftOrderable {G : Type u} [Group G] (π : G →* DihedralGroup 0)
    (e : π.ker ≃* Multiplicative (Fin 2 → ℤ)) :
    Collision.IsLeftOrderable (rotSubgroup π) := by
  let toZ : ZMod 0 → ℤ := fun x ↦ x
  let rotVal : rotSubgroup π → ZMod 0 := fun h ↦ Classical.choose h.2
  have hrotVal : ∀ h : rotSubgroup π, π h.1 = DihedralGroup.r (rotVal h) :=
    fun h ↦ Classical.choose_spec h.2
  let q : rotSubgroup π →* Multiplicative ℤ :=
    { toFun := fun h ↦ Multiplicative.ofAdd (toZ (rotVal h))
      map_one' := by
        have h1 : (DihedralGroup.r (rotVal 1) : DihedralGroup 0) = DihedralGroup.r 0 :=
          (hrotVal 1).symm.trans (map_one π)
        rw [DihedralGroup.r.inj h1]
        rfl
      map_mul' := fun x y ↦ by
        have hm : (DihedralGroup.r (rotVal (x * y)) : DihedralGroup 0) =
            DihedralGroup.r (rotVal x + rotVal y) := by
          rw [← hrotVal (x * y), Subgroup.coe_mul, map_mul, hrotVal x, hrotVal y]
          rfl
        have hadd : rotVal (x * y) = rotVal x + rotVal y := DihedralGroup.r.inj hm
        change Multiplicative.ofAdd (toZ (rotVal (x * y))) =
          Multiplicative.ofAdd (toZ (rotVal x)) * Multiplicative.ofAdd (toZ (rotVal y))
        rw [hadd]
        exact ofAdd_add (toZ (rotVal x)) (toZ (rotVal y)) }
  let kerToL : q.ker →* Multiplicative (Fin 2 → ℤ) :=
    { toFun := fun x ↦ e ⟨x.1.1, by
        change π x.1.1 = 1
        have hx0 : rotVal x.1 = 0 := Multiplicative.ofAdd.injective x.2
        rw [hrotVal x.1, hx0]
        rfl⟩
      map_one' := by rw [← map_one e]; congr 1
      map_mul' := fun _ _ ↦ by rw [← map_mul e]; congr 1 }
  have hkerInj : Function.Injective kerToL := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : π.ker → G) (e.injective hxy)))
  exact isLeftOrderable_of_hom q
    (Collision.IsLeftOrderable.of_injective kerToL hkerInj
      isLeftOrderable_multiplicative_fin2_int)
    isLeftOrderable_multiplicative_int

/-- **Capacity ceiling for `D_∞`-affine groups**: `Collision.collisionCapacity G ≤ 2`. -/
theorem collisionCapacity_le_two_of_dihedral {G : Type u} [Group G]
    (π : G →* DihedralGroup 0) (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
    (a_s : G) (hs : π a_s = DihedralGroup.sr 0) :
    Collision.collisionCapacity G ≤ 2 := by
  have hidx : (rotSubgroup π).index = 2 := rotSubgroup_index π a_s hs
  have : (rotSubgroup π).FiniteIndex := ⟨by omega⟩
  have hle := Collision.collisionCapacity_le_index_of_isLeftOrderable (rotSubgroup π)
    (rotSubgroup_isLeftOrderable π e)
  rwa [hidx] at hle

end Flagship2
