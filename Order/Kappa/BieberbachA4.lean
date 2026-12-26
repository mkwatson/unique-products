module

public import Order.Kappa.HantzscheWendt
public import Order.Kappa.PromislowData
public import Order.Kappa.Statement
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The 4-dimensional `A₄` Bieberbach group `G_{A₄} = P ⋊_{C₃} ℤ`

This file proves all three headline theorems for `BieberbachA4`:

* `Kappa.bieberbachA4_torsionFree`: `BieberbachA4` is torsion-free.
* `Kappa.collisionCapacity_bieberbachA4`: `collisionCapacity BieberbachA4 = 2` (by UP-quotient
  invariance along the coordinate-3 projection `BieberbachA4 →* Multiplicative ℤ` whose kernel is
  isomorphic to `PromislowGroup`).
* `Kappa.four_le_index_of_diffuse_bieberbachA4`: every finite-index diffuse subgroup of
  `BieberbachA4` has index at least `4`, giving a torsion-free Bieberbach separation
  `κ(G_{A₄}) = 2 < 4 ≤ δ(G_{A₄})`.

The index-3 exclusion is proved conceptually by showing that every index-3 subgroup of
`PromislowGroup` contains an isomorphic copy of `PromislowGroup` (via one of the three odd-power
embeddings `(a, b³)`, `(a³, b)`, `(a, (ab)³)` up to conjugation).
-/

@[expose] public section

namespace Kappa

open Collision KappaLaws
open scoped Pointwise

namespace A4

/-- The generators `a, b, c` as elements of `BieberbachA4`. -/
def gA : BieberbachA4 := ⟨a4GenA, Subgroup.subset_closure (by simp)⟩

/-- Second generator `b` in `BieberbachA4`. -/
def gB : BieberbachA4 := ⟨a4GenB, Subgroup.subset_closure (by simp)⟩

/-- Third generator `c` in `BieberbachA4`. -/
def gC : BieberbachA4 := ⟨a4GenC, Subgroup.subset_closure (by simp)⟩

lemma c_conj_b : gC * gB * gC⁻¹ = gA := by
  apply Subtype.ext; apply Equiv.ext; intro v; funext i
  change a4GenC (a4GenB (a4GenC⁻¹ v)) i = a4GenA v i
  fin_cases i <;> simp [a4GenA, a4GenB, a4GenC]

lemma c_conj_a : gC * gA * gC⁻¹ = (gA * gB)⁻¹ := by
  apply Subtype.ext; apply Equiv.ext; intro v; funext i
  change a4GenC (a4GenA (a4GenC⁻¹ v)) i = (a4GenB⁻¹ (a4GenA⁻¹ v)) i
  fin_cases i <;> simp [a4GenA, a4GenB, a4GenC] <;> ring

lemma c_inv_conj_a : gC⁻¹ * gA * gC = gB := by
  calc
    gC⁻¹ * gA * gC = gC⁻¹ * (gC * gB * gC⁻¹) * gC := by rw [c_conj_b]
    _ = gB := by group

lemma c_inv_conj_b : gC⁻¹ * gB * gC = (gA * gB)⁻¹ := by
  have h1 : gC * (gA * gB) * gC⁻¹ = gB⁻¹ := by
    calc
      gC * (gA * gB) * gC⁻¹ = (gC * gA * gC⁻¹) * (gC * gB * gC⁻¹) := by group
      _ = (gA * gB)⁻¹ * gA := by rw [c_conj_a, c_conj_b]
      _ = gB⁻¹ := by group
  have h2 : gC * (gA * gB)⁻¹ * gC⁻¹ = gB := by
    have := congrArg Inv.inv h1
    simpa [mul_assoc] using this
  calc
    gC⁻¹ * gB * gC = gC⁻¹ * (gC * (gA * gB)⁻¹ * gC⁻¹) * gC := by rw [h2]
    _ = (gA * gB)⁻¹ := by group

lemma rel1 : gA * gB ^ 2 * gA⁻¹ * gB ^ 2 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro v; funext i
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, sq,
    Equiv.Perm.mul_apply, Equiv.Perm.one_apply, gA, gB]
  change a4GenA (a4GenB (a4GenB (a4GenA⁻¹ (a4GenB (a4GenB v))))) i = v i
  fin_cases i <;> simp [a4GenA, a4GenB]

lemma rel2 : gB * gA ^ 2 * gB⁻¹ * gA ^ 2 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro v; funext i
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, sq,
    Equiv.Perm.mul_apply, Equiv.Perm.one_apply, gA, gB]
  change a4GenB (a4GenA (a4GenA (a4GenB⁻¹ (a4GenA (a4GenA v))))) i = v i
  fin_cases i <;> simp [a4GenA, a4GenB]

/-- Every element of `BieberbachA4` acts on coordinate `3` as pure translation
`v 3 ↦ v 3 + g 0 3`. -/
lemma coord3_shift {g : Equiv.Perm (Fin 4 → ℤ)} (hg : g ∈ BieberbachA4) :
    ∀ v : Fin 4 → ℤ, g v 3 = v 3 + g 0 3 := by
  refine Subgroup.closure_induction ?_ (fun v ↦ by simp) ?_ ?_ hg
  · rintro x (rfl | rfl | rfl) v
    · simp [a4GenA]
    · simp [a4GenB]
    · simp [a4GenC]
  · intro x y _ _ hx hy v
    change x (y v) 3 = v 3 + x (y 0) 3
    rw [hx (y v), hx (y 0), hy v, hy 0]
    simp only [Pi.zero_apply, zero_add]
    ring
  · intro x _ hx v
    have h1 := hx (x⁻¹ v)
    have h2 := hx (x⁻¹ 0)
    have hv : x (x⁻¹ v) 3 = v 3 := congrFun (x.apply_symm_apply v) 3
    have h0 : x (x⁻¹ 0) 3 = 0 := congrFun (x.apply_symm_apply 0) 3
    rw [hv] at h1
    rw [h0] at h2
    omega

/-- Coordinate-3 projection `π₃ : BieberbachA4 →* Multiplicative ℤ`. -/
def pi3 : BieberbachA4 →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (g.1 0 3)
  map_one' := rfl
  map_mul' g₁ g₂ := by
    change Multiplicative.ofAdd (g₁.1 (g₂.1 0) 3) =
      Multiplicative.ofAdd (g₁.1 0 3 + g₂.1 0 3)
    rw [coord3_shift g₁.2 (g₂.1 0), add_comm]

lemma pi3_gA : pi3 gA = 1 := rfl
lemma pi3_gB : pi3 gB = 1 := rfl
lemma pi3_gC : pi3 gC = Multiplicative.ofAdd 1 := rfl

/-- The subgroup `P = ⟨gA, gB⟩ ≤ BieberbachA4`. -/
def subP : Subgroup BieberbachA4 := Subgroup.closure {gA, gB}

lemma subP_normal : subP.Normal := by
  constructor
  intro p hp g
  -- Show conjugation by every generator and inverse preserves `subP`.
  have hconj : ∀ x : BieberbachA4,
      (∀ q ∈ subP, x * q * x⁻¹ ∈ subP) ∧ (∀ q ∈ subP, x⁻¹ * q * x ∈ subP) := by
    intro x
    have hmem : x.1 ∈ BieberbachA4 := x.2
    -- Induct on `x.1 ∈ Subgroup.closure {a4GenA, a4GenB, a4GenC}`.
    let S : Subgroup BieberbachA4 :=
      { carrier := { x | (∀ q ∈ subP, x * q * x⁻¹ ∈ subP) ∧ (∀ q ∈ subP, x⁻¹ * q * x ∈ subP) }
        one_mem' := ⟨fun q hq ↦ by simpa using hq, fun q hq ↦ by simpa using hq⟩
        mul_mem' := fun {x y} hx hy ↦
          ⟨fun q hq ↦ by
            have h1 := hx.1 (y * q * y⁻¹) (hy.1 q hq)
            simpa [mul_assoc] using h1,
           fun q hq ↦ by
            have h1 := hy.2 (x⁻¹ * q * x) (hx.2 q hq)
            simpa [mul_assoc] using h1⟩
        inv_mem' := fun {x} hx ↦ ⟨fun q hq ↦ by simpa using hx.2 q hq,
          fun q hq ↦ by simpa using hx.1 q hq⟩ }
    have hA_in : gA ∈ S := by
      have hgA : gA ∈ subP := Subgroup.subset_closure (by simp)
      exact ⟨fun q hq ↦ subP.mul_mem (subP.mul_mem hgA hq) (subP.inv_mem hgA),
        fun q hq ↦ subP.mul_mem (subP.mul_mem (subP.inv_mem hgA) hq) hgA⟩
    have hB_in : gB ∈ S := by
      have hgB : gB ∈ subP := Subgroup.subset_closure (by simp)
      exact ⟨fun q hq ↦ subP.mul_mem (subP.mul_mem hgB hq) (subP.inv_mem hgB),
        fun q hq ↦ subP.mul_mem (subP.mul_mem (subP.inv_mem hgB) hq) hgB⟩
    have hC_in : gC ∈ S := by
      have hgA : gA ∈ subP := Subgroup.subset_closure (by simp)
      have hgB : gB ∈ subP := Subgroup.subset_closure (by simp)
      have hABinv : (gA * gB)⁻¹ ∈ subP := subP.inv_mem (subP.mul_mem hgA hgB)
      constructor
      · intro q hq
        refine Subgroup.closure_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
          have : gC * (u * v) * gC⁻¹ = (gC * u * gC⁻¹) * (gC * v * gC⁻¹) := by group
          rw [this]; exact subP.mul_mem hu hv) (fun u _ hu ↦ by
          have : gC * u⁻¹ * gC⁻¹ = (gC * u * gC⁻¹)⁻¹ := by group
          rw [this]; exact subP.inv_mem hu) hq
        rintro y (rfl | rfl)
        · rw [c_conj_a]; exact hABinv
        · rw [c_conj_b]; exact hgA
      · intro q hq
        refine Subgroup.closure_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
          have : gC⁻¹ * (u * v) * gC = (gC⁻¹ * u * gC) * (gC⁻¹ * v * gC) := by group
          rw [this]; exact subP.mul_mem hu hv) (fun u _ hu ↦ by
          have : gC⁻¹ * u⁻¹ * gC = (gC⁻¹ * u * gC)⁻¹ := by group
          rw [this]; exact subP.inv_mem hu) hq
        rintro y (rfl | rfl)
        · rw [c_inv_conj_a]; exact hgB
        · rw [c_inv_conj_b]; exact hABinv
    have hS_top : S = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y.1 ∈ BieberbachA4 := y.2
      have hcl : ∀ z : Equiv.Perm (Fin 4 → ℤ), (hz : z ∈ BieberbachA4) →
          (⟨z, hz⟩ : BieberbachA4) ∈ S := by
        intro z hz
        refine Subgroup.closure_induction ?_ (S.one_mem) (fun u v hu hv ihu ihv ↦
          S.mul_mem ihu ihv) (fun u hu ihu ↦ S.inv_mem ihu) hz
        rintro w (rfl | rfl | rfl)
        · exact hA_in
        · exact hB_in
        · exact hC_in
      exact hcl y.1 hy
    have hxS : x ∈ S := hS_top.symm ▸ Subgroup.mem_top x
    exact hxS
  exact (hconj g).1 p hp

/-- Every element of `BieberbachA4` decomposes as `p * gC ^ n` with `p ∈ subP` and `n : ℤ`. -/
lemma exists_mul_gC_zpow (g : BieberbachA4) : ∃ p ∈ subP, ∃ n : ℤ, g = p * gC ^ n := by
  let T : Subgroup BieberbachA4 :=
    { carrier := { x | ∃ p ∈ subP, ∃ n : ℤ, x = p * gC ^ n }
      one_mem' := ⟨1, subP.one_mem, 0, by simp⟩
      mul_mem' := fun {x y} ⟨p₁, hp₁, n₁, hx⟩ ⟨p₂, hp₂, n₂, hy⟩ ↦ by
        refine ⟨p₁ * (gC ^ n₁ * p₂ * (gC ^ n₁)⁻¹),
          subP.mul_mem hp₁ (subP_normal.conj_mem p₂ hp₂ (gC ^ n₁)), n₁ + n₂, ?_⟩
        rw [hx, hy, zpow_add]
        group
      inv_mem' := fun {x} ⟨p, hp, n, hx⟩ ↦ by
        refine ⟨(gC ^ (-n)) * p⁻¹ * (gC ^ (-n))⁻¹,
          subP_normal.conj_mem p⁻¹ (subP.inv_mem hp) (gC ^ (-n)), -n, ?_⟩
        rw [hx, zpow_neg]
        group }
  have hT_top : ∀ z : Equiv.Perm (Fin 4 → ℤ), (hz : z ∈ BieberbachA4) →
      (⟨z, hz⟩ : BieberbachA4) ∈ T := by
    intro z hz
    refine Subgroup.closure_induction ?_ T.one_mem (fun u v _ _ ihu ihv ↦ T.mul_mem ihu ihv)
      (fun u _ ihu ↦ T.inv_mem ihu) hz
    rintro w (rfl | rfl | rfl)
    · exact ⟨gA, Subgroup.subset_closure (by simp), 0, by simp [gA]⟩
    · exact ⟨gB, Subgroup.subset_closure (by simp), 0, by simp [gB]⟩
    · exact ⟨1, subP.one_mem, 1, by simp [gC]⟩
  exact hT_top g.1 g.2

/-- The kernel of `pi3` equals `subP = ⟨gA, gB⟩`. -/
lemma pi3_ker_eq_subP : pi3.ker = subP := by
  apply le_antisymm
  · intro g hg
    obtain ⟨p, hp, n, rfl⟩ := exists_mul_gC_zpow g
    have hp0 : pi3 p = 1 := by
      refine Subgroup.closure_induction ?_ (map_one pi3) (fun u v _ _ hu hv ↦ by
        rw [map_mul, hu, hv, mul_one]) (fun u _ hu ↦ by rw [map_inv, hu, inv_one]) hp
      rintro x (rfl | rfl) <;> rfl
    have hgn : pi3 (p * gC ^ n) = 1 := hg
    rw [map_mul, hp0, one_mul, map_zpow, pi3_gC] at hgn
    have hn0 : n = 0 := by
      have := congrArg Multiplicative.toAdd hgn
      simpa using this
    rw [hn0, zpow_zero, mul_one]
    exact hp
  · intro p hp
    change pi3 p = 1
    refine Subgroup.closure_induction ?_ (map_one pi3) (fun u v _ _ hu hv ↦ by
      rw [map_mul, hu, hv, mul_one]) (fun u _ hu ↦ by rw [map_inv, hu, inv_one]) hp
    rintro x (rfl | rfl) <;> rfl

/-- Canonical homomorphism `PromislowGroup →* pi3.ker` sending `a ↦ gA`, `b ↦ gB`. -/
def promislowToKer : PromislowGroup →* pi3.ker :=
  PresentedGroup.toGroup (f := fun b : Bool ↦
    if b then ⟨gB, pi3_gB⟩ else ⟨gA, pi3_gA⟩) (by
    intro r hr
    rcases hr with rfl | rfl
    · apply Subtype.ext
      simpa [map_mul, map_pow, map_inv] using rel1
    · apply Subtype.ext
      simpa [map_mul, map_pow, map_inv] using rel2)

/-- Every `x ∈ pi3.ker` has first three output coordinates depending only on the first three
input coordinates. -/
private lemma ker_depends_on_first3 (x : pi3.ker) :
    ∀ w₁ w₂ : Fin 4 → ℤ,
      (∀ k : Fin 3, w₁ ⟨k.val, by omega⟩ = w₂ ⟨k.val, by omega⟩) →
      ∀ j : Fin 3, x.1.1 w₁ ⟨j.val, by omega⟩ = x.1.1 w₂ ⟨j.val, by omega⟩ := by
  have hx : x.1 ∈ subP := pi3_ker_eq_subP ▸ x.2
  refine Subgroup.closure_induction ?_ (fun _ _ h j ↦ h j) ?_ ?_ hx
  · rintro y (rfl | rfl) w₁ w₂ h j
    · fin_cases j
      · have h0 : w₁ 0 = w₂ 0 := h 0; simp [gA, a4GenA, h0]
      · have h1 : w₁ 1 = w₂ 1 := h 1; simp [gA, a4GenA, h1]
      · have h2 : w₁ 2 = w₂ 2 := h 2; simp [gA, a4GenA, h2]
    · fin_cases j
      · have h0 : w₁ 0 = w₂ 0 := h 0; simp [gB, a4GenB, h0]
      · have h1 : w₁ 1 = w₂ 1 := h 1; simp [gB, a4GenB, h1]
      · have h2 : w₁ 2 = w₂ 2 := h 2; simp [gB, a4GenB, h2]
  · intro u v _ _ hu hv w₁ w₂ h j
    exact hu _ _ (fun k ↦ hv w₁ w₂ h k) j
  · intro u hu_mem hu w₁ w₂ h j
    have hu3 : ∀ a : Fin 4 → ℤ, u.1 a 3 = a 3 := fun a ↦ by
      have hpi : u ∈ pi3.ker := pi3_ker_eq_subP.symm ▸ hu_mem
      have h0 : u.1 0 3 = 0 := hpi
      rw [coord3_shift u.2 a, h0, add_zero]
    have hzb : u.1 (fun i ↦ if i = 3 then w₁ 3 else u.1⁻¹ w₂ i) = w₁ := by
      funext i
      fin_cases i
      · have h1 := hu (fun i ↦ if i = 3 then w₁ 3 else u.1⁻¹ w₂ i) (u.1⁻¹ w₂)
          (fun t ↦ by fin_cases t <;> rfl) 0
        exact h1.trans ((congrFun (u.1.apply_symm_apply w₂) 0).trans (h 0).symm)
      · have h1 := hu (fun i ↦ if i = 3 then w₁ 3 else u.1⁻¹ w₂ i) (u.1⁻¹ w₂)
          (fun t ↦ by fin_cases t <;> rfl) 1
        exact h1.trans ((congrFun (u.1.apply_symm_apply w₂) 1).trans (h 1).symm)
      · have h1 := hu (fun i ↦ if i = 3 then w₁ 3 else u.1⁻¹ w₂ i) (u.1⁻¹ w₂)
          (fun t ↦ by fin_cases t <;> rfl) 2
        exact h1.trans ((congrFun (u.1.apply_symm_apply w₂) 2).trans (h 2).symm)
      · exact (hu3 (fun i ↦ if i = 3 then w₁ 3 else u.1⁻¹ w₂ i)).trans (by simp)
    have hzinv : u.1⁻¹ w₁ = fun i ↦ if i = 3 then w₁ 3 else u.1⁻¹ w₂ i :=
      u.1.injective (by
        change u.1 (u.1.symm w₁) = _
        rw [u.1.apply_symm_apply, hzb])
    change u.1⁻¹ w₁ ⟨j.val, by omega⟩ = u.1⁻¹ w₂ ⟨j.val, by omega⟩
    rw [hzinv]
    fin_cases j <;> rfl

/-- Restriction of `pi3.ker` to coordinates `(0, 1, 2)` as a homomorphism to
`Equiv.Perm (Fin 3 → ℤ)`. -/
def kerToPerm3 : pi3.ker →* Equiv.Perm (Fin 3 → ℤ) where
  toFun g :=
    { toFun := fun v j ↦ g.1.1 (fun k : Fin 4 ↦ if h : k.val < 3 then v ⟨k.val, h⟩ else 0)
        ⟨j.val, by omega⟩
      invFun := fun v j ↦ g.1.1⁻¹ (fun k : Fin 4 ↦ if h : k.val < 3 then v ⟨k.val, h⟩ else 0)
        ⟨j.val, by omega⟩
      left_inv := fun v ↦ by
        funext j
        have h1 := ker_depends_on_first3 g⁻¹
          (fun k : Fin 4 ↦ if h : k.val < 3 then
            g.1.1 (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0) ⟨k.val, by omega⟩
            else 0)
          (g.1.1 (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0))
          (fun k ↦ by simp [k.isLt]) j
        change (g⁻¹).1.1
          (fun k : Fin 4 ↦ if h : k.val < 3 then
            g.1.1 (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0) ⟨k.val, by omega⟩
            else 0) ⟨j.val, by omega⟩ = v j
        rw [h1]
        have h2 := congrFun (g.1.1.symm_apply_apply
          (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0)) ⟨j.val, by omega⟩
        change g.1.1.symm (g.1.1 (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0))
          ⟨j.val, by omega⟩ = v j
        rw [h2]; simp [j.isLt]
      right_inv := fun v ↦ by
        funext j
        have h1 := ker_depends_on_first3 g
          (fun k : Fin 4 ↦ if h : k.val < 3 then
            g.1.1⁻¹ (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0)
              ⟨k.val, by omega⟩
            else 0)
          (g.1.1⁻¹ (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0))
          (fun k ↦ by simp [k.isLt]) j
        change g.1.1
          (fun k : Fin 4 ↦ if h : k.val < 3 then
            g.1.1⁻¹ (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0)
              ⟨k.val, by omega⟩
            else 0) ⟨j.val, by omega⟩ = v j
        rw [h1]
        have h2 := congrFun (g.1.1.apply_symm_apply
          (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0)) ⟨j.val, by omega⟩
        change g.1.1 (g.1.1.symm (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0))
          ⟨j.val, by omega⟩ = v j
        rw [h2]; simp [j.isLt] }
  map_one' := by apply Equiv.ext; intro v; funext j; simp
  map_mul' g₁ g₂ := by
    apply Equiv.ext; intro v; funext j
    change g₁.1.1 (g₂.1.1 (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0))
        ⟨j.val, by omega⟩ =
      g₁.1.1 (fun k : Fin 4 ↦ if hk : k.val < 3 then
        g₂.1.1 (fun l : Fin 4 ↦ if hl : l.val < 3 then v ⟨l.val, hl⟩ else 0) ⟨k.val, by omega⟩
        else 0)
        ⟨j.val, by omega⟩
    exact ker_depends_on_first3 g₁ _ _ (fun k ↦ by simp [k.isLt]) j

/-- `promislowToKer` is an isomorphism `PromislowGroup ≃* pi3.ker`. -/
noncomputable def promislowEquivKer : PromislowGroup ≃* pi3.ker := by
  have hinj : Function.Injective promislowToKer := by
    have hgen : ∀ b : Bool,
        kerToPerm3 (promislowToKer (PresentedGroup.of b)) =
          aff3ToPerm (promislowToAff (PresentedGroup.of b)) := by
      intro b
      cases b
      · apply Equiv.ext; intro v; funext j
        have ha : promislowToAff (PresentedGroup.of false) = Aff3.genA := promislowToAff_pA
        have hb : promislowToKer (PresentedGroup.of false) = ⟨gA, pi3_gA⟩ := by
          simp [promislowToKer]
        rw [ha, hb]
        fin_cases j <;>
          simp [kerToPerm3, aff3ToPerm, gA, a4GenA, Aff3.genA, Aff3.sx, Aff3.sy, Aff3.sz]
      · apply Equiv.ext; intro v; funext j
        have ha : promislowToAff (PresentedGroup.of true) = Aff3.genB := promislowToAff_pB
        have hb : promislowToKer (PresentedGroup.of true) = ⟨gB, pi3_gB⟩ := by
          simp [promislowToKer]
        rw [ha, hb]
        fin_cases j <;>
          simp [kerToPerm3, aff3ToPerm, gB, a4GenB, Aff3.genB, Aff3.sx, Aff3.sy, Aff3.sz]
    have hcomp : kerToPerm3.comp promislowToKer = aff3ToPerm.comp promislowToAff := by
      apply MonoidHom.ext; intro g
      induction g using QuotientGroup.induction_on with
      | H w =>
        induction w using FreeGroup.induction_on with
        | one =>
          change (kerToPerm3.comp promislowToKer) 1 = (aff3ToPerm.comp promislowToAff) 1
          simp only [map_one]
        | mul w₁ w₂ ih₁ ih₂ =>
          let g₁ : PromislowGroup := QuotientGroup.mk w₁
          let g₂ : PromislowGroup := QuotientGroup.mk w₂
          change (kerToPerm3.comp promislowToKer) (g₁ * g₂) =
            (aff3ToPerm.comp promislowToAff) (g₁ * g₂)
          rw [map_mul, map_mul, ih₁, ih₂]
        | inv_of b =>
          change (kerToPerm3.comp promislowToKer) (PresentedGroup.of b)⁻¹ =
            (aff3ToPerm.comp promislowToAff) (PresentedGroup.of b)⁻¹
          rw [map_inv, map_inv]
          exact congrArg Inv.inv (hgen b)
        | of b => exact hgen b
    have hcomp_inj : Function.Injective (kerToPerm3.comp promislowToKer) := by
      rw [hcomp]
      exact aff3ToPerm_injective.comp promislowToAff_injective
    intro p₁ p₂ hp
    exact hcomp_inj (congrArg kerToPerm3 hp)
  have hsurj : Function.Surjective promislowToKer := by
    rintro ⟨g, hg⟩
    have hgP : g ∈ subP := pi3_ker_eq_subP ▸ hg
    have hmem : ∀ x : BieberbachA4, (hx : x ∈ subP) →
        ∃ p : PromislowGroup, promislowToKer p = ⟨x, pi3_ker_eq_subP.symm ▸ hx⟩ := by
      intro x hx
      refine Subgroup.closure_induction ?_ ⟨1, map_one _⟩ ?_ ?_ hx
      · rintro y (rfl | rfl)
        · exact ⟨pA, by simp [promislowToKer, pA]⟩
        · exact ⟨pB, by simp [promislowToKer, pB]⟩
      · rintro u v _ _ ⟨pu, hpu⟩ ⟨pv, hpv⟩
        exact ⟨pu * pv, by rw [map_mul, hpu, hpv]; rfl⟩
      · rintro u _ ⟨pu, hpu⟩
        exact ⟨pu⁻¹, by rw [map_inv, hpu]; rfl⟩
    exact hmem g hgP
  exact MulEquiv.ofBijective promislowToKer ⟨hinj, hsurj⟩

/-! ### Universal Promislow embedding into every index-3 subgroup of `PromislowGroup` -/

/-- Explicit list of the six permutations of `Fin 3` for fast kernel verification. -/
private def s3Fun : Fin 6 → Fin 3 → Fin 3
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 2 | 5, 1 => 0 | 5, 2 => 1

private lemma exists_s3Fun (s : Equiv.Perm (Fin 3)) : ∃ k : Fin 6, ∀ x, s x = s3Fun k x := by
  have h01 : s 0 ≠ s 1 := fun h ↦ absurd (s.injective h) (by decide)
  have h02 : s 0 ≠ s 2 := fun h ↦ absurd (s.injective h) (by decide)
  have h12 : s 1 ≠ s 2 := fun h ↦ absurd (s.injective h) (by decide)
  have hcheck : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ k : Fin 6, s3Fun k 0 = a ∧ s3Fun k 1 = b ∧ s3Fun k 2 = c := by decide
  obtain ⟨k, h0, h1, h2⟩ := hcheck (s 0) (s 1) (s 2) h01 h02 h12
  refine ⟨k, fun x ↦ ?_⟩
  fin_cases x
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

/-- On `Equiv.Perm (Fin 3)`, every pair `(s, t)` satisfying the Promislow relations admits a point
`x : Fin 3` fixed by one of `(s, t³)`, `(s³, t)`, or `(s, (s * t)³)`. -/
private lemma perm_fin3_promislow_fixed (s t : Equiv.Perm (Fin 3))
    (h1 : s * t ^ 2 * s⁻¹ * t ^ 2 = 1) (h2 : t * s ^ 2 * t⁻¹ * s ^ 2 = 1) :
    ∃ x : Fin 3,
      (s x = x ∧ (t ^ 3) x = x) ∨
      ((s ^ 3) x = x ∧ t x = x) ∨
      (s x = x ∧ ((s * t) ^ 3) x = x) := by
  obtain ⟨i, hi⟩ := exists_s3Fun s
  obtain ⟨j, hj⟩ := exists_s3Fun t
  have hp1 : ∀ x : Fin 3, s3Fun j (s3Fun j (s3Fun i (s3Fun j (s3Fun j x)))) = s3Fun i x := by
    intro x
    have hmul : t ^ 2 * s * t ^ 2 = s := by
      calc t ^ 2 * s * t ^ 2 = t ^ 2 * (s * t ^ 2 * s⁻¹ * t ^ 2) * (t ^ 2)⁻¹ * s := by group
        _ = s := by rw [h1]; group
    have := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p x) hmul
    simpa only [Equiv.Perm.mul_apply, sq, hi, hj] using this
  have hp2 : ∀ x : Fin 3, s3Fun i (s3Fun i (s3Fun j (s3Fun i (s3Fun i x)))) = s3Fun j x := by
    intro x
    have hmul : s ^ 2 * t * s ^ 2 = t := by
      calc s ^ 2 * t * s ^ 2 = s ^ 2 * (t * s ^ 2 * t⁻¹ * s ^ 2) * (s ^ 2)⁻¹ * t := by group
        _ = t := by rw [h2]; group
    have := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p x) hmul
    simpa only [Equiv.Perm.mul_apply, sq, hi, hj] using this
  have hdec : ∀ i j : Fin 6,
      (∀ x : Fin 3, s3Fun j (s3Fun j (s3Fun i (s3Fun j (s3Fun j x)))) = s3Fun i x) →
      (∀ x : Fin 3, s3Fun i (s3Fun i (s3Fun j (s3Fun i (s3Fun i x)))) = s3Fun j x) →
      ∃ x : Fin 3,
        (s3Fun i x = x ∧ s3Fun j (s3Fun j (s3Fun j x)) = x) ∨
        (s3Fun i (s3Fun i (s3Fun i x)) = x ∧ s3Fun j x = x) ∨
        (s3Fun i x = x ∧
          s3Fun i (s3Fun j (s3Fun i (s3Fun j (s3Fun i (s3Fun j x))))) = x) := by
    decide
  obtain ⟨x, hx⟩ := hdec i j hp1 hp2
  refine ⟨x, ?_⟩
  have hst3 : ∀ y : Fin 3, ((s * t) ^ 3) y =
      s3Fun i (s3Fun j (s3Fun i (s3Fun j (s3Fun i (s3Fun j y))))) := fun y ↦ by
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, hi, hj]
  have hs3 : ∀ y : Fin 3, (s ^ 3) y = s3Fun i (s3Fun i (s3Fun i y)) := fun y ↦ by
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, hi]
  have ht3 : ∀ y : Fin 3, (t ^ 3) y = s3Fun j (s3Fun j (s3Fun j y)) := fun y ↦ by
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, hj]
  simpa only [hi, hj, hs3, ht3, hst3] using hx

/-- First odd-power self-embedding `PromislowGroup →* PromislowGroup`: `a ↦ a, b ↦ b³`. -/
private def promislowEmb1 : PromislowGroup →* PromislowGroup :=
  PresentedGroup.toGroup (f := fun b : Bool ↦ if b then pB ^ 3 else pA) (by
    intro r hr
    rcases hr with rfl | rfl
    · apply promislowToAff_injective
      simp only [map_mul, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte,
        map_pow, map_inv, map_one]
      decide
    · apply promislowToAff_injective
      simp only [map_mul, FreeGroup.lift_apply_of, ↓reduceIte, map_pow,
        Bool.false_eq_true, map_inv, map_one]
      decide)

/-- Second odd-power self-embedding `PromislowGroup →* PromislowGroup`: `a ↦ a³, b ↦ b`. -/
private def promislowEmb2 : PromislowGroup →* PromislowGroup :=
  PresentedGroup.toGroup (f := fun b : Bool ↦ if b then pB else pA ^ 3) (by
    intro r hr
    rcases hr with rfl | rfl
    · apply promislowToAff_injective
      simp only [map_mul, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte,
        map_pow, map_inv, map_one]
      decide
    · apply promislowToAff_injective
      simp only [map_mul, FreeGroup.lift_apply_of, ↓reduceIte, map_pow,
        Bool.false_eq_true, map_inv, map_one]
      decide)

/-- Third odd-power self-embedding `PromislowGroup →* PromislowGroup`: `a ↦ a, b ↦ (a * b)³`. -/
private def promislowEmb3 : PromislowGroup →* PromislowGroup :=
  PresentedGroup.toGroup (f := fun b : Bool ↦ if b then (pA * pB) ^ 3 else pA) (by
    intro r hr
    rcases hr with rfl | rfl
    · apply promislowToAff_injective
      simp only [map_mul, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte,
        map_pow, map_inv, map_one]
      decide
    · apply promislowToAff_injective
      simp only [map_mul, FreeGroup.lift_apply_of, ↓reduceIte, map_pow,
        Bool.false_eq_true, map_inv, map_one]
      decide)

private lemma promislowEmb1_injective : Function.Injective promislowEmb1 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨i, j, k, r, rfl⟩ := exists_pNormal g
  have haff : promislowToAff (promislowEmb1 (pNormal i j k r)) = 1 := by rw [hg, map_one]
  have hX : promislowToAff (promislowEmb1 pX) = ⟨0, 2, 0, 0⟩ := by
    simp only [pX, map_pow, promislowEmb1, pA, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hY : promislowToAff (promislowEmb1 pY) = ⟨0, 0, 6, 0⟩ := by
    simp only [pY, map_pow, promislowEmb1, pB, PresentedGroup.toGroup.of,
      ↓reduceIte, promislowToAff]; decide
  have hZ : promislowToAff (promislowEmb1 pZ) = ⟨0, 0, 0, -2⟩ := by
    simp only [pZ, map_pow, map_mul, promislowEmb1, pA, pB, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hA : promislowToAff (promislowEmb1 pA) = ⟨1, 1, 1, 0⟩ := by
    simp only [promislowEmb1, pA, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hB : promislowToAff (promislowEmb1 pB) = ⟨2, 0, 3, 1⟩ := by
    simp only [promislowEmb1, pB, PresentedGroup.toGroup.of,
      ↓reduceIte, map_pow, promislowToAff]; decide
  have hAB : promislowToAff (promislowEmb1 (pA * pB)) = ⟨3, 1, -2, -1⟩ := by
    rw [map_mul, map_mul, hA, hB]; decide
  rw [pNormal, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_zpow, map_zpow, map_zpow, map_zpow, map_zpow, map_zpow,
    hX, hY, hZ, Aff3.zpow_pure, Aff3.zpow_pure, Aff3.zpow_pure] at haff
  have hlat : (⟨0, i * 2, i * 0, i * 0⟩ : Aff3) * ⟨0, j * 0, j * 6, j * 0⟩ *
      ⟨0, k * 0, k * 0, k * -2⟩ = ⟨0, 2 * i, 6 * j, -2 * k⟩ := by
    have hx0 : Aff3.xor4 0 0 = 0 := rfl
    apply Aff3.ext
    · simp only [Aff3.mul_s]; decide
    · simp only [Aff3.mul_x, Aff3.mul_s, hx0, Aff3.sx]; ring
    · simp only [Aff3.mul_y, Aff3.mul_s, hx0, Aff3.sy]; ring
    · simp only [Aff3.mul_z, Aff3.mul_s, hx0, Aff3.sz]; ring
  rw [hlat] at haff
  fin_cases r <;> dsimp only at haff
  · simp only [pRem, map_one, mul_one] at haff
    have he := Aff3.ext_iff.mp haff
    simp only [Aff3.one_s, Aff3.one_x, Aff3.one_y, Aff3.one_z] at he
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    simp [pNormal, pRem, hi, hj, hk]
  · change ⟨0, 2 * i, 6 * j, -2 * k⟩ * promislowToAff (promislowEmb1 pA) = 1 at haff
    rw [hA] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)
  · change ⟨0, 2 * i, 6 * j, -2 * k⟩ * promislowToAff (promislowEmb1 pB) = 1 at haff
    rw [hB] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)
  · change ⟨0, 2 * i, 6 * j, -2 * k⟩ * promislowToAff (promislowEmb1 (pA * pB)) = 1 at haff
    rw [hAB] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)

private lemma promislowEmb2_injective : Function.Injective promislowEmb2 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨i, j, k, r, rfl⟩ := exists_pNormal g
  have haff : promislowToAff (promislowEmb2 (pNormal i j k r)) = 1 := by rw [hg, map_one]
  have hX : promislowToAff (promislowEmb2 pX) = ⟨0, 6, 0, 0⟩ := by
    simp only [pX, map_pow, promislowEmb2, pA, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hY : promislowToAff (promislowEmb2 pY) = ⟨0, 0, 2, 0⟩ := by
    simp only [pY, map_pow, promislowEmb2, pB, PresentedGroup.toGroup.of,
      ↓reduceIte, promislowToAff]; decide
  have hZ : promislowToAff (promislowEmb2 pZ) = ⟨0, 0, 0, -2⟩ := by
    simp only [pZ, map_pow, map_mul, promislowEmb2, pA, pB, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hA : promislowToAff (promislowEmb2 pA) = ⟨1, 3, 1, 0⟩ := by
    simp only [promislowEmb2, pA, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, map_pow, promislowToAff]; decide
  have hB : promislowToAff (promislowEmb2 pB) = ⟨2, 0, 1, 1⟩ := by
    simp only [promislowEmb2, pB, PresentedGroup.toGroup.of,
      ↓reduceIte, promislowToAff]; decide
  have hAB : promislowToAff (promislowEmb2 (pA * pB)) = ⟨3, 3, 0, -1⟩ := by
    rw [map_mul, map_mul, hA, hB]; decide
  rw [pNormal, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_zpow, map_zpow, map_zpow, map_zpow, map_zpow, map_zpow,
    hX, hY, hZ, Aff3.zpow_pure, Aff3.zpow_pure, Aff3.zpow_pure] at haff
  have hlat : (⟨0, i * 6, i * 0, i * 0⟩ : Aff3) * ⟨0, j * 0, j * 2, j * 0⟩ *
      ⟨0, k * 0, k * 0, k * -2⟩ = ⟨0, 6 * i, 2 * j, -2 * k⟩ := by
    have hx0 : Aff3.xor4 0 0 = 0 := rfl
    apply Aff3.ext
    · simp only [Aff3.mul_s]; decide
    · simp only [Aff3.mul_x, Aff3.mul_s, hx0, Aff3.sx]; ring
    · simp only [Aff3.mul_y, Aff3.mul_s, hx0, Aff3.sy]; ring
    · simp only [Aff3.mul_z, Aff3.mul_s, hx0, Aff3.sz]; ring
  rw [hlat] at haff
  fin_cases r <;> dsimp only at haff
  · simp only [pRem, map_one, mul_one] at haff
    have he := Aff3.ext_iff.mp haff
    simp only [Aff3.one_s, Aff3.one_x, Aff3.one_y, Aff3.one_z] at he
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    simp [pNormal, pRem, hi, hj, hk]
  · change ⟨0, 6 * i, 2 * j, -2 * k⟩ * promislowToAff (promislowEmb2 pA) = 1 at haff
    rw [hA] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)
  · change ⟨0, 6 * i, 2 * j, -2 * k⟩ * promislowToAff (promislowEmb2 pB) = 1 at haff
    rw [hB] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)
  · change ⟨0, 6 * i, 2 * j, -2 * k⟩ * promislowToAff (promislowEmb2 (pA * pB)) = 1 at haff
    rw [hAB] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)

private lemma promislowEmb3_injective : Function.Injective promislowEmb3 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨i, j, k, r, rfl⟩ := exists_pNormal g
  have haff : promislowToAff (promislowEmb3 (pNormal i j k r)) = 1 := by rw [hg, map_one]
  have hX : promislowToAff (promislowEmb3 pX) = ⟨0, 2, 0, 0⟩ := by
    simp only [pX, map_pow, promislowEmb3, pA, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hY : promislowToAff (promislowEmb3 pY) = ⟨0, 0, 0, -6⟩ := by
    simp only [pY, map_pow, map_mul, promislowEmb3, pA, pB, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hZ : promislowToAff (promislowEmb3 pZ) = ⟨0, 0, 2, 0⟩ := by
    simp only [pZ, map_pow, map_mul, promislowEmb3, pA, pB, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hA : promislowToAff (promislowEmb3 pA) = ⟨1, 1, 1, 0⟩ := by
    simp only [promislowEmb3, pA, PresentedGroup.toGroup.of,
      Bool.false_eq_true, ↓reduceIte, promislowToAff]; decide
  have hB : promislowToAff (promislowEmb3 pB) = ⟨3, 1, 0, -3⟩ := by
    simp only [promislowEmb3, pB, PresentedGroup.toGroup.of,
      ↓reduceIte, map_pow, map_mul, promislowToAff]; decide
  have hAB : promislowToAff (promislowEmb3 (pA * pB)) = ⟨2, 2, 1, 3⟩ := by
    rw [map_mul, map_mul, hA, hB]; decide
  rw [pNormal, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_zpow, map_zpow, map_zpow, map_zpow, map_zpow, map_zpow,
    hX, hY, hZ, Aff3.zpow_pure, Aff3.zpow_pure, Aff3.zpow_pure] at haff
  have hlat : (⟨0, i * 2, i * 0, i * 0⟩ : Aff3) * ⟨0, j * 0, j * 0, j * -6⟩ *
      ⟨0, k * 0, k * 2, k * 0⟩ = ⟨0, 2 * i, 2 * k, -6 * j⟩ := by
    have hx0 : Aff3.xor4 0 0 = 0 := rfl
    apply Aff3.ext
    · simp only [Aff3.mul_s]; decide
    · simp only [Aff3.mul_x, Aff3.mul_s, hx0, Aff3.sx]; ring
    · simp only [Aff3.mul_y, Aff3.mul_s, hx0, Aff3.sy]; ring
    · simp only [Aff3.mul_z, Aff3.mul_s, hx0, Aff3.sz]; ring
  rw [hlat] at haff
  fin_cases r <;> dsimp only at haff
  · simp only [pRem, map_one, mul_one] at haff
    have he := Aff3.ext_iff.mp haff
    simp only [Aff3.one_s, Aff3.one_x, Aff3.one_y, Aff3.one_z] at he
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    simp [pNormal, pRem, hi, hj, hk]
  · change ⟨0, 2 * i, 2 * k, -6 * j⟩ * promislowToAff (promislowEmb3 pA) = 1 at haff
    rw [hA] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)
  · change ⟨0, 2 * i, 2 * k, -6 * j⟩ * promislowToAff (promislowEmb3 pB) = 1 at haff
    rw [hB] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)
  · change ⟨0, 2 * i, 2 * k, -6 * j⟩ * promislowToAff (promislowEmb3 (pA * pB)) = 1 at haff
    rw [hAB] at haff
    have hs := (Aff3.ext_iff.mp haff).1
    simp only [Aff3.mul_s, Aff3.one_s] at hs
    exact absurd hs (by decide)

/-- Every index-3 subgroup of `PromislowGroup` is non-diffuse (it contains a conjugate of one of
the three odd-power copies of `PromislowGroup`). -/
lemma not_diffuse_of_index_eq_three_promislow (K : Subgroup PromislowGroup)
    (hidx : K.index = 3) : ¬ Diffuse K := by
  intro hdiff
  have hfin : K.FiniteIndex := ⟨by omega⟩
  have : Finite (PromislowGroup ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (PromislowGroup ⧸ K) := Fintype.ofFinite (PromislowGroup ⧸ K)
  have hcard : Fintype.card (PromislowGroup ⧸ K) = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  let e : PromislowGroup ⧸ K ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let ρ : PromislowGroup →* Equiv.Perm (Fin 3) :=
    { toFun := fun g ↦
        { toFun := fun x ↦ e (g • e.symm x)
          invFun := fun x ↦ e (g⁻¹ • e.symm x)
          left_inv := fun x ↦ by simp
          right_inv := fun x ↦ by simp }
      map_one' := by apply Equiv.ext; intro x; simp
      map_mul' := fun g₁ g₂ ↦ by apply Equiv.ext; intro x; simp [mul_smul] }
  have hrel1 : ρ pA * ρ pB ^ 2 * (ρ pA)⁻¹ * ρ pB ^ 2 = 1 := by
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    have hp : pA * pB ^ 2 * pA⁻¹ * pB ^ 2 = 1 := by
      apply promislowToAff_injective
      rw [map_mul, map_mul, map_mul, map_pow, map_inv, map_one, promislowToAff_pA,
        promislowToAff_pB]
      exact Aff3.rel1
    rw [hp, map_one]
  have hrel2 : ρ pB * ρ pA ^ 2 * (ρ pB)⁻¹ * ρ pA ^ 2 = 1 := by
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    have hp : pB * pA ^ 2 * pB⁻¹ * pA ^ 2 = 1 := by
      apply promislowToAff_injective
      rw [map_mul, map_mul, map_mul, map_pow, map_inv, map_one, promislowToAff_pA,
        promislowToAff_pB]
      exact Aff3.rel2
    rw [hp, map_one]
  obtain ⟨x, hx⟩ := perm_fin3_promislow_fixed (ρ pA) (ρ pB) hrel1 hrel2
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (e.symm x)
  have hfix_mem : ∀ u : PromislowGroup, ρ u x = x → g₀⁻¹ * u * g₀ ∈ K := by
    intro u hu
    have hsmul : u • (g₀ : PromislowGroup ⧸ K) = (g₀ : PromislowGroup ⧸ K) := by
      have := congrArg e.symm hu
      simpa [ρ, hg₀] using this
    have h1 : (u * g₀)⁻¹ * g₀ ∈ K := QuotientGroup.eq.mp hsmul
    have h2 : ((u * g₀)⁻¹ * g₀)⁻¹ ∈ K := K.inv_mem h1
    have heq : ((u * g₀)⁻¹ * g₀)⁻¹ = g₀⁻¹ * u * g₀ := by group
    rwa [heq] at h2
  -- Helper: if `f : PromislowGroup →* PromislowGroup` is injective and maps `pA, pB` into
  -- `Stab(x)`, then `g ↦ g₀⁻¹ * f g * g₀` embeds `PromislowGroup` into `K`.
  have hcontra : ∀ (f : PromislowGroup →* PromislowGroup), Function.Injective f →
      ρ (f pA) x = x → ρ (f pB) x = x → False := by
    intro f hf hfa hfb
    have hrange : ∀ p : PromislowGroup, g₀⁻¹ * f p * g₀ ∈ K := by
      intro p
      apply hfix_mem (f p)
      induction p using QuotientGroup.induction_on with
      | H w =>
        induction w using FreeGroup.induction_on with
        | one =>
          change ρ (f 1) x = x
          simp
        | of b =>
          cases b
          · exact hfa
          · exact hfb
        | inv_of b =>
          change ρ (f (PresentedGroup.of b)⁻¹) x = x
          rw [map_inv, map_inv]
          cases b
          · exact (Equiv.symm_apply_eq (ρ (f pA))).mpr hfa.symm
          · exact (Equiv.symm_apply_eq (ρ (f pB))).mpr hfb.symm
        | mul w₁ w₂ ih₁ ih₂ =>
          let p₁ : PromislowGroup := QuotientGroup.mk w₁
          let p₂ : PromislowGroup := QuotientGroup.mk w₂
          change ρ (f (p₁ * p₂)) x = x
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih₂, ih₁]
    let emb : PromislowGroup →* K :=
      { toFun := fun p ↦ ⟨g₀⁻¹ * f p * g₀, hrange p⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun p₁ p₂ ↦ by
          apply Subtype.ext
          change g₀⁻¹ * f (p₁ * p₂) * g₀ = (g₀⁻¹ * f p₁ * g₀) * (g₀⁻¹ * f p₂ * g₀)
          rw [map_mul]
          group }
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ heq
      have hval : g₀⁻¹ * f p₁ * g₀ = g₀⁻¹ * f p₂ * g₀ := congrArg Subtype.val heq
      exact hf (mul_left_cancel (mul_right_cancel hval))
    have : Diffuse PromislowGroup := Diffuse.of_injective emb hemb_inj
    have h1 : collisionCapacity PromislowGroup = 1 :=
      uniqueProds_iff_capacity_eq_one.mp inferInstance
    rw [collisionCapacity_promislow] at h1
    exact absurd h1 (by decide)
  rcases hx with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · exact hcontra promislowEmb1 promislowEmb1_injective
      (by simpa [promislowEmb1, pA] using hfa)
      (by simpa [promislowEmb1, pB, map_pow] using hfb)
  · exact hcontra promislowEmb2 promislowEmb2_injective
      (by simpa [promislowEmb2, pA, map_pow] using hfa)
      (by simpa [promislowEmb2, pB] using hfb)
  · exact hcontra promislowEmb3 promislowEmb3_injective
      (by simpa [promislowEmb3, pA] using hfa)
      (by simpa [promislowEmb3, pB, map_pow, map_mul] using hfb)

end A4

/-! ### Headline theorems for `BieberbachA4` -/

open A4

/-- `BieberbachA4` is torsion-free. -/
theorem bieberbachA4_torsionFree : IsMulTorsionFree BieberbachA4 where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : BieberbachA4 := a * b⁻¹
    have hgn : g ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hker : g ∈ pi3.ker := by
      change pi3 g = 1
      have hp : pi3 g ^ n = 1 := by rw [← map_pow, hgn, map_one]
      have hadd : (n : ℤ) * Multiplicative.toAdd (pi3 g) = 0 := by
        have := congrArg Multiplicative.toAdd hp
        simpa [toAdd_pow] using this
      have h0 : Multiplicative.toAdd (pi3 g) = 0 :=
        (mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr hn)
      exact Multiplicative.toAdd.injective (by simpa using h0)
    let k : pi3.ker := ⟨g, hker⟩
    have hkn : k ^ n = 1 ^ n := by
      apply Subtype.ext
      simpa using hgn
    have hk_tf : IsMulTorsionFree pi3.ker := by
      have : IsMulTorsionFree PromislowGroup := promislow_torsionFree
      exact ⟨fun {m} hm {x y} hxy hmp ↦ by
        apply promislowEquivKer.symm.injective
        apply IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hm
        · exact hxy.map promislowEquivKer.symm
        · rw [← map_pow, ← map_pow, hmp]⟩
    have hk1 : k = 1 :=
      IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (Commute.one_right k) hkn
    exact mul_inv_eq_one.mp (congrArg Subtype.val hk1)

/-- **Exact capacity of `G_{A₄}`**: `collisionCapacity BieberbachA4 = 2`. -/
theorem collisionCapacity_bieberbachA4 : collisionCapacity BieberbachA4 = 2 := by
  rw [collisionCapacity_eq_ker_of_uniqueProds pi3,
    ← collisionCapacity_congr promislowEquivKer, collisionCapacity_promislow]

/-- **Torsion-free separation of capacity from diffuse index**: every finite-index diffuse subgroup
of the 4-dimensional Bieberbach group `BieberbachA4` has index at least `4`, strictly greater than
`collisionCapacity BieberbachA4 = 2`. -/
theorem four_le_index_of_diffuse_bieberbachA4 (H : Subgroup BieberbachA4)
    [H.FiniteIndex] [Diffuse H] : 4 ≤ H.index := by
  by_contra hlt
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hcases : H.index = 1 ∨ H.index = 2 ∨ H.index = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · -- Index 1: `H = ⊤`, so `BieberbachA4` is diffuse, contradicting `κ = 2`.
    have htop : H = ⊤ := Subgroup.index_eq_one.mp h1
    have : Diffuse BieberbachA4 :=
      (Subgroup.topEquiv (G := BieberbachA4)).diffuse_iff.mp (htop ▸ inferInstance)
    have hcap : collisionCapacity BieberbachA4 = 1 :=
      uniqueProds_iff_capacity_eq_one.mp inferInstance
    rw [collisionCapacity_bieberbachA4] at hcap
    exact absurd hcap (by decide)
  · -- Index 2: `H` is normal, so the quotient `BieberbachA4 ⧸ H` has order 2; the `C₃` conjugation
    -- `c b c⁻¹ = a`, `c a c⁻¹ = (ab)⁻¹` forces `a, b ∈ H`, so `pi3.ker ≤ H` is diffuse.
    have : H.Normal := by
      have : Finite (BieberbachA4 ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      let _ : Fintype (BieberbachA4 ⧸ H) := Fintype.ofFinite (BieberbachA4 ⧸ H)
      have hfc : Fintype.card (BieberbachA4 ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact h2
      let c1 : BieberbachA4 ⧸ H := QuotientGroup.mk (1 : BieberbachA4)
      have htwo : ∀ x y : BieberbachA4 ⧸ H, x ≠ c1 → y ≠ c1 → x = y := by
        intro x y hx hy
        by_contra hxy
        have h3 : 3 ≤ Fintype.card (BieberbachA4 ⧸ H) := by
          classical
          have hcard3 : ({c1, x, y} : Finset (BieberbachA4 ⧸ H)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hxy]
            · simp [Ne.symm hx, Ne.symm hy]
          rw [← hcard3]
          exact Finset.card_le_univ _
        omega
      constructor
      intro h hh g
      by_cases hg : g ∈ H
      · exact H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)
      · by_contra hconj
        have hg_ne : (g : BieberbachA4 ⧸ H) ≠ c1 := fun heq ↦
          hg (by simpa [c1] using QuotientGroup.eq.mp heq)
        have hc_ne : ((g * h * g⁻¹ : BieberbachA4) : BieberbachA4 ⧸ H) ≠ c1 := fun heq ↦ by
          have hinv := H.inv_mem (QuotientGroup.eq.mp heq)
          exact hconj (by simpa [c1, mul_assoc] using hinv)
        have heq := htwo _ _ hg_ne hc_ne
        have hmem : g⁻¹ * (g * h * g⁻¹) ∈ H := QuotientGroup.eq.mp heq
        have hg_inv : g⁻¹ ∈ H := by
          have : h⁻¹ * (g⁻¹ * (g * h * g⁻¹)) = g⁻¹ := by group
          rw [← this]
          exact H.mul_mem (H.inv_mem hh) hmem
        exact hg (by simpa using H.inv_mem hg_inv)
    let q : BieberbachA4 →* BieberbachA4 ⧸ H := QuotientGroup.mk' H
    have hcard : Nat.card (BieberbachA4 ⧸ H) = 2 := h2
    have hsq1 : ∀ x : BieberbachA4 ⧸ H, x ^ 2 = 1 := fun x ↦ by
      have : Finite (BieberbachA4 ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      let _ : Fintype (BieberbachA4 ⧸ H) := Fintype.ofFinite (BieberbachA4 ⧸ H)
      have hfc : Fintype.card (BieberbachA4 ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact hcard
      rw [← hfc]
      exact pow_card_eq_one
    have hab : ∀ x y : BieberbachA4 ⧸ H, x * y = y * x := by
      intro x y
      have h1 : (x * y) ^ 2 = 1 := hsq1 (x * y)
      have hx : x ^ 2 = 1 := hsq1 x
      have hy : y ^ 2 = 1 := hsq1 y
      have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx)
      have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa [sq] using hy)
      have hxyinv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by simpa [sq] using h1)
      calc
        x * y = (x * y)⁻¹ := hxyinv.symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hxinv, hyinv]
    have hqa_eq_qb : q gA = q gB := by
      have := congrArg q c_conj_b
      rw [map_mul, map_mul, map_inv, hab (q gC) (q gB), mul_assoc, mul_inv_cancel, mul_one] at this
      exact this.symm
    have hqa_one : q gA = 1 := by
      have h1 := congrArg q c_conj_a
      rw [map_mul, map_mul, map_inv, hab (q gC) (q gA), mul_assoc, mul_inv_cancel, mul_one,
        map_inv, map_mul, hqa_eq_qb] at h1
      have hsq : q gB * q gB = 1 := by simpa [sq] using hsq1 (q gB)
      rw [hsq, inv_one] at h1
      exact hqa_eq_qb.trans h1
    have hqb_one : q gB = 1 := hqa_eq_qb.symm.trans hqa_one
    have hgA_H : gA ∈ H := (QuotientGroup.eq_one_iff gA).mp hqa_one
    have hgB_H : gB ∈ H := (QuotientGroup.eq_one_iff gB).mp hqb_one
    have hsub : pi3.ker ≤ H := by
      rw [pi3_ker_eq_subP, subP, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hgA_H
      · exact hgB_H
    let emb : pi3.ker →* H :=
      { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have : Diffuse pi3.ker :=
      Diffuse.of_injective emb (fun _ _ h ↦ Subtype.ext (congrArg (fun z : H ↦ z.1) h))
    have : Diffuse PromislowGroup := promislowEquivKer.diffuse_iff.mpr this
    have hcap : collisionCapacity PromislowGroup = 1 :=
      uniqueProds_iff_capacity_eq_one.mp inferInstance
    rw [collisionCapacity_promislow] at hcap
    exact absurd hcap (by decide)
  · -- Index 3: since `pi3.ker ⊴ BieberbachA4`, `H ⊓ pi3.ker` has index dividing `3` in `pi3.ker`.
    let K : Subgroup PromislowGroup := (H.comap pi3.ker.subtype).comap promislowEquivKer.toMonoidHom
    -- `K` embeds into `H`, so `Diffuse K`.
    let embK : K →* H :=
      { toFun := fun x ↦ ⟨(promislowEquivKer x.1).1, x.2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun _ _ ↦ by apply Subtype.ext; simp }
    have : Diffuse K := Diffuse.of_injective embK (fun _ _ h ↦
      Subtype.ext (promislowEquivKer.injective (Subtype.ext (congrArg (fun z : H ↦ z.1) h))))
    -- Show `K.index ∣ 3`: `K.index = (H.comap pi3.ker.subtype).index = H.relIndex (H ⊔ pi3.ker)`.
    have hK_idx : K.index = (H.comap pi3.ker.subtype).index :=
      Subgroup.index_comap_of_surjective _ promislowEquivKer.surjective
    have hrel_eq : (H.comap pi3.ker.subtype).index = H.relIndex (H ⊔ pi3.ker) := by
      have : pi3.ker.Normal := MonoidHom.normal_ker pi3
      have hker_le : pi3.ker ≤ H ⊔ pi3.ker := le_sup_right
      let f : pi3.ker ⧸ H.comap pi3.ker.subtype →
          (H ⊔ pi3.ker : Subgroup BieberbachA4) ⧸ H.subgroupOf (H ⊔ pi3.ker) :=
        Quotient.lift (fun k : pi3.ker ↦
          ((⟨k.1, hker_le k.2⟩ : (H ⊔ pi3.ker : Subgroup BieberbachA4)) :
            (H ⊔ pi3.ker : Subgroup BieberbachA4) ⧸ H.subgroupOf (H ⊔ pi3.ker)))
          (fun a b hab ↦ by
            apply QuotientGroup.eq.mpr
            have h1 : a⁻¹ * b ∈ H.comap pi3.ker.subtype := QuotientGroup.leftRel_apply.mp hab
            exact h1)
      have hf_bij : Function.Bijective f := by
        constructor
        · intro q₁ q₂ heq
          induction q₁ using QuotientGroup.induction_on with
          | H a =>
            induction q₂ using QuotientGroup.induction_on with
            | H b =>
              apply QuotientGroup.eq.mpr
              have h1 : (⟨a.1, hker_le a.2⟩ : (H ⊔ pi3.ker : Subgroup BieberbachA4))⁻¹ *
                  ⟨b.1, hker_le b.2⟩ ∈ H.subgroupOf (H ⊔ pi3.ker) :=
                QuotientGroup.eq.mp (show ((⟨a.1, hker_le a.2⟩ :
                  (H ⊔ pi3.ker : Subgroup BieberbachA4)) :
                    (H ⊔ pi3.ker : Subgroup BieberbachA4) ⧸ H.subgroupOf (H ⊔ pi3.ker)) =
                  ((⟨b.1, hker_le b.2⟩ : (H ⊔ pi3.ker : Subgroup BieberbachA4)) :
                    (H ⊔ pi3.ker : Subgroup BieberbachA4) ⧸ H.subgroupOf (H ⊔ pi3.ker)) from heq)
              exact h1
        · intro q
          induction q using QuotientGroup.induction_on with
          | H x =>
            have hx : x.1 ∈ pi3.ker ⊔ H := sup_comm H pi3.ker ▸ x.2
            have hmul : (pi3.ker ⊔ H : Subgroup BieberbachA4).carrier =
                (pi3.ker : Set BieberbachA4) * (H : Set BieberbachA4) :=
              Subgroup.normal_mul pi3.ker H
            have hx' : x.1 ∈ (pi3.ker : Set BieberbachA4) * (H : Set BieberbachA4) := hmul ▸ hx
            obtain ⟨k, hk, h, hh, hkh⟩ := Set.mem_mul.mp hx'
            refine ⟨(⟨k, hk⟩ : pi3.ker), ?_⟩
            apply QuotientGroup.eq.mpr
            change k⁻¹ * x.1 ∈ H
            rw [← hkh, inv_mul_cancel_left]
            exact hh
      exact Nat.card_congr (Equiv.ofBijective f hf_bij)
    have hdvd : K.index ∣ 3 := by
      rw [hK_idx, hrel_eq, ← h3]
      exact ⟨(H ⊔ pi3.ker).index,
        (Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ pi3.ker)).symm⟩
    have hK_cases : K.index = 1 ∨ K.index = 3 := by
      rcases hdvd with ⟨q, hq⟩
      have : K.index = 1 ∨ K.index = 3 := by
        by_cases h1 : K.index = 0
        · simp [h1] at hq
        · have : K.index ≤ 3 := Nat.le_of_dvd (by decide) ⟨q, hq⟩
          have : K.index ≠ 2 := by intro h2'; rw [h2'] at hq; omega
          omega
      exact this
    rcases hK_cases with hK1 | hK3
    · have hKtop : K = ⊤ := Subgroup.index_eq_one.mp hK1
      have : Diffuse PromislowGroup :=
        (Subgroup.topEquiv (G := PromislowGroup)).diffuse_iff.mp (hKtop ▸ inferInstance)
      have hcap : collisionCapacity PromislowGroup = 1 :=
        uniqueProds_iff_capacity_eq_one.mp inferInstance
      rw [collisionCapacity_promislow] at hcap
      exact absurd hcap (by decide)
    · exact not_diffuse_of_index_eq_three_promislow K hK3 inferInstance

end Kappa
