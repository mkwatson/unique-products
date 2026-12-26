module

public import Collision
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.FinCases

/-!
# Explicit groups for the collision capacity evaluations

This file defines the explicit groups in `namespace KappaLaws` used by the structural capacity
evaluations in `Order.Kappa`:

* `KappaLaws.PromislowGroup`: the two-generator, two-relator presentation of Promislow's group
  `P = ⟨a, b | a b² a⁻¹ b² = 1, b a² b⁻¹ a² = 1⟩`.
* `KappaLaws.HantzscheWendt m`: the `(2m + 1)`-dimensional generalized Hantzsche–Wendt Bieberbach
  group `G_{2m+1}` with holonomy `(ℤ/2ℤ)^{2m}` of order `4^m`.
* `KappaLaws.BieberbachA4`: the `4`-dimensional torsion-free Bieberbach group
  `G_{A₄} = P ⋊_{C₃} ℤ` with holonomy `A₄`.
* `KappaLaws.PromislowWreath`: the finitely generated torsion-free solvable restricted wreath
  product `P ≀ ℤ = (⨁_{ℤ} P) ⋊ ℤ`.

The 23 headline theorems on the general calculus and these groups are proved in the sibling modules
under `Order.Kappa.*` (namespace `Kappa`) and re-exported by `Order.Kappa`.
-/

@[expose] public section

namespace KappaLaws

/-- The standard two-generator, two-relator presentation of Promislow's group
`P = ⟨a, b | a b² a⁻¹ b² = 1, b a² b⁻¹ a² = 1⟩`. -/
def promislowRels : Set (FreeGroup Bool) :=
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  {a * b ^ 2 * a⁻¹ * b ^ 2, b * a ^ 2 * b⁻¹ * a ^ 2}

/-- Promislow's group (the 3-dimensional orientable Hantzsche–Wendt Bieberbach group). -/
abbrev PromislowGroup : Type := PresentedGroup promislowRels

/-- The `k`-th glide-reflection generator of the `(2m + 1)`-dimensional generalized
Hantzsche–Wendt group `G_{2m+1}` acting on doubled integer coordinates `Fin (2m + 1) → ℤ`. -/
def hwGen (m : ℕ) (k : Fin (2 * m)) : Equiv.Perm (Fin (2 * m + 1) → ℤ) where
  toFun v i :=
    if i = k.castSucc then v i + 1
    else if i = k.succ then -v i + 1
    else -v i
  invFun v i :=
    if i = k.castSucc then v i - 1
    else if i = k.succ then 1 - v i
    else -v i
  left_inv v := by
    funext i
    have hne : k.succ ≠ k.castSucc := fun h ↦
      Nat.succ_ne_self k.val (congrArg Fin.val h)
    by_cases h1 : i = k.castSucc
    · simp [h1]
    · by_cases h2 : i = k.succ
      · simp [h2, hne]
      · simp [h1, h2]
  right_inv v := by
    funext i
    have hne : k.succ ≠ k.castSucc := fun h ↦
      Nat.succ_ne_self k.val (congrArg Fin.val h)
    by_cases h1 : i = k.castSucc
    · simp [h1]
    · by_cases h2 : i = k.succ
      · simp [h2, hne]
      · simp [h1, h2]

/-- The `j`-th doubled lattice translation `v ↦ v + 2 e_j` on `Fin (2m + 1) → ℤ`. -/
def hwTrans (m : ℕ) (j : Fin (2 * m + 1)) : Equiv.Perm (Fin (2 * m + 1) → ℤ) where
  toFun v i := if i = j then v i + 2 else v i
  invFun v i := if i = j then v i - 2 else v i
  left_inv v := by
    funext i
    by_cases h : i = j <;> simp [h]
  right_inv v := by
    funext i
    by_cases h : i = j <;> simp [h]

/-- The `(2m + 1)`-dimensional generalized Hantzsche–Wendt Bieberbach group `G_{2m+1}` (with
holonomy `(ℤ/2ℤ)^{2m}` of order `4^m`). -/
def HantzscheWendt (m : ℕ) : Subgroup (Equiv.Perm (Fin (2 * m + 1) → ℤ)) :=
  Subgroup.closure (Set.range (hwGen m) ∪ Set.range (hwTrans m))

/-- First generator `a` of the 4-dimensional `A₄` Bieberbach group `G_{A₄} = P ⋊_{C₃} ℤ`, acting on
`(Fin 4 → ℤ)` with doubled coordinates `0, 1, 2` and tripled coordinate `3`. -/
def a4GenA : Equiv.Perm (Fin 4 → ℤ) where
  toFun v i := match i with
    | ⟨0, _⟩ => v 0 + 1
    | ⟨1, _⟩ => -v 1 + 1
    | ⟨2, _⟩ => -v 2
    | ⟨3, _⟩ => v 3
  invFun v i := match i with
    | ⟨0, _⟩ => v 0 - 1
    | ⟨1, _⟩ => 1 - v 1
    | ⟨2, _⟩ => -v 2
    | ⟨3, _⟩ => v 3
  left_inv v := by
    funext i; fin_cases i <;> simp
  right_inv v := by
    funext i; fin_cases i <;> simp

/-- Second generator `b` of `G_{A₄}`. -/
def a4GenB : Equiv.Perm (Fin 4 → ℤ) where
  toFun v i := match i with
    | ⟨0, _⟩ => -v 0
    | ⟨1, _⟩ => v 1 + 1
    | ⟨2, _⟩ => -v 2 + 1
    | ⟨3, _⟩ => v 3
  invFun v i := match i with
    | ⟨0, _⟩ => -v 0
    | ⟨1, _⟩ => v 1 - 1
    | ⟨2, _⟩ => 1 - v 2
    | ⟨3, _⟩ => v 3
  left_inv v := by
    funext i; fin_cases i <;> simp
  right_inv v := by
    funext i; fin_cases i <;> simp

/-- Third generator `c` of `G_{A₄}`, cyclically permuting coordinates `0, 1, 2` and shifting
coordinate `3` by `+1`. -/
def a4GenC : Equiv.Perm (Fin 4 → ℤ) where
  toFun v i := match i with
    | ⟨0, _⟩ => v 1
    | ⟨1, _⟩ => v 2
    | ⟨2, _⟩ => v 0
    | ⟨3, _⟩ => v 3 + 1
  invFun v i := match i with
    | ⟨0, _⟩ => v 2
    | ⟨1, _⟩ => v 0
    | ⟨2, _⟩ => v 1
    | ⟨3, _⟩ => v 3 - 1
  left_inv v := by
    funext i; fin_cases i <;> simp
  right_inv v := by
    funext i; fin_cases i <;> simp

/-- The 4-dimensional torsion-free Bieberbach group `G_{A₄} = P ⋊_{C₃} ℤ` with holonomy `A₄`. -/
def BieberbachA4 : Subgroup (Equiv.Perm (Fin 4 → ℤ)) :=
  Subgroup.closure ({a4GenA, a4GenB, a4GenC} : Set (Equiv.Perm (Fin 4 → ℤ)))

/-- The restricted direct sum `⨁_{ℤ} P` realized as finitely supported functions
`ℤ → PromislowGroup`. -/
def PromislowFinsupp : Subgroup (ℤ → PromislowGroup) where
  carrier := { f | { i : ℤ | f i ≠ 1 }.Finite }
  mul_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun i hi ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  one_mem' := by simp
  inv_mem' {f} hf := by
    simpa [Set.mem_ofPred_eq] using hf

/-- The shift automorphism `k ↦ (f ↦ (i ↦ f (i - k)))` of `Multiplicative ℤ` on
`PromislowFinsupp`. -/
def promislowShiftAction : Multiplicative ℤ →* MulAut PromislowFinsupp where
  toFun k :=
    { toFun := fun f ↦
        ⟨fun i ↦ f.1 (i - Multiplicative.toAdd k), by
          change { i : ℤ | f.1 (i - Multiplicative.toAdd k) ≠ 1 }.Finite
          exact f.2.preimage (f := fun i : ℤ ↦ i - Multiplicative.toAdd k)
            ((sub_left_injective (b := Multiplicative.toAdd k)).injOn)⟩
      invFun := fun f ↦
        ⟨fun i ↦ f.1 (i + Multiplicative.toAdd k), by
          change { i : ℤ | f.1 (i + Multiplicative.toAdd k) ≠ 1 }.Finite
          exact f.2.preimage (f := fun i : ℤ ↦ i + Multiplicative.toAdd k)
            ((add_left_injective (Multiplicative.toAdd k)).injOn)⟩
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp
      map_mul' := fun f g ↦ by ext i; rfl }
  map_one' := by ext f i; simp
  map_mul' k₁ k₂ := by
    ext f i
    change f.1 (i - (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂)) =
      f.1 (i - Multiplicative.toAdd k₁ - Multiplicative.toAdd k₂)
    rw [sub_sub]

/-- The restricted wreath product `P ≀ ℤ = (⨁_{ℤ} P) ⋊ ℤ`, a finitely generated torsion-free
solvable group of derived length `3`. -/
abbrev PromislowWreath : Type :=
  SemidirectProduct PromislowFinsupp (Multiplicative ℤ) promislowShiftAction

end KappaLaws
