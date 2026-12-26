module

public import Order.Kappa.Powers
public import Order.Kappa.Statement
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Tactic.Group

/-!
# The restricted wreath product `P ≀ ℤ`: unbounded torsion-free capacity

This file proves the four headline theorems for `PromislowWreath = (⨁_{ℤ} P) ⋊ ℤ`:

* `Kappa.promislowWreath_torsionFree`: `PromislowWreath` is torsion-free.
* `Kappa.promislowWreath_fg`: `PromislowWreath` is finitely generated (by 3 elements: the two
  generators of the `0`-th copy of `PromislowGroup` together with the shift `+1`).
* `Kappa.collisionCapacity_promislowWreath`: `collisionCapacity PromislowWreath = ⊤`, since
  `Fin n → PromislowGroup` embeds into the base `PromislowFinsupp` for every `n : ℕ`.
* `Kappa.not_virtually_diffuse_promislowWreath`: `PromislowWreath` has no finite-index diffuse
  subgroup, giving a direct capacity obstruction to virtual diffuseness.
-/

@[expose] public section

namespace Kappa

open Collision KappaLaws

namespace Wreath

/-- Single-coordinate element in `PromislowFinsupp`, supported at `{k}` with value `p`. -/
def single (k : ℤ) (p : PromislowGroup) : PromislowFinsupp :=
  ⟨fun i ↦ if i = k then p else 1,
    (Set.finite_singleton k).subset fun i hi ↦ by
      simp only [Set.mem_ofPred_eq] at hi
      by_cases hik : i = k
      · exact hik
      · simp only [hik, ↓reduceIte] at hi
        exact absurd rfl hi⟩

lemma single_one (k : ℤ) : single k 1 = 1 := by
  apply Subtype.ext; funext i
  change (if i = k then (1 : PromislowGroup) else 1) = 1
  split_ifs <;> rfl

lemma single_mul (k : ℤ) (p q : PromislowGroup) :
    single k (p * q) = single k p * single k q := by
  apply Subtype.ext; funext i
  change (if i = k then p * q else 1) = (if i = k then p else 1) * (if i = k then q else 1)
  by_cases h : i = k <;> simp [h]

lemma single_inv (k : ℤ) (p : PromislowGroup) :
    single k p⁻¹ = (single k p)⁻¹ := by
  apply Subtype.ext; funext i
  change (if i = k then p⁻¹ else 1) = (if i = k then p else 1)⁻¹
  by_cases h : i = k <;> simp [h]

lemma shift_single_zero (k : ℤ) (p : PromislowGroup) :
    promislowShiftAction (Multiplicative.ofAdd k) (single 0 p) = single k p := by
  apply Subtype.ext; funext i
  change (if i - k = 0 then p else 1) = (if i = k then p else 1)
  by_cases h : i = k
  · subst h; simp
  · have h' : i - k ≠ 0 := sub_ne_zero.mpr h
    simp [h, h']

lemma conj_inl_single_zero (k : ℤ) (p : PromislowGroup) :
    (SemidirectProduct.inr (Multiplicative.ofAdd k) : PromislowWreath) *
      SemidirectProduct.inl (single 0 p) *
      (SemidirectProduct.inr (Multiplicative.ofAdd k))⁻¹ =
      SemidirectProduct.inl (single k p) := by
  apply SemidirectProduct.ext
  · simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, shift_single_zero]
  · simp [SemidirectProduct.mul_right]

/-- Embedding `(Fin n → PromislowGroup) →* PromislowWreath` placing the `n` factors at
coordinates `0, 1, ..., n - 1` of the base `PromislowFinsupp`. -/
def powEmb (n : ℕ) : (Fin n → PromislowGroup) →* PromislowWreath where
  toFun v :=
    SemidirectProduct.inl
      ⟨fun i ↦ if h : 0 ≤ i ∧ i < (n : ℤ) then v ⟨i.toNat, by omega⟩ else 1,
        ((Finset.range n).image (fun k : ℕ ↦ (k : ℤ))).finite_toSet.subset fun i hi ↦ by
          simp only [Set.mem_ofPred_eq] at hi
          by_contra hnot
          have hcond : ¬ (0 ≤ i ∧ i < (n : ℤ)) := by
            rintro ⟨h0, hlt⟩
            apply hnot
            simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
            exact ⟨i.toNat, by omega, Int.toNat_of_nonneg h0⟩
          simp [hcond] at hi⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Subtype.ext; funext i
      change (if h : 0 ≤ i ∧ i < (n : ℤ) then (1 : PromislowGroup) else 1) = 1
      split_ifs <;> rfl
    · rfl
  map_mul' v₁ v₂ := by
    rw [← map_mul]
    apply SemidirectProduct.ext
    · apply Subtype.ext; funext i
      change (if h : 0 ≤ i ∧ i < (n : ℤ) then v₁ ⟨i.toNat, by omega⟩ * v₂ ⟨i.toNat, by omega⟩
        else 1) =
        (if h : 0 ≤ i ∧ i < (n : ℤ) then v₁ ⟨i.toNat, by omega⟩ else 1) *
        (if h : 0 ≤ i ∧ i < (n : ℤ) then v₂ ⟨i.toNat, by omega⟩ else 1)
      by_cases h : 0 ≤ i ∧ i < (n : ℤ) <;> simp [h]
    · rfl

lemma powEmb_injective (n : ℕ) : Function.Injective (powEmb n) := by
  intro v₁ v₂ h
  funext j
  have hleft := congrFun (congrArg (fun x : PromislowWreath ↦ x.left.1) h) (j.val : ℤ)
  have hj : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨Int.natCast_nonneg _, by omega⟩
  simpa [powEmb, hj] using hleft

end Wreath

open Wreath

/-- `PromislowWreath` is torsion-free. -/
theorem promislowWreath_torsionFree : IsMulTorsionFree PromislowWreath where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : PromislowWreath := a * b⁻¹
    have hgn : g ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hright : g.right = 1 := by
      have hr : SemidirectProduct.rightHom g ^ n = 1 := by
        rw [← map_pow, hgn, map_one]
      have hadd : (n : ℤ) * Multiplicative.toAdd g.right = 0 := by
        have := congrArg Multiplicative.toAdd hr
        simpa [toAdd_pow] using this
      have h0 : Multiplicative.toAdd g.right = 0 :=
        (mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr hn)
      exact Multiplicative.toAdd.injective (by simpa using h0)
    have hginl : g = SemidirectProduct.inl g.left := by
      ext
      · rfl
      · exact hright
    have hln : g.left ^ n = 1 := by
      have hinj : Function.Injective (SemidirectProduct.inl (N := PromislowFinsupp)
          (G := Multiplicative ℤ) (φ := promislowShiftAction)) := SemidirectProduct.inl_injective
      apply hinj
      rw [map_pow, ← hginl, hgn, map_one]
    have hl1 : g.left = 1 := by
      have : IsMulTorsionFree PromislowGroup := promislow_torsionFree
      apply Subtype.ext; funext i
      have hi : g.left.1 i ^ n = 1 ^ n := by
        have := congrFun (congrArg Subtype.val hln) i
        simpa using this
      exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (Commute.one_right _) hi
    have hg1 : g = 1 := by
      apply SemidirectProduct.ext
      · exact hl1
      · exact hright
    exact mul_inv_eq_one.mp hg1

/-- `PromislowWreath` is finitely generated. -/
theorem promislowWreath_fg : Group.FG PromislowWreath := by
  classical
  let gA : PromislowWreath := SemidirectProduct.inl (single 0 pA)
  let gB : PromislowWreath := SemidirectProduct.inl (single 0 pB)
  let gT : PromislowWreath := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let S : Finset PromislowWreath := {gA, gB, gT}
  let S' : Finset PromislowWreath := {1, gA, gA⁻¹, gB, gB⁻¹, gT, gT⁻¹}
  let K : Subgroup PromislowWreath := Subgroup.closure (S : Set PromislowWreath)
  have hgA : gA ∈ K := Subgroup.subset_closure (by simp [S])
  have hgB : gB ∈ K := Subgroup.subset_closure (by simp [S])
  have hgT : gT ∈ K := Subgroup.subset_closure (by simp [S])
  have hinr : ∀ k : ℤ, SemidirectProduct.inr (Multiplicative.ofAdd k) ∈ K := by
    intro k
    have heq : SemidirectProduct.inr (N := PromislowFinsupp) (φ := promislowShiftAction)
        (Multiplicative.ofAdd k) = gT ^ k := by
      rw [← map_zpow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp [toAdd_zpow]
    rw [heq]
    exact K.zpow_mem hgT k
  have hsingle0 : ∀ p : PromislowGroup, SemidirectProduct.inl (single 0 p) ∈ K := by
    intro p
    induction p using QuotientGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | one =>
        change SemidirectProduct.inl (single 0 1) ∈ K
        rw [single_one, map_one]
        exact K.one_mem
      | of b =>
        cases b
        · exact hgA
        · exact hgB
      | inv_of b =>
        change SemidirectProduct.inl (single 0 (PresentedGroup.of b)⁻¹) ∈ K
        rw [single_inv, map_inv]
        apply K.inv_mem
        cases b
        · exact hgA
        · exact hgB
      | mul w₁ w₂ ih₁ ih₂ =>
        let p₁ : PromislowGroup := QuotientGroup.mk w₁
        let p₂ : PromislowGroup := QuotientGroup.mk w₂
        change SemidirectProduct.inl (single 0 (p₁ * p₂)) ∈ K
        rw [single_mul, map_mul]
        exact K.mul_mem ih₁ ih₂
  have hsingle : ∀ (k : ℤ) (p : PromislowGroup), SemidirectProduct.inl (single k p) ∈ K := by
    intro k p
    rw [← conj_inl_single_zero]
    exact K.mul_mem (K.mul_mem (hinr k) (hsingle0 p)) (K.inv_mem (hinr k))
  have hinl : ∀ f : PromislowFinsupp, SemidirectProduct.inl f ∈ K := by
    intro f
    have hfin : ∀ (F : Finset ℤ) (h : PromislowFinsupp),
        (∀ i : ℤ, h.1 i ≠ 1 → i ∈ F) → SemidirectProduct.inl h ∈ K := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro h hsupp
        have h1 : h = 1 := by
          apply Subtype.ext; funext i
          by_contra hne
          exact Finset.notMem_empty i (hsupp i hne)
        rw [h1, map_one]
        exact K.one_mem
      | @insert a F ha ih =>
        intro h hsupp
        let h' : PromislowFinsupp :=
          ⟨fun i ↦ if i = a then 1 else h.1 i,
            F.finite_toSet.subset fun i hi ↦ by
              simp only [Set.mem_ofPred_eq] at hi
              by_cases hia : i = a
              · simp [hia] at hi
              · simp only [hia, ↓reduceIte] at hi
                exact Finset.mem_coe.mpr ((Finset.mem_insert.mp (hsupp i hi)).resolve_left hia)⟩
        have hsplit : h = single a (h.1 a) * h' := by
          apply Subtype.ext; funext i
          change h.1 i = (if i = a then h.1 a else 1) * (if i = a then 1 else h.1 i)
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        have hh' : SemidirectProduct.inl h' ∈ K := ih h' fun i hi ↦ by
          by_cases hia : i = a
          · simp [h', hia] at hi
          · simp only [h', hia, ↓reduceIte] at hi
            exact (Finset.mem_insert.mp (hsupp i hi)).resolve_left hia
        rw [hsplit, map_mul]
        exact K.mul_mem (hsingle a (h.1 a)) hh'
    exact hfin f.2.toFinset f fun i hi ↦ f.2.mem_toFinset.mpr hi
  have hK_all : ∀ g : PromislowWreath, g ∈ K := by
    intro g
    have hdecomp : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext
      · simp
      · simp
    rw [hdecomp]
    simpa using K.mul_mem (hinl g.left) (hinr (Multiplicative.toAdd g.right))
  refine ⟨⟨S', ?_⟩⟩
  let C : Subsemigroup PromislowWreath := Subsemigroup.closure (S' : Set PromislowWreath)
  have hK_sub : ∀ x ∈ K, x ∈ C ∧ x⁻¹ ∈ C := by
    intro x hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, S] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨Subsemigroup.subset_closure (by simp [S']),
          Subsemigroup.subset_closure (by simp [S'])⟩
      · exact ⟨Subsemigroup.subset_closure (by simp [S']),
          Subsemigroup.subset_closure (by simp [S'])⟩
      · exact ⟨Subsemigroup.subset_closure (by simp [S']),
          Subsemigroup.subset_closure (by simp [S'])⟩
    · exact ⟨Subsemigroup.subset_closure (by simp [S']), by
        rw [inv_one]; exact Subsemigroup.subset_closure (by simp [S'])⟩
    · intro u v _ _ hu hv
      exact ⟨C.mul_mem hu.1 hv.1, by rw [mul_inv_rev]; exact C.mul_mem hv.2 hu.2⟩
    · intro u _ hu
      exact ⟨hu.2, by rw [inv_inv]; exact hu.1⟩
  rw [eq_top_iff]
  intro g _
  exact (hK_sub g (hK_all g)).1

/-- **Unbounded torsion-free capacity**: `collisionCapacity PromislowWreath = ⊤`. -/
theorem collisionCapacity_promislowWreath : collisionCapacity PromislowWreath = ⊤ := by
  by_contra hne
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hne
  have hle : ((2 ^ (c + 1) : ℕ) : ℕ∞) ≤ collisionCapacity PromislowWreath := by
    rw [← collisionCapacity_promislow_pow (c + 1)]
    exact collisionCapacity_le_of_injective (powEmb (c + 1)).toMulHom (powEmb_injective (c + 1))
  rw [← hc] at hle
  have hnat : 2 ^ (c + 1) ≤ c := Nat.cast_le.mp hle
  have hlt : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
  omega

/-- **Capacity obstruction to virtual diffuseness**: `PromislowWreath` has no finite-index diffuse
subgroup. -/
theorem not_virtually_diffuse_promislowWreath (H : Subgroup PromislowWreath)
    [H.FiniteIndex] : ¬ Diffuse H := by
  intro hdiff
  have hle := collisionCapacity_le_index_of_diffuse H
  rw [collisionCapacity_promislowWreath] at hle
  exact ENat.natCast_ne_top H.index (top_unique hle)

end Kappa
