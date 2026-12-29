/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.CertCore
public import Order.Hyperbolic3.SatLift.Coverage
public import Order.Hyperbolic3.SatLift.Soundness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Soundness of Sharded `Univ2CertBundle` and `F2CertBundle` Certificates

Connects the Mathlib-free sharded certificate bundles (`SatLift.CertCore.Univ2CertBundle` and
`SatLift.CertCore.F2CertBundle`) directly to group-ring unit triviality in `MonoidAlgebra R G`
via `SatLift.Soundness` and `SatLift.Coverage`, eliminating any semantic gap between the group
presentation and the `BVS`-verified CNF.
-/

@[expose] public section

namespace SatLift.CertSound

open BVS LratBits SatLift.BvsCNF SatLift.CertCore SatLift.Coverage SatLift.Instances
  SatLift.Soundness

/-! ### Section 1: Transfer of projected fibre sums to `Mat2 P` -/

private lemma mat2_mul_eq_iff_hom {P : Nat} [NeZero P] {G : Type*} [Group G]
    (φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ)
    {g₁ g₂ : G} {m₁ m₂ h : Mat2 P}
    (hm₁ : (φ g₁).val = matToMatrix m₁) (hm₂ : (φ g₂).val = matToMatrix m₂)
    (hh : matWf h = true) :
    m₁ * m₂ = h ↔ (φ g₁ * φ g₂).val = matToMatrix h := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  constructor
  · intro heq
    rw [Units.val_mul, hm₁, hm₂, ← matToMatrix_mul, heq]
  · intro heq
    rw [Units.val_mul, hm₁, hm₂, ← matToMatrix_mul] at heq
    exact matToMatrix_inj (matWf_mul hP m₁ m₂) hh heq

private lemma mat2_mul_eq_one_iff_hom {P : Nat} [NeZero P] {G : Type*} [Group G]
    (φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ)
    {g₁ g₂ : G} {m₁ m₂ : Mat2 P}
    (hm₁ : (φ g₁).val = matToMatrix m₁) (hm₂ : (φ g₂).val = matToMatrix m₂) :
    m₁ * m₂ = (1 : Mat2 P) ↔ φ g₁ * φ g₂ = 1 := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  constructor
  · intro heq
    apply Units.ext
    rw [Units.val_mul, hm₁, hm₂, ← matToMatrix_mul, heq, matToMatrix_one]; rfl
  · intro heq
    have hv : (φ g₁ * φ g₂).val = matToMatrix (1 : Mat2 P) := by
      rw [heq, Units.val_one, matToMatrix_one]
    exact (mat2_mul_eq_iff_hom φ hm₁ hm₂ (matWf_one hP)).mpr hv

private lemma clauseTrue_of_mem {a : Nat → Bool} {c : BVS.Clause} {v : Nat} {b : Bool}
    (hmem : (v, b) ∈ c) (hval : a v = b) : ClauseTrue a c := by
  simp only [ClauseTrue, List.any_eq_true]
  exact ⟨(v, b), hmem, by simp [hval]⟩

/-! ### Section 2: `Univ2CertBundle` soundness -/

/-- Main soundness bridge for all `univ2` lifted certificates (Theorems 4–11). -/
theorem univ2_cert_hasTrivialUnits
    {R G : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    {P : Nat} [NeZero P]
    (φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ)
    (W : List G) (elems : List (Mat2 P)) (F : List BVS.Clause)
    (hlen : W.length = elems.length)
    (hmatch : ∀ (i : Nat) (hi : i < W.length),
      (φ (W[i]'hi)).val = matToMatrix (elems[i]'(hlen ▸ hi)))
    (hnodup : (W.map φ).Nodup)
    (hbundle : Univ2CertBundle P elems F)
    (u : (MonoidAlgebra R G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ W)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ W) :
    ∃ (g : G) (r : Rˣ), (u : MonoidAlgebra R G) = MonoidAlgebra.single g (r : R) := by
  classical
  by_contra hnontriv
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set n := elems.length
  let elemT := hbundle.elemT
  let H_n := hbundle.H_n
  let pairT := hbundle.pairT
  let H_p := hbundle.H_p
  let varT := hbundle.varT
  let H_v := hbundle.H_v
  let fibLRT := hbundle.fibLRT
  let fibRLT := hbundle.fibRLT
  let H_f := hbundle.H_f
  let Rmax := hbundle.Rmax
  have helem_get : ∀ (i : Nat) (hi : i < n), elemT.get H_n i = some (elems[i]'hi) :=
    checkElemList_sound hbundle.hElems
  let cA : (i : Nat) → i < n → R := fun i hi => (u : MonoidAlgebra R G).coeff (W[i]'(hlen.symm ▸ hi))
  let cB : (j : Nat) → j < n → R := fun j hj =>
    ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff (W[j]'(hlen.symm ▸ hj))
  let xBit : Nat → Bool := fun i => if hi : i < n then decide (cA i hi ≠ 0) else false
  let yBit : Nat → Bool := fun j => if hj : j < n then decide (cB j hj ≠ 0) else false
  have hxy_zero : ∀ (i j : Nat) (hi : i < n) (hj : j < n),
      (xBit i && yBit j) = false ↔ cA i hi * cB j hj = 0 := by
    intro i j hi hj
    simp only [xBit, yBit, hi, hj, ↓reduceDIte, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      not_not, mul_eq_zero]
  have hxy_true : ∀ (i j : Nat) (hi : i < n) (hj : j < n),
      (xBit i && yBit j) = true ↔ cA i hi * cB j hj ≠ 0 := by
    intro i j hi hj
    simp only [xBit, yBit, hi, hj, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
      mul_ne_zero_iff]
  -- Fibre sums transferred to `Mat2 P`
  obtain ⟨hsumLR_W, hsumRL_W⟩ := projected_fibre_sums φ W W hnodup hnodup u hA hB
  have hsumLR : ∀ (i0 j0 : Fin n),
      let h := elems[i0.1]'i0.isLt * elems[j0.1]'j0.isLt
      (∑ i : Fin n, ∑ j : Fin n,
        if elems[i.1]'i.isLt * elems[j.1]'j.isLt = h then cA i.1 i.isLt * cB j.1 j.isLt else 0) =
      if h = (1 : Mat2 P) then (1 : R) else 0 := by
    intro i0 j0 h
    have hwf : matWf h = true := matWf_mul hP _ _
    let q : (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
      φ (W[i0.1]'(hlen.symm ▸ i0.isLt)) * φ (W[j0.1]'(hlen.symm ▸ j0.isLt))
    have hq_val : q.val = matToMatrix h := by
      rw [Units.val_mul, hmatch i0.1 _, hmatch j0.1 _, ← matToMatrix_mul]
    have hq_one : q = 1 ↔ h = (1 : Mat2 P) :=
      (mat2_mul_eq_one_iff_hom φ (hmatch i0.1 _) (hmatch j0.1 _)).symm
    have hW := hsumLR_W q
    have hite : (if q = 1 then (1 : R) else 0) = if h = (1 : Mat2 P) then 1 else 0 := by
      by_cases hh : h = 1 <;> simp [hh, hq_one]
    rw [hite] at hW
    rw [← hW]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j => ?_
    have hiff : elems[i.1]'i.isLt * elems[j.1]'j.isLt = h ↔
        φ (W[i.1]'(hlen.symm ▸ i.isLt)) * φ (W[j.1]'(hlen.symm ▸ j.isLt)) = q := by
      rw [mat2_mul_eq_iff_hom φ (hmatch i.1 _) (hmatch j.1 _) hwf, ← hq_val, Units.ext_iff]
    simp only [finCongr_apply, Fin.val_cast, cA, cB]
    by_cases heq : elems[i.1]'i.isLt * elems[j.1]'j.isLt = h
    · simp only [heq, hiff.mp heq, ↓reduceIte]
    · have hne' : φ (W[i.1]'(hlen.symm ▸ i.isLt)) * φ (W[j.1]'(hlen.symm ▸ j.isLt)) ≠ q :=
        fun h' => heq (hiff.mpr h')
      simp only [heq, hne', ↓reduceIte]
  have hsumRL : ∀ (i0 j0 : Fin n),
      let h := elems[j0.1]'j0.isLt * elems[i0.1]'i0.isLt
      (∑ i : Fin n, ∑ j : Fin n,
        if elems[j.1]'j.isLt * elems[i.1]'i.isLt = h then cB j.1 j.isLt * cA i.1 i.isLt else 0) =
      if h = (1 : Mat2 P) then (1 : R) else 0 := by
    intro i0 j0 h
    have hwf : matWf h = true := matWf_mul hP _ _
    let q : (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
      φ (W[j0.1]'(hlen.symm ▸ j0.isLt)) * φ (W[i0.1]'(hlen.symm ▸ i0.isLt))
    have hq_val : q.val = matToMatrix h := by
      rw [Units.val_mul, hmatch j0.1 _, hmatch i0.1 _, ← matToMatrix_mul]
    have hq_one : q = 1 ↔ h = (1 : Mat2 P) :=
      (mat2_mul_eq_one_iff_hom φ (hmatch j0.1 _) (hmatch i0.1 _)).symm
    have hW := hsumRL_W q
    have hite : (if q = 1 then (1 : R) else 0) = if h = (1 : Mat2 P) then 1 else 0 := by
      by_cases hh : h = 1 <;> simp [hh, hq_one]
    rw [hite] at hW
    rw [← hW]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j => ?_
    have hiff : elems[j.1]'j.isLt * elems[i.1]'i.isLt = h ↔
        φ (W[j.1]'(hlen.symm ▸ j.isLt)) * φ (W[i.1]'(hlen.symm ▸ i.isLt)) = q := by
      rw [mat2_mul_eq_iff_hom φ (hmatch j.1 _) (hmatch i.1 _) hwf, ← hq_val, Units.ext_iff]
    simp only [finCongr_apply, Fin.val_cast, cA, cB]
    by_cases heq : elems[j.1]'j.isLt * elems[i.1]'i.isLt = h
    · simp only [heq, hiff.mp heq, ↓reduceIte]
    · have hne' : φ (W[j.1]'(hlen.symm ▸ j.isLt)) * φ (W[i.1]'(hlen.symm ▸ i.isLt)) ≠ q :=
        fun h' => heq (hiff.mpr h')
      simp only [heq, hne', ↓reduceIte]
  -- Also fibre sums specifically for `h = 1`
  have hsumLR_one :
      (∑ i : Fin n, ∑ j : Fin n,
        if elems[i.1]'i.isLt * elems[j.1]'j.isLt = (1 : Mat2 P) then
          cA i.1 i.isLt * cB j.1 j.isLt else 0) = (1 : R) := by
    have hW := hsumLR_W 1
    simp only [↓reduceIte] at hW
    rw [← hW]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j => ?_
    have hiff := mat2_mul_eq_one_iff_hom φ (hmatch i.1 (hlen.symm ▸ i.isLt))
      (hmatch j.1 (hlen.symm ▸ j.isLt))
    simp only [finCongr_apply, Fin.val_cast, cA, cB]
    by_cases heq : elems[i.1]'i.isLt * elems[j.1]'j.isLt = 1
    · simp only [heq, hiff.mp heq, ↓reduceIte]
    · have hne' : φ (W[i.1]'(hlen.symm ▸ i.isLt)) * φ (W[j.1]'(hlen.symm ▸ j.isLt)) ≠ 1 :=
        fun h' => heq (hiff.mpr h')
      simp only [heq, hne', ↓reduceIte]
  have hsumRL_one :
      (∑ i : Fin n, ∑ j : Fin n,
        if elems[j.1]'j.isLt * elems[i.1]'i.isLt = (1 : Mat2 P) then
          cB j.1 j.isLt * cA i.1 i.isLt else 0) = (1 : R) := by
    have hW := hsumRL_W 1
    simp only [↓reduceIte] at hW
    rw [← hW]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j => ?_
    have hiff := mat2_mul_eq_one_iff_hom φ (hmatch j.1 (hlen.symm ▸ j.isLt))
      (hmatch i.1 (hlen.symm ▸ i.isLt))
    simp only [finCongr_apply, Fin.val_cast, cA, cB]
    by_cases heq : elems[j.1]'j.isLt * elems[i.1]'i.isLt = 1
    · simp only [heq, hiff.mp heq, ↓reduceIte]
    · have hne' : φ (W[j.1]'(hlen.symm ▸ j.isLt)) * φ (W[i.1]'(hlen.symm ▸ i.isLt)) ≠ 1 :=
        fun h' => heq (hiff.mpr h')
      simp only [heq, hne', ↓reduceIte]
  -- Peeling soundness by strong induction on `r`
  have hpeel_sound : ∀ r : Nat, r < Rmax →
      ∀ (i j : Nat) (hi : i < n) (hj : j < n) (tag : Nat),
        pairT.get H_p (i * n + j) = some (r, tag) → cA i hi * cB j hj = 0 := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr i j hi hj tag hp
      obtain ⟨gi, gj, rank, tag', fidLR, fidRL, eLR, eRL, hgi, hgj, hp',
        hfLR, hkLR, hfRL, hkRL, hlt_case, _, hdomLR, hdomRL⟩ :=
        hbundle.hRows i j (Nat.zero_le i) hi hj
      rw [helem_get i hi] at hgi; cases hgi
      rw [helem_get j hj] at hgj; cases hgj
      rw [hp] at hp'; cases hp'
      rcases hlt_case hr with ⟨_, hne1, heqLR⟩ | ⟨_, hne1, heqRL⟩
      · -- Peeled via LR fibre `elems[i] * elems[j]`
        have hsum := hsumLR ⟨i, hi⟩ ⟨j, hj⟩
        simp only [hne1, ↓reduceIte] at hsum
        have hsingle : (∑ i' : Fin n, ∑ j' : Fin n,
            if elems[i'.1]'i'.isLt * elems[j'.1]'j'.isLt = elems[i]'hi * elems[j]'hj then
              cA i'.1 i'.isLt * cB j'.1 j'.isLt else 0) = cA i hi * cB j hj := by
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp only [↓reduceIte]
            · intro j' _ hjne
              split_ifs with hprod
              · obtain ⟨gi', gj', rank', tag'', fidLR', _, eLR', _, hgi', hgj', hp'',
                  hfLR', hkLR', _, _, _, _, hdomLR', _⟩ :=
                  hbundle.hRows i j'.1 (Nat.zero_le i) hi j'.isLt
                rw [helem_get i hi] at hgi'; cases hgi'
                rw [helem_get j'.1 j'.isLt] at hgj'; cases hgj'
                have heLR_eq : eLR' = eLR :=
                  VTree.checkSorted_inj Univ2Fib.key fibLRT hbundle.hSortLR H_f fidLR' fidLR
                    eLR' eLR hfLR' hfLR (hkLR'.trans (hprod.trans hkLR.symm))
                have hdom := hdomLR' r i j (by rw [heLR_eq, heqLR, ← hprod])
                rcases hdom with ⟨_, hjeq⟩ | hrlt
                · exact absurd (Fin.ext hjeq) hjne
                · exact ih rank' hrlt (Nat.lt_trans hrlt hr) i j'.1 hi j'.isLt tag'' hp''
              · rfl
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro i' _ hine
            apply Finset.sum_eq_zero; intro j' _
            split_ifs with hprod
            · obtain ⟨gi', gj', rank', tag'', fidLR', _, eLR', _, hgi', hgj', hp'',
                hfLR', hkLR', _, _, _, _, hdomLR', _⟩ :=
                hbundle.hRows i'.1 j'.1 (Nat.zero_le i'.1) i'.isLt j'.isLt
              rw [helem_get i'.1 i'.isLt] at hgi'; cases hgi'
              rw [helem_get j'.1 j'.isLt] at hgj'; cases hgj'
              have heLR_eq : eLR' = eLR :=
                VTree.checkSorted_inj Univ2Fib.key fibLRT hbundle.hSortLR H_f fidLR' fidLR
                  eLR' eLR hfLR' hfLR (hkLR'.trans (hprod.trans hkLR.symm))
              have hdom := hdomLR' r i j (by rw [heLR_eq, heqLR, ← hprod])
              rcases hdom with ⟨hieq, _⟩ | hrlt
              · exact absurd (Fin.ext hieq) hine
              · exact ih rank' hrlt (Nat.lt_trans hrlt hr) i'.1 j'.1 i'.isLt j'.isLt tag'' hp''
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [← hsingle, hsum]
      · -- Peeled via RL fibre `elems[j] * elems[i]`
        have hsum := hsumRL ⟨i, hi⟩ ⟨j, hj⟩
        simp only [hne1, ↓reduceIte] at hsum
        have hsingle : (∑ i' : Fin n, ∑ j' : Fin n,
            if elems[j'.1]'j'.isLt * elems[i'.1]'i'.isLt = elems[j]'hj * elems[i]'hi then
              cB j'.1 j'.isLt * cA i'.1 i'.isLt else 0) = cB j hj * cA i hi := by
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp only [↓reduceIte]
            · intro j' _ hjne
              split_ifs with hprod
              · obtain ⟨gi', gj', rank', tag'', _, fidRL', _, eRL', hgi', hgj', hp'',
                  _, _, hfRL', hkRL', _, _, _, hdomRL'⟩ :=
                  hbundle.hRows i j'.1 (Nat.zero_le i) hi j'.isLt
                rw [helem_get i hi] at hgi'; cases hgi'
                rw [helem_get j'.1 j'.isLt] at hgj'; cases hgj'
                have heRL_eq : eRL' = eRL :=
                  VTree.checkSorted_inj Univ2Fib.key fibRLT hbundle.hSortRL H_f fidRL' fidRL
                    eRL' eRL hfRL' hfRL (hkRL'.trans (hprod.trans hkRL.symm))
                have hdom := hdomRL' r i j (by rw [heRL_eq, heqRL, ← hprod])
                rcases hdom with ⟨_, hjeq⟩ | hrlt
                · exact absurd (Fin.ext hjeq) hjne
                · have hz := ih rank' hrlt (Nat.lt_trans hrlt hr) i j'.1 hi j'.isLt tag'' hp''
                  rcases mul_eq_zero.mp hz with h0 | h0 <;> simp [h0]
              · rfl
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro i' _ hine
            apply Finset.sum_eq_zero; intro j' _
            split_ifs with hprod
            · obtain ⟨gi', gj', rank', tag'', _, fidRL', _, eRL', hgi', hgj', hp'',
                _, _, hfRL', hkRL', _, _, _, hdomRL'⟩ :=
                hbundle.hRows i'.1 j'.1 (Nat.zero_le i'.1) i'.isLt j'.isLt
              rw [helem_get i'.1 i'.isLt] at hgi'; cases hgi'
              rw [helem_get j'.1 j'.isLt] at hgj'; cases hgj'
              have heRL_eq : eRL' = eRL :=
                VTree.checkSorted_inj Univ2Fib.key fibRLT hbundle.hSortRL H_f fidRL' fidRL
                  eRL' eRL hfRL' hfRL (hkRL'.trans (hprod.trans hkRL.symm))
              have hdom := hdomRL' r i j (by rw [heRL_eq, heqRL, ← hprod])
              rcases hdom with ⟨hieq, _⟩ | hrlt
              · exact absurd (Fin.ext hieq) hine
              · have hz := ih rank' hrlt (Nat.lt_trans hrlt hr) i'.1 j'.1 i'.isLt j'.isLt tag'' hp''
                rcases mul_eq_zero.mp hz with h0 | h0 <;> simp [h0]
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsingle] at hsum
        rcases mul_eq_zero.mp hsum with h0 | h0 <;> simp [h0]
  -- Define the satisfying assignment `a : Nat → Bool`
  let a : Nat → Bool := fun v =>
    if v < n then xBit v
    else if v < 2 * n then yBit (v - n)
    else
      match varT.get H_v v with
      | some (i, j) => xBit i && yBit j
      | none => false
  have ha_x : ∀ i < n, a i = xBit i := fun i hi => by simp [a, hi]
  have ha_y : ∀ j < n, a (n + j) = yBit j := fun j hj => by
    have h1 : ¬ (n + j < n) := by omega
    have h2 : n + j < 2 * n := by omega
    simp [a, h1, h2]
  have ha_v : ∀ v i j, 2 * n ≤ v → varT.get H_v v = some (i, j) →
      a v = (xBit i && yBit j) := by
    intro v i j hv hget
    have h1 : ¬ (v < n) := by omega
    have h2 : ¬ (v < 2 * n) := by omega
    simp [a, h1, h2, hget]
  -- Two distinct indices in `supp u` and `supp u⁻¹`
  obtain ⟨⟨g₁, g₂, hgne, hg₁, hg₂⟩, ⟨h₁, h₂, hhne, hh₁, hh₂⟩⟩ :=
    nontrivial_unit_two_elems u hnontriv
  obtain ⟨ix₁, hix₁⟩ := List.mem_iff_get.mp (hA g₁ hg₁)
  obtain ⟨ix₂, hix₂⟩ := List.mem_iff_get.mp (hA g₂ hg₂)
  obtain ⟨iy₁, hiy₁⟩ := List.mem_iff_get.mp (hB h₁ hh₁)
  obtain ⟨iy₂, hiy₂⟩ := List.mem_iff_get.mp (hB h₂ hh₂)
  have hix_ne : ix₁.1 ≠ ix₂.1 := fun heq => hgne (by rw [← hix₁, ← hix₂]; congr 1; exact Fin.ext heq)
  have hiy_ne : iy₁.1 ≠ iy₂.1 := fun heq => hhne (by rw [← hiy₁, ← hiy₂]; congr 1; exact Fin.ext heq)
  have hix₁n : ix₁.1 < n := hlen ▸ ix₁.isLt
  have hix₂n : ix₂.1 < n := hlen ▸ ix₂.isLt
  have hiy₁n : iy₁.1 < n := hlen ▸ iy₁.isLt
  have hiy₂n : iy₂.1 < n := hlen ▸ iy₂.isLt
  have hax₁ : a ix₁.1 = true := by
    rw [ha_x ix₁.1 hix₁n]
    simp only [xBit, hix₁n, ↓reduceDIte, decide_eq_true_eq, cA]
    have hW : W[ix₁.1] = g₁ := hix₁
    rw [hW]; exact Finsupp.mem_support_iff.mp hg₁
  have hax₂ : a ix₂.1 = true := by
    rw [ha_x ix₂.1 hix₂n]
    simp only [xBit, hix₂n, ↓reduceDIte, decide_eq_true_eq, cA]
    have hW : W[ix₂.1] = g₂ := hix₂
    rw [hW]; exact Finsupp.mem_support_iff.mp hg₂
  have hay₁ : a (n + iy₁.1) = true := by
    rw [ha_y iy₁.1 hiy₁n]
    simp only [yBit, hiy₁n, ↓reduceDIte, decide_eq_true_eq, cB]
    have hW : W[iy₁.1] = h₁ := hiy₁
    rw [hW]; exact Finsupp.mem_support_iff.mp hh₁
  have hay₂ : a (n + iy₂.1) = true := by
    rw [ha_y iy₂.1 hiy₂n]
    simp only [yBit, hiy₂n, ↓reduceDIte, decide_eq_true_eq, cB]
    have hW : W[iy₂.1] = h₂ := hiy₂
    rw [hW]; exact Finsupp.mem_support_iff.mp hh₂
  -- Prove `CnfSat a F` by verifying every valid clause!
  apply hbundle.hUnsat a
  intro c hc
  obtain ⟨hint, hchk⟩ := hbundle.hSegs c hc
  change checkUniv2Clause elemT H_n pairT H_p varT H_v fibLRT fibRLT H_f n Rmax c hint = true at hchk
  cases hint with
  | cardXAll =>
    simp only [checkUniv2Clause, checkAllPosRange, beq_iff_eq] at hchk
    rw [hchk]
    exact clauseTrue_of_mem
      (List.mem_map.mpr ⟨ix₁.1, List.mem_range.mpr hix₁n, by simp⟩) hax₁
  | cardXOne k =>
    simp only [checkUniv2Clause, checkCardOne, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    rw [hchk.2]
    by_cases hk : ix₁.1 = k
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨ix₂.1, List.mem_filter.mpr ⟨List.mem_range.mpr hix₂n, by
          simp [bne_iff_ne]; omega⟩, by simp⟩)) hax₂
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨ix₁.1, List.mem_filter.mpr ⟨List.mem_range.mpr hix₁n, by
          simp [bne_iff_ne, hk]⟩, by simp⟩)) hax₁
  | cardYAll =>
    simp only [checkUniv2Clause, checkAllPosRange, beq_iff_eq] at hchk
    rw [hchk]
    exact clauseTrue_of_mem
      (List.mem_map.mpr ⟨iy₁.1, List.mem_range.mpr hiy₁n, rfl⟩) hay₁
  | cardYOne k =>
    simp only [checkUniv2Clause, checkCardOne, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    rw [hchk.2]
    by_cases hk : iy₁.1 = k
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨iy₂.1, List.mem_filter.mpr ⟨List.mem_range.mpr hiy₂n, by
          simp [bne_iff_ne]; omega⟩, rfl⟩)) hay₂
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨iy₁.1, List.mem_filter.mpr ⟨List.mem_range.mpr hiy₁n, by
          simp [bne_iff_ne, hk]⟩, rfl⟩)) hay₁
  | peeled i j =>
    dsimp only [checkUniv2Clause] at hchk
    cases hp : pairT.get H_p (i * n + j) with
    | none => rw [hp] at hchk; simp at hchk
    | some rt =>
      rcases rt with ⟨r, tag⟩
      rw [hp] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hi, hj⟩, rfl⟩, hrlt⟩ := hchk
      have hz := hpeel_sound r hrlt i j hi hj tag hp
      have hfalse := (hxy_zero i j hi hj).mpr hz
      rcases Bool.and_eq_false_iff.mp hfalse with hx0 | hy0
      · exact clauseTrue_of_mem (v := i) (b := false) (by simp) (by rw [ha_x i hi, hx0])
      · exact clauseTrue_of_mem (v := n + j) (b := false) (by simp) (by rw [ha_y j hj, hy0])
  | tseitin v =>
    dsimp only [checkUniv2Clause] at hchk
    cases hvt : varT.get H_v v with
    | none => rw [hvt] at hchk; simp at hchk
    | some p =>
      rcases p with ⟨i, j⟩
      rw [hvt] at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨h2n, ⟨hi, hj⟩, hcl⟩ := hchk
      have hav := ha_v v i j h2n hvt
      rcases hcl with (rfl | rfl) | rfl
      · cases hxi : xBit i <;> cases hyj : yBit j <;>
          (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
           rw [ha_x i hi, ha_y j hj, hav, hxi, hyj]; decide)
      · cases hxi : xBit i <;> cases hyj : yBit j <;>
          (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
           rw [ha_x i hi, hav, hxi, hyj]; decide)
      · cases hxi : xBit i <;> cases hyj : yBit j <;>
          (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
           rw [ha_y j hj, hav, hxi, hyj]; decide)
  | idFib isLR fid =>
    dsimp only [checkUniv2Clause] at hchk
    cases isLR
    · -- RL identity fibre
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases hfib : fibRLT.get H_f fid with
      | none => rw [hfib] at hchk; cases hchk
      | some e =>
        rw [hfib] at hchk
        cases e with
        | peeled _ _ _ _ => cases hchk
        | surv h vars =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨rfl, rfl⟩ := hchk
          have hex : ∃ i j : Fin n, elems[j.1]'j.isLt * elems[i.1]'i.isLt = (1 : Mat2 P) ∧
              cB j.1 j.isLt * cA i.1 i.isLt ≠ 0 := by
            by_contra hnone; push Not at hnone
            have hz : (∑ i : Fin n, ∑ j : Fin n,
                if elems[j.1]'j.isLt * elems[i.1]'i.isLt = 1 then
                  cB j.1 j.isLt * cA i.1 i.isLt else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i _
              apply Finset.sum_eq_zero; intro j _
              split_ifs with heq
              · exact hnone i j heq
              · rfl
            rw [hz] at hsumRL_one; exact zero_ne_one hsumRL_one
          obtain ⟨i, j, hprod, hne0⟩ := hex
          have hne0_ab : cA i.1 i.isLt * cB j.1 j.isLt ≠ 0 :=
            mul_ne_zero (right_ne_zero_of_mul hne0) (left_ne_zero_of_mul hne0)
          obtain ⟨gi, gj, rank, tag, _, fidRL', _, eRL', hgi, hgj, hp, _, _, hfRL', hkRL',
            _, hge_case, _, _⟩ := hbundle.hRows i.1 j.1 (Nat.zero_le _) i.isLt j.isLt
          rw [helem_get i.1 i.isLt] at hgi; cases hgi
          rw [helem_get j.1 j.isLt] at hgj; cases hgj
          have hnlt : ¬ (rank < Rmax) := fun hlt =>
            hne0_ab (hpeel_sound rank hlt i.1 j.1 i.isLt j.isLt tag hp)
          obtain ⟨_, h2n, hvt, _, ⟨varsRL, heqRL, htag_mem⟩⟩ := hge_case hnlt
          have he_eq : eRL' = Univ2Fib.surv (1 : Mat2 P) vars :=
            VTree.checkSorted_inj Univ2Fib.key fibRLT hbundle.hSortRL H_f fidRL' fid
              eRL' _ hfRL' hfib (hkRL'.trans hprod)
          rw [heqRL] at he_eq
          have hvars_eq : varsRL = vars := (Univ2Fib.surv.inj he_eq).2
          rw [hvars_eq] at htag_mem
          exact clauseTrue_of_mem (List.mem_map.mpr ⟨tag, htag_mem, rfl⟩)
            (by rw [ha_v tag i.1 j.1 h2n hvt]; exact (hxy_true i.1 j.1 i.isLt j.isLt).mpr hne0_ab)
    · -- LR identity fibre
      simp only [↓reduceIte] at hchk
      cases hfib : fibLRT.get H_f fid with
      | none => rw [hfib] at hchk; cases hchk
      | some e =>
        rw [hfib] at hchk
        cases e with
        | peeled _ _ _ _ => cases hchk
        | surv h vars =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨rfl, rfl⟩ := hchk
          have hex : ∃ i j : Fin n, elems[i.1]'i.isLt * elems[j.1]'j.isLt = (1 : Mat2 P) ∧
              cA i.1 i.isLt * cB j.1 j.isLt ≠ 0 := by
            by_contra hnone; push Not at hnone
            have hz : (∑ i : Fin n, ∑ j : Fin n,
                if elems[i.1]'i.isLt * elems[j.1]'j.isLt = 1 then
                  cA i.1 i.isLt * cB j.1 j.isLt else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i _
              apply Finset.sum_eq_zero; intro j _
              split_ifs with heq
              · exact hnone i j heq
              · rfl
            rw [hz] at hsumLR_one; exact zero_ne_one hsumLR_one
          obtain ⟨i, j, hprod, hne0⟩ := hex
          obtain ⟨gi, gj, rank, tag, fidLR', _, eLR', _, hgi, hgj, hp, hfLR', hkLR', _, _,
            _, hge_case, _, _⟩ := hbundle.hRows i.1 j.1 (Nat.zero_le _) i.isLt j.isLt
          rw [helem_get i.1 i.isLt] at hgi; cases hgi
          rw [helem_get j.1 j.isLt] at hgj; cases hgj
          have hnlt : ¬ (rank < Rmax) := fun hlt =>
            hne0 (hpeel_sound rank hlt i.1 j.1 i.isLt j.isLt tag hp)
          obtain ⟨_, h2n, hvt, ⟨varsLR, heqLR, htag_mem⟩, _⟩ := hge_case hnlt
          have he_eq : eLR' = Univ2Fib.surv (1 : Mat2 P) vars :=
            VTree.checkSorted_inj Univ2Fib.key fibLRT hbundle.hSortLR H_f fidLR' fid
              eLR' _ hfLR' hfib (hkLR'.trans hprod)
          rw [heqLR] at he_eq
          have hvars_eq : varsLR = vars := (Univ2Fib.surv.inj he_eq).2
          rw [hvars_eq] at htag_mem
          exact clauseTrue_of_mem (List.mem_map.mpr ⟨tag, htag_mem, rfl⟩)
            (by rw [ha_v tag i.1 j.1 h2n hvt]; exact (hxy_true i.1 j.1 i.isLt j.isLt).mpr hne0)
  | nonIdFib isLR fid vNeg =>
    dsimp only [checkUniv2Clause] at hchk
    cases isLR
    · -- RL non-identity fibre
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases hfib : fibRLT.get H_f fid with
      | none => rw [hfib] at hchk; cases hchk
      | some e =>
        rw [hfib] at hchk
        cases e with
        | peeled _ _ _ _ => cases hchk
        | surv h vars =>
          cases hvt : varT.get H_v vNeg with
          | none => rw [hvt] at hchk; cases hchk
          | some pN =>
            rcases pN with ⟨iN, jN⟩
            rw [hvt] at hchk
            dsimp only at hchk
            split_ifs at hchk with hcond
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨hne1, h2nN⟩, hiN⟩, hjN⟩ := hcond
              rw [helem_get iN hiN, helem_get jN hjN] at hchk
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              obtain ⟨hprodN, hcl_match⟩ := hchk
              have hmem_neg : (vNeg, false) ∈ c := by
                cases vars with
                | nil => simp at hcl_match; rw [hcl_match]; simp
                | cons v0 r0 =>
                  cases r0 with
                  | nil => simp at hcl_match; rw [hcl_match]; simp
                  | cons v1 r1 =>
                    cases r1 with
                    | nil =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl_match
                      rcases hcl_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                    | cons v2 r2 =>
                      simp only [beq_iff_eq] at hcl_match; rw [hcl_match]; simp
              have hmem_pos : ∀ v ∈ vars, v ≠ vNeg → (v, true) ∈ c := by
                intro v hv hvne
                cases vars with
                | nil => cases hv
                | cons v0 r0 =>
                  cases r0 with
                  | nil =>
                    simp only [beq_iff_eq] at hcl_match; rw [hcl_match]
                    exact List.mem_cons_of_mem _ (List.mem_map.mpr
                      ⟨v, List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvne⟩, rfl⟩)
                  | cons v1 r1 =>
                    cases r1 with
                    | nil =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl_match
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                      rcases hcl_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · rcases hv with rfl | rfl
                        · exact absurd rfl hvne
                        · simp
                      · rcases hv with rfl | rfl
                        · simp
                        · exact absurd rfl hvne
                    | cons v2 r2 =>
                      simp only [beq_iff_eq] at hcl_match; rw [hcl_match]
                      exact List.mem_cons_of_mem _ (List.mem_map.mpr
                        ⟨v, List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvne⟩, rfl⟩)
              cases hvN : a vNeg
              · exact clauseTrue_of_mem hmem_neg hvN
              · rw [ha_v vNeg iN jN h2nN hvt] at hvN
                have hne0_ab := (hxy_true iN jN hiN hjN).mp hvN
                have hne0 : cB jN hjN * cA iN hiN ≠ 0 :=
                  mul_ne_zero (right_ne_zero_of_mul hne0_ab) (left_ne_zero_of_mul hne0_ab)
                have hsum := hsumRL ⟨iN, hiN⟩ ⟨jN, hjN⟩
                rw [hprodN] at hsum
                simp only [hne1, ↓reduceIte] at hsum
                have hex_other : ∃ i' j' : Fin n, (i'.1, j'.1) ≠ (iN, jN) ∧
                    elems[j'.1]'j'.isLt * elems[i'.1]'i'.isLt = h ∧
                    cB j'.1 j'.isLt * cA i'.1 i'.isLt ≠ 0 := by
                  by_contra hnone; push Not at hnone
                  have hsingle : (∑ i' : Fin n, ∑ j' : Fin n,
                      if elems[j'.1]'j'.isLt * elems[i'.1]'i'.isLt = h then
                        cB j'.1 j'.isLt * cA i'.1 i'.isLt else 0) = cB jN hjN * cA iN hiN := by
                    rw [Finset.sum_eq_single ⟨iN, hiN⟩]
                    · rw [Finset.sum_eq_single ⟨jN, hjN⟩]
                      · simp [hprodN]
                      · intro j' _ hjne
                        split_ifs with heq
                        · exact hnone ⟨iN, hiN⟩ j' (fun hp => hjne (Fin.ext (congrArg Prod.snd hp)))
                            heq
                        · rfl
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro i' _ hine
                      apply Finset.sum_eq_zero; intro j' _
                      split_ifs with heq
                      · exact hnone i' j' (fun hp => hine (Fin.ext (congrArg Prod.fst hp))) heq
                      · rfl
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  rw [hsingle] at hsum; exact hne0 hsum
                obtain ⟨i', j', hpne, hprod', hne0'⟩ := hex_other
                have hne0'_ab : cA i'.1 i'.isLt * cB j'.1 j'.isLt ≠ 0 :=
                  mul_ne_zero (right_ne_zero_of_mul hne0') (left_ne_zero_of_mul hne0')
                obtain ⟨gi', gj', rank', tag', _, fidRL', _, eRL', hgi', hgj', hp', _, _, hfRL',
                  hkRL', _, hge_case, _, _⟩ :=
                  hbundle.hRows i'.1 j'.1 (Nat.zero_le _) i'.isLt j'.isLt
                rw [helem_get i'.1 i'.isLt] at hgi'; cases hgi'
                rw [helem_get j'.1 j'.isLt] at hgj'; cases hgj'
                have hnlt' : ¬ (rank' < Rmax) := fun hlt =>
                  hne0'_ab (hpeel_sound rank' hlt i'.1 j'.1 i'.isLt j'.isLt tag' hp')
                obtain ⟨_, h2n', hvt', _, ⟨varsRL, heqRL, htag_mem⟩⟩ := hge_case hnlt'
                have he_eq : eRL' = Univ2Fib.surv h vars :=
                  VTree.checkSorted_inj Univ2Fib.key fibRLT hbundle.hSortRL H_f fidRL' fid
                    eRL' _ hfRL' hfib (hkRL'.trans hprod')
                rw [heqRL] at he_eq
                have hvars_eq : varsRL = vars := (Univ2Fib.surv.inj he_eq).2
                rw [hvars_eq] at htag_mem
                have htne : tag' ≠ vNeg := by
                  intro heq; subst heq; rw [hvt] at hvt'; exact hpne (Option.some.inj hvt'.symm)
                exact clauseTrue_of_mem (hmem_pos tag' htag_mem htne)
                  (by
                    rw [ha_v tag' i'.1 j'.1 h2n' hvt']
                    exact (hxy_true i'.1 j'.1 i'.isLt j'.isLt).mpr hne0'_ab)
    · -- LR non-identity fibre
      simp only [↓reduceIte] at hchk
      cases hfib : fibLRT.get H_f fid with
      | none => rw [hfib] at hchk; cases hchk
      | some e =>
        rw [hfib] at hchk
        cases e with
        | peeled _ _ _ _ => cases hchk
        | surv h vars =>
          cases hvt : varT.get H_v vNeg with
          | none => rw [hvt] at hchk; cases hchk
          | some pN =>
            rcases pN with ⟨iN, jN⟩
            rw [hvt] at hchk
            dsimp only at hchk
            split_ifs at hchk with hcond
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨hne1, h2nN⟩, hiN⟩, hjN⟩ := hcond
              rw [helem_get iN hiN, helem_get jN hjN] at hchk
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              obtain ⟨hprodN, hcl_match⟩ := hchk
              have hmem_neg : (vNeg, false) ∈ c := by
                cases vars with
                | nil => simp at hcl_match; rw [hcl_match]; simp
                | cons v0 r0 =>
                  cases r0 with
                  | nil => simp at hcl_match; rw [hcl_match]; simp
                  | cons v1 r1 =>
                    cases r1 with
                    | nil =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl_match
                      rcases hcl_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                    | cons v2 r2 =>
                      simp only [beq_iff_eq] at hcl_match; rw [hcl_match]; simp
              have hmem_pos : ∀ v ∈ vars, v ≠ vNeg → (v, true) ∈ c := by
                intro v hv hvne
                cases vars with
                | nil => cases hv
                | cons v0 r0 =>
                  cases r0 with
                  | nil =>
                    simp only [beq_iff_eq] at hcl_match; rw [hcl_match]
                    exact List.mem_cons_of_mem _ (List.mem_map.mpr
                      ⟨v, List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvne⟩, rfl⟩)
                  | cons v1 r1 =>
                    cases r1 with
                    | nil =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl_match
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                      rcases hcl_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · rcases hv with rfl | rfl
                        · exact absurd rfl hvne
                        · simp
                      · rcases hv with rfl | rfl
                        · simp
                        · exact absurd rfl hvne
                    | cons v2 r2 =>
                      simp only [beq_iff_eq] at hcl_match; rw [hcl_match]
                      exact List.mem_cons_of_mem _ (List.mem_map.mpr
                        ⟨v, List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvne⟩, rfl⟩)
              cases hvN : a vNeg
              · exact clauseTrue_of_mem hmem_neg hvN
              · rw [ha_v vNeg iN jN h2nN hvt] at hvN
                have hne0 := (hxy_true iN jN hiN hjN).mp hvN
                have hsum := hsumLR ⟨iN, hiN⟩ ⟨jN, hjN⟩
                rw [hprodN] at hsum
                simp only [hne1, ↓reduceIte] at hsum
                have hex_other : ∃ i' j' : Fin n, (i'.1, j'.1) ≠ (iN, jN) ∧
                    elems[i'.1]'i'.isLt * elems[j'.1]'j'.isLt = h ∧
                    cA i'.1 i'.isLt * cB j'.1 j'.isLt ≠ 0 := by
                  by_contra hnone; push Not at hnone
                  have hsingle : (∑ i' : Fin n, ∑ j' : Fin n,
                      if elems[i'.1]'i'.isLt * elems[j'.1]'j'.isLt = h then
                        cA i'.1 i'.isLt * cB j'.1 j'.isLt else 0) = cA iN hiN * cB jN hjN := by
                    rw [Finset.sum_eq_single ⟨iN, hiN⟩]
                    · rw [Finset.sum_eq_single ⟨jN, hjN⟩]
                      · simp [hprodN]
                      · intro j' _ hjne
                        split_ifs with heq
                        · exact hnone ⟨iN, hiN⟩ j' (fun hp => hjne (Fin.ext (congrArg Prod.snd hp)))
                            heq
                        · rfl
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro i' _ hine
                      apply Finset.sum_eq_zero; intro j' _
                      split_ifs with heq
                      · exact hnone i' j' (fun hp => hine (Fin.ext (congrArg Prod.fst hp))) heq
                      · rfl
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  rw [hsingle] at hsum; exact hne0 hsum
                obtain ⟨i', j', hpne, hprod', hne0'⟩ := hex_other
                obtain ⟨gi', gj', rank', tag', fidLR', _, eLR', _, hgi', hgj', hp', hfLR', hkLR',
                  _, _, _, hge_case, _, _⟩ :=
                  hbundle.hRows i'.1 j'.1 (Nat.zero_le _) i'.isLt j'.isLt
                rw [helem_get i'.1 i'.isLt] at hgi'; cases hgi'
                rw [helem_get j'.1 j'.isLt] at hgj'; cases hgj'
                have hnlt' : ¬ (rank' < Rmax) := fun hlt =>
                  hne0' (hpeel_sound rank' hlt i'.1 j'.1 i'.isLt j'.isLt tag' hp')
                obtain ⟨_, h2n', hvt', ⟨varsLR, heqLR, htag_mem⟩, _⟩ := hge_case hnlt'
                have he_eq : eLR' = Univ2Fib.surv h vars :=
                  VTree.checkSorted_inj Univ2Fib.key fibLRT hbundle.hSortLR H_f fidLR' fid
                    eLR' _ hfLR' hfib (hkLR'.trans hprod')
                rw [heqLR] at he_eq
                have hvars_eq : varsLR = vars := (Univ2Fib.surv.inj he_eq).2
                rw [hvars_eq] at htag_mem
                have htne : tag' ≠ vNeg := by
                  intro heq; subst heq; rw [hvt] at hvt'; exact hpne (Option.some.inj hvt'.symm)
                exact clauseTrue_of_mem (hmem_pos tag' htag_mem htne)
                  (by
                    rw [ha_v tag' i'.1 j'.1 h2n' hvt']
                    exact (hxy_true i'.1 j'.1 i'.isLt j'.isLt).mpr hne0')

/-! ### Section 3: `F2CertBundle` soundness -/

private def xorFold (a : Nat → Bool) (vs : List Nat) : Bool :=
  vs.foldl (fun acc v => acc ^^ a v) false

private lemma xorFold_cons (a : Nat → Bool) (v : Nat) (vs : List Nat) :
    xorFold a (v :: vs) = (a v ^^ xorFold a vs) := by
  unfold xorFold
  have hgen : ∀ (xs : List Nat) (b : Bool),
      xs.foldl (fun acc w => acc ^^ a w) b = (b ^^ xs.foldl (fun acc w => acc ^^ a w) false) := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (b ^^ a x), ih (a x), Bool.xor_assoc]
  simpa [List.foldl_cons] using hgen vs (a v)

private lemma zmod2_sum_eq_xorFold (a : Nat → Bool) (vs : List Nat) :
    (vs.map fun v => if a v then (1 : ZMod 2) else 0).sum =
      if xorFold a vs then 1 else 0 := by
  have hgen : ∀ (l : List Nat) (b : Bool),
      (if b then (1 : ZMod 2) else 0) + (l.map fun x => if a x then (1 : ZMod 2) else 0).sum =
        if l.foldl (fun acc x => acc ^^ a x) b then 1 else 0 := by
    intro l
    induction l with
    | nil => intro b; simp only [List.map_nil, List.sum_nil, List.foldl_nil, add_zero]; rfl
    | cons x l ih =>
      intro b
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      rw [← add_assoc]
      have hstep : (if b then (1 : ZMod 2) else 0) + (if a x then (1 : ZMod 2) else 0) =
          if (b ^^ a x) then (1 : ZMod 2) else 0 := by
        cases b <;> cases a x <;> decide
      rw [hstep]
      exact ih (b ^^ a x)
  have h0 := hgen vs false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h0
  exact h0

/-- Well-founded assignment for `f2` extending base variables along `xorT`. -/
private def f2Assign (n1 n2 : Nat) (xBit yBit : Nat → Bool)
    (xorT : VTree (Nat × Nat)) (H_x : Nat) (v : Nat) : Bool :=
  let base := n1 + n2 + n1 * n2
  if v < n1 then xBit v
  else if v < n1 + n2 then yBit (v - n1)
  else if v < base then
    let p := v - (n1 + n2)
    xBit (p / n2) && yBit (p % n2)
  else
    match xorT.get H_x v with
    | some (v1, v2) =>
      if _h : v1 < v ∧ v2 < v then
        f2Assign n1 n2 xBit yBit xorT H_x v1 ^^ f2Assign n1 n2 xBit yBit xorT H_x v2
      else false
    | none => false
termination_by v

private lemma checkXorChainLink_sound (n1 n2 : Nat) (xBit yBit : Nat → Bool)
    (xorT : VTree (Nat × Nat)) (H_x : Nat) :
    let base := n1 + n2 + n1 * n2
    let a := f2Assign n1 n2 xBit yBit xorT H_x
    ∀ (tail : List Nat) (cur : Nat),
      checkXorChainLink xorT H_x base tail cur = true → a cur = xorFold a tail := by
  intro base a tail
  induction tail with
  | nil => intro cur h; cases h
  | cons v rest ih =>
    intro cur h
    cases rest with
    | nil =>
      simp only [checkXorChainLink, beq_iff_eq] at h
      subst h
      simp [xorFold]
    | cons w ws =>
      unfold checkXorChainLink at h
      by_cases hge : base ≤ cur
      · simp only [hge, ↓reduceIte] at h
        cases hget : xorT.get H_x cur with
        | none => simp [hget] at h
        | some p =>
          rcases p with ⟨prev, b⟩
          simp only [hget, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨rfl, hlt1⟩, hlt2⟩, hrec⟩ := h
          have hcur : a cur = (a prev ^^ a b) := by
            unfold a
            rw [f2Assign]
            have h1 : ¬ (cur < n1) := by omega
            have h2 : ¬ (cur < n1 + n2) := by omega
            have h3 : ¬ (cur < base) := by omega
            simp [h1, h2, h3, hget, hlt1, hlt2, base]
          rw [hcur, ih prev hrec, Bool.xor_comm, ← xorFold_cons]
      · simp [hge] at h

private lemma checkXorTerminal_sound (n1 n2 : Nat) (xBit yBit : Nat → Bool)
    (xorT : VTree (Nat × Nat)) (H_x : Nat) (vars : List Nat) (rhs : Bool) (cur : Nat)
    (c : BVS.Clause)
    (hchk : checkXorTerminal xorT H_x (n1 + n2 + n1 * n2) vars rhs cur c = true)
    (hxor : xorFold (f2Assign n1 n2 xBit yBit xorT H_x) vars = rhs) :
    ClauseTrue (f2Assign n1 n2 xBit yBit xorT H_x) c := by
  set a := f2Assign n1 n2 xBit yBit xorT H_x
  unfold checkXorTerminal at hchk
  cases vars with
  | nil => cases hchk
  | cons v0 r0 =>
    cases r0 with
    | nil =>
      simp only [beq_iff_eq] at hchk; subst hchk
      simp only [xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hxor
      exact clauseTrue_of_mem (v := v0) (b := rhs) (by simp) hxor
    | cons v1 r1 =>
      cases r1 with
      | nil =>
        simp only [xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hxor
        cases rhs
        · simp only [Bool.not_false, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hchk
          rcases hchk with rfl | rfl <;>
            (cases h0 : a v0 <;> cases h1 : a v1 <;> rw [h0, h1] at hxor <;>
              first | exact absurd hxor (by decide) | simp [ClauseTrue, h0, h1])
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            beq_iff_eq] at hchk
          rcases hchk with rfl | rfl <;>
            (cases h0 : a v0 <;> cases h1 : a v1 <;> rw [h0, h1] at hxor <;>
              first | exact absurd hxor (by decide) | simp [ClauseTrue, h0, h1])
      | cons v2 r2 =>
        simp only [Bool.and_eq_true] at hchk
        have hcur : a cur = xorFold a (v2 :: r2) :=
          checkXorChainLink_sound n1 n2 xBit yBit xorT H_x (v2 :: r2) cur hchk.1
        rw [xorFold_cons, xorFold_cons, ← hcur, ← Bool.xor_assoc] at hxor
        have hcl := hchk.2
        cases rhs
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hcl
          rcases hcl with ((rfl | rfl) | rfl) | rfl <;>
            (cases h0 : a v0 <;> cases h1 : a v1 <;> cases hc : a cur <;> rw [h0, h1, hc] at hxor <;>
              first | exact absurd hxor (by decide) | simp [ClauseTrue, h0, h1, hc])
        · simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hcl
          rcases hcl with ((rfl | rfl) | rfl) | rfl <;>
            (cases h0 : a v0 <;> cases h1 : a v1 <;> cases hc : a cur <;> rw [h0, h1, hc] at hxor <;>
              first | exact absurd hxor (by decide) | simp [ClauseTrue, h0, h1, hc])

/-- Main soundness bridge for all `f2` lifted certificates (Theorems 12–13). -/
theorem f2_cert_hasTrivialUnits
    {G : Type*} [Group G]
    {P : Nat} [NeZero P]
    (φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ)
    (W₁ W₂ : List G) (elemsL elemsR : List (Mat2 P)) (F : List BVS.Clause)
    (hlen₁ : W₁.length = elemsL.length) (hlen₂ : W₂.length = elemsR.length)
    (hmatchL : ∀ (i : Nat) (hi : i < W₁.length),
      (φ (W₁[i]'hi)).val = matToMatrix (elemsL[i]'(hlen₁ ▸ hi)))
    (hmatchR : ∀ (j : Nat) (hj : j < W₂.length),
      (φ (W₂[j]'hj)).val = matToMatrix (elemsR[j]'(hlen₂ ▸ hj)))
    (hnodup₁ : (W₁.map φ).Nodup) (hnodup₂ : (W₂.map φ).Nodup)
    (hbundle : F2CertBundle P elemsL elemsR F)
    (u : (MonoidAlgebra (ZMod 2) G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra (ZMod 2) G).coeff.support, g ∈ W₁)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support,
      g ∈ W₂) :
    ∃ (g : G) (r : (ZMod 2)ˣ),
      (u : MonoidAlgebra (ZMod 2) G) = MonoidAlgebra.single g (r : ZMod 2) := by
  classical
  by_contra hnontriv
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set n1 := elemsL.length
  set n2 := elemsR.length
  set base := n1 + n2 + n1 * n2
  let elemLT := hbundle.elemLT
  let H_l := hbundle.H_l
  let elemRT := hbundle.elemRT
  let H_r := hbundle.H_r
  let fibLRT := hbundle.fibLRT
  let fibRLT := hbundle.fibRLT
  let H_f := hbundle.H_f
  let xorT := hbundle.xorT
  let H_x := hbundle.H_x
  have helemL_get : ∀ (i : Nat) (hi : i < n1), elemLT.get H_l i = some (elemsL[i]'hi) :=
    checkElemList_sound hbundle.hElemsL
  have helemR_get : ∀ (j : Nat) (hj : j < n2), elemRT.get H_r j = some (elemsR[j]'hj) :=
    checkElemList_sound hbundle.hElemsR
  let cA : (i : Nat) → i < n1 → ZMod 2 := fun i hi =>
    (u : MonoidAlgebra (ZMod 2) G).coeff (W₁[i]'(hlen₁.symm ▸ hi))
  let cB : (j : Nat) → j < n2 → ZMod 2 := fun j hj =>
    ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff (W₂[j]'(hlen₂.symm ▸ hj))
  let xBit : Nat → Bool := fun i => if hi : i < n1 then decide (cA i hi ≠ 0) else false
  let yBit : Nat → Bool := fun j => if hj : j < n2 then decide (cB j hj ≠ 0) else false
  have hcA_eq : ∀ i (hi : i < n1), cA i hi = if xBit i then 1 else 0 := by
    intro i hi; simp only [xBit, hi, ↓reduceDIte]; generalize cA i hi = z
    rcases (by fin_cases z; exact Or.inl rfl; exact Or.inr rfl : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  have hcB_eq : ∀ j (hj : j < n2), cB j hj = if yBit j then 1 else 0 := by
    intro j hj; simp only [yBit, hj, ↓reduceDIte]; generalize cB j hj = z
    rcases (by fin_cases z; exact Or.inl rfl; exact Or.inr rfl : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  let a := f2Assign n1 n2 xBit yBit xorT H_x
  have ha_x : ∀ i < n1, a i = xBit i := fun i hi => by
    unfold a; rw [f2Assign]; simp [hi]
  have ha_y : ∀ j < n2, a (n1 + j) = yBit j := fun j hj => by
    unfold a; rw [f2Assign]
    have h1 : ¬ (n1 + j < n1) := by omega
    have h2 : n1 + j < n1 + n2 := by omega
    simp [h1, h2]
  have ha_p : ∀ i j, i < n1 → j < n2 → a (n1 + n2 + i * n2 + j) = (xBit i && yBit j) := by
    intro i j hi hj
    unfold a; rw [f2Assign]
    have hn2_pos : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    have hlt_base : n1 + n2 + i * n2 + j < n1 + n2 + n1 * n2 := by nlinarith
    have h1 : ¬ (n1 + n2 + i * n2 + j < n1) := by omega
    have h2 : ¬ (n1 + n2 + i * n2 + j < n1 + n2) := by omega
    have hsub : n1 + n2 + i * n2 + j - (n1 + n2) = i * n2 + j := by omega
    simp only [h1, h2, hlt_base, ↓reduceIte, hsub]
    rw [Nat.mul_comm i n2, Nat.mul_add_div hn2_pos, Nat.div_eq_of_lt hj, add_zero,
      Nat.mul_comm n2 i, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  -- Odd augmentation and two elements
  obtain ⟨⟨g₁, g₂, hgne, hg₁, hg₂⟩, ⟨h₁, h₂, hhne, hh₁, hh₂⟩⟩ := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact nontrivial_unit_two_elems u hnontriv
  obtain ⟨ix₁, hix₁⟩ := List.mem_iff_get.mp (hA g₁ hg₁)
  obtain ⟨ix₂, hix₂⟩ := List.mem_iff_get.mp (hA g₂ hg₂)
  obtain ⟨iy₁, hiy₁⟩ := List.mem_iff_get.mp (hB h₁ hh₁)
  obtain ⟨iy₂, hiy₂⟩ := List.mem_iff_get.mp (hB h₂ hh₂)
  have hix_ne : ix₁.1 ≠ ix₂.1 := fun heq => hgne (by rw [← hix₁, ← hix₂]; congr 1; exact Fin.ext heq)
  have hiy_ne : iy₁.1 ≠ iy₂.1 := fun heq => hhne (by rw [← hiy₁, ← hiy₂]; congr 1; exact Fin.ext heq)
  have hix₁n : ix₁.1 < n1 := hlen₁ ▸ ix₁.isLt
  have hix₂n : ix₂.1 < n1 := hlen₁ ▸ ix₂.isLt
  have hiy₁n : iy₁.1 < n2 := hlen₂ ▸ iy₁.isLt
  have hiy₂n : iy₂.1 < n2 := hlen₂ ▸ iy₂.isLt
  have hax₁ : a ix₁.1 = true := by
    rw [ha_x ix₁.1 hix₁n]
    simp only [xBit, hix₁n, ↓reduceDIte, decide_eq_true_eq, cA]
    have hW : W₁[ix₁.1] = g₁ := hix₁
    rw [hW]; exact Finsupp.mem_support_iff.mp hg₁
  have hax₂ : a ix₂.1 = true := by
    rw [ha_x ix₂.1 hix₂n]
    simp only [xBit, hix₂n, ↓reduceDIte, decide_eq_true_eq, cA]
    have hW : W₁[ix₂.1] = g₂ := hix₂
    rw [hW]; exact Finsupp.mem_support_iff.mp hg₂
  have hay₁ : a (n1 + iy₁.1) = true := by
    rw [ha_y iy₁.1 hiy₁n]
    simp only [yBit, hiy₁n, ↓reduceDIte, decide_eq_true_eq, cB]
    have hW : W₂[iy₁.1] = h₁ := hiy₁
    rw [hW]; exact Finsupp.mem_support_iff.mp hh₁
  have hay₂ : a (n1 + iy₂.1) = true := by
    rw [ha_y iy₂.1 hiy₂n]
    simp only [yBit, hiy₂n, ↓reduceDIte, decide_eq_true_eq, cB]
    have hW : W₂[iy₂.1] = h₂ := hiy₂
    rw [hW]; exact Finsupp.mem_support_iff.mp hh₂
  obtain ⟨haugL, haugR⟩ := unit_zmod2_odd_aug W₁ W₂ (List.Nodup.of_map φ hnodup₁)
    (List.Nodup.of_map φ hnodup₂) u hA hB
  have hxor_augX : xorFold a (List.range n1) = true := by
    have hsum : (∑ i : Fin n1, cA i.1 i.isLt) = 1 := by
      rw [← haugL]; refine Fintype.sum_equiv (finCongr hlen₁.symm) _ _ fun _ => rfl
    have h1 : ((List.range n1).map fun v => if a v then (1 : ZMod 2) else 0).sum =
        ∑ i : Fin n1, cA i.1 i.isLt := by
      have hr : List.range n1 = (List.finRange n1).map Fin.val := by
        apply List.ext_getElem <;> simp
      rw [hr, List.map_map, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [Function.comp_apply]
      rw [ha_x i.1 i.isLt, hcA_eq i.1 i.isLt]
    rw [hsum, zmod2_sum_eq_xorFold] at h1
    cases hx : xorFold a (List.range n1)
    · rw [hx] at h1; exact absurd h1 (by decide)
    · rfl
  have hxor_augY : xorFold a ((List.range n2).map (n1 + ·)) = true := by
    have hsum : (∑ j : Fin n2, cB j.1 j.isLt) = 1 := by
      rw [← haugR]; refine Fintype.sum_equiv (finCongr hlen₂.symm) _ _ fun _ => rfl
    have h1 : (((List.range n2).map (n1 + ·)).map fun v => if a v then (1 : ZMod 2) else 0).sum =
        ∑ j : Fin n2, cB j.1 j.isLt := by
      have hr : List.range n2 = (List.finRange n2).map Fin.val := by
        apply List.ext_getElem <;> simp
      rw [hr, List.map_map, List.map_map, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [Function.comp_apply]
      rw [ha_y j.1 j.isLt, hcB_eq j.1 j.isLt]
    rw [hsum, zmod2_sum_eq_xorFold] at h1
    cases hx : xorFold a ((List.range n2).map (n1 + ·))
    · rw [hx] at h1; exact absurd h1 (by decide)
    · rfl
  -- Fibre sums transferred to `F2Fib`
  obtain ⟨hsumLR_W, hsumRL_W⟩ := projected_fibre_sums φ W₁ W₂ hnodup₁ hnodup₂ u hA hB
  have hfib_xor : ∀ (isLR : Bool) (fid : Nat) (e : F2Fib P),
      (if isLR then fibLRT else fibRLT).get H_f fid = some e →
      xorFold a e.vars = (e.h == (1 : Mat2 P)) := by
    intro isLR fid e hget
    have hentry : checkF2FibEntry elemLT elemRT H_l H_r n1 n2 isLR e = true := by
      cases isLR
      · exact hbundle.hFibRL H_f fid e hget
      · exact hbundle.hFibLR H_f fid e hget
    unfold checkF2FibEntry at hentry
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hentry
    obtain ⟨⟨hn2_pos, hinc⟩, hv_all⟩ := hentry
    have hnodup_vars : e.vars.Nodup := checkStrictlyInc_nodup e.vars hinc
    -- Biject `e.vars` with `{(i, j) : Fin n1 × Fin n2 | prod i j = e.h}`
    let enc : Fin n1 × Fin n2 → Nat := fun p => n1 + n2 + p.1.1 * n2 + p.2.1
    have henc_inj : Function.Injective enc := by
      intro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
      dsimp only [enc] at heq
      have hsub : i1.1 * n2 + j1.1 = i2.1 * n2 + j2.1 := by omega
      have hi : i1.1 = i2.1 := by
        have := congrArg (· / n2) hsub
        rwa [Nat.mul_comm i1.1 n2, Nat.mul_comm i2.1 n2, Nat.mul_add_div hn2_pos,
          Nat.mul_add_div hn2_pos, Nat.div_eq_of_lt j1.isLt, Nat.div_eq_of_lt j2.isLt,
          add_zero, add_zero] at this
      have hj : j1.1 = j2.1 := by
        have := congrArg (· % n2) hsub
        rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt j1.isLt, Nat.mod_eq_of_lt j2.isLt] at this
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    have hvars_iff : ∀ p : Fin n1 × Fin n2,
        enc p ∈ e.vars ↔
          (if isLR then elemsL[p.1.1]'p.1.isLt * elemsR[p.2.1]'p.2.isLt
           else elemsR[p.2.1]'p.2.isLt * elemsL[p.1.1]'p.1.isLt) = e.h := by
      intro ⟨i, j⟩
      constructor
      · intro hmem
        have hv := hv_all (enc (i, j)) hmem
        have hbd1 : n1 + n2 ≤ enc (i, j) := by dsimp [enc]; omega
        have hbd2 : enc (i, j) < n1 + n2 + n1 * n2 := by dsimp [enc]; nlinarith [i.isLt, j.isLt]
        simp only [hbd1, hbd2, and_self, ↓reduceIte] at hv
        have hsub : enc (i, j) - (n1 + n2) = i.1 * n2 + j.1 := by dsimp [enc]; omega
        rw [hsub, Nat.mul_comm i.1 n2, Nat.mul_add_div hn2_pos, Nat.div_eq_of_lt j.isLt,
          add_zero, Nat.mul_comm n2 i.1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt,
          helemL_get i.1 i.isLt, helemR_get j.1 j.isLt] at hv
        simpa [beq_iff_eq] using hv
      · intro hprod
        obtain ⟨gi, gj, fidLR', fidRL', eLR', eRL', hgi, hgj, hfLR', hkLR', hmLR',
          hfRL', hkRL', hmRL'⟩ := hbundle.hRows i.1 j.1 (Nat.zero_le _) i.isLt j.isLt
        rw [helemL_get i.1 i.isLt] at hgi; cases hgi
        rw [helemR_get j.1 j.isLt] at hgj; cases hgj
        cases isLR
        · simp only [Bool.false_eq_true, ↓reduceIte] at hprod hget
          have heq := VTree.checkSorted_inj F2Fib.h fibRLT hbundle.hSortRL H_f fidRL' fid
            eRL' e hfRL' hget (hkRL'.trans hprod)
          simpa [enc, heq] using hmRL'
        · simp only [↓reduceIte] at hprod hget
          have heq := VTree.checkSorted_inj F2Fib.h fibLRT hbundle.hSortLR H_f fidLR' fid
            eLR' e hfLR' hget (hkLR'.trans hprod)
          simpa [enc, heq] using hmLR'
    -- Every `v ∈ e.vars` is `enc p` for some `p`
    have hvars_surj : ∀ v ∈ e.vars, ∃ p : Fin n1 × Fin n2, enc p = v := by
      intro v hv
      have hchk := hv_all v hv
      by_cases hbd : n1 + n2 ≤ v ∧ v < n1 + n2 + n1 * n2
      · set p := v - (n1 + n2)
        have hi : p / n2 < n1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hj : p % n2 < n2 := Nat.mod_lt p hn2_pos
        refine ⟨(⟨p / n2, hi⟩, ⟨p % n2, hj⟩), ?_⟩
        dsimp only [enc]
        have hdm := Nat.div_add_mod p n2
        rw [mul_comm] at hdm
        omega
      · simp [hbd] at hchk
    -- Rewrite the list sum over `e.vars` as the Finset sum over `Fin n1 × Fin n2`
    have hsum_eq : (e.vars.map fun v => if a v then (1 : ZMod 2) else 0).sum =
        ∑ p : Fin n1 × Fin n2,
          if (if isLR then elemsL[p.1.1]'p.1.isLt * elemsR[p.2.1]'p.2.isLt
              else elemsR[p.2.1]'p.2.isLt * elemsL[p.1.1]'p.1.isLt) = e.h then
            cA p.1.1 p.1.isLt * cB p.2.1 p.2.isLt else 0 := by
      rw [← List.sum_toFinset _ hnodup_vars]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => enc p) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [List.mem_toFinset]
        exact (hvars_iff p).mpr hp.2
      · intro p1 _ p2 _ heq; exact henc_inj heq
      · intro v hv
        rw [List.mem_toFinset] at hv
        obtain ⟨p, rfl⟩ := hvars_surj v hv
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (hvars_iff p).mp hv⟩, rfl⟩
      · intro ⟨i, j⟩ _
        rw [ha_p i.1 j.1 i.isLt j.isLt, hcA_eq i.1 i.isLt, hcB_eq j.1 j.isLt]
        cases xBit i.1 <;> cases yBit j.1 <;> decide
    -- Now equate the right-hand side to `if e.h = 1 then 1 else 0`!
    have hsum_val : (∑ p : Fin n1 × Fin n2,
        if (if isLR then elemsL[p.1.1]'p.1.isLt * elemsR[p.2.1]'p.2.isLt
            else elemsR[p.2.1]'p.2.isLt * elemsL[p.1.1]'p.1.isLt) = e.h then
          cA p.1.1 p.1.isLt * cB p.2.1 p.2.isLt else 0) =
        if e.h = (1 : Mat2 P) then (1 : ZMod 2) else 0 := by
      by_cases hne : e.vars = []
      · have hno : ∀ p : Fin n1 × Fin n2,
            (if isLR then elemsL[p.1.1]'p.1.isLt * elemsR[p.2.1]'p.2.isLt
             else elemsR[p.2.1]'p.2.isLt * elemsL[p.1.1]'p.1.isLt) ≠ e.h := by
          intro p hprod
          have := (hvars_iff p).mpr hprod
          rw [hne] at this; cases this
        have hzero : (∑ p : Fin n1 × Fin n2,
            if (if isLR then elemsL[p.1.1]'p.1.isLt * elemsR[p.2.1]'p.2.isLt
                else elemsR[p.2.1]'p.2.isLt * elemsL[p.1.1]'p.1.isLt) = e.h then
              cA p.1.1 p.1.isLt * cB p.2.1 p.2.isLt else 0) = 0 := by
          apply Finset.sum_eq_zero; intro p _; simp [hno p]
        by_cases he1 : e.h = (1 : Mat2 P)
        · -- Impossible: if `e.h = 1`, `hsumLR_W 1 = 1 ≠ 0` so some pair maps to `1`!
          exfalso
          have h1 : (1 : ZMod 2) = 0 := by
            cases isLR
            · have hW := hsumRL_W 1
              simp only [↓reduceIte] at hW
              rw [← hW]
              apply Finset.sum_eq_zero; intro i _
              apply Finset.sum_eq_zero; intro j _
              split_ifs with heq
              · have hp := (mat2_mul_eq_one_iff_hom φ (hmatchR j.1 _) (hmatchL i.1 _)).mpr heq
                exact absurd (hp.trans he1.symm) (hno (⟨i.1, hlen₁ ▸ i.isLt⟩, ⟨j.1, hlen₂ ▸ j.isLt⟩))
              · rfl
            · have hW := hsumLR_W 1
              simp only [↓reduceIte] at hW
              rw [← hW]
              apply Finset.sum_eq_zero; intro i _
              apply Finset.sum_eq_zero; intro j _
              split_ifs with heq
              · have hp := (mat2_mul_eq_one_iff_hom φ (hmatchL i.1 _) (hmatchR j.1 _)).mpr heq
                exact absurd (hp.trans he1.symm) (hno (⟨i.1, hlen₁ ▸ i.isLt⟩, ⟨j.1, hlen₂ ▸ j.isLt⟩))
              · rfl
          exact one_ne_zero h1
        · simp [hzero, he1]
      · obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil e.vars hne
        obtain ⟨⟨i0, j0⟩, rfl⟩ := hvars_surj v0 hv0
        have hprod0 := (hvars_iff (i0, j0)).mp hv0
        have hwf : matWf e.h = true := by
          rw [← hprod0]; cases isLR <;> exact matWf_mul hP _ _
        cases isLR
        · simp only [Bool.false_eq_true, ↓reduceIte] at hprod0 ⊢
          let q : (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
            φ (W₂[j0.1]'(hlen₂.symm ▸ j0.isLt)) * φ (W₁[i0.1]'(hlen₁.symm ▸ i0.isLt))
          have hq_val : q.val = matToMatrix e.h := by
            rw [Units.val_mul, hmatchR j0.1 _, hmatchL i0.1 _, ← matToMatrix_mul, hprod0]
          have hq_one : q = 1 ↔ e.h = (1 : Mat2 P) := by
            rw [← hprod0]; exact (mat2_mul_eq_one_iff_hom φ (hmatchR j0.1 _) (hmatchL i0.1 _)).symm
          have hW := hsumRL_W q
          simp only [hq_one] at hW
          rw [← hW, Fintype.sum_prod_type]
          refine Fintype.sum_equiv (finCongr hlen₁.symm) _ _ fun i => ?_
          refine Fintype.sum_equiv (finCongr hlen₂.symm) _ _ fun j => ?_
          have hiff : elemsR[j.1]'j.isLt * elemsL[i.1]'i.isLt = e.h ↔
              φ (W₂[j.1]'(hlen₂.symm ▸ j.isLt)) * φ (W₁[i.1]'(hlen₁.symm ▸ i.isLt)) = q := by
            rw [mat2_mul_eq_iff_hom φ (hmatchR j.1 _) (hmatchL i.1 _) hwf, ← hq_val, Units.ext_iff]
          simp only [finCongr_apply, Fin.val_cast, cA, cB]
          by_cases heq : elemsR[j.1]'j.isLt * elemsL[i.1]'i.isLt = e.h
          · simp only [heq, hiff.mp heq, ↓reduceIte, mul_comm]
          · have hne' : φ (W₂[j.1]'(hlen₂.symm ▸ j.isLt)) * φ (W₁[i.1]'(hlen₁.symm ▸ i.isLt)) ≠ q :=
              fun h' => heq (hiff.mpr h')
            simp only [heq, hne', ↓reduceIte]
        · simp only [↓reduceIte] at hprod0 ⊢
          let q : (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ :=
            φ (W₁[i0.1]'(hlen₁.symm ▸ i0.isLt)) * φ (W₂[j0.1]'(hlen₂.symm ▸ j0.isLt))
          have hq_val : q.val = matToMatrix e.h := by
            rw [Units.val_mul, hmatchL i0.1 _, hmatchR j0.1 _, ← matToMatrix_mul, hprod0]
          have hq_one : q = 1 ↔ e.h = (1 : Mat2 P) := by
            rw [← hprod0]; exact (mat2_mul_eq_one_iff_hom φ (hmatchL i0.1 _) (hmatchR j0.1 _)).symm
          have hW := hsumLR_W q
          simp only [hq_one] at hW
          rw [← hW, Fintype.sum_prod_type]
          refine Fintype.sum_equiv (finCongr hlen₁.symm) _ _ fun i => ?_
          refine Fintype.sum_equiv (finCongr hlen₂.symm) _ _ fun j => ?_
          have hiff : elemsL[i.1]'i.isLt * elemsR[j.1]'j.isLt = e.h ↔
              φ (W₁[i.1]'(hlen₁.symm ▸ i.isLt)) * φ (W₂[j.1]'(hlen₂.symm ▸ j.isLt)) = q := by
            rw [mat2_mul_eq_iff_hom φ (hmatchL i.1 _) (hmatchR j.1 _) hwf, ← hq_val, Units.ext_iff]
          simp only [finCongr_apply, Fin.val_cast, cA, cB]
          by_cases heq : elemsL[i.1]'i.isLt * elemsR[j.1]'j.isLt = e.h
          · simp only [heq, hiff.mp heq, ↓reduceIte]
          · have hne' : φ (W₁[i.1]'(hlen₁.symm ▸ i.isLt)) * φ (W₂[j.1]'(hlen₂.symm ▸ j.isLt)) ≠ q :=
              fun h' => heq (hiff.mpr h')
            simp only [heq, hne', ↓reduceIte]
    rw [zmod2_sum_eq_xorFold] at hsum_eq
    rw [hsum_val] at hsum_eq
    by_cases he1 : e.h = (1 : Mat2 P)
    · simp only [he1, ↓reduceIte] at hsum_eq
      rw [beq_iff_eq.mpr he1]
      cases hx : xorFold a e.vars
      · rw [hx] at hsum_eq; exact absurd hsum_eq (by decide)
      · rfl
    · simp only [he1, ↓reduceIte] at hsum_eq
      rw [beq_false_of_ne he1]
      cases hx : xorFold a e.vars
      · rfl
      · rw [hx] at hsum_eq; exact absurd hsum_eq (by decide)
  -- Prove `CnfSat a F`, contradicting `hbundle.hUnsat`!
  apply hbundle.hUnsat a
  intro c hc
  obtain ⟨hint, hchk⟩ := hbundle.hSegs c hc
  cases hint with
  | cardXAll =>
    simp only [checkF2Clause, checkAllPosRange, beq_iff_eq] at hchk
    rw [hchk]
    exact clauseTrue_of_mem
      (List.mem_map.mpr ⟨ix₁.1, List.mem_range.mpr hix₁n, by simp⟩) hax₁
  | cardXOne k =>
    simp only [checkF2Clause, checkCardOne, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    rw [hchk.2]
    by_cases hk : ix₁.1 = k
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨ix₂.1, List.mem_filter.mpr ⟨List.mem_range.mpr hix₂n, by
          simp [bne_iff_ne]; omega⟩, by simp⟩)) hax₂
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨ix₁.1, List.mem_filter.mpr ⟨List.mem_range.mpr hix₁n, by
          simp [bne_iff_ne, hk]⟩, by simp⟩)) hax₁
  | cardYAll =>
    simp only [checkF2Clause, checkAllPosRange, beq_iff_eq] at hchk
    rw [hchk]
    exact clauseTrue_of_mem
      (List.mem_map.mpr ⟨iy₁.1, List.mem_range.mpr hiy₁n, rfl⟩) hay₁
  | cardYOne k =>
    simp only [checkF2Clause, checkCardOne, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    rw [hchk.2]
    by_cases hk : iy₁.1 = k
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨iy₂.1, List.mem_filter.mpr ⟨List.mem_range.mpr hiy₂n, by
          simp [bne_iff_ne]; omega⟩, rfl⟩)) hay₂
    · exact clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨iy₁.1, List.mem_filter.mpr ⟨List.mem_range.mpr hiy₁n, by
          simp [bne_iff_ne, hk]⟩, rfl⟩)) hay₁
  | tseitin i j =>
    simp only [checkF2Clause, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    obtain ⟨⟨hi, hj⟩, hcl⟩ := hchk
    have hap := ha_p i j hi hj
    rcases hcl with (rfl | rfl) | rfl
    · cases hxi : xBit i <;> cases hyj : yBit j <;>
        (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
         rw [ha_x i hi, ha_y j hj, hap, hxi, hyj]; decide)
    · cases hxi : xBit i <;> cases hyj : yBit j <;>
        (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
         rw [ha_x i hi, hap, hxi, hyj]; decide)
    · cases hxi : xBit i <;> cases hyj : yBit j <;>
        (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
         rw [ha_y j hj, hap, hxi, hyj]; decide)
  | xorGate v =>
    unfold checkF2Clause at hchk
    cases hxt : hbundle.xorT.get hbundle.H_x v with
    | none => simp [hxt] at hchk
    | some p =>
      rcases p with ⟨v1, v2⟩
      simp only [hxt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨hge, ⟨hlt1, hlt2⟩, hcl⟩ := hchk
      have hav : a v = (a v1 ^^ a v2) := by
        unfold a; rw [f2Assign]
        have h1 : ¬ (v < n1) := by omega
        have h2 : ¬ (v < n1 + n2) := by omega
        have h3 : ¬ (v < n1 + n2 + n1 * n2) := Nat.not_lt.mpr hge
        simp [h1, h2, h3, hxt, hlt1, hlt2, xorT, H_x]
      rcases hcl with ((rfl | rfl) | rfl) | rfl <;>
        (cases h1 : a v1 <;> cases h2 : a v2 <;>
          (unfold ClauseTrue; simp only [List.any_cons, List.any_nil];
           rw [hav, h1, h2]; decide))
  | xorAugX cur =>
    exact checkXorTerminal_sound n1 n2 xBit yBit xorT H_x (List.range n1) true cur c hchk hxor_augX
  | xorAugY cur =>
    exact checkXorTerminal_sound n1 n2 xBit yBit xorT H_x ((List.range n2).map (n1 + ·)) true cur c
      hchk hxor_augY
  | xorFib isLR fid cur =>
    unfold checkF2Clause at hchk
    cases hget : (if isLR then hbundle.fibLRT else hbundle.fibRLT).get hbundle.H_f fid with
    | none => simp [hget] at hchk
    | some e =>
      simp only [hget] at hchk
      exact checkXorTerminal_sound n1 n2 xBit yBit xorT H_x e.vars (e.h == (1 : Mat2 P)) cur c hchk
        (hfib_xor isLR fid e hget)

end SatLift.CertSound
