/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Data.Fintype.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# Finite Combinatorial Maps and Euler's Inequality

This module develops purely combinatorial planar maps (finite rotation systems `(D, α, σ)` with
face permutation `φ = σ * α`), proves the transposition orbit-count theorem and dart-deletion
orbit formulas on `Equiv.Perm`, and establishes Euler's inequality `2V - |D| + 2F ≤ 4C` by
induction on edge deletion, together with connected-component additivity and planarity
preservation.
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv

/-! ### Section 1: Orbit counts, transpositions, and dart deletion on `Equiv.Perm` -/

/-- Number of cycles (orbits) of a permutation `π` on a finite type `D`. -/
noncomputable def numOrbits {D : Type*} [Fintype D] (π : Perm D) : ℕ := by
  classical exact Fintype.card (Quotient (Perm.SameCycle.setoid π))

lemma numOrbits_eq_zero_of_isEmpty {D : Type*} [Fintype D] [IsEmpty D] (π : Perm D) :
    numOrbits π = 0 := by
  classical
  unfold numOrbits
  have : IsEmpty (Quotient (Perm.SameCycle.setoid π)) :=
    ⟨fun q ↦ Quotient.inductionOn q fun x ↦ isEmptyElim x⟩
  exact Fintype.card_eq_zero

lemma permCongr_zpow {D E : Type*} (e : D ≃ E) (π : Perm D) (m : ℤ) (z : E) :
    ((e.permCongr π) ^ m) z = e ((π ^ m) (e.symm z)) := by
  induction m using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, ih, Equiv.permCongr_apply, zpow_add, zpow_one,
      Perm.mul_apply, e.symm_apply_apply]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, ih, zpow_add, zpow_neg_one,
      Perm.mul_apply]
    change e ((π ^ (-n : ℤ)) (e.symm ((e.permCongr π).symm z))) = _
    have hsymm : (e.permCongr π).symm z = e (π.symm (e.symm z)) := rfl
    rw [hsymm, e.symm_apply_apply]; rfl

lemma numOrbits_congr {D E : Type*} [Fintype D] [Fintype E] (e : D ≃ E) (π : Perm D) :
    numOrbits (e.permCongr π) = numOrbits π := by
  classical
  unfold numOrbits
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift (fun y ↦ Quotient.mk (Perm.SameCycle.setoid π) (e.symm y)) (by
        intro y₁ y₂ h
        apply Quotient.sound
        change π.SameCycle (e.symm y₁) (e.symm y₂)
        obtain ⟨k, hk⟩ := h
        refine ⟨k, ?_⟩
        rw [permCongr_zpow] at hk
        exact e.injective (by simpa using hk))
      invFun := Quotient.lift
        (fun x ↦ Quotient.mk (Perm.SameCycle.setoid (e.permCongr π)) (e x)) (by
        intro x₁ x₂ h
        apply Quotient.sound
        change (e.permCongr π).SameCycle (e x₁) (e x₂)
        obtain ⟨k, hk⟩ := h
        refine ⟨k, ?_⟩
        rw [permCongr_zpow, e.symm_apply_apply, hk])
      left_inv := fun q ↦ Quotient.inductionOn q fun y ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp }

lemma sum_orbitCard {D : Type*} [Fintype D] (π : Perm D) :
    letI := Perm.SameCycle.setoid π
    haveI : DecidableRel (Perm.SameCycle π) := Classical.decRel _
    ∑ q : Quotient (Perm.SameCycle.setoid π),
      (Finset.univ.filter fun d : D ↦ Quotient.mk (Perm.SameCycle.setoid π) d = q).card =
      Fintype.card D := by
  classical
  simpa using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset D))
    (t := (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid π))))
    (f := fun d : D ↦ Quotient.mk (Perm.SameCycle.setoid π) d)
    (fun _ _ ↦ Finset.mem_univ _)).symm

lemma exists_pos_pow_eq_self {D : Type*} [Finite D] (π : Perm D) (x : D) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) x = x := by
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  rw [pow_orderOf_eq_one, Perm.one_apply]

lemma sameCycle_mul_swap_of_not_sameCycle {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) {x y : D} (hnot : ¬ π.SameCycle x y) :
    (π * swap x y).SameCycle x y := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) y = y := exists_pos_pow_eq_self π y
  let k := Nat.find hex
  obtain ⟨hk_pos, hk_eq⟩ := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < k → (π ^ i) y ≠ y := by
    intro i hi1 hi2 heq
    exact Nat.find_min hex hi2 ⟨hi1, heq⟩
  have hstep : ∀ i, 1 ≤ i → i ≤ k → ((π * swap x y) ^ i) x = (π ^ i) y := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => simp [Perm.mul_apply]
      | succ j' =>
        have hj1 : 1 ≤ j' + 1 := by omega
        have hj2 : j' + 1 < k := by omega
        rw [pow_succ', Perm.mul_apply, ih hj1 (le_of_lt hj2)]
        have hne_y : (π ^ (j' + 1)) y ≠ y := hmin (j' + 1) (by omega) hj2
        have hne_x : (π ^ (j' + 1)) y ≠ x := by
          intro h
          apply hnot
          exact (Perm.SameCycle.symm ⟨((j' + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hne_x hne_y, ← Perm.mul_apply, ← pow_succ']
  exact ⟨(k : ℤ), by rw [zpow_natCast]; exact (hstep k hk_pos le_rfl).trans hk_eq⟩

lemma mul_swap_split_orbits {D : Type*} [Finite D] [DecidableEq D]
    (π : Perm D) {x y : D} (hxy : x ≠ y) (hsc : π.SameCycle x y) :
    let τ := π * swap x y
    ¬ τ.SameCycle x y ∧
    (∀ z w, τ.SameCycle z w → π.SameCycle z w) ∧
    (∀ z, π.SameCycle x z → τ.SameCycle x z ∨ τ.SameCycle y z) ∧
    (∀ z w, ¬ π.SameCycle x z → (τ.SameCycle z w ↔ π.SameCycle z w)) := by
  classical
  intro τ
  have hexL : ∃ L : ℕ, 0 < L ∧ (π ^ L) x = x := exists_pos_pow_eq_self π x
  set L := Nat.find hexL
  obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hexL
  have hL_min : ∀ i, 0 < i → i < L → (π ^ i) x ≠ x := fun i h1 h2 heq ↦
    Nat.find_min hexL h2 ⟨h1, heq⟩
  have hexk : ∃ k : ℕ, 0 < k ∧ (π ^ k) x = y := by
    obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
    cases m with
    | zero => simp only [pow_zero, Perm.coe_one, id_eq] at hm; exact absurd hm hxy
    | succ m' => exact ⟨m' + 1, Nat.succ_pos _, hm⟩
  set k := Nat.find hexk
  obtain ⟨hk_pos, hk_eq⟩ := Nat.find_spec hexk
  have hk_min : ∀ i, 0 < i → i < k → (π ^ i) x ≠ y := fun i h1 h2 heq ↦
    Nat.find_min hexk h2 ⟨h1, heq⟩
  have hk_lt_L : k < L := by
    by_contra hge
    push Not at hge
    have h1 : (π ^ (k - L)) x = y := by
      have hadd : L + (k - L) = k := by omega
      have : (π ^ (k - L)) ((π ^ L) x) = (π ^ k) x := by
        rw [← Perm.mul_apply, ← pow_add, add_comm, hadd]
      rw [hL_eq, hk_eq] at this
      exact this
    have hpos : 0 < k - L := by
      by_contra h0
      have hkL : k = L := by omega
      have hkx : (π ^ k) x = x := by rw [hkL]; exact hL_eq
      exact hxy (hkx.symm.trans hk_eq)
    exact hk_min (k - L) hpos (by omega) h1
  have hpow_ne_xy : ∀ i, 0 < i → i < L → i ≠ k → (π ^ i) x ≠ x ∧ (π ^ i) x ≠ y := by
    intro i hi1 hi2 hik
    refine ⟨hL_min i hi1 hi2, fun heq ↦ ?_⟩
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact hk_min i hi1 hlt heq
    · have : (π ^ k) ((π ^ (i - k)) x) = (π ^ k) x := by
        rw [← Perm.mul_apply, ← pow_add, show k + (i - k) = i by omega, heq, hk_eq]
      have hx1 : (π ^ (i - k)) x = x := (π ^ k).injective this
      exact absurd hx1 (hL_min (i - k) (by omega) (by omega))
  have hτ_y : ∀ i, 1 ≤ i → i ≤ k → (τ ^ i) y = (π ^ i) x := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => simp [τ, Perm.mul_apply]
      | succ j' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        obtain ⟨hnx, hny⟩ := hpow_ne_xy (j' + 1) (by omega) (by omega) (by omega)
        simp only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne hnx hny]
        rw [← Perm.mul_apply, ← pow_succ']
  have hτ_x : ∀ j, 1 ≤ j → j ≤ L - k → (τ ^ j) x = (π ^ (k + j)) x := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j' ih =>
      cases j' with
      | zero =>
        simp only [zero_add, pow_one, τ, Perm.mul_apply, swap_apply_left]
        calc π y = π ((π ^ k) x) := by rw [hk_eq]
          _ = (π ^ (k + 1)) x := by rw [pow_succ', Perm.mul_apply]
      | succ j'' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        obtain ⟨hnx, hny⟩ := hpow_ne_xy (k + (j'' + 1)) (by omega) (by omega) (by omega)
        simp only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne hnx hny]
        rw [← Perm.mul_apply, ← pow_succ', show k + (j'' + 1) + 1 = k + (j'' + 2) by omega]
  have hτ_x_period : (τ ^ (L - k)) x = x := by
    have h1 := hτ_x (L - k) (by omega) le_rfl
    rw [show k + (L - k) = L by omega, hL_eq] at h1
    exact h1
  have hnot_sc : ¬ τ.SameCycle x y := by
    intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hmod : (τ ^ (m % (L - k))) x = y := by
      have hdiv : ∀ q, (τ ^ ((L - k) * q)) x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, ih, hτ_x_period]
      have hsplit := Nat.div_add_mod m (L - k)
      have : (τ ^ (m % (L - k))) ((τ ^ ((L - k) * (m / (L - k)))) x) = (τ ^ m) x := by
        rw [← Perm.mul_apply, ← pow_add, add_comm, hsplit]
      rw [hdiv, hm] at this
      exact this
    have hr_lt : m % (L - k) < L - k := Nat.mod_lt m (by omega)
    cases hr : m % (L - k) with
    | zero => rw [hr, pow_zero, Perm.coe_one, id_eq] at hmod; exact hxy hmod
    | succ r' =>
      rw [hr] at hmod
      have h1 := hτ_x (r' + 1) (by omega) (by omega)
      rw [hmod] at h1
      exact (hpow_ne_xy (k + (r' + 1)) (by omega) (by omega) (by omega)).2 h1.symm
  have hτ_imp_π : ∀ z w, τ.SameCycle z w → π.SameCycle z w := by
    intro z w h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    suffices ∀ m, π.SameCycle z ((τ ^ m) z) from this m
    intro m
    induction m with
    | zero => exact Perm.SameCycle.rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      apply ih.trans
      set u := (τ ^ m) z
      by_cases hux : u = x
      · change π.SameCycle u (π (swap x y u))
        rw [hux, swap_apply_left]
        exact hsc.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
      · by_cases huy : u = y
        · change π.SameCycle u (π (swap x y u))
          rw [huy, swap_apply_right]
          exact hsc.symm.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
        · change π.SameCycle u (π (swap x y u))
          rw [swap_apply_of_ne_of_ne hux huy]
          exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
  have hsplit : ∀ z, π.SameCycle x z → τ.SameCycle x z ∨ τ.SameCycle y z := by
    intro z hz
    obtain ⟨m, rfl⟩ := hz.exists_nat_pow_eq
    have hmod : (π ^ (m % L)) x = (π ^ m) x := by
      have hdiv : ∀ q, (π ^ (L * q)) x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, ih, hL_eq]
      have hsplit' := Nat.div_add_mod m L
      have : (π ^ (m % L)) ((π ^ (L * (m / L))) x) = (π ^ m) x := by
        rw [← Perm.mul_apply, ← pow_add, add_comm, hsplit']
      rw [hdiv] at this
      exact this
    rw [← hmod]
    set r := m % L
    have hr : r < L := Nat.mod_lt m hL_pos
    by_cases hr0 : r = 0
    · left; rw [hr0]; simp [Perm.SameCycle.rfl]
    · by_cases hrk : r ≤ k
      · right; exact ⟨(r : ℤ), by rw [zpow_natCast]; exact hτ_y r (by omega) hrk⟩
      · left; exact ⟨((r - k : ℕ) : ℤ), by
          rw [zpow_natCast]
          have h1 := hτ_x (r - k) (by omega) (by omega)
          rw [show k + (r - k) = r by omega] at h1
          exact h1⟩
  have hother : ∀ z w, ¬ π.SameCycle x z → (τ.SameCycle z w ↔ π.SameCycle z w) := by
    intro z w hnot
    refine ⟨hτ_imp_π z w, fun hzw ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hzw.exists_nat_pow_eq
    clear hzw
    have heq : (τ ^ m) z = (π ^ m) z := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hnx : (π ^ m) z ≠ x := fun h ↦
          hnot (Perm.SameCycle.symm ⟨(m : ℤ), by rw [zpow_natCast]; exact h⟩)
        have hny : (π ^ m) z ≠ y := fun h ↦
          hnot (hsc.trans (Perm.SameCycle.symm ⟨(m : ℤ), by rw [zpow_natCast]; exact h⟩))
        have hstep : τ ((π ^ m) z) = π ((π ^ m) z) := by
          change π (swap x y ((π ^ m) z)) = π ((π ^ m) z)
          rw [swap_apply_of_ne_of_ne hnx hny]
        calc (τ ^ (m + 1)) z = τ ((τ ^ m) z) := by rw [pow_succ', Perm.mul_apply]
          _ = τ ((π ^ m) z) := by rw [ih]
          _ = π ((π ^ m) z) := hstep
          _ = (π ^ (m + 1)) z := by rw [pow_succ', Perm.mul_apply]
    exact ⟨(m : ℤ), by rw [zpow_natCast]; exact heq⟩
  exact ⟨hnot_sc, hτ_imp_π, hsplit, hother⟩

/-- Multiplying a permutation by a transposition of two elements in the same cycle increases the
orbit count by `1`. -/
theorem numOrbits_mul_swap_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    (π : Perm D) {x y : D} (hxy : x ≠ y) (hsc : π.SameCycle x y) :
    numOrbits (π * swap x y) = numOrbits π + 1 := by
  classical
  set τ := π * swap x y
  obtain ⟨hnot_sc, hτ_imp_π, hsplit, hother⟩ := mul_swap_split_orbits π hxy hsc
  unfold numOrbits
  let qx : Quotient (Perm.SameCycle.setoid π) := Quotient.mk _ x
  let qx' : Quotient (Perm.SameCycle.setoid τ) := Quotient.mk _ x
  let qy' : Quotient (Perm.SameCycle.setoid τ) := Quotient.mk _ y
  have hqx_ne_qy : qx' ≠ qy' := fun h ↦ hnot_sc (Quotient.exact h)
  let proj : Quotient (Perm.SameCycle.setoid τ) → Quotient (Perm.SameCycle.setoid π) :=
    Quotient.lift (fun z ↦ Quotient.mk (Perm.SameCycle.setoid π) z) (fun a b h ↦
      Quotient.sound (hτ_imp_π a b h))
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (t := (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid π))))
    (f := proj) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_qx : (Finset.univ.filter fun q ↦ proj q = qx).card = 2 := by
    have hset : Finset.univ.filter (fun q ↦ proj q = qx) = {qx', qy'} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine Quotient.inductionOn q fun z ↦ ?_
      constructor
      · intro h
        have hxz : π.SameCycle x z := (Quotient.exact h).symm
        rcases hsplit z hxz with h1 | h2
        · left; exact Quotient.sound h1.symm
        · right; exact Quotient.sound h2.symm
      · rintro (h | h)
        · exact Quotient.sound (hτ_imp_π z x (Quotient.exact h))
        · exact Quotient.sound ((hτ_imp_π z y (Quotient.exact h)).trans hsc.symm)
    rw [hset, Finset.card_pair hqx_ne_qy]
  have hfib_other : ∀ r : Quotient (Perm.SameCycle.setoid π), r ≠ qx →
      (Finset.univ.filter fun q ↦ proj q = r).card = 1 := by
    intro r hr
    refine Quotient.inductionOn r (fun z hz ↦ ?_) hr
    have hnot : ¬ π.SameCycle x z := fun h ↦ hz (Quotient.sound h.symm)
    have hset : Finset.univ.filter (fun q ↦ proj q = Quotient.mk (Perm.SameCycle.setoid π) z) =
        {Quotient.mk (Perm.SameCycle.setoid τ) z} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Quotient.inductionOn q fun w ↦ ?_
      constructor
      · intro h
        have hzw : π.SameCycle z w := (Quotient.exact h).symm
        exact Quotient.sound ((hother z w hnot).mpr hzw).symm
      · intro h
        exact Quotient.sound (hτ_imp_π w z (Quotient.exact h))
    rw [hset, Finset.card_singleton]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qx), hfib_qx]
  have hsum_rest : ∑ r ∈ Finset.univ.erase qx,
      (Finset.univ.filter fun q ↦ proj q = r).card =
      (Finset.univ.erase qx).card := by
    rw [Finset.sum_congr rfl fun r hr ↦ hfib_other r (Finset.mem_erase.mp hr).1,
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_rest, Finset.card_erase_of_mem (Finset.mem_univ qx), Finset.card_univ]
  have hpos : 0 < Fintype.card (Quotient (Perm.SameCycle.setoid π)) :=
    Fintype.card_pos_iff.mpr ⟨qx⟩
  omega

/-- Multiplying a permutation by a transposition of two elements in different cycles decreases the
orbit count by `1`. -/
theorem numOrbits_mul_swap_not_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    (π : Perm D) {x y : D} (hxy : x ≠ y) (hnot : ¬ π.SameCycle x y) :
    numOrbits (π * swap x y) + 1 = numOrbits π := by
  have hsc : (π * swap x y).SameCycle x y := sameCycle_mul_swap_of_not_sameCycle π hnot
  have h1 := numOrbits_mul_swap_sameCycle (π * swap x y) hxy hsc
  rw [mul_assoc, swap_mul_self, mul_one] at h1
  exact h1.symm

/-- Delete one element `a` from a permutation `π`, short-circuiting `π⁻¹ a ↦ π a`. -/
def deletePerm {D : Type*} [DecidableEq D] (π : Perm D) (a : D) : Perm { d : D // d ≠ a } where
  toFun d :=
    if h : π d.1 = a then ⟨π a, fun heq ↦ d.2 (π.injective (h.trans heq.symm))⟩
    else ⟨π d.1, h⟩
  invFun d :=
    if h : π.symm d.1 = a then ⟨π.symm a, fun heq ↦ d.2 (π.symm.injective (h.trans heq.symm))⟩
    else ⟨π.symm d.1, h⟩
  left_inv d := by
    ext
    dsimp only
    split_ifs with h1 h2 h3
    · exact π.symm_apply_eq.mpr h1.symm
    · exfalso; exact h2 (by simp)
    · exfalso; exact d.2 (by simpa using h3)
    · simp
  right_inv d := by
    ext
    dsimp only
    split_ifs with h1 h2 h3
    · exact (Equiv.eq_symm_apply π).mp h1.symm
    · exfalso; exact h2 (by simp)
    · exfalso; exact d.2 (by simpa using h3)
    · simp

lemma deletePerm_val {D : Type*} [DecidableEq D] (π : Perm D) (a : D) (x : { d : D // d ≠ a }) :
    (deletePerm π a x).1 = if π x.1 = a then π a else π x.1 := by
  dsimp [deletePerm]; split_ifs <;> rfl

lemma deletePerm2_val {D : Type*} [DecidableEq D] (π : Perm D) {a b : D} (hab : b ≠ a)
    (x : { y : { z : D // z ≠ a } // y ≠ ⟨b, hab⟩ }) :
    (deletePerm (deletePerm π a) ⟨b, hab⟩ x).1.1 =
      if π x.1.1 = a then (if π a = b then π b else π a)
      else if π x.1.1 = b then (if π b = a then π a else π b)
      else π x.1.1 := by
  have hxb : x.1.1 ≠ b := fun h ↦ x.2 (Subtype.ext h)
  rw [deletePerm_val]
  by_cases h1 : deletePerm π a x.1 = ⟨b, hab⟩ <;> simp only [h1, ↓reduceIte, deletePerm_val]
  · have h1' : (deletePerm π a x.1).1 = b := congrArg Subtype.val h1
    rw [deletePerm_val] at h1'
    by_cases hxa : π x.1.1 = a <;> simp only [hxa, ↓reduceIte] at h1' ⊢
    · have hba : π b ≠ a := fun h ↦ hxb (π.injective (hxa.trans h.symm))
      simp [h1', hba]
    · simp [h1']
  · have h1' : (deletePerm π a x.1).1 ≠ b := fun h ↦ h1 (Subtype.ext h)
    rw [deletePerm_val] at h1'
    by_cases hxa : π x.1.1 = a <;> simp only [hxa, ↓reduceIte] at h1' ⊢ <;> simp [h1']

lemma sameCycle_deletePerm {D : Type*} [Finite D] [DecidableEq D] (π : Perm D) (a : D)
    (x y : { d : D // d ≠ a }) :
    (deletePerm π a).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    suffices ∀ m, π.SameCycle x.1 (((deletePerm π a) ^ m) x).1 from this m
    intro m
    induction m with
    | zero => exact Perm.SameCycle.rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      apply ih.trans
      set u := ((deletePerm π a) ^ m) x
      rw [deletePerm_val]
      split_ifs with h1
      · have h2 : π.SameCycle u.1 (π u.1) := Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
        rw [h1] at h2
        exact h2.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
      · exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    clear h
    induction m using Nat.strong_induction_on generalizing x with
    | h m ih =>
      cases m with
      | zero =>
        simp only [pow_zero, Perm.coe_one, id_eq] at hm
        exact (Subtype.ext hm) ▸ Perm.SameCycle.rfl
      | succ m' =>
        by_cases h1 : π x.1 = a
        · cases m' with
          | zero =>
            simp only [zero_add, pow_one] at hm
            exact absurd (h1.symm.trans hm) y.2.symm
          | succ m'' =>
            have hstep : (deletePerm π a x).1 = π a := by simp only [deletePerm_val, h1, ↓reduceIte]
            have hpow : (π ^ m'') (deletePerm π a x).1 = y.1 := by
              rw [hstep]
              have hsplit : (π ^ m'') (π (π x.1)) = (π ^ (m'' + 2)) x.1 := by
                rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply]
              have heq : (π ^ m'') (π a) = (π ^ m'') (π (π x.1)) :=
                congrArg (fun z ↦ (π ^ m'') (π z)) h1.symm
              exact heq.trans (hsplit.trans hm)
            exact Perm.sameCycle_apply_left.mp (ih m'' (by omega) (deletePerm π a x) hpow)
        · have hstep : (deletePerm π a x).1 = π x.1 := by simp only [deletePerm_val, h1, ↓reduceIte]
          have hpow : (π ^ m') (deletePerm π a x).1 = y.1 := by
            have hsplit : (π ^ (m' + 1)) x.1 = (π ^ m') (π x.1) := by
              rw [pow_succ, Perm.mul_apply]
            rw [hstep, ← hsplit]
            exact hm
          exact Perm.sameCycle_apply_left.mp (ih m' (by omega) (deletePerm π a x) hpow)

lemma numOrbits_deletePerm_fixed {D : Type*} [Fintype D] [DecidableEq D]
    (π : Perm D) {a : D} (hfix : π a = a) :
    numOrbits (deletePerm π a) + 1 = numOrbits π := by
  classical
  unfold numOrbits
  let qa : Quotient (Perm.SameCycle.setoid π) := Quotient.mk _ a
  let f : Quotient (Perm.SameCycle.setoid (deletePerm π a)) →
      { q : Quotient (Perm.SameCycle.setoid π) // q ≠ qa } :=
    Quotient.lift
      (fun d ↦ ⟨Quotient.mk _ d.1, fun h ↦ d.2 ((Quotient.exact h).eq_of_right hfix)⟩)
      (fun d₁ d₂ h ↦ Subtype.ext (Quotient.sound ((sameCycle_deletePerm π a d₁ d₂).mp h)))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ h
      refine Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h' ↦ ?_) h
      have h1 : π.SameCycle d₁.1 d₂.1 := Quotient.exact (congrArg Subtype.val h')
      exact Quotient.sound ((sameCycle_deletePerm π a d₁ d₂).mpr h1)
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun d hd ↦ ?_) hq
      have hda : d ≠ a := fun h ↦ hd (by rw [h])
      exact ⟨Quotient.mk _ ⟨d, hda⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hf_bij
  have hcompl : Fintype.card { q : Quotient (Perm.SameCycle.setoid π) // q ≠ qa } =
      Fintype.card (Quotient (Perm.SameCycle.setoid π)) - 1 := by simp
  rw [hcard, hcompl]
  have hpos : 0 < Fintype.card (Quotient (Perm.SameCycle.setoid π)) :=
    Fintype.card_pos_iff.mpr ⟨qa⟩
  omega

lemma numOrbits_deletePerm_not_fixed {D : Type*} [Fintype D] [DecidableEq D]
    (π : Perm D) {a : D} (hnfix : π a ≠ a) :
    numOrbits (deletePerm π a) = numOrbits π := by
  classical
  unfold numOrbits
  let f : Quotient (Perm.SameCycle.setoid (deletePerm π a)) →
      Quotient (Perm.SameCycle.setoid π) :=
    Quotient.lift (fun d ↦ Quotient.mk _ d.1)
      (fun d₁ d₂ h ↦ Quotient.sound ((sameCycle_deletePerm π a d₁ d₂).mp h))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ h
      refine Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h' ↦ ?_) h
      exact Quotient.sound ((sameCycle_deletePerm π a d₁ d₂).mpr (Quotient.exact h'))
    · intro q
      refine Quotient.inductionOn q fun d ↦ ?_
      by_cases hda : d = a
      · rcases hda with rfl
        refine ⟨Quotient.mk _ ⟨π d, hnfix⟩, ?_⟩
        exact Quotient.sound (Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl)
      · exact ⟨Quotient.mk _ ⟨d, hda⟩, rfl⟩
  exact Fintype.card_of_bijective hf_bij

/-! ### Section 2: Combinatorial Maps, Connected Components, and Euler's Inequality -/

/-- A finite combinatorial map (rotation system): a finite set of darts `D`, a fixed-point-free
edge-reversal involution `α`, and a cyclic vertex rotation `σ`. -/
structure CombMap where
  /-- Finite type of oriented darts. -/
  D : Type
  [fintypeD : Fintype D]
  [decEqD : DecidableEq D]
  /-- Fixed-point-free edge-reversal involution. -/
  α : Perm D
  /-- Vertex cyclic rotation permutation. -/
  σ : Perm D
  /-- `α` is an involution. -/
  α_invol : ∀ d, α (α d) = d
  /-- `α` has no fixed points. -/
  α_ne : ∀ d, α d ≠ d

attribute [instance] CombMap.fintypeD CombMap.decEqD

namespace CombMap

/-- Face traversal permutation `φ = σ * α` (so `φ d = σ (α d)`). -/
def φ (M : CombMap) : Perm M.D := M.σ * M.α

@[simp] lemma φ_apply (M : CombMap) (d : M.D) : M.φ d = M.σ (M.α d) := rfl

lemma α_symm_eq (M : CombMap) : M.α.symm = M.α := by
  ext d
  exact (M.α.symm_apply_eq).mpr (M.α_invol d).symm

/-- Connected-component equivalence relation generated by `α` and `σ`. -/
def SameComp (M : CombMap) : M.D → M.D → Prop :=
  Relation.EqvGen fun x y ↦ y = M.α x ∨ y = M.σ x

lemma sameComp_equivalence (M : CombMap) : Equivalence M.SameComp :=
  Relation.EqvGen.is_equivalence _

/-- Setoid of connected components of `M`. -/
def compSetoid (M : CombMap) : Setoid M.D :=
  ⟨M.SameComp, M.sameComp_equivalence⟩

lemma sameComp_α (M : CombMap) (d : M.D) : M.SameComp d (M.α d) :=
  Relation.EqvGen.rel d (M.α d) (Or.inl rfl)

lemma sameComp_σ (M : CombMap) (d : M.D) : M.SameComp d (M.σ d) :=
  Relation.EqvGen.rel d (M.σ d) (Or.inr rfl)

lemma sameComp_φ (M : CombMap) (d : M.D) : M.SameComp d (M.φ d) :=
  Relation.EqvGen.trans _ _ _ (M.sameComp_α d) (M.sameComp_σ (M.α d))

lemma sameComp_of_sameCycle_σ (M : CombMap) {x y : M.D} (h : M.σ.SameCycle x y) :
    M.SameComp x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (M.sameComp_σ _)

lemma sameComp_of_sameCycle_φ (M : CombMap) {x y : M.D} (h : M.φ.SameCycle x y) :
    M.SameComp x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (M.sameComp_φ _)

/-- Number of vertices of `M`. -/
noncomputable def numVerts (M : CombMap) : ℕ := numOrbits M.σ

/-- Number of faces of `M`. -/
noncomputable def numFaces (M : CombMap) : ℕ := numOrbits M.φ

/-- Number of connected components of `M`. -/
noncomputable def numComps (M : CombMap) : ℕ := by
  classical exact Fintype.card (Quotient M.compSetoid)

/-- Doubled Euler characteristic `2V - |D| + 2F = 2(V - E + F)`. -/
noncomputable def eulerChar (M : CombMap) : ℤ :=
  2 * (M.numVerts : ℤ) - (Fintype.card M.D : ℤ) + 2 * (M.numFaces : ℤ)

/-- A combinatorial map is planar (genus `0` on every component) iff `2V - |D| + 2F = 4C`. -/
def IsPlanar (M : CombMap) : Prop :=
  M.eulerChar = 4 * (M.numComps : ℤ)

/-- Restrict a combinatorial map to a union of connected components specified by a predicate `P`
closed under `α` and `σ`. -/
def restrictPred (M : CombMap) (P : M.D → Prop) [DecidablePred P]
    (hα : ∀ d, P d → P (M.α d)) (hσ : ∀ d, P d → P (M.σ d)) : CombMap where
  D := { d : M.D // P d }
  α :=
    { toFun := fun d ↦ ⟨M.α d.1, hα d.1 d.2⟩
      invFun := fun d ↦ ⟨M.α d.1, hα d.1 d.2⟩
      left_inv := fun d ↦ Subtype.ext (M.α_invol d.1)
      right_inv := fun d ↦ Subtype.ext (M.α_invol d.1) }
  σ :=
    { toFun := fun d ↦ ⟨M.σ d.1, hσ d.1 d.2⟩
      invFun := fun d ↦ ⟨M.σ.symm d.1, by
        have hpow : ∃ k : ℕ, 0 < k ∧ (M.σ ^ k) d.1 = d.1 := exists_pos_pow_eq_self M.σ d.1
        obtain ⟨k, hk, heq⟩ := hpow
        have hstep : ∀ m, P ((M.σ ^ m) d.1) := by
          intro m
          induction m with
          | zero => exact d.2
          | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hσ _ ih
        have hsymm : M.σ.symm d.1 = (M.σ ^ (k - 1)) d.1 := by
          apply M.σ.injective
          rw [Equiv.apply_symm_apply, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk, heq]
        rw [hsymm]
        exact hstep (k - 1)⟩
      left_inv := fun d ↦ Subtype.ext (M.σ.symm_apply_apply d.1)
      right_inv := fun d ↦ Subtype.ext (M.σ.apply_symm_apply d.1) }
  α_invol := fun d ↦ Subtype.ext (M.α_invol d.1)
  α_ne := fun d h ↦ M.α_ne d.1 (congrArg Subtype.val h)

/-- Delete an edge `{d, M.α d}` from a combinatorial map `M`, short-circuiting `M.σ` past both
`d` and `M.α d`. -/
def deleteEdge (M : CombMap) (d : M.D) : CombMap :=
  let D1 := { x : M.D // x ≠ d }
  let d' : D1 := ⟨M.α d, M.α_ne d⟩
  let σ1 : Perm D1 := deletePerm M.σ d
  let σ2 : Perm { y : D1 // y ≠ d' } := deletePerm σ1 d'
  { D := { y : D1 // y ≠ d' }
    α :=
      let f : { y : D1 // y ≠ d' } → { y : D1 // y ≠ d' } := fun y ↦
        ⟨⟨M.α y.1.1, fun h ↦ y.2 (Subtype.ext (by
            have := congrArg M.α h; rw [M.α_invol] at this; exact this))⟩,
         fun h ↦ y.1.2 (by
            have := congrArg (fun z : D1 ↦ M.α z.1) h
            dsimp [d'] at this; rw [M.α_invol, M.α_invol] at this; exact this)⟩
      { toFun := f
        invFun := f
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (M.α_invol y.1.1))
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (M.α_invol y.1.1)) }
    σ := σ2
    α_invol := fun y ↦ Subtype.ext (Subtype.ext (M.α_invol y.1.1))
    α_ne := fun y h ↦ M.α_ne y.1.1 (congrArg (fun z ↦ z.1.1) h) }

lemma deleteEdge_card (M : CombMap) (d : M.D) :
    Fintype.card (M.deleteEdge d).D + 2 = Fintype.card M.D := by
  change Fintype.card { y : { x : M.D // x ≠ d } // y ≠ ⟨M.α d, M.α_ne d⟩ } + 2 =
    Fintype.card M.D
  have h1 : Fintype.card { y : { x : M.D // x ≠ d } // y ≠ ⟨M.α d, M.α_ne d⟩ } =
      Fintype.card { x : M.D // x ≠ d } - 1 := by simp
  have h2 : Fintype.card { x : M.D // x ≠ d } = Fintype.card M.D - 1 := by simp
  rw [h1, h2]
  have hge2 : 2 ≤ Fintype.card M.D := Fintype.one_lt_card_iff.mpr ⟨d, M.α d, (M.α_ne d).symm⟩
  omega

/-- Key algebraic identity: the face permutation of `M.deleteEdge d` is obtained by deleting
`d` and `M.α d` from `M.φ * swap d (M.α d)`. -/
lemma deleteEdge_φ_eq (M : CombMap) (d : M.D) :
    (M.deleteEdge d).φ =
      deletePerm (deletePerm (M.φ * swap d (M.α d)) d) ⟨M.α d, M.α_ne d⟩ := by
  set ψ := M.φ * swap d (M.α d)
  have hψ_d : ψ d = M.σ d := by
    simp [ψ, φ, Perm.mul_apply, M.α_invol]
  have hψ_ad : ψ (M.α d) = M.σ (M.α d) := by
    simp [ψ, φ, Perm.mul_apply]
  have hψ_other : ∀ x, x ≠ d → x ≠ M.α d → ψ x = M.σ (M.α x) := by
    intro x h1 h2
    simp [ψ, φ, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  ext y
  apply Subtype.ext
  apply Subtype.ext
  change ((M.deleteEdge d).σ ((M.deleteEdge d).α y)).1.1 =
    (deletePerm (deletePerm ψ d) ⟨M.α d, M.α_ne d⟩ y).1.1
  set u := M.α y.1.1
  have hu1 : u ≠ d := fun h ↦ y.2 (Subtype.ext (by
    have := congrArg M.α h; rw [M.α_invol] at this; exact this))
  have hu2 : u ≠ M.α d := fun h ↦ y.1.2 (by
    have := congrArg M.α h; rw [M.α_invol, M.α_invol] at this; exact this)
  have hy1 : y.1.1 ≠ d := y.1.2
  have hy2 : y.1.1 ≠ M.α d := fun h ↦ y.2 (Subtype.ext h)
  have hψy : ψ y.1.1 = M.σ u := hψ_other y.1.1 hy1 hy2
  -- Both sides evaluate `deletePerm2_val` on `M.σ` at `u` vs `ψ` at `y.1.1`, which agree on
  -- `{y.1.1/u, d, M.α d}`.
  have hL := deletePerm2_val M.σ (M.α_ne d)
    ⟨⟨u, hu1⟩, fun h ↦ hu2 (congrArg Subtype.val h)⟩
  have hR := deletePerm2_val ψ (M.α_ne d) y
  change (deletePerm (deletePerm M.σ d) ⟨M.α d, M.α_ne d⟩
      ⟨⟨u, hu1⟩, fun h ↦ hu2 (congrArg Subtype.val h)⟩).1.1 =
    (deletePerm (deletePerm ψ d) ⟨M.α d, M.α_ne d⟩ y).1.1
  rw [hL, hR, hψy, hψ_d, hψ_ad]

/-- Embedding of darts from `M.deleteEdge d` back into `M`. -/
def deleteEdgeEmbed (M : CombMap) (d : M.D) (x : (M.deleteEdge d).D) : M.D := x.1.1

lemma deleteEdgeEmbed_ne (M : CombMap) (d : M.D) (x : (M.deleteEdge d).D) :
    M.deleteEdgeEmbed d x ≠ d ∧ M.deleteEdgeEmbed d x ≠ M.α d :=
  ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩

lemma deleteEdgeEmbed_inj (M : CombMap) (d : M.D) :
    Function.Injective (M.deleteEdgeEmbed d) := fun _ _ h ↦
  Subtype.ext (Subtype.ext h)

lemma deleteEdge_σ_sameCycle (M : CombMap) (d : M.D) (x y : (M.deleteEdge d).D) :
    (M.deleteEdge d).σ.SameCycle x y ↔
      M.σ.SameCycle (M.deleteEdgeEmbed d x) (M.deleteEdgeEmbed d y) :=
  (sameCycle_deletePerm (deletePerm M.σ d) ⟨M.α d, M.α_ne d⟩ x y).trans
    (sameCycle_deletePerm M.σ d x.1 y.1)

lemma sameComp_deleteEdge_imp (M : CombMap) (d : M.D) {x y : (M.deleteEdge d).D}
    (h : (M.deleteEdge d).SameComp x y) :
    M.SameComp (M.deleteEdgeEmbed d x) (M.deleteEdgeEmbed d y) := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact M.sameComp_α _
    · exact M.sameComp_of_sameCycle_σ ((M.deleteEdge_σ_sameCycle d a ((M.deleteEdge d).σ a)).mp
        (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Construct a dart in `M.deleteEdge d` from any `a : M.D` distinct from `d` and `M.α d`. -/
def toDeleteEdge (M : CombMap) (d : M.D) (a : M.D) (h1 : a ≠ d) (h2 : a ≠ M.α d) :
    (M.deleteEdge d).D :=
  ⟨⟨a, h1⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩

lemma sameComp_deleteEdge_of_not_sameComp_d (M : CombMap) (d : M.D)
    {x y : (M.deleteEdge d).D} (hxy : M.SameComp x.1.1 y.1.1)
    (hnot : ¬ M.SameComp d x.1.1) :
    (M.deleteEdge d).SameComp x y := by
  classical
  let tag : M.D → Option (Quotient (M.deleteEdge d).compSetoid) := fun a ↦
    if h : M.SameComp d a then none
    else some (Quotient.mk (M.deleteEdge d).compSetoid
      (M.toDeleteEdge d a (fun ha ↦ h (ha ▸ Relation.EqvGen.refl d))
        (fun ha ↦ h (ha ▸ M.sameComp_α d))))
  have htag_α : ∀ a, tag (M.α a) = tag a := by
    intro a
    by_cases h : M.SameComp d a
    · have h' : M.SameComp d (M.α a) := Relation.EqvGen.trans _ _ _ h (M.sameComp_α a)
      simp [tag, h, h']
    · have h' : ¬ M.SameComp d (M.α a) := fun h1 ↦
        h (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (M.sameComp_α a)))
      simp only [tag, h, h', ↓reduceDIte, Option.some.injEq]
      apply Quotient.sound
      exact Relation.EqvGen.symm _ _ ((M.deleteEdge d).sameComp_α _)
  have htag_σ : ∀ a, tag (M.σ a) = tag a := by
    intro a
    by_cases h : M.SameComp d a
    · have h' : M.SameComp d (M.σ a) := Relation.EqvGen.trans _ _ _ h (M.sameComp_σ a)
      simp [tag, h, h']
    · have h' : ¬ M.SameComp d (M.σ a) := fun h1 ↦
        h (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (M.sameComp_σ a)))
      simp only [tag, h, h', ↓reduceDIte, Option.some.injEq]
      apply Quotient.sound
      apply (M.deleteEdge d).sameComp_of_sameCycle_σ
      rw [M.deleteEdge_σ_sameCycle]
      exact Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl
  have htag_eq : ∀ a b, M.SameComp a b → tag a = tag b := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact (htag_α u).symm
      · exact (htag_σ u).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hnot_y : ¬ M.SameComp d y.1.1 := fun hy ↦
    hnot (Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ hxy))
  have h1 := htag_eq x.1.1 y.1.1 hxy
  simp only [tag, hnot, hnot_y, ↓reduceDIte, Option.some.injEq] at h1
  exact Quotient.exact h1

lemma mem_deleteEdge_sameComp_d_or (M : CombMap) (d : M.D) (x : (M.deleteEdge d).D)
    (hx : M.SameComp d x.1.1) :
    ∃ u : (M.deleteEdge d).D,
      (M.σ.SameCycle d u.1.1 ∨ M.σ.SameCycle (M.α d) u.1.1) ∧
      (M.deleteEdge d).SameComp u x := by
  let P : M.D → Prop := fun a ↦
    a = d ∨ a = M.α d ∨
      ∃ u : (M.deleteEdge d).D,
        (M.σ.SameCycle d u.1.1 ∨ M.σ.SameCycle (M.α d) u.1.1) ∧
        ∃ xa : (M.deleteEdge d).D, xa.1.1 = a ∧ (M.deleteEdge d).SameComp u xa
  have hP_α : ∀ a, P a → P (M.α a) := by
    intro a ha
    rcases ha with rfl | rfl | ⟨u, hu, xa, rfl, hux⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (M.α_invol d)
    · exact Or.inr (Or.inr ⟨u, hu, (M.deleteEdge d).α xa, rfl,
        Relation.EqvGen.trans _ _ _ hux ((M.deleteEdge d).sameComp_α xa)⟩)
  have hP_σ_iff : ∀ a, P a ↔ P (M.σ a) := by
    intro a
    have hdir : ∀ (π : Perm M.D), (∀ z w, π.SameCycle z w ↔ M.σ.SameCycle z w) →
        ∀ a, P a → P (π a) := by
      intro π hπ a ha
      by_cases h1 : π a = d
      · exact Or.inl h1
      · by_cases h2 : π a = M.α d
        · exact Or.inr (Or.inl h2)
        · let xb := M.toDeleteEdge d (π a) h1 h2
          have hsc : M.σ.SameCycle a xb.1.1 :=
            (hπ a (π a)).mp (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
          rcases ha with rfl | rfl | ⟨u, hu, xa, rfl, hux⟩
          · exact Or.inr (Or.inr ⟨xb, Or.inl hsc, xb, rfl, Relation.EqvGen.refl _⟩)
          · exact Or.inr (Or.inr ⟨xb, Or.inr hsc, xb, rfl, Relation.EqvGen.refl _⟩)
          · refine Or.inr (Or.inr ⟨u, hu, xb, rfl, Relation.EqvGen.trans _ _ _ hux ?_⟩)
            apply (M.deleteEdge d).sameComp_of_sameCycle_σ
            rw [M.deleteEdge_σ_sameCycle]
            exact hsc
    refine ⟨hdir M.σ (fun _ _ ↦ Iff.rfl) a, fun h ↦ ?_⟩
    have h1 := hdir M.σ.symm (fun _ _ ↦ Perm.sameCycle_inv) (M.σ a) h
    simpa using h1
  have hP_comp : ∀ a b, M.SameComp a b → (P a ↔ P b) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨hP_α u, fun h ↦ M.α_invol u ▸ hP_α (M.α u) h⟩
      · exact hP_σ_iff u
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hPx : P x.1.1 := (hP_comp d x.1.1 hx).mp (Or.inl rfl)
  rcases hPx with h1 | h2 | ⟨u, hu, xa, hxa, hux⟩
  · exact absurd h1 x.1.2
  · exact absurd (Subtype.ext h2) x.2
  · have hxeq : xa = x := M.deleteEdgeEmbed_inj d hxa
    exact ⟨u, hu, hxeq ▸ hux⟩

/-- Bridge lemma: if `u₀` (in the `σ`-orbit of `d`) and `v₀` (in the `σ`-orbit of `M.α d`) lie in
different connected components of `M.deleteEdge d`, then `d` and `M.α d` lie in the same face
cycle `M.φ`. -/
lemma sameCycle_φ_of_disconnected_ends (M : CombMap) (d : M.D)
    {u₀ v₀ : (M.deleteEdge d).D}
    (hu₀ : M.σ.SameCycle d u₀.1.1) (hv₀ : M.σ.SameCycle (M.α d) v₀.1.1)
    (hdis : ¬ (M.deleteEdge d).SameComp u₀ v₀) :
    M.φ.SameCycle d (M.α d) := by
  by_contra hnot
  have hσ_dis : ¬ M.σ.SameCycle d (M.α d) := by
    intro h
    apply hdis
    apply (M.deleteEdge d).sameComp_of_sameCycle_σ
    rw [M.deleteEdge_σ_sameCycle]
    exact hu₀.symm.trans (h.trans hv₀)
  have hsd_ne : M.σ d ≠ d := fun h ↦ u₀.1.2 (hu₀.eq_of_left h).symm
  have hsad_ne : M.σ (M.α d) ≠ M.α d := fun h ↦ v₀.2 (Subtype.ext (hv₀.eq_of_left h).symm)
  have hsd_ne_ad : M.σ d ≠ M.α d := fun h ↦
    hσ_dis (h ▸ Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
  have hsad_ne_d : M.σ (M.α d) ≠ d := by
    intro h
    have h1 : M.σ.SameCycle (M.α d) (M.σ (M.α d)) :=
      Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
    rw [h] at h1
    exact hσ_dis h1.symm
  classical
  have hex : ∃ L : ℕ, 0 < L ∧ (M.φ ^ L) d = d := exists_pos_pow_eq_self M.φ d
  set L := Nat.find hex
  obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
  change 0 < L at hL_pos
  change (M.φ ^ L) d = d at hL_eq
  have hL_min : ∀ i, 0 < i → i < L → (M.φ ^ i) d ≠ d := fun i h1 h2 heq ↦
    Nat.find_min hex h2 ⟨h1, heq⟩
  have hz_ne : ∀ i, 0 < i → i < L → (M.φ ^ i) d ≠ d ∧ (M.φ ^ i) d ≠ M.α d := by
    intro i h1 h2
    refine ⟨hL_min i h1 h2, fun h ↦ hnot ⟨(i : ℕ), by simpa using h⟩⟩
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    rw [hL1, pow_one, φ_apply] at hL_eq
    exact hsad_ne_d hL_eq
  let z (i : ℕ) (h1 : 0 < i) (h2 : i < L) : (M.deleteEdge d).D :=
    M.toDeleteEdge d ((M.φ ^ i) d) (hz_ne i h1 h2).1 (hz_ne i h1 h2).2
  have hz_step : ∀ i (h1 : 0 < i) (h2 : i + 1 < L),
      (M.deleteEdge d).SameComp (z i h1 (by omega)) (z (i + 1) (by omega) h2) := by
    intro i h1 h2
    apply Relation.EqvGen.trans _ ((M.deleteEdge d).α (z i h1 (by omega))) _
      ((M.deleteEdge d).sameComp_α _)
    apply (M.deleteEdge d).sameComp_of_sameCycle_σ
    rw [M.deleteEdge_σ_sameCycle]
    change M.σ.SameCycle (M.α ((M.φ ^ i) d)) ((M.φ ^ (i + 1)) d)
    rw [pow_succ', Perm.mul_apply, φ_apply]
    exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
  have hz_chain : ∀ i (h1 : 0 < i) (h2 : i < L),
      (M.deleteEdge d).SameComp (z 1 (by omega) (by omega)) (z i h1 h2) := by
    intro i
    induction i with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ h2
      cases j with
      | zero => exact Relation.EqvGen.refl _
      | succ j' =>
        exact Relation.EqvGen.trans _ _ _ (ih (by omega) (by omega))
          (hz_step (j' + 1) (by omega) h2)
  have hv_z1 : (M.deleteEdge d).SameComp v₀ (z 1 (by omega) (by omega)) := by
    apply (M.deleteEdge d).sameComp_of_sameCycle_σ
    rw [M.deleteEdge_σ_sameCycle]
    change M.σ.SameCycle v₀.1.1 (M.σ (M.α d))
    exact hv₀.symm.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)
  have hu_zlast : (M.deleteEdge d).SameComp (z (L - 1) (by omega) (by omega)) u₀ := by
    apply Relation.EqvGen.trans _ ((M.deleteEdge d).α (z (L - 1) (by omega) (by omega))) _
      ((M.deleteEdge d).sameComp_α _)
    apply (M.deleteEdge d).sameComp_of_sameCycle_σ
    rw [M.deleteEdge_σ_sameCycle]
    have hstep_last : M.σ (M.α ((M.φ ^ (L - 1)) d)) = d := by
      change M.φ ((M.φ ^ (L - 1)) d) = d
      have h1 : (M.φ ^ L) d = M.φ ((M.φ ^ (L - 1)) d) := by
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hL_pos]
      rw [← h1]; exact hL_eq
    change M.σ.SameCycle (M.α ((M.φ ^ (L - 1)) d)) u₀.1.1
    exact (hstep_last ▸ Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans hu₀
  apply hdis
  exact Relation.EqvGen.symm _ _
    (Relation.EqvGen.trans _ _ _ hv_z1
      (Relation.EqvGen.trans _ _ _ (hz_chain (L - 1) (by omega) (by omega)) hu_zlast))

/-- Exact component count after deleting an edge `{d, M.α d}` in each of the three structural
cases: isolated edge (`-1`), non-bridge (`0`), or bridge (`+1`). -/
lemma numComps_deleteEdge_cases (M : CombMap) (d : M.D) :
    let Vd := ∃ u : (M.deleteEdge d).D, M.σ.SameCycle d u.1.1
    let Vad := ∃ v : (M.deleteEdge d).D, M.σ.SameCycle (M.α d) v.1.1
    (¬ Vd ∧ ¬ Vad → (M.deleteEdge d).numComps + 1 = M.numComps) ∧
    ((Vd ∨ Vad) → (∀ u v : (M.deleteEdge d).D,
        M.σ.SameCycle d u.1.1 → M.σ.SameCycle (M.α d) v.1.1 → (M.deleteEdge d).SameComp u v) →
      (M.deleteEdge d).numComps = M.numComps) ∧
    ((∃ u v : (M.deleteEdge d).D,
        M.σ.SameCycle d u.1.1 ∧ M.σ.SameCycle (M.α d) v.1.1 ∧ ¬ (M.deleteEdge d).SameComp u v) →
      (M.deleteEdge d).numComps = M.numComps + 1) := by
  classical
  dsimp only
  let qd : Quotient M.compSetoid := Quotient.mk M.compSetoid d
  let proj : Quotient (M.deleteEdge d).compSetoid → Quotient M.compSetoid :=
    Quotient.lift (fun x ↦ Quotient.mk M.compSetoid x.1.1) (fun a b h ↦
      Quotient.sound (M.sameComp_deleteEdge_imp d h))
  have hcard_sum : (M.deleteEdge d).numComps =
      (Finset.univ.filter fun q ↦ proj q = qd).card +
        ∑ r ∈ Finset.univ.erase qd, (Finset.univ.filter fun q ↦ proj q = r).card := by
    unfold numComps
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (t := (Finset.univ : Finset (Quotient M.compSetoid)))
      (f := proj) (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ qd)]
  have hfib_other : ∀ r : Quotient M.compSetoid, r ≠ qd →
      (Finset.univ.filter fun q ↦ proj q = r).card = 1 := by
    intro r hr
    refine Quotient.inductionOn r (fun a ha ↦ ?_) hr
    have hnot : ¬ M.SameComp d a := fun h ↦ ha (Quotient.sound h.symm)
    have ha1 : a ≠ d := fun h ↦ hnot (h ▸ Relation.EqvGen.refl d)
    have ha2 : a ≠ M.α d := fun h ↦ hnot (h ▸ M.sameComp_α d)
    let xa := M.toDeleteEdge d a ha1 ha2
    have hset : Finset.univ.filter (fun q ↦ proj q = Quotient.mk M.compSetoid a) =
        {Quotient.mk (M.deleteEdge d).compSetoid xa} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Quotient.inductionOn q fun x ↦ ?_
      constructor
      · intro h
        have hxa : M.SameComp xa.1.1 x.1.1 := (Quotient.exact h).symm
        exact Quotient.sound (M.sameComp_deleteEdge_of_not_sameComp_d d hxa hnot).symm
      · intro h
        exact Quotient.sound (M.sameComp_deleteEdge_imp d (Quotient.exact h))
    rw [hset, Finset.card_singleton]
  have hsum_other : ∑ r ∈ Finset.univ.erase qd, (Finset.univ.filter fun q ↦ proj q = r).card =
      M.numComps - 1 := by
    have h1 : ∑ r ∈ Finset.univ.erase qd, (Finset.univ.filter fun q ↦ proj q = r).card =
        (Finset.univ.erase qd).card := by
      rw [Finset.sum_congr rfl fun r hr ↦ hfib_other r (Finset.mem_erase.mp hr).1,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ qd), Finset.card_univ]
    rfl
  have hpos : 0 < M.numComps := Fintype.card_pos_iff.mpr ⟨qd⟩
  rw [hsum_other] at hcard_sum
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hnd, hnad⟩
    have hempty : Finset.univ.filter (fun q ↦ proj q = qd) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hq
      refine Quotient.inductionOn q (fun x hx ↦ ?_) hq
      obtain ⟨u, hu | hu, -⟩ := M.mem_deleteEdge_sameComp_d_or d x (Quotient.exact hx).symm
      · exact hnd ⟨u, hu⟩
      · exact hnad ⟨u, hu⟩
    rw [hempty, Finset.card_empty, zero_add] at hcard_sum
    omega
  · intro hex hconn
    obtain ⟨u₀, hu₀⟩ : ∃ u : (M.deleteEdge d).D,
        M.σ.SameCycle d u.1.1 ∨ M.σ.SameCycle (M.α d) u.1.1 := by
      rcases hex with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact ⟨u, Or.inl hu⟩
      · exact ⟨v, Or.inr hv⟩
    have hset : Finset.univ.filter (fun q ↦ proj q = qd) =
        {Quotient.mk (M.deleteEdge d).compSetoid u₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Quotient.inductionOn q fun x ↦ ?_
      constructor
      · intro h
        obtain ⟨u, hu, hux⟩ := M.mem_deleteEdge_sameComp_d_or d x (Quotient.exact h).symm
        have huu₀ : (M.deleteEdge d).SameComp u₀ u := by
          rcases hu₀ with h1 | h1 <;> rcases hu with h2 | h2
          · apply (M.deleteEdge d).sameComp_of_sameCycle_σ
            rw [M.deleteEdge_σ_sameCycle]; exact h1.symm.trans h2
          · exact hconn u₀ u h1 h2
          · exact (hconn u u₀ h2 h1).symm
          · apply (M.deleteEdge d).sameComp_of_sameCycle_σ
            rw [M.deleteEdge_σ_sameCycle]; exact h1.symm.trans h2
        exact Quotient.sound (Relation.EqvGen.trans _ _ _ huu₀ hux).symm
      · intro h
        have h1 : M.SameComp x.1.1 u₀.1.1 := M.sameComp_deleteEdge_imp d (Quotient.exact h)
        have h2 : M.SameComp u₀.1.1 d := by
          rcases hu₀ with hu | hu
          · exact M.sameComp_of_sameCycle_σ hu.symm
          · exact Relation.EqvGen.trans _ _ _ (M.sameComp_of_sameCycle_σ hu.symm)
              (Relation.EqvGen.symm _ _ (M.sameComp_α d))
        exact Quotient.sound (Relation.EqvGen.trans _ _ _ h1 h2)
    rw [hset, Finset.card_singleton] at hcard_sum
    omega
  · rintro ⟨u₀, v₀, hu₀, hv₀, hdis⟩
    have hq_ne : Quotient.mk (M.deleteEdge d).compSetoid u₀ ≠
        Quotient.mk (M.deleteEdge d).compSetoid v₀ := fun h ↦ hdis (Quotient.exact h)
    have hset : Finset.univ.filter (fun q ↦ proj q = qd) =
        {Quotient.mk (M.deleteEdge d).compSetoid u₀,
         Quotient.mk (M.deleteEdge d).compSetoid v₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine Quotient.inductionOn q fun x ↦ ?_
      constructor
      · intro h
        obtain ⟨u, hu | hu, hux⟩ := M.mem_deleteEdge_sameComp_d_or d x (Quotient.exact h).symm
        · left
          have h1 : (M.deleteEdge d).SameComp u₀ u := by
            apply (M.deleteEdge d).sameComp_of_sameCycle_σ
            rw [M.deleteEdge_σ_sameCycle]; exact hu₀.symm.trans hu
          exact Quotient.sound (Relation.EqvGen.trans _ _ _ h1 hux).symm
        · right
          have h1 : (M.deleteEdge d).SameComp v₀ u := by
            apply (M.deleteEdge d).sameComp_of_sameCycle_σ
            rw [M.deleteEdge_σ_sameCycle]; exact hv₀.symm.trans hu
          exact Quotient.sound (Relation.EqvGen.trans _ _ _ h1 hux).symm
      · rintro (h | h)
        · have h1 := M.sameComp_deleteEdge_imp d (Quotient.exact h)
          exact Quotient.sound (Relation.EqvGen.trans _ _ _ h1 (M.sameComp_of_sameCycle_σ hu₀.symm))
        · have h1 := M.sameComp_deleteEdge_imp d (Quotient.exact h)
          have h2 : M.SameComp v₀.1.1 d :=
            Relation.EqvGen.trans _ _ _ (M.sameComp_of_sameCycle_σ hv₀.symm)
              (Relation.EqvGen.symm _ _ (M.sameComp_α d))
          exact Quotient.sound (Relation.EqvGen.trans _ _ _ h1 h2)
    rw [hset, Finset.card_pair hq_ne] at hcard_sum
    omega

/-- **Euler's Inequality for Combinatorial Maps**: every finite combinatorial map satisfies
`2V - |D| + 2F ≤ 4C`. -/
theorem euler_ineq (M : CombMap) : M.eulerChar ≤ 4 * (M.numComps : ℤ) := by
  induction hn : Fintype.card M.D using Nat.strong_induction_on generalizing M with
  | h m ih =>
    by_cases hempty : IsEmpty M.D
    · have hV : M.numVerts = 0 := numOrbits_eq_zero_of_isEmpty M.σ
      have hF : M.numFaces = 0 := numOrbits_eq_zero_of_isEmpty M.φ
      have hC : M.numComps = 0 := by
        classical
        unfold numComps
        have : IsEmpty (Quotient M.compSetoid) :=
          ⟨fun q ↦ Quotient.inductionOn q fun x ↦ isEmptyElim x⟩
        exact Fintype.card_eq_zero
      have hD : Fintype.card M.D = 0 := Fintype.card_eq_zero
      simp [eulerChar, hV, hF, hC]
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨d⟩ := hempty
      set M' := M.deleteEdge d
      have hcard : Fintype.card M'.D + 2 = Fintype.card M.D := M.deleteEdge_card d
      have hih : M'.eulerChar ≤ 4 * (M'.numComps : ℤ) := ih (Fintype.card M'.D) (by omega) M' rfl
      set d' : { x : M.D // x ≠ d } := ⟨M.α d, M.α_ne d⟩
      set ψ : Perm M.D := M.φ * swap d (M.α d)
      have hψ_d : ψ d = M.σ d := by
        simp [ψ, φ, Perm.mul_apply, swap_apply_left, M.α_invol]
      have hψ_ad : ψ (M.α d) = M.σ (M.α d) := by
        simp [ψ, φ, Perm.mul_apply, swap_apply_right]
      have hF_eq : M'.numFaces = numOrbits (deletePerm (deletePerm ψ d) d') := by
        unfold numFaces; rw [M.deleteEdge_φ_eq d]; rfl
      have hV_eq : M'.numVerts = numOrbits (deletePerm (deletePerm M.σ d) d') := rfl
      obtain ⟨hc_iso, hc_nonbridge, hc_bridge⟩ := M.numComps_deleteEdge_cases d
      by_cases hVd : ∃ u : M'.D, M.σ.SameCycle d u.1.1
      · by_cases hVad : ∃ v : M'.D, M.σ.SameCycle (M.α d) v.1.1
        · -- Case 3: Both ends have other darts (`Vd ∧ Vad`).
          obtain ⟨u1, hu1⟩ := hVd
          obtain ⟨v1, hv1⟩ := hVad
          have hσd_ne : M.σ d ≠ d := fun h ↦ u1.1.2 (hu1.eq_of_left h).symm
          have hσ1_ne : deletePerm M.σ d d' ≠ d' := by
            intro hfix
            have h1 : (deletePerm M.σ d).SameCycle d' v1.1 :=
              (sameCycle_deletePerm M.σ d d' v1.1).mpr hv1
            exact v1.2 (h1.eq_of_left hfix).symm
          have hV : M'.numVerts = M.numVerts := by
            rw [hV_eq, numOrbits_deletePerm_not_fixed _ hσ1_ne,
              numOrbits_deletePerm_not_fixed _ hσd_ne]; rfl
          have hψd_ne : ψ d ≠ d := by rw [hψ_d]; exact hσd_ne
          have hψ1_ne : deletePerm ψ d d' ≠ d' := by
            intro hfix
            have hv : (deletePerm ψ d d').1 = M.α d := congrArg Subtype.val hfix
            rw [deletePerm_val] at hv
            change (if ψ (M.α d) = d then ψ d else ψ (M.α d)) = M.α d at hv
            rw [hψ_ad, hψ_d] at hv
            split_ifs at hv with h1
            · -- `M.σ (M.α d) = d` and `M.σ d = M.α d`, impossible since `u1` is in `d`'s `σ`-orbit!
              have h2 : M.σ.SameCycle d u1.1.1 := hu1
              obtain ⟨k, hk⟩ := h2.exists_nat_pow_eq
              have hmem : ∀ n, (M.σ ^ n) d = d ∨ (M.σ ^ n) d = M.α d := by
                intro n
                induction n with
                | zero => exact Or.inl rfl
                | succ n ihn =>
                  rw [pow_succ', Perm.mul_apply]
                  rcases ihn with h | h
                  · exact Or.inr (h.symm ▸ hv)
                  · exact Or.inl (h.symm ▸ h1)
              rcases hmem k with h | h
              · exact u1.1.2 (hk.symm.trans h)
              · exact u1.2 (Subtype.ext (hk.symm.trans h))
            · exact v1.2 (Subtype.ext (hv1.eq_of_left hv).symm)
          have hF_del : M'.numFaces = numOrbits ψ := by
            rw [hF_eq, numOrbits_deletePerm_not_fixed _ hψ1_ne,
              numOrbits_deletePerm_not_fixed _ hψd_ne]
          by_cases hbr : ∃ u v : M'.D,
              M.σ.SameCycle d u.1.1 ∧ M.σ.SameCycle (M.α d) v.1.1 ∧ ¬ M'.SameComp u v
          · obtain ⟨u, v, hu, hv, hdis⟩ := hbr
            have hC : M'.numComps = M.numComps + 1 := hc_bridge ⟨u, v, hu, hv, hdis⟩
            have hφ_sc : M.φ.SameCycle d (M.α d) := M.sameCycle_φ_of_disconnected_ends d hu hv hdis
            have hF : M'.numFaces = M.numFaces + 1 := by
              rw [hF_del]; exact numOrbits_mul_swap_sameCycle M.φ (M.α_ne d).symm hφ_sc
            unfold eulerChar at hih ⊢
            omega
          · push Not at hbr
            have hC : M'.numComps = M.numComps := hc_nonbridge (Or.inl ⟨u1, hu1⟩) hbr
            by_cases hφ_sc : M.φ.SameCycle d (M.α d)
            · have hF : M'.numFaces = M.numFaces + 1 := by
                rw [hF_del]; exact numOrbits_mul_swap_sameCycle M.φ (M.α_ne d).symm hφ_sc
              unfold eulerChar at hih ⊢; omega
            · have hF : M'.numFaces + 1 = M.numFaces := by
                rw [hF_del]; exact numOrbits_mul_swap_not_sameCycle M.φ (M.α_ne d).symm hφ_sc
              unfold eulerChar at hih ⊢; omega
        · -- Case 2a: `Vd ∧ ¬ Vad` (leaf at `M.α d`).
          obtain ⟨u1, hu1⟩ := hVd
          have hσd_ne : M.σ d ≠ d := fun h ↦ u1.1.2 (hu1.eq_of_left h).symm
          have hσad_fix : M.σ (M.α d) = M.α d := by
            by_contra hne
            by_cases h1 : M.σ (M.α d) = d
            · apply hVad
              refine ⟨u1, ?_⟩
              exact (h1 ▸ Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans hu1
            · exact hVad ⟨M.toDeleteEdge d (M.σ (M.α d)) h1 hne,
                Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl⟩
          have hσ1_fix : deletePerm M.σ d d' = d' := by
            apply Subtype.ext; rw [deletePerm_val]
            change (if M.σ (M.α d) = d then M.σ d else M.σ (M.α d)) = M.α d
            simp [hσad_fix, M.α_ne d]
          have hV : M'.numVerts + 1 = M.numVerts := by
            rw [hV_eq, numOrbits_deletePerm_fixed _ hσ1_fix,
              numOrbits_deletePerm_not_fixed _ hσd_ne]; rfl
          have hφ_sc : M.φ.SameCycle d (M.α d) := ⟨(1 : ℕ), by simp [φ, hσad_fix]⟩
          have hψ_orbits : numOrbits ψ = M.numFaces + 1 :=
            numOrbits_mul_swap_sameCycle M.φ (M.α_ne d).symm hφ_sc
          have hψd_ne : ψ d ≠ d := by rw [hψ_d]; exact hσd_ne
          have hψ1_fix : deletePerm ψ d d' = d' := by
            apply Subtype.ext; rw [deletePerm_val]
            change (if ψ (M.α d) = d then ψ d else ψ (M.α d)) = M.α d
            simp [hψ_ad, hσad_fix, M.α_ne d]
          have hF : M'.numFaces = M.numFaces := by
            have h1 := numOrbits_deletePerm_fixed (deletePerm ψ d) hψ1_fix
            rw [numOrbits_deletePerm_not_fixed ψ hψd_ne, hψ_orbits, ← hF_eq] at h1
            omega
          have hC : M'.numComps = M.numComps :=
            hc_nonbridge (Or.inl ⟨u1, hu1⟩) (fun _ v _ hv ↦ absurd ⟨v, hv⟩ hVad)
          unfold eulerChar at hih ⊢; omega
      · by_cases hVad : ∃ v : M'.D, M.σ.SameCycle (M.α d) v.1.1
        · -- Case 2b: `¬ Vd ∧ Vad` (leaf at `d`).
          obtain ⟨v1, hv1⟩ := hVad
          have hσd_fix : M.σ d = d := by
            by_contra hne
            by_cases h1 : M.σ d = M.α d
            · apply hVd
              refine ⟨v1, ?_⟩
              exact (h1 ▸ Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans hv1
            · exact hVd ⟨M.toDeleteEdge d (M.σ d) hne h1,
                Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl⟩
          have hσ1_ne : deletePerm M.σ d d' ≠ d' := by
            intro hfix
            have h1 : (deletePerm M.σ d).SameCycle d' v1.1 :=
              (sameCycle_deletePerm M.σ d d' v1.1).mpr hv1
            exact v1.2 (h1.eq_of_left hfix).symm
          have hV : M'.numVerts + 1 = M.numVerts := by
            rw [hV_eq, numOrbits_deletePerm_not_fixed _ hσ1_ne,
              numOrbits_deletePerm_fixed _ hσd_fix]; rfl
          have hφ_sc : M.φ.SameCycle d (M.α d) :=
            Perm.SameCycle.symm ⟨(1 : ℕ), by simp [φ, hσd_fix, M.α_invol]⟩
          have hψ_orbits : numOrbits ψ = M.numFaces + 1 :=
            numOrbits_mul_swap_sameCycle M.φ (M.α_ne d).symm hφ_sc
          have hψd_fix : ψ d = d := by rw [hψ_d]; exact hσd_fix
          have hψ1_ne : deletePerm ψ d d' ≠ d' := by
            intro hfix
            have hv : (deletePerm ψ d d').1 = M.α d := congrArg Subtype.val hfix
            rw [deletePerm_val] at hv
            change (if ψ (M.α d) = d then ψ d else ψ (M.α d)) = M.α d at hv
            have hne_d : M.σ (M.α d) ≠ d := fun h ↦ M.α_ne d (M.σ.injective (h.trans hσd_fix.symm))
            simp only [hψ_ad, hne_d, ↓reduceIte] at hv
            exact v1.2 (Subtype.ext (hv1.eq_of_left hv).symm)
          have hF : M'.numFaces = M.numFaces := by
            have h1 := numOrbits_deletePerm_not_fixed (deletePerm ψ d) hψ1_ne
            have h2 := numOrbits_deletePerm_fixed ψ hψd_fix
            rw [← hF_eq] at h1; rw [hψ_orbits] at h2; omega
          have hC : M'.numComps = M.numComps :=
            hc_nonbridge (Or.inr ⟨v1, hv1⟩) (fun u _ hu _ ↦ absurd ⟨u, hu⟩ hVd)
          unfold eulerChar at hih ⊢; omega
        · -- Case 1: `¬ Vd ∧ ¬ Vad` (isolated 1-edge component).
          have hC : M'.numComps + 1 = M.numComps := hc_iso ⟨hVd, hVad⟩
          have hσd_mem : M.σ d = d ∨ M.σ d = M.α d := by
            by_contra hnot
            push Not at hnot
            exact hVd ⟨M.toDeleteEdge d (M.σ d) hnot.1 hnot.2,
              Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl⟩
          rcases hσd_mem with hσd_fix | hσd_ad
          · -- Subcase 1a: `M.σ d = d` and `M.σ (M.α d) = M.α d` (isolated segment).
            have hσad_fix : M.σ (M.α d) = M.α d := by
              by_contra hne
              have hne_d : M.σ (M.α d) ≠ d := fun h ↦
                M.α_ne d (M.σ.injective (h.trans hσd_fix.symm))
              exact hVad ⟨M.toDeleteEdge d (M.σ (M.α d)) hne_d hne,
                Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl⟩
            have hσ1_fix : deletePerm M.σ d d' = d' := by
              apply Subtype.ext; rw [deletePerm_val]
              change (if M.σ (M.α d) = d then M.σ d else M.σ (M.α d)) = M.α d
              simp [hσad_fix, M.α_ne d]
            have hV : M'.numVerts + 2 = M.numVerts := by
              have h1 := numOrbits_deletePerm_fixed (deletePerm M.σ d) hσ1_fix
              have h2 := numOrbits_deletePerm_fixed M.σ hσd_fix
              rw [← hV_eq] at h1; change numOrbits (deletePerm M.σ d) + 1 = M.numVerts at h2
              omega
            have hφ_sc : M.φ.SameCycle d (M.α d) := ⟨(1 : ℕ), by simp [φ, hσad_fix]⟩
            have hψ_orbits : numOrbits ψ = M.numFaces + 1 :=
              numOrbits_mul_swap_sameCycle M.φ (M.α_ne d).symm hφ_sc
            have hψd_fix : ψ d = d := by rw [hψ_d]; exact hσd_fix
            have hψ1_fix : deletePerm ψ d d' = d' := by
              apply Subtype.ext; rw [deletePerm_val]
              change (if ψ (M.α d) = d then ψ d else ψ (M.α d)) = M.α d
              simp [hψ_ad, hσad_fix, M.α_ne d]
            have hF : M'.numFaces + 1 = M.numFaces := by
              have h1 := numOrbits_deletePerm_fixed (deletePerm ψ d) hψ1_fix
              have h2 := numOrbits_deletePerm_fixed ψ hψd_fix
              rw [← hF_eq] at h1; rw [hψ_orbits] at h2; omega
            unfold eulerChar at hih ⊢; omega
          · -- Subcase 1b: `M.σ d = M.α d` and `M.σ (M.α d) = d` (isolated 1-edge loop).
            have hσad_d : M.σ (M.α d) = d := by
              by_contra hne_d
              have hne_ad : M.σ (M.α d) ≠ M.α d := fun h ↦
                (M.α_ne d).symm (M.σ.injective (hσd_ad.trans h.symm))
              exact hVad ⟨M.toDeleteEdge d (M.σ (M.α d)) hne_d hne_ad,
                Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl⟩
            have hσd_ne : M.σ d ≠ d := by rw [hσd_ad]; exact M.α_ne d
            have hσ1_fix : deletePerm M.σ d d' = d' := by
              apply Subtype.ext; rw [deletePerm_val]
              change (if M.σ (M.α d) = d then M.σ d else M.σ (M.α d)) = M.α d
              simp [hσad_d, hσd_ad]
            have hV : M'.numVerts + 1 = M.numVerts := by
              have h1 := numOrbits_deletePerm_fixed (deletePerm M.σ d) hσ1_fix
              rw [numOrbits_deletePerm_not_fixed M.σ hσd_ne, ← hV_eq] at h1
              exact h1
            have hφ_not : ¬ M.φ.SameCycle d (M.α d) := by
              intro h
              have hfix : M.φ d = d := by simp [φ, hσad_d]
              exact (M.α_ne d).symm (h.eq_of_left hfix)
            have hψ_orbits : numOrbits ψ + 1 = M.numFaces :=
              numOrbits_mul_swap_not_sameCycle M.φ (M.α_ne d).symm hφ_not
            have hψd_ne : ψ d ≠ d := by rw [hψ_d]; exact hσd_ne
            have hψ1_fix : deletePerm ψ d d' = d' := by
              apply Subtype.ext; rw [deletePerm_val]
              change (if ψ (M.α d) = d then ψ d else ψ (M.α d)) = M.α d
              simp [hψ_ad, hσad_d, hψ_d, hσd_ad]
            have hF : M'.numFaces + 2 = M.numFaces := by
              have h1 := numOrbits_deletePerm_fixed (deletePerm ψ d) hψ1_fix
              rw [numOrbits_deletePerm_not_fixed ψ hψd_ne, ← hF_eq] at h1
              omega
            unfold eulerChar at hih ⊢; omega

/-! ### Section 3: Connected-Component Decomposition and Planarity of Components -/

/-- Restrict a combinatorial map `M` to the connected component of a dart `d₀`. -/
noncomputable def restrictComp (M : CombMap) (d₀ : M.D) : CombMap :=
  letI : DecidablePred (M.SameComp d₀) := Classical.decPred _
  M.restrictPred (M.SameComp d₀)
    (fun _ h ↦ Relation.EqvGen.trans _ _ _ h (M.sameComp_α _))
    (fun _ h ↦ Relation.EqvGen.trans _ _ _ h (M.sameComp_σ _))

lemma restrictComp_connected (M : CombMap) (d₀ : M.D) :
    (M.restrictComp d₀).numComps = 1 := by
  classical
  have h1 : ∀ x y : (M.restrictComp d₀).D, (M.restrictComp d₀).SameComp x y := by
    intro x y
    have hxy : M.SameComp x.1 y.1 :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.2) y.2
    suffices ∀ a b : M.D, M.SameComp a b →
        ∀ (ha : M.SameComp d₀ a) (hb : M.SameComp d₀ b),
          (M.restrictComp d₀).SameComp ⟨a, ha⟩ ⟨b, hb⟩ from this x.1 y.1 hxy x.2 y.2
    intro a b hab
    induction hab with
    | rel u v huv =>
      intro hu hv
      rcases huv with rfl | rfl
      · exact (M.restrictComp d₀).sameComp_α ⟨u, hu⟩
      · exact (M.restrictComp d₀).sameComp_σ ⟨u, hu⟩
    | refl _ => intro hu hv; exact Relation.EqvGen.refl _
    | symm u v _ ih => intro hu hv; exact Relation.EqvGen.symm _ _ (ih hv hu)
    | trans u v w h1 _ ih1 ih2 =>
      intro hu hw
      have hv : M.SameComp d₀ v := Relation.EqvGen.trans _ _ _ hu h1
      exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
  unfold numComps
  exact Fintype.card_eq_one_iff.mpr
    ⟨Quotient.mk _ ⟨d₀, Relation.EqvGen.refl d₀⟩,
      fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound (h1 x _)⟩

/-- Disjoint union of two combinatorial maps (used for component splitting and wedges). -/
def sumMap (M₁ M₂ : CombMap) : CombMap where
  D := M₁.D ⊕ M₂.D
  α := Equiv.sumCongr M₁.α M₂.α
  σ := Equiv.sumCongr M₁.σ M₂.σ
  α_invol := fun x ↦ by cases x <;> simp [M₁.α_invol, M₂.α_invol]
  α_ne := fun x ↦ by cases x <;> simp [M₁.α_ne, M₂.α_ne]

lemma numOrbits_sumCongr {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂]
    (π₁ : Perm D₁) (π₂ : Perm D₂) :
    numOrbits (Equiv.sumCongr π₁ π₂) = numOrbits π₁ + numOrbits π₂ := by
  classical
  unfold numOrbits
  rw [← Fintype.card_sum]
  apply Fintype.card_congr
  have hpow : ∀ (k : ℤ), (Equiv.sumCongr π₁ π₂) ^ k = Equiv.sumCongr (π₁ ^ k) (π₂ ^ k) := by
    intro k
    induction k using Int.induction_on with
    | zero => ext x; cases x <;> rfl
    | succ n ih =>
      rw [zpow_add, zpow_one, ih, zpow_add, zpow_one, zpow_add, zpow_one]
      ext x; cases x <;> rfl
    | pred n ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, zpow_add, zpow_neg_one, zpow_add,
        zpow_neg_one]
      ext x; cases x <;> rfl
  refine
    { toFun := Quotient.lift
        (fun x ↦ match x with
          | Sum.inl a => Sum.inl (Quotient.mk _ a)
          | Sum.inr b => Sum.inr (Quotient.mk _ b))
        (by
          rintro (a₁ | b₁) (a₂ | b₂) ⟨k, hk⟩
          · rw [hpow] at hk; simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hk
            exact congrArg Sum.inl (Quotient.sound ⟨k, hk⟩)
          · rw [hpow] at hk; simp at hk
          · rw [hpow] at hk; simp at hk
          · rw [hpow] at hk; simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hk
            exact congrArg Sum.inr (Quotient.sound ⟨k, hk⟩))
      invFun := Sum.elim
        (Quotient.lift (fun a ↦ Quotient.mk _ (Sum.inl a)) fun a₁ a₂ ⟨k, hk⟩ ↦
          Quotient.sound ⟨k, by rw [hpow]; simp [hk]⟩)
        (Quotient.lift (fun b ↦ Quotient.mk _ (Sum.inr b)) fun b₁ b₂ ⟨k, hk⟩ ↦
          Quotient.sound ⟨k, by rw [hpow]; simp [hk]⟩)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by
        rcases s with q₁ | q₂
        · exact Quotient.inductionOn q₁ fun _ ↦ rfl
        · exact Quotient.inductionOn q₂ fun _ ↦ rfl }

/-- Partitioning `M` into the component of `d₀` and its complement preserves Euler characteristic
additively, so every connected component of a planar map is connected and planar. -/
theorem isPlanar_restrictComp (M : CombMap) (hP : M.IsPlanar) (d₀ : M.D) :
    (M.restrictComp d₀).IsPlanar ∧ (M.restrictComp d₀).numComps = 1 := by
  classical
  let P : M.D → Prop := M.SameComp d₀
  let M₁ := M.restrictComp d₀
  let M₂ := M.restrictPred (fun d ↦ ¬ P d)
    (fun d h h' ↦ h (Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ (M.sameComp_α d))))
    (fun d h h' ↦ h (Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ (M.sameComp_σ d))))
  let e : M.D ≃ M₁.D ⊕ M₂.D :=
    { toFun := fun d ↦ if h : P d then Sum.inl ⟨d, h⟩ else Sum.inr ⟨d, h⟩
      invFun := fun x ↦ match x with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun d ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨d, hd⟩ | ⟨d, hd⟩ <;> simp [P, hd] }
  have hσ_eq : e.permCongr M.σ = Equiv.sumCongr M₁.σ M₂.σ := by
    ext x; rw [Equiv.permCongr_apply, Equiv.sumCongr_apply]
    rcases x with ⟨d, hd⟩ | ⟨d, hd⟩
    · have h1 : P (M.σ d) := Relation.EqvGen.trans _ _ _ hd (M.sameComp_σ d)
      dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.map_inl]
      simp only [h1, ↓reduceDIte]; rfl
    · have h1 : ¬ P (M.σ d) := fun h ↦
        hd (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (M.sameComp_σ d)))
      dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.map_inr]
      simp only [h1, ↓reduceDIte]; rfl
  have hφ_eq : e.permCongr M.φ = Equiv.sumCongr M₁.φ M₂.φ := by
    ext x; rw [Equiv.permCongr_apply, Equiv.sumCongr_apply]
    rcases x with ⟨d, hd⟩ | ⟨d, hd⟩
    · have h1 : P (M.φ d) := Relation.EqvGen.trans _ _ _ hd (M.sameComp_φ d)
      dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.map_inl]
      simp only [h1, ↓reduceDIte]; rfl
    · have h1 : ¬ P (M.φ d) := fun h ↦
        hd (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (M.sameComp_φ d)))
      dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.map_inr]
      simp only [h1, ↓reduceDIte]; rfl
  have hV : M.numVerts = M₁.numVerts + M₂.numVerts := by
    unfold numVerts; rw [← numOrbits_congr e M.σ, hσ_eq, numOrbits_sumCongr]
  have hF : M.numFaces = M₁.numFaces + M₂.numFaces := by
    unfold numFaces; rw [← numOrbits_congr e M.φ, hφ_eq, numOrbits_sumCongr]
  have hD : Fintype.card M.D = Fintype.card M₁.D + Fintype.card M₂.D := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hC1 : M₁.numComps = 1 := M.restrictComp_connected d₀
  have hC : M.numComps = M₁.numComps + M₂.numComps := by
    rw [hC1]; unfold numComps
    let q0 : Quotient M.compSetoid := Quotient.mk M.compSetoid d₀
    let g : Quotient M₂.compSetoid → { q : Quotient M.compSetoid // q ≠ q0 } :=
      Quotient.lift
        (fun x : M₂.D ↦ (⟨Quotient.mk M.compSetoid x.1, fun h ↦ x.2 (Quotient.exact h).symm⟩ :
          { q : Quotient M.compSetoid // q ≠ q0 }))
        (by
          intro a b hab; apply Subtype.ext; apply Quotient.sound
          induction hab with
          | rel u v huv =>
            rcases huv with rfl | rfl
            · exact M.sameComp_α u.1
            · exact M.sameComp_σ u.1
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
    have hbij : Function.Bijective g := by
      constructor
      · intro q₁ q₂ h
        refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) h
        have hM : M.SameComp a.1 b.1 := Quotient.exact (congrArg Subtype.val hab)
        apply Quotient.sound
        suffices ∀ u v : M.D, M.SameComp u v →
            ∀ (hu : ¬ P u) (hv : ¬ P v), M₂.SameComp ⟨u, hu⟩ ⟨v, hv⟩ from this a.1 b.1 hM a.2 b.2
        intro u v huv
        induction huv with
        | rel x y hxy =>
          intro hx hy
          rcases hxy with rfl | rfl
          · exact M₂.sameComp_α ⟨x, hx⟩
          · exact M₂.sameComp_σ ⟨x, hx⟩
        | refl _ => intro hx hy; exact Relation.EqvGen.refl _
        | symm _ _ _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
        | trans x y z h1 _ ih1 ih2 =>
          intro hx hz
          have hy : ¬ P y := fun h ↦
            hx (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h1))
          exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)
      · rintro ⟨q, hq⟩
        refine Quotient.inductionOn q (fun a ha ↦ ?_) hq
        have hna : ¬ P a := fun h ↦ ha (Quotient.sound h.symm)
        exact ⟨Quotient.mk _ ⟨a, hna⟩, rfl⟩
    have hcard := Fintype.card_of_bijective hbij
    have hcompl : Fintype.card { q : Quotient M.compSetoid // q ≠ q0 } =
        Fintype.card (Quotient M.compSetoid) - 1 := by
      simp
    rw [hcompl] at hcard
    have hpos : 0 < Fintype.card (Quotient M.compSetoid) := Fintype.card_pos_iff.mpr ⟨q0⟩
    omega
  have heul_add : M.eulerChar = M₁.eulerChar + M₂.eulerChar := by
    unfold eulerChar; omega
  have hineq1 : M₁.eulerChar ≤ 4 * (M₁.numComps : ℤ) := M₁.euler_ineq
  have hineq2 : M₂.eulerChar ≤ 4 * (M₂.numComps : ℤ) := M₂.euler_ineq
  have hP' : M₁.eulerChar + M₂.eulerChar = 4 * (M₁.numComps : ℤ) + 4 * (M₂.numComps : ℤ) := by
    unfold IsPlanar at hP; omega
  exact ⟨by change M₁.eulerChar = 4 * (M₁.numComps : ℤ); omega, hC1⟩

end CombMap

end Ivanov.Proof
