/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Dichotomy
public import Order.Linear.Z2FreeZ.PingPongBarriers
public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Barriers.Statement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared lattice, simultaneous diagonalization, and finite-index helpers

Reusable API for Theorems 3, 5, 6, and 7:
* `finiteIndex_subgroup_iso_z2`: every finite-index subgroup of `Δ ≅ ℤ²` is isomorphic to `ℤ²`.
* `exists_simultaneous_diag_real`: every non-unipotent `Δ ≅ ℤ² ≤ SL₃(ℤ)` is simultaneously
  diagonalizable over `ℝ` by some `P : GL₃(ℝ)`.
* `diagVal`: eigenvalue API in a diagonalizing basis `P`.
* `exists_sq_ratio_near_and_small`: rank-2 Dirichlet lattice approximation producing `δ ∈ Δ⁺ \ {1}`
  with `d_i(δ)/d_j(δ)` arbitrarily close to any target `R > 0` and `d_k(δ)/d_j(δ)` arbitrarily small.
-/

@[expose] public section

namespace Z2Z2.LatticeUtil

open Matrix Polynomial Z2Z Z2Z.RankOne Z2Z.Dichotomy Z2Z2

/-! ### Finite-index subgroups of `ℤ²` -/

/-- Every finite-index subgroup of `ℤ × ℤ` is additively isomorphic to `ℤ × ℤ`. -/
private lemma finiteIndex_addSubgroup_int_prod_int (H : AddSubgroup (ℤ × ℤ))
    (hH : H.FiniteIndex) :
    Nonempty (H ≃+ ℤ × ℤ) := by
  have : H.FiniteIndex := hH
  -- Step 1: Existence of positive multiples `(n, 0) ∈ H` and `(0, m) ∈ H`.
  have hpos_x : ∃ a : ℕ, 0 < a ∧ ((a : ℤ), (0 : ℤ)) ∈ H := by
    haveI : Finite ((ℤ × ℤ) ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => QuotientAddGroup.mk (s := H) ((n : ℤ), (0 : ℤ)))
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hmem : -((n₁ : ℤ), (0 : ℤ)) + ((n₂ : ℤ), (0 : ℤ)) ∈ H := QuotientAddGroup.eq.mp heq
    refine ⟨n₂ - n₁, by omega, ?_⟩
    convert hmem using 1
    ext <;> simp; omega
  have hpos_y : ∃ b : ℕ, 0 < b ∧ ∃ c : ℤ, (c, (b : ℤ)) ∈ H := by
    haveI : Finite ((ℤ × ℤ) ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => QuotientAddGroup.mk (s := H) ((0 : ℤ), (n : ℤ)))
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hmem : -((0 : ℤ), (n₁ : ℤ)) + ((0 : ℤ), (n₂ : ℤ)) ∈ H := QuotientAddGroup.eq.mp heq
    refine ⟨n₂ - n₁, by omega, 0, ?_⟩
    convert hmem using 1
    ext <;> simp; omega
  -- Step 2: Minimal positive `a` with `(a, 0) ∈ H` and minimal positive `b` with `(c, b) ∈ H`.
  classical
  let a : ℕ := Nat.find hpos_x
  have ha_spec : 0 < a ∧ ((a : ℤ), (0 : ℤ)) ∈ H := Nat.find_spec hpos_x
  have ha_min : ∀ n : ℕ, 0 < n → ((n : ℤ), (0 : ℤ)) ∈ H → a ≤ n :=
    fun n hn hmem => Nat.find_min' hpos_x ⟨hn, hmem⟩
  let b : ℕ := Nat.find hpos_y
  have hb_spec : 0 < b ∧ ∃ c : ℤ, (c, (b : ℤ)) ∈ H := Nat.find_spec hpos_y
  have hb_min : ∀ n : ℕ, 0 < n → (∃ c : ℤ, (c, (n : ℤ)) ∈ H) → b ≤ n :=
    fun n hn hmem => Nat.find_min' hpos_y ⟨hn, hmem⟩
  obtain ⟨c, hcb⟩ := hb_spec.2
  -- Divisibility consequences of minimality:
  have ha_dvd : ∀ x : ℤ, (x, (0 : ℤ)) ∈ H → (a : ℤ) ∣ x := by
    intro x hx
    set r : ℤ := x % (a : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg x (by exact_mod_cast ha_spec.1.ne')
    have hr_lt : r < (a : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast ha_spec.1)
    have hr_mem : (r, (0 : ℤ)) ∈ H := by
      have hq := H.sub_mem hx (H.zsmul_mem ha_spec.2 (x / (a : ℤ)))
      convert hq using 1
      ext
      · change r = x - (x / (a : ℤ)) * (a : ℤ)
        have := Int.mul_ediv_add_emod x (a : ℤ)
        dsimp only [r]; linarith
      · simp
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hr_pos : 0 < r.toNat := by omega
      have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hle := ha_min r.toNat hr_pos (by rwa [hr_eq])
      omega
  have hb_dvd : ∀ x y : ℤ, (x, y) ∈ H → (b : ℤ) ∣ y := by
    intro x y hxy
    set r : ℤ := y % (b : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg y (by exact_mod_cast hb_spec.1.ne')
    have hr_lt : r < (b : ℤ) := Int.emod_lt_of_pos y (by exact_mod_cast hb_spec.1)
    have hr_mem : (x - (y / (b : ℤ)) * c, r) ∈ H := by
      have hq := H.sub_mem hxy (H.zsmul_mem hcb (y / (b : ℤ)))
      convert hq using 1
      ext
      · change x - (y / (b : ℤ)) * c = x - (y / (b : ℤ)) * c; rfl
      · change r = y - (y / (b : ℤ)) * (b : ℤ)
        have := Int.mul_ediv_add_emod y (b : ℤ)
        dsimp only [r]; linarith
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hr_pos : 0 < r.toNat := by omega
      have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hle := hb_min r.toNat hr_pos ⟨_, by rwa [hr_eq]⟩
      omega
  -- Step 3: Explicit additive isomorphism `ℤ × ℤ →+ H`, `(k, l) ↦ k • (a, 0) + l • (c, b)`.
  let φ : ℤ × ℤ →+ H :=
    { toFun := fun p => ⟨(p.1 * (a : ℤ) + p.2 * c, p.2 * (b : ℤ)), by
        have h := H.add_mem (H.zsmul_mem ha_spec.2 p.1) (H.zsmul_mem hcb p.2)
        convert h using 1
        ext <;> simp [zsmul_eq_mul]⟩
      map_zero' := by apply Subtype.ext; ext <;> simp
      map_add' := fun p q => by
        apply Subtype.ext; ext <;> simp <;> ring }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hx : p.1 * (a : ℤ) + p.2 * c = q.1 * (a : ℤ) + q.2 * c :=
        congrArg (fun z : H => z.1.1) hpq
      have hy : p.2 * (b : ℤ) = q.2 * (b : ℤ) :=
        congrArg (fun z : H => z.1.2) hpq
      have hb_ne : (b : ℤ) ≠ 0 := by exact_mod_cast hb_spec.1.ne'
      have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast ha_spec.1.ne'
      have h2 : p.2 = q.2 := mul_right_cancel₀ hb_ne hy
      rw [h2] at hx
      have h1 : p.1 = q.1 := mul_right_cancel₀ ha_ne (by linarith)
      exact Prod.ext h1 h2
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨l, hl⟩ := hb_dvd x y hxy
      have hrem : (x - l * c, (0 : ℤ)) ∈ H := by
        have h := H.sub_mem hxy (H.zsmul_mem hcb l)
        convert h using 1
        ext
        · simp [zsmul_eq_mul]
        · simp [zsmul_eq_mul, hl, mul_comm]
      obtain ⟨k, hk⟩ := ha_dvd (x - l * c) hrem
      refine ⟨(k, l), ?_⟩
      apply Subtype.ext; ext
      · change k * (a : ℤ) + l * c = x; linarith
      · change l * (b : ℤ) = y; linarith
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Any finite-index subgroup `Δ' ≤ Δ` of `Δ ≅ ℤ²` is itself isomorphic to `ℤ²`. -/
theorem finiteIndex_subgroup_iso_z2
    {G : Type*} [Group G] {Δ Δ' : Subgroup G}
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hle : Δ' ≤ Δ) (hfi : (Δ'.subgroupOf Δ).FiniteIndex) :
    Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨eΔ⟩ := hΔ
  haveI : (Δ'.subgroupOf Δ).FiniteIndex := hfi
  -- Push `Δ'.subgroupOf Δ` across `eΔ` to a finite-index subgroup of `Multiplicative (ℤ × ℤ)`.
  let K : Subgroup (Multiplicative (ℤ × ℤ)) := (Δ'.subgroupOf Δ).map eΔ.toMonoidHom
  have hK_fi : K.FiniteIndex := by
    haveI : Finite (Δ ⧸ Δ'.subgroupOf Δ) := Subgroup.finite_quotient_of_finiteIndex
    let g : (Δ ⧸ Δ'.subgroupOf Δ) → (Multiplicative (ℤ × ℤ) ⧸ K) :=
      Quotient.lift (fun x => QuotientGroup.mk (s := K) (eΔ x)) (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ Δ'.subgroupOf Δ := QuotientGroup.leftRel_apply.mp hab
        apply QuotientGroup.eq.mpr
        exact ⟨a⁻¹ * b, hmem, by simp⟩)
    have hg_surj : Function.Surjective g := by
      intro q
      refine QuotientGroup.induction_on q fun y => ?_
      exact ⟨QuotientGroup.mk (eΔ.symm y), by change QuotientGroup.mk (eΔ (eΔ.symm y)) = _; simp⟩
    haveI : Finite (Multiplicative (ℤ × ℤ) ⧸ K) := Finite.of_surjective g hg_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  -- View `K` as a finite-index `AddSubgroup (ℤ × ℤ)`.
  let H : AddSubgroup (ℤ × ℤ) :=
    { carrier := {p | Multiplicative.ofAdd p ∈ K}
      zero_mem' := K.one_mem
      add_mem' := fun {a b} ha hb => by
        change Multiplicative.ofAdd (a + b) ∈ K
        rw [ofAdd_add]; exact K.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        change Multiplicative.ofAdd (-a) ∈ K
        rw [ofAdd_neg]; exact K.inv_mem ha }
  have hH_fi : H.FiniteIndex := by
    haveI : K.FiniteIndex := hK_fi
    haveI : Finite (Multiplicative (ℤ × ℤ) ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    let f : (Multiplicative (ℤ × ℤ) ⧸ K) → ((ℤ × ℤ) ⧸ H) :=
      Quotient.lift (fun x => QuotientAddGroup.mk (Multiplicative.toAdd x)) (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
        apply QuotientAddGroup.eq.mpr
        change Multiplicative.ofAdd (-Multiplicative.toAdd a + Multiplicative.toAdd b) ∈ K
        simpa [ofAdd_add, ofAdd_neg] using hmem)
    have hf_surj : Function.Surjective f := by
      intro q
      refine QuotientAddGroup.induction_on q fun p => ?_
      exact ⟨QuotientGroup.mk (Multiplicative.ofAdd p), rfl⟩
    haveI : Finite ((ℤ × ℤ) ⧸ H) := Finite.of_surjective f hf_surj
    exact AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨eH⟩ := finiteIndex_addSubgroup_int_prod_int H hH_fi
  -- Compose `Δ' ≃* (Δ'.subgroupOf Δ) ≃* K ≃* Multiplicative H ≃* Multiplicative (ℤ × ℤ)`!
  let e1 : Δ' ≃* Δ'.subgroupOf Δ :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let e2 : Δ'.subgroupOf Δ ≃* K :=
    { toFun := fun x => ⟨eΔ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eΔ.symm y.1, by
        rcases y.2 with ⟨z, hz, hzy⟩
        have : eΔ.symm y.1 = z := by rw [← hzy]; simp
        rw [this]; exact hz⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun y => by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp }
  let e3 : K ≃* Multiplicative (ℤ × ℤ) :=
    { toFun := fun y => Multiplicative.ofAdd (eH ⟨Multiplicative.toAdd y.1, y.2⟩)
      invFun := fun p => ⟨Multiplicative.ofAdd (eH.symm (Multiplicative.toAdd p)).1,
        (eH.symm (Multiplicative.toAdd p)).2⟩
      left_inv := fun y => by
        apply Subtype.ext
        change Multiplicative.ofAdd (eH.symm (eH ⟨Multiplicative.toAdd y.1, y.2⟩)).1 = y.1
        simp
      right_inv := fun p => by
        change Multiplicative.ofAdd (eH ⟨(eH.symm (Multiplicative.toAdd p)).1,
          (eH.symm (Multiplicative.toAdd p)).2⟩) = p
        simp
      map_mul' := fun a b => by
        change Multiplicative.ofAdd (eH ⟨Multiplicative.toAdd (a.1 * b.1), _⟩) =
          Multiplicative.ofAdd (eH ⟨Multiplicative.toAdd a.1, a.2⟩) *
            Multiplicative.ofAdd (eH ⟨Multiplicative.toAdd b.1, b.2⟩)
        rw [← ofAdd_add, ← map_add]
        rfl }
  exact ⟨e1.trans (e2.trans e3)⟩

/-! ### Simultaneous real diagonalization of non-unipotent `Δ ≅ ℤ² ≤ SL₃(ℤ)` -/

/-- A monic real cubic `X³ - t X² + s X - 1` with strictly positive discriminant has three pairwise
distinct real roots. -/
private lemma three_distinct_real_roots_of_cubicDisc_pos
    (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) (hdisc : 0 < cubicDisc M) :
    ∃ r : Fin 3 → ℝ, Function.Injective r ∧
      ∀ k : Fin 3, (sl3MapMatrix ℝ M).charpoly.eval (r k) = 0 := by
  let pR : Polynomial ℝ := (sl3MapMatrix ℝ M).charpoly
  let pC : Polynomial ℂ := pR.map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := (Matrix.charpoly_monic _).map _
  have hpC_deg : pC.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  -- Split `pC` over the algebraically closed field `ℂ` into 3 linear factors!
  have hsplit : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = 3 := by
    rw [← hpC_deg]; exact Polynomial.splits_iff_card_roots.mp hsplit
  obtain ⟨z₀, z₁, z₂, hz_eq⟩ := Multiset.card_eq_three.mp hcard
  have hfac : pC = (X - C z₀) * (X - C z₁) * (X - C z₂) := by
    have hprod := hsplit.eq_prod_roots_of_monic hpC_monic
    rw [hz_eq] at hprod
    simpa [mul_assoc] using hprod
  -- Vieta identities over `ℂ`:
  have hpC_exp : pC = X ^ 3 - C (M.1.trace : ℂ) * X ^ 2 + C (principalMinors M : ℂ) * X - 1 := by
    dsimp only [pC, pR]
    rw [sl3MapMatrix_charpoly ℝ M]
    simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hexp : (X - C z₀) * (X - C z₁) * (X - C z₂) =
      X ^ 3 - C (z₀ + z₁ + z₂) * X ^ 2 +
      C (z₀ * z₁ + z₀ * z₂ + z₁ * z₂) * X - C (z₀ * z₁ * z₂) := by
    simp only [map_add, map_mul]; ring
  have heq_poly := hpC_exp.symm.trans (hfac.trans hexp)
  have hsum : z₀ + z₁ + z₂ = (M.1.trace : ℂ) := by
    have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 2) heq_poly
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h2
    norm_num at h2; linear_combination h2
  have hpair : z₀ * z₁ + z₀ * z₂ + z₁ * z₂ = (principalMinors M : ℂ) := by
    have h1 := congrArg (fun q : Polynomial ℂ => q.coeff 1) heq_poly
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h1
    norm_num at h1; linear_combination -h1
  have hprod : z₀ * z₁ * z₂ = 1 := by
    have h0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) heq_poly
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h0
    norm_num at h0; exact h0.symm
  have hdiscC : (cubicDisc M : ℂ) = ((z₀ - z₁) * (z₀ - z₂) * (z₁ - z₂)) ^ 2 :=
    cubicDisc_eq_sq_prod M hsum hpair hprod
  -- If any root had `im ≠ 0`, its conjugate would be a second root and the third would be real,
  -- making `((z₀ - z₁)(z₀ - z₂)(z₁ - z₂))^2 < 0`, contradicting `cubicDisc M > 0`!
  have hall_real : z₀.im = 0 ∧ z₁.im = 0 ∧ z₂.im = 0 := by
    -- Helper: if `z` is a root of `pC` with `z.im ≠ 0`, then `star z` is also a root ≠ `z`.
    have hconj_root : ∀ z : ℂ, pC.eval z = 0 → pC.eval (star z) = 0 := by
      intro z hz
      have h1 : pC.eval (star z) = star (pC.eval z) := by
        rw [hpC_exp]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
          Polynomial.eval_intCast, Complex.star_def, map_sub, map_add, map_mul, map_pow,
          map_one, map_intCast]
      rw [h1, hz, star_zero]
    have hroots_mem : ∀ z : ℂ, pC.eval z = 0 → z = z₀ ∨ z = z₁ ∨ z = z₂ := by
      intro z hz
      rw [hfac] at hz
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hz
      rcases hz with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hpair_neg : ∀ (a b c : ℂ), a.im ≠ 0 → b = star a → c.im = 0 →
        (cubicDisc M : ℂ) = ((a - b) * (a - c) * (b - c)) ^ 2 → False := by
      intro a b c him hb hc hdc
      have hre : (cubicDisc M : ℝ) = (((a - b) * (a - c) * (b - c)) ^ 2).re := by
        have := congrArg Complex.re hdc
        simpa using this
      have hcalc : (((a - b) * (a - c) * (b - c)) ^ 2).re =
          -4 * a.im ^ 2 * ((a.re - c.re) ^ 2 + a.im ^ 2) ^ 2 := by
        rw [hb]
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, hc]
        ring
      have hpos : (0 : ℝ) < (cubicDisc M : ℝ) := by exact_mod_cast hdisc
      have him2 : 0 < a.im ^ 2 := sq_pos_of_ne_zero him
      have hfac2 : 0 < ((a.re - c.re) ^ 2 + a.im ^ 2) ^ 2 :=
        sq_pos_of_pos (by nlinarith [sq_nonneg (a.re - c.re)])
      nlinarith
    have hno_im : ∀ z, (z = z₀ ∨ z = z₁ ∨ z = z₂) → z.im = 0 := by
      intro z hz
      by_contra him
      have hzeval : pC.eval z = 0 := by
        rw [hfac]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
        rcases hz with rfl | rfl | rfl <;> tauto
      have hsz_ne : star z ≠ z := by
        intro heq
        have := congrArg Complex.im heq
        simp only [Complex.star_def, Complex.conj_im] at this
        exact him (by linarith)
      have hsz_mem := hroots_mem (star z) (hconj_root z hzeval)
      have hsum_im : z₀.im + z₁.im + z₂.im = 0 := by
        have := congrArg Complex.im hsum
        simpa using this
      rcases hz with h0 | h1 | h2
      · rw [h0] at him hsz_ne hsz_mem
        rcases hsz_mem with h | h | h
        · exact hsz_ne h
        · have hc : z₂.im = 0 := by
            have : z₁.im = -z₀.im := by rw [← h]; simp
            linarith
          exact hpair_neg z₀ z₁ z₂ him h.symm hc hdiscC
        · have hc : z₁.im = 0 := by
            have : z₂.im = -z₀.im := by rw [← h]; simp
            linarith
          exact hpair_neg z₀ z₂ z₁ him h.symm hc (by rw [hdiscC]; ring)
      · rw [h1] at him hsz_ne hsz_mem
        rcases hsz_mem with h | h | h
        · have hc : z₂.im = 0 := by
            have : z₀.im = -z₁.im := by rw [← h]; simp
            linarith
          exact hpair_neg z₁ z₀ z₂ him h.symm hc (by rw [hdiscC]; ring)
        · exact hsz_ne h
        · have hc : z₀.im = 0 := by
            have : z₂.im = -z₁.im := by rw [← h]; simp
            linarith
          exact hpair_neg z₁ z₂ z₀ him h.symm hc (by rw [hdiscC]; ring)
      · rw [h2] at him hsz_ne hsz_mem
        rcases hsz_mem with h | h | h
        · have hc : z₁.im = 0 := by
            have : z₀.im = -z₂.im := by rw [← h]; simp
            linarith
          exact hpair_neg z₂ z₀ z₁ him h.symm hc (by rw [hdiscC]; ring)
        · have hc : z₀.im = 0 := by
            have : z₁.im = -z₂.im := by rw [← h]; simp
            linarith
          exact hpair_neg z₂ z₁ z₀ him h.symm hc (by rw [hdiscC]; ring)
        · exact hsz_ne h
    exact ⟨hno_im z₀ (Or.inl rfl), hno_im z₁ (Or.inr (Or.inl rfl)),
      hno_im z₂ (Or.inr (Or.inr rfl))⟩
  -- Now `z₀, z₁, z₂` are real and pairwise distinct (since `cubicDisc M > 0`).
  let r : Fin 3 → ℝ := ![z₀.re, z₁.re, z₂.re]
  have hz_ofReal : ∀ k : Fin 3, (r k : ℂ) = (![z₀, z₁, z₂] k) := by
    intro k
    fin_cases k
    · exact Complex.ext rfl (by simp [hall_real.1])
    · exact Complex.ext rfl (by simp [hall_real.2.1])
    · exact Complex.ext rfl (by simp [hall_real.2.2])
  have hne01 : z₀ ≠ z₁ := by
    intro h; rw [h, sub_self, zero_mul, zero_mul, zero_pow (by norm_num)] at hdiscC
    have h0 : (cubicDisc M : ℝ) = 0 := by exact_mod_cast hdiscC
    have hpos : (0 : ℝ) < (cubicDisc M : ℝ) := by exact_mod_cast hdisc
    linarith
  have hne02 : z₀ ≠ z₂ := by
    intro h; rw [h, sub_self, mul_zero, zero_mul, zero_pow (by norm_num)] at hdiscC
    have h0 : (cubicDisc M : ℝ) = 0 := by exact_mod_cast hdiscC
    have hpos : (0 : ℝ) < (cubicDisc M : ℝ) := by exact_mod_cast hdisc
    linarith
  have hne12 : z₁ ≠ z₂ := by
    intro h; rw [h, sub_self, mul_zero, zero_pow (by norm_num)] at hdiscC
    have h0 : (cubicDisc M : ℝ) = 0 := by exact_mod_cast hdiscC
    have hpos : (0 : ℝ) < (cubicDisc M : ℝ) := by exact_mod_cast hdisc
    linarith
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    have hC : (![z₀, z₁, z₂] i) = (![z₀, z₁, z₂] j) := by
      rw [← hz_ofReal i, ← hz_ofReal j, hij]
    fin_cases i <;> fin_cases j <;> simp at hC ⊢
    all_goals first | rfl | exact (hne01 hC).elim | exact (hne02 hC).elim |
      exact (hne12 hC).elim | exact (hne01 hC.symm).elim | exact (hne02 hC.symm).elim |
      exact (hne12 hC.symm).elim
  · intro k
    have hC : pC.eval (r k : ℂ) = 0 := by
      rw [hz_ofReal k, hfac]
      fin_cases k <;> simp
    have hmap : ((pR.eval (r k) : ℝ) : ℂ) = pC.eval (r k : ℂ) := by
      dsimp only [pC]; rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) (r k)).symm
    exact_mod_cast hmap.trans hC

/-- Every non-unipotent `Δ ≅ ℤ² ≤ SL₃(ℤ)` is simultaneously diagonalizable over `ℝ` by some
`P : GL₃(ℝ)`. -/
theorem exists_simultaneous_diag_real
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
        (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
          Matrix.diagonal d := by
  obtain ⟨eΔ⟩ := hΔ
  have hdich := (Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ ⟨eΔ⟩).resolve_left hnotunip
  let γ₀ : Δ := eΔ.symm (Multiplicative.ofAdd (1, 0))
  have hγ₀_ne : γ₀.1 ≠ 1 := by
    intro h1
    have h1' : eΔ.symm (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) = eΔ.symm 1 := by
      rw [map_one]; exact Subtype.ext h1
    exact (by decide : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ≠ 1) (eΔ.symm.injective h1')
  have hdisc := (hdich γ₀.1 γ₀.2 hγ₀_ne).2.1
  obtain ⟨r, hr_inj, hr_root⟩ := three_distinct_real_roots_of_cubicDisc_pos γ₀.1 hdisc
  -- Pick nonzero eigenvectors `v k` for each eigenvalue `r k` of `A = sl3MapMatrix ℝ γ₀.1`.
  set A : Matrix (Fin 3) (Fin 3) ℝ := sl3MapMatrix ℝ γ₀.1
  have heig_ex : ∀ k : Fin 3, ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A.mulVec v = r k • v := by
    intro k
    have hdet0 : (Matrix.scalar (Fin 3) (r k) - A).det = 0 := by
      rw [← Matrix.eval_charpoly]; exact hr_root k
    have hsc : Matrix.scalar (Fin 3) (r k) = r k • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc] at hdet0
    obtain ⟨v, hv0, hvmul⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet0
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvmul
    exact (sub_eq_zero.mp hvmul).symm
  choose v hv_ne hv_eig using heig_ex
  -- `v 0, v 1, v 2` are linearly independent because their eigenvalues are distinct!
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have apply_A : ∀ w : Fin 3 → ℝ, A.mulVec w = A.mulVec w := fun _ => rfl
    have h1 : (c 0 * r 0) • v 0 + (c 1 * r 1) • v 1 + (c 2 * r 2) • v 2 = 0 := by
      have := congrArg A.mulVec h0
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv_eig, smul_smul, Matrix.mulVec_zero] at this
      exact this
    have h2 : (c 0 * r 0 ^ 2) • v 0 + (c 1 * r 1 ^ 2) • v 1 + (c 2 * r 2 ^ 2) • v 2 = 0 := by
      have := congrArg A.mulVec h1
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv_eig, smul_smul, Matrix.mulVec_zero] at this
      simpa [sq, mul_assoc] using this
    -- Eliminate `v 1` and `v 2`: `(c 0 * (r 0 - r 1) * (r 0 - r 2)) • v 0 = 0`!
    have hc_kill : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → c i = 0 := by
      intro i j k hij hik hjk
      have hcomb : (c i * ((r i - r j) * (r i - r k))) • v i = 0 := by
        have hsum3 : ∀ f : Fin 3 → (Fin 3 → ℝ), f 0 + f 1 + f 2 = f i + f j + f k := by
          intro f
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hik hjk ⊢ <;>
            first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | abel
        have h0' := (hsum3 (fun m => c m • v m)).symm.trans h0
        have h1' := (hsum3 (fun m => (c m * r m) • v m)).symm.trans h1
        have h2' := (hsum3 (fun m => (c m * r m ^ 2) • v m)).symm.trans h2
        -- `(r j * r k) • h0' - (r j + r k) • h1' + h2'`
        have hlin : (r j * r k) • (c i • v i + c j • v j + c k • v k) -
            (r j + r k) • ((c i * r i) • v i + (c j * r j) • v j + (c k * r k) • v k) +
            ((c i * r i ^ 2) • v i + (c j * r j ^ 2) • v j + (c k * r k ^ 2) • v k) = 0 := by
          rw [h0', h1', h2']; simp
        ext m
        have hm := congrFun hlin m
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hm ⊢
        linear_combination hm
      rcases smul_eq_zero.mp hcomb with hcoef | hv0
      · have h1' : r i - r j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hr_inj h))
        have h2' : r i - r k ≠ 0 := sub_ne_zero.mpr (fun h => hik (hr_inj h))
        exact (mul_eq_zero.mp hcoef).resolve_right (mul_ne_zero h1' h2')
      · exact (hv_ne i hv0).elim
    intro i
    fin_cases i
    · exact hc_kill 0 1 2 (by decide) (by decide) (by decide)
    · exact hc_kill 1 0 2 (by decide) (by decide) (by decide)
    · exact hc_kill 2 0 1 (by decide) (by decide) (by decide)
  -- Form the invertible matrix `P` with columns `v 0, v 1, v 2`.
  let Pmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => v j i
  have hPdet : Pmat.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hPw⟩ := exists_mulVec_eq_zero_of_det_eq_zero h0
    have hsum : ∑ j : Fin 3, w j • v j = 0 := by
      ext i
      have hi := congrFun hPw i
      simpa [Pmat, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hw_all : ∀ j, w j = 0 := Fintype.linearIndependent_iff.mp hli w hsum
    exact hw0 (funext hw_all)
  let P : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
  have hAP : A * (P : Matrix (Fin 3) (Fin 3) ℝ) = (P : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal r := by
    ext i j
    have hij := congrFun (hv_eig j) i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, P, Pmat, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hij
  have hAdiag : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * A * (P : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal r := by
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  refine ⟨P, fun γ hγ => ?_⟩
  -- Every `γ ∈ Δ` commutes with `γ₀`, so `D = P⁻¹ * γ * P` commutes with `diagonal r`, hence is diagonal!
  set D : Matrix (Fin 3) (Fin 3) ℝ :=
    (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ)
  have hcomm_sub : γ₀ * ⟨γ, hγ⟩ = ⟨γ, hγ⟩ * γ₀ := by
    apply eΔ.injective; rw [map_mul, map_mul, mul_comm]
  have hcomm_sl : γ₀.1 * γ = γ * γ₀.1 := congrArg Subtype.val hcomm_sub
  have hcomm_M : A * sl3MapMatrix ℝ γ = sl3MapMatrix ℝ γ * A := by
    dsimp only [A]
    rw [← sl3MapMatrix_mul, ← sl3MapMatrix_mul, hcomm_sl]
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv Pmat (isUnit_iff_ne_zero.mpr hPdet)
  have hcomm_D : Matrix.diagonal r * D = D * Matrix.diagonal r := by
    rw [← hAdiag]
    dsimp only [D]
    let Pm : Matrix (Fin 3) (Fin 3) ℝ := P
    let Pi : Matrix (Fin 3) (Fin 3) ℝ := P⁻¹
    have hPP : Pm * Pi = 1 := hPPinv
    change Pi * A * Pm * (Pi * sl3MapMatrix ℝ γ * Pm) =
      Pi * sl3MapMatrix ℝ γ * Pm * (Pi * A * Pm)
    calc Pi * A * Pm * (Pi * sl3MapMatrix ℝ γ * Pm)
        = Pi * A * (Pm * Pi) * sl3MapMatrix ℝ γ * Pm := by simp only [Matrix.mul_assoc]
      _ = Pi * (A * sl3MapMatrix ℝ γ) * Pm := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pi * (sl3MapMatrix ℝ γ * A) * Pm := by rw [hcomm_M]
      _ = Pi * sl3MapMatrix ℝ γ * (Pm * Pi) * A * Pm := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pi * sl3MapMatrix ℝ γ * Pm * (Pi * A * Pm) := by simp only [Matrix.mul_assoc]
  refine ⟨fun i => D i i, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.diagonal_apply_ne _ hij]
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hcomm_D
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hdiff : (r i - r j) * D i j = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun heq => hij (hr_inj heq)))

/-! ### Eigenvalue API and rank-2 lattice approximation in `Δ⁺` -/

/-- Diagonal entry `(P⁻¹ * γ * P) i i` of `γ ∈ SL₃(ℤ)` in a diagonalizing frame `P : GL₃(ℝ)`. -/
noncomputable def diagVal (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ) (i : Fin 3) : ℝ :=
  ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ)) i i

lemma diagVal_eq (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {γ : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hd : ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d) :
    (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (diagVal P γ) := by
  obtain ⟨d, hd⟩ := hd
  have heq : diagVal P γ = d := by ext i; simp [diagVal, hd]
  rw [heq, hd]

lemma diagVal_one (P : Matrix.GeneralLinearGroup (Fin 3) ℝ) (i : Fin 3) :
    diagVal P 1 i = 1 := by
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hPdet
  simp [diagVal, sl3MapMatrix_one, hPinvP]

lemma diagVal_mul (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ)}
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (h₁ : γ₁ ∈ Δ) (h₂ : γ₂ ∈ Δ) (i : Fin 3) :
    diagVal P (γ₁ * γ₂) i = diagVal P γ₁ i * diagVal P γ₂ i := by
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hPdet
  have hmul : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ (γ₁ * γ₂) * P =
      ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ₁ * P) *
      ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ₂ * P) := by
    rw [sl3MapMatrix_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ), hPPinv, Matrix.one_mul]
  rw [diagVal_eq P (hdiag γ₁ h₁), diagVal_eq P (hdiag γ₂ h₂), Matrix.diagonal_mul_diagonal] at hmul
  simpa [diagVal] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hmul

lemma diagVal_inv (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ)}
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {γ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hγ : γ ∈ Δ) (i : Fin 3) :
    diagVal P γ⁻¹ i = (diagVal P γ i)⁻¹ := by
  have h1 := diagVal_mul P hdiag hγ (Δ.inv_mem hγ) i
  rw [mul_inv_cancel, diagVal_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

lemma diagVal_prod (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ)}
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {γ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hγ : γ ∈ Δ) :
    diagVal P γ 0 * diagVal P γ 1 * diagVal P γ 2 = 1 := by
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hPdet
  have hdet1 : (Matrix.diagonal (diagVal P γ)).det = 1 := by
    rw [← diagVal_eq P (hdiag γ hγ), Matrix.det_mul, Matrix.det_mul, sl3MapMatrix_det, mul_one,
      mul_comm, ← Matrix.det_mul, hPPinv, Matrix.det_one]
  rw [Matrix.det_diagonal] at hdet1
  simpa [Fin.prod_univ_three] using hdet1

lemma diagVal_ne_zero (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ)}
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {γ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hγ : γ ∈ Δ) (i : Fin 3) :
    diagVal P γ i ≠ 0 := by
  intro h0
  have hp := diagVal_prod P hdiag hγ
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;> simp [h0] at hp

lemma diagVal_sq_pos (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ)}
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {γ : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hγ : γ ∈ Δ) (i : Fin 3) :
    0 < diagVal P (γ ^ 2) i := by
  rw [sq, diagVal_mul P hdiag hγ hγ i]
  exact mul_self_pos.mpr (diagVal_ne_zero P hdiag hγ i)

/-- Rank-2 lattice approximation: if `u₁ v₂ - u₂ v₁ ≠ 0` and `(a, b) ↦ a u₁ + b u₂` has dense range,
then for any `uStar`, `δ > 0`, and `M`, there exist `n₁, n₂ : ℤ` with
`|n₁ u₁ + n₂ u₂ - uStar| < δ` and `n₁ v₁ + n₂ v₂ < -M`. -/
lemma exists_lattice_near_and_very_neg {u₁ u₂ v₁ v₂ : ℝ}
    (hdet : u₁ * v₂ - u₂ * v₁ ≠ 0)
    (hdense : Dense (Set.range (fun p : ℤ × ℤ => (p.1 : ℝ) * u₁ + (p.2 : ℝ) * u₂)))
    (uStar δ M : ℝ) (hδ : 0 < δ) :
    ∃ n₁ n₂ : ℤ,
      |((n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂) - uStar| < δ ∧
      (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ < -M := by
  have hu1_ne : u₁ ≠ 0 := by
    intro h0
    by_cases hu2 : u₂ = 0
    · obtain ⟨_, hmem, ⟨p, rfl⟩⟩ :=
        hdense.inter_open_nonempty (Set.Ioo (1 : ℝ) 2) isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
      simp [h0, hu2] at hmem; linarith
    · obtain ⟨_, hmem, ⟨p, rfl⟩⟩ := hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) |u₂|) isOpen_Ioo
        ⟨|u₂| / 2, by positivity [abs_pos.mpr hu2], by linarith [abs_pos.mpr hu2]⟩
      simp only [h0, mul_zero, zero_add] at hmem
      have hp2_ne : p.2 ≠ 0 := by
        intro hp0; rw [hp0, Int.cast_zero, zero_mul] at hmem; linarith [hmem.1]
      have hp2_ge : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hp2_ne
      have habs : |(p.2 : ℝ) * u₂| = |(p.2 : ℝ)| * |u₂| := abs_mul _ _
      rw [abs_of_pos hmem.1] at habs
      nlinarith [abs_pos.mpr hu2, hmem.2]
  obtain ⟨_, hmem0, ⟨⟨a₀, b₀⟩, rfl⟩⟩ :=
    hdense.inter_open_nonempty (Metric.ball uStar (δ / 2)) Metric.isOpen_ball
      ⟨uStar, Metric.mem_ball_self (by linarith)⟩
  have hu0 : |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| < δ / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hmem0
  set D := u₁ * v₂ - u₂ * v₁
  have hDu_pos : 0 < |D / u₁| := abs_pos.mpr (div_ne_zero hdet hu1_ne)
  set rhs : ℝ := |M| + |v₁ / u₁| * (|uStar| + δ) + |D / u₁| * |(b₀ : ℝ)| + 1
  set m : ℕ := Nat.ceil (rhs / |D / u₁|) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : rhs < (m : ℝ) * |D / u₁| := by
    have h1 : rhs / |D / u₁| < (m : ℝ) := by
      have hceil := Nat.le_ceil (rhs / |D / u₁|)
      have h2 : (Nat.ceil (rhs / |D / u₁|) : ℝ) < (m : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (rhs / |D / u₁|) < m)
      linarith
    exact (div_lt_iff₀ hDu_pos).mp h1
  set ε : ℝ := min (δ / (2 * (m : ℝ))) |u₁|
  have hε_pos : 0 < ε := lt_min (div_pos hδ (by positivity)) (abs_pos.mpr hu1_ne)
  obtain ⟨_, hmemIoo, ⟨⟨a, b⟩, rfl⟩⟩ := hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) ε) isOpen_Ioo
    ⟨ε / 2, by constructor <;> linarith⟩
  have huab_pos : 0 < (a : ℝ) * u₁ + (b : ℝ) * u₂ := hmemIoo.1
  have huab_lt_δ : (a : ℝ) * u₁ + (b : ℝ) * u₂ < δ / (2 * (m : ℝ)) :=
    lt_of_lt_of_le hmemIoo.2 (min_le_left _ _)
  have huab_lt_u1 : (a : ℝ) * u₁ + (b : ℝ) * u₂ < |u₁| :=
    lt_of_lt_of_le hmemIoo.2 (min_le_right _ _)
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, Int.cast_zero, zero_mul, add_zero] at huab_pos huab_lt_u1
    have ha_ne : a ≠ 0 := by
      intro ha0; rw [ha0, Int.cast_zero, zero_mul] at huab_pos; linarith
    have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha_ne
    have hmul_abs : |(a : ℝ) * u₁| = |(a : ℝ)| * |u₁| := abs_mul _ _
    have h1 : |u₁| ≤ |(a : ℝ) * u₁| := by rw [hmul_abs]; nlinarith [abs_nonneg u₁]
    rw [abs_of_pos huab_pos] at h1; linarith
  set s : ℤ := if (D / u₁) * (b : ℝ) < 0 then 1 else -1
  have hs_abs : |(s : ℝ)| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsb_neg : (s : ℝ) * ((D / u₁) * (b : ℝ)) ≤ -|D / u₁| := by
    have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb_ne
    have hprod_abs : |D / u₁| ≤ |(D / u₁) * (b : ℝ)| := by
      rw [abs_mul]; nlinarith [abs_nonneg (D / u₁)]
    dsimp only [s]; split_ifs with hlt
    · rw [abs_of_neg hlt] at hprod_abs; push_cast; linarith
    · push Not at hlt; rw [abs_of_nonneg hlt] at hprod_abs; push_cast; linarith
  refine ⟨a₀ + (m : ℤ) * s * a, b₀ + (m : ℤ) * s * b, ?_, ?_⟩
  · set u_val := ((a₀ + (m : ℤ) * s * a : ℤ) : ℝ) * u₁ + ((b₀ + (m : ℤ) * s * b : ℤ) : ℝ) * u₂
    have hu_split : u_val - uStar =
        (((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
        ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
      dsimp only [u_val]; push_cast; ring
    rw [hu_split]
    calc |(((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
            ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂)|
        ≤ |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| +
            |((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂)| := abs_add_le _ _
      _ = |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| +
            (m : ℝ) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
          rw [abs_mul, abs_mul, abs_of_pos hm_pos, hs_abs, mul_one, abs_of_pos huab_pos]
      _ < δ / 2 + (m : ℝ) * (δ / (2 * (m : ℝ))) := by gcongr
      _ = δ := by field_simp; ring
  · set u_val := ((a₀ + (m : ℤ) * s * a : ℤ) : ℝ) * u₁ + ((b₀ + (m : ℤ) * s * b : ℤ) : ℝ) * u₂
    set v_val := ((a₀ + (m : ℤ) * s * a : ℤ) : ℝ) * v₁ + ((b₀ + (m : ℤ) * s * b : ℤ) : ℝ) * v₂
    have hu_close : |u_val - uStar| < δ := by
      have hu_split : u_val - uStar =
          (((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
          ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
        dsimp only [u_val]; push_cast; ring
      rw [hu_split]
      calc |(((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar) +
              ((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂)|
          ≤ |((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar| +
              (m : ℝ) * ((a : ℝ) * u₁ + (b : ℝ) * u₂) := by
            have h1 := abs_add_le (((a₀ : ℝ) * u₁ + (b₀ : ℝ) * u₂) - uStar)
              (((m : ℝ) * (s : ℝ)) * ((a : ℝ) * u₁ + (b : ℝ) * u₂))
            rw [abs_mul, abs_mul, abs_of_pos hm_pos, hs_abs, mul_one, abs_of_pos huab_pos] at h1
            exact h1
        _ < δ / 2 + (m : ℝ) * (δ / (2 * (m : ℝ))) := by gcongr
        _ = δ := by field_simp; ring
    have hu_abs : |u_val| ≤ |uStar| + δ := by
      have h1 : |u_val| - |uStar| ≤ |u_val - uStar| := abs_sub_abs_le_abs_sub u_val uStar
      linarith
    have hv_id : v_val = (v₁ / u₁) * u_val + (D / u₁) * (b₀ : ℝ) +
        (m : ℝ) * ((s : ℝ) * ((D / u₁) * (b : ℝ))) := by
      dsimp only [v_val, u_val, D]; push_cast; field_simp [hu1_ne]; ring
    have hterm1 : (v₁ / u₁) * u_val ≤ |v₁ / u₁| * (|uStar| + δ) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (by gcongr))
    have hterm2 : (D / u₁) * (b₀ : ℝ) ≤ |D / u₁| * |(b₀ : ℝ)| :=
      (le_abs_self _).trans (abs_mul _ _).le
    have hterm3 : (m : ℝ) * ((s : ℝ) * ((D / u₁) * (b : ℝ))) ≤ -((m : ℝ) * |D / u₁|) := by
      have := mul_le_mul_of_nonneg_left hsb_neg hm_pos.le; linarith
    have hM_le : -|M| ≤ -M := by linarith [le_abs_self M]
    rw [hv_id]; dsimp only [rhs] at hm_ge; linarith

/-- Master Dirichlet-lattice lemma for `Δ⁺ = squaresOf Δ`: for any non-unipotent `Δ ≅ ℤ² ≤ SL₃(ℤ)`
diagonalized by `P`, any pairwise distinct indices `i, j, k : Fin 3`, any target ratio `R > 0`,
tolerance `ε > 0`, and bound `η > 0`, there exists `δ ∈ squaresOf Δ` with `δ ≠ 1`,
`|diagVal P δ i / diagVal P δ j - R| < ε`, and `diagVal P δ k / diagVal P δ j < η`. -/
theorem exists_sq_ratio_near_and_small
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {R ε η : ℝ} (hR : 0 < R) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ squaresOf Δ, δ ≠ 1 ∧
      |diagVal P δ i / diagVal P δ j - R| < ε ∧
      diagVal P δ k / diagVal P δ j < η := by
  obtain ⟨eΔ⟩ := hΔ
  have hpart1 := (Z2Z.PingPongBarriers.sl3_int_real_projective_pingpong_barrier
    Δ ⟨eΔ⟩ hnotunip P hdiag).1
  let g₁ := (eΔ.symm (Multiplicative.ofAdd (1, 0))).1
  let g₂ := (eΔ.symm (Multiplicative.ofAdd (0, 1))).1
  have hg₁ : g₁ ∈ Δ := (eΔ.symm _).2
  have hg₂ : g₂ ∈ Δ := (eΔ.symm _).2
  let logRatio (a b : Fin 3) : ℤ × ℤ →+ ℝ :=
    { toFun := fun p => Real.log |diagVal P (eΔ.symm (Multiplicative.ofAdd p)).1 a /
        diagVal P (eΔ.symm (Multiplicative.ofAdd p)).1 b|
      map_zero' := by
        have h1 : (eΔ.symm (Multiplicative.ofAdd (0 : ℤ × ℤ))).1 = 1 := by simp
        rw [h1, diagVal_one, diagVal_one]; simp
      map_add' := fun p q => by
        rw [ofAdd_add, map_mul, Subgroup.coe_mul,
          diagVal_mul P hdiag (eΔ.symm _).2 (eΔ.symm _).2 a,
          diagVal_mul P hdiag (eΔ.symm _).2 (eΔ.symm _).2 b,
          mul_div_mul_comm, abs_mul,
          Real.log_mul (abs_ne_zero.mpr (div_ne_zero (diagVal_ne_zero P hdiag (eΔ.symm _).2 a)
              (diagVal_ne_zero P hdiag (eΔ.symm _).2 b)))
            (abs_ne_zero.mpr (div_ne_zero (diagVal_ne_zero P hdiag (eΔ.symm _).2 a)
              (diagVal_ne_zero P hdiag (eΔ.symm _).2 b)))] }
  let u₁ : ℝ := 2 * logRatio i j (1, 0)
  let u₂ : ℝ := 2 * logRatio i j (0, 1)
  let v₁ : ℝ := 2 * logRatio k j (1, 0)
  let v₂ : ℝ := 2 * logRatio k j (0, 1)
  have hu_lin : ∀ p : ℤ × ℤ, (p.1 : ℝ) * u₁ + (p.2 : ℝ) * u₂ = 2 * logRatio i j p := by
    intro p
    have hd : p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    conv_rhs => rw [hd, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    dsimp only [u₁, u₂]; ring
  have hv_lin : ∀ p : ℤ × ℤ, (p.1 : ℝ) * v₁ + (p.2 : ℝ) * v₂ = 2 * logRatio k j p := by
    intro p
    have hd : p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    conv_rhs => rw [hd, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    dsimp only [v₁, v₂]; ring
  -- `u₁ v₂ - u₂ v₁ ≠ 0`: otherwise `(logRatio i j, logRatio k j)` has rank ≤ 1, contradicting
  -- density + discreteness (or `not_finite_preimage_unit_ball` on `p ↦ (log|d_i|, log|d_j|, log|d_k|)`).
  have hdet : u₁ * v₂ - u₂ * v₁ ≠ 0 := by
    intro hdet0
    -- If `u₁ v₂ = u₂ v₁`, there exists `(α, β) ≠ (0, 0)` with `α u + β v = 0`, so the
    -- 1D map `p ↦ logRatio i j p` bounds ALL three `log |d_m|` on `{|logRatio i j p| < 1}`!
    have hu_dense_raw : Dense (Set.range (logRatio i j)) := by
      have hset : Set.range (logRatio i j) = {t : ℝ | ∃ γ ∈ Δ,
          t = Real.log |diagVal P γ i / diagVal P γ j|} := by
        ext t; constructor
        · rintro ⟨p, rfl⟩; exact ⟨(eΔ.symm (Multiplicative.ofAdd p)).1, (eΔ.symm _).2, rfl⟩
        · rintro ⟨γ, hγ, rfl⟩
          exact ⟨Multiplicative.toAdd (eΔ ⟨γ, hγ⟩), by simp [logRatio]⟩
      rw [hset]; exact hpart1 i j hij
    have hu1_ne : u₁ ≠ 0 := by
      intro h0
      by_cases hu2 : u₂ = 0
      · have h0' : ∀ p, logRatio i j p = 0 := fun p => by
          have := hu_lin p; rw [h0, hu2] at this; linarith
        obtain ⟨_, hmem, ⟨p, rfl⟩⟩ := hu_dense_raw.inter_open_nonempty (Set.Ioo (1 : ℝ) 2)
          isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
        rw [h0' p] at hmem; linarith [hmem.1]
      · have h10 : logRatio i j (1, 0) = 0 := by dsimp only [u₁] at h0; linarith
        -- Then `logRatio i j (a, b) = b * logRatio i j (0, 1)`, discrete, not dense!
        have hlin : ∀ p : ℤ × ℤ, logRatio i j p = (p.2 : ℝ) * logRatio i j (0, 1) := by
          intro p; have := hu_lin p; rw [h0, mul_zero, zero_add] at this; dsimp only [u₂] at this; linarith
        have hne : logRatio i j (0, 1) ≠ 0 := fun h => hu2 (by dsimp only [u₂]; linarith)
        obtain ⟨_, hmem, ⟨p, rfl⟩⟩ := hu_dense_raw.inter_open_nonempty
          (Set.Ioo (0 : ℝ) |logRatio i j (0, 1)|) isOpen_Ioo
          ⟨|logRatio i j (0, 1)| / 2, by positivity [abs_pos.mpr hne], by linarith [abs_pos.mpr hne]⟩
        rw [hlin p] at hmem
        have hp2 : p.2 ≠ 0 := fun h => by rw [h, Int.cast_zero, zero_mul] at hmem; linarith [hmem.1]
        have hge : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hp2
        have habs : |(p.2 : ℝ) * logRatio i j (0, 1)| = |(p.2 : ℝ)| * |logRatio i j (0, 1)| := abs_mul _ _
        rw [abs_of_pos hmem.1] at habs
        nlinarith [abs_pos.mpr hne, hmem.2]
    -- Let `c = v₁ / u₁`. Then `logRatio k j p = c * logRatio i j p` for ALL `p : ℤ × ℤ`!
    have hprop : ∀ p : ℤ × ℤ, logRatio k j p = (v₁ / u₁) * logRatio i j p := by
      intro p
      have h1 := hu_lin p
      have h2 := hv_lin p
      have hv2 : v₂ = (v₁ / u₁) * u₂ := by
        have : v₂ * u₁ = v₁ * u₂ := by linarith
        field_simp [hu1_ne]; linarith
      rw [hv2] at h2
      have : 2 * logRatio k j p = (v₁ / u₁) * (2 * logRatio i j p) := by
        rw [← h1, ← h2]; field_simp [hu1_ne]
      linarith
    have hS_inf : ¬ {p : ℤ × ℤ | |logRatio i j p| ≤ 1}.Finite :=
      not_finite_preimage_unit_ball (logRatio i j)
    -- All `d_m(γ)` are bounded by `M = exp(2 + 2 * |v₁/u₁|)` on `S`:
    set M : ℝ := Real.exp (2 + 2 * |v₁ / u₁|)
    have hM_ge1 : 1 ≤ M := Real.one_le_exp (by positivity)
    have hsum_log : ∀ γ ∈ Δ,
        Real.log |diagVal P γ i| + Real.log |diagVal P γ j| + Real.log |diagVal P γ k| = 0 := by
      intro γ hγ
      have hprod1 : |diagVal P γ i| * |diagVal P γ j| * |diagVal P γ k| = 1 := by
        have hp := diagVal_prod P hdiag hγ
        have hperm : diagVal P γ i * diagVal P γ j * diagVal P γ k =
            diagVal P γ 0 * diagVal P γ 1 * diagVal P γ 2 := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hik hjk ⊢ <;>
            first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | ring
        rw [← abs_mul, ← abs_mul, hperm, hp, abs_one]
      have hne_i : |diagVal P γ i| ≠ 0 := abs_ne_zero.mpr (diagVal_ne_zero P hdiag hγ i)
      have hne_j : |diagVal P γ j| ≠ 0 := abs_ne_zero.mpr (diagVal_ne_zero P hdiag hγ j)
      have hne_k : |diagVal P γ k| ≠ 0 := abs_ne_zero.mpr (diagVal_ne_zero P hdiag hγ k)
      rw [← Real.log_mul hne_i hne_j, ← Real.log_mul (mul_ne_zero hne_i hne_j) hne_k, hprod1,
        Real.log_one]
    have hbd_all : ∀ p : ℤ × ℤ, |logRatio i j p| ≤ 1 →
        ∀ m : Fin 3, |diagVal P (eΔ.symm (Multiplicative.ofAdd p)).1 m| ≤ M := by
      intro p hp m
      set γ := (eΔ.symm (Multiplicative.ofAdd p)).1
      have hγ : γ ∈ Δ := (eΔ.symm _).2
      have hne_i : |diagVal P γ i| ≠ 0 := abs_ne_zero.mpr (diagVal_ne_zero P hdiag hγ i)
      have hne_j : |diagVal P γ j| ≠ 0 := abs_ne_zero.mpr (diagVal_ne_zero P hdiag hγ j)
      have hne_k : |diagVal P γ k| ≠ 0 := abs_ne_zero.mpr (diagVal_ne_zero P hdiag hγ k)
      have hij_eq : logRatio i j p = Real.log |diagVal P γ i| - Real.log |diagVal P γ j| := by
        change Real.log |diagVal P γ i / diagVal P γ j| = _
        rw [abs_div, Real.log_div hne_i hne_j]
      have hkj_eq : logRatio k j p = Real.log |diagVal P γ k| - Real.log |diagVal P γ j| := by
        change Real.log |diagVal P γ k / diagVal P γ j| = _
        rw [abs_div, Real.log_div hne_k hne_j]
      have hkj_bd : |logRatio k j p| ≤ |v₁ / u₁| := by
        rw [hprop p, abs_mul]
        calc |v₁ / u₁| * |logRatio i j p| ≤ |v₁ / u₁| * 1 :=
              mul_le_mul_of_nonneg_left hp (abs_nonneg _)
          _ = |v₁ / u₁| := mul_one _
      have hs0 := hsum_log γ hγ
      have hlj_bd : |Real.log (|diagVal P γ j|)| ≤ (1 + |v₁ / u₁|) / 3 := by
        have h3 : -(3 * Real.log |diagVal P γ j|) = logRatio i j p + logRatio k j p := by linarith
        have hle : |logRatio i j p + logRatio k j p| ≤ 1 + |v₁ / u₁| :=
          (abs_add_le _ _).trans (by linarith)
        have h3abs : 3 * |Real.log (|diagVal P γ j|)| = |logRatio i j p + logRatio k j p| := by
          rw [← h3, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have hlog_le : ∀ m : Fin 3, Real.log |diagVal P γ m| ≤ 2 + 2 * |v₁ / u₁| := by
        intro m
        have hm_cases : m = i ∨ m = j ∨ m = k := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hik hjk ⊢ <;>
            first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | tauto
        rcases hm_cases with rfl | rfl | rfl
        · have := abs_le.mp hp; have := abs_le.mp hlj_bd; linarith [abs_nonneg (v₁ / u₁)]
        · have := abs_le.mp hlj_bd; linarith [abs_nonneg (v₁ / u₁)]
        · have := abs_le.mp hkj_bd; have := abs_le.mp hlj_bd; linarith [abs_nonneg (v₁ / u₁)]
      have hpos_m : 0 < |diagVal P γ m| := abs_pos.mpr (diagVal_ne_zero P hdiag hγ m)
      rw [← Real.exp_log hpos_m]
      exact Real.exp_le_exp.mpr (hlog_le m)
    -- Bounded eigenvalues ⟹ bounded integer `(trace, principalMinors)` ⟹ finitely many `γ ∈ S`!
    let Bnd : ℕ := Nat.ceil (3 * M ^ 2) + 1
    let box : Finset (ℤ × ℤ) := Finset.Icc (-(Bnd : ℤ)) Bnd ×ˢ Finset.Icc (-(Bnd : ℤ)) Bnd
    have hmap_in_box : ∀ p : ℤ × ℤ, |logRatio i j p| ≤ 1 →
        ((eΔ.symm (Multiplicative.ofAdd p)).1.1.trace,
         principalMinors (eΔ.symm (Multiplicative.ofAdd p)).1) ∈ box := by
      intro p hp
      set γ := (eΔ.symm (Multiplicative.ofAdd p)).1
      have hγ : γ ∈ Δ := (eΔ.symm _).2
      have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
      have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.mul_nonsing_inv _ hPdet
      have hchar : (sl3MapMatrix ℝ γ).charpoly =
          (X - C (diagVal P γ 0)) * (X - C (diagVal P γ 1)) * (X - C (diagVal P γ 2)) := by
        have h1 : (sl3MapMatrix ℝ γ).charpoly = (Matrix.diagonal (diagVal P γ)).charpoly := by
          rw [← diagVal_eq P (hdiag γ hγ), Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPPinv,
            Matrix.one_mul]
        rw [h1, Matrix.charpoly, Matrix.det_fin_three]
        simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.diagonal_apply,
          Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, map_zero, neg_zero,
          mul_zero, zero_mul, sub_zero, add_zero]
      have hexp := sl3MapMatrix_charpoly ℝ γ
      have htr : (γ.1.trace : ℝ) = diagVal P γ 0 + diagVal P γ 1 + diagVal P γ 2 := by
        have h2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) (hexp.symm.trans hchar)
        have hRHS : ((X - C (diagVal P γ 0)) * (X - C (diagVal P γ 1)) *
            (X - C (diagVal P γ 2))).coeff 2 =
            -(diagVal P γ 0 + diagVal P γ 1 + diagVal P γ 2) := by
          have : (X - C (diagVal P γ 0)) * (X - C (diagVal P γ 1)) * (X - C (diagVal P γ 2)) =
              X ^ 3 - C (diagVal P γ 0 + diagVal P γ 1 + diagVal P γ 2) * X ^ 2 +
              C (diagVal P γ 0 * diagVal P γ 1 + diagVal P γ 0 * diagVal P γ 2 +
                diagVal P γ 1 * diagVal P γ 2) * X -
              C (diagVal P γ 0 * diagVal P γ 1 * diagVal P γ 2) := by
            simp only [map_add, map_mul]; ring
          rw [this]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
          norm_num
        rw [hRHS] at h2
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h2
        norm_num at h2; linarith
      have hpm : (principalMinors γ : ℝ) =
          diagVal P γ 0 * diagVal P γ 1 + diagVal P γ 0 * diagVal P γ 2 +
          diagVal P γ 1 * diagVal P γ 2 := by
        have h1 := congrArg (fun q : Polynomial ℝ => q.coeff 1) (hexp.symm.trans hchar)
        have hRHS : ((X - C (diagVal P γ 0)) * (X - C (diagVal P γ 1)) *
            (X - C (diagVal P γ 2))).coeff 1 =
            diagVal P γ 0 * diagVal P γ 1 + diagVal P γ 0 * diagVal P γ 2 +
            diagVal P γ 1 * diagVal P γ 2 := by
          have : (X - C (diagVal P γ 0)) * (X - C (diagVal P γ 1)) * (X - C (diagVal P γ 2)) =
              X ^ 3 - C (diagVal P γ 0 + diagVal P γ 1 + diagVal P γ 2) * X ^ 2 +
              C (diagVal P γ 0 * diagVal P γ 1 + diagVal P γ 0 * diagVal P γ 2 +
                diagVal P γ 1 * diagVal P γ 2) * X -
              C (diagVal P γ 0 * diagVal P γ 1 * diagVal P γ 2) := by
            simp only [map_add, map_mul]; ring
          rw [this]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
          norm_num
        rw [hRHS] at h1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h1
        norm_num at h1; linarith
      have hb0 := hbd_all p hp 0
      have hb1 := hbd_all p hp 1
      have hb2 := hbd_all p hp 2
      have hBnd_ge : 3 * M ^ 2 ≤ (Bnd : ℝ) := by
        have := Nat.le_ceil (3 * M ^ 2)
        have hlt : (Nat.ceil (3 * M ^ 2) : ℝ) ≤ (Bnd : ℝ) := by exact_mod_cast (by omega : Nat.ceil (3 * M ^ 2) ≤ Bnd)
        linarith
      have htr_bd : |(γ.1.trace : ℝ)| ≤ (Bnd : ℝ) := by
        rw [htr]
        calc |diagVal P γ 0 + diagVal P γ 1 + diagVal P γ 2|
            ≤ |diagVal P γ 0 + diagVal P γ 1| + |diagVal P γ 2| := abs_add_le _ _
          _ ≤ |diagVal P γ 0| + |diagVal P γ 1| + |diagVal P γ 2| := by linarith [abs_add_le (diagVal P γ 0) (diagVal P γ 1)]
          _ ≤ 3 * M := by linarith
          _ ≤ 3 * M ^ 2 := by nlinarith
          _ ≤ (Bnd : ℝ) := hBnd_ge
      have hpm_bd : |(principalMinors γ : ℝ)| ≤ (Bnd : ℝ) := by
        rw [hpm]
        have h01 : |diagVal P γ 0 * diagVal P γ 1| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg (diagVal P γ 0), abs_nonneg (diagVal P γ 1)]
        have h02 : |diagVal P γ 0 * diagVal P γ 2| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg (diagVal P γ 0), abs_nonneg (diagVal P γ 2)]
        have h12 : |diagVal P γ 1 * diagVal P γ 2| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg (diagVal P γ 1), abs_nonneg (diagVal P γ 2)]
        calc |diagVal P γ 0 * diagVal P γ 1 + diagVal P γ 0 * diagVal P γ 2 + diagVal P γ 1 * diagVal P γ 2|
            ≤ |diagVal P γ 0 * diagVal P γ 1 + diagVal P γ 0 * diagVal P γ 2| + |diagVal P γ 1 * diagVal P γ 2| := abs_add_le _ _
          _ ≤ |diagVal P γ 0 * diagVal P γ 1| + |diagVal P γ 0 * diagVal P γ 2| + |diagVal P γ 1 * diagVal P γ 2| := by
              linarith [abs_add_le (diagVal P γ 0 * diagVal P γ 1) (diagVal P γ 0 * diagVal P γ 2)]
          _ ≤ 3 * M ^ 2 := by linarith
          _ ≤ (Bnd : ℝ) := hBnd_ge
      have htr_Z : |γ.1.trace| ≤ (Bnd : ℤ) := by exact_mod_cast htr_bd
      have hpm_Z : |principalMinors γ| ≤ (Bnd : ℤ) := by exact_mod_cast hpm_bd
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp htr_Z),
        Finset.mem_Icc.mpr (abs_le.mp hpm_Z)⟩
    -- Pigeonhole on the infinite set `S`: two distinct `p₁ ≠ p₂ ∈ S` have the same `(trace, principalMinors)`,
    -- hence the SAME 3 eigenvalues, hence `γ₁` and `γ₂` have `|d_i(γ₁)/d_j(γ₁)| = |d_i(γ₂)/d_j(γ₂)|`?
    -- Even better: `p ↦ (diagVal P γ 0, diagVal P γ 1, diagVal P γ 2)` is INJECTIVE on `ℤ × ℤ`,
    -- and takes at most `3! = 6` values per `(trace, principalMinors) ∈ box`!
    have hS_fin : {p : ℤ × ℤ | |logRatio i j p| ≤ 1}.Finite := by
      have hinj_triple : Function.Injective (fun p : ℤ × ℤ =>
          (diagVal P (eΔ.symm (Multiplicative.ofAdd p)).1 0,
           diagVal P (eΔ.symm (Multiplicative.ofAdd p)).1 1,
           diagVal P (eΔ.symm (Multiplicative.ofAdd p)).1 2)) := by
        intro p₁ p₂ h
        have hdiag_eq' : Matrix.diagonal (diagVal P (eΔ.symm (Multiplicative.ofAdd p₁)).1) =
            Matrix.diagonal (diagVal P (eΔ.symm (Multiplicative.ofAdd p₂)).1) := by
          congr 1; ext m; fin_cases m
          · exact congrArg Prod.fst h
          · exact congrArg (fun x => x.2.1) h
          · exact congrArg (fun x => x.2.2) h
        have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
        have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
          Matrix.mul_nonsing_inv _ hPdet
        have hPinvP : (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
          Matrix.nonsing_inv_mul _ hPdet
        rw [← diagVal_eq P (hdiag _ (eΔ.symm _).2), ← diagVal_eq P (hdiag _ (eΔ.symm _).2)] at hdiag_eq'
        have hmat : sl3MapMatrix ℝ (eΔ.symm (Multiplicative.ofAdd p₁)).1 =
            sl3MapMatrix ℝ (eΔ.symm (Multiplicative.ofAdd p₂)).1 := by
          have h1 := congrArg (fun X => (P : Matrix (Fin 3) (Fin 3) ℝ) * X * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) hdiag_eq'
          simpa only [Matrix.mul_assoc, hPPinv, Matrix.mul_one, ← Matrix.mul_assoc (P : Matrix (Fin 3) (Fin 3) ℝ),
            Matrix.one_mul] using h1
        have hZ : (eΔ.symm (Multiplicative.ofAdd p₁)).1 = (eΔ.symm (Multiplicative.ofAdd p₂)).1 := by
          apply Subtype.ext; ext a b
          have hab := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X a b) hmat
          change (((eΔ.symm (Multiplicative.ofAdd p₁)).1.1 a b : ℤ) : ℝ) =
            (((eΔ.symm (Multiplicative.ofAdd p₂)).1.1 a b : ℤ) : ℝ) at hab
          exact_mod_cast hab
        exact Multiplicative.ofAdd.injective (eΔ.symm.injective (Subtype.ext hZ))
      let rootSet : ℤ × ℤ → Set (ℝ × ℝ × ℝ) := fun ts =>
        let poly : Polynomial ℝ := X ^ 3 - C (ts.1 : ℝ) * X ^ 2 + C (ts.2 : ℝ) * X - 1
        let Rset : Set ℝ := (poly.roots.toFinset : Set ℝ)
        Rset ×ˢ (Rset ×ˢ Rset)
      have htarget_fin : (⋃ ts ∈ (box : Set (ℤ × ℤ)), rootSet ts).Finite :=
        (box.finite_toSet).biUnion fun ts _ =>
          ((Finset.finite_toSet _).prod ((Finset.finite_toSet _).prod (Finset.finite_toSet _)))
      refine Set.Finite.of_finite_image (htarget_fin.subset ?_) hinj_triple.injOn
      rintro _ ⟨p, hp, rfl⟩
      set γ := (eΔ.symm (Multiplicative.ofAdd p)).1
      have hγ : γ ∈ Δ := (eΔ.symm _).2
      refine Set.mem_iUnion₂.mpr ⟨(γ.1.trace, principalMinors γ), hmap_in_box p hp, ?_⟩
      let poly : Polynomial ℝ := X ^ 3 - C (γ.1.trace : ℝ) * X ^ 2 + C (principalMinors γ : ℝ) * X - 1
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have hc : poly.coeff 3 = 1 := by
          simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; norm_num
        rw [h0, Polynomial.coeff_zero] at hc; exact zero_ne_one hc
      have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
      have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.mul_nonsing_inv _ hPdet
      have hmem_root : ∀ m : Fin 3, diagVal P γ m ∈ (poly.roots.toFinset : Set ℝ) := by
        intro m
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
          Polynomial.IsRoot.def]
        have hpoly_eq : poly = (sl3MapMatrix ℝ γ).charpoly := (sl3MapMatrix_charpoly ℝ γ).symm
        rw [hpoly_eq]
        have h1 : (sl3MapMatrix ℝ γ).charpoly = (Matrix.diagonal (diagVal P γ)).charpoly := by
          rw [← diagVal_eq P (hdiag γ hγ), Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPPinv,
            Matrix.one_mul]
        rw [h1, Matrix.charpoly, Matrix.det_fin_three]
        simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.diagonal_apply,
          Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, map_zero, neg_zero,
          mul_zero, zero_mul, sub_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        fin_cases m <;> simp
      exact ⟨hmem_root 0, hmem_root 1, hmem_root 2⟩
    exact hS_inf hS_fin
  -- Now `u₁ v₂ - u₂ v₁ ≠ 0` and `(p.1 : ℝ) * u₁ + (p.2 : ℝ) * u₂ = 2 * logRatio i j p` has dense range!
  have hu_dense : Dense (Set.range (fun p : ℤ × ℤ => (p.1 : ℝ) * u₁ + (p.2 : ℝ) * u₂)) := by
    rw [Metric.dense_iff]
    intro y r hr
    obtain ⟨t, ht_ball, ⟨γ, hγ, rfl⟩⟩ :=
      (Metric.dense_iff.mp (hpart1 i j hij)) (y / 2) (r / 2) (by linarith)
    refine ⟨2 * Real.log |diagVal P γ i / diagVal P γ j|, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq] at ht_ball ⊢
      change |Real.log |diagVal P γ i / diagVal P γ j| - y / 2| < r / 2 at ht_ball
      have hcalc : 2 * Real.log |diagVal P γ i / diagVal P γ j| - y =
          2 * (Real.log |diagVal P γ i / diagVal P γ j| - y / 2) := by ring
      rw [hcalc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · refine ⟨Multiplicative.toAdd (eΔ ⟨γ, hγ⟩), ?_⟩
      dsimp only
      rw [hu_lin]; simp [logRatio]
  -- Choose `δ_log > 0` small enough that `|t - log R| < δ_log ⟹ |exp t - R| < ε`, and
  -- `M` large enough that `exp(-M) < min η 1` (ensuring `δ ≠ 1` as well!).
  have hcont_exp : ContinuousAt Real.exp (Real.log R) := Real.continuous_exp.continuousAt
  rw [Metric.continuousAt_iff] at hcont_exp
  obtain ⟨δ_log, hδ_log_pos, hδ_exp⟩ := hcont_exp ε hε
  set M : ℝ := max (-Real.log (min η (1 / 2))) 1
  obtain ⟨n₁, n₂, hu_close, hv_neg⟩ :=
    exists_lattice_near_and_very_neg hdet hu_dense (Real.log R) δ_log M hδ_log_pos
  let γ := (eΔ.symm (Multiplicative.ofAdd (n₁, n₂))).1
  have hγ : γ ∈ Δ := (eΔ.symm _).2
  have hsq_ratio : ∀ a b : Fin 3,
      diagVal P (γ ^ 2) a / diagVal P (γ ^ 2) b =
        Real.exp (2 * Real.log |diagVal P γ a / diagVal P γ b|) := by
    intro a b
    rw [sq, diagVal_mul P hdiag hγ hγ a, diagVal_mul P hdiag hγ hγ b, mul_div_mul_comm]
    have hpos : 0 < |diagVal P γ a / diagVal P γ b| :=
      abs_pos.mpr (div_ne_zero (diagVal_ne_zero P hdiag hγ a) (diagVal_ne_zero P hdiag hγ b))
    rw [mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hpos, Real.rpow_two, sq_abs, sq]
  have hratio_ij : |diagVal P (γ ^ 2) i / diagVal P (γ ^ 2) j - R| < ε := by
    rw [hsq_ratio i j]
    have h1 : dist ((n₁ : ℝ) * u₁ + (n₂ : ℝ) * u₂) (Real.log R) < δ_log := by
      simpa [Real.dist_eq] using hu_close
    have h2 := hδ_exp h1
    rw [Real.exp_log hR, Real.dist_eq, hu_lin (n₁, n₂)] at h2
    exact h2
  have hratio_kj_lt : diagVal P (γ ^ 2) k / diagVal P (γ ^ 2) j < min η (1 / 2) := by
    rw [hsq_ratio k j]
    have hv_eq : (n₁ : ℝ) * v₁ + (n₂ : ℝ) * v₂ = 2 * Real.log |diagVal P γ k / diagVal P γ j| :=
      hv_lin (n₁, n₂)
    have hlt_log : 2 * Real.log |diagVal P γ k / diagVal P γ j| < Real.log (min η (1 / 2)) := by
      have hM1 : -Real.log (min η (1 / 2)) ≤ M := le_max_left _ _
      linarith
    have hmin_pos : 0 < min η (1 / 2) := lt_min hη (by norm_num)
    calc Real.exp (2 * Real.log |diagVal P γ k / diagVal P γ j|)
        < Real.exp (Real.log (min η (1 / 2))) := Real.exp_lt_exp.mpr hlt_log
      _ = min η (1 / 2) := Real.exp_log hmin_pos
  have hγsq_ne1 : γ ^ 2 ≠ 1 := by
    intro h1
    have h := congrArg (fun g => diagVal P g k / diagVal P g j) h1
    rw [diagVal_one, diagVal_one, div_one] at h
    have hlt1 : diagVal P (γ ^ 2) k / diagVal P (γ ^ 2) j < 1 / 2 :=
      lt_of_lt_of_le hratio_kj_lt (min_le_right _ _)
    linarith
  exact ⟨γ ^ 2, ⟨γ, hγ, rfl⟩, hγsq_ne1, hratio_ij,
    lt_of_lt_of_le hratio_kj_lt (min_le_left _ _)⟩

end Z2Z2.LatticeUtil
