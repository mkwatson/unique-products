/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laurent-Polynomial Involution and Wronskian Obstruction Helpers

Shared algebraic lemmas on `LaurentPolynomial K` and `Polynomial K` used by `Units0.Murray`:
* `starZ`: the involution `z ↦ z⁻¹` on `LaurentPolynomial K`,
* coefficient helpers (`coeff_T_eq`, `coeff_C_eq`, `coeff_T_mul_eq`, `toLaurent_coeff_ofNat_eq`,
  `toLaurent_coeff_neg_eq`, `reverse_reverse_eq`),
* `exists_T_mul_toLaurent`, `laurent_monomial_of_mul_starZ_eq_C`, `starZ_toLaurent`,
* `mul_reverse_eq_of_mul_starZ_eq`, `exists_coprime_reverse_of_mul_reverse_eq`,
* `murray_poly_contradiction`: the characteristic-zero Wronskian degree-parity obstruction.
-/

@[expose] public section

namespace Units0.Proved

open Finset Polynomial LaurentPolynomial

/-! ### 1. Coefficient helpers and involution `starZ` on `LaurentPolynomial K` -/

/-- Coefficient of `LaurentPolynomial.T n` at `k`. -/
lemma coeff_T_eq {K : Type*} [CommRing K] (n k : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial K).coeff k = if n = k then 1 else 0 := by
  change (Finsupp.single n (1 : K)) k = _
  rw [Finsupp.single_apply]

/-- Coefficient of `LaurentPolynomial.C c` at `k`. -/
lemma coeff_C_eq {K : Type*} [CommRing K] (c : K) (k : ℤ) :
    (LaurentPolynomial.C c : LaurentPolynomial K).coeff k = if k = 0 then c else 0 := by
  change (Finsupp.single (0 : ℤ) c) k = _
  rw [Finsupp.single_apply]
  by_cases h : k = 0
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Coefficient of `LaurentPolynomial.T n * f` at `k`. -/
lemma coeff_T_mul_eq {K : Type*} [CommRing K] (n : ℤ) (f : LaurentPolynomial K) (k : ℤ) :
    (LaurentPolynomial.T n * f).coeff k = f.coeff (k - n) := by
  classical
  change (AddMonoidAlgebra.single n (1 : K) * f).coeff k = f.coeff (k - n)
  rw [AddMonoidAlgebra.mul_def]
  have hsingle : (AddMonoidAlgebra.single n (1 : K)).coeff = Finsupp.single n (1 : K) := rfl
  rw [hsingle, Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.sum, one_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : k - n ∈ f.coeff.support
  · rw [Finset.sum_eq_single (k - n)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hne; rw [ite_eq_right (by omega)]
    · intro hn; exact (hn hm).elim
  · rw [Finset.sum_eq_zero]
    · exact (by simpa [Finsupp.mem_support_iff] using hm : f.coeff (k - n) = 0).symm
    · intro b hb
      have hne : b ≠ k - n := fun h => hm (h ▸ hb)
      rw [ite_eq_right (by omega)]

/-- Coefficient of `Polynomial.toLaurent P` at a nonnegative integer `(n : ℤ)`. -/
lemma toLaurent_coeff_ofNat_eq {K : Type*} [CommRing K] (P : Polynomial K) (n : ℕ) :
    (Polynomial.toLaurent P).coeff (n : ℤ) = P.coeff n := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [map_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_mul,
    Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  have hterm : ∀ i : ℕ,
      (LaurentPolynomial.C (P.coeff i) * LaurentPolynomial.T (i : ℤ)).coeff (n : ℤ) =
        if i = n then P.coeff i else 0 := fun i => by
    rw [mul_comm, coeff_T_mul_eq, coeff_C_eq]
    by_cases h : i = n
    · subst h; simp
    · have hne : (n : ℤ) - (i : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right h]
  simp_rw [hterm]
  by_cases hlt : n < P.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · rw [ite_eq_left rfl]
    · intro i _ hne; rw [ite_eq_right hne]
    · intro hn; exact (hn (Finset.mem_range.mpr hlt)).elim
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro i hi
      have hi' : i < P.natDegree + 1 := Finset.mem_range.mp hi
      have hne : i ≠ n := by omega
      rw [ite_eq_right hne]

/-- Coefficient of `Polynomial.toLaurent P` at a negative integer `k < 0` is `0`. -/
lemma toLaurent_coeff_neg_eq {K : Type*} [CommRing K] (P : Polynomial K) (k : ℤ) (hk : k < 0) :
    (Polynomial.toLaurent P).coeff k = 0 := by
  rw [Polynomial.as_sum_range_C_mul_X_pow P, map_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_mul,
    Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm, coeff_T_mul_eq, coeff_C_eq, ite_eq_right (by omega)]

/-- Double reversal `P.reverse.reverse = P` when `P.coeff 0 ≠ 0`. -/
lemma reverse_reverse_eq {K : Type*} [Field K] (P : Polynomial K) (h0 : P.coeff 0 ≠ 0) :
    P.reverse.reverse = P := by
  have hdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0),
      Nat.sub_zero]
  ext n
  by_cases hn : n ≤ P.natDegree
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hn,
      Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
    congr 1; omega
  · have hgt : P.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.reverse_natDegree_le _)
        (hdeg.symm ▸ hgt)),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Ring involution `z ↦ z⁻¹` on `LaurentPolynomial K`. -/
noncomputable def starZ {K : Type*} [CommRing K] :
    LaurentPolynomial K →+* LaurentPolynomial K :=
  AddMonoidAlgebra.mapDomainRingHom K (AddMonoidHom.mk' (fun k : ℤ => -k) (fun a b => neg_add a b))

/-- Coefficient formula for `starZ`. -/
lemma coeff_starZ {K : Type*} [CommRing K] (f : LaurentPolynomial K) (k : ℤ) :
    (starZ f).coeff k = f.coeff (-k) := by
  change (Finsupp.mapDomain (fun n : ℤ => -n) f.coeff) k = f.coeff (-k)
  have h := Finsupp.mapDomain_apply_of_injective neg_injective f.coeff (-k)
  simpa using h

/-- `starZ` is an involution. -/
lemma starZ_invol {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    starZ (starZ f) = f := by
  ext k
  rw [coeff_starZ, coeff_starZ, neg_neg]

/-- `starZ (T n) = T (-n)`. -/
lemma starZ_T {K : Type*} [CommRing K] (n : ℤ) :
    starZ (LaurentPolynomial.T n : LaurentPolynomial K) = LaurentPolynomial.T (-n) := by
  ext k
  rw [coeff_starZ, coeff_T_eq, coeff_T_eq]
  by_cases h : n = -k
  · have h' : -n = k := by omega
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : -n ≠ k := by omega
    rw [ite_eq_right h, ite_eq_right h']

/-- `starZ (C c) = C c`. -/
lemma starZ_C {K : Type*} [CommRing K] (c : K) :
    starZ (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
  ext k
  rw [coeff_starZ, coeff_C_eq, coeff_C_eq]
  by_cases h : k = 0
  · subst h; simp
  · have h' : -k ≠ 0 := neg_ne_zero.mpr h
    simp [h, h']

/-- `starZ f = 0 ↔ f = 0`. -/
lemma starZ_eq_zero_iff {K : Type*} [CommRing K] {f : LaurentPolynomial K} :
    starZ f = 0 ↔ f = 0 :=
  ⟨fun h => by rw [← starZ_invol f, h, map_zero], fun h => by rw [h, map_zero]⟩

/-! ### 3. Polynomial decomposition and the Wronskian degree-parity contradiction -/

/-- Every nonzero `f : LaurentPolynomial K` writes as `T k * toLaurent P` with `P.coeff 0 ≠ 0`. -/
lemma exists_T_mul_toLaurent {K : Type*} [Field K]
    (f : LaurentPolynomial K) (hf : f ≠ 0) :
    ∃ (k : ℤ) (P : Polynomial K),
      P.coeff 0 ≠ 0 ∧ f = LaurentPolynomial.T k * Polynomial.toLaurent P := by
  classical
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 =>
    hf (LaurentPolynomial.ext fun n => by
      have := congrArg (fun g : ℤ →₀ K => g n) h0
      exact this)
  let k : ℤ := f.coeff.support.min' hne
  have hk_mem : k ∈ f.coeff.support := Finset.min'_mem f.coeff.support hne
  have hk_le : ∀ n ∈ f.coeff.support, k ≤ n := fun n hn => Finset.min'_le f.coeff.support n hn
  let g : LaurentPolynomial K := LaurentPolynomial.T (-k) * f
  have hg_supp : ∀ n ∈ g.coeff.support, 0 ≤ n := by
    intro n hn
    have hnz : f.coeff (n + k) ≠ 0 := by
      have hmem := Finsupp.mem_support_iff.mp hn
      rw [show g.coeff n = f.coeff (n + k) by
        dsimp only [g]; rw [coeff_T_mul_eq, sub_neg_eq_add]] at hmem
      exact hmem
    have := hk_le (n + k) (Finsupp.mem_support_iff.mpr hnz)
    omega
  let P : Polynomial K :=
    ∑ n ∈ g.coeff.support, Polynomial.C (g.coeff n) * Polynomial.X ^ n.toNat
  have htoL : Polynomial.toLaurent P = g := by
    ext m
    dsimp only [P]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hm : m ∈ g.coeff.support
    · have hm0 : 0 ≤ m := hg_supp m hm
      rw [Finset.sum_eq_single m]
      · rw [Polynomial.toLaurent_C_mul_X_pow, mul_comm, coeff_T_mul_eq, coeff_C_eq,
          Int.toNat_of_nonneg hm0, sub_self, ite_eq_left rfl]
      · intro n hn hne'
        have hn0 : 0 ≤ n := hg_supp n hn
        have hsub : m - (n.toNat : ℤ) ≠ 0 := by omega
        rw [Polynomial.toLaurent_C_mul_X_pow, mul_comm, coeff_T_mul_eq, coeff_C_eq,
          ite_eq_right hsub]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · exact (by simpa [Finsupp.mem_support_iff] using hm : g.coeff m = 0).symm
      · intro n hn
        have hn0 : 0 ≤ n := hg_supp n hn
        have hne' : n ≠ m := fun h => hm (h ▸ hn)
        have hsub : m - (n.toNat : ℤ) ≠ 0 := by omega
        rw [Polynomial.toLaurent_C_mul_X_pow, mul_comm, coeff_T_mul_eq, coeff_C_eq,
          ite_eq_right hsub]
  refine ⟨k, P, ?_, ?_⟩
  · have hP0 : P.coeff 0 = f.coeff k := by
      have h0 := congrArg (fun q : LaurentPolynomial K => q.coeff 0) htoL
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_ofNat_eq] at h0
      rw [h0]; dsimp only [g]
      rw [Int.ofNat_zero, coeff_T_mul_eq, show (0 : ℤ) - -k = k by ring]
    rw [hP0]
    exact Finsupp.mem_support_iff.mp hk_mem
  · rw [htoL]
    dsimp only [g]
    rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]

/-- Any `f : LaurentPolynomial K` with `f * starZ f = C c` (`c ≠ 0`) is a Laurent monomial
`T k * C d` with `d ≠ 0`. -/
lemma laurent_monomial_of_mul_starZ_eq_C {K : Type*} [Field K]
    (f : LaurentPolynomial K) (c : K) (hc : c ≠ 0)
    (h : f * starZ f = LaurentPolynomial.C c) :
    ∃ (k : ℤ) (d : K), d ≠ 0 ∧ f = LaurentPolynomial.T k * LaurentPolynomial.C d := by
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h
    have hzero := congrArg (fun p : LaurentPolynomial K => p.coeff 0) h
    rw [coeff_C_eq, ite_eq_left rfl] at hzero
    exact hc hzero.symm
  obtain ⟨k, P, hP0, rfl⟩ := exists_T_mul_toLaurent f hf0
  have hPne : P ≠ 0 := fun h0 => hP0 (by simp [h0])
  have hstar_toL : starZ (Polynomial.toLaurent P) =
      LaurentPolynomial.T (-(P.natDegree : ℤ)) * Polynomial.toLaurent P.reverse := by
    ext m
    rw [coeff_starZ, coeff_T_mul_eq, sub_neg_eq_add]
    by_cases hm : 0 ≤ -m
    · have hmn : -m = ((-m).toNat : ℤ) := (Int.toNat_of_nonneg hm).symm
      by_cases hle : (-m).toNat ≤ P.natDegree
      · have hm2 : 0 ≤ m + (P.natDegree : ℤ) := by omega
        have hsub : (m + (P.natDegree : ℤ)).toNat = P.natDegree - (-m).toNat := by omega
        have h1 : (Polynomial.toLaurent P).coeff (-m) = P.coeff (-m).toNat := by
          conv_lhs => rw [hmn]
          exact toLaurent_coeff_ofNat_eq _ _
        have h2 : (Polynomial.toLaurent P.reverse).coeff (m + (P.natDegree : ℤ)) =
            P.reverse.coeff (m + (P.natDegree : ℤ)).toNat := by
          conv_lhs => rw [← Int.toNat_of_nonneg hm2]
          exact toLaurent_coeff_ofNat_eq _ _
        rw [h1, h2, Polynomial.coeff_reverse, hsub, Polynomial.revAt_le (by omega)]
        congr 1; omega
      · have hgt : P.natDegree < (-m).toNat := by omega
        have hlt0 : m + (P.natDegree : ℤ) < 0 := by omega
        have h1 : (Polynomial.toLaurent P).coeff (-m) = P.coeff (-m).toNat := by
          conv_lhs => rw [hmn]
          exact toLaurent_coeff_ofNat_eq _ _
        rw [h1, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        exact (toLaurent_coeff_neg_eq _ _ hlt0).symm
    · have hgt : P.natDegree < (m + (P.natDegree : ℤ)).toNat := by omega
      have hlt0 : -m < 0 := by omega
      have hnn : 0 ≤ m + (P.natDegree : ℤ) := by omega
      have h2 : (Polynomial.toLaurent P.reverse).coeff (m + (P.natDegree : ℤ)) =
          P.reverse.coeff (m + (P.natDegree : ℤ)).toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hnn]
        exact toLaurent_coeff_ofNat_eq _ _
      rw [toLaurent_coeff_neg_eq _ _ hlt0, h2]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.reverse_natDegree_le P) hgt)).symm
  rw [map_mul, starZ_T, hstar_toL] at h
  have hPmul : Polynomial.toLaurent (P * P.reverse) =
      LaurentPolynomial.T (P.natDegree : ℤ) * LaurentPolynomial.C c := by
    have h1 : LaurentPolynomial.T (-(P.natDegree : ℤ)) * Polynomial.toLaurent (P * P.reverse) =
        LaurentPolynomial.C c := by
      rw [map_mul]
      calc LaurentPolynomial.T (-(P.natDegree : ℤ)) *
              (Polynomial.toLaurent P * Polynomial.toLaurent P.reverse)
          = (LaurentPolynomial.T k * LaurentPolynomial.T (-k)) *
              (LaurentPolynomial.T (-(P.natDegree : ℤ)) *
                (Polynomial.toLaurent P * Polynomial.toLaurent P.reverse)) := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
        _ = (LaurentPolynomial.T k * Polynomial.toLaurent P) *
              (LaurentPolynomial.T (-k) *
                (LaurentPolynomial.T (-(P.natDegree : ℤ)) * Polynomial.toLaurent P.reverse)) := by
            ring
        _ = LaurentPolynomial.C c := h
    calc Polynomial.toLaurent (P * P.reverse)
        = LaurentPolynomial.T (P.natDegree : ℤ) *
            (LaurentPolynomial.T (-(P.natDegree : ℤ)) * Polynomial.toLaurent (P * P.reverse)) := by
          rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
            one_mul]
      _ = LaurentPolynomial.T (P.natDegree : ℤ) * LaurentPolynomial.C c := by rw [h1]
  have hdeg0 : P.natDegree = 0 := by
    by_contra hpos
    have h0 := congrArg (fun q : LaurentPolynomial K => q.coeff 0) hPmul
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_ofNat_eq,
      Polynomial.mul_coeff_zero, Polynomial.coeff_zero_reverse] at h0
    have hrhs :
        (LaurentPolynomial.T (P.natDegree : ℤ) * LaurentPolynomial.C c).coeff ((0 : ℕ) : ℤ) =
          0 := by
      rw [Int.ofNat_zero, coeff_T_mul_eq, coeff_C_eq, ite_eq_right (by omega)]
    rw [hrhs] at h0
    exact mul_ne_zero hP0 (Polynomial.leadingCoeff_ne_zero.mpr hPne) h0
  refine ⟨k, P.coeff 0, hP0, ?_⟩
  conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.toLaurent_C]

/-- Star involution applied to `toLaurent P`:
`starZ (toLaurent P) = T (-deg P) * toLaurent P.reverse`. -/
lemma starZ_toLaurent {K : Type*} [Field K] (P : Polynomial K) :
    starZ (Polynomial.toLaurent P) =
      LaurentPolynomial.T (-(P.natDegree : ℤ)) * Polynomial.toLaurent P.reverse := by
  ext m
  rw [coeff_starZ, coeff_T_mul_eq, sub_neg_eq_add]
  by_cases hm : 0 ≤ -m
  · have hmn : -m = ((-m).toNat : ℤ) := (Int.toNat_of_nonneg hm).symm
    by_cases hle : (-m).toNat ≤ P.natDegree
    · have hm2 : 0 ≤ m + (P.natDegree : ℤ) := by omega
      have hsub : (m + (P.natDegree : ℤ)).toNat = P.natDegree - (-m).toNat := by omega
      have h1 : (Polynomial.toLaurent P).coeff (-m) = P.coeff (-m).toNat := by
        conv_lhs => rw [hmn]
        exact toLaurent_coeff_ofNat_eq _ _
      have h2 : (Polynomial.toLaurent P.reverse).coeff (m + (P.natDegree : ℤ)) =
          P.reverse.coeff (m + (P.natDegree : ℤ)).toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hm2]
        exact toLaurent_coeff_ofNat_eq _ _
      rw [h1, h2, Polynomial.coeff_reverse, hsub, Polynomial.revAt_le (by omega)]
      congr 1; omega
    · have hgt : P.natDegree < (-m).toNat := by omega
      have hlt0 : m + (P.natDegree : ℤ) < 0 := by omega
      have h1 : (Polynomial.toLaurent P).coeff (-m) = P.coeff (-m).toNat := by
        conv_lhs => rw [hmn]
        exact toLaurent_coeff_ofNat_eq _ _
      rw [h1, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      exact (toLaurent_coeff_neg_eq _ _ hlt0).symm
  · have hgt : P.natDegree < (m + (P.natDegree : ℤ)).toNat := by omega
    have hlt0 : -m < 0 := by omega
    have hnn : 0 ≤ m + (P.natDegree : ℤ) := by omega
    have h2 : (Polynomial.toLaurent P.reverse).coeff (m + (P.natDegree : ℤ)) =
        P.reverse.coeff (m + (P.natDegree : ℤ)).toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
      exact toLaurent_coeff_ofNat_eq _ _
    rw [toLaurent_coeff_neg_eq _ _ hlt0, h2]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.reverse_natDegree_le P) hgt)).symm

/-- Polynomial-level Wronskian degree-parity impossibility in characteristic `0`:
no coprime pairs `(P, P.reverse)` and `(R, R.reverse)` over a field `K` of characteristic `0`
can satisfy the Murray reduced equations. -/
lemma murray_poly_contradiction {K : Type*} [Field K] [CharZero K]
    (P R F₆ : Polynomial K) (k s : ℤ) (ε η c₀ : K)
    (hP0 : P.coeff 0 ≠ 0) (hR0 : R.coeff 0 ≠ 0) (hF₆ne : F₆ ≠ 0) (hc₀ : c₀ ≠ 0)
    (_hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1)
    (hcopP : IsCoprime P P.reverse) (hcopR : IsCoprime R R.reverse)
    (hdivF₆ : P * P.reverse ∣ F₆)
    (h1sub : ∀ (A_num : Polynomial K),
      A_num = (if 0 < 2 * k - 1 then
        (Polynomial.X ^ (2 * k - 1).toNat * P ^ 2 - P.reverse ^ 2) ^ 2
        else (P ^ 2 - Polynomial.X ^ (1 - 2 * k).toNat * P.reverse ^ 2) ^ 2) →
      ∃ (e₁ e₂ : ℕ),
        (if 0 ≤ s then Polynomial.X ^ e₁ * (R.reverse - Polynomial.C η * Polynomial.X ^ s.toNat * R)
         else Polynomial.X ^ e₁ * (Polynomial.X ^ (-s).toNat * R.reverse - Polynomial.C η * R)) *
          (P ^ 2 * P.reverse ^ 2) =
        Polynomial.C c₀⁻¹ * Polynomial.X ^ e₂ * R.reverse * A_num * F₆) :
    False := by
  have hPne : P ≠ 0 := fun h0 => hP0 (by simp [h0])
  have hRne : R ≠ 0 := fun h0 => hR0 (by simp [h0])
  have hPrev0 : P.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hRrev0 : R.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hPrev_ne : P.reverse ≠ 0 := fun h0 => hPrev0 (by simp [h0])
  have hRrev_ne : R.reverse ≠ 0 := fun h0 => hRrev0 (by simp [h0])
  have hP_rev_deg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0),
      Nat.sub_zero]
  have hR_rev_deg : R.reverse.natDegree = R.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hR0),
      Nat.sub_zero]
  have hP_rev_rev : P.reverse.reverse = P := reverse_reverse_eq P hP0
  have hR_rev_rev : R.reverse.reverse = R := reverse_reverse_eq R hR0
  set d := P.natDegree
  set r := R.natDegree
  -- Define `M = |2k - 1| ≥ 1` and `Q = X^M P^2 - P_rev^2` (or `P^2 - X^M P_rev^2`).
  let M : ℕ := if 0 < 2 * k - 1 then (2 * k - 1).toNat else (1 - 2 * k).toNat
  have hM_pos : 1 ≤ M := by
    dsimp only [M]; split_ifs <;> omega
  let Q : Polynomial K :=
    if 0 < 2 * k - 1 then Polynomial.X ^ M * P ^ 2 - P.reverse ^ 2
    else P ^ 2 - Polynomial.X ^ M * P.reverse ^ 2
  have hQ_deg : Q.natDegree = M + 2 * d := by
    dsimp only [Q]
    have hdP2 : (P ^ 2).natDegree = 2 * d := by
      rw [Polynomial.natDegree_pow]
    have hdPr2 : (P.reverse ^ 2).natDegree = 2 * d := by
      rw [Polynomial.natDegree_pow, hP_rev_deg]
    split_ifs
    · have hd1 : (Polynomial.X ^ M * P ^ 2).natDegree = M + 2 * d := by
        rw [Polynomial.natDegree_mul (pow_ne_zero M Polynomial.X_ne_zero) (pow_ne_zero 2 hPne),
          Polynomial.natDegree_X_pow, hdP2]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hd1]
    · have hd1 : (Polynomial.X ^ M * P.reverse ^ 2).natDegree = M + 2 * d := by
        rw [Polynomial.natDegree_mul (pow_ne_zero M Polynomial.X_ne_zero) (pow_ne_zero 2 hPrev_ne),
          Polynomial.natDegree_X_pow, hdPr2]
      rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by omega), hd1]
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  -- `Q` is coprime to `X`, `P`, and `P.reverse`.
  have hQ0 : Q.coeff 0 ≠ 0 := by
    dsimp only [Q]
    have hXM0 : (Polynomial.X ^ M : Polynomial K).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    split_ifs
    · rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, hXM0, zero_mul, zero_sub,
        neg_ne_zero, sq, Polynomial.mul_coeff_zero]
      exact mul_ne_zero hPrev0 hPrev0
    · rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, hXM0, zero_mul, sub_zero,
        sq, Polynomial.mul_coeff_zero]
      exact mul_ne_zero hP0 hP0
  -- Extract `G` with `F₆ = P * P.reverse * G`, and unpack `h1sub`.
  obtain ⟨G, hF₆_eq⟩ := hdivF₆
  have hGne : G ≠ 0 := fun h0 => hF₆ne (by rw [hF₆_eq, h0, mul_zero])
  obtain ⟨e₁, e₂, heq⟩ := h1sub (Q ^ 2) (by dsimp only [Q, M]; split_ifs <;> rfl)
  -- Define `U, V, W = U - V` depending on `s ≥ 0` vs `s < 0`.
  let U : Polynomial K := if 0 ≤ s then R.reverse else Polynomial.X ^ (-s).toNat * R.reverse
  let V : Polynomial K := if 0 ≤ s then Polynomial.C η * Polynomial.X ^ s.toNat * R
    else Polynomial.C η * R
  let W : Polynomial K := U - V
  have heqW : Polynomial.X ^ e₁ * W * (P * P.reverse) =
      Polynomial.C c₀⁻¹ * Polynomial.X ^ e₂ * R.reverse * Q ^ 2 * G := by
    have hP2 : P ^ 2 * P.reverse ^ 2 = (P * P.reverse) * (P * P.reverse) := by ring
    have hnePP : P * P.reverse ≠ 0 := mul_ne_zero hPne hPrev_ne
    apply mul_right_cancel₀ hnePP
    have hW_eq :
        (if 0 ≤ s then
            Polynomial.X ^ e₁ * (R.reverse - Polynomial.C η * Polynomial.X ^ s.toNat * R)
          else Polynomial.X ^ e₁ * (Polynomial.X ^ (-s).toNat * R.reverse - Polynomial.C η * R)) =
        Polynomial.X ^ e₁ * W := by
      dsimp only [W, U, V]; split_ifs <;> rfl
    rw [hW_eq, hP2, hF₆_eq] at heq
    linear_combination heq
  -- Step A: `R.reverse ∣ P * P.reverse`, hence `R ∣ P * P.reverse`, hence `r ≤ d`.
  have hcop_WRrev : IsCoprime W R.reverse := by
    have hη_ne : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    have hcop_Cη : ∀ q : Polynomial K, IsCoprime (Polynomial.C η) q := fun q =>
      ⟨Polynomial.C η⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hη_ne, map_one, zero_mul, add_zero]⟩
    have hcop_XRrev : IsCoprime Polynomial.X R.reverse := by
      have : Polynomial.X ∣ (R.reverse - Polynomial.C (R.reverse.coeff 0)) := by
        rw [Polynomial.X_dvd_iff]; simp
      obtain ⟨T, hT⟩ := this
      refine ⟨-Polynomial.C (R.reverse.coeff 0)⁻¹ * T, Polynomial.C (R.reverse.coeff 0)⁻¹, ?_⟩
      calc -Polynomial.C (R.reverse.coeff 0)⁻¹ * T * Polynomial.X +
              Polynomial.C (R.reverse.coeff 0)⁻¹ * R.reverse
          = Polynomial.C (R.reverse.coeff 0)⁻¹ * (R.reverse - Polynomial.X * T) := by ring
        _ = Polynomial.C (R.reverse.coeff 0)⁻¹ * Polynomial.C (R.reverse.coeff 0) := by
            rw [← hT]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hRrev0, map_one]
    dsimp only [W, U, V]
    split_ifs
    · have h1 : IsCoprime (Polynomial.C η * Polynomial.X ^ s.toNat * R) R.reverse :=
        ((hcop_Cη R.reverse).mul_left (hcop_XRrev.pow_left)).mul_left hcopR
      rcases h1 with ⟨a, b, hab⟩
      exact ⟨-a, b + a, by linear_combination hab⟩
    · have h1 : IsCoprime (Polynomial.C η * R) R.reverse :=
        (hcop_Cη R.reverse).mul_left hcopR
      rcases h1 with ⟨a, b, hab⟩
      exact ⟨-a, b + a * Polynomial.X ^ (-s).toNat, by linear_combination hab⟩
  have hcop_XRrev : IsCoprime Polynomial.X R.reverse := by
    have : Polynomial.X ∣ (R.reverse - Polynomial.C (R.reverse.coeff 0)) := by
      rw [Polynomial.X_dvd_iff]; simp
    obtain ⟨T, hT⟩ := this
    refine ⟨-Polynomial.C (R.reverse.coeff 0)⁻¹ * T, Polynomial.C (R.reverse.coeff 0)⁻¹, ?_⟩
    calc -Polynomial.C (R.reverse.coeff 0)⁻¹ * T * Polynomial.X +
            Polynomial.C (R.reverse.coeff 0)⁻¹ * R.reverse
        = Polynomial.C (R.reverse.coeff 0)⁻¹ * (R.reverse - Polynomial.X * T) := by ring
      _ = Polynomial.C (R.reverse.coeff 0)⁻¹ * Polynomial.C (R.reverse.coeff 0) := by
          rw [← hT]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hRrev0, map_one]
  have hRrev_dvd : R.reverse ∣ P * P.reverse := by
    have hdvd : R.reverse ∣ Polynomial.X ^ e₁ * W * (P * P.reverse) := by
      rw [heqW]
      exact ⟨Polynomial.C c₀⁻¹ * Polynomial.X ^ e₂ * Q ^ 2 * G, by ring⟩
    have hcop_lhs : IsCoprime R.reverse (Polynomial.X ^ e₁ * W) :=
      (hcop_XRrev.symm.pow_right).mul_right hcop_WRrev.symm
    exact hcop_lhs.dvd_of_dvd_mul_left hdvd
  have hR_dvd : R ∣ P * P.reverse := by
    obtain ⟨H, hH⟩ := hRrev_dvd
    have hrev := congrArg Polynomial.reverse hH
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
      hR_rev_rev, hP_rev_rev, mul_comm P.reverse P] at hrev
    exact ⟨H.reverse, hrev⟩
  have hRR_dvd : R * R.reverse ∣ P * P.reverse := hcopR.mul_dvd hR_dvd hRrev_dvd
  have hr_le_d : r ≤ d := by
    have hle := Polynomial.natDegree_le_of_dvd hRR_dvd (mul_ne_zero hPne hPrev_ne)
    rw [Polynomial.natDegree_mul hRne hRrev_ne, Polynomial.natDegree_mul hPne hPrev_ne,
      hR_rev_deg, hP_rev_deg] at hle
    omega
  -- Step B: `Q ^ 2 ∣ W`.
  have hcop_QP : IsCoprime Q P := by
    have hcop_P2 : IsCoprime (P.reverse ^ 2) P := hcopP.symm.pow_left
    dsimp only [Q]
    split_ifs
    · rcases hcop_P2 with ⟨a, b, hab⟩
      exact ⟨-a, b + a * Polynomial.X ^ M * P, by linear_combination hab⟩
    · have hcop_XM : IsCoprime (Polynomial.X ^ M) P := by
        have : Polynomial.X ∣ (P - Polynomial.C (P.coeff 0)) := by
          rw [Polynomial.X_dvd_iff]; simp
        obtain ⟨T, hT⟩ := this
        have hXP : IsCoprime Polynomial.X P := by
          refine ⟨-Polynomial.C (P.coeff 0)⁻¹ * T, Polynomial.C (P.coeff 0)⁻¹, ?_⟩
          calc -Polynomial.C (P.coeff 0)⁻¹ * T * Polynomial.X +
                  Polynomial.C (P.coeff 0)⁻¹ * P
              = Polynomial.C (P.coeff 0)⁻¹ * (P - Polynomial.X * T) := by ring
            _ = Polynomial.C (P.coeff 0)⁻¹ * Polynomial.C (P.coeff 0) := by rw [← hT]; ring
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hP0, map_one]
        exact hXP.pow_left
      rcases hcop_XM.mul_left hcop_P2 with ⟨a, b, hab⟩
      exact ⟨-a, b + a * P, by linear_combination hab⟩
  have hcop_QPrev : IsCoprime Q P.reverse := by
    have hcop_P2 : IsCoprime (P ^ 2) P.reverse := hcopP.pow_left
    dsimp only [Q]
    split_ifs
    · have hcop_XM : IsCoprime (Polynomial.X ^ M) P.reverse := by
        have : Polynomial.X ∣ (P.reverse - Polynomial.C (P.reverse.coeff 0)) := by
          rw [Polynomial.X_dvd_iff]; simp
        obtain ⟨T, hT⟩ := this
        have hXPr : IsCoprime Polynomial.X P.reverse := by
          refine ⟨-Polynomial.C (P.reverse.coeff 0)⁻¹ * T, Polynomial.C (P.reverse.coeff 0)⁻¹, ?_⟩
          calc -Polynomial.C (P.reverse.coeff 0)⁻¹ * T * Polynomial.X +
                  Polynomial.C (P.reverse.coeff 0)⁻¹ * P.reverse
              = Polynomial.C (P.reverse.coeff 0)⁻¹ * (P.reverse - Polynomial.X * T) := by ring
            _ = Polynomial.C (P.reverse.coeff 0)⁻¹ * Polynomial.C (P.reverse.coeff 0) := by
                rw [← hT]; ring
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hPrev0, map_one]
        exact hXPr.pow_left
      rcases hcop_XM.mul_left hcop_P2 with ⟨a, b, hab⟩
      exact ⟨a, b + a * P.reverse, by linear_combination hab⟩
    · rcases hcop_P2 with ⟨a, b, hab⟩
      exact ⟨a, b + a * Polynomial.X ^ M * P.reverse, by linear_combination hab⟩
  have hcop_QX' : IsCoprime Q Polynomial.X := by
    have : Polynomial.X ∣ (Q - Polynomial.C (Q.coeff 0)) := by
      rw [Polynomial.X_dvd_iff]; simp
    obtain ⟨T, hT⟩ := this
    refine ⟨Polynomial.C (Q.coeff 0)⁻¹, -Polynomial.C (Q.coeff 0)⁻¹ * T, ?_⟩
    calc Polynomial.C (Q.coeff 0)⁻¹ * Q + -Polynomial.C (Q.coeff 0)⁻¹ * T * Polynomial.X
        = Polynomial.C (Q.coeff 0)⁻¹ * (Q - Polynomial.X * T) := by ring
      _ = Polynomial.C (Q.coeff 0)⁻¹ * Polynomial.C (Q.coeff 0) := by rw [← hT]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hQ0, map_one]
  have hQ2_dvd_W : Q ^ 2 ∣ W := by
    have hdvd : Q ^ 2 ∣ W * (Polynomial.X ^ e₁ * (P * P.reverse)) := by
      have : W * (Polynomial.X ^ e₁ * (P * P.reverse)) =
          Polynomial.X ^ e₁ * W * (P * P.reverse) := by ring
      rw [this, heqW]
      exact ⟨Polynomial.C c₀⁻¹ * Polynomial.X ^ e₂ * R.reverse * G, by ring⟩
    have hcop_all : IsCoprime (Q ^ 2) (Polynomial.X ^ e₁ * (P * P.reverse)) :=
      ((hcop_QX'.pow_right).mul_right (hcop_QP.mul_right hcop_QPrev)).pow_left
    exact hcop_all.dvd_of_dvd_mul_right hdvd
  -- Step C: Wronskian `Q ∣ N_ψ`, where
  -- `N_ψ = s * R * R.reverse + X * R' * R.reverse - X * R * R.reverse'`.
  let Nψ : Polynomial K :=
    Polynomial.C (s : K) * R * R.reverse +
    Polynomial.X * Polynomial.derivative R * R.reverse -
    Polynomial.X * R * Polynomial.derivative R.reverse
  have hQ_dvd_Nψ : Q ∣ Nψ := by
    obtain ⟨H, hWH⟩ := hQ2_dvd_W
    have hQW : Q ∣ W := ⟨Q * H, by rw [hWH]; ring⟩
    have hQW' : Q ∣ Polynomial.derivative W := by
      rw [hWH, sq, Polynomial.derivative_mul, Polynomial.derivative_mul]
      refine dvd_add ?_ ?_
      · exact ⟨2 * Polynomial.derivative Q * H, by ring⟩
      · exact ⟨Q * Polynomial.derivative H, by ring⟩
    have hQ_wronsk :
        Q ∣ Polynomial.X * (Polynomial.derivative U * V - U * Polynomial.derivative V) := by
      have hid : Polynomial.derivative U * V - U * Polynomial.derivative V =
          Polynomial.derivative W * U - W * Polynomial.derivative U := by
        dsimp only [W]; rw [Polynomial.derivative_sub]; ring
      rw [hid]
      exact dvd_mul_of_dvd_right
        (dvd_sub (dvd_mul_of_dvd_left hQW' U) (dvd_mul_of_dvd_left hQW _)) _
    have hwronsk_eq :
        Polynomial.X * (Polynomial.derivative U * V - U * Polynomial.derivative V) =
        -(Polynomial.C η * Polynomial.X ^ s.natAbs * Nψ) := by
      dsimp only [U, V, Nψ]
      split_ifs with hs
      · have hs_eq : (s.toNat : K) = (s : K) := by
          have : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
          exact_mod_cast this
        have hnat : s.toNat = s.natAbs := by omega
        rw [hnat, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_X_pow]
        have hXpow : Polynomial.X * (Polynomial.C (s.natAbs : K) * Polynomial.X ^ (s.natAbs - 1)) =
            Polynomial.C (s : K) * Polynomial.X ^ s.natAbs := by
          cases hna : s.natAbs with
          | zero =>
            have hs0 : s = 0 := by omega
            simp [hs0]
          | succ m =>
            have hs_m : (s : K) = ((m + 1 : ℕ) : K) := by
              rw [← hs_eq, hnat, hna]
            rw [hs_m, Nat.add_sub_cancel, pow_succ]; ring
        calc Polynomial.X *
                (Polynomial.derivative R.reverse *
                  (Polynomial.C η * Polynomial.X ^ s.natAbs * R) -
                R.reverse *
                  (Polynomial.C η *
                    (Polynomial.C (s.natAbs : K) * Polynomial.X ^ (s.natAbs - 1)) * R +
                  Polynomial.C η * Polynomial.X ^ s.natAbs * Polynomial.derivative R))
            = Polynomial.C η * Polynomial.X ^ s.natAbs *
                (Polynomial.X * R * Polynomial.derivative R.reverse -
                  Polynomial.X * Polynomial.derivative R * R.reverse) -
              Polynomial.C η * R * R.reverse *
                (Polynomial.X *
                  (Polynomial.C (s.natAbs : K) * Polynomial.X ^ (s.natAbs - 1))) := by
              ring
          _ = Polynomial.C η * Polynomial.X ^ s.natAbs *
                (Polynomial.X * R * Polynomial.derivative R.reverse -
                  Polynomial.X * Polynomial.derivative R * R.reverse) -
              Polynomial.C η * R * R.reverse *
                (Polynomial.C (s : K) * Polynomial.X ^ s.natAbs) := by
              rw [hXpow]
          _ = -(Polynomial.C η * Polynomial.X ^ s.natAbs *
                (Polynomial.C (s : K) * R * R.reverse +
                  Polynomial.X * Polynomial.derivative R * R.reverse -
                  Polynomial.X * R * Polynomial.derivative R.reverse)) := by ring
      · have hs_neg : s < 0 := by omega
        have hnat : (-s).toNat = s.natAbs := by omega
        have hpos : 0 < s.natAbs := by omega
        rw [hnat, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_X_pow]
        have hXpow : Polynomial.X * (Polynomial.C (s.natAbs : K) * Polynomial.X ^ (s.natAbs - 1)) =
            -Polynomial.C (s : K) * Polynomial.X ^ s.natAbs := by
          cases hna : s.natAbs with
          | zero => omega
          | succ m =>
            have hs_m : (s : K) = -((m + 1 : ℕ) : K) := by
              have : (-s : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
              have hcast : ((-s : ℤ) : K) = ((m + 1 : ℕ) : K) := by exact_mod_cast this
              push_cast at hcast ⊢; linear_combination -hcast
            rw [hs_m, map_neg, neg_neg, Nat.add_sub_cancel, pow_succ]
            ring
        calc Polynomial.X *
                ((Polynomial.C (s.natAbs : K) * Polynomial.X ^ (s.natAbs - 1) * R.reverse +
                Polynomial.X ^ s.natAbs * Polynomial.derivative R.reverse) *
                  (Polynomial.C η * R) -
                Polynomial.X ^ s.natAbs * R.reverse *
                  (Polynomial.C η * Polynomial.derivative R))
            = Polynomial.C η * R * R.reverse *
                (Polynomial.X * (Polynomial.C (s.natAbs : K) * Polynomial.X ^ (s.natAbs - 1))) +
              Polynomial.C η * Polynomial.X ^ s.natAbs *
                (Polynomial.X * R * Polynomial.derivative R.reverse -
                  Polynomial.X * Polynomial.derivative R * R.reverse) := by ring
          _ = Polynomial.C η * R * R.reverse * (-Polynomial.C (s : K) * Polynomial.X ^ s.natAbs) +
              Polynomial.C η * Polynomial.X ^ s.natAbs *
                (Polynomial.X * R * Polynomial.derivative R.reverse -
                  Polynomial.X * Polynomial.derivative R * R.reverse) := by rw [hXpow]
          _ = -(Polynomial.C η * Polynomial.X ^ s.natAbs *
                (Polynomial.C (s : K) * R * R.reverse +
                  Polynomial.X * Polynomial.derivative R * R.reverse -
                  Polynomial.X * R * Polynomial.derivative R.reverse)) := by ring
    rw [hwronsk_eq, dvd_neg] at hQ_wronsk
    have hη_ne : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    have hQ_dvd_XN : Q ∣ Polynomial.X ^ s.natAbs * Nψ := by
      obtain ⟨T, hT⟩ := hQ_wronsk
      refine ⟨Polynomial.C η⁻¹ * T, ?_⟩
      calc Polynomial.X ^ s.natAbs * Nψ
          = Polynomial.C η⁻¹ * (Polynomial.C η * Polynomial.X ^ s.natAbs * Nψ) := by
            rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hη_ne, map_one, one_mul]
        _ = Polynomial.C η⁻¹ * (Q * T) := by rw [hT]
        _ = Q * (Polynomial.C η⁻¹ * T) := by ring
    exact (hcop_QX'.pow_right).dvd_of_dvd_mul_left hQ_dvd_XN
  -- Step D: Show `Nψ ≠ 0` using `CharZero K`, and `Nψ.natDegree ≤ 2 * r`.
  have hNψ_ne : Nψ ≠ 0 := by
    intro hN0
    have hs0_K : (s : K) = 0 := by
      have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hN0
      dsimp only [Nψ] at h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero,
        Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, zero_mul, add_zero, sub_zero,
        Polynomial.coeff_zero] at h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hRrev0)).resolve_right hR0
    have hs0 : s = 0 := Int.cast_eq_zero.mp hs0_K
    have hX_deriv :
        Polynomial.X *
          (Polynomial.derivative R * R.reverse - R * Polynomial.derivative R.reverse) = 0 := by
      dsimp only [Nψ] at hN0
      rw [hs0_K, map_zero, zero_mul, zero_mul, zero_add] at hN0
      linear_combination hN0
    have hderiv_eq : Polynomial.derivative R * R.reverse = R * Polynomial.derivative R.reverse :=
      sub_eq_zero.mp ((mul_eq_zero.mp hX_deriv).resolve_left Polynomial.X_ne_zero)
    have hR_dvd_dR : R ∣ Polynomial.derivative R := by
      have : R ∣ Polynomial.derivative R * R.reverse := ⟨Polynomial.derivative R.reverse, hderiv_eq⟩
      exact hcopR.dvd_of_dvd_mul_right this
    have hdR_zero : Polynomial.derivative R = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hR_dvd_dR hne
      have hr_ne : R.natDegree ≠ 0 := fun h0 =>
        hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
      have hlt := Polynomial.natDegree_derivative_lt hr_ne
      omega
    have hr0 : R.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < R.natDegree := Nat.pos_of_ne_zero hne
      have hc := congrArg (fun p : Polynomial K => p.coeff (R.natDegree - 1)) hdR_zero
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hpos] at hc
      have hcast_eq : ((R.natDegree - 1 : ℕ) : K) + 1 = (R.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel hpos
      rw [hcast_eq] at hc
      have hcast : ((R.natDegree : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hne
      have hlc : R.coeff R.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRne
      exact mul_ne_zero hlc hcast hc
    have hR_eq_C : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr0
    have hRrev_eq_R : R.reverse = R := by
      rw [hR_eq_C, Polynomial.reverse_C]
    -- Now `W = (1 - η) * R`: either `η = 1` (forcing `W = 0`, contradicting `Q^2 G ≠ 0`) or
    -- `η = -1` (forcing `W = 2 * R` nonzero constant, contradicting `Q^2 ∣ W` with `deg Q ≥ 1`).
    have hW_eq : W = Polynomial.C (1 - η) * R := by
      dsimp only [W, U, V]
      rw [hs0]
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, mul_one, hRrev_eq_R, map_sub,
        map_one]
      ring
    rcases hη with rfl | rfl
    · rw [sub_self, map_zero, zero_mul] at hW_eq
      rw [hW_eq, mul_zero, zero_mul] at heqW
      have hrhs_ne : Polynomial.C c₀⁻¹ * Polynomial.X ^ e₂ * R.reverse * Q ^ 2 * G ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hRrev_ne) ?_) hGne
        · exact Polynomial.C_ne_zero.mpr (inv_ne_zero hc₀)
        · exact pow_ne_zero e₂ Polynomial.X_ne_zero
        · exact pow_ne_zero 2 hQ_ne
      exact hrhs_ne heqW.symm
    · have hW_ne : W ≠ 0 := by
        rw [hW_eq]
        refine mul_ne_zero (Polynomial.C_ne_zero.mpr ?_) hRne
        norm_num
      have hW_deg : W.natDegree = 0 := by
        rw [hW_eq, hR_eq_C, ← map_mul, Polynomial.natDegree_C]
      have hle := Polynomial.natDegree_le_of_dvd hQ2_dvd_W hW_ne
      rw [Polynomial.natDegree_pow, hQ_deg, hW_deg] at hle
      omega
  have hNψ_deg : Nψ.natDegree ≤ 2 * r := by
    dsimp only [Nψ]
    have h1 : (Polynomial.C (s : K) * R * R.reverse).natDegree ≤ 2 * r := by
      calc (Polynomial.C (s : K) * R * R.reverse).natDegree
          ≤ (Polynomial.C (s : K) * R).natDegree + R.reverse.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C (s : K)).natDegree + R.natDegree + R.reverse.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ = 2 * r := by rw [Polynomial.natDegree_C, hR_rev_deg]; omega
    have h2 : (Polynomial.X * Polynomial.derivative R * R.reverse).natDegree ≤ 2 * r := by
      by_cases hdR : Polynomial.derivative R = 0
      · rw [hdR, mul_zero, zero_mul, Polynomial.natDegree_zero]; omega
      · have hr_ne : R.natDegree ≠ 0 := fun h0 =>
          hdR (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
        have hlt := Polynomial.natDegree_derivative_lt hr_ne
        calc (Polynomial.X * Polynomial.derivative R * R.reverse).natDegree
            ≤ (Polynomial.X * Polynomial.derivative R).natDegree + R.reverse.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ Polynomial.X.natDegree + (Polynomial.derivative R).natDegree + R.reverse.natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ 1 + (r - 1) + r := by rw [Polynomial.natDegree_X, hR_rev_deg]; omega
          _ = 2 * r := by omega
    have h3 : (Polynomial.X * R * Polynomial.derivative R.reverse).natDegree ≤ 2 * r := by
      by_cases hdRr : Polynomial.derivative R.reverse = 0
      · rw [hdRr, mul_zero, Polynomial.natDegree_zero]; omega
      · have hr_ne : R.reverse.natDegree ≠ 0 := fun h0 =>
          hdRr (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
        have hlt := Polynomial.natDegree_derivative_lt hr_ne
        calc (Polynomial.X * R * Polynomial.derivative R.reverse).natDegree
            ≤ (Polynomial.X * R).natDegree + (Polynomial.derivative R.reverse).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ Polynomial.X.natDegree + R.natDegree + (Polynomial.derivative R.reverse).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ 1 + r + (r - 1) := by rw [Polynomial.natDegree_X, hR_rev_deg] at *; omega
          _ = 2 * r := by omega
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)) h3)
  -- Final degree contradiction: `2 * d + 1 ≤ M + 2 * d = deg Q ≤ deg Nψ ≤ 2 * r ≤ 2 * d`!
  have hQ_le_Nψ := Polynomial.natDegree_le_of_dvd hQ_dvd_Nψ hNψ_ne
  omega

/-- Injectivity of `Polynomial.toLaurent`. -/
lemma toLaurent_injective {K : Type*} [Field K] :
    Function.Injective (Polynomial.toLaurent : Polynomial K → LaurentPolynomial K) := by
  intro P Q h
  ext n
  have := congrArg (fun f : LaurentPolynomial K => f.coeff (n : ℤ)) h
  simpa only [toLaurent_coeff_ofNat_eq] using this

/-- If `T k₁ * toLaurent F₁` and `T k₂ * toLaurent F₂` have the same `f * starZ f` norm
and nonzero constant terms, then `F₁ * F₁.reverse = F₂ * F₂.reverse`. -/
lemma mul_reverse_eq_of_mul_starZ_eq {K : Type*} [Field K]
    (F₁ F₂ : Polynomial K) (k₁ k₂ : ℤ)
    (hF₁ : F₁.coeff 0 ≠ 0) (hF₂ : F₂.coeff 0 ≠ 0)
    (h : (LaurentPolynomial.T k₁ * Polynomial.toLaurent F₁) *
          starZ (LaurentPolynomial.T k₁ * Polynomial.toLaurent F₁) =
        (LaurentPolynomial.T k₂ * Polynomial.toLaurent F₂) *
          starZ (LaurentPolynomial.T k₂ * Polynomial.toLaurent F₂)) :
    F₁ * F₁.reverse = F₂ * F₂.reverse := by
  have hF₁ne : F₁ ≠ 0 := fun h0 => hF₁ (by simp [h0])
  have hF₂ne : F₂ ≠ 0 := fun h0 => hF₂ (by simp [h0])
  have hnorm : ∀ (k : ℤ) (F : Polynomial K),
      (LaurentPolynomial.T k * Polynomial.toLaurent F) *
        starZ (LaurentPolynomial.T k * Polynomial.toLaurent F) =
      LaurentPolynomial.T (-(F.natDegree : ℤ)) * Polynomial.toLaurent (F * F.reverse) := by
    intro k F
    rw [map_mul, starZ_T, starZ_toLaurent, map_mul]
    calc LaurentPolynomial.T k * Polynomial.toLaurent F *
            (LaurentPolynomial.T (-k) *
              (LaurentPolynomial.T (-(F.natDegree : ℤ)) * Polynomial.toLaurent F.reverse))
        = (LaurentPolynomial.T k * LaurentPolynomial.T (-k)) *
            LaurentPolynomial.T (-(F.natDegree : ℤ)) *
            (Polynomial.toLaurent F * Polynomial.toLaurent F.reverse) := by ring
      _ = LaurentPolynomial.T (-(F.natDegree : ℤ)) *
            (Polynomial.toLaurent F * Polynomial.toLaurent F.reverse) := by
          rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
  rw [hnorm, hnorm] at h
  have hc0₁ : (F₁ * F₁.reverse).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero hF₁ (Polynomial.leadingCoeff_ne_zero.mpr hF₁ne)
  have hc0₂ : (F₂ * F₂.reverse).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero hF₂ (Polynomial.leadingCoeff_ne_zero.mpr hF₂ne)
  have hdeg : F₁.natDegree = F₂.natDegree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcoeff := congrArg (fun q : LaurentPolynomial K => q.coeff (-(F₂.natDegree : ℤ))) h
      rw [coeff_T_mul_eq, coeff_T_mul_eq, sub_self,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_ofNat_eq] at hcoeff
      have hneg : -(F₂.natDegree : ℤ) - -(F₁.natDegree : ℤ) < 0 := by omega
      rw [toLaurent_coeff_neg_eq _ _ hneg] at hcoeff
      exact hc0₂ hcoeff.symm
    · have hcoeff := congrArg (fun q : LaurentPolynomial K => q.coeff (-(F₁.natDegree : ℤ))) h
      rw [coeff_T_mul_eq, coeff_T_mul_eq, sub_self,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_ofNat_eq] at hcoeff
      have hneg : -(F₁.natDegree : ℤ) - -(F₂.natDegree : ℤ) < 0 := by omega
      rw [toLaurent_coeff_neg_eq _ _ hneg] at hcoeff
      exact hc0₁ hcoeff
  rw [hdeg] at h
  have htoL : Polynomial.toLaurent (F₁ * F₁.reverse) = Polynomial.toLaurent (F₂ * F₂.reverse) := by
    have hmul := congrArg (LaurentPolynomial.T (F₂.natDegree : ℤ) * ·) h
    simp only [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      one_mul] at hmul
    exact hmul
  exact toLaurent_injective htoL

/-- Factor a pair `(F₁, F₂)` of polynomials with nonzero constant terms and
`F₁ * F₁.reverse = F₂ * F₂.reverse` as `F₁ = D * P` and `F₂ = D * (C ε * P.reverse)`
with `ε = ±1` and `IsCoprime P P.reverse`. -/
lemma exists_coprime_reverse_of_mul_reverse_eq {K : Type*} [Field K]
    (F₁ F₂ : Polynomial K) (hF₁ : F₁.coeff 0 ≠ 0) (hF₂ : F₂.coeff 0 ≠ 0)
    (heq : F₁ * F₁.reverse = F₂ * F₂.reverse) :
    ∃ (D P : Polynomial K) (ε : K),
      (ε = 1 ∨ ε = -1) ∧ P.coeff 0 ≠ 0 ∧ D ≠ 0 ∧ IsCoprime P P.reverse ∧
      F₁ = D * P ∧ F₂ = D * (Polynomial.C ε * P.reverse) := by
  classical
  set D : Polynomial K := EuclideanDomain.gcd F₁ F₂ with hD_def
  obtain ⟨P₁, hF₁_eq⟩ := EuclideanDomain.gcd_dvd_left F₁ F₂
  obtain ⟨P₂, hF₂_eq⟩ := EuclideanDomain.gcd_dvd_right F₁ F₂
  rw [← hD_def] at hF₁_eq hF₂_eq
  have hD0 : D.coeff 0 ≠ 0 := by
    intro h0; rw [hF₁_eq, Polynomial.mul_coeff_zero, h0, zero_mul] at hF₁; exact hF₁ rfl
  have hDne : D ≠ 0 := fun h0 => hD0 (by simp [h0])
  have hP₁0 : P₁.coeff 0 ≠ 0 := by
    intro h0; rw [hF₁_eq, Polynomial.mul_coeff_zero, h0, mul_zero] at hF₁; exact hF₁ rfl
  have hP₂0 : P₂.coeff 0 ≠ 0 := by
    intro h0; rw [hF₂_eq, Polynomial.mul_coeff_zero, h0, mul_zero] at hF₂; exact hF₂ rfl
  have hP₁ne : P₁ ≠ 0 := fun h0 => hP₁0 (by simp [h0])
  have hP₂ne : P₂ ≠ 0 := fun h0 => hP₂0 (by simp [h0])
  have hcop12 : IsCoprime P₁ P₂ := by
    set gA := EuclideanDomain.gcdA F₁ F₂
    set gB := EuclideanDomain.gcdB F₁ F₂
    have hbez : D = F₁ * gA + F₂ * gB := by
      simpa [hD_def, gA, gB] using EuclideanDomain.gcd_eq_gcd_ab F₁ F₂
    have h1 : D * 1 = D * (P₁ * gA + P₂ * gB) := by
      calc D * 1 = D := mul_one D
        _ = F₁ * gA + F₂ * gB := hbez
        _ = (D * P₁) * gA + (D * P₂) * gB := by rw [hF₁_eq, hF₂_eq]
        _ = D * (P₁ * gA + P₂ * gB) := by ring
    have h2 := mul_left_cancel₀ hDne h1
    exact ⟨gA, gB, by linear_combination -h2⟩
  have hPmul : P₁ * P₁.reverse = P₂ * P₂.reverse := by
    have hDD : D * D.reverse ≠ 0 := mul_ne_zero hDne (by
      intro h0
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hDne
      rw [← Polynomial.coeff_zero_reverse, h0, Polynomial.coeff_zero] at hlc
      exact hlc rfl)
    apply mul_left_cancel₀ hDD
    calc D * D.reverse * (P₁ * P₁.reverse)
        = (D * P₁) * (D * P₁).reverse := by rw [Polynomial.reverse_mul_of_domain]; ring
      _ = F₁ * F₁.reverse := by rw [← hF₁_eq]
      _ = F₂ * F₂.reverse := heq
      _ = (D * P₂) * (D * P₂).reverse := by rw [hF₂_eq]
      _ = D * D.reverse * (P₂ * P₂.reverse) := by rw [Polynomial.reverse_mul_of_domain]; ring
  have hP₂_dvd_P₁rev : P₂ ∣ P₁.reverse :=
    hcop12.symm.dvd_of_dvd_mul_left ⟨P₂.reverse, hPmul⟩
  have hP₁_dvd_P₂rev : P₁ ∣ P₂.reverse :=
    hcop12.dvd_of_dvd_mul_left ⟨P₁.reverse, hPmul.symm⟩
  have hP₁rev_dvd_P₂ : P₁.reverse ∣ P₂ := by
    obtain ⟨H, hH⟩ := hP₁_dvd_P₂rev
    have hrev := congrArg Polynomial.reverse hH
    rw [Polynomial.reverse_mul_of_domain, reverse_reverse_eq P₂ hP₂0] at hrev
    exact ⟨H.reverse, hrev⟩
  obtain ⟨u, hu⟩ := hP₁rev_dvd_P₂
  obtain ⟨v, hv⟩ := hP₂_dvd_P₁rev
  have huv : u * v = 1 := by
    have hP₁rev_ne : P₁.reverse ≠ 0 := by
      intro h0
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hP₁ne
      rw [← Polynomial.coeff_zero_reverse, h0, Polynomial.coeff_zero] at hlc
      exact hlc rfl
    apply mul_left_cancel₀ hP₁rev_ne
    calc P₁.reverse * (u * v) = (P₁.reverse * u) * v := by ring
      _ = P₂ * v := by rw [← hu]
      _ = P₁.reverse := hv.symm
      _ = P₁.reverse * 1 := (mul_one _).symm
  have hu_ne : u ≠ 0 := fun h0 => one_ne_zero (by rw [← huv, h0, zero_mul])
  have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (by rw [← huv, h0, mul_zero])
  have hu_deg : u.natDegree = 0 := by
    have h0 := congrArg Polynomial.natDegree huv
    rw [Polynomial.natDegree_mul hu_ne hv_ne, Polynomial.natDegree_one] at h0
    omega
  set ε : K := u.coeff 0
  have hu_eq : u = Polynomial.C ε := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hε_ne : ε ≠ 0 := fun h0 => hu_ne (by rw [hu_eq, h0, map_zero])
  have hP₂_eq : P₂ = Polynomial.C ε * P₁.reverse := by rw [hu, hu_eq, mul_comm]
  have hP₂rev_eq : P₂.reverse = Polynomial.C ε * P₁ := by
    rw [hP₂_eq, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C,
      reverse_reverse_eq P₁ hP₁0]
  have hε_sq : ε = 1 ∨ ε = -1 := by
    rw [hP₂rev_eq, hP₂_eq] at hPmul
    have hPP_ne : P₁ * P₁.reverse ≠ 0 := mul_ne_zero hP₁ne (by
      intro h0
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hP₁ne
      rw [← Polynomial.coeff_zero_reverse, h0, Polynomial.coeff_zero] at hlc
      exact hlc rfl)
    have hC : Polynomial.C (ε ^ 2) = (1 : Polynomial K) := by
      apply mul_right_cancel₀ hPP_ne
      rw [one_mul, map_pow, sq]
      linear_combination -hPmul
    have hval := congrArg (fun p : Polynomial K => p.coeff 0) hC
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_one_zero] at hval
    have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hcopP : IsCoprime P₁ P₁.reverse := by
    rcases hcop12 with ⟨a, b, hab⟩
    rw [hP₂_eq] at hab
    exact ⟨a, b * Polynomial.C ε, by linear_combination hab⟩
  exact ⟨D, P₁, ε, hε_sq, hP₁0, hDne, hcopP, hF₁_eq, by rw [hF₂_eq, hP₂_eq]⟩


end Units0.Proved
