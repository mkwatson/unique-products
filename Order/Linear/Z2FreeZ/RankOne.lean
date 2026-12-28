/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Statement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pigeonhole discreteness barrier, `GL₂(ℤ)` rank-one barrier (Theorem 2), and `SL₃` cubic helpers

Proves:
* `Z2Z.RankOne.not_finite_preimage_unit_ball`: no additive homomorphism `f : ℤ × ℤ →+ ℝ` can have
  finite preimage `{p | |f p| ≤ 1}` (universal Dirichlet-pigeonhole barrier reused in Theorems 2,
  3, and 9).
* `Z2Z.RankOne.no_z2_in_gl2_int`: **Theorem 2**, `GL₂(ℤ)` contains no `ℤ²` subgroup.
* Explicit cubic characteristic polynomial and discriminant identities for `SL₃(ℤ)`.
-/

@[expose] public section

namespace Z2Z.RankOne

open Matrix Finset Polynomial

/-! ### Universal Dirichlet-pigeonhole barrier for `ℤ² →+ ℝ` -/

/-- No additive homomorphism `f : ℤ × ℤ →+ ℝ` has finite preimage `{p | |f p| ≤ 1}`. -/
theorem not_finite_preimage_unit_ball (f : ℤ × ℤ →+ ℝ)
    (hfin : Set.Finite {p : ℤ × ℤ | |f p| ≤ 1}) : False := by
  classical
  set T : Finset (ℤ × ℤ) := hfin.toFinset
  set M : ℕ := T.card
  set B : ℕ := Nat.ceil (|f (1, 0)| + |f (0, 1)|) + 1
  have hB_pos : 1 ≤ B := by omega
  have hB_ge : |f (1, 0)| + |f (0, 1)| ≤ (B : ℝ) := by
    have h1 : |f (1, 0)| + |f (0, 1)| ≤ (Nat.ceil (|f (1, 0)| + |f (0, 1)|) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (|f (1, 0)| + |f (0, 1)|) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (|f (1, 0)| + |f (0, 1)|) ≤ B)
    linarith
  set N : ℕ := (M + 1) * (2 * B + 1)
  have hN_pos : 1 ≤ N := by change 1 ≤ (M + 1) * (2 * B + 1); nlinarith
  let Q : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let I : Finset ℤ := Finset.Icc (-((N * B : ℕ) : ℤ) - 1) ((N * B : ℕ) : ℤ)
  let g : ℕ × ℕ → ℤ := fun p => Int.floor (f ((p.1 : ℤ), (p.2 : ℤ)))
  have hmaps : ∀ p ∈ Q, g p ∈ I := by
    intro p hp
    simp only [Q, mem_product, mem_range] at hp
    have h1 : (p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : p.1 ≤ N)
    have h2 : (p.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : p.2 ≤ N)
    have hf_eq : f ((p.1 : ℤ), (p.2 : ℤ)) = (p.1 : ℝ) * f (1, 0) + (p.2 : ℝ) * f (0, 1) := by
      have hdecomp : ((p.1 : ℤ), (p.2 : ℤ)) = (p.1 : ℤ) • (1, 0) + (p.2 : ℤ) • (0, 1) := by
        ext <;> simp
      rw [hdecomp, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast; rfl
    have habs : |f ((p.1 : ℤ), (p.2 : ℤ))| ≤ ((N * B : ℕ) : ℝ) := by
      rw [hf_eq]
      calc |(p.1 : ℝ) * f (1, 0) + (p.2 : ℝ) * f (0, 1)|
          ≤ |(p.1 : ℝ) * f (1, 0)| + |(p.2 : ℝ) * f (0, 1)| := abs_add_le _ _
        _ = (p.1 : ℝ) * |f (1, 0)| + (p.2 : ℝ) * |f (0, 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        _ ≤ (N : ℝ) * |f (1, 0)| + (N : ℝ) * |f (0, 1)| := by
            gcongr
        _ = (N : ℝ) * (|f (1, 0)| + |f (0, 1)|) := by ring
        _ ≤ (N : ℝ) * (B : ℝ) := by gcongr
        _ = ((N * B : ℕ) : ℝ) := by push_cast; rfl
    have hlow : -((N * B : ℕ) : ℝ) ≤ f ((p.1 : ℤ), (p.2 : ℤ)) := neg_le_of_abs_le habs
    have hhi : f ((p.1 : ℤ), (p.2 : ℤ)) ≤ ((N * B : ℕ) : ℝ) := le_of_abs_le habs
    rw [mem_Icc]
    constructor
    · have hfl : f ((p.1 : ℤ), (p.2 : ℤ)) - 1 < ((g p : ℤ) : ℝ) := Int.sub_one_lt_floor _
      have hcast : (((-((N * B : ℕ) : ℤ) - 1 : ℤ) : ℝ)) < (g p : ℝ) := by
        push_cast at hlow ⊢; linarith
      have : (-((N * B : ℕ) : ℤ) - 1) < g p := by exact_mod_cast hcast
      omega
    · exact Int.floor_le_iff.mpr (by
        have : ((((N * B : ℕ) : ℤ) : ℝ)) = ((N * B : ℕ) : ℝ) := by push_cast; rfl
        linarith)
  have hcard_I : I.card = 2 * (N * B) + 2 := by
    simp only [I, Int.card_Icc]
    omega
  have hcard_Q : Q.card = (N + 1) * (N + 1) := by
    simp [Q, card_product, card_range]
  have hlt : I.card * M < Q.card := by
    rw [hcard_I, hcard_Q]
    have h1 : (2 * (N * B) + 2) * M < (2 * (N * B) + 2) * (M + 1) := by nlinarith
    have h2 : (2 * (N * B) + 2) * (M + 1) ≤ (N + 1) * (N + 1) := by
      have : (2 * (N * B) + 2) * (M + 1) = 2 * B * (M + 1) * N + 2 * (M + 1) := by ring
      have hN_def : N = (M + 1) * (2 * B + 1) := rfl
      nlinarith
    omega
  obtain ⟨k, _, hk_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  set F := Q.filter (fun p => g p = k)
  have hF_ne : F.Nonempty := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le M) hk_card)
  obtain ⟨p₀, hp₀F⟩ := hF_ne
  let shift : ℕ × ℕ → ℤ × ℤ := fun p => ((p.1 : ℤ) - (p₀.1 : ℤ), (p.2 : ℤ) - (p₀.2 : ℤ))
  have hshift_inj : Set.InjOn shift F := by
    intro p _ q _ hpq
    simp only [shift, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)
  have hsub : F.image shift ⊆ T := by
    intro d hd
    obtain ⟨p, hpF, rfl⟩ := mem_image.mp hd
    have hgp : g p = k := (mem_filter.mp hpF).2
    have hgp₀ : g p₀ = k := (mem_filter.mp hp₀F).2
    rw [Set.Finite.mem_toFinset]
    change |f ((p.1 : ℤ) - (p₀.1 : ℤ), (p.2 : ℤ) - (p₀.2 : ℤ))| ≤ 1
    have hdiff : ((p.1 : ℤ) - (p₀.1 : ℤ), (p.2 : ℤ) - (p₀.2 : ℤ)) =
        ((p.1 : ℤ), (p.2 : ℤ)) - ((p₀.1 : ℤ), (p₀.2 : ℤ)) := by ext <;> simp
    rw [hdiff, map_sub]
    have hp1 : (k : ℝ) ≤ f ((p.1 : ℤ), (p.2 : ℤ)) := by
      rw [← hgp]; exact Int.floor_le _
    have hp2 : f ((p.1 : ℤ), (p.2 : ℤ)) < (k : ℝ) + 1 := by
      rw [← hgp]; exact Int.lt_floor_add_one _
    have hp₀1 : (k : ℝ) ≤ f ((p₀.1 : ℤ), (p₀.2 : ℤ)) := by
      rw [← hgp₀]; exact Int.floor_le _
    have hp₀2 : f ((p₀.1 : ℤ), (p₀.2 : ℤ)) < (k : ℝ) + 1 := by
      rw [← hgp₀]; exact Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have hle_card : F.card ≤ T.card := by
    rw [← card_image_of_injOn hshift_inj]
    exact card_le_card hsub
  omega

/-- No additive homomorphism `f : ℤ × ℤ →+ ℤ` is injective. -/
theorem not_injective_int_prod_int_to_int (f : ℤ × ℤ →+ ℤ) : ¬ Function.Injective f := by
  intro hinj
  set a := f (1, 0)
  set b := f (0, 1)
  have h0 : f (b, -a) = f 0 := by
    have hdecomp : (b, -a) = b • (1, 0) + (-a) • (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, map_zsmul, map_zsmul, map_zero, zsmul_eq_mul, zsmul_eq_mul]
    simp only [Int.cast_id]
    dsimp only [a, b]
    ring
  have hpair := hinj h0
  have hb0 : b = 0 := congrArg Prod.fst hpair
  have h1 : f (0, 1) = f 0 := by rw [map_zero]; exact hb0
  exact (by decide : ((0 : ℤ), (1 : ℤ)) ≠ 0) (hinj h1)

/-! ### Theorem 2: Rank-one abelian barrier in `GL₂(ℤ)` -/

/-- Cayley–Hamilton identity for `M ∈ SL₂(ℤ)`: `M² - tr(M) • M + 1 = 0`. -/
private lemma sl2_cayley_hamilton (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (M : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 -
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace • (M : Matrix (Fin 2) (Fin 2) ℤ) + 1 = 0 := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, sq, Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> nlinarith

/-- Any `M ∈ SL₂(ℤ)` with `|tr(M)| ≤ 1` has finite order dividing `12`. -/
private lemma sl2_pow_twelve_of_abs_trace_le_one (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (ht : |(M : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 1) : M ^ 12 = 1 := by
  set A : Matrix (Fin 2) (Fin 2) ℤ := M.1
  have hch := sl2_cayley_hamilton M
  have htr_cases : A.trace = 0 ∨ A.trace = 1 ∨ A.trace = -1 := by
    have h1 := abs_le.mp ht
    omega
  apply Subtype.ext
  change A ^ 12 = 1
  rcases htr_cases with h0 | h1 | hm1
  · have hA2 : A ^ 2 = -1 := by
      rw [h0, zero_smul, sub_zero] at hch
      exact eq_neg_of_add_eq_zero_left hch
    calc A ^ 12 = (A ^ 2) ^ 6 := by rw [← pow_mul]
      _ = (-1) ^ 6 := by rw [hA2]
      _ = 1 := by norm_num
  · have hA2 : A ^ 2 = A - 1 := by
      rw [h1, one_smul] at hch
      have : A ^ 2 - A + 1 = 0 := hch
      calc A ^ 2 = (A ^ 2 - A + 1) + (A - 1) := by abel
        _ = A - 1 := by rw [this, zero_add]
    have hA3 : A ^ 3 = -1 := by
      calc A ^ 3 = A * A ^ 2 := by rw [pow_succ']
        _ = A * (A - 1) := by rw [hA2]
        _ = A ^ 2 - A := by rw [mul_sub, mul_one, ← sq]
        _ = (A - 1) - A := by rw [hA2]
        _ = -1 := by abel
    calc A ^ 12 = (A ^ 3) ^ 4 := by rw [← pow_mul]
      _ = (-1) ^ 4 := by rw [hA3]
      _ = 1 := by norm_num
  · have hA2 : A ^ 2 = -A - 1 := by
      rw [hm1, neg_one_smul, sub_neg_eq_add] at hch
      have : A ^ 2 + A + 1 = 0 := hch
      calc A ^ 2 = (A ^ 2 + A + 1) + (-A - 1) := by abel
        _ = -A - 1 := by rw [this, zero_add]
    have hA3 : A ^ 3 = 1 := by
      calc A ^ 3 = A * A ^ 2 := by rw [pow_succ']
        _ = A * (-A - 1) := by rw [hA2]
        _ = -A ^ 2 - A := by rw [mul_sub, mul_neg, mul_one, ← sq]
        _ = -(-A - 1) - A := by rw [hA2]
        _ = 1 := by abel
    calc A ^ 12 = (A ^ 3) ^ 4 := by rw [← pow_mul]
      _ = 1 ^ 4 := by rw [hA3]
      _ = 1 := one_pow 4

private lemma int_box_bounds {a b c d p q r s : ℤ}
    (htr : |p + s| ≤ 6) (hdiff : |p - s| ≤ 3 * (|a| + |d|))
    (hq : |q| ≤ 3 * |b|) (hr : |r| ≤ 3 * |c|) :
    let K := 10 * (|b| + |a| + |c| + |d| + 1)
    (-K ≤ p ∧ p ≤ K) ∧ (-K ≤ q ∧ q ≤ K) ∧ (-K ≤ r ∧ r ≤ K) ∧ (-K ≤ s ∧ s ≤ K) := by
  intro K
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have h1 := abs_le.mp htr
  have h2 := abs_le.mp hdiff
  have h3 := abs_le.mp hq
  have h4 := abs_le.mp hr
  have hK : K = 10 * (|b| + |a| + |c| + |d| + 1) := rfl
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma no_z2_sl2_trace_two
    (ρ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hρ_inj : Function.Injective ρ)
    (hρ_tr : ∀ u, u ≠ 1 → 2 ≤ (ρ u : Matrix (Fin 2) (Fin 2) ℤ).trace)
    (hb0 : (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≠ 0)
    (htr2 : (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 2) : False := by
  set A : Matrix (Fin 2) (Fin 2) ℤ := (ρ (Multiplicative.ofAdd (1, 0))).1
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdetA : a * d - b * c = 1 := by
    have h := (ρ (Multiplicative.ofAdd (1, 0))).2
    rw [Matrix.det_fin_two] at h
    exact h
  have hcomm : ∀ u : Multiplicative (ℤ × ℤ),
      (ρ u : Matrix (Fin 2) (Fin 2) ℤ) * A = A * (ρ u : Matrix (Fin 2) (Fin 2) ℤ) := by
    intro u
    have h1 : ρ u * ρ (Multiplicative.ofAdd (1, 0)) =
        ρ (Multiplicative.ofAdd (1, 0)) * ρ u := by
      rw [← map_mul, ← map_mul, mul_comm]
    exact congrArg Subtype.val h1
  have hM_lin : ∀ u : Multiplicative (ℤ × ℤ),
      let M : Matrix (Fin 2) (Fin 2) ℤ := ρ u
      b * (M 0 0 - 1) = M 0 1 * (a - 1) ∧
      b * M 1 0 = M 0 1 * c ∧
      b * (M 1 1 - 1) = M 0 1 * (d - 1) := by
    intro u
    set M : Matrix (Fin 2) (Fin 2) ℤ := (ρ u).1
    have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := (ρ u).2
      rw [Matrix.det_fin_two] at h
      exact h
    have hc00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) (hcomm u)
    have hc01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) (hcomm u)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc00 hc01
    have hbr : b * M 1 0 = M 0 1 * c := by linarith
    have hbps : b * (M 0 0 - M 1 1) = (a - d) * M 0 1 := by linarith
    have hbc : b * c = -(a - 1) ^ 2 := by
      have hd_eq : d = 2 - a := by omega
      rw [hd_eq] at hdetA
      linarith
    have htrM_sq : (M 0 0 + M 1 1) ^ 2 = 4 := by
      have h1 : 4 * b ^ 2 * (M 0 0 * M 1 1) + b ^ 2 * (M 0 0 - M 1 1) ^ 2 = 4 * b ^ 2 := by
        have h2 : b ^ 2 * (M 0 0 * M 1 1) - (b * M 0 1) * (b * M 1 0) = b ^ 2 := by nlinarith
        have h3 : (b * M 0 1) * (b * M 1 0) = (b * c) * M 0 1 ^ 2 := by
          calc (b * M 0 1) * (b * M 1 0) = (b * M 0 1) * (M 0 1 * c) := by rw [hbr]
            _ = (b * c) * M 0 1 ^ 2 := by ring
        have h4 : b ^ 2 * (M 0 0 - M 1 1) ^ 2 = 4 * (a - 1) ^ 2 * M 0 1 ^ 2 := by
          have : a - d = 2 * (a - 1) := by omega
          have hsq : (b * (M 0 0 - M 1 1)) ^ 2 = ((a - d) * M 0 1) ^ 2 :=
            congrArg (fun x => x ^ 2) hbps
          rw [this] at hsq
          nlinarith
        nlinarith
      have hfac : b ^ 2 * ((M 0 0 + M 1 1) ^ 2 - 4) = 0 := by linarith
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      have := (mul_eq_zero.mp hfac).resolve_left hb2
      linarith
    have htrM_ge : 2 ≤ M 0 0 + M 1 1 := by
      by_cases hu1 : u = 1
      · subst hu1; simp [M]
      · have := hρ_tr u hu1
        simpa [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
    have htrM2 : M 0 0 + M 1 1 = 2 := by nlinarith
    refine ⟨?_, hbr, ?_⟩
    · have h1 : M 0 0 - M 1 1 = 2 * (M 0 0 - 1) := by omega
      have h2 : a - d = 2 * (a - 1) := by omega
      rw [h1, h2] at hbps
      linarith
    · have h1 : M 0 0 - M 1 1 = -2 * (M 1 1 - 1) := by omega
      have h2 : a - d = -2 * (d - 1) := by omega
      rw [h1, h2] at hbps
      linarith
  let f : ℤ × ℤ →+ ℤ :=
    { toFun := fun p => (ρ (Multiplicative.ofAdd p) : Matrix (Fin 2) (Fin 2) ℤ) 0 1
      map_zero' := by simp
      map_add' := fun p q => by
        set M₁ : Matrix (Fin 2) (Fin 2) ℤ := (ρ (Multiplicative.ofAdd p)).1
        set M₂ : Matrix (Fin 2) (Fin 2) ℤ := (ρ (Multiplicative.ofAdd q)).1
        have h1 := hM_lin (Multiplicative.ofAdd p)
        have h2 := hM_lin (Multiplicative.ofAdd q)
        have hmul_eq : (ρ (Multiplicative.ofAdd (p + q)) : Matrix (Fin 2) (Fin 2) ℤ) =
            M₁ * M₂ := by
          rw [ofAdd_add, map_mul]; rfl
        rw [hmul_eq]
        have hmul : (M₁ * M₂) 0 1 = M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hmul]
        have hscale : b * (M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1) = b * (M₁ 0 1 + M₂ 0 1) := by
          have ha1 : (a - 1) + (d - 1) = 0 := by omega
          calc b * (M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1)
              = (b * (M₁ 0 0 - 1)) * M₂ 0 1 + M₁ 0 1 * (b * (M₂ 1 1 - 1)) +
                b * (M₁ 0 1 + M₂ 0 1) := by ring
            _ = (M₁ 0 1 * (a - 1)) * M₂ 0 1 + M₁ 0 1 * (M₂ 0 1 * (d - 1)) +
                b * (M₁ 0 1 + M₂ 0 1) := by rw [h1.1, h2.2.2]
            _ = M₁ 0 1 * M₂ 0 1 * ((a - 1) + (d - 1)) + b * (M₁ 0 1 + M₂ 0 1) := by ring
            _ = b * (M₁ 0 1 + M₂ 0 1) := by rw [ha1]; ring
        exact mul_left_cancel₀ hb0 hscale }
  apply not_injective_int_prod_int_to_int f
  intro p q hpq
  have hsub : f (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  set u := Multiplicative.ofAdd (p - q)
  have h01 : (ρ u : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := hsub
  have hlin := hM_lin u
  have h00 : (ρ u : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    have : b * ((ρ u : Matrix (Fin 2) (Fin 2) ℤ) 0 0 - 1) = 0 := by
      rw [hlin.1, h01, zero_mul]
    have := (mul_eq_zero.mp this).resolve_left hb0
    omega
  have h10 : (ρ u : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    have : b * (ρ u : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [hlin.2.1, h01, zero_mul]
    exact (mul_eq_zero.mp this).resolve_left hb0
  have h11 : (ρ u : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    have : b * ((ρ u : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - 1) = 0 := by
      rw [hlin.2.2, h01, zero_mul]
    have := (mul_eq_zero.mp this).resolve_left hb0
    omega
  have hρ1 : ρ u = 1 := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hu1 : u = 1 := hρ_inj (by rw [hρ1, map_one])
  have hpq0 : p - q = 0 := congrArg Multiplicative.toAdd hu1
  exact sub_eq_zero.mp hpq0

private lemma no_z2_sl2_trace_ge_three
    (ρ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hρ_inj : Function.Injective ρ)
    (hb0 : (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≠ 0)
    (htr3 : 3 ≤ (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1) : False := by
  set A : Matrix (Fin 2) (Fin 2) ℤ := (ρ (Multiplicative.ofAdd (1, 0))).1
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdetA : a * d - b * c = 1 := by
    have h := (ρ (Multiplicative.ofAdd (1, 0))).2
    rw [Matrix.det_fin_two] at h
    exact h
  have hcomm : ∀ u : Multiplicative (ℤ × ℤ),
      (ρ u : Matrix (Fin 2) (Fin 2) ℤ) * A = A * (ρ u : Matrix (Fin 2) (Fin 2) ℤ) := by
    intro u
    have h1 : ρ u * ρ (Multiplicative.ofAdd (1, 0)) =
        ρ (Multiplicative.ofAdd (1, 0)) * ρ u := by
      rw [← map_mul, ← map_mul, mul_comm]
    exact congrArg Subtype.val h1
  set tR : ℝ := (a : ℝ) + (d : ℝ)
  have htR : (3 : ℝ) ≤ tR := by
    have : ((3 : ℤ) : ℝ) ≤ ((a + d : ℤ) : ℝ) := by exact_mod_cast htr3
    simpa [tR] using this
  have hdisc_pos : 5 ≤ tR ^ 2 - 4 := by nlinarith
  set sR : ℝ := Real.sqrt (tR ^ 2 - 4)
  have hsR_sq : sR ^ 2 = tR ^ 2 - 4 := Real.sq_sqrt (by linarith)
  have hsR_pos : 2 ≤ sR := by
    have h4 : (2 : ℝ) ^ 2 ≤ tR ^ 2 - 4 := by linarith
    have := Real.sqrt_le_sqrt h4
    simpa [sR, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
  set lam : ℝ := (tR + sR) / 2
  set lam' : ℝ := (tR - sR) / 2
  have hlam_sq : lam ^ 2 = tR * lam - 1 := by
    have : (tR + sR) ^ 2 = 4 * (tR * ((tR + sR) / 2) - 1) := by nlinarith
    dsimp [lam]; linarith
  have hlam_mul : lam * lam' = 1 := by
    dsimp [lam, lam']; nlinarith
  have hlam_sub : lam - lam' = sR := by
    dsimp [lam, lam']; ring
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  let mu (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
    ((M 0 1 : ℝ) * lam + (b : ℝ) * (M 0 0 : ℝ) - (M 0 1 : ℝ) * (a : ℝ)) / (b : ℝ)
  let mu' (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
    ((M 0 1 : ℝ) * lam' + (b : ℝ) * (M 0 0 : ℝ) - (M 0 1 : ℝ) * (a : ℝ)) / (b : ℝ)
  have hcomm_eqs : ∀ u : Multiplicative (ℤ × ℤ),
      let M : Matrix (Fin 2) (Fin 2) ℤ := ρ u
      b * M 1 0 = M 0 1 * c ∧ b * (M 0 0 - M 1 1) = (a - d) * M 0 1 := by
    intro u
    have hc00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) (hcomm u)
    have hc01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) (hcomm u)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc00 hc01
    exact ⟨by linarith, by linarith⟩
  have hmu_mul : ∀ u v : Multiplicative (ℤ × ℤ),
      mu (ρ (u * v) : Matrix (Fin 2) (Fin 2) ℤ) =
        mu (ρ u : Matrix (Fin 2) (Fin 2) ℤ) * mu (ρ v : Matrix (Fin 2) (Fin 2) ℤ) := by
    intro u v
    set M₁ : Matrix (Fin 2) (Fin 2) ℤ := (ρ u).1
    set M₂ : Matrix (Fin 2) (Fin 2) ℤ := (ρ v).1
    have h2 := hcomm_eqs v
    have h20 : (b : ℝ) * (M₂ 1 0 : ℝ) = (M₂ 0 1 : ℝ) * (c : ℝ) := by exact_mod_cast h2.1
    have h2d : (b : ℝ) * ((M₂ 0 0 : ℝ) - (M₂ 1 1 : ℝ)) =
        ((a : ℝ) - (d : ℝ)) * (M₂ 0 1 : ℝ) := by exact_mod_cast h2.2
    have hdetAR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdetA
    have hM_mul : (ρ (u * v) : Matrix (Fin 2) (Fin 2) ℤ) = M₁ * M₂ := by
      rw [map_mul]; rfl
    rw [hM_mul]
    have h00 : ((M₁ * M₂) 0 0 : ℝ) =
        (M₁ 0 0 : ℝ) * (M₂ 0 0 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 0 : ℝ) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : ((M₁ * M₂) 0 1 : ℝ) =
        (M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [mu]
    rw [h00, h01]
    have hnum : (b : ℝ) * (((M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ)) * lam +
        (b : ℝ) * ((M₁ 0 0 : ℝ) * (M₂ 0 0 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 0 : ℝ)) -
        ((M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ)) * (a : ℝ)) =
        ((M₁ 0 1 : ℝ) * lam + (b : ℝ) * (M₁ 0 0 : ℝ) - (M₁ 0 1 : ℝ) * (a : ℝ)) *
        ((M₂ 0 1 : ℝ) * lam + (b : ℝ) * (M₂ 0 0 : ℝ) - (M₂ 0 1 : ℝ) * (a : ℝ)) := by
      have hbcR : (b : ℝ) * (c : ℝ) = (a : ℝ) * (d : ℝ) - 1 := by linarith
      have hM211 : (b : ℝ) * (M₂ 1 1 : ℝ) =
          (b : ℝ) * (M₂ 0 0 : ℝ) - ((a : ℝ) - (d : ℝ)) * (M₂ 0 1 : ℝ) := by linarith
      calc (b : ℝ) * (((M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ)) * lam +
            (b : ℝ) * ((M₁ 0 0 : ℝ) * (M₂ 0 0 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 0 : ℝ)) -
            ((M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ)) * (a : ℝ))
          = (b : ℝ) * (M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) * (lam - (a : ℝ)) +
            (M₁ 0 1 : ℝ) * ((b : ℝ) * (M₂ 1 1 : ℝ)) * (lam - (a : ℝ)) +
            (b : ℝ) ^ 2 * (M₁ 0 0 : ℝ) * (M₂ 0 0 : ℝ) +
            (b : ℝ) * (M₁ 0 1 : ℝ) * ((b : ℝ) * (M₂ 1 0 : ℝ)) := by ring
        _ = (b : ℝ) * (M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) * (lam - (a : ℝ)) +
            (M₁ 0 1 : ℝ) * ((b : ℝ) * (M₂ 0 0 : ℝ) - ((a : ℝ) - (d : ℝ)) * (M₂ 0 1 : ℝ)) *
              (lam - (a : ℝ)) +
            (b : ℝ) ^ 2 * (M₁ 0 0 : ℝ) * (M₂ 0 0 : ℝ) +
            (M₁ 0 1 : ℝ) * (M₂ 0 1 : ℝ) * ((b : ℝ) * (c : ℝ)) := by rw [hM211, h20]; ring
        _ = ((M₁ 0 1 : ℝ) * lam + (b : ℝ) * (M₁ 0 0 : ℝ) - (M₁ 0 1 : ℝ) * (a : ℝ)) *
            ((M₂ 0 1 : ℝ) * lam + (b : ℝ) * (M₂ 0 0 : ℝ) - (M₂ 0 1 : ℝ) * (a : ℝ)) := by
            rw [hbcR]
            have hlam_eq : lam ^ 2 = ((a : ℝ) + (d : ℝ)) * lam - 1 := hlam_sq
            linear_combination -(M₁ 0 1 : ℝ) * (M₂ 0 1 : ℝ) * hlam_eq
    have hdiv : ((b : ℝ) * (((M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ)) * lam +
        (b : ℝ) * ((M₁ 0 0 : ℝ) * (M₂ 0 0 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 0 : ℝ)) -
        ((M₁ 0 0 : ℝ) * (M₂ 0 1 : ℝ) + (M₁ 0 1 : ℝ) * (M₂ 1 1 : ℝ)) * (a : ℝ))) /
        ((b : ℝ) * (b : ℝ)) =
        (((M₁ 0 1 : ℝ) * lam + (b : ℝ) * (M₁ 0 0 : ℝ) - (M₁ 0 1 : ℝ) * (a : ℝ)) / (b : ℝ)) *
        (((M₂ 0 1 : ℝ) * lam + (b : ℝ) * (M₂ 0 0 : ℝ) - (M₂ 0 1 : ℝ) * (a : ℝ)) / (b : ℝ)) := by
      rw [hnum, div_mul_div_comm]
    rw [← hdiv, mul_div_mul_left _ _ hbR]
  have hmu_one : mu (ρ 1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    simp [mu, hbR]
  have hmu_ne : ∀ u : Multiplicative (ℤ × ℤ), mu (ρ u : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
    intro u h0
    have h1 := hmu_mul u u⁻¹
    rw [mul_inv_cancel, hmu_one, h0, zero_mul] at h1
    norm_num at h1
  have hmu_prod_sum : ∀ u : Multiplicative (ℤ × ℤ),
      let M : Matrix (Fin 2) (Fin 2) ℤ := ρ u
      mu M * mu' M = 1 ∧ mu M + mu' M = (M 0 0 : ℝ) + (M 1 1 : ℝ) := by
    intro u
    set M : Matrix (Fin 2) (Fin 2) ℤ := (ρ u).1
    have h1 := hcomm_eqs u
    have h10 : (b : ℝ) * (M 1 0 : ℝ) = (M 0 1 : ℝ) * (c : ℝ) := by exact_mod_cast h1.1
    have h1d : (b : ℝ) * ((M 0 0 : ℝ) - (M 1 1 : ℝ)) =
        ((a : ℝ) - (d : ℝ)) * (M 0 1 : ℝ) := by exact_mod_cast h1.2
    have hdetMR : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = 1 := by
      have h := (ρ u).2
      rw [Matrix.det_fin_two] at h
      exact_mod_cast h
    have hdetAR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdetA
    have hsum_lam : lam + lam' = (a : ℝ) + (d : ℝ) := by
      dsimp [lam, lam', tR]; ring
    constructor
    · dsimp only [mu, mu']
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hbR hbR)]
      have hM11 : (b : ℝ) * (M 1 1 : ℝ) =
          (b : ℝ) * (M 0 0 : ℝ) - ((a : ℝ) - (d : ℝ)) * (M 0 1 : ℝ) := by linarith
      have hbc : (b : ℝ) * (c : ℝ) = (a : ℝ) * (d : ℝ) - 1 := by linarith
      have hdet_scaled : (b : ℝ) ^ 2 * (M 0 0 : ℝ) ^ 2 -
          (b : ℝ) * (M 0 0 : ℝ) * ((a : ℝ) - (d : ℝ)) * (M 0 1 : ℝ) -
          ((a : ℝ) * (d : ℝ) - 1) * (M 0 1 : ℝ) ^ 2 = (b : ℝ) ^ 2 := by
        linear_combination (b : ℝ) ^ 2 * hdetMR - (b : ℝ) * (M 0 0 : ℝ) * hM11 +
          (b : ℝ) * (M 0 1 : ℝ) * h10 + (M 0 1 : ℝ) ^ 2 * hbc
      linear_combination hdet_scaled + (M 0 1 : ℝ) ^ 2 * hlam_mul +
        ((b : ℝ) * (M 0 0 : ℝ) - (M 0 1 : ℝ) * (a : ℝ)) * (M 0 1 : ℝ) * hsum_lam
    · dsimp only [mu, mu']
      rw [← add_div, div_eq_iff hbR]
      linear_combination (M 0 1 : ℝ) * hsum_lam + h1d
  let f : ℤ × ℤ →+ ℝ :=
    { toFun := fun p => Real.log |mu (ρ (Multiplicative.ofAdd p) : Matrix (Fin 2) (Fin 2) ℤ)|
      map_zero' := by
        change Real.log |mu (ρ 1 : Matrix (Fin 2) (Fin 2) ℤ)| = 0
        rw [hmu_one]; simp
      map_add' := fun p q => by
        have h1 := hmu_mul (Multiplicative.ofAdd p) (Multiplicative.ofAdd q)
        change Real.log |mu (ρ (Multiplicative.ofAdd p * Multiplicative.ofAdd q) :
            Matrix (Fin 2) (Fin 2) ℤ)| = _
        rw [h1, abs_mul, Real.log_mul (abs_ne_zero.mpr (hmu_ne _)) (abs_ne_zero.mpr (hmu_ne _))] }
  apply not_finite_preimage_unit_ball f
  set K : ℤ := 10 * (|b| + |a| + |c| + |d| + 1)
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  let enc : ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p =>
    let M : Matrix (Fin 2) (Fin 2) ℤ := ρ (Multiplicative.ofAdd p)
    (M 0 0, M 0 1, M 1 0, M 1 1)
  have henc_inj : Function.Injective enc := by
    intro p q hpq
    simp only [enc, Prod.mk.injEq] at hpq
    have hM : ρ (Multiplicative.ofAdd p) = ρ (Multiplicative.ofAdd q) := by
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [hpq]
    exact Multiplicative.ofAdd.injective (hρ_inj hM)
  refine Set.Finite.of_finite_image ?_ henc_inj.injOn
  refine (box.finite_toSet).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  have hfp : |Real.log (|mu (ρ (Multiplicative.ofAdd p) : Matrix (Fin 2) (Fin 2) ℤ)|)| ≤ 1 := hp
  set M : Matrix (Fin 2) (Fin 2) ℤ := (ρ (Multiplicative.ofAdd p)).1
  have hps := hmu_prod_sum (Multiplicative.ofAdd p)
  have hmu_pos : 0 < |mu M| := abs_pos.mpr (hmu_ne _)
  have hmu_le : |mu M| ≤ Real.exp 1 := by
    have h1 : Real.log |mu M| ≤ 1 := (abs_le.mp hfp).2
    rw [← Real.exp_log hmu_pos]
    exact Real.exp_le_exp.mpr h1
  have hmu_ge : Real.exp (-1) ≤ |mu M| := by
    have h1 : -1 ≤ Real.log |mu M| := (abs_le.mp hfp).1
    rw [← Real.exp_log hmu_pos]
    exact Real.exp_le_exp.mpr h1
  have hmu'_le : |mu' M| ≤ Real.exp 1 := by
    have hprod : |mu M| * |mu' M| = 1 := by
      rw [← abs_mul, hps.1, abs_one]
    have h1 : |mu' M| = |mu M|⁻¹ := eq_inv_of_mul_eq_one_right hprod
    rw [h1]
    have hexp_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
    rw [← hexp_inv]
    exact inv_anti₀ (Real.exp_pos (-1)) hmu_ge
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have htr_bound : |(M 0 0 : ℝ) + (M 1 1 : ℝ)| ≤ 6 := by
    rw [← hps.2]
    calc |mu M + mu' M| ≤ |mu M| + |mu' M| := abs_add_le _ _
      _ ≤ Real.exp 1 + Real.exp 1 := add_le_add hmu_le hmu'_le
      _ ≤ 6 := by linarith
  have hdiff_mu : mu M - mu' M = ((M 0 1 : ℝ) / (b : ℝ)) * sR := by
    dsimp only [mu, mu']
    rw [← sub_div]
    have : ((M 0 1 : ℝ) * lam + (b : ℝ) * (M 0 0 : ℝ) - (M 0 1 : ℝ) * (a : ℝ)) -
        ((M 0 1 : ℝ) * lam' + (b : ℝ) * (M 0 0 : ℝ) - (M 0 1 : ℝ) * (a : ℝ)) =
        (M 0 1 : ℝ) * (lam - lam') := by ring
    rw [this, hlam_sub, mul_div_right_comm]
  have hq_bound_R : |(M 0 1 : ℝ)| ≤ 3 * |(b : ℝ)| := by
    have h1 : |((M 0 1 : ℝ) / (b : ℝ)) * sR| ≤ 6 := by
      rw [← hdiff_mu]
      calc |mu M - mu' M| ≤ |mu M| + |mu' M| := abs_sub _ _
        _ ≤ Real.exp 1 + Real.exp 1 := add_le_add hmu_le hmu'_le
        _ ≤ 6 := by linarith
    rw [abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ sR)] at h1
    have h2 : |(M 0 1 : ℝ)| / |(b : ℝ)| * 2 ≤ 6 := by
      have : 0 ≤ |(M 0 1 : ℝ)| / |(b : ℝ)| := div_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith
    have hbpos : 0 < |(b : ℝ)| := abs_pos.mpr hbR
    have h3 : |(M 0 1 : ℝ)| / |(b : ℝ)| ≤ 3 := by linarith
    exact (div_le_iff₀ hbpos).mp h3
  have hq_bound : |M 0 1| ≤ 3 * |b| := by exact_mod_cast hq_bound_R
  have htr_int : |M 0 0 + M 1 1| ≤ 6 := by exact_mod_cast htr_bound
  have hc := hcomm_eqs (Multiplicative.ofAdd p)
  have hb_ge1 : 1 ≤ |b| := Int.one_le_abs hb0
  have hr_bound : |M 1 0| ≤ 3 * |c| := by
    have h1 : |b| * |M 1 0| = |M 0 1| * |c| := by
      rw [← abs_mul, hc.1, abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg (M 1 0)]
  have hdiff_ps : |M 0 0 - M 1 1| ≤ 3 * (|a| + |d|) := by
    have h1 : |b| * |M 0 0 - M 1 1| = |a - d| * |M 0 1| := by
      rw [← abs_mul, hc.2, abs_mul]
    have h2 : |a - d| ≤ |a| + |d| := abs_sub a d
    nlinarith [abs_nonneg (M 0 0 - M 1 1), abs_nonneg a, abs_nonneg d,
      abs_nonneg (M 0 1), abs_nonneg (a - d)]
  have hbox := int_box_bounds htr_int hdiff_ps hq_bound hr_bound
  simp only [box, enc, Finset.mem_coe, mem_product, mem_Icc]
  exact hbox

/-- Core barrier in `SL₂(ℤ)`: no injective homomorphism `Multiplicative (ℤ × ℤ) →* SL₂(ℤ)`. -/
theorem no_injective_z2_to_sl2_int (φ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hφ : Function.Injective φ) : False := by
  have htrace_ge_two : ∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 →
      2 ≤ |(φ u : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
    intro u hu
    by_contra hlt
    have hle : |(φ u : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 1 := by omega
    have h12 : φ (u ^ 12) = 1 := by
      rw [map_pow]; exact sl2_pow_twelve_of_abs_trace_le_one (φ u) hle
    have hu12 : u ^ 12 = 1 := hφ (by rw [h12, map_one])
    apply hu
    have hadd := congrArg Multiplicative.toAdd hu12
    have h12_eq : 12 • Multiplicative.toAdd u = (0, 0) := by
      have hpow : Multiplicative.toAdd (u ^ 12) = 12 • Multiplicative.toAdd u := toAdd_pow u 12
      rw [← hpow, hadd]; rfl
    have h0 : Multiplicative.toAdd u = (0, 0) := by
      ext
      · have := congrArg Prod.fst h12_eq; simp at this; omega
      · have := congrArg Prod.snd h12_eq; simp at this; omega
    exact Multiplicative.toAdd.injective h0
  let sqHom : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun u => u ^ 2
      map_one' := one_pow 2
      map_mul' := fun u v => mul_pow u v 2 }
  have hsq_inj : Function.Injective sqHom := by
    intro u v huv
    have hadd := congrArg Multiplicative.toAdd huv
    apply Multiplicative.toAdd.injective
    ext
    · have := congrArg Prod.fst hadd; simp [sqHom, two_smul] at this; omega
    · have := congrArg Prod.snd hadd; simp [sqHom, two_smul] at this; omega
  let ψ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ := φ.comp sqHom
  have hψ_inj : Function.Injective ψ := hφ.comp hsq_inj
  have hψ_tr_ge : ∀ u : Multiplicative (ℤ × ℤ), u ≠ 1 →
      2 ≤ (ψ u : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    intro u hu
    have htr_sq : (ψ u : Matrix (Fin 2) (Fin 2) ℤ).trace =
        ((φ u : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 - 2 := by
      set M := φ u
      have hch := sl2_cayley_hamilton M
      have hM2 : (M : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 =
          (M : Matrix (Fin 2) (Fin 2) ℤ).trace • (M : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
        have h1 : (M : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 -
            (M : Matrix (Fin 2) (Fin 2) ℤ).trace • (M : Matrix (Fin 2) (Fin 2) ℤ) + 1 = 0 := hch
        ext i j
        have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X i j) h1
        simp at hij ⊢
        linarith
      have hψM : (ψ u : Matrix (Fin 2) (Fin 2) ℤ) = (M : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 := by
        change ((φ (u ^ 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = _
        rw [map_pow]; rfl
      rw [hψM, hM2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [sq]
    have h2 := htrace_ge_two u hu
    have hsq4 : 4 ≤ ((φ u : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 := by
      rcases le_or_gt 0 (φ u : Matrix (Fin 2) (Fin 2) ℤ).trace with hnn | hneg
      · rw [abs_of_nonneg hnn] at h2; nlinarith
      · rw [abs_of_neg hneg] at h2; nlinarith
    omega
  have hmain_offdiag : ∀ (ρ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ),
      Function.Injective ρ →
      (∀ u, u ≠ 1 → 2 ≤ (ρ u : Matrix (Fin 2) (Fin 2) ℤ).trace) →
      (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≠ 0 → False := by
    intro ρ hρ_inj hρ_tr hb0
    have htrA : 2 ≤ (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      have := hρ_tr (Multiplicative.ofAdd (1, 0)) (by decide)
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
    by_cases htr2 : (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        (ρ (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 2
    · exact no_z2_sl2_trace_two ρ hρ_inj hρ_tr hb0 htr2
    · exact no_z2_sl2_trace_ge_three ρ hρ_inj hb0 (by omega)
  -- Check whether `(ψ (1, 0)) 0 1 ≠ 0` or `(ψ (1, 0)) 1 0 ≠ 0`.
  set A0 : Matrix (Fin 2) (Fin 2) ℤ := (ψ (Multiplicative.ofAdd (1, 0))).1
  by_cases hb : A0 0 1 ≠ 0
  · exact hmain_offdiag ψ hψ_inj hψ_tr_ge hb
  · push Not at hb
    by_cases hc : A0 1 0 ≠ 0
    · -- Transpose `ψ` via the contragredient automorphism `M ↦ (M⁻¹)ᵀ` (abelian group!).
      let contra : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
        { toFun := fun M => ⟨((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
            Matrix (Fin 2) (Fin 2) ℤ)ᵀ, by rw [Matrix.det_transpose]; exact M⁻¹.2⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun M N => by
            apply Subtype.ext
            change (((M * N)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
              Matrix (Fin 2) (Fin 2) ℤ)ᵀ =
              ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
              ((N⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ
            rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul] }
      have hcontra_inj : Function.Injective contra := by
        intro M N hMN
        have h1 : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀᵀ =
            ((N⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀᵀ :=
          congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
            (X : Matrix (Fin 2) (Fin 2) ℤ)ᵀ) hMN
        rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at h1
        exact inv_injective (Subtype.ext h1)
      let ψ' := contra.comp ψ
      have hψ'_inj : Function.Injective ψ' := hcontra_inj.comp hψ_inj
      have hψ'_tr : ∀ u, u ≠ 1 → 2 ≤ (ψ' u : Matrix (Fin 2) (Fin 2) ℤ).trace := by
        intro u hu
        have htr_inv : (ψ' u : Matrix (Fin 2) (Fin 2) ℤ).trace =
            (ψ u⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
          change (((ψ u)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
            Matrix (Fin 2) (Fin 2) ℤ)ᵀ.trace = _
          rw [Matrix.trace_transpose, map_inv]
        rw [htr_inv]
        exact hψ_tr_ge u⁻¹ (inv_ne_one.mpr hu)
      have hψ'_01 : (ψ' (Multiplicative.ofAdd (1, 0)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≠ 0 := by
        -- For `M ∈ SL₂(ℤ)`, `(M⁻¹)ᵀ 0 1 = M⁻¹ 1 0 = -M 1 0`!
        have hinv10 : (((ψ (Multiplicative.ofAdd (1, 0)))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
            Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -A0 1 0 := by
          change (A0.adjugate) 1 0 = -A0 1 0
          simp [Matrix.adjugate_fin_two]
        change (((ψ (Multiplicative.ofAdd (1, 0)))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0
        rw [hinv10]
        exact neg_ne_zero.mpr hc
      exact hmain_offdiag ψ' hψ'_inj hψ'_tr hψ'_01
    · -- Both `A0 0 1 = 0` and `A0 1 0 = 0`, so `A0` is diagonal in `SL₂(ℤ)` -> `A0 = ±1`!
      push Not at hc
      have hdet0 : A0 0 0 * A0 1 1 = 1 := by
        have h := (ψ (Multiplicative.ofAdd (1, 0))).2
        rw [Matrix.det_fin_two] at h
        change A0 0 0 * A0 1 1 - A0 0 1 * A0 1 0 = 1 at h
        rw [hb, zero_mul, sub_zero] at h
        exact h
      have htr0 : 2 ≤ A0 0 0 + A0 1 1 := by
        have := hψ_tr_ge (Multiplicative.ofAdd (1, 0)) (by decide)
        simpa [A0, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
      have hdiag : A0 0 0 = 1 ∧ A0 1 1 = 1 := by
        have h1 : A0 0 0 = 1 ∨ A0 0 0 = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet0 |>.imp
          (fun h => h.1) (fun h => h.1)
        rcases h1 with hpos | hneg
        · exact ⟨hpos, by nlinarith⟩
        · have : A0 1 1 = -1 := by nlinarith
          omega
      have hA0_one : ψ (Multiplicative.ofAdd (1, 0)) = 1 := by
        apply Subtype.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [A0, hdiag.1, hdiag.2, hb, hc]
      have h10 : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) = 1 :=
        hψ_inj (by rw [hA0_one, map_one])
      exact (by decide : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ≠ 1) h10

/-- **Theorem 2 (Rank-one abelian barrier in `GL₂(ℤ)`)**:
`GL₂(ℤ)` contains no subgroup isomorphic to `ℤ²`. -/
theorem no_z2_in_gl2_int :
    ¬ ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) := by
  rintro ⟨H, ⟨e⟩⟩
  -- Every `g ∈ GL₂(ℤ)` satisfies `det(g²) = (det g)² = 1`, giving an injective hom `ℤ² →* SL₂(ℤ)`.
  let toSL2 : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    { toFun := fun u =>
        let g : Matrix.GeneralLinearGroup (Fin 2) ℤ := (e.symm u).1
        ⟨((g ^ 2 : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ), by
          have hunit : IsUnit (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℤ)) :=
            (Matrix.GeneralLinearGroup.det g).isUnit
          have hpm : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
              Matrix.det (g : Matrix (Fin 2) (Fin 2) ℤ) = -1 :=
            Int.isUnit_iff.mp hunit
          change Matrix.det ((g : Matrix (Fin 2) (Fin 2) ℤ) ^ 2) = 1
          rw [Matrix.det_pow]
          rcases hpm with h1 | hm1
          · simp [h1]
          · simp [hm1]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun u v => by
        apply Subtype.ext
        have hcomm : e.symm u * e.symm v = e.symm v * e.symm u := by
          rw [← map_mul, ← map_mul, mul_comm]
        have hcommG : (e.symm u : Matrix.GeneralLinearGroup (Fin 2) ℤ) *
            (e.symm v : Matrix.GeneralLinearGroup (Fin 2) ℤ) =
            (e.symm v : Matrix.GeneralLinearGroup (Fin 2) ℤ) *
            (e.symm u : Matrix.GeneralLinearGroup (Fin 2) ℤ) := congrArg Subtype.val hcomm
        change (((e.symm (u * v) : Matrix.GeneralLinearGroup (Fin 2) ℤ) ^ 2 :
          Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = _
        rw [map_mul]
        have hsq : ((e.symm u : Matrix.GeneralLinearGroup (Fin 2) ℤ) *
            (e.symm v : Matrix.GeneralLinearGroup (Fin 2) ℤ)) ^ 2 =
            (e.symm u : Matrix.GeneralLinearGroup (Fin 2) ℤ) ^ 2 *
            (e.symm v : Matrix.GeneralLinearGroup (Fin 2) ℤ) ^ 2 := by
          simp only [sq, mul_assoc]
          rw [← mul_assoc (e.symm v : Matrix.GeneralLinearGroup (Fin 2) ℤ), ← hcommG, mul_assoc]
        exact congrArg Units.val hsq }
  have htoSL2_inj : Function.Injective toSL2 := by
    intro u v huv
    have hsq : (e.symm u) ^ 2 = (e.symm v) ^ 2 := by
      apply Subtype.ext
      apply Units.ext
      exact congrArg Subtype.val huv
    have hsq' : u ^ 2 = v ^ 2 := by
      apply e.symm.injective
      rw [map_pow, map_pow, hsq]
    have hadd := congrArg Multiplicative.toAdd hsq'
    apply Multiplicative.toAdd.injective
    ext
    · have := congrArg Prod.fst hadd; simp [two_smul] at this; omega
    · have := congrArg Prod.snd hadd; simp [two_smul] at this; omega
  exact no_injective_z2_to_sl2_int toSL2 htoSL2_inj

/-! ### Explicit characteristic polynomial and discriminant identities for `SL₃(ℤ)` -/

/-- Sum of principal `2 × 2` minors of a matrix in `SL₃(ℤ)`. -/
def principalMinors (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) : ℤ :=
  let A : Matrix (Fin 3) (Fin 3) ℤ := M
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- Explicit cubic formula for `(sl3MapMatrix R M).charpoly` over any commutative ring `R`. -/
theorem sl3MapMatrix_charpoly (R : Type*) [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    (sl3MapMatrix R M).charpoly =
      X ^ 3 - C ((M : Matrix (Fin 3) (Fin 3) ℤ).trace : R) * X ^ 2 +
        C ((principalMinors M : ℤ) : R) * X - 1 := by
  have hdet : (M : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := M.2
  set A : Matrix (Fin 3) (Fin 3) ℤ := M.1
  have hdet_exp : (A 0 0 : R) * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 = 1 := by
    have h1 : (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 : ℤ) = 1 := by
      simpa [Matrix.det_fin_three] using hdet
    have h2 := congrArg (Int.cast (R := R)) h1
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one] using h2
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, sl3MapMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three, principalMinors,
    A, Int.coe_castRingHom, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub,
    Int.cast_add, Int.cast_sub, Int.cast_mul, map_add, map_sub, map_mul]
  have hCdet : C ((A 0 0 : R) * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0) = 1 := by
    rw [hdet_exp, map_one]
  simp only [map_add, map_sub, map_mul] at hCdet
  linear_combination -hCdet

/-- For `M ∈ SL₃(ℤ)`, `principalMinors M = (M⁻¹).trace`. -/
theorem principalMinors_eq_trace_inv (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    principalMinors M = ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ).trace := by
  have hinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      (M : Matrix (Fin 3) (Fin 3) ℤ).adjugate := rfl
  rw [hinv]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.adjugate_fin_three,
    principalMinors, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.vecHead]
  ring

/-- Factorization identity relating `cubicDisc M` to the squared root-difference product. -/
theorem cubicDisc_eq_sq_prod {K : Type*} [CommRing K]
    (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) {r₁ r₂ r₃ : K}
    (hsum : r₁ + r₂ + r₃ = ((M : Matrix (Fin 3) (Fin 3) ℤ).trace : K))
    (hpair : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = (principalMinors M : K))
    (hprod : r₁ * r₂ * r₃ = 1) :
    (cubicDisc M : K) = ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  have hdef : (cubicDisc M : K) =
      ((M : Matrix (Fin 3) (Fin 3) ℤ).trace : K) ^ 2 * (principalMinors M : K) ^ 2 -
      4 * (principalMinors M : K) ^ 3 -
      4 * ((M : Matrix (Fin 3) (Fin 3) ℤ).trace : K) ^ 3 +
      18 * ((M : Matrix (Fin 3) (Fin 3) ℤ).trace : K) * (principalMinors M : K) - 27 := by
    simp only [cubicDisc, principalMinors]
    push_cast
    rfl
  rw [hdef, ← hsum, ← hpair]
  have hgen : (r₁ + r₂ + r₃) ^ 2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 -
      4 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 3 -
      4 * (r₁ + r₂ + r₃) ^ 3 * (r₁ * r₂ * r₃) +
      18 * (r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * (r₁ * r₂ * r₃) -
      27 * (r₁ * r₂ * r₃) ^ 2 =
      ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by ring
  rw [← hgen, hprod]
  ring

end Z2Z.RankOne
