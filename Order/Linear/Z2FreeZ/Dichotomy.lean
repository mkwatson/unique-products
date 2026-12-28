/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.DichotomyHelpers
public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Statement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `ℤ²` dichotomy in `SL₃(ℤ)` (Theorem 3)

Proves `Z2Z.Dichotomy.sl3_int_z2_dichotomy`: every subgroup `Δ ≤ SL₃(ℤ)` isomorphic to `ℤ²` is
either:
1. purely unipotent (`(γ - 1)^3 = 0` for all `γ ∈ Δ`), or
2. purely irreducible totally real regular: every `γ ∈ Δ \ {1}` has irreducible characteristic
   polynomial over `ℚ`, strictly positive cubic discriminant `cubicDisc γ > 0`, and no two distinct
   real eigenvalues of equal absolute value.
-/

@[expose] public section

namespace Z2Z.Dichotomy

open Matrix Polynomial Z2Z.RankOne Module

/-- 3D cross product over `ℚ`: produces a nonzero vector orthogonal to two linearly independent
vectors `u, v ∈ ℚ³`. -/
private def crossRat (u v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma crossRat_dot_left (u v : Fin 3 → ℚ) : dotProduct (crossRat u v) u = 0 := by
  simp [crossRat, dotProduct, Fin.sum_univ_three]; ring

private lemma crossRat_dot_right (u v : Fin 3 → ℚ) : dotProduct (crossRat u v) v = 0 := by
  simp [crossRat, dotProduct, Fin.sum_univ_three]; ring

private lemma crossRat_ne_zero {u v : Fin 3 → ℚ} (hli : LinearIndependent ℚ ![u, v]) :
    crossRat u v ≠ 0 := by
  intro h0
  have h00 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h0 0
  have h01 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h0 1
  have h02 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h0 2
  have hu_ne : u ≠ 0 := fun hu => by
    have := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, hu])
    exact one_ne_zero (this 0)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, u k ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  have hdep : v k • u + (-(u k)) • v = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    fin_cases k <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have h0' := Fintype.linearIndependent_iff.mp hli ![v k, -(u k)]
    (by simpa [Fin.sum_univ_two] using hdep)
  exact hk (neg_eq_zero.mp (h0' 1))

private lemma dot_self_pos_of_ne_zero {w : Fin 3 → ℚ} (hw : w ≠ 0) : 0 < dotProduct w w := by
  have hnn : 0 ≤ dotProduct w w := by
    simp only [dotProduct, Fin.sum_univ_three, ← sq]
    positivity
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso; apply hw; ext i
    have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using h0.symm
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · exact hpos

/-- Every vector in `ℚ³` orthogonal to two linearly independent vectors `u, v` is a scalar
multiple of `crossRat u v`. -/
private lemma eq_smul_crossRat_of_dot_eq_zero {u v w : Fin 3 → ℚ}
    (hli : LinearIndependent ℚ ![u, v]) (hu : dotProduct w u = 0) (hv : dotProduct w v = 0) :
    ∃ c : ℚ, w = c • crossRat u v := by
  set n := crossRat u v
  have hn_ne : n ≠ 0 := crossRat_ne_zero hli
  have hnn_pos : 0 < dotProduct n n := dot_self_pos_of_ne_zero hn_ne
  have hli3 : LinearIndependent ℚ ![u, v, n] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • u + g 1 • v + g 2 • n = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      have hdot := congrArg (fun x => dotProduct n x) h0
      simp only [n, dotProduct_add, dotProduct_smul, crossRat_dot_left, crossRat_dot_right,
        dotProduct_zero, smul_eq_mul, mul_zero, zero_add] at hdot
      change g 2 * dotProduct n n = 0 at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hnn_pos.ne'
    rw [hg2, zero_smul, add_zero] at h0
    have h01 := Fintype.linearIndependent_iff.mp hli ![g 0, g 1]
      (by simpa [Fin.sum_univ_two] using h0)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2
  set P : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of (fun i j => ![u, v, n] j i)
  obtain ⟨Q, hPQ, _, _⟩ := exists_transition_matrix hli3
  set coords : Fin 3 → ℚ := Q.mulVec w
  have hw_exp : w = coords 0 • u + coords 1 • v + coords 2 • n := by
    have h1 : P.mulVec coords = w := by
      dsimp only [coords]; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    rw [← h1]; ext i
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  set x := coords 0 • u + coords 1 • v
  have hxx : dotProduct x x = 0 := by
    have h1 : dotProduct w x = 0 := by
      simp [x, dotProduct_add, dotProduct_smul, hu, hv]
    have h2 : dotProduct n x = 0 := by
      simp [n, x, dotProduct_add, dotProduct_smul, crossRat_dot_left, crossRat_dot_right]
    rw [hw_exp, add_dotProduct, smul_dotProduct, h2, smul_zero, add_zero] at h1
    exact h1
  have hx0 : x = 0 := by
    by_contra hne
    exact (dot_self_pos_of_ne_zero hne).ne' hxx
  refine ⟨coords 2, ?_⟩
  rw [hw_exp]; change x + coords 2 • n = _; rw [hx0, zero_add]

/-- Vieta's formulas for a monic cubic `X³ - t X² + s X - 1 = (X - α₁)(X - α₂)(X - α₃)` over `ℂ`. -/
private lemma cubic_vieta_complex {t s α₁ α₂ α₃ : ℂ}
    (h : X ^ 3 - C t * X ^ 2 + C s * X - 1 = (X - C α₁) * (X - C α₂) * (X - C α₃)) :
    α₁ + α₂ + α₃ = t ∧ α₁ * α₂ + α₁ * α₃ + α₂ * α₃ = s ∧ α₁ * α₂ * α₃ = 1 := by
  have hexp : (X - C α₁) * (X - C α₂) * (X - C α₃) =
      X ^ 3 - C (α₁ + α₂ + α₃) * X ^ 2 + C (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) * X -
        C (α₁ * α₂ * α₃) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at h
  refine ⟨?_, ?_, ?_⟩
  · have h2 := congrArg (fun P : Polynomial ℂ => P.coeff 2) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h2
    norm_num at h2
    linear_combination h2
  · have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h1
    norm_num at h1
    linear_combination -h1
  · have h0 := congrArg (fun P : Polynomial ℂ => P.coeff 0) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h0
    norm_num at h0
    linear_combination -h0

/-- **Theorem 3 (Exact algebraic dichotomy for `ℤ² ≤ SL₃(ℤ)`)**. -/
theorem sl3_int_z2_dichotomy
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ))) :
    (∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0) ∨
    (∀ γ ∈ Δ, γ ≠ 1 →
      Irreducible (sl3MapMatrix ℚ γ).charpoly ∧
      0 < cubicDisc γ ∧
      ∀ μ₁ μ₂ : ℝ,
        Polynomial.aeval μ₁ (sl3MapMatrix ℝ γ).charpoly = 0 →
        Polynomial.aeval μ₂ (sl3MapMatrix ℝ γ).charpoly = 0 →
        |μ₁| = |μ₂| → μ₁ = μ₂) := by
  obtain ⟨eΔ⟩ := hΔ
  by_cases hred_ex : ∃ δ ∈ Δ, δ ≠ 1 ∧ ¬ Irreducible (sl3MapMatrix ℚ δ).charpoly
  · -- Branch 1: some nontrivial element has reducible charpoly, hence is unipotent;
    -- its proper nonzero fixed subspace forces every element of `Δ` to have reducible charpoly,
    -- hence be unipotent!
    left
    obtain ⟨δ, hδ, hδ1, hδred⟩ := hred_ex
    have hδu : (δ.1 - 1) ^ 3 = 0 := unipotent_of_not_irreducible Δ ⟨eΔ⟩ hδ hδred
    set N : Matrix (Fin 3) (Fin 3) ℚ := sl3MapMatrix ℚ δ - 1
    have hN3 : N ^ 3 = 0 := by
      have hmap : (Int.castRingHom ℚ).mapMatrix ((δ.1 - 1) ^ 3) = N ^ 3 := by
        rw [map_pow, map_sub, map_one]; rfl
      rw [← hmap, hδu]; ext i j; simp
    have hN_ne : N ≠ 0 := by
      intro h0
      apply hδ1
      apply Subtype.ext
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℚ => X i j) h0
      change ((δ.1 i j : ℤ) : ℚ) - (1 : Matrix (Fin 3) (Fin 3) ℚ) i j = 0 at hij
      change δ.1 i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j
      by_cases heq : i = j
      · subst heq; simp only [Matrix.one_apply_eq] at hij ⊢; exact_mod_cast (sub_eq_zero.mp hij)
      · simp only [Matrix.one_apply_ne heq] at hij ⊢; exact_mod_cast (sub_eq_zero.mp hij)
    let W : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker N.mulVecLin
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have hmul_nz : ∃ v : Fin 3 → ℚ, N.mulVec v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hN_ne
        ext i j
        have := congrFun (hall (Pi.single j 1)) i
        simpa [Matrix.mulVec_single] using this
      obtain ⟨v, hv⟩ := hmul_nz
      by_cases h2 : (N ^ 2).mulVec v = 0
      · have hmem : N.mulVec v ∈ W := by
          change N.mulVec (N.mulVec v) = 0
          rw [Matrix.mulVec_mulVec, ← sq]; exact h2
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv hmem
      · have hmem : (N ^ 2).mulVec v ∈ W := by
          change N.mulVec ((N ^ 2).mulVec v) = 0
          rw [Matrix.mulVec_mulVec, ← pow_succ', hN3, Matrix.zero_mulVec]
        rw [hbot, Submodule.mem_bot] at hmem
        exact h2 hmem
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      apply hN_ne
      ext i j
      have hmem : Pi.single j (1 : ℚ) ∈ W := by rw [htop]; trivial
      have := congrFun hmem i
      simpa [Matrix.mulVec_single] using this
    have hdimW : Module.finrank ℚ W = 1 ∨ Module.finrank ℚ W = 2 := by
      have hpos : 0 < Module.finrank ℚ W := by
        by_contra h0; exact hW_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
      have hlt : Module.finrank ℚ W < 3 := by
        by_contra hge
        have heq3 : Module.finrank ℚ W = Module.finrank ℚ (Fin 3 → ℚ) := by
          have hle := Submodule.finrank_le W
          simp only [Module.finrank_fin_fun] at hle ⊢; omega
        exact hW_ne_top (Submodule.eq_top_of_finrank_eq heq3)
      omega
    intro γ hγ
    by_cases hγ1 : γ = 1
    · subst hγ1; simp
    · apply unipotent_of_not_irreducible Δ ⟨eΔ⟩ hγ
      have hcomm_N : N * sl3MapMatrix ℚ γ = sl3MapMatrix ℚ γ * N := by
        have hcomm_sub : (⟨δ, hδ⟩ : Δ) * ⟨γ, hγ⟩ = ⟨γ, hγ⟩ * ⟨δ, hδ⟩ := by
          apply eΔ.injective; rw [map_mul, map_mul, mul_comm]
        have hcomm_sl : δ * γ = γ * δ := congrArg Subtype.val hcomm_sub
        have hcomm_M : sl3MapMatrix ℚ δ * sl3MapMatrix ℚ γ =
            sl3MapMatrix ℚ γ * sl3MapMatrix ℚ δ := by
          rw [← sl3MapMatrix_mul, ← sl3MapMatrix_mul, hcomm_sl]
        dsimp [N]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm_M]
      have hW_inv : ∀ v ∈ W, (sl3MapMatrix ℚ γ).mulVec v ∈ W := by
        intro v hv
        change N.mulVec ((sl3MapMatrix ℚ γ).mulVec v) = 0
        have hv' : N.mulVec v = 0 := hv
        rw [Matrix.mulVec_mulVec, hcomm_N, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
      have hrat_eig : ∃ c : ℚ, (sl3MapMatrix ℚ γ).charpoly.eval c = 0 := by
        rcases hdimW with h1 | h2
        · -- `dim W = 1`: `W` is an eigenspace of `γ`.
          let bW := (Module.Free.chooseBasis ℚ W).reindex
            (Fintype.equivFinOfCardEq (by
              rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℚ W), h1]))
          have hw0_ne : (bW 0).1 ≠ 0 := fun h0 => bW.ne_zero 0 (Subtype.ext h0)
          have hmem := hW_inv (bW 0).1 (bW 0).2
          let c : ℚ := bW.repr ⟨(sl3MapMatrix ℚ γ).mulVec (bW 0).1, hmem⟩ 0
          have heig : (sl3MapMatrix ℚ γ).mulVec (bW 0).1 = c • (bW 0).1 := by
            have hsum := bW.sum_repr ⟨(sl3MapMatrix ℚ γ).mulVec (bW 0).1, hmem⟩
            simp only [Fin.sum_univ_one] at hsum
            exact (congrArg Subtype.val hsum).symm
          refine ⟨c, ?_⟩
          rw [Matrix.eval_charpoly]
          have hsc : Matrix.scalar (Fin 3) c = c • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
            ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
          rw [hsc]
          exact det_eq_zero_of_exists_mulVec_eq_zero hw0_ne (by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self])
        · -- `dim W = 2`: `n = crossRat (bW 0) (bW 1)` spans `W^⊥` and is an eigenvector of `γᵀ`.
          let bW := (Module.Free.chooseBasis ℚ W).reindex
            (Fintype.equivFinOfCardEq (by
              rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℚ W), h2]))
          have hliW : LinearIndependent ℚ ![(bW 0).1, (bW 1).1] := by
            have hliQ := bW.linearIndependent.map' W.subtype W.ker_subtype
            convert hliQ using 1
            ext j; fin_cases j <;> rfl
          set n := crossRat (bW 0).1 (bW 1).1
          have hn_ne : n ≠ 0 := crossRat_ne_zero hliW
          have hn_perp : ∀ v ∈ W, dotProduct n v = 0 := by
            intro v hv
            have hsum := bW.sum_repr ⟨v, hv⟩
            have hv_eq : v = bW.repr ⟨v, hv⟩ 0 • (bW 0).1 + bW.repr ⟨v, hv⟩ 1 • (bW 1).1 := by
              have h := (congrArg Subtype.val hsum).symm
              simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] at h
              exact h
            rw [hv_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
              crossRat_dot_left, crossRat_dot_right]; simp
          have hγTn_perp : ∀ v ∈ W, dotProduct ((sl3MapMatrix ℚ γ)ᵀ.mulVec n) v = 0 := by
            intro v hv
            have hdot : dotProduct ((sl3MapMatrix ℚ γ)ᵀ.mulVec n) v =
                dotProduct n ((sl3MapMatrix ℚ γ).mulVec v) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
              ring
            rw [hdot]; exact hn_perp _ (hW_inv v hv)
          obtain ⟨c, heig⟩ := eq_smul_crossRat_of_dot_eq_zero hliW
            (hγTn_perp _ (bW 0).2) (hγTn_perp _ (bW 1).2)
          refine ⟨c, ?_⟩
          rw [← Matrix.charpoly_transpose, Matrix.eval_charpoly]
          have hsc : Matrix.scalar (Fin 3) c = c • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
            ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
          rw [hsc]
          exact det_eq_zero_of_exists_mulVec_eq_zero hn_ne (by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self])
      obtain ⟨c, hc⟩ := hrat_eig
      intro hirr
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have hdeg3 : (sl3MapMatrix ℚ γ).charpoly.natDegree = 3 := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hq0 : q ≠ 0 := hu2.ne_zero
        have hqdeg := Polynomial.natDegree_eq_zero_of_isUnit hu2
        have h1 := congrArg Polynomial.natDegree hq
        rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0,
          Polynomial.natDegree_X_sub_C, hqdeg] at h1
        omega
  · -- Branch 2: every `γ ∈ Δ \ {1}` has irreducible rational charpoly!
    right
    push Not at hred_ex
    intro γ hγ hγ1
    have hirr : Irreducible (sl3MapMatrix ℚ γ).charpoly := hred_ex γ hγ hγ1
    have hdisc_pos : 0 < cubicDisc γ := by
      set pC := (sl3MapMatrix ℂ γ).charpoly
      have hpC_map : pC = (sl3MapMatrix ℚ γ).charpoly.map (algebraMap ℚ ℂ) := by
        dsimp only [pC]
        rw [sl3MapMatrix_charpoly ℂ γ, sl3MapMatrix_charpoly ℚ γ]
        simp
      have hpC_mon : pC.Monic := Matrix.charpoly_monic _
      have hpC_deg : pC.natDegree = 3 := by
        dsimp only [pC]
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hsplits : pC.Splits := IsAlgClosed.splits pC
      have hcard_roots : pC.roots.card = 3 := by
        rw [← hpC_deg]; exact hsplits.natDegree_eq_card_roots.symm
      obtain ⟨α₁, α₂, α₃, hroots⟩ : ∃ α₁ α₂ α₃ : ℂ, pC.roots = {α₁, α₂, α₃} := by
        obtain ⟨l, hl⟩ := Quotient.exists_rep pC.roots
        rw [← hl] at hcard_roots
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hcard_roots
        exact ⟨a, b, c, hl.symm⟩
      have hpC_prod : pC = (X - C α₁) * (X - C α₂) * (X - C α₃) := by
        have h1 := hsplits.eq_prod_roots_of_monic hpC_mon
        rw [hroots] at h1
        simpa [mul_assoc] using h1
      have hpC_exp : pC = X ^ 3 - C ((γ.1.trace : ℤ) : ℂ) * X ^ 2 +
          C ((principalMinors γ : ℤ) : ℂ) * X - 1 := sl3MapMatrix_charpoly ℂ γ
      obtain ⟨hvieta_sum, hvieta_pair, hvieta_prod⟩ :=
        cubic_vieta_complex (hpC_exp.symm.trans hpC_prod)
      have hdiscC : (cubicDisc γ : ℂ) = ((α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃)) ^ 2 :=
        cubicDisc_eq_sq_prod γ hvieta_sum hvieta_pair hvieta_prod
      have hsep : pC.Separable := by
        rw [hpC_map]
        exact hirr.separable.map
      have hnodup : pC.roots.Nodup := Polynomial.nodup_roots hsep
      rw [hroots] at hnodup
      have h12 : α₁ ≠ α₂ := by intro h; subst h; simp at hnodup
      have h13 : α₁ ≠ α₃ := by intro h; subst h; simp at hnodup
      have h23 : α₂ ≠ α₃ := by intro h; subst h; simp at hnodup
      have hdisc_ne0 : cubicDisc γ ≠ 0 := by
        intro h0
        have hC0 : ((α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃)) ^ 2 = 0 := by
          rw [← hdiscC, h0, Int.cast_zero]
        have hprod0 : (α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃) = 0 := by
          by_contra hne; exact pow_ne_zero 2 hne hC0
        rcases mul_eq_zero.mp hprod0 with h123 | h23'
        · rcases mul_eq_zero.mp h123 with h12' | h13'
          · exact h12 (sub_eq_zero.mp h12')
          · exact h13 (sub_eq_zero.mp h13')
        · exact h23 (sub_eq_zero.mp h23')
      by_contra hle0
      have hneg : cubicDisc γ < 0 := by omega
      have hconj_root : ∀ z : ℂ, pC.eval z = 0 → pC.eval (star z) = 0 := by
        intro z hz
        have h1 : pC.eval (star z) = star (pC.eval z) := by
          rw [hpC_exp]; simp
        rw [h1, hz, star_zero]
      have hnot_all_real : ¬ (α₁.im = 0 ∧ α₂.im = 0 ∧ α₃.im = 0) := by
        rintro ⟨hi1, hi2, hi3⟩
        have hreal : ((α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃)).im = 0 := by
          simp [hi1, hi2, hi3]
        have hsq_re : (((α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃)) ^ 2).re =
            (((α₁ - α₂) * (α₁ - α₃) * (α₂ - α₃)).re) ^ 2 := by
          simp [sq, hreal]
        have hre := congrArg Complex.re hdiscC
        simp only [Complex.intCast_re] at hre
        rw [hsq_re] at hre
        have hge : (0 : ℝ) ≤ (cubicDisc γ : ℝ) := by rw [hre]; positivity
        have hlt : (cubicDisc γ : ℝ) < 0 := by exact_mod_cast hneg
        linarith
      have hex_pair : ∃ (r₁ : ℝ) (β : ℂ), β.im ≠ 0 ∧
          pC = (X - C (r₁ : ℂ)) * (X - C β) * (X - C (star β)) := by
        have hmem_iff : ∀ z : ℂ, pC.eval z = 0 ↔ z = α₁ ∨ z = α₂ ∨ z = α₃ := by
          intro z; rw [hpC_prod]
          simp [mul_eq_zero, sub_eq_zero, or_assoc]
        by_cases h1 : α₁.im ≠ 0
        · have hstar1 : star α₁ ≠ α₁ := fun h => h1 (Complex.conj_eq_iff_im.mp h)
          have hmem := (hmem_iff (star α₁)).mp (hconj_root α₁ ((hmem_iff α₁).mpr (Or.inl rfl)))
          rcases hmem with h | h | h
          · exact (hstar1 h).elim
          · have him3 : α₃.im = 0 := by
              have him_sum := congrArg Complex.im hvieta_sum
              simp [← h] at him_sum; linarith
            refine ⟨α₃.re, α₁, h1, ?_⟩
            have hα3 : (α₃.re : ℂ) = α₃ := Complex.ext rfl (by simp [him3])
            rw [hpC_prod, hα3, ← h]; ring
          · have him2 : α₂.im = 0 := by
              have him_sum := congrArg Complex.im hvieta_sum
              simp [← h] at him_sum; linarith
            refine ⟨α₂.re, α₁, h1, ?_⟩
            have hα2 : (α₂.re : ℂ) = α₂ := Complex.ext rfl (by simp [him2])
            rw [hpC_prod, hα2, ← h]; ring
        · push Not at h1
          have h2 : α₂.im ≠ 0 := by
            intro h2'
            apply hnot_all_real
            refine ⟨h1, h2', ?_⟩
            have him_sum := congrArg Complex.im hvieta_sum
            simp [h1, h2'] at him_sum; exact him_sum
          have hstar2 : star α₂ ≠ α₂ := fun h => h2 (Complex.conj_eq_iff_im.mp h)
          have hmem := (hmem_iff (star α₂)).mp
            (hconj_root α₂ ((hmem_iff α₂).mpr (Or.inr (Or.inl rfl))))
          rcases hmem with h | h | h
          · exfalso; have := congrArg Complex.im h; simp [h1] at this; exact h2 this
          · exact (hstar2 h).elim
          · refine ⟨α₁.re, α₂, h2, ?_⟩
            have hα1 : (α₁.re : ℂ) = α₁ := Complex.ext rfl (by simp [h1])
            rw [hpC_prod, hα1, ← h]
      obtain ⟨r₁, β, hβim, hpC_real_pair⟩ := hex_pair
      have hdet_r1 : (sl3MapMatrix ℝ γ - r₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
        have hC0 : ((sl3MapMatrix ℝ γ - r₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det : ℂ) = 0 := by
          have hmap : Complex.ofRealHom.mapMatrix (sl3MapMatrix ℝ γ - r₁ • 1) =
              sl3MapMatrix ℂ γ - (r₁ : ℂ) • 1 := by
            ext i j; simp [sl3MapMatrix, Matrix.one_apply]; split_ifs <;> simp
          change Complex.ofRealHom (sl3MapMatrix ℝ γ - r₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0
          rw [RingHom.map_det, hmap]
          have heval : pC.eval (r₁ : ℂ) = 0 := by rw [hpC_real_pair]; simp
          rw [Matrix.eval_charpoly] at heval
          have hsc : Matrix.scalar (Fin 3) (r₁ : ℂ) = (r₁ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
            ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
          rw [hsc] at heval
          have : sl3MapMatrix ℂ γ - (r₁ : ℂ) • 1 = -((r₁ : ℂ) • 1 - sl3MapMatrix ℂ γ) := by abel
          rw [this, Matrix.det_neg, Fintype.card_fin]
          simpa using congrArg Neg.neg heval
        exact_mod_cast hC0
      obtain ⟨v₁, hv1_ne, hv1_ker⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet_r1
      have hv1_eig : (sl3MapMatrix ℝ γ).mulVec v₁ = r₁ • v₁ := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv1_ker
        exact sub_eq_zero.mp hv1_ker
      have hdet_β : (sl3MapMatrix ℂ γ - β • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
        have heval : pC.eval β = 0 := by rw [hpC_real_pair]; simp
        rw [Matrix.eval_charpoly] at heval
        have hsc : Matrix.scalar (Fin 3) β = β • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
        rw [hsc] at heval
        have : sl3MapMatrix ℂ γ - β • 1 = -(β • 1 - sl3MapMatrix ℂ γ) := by abel
        rw [this, Matrix.det_neg, Fintype.card_fin]; simp [heval]
      obtain ⟨v₂, hv2_ne, hv2_ker⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet_β
      have hv2_eig : (sl3MapMatrix ℂ γ).mulVec v₂ = β • v₂ := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2_ker
        exact sub_eq_zero.mp hv2_ker
      let v₁C : Fin 3 → ℂ := fun i => (v₁ i : ℂ)
      let v₃C : Fin 3 → ℂ := fun i => star (v₂ i)
      have hv1C_ne : v₁C ≠ 0 := by
        intro h0; apply hv1_ne; ext i
        have hi := congrFun h0 i
        change (v₁ i : ℂ) = 0 at hi
        exact_mod_cast hi
      have hv3C_ne : v₃C ≠ 0 := by
        intro h0; apply hv2_ne; ext i; simpa [v₃C] using congrArg star (congrFun h0 i)
      have hv1C_eig : (sl3MapMatrix ℂ γ).mulVec v₁C = (r₁ : ℂ) • v₁C := by
        ext i
        have := congrArg Complex.ofReal (congrFun hv1_eig i)
        simpa [v₁C, sl3MapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have hv3C_eig : (sl3MapMatrix ℂ γ).mulVec v₃C = (star β) • v₃C := by
        ext i
        have := congrArg star (congrFun hv2_eig i)
        simpa [v₃C, sl3MapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have hr1_ne_β : (r₁ : ℂ) ≠ β := fun h => hβim (by rw [← h]; simp)
      have hr1_ne_sβ : (r₁ : ℂ) ≠ star β := fun h => hβim (by
        have := congrArg Complex.im h; simp at this; exact this)
      have hβ_ne_sβ : β ≠ star β := fun h => hβim (Complex.conj_eq_iff_im.mp h.symm)
      have hliC : LinearIndependent ℂ ![v₁C, v₂, v₃C] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : c 0 • v₁C + c 1 • v₂ + c 2 • v₃C = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        have hstep1 : c 1 • ((β - (r₁ : ℂ)) • v₂) + c 2 • ((star β - (r₁ : ℂ)) • v₃C) = 0 := by
          have h1 := congrArg (fun x => (sl3MapMatrix ℂ γ).mulVec x - (r₁ : ℂ) • x) h0
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv1C_eig, hv2_eig, hv3C_eig,
            Matrix.mulVec_zero, smul_zero, sub_zero, smul_add] at h1
          ext k
          have hk := congrFun h1 k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
          linear_combination hk
        have hstep2 : (c 2 * (star β - (r₁ : ℂ)) * (star β - β)) • v₃C = 0 := by
          have h2 := congrArg (fun x => (sl3MapMatrix ℂ γ).mulVec x - β • x) hstep1
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv2_eig, hv3C_eig,
            Matrix.mulVec_zero, smul_zero, sub_zero, smul_add] at h2
          ext k
          have hk := congrFun h2 k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
          linear_combination hk
        have hc2 : c 2 = 0 := by
          rcases smul_eq_zero.mp hstep2 with hsc | hv0
          · rcases mul_eq_zero.mp hsc with hsc' | hne
            · rcases mul_eq_zero.mp hsc' with h | hne
              · exact h
              · exact (hr1_ne_sβ (sub_eq_zero.mp hne).symm).elim
            · exact (hβ_ne_sβ (sub_eq_zero.mp hne).symm).elim
          · exact (hv3C_ne hv0).elim
        have hc1 : c 1 = 0 := by
          rw [hc2, zero_smul, add_zero] at hstep1
          rcases smul_eq_zero.mp hstep1 with h | h
          · exact h
          · rcases smul_eq_zero.mp h with hne | hv0
            · exact (hr1_ne_β (sub_eq_zero.mp hne).symm).elim
            · exact (hv2_ne hv0).elim
        have hc0 : c 0 = 0 := by
          rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at h0
          exact (smul_eq_zero.mp h0).resolve_right hv1C_ne
        intro i; fin_cases i
        · exact hc0
        · exact hc1
        · exact hc2
      set PC : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j => ![v₁C, v₂, v₃C] j i)
      obtain ⟨QC, hPQC, hQPC, _⟩ := exists_transition_matrix hliC
      have hPC_mulVec : ∀ w : Fin 3 → ℂ, PC.mulVec w = w 0 • v₁C + w 1 • v₂ + w 2 • v₃C := by
        intro w; ext i
        simp [PC, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have hPCcol : ∀ j : Fin 3, PC.mulVec (Pi.single j 1) = ![v₁C, v₂, v₃C] j := by
        intro j; ext i; simp [PC, Matrix.mulVec_single]
      have hcomm_C : ∀ η ∈ Δ, sl3MapMatrix ℂ η * sl3MapMatrix ℂ γ =
          sl3MapMatrix ℂ γ * sl3MapMatrix ℂ η := by
        intro η hη
        have hcomm_sub : (⟨η, hη⟩ : Δ) * ⟨γ, hγ⟩ = ⟨γ, hγ⟩ * ⟨η, hη⟩ := by
          apply eΔ.injective; rw [map_mul, map_mul, mul_comm]
        have hcomm_sl : η * γ = γ * η := congrArg Subtype.val hcomm_sub
        rw [← sl3MapMatrix_mul, ← sl3MapMatrix_mul, hcomm_sl]
      have heig_diag : ∀ η ∈ Δ, ∃ (ρ₁ : ℝ) (ρ₂ : ℂ),
          (sl3MapMatrix ℝ η).mulVec v₁ = ρ₁ • v₁ ∧
          (sl3MapMatrix ℂ η).mulVec v₂ = ρ₂ • v₂ ∧
          (ρ₁ : ℂ) * ρ₂ * star ρ₂ = 1 ∧
          ((η.1.trace : ℤ) : ℂ) = (ρ₁ : ℂ) + ρ₂ + star ρ₂ ∧
          ((principalMinors η : ℤ) : ℂ) = (ρ₁ : ℂ) * ρ₂ + (ρ₁ : ℂ) * star ρ₂ + ρ₂ * star ρ₂ := by
        intro η hη
        have hηv1 : (sl3MapMatrix ℂ γ).mulVec ((sl3MapMatrix ℂ η).mulVec v₁C) =
            (r₁ : ℂ) • ((sl3MapMatrix ℂ η).mulVec v₁C) := by
          rw [Matrix.mulVec_mulVec, ← hcomm_C η hη, ← Matrix.mulVec_mulVec, hv1C_eig,
            Matrix.mulVec_smul]
        set c1 : Fin 3 → ℂ := QC.mulVec ((sl3MapMatrix ℂ η).mulVec v₁C)
        have hexp1 : (sl3MapMatrix ℂ η).mulVec v₁C = c1 0 • v₁C + c1 1 • v₂ + c1 2 • v₃C := by
          rw [← hPC_mulVec]; dsimp only [c1]; rw [Matrix.mulVec_mulVec, hPQC, Matrix.one_mulVec]
        have hc1_12 : c1 1 = 0 ∧ c1 2 = 0 := by
          have hsub : (sl3MapMatrix ℂ γ).mulVec ((sl3MapMatrix ℂ η).mulVec v₁C) -
              (r₁ : ℂ) • ((sl3MapMatrix ℂ η).mulVec v₁C) = 0 := sub_eq_zero.mpr hηv1
          rw [hexp1] at hsub
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv1C_eig, hv2_eig, hv3C_eig,
            smul_add] at hsub
          have hcomb : (0 : ℂ) • v₁C + (c1 1 * (β - (r₁ : ℂ))) • v₂ +
              (c1 2 * (star β - (r₁ : ℂ))) • v₃C = 0 := by
            ext k
            have hk := congrFun hsub k
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
              smul_eq_mul, zero_mul] at hk ⊢
            linear_combination hk
          have h00 := Fintype.linearIndependent_iff.mp hliC
            ![0, c1 1 * (β - (r₁ : ℂ)), c1 2 * (star β - (r₁ : ℂ))]
            (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
          exact ⟨(mul_eq_zero.mp (h00 1)).resolve_right (sub_ne_zero.mpr hr1_ne_β.symm),
            (mul_eq_zero.mp (h00 2)).resolve_right (sub_ne_zero.mpr hr1_ne_sβ.symm)⟩
        have hηv1C : (sl3MapMatrix ℂ η).mulVec v₁C = c1 0 • v₁C := by
          simpa [hc1_12.1, hc1_12.2] using hexp1
        have hc1_real : (c1 0).im = 0 := by
          obtain ⟨k, hk⟩ : ∃ k : Fin 3, v₁ k ≠ 0 := by
            by_contra hall; push Not at hall; exact hv1_ne (funext hall)
          have hkeq := congrFun hηv1C k
          have hreal_lhs : (((sl3MapMatrix ℂ η).mulVec v₁C) k).im = 0 := by
            simp [v₁C, sl3MapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hkeq] at hreal_lhs
          simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, v₁C, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_add] at hreal_lhs
          exact (mul_eq_zero.mp hreal_lhs).resolve_right hk
        set ρ₁ : ℝ := (c1 0).re
        have hρ1C : (ρ₁ : ℂ) = c1 0 := Complex.ext rfl (by simp [hc1_real])
        have hηv1R : (sl3MapMatrix ℝ η).mulVec v₁ = ρ₁ • v₁ := by
          ext k
          have h := congrFun hηv1C k
          rw [← hρ1C] at h
          have hre := congrArg Complex.re h
          simpa [v₁C, sl3MapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hre
        have hηv2 : (sl3MapMatrix ℂ γ).mulVec ((sl3MapMatrix ℂ η).mulVec v₂) =
            β • ((sl3MapMatrix ℂ η).mulVec v₂) := by
          rw [Matrix.mulVec_mulVec, ← hcomm_C η hη, ← Matrix.mulVec_mulVec, hv2_eig,
            Matrix.mulVec_smul]
        set c2 : Fin 3 → ℂ := QC.mulVec ((sl3MapMatrix ℂ η).mulVec v₂)
        have hexp2 : (sl3MapMatrix ℂ η).mulVec v₂ = c2 0 • v₁C + c2 1 • v₂ + c2 2 • v₃C := by
          rw [← hPC_mulVec]; dsimp only [c2]; rw [Matrix.mulVec_mulVec, hPQC, Matrix.one_mulVec]
        have hc2_02 : c2 0 = 0 ∧ c2 2 = 0 := by
          have hsub : (sl3MapMatrix ℂ γ).mulVec ((sl3MapMatrix ℂ η).mulVec v₂) -
              β • ((sl3MapMatrix ℂ η).mulVec v₂) = 0 := sub_eq_zero.mpr hηv2
          rw [hexp2] at hsub
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv1C_eig, hv2_eig, hv3C_eig,
            smul_add] at hsub
          have hcomb : (c2 0 * ((r₁ : ℂ) - β)) • v₁C + (0 : ℂ) • v₂ +
              (c2 2 * (star β - β)) • v₃C = 0 := by
            ext k
            have hk := congrFun hsub k
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
              smul_eq_mul, zero_mul] at hk ⊢
            linear_combination hk
          have h00 := Fintype.linearIndependent_iff.mp hliC
            ![c2 0 * ((r₁ : ℂ) - β), 0, c2 2 * (star β - β)]
            (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
          exact ⟨(mul_eq_zero.mp (h00 0)).resolve_right (sub_ne_zero.mpr hr1_ne_β),
            (mul_eq_zero.mp (h00 2)).resolve_right (sub_ne_zero.mpr hβ_ne_sβ.symm)⟩
        set ρ₂ : ℂ := c2 1
        have hηv2C : (sl3MapMatrix ℂ η).mulVec v₂ = ρ₂ • v₂ := by
          simpa [hc2_02.1, hc2_02.2] using hexp2
        have hηv3C : (sl3MapMatrix ℂ η).mulVec v₃C = star ρ₂ • v₃C := by
          ext k
          have := congrArg star (congrFun hηv2C k)
          simpa [v₃C, sl3MapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
        have hdiag_η : QC * sl3MapMatrix ℂ η * PC = Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂] := by
          have hP0 : PC.mulVec (Pi.single 0 1) = v₁C := hPCcol 0
          have hP1 : PC.mulVec (Pi.single 1 1) = v₂ := hPCcol 1
          have hP2 : PC.mulVec (Pi.single 2 1) = v₃C := hPCcol 2
          ext i j
          have hcol : (QC * sl3MapMatrix ℂ η * PC).mulVec (Pi.single j 1) =
              (Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂]).mulVec (Pi.single j 1) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            fin_cases j
            · change QC.mulVec ((sl3MapMatrix ℂ η).mulVec (PC.mulVec (Pi.single 0 1))) =
                (Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂]).mulVec (Pi.single 0 1)
              rw [hP0, hηv1C, ← hρ1C, Matrix.mulVec_smul, ← hP0, Matrix.mulVec_mulVec, hQPC,
                Matrix.one_mulVec]
              ext k; fin_cases k <;> simp [Matrix.mulVec_diagonal]
            · change QC.mulVec ((sl3MapMatrix ℂ η).mulVec (PC.mulVec (Pi.single 1 1))) =
                (Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂]).mulVec (Pi.single 1 1)
              rw [hP1, hηv2C, Matrix.mulVec_smul, ← hP1, Matrix.mulVec_mulVec, hQPC,
                Matrix.one_mulVec]
              ext k; fin_cases k <;> simp [Matrix.mulVec_diagonal]
            · change QC.mulVec ((sl3MapMatrix ℂ η).mulVec (PC.mulVec (Pi.single 2 1))) =
                (Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂]).mulVec (Pi.single 2 1)
              rw [hP2, hηv3C, Matrix.mulVec_smul, ← hP2, Matrix.mulVec_mulVec, hQPC,
                Matrix.one_mulVec]
              ext k; fin_cases k <;> simp [Matrix.mulVec_diagonal]
          have hij_eq := congrFun hcol i
          by_cases hij : i = j
          · subst hij; simpa [Matrix.mulVec_single, Matrix.diagonal_apply] using hij_eq
          · simpa [Matrix.mulVec_single, Matrix.diagonal_apply, hij] using hij_eq
        have hchar_η : (sl3MapMatrix ℂ η).charpoly =
            (X - C (ρ₁ : ℂ)) * (X - C ρ₂) * (X - C (star ρ₂)) := by
          have h1 : (sl3MapMatrix ℂ η).charpoly =
              (Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂]).charpoly := by
            calc (sl3MapMatrix ℂ η).charpoly
                = (PC * (QC * sl3MapMatrix ℂ η)).charpoly := by
                  rw [← Matrix.mul_assoc, hPQC, Matrix.one_mul]
              _ = ((QC * sl3MapMatrix ℂ η) * PC).charpoly :=
                  Matrix.charpoly_mul_comm PC (QC * sl3MapMatrix ℂ η)
              _ = (Matrix.diagonal ![(ρ₁ : ℂ), ρ₂, star ρ₂]).charpoly := by rw [hdiag_η]
          rw [h1, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
          simp [Matrix.sub_apply, Matrix.scalar_apply, Fin.isValue]
        obtain ⟨hη_tr, hη_pm, hη_det⟩ :=
          cubic_vieta_complex ((sl3MapMatrix_charpoly ℂ η).symm.trans hchar_η)
        exact ⟨ρ₁, ρ₂, hηv1R, hηv2C, hη_det, hη_tr.symm, hη_pm.symm⟩
      choose ρ1_fn ρ2_fn hρ1_eig hρ2_eig hρ_det hρ_tr hρ_pm using
        fun η : Δ => heig_diag η.1 η.2
      have hρ1_mul : ∀ η₁ η₂ : Δ, ρ1_fn (η₁ * η₂) = ρ1_fn η₁ * ρ1_fn η₂ := by
        intro η₁ η₂
        have h1 : (ρ1_fn (η₁ * η₂)) • v₁ = (ρ1_fn η₁ * ρ1_fn η₂) • v₁ := by
          calc (ρ1_fn (η₁ * η₂)) • v₁
              = (sl3MapMatrix ℝ (η₁ * η₂).1).mulVec v₁ := (hρ1_eig (η₁ * η₂)).symm
            _ = (sl3MapMatrix ℝ η₁.1).mulVec ((sl3MapMatrix ℝ η₂.1).mulVec v₁) := by
                rw [Subgroup.coe_mul, sl3MapMatrix_mul, Matrix.mulVec_mulVec]
            _ = (sl3MapMatrix ℝ η₁.1).mulVec (ρ1_fn η₂ • v₁) := by rw [hρ1_eig η₂]
            _ = (ρ1_fn η₁ * ρ1_fn η₂) • v₁ := by
                rw [Matrix.mulVec_smul, hρ1_eig η₁, smul_smul, mul_comm]
        exact smul_left_injective ℝ hv1_ne h1
      have hρ1_one : ρ1_fn 1 = 1 := by
        have h1 : (ρ1_fn 1) • v₁ = (1 : ℝ) • v₁ := by
          rw [← hρ1_eig 1]; change (sl3MapMatrix ℝ 1).mulVec v₁ = _
          rw [sl3MapMatrix_one]; simp
        exact smul_left_injective ℝ hv1_ne h1
      have hρ1_ne : ∀ η : Δ, ρ1_fn η ≠ 0 := by
        intro η h0
        have h1 := hρ1_mul η η⁻¹
        rw [mul_inv_cancel, hρ1_one, h0, zero_mul] at h1
        norm_num at h1
      have hρ1_inj : Function.Injective ρ1_fn := by
        intro η₁ η₂ h12
        by_contra hne
        set η := η₁ * η₂⁻¹
        have hη1 : η.1 ≠ 1 := fun h => hne (mul_inv_eq_one.mp (Subtype.ext h))
        have hρ1_eq1 : ρ1_fn η = 1 := by
          have h1 := hρ1_mul η η₂
          rw [inv_mul_cancel_right, h12] at h1
          exact mul_right_cancel₀ (hρ1_ne η₂) (by rw [one_mul]; exact h1.symm)
        have hroot1 : (sl3MapMatrix ℚ η.1).charpoly.eval 1 = 0 := by
          have hval : (sl3MapMatrix ℚ η.1).charpoly.eval 1 =
              1 - (η.1.1.trace : ℚ) + (principalMinors η.1 : ℚ) - 1 := by
            rw [sl3MapMatrix_charpoly ℚ η.1]; simp
          have hC0 : (((sl3MapMatrix ℚ η.1).charpoly.eval 1 : ℚ) : ℂ) = 0 := by
            rw [hval]
            have h1 := hρ_tr η
            have h2 := hρ_pm η
            have h3 := hρ_det η
            rw [hρ1_eq1] at h1 h2 h3
            push_cast
            rw [h1, h2]
            push_cast at h3 ⊢
            linear_combination h3
          exact_mod_cast hC0
        have hirr_η := hred_ex η.1 η.2 hη1
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
        rcases hirr_η.isUnit_or_isUnit hq with hu1 | hu2
        · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
          rw [Polynomial.natDegree_X_sub_C] at this; omega
        · have hdeg3 : (sl3MapMatrix ℚ η.1).charpoly.natDegree = 3 := by
            rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          have h1 := congrArg Polynomial.natDegree hq
          rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hu2.ne_zero,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1
          omega
      let f : ℤ × ℤ →+ ℝ :=
        { toFun := fun p => Real.log |ρ1_fn (eΔ.symm (Multiplicative.ofAdd p))|
          map_zero' := by simp [hρ1_one]
          map_add' := fun p q => by
            change Real.log |ρ1_fn (eΔ.symm (Multiplicative.ofAdd p * Multiplicative.ofAdd q))| = _
            rw [map_mul, hρ1_mul, abs_mul,
              Real.log_mul (abs_ne_zero.mpr (hρ1_ne _)) (abs_ne_zero.mpr (hρ1_ne _))] }
      apply not_finite_preimage_unit_ball f
      let box : Finset (ℤ × ℤ) := Finset.Icc (-7) 7 ×ˢ Finset.Icc (-7) 7
      have hsub : {p : ℤ × ℤ | |f p| ≤ 1} ⊆
          ⋃ ts ∈ (box : Set (ℤ × ℤ)),
            {p : ℤ × ℤ |
              let η := (eΔ.symm (Multiplicative.ofAdd p)).1
              η.1.trace = ts.1 ∧ principalMinors η = ts.2} := by
        intro p hp
        set η := eΔ.symm (Multiplicative.ofAdd p)
        have hfp : |Real.log (|ρ1_fn η|)| ≤ 1 := hp
        have hpos1 : 0 < |ρ1_fn η| := abs_pos.mpr (hρ1_ne η)
        have hle1 : |ρ1_fn η| ≤ Real.exp 1 := by
          rw [← Real.exp_log hpos1]; exact Real.exp_le_exp.mpr (abs_le.mp hfp).2
        have hge1 : Real.exp (-1) ≤ |ρ1_fn η| := by
          rw [← Real.exp_log hpos1]; exact Real.exp_le_exp.mpr (abs_le.mp hfp).1
        have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hnorm_prod : |ρ1_fn η| * ‖ρ2_fn η‖ ^ 2 = 1 := by
          have h1 := congrArg norm (hρ_det η)
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_one] at h1
          nlinarith
        have hnorm2_sq : ‖ρ2_fn η‖ ^ 2 ≤ 3 := by
          have h1 : ‖ρ2_fn η‖ ^ 2 = |ρ1_fn η|⁻¹ := eq_inv_of_mul_eq_one_right hnorm_prod
          rw [h1]
          have hexp_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
          have hle := inv_anti₀ (Real.exp_pos (-1)) hge1
          linarith
        have hnorm2 : ‖ρ2_fn η‖ ≤ 2 := by nlinarith [norm_nonneg (ρ2_fn η)]
        have htr_re : (η.1.1.trace : ℝ) = ρ1_fn η + 2 * (ρ2_fn η).re := by
          have h := congrArg Complex.re (hρ_tr η)
          simp only [Complex.intCast_re, Complex.add_re, Complex.ofReal_re, Complex.star_def,
            Complex.conj_re] at h
          linarith
        have hpm_re : (principalMinors η.1 : ℝ) =
            2 * ρ1_fn η * (ρ2_fn η).re + ‖ρ2_fn η‖ ^ 2 := by
          have h := congrArg Complex.re (hρ_pm η)
          simp only [Complex.intCast_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
          have hns : (ρ2_fn η).re * (ρ2_fn η).re + (ρ2_fn η).im * (ρ2_fn η).im = ‖ρ2_fn η‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          linarith
        have hre_le : |(ρ2_fn η).re| ≤ 2 := (Complex.abs_re_le_norm (ρ2_fn η)).trans hnorm2
        have htr_le : |(η.1.1.trace : ℝ)| ≤ 7 := by
          rw [htr_re]
          calc |ρ1_fn η + 2 * (ρ2_fn η).re|
              ≤ |ρ1_fn η| + |2 * (ρ2_fn η).re| := abs_add_le _ _
            _ = |ρ1_fn η| + 2 * |(ρ2_fn η).re| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ ≤ 3 + 2 * 2 := by linarith
            _ = 7 := by norm_num
        have hpm_le : |(principalMinors η.1 : ℝ)| ≤ 7 := by
          have hprod_bound : |ρ1_fn η| * ‖ρ2_fn η‖ ≤ 2 := by
            have hsq : (|ρ1_fn η| * ‖ρ2_fn η‖) ^ 2 = |ρ1_fn η| := by
              calc (|ρ1_fn η| * ‖ρ2_fn η‖) ^ 2 = |ρ1_fn η| * (|ρ1_fn η| * ‖ρ2_fn η‖ ^ 2) := by ring
                _ = |ρ1_fn η| := by rw [hnorm_prod, mul_one]
            nlinarith [abs_nonneg (ρ1_fn η), norm_nonneg (ρ2_fn η)]
          rw [hpm_re]
          calc |2 * ρ1_fn η * (ρ2_fn η).re + ‖ρ2_fn η‖ ^ 2|
              ≤ |2 * ρ1_fn η * (ρ2_fn η).re| + |‖ρ2_fn η‖ ^ 2| := abs_add_le _ _
            _ = 2 * (|ρ1_fn η| * |(ρ2_fn η).re|) + ‖ρ2_fn η‖ ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg (sq_nonneg ‖ρ2_fn η‖)]; ring
            _ ≤ 2 * (|ρ1_fn η| * ‖ρ2_fn η‖) + ‖ρ2_fn η‖ ^ 2 := by
                have := Complex.abs_re_le_norm (ρ2_fn η)
                nlinarith [abs_nonneg (ρ1_fn η)]
            _ ≤ 2 * 2 + 3 := by linarith
            _ = 7 := by norm_num
        have htr_int : |η.1.1.trace| ≤ 7 := by exact_mod_cast htr_le
        have hpm_int : |principalMinors η.1| ≤ 7 := by exact_mod_cast hpm_le
        refine Set.mem_iUnion₂.mpr ⟨(η.1.1.trace, principalMinors η.1), ?_, rfl, rfl⟩
        simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
        exact ⟨abs_le.mp htr_int, abs_le.mp hpm_int⟩
      refine Set.Finite.subset ?_ hsub
      refine (box.finite_toSet).biUnion fun ts _ => ?_
      let poly : Polynomial ℝ := X ^ 3 - C (ts.1 : ℝ) * X ^ 2 + C (ts.2 : ℝ) * X - 1
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have hcoeff : poly.coeff 3 = 1 := by
          simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
          norm_num
        rw [h0, Polynomial.coeff_zero] at hcoeff
        exact zero_ne_one hcoeff
      let mapRoot : ℤ × ℤ → ℝ := fun p => ρ1_fn (eΔ.symm (Multiplicative.ofAdd p))
      have hmap_inj : Function.Injective mapRoot :=
        hρ1_inj.comp (eΔ.symm.injective.comp Multiplicative.ofAdd.injective)
      refine Set.Finite.of_finite_image ?_ hmap_inj.injOn
      refine (poly.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨p, ⟨ht, hs⟩, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot.def]
      set η := eΔ.symm (Multiplicative.ofAdd p)
      have hC0 : ((poly.eval (ρ1_fn η) : ℝ) : ℂ) = 0 := by
        have h1 := hρ_tr η
        have h2 := hρ_pm η
        have h3 := hρ_det η
        rw [ht] at h1; rw [hs] at h2
        simp only [poly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        push_cast
        rw [h1, h2]
        linear_combination h3
      exact_mod_cast hC0
    refine ⟨hirr, hdisc_pos, fun μ₁ μ₂ hμ₁ hμ₂ habs => ?_⟩
    by_contra hne
    have hneg : μ₂ = -μ₁ := by
      rcases abs_eq_abs.mp habs with h | h
      · exact (hne h).elim
      · linarith
    have hμ₁_ne0 : μ₁ ≠ 0 := by
      intro h0; rw [h0, neg_zero] at hneg; exact hne (h0.trans hneg.symm)
    have hpR := sl3MapMatrix_charpoly ℝ γ
    have he1 : μ₁ ^ 3 - (γ.1.trace : ℝ) * μ₁ ^ 2 + (principalMinors γ : ℝ) * μ₁ - 1 = 0 := by
      rw [hpR] at hμ₁; simpa using hμ₁
    have he2 : (-μ₁) ^ 3 - (γ.1.trace : ℝ) * (-μ₁) ^ 2 +
        (principalMinors γ : ℝ) * (-μ₁) - 1 = 0 := by
      rw [hpR, hneg] at hμ₂; simpa using hμ₂
    have hsum : (γ.1.trace : ℝ) * μ₁ ^ 2 = -1 := by linarith
    have hdiff : (principalMinors γ : ℝ) = -μ₁ ^ 2 := by
      have : 2 * μ₁ * (μ₁ ^ 2 + (principalMinors γ : ℝ)) = 0 := by linarith
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hμ₁_ne0)
      linarith
    have hts : (γ.1.trace : ℚ) * (principalMinors γ : ℚ) = 1 := by
      have hR : (γ.1.trace : ℝ) * (principalMinors γ : ℝ) = 1 := by
        rw [hdiff]; linarith
      exact_mod_cast hR
    have hroot_t : (sl3MapMatrix ℚ γ).charpoly.eval (γ.1.trace : ℚ) = 0 := by
      rw [sl3MapMatrix_charpoly ℚ γ]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      have : (γ.1.trace : ℚ) ^ 3 - (γ.1.trace : ℚ) * (γ.1.trace : ℚ) ^ 2 +
          (principalMinors γ : ℚ) * (γ.1.trace : ℚ) - 1 =
          (γ.1.trace : ℚ) * (principalMinors γ : ℚ) - 1 := by ring
      rw [this, hts, sub_self]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_t
    rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [Polynomial.natDegree_X_sub_C] at this; omega
    · have hdeg3 : (sl3MapMatrix ℚ γ).charpoly.natDegree = 3 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have h1 := congrArg Polynomial.natDegree hq
      rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hu2.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1
      omega

end Z2Z.Dichotomy
