module

public import Collision
public import Order.Kappa.Geom.Statement

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The `SL₂(ℂ)` Frobenius-trace ceiling and trace-clique bound

This file proves the three Frobenius-extremal theorems in `SL₂(ℂ)` on the definitions of `Order.Kappa.Geom.Statement`:

* `KappaGeom.Proved.sl2C_frobenius_extremal_trace`: for any subgroup `G ≤ SL₂(ℂ)` and nonempty
  finite subsets `A, B ⊆ G`, maximizing `frobNormSq` over `A * B` produces a product `g₀ ∈ A * B`
  whose representation ratios `a₁ * a₂⁻¹` are all `1`, `-1`, or have `‖trace (a₁ * a₂⁻¹)‖ < 2`.
* `KappaGeom.Proved.collisionCapacity_le_traceCliqueNumber`: whenever `-1 ∉ G`,
  `collisionCapacity G ≤ traceCliqueNumber G`.
* `KappaGeom.Proved.diffuse_of_two_le_norm_trace`: if `-1 ∉ G` and every `g ∈ G \ {1}` satisfies
  `2 ≤ ‖trace g‖`, then `G` is diffuse.

The core algebraic step uses the `SL₂(ℂ)` Cayley–Hamilton identity `h + h⁻¹ = (trace h) • I`
together with the Frobenius parallelogram law:
`‖trace h‖^2 * ‖g‖_F^2 + ‖(h - h⁻¹) g‖_F^2 = 2 ‖h g‖_F^2 + 2 ‖h⁻¹ g‖_F^2`.
-/

@[expose] public section

namespace KappaGeom.Proved

open Collision Finset
open scoped Pointwise

/-! ### Cayley–Hamilton and Frobenius parallelogram in `SL₂(ℂ)` -/

/-- Every matrix in `SL₂(ℂ)` has strictly positive squared Frobenius norm. -/
lemma frobNormSq_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : 0 < frobNormSq g := by
  have hnonneg : 0 ≤ frobNormSq g := by
    unfold frobNormSq
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exfalso
    have hall : ∀ i j : Fin 2, g.1 i j = 0 := by
      unfold frobNormSq at hzero
      intro i j
      have hi : ∑ j' : Fin 2, ‖g.1 i j'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp hzero.symm i (Finset.mem_univ i)
      have hij : ‖g.1 i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    simp [hall] at hdet
  · exact hpos

/-- For `h ∈ SL₂(ℂ)`, Cayley–Hamilton gives `h + h⁻¹ = (trace h) • 1`. -/
lemma sl2C_add_inv_eq_trace_smul (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    h.1 + (h⁻¹).1 = Matrix.trace h.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag]
  ring

/-- Entrywise complex parallelogram law. -/
lemma complex_parallelogram (x y : ℂ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- **Frobenius parallelogram identity in `SL₂(ℂ)`**: for any `h, g ∈ SL₂(ℂ)`,
`‖trace h‖^2 * frobNormSq g + ‖(h - h⁻¹) g‖_F^2 =`
`2 * frobNormSq (h * g) + 2 * frobNormSq (h⁻¹ * g)`. -/
lemma frobNormSq_parallelogram (h g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ‖Matrix.trace h.1‖ ^ 2 * frobNormSq g +
      ∑ i : Fin 2, ∑ j : Fin 2, ‖((h * g).1 - (h⁻¹ * g).1) i j‖ ^ 2 =
    2 * frobNormSq (h * g) + 2 * frobNormSq (h⁻¹ * g) := by
  have hsum_mat : (h * g).1 + (h⁻¹ * g).1 = Matrix.trace h.1 • g.1 := by
    calc
      (h * g).1 + (h⁻¹ * g).1 = h.1 * g.1 + (h⁻¹).1 * g.1 := by
        simp [Matrix.SpecialLinearGroup.coe_mul]
      _ = (h.1 + (h⁻¹).1) * g.1 := (Matrix.add_mul _ _ _).symm
      _ = (Matrix.trace h.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * g.1 := by
        rw [sl2C_add_inv_eq_trace_smul h]
      _ = Matrix.trace h.1 • g.1 := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ i j : Fin 2,
      ‖Matrix.trace h.1‖ ^ 2 * ‖g.1 i j‖ ^ 2 + ‖((h * g).1 - (h⁻¹ * g).1) i j‖ ^ 2 =
      2 * ‖(h * g).1 i j‖ ^ 2 + 2 * ‖(h⁻¹ * g).1 i j‖ ^ 2 := by
    intro i j
    have hadd : (h * g).1 i j + (h⁻¹ * g).1 i j = Matrix.trace h.1 * g.1 i j := by
      have := congrFun (congrFun hsum_mat i) j
      simpa using this
    have hnorm : ‖(h * g).1 i j + (h⁻¹ * g).1 i j‖ ^ 2 =
        ‖Matrix.trace h.1‖ ^ 2 * ‖g.1 i j‖ ^ 2 := by
      rw [hadd, Complex.norm_mul, mul_pow]
    have hpar := complex_parallelogram ((h * g).1 i j) ((h⁻¹ * g).1 i j)
    rw [hnorm] at hpar
    simpa [Matrix.sub_apply] using hpar
  unfold frobNormSq
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linarith [hentry i j]

/-- **Core Frobenius-extremal dichotomy in `SL₂(ℂ)`**: if `h ∈ SL₂(ℂ)` does not increase
`frobNormSq g` under either `h * g` or `h⁻¹ * g`, then `h = 1`, `h = -1`, or `‖trace h‖ < 2`. -/
lemma sl2C_extremal_dichotomy (h g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h1 : frobNormSq (h * g) ≤ frobNormSq g)
    (h2 : frobNormSq (h⁻¹ * g) ≤ frobNormSq g) :
    h = 1 ∨ h.1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∨ ‖Matrix.trace h.1‖ < 2 := by
  by_cases hlt : ‖Matrix.trace h.1‖ < 2
  · exact Or.inr (Or.inr hlt)
  push Not at hlt
  have hpos : 0 < frobNormSq g := frobNormSq_pos g
  have hpar := frobNormSq_parallelogram h g
  set diffSq : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖((h * g).1 - (h⁻¹ * g).1) i j‖ ^ 2
  have hdiff_nonneg : 0 ≤ diffSq :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have htr_sq : (4 : ℝ) ≤ ‖Matrix.trace h.1‖ ^ 2 := by nlinarith
  have hdiff_zero : diffSq = 0 := by nlinarith
  -- Every entry of `(h * g).1 - (h⁻¹ * g).1` vanishes, so `h * g = h⁻¹ * g`, hence `h = h⁻¹`.
  have hmat_eq : (h * g).1 = (h⁻¹ * g).1 := by
    ext i j
    have hi : ∑ j' : Fin 2, ‖((h * g).1 - (h⁻¹ * g).1) i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp hdiff_zero i (Finset.mem_univ i)
    have hij : ‖((h * g).1 - (h⁻¹ * g).1) i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hsub : ((h * g).1 - (h⁻¹ * g).1) i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    exact sub_eq_zero.mp hsub
  have hhg : h * g = h⁻¹ * g := Subtype.ext hmat_eq
  have hh_inv : h = h⁻¹ := mul_right_cancel hhg
  -- From `h + h⁻¹ = (trace h) • 1` and `h = h⁻¹`, `h` is a scalar matrix `c • 1` with `c ^ 2 = 1`.
  have hadd := sl2C_add_inv_eq_trace_smul h
  rw [← hh_inv] at hadd
  set c : ℂ := Matrix.trace h.1 / 2
  have hh_scalar : h.1 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have hij := congrFun (congrFun hadd i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    change h.1 i j = Matrix.trace h.1 / 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    linear_combination hij / 2
  have hdet := h.2
  rw [hh_scalar, Matrix.det_fin_two] at hdet
  simp only [Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_eq_mul, mul_one, mul_zero, sub_zero] at hdet
  have hc_cases : c = 1 ∨ c = -1 := by
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hfac with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
  rcases hc_cases with hc1 | hc2
  · left
    apply Subtype.ext
    simpa [hc1] using hh_scalar
  · right; left
    simpa [hc2] using hh_scalar

/-! ### Headline theorems for `SL₂(ℂ)` -/

open scoped Classical in
/-- **Frobenius-trace extremal lemma in `SL₂(ℂ)`**: for any subgroup `G ≤ SL₂(ℂ)` and finite
nonempty subsets `A, B ⊆ G`, some product `g₀ ∈ A * B` satisfies that every ratio `a₁ * a₂⁻¹` of
two representations `a₁ * b₁ = a₂ * b₂ = g₀` is either `1`, `-1`, or has `‖trace (a₁ * a₂⁻¹)‖ < 2`.
-/
theorem sl2C_frobenius_extremal_trace
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ g₀ ∈ A * B, ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
      a₁ * b₁ = g₀ → a₂ * b₂ = g₀ →
      a₁ = a₂ ∨
      ((a₁ * a₂⁻¹ : G).1.1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
      ‖Matrix.trace (a₁ * a₂⁻¹ : G).1.1‖ < 2 := by
  classical
  have hAB : (A * B).Nonempty := hA.mul hB
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    Finset.exists_max_image (A * B) (fun g : G ↦ frobNormSq g.1) hAB
  refine ⟨g₀, hg₀_mem, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2 ↦ ?_⟩
  have hle1 : frobNormSq ((a₁ * a₂⁻¹ : G).1 * g₀.1) ≤ frobNormSq g₀.1 := by
    have heq : (a₁ * a₂⁻¹ : G) * g₀ = a₁ * b₂ := by
      rw [← h2]; group
    have hmem : a₁ * b₂ ∈ A * B := Finset.mul_mem_mul ha₁ hb₂
    have hval : ((a₁ * a₂⁻¹ : G).1 * g₀.1) = (a₁ * b₂ : G).1 := by
      simpa using congrArg Subtype.val heq
    rw [hval]
    exact hg₀_max (a₁ * b₂) hmem
  have hle2 : frobNormSq (((a₁ * a₂⁻¹ : G).1)⁻¹ * g₀.1) ≤ frobNormSq g₀.1 := by
    have heq : (a₁ * a₂⁻¹ : G)⁻¹ * g₀ = a₂ * b₁ := by
      rw [← h1]; group
    have hmem : a₂ * b₁ ∈ A * B := Finset.mul_mem_mul ha₂ hb₁
    have hval : (((a₁ * a₂⁻¹ : G).1)⁻¹ * g₀.1) = (a₂ * b₁ : G).1 := by
      simpa using congrArg Subtype.val heq
    rw [hval]
    exact hg₀_max (a₂ * b₁) hmem
  rcases sl2C_extremal_dichotomy (a₁ * a₂⁻¹ : G).1 g₀.1 hle1 hle2 with h1' | h2' | h3'
  · left
    have hsub : (a₁ * a₂⁻¹ : G) = 1 := Subtype.ext h1'
    exact mul_inv_eq_one.mp hsub
  · exact Or.inr (Or.inl h2')
  · exact Or.inr (Or.inr h3')

/-- **Trace-clique capacity ceiling**: for every subgroup `G ≤ SL₂(ℂ)` not containing `-I` (in
particular, every torsion-free subgroup of `SL₂(ℂ)`), `collisionCapacity G ≤ traceCliqueNumber G`.
-/
theorem collisionCapacity_le_traceCliqueNumber
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hneg : ∀ g : G, g.1.1 ≠ -(1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    Collision.collisionCapacity G ≤ traceCliqueNumber G := by
  classical
  refine sSup_le ?_
  rintro _ ⟨k, rfl, hk⟩
  obtain ⟨A, B, hA, hB, hmult⟩ := m2_ne_top_iff.mp hk
  obtain ⟨g₀, hg₀, hratio⟩ := sl2C_frobenius_extremal_trace G hA hB
  let S : Finset G := A.filter fun a ↦ ∃ b ∈ B, a * b = g₀
  have hclique : IsSubTwoTraceClique G S := by
    intro u hu v hv huv
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    obtain ⟨bu, hbu, hbu_eq⟩ := hu'.2
    obtain ⟨bv, hbv, hbv_eq⟩ := hv'.2
    rcases hratio u hu'.1 bu hbu v hv'.1 bv hbv hbu_eq hbv_eq with heq | hneg' | hlt
    · exact (huv heq).elim
    · exact (hneg (u * v⁻¹) hneg').elim
    · exact hlt
  have hcard_eq : repCount A B g₀ ≤ S.card := by
    rw [repCount_eq_card_filter]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.1, b, hp.1.2, hp.2⟩)
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hfeq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      dsimp only at hfeq
      have hb_eq : b₁ = b₂ := mul_left_cancel (hfeq ▸ hp₁.2.trans hp₂.2.symm)
      exact Prod.ext hfeq hb_eq
  have hk_le : k ≤ S.card := (hmult g₀ (by convert hg₀)).trans hcard_eq
  exact (Nat.cast_le.mpr hk_le).trans (le_sSup ⟨S, hclique, rfl⟩)

/-- **Sharp complex-trace diffuseness criterion**: if `G ≤ SL₂(ℂ)` does not contain `-I` and every
nontrivial element satisfies `2 ≤ ‖trace g‖`, then `G` is diffuse (hence satisfies `UniqueProds`
and `collisionCapacity G = 1`), strictly sharpening Bowditch's systole criterion. -/
theorem diffuse_of_two_le_norm_trace
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hneg : ∀ g : G, g.1.1 ≠ -(1 : Matrix (Fin 2) (Fin 2) ℂ))
    (htr : ∀ g : G, g ≠ 1 → 2 ≤ ‖Matrix.trace g.1.1‖) :
    Collision.Diffuse G := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ := Finset.exists_max_image A (fun g : G ↦ frobNormSq g.1) hA
  refine ⟨g₀, isExtremal_iff.mpr ⟨hg₀_mem, fun h h1 h2 ↦ ?_⟩⟩
  have hle1 : frobNormSq (h.1 * g₀.1) ≤ frobNormSq g₀.1 := by
    have := hg₀_max (h * g₀) h1
    simpa using this
  have hle2 : frobNormSq ((h.1)⁻¹ * g₀.1) ≤ frobNormSq g₀.1 := by
    have := hg₀_max (h⁻¹ * g₀) h2
    simpa using this
  rcases sl2C_extremal_dichotomy h.1 g₀.1 hle1 hle2 with h1' | h2' | h3'
  · exact Subtype.ext h1'
  · exact (hneg h h2').elim
  · by_contra hne
    have hge := htr h hne
    linarith

end KappaGeom.Proved
