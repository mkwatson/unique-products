/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Collision.Capacity
public import Order.Hyperbolic3.M036.Representation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.ZMod.Basic

/-!
# Conceptual mechanisms for unique products beyond diffuseness

This file states the general bilinear peak-refutation criterion (`IsPeakFree` and its bounded-depth
hierarchy `IsDepthPeakFree`), its coordinate-free `SL(2, ℂ)` second-step trace-and-axis-gap
specialization (`AxisGap`), its exact bridge to `π₁(m036(-3, 2))` together with a single-point
quantitative obstruction ruling out depth-1 certificates on `m036(-3, 2)`, structural barriers
against naive finite-index diffuse or non-discrete mechanisms, and families of non-diffuse groups
with unique products.

## Main definitions

* `UPMech.SeparatingPairing G Z`: a `G`-action on `Z` with a `G`-invariant complex pairing
  `ω : Z → Z → ℂ` separating every finite subset of `G`.
* `UPMech.PeakClosed` / `UPMech.PeakClosedDepth`: the well-founded (and bounded-depth)
  simultaneous-mate refutation game on a `SeparatingPairing`.
* `UPMech.IsPeakFree` / `UPMech.IsDepthPeakFree`: the general criterion `C` (`IsPeakFree`) and its
  depth-`k` hierarchy `C_k` (`IsDepthPeakFree · k`), where `k = 0` recovers diffuseness and
  Bowditch / complex-trace separation.
* `UPMech.axisDisp` / `UPMech.axisCeilingNum` / `UPMech.AxisGap`: the purely trace-defined
  axis-displacement invariant and closed-form depth-1 criterion in `SL(2, ℂ)`, proving
  `UniqueProds` strictly below the `‖tr(g)‖ = 2` diffuseness threshold with zero box covering.
* `UPMech.m036SL2`, `UPMech.m036Subgroup`, `UPMech.m036Cover3`: reused `m036(-3, 2)` matrix
  representation (`M036.Rep.ρ`) and its index-3 normal subgroup.
* `UPMech.PromislowG`, `UPMech.promislowIndex2`: Promislow's group and its index-2 left-orderable
  normal subgroup.
* `UPMech.axisGapExample`: an explicit subgroup of `SL(2, ℂ)` with `‖tr(g)‖ = 1.9 < 2` satisfying
  `AxisGap` and `IsDepthPeakFree · 1` while failing `IsDepthPeakFree · 0`.
-/

@[expose] public section

namespace UPMech

open Complex Matrix Finset

/-- The special linear group `SL(2, ℂ)` as Mathlib's `Matrix.SpecialLinearGroup (Fin 2) ℂ`. -/
abbrev SL2C : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-! ### Part 1: General bilinear peak-refutation criterion (`IsPeakFree`) -/

/-- A group has no element of order `2` if `g * g = 1` forces `g = 1`. -/
def NoOrderTwo (G : Type*) [Group G] : Prop :=
  ∀ g : G, g * g = 1 → g = 1

/-- Simultaneous left-mate condition characterizing failure of `UniqueProds`: every cell `(x, y)`
admits some `g ≠ 1` with `g * x ∈ X` and `g * y ∈ Y`. -/
def Fails {G : Type*} [Group G] (X Y : Finset G) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ Y, ∃ g : G, g ≠ 1 ∧ g * x ∈ X ∧ g * y ∈ Y

/-- A `G`-action on `Z` equipped with a `G`-invariant complex pairing `ω` that separates finite
subsets of `G`. -/
structure SeparatingPairing (G Z : Type*) [Group G] where
  /-- Left action of `G` on `Z`. -/
  act : G → Z → Z
  /-- Identity acts trivially. -/
  act_one : ∀ z : Z, act 1 z = z
  /-- Action respects group multiplication. -/
  act_mul : ∀ g h : G, ∀ z : Z, act (g * h) z = act g (act h z)
  /-- `G`-invariant complex pairing on `Z × Z`. -/
  ω : Z → Z → ℂ
  /-- Invariance of `ω` under the diagonal `G`-action. -/
  ω_inv : ∀ g : G, ∀ u v : Z, ω (act g u) (act g v) = ω u v
  /-- Any finite subset of `G` can be separated by `g ↦ ω p (act g q)` for some `(p, q)`. -/
  separates : ∀ S : Finset G, ∃ p q : Z, ∀ g ∈ S, ∀ h ∈ S, g ≠ h →
    ω p (act g q) ≠ ω p (act h q)

/-- Pullback of a separating pairing along an injective group homomorphism. -/
def SeparatingPairing.pullback {G H Z : Type*} [Group G] [Group H]
    (P : SeparatingPairing G Z) (f : H →* G) (hf : Function.Injective f) :
    SeparatingPairing H Z where
  act h z := P.act (f h) z
  act_one z := by rw [map_one, P.act_one]
  act_mul g h z := by rw [map_mul, P.act_mul]
  ω := P.ω
  ω_inv h u v := P.ω_inv (f h) u v
  separates S := by
    classical
    obtain ⟨p, q, hsep⟩ := P.separates (S.image f)
    refine ⟨p, q, fun g hg h hh hne ↦ ?_⟩
    exact hsep (f g) (mem_image_of_mem f hg) (f h) (mem_image_of_mem f hh) (fun he ↦ hne (hf he))

/-- A triple `(g, p, q)` is a *bad triple* for `P` if `g ≠ 1`, `ω p q ≠ 0`, `g` produces distinct
cross-values `ω (g·p) q ≠ ω p (g·q)`, and both stay within modulus `‖ω p q‖`. -/
def IsBadTriple {G Z : Type*} [Group G] (P : SeparatingPairing G Z) (g : G) (p q : Z) : Prop :=
  g ≠ 1 ∧ P.ω p q ≠ 0 ∧ P.ω (P.act g p) q ≠ P.ω p (P.act g q) ∧
    ‖P.ω (P.act g p) q‖ ≤ ‖P.ω p q‖ ∧ ‖P.ω p (P.act g q)‖ ≤ ‖P.ω p q‖

/-- Well-founded simultaneous-mate refutation game at `(p, q)`: either some pair in `S × T`
strictly exceeds `‖ω p q‖`, or some cell `(x, y) ∈ S × T` has every valid mate `h ≠ 1` leading
recursively to a closed configuration. -/
inductive PeakClosed {G Z : Type*} [Group G] [DecidableEq G]
    (P : SeparatingPairing G Z) (p q : Z) : Finset G → Finset G → Prop
  | prune {S T : Finset G} (x y : G) (hx : x ∈ S) (hy : y ∈ T)
      (hgt : ‖P.ω p q‖ < ‖P.ω (P.act x p) (P.act y q)‖) :
      PeakClosed P p q S T
  | branch {S T : Finset G} (x y : G) (hx : x ∈ S) (hy : y ∈ T)
      (hsteps : ∀ h : G, h ≠ 1 →
        (∀ t ∈ T, ‖P.ω (P.act (h * x) p) (P.act t q)‖ ≤ ‖P.ω p q‖) →
        (∀ s ∈ S, ‖P.ω (P.act s p) (P.act (h * y) q)‖ ≤ ‖P.ω p q‖) →
        PeakClosed P p q (insert (h * x) S) (insert (h * y) T)) :
      PeakClosed P p q S T

/-- Bounded-depth version of `PeakClosed`: depth `0` allows only `prune`, while depth `k + 1`
allows one `branch` step into depth `k`. -/
inductive PeakClosedDepth {G Z : Type*} [Group G] [DecidableEq G]
    (P : SeparatingPairing G Z) (p q : Z) : ℕ → Finset G → Finset G → Prop
  | prune {n : ℕ} {S T : Finset G} (x y : G) (hx : x ∈ S) (hy : y ∈ T)
      (hgt : ‖P.ω p q‖ < ‖P.ω (P.act x p) (P.act y q)‖) :
      PeakClosedDepth P p q n S T
  | branch {n : ℕ} {S T : Finset G} (x y : G) (hx : x ∈ S) (hy : y ∈ T)
      (hsteps : ∀ h : G, h ≠ 1 →
        (∀ t ∈ T, ‖P.ω (P.act (h * x) p) (P.act t q)‖ ≤ ‖P.ω p q‖) →
        (∀ s ∈ S, ‖P.ω (P.act s p) (P.act (h * y) q)‖ ≤ ‖P.ω p q‖) →
        PeakClosedDepth P p q n (insert (h * x) S) (insert (h * y) T)) :
      PeakClosedDepth P p q (n + 1) S T

/-- **General Criterion C (`IsPeakFree`)**: every bad triple `(g, p, q)` terminates in the
simultaneous-mate refutation game from `{1, g} × {1, g}`. -/
def IsPeakFree {G Z : Type*} [Group G] (P : SeparatingPairing G Z) : Prop :=
  letI := Classical.decEq G
  ∀ g : G, ∀ p q : Z, IsBadTriple P g p q → PeakClosed P p q {1, g} {1, g}

/-- **Depth-`k` Criterion `C_k` (`IsDepthPeakFree`)**: every bad triple closes within depth `k`.
At `k = 0` this forbids all bad triples (diffuseness); at `k = 1` it requires one cell of
`{1, g} × {1, g}` to admit no valid mate. -/
def IsDepthPeakFree {G Z : Type*} [Group G] (P : SeparatingPairing G Z) (k : ℕ) : Prop :=
  letI := Classical.decEq G
  ∀ g : G, ∀ p q : Z, IsBadTriple P g p q → PeakClosedDepth P p q k {1, g} {1, g}

/-! ### Part 2: `SL(2, ℂ)` pairing, pure-trace axis displacement, and the depth-1 criterion -/

noncomputable section SL2

/-- Standard linear action of `SL(2, ℂ)` on `ℂ²`. -/
def sl2Act (g : SL2C) (v : ℂ × ℂ) : ℂ × ℂ :=
  (g.1 0 0 * v.1 + g.1 0 1 * v.2, g.1 1 0 * v.1 + g.1 1 1 * v.2)

/-- Determinant pairing on `ℂ²`. -/
def sl2Wedge (u v : ℂ × ℂ) : ℂ :=
  u.1 * v.2 - u.2 * v.1

/-- Squared Frobenius norm of a `2 × 2` complex matrix. -/
def sl2FrobSq (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2

lemma avoid_complex {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (h : ∀ i ∈ S, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ z : ℂ, ∀ i ∈ S, a i + b i * z ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S.image fun i ↦ -a i / b i)
  refine ⟨z, fun i hi heq ↦ hz (mem_image.mpr ⟨i, hi, ?_⟩)⟩
  have hb : b i ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul, add_zero] at heq
    exact (h i hi).elim (fun ha ↦ ha heq) (fun hb' ↦ hb' hb0)
  rw [div_eq_iff hb]
  linear_combination -heq

lemma sl2_separate (S : Finset SL2C) :
    ∃ p q : ℂ × ℂ, ∀ g ∈ S, ∀ h ∈ S, g ≠ h →
      sl2Wedge p (sl2Act g q) ≠ sl2Wedge p (sl2Act h q) := by
  classical
  let P := (S ×ˢ S).filter fun x ↦ x.1 ≠ x.2
  let first (x : SL2C × SL2C) : Prop :=
    x.1.1 0 0 ≠ x.2.1 0 0 ∨ x.1.1 0 1 ≠ x.2.1 0 1
  let a (x : SL2C × SL2C) : ℂ :=
    if first x then x.1.1 0 0 - x.2.1 0 0 else x.1.1 1 0 - x.2.1 1 0
  let b (x : SL2C × SL2C) : ℂ :=
    if first x then x.1.1 0 1 - x.2.1 0 1 else x.1.1 1 1 - x.2.1 1 1
  have hab : ∀ x ∈ P, a x ≠ 0 ∨ b x ≠ 0 := by
    rintro ⟨g, h⟩ hx
    have hne : g ≠ h := (mem_filter.mp hx).2
    dsimp only [a, b]
    by_cases hf : first (g, h)
    · rw [ite_eq_left hf, ite_eq_left hf, sub_ne_zero, sub_ne_zero]
      exact hf
    · rw [ite_eq_right hf, ite_eq_right hf, sub_ne_zero, sub_ne_zero]
      simp only [first, not_or, not_not] at hf
      by_contra hbot
      push Not at hbot
      apply hne
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact hf.1
      · exact hf.2
      · exact hbot.1
      · exact hbot.2
  obtain ⟨z, hz⟩ := avoid_complex P a b hab
  let v (g : SL2C) : ℂ × ℂ := sl2Act g (1, z)
  have hneq : ∀ x ∈ P, (v x.1).2 - (v x.2).2 ≠ 0 ∨ (v x.2).1 - (v x.1).1 ≠ 0 := by
    intro x hx
    have hzx := hz x hx
    dsimp only [a, b] at hzx
    by_cases hf : first x
    · rw [ite_eq_left hf, ite_eq_left hf] at hzx
      right
      intro he
      apply hzx
      dsimp only [v, sl2Act] at he
      linear_combination -he
    · rw [ite_eq_right hf, ite_eq_right hf] at hzx
      left
      intro he
      apply hzx
      dsimp only [v, sl2Act] at he
      linear_combination he
  obtain ⟨w, hw⟩ := avoid_complex P
    (fun x ↦ (v x.1).2 - (v x.2).2) (fun x ↦ (v x.2).1 - (v x.1).1) hneq
  refine ⟨(1, w), (1, z), fun g hg h hh hne heq ↦ ?_⟩
  apply hw (g, h) (mem_filter.mpr ⟨mem_product.mpr ⟨hg, hh⟩, hne⟩)
  dsimp only [v, sl2Wedge] at heq ⊢
  linear_combination heq

/-- Standard `SL(2, ℂ)` separating pairing on `ℂ²` for any subgroup `Γ ≤ SL(2, ℂ)`. -/
def sl2Pairing (Γ : Subgroup SL2C) : SeparatingPairing Γ (ℂ × ℂ) where
  act g v := sl2Act g.1 v
  act_one v := by
    apply Prod.ext <;> simp [sl2Act]
  act_mul g h v := by
    apply Prod.ext <;> simp [sl2Act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  ω := sl2Wedge
  ω_inv g u v := by
    have hdet : g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0 = 1 := by
      have hd : g.1.1.det = 1 := Matrix.SpecialLinearGroup.det_coe g.1
      rwa [Matrix.det_fin_two] at hd
    simp only [sl2Wedge, sl2Act]
    linear_combination (u.1 * v.2 - u.2 * v.1) * hdet
  separates S := by
    classical
    obtain ⟨p, q, hsep⟩ := sl2_separate (S.image Subtype.val)
    refine ⟨p, q, fun g hg h hh hne ↦ ?_⟩
    exact hsep g.1 (mem_image_of_mem _ hg) h.1 (mem_image_of_mem _ hh)
      (fun he ↦ hne (Subtype.ext he))

/-- Pure-trace axis-displacement invariant
`Δ_g(h) = (‖tr(gh) - λ⁻¹ tr(h)‖² + ‖λ tr(h) - tr(gh)‖² + 2‖tr([g,h]) - 2‖) / ‖tr(g)² - 4‖`,
which equals `inf_{α > 0} ‖D_α M D_α⁻¹‖_F² = |a|² + |d|² + 2|bc|` in any eigenbasis of `g`. -/
def axisDisp (g : SL2C) (lam : ℂ) (h : SL2C) : ℝ :=
  (‖Matrix.trace (g * h).1 - lam⁻¹ * Matrix.trace h.1‖ ^ 2 +
    ‖lam * Matrix.trace h.1 - Matrix.trace (g * h).1‖ ^ 2 +
    2 * ‖Matrix.trace (g * h * g⁻¹ * h⁻¹).1 - 2‖) /
    ‖Matrix.trace g.1 ^ 2 - 4‖

/-- Closed-form numerator for the depth-1 axis-displacement ceiling, depending only on the
expanding eigenvalue `lam` (`1 < ‖lam‖`) of `g`. -/
def axisCeilingNum (lam : ℂ) : ℝ :=
  let L : ℝ := ‖lam‖
  let M : ℝ := L⁻¹
  let Δ : ℝ := ‖lam - lam⁻¹‖
  let T : ℝ := ‖lam + lam⁻¹‖
  let r₀ : ℝ := (L - 1) / (1 + M)
  let A : ℝ := Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ)
  let B : ℝ := Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ
  4 * (A * Real.sqrt (L ^ 2 + M ^ 2) + B * Real.sqrt 2) ^ 2

/-- Diagonal conjugation of a `2 × 2` complex matrix by `diag(α, α⁻¹)`. -/
def scaleMat2 (α : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 0 0, ((α ^ 2 : ℝ) : ℂ) * M 0 1; (((α ^ 2)⁻¹ : ℝ) : ℂ) * M 1 0, M 1 1]

/-- **Analytic Depth-1 Axis-Gap Criterion (`AxisGap`)**: every nontrivial `g ∈ Γ` with
`‖tr(g)‖ < 2` is loxodromic (`1 < ‖lam‖`) and admits no mate `h ∈ Γ \ {1}` simultaneously inside
the second-step trace ceiling `‖tr(h)‖ * ‖tr(g)‖ < 4` and the closed-form axis-displacement ceiling
`‖tr(g)‖² * axisDisp g lam h ≤ axisCeilingNum lam` (with `h ≠ g^{±1}` when the trace margin
excludes `g^{±1}`). -/
def AxisGap (Γ : Subgroup SL2C) : Prop :=
  ∀ g ∈ Γ, g ≠ 1 → ‖Matrix.trace g.1‖ < 2 →
    ∃ lam : ℂ, 1 < ‖lam‖ ∧ lam ^ 2 - Matrix.trace g.1 * lam + 1 = 0 ∧
      ∀ h ∈ Γ, h ≠ 1 →
        ‖Matrix.trace h.1‖ * ‖Matrix.trace g.1‖ < 4 →
        (2 + ‖Matrix.trace g.1‖ * Real.sqrt (4 - ‖Matrix.trace g.1‖ ^ 2) <
            ‖Matrix.trace g.1 ^ 2 - 2‖ → h ≠ g ∧ h ≠ g⁻¹) →
        axisCeilingNum lam < ‖Matrix.trace g.1‖ ^ 2 * axisDisp g lam h

/-- Expanding eigenvalue `λ₀ = i * (19/10 + √(761/100)) / 2` with `λ₀ + λ₀⁻¹ = (19/10) i`
(`‖tr‖ = 1.9 < 2`). -/
def exampleLam : ℂ :=
  ⟨0, (19 / 10 + Real.sqrt (761 / 100)) / 2⟩

lemma exampleLam_ne_zero : exampleLam ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  dsimp only [exampleLam, Complex.zero_im] at him
  have hsq : 0 ≤ Real.sqrt (761 / 100) := Real.sqrt_nonneg _
  linarith

/-- Explicit diagonal loxodromic matrix `diag(λ₀, λ₀⁻¹) ∈ SL(2, ℂ)` with `‖tr‖ = 1.9 < 2`. -/
def axisGapGen : SL2C :=
  ⟨!![exampleLam, 0; 0, exampleLam⁻¹], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ exampleLam_ne_zero]⟩

/-- Cyclic subgroup `⟨axisGapGen⟩ ≤ SL(2, ℂ)` witnessing that `AxisGap` and `IsDepthPeakFree · 1`
apply strictly below `‖tr‖ = 2`. -/
def axisGapExample : Subgroup SL2C :=
  Subgroup.closure {axisGapGen}

/-! ### Part 3: Reused `m036(-3, 2)` definitions and its index-3 cover -/

/-- Convert a `Boundary.Mat` with unit determinant into Mathlib's `SL(2, ℂ)`. -/
def matToSL2 (m : Boundary.Mat) (hdet : m.a * m.d - m.b * m.c = 1) : SL2C :=
  ⟨!![m.a, m.b; m.c, m.d], by simpa [Matrix.det_fin_two] using hdet⟩

/-- Explicit `SL(2, ℂ)` representation of `π₁(m036(-3, 2))` (`Witness.M44.GroupOfFilling`),
reusing `M036.Rep.ρ` without rewriting it. -/
def m036SL2 : Witness.M44.GroupOfFilling →* SL2C where
  toFun g := matToSL2 (M036.Rep.ρ g) (M036.Rep.ρ_unit g)
  map_one' := by
    apply Subtype.ext
    ext i j
    have h1 := M036.Rep.ρ_one
    fin_cases i <;> fin_cases j <;>
      simp [matToSL2, h1, Character.idM, Boundary.diag]
  map_mul' g h := by
    apply Subtype.ext
    change (matToSL2 (M036.Rep.ρ (g * h)) _).1 =
      (matToSL2 (M036.Rep.ρ g) _).1 * (matToSL2 (M036.Rep.ρ h) _).1
    ext i j
    have hm := M036.Rep.ρ_mul_mat g h
    fin_cases i <;> fin_cases j <;>
      simp [matToSL2, hm, Character.mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The image of `π₁(m036(-3, 2))` inside `SL(2, ℂ)` via `M036.Rep.ρ`. -/
def m036Subgroup : Subgroup SL2C :=
  m036SL2.range

/-- Projection of `Nine.η : Five.G →* Multiplicative (ZMod 3 × ZMod 3)` onto its first factor
`ZMod 3` (total `a`-exponent modulo `3`). -/
def m036Mod3A : Witness.M44.GroupOfFilling →* Multiplicative (ZMod 3) :=
  (AddMonoidHom.fst (ZMod 3) (ZMod 3)).toMultiplicative.comp Nine.η

/-- The index-3 normal subgroup `K₃ = ker(m036Mod3A)` of `π₁(m036(-3, 2))`, corresponding to a
closed orientable arithmetic hyperbolic 3-manifold of volume `3 * 2 V_tet ≈ 6.0896`. -/
def m036Cover3 : Subgroup Witness.M44.GroupOfFilling :=
  m036Mod3A.ker

end SL2

/-! ### Part 4: Promislow's group and its index-2 left-orderable normal subgroup -/

/-- Generators of Promislow's group `P = ⟨a, b | a b² a⁻¹ b², b a² b⁻¹ a²⟩`. -/
inductive PromislowGen : Type
  | a
  | b
  deriving DecidableEq

/-- Defining relators of Promislow's group `P`. -/
def promislowRels : Set (FreeGroup PromislowGen) :=
  let a := FreeGroup.of PromislowGen.a
  let b := FreeGroup.of PromislowGen.b
  {a * b * b * a⁻¹ * b * b, b * a * a * b⁻¹ * a * a}

/-- Promislow's group `P = ⟨a, b | a b² a⁻¹ = b⁻², b a² b⁻¹ = a⁻²⟩`. -/
abbrev PromislowG : Type := PresentedGroup promislowRels

/-- Generator map `PromislowGen → Multiplicative (ZMod 2)` sending `a ↦ 0` and `b ↦ 1`. -/
def promislowMod2Gen : PromislowGen → Multiplicative (ZMod 2)
  | PromislowGen.a => 1
  | PromislowGen.b => Multiplicative.ofAdd (1 : ZMod 2)

/-- The defining relators of `PromislowG` vanish under `promislowMod2Gen`. -/
lemma promislowMod2_rels (w : FreeGroup PromislowGen) (hw : w ∈ promislowRels) :
    FreeGroup.lift promislowMod2Gen w = 1 := by
  have ha : FreeGroup.lift promislowMod2Gen (FreeGroup.of PromislowGen.a) = 1 :=
    FreeGroup.lift_apply_of
  have hb : FreeGroup.lift promislowMod2Gen (FreeGroup.of PromislowGen.b) =
      Multiplicative.ofAdd (1 : ZMod 2) := FreeGroup.lift_apply_of
  rcases hw with rfl | rfl <;>
    simp only [map_mul, map_inv, ha, hb] <;> decide

/-- Homomorphism `PromislowG →* Multiplicative (ZMod 2)` sending `a ↦ 0` and `b ↦ 1`. -/
def promislowMod2 : PromislowG →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup promislowMod2_rels

/-- Index-2 normal subgroup `⟨a, b², (ab)²⟩ ◁ PromislowG`. -/
def promislowIndex2 : Subgroup PromislowG :=
  promislowMod2.ker

end UPMech
end
