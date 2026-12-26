module

public import Order.Flagship2.Reflection
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional widths in `k[ℤ²]` and the parity-protected block determinant

This file develops the Laurent-width calculus on `LaurentPoly k = AddMonoidAlgebra k (ℤ × ℤ)`
that powers the trivial-units proof across all characteristics (including characteristic `2`).

## Main definitions

* `Flagship2.LaurentPoly k`: the two-variable Laurent polynomial ring `k[ℤ²]`.
* `Flagship2.maxDegree p f`: maximum value of a linear form `p : ℤ² →+ ℤ` on `supp f`.
* `Flagship2.width p f`: directional Newton-polygon width `maxDegree p f + maxDegree (-p) f`.
* `Flagship2.ReflectionAxis.flip`: reflection automorphism `σ` on `k[ℤ²]`.
* `Flagship2.ReflectionAxis.delta`: block determinant `f * σ(f) - Y * σ(g) * g`.

## Main results

* `Flagship2.width_mul`: `width p (f * g) = width p f + width p g` for nonzero `f, g`.
* `Flagship2.single_of_isUnit`: every unit of `k[ℤ²]` is a monomial.
* `Flagship2.ReflectionAxis.width_le_of_associated_flip`: if `σ(f) ~ f` and `p(y) ≠ 0`, then
  `width a.φ f ≤ width p f` (the transverse width comparison).
* `Flagship2.ReflectionAxis.delta_mixed`: opposite parity of the extreme `±a.φ`-degrees of
  `f * σ(f)` and `Y * σ(g) * g` prevents leading-term cancellation in every characteristic,
  giving `2 * width a.φ g ≤ width a.φ (a.delta f g)` (strict when `width a.φ g ≤ width a.φ f`).
-/

@[expose] public section

namespace Flagship2

open AddMonoidAlgebra Finset
open scoped Pointwise

/-- The two-variable Laurent polynomial ring `k[ℤ²]`. -/
abbrev LaurentPoly (k : Type*) [Field k] := AddMonoidAlgebra k Lattice

/-! ### Directional maximum degree and width -/

section Width

variable {k : Type*} [Field k] {f g : LaurentPoly k} (p : LinearForm)

/-- Every nonzero Laurent polynomial has nonempty support. -/
theorem support_nonempty_of_ne_zero (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h ↦ hf (coeff_injective (h.trans coeff_zero.symm))

open scoped Classical in
/-- Maximum value of the linear functional `p` on the support of `f` (`0` if `f = 0`). -/
noncomputable def maxDegree (f : LaurentPoly k) : ℤ :=
  if h : f = 0 then 0 else
    p (Classical.choose (Finset.exists_max_image _ p (support_nonempty_of_ne_zero h)))

/-- `maxDegree p f` is attained on `f.coeff.support` and upper-bounds `p` on `f.coeff.support`. -/
theorem maxDegree_spec (hf : f ≠ 0) :
    (∃ v ∈ f.coeff.support, p v = maxDegree p f) ∧
    ∀ v ∈ f.coeff.support, p v ≤ maxDegree p f := by
  unfold maxDegree
  rw [dite_eq_right hf]
  have h := Classical.choose_spec
    (Finset.exists_max_image _ p (support_nonempty_of_ne_zero hf))
  exact ⟨⟨_, h.1, rfl⟩, h.2⟩

/-- `maxDegree p` is additive on nonzero products (a unique sum on the leading faces survives). -/
theorem maxDegree_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    maxDegree p (f * g) = maxDegree p f + maxDegree p g := by
  classical
  obtain ⟨⟨x, hx, ex⟩, hu⟩ := maxDegree_spec p hf
  obtain ⟨⟨y, hy, ey⟩, hv⟩ := maxDegree_spec p hg
  obtain ⟨⟨z, hz, ez⟩, hw⟩ := maxDegree_spec p (mul_ne_zero hf hg)
  apply le_antisymm
  · obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hz)
    rw [← ez, ← he, map_add]
    exact add_le_add (hu _ ha) (hv _ hb)
  let A := f.coeff.support.filter fun a ↦ p a = maxDegree p f
  let B := g.coeff.support.filter fun b ↦ p b = maxDegree p g
  have hA : A.Nonempty := ⟨x, mem_filter.mpr ⟨hx, ex⟩⟩
  have hB : B.Nonempty := ⟨y, mem_filter.mpr ⟨hy, ey⟩⟩
  obtain ⟨a, ha, b, hb, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty hA hB
  obtain ⟨ha₀, ha₁⟩ := mem_filter.mp ha
  obtain ⟨hb₀, hb₁⟩ := mem_filter.mp hb
  have hu' : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro i j hi hj he
    have hlt := hu i hi
    have hrt := hv j hj
    have heq := congrArg p he
    rw [map_add, map_add, ha₁, hb₁] at heq
    exact huniq (mem_filter.mpr ⟨hi, by omega⟩) (mem_filter.mpr ⟨hj, by omega⟩) he
  have hmem : a + b ∈ (f * g).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu']
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₀) (Finsupp.mem_support_iff.mp hb₀)
  simpa only [map_add, ha₁, hb₁] using hw _ hmem

/-- Distinct leading degrees cannot cancel in a difference `f - g`. -/
theorem maxDegree_sub_of_ne (hf : f ≠ 0) (hg : g ≠ 0) (h : maxDegree p f ≠ maxDegree p g) :
    f - g ≠ 0 ∧ maxDegree p (f - g) = max (maxDegree p f) (maxDegree p g) := by
  have hne : f - g ≠ 0 := sub_ne_zero.mpr fun e ↦ h (congrArg (maxDegree p) e)
  obtain ⟨⟨x, hx, ex⟩, hu⟩ := maxDegree_spec p hf
  obtain ⟨⟨y, hy, ey⟩, hv⟩ := maxDegree_spec p hg
  obtain ⟨⟨z, hz, ez⟩, hw⟩ := maxDegree_spec p hne
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [← ez]
    by_cases hzf : z ∈ f.coeff.support
    · exact le_max_of_le_left (hu _ hzf)
    have hzg : z ∈ g.coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply,
        Finsupp.notMem_support_iff.mp hzf, zero_sub, neg_ne_zero] at hz
      exact Finsupp.mem_support_iff.mpr hz
    exact le_max_of_le_right (hv _ hzg)
  rcases h.lt_or_gt with hlt | hgt
  · have hm : y ∉ f.coeff.support := fun h' ↦ by have := hu _ h'; omega
    rw [max_eq_right hlt.le, ← ey]
    apply hw
    rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hm, zero_sub, neg_ne_zero]
    exact Finsupp.mem_support_iff.mp hy
  · have hm : x ∉ g.coeff.support := fun h' ↦ by have := hv _ h'; omega
    rw [max_eq_left hgt.le, ← ex]
    apply hw
    rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hm, sub_zero]
    exact Finsupp.mem_support_iff.mp hx

/-- The directional width of `f` along `p`: `max_{x ∈ supp f} p(x) - min_{y ∈ supp f} p(y)`. -/
noncomputable def width (f : LaurentPoly k) : ℤ :=
  maxDegree p f + maxDegree (-p) f

/-- `width p f` is attained as `p x - p y` for two points `x, y ∈ supp f`. -/
theorem exists_extreme_sub_eq_width (hf : f ≠ 0) :
    ∃ x ∈ f.coeff.support, ∃ y ∈ f.coeff.support, p x - p y = width p f := by
  obtain ⟨x, hx, ex⟩ := (maxDegree_spec p hf).1
  obtain ⟨y, hy, ey⟩ := (maxDegree_spec (-p) hf).1
  exact ⟨x, hx, y, hy, by rw [width, ← ex, ← ey, AddMonoidHom.neg_apply, sub_eq_add_neg]⟩

/-- Any two points in `supp f` differ by at most `width p f` under `p`. -/
theorem sub_le_width {x y : Lattice} (hx : x ∈ f.coeff.support) (hy : y ∈ f.coeff.support) :
    p x - p y ≤ width p f := by
  have hf : f ≠ 0 := by intro e; simp [e] at hx
  rw [width, sub_eq_add_neg]
  exact add_le_add ((maxDegree_spec p hf).2 _ hx) ((maxDegree_spec (-p) hf).2 _ hy)

/-- Directional width is nonnegative on nonzero Laurent polynomials. -/
theorem width_nonneg (hf : f ≠ 0) : 0 ≤ width p f := by
  obtain ⟨x, hx⟩ := support_nonempty_of_ne_zero hf
  simpa only [sub_self] using sub_le_width p hx hx

/-- Directional width is additive on nonzero products. -/
theorem width_mul (hf : f ≠ 0) (hg : g ≠ 0) : width p (f * g) = width p f + width p g := by
  simp only [width, maxDegree_mul _ hf hg]
  omega

/-- Divisibility implies inequality of directional widths. -/
theorem width_le_of_dvd (h : f ∣ g) (hg : g ≠ 0) : width p f ≤ width p g := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hg
  rw [width_mul p ha hb]
  exact le_add_of_nonneg_right (width_nonneg p hb)

/-- Associated Laurent polynomials have equal directional widths. -/
theorem width_of_associated (h : Associated f g) (hg : g ≠ 0) : width p f = width p g :=
  le_antisymm (width_le_of_dvd p h.dvd hg)
    (width_le_of_dvd p h.symm.dvd (h.ne_zero_iff.mpr hg))

/-- The maximum degree of a monomial `single x 1` along `p` is `p x`. -/
@[simp]
theorem maxDegree_single_one (x : Lattice) :
    maxDegree p (AddMonoidAlgebra.single x (1 : k)) = p x := by
  have h : (AddMonoidAlgebra.single x (1 : k) : LaurentPoly k) ≠ 0 := by simp
  obtain ⟨v, hv, he⟩ := (maxDegree_spec p h).1
  simp only [coeff_single, Finsupp.support_single _ one_ne_zero, mem_singleton] at hv
  exact he.symm.trans (congrArg p hv)

/-- Every unit of `k[ℤ²]` has directional width `0` in every direction. -/
theorem width_eq_zero_of_isUnit (h : IsUnit f) : width p f = 0 := by
  have ha : Associated f 1 := associated_one_iff_isUnit.mpr h
  rw [width_of_associated p ha one_ne_zero, width, one_def, maxDegree_single_one,
    maxDegree_single_one, map_zero, map_zero, zero_add]

/-- Every unit of `k[ℤ²]` is a monomial `single x c`. -/
theorem single_of_isUnit (hf : IsUnit f) : ∃ x c, f = AddMonoidAlgebra.single x c := by
  obtain ⟨x, hx⟩ := support_nonempty_of_ne_zero hf.ne_zero
  have hcoord (q : LinearForm) {y : Lattice} (hy : y ∈ f.coeff.support) : q y = q x := by
    have ha := sub_le_width q hy hx
    have hb := sub_le_width q hx hy
    have hc := width_eq_zero_of_isUnit q hf
    omega
  refine ⟨x, f.coeff x, ?_⟩
  apply coeff_injective
  rw [coeff_single]
  ext y
  by_cases h : y = x
  · subst y
    simp
  rw [Finsupp.single_eq_of_ne h]
  apply Finsupp.notMem_support_iff.mp
  intro hy
  exact h (Prod.ext (hcoord (AddMonoidHom.fst ℤ ℤ) hy) (hcoord (AddMonoidHom.snd ℤ ℤ) hy))

end Width

/-! ### Reflection action and block determinant on `k[ℤ²]` -/

namespace ReflectionAxis

variable {k : Type*} [Field k] (a : ReflectionAxis) {f g : LaurentPoly k}

/-- Reflection automorphism `σ` acting on `k[ℤ²]`. -/
noncomputable def flip (f : LaurentPoly k) : LaurentPoly k :=
  domCongr k k a.σ f

/-- The glide-square monomial `Y = single a.y 1` in `k[ℤ²]`. -/
noncomputable def monomialY (k : Type*) [Field k] : LaurentPoly k :=
  AddMonoidAlgebra.single a.y 1

/-- `monomialY` is nonzero. -/
theorem monomialY_ne_zero : a.monomialY k ≠ 0 := by
  simp [monomialY]

/-- `monomialY` is a unit in `k[ℤ²]`. -/
theorem isUnit_monomialY : IsUnit (a.monomialY k) := by
  refine isUnit_of_dvd_one ⟨AddMonoidAlgebra.single (-a.y) 1, ?_⟩
  simp [monomialY, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- `flip` is an involution on `k[ℤ²]`. -/
theorem flip_involutive (f : LaurentPoly k) : a.flip (a.flip f) = f := by
  unfold flip
  apply coeff_injective
  ext x
  rw [coeff_domCongr, coeff_domCongr]
  have hsymm : a.σ.symm (a.σ.symm x) = x := by
    apply a.σ.injective
    apply a.σ.injective
    simp [a.σ_involutive]
  rw [hsymm]

/-- `flip` preserves nonvanishing. -/
theorem flip_ne_zero (hf : f ≠ 0) : a.flip f ≠ 0 := by
  simpa [flip] using hf

/-- `flip` maps `supp f` by `a.σ`. -/
theorem flip_mem_support {x : Lattice} (hx : x ∈ f.coeff.support) :
    a.σ x ∈ (a.flip f).coeff.support := by
  rw [flip, domCongr_support]
  exact mem_map.mpr ⟨_, hx, rfl⟩

/-- Any `a.σ`-invariant functional has the same `maxDegree` on `a.flip f` and `f`. -/
theorem maxDegree_flip (p : LinearForm) (hp : ∀ v, p (a.σ v) = p v) (hf : f ≠ 0) :
    maxDegree p (a.flip f) = maxDegree p f := by
  obtain ⟨⟨x, hx, ex⟩, hb⟩ := maxDegree_spec p hf
  obtain ⟨⟨y, hy, ey⟩, hc⟩ := maxDegree_spec p (a.flip_ne_zero hf)
  apply le_antisymm
  · rw [flip, domCongr_support] at hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    exact ey.symm.le.trans ((hp z).le.trans (hb _ hz))
  · exact ex.symm.le.trans ((hp x).symm.le.trans (hc _ (a.flip_mem_support hx)))

/-- `a.flip` preserves `a.φ`-width. -/
theorem width_flip (hf : f ≠ 0) : width a.φ (a.flip f) = width a.φ f := by
  rw [width, width, a.maxDegree_flip _ a.φ_σ hf,
    a.maxDegree_flip _ (fun v ↦ by simp [a.φ_σ]) hf]

/-- **Transverse width comparison**: if `f` is associated to its reflection `a.flip f` and
`p(a.y) ≠ 0`, then `width a.φ f ≤ width p f`. -/
theorem width_le_of_associated_flip (p : LinearForm) (hn : p a.y ≠ 0) (hf : f ≠ 0)
    (hs : Associated (a.flip f) f) : width a.φ f ≤ width p f := by
  obtain ⟨x, hx, y, hy, he⟩ := exists_extreme_sub_eq_width a.φ hf
  have hu := a.flip_mem_support hx
  have hv := a.flip_mem_support hy
  have hsame := width_of_associated p hs hf
  have hsum (z : Lattice) : p (a.σ z) + p z = 2 * a.φ z * p a.y := by
    rw [← map_add, a.σ_add_self, map_zsmul, smul_eq_mul]
  have hnn := width_nonneg a.φ hf
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hl := sub_le_width p hy hx
    have hr := sub_le_width p hv hu
    have ht := mul_le_mul_of_nonneg_left (show p a.y ≤ -1 by omega) hnn
    nlinarith [hsum x, hsum y, congrArg (· * p a.y) he]
  · have hl := sub_le_width p hx hy
    have hr := sub_le_width p hu hv
    have ht := mul_le_mul_of_nonneg_left (show 1 ≤ p a.y by omega) hnn
    nlinarith [hsum x, hsum y, congrArg (· * p a.y) he]

/-- The block determinant `Δ(f, g) = f * σ(f) - Y * σ(g) * g` in `k[ℤ²]`. -/
noncomputable def delta (f g : LaurentPoly k) : LaurentPoly k :=
  f * a.flip f - a.monomialY k * a.flip g * g

/-- The off-diagonal term `Y * σ(g) * g` is nonzero whenever `g ≠ 0`. -/
theorem off_ne_zero (hg : g ≠ 0) : a.monomialY k * a.flip g * g ≠ 0 :=
  mul_ne_zero (mul_ne_zero a.monomialY_ne_zero (a.flip_ne_zero hg)) hg

/-- The `a.φ`-width of `Y * σ(g) * g` equals `2 * width a.φ g`. -/
theorem width_off (hg : g ≠ 0) :
    width a.φ (a.monomialY k * a.flip g * g) = 2 * width a.φ g := by
  rw [width_mul a.φ (mul_ne_zero a.monomialY_ne_zero (a.flip_ne_zero hg)) hg,
    width_mul a.φ a.monomialY_ne_zero (a.flip_ne_zero hg), a.width_flip hg,
    width_eq_zero_of_isUnit a.φ a.isUnit_monomialY, zero_add, two_mul]

/-- **Parity-protected block determinant bound**: because `f * σ(f)` has even extreme `±a.φ`-degrees
and `Y * σ(g) * g` has odd extreme `±a.φ`-degrees, no cancellation can occur in any
characteristic. In particular, `Δ(f, g) ≠ 0`, `2 * width a.φ g ≤ width a.φ (Δ(f, g))`, and the
inequality is strict whenever `width a.φ g ≤ width a.φ f`. -/
theorem delta_mixed (hf : f ≠ 0) (hg : g ≠ 0) :
    a.delta f g ≠ 0 ∧ 0 < width a.φ (a.delta f g) ∧
    2 * width a.φ g ≤ width a.φ (a.delta f g) ∧
    (width a.φ g ≤ width a.φ f → 2 * width a.φ g < width a.φ (a.delta f g)) := by
  have hdir (p : LinearForm) (hfix : ∀ x, p (a.σ x) = p x) (hp : p a.y = 1 ∨ p a.y = -1) :
      a.delta f g ≠ 0 ∧
      maxDegree p (a.delta f g) = max (2 * maxDegree p f) (p a.y + 2 * maxDegree p g) := by
    have he : maxDegree p (f * a.flip f) = 2 * maxDegree p f := by
      rw [maxDegree_mul p hf (a.flip_ne_zero hf), a.maxDegree_flip _ hfix hf, two_mul]
    have hq : maxDegree p (a.monomialY k * a.flip g * g) = p a.y + 2 * maxDegree p g := by
      rw [maxDegree_mul _ (mul_ne_zero a.monomialY_ne_zero (a.flip_ne_zero hg)) hg,
        maxDegree_mul _ a.monomialY_ne_zero (a.flip_ne_zero hg),
        a.maxDegree_flip _ hfix hg, monomialY, maxDegree_single_one]
      omega
    have hn := maxDegree_sub_of_ne p (mul_ne_zero hf (a.flip_ne_zero hf)) (a.off_ne_zero hg)
      (by rw [he, hq]; omega)
    rw [he, hq] at hn
    exact hn
  obtain ⟨hnz, hup⟩ := hdir _ a.φ_σ (.inl a.eval_y)
  have hdn := (hdir (-a.φ) (fun x ↦ by simp [a.φ_σ]) (.inr (by simp [a.eval_y]))).2
  have hu := width_nonneg a.φ hf
  have hv := width_nonneg a.φ hg
  refine ⟨hnz, ?_⟩
  unfold width at hu hv ⊢
  rw [hup, hdn, a.eval_y, AddMonoidHom.neg_apply, a.eval_y]
  omega

/-- Lower bound `2 * width a.φ g ≤ width a.φ (Δ(f, g))` and nonvanishing for all `f` and `g ≠ 0`. -/
theorem delta_bound (f : LaurentPoly k) (hg : g ≠ 0) :
    a.delta f g ≠ 0 ∧ 2 * width a.φ g ≤ width a.φ (a.delta f g) := by
  by_cases hf : f = 0
  · rw [hf, delta, zero_mul, zero_sub, ← a.width_off hg]
    exact ⟨neg_ne_zero.mpr (a.off_ne_zero hg),
      width_le_of_dvd _ (dvd_neg.mpr (dvd_refl _)) (neg_ne_zero.mpr (a.off_ne_zero hg))⟩
  have hm := a.delta_mixed hf hg
  exact ⟨hm.1, hm.2.2.1⟩

/-- The block determinant `Δ(f, g)` is nonzero whenever `f ≠ 0` or `g ≠ 0`. -/
theorem delta_ne_zero (h : f ≠ 0 ∨ g ≠ 0) : a.delta f g ≠ 0 := by
  by_cases hg : g = 0
  · have hf : f ≠ 0 := h.resolve_right (not_not.mpr hg)
    rw [hg, delta, mul_zero, sub_zero]
    exact mul_ne_zero hf (a.flip_ne_zero hf)
  exact (a.delta_bound f hg).1

end ReflectionAxis

end Flagship2
