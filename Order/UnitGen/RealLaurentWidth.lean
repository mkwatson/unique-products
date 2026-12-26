module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith

/-!
# Real-valued directional widths in `k[ℤⁿ]` and parity-protected block determinants

This file generalizes `Flagship2.LaurentWidth` from integer functionals on `ℤ²` to arbitrary
real-valued additive homomorphisms `φ : (Fin n → ℤ) →+ ℝ` on the `n`-variable Laurent polynomial
ring `k[ℤⁿ] = AddMonoidAlgebra k (Fin n → ℤ)` over any field `k`.

## Main definitions

* `UnitGen.LaurentPoly k n`: the `n`-variable Laurent polynomial ring `k[ℤⁿ]`.
* `UnitGen.maxDegree p f`: maximum value of `p : (Fin n → ℤ) →+ ℝ` on `supp f`.
* `UnitGen.width p f`: real directional Newton-polygon width `maxDegree p f + maxDegree (-p) f`.
* `UnitGen.assocWidth p x`: width descended to `Associates (LaurentPoly k n)`.
* `UnitGen.flipPoly σ f`, `UnitGen.monomialY y`, `UnitGen.blockDelta σ y f g`: reflection action
  and parity-protected block determinant `f * σ(f) - Y * σ(g) * g`.

## Main results

* `UnitGen.laurentPoly_ufm`: `UniqueFactorizationMonoid (LaurentPoly k n)` for every `n : ℕ`.
* `UnitGen.width_mul`, `UnitGen.width_le_of_dvd`, `UnitGen.single_of_isUnit`.
* `UnitGen.blockDelta_bound` and `UnitGen.blockDelta_strict`: parity protection
  `φ y ∉ 2 φ(ℤⁿ)` prevents leading cancellation in every characteristic, yielding
  `2 * width φ g ≤ width φ (blockDelta σ y f g)` (strict when `f ≠ 0` and `width φ g ≤ width φ f`).
* `UnitGen.width_transverse_le` and `UnitGen.width_distortion_le`: transverse and angular
  distortion width comparisons for `σ_j`-associated Laurent polynomials.
-/

@[expose] public section

namespace UnitGen

open AddMonoidAlgebra Associates Finset
open scoped Pointwise

/-- The `n`-variable Laurent polynomial ring `k[ℤⁿ]`. -/
abbrev LaurentPoly (k : Type*) [Field k] (n : ℕ) := AddMonoidAlgebra k (Fin n → ℤ)

/-! ### UFD structure on `k[ℤⁿ]` -/

section UFD

private theorem laurentPolynomial_ufm {R : Type*} [CommRing R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid (LaurentPolynomial R) :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) _

/-- Additive equivalence `(Fin (n + 1) → ℤ) ≃+ ℤ × (Fin n → ℤ)` splitting off coordinate `0`. -/
private def finSuccAddEquiv (n : ℕ) : (Fin (n + 1) → ℤ) ≃+ ℤ × (Fin n → ℤ) where
  toFun v := (v 0, fun i ↦ v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp
  map_add' u v := by
    ext <;> simp

/-- `AddMonoidAlgebra k (Fin n → ℤ)` is a unique factorization domain for every field `k` and
every rank `n : ℕ`. -/
instance laurentPoly_ufm {k : Type*} [Field k] :
    ∀ n : ℕ, UniqueFactorizationMonoid (LaurentPoly k n)
  | 0 => by
    let e : LaurentPoly k 0 ≃+* k :=
      { toFun := fun f ↦ f.coeff 0
        invFun := fun r ↦ AddMonoidAlgebra.single 0 r
        left_inv := fun f ↦ by
          apply coeff_injective
          refine Finsupp.ext fun v ↦ ?_
          have hv : v = 0 := Subsingleton.elim v 0
          subst hv
          simp
        right_inv := fun r ↦ by simp
        map_mul' := fun f g ↦ by
          have hf : f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
            apply coeff_injective; refine Finsupp.ext fun v ↦ ?_
            have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
          have hg : g = AddMonoidAlgebra.single 0 (g.coeff 0) := by
            apply coeff_injective; refine Finsupp.ext fun v ↦ ?_
            have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
          conv_lhs => rw [hf, hg, AddMonoidAlgebra.single_mul_single, add_zero]
          simp
        map_add' := fun f g ↦ by simp }
    exact e.toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  | n + 1 => by
    have : UniqueFactorizationMonoid (LaurentPoly k n) := laurentPoly_ufm n
    have e1 : LaurentPoly k (n + 1) ≃+* AddMonoidAlgebra k (ℤ × (Fin n → ℤ)) :=
      AddMonoidAlgebra.domCongr k k (finSuccAddEquiv n)
    have e2 : AddMonoidAlgebra k (ℤ × (Fin n → ℤ)) ≃+* LaurentPolynomial (LaurentPoly k n) :=
      AddMonoidAlgebra.curryRingEquiv
    exact (e1.trans e2).toMulEquiv.symm.uniqueFactorizationMonoid
      (laurentPolynomial_ufm (R := LaurentPoly k n))

end UFD

/-! ### Real directional maximum degree and width -/

section Width

variable {k : Type*} [Field k] {n : ℕ} {f g : LaurentPoly k n} (p : (Fin n → ℤ) →+ ℝ)

/-- Every nonzero Laurent polynomial has nonempty support. -/
theorem support_nonempty_of_ne_zero (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h ↦ hf (coeff_injective (h.trans coeff_zero.symm))

open scoped Classical in
/-- Maximum value of the real additive homomorphism `p` on `supp f` (`0` if `f = 0`). -/
noncomputable def maxDegree (f : LaurentPoly k n) : ℝ :=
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

/-- `maxDegree p` is additive on nonzero products (unique sums on the leading faces survive). -/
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
    exact huniq (mem_filter.mpr ⟨hi, by linarith⟩) (mem_filter.mpr ⟨hj, by linarith⟩) he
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
  · have hm : y ∉ f.coeff.support := fun h' ↦ by have := hu _ h'; linarith
    rw [max_eq_right hlt.le, ← ey]
    apply hw
    rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hm, zero_sub, neg_ne_zero]
    exact Finsupp.mem_support_iff.mp hy
  · have hm : x ∉ g.coeff.support := fun h' ↦ by have := hv _ h'; linarith
    rw [max_eq_left hgt.le, ← ex]
    apply hw
    rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hm, sub_zero]
    exact Finsupp.mem_support_iff.mp hx

/-- The real directional width of `f` along `p`: `max_{x ∈ supp f} p(x) - min_{y ∈ supp f} p(y)`. -/
noncomputable def width (f : LaurentPoly k n) : ℝ :=
  maxDegree p f + maxDegree (-p) f

/-- `width p f` is attained as `p x - p y` for two points `x, y ∈ supp f`. -/
theorem exists_extreme_sub_eq_width (hf : f ≠ 0) :
    ∃ x ∈ f.coeff.support, ∃ y ∈ f.coeff.support, p x - p y = width p f := by
  obtain ⟨x, hx, ex⟩ := (maxDegree_spec p hf).1
  obtain ⟨y, hy, ey⟩ := (maxDegree_spec (-p) hf).1
  exact ⟨x, hx, y, hy, by rw [width, ← ex, ← ey, AddMonoidHom.neg_apply, sub_eq_add_neg]⟩

/-- Any two points in `supp f` differ by at most `width p f` under `p`. -/
theorem sub_le_width {x y : Fin n → ℤ} (hx : x ∈ f.coeff.support) (hy : y ∈ f.coeff.support) :
    p x - p y ≤ width p f := by
  have hf : f ≠ 0 := by intro e; simp [e] at hx
  rw [width, sub_eq_add_neg]
  exact add_le_add ((maxDegree_spec p hf).2 _ hx) ((maxDegree_spec (-p) hf).2 _ hy)

/-- Absolute difference bound `|p x - p y| ≤ width p f` for points in `supp f`. -/
theorem abs_sub_le_width {x y : Fin n → ℤ} (hx : x ∈ f.coeff.support) (hy : y ∈ f.coeff.support) :
    |p x - p y| ≤ width p f := by
  rw [abs_le]
  exact ⟨by linarith [sub_le_width p hy hx], sub_le_width p hx hy⟩

/-- Directional width is nonnegative on nonzero Laurent polynomials. -/
theorem width_nonneg (hf : f ≠ 0) : 0 ≤ width p f := by
  obtain ⟨x, hx⟩ := support_nonempty_of_ne_zero hf
  simpa only [sub_self] using sub_le_width p hx hx

/-- Directional width is additive on nonzero products. -/
theorem width_mul (hf : f ≠ 0) (hg : g ≠ 0) : width p (f * g) = width p f + width p g := by
  simp only [width, maxDegree_mul _ hf hg]
  ring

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
theorem maxDegree_single_one (x : Fin n → ℤ) :
    maxDegree p (AddMonoidAlgebra.single x (1 : k)) = p x := by
  have h : (AddMonoidAlgebra.single x (1 : k) : LaurentPoly k n) ≠ 0 := by simp
  obtain ⟨v, hv, he⟩ := (maxDegree_spec p h).1
  simp only [coeff_single, Finsupp.support_single _ one_ne_zero, mem_singleton] at hv
  exact he.symm.trans (congrArg p hv)

/-- Every unit of `k[ℤⁿ]` has directional width `0` in every direction. -/
theorem width_eq_zero_of_isUnit (h : IsUnit f) : width p f = 0 := by
  have ha : Associated f 1 := associated_one_iff_isUnit.mpr h
  rw [width_of_associated p ha one_ne_zero, width, one_def, maxDegree_single_one,
    maxDegree_single_one, map_zero, map_zero, zero_add]

/-- Every unit of `k[ℤⁿ]` is a monomial `single x c`. -/
theorem single_of_isUnit (hf : IsUnit f) : ∃ x c, f = AddMonoidAlgebra.single x c := by
  obtain ⟨x, hx⟩ := support_nonempty_of_ne_zero hf.ne_zero
  have hcoord (j : Fin n) {y : Fin n → ℤ} (hy : y ∈ f.coeff.support) : y j = x j := by
    let q : (Fin n → ℤ) →+ ℝ :=
      { toFun := fun v ↦ (v j : ℝ)
        map_zero' := by simp
        map_add' := fun u v ↦ by simp }
    have ha := sub_le_width q hy hx
    have hb := sub_le_width q hx hy
    have hc := width_eq_zero_of_isUnit q hf
    dsimp [q] at ha hb
    have heq : (y j : ℝ) = (x j : ℝ) := by linarith
    exact_mod_cast heq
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
  exact h (funext fun j ↦ hcoord j hy)

/-- Directional width of an associate class in `Associates (LaurentPoly k n)`. -/
noncomputable def assocWidth (x : Associates (LaurentPoly k n)) : ℝ :=
  width p (Quot.out x)

/-- `assocWidth p (Associates.mk a) = width p a` for nonzero `a`. -/
theorem assocWidth_mk {a : LaurentPoly k n} (ha : a ≠ 0) :
    assocWidth p (Associates.mk a) = width p a :=
  width_of_associated p (mk_eq_mk_iff_associated.mp (quot_out (Associates.mk a))) ha

/-- `assocWidth` is nonnegative on nonzero associates. -/
theorem assocWidth_nonneg {x : Associates (LaurentPoly k n)} (hx : x ≠ 0) :
    0 ≤ assocWidth p x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  rw [mk_ne_zero] at hx
  rw [assocWidth_mk p hx]
  exact width_nonneg p hx

/-- `assocWidth` is additive on nonzero associates. -/
theorem assocWidth_mul {x y : Associates (LaurentPoly k n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    assocWidth p (x * y) = assocWidth p x + assocWidth p y := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  rw [mk_ne_zero] at hx hy
  rw [mk_mul_mk, assocWidth_mk p (mul_ne_zero hx hy), assocWidth_mk p hx, assocWidth_mk p hy,
    width_mul p hx hy]

/-- `assocWidth` is monotone with respect to divisibility on nonzero associates. -/
theorem assocWidth_le_of_le {x y : Associates (LaurentPoly k n)} (h : x ≤ y) (hy : y ≠ 0) :
    assocWidth p x ≤ assocWidth p y := by
  apply width_le_of_dvd
  · rw [← mk_le_mk_iff_dvd, quot_out, quot_out]
    exact h
  · rw [← mk_ne_zero, quot_out]
    exact hy

/-- The unit associate `1` has width `0` in every direction. -/
@[simp]
theorem assocWidth_one : assocWidth p (1 : Associates (LaurentPoly k n)) = 0 := by
  rw [← mk_one, assocWidth_mk p one_ne_zero, width_eq_zero_of_isUnit p isUnit_one]

/-- `assocWidth` of a finite product of nonzero associates is the sum of their widths. -/
theorem assocWidth_prod {ι : Type*} (s : Finset ι) (f : ι → Associates (LaurentPoly k n))
    (hf : ∀ i ∈ s, f i ≠ 0) :
    assocWidth p (∏ i ∈ s, f i) = ∑ i ∈ s, assocWidth p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      assocWidth_mul p (hf a (mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

end Width

/-! ### Reflection action, parity protection, and transverse/angular distortion bounds -/

section Reflection

variable {k : Type*} [Field k] {n : ℕ}

/-- Ring automorphism of `k[ℤⁿ]` induced by an additive automorphism `σ` of `Fin n → ℤ`. -/
noncomputable def flipPoly (σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)) :
    LaurentPoly k n ≃+* LaurentPoly k n :=
  domCongr k k σ

/-- The glide-square monomial `single y 1` in `k[ℤⁿ]`. -/
noncomputable def monomialY (k : Type*) [Field k] (y : Fin n → ℤ) : LaurentPoly k n :=
  AddMonoidAlgebra.single y 1

/-- `monomialY` is nonzero. -/
theorem monomialY_ne_zero (y : Fin n → ℤ) : monomialY k y ≠ 0 := by
  simp [monomialY]

/-- `monomialY` is a unit in `k[ℤⁿ]`. -/
theorem isUnit_monomialY (y : Fin n → ℤ) : IsUnit (monomialY k y) := by
  refine isUnit_of_dvd_one ⟨AddMonoidAlgebra.single (-y) 1, ?_⟩
  simp [monomialY, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- `flipPoly σ` is an involution whenever `σ` is an involution. -/
theorem flipPoly_involutive {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    (hσ : ∀ v, σ (σ v) = v) (f : LaurentPoly k n) :
    flipPoly (k := k) σ (flipPoly σ f) = f := by
  apply coeff_injective
  ext x
  change (domCongr k k σ (domCongr k k σ f)).coeff x = f.coeff x
  rw [coeff_domCongr, coeff_domCongr]
  have hsymm : σ.symm (σ.symm x) = x := by
    apply σ.injective
    apply σ.injective
    simp [hσ]
  rw [hsymm]

/-- Support membership under `flipPoly σ`. -/
theorem mem_support_flipPoly_iff {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    {f : LaurentPoly k n} {v : Fin n → ℤ} :
    v ∈ (flipPoly (k := k) σ f).coeff.support ↔ σ.symm v ∈ f.coeff.support := by
  simp [flipPoly, Finsupp.mem_support_iff]

/-- `maxDegree p (flipPoly σ f) = maxDegree (p ∘ σ) f` for every additive functional `p`. -/
theorem maxDegree_flipPoly {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    (p : (Fin n → ℤ) →+ ℝ) {f : LaurentPoly k n} (hf : f ≠ 0) :
    maxDegree p (flipPoly (k := k) σ f) = maxDegree (p.comp σ.toAddMonoidHom) f := by
  have hfn : flipPoly (k := k) σ f ≠ 0 := by
    intro hz
    exact hf ((flipPoly σ).injective (hz.trans (map_zero _).symm))
  obtain ⟨⟨x, hx, ex⟩, hu⟩ := maxDegree_spec p hfn
  obtain ⟨⟨y, hy, ey⟩, hv⟩ := maxDegree_spec (p.comp σ.toAddMonoidHom) hf
  apply le_antisymm
  · rw [← ex]
    have hx' : σ.symm x ∈ f.coeff.support := mem_support_flipPoly_iff.mp hx
    simpa using hv (σ.symm x) hx'
  · rw [← ey]
    have hy' : σ y ∈ (flipPoly (k := k) σ f).coeff.support := by
      rw [mem_support_flipPoly_iff]
      simpa using hy
    exact hu (σ y) hy'

/-- An invariant functional `φ ∘ σ = φ` preserves `maxDegree` under `flipPoly σ`. -/
theorem maxDegree_flipPoly_of_inv {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    {φ : (Fin n → ℤ) →+ ℝ} (hinv : ∀ v, φ (σ v) = φ v) {f : LaurentPoly k n} (hf : f ≠ 0) :
    maxDegree φ (flipPoly (k := k) σ f) = maxDegree φ f := by
  rw [maxDegree_flipPoly φ hf]
  have hcomp : φ.comp σ.toAddMonoidHom = φ := AddMonoidHom.ext hinv
  rw [hcomp]

/-- An invariant functional `φ ∘ σ = φ` preserves `width` under `flipPoly σ`. -/
theorem width_flipPoly_of_inv {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    {φ : (Fin n → ℤ) →+ ℝ} (hinv : ∀ v, φ (σ v) = φ v) {f : LaurentPoly k n} (hf : f ≠ 0) :
    width φ (flipPoly (k := k) σ f) = width φ f := by
  unfold width
  rw [maxDegree_flipPoly_of_inv hinv hf,
    maxDegree_flipPoly_of_inv (φ := -φ) (fun v ↦ by simp [hinv]) hf]

/-- The block determinant `f * σ(f) - Y * σ(g) * g` in `k[ℤⁿ]`. -/
noncomputable def blockDelta (σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)) (y : Fin n → ℤ)
    (f g : LaurentPoly k n) : LaurentPoly k n :=
  f * flipPoly σ f - monomialY k y * flipPoly σ g * g

/-- **Parity-protected block determinant bound**: when `φ ∘ σ = φ` and `φ y ∉ 2 φ(ℤⁿ)`,
leading cancellation is impossible in every characteristic, giving `blockDelta σ y f g ≠ 0`
and `2 * width φ g ≤ width φ (blockDelta σ y f g)` (strict when `f ≠ 0` and
`width φ g ≤ width φ f`). -/
theorem blockDelta_mixed {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)} {y : Fin n → ℤ}
    {φ : (Fin n → ℤ) →+ ℝ} (hinv : ∀ v, φ (σ v) = φ v)
    (hpar : ∀ v, φ y ≠ 2 * φ v) {f g : LaurentPoly k n} (hf : f ≠ 0) (hg : g ≠ 0) :
    blockDelta σ y f g ≠ 0 ∧
    2 * width φ f ≤ width φ (blockDelta σ y f g) ∧
    2 * width φ g ≤ width φ (blockDelta σ y f g) ∧
    (width φ g ≤ width φ f → 2 * width φ g < width φ (blockDelta σ y f g)) := by
  let a := f * flipPoly σ f
  let b := monomialY k y * flipPoly σ g * g
  have hfs : flipPoly (k := k) σ f ≠ 0 := by
    intro hz; exact hf ((flipPoly σ).injective (hz.trans (map_zero _).symm))
  have hgs : flipPoly (k := k) σ g ≠ 0 := by
    intro hz; exact hg ((flipPoly σ).injective (hz.trans (map_zero _).symm))
  have ha : a ≠ 0 := mul_ne_zero hf hfs
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (monomialY_ne_zero y) hgs) hg
  have hdeg_pos : maxDegree φ a = 2 * maxDegree φ f := by
    dsimp [a]
    rw [maxDegree_mul φ hf hfs, maxDegree_flipPoly_of_inv hinv hf]
    ring
  have hdeg_neg : maxDegree (-φ) a = 2 * maxDegree (-φ) f := by
    dsimp [a]
    rw [maxDegree_mul (-φ) hf hfs,
      maxDegree_flipPoly_of_inv (φ := -φ) (fun v ↦ by simp [hinv]) hf]
    ring
  have hb_pos : maxDegree φ b = φ y + 2 * maxDegree φ g := by
    dsimp [b]
    rw [maxDegree_mul φ (mul_ne_zero (monomialY_ne_zero y) hgs) hg,
      maxDegree_mul φ (monomialY_ne_zero y) hgs, monomialY, maxDegree_single_one,
      maxDegree_flipPoly_of_inv hinv hg]
    ring
  have hb_neg : maxDegree (-φ) b = -(φ y) + 2 * maxDegree (-φ) g := by
    dsimp [b]
    rw [maxDegree_mul (-φ) (mul_ne_zero (monomialY_ne_zero y) hgs) hg,
      maxDegree_mul (-φ) (monomialY_ne_zero y) hgs, monomialY, maxDegree_single_one,
      maxDegree_flipPoly_of_inv (φ := -φ) (fun v ↦ by simp [hinv]) hg, AddMonoidHom.neg_apply]
    ring
  have hne_pos : maxDegree φ a ≠ maxDegree φ b := by
    obtain ⟨xf, _, exf⟩ := (maxDegree_spec φ hf).1
    obtain ⟨xg, _, exg⟩ := (maxDegree_spec φ hg).1
    rw [hdeg_pos, hb_pos, ← exf, ← exg]
    intro heq
    exact hpar (xf - xg) (by rw [map_sub]; linarith)
  have hne_neg : maxDegree (-φ) a ≠ maxDegree (-φ) b := by
    obtain ⟨xf, _, exf⟩ := (maxDegree_spec (-φ) hf).1
    obtain ⟨xg, _, exg⟩ := (maxDegree_spec (-φ) hg).1
    rw [hdeg_neg, hb_neg, ← exf, ← exg]
    simp only [AddMonoidHom.neg_apply]
    intro heq
    exact hpar (xf - xg) (by rw [map_sub]; linarith)
  obtain ⟨hne, hmax_pos⟩ := maxDegree_sub_of_ne φ ha hb hne_pos
  obtain ⟨_, hmax_neg⟩ := maxDegree_sub_of_ne (-φ) ha hb hne_neg
  change a - b ≠ 0 ∧ 2 * width φ f ≤ width φ (a - b) ∧ 2 * width φ g ≤ width φ (a - b) ∧
    (width φ g ≤ width φ f → 2 * width φ g < width φ (a - b))
  have hw_eq : width φ (a - b) =
      max (2 * maxDegree φ f) (φ y + 2 * maxDegree φ g) +
      max (2 * maxDegree (-φ) f) (-(φ y) + 2 * maxDegree (-φ) g) := by
    rw [width, hmax_pos, hmax_neg, hdeg_pos, hb_pos, hdeg_neg, hb_neg]
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [hw_eq, width]
    have h1 := le_max_left (2 * maxDegree φ f) (φ y + 2 * maxDegree φ g)
    have h2 := le_max_left (2 * maxDegree (-φ) f) (-(φ y) + 2 * maxDegree (-φ) g)
    linarith
  · rw [hw_eq, width]
    have h1 := le_max_right (2 * maxDegree φ f) (φ y + 2 * maxDegree φ g)
    have h2 := le_max_right (2 * maxDegree (-φ) f) (-(φ y) + 2 * maxDegree (-φ) g)
    linarith
  · intro hle
    rw [hw_eq, width]
    have hpos_ne : 2 * maxDegree φ f ≠ φ y + 2 * maxDegree φ g := by
      rwa [← hdeg_pos, ← hb_pos]
    have hneg_ne : 2 * maxDegree (-φ) f ≠ -(φ y) + 2 * maxDegree (-φ) g := by
      rwa [← hdeg_neg, ← hb_neg]
    rcases lt_or_gt_of_ne hpos_ne with hp | hp <;> rcases lt_or_gt_of_ne hneg_ne with hn | hn
    · unfold width at hle
      linarith
    · rw [max_eq_right hp.le, max_eq_left hn.le]
      linarith
    · rw [max_eq_left hp.le, max_eq_right hn.le]
      linarith
    · rw [max_eq_left hp.le, max_eq_left hn.le]
      linarith

/-- Nonvanishing and width bound for `blockDelta σ y f g` when `g ≠ 0` (allowing `f = 0`). -/
theorem blockDelta_bound {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)} {y : Fin n → ℤ}
    {φ : (Fin n → ℤ) →+ ℝ} (hinv : ∀ v, φ (σ v) = φ v)
    (hpar : ∀ v, φ y ≠ 2 * φ v) (f : LaurentPoly k n) {g : LaurentPoly k n} (hg : g ≠ 0) :
    blockDelta σ y f g ≠ 0 ∧ 2 * width φ g ≤ width φ (blockDelta σ y f g) := by
  by_cases hf : f = 0
  · subst hf
    have hgs : flipPoly (k := k) σ g ≠ 0 := by
      intro hz; exact hg ((flipPoly σ).injective (hz.trans (map_zero _).symm))
    have hprod : monomialY k y * flipPoly σ g * g ≠ 0 :=
      mul_ne_zero (mul_ne_zero (monomialY_ne_zero y) hgs) hg
    have hdelta : blockDelta σ y 0 g = -(monomialY k y * flipPoly σ g * g) := by
      simp [blockDelta]
    rw [hdelta]
    refine ⟨neg_ne_zero.mpr hprod, ?_⟩
    have hassoc : Associated (-(monomialY k y * flipPoly σ g * g)) (flipPoly σ g * g) := by
      refine ⟨-(isUnit_monomialY (-y)).unit, ?_⟩
      simp only [Units.val_neg, IsUnit.unit_spec, monomialY]
      have hmul : (AddMonoidAlgebra.single y (1 : k) : LaurentPoly k n) *
          AddMonoidAlgebra.single (-y) 1 = 1 := by
        simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
      calc -(AddMonoidAlgebra.single y (1 : k) * flipPoly σ g * g) *
            -(AddMonoidAlgebra.single (-y) (1 : k))
          = (AddMonoidAlgebra.single y (1 : k) * AddMonoidAlgebra.single (-y) 1) *
              (flipPoly σ g * g) := by ring
        _ = flipPoly σ g * g := by rw [hmul, one_mul]
    rw [width_of_associated φ hassoc (mul_ne_zero hgs hg), width_mul φ hgs hg,
      width_flipPoly_of_inv hinv hg]
    linarith
  · exact ⟨(blockDelta_mixed hinv hpar hf hg).1, (blockDelta_mixed hinv hpar hf hg).2.2.1⟩

/-- Nonvanishing of `blockDelta σ y f g` whenever at least one of `f, g` is nonzero. -/
theorem blockDelta_ne_zero {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)} {y : Fin n → ℤ}
    {φ : (Fin n → ℤ) →+ ℝ} (hinv : ∀ v, φ (σ v) = φ v)
    (hpar : ∀ v, φ y ≠ 2 * φ v) {f g : LaurentPoly k n} (hnz : f ≠ 0 ∨ g ≠ 0) :
    blockDelta σ y f g ≠ 0 := by
  rcases hnz with hf | hg
  · by_cases hg0 : g = 0
    · subst hg0
      have hfs : flipPoly (k := k) σ f ≠ 0 := by
        intro hz; exact hf ((flipPoly σ).injective (hz.trans (map_zero _).symm))
      simpa [blockDelta] using mul_ne_zero hf hfs
    · exact (blockDelta_bound hinv hpar f hg0).1
  · exact (blockDelta_bound hinv hpar f hg).1

/-- If `flipPoly σ f ~ f` (`f ≠ 0`), then `σ` preserves the difference set `supp f - supp f`. -/
theorem diff_mem_of_associated_flip {σ : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    {f : LaurentPoly k n} (hassoc : Associated (flipPoly (k := k) σ f) f)
    {x y : Fin n → ℤ} (hx : x ∈ f.coeff.support) (hy : y ∈ f.coeff.support) :
    ∃ x' ∈ f.coeff.support, ∃ y' ∈ f.coeff.support, σ (x - y) = x' - y' := by
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨t, c, huc⟩ := single_of_isUnit u.isUnit
  have hc : c ≠ 0 := by
    intro h0
    subst h0
    simp only [AddMonoidAlgebra.single_zero] at huc
    exact u.ne_zero huc
  have hf_eq : f = AddMonoidAlgebra.single t c * flipPoly (k := k) σ f := by
    calc f = flipPoly (k := k) σ f * ↑u := hu.symm
      _ = AddMonoidAlgebra.single t c * flipPoly (k := k) σ f := by rw [huc, mul_comm]
  have hmem (v : Fin n → ℤ) (hv : v ∈ f.coeff.support) : σ v + t ∈ f.coeff.support := by
    have hv' : σ v ∈ (flipPoly (k := k) σ f).coeff.support := by
      rw [mem_support_flipPoly_iff]
      simpa using hv
    have hcoeff : f.coeff (σ v + t) = c * (flipPoly (k := k) σ f).coeff (σ v) := by
      conv_lhs => rw [hf_eq]
      rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      have hsum : ∀ x : Fin n → ℤ,
          (if t + x = σ v + t then c * (flipPoly (k := k) σ f).coeff x else 0) =
            if x = σ v then c * (flipPoly (k := k) σ f).coeff (σ v) else 0 := fun x ↦ by
        by_cases hx : x = σ v
        · subst hx; rw [ite_eq_left (add_comm t _), ite_eq_left rfl]
        · rw [ite_eq_right (fun h ↦ hx (add_left_cancel (h.trans (add_comm _ t)))),
            ite_eq_right hx]
      simp only [Finsupp.sum]
      rw [Finset.sum_congr rfl (fun x _ ↦ hsum x), Finset.sum_ite_eq', ite_eq_left hv']
    rw [Finsupp.mem_support_iff, hcoeff]
    exact mul_ne_zero hc (Finsupp.mem_support_iff.mp hv')
  refine ⟨σ x + t, hmem x hx, σ y + t, hmem y hy, ?_⟩
  rw [map_sub]
  abel

/-- **Transverse width inequality**: if `flipPoly σ_j f ~ f` and
`φ_i v + φ_i (σ_j v) = 2 c φ_j v` with `lam ≤ |c|`, then `lam * width φ_j f ≤ width φ_i f`. -/
theorem width_transverse_le {σ_j : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    {φ_i φ_j : (Fin n → ℤ) →+ ℝ} {lam c : ℝ} (hlam : lam ≤ |c|)
    (hcross : ∀ v, φ_i v + φ_i (σ_j v) = 2 * c * φ_j v)
    {f : LaurentPoly k n} (hf : f ≠ 0) (hassoc : Associated (flipPoly (k := k) σ_j f) f) :
    lam * width φ_j f ≤ width φ_i f := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_extreme_sub_eq_width φ_j hf
  obtain ⟨x', hx', y', hy', hσ⟩ := diff_mem_of_associated_flip hassoc hx hy
  have h1 : |φ_i (x - y)| ≤ width φ_i f := by
    rw [map_sub]; exact abs_sub_le_width φ_i hx hy
  have h2 : |φ_i (σ_j (x - y))| ≤ width φ_i f := by
    rw [hσ, map_sub]; exact abs_sub_le_width φ_i hx' hy'
  have h3 : 2 * |c| * width φ_j f ≤ 2 * width φ_i f := by
    have heq : 2 * c * width φ_j f = φ_i (x - y) + φ_i (σ_j (x - y)) := by
      rw [← hxy, ← map_sub, hcross]
    have habs : |2 * c * width φ_j f| = 2 * |c| * width φ_j f := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (width_nonneg φ_j hf)]
    rw [← habs, heq]
    calc |φ_i (x - y) + φ_i (σ_j (x - y))|
        ≤ |φ_i (x - y)| + |φ_i (σ_j (x - y))| := abs_add_le _ _
      _ ≤ width φ_i f + width φ_i f := add_le_add h1 h2
      _ = 2 * width φ_i f := by ring
  have hw_nonneg : 0 ≤ width φ_j f := width_nonneg φ_j hf
  nlinarith

/-- **Angular distortion width inequality**: if `flipPoly σ_j f ~ f` and
`2 φ_l v = α (φ_i v + φ_i (σ_j v)) + β (φ_i v - φ_i (σ_j v))` with `|α| + |β| ≤ M`, then
`width φ_l f ≤ M * width φ_i f`. -/
theorem width_distortion_le {σ_j : (Fin n → ℤ) ≃+ (Fin n → ℤ)}
    {φ_i φ_l : (Fin n → ℤ) →+ ℝ} {M α β : ℝ} (hM : |α| + |β| ≤ M)
    (hdist : ∀ v, 2 * φ_l v = α * (φ_i v + φ_i (σ_j v)) + β * (φ_i v - φ_i (σ_j v)))
    {f : LaurentPoly k n} (hf : f ≠ 0) (hassoc : Associated (flipPoly (k := k) σ_j f) f) :
    width φ_l f ≤ M * width φ_i f := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_extreme_sub_eq_width φ_l hf
  obtain ⟨x', hx', y', hy', hσ⟩ := diff_mem_of_associated_flip hassoc hx hy
  have h1 : |φ_i (x - y)| ≤ width φ_i f := by
    rw [map_sub]; exact abs_sub_le_width φ_i hx hy
  have h2 : |φ_i (σ_j (x - y))| ≤ width φ_i f := by
    rw [hσ, map_sub]; exact abs_sub_le_width φ_i hx' hy'
  have hplus : |φ_i (x - y) + φ_i (σ_j (x - y))| ≤ 2 * width φ_i f := by
    calc |φ_i (x - y) + φ_i (σ_j (x - y))|
        ≤ |φ_i (x - y)| + |φ_i (σ_j (x - y))| := abs_add_le _ _
      _ ≤ 2 * width φ_i f := by linarith
  have hminus : |φ_i (x - y) - φ_i (σ_j (x - y))| ≤ 2 * width φ_i f := by
    calc |φ_i (x - y) - φ_i (σ_j (x - y))|
        ≤ |φ_i (x - y)| + |φ_i (σ_j (x - y))| := abs_sub _ _
      _ ≤ 2 * width φ_i f := by linarith
  have hbound : 2 * width φ_l f ≤ 2 * (|α| + |β|) * width φ_i f := by
    have heq : 2 * width φ_l f =
        α * (φ_i (x - y) + φ_i (σ_j (x - y))) + β * (φ_i (x - y) - φ_i (σ_j (x - y))) := by
      rw [← hxy, ← map_sub, hdist]
    have hnonneg : 0 ≤ 2 * width φ_l f := by linarith [width_nonneg φ_l hf]
    rw [← abs_of_nonneg hnonneg, heq]
    calc |α * (φ_i (x - y) + φ_i (σ_j (x - y))) + β * (φ_i (x - y) - φ_i (σ_j (x - y)))|
        ≤ |α * (φ_i (x - y) + φ_i (σ_j (x - y)))| +
          |β * (φ_i (x - y) - φ_i (σ_j (x - y)))| := abs_add_le _ _
      _ = |α| * |φ_i (x - y) + φ_i (σ_j (x - y))| +
          |β| * |φ_i (x - y) - φ_i (σ_j (x - y))| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * (2 * width φ_i f) + |β| * (2 * width φ_i f) := by
          gcongr
      _ = 2 * (|α| + |β|) * width φ_i f := by ring
  have hw_i : 0 ≤ width φ_i f := width_nonneg φ_i hf
  nlinarith

end Reflection

end UnitGen
