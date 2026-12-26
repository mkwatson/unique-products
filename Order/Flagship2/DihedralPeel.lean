module

public import Order.Flagship2.LaurentWidth
public import Mathlib.Algebra.MonoidAlgebra.Lift

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel

/-!
# Dihedral coordinates on `k[G]` and the alternating peeling step

This file identifies the infinite dihedral group `DihedralGroup 0` with `ℤ` (equipped with the
signed-length product `dihedralProd`), constructs explicit lattice-plus-dihedral coordinates
`DihedralCoords G` directly from normalized reflection lifts `Ls, Lt`, and proves the alternating
peeling reduction on `MonoidAlgebra k G`.

## Main definitions

* `Flagship2.dihedralSign`, `Flagship2.dihedralProd`, `Flagship2.dihedralEndpt`: signed-length
  indexing of `D_∞`.
* `Flagship2.dihedralOfInt`: explicit bijection `ℤ ≃ DihedralGroup 0` intertwining `dihedralProd`
  with multiplication in `DihedralGroup 0`.
* `Flagship2.DihedralCoords G`: decomposition `Lattice × ℤ ≃ G` with `k[ℤ²]`-slices, adjugate
  blocks `block r f g`, and commutation rules.
* `Flagship2.DihedralCoords.ofReflectionLifts`: canonical `DihedralCoords G` built from `π`, `e`,
  `Ls`, and `Lt`.

## Main results

* `Flagship2.DihedralCoords.peel_step`: every left-invertible (up to a torus scalar) element with
  peak at signed length `m + 1` on side `r` can be multiplied on the left by an adjugate block to
  reduce its peak length to `m` on side `!r`.
* `Flagship2.DihedralCoords.monomial_of_isSingleCoset`: any unit of `k[G]` supported in a single
  `L`-coset is a monomial.
-/

@[expose] public section

namespace Flagship2

open MonoidAlgebra
open scoped Pointwise

/-! ### Signed-length coordinates on `D_∞` -/

/-- Sign `+1` for the `s`-side (`true`) and `-1` for the `t`-side (`false`). -/
def dihedralSign (r : Bool) : ℤ :=
  if r then 1 else -1

/-- Group multiplication on `D_∞` in signed-length coordinates `ℤ`. -/
def dihedralProd (i j : ℤ) : ℤ :=
  if i % 2 = 0 then i + j else i - j

/-- Signed endpoint `± m` of length `m` on side `r`. -/
def dihedralEndpt (r : Bool) (m : ℕ) : ℤ :=
  dihedralSign r * m

/-- Coercion from `ℤ` to `ZMod 0` (which is definitionally `ℤ`). -/
def intToZMod0 (x : ℤ) : ZMod 0 := x

/-- Coercion from `ZMod 0` to `ℤ`. -/
def zMod0ToInt (x : ZMod 0) : ℤ := x

/-- Explicit bijection `ℤ ≃ DihedralGroup 0` sending even integers `2k` to rotations `r k` and
odd integers `1 - 2k` to reflections `sr k`. -/
def dihedralOfInt : ℤ ≃ DihedralGroup 0 where
  toFun i :=
    if i % 2 = 0 then DihedralGroup.r (intToZMod0 (i / 2))
    else DihedralGroup.sr (intToZMod0 (-(i / 2)))
  invFun
    | DihedralGroup.r k => 2 * zMod0ToInt k
    | DihedralGroup.sr k => 1 - 2 * zMod0ToInt k
  left_inv i := by
    by_cases h : i % 2 = 0
    · simp only [h, ↓reduceIte]
      change 2 * (i / 2) = i
      omega
    · simp only [h, ↓reduceIte]
      change 1 - 2 * -(i / 2) = i
      omega
  right_inv d := by
    cases d with
    | r k =>
      change (if (2 * zMod0ToInt k) % 2 = 0
        then DihedralGroup.r (intToZMod0 ((2 * zMod0ToInt k) / 2))
        else DihedralGroup.sr (intToZMod0 (-((2 * zMod0ToInt k) / 2)))) = DihedralGroup.r k
      have hm : (2 * zMod0ToInt k) % 2 = 0 := by omega
      have hd : (2 * zMod0ToInt k) / 2 = zMod0ToInt k := by omega
      simp only [hm, ↓reduceIte, hd]
      rfl
    | sr k =>
      change (if (1 - 2 * zMod0ToInt k) % 2 = 0
        then DihedralGroup.r (intToZMod0 ((1 - 2 * zMod0ToInt k) / 2))
        else DihedralGroup.sr (intToZMod0 (-((1 - 2 * zMod0ToInt k) / 2)))) = DihedralGroup.sr k
      have hm : (1 - 2 * zMod0ToInt k) % 2 ≠ 0 := by omega
      have hd : -((1 - 2 * zMod0ToInt k) / 2) = zMod0ToInt k := by omega
      simp only [hm, ↓reduceIte, hd]
      rfl

/-- `dihedralOfInt 0 = 1`. -/
theorem dihedralOfInt_zero : dihedralOfInt 0 = 1 := by
  change (if (0 : ℤ) % 2 = 0 then DihedralGroup.r (intToZMod0 ((0 : ℤ) / 2))
    else DihedralGroup.sr (intToZMod0 (-((0 : ℤ) / 2)))) = DihedralGroup.r (intToZMod0 0)
  norm_num

/-- `dihedralOfInt` sends `dihedralSign true` to `sr 0` and `dihedralSign false` to `sr 1`. -/
theorem dihedralOfInt_sign (r : Bool) :
    dihedralOfInt (dihedralSign r) = if r then DihedralGroup.sr 0 else DihedralGroup.sr 1 := by
  cases r
  · change (if (-1 : ℤ) % 2 = 0 then DihedralGroup.r (intToZMod0 ((-1 : ℤ) / 2))
      else DihedralGroup.sr (intToZMod0 (-((-1 : ℤ) / 2)))) = DihedralGroup.sr (intToZMod0 1)
    norm_num
  · change (if (1 : ℤ) % 2 = 0 then DihedralGroup.r (intToZMod0 ((1 : ℤ) / 2))
      else DihedralGroup.sr (intToZMod0 (-((1 : ℤ) / 2)))) = DihedralGroup.sr (intToZMod0 0)
    norm_num

/-- `dihedralOfInt` intertwines `dihedralProd` with group multiplication in `DihedralGroup 0`. -/
theorem dihedralOfInt_prod (i j : ℤ) :
    dihedralOfInt (dihedralProd i j) = dihedralOfInt i * dihedralOfInt j := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · have hp : dihedralProd i j = i + j := by simp [dihedralProd, hi]
    have hm : (i + j) % 2 = 0 := by omega
    have hd : (i + j) / 2 = i / 2 + j / 2 := by omega
    rw [hp]
    change (if (i + j) % 2 = 0 then DihedralGroup.r (intToZMod0 ((i + j) / 2))
        else DihedralGroup.sr (intToZMod0 (-((i + j) / 2)))) =
      (if i % 2 = 0 then DihedralGroup.r (intToZMod0 (i / 2))
        else DihedralGroup.sr (intToZMod0 (-(i / 2)))) *
      (if j % 2 = 0 then DihedralGroup.r (intToZMod0 (j / 2))
        else DihedralGroup.sr (intToZMod0 (-(j / 2))))
    simp only [hm, hi, hj, ↓reduceIte, hd]
    rfl
  · have hp : dihedralProd i j = i + j := by simp [dihedralProd, hi]
    have hm : (i + j) % 2 ≠ 0 := by omega
    have hd : -((i + j) / 2) = -(j / 2) - i / 2 := by omega
    rw [hp]
    change (if (i + j) % 2 = 0 then DihedralGroup.r (intToZMod0 ((i + j) / 2))
        else DihedralGroup.sr (intToZMod0 (-((i + j) / 2)))) =
      (if i % 2 = 0 then DihedralGroup.r (intToZMod0 (i / 2))
        else DihedralGroup.sr (intToZMod0 (-(i / 2)))) *
      (if j % 2 = 0 then DihedralGroup.r (intToZMod0 (j / 2))
        else DihedralGroup.sr (intToZMod0 (-(j / 2))))
    simp only [hm, hi, hj, ↓reduceIte, hd]
    rfl
  · have hp : dihedralProd i j = i - j := by simp [dihedralProd, hi]
    have hm : (i - j) % 2 ≠ 0 := by omega
    have hd : -((i - j) / 2) = -(i / 2) + j / 2 := by omega
    rw [hp]
    change (if (i - j) % 2 = 0 then DihedralGroup.r (intToZMod0 ((i - j) / 2))
        else DihedralGroup.sr (intToZMod0 (-((i - j) / 2)))) =
      (if i % 2 = 0 then DihedralGroup.r (intToZMod0 (i / 2))
        else DihedralGroup.sr (intToZMod0 (-(i / 2)))) *
      (if j % 2 = 0 then DihedralGroup.r (intToZMod0 (j / 2))
        else DihedralGroup.sr (intToZMod0 (-(j / 2))))
    simp only [hm, hi, hj, ↓reduceIte, hd]
    rfl
  · have hp : dihedralProd i j = i - j := by simp [dihedralProd, hi]
    have hm : (i - j) % 2 = 0 := by omega
    have hd : (i - j) / 2 = -(j / 2) - -(i / 2) := by omega
    rw [hp]
    change (if (i - j) % 2 = 0 then DihedralGroup.r (intToZMod0 ((i - j) / 2))
        else DihedralGroup.sr (intToZMod0 (-((i - j) / 2)))) =
      (if i % 2 = 0 then DihedralGroup.r (intToZMod0 (i / 2))
        else DihedralGroup.sr (intToZMod0 (-(i / 2)))) *
      (if j % 2 = 0 then DihedralGroup.r (intToZMod0 (j / 2))
        else DihedralGroup.sr (intToZMod0 (-(j / 2))))
    simp only [hm, hi, hj, ↓reduceIte, hd]
    rfl

/-! ### Dihedral coordinate system on a group `G` -/

/-- A `ℤ²`-by-`D_∞` coordinate decomposition `Lattice × ℤ ≃ G` in the reduced lift basis. -/
structure DihedralCoords (G : Type*) [Group G] where
  /-- The two reflection axes on `ℤ²` (`true` for `s`, `false` for `t`). -/
  axis : Bool → ReflectionAxis
  /-- Embedding of `Multiplicative Lattice` as the normal `ℤ²` subgroup. -/
  tr : Multiplicative Lattice →* G
  /-- Reduced coset representatives indexed by signed length `i : ℤ`. -/
  lift : ℤ → G
  /-- The `0`-th lift is `1`. -/
  lift_zero : lift 0 = 1
  /-- Bijection `(v, i) ↦ tr(v) * lift(i)`. -/
  pos : (Lattice × ℤ) ≃ G
  /-- Explicit formula for `pos`. -/
  pos_apply : ∀ v i, pos (v, i) = tr (Multiplicative.ofAdd v) * lift i
  /-- Conjugation action of `lift i` on `Lattice`. -/
  action : ℤ → Lattice ≃+ Lattice
  /-- Commutation law moving `tr(v)` past `lift i`. -/
  act : ∀ i v, lift i * tr (Multiplicative.ofAdd v) =
    tr (Multiplicative.ofAdd (action i v)) * lift i
  /-- Cocycle recording `lift i * lift j` relative to `lift (dihedralProd i j)`. -/
  coc : ℤ → ℤ → Lattice
  /-- Multiplication law for lifts. -/
  lift_mul : ∀ i j, lift i * lift j =
    tr (Multiplicative.ofAdd (coc i j)) * lift (dihedralProd i j)
  /-- Conjugation by the two generator lifts equals `axis r`. -/
  action_sign : ∀ r, action (dihedralSign r) = (axis r).σ
  /-- Square of each generator lift is the axis vector `(axis r).y`. -/
  lift_sign_sq : ∀ r, lift (dihedralSign r) * lift (dihedralSign r) =
    tr (Multiplicative.ofAdd (axis r).y)
  /-- Reduced multiplication law `lift (sign r) * lift i = lift (sign r - i)` when
  `sign r * i ≤ 0`. -/
  lift_reduced : ∀ r i, dihedralSign r * i ≤ 0 →
    lift (dihedralSign r) * lift i = lift (dihedralSign r - i)

namespace DihedralCoords

section GroupRingOps

variable {G : Type*} [Group G] (D : DihedralCoords G) {k : Type*} [Field k]

/-- Algebra embedding of `k[ℤ²]` into `k[G]` along `D.tr`. -/
noncomputable def scalar (k : Type*) [Field k] : LaurentPoly k →ₐ[k] MonoidAlgebra k G :=
  AddMonoidAlgebra.lift k (MonoidAlgebra k G) Lattice ((MonoidAlgebra.of k G).comp D.tr)

/-- Projection extracting the `i`-th `k[ℤ²]`-coset slice of an element of `k[G]`. -/
noncomputable def slice (i : ℤ) : MonoidAlgebra k G →+ LaurentPoly k :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom (f := fun v ↦ D.pos (v, i))
      (fun _ _ h ↦ congrArg Prod.fst (D.pos.injective h))).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

/-- Coefficient formula for `D.slice i u`. -/
theorem coeff_slice (u : MonoidAlgebra k G) (i : ℤ) (v : Lattice) :
    (D.slice i u).coeff v = u.coeff (D.pos (v, i)) := rfl

/-- Single coset piece `scalar f * lift i`. -/
noncomputable def piece (i : ℤ) (f : LaurentPoly k) : MonoidAlgebra k G :=
  D.scalar k f * MonoidAlgebra.of k G (D.lift i)

/-- `scalar` sends a monomial `single v c` to `single (tr v) c`. -/
theorem scalar_single (v : Lattice) (c : k) :
    D.scalar k (AddMonoidAlgebra.single v c) =
      MonoidAlgebra.single (D.tr (Multiplicative.ofAdd v)) c := by
  rw [scalar, AddMonoidAlgebra.lift_single, MonoidHom.comp_apply, MonoidAlgebra.of_apply,
    smul_single, smul_eq_mul, mul_one]

/-- `piece i` sends `single v c` to `single (pos (v, i)) c`. -/
theorem piece_single (i : ℤ) (v : Lattice) (c : k) :
    D.piece i (AddMonoidAlgebra.single v c) = MonoidAlgebra.single (D.pos (v, i)) c := by
  rw [piece, D.scalar_single, MonoidAlgebra.of_apply, single_mul_single, mul_one, D.pos_apply]

/-- `piece 0 f = scalar f`. -/
theorem piece_zero (f : LaurentPoly k) : D.piece 0 f = D.scalar k f := by
  rw [piece, D.lift_zero, map_one, mul_one]

/-- Extracting slice `j` from `piece i f` returns `f` if `i = j` and `0` otherwise. -/
theorem slice_piece (i j : ℤ) (f : LaurentPoly k) :
    D.slice j (D.piece i f) = if i = j then f else 0 := by
  have hadd : ∀ x y : LaurentPoly k, D.piece i (x + y) = D.piece i x + D.piece i y := by
    intro x y
    rw [piece, piece, piece, map_add, add_mul]
  have hsingle (v : Lattice) (c : k) :
      D.slice j (D.piece i (AddMonoidAlgebra.single v c)) =
        if i = j then AddMonoidAlgebra.single v c else 0 := by
    classical
    rw [D.piece_single]
    apply AddMonoidAlgebra.coeff_injective
    ext z
    rw [D.coeff_slice, coeff_single, Finsupp.single_apply]
    split
    · next h =>
      obtain ⟨he, rfl⟩ := Prod.mk.inj (D.pos.injective h)
      subst z
      simp
    · next h =>
      split
      · next he =>
        subst j
        have hne : z ≠ v := by intro eq; subst z; exact h rfl
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      simp
  let l : LaurentPoly k →+ MonoidAlgebra k G :=
    { toFun := D.piece i
      map_zero' := by simp [piece]
      map_add' := hadd }
  change D.slice j (l f) = _
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  by_cases h : i = j
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun v _ ↦ (hsingle v _).trans (ite_eq_left h)
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun v _ ↦ (hsingle v _).trans (ite_eq_right h)

/-- Elements of `k[G]` are determined by their dihedral slices. -/
theorem ext_slice {u v : MonoidAlgebra k G} (h : ∀ i, D.slice i u = D.slice i v) : u = v := by
  apply coeff_injective
  ext x
  obtain ⟨⟨w, i⟩, rfl⟩ := D.pos.surjective x
  rw [← D.coeff_slice, ← D.coeff_slice, h]

/-- The finite set of dihedral indices where `u` has a nonzero slice. -/
noncomputable def supportIndices (u : MonoidAlgebra k G) : Finset ℤ :=
  u.coeff.support.image fun x ↦ (D.pos.symm x).2

/-- Membership in `D.supportIndices u` is equivalent to `D.slice i u ≠ 0`. -/
theorem mem_supportIndices (u : MonoidAlgebra k G) (i : ℤ) :
    i ∈ D.supportIndices u ↔ D.slice i u ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp h
    obtain ⟨⟨v, j⟩, rfl⟩ := D.pos.surjective g
    simp only [Equiv.symm_apply_apply] at heq
    subst j
    intro hz
    apply Finsupp.mem_support_iff.mp hg
    rw [← D.coeff_slice, hz]
    simp
  · intro h
    obtain ⟨v, hv⟩ := support_nonempty_of_ne_zero h
    rw [Finsupp.mem_support_iff, D.coeff_slice] at hv
    exact Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hv, by simp⟩

/-- Decomposition of `u ∈ k[G]` as the finite sum of its dihedral pieces. -/
theorem sum_piece_slice (u : MonoidAlgebra k G) :
    (∑ i ∈ D.supportIndices u, D.piece i (D.slice i u)) = u := by
  apply D.ext_slice
  intro j
  rw [map_sum, Finset.sum_eq_single j]
  · simp [D.slice_piece]
  · intro i _ h
    simp [D.slice_piece, h]
  · intro h
    have hz := not_not.mp (mt (D.mem_supportIndices _ _).mpr h)
    simp [D.slice_piece, hz]

/-- Left multiplication by a scalar `f ∈ k[ℤ²]` scales every slice by `f`. -/
theorem slice_scalar_mul (f : LaurentPoly k) (u : MonoidAlgebra k G) (i : ℤ) :
    D.slice i (D.scalar k f * u) = f * D.slice i u := by
  have heq (j : ℤ) (h : LaurentPoly k) : D.scalar k f * D.piece j h = D.piece j (f * h) := by
    rw [piece, piece, map_mul, mul_assoc]
  conv_lhs => rw [← D.sum_piece_slice u, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [heq, D.slice_piece]
  · intro j _ h
    simp [heq, D.slice_piece, h]
  · intro h
    have hz := not_not.mp (mt (D.mem_supportIndices _ _).mpr h)
    simp [heq, D.slice_piece, hz]

/-- Slices of a scalar element `scalar f`. -/
theorem slice_scalar (f : LaurentPoly k) (i : ℤ) :
    D.slice i (D.scalar k f) = if (0 : ℤ) = i then f else 0 := by
  rw [← D.piece_zero, D.slice_piece]

/-- `scalar` is injective (preserves nonvanishing). -/
theorem scalar_ne_zero {f : LaurentPoly k} (hf : f ≠ 0) : D.scalar k f ≠ 0 := by
  intro hz
  have he := D.slice_scalar f 0
  rw [hz, map_zero, ite_eq_left rfl] at he
  exact hf he.symm

/-- Conjugation automorphism `twist i : k[ℤ²] ≃ₐ[k] k[ℤ²]` induced by `D.action i`. -/
noncomputable def twist (i : ℤ) : LaurentPoly k ≃ₐ[k] LaurentPoly k :=
  AddMonoidAlgebra.domCongr k k (D.action i)

/-- Commuting `lift i` past `scalar f` twists `f` by `D.twist i`. -/
theorem of_lift_mul_scalar (f : LaurentPoly k) (i : ℤ) :
    MonoidAlgebra.of k G (D.lift i) * D.scalar k f =
      D.scalar k (D.twist i f) * MonoidAlgebra.of k G (D.lift i) := by
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  simp [twist, D.scalar_single, MonoidAlgebra.of_apply, single_mul_single, D.act]

/-- Multiplication formula for two dihedral pieces. -/
theorem piece_mul_piece (f g : LaurentPoly k) (i j : ℤ) :
    D.piece i f * D.piece j g =
      D.piece (dihedralProd i j)
        (f * D.twist i g * AddMonoidAlgebra.single (D.coc i j) 1) := by
  rw [piece, piece, piece, ← mul_assoc, mul_assoc (D.scalar k f), D.of_lift_mul_scalar,
    ← mul_assoc, mul_assoc, ← map_mul (MonoidAlgebra.of k G), D.lift_mul,
    map_mul (MonoidAlgebra.of k G), map_mul, map_mul, D.scalar_single]
  simp only [MonoidAlgebra.of_apply, mul_assoc]

/-- Ore-style left denominator clearing for torus scalars across `k[G]`. -/
theorem clear_scalar (u : MonoidAlgebra k G) (f : LaurentPoly k) (hf : f ≠ 0) :
    ∃ v : MonoidAlgebra k G, ∃ g : LaurentPoly k,
      g ≠ 0 ∧ v * D.scalar k f = D.scalar k g * u := by
  classical
  rw [← D.sum_piece_slice u]
  generalize D.supportIndices u = s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v, g, hg, he⟩ := ih
    have hcomm : D.piece i (D.slice i u) * D.scalar k f =
        D.scalar k (D.twist i f) * D.piece i (D.slice i u) := by
      rw [piece, mul_assoc, D.of_lift_mul_scalar, ← mul_assoc, ← map_mul,
        mul_comm (D.slice i u), map_mul, mul_assoc]
    refine ⟨D.scalar k g * D.piece i (D.slice i u) + D.scalar k (D.twist i f) * v,
      g * D.twist i f, mul_ne_zero hg (by simpa using hf), ?_⟩
    rw [Finset.sum_insert hi, add_mul, mul_assoc, hcomm, mul_assoc _ v, he, mul_add, map_mul]
    simp only [← mul_assoc, ← map_mul, mul_comm (D.twist i f) g]

/-- A uniquely realized dihedral product index survives in `u * v`. -/
theorem slice_mul_ne_zero_of_unique (u v : MonoidAlgebra k G) (i j : ℤ)
    (hi : D.slice i u ≠ 0) (hj : D.slice j v ≠ 0)
    (huniq : ∀ x y, D.slice x u ≠ 0 → D.slice y v ≠ 0 →
      dihedralProd x y = dihedralProd i j → x = i ∧ y = j) :
    D.slice (dihedralProd i j) (u * v) ≠ 0 := by
  rw [← D.sum_piece_slice u, ← D.sum_piece_slice v, Finset.sum_mul, map_sum,
    Finset.sum_eq_single_of_mem i ((D.mem_supportIndices u i).mpr hi)]
  · rw [Finset.mul_sum, map_sum,
      Finset.sum_eq_single_of_mem j ((D.mem_supportIndices v j).mpr hj)]
    · rw [D.piece_mul_piece, D.slice_piece, ite_eq_left rfl]
      exact mul_ne_zero (mul_ne_zero hi (by simpa using hj)) (by simp)
    · intro y hy hne
      have hne' : dihedralProd i y ≠ dihedralProd i j := fun he ↦
        hne (huniq i y hi ((D.mem_supportIndices _ _).mp hy) he).2
      rw [D.piece_mul_piece, D.slice_piece, ite_eq_right hne']
  · intro x hx hne
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro y hy
    have hne' : dihedralProd x y ≠ dihedralProd i j := fun he ↦
      hne (huniq x y ((D.mem_supportIndices _ _).mp hx) ((D.mem_supportIndices _ _).mp hy) he).1
    rw [D.piece_mul_piece, D.slice_piece, ite_eq_right hne']

/-! ### Adjugate blocks and the alternating peeling step -/

/-- The `2 × 2`-type block element `f + g * lift (sign r)` in `k[G]`. -/
noncomputable def block (r : Bool) (f g : LaurentPoly k) : MonoidAlgebra k G :=
  D.scalar k f + D.piece (dihedralSign r) g

/-- Square of a generator lift in `k[G]` equals `scalar (monomialY)`. -/
theorem of_lift_sign_sq (r : Bool) :
    MonoidAlgebra.of k G (D.lift (dihedralSign r)) *
      MonoidAlgebra.of k G (D.lift (dihedralSign r)) =
    D.scalar k ((D.axis r).monomialY k) := by
  rw [← map_mul, D.lift_sign_sq, ReflectionAxis.monomialY, D.scalar_single, MonoidAlgebra.of_apply]

/-- Adjugate identity `block r f g * block r (σ f) (-g) = scalar (Δ_r(f, g))`. -/
theorem block_mul_adj (r : Bool) (f g : LaurentPoly k) :
    D.block r f g * D.block r ((D.axis r).flip f) (-g) =
      D.scalar k ((D.axis r).delta f g) := by
  have he (q : LaurentPoly k) :
      MonoidAlgebra.of k G (D.lift (dihedralSign r)) * D.scalar k q =
        D.scalar k ((D.axis r).flip q) * MonoidAlgebra.of k G (D.lift (dihedralSign r)) := by
    rw [D.of_lift_mul_scalar, twist, D.action_sign]
    rfl
  unfold block piece ReflectionAxis.delta
  rw [map_neg, neg_mul, ← sub_eq_add_neg, add_mul, mul_sub, mul_sub, mul_assoc, he,
    (D.axis r).flip_involutive, mul_assoc _ _ (D.scalar k g * _),
    ← mul_assoc (MonoidAlgebra.of k G (D.lift (dihedralSign r))), he,
    mul_assoc _ (MonoidAlgebra.of k G (D.lift (dihedralSign r))), D.of_lift_sign_sq,
    ← mul_assoc (D.scalar k g) (D.scalar k f), ← map_mul (D.scalar k) g f, mul_comm g f]
  simp only [← mul_assoc, ← map_mul, map_sub]
  rw [show g * (D.axis r).flip g * (D.axis r).monomialY k =
    (D.axis r).monomialY k * (D.axis r).flip g * g by ring]
  abel

private theorem slice_letter_mul (u : MonoidAlgebra k G) (r : Bool) (i : ℤ) :
    D.slice (dihedralSign r - i) (MonoidAlgebra.of k G (D.lift (dihedralSign r)) * u) =
      D.slice (dihedralSign r - i)
        (MonoidAlgebra.of k G (D.lift (dihedralSign r)) * D.piece i (D.slice i u)) := by
  conv_lhs => rw [← D.sum_piece_slice u, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · intro j _ h
    have hne : dihedralProd (dihedralSign r) j ≠ dihedralSign r - i := by
      cases r <;> simp [dihedralProd, dihedralSign] <;> omega
    rw [show MonoidAlgebra.of k G (D.lift (dihedralSign r)) =
        D.piece (dihedralSign r) (1 : LaurentPoly k) by simp [piece],
      D.piece_mul_piece, D.slice_piece, ite_eq_right hne]
  · intro h
    have hz := not_not.mp (mt (D.mem_supportIndices _ _).mpr h)
    simp [piece, hz]

/-- Paired slice formulas for left multiplication by `D.block r f g`. -/
theorem slice_block_mul (r : Bool) (f g : LaurentPoly k) (u : MonoidAlgebra k G) (i : ℤ)
    (hle : dihedralSign r * i ≤ 0) :
    D.slice i (D.block r f g * u) =
      f * D.slice i u +
        (D.axis r).monomialY k * g * (D.axis r).flip (D.slice (dihedralSign r - i) u) ∧
    D.slice (dihedralSign r - i) (D.block r f g * u) =
      f * D.slice (dihedralSign r - i) u + g * (D.axis r).flip (D.slice i u) := by
  have he (q : LaurentPoly k) :
      MonoidAlgebra.of k G (D.lift (dihedralSign r)) * D.scalar k q =
        D.scalar k ((D.axis r).flip q) * MonoidAlgebra.of k G (D.lift (dihedralSign r)) := by
    rw [D.of_lift_mul_scalar, twist, D.action_sign]
    rfl
  have hback := D.slice_letter_mul u r (dihedralSign r - i)
  rw [sub_sub_cancel] at hback
  have hturn (q : LaurentPoly k) :
      MonoidAlgebra.of k G (D.lift (dihedralSign r)) * D.piece i q =
        D.piece (dihedralSign r - i) ((D.axis r).flip q) := by
    rw [piece, ← mul_assoc, he, mul_assoc, ← map_mul (MonoidAlgebra.of k G),
      D.lift_reduced _ _ hle]
    rfl
  have hret (q : LaurentPoly k) :
      MonoidAlgebra.of k G (D.lift (dihedralSign r)) * D.piece (dihedralSign r - i) q =
        D.piece i ((D.axis r).flip q * (D.axis r).monomialY k) := by
    rw [piece, ← mul_assoc, he, ← D.lift_reduced _ _ hle, map_mul (MonoidAlgebra.of k G),
      mul_assoc, ← mul_assoc (MonoidAlgebra.of k G (D.lift (dihedralSign r))),
      ← map_mul (MonoidAlgebra.of k G), D.lift_sign_sq, piece, map_mul,
      ReflectionAxis.monomialY, D.scalar_single, MonoidAlgebra.of_apply, mul_assoc]
  unfold block
  rw [piece, add_mul, mul_assoc]
  simp only [map_add, D.slice_scalar_mul]
  rw [hback, hret, D.slice_piece, ite_eq_left rfl, D.slice_letter_mul u r i, hturn,
    D.slice_piece, ite_eq_left rfl]
  exact ⟨by ring, rfl⟩

/-- `HasLeftScalarInv u` means `v * u = scalar d` for some `v ∈ k[G]` and nonzero `d ∈ k[ℤ²]`. -/
def HasLeftScalarInv (u : MonoidAlgebra k G) : Prop :=
  ∃ (v : MonoidAlgebra k G) (d : LaurentPoly k), d ≠ 0 ∧ v * u = D.scalar k d

/-- `HasPeak u r m` means `u` has maximum dihedral length `m`, attained at `dihedralEndpt r m`. -/
def HasPeak (u : MonoidAlgebra k G) (r : Bool) (m : ℕ) : Prop :=
  D.slice (dihedralEndpt r m) u ≠ 0 ∧ ∀ i, D.slice i u ≠ 0 → i.natAbs ≤ m

/-- `IsSingleCoset u` means `u` is supported in at most one dihedral coset of `L`. -/
def IsSingleCoset (u : MonoidAlgebra k G) : Prop :=
  ∃ i, ∀ j, D.slice j u ≠ 0 → j = i

/-- Any element with a left scalar inverse is nonzero. -/
theorem HasLeftScalarInv.ne_zero {u : MonoidAlgebra k G} (h : D.HasLeftScalarInv u) : u ≠ 0 := by
  obtain ⟨v, d, hd, he⟩ := h
  intro hz
  rw [hz, mul_zero] at he
  exact D.scalar_ne_zero hd he.symm

/-- Every nonzero element of `k[G]` has a dihedral peak `(r, m)`. -/
theorem exists_hasPeak {u : MonoidAlgebra k G} (hu : u ≠ 0) :
    ∃ r m, D.HasPeak u r m := by
  classical
  have hne : (D.supportIndices u).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hu
    apply D.ext_slice
    intro i
    by_contra hi
    rw [map_zero] at hi
    have hmem : i ∈ D.supportIndices u := (D.mem_supportIndices u i).mpr hi
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (D.supportIndices u) Int.natAbs hne
  have hxz : D.slice x u ≠ 0 := (D.mem_supportIndices u x).mp hx
  have hop : ∃ t, dihedralEndpt t x.natAbs = x := by
    by_cases hneg : x < 0
    · exact ⟨false, by simp [dihedralEndpt, dihedralSign, abs_of_neg hneg]⟩
    · exact ⟨true, by simp [dihedralEndpt, dihedralSign, abs_of_nonneg (le_of_not_gt hneg)]⟩
  obtain ⟨t, ht⟩ := hop
  exact ⟨t, x.natAbs, ht.symm ▸ hxz, fun j hj ↦ hmax j ((D.mem_supportIndices u j).mpr hj)⟩

/-- **Unique peak side**: a left-invertible element of positive peak length `m + 1` cannot be
nonzero at both opposite endpoints `±(m + 1)`. -/
theorem not_slice_opposite_peak {u : MonoidAlgebra k G} {r : Bool} {m : ℕ}
    (hinv : D.HasLeftScalarInv u) (hpeak : D.HasPeak u r (m + 1)) :
    D.slice (dihedralEndpt (!r) (m + 1)) u = 0 := by
  by_contra hopp
  obtain ⟨v, d, hd, he⟩ := hinv
  have hvn : v ≠ 0 := fun hz ↦ D.scalar_ne_zero hd (by rw [← he, hz, zero_mul])
  obtain ⟨t, n, hvt, hvb⟩ := D.exists_hasPeak hvn
  let i := dihedralEndpt t n
  have hopposite : ∃ j, D.slice j u ≠ 0 ∧
      (dihedralProd i j = (n : ℤ) + m + 1 ∨ dihedralProd i j = -((n : ℤ) + m + 1)) := by
    have hopt : ∀ j, j = (m : ℤ) + 1 ∨ j = -((m : ℤ) + 1) → D.slice j u ≠ 0 := by
      intro j hj
      have hq : j = dihedralEndpt r (m + 1) ∨ j = dihedralEndpt (!r) (m + 1) := by
        cases r <;> simp [dihedralEndpt, dihedralSign] <;> omega
      exact hq.elim (fun l ↦ l.symm ▸ hpeak.1) (fun l ↦ l.symm ▸ hopp)
    by_cases hi : i % 2 = 0
    · refine ⟨if 0 ≤ i then (m : ℤ) + 1 else -((m : ℤ) + 1), hopt _ (by split <;> omega), ?_⟩
      rw [dihedralProd, ite_eq_left hi]
      have haux : i = n ∨ i = -(n : ℤ) := by cases t <;> simp [i, dihedralEndpt, dihedralSign]
      split <;> omega
    · refine ⟨if 0 ≤ i then -((m : ℤ) + 1) else (m : ℤ) + 1, hopt _ (by split <;> omega), ?_⟩
      rw [dihedralProd, ite_eq_right hi]
      have haux : i = n ∨ i = -(n : ℤ) := by cases t <;> simp [i, dihedralEndpt, dihedralSign]
      split <;> omega
  obtain ⟨j, hj, hprod⟩ := hopposite
  have hnz := D.slice_mul_ne_zero_of_unique v u i j hvt hj fun x y hx hy heq ↦ by
    have hbx := hvb x hx
    have hby := hpeak.2 y hy
    have hbi := hvb i hvt
    have hbj := hpeak.2 j hj
    unfold dihedralProd at heq hprod
    split_ifs at heq hprod <;> omega
  rw [he, D.slice_scalar, ite_eq_right (by omega)] at hnz
  exact hnz rfl

/-- Left adjugate peeling operator `B_r(σ f, -g) * u`. -/
noncomputable def peel (r : Bool) (f g : LaurentPoly k) (u : MonoidAlgebra k G) :
    MonoidAlgebra k G :=
  D.block r ((D.axis r).flip f) (-g) * u

/-- Rebuilding `u` from `D.peel r f g u` multiplies `u` by `scalar (Δ_r(f, g))`. -/
theorem block_mul_peel (u : MonoidAlgebra k G) (r : Bool) (f g : LaurentPoly k) :
    D.block r f g * D.peel r f g u = D.scalar k ((D.axis r).delta f g) * u := by
  rw [peel, ← mul_assoc, D.block_mul_adj]

/-- Peeling preserves `HasLeftScalarInv` whenever `g ≠ 0`. -/
theorem hasLeftScalarInv_peel {u : MonoidAlgebra k G} (h : D.HasLeftScalarInv u) (r : Bool)
    (f : LaurentPoly k) {g : LaurentPoly k} (hg : g ≠ 0) :
    D.HasLeftScalarInv (D.peel r f g u) := by
  obtain ⟨v, d, hd, he⟩ := h
  obtain ⟨w, z, hz, hcl⟩ := D.clear_scalar v _ ((D.axis r).delta_bound f hg).1
  refine ⟨w * D.block r f g, z * d, mul_ne_zero hz hd, ?_⟩
  rw [peel, ← mul_assoc, mul_assoc w, D.block_mul_adj, hcl, mul_assoc, he, map_mul]

/-- **Alternating peeling step**: peeling a peak of length `m + 1` on side `r` yields a
left-invertible element with peak of length `m` on the opposite side `!r`. -/
theorem peel_step {u : MonoidAlgebra k G} {r : Bool} {m : ℕ}
    (hinv : D.HasLeftScalarInv u) (hpeak : D.HasPeak u r (m + 1)) :
    ∃ f g : LaurentPoly k, g ≠ 0 ∧
      D.HasLeftScalarInv (D.peel r f g u) ∧ D.HasPeak (D.peel r f g u) (!r) m := by
  let i := dihedralEndpt (!r) m
  let j := dihedralEndpt r (m + 1)
  have hij : dihedralSign r - i = j := by
    cases r <;> simp [i, j, dihedralEndpt, dihedralSign] <;> omega
  have hle : dihedralSign r * i ≤ 0 := by cases r <;> simp [i, dihedralEndpt, dihedralSign]
  let f := D.slice i u
  let g := D.slice j u
  have hg : g ≠ 0 := hpeak.1
  refine ⟨f, g, hg, D.hasLeftScalarInv_peel hinv r f hg, ?_, ?_⟩
  · have ha := (D.slice_block_mul r ((D.axis r).flip f) (-g) u i hle).1
    rw [hij] at ha
    change D.slice i (D.peel r f g u) ≠ 0
    rw [peel, ha, show D.slice i u = f from rfl, show D.slice j u = g from rfl]
    convert ((D.axis r).delta_bound f hg).1 using 1
    unfold ReflectionAxis.delta
    ring
  · intro x hx
    have hno := D.not_slice_opposite_peak hinv hpeak
    have hmiss (v : ℤ) (hb : m + 1 < v.natAbs ∨ v = dihedralEndpt (!r) (m + 1)) :
        D.slice v u = 0 := by
      by_contra hv
      rcases hb with hl | rfl
      · exact (not_lt.mpr (hpeak.2 v hv)) hl
      · exact hv hno
    by_contra! hlt
    apply hx
    unfold peel
    by_cases hsx : dihedralSign r * x ≤ 0
    · rw [(D.slice_block_mul _ _ _ _ x hsx).1,
        hmiss x (by cases r <;> simp [dihedralEndpt, dihedralSign] at * <;> omega),
        hmiss (dihedralSign r - x) (by cases r <;> simp [dihedralSign] at * <;> omega)]
      simp [ReflectionAxis.flip]
    have hl' : dihedralSign r * (dihedralSign r - x) ≤ 0 := by
      cases r <;> simp [dihedralSign] at * <;> omega
    have ha := (D.slice_block_mul r ((D.axis r).flip f) (-g) u (dihedralSign r - x) hl').2
    rw [sub_sub_cancel] at ha
    rw [ha]
    by_cases hxe : x = j
    · rw [hxe, show dihedralSign r - j = i by omega, show D.slice i u = f from rfl,
        show D.slice j u = g from rfl]
      ring
    have ho : m + 1 < x.natAbs := by
      cases r <;> simp [j, dihedralSign, dihedralEndpt] at hxe hsx <;> omega
    rw [hmiss x (.inl ho),
      hmiss (dihedralSign r - x) (by cases r <;> simp [dihedralEndpt, dihedralSign] at * <;> omega)]
    simp [ReflectionAxis.flip]

/-- Multiplying a single-coset element on the left by a pure reflection block `B_r(0, g)` keeps it
in a single coset. -/
theorem isSingleCoset_block_zero {u : MonoidAlgebra k G} (h : D.IsSingleCoset u)
    (r : Bool) (g : LaurentPoly k) : D.IsSingleCoset (D.block r 0 g * u) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨dihedralSign r - i, fun j hj ↦ ?_⟩
  by_contra hne
  have hnil : D.slice (dihedralSign r - j) u = 0 := by
    by_contra hn
    have := hi _ hn
    omega
  apply hj
  by_cases hl : dihedralSign r * j ≤ 0
  · rw [(D.slice_block_mul r 0 g u j hl).1, hnil]
    simp [ReflectionAxis.flip]
  have hle : dihedralSign r * (dihedralSign r - j) ≤ 0 := by
    cases r <;> simp [dihedralSign] at hl ⊢ <;> omega
  have he := (D.slice_block_mul r 0 g u _ hle).2
  rw [sub_sub_cancel] at he
  rw [he, hnil]
  simp [ReflectionAxis.flip]

/-- Canceling a nonzero scalar factor preserves `IsSingleCoset`. -/
theorem isSingleCoset_of_scalar_mul {u : MonoidAlgebra k G} {d : LaurentPoly k} (hd : d ≠ 0)
    (h : D.IsSingleCoset (D.scalar k d * u)) : D.IsSingleCoset u := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j hj ↦ hi _ ?_⟩
  rw [D.slice_scalar_mul]
  exact mul_ne_zero hd hj

/-- Every element supported in a single coset equals that single dihedral piece. -/
theorem eq_piece_of_isSingleCoset {u : MonoidAlgebra k G} {i : ℤ}
    (h : ∀ j, D.slice j u ≠ 0 → j = i) : u = D.piece i (D.slice i u) := by
  apply D.ext_slice
  intro j
  rw [D.slice_piece]
  by_cases hq : i = j
  · rw [hq, ite_eq_left rfl]
  · rw [ite_eq_right hq]
    by_contra hn
    exact hq (h j hn).symm

/-- Every unit of `k[G]` confined to a single dihedral coset is a monomial. -/
theorem monomial_of_isSingleCoset {u v : MonoidAlgebra k G}
    (hsingle : D.IsSingleCoset u) (huv : u * v = 1) :
    ∃ g c, u = MonoidAlgebra.single g c := by
  obtain ⟨i, hi⟩ := hsingle
  have hpiece : u = D.piece i (D.slice i u) := D.eq_piece_of_isSingleCoset hi
  have hdiv : D.slice i u ∣ D.slice 0 (u * v) := by
    conv_rhs => rw [hpiece, piece, mul_assoc, D.slice_scalar_mul]
    exact dvd_mul_right _ _
  have horigin : D.slice 0 (1 : MonoidAlgebra k G) = (1 : LaurentPoly k) := by
    simpa using D.slice_scalar (1 : LaurentPoly k) 0
  rw [huv, horigin] at hdiv
  obtain ⟨x, c, he⟩ := single_of_isUnit (isUnit_of_dvd_one hdiv)
  refine ⟨D.pos (x, i), c, ?_⟩
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_single]
  ext z
  obtain ⟨⟨w, j⟩, rfl⟩ := D.pos.surjective z
  rw [← D.coeff_slice]
  by_cases heq : j = i
  · subst j
    rw [he, AddMonoidAlgebra.coeff_single]
    by_cases hw : w = x
    · subst w; simp
    have hsep : D.pos (w, i) ≠ D.pos (x, i) :=
      fun hs ↦ hw (congrArg Prod.fst (D.pos.injective hs))
    rw [Finsupp.single_eq_of_ne hw, Finsupp.single_eq_of_ne hsep]
  · have hnz : D.pos (w, j) ≠ D.pos (x, i) :=
      fun hs ↦ heq (congrArg Prod.snd (D.pos.injective hs))
    have hz : D.slice j u = 0 := by
      by_contra hn
      exact heq (hi _ hn)
    simp [hz, Finsupp.single_eq_of_ne hnz]

end GroupRingOps

/-! ### Construction of `DihedralCoords G` from normalized reflection lifts -/

section FromLifts

universe u

variable {G : Type u} [Group G] (π : G →* DihedralGroup 0)
  (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
  (Ls : ReflectionLift π e (DihedralGroup.sr 0))
  (Lt : ReflectionLift π e (DihedralGroup.sr 1))

/-- Reflection generator indexed by `Bool` (`true` for `s`, `false` for `t`). -/
def genOf (r : Bool) : G := if r then Ls.gen else Lt.gen

/-- Reflection axis indexed by `Bool` (`true` for `s`, `false` for `t`). -/
def axisOf (r : Bool) : ReflectionAxis := if r then Ls.axis else Lt.axis

/-- Alternating word of length `n` starting with `genOf r`. -/
def wordOf : ℕ → Bool → G
  | 0, _ => 1
  | n + 1, r => genOf π e Ls Lt r * wordOf n (!r)

/-- Reduced coset lift indexed by signed length `i : ℤ`. -/
def liftOf (i : ℤ) : G := wordOf π e Ls Lt i.natAbs (decide (0 < i))

/-- `liftOf (dihedralSign r) = genOf r`. -/
theorem liftOf_sign (r : Bool) :
    liftOf π e Ls Lt (dihedralSign r) = genOf π e Ls Lt r := by
  cases r <;> simp [liftOf, wordOf, dihedralSign]

/-- Reduced multiplication law for `liftOf`. -/
theorem liftOf_reduced (r : Bool) (i : ℤ) (hi : dihedralSign r * i ≤ 0) :
    liftOf π e Ls Lt (dihedralSign r) * liftOf π e Ls Lt i =
      liftOf π e Ls Lt (dihedralSign r - i) := by
  rw [liftOf_sign]
  cases r
  · simp only [dihedralSign, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    have hneg : ¬ (i < -1) := by omega
    have habs : ((-1 : ℤ) - i).natAbs = i.natAbs + 1 := by omega
    by_cases h0 : i = 0
    · subst h0; simp [liftOf, wordOf]
    · have hpos : 0 < i := by omega
      simp [liftOf, hpos, hneg, habs, wordOf]
  · simp only [dihedralSign, ↓reduceIte] at hi ⊢
    have hpos : i < 1 := by omega
    have habs : ((1 : ℤ) - i).natAbs = i.natAbs + 1 := by omega
    by_cases h0 : i = 0
    · subst h0; simp [liftOf, wordOf]
    · have hneg : ¬ (0 < i) := by omega
      simp [liftOf, hpos, hneg, habs, wordOf]

private theorem proj_genOf (r : Bool) :
    π (genOf π e Ls Lt r) = dihedralOfInt (dihedralSign r) := by
  rw [dihedralOfInt_sign]
  cases r
  · simp [genOf, Lt.proj]
  · simp [genOf, Ls.proj]

private theorem proj_wordOf (n : ℕ) (r : Bool) :
    π (wordOf π e Ls Lt n r) = dihedralOfInt (dihedralEndpt r n) := by
  induction n generalizing r with
  | zero => simp [wordOf, dihedralEndpt, dihedralOfInt_zero]
  | succ n ih =>
    rw [wordOf, map_mul, proj_genOf, ih (!r), ← dihedralOfInt_prod]
    congr 1
    cases r <;> simp [dihedralProd, dihedralSign, dihedralEndpt] <;> omega

private theorem proj_liftOf (i : ℤ) : π (liftOf π e Ls Lt i) = dihedralOfInt i := by
  rw [liftOf, proj_wordOf]
  congr 1
  by_cases h : 0 < i
  · simp [h, dihedralEndpt, dihedralSign, abs_of_pos h]
  · simp [h, dihedralEndpt, dihedralSign, abs_of_nonpos (by omega : i ≤ 0)]

/-- Every group element multiplied by the inverse of its dihedral lift lies in `π.ker`. -/
theorem mul_lift_inv_mem_ker (g : G) :
    g * (liftOf π e Ls Lt (dihedralOfInt.symm (π g)))⁻¹ ∈ π.ker := by
  change π (g * (liftOf π e Ls Lt (dihedralOfInt.symm (π g)))⁻¹) = 1
  rw [map_mul, map_inv, proj_liftOf, Equiv.apply_symm_apply, mul_inv_cancel]

/-- Coordinate bijection `Lattice × ℤ ≃ G` induced by `π`, `e`, `Ls`, and `Lt`. -/
noncomputable def posOf : (Lattice × ℤ) ≃ G where
  toFun p := latticeHom π.ker e (Multiplicative.ofAdd p.1) * liftOf π e Ls Lt p.2
  invFun g :=
    let i := dihedralOfInt.symm (π g)
    let v := Multiplicative.toAdd (latticeEquiv π.ker e
      ⟨g * (liftOf π e Ls Lt i)⁻¹, mul_lift_inv_mem_ker π e Ls Lt g⟩)
    (v, i)
  left_inv p := by
    obtain ⟨v, i⟩ := p
    have hπ : π (latticeHom π.ker e (Multiplicative.ofAdd v) * liftOf π e Ls Lt i) =
        dihedralOfInt i := by
      rw [map_mul, show π (latticeHom π.ker e (Multiplicative.ofAdd v)) = 1 from
        latticeHom_mem π.ker e v, one_mul, proj_liftOf]
    have hi : dihedralOfInt.symm
        (π (latticeHom π.ker e (Multiplicative.ofAdd v) * liftOf π e Ls Lt i)) = i := by
      rw [hπ, Equiv.symm_apply_apply]
    refine Prod.ext ?_ hi
    dsimp only
    simp only [hi, mul_inv_cancel_right]
    have hsub : ∀ h, (⟨latticeHom π.ker e (Multiplicative.ofAdd v), h⟩ : π.ker) =
        (latticeEquiv π.ker e).symm (Multiplicative.ofAdd v) := fun _ ↦ Subtype.ext rfl
    rw [hsub]
    simp
  right_inv g := by
    dsimp only
    set i := dihedralOfInt.symm (π g)
    have hmem := mul_lift_inv_mem_ker π e Ls Lt g
    change ((latticeEquiv π.ker e).symm (Multiplicative.ofAdd
      (Multiplicative.toAdd (latticeEquiv π.ker e ⟨g * (liftOf π e Ls Lt i)⁻¹, hmem⟩))) : G) *
      liftOf π e Ls Lt i = g
    simp [mul_assoc]

/-- Conjugation action of `liftOf i` on `Lattice`. -/
noncomputable def actionOf (i : ℤ) : Lattice ≃+ Lattice where
  toFun := matMap (QuantitativeCollision.conjMatrix π.ker e (liftOf π e Ls Lt i))
  invFun := matMap (QuantitativeCollision.conjMatrix π.ker e (liftOf π e Ls Lt i)⁻¹)
  left_inv v := by
    rw [← matMap_mul, ← conjMatrix_mul, inv_mul_cancel, conjMatrix_one, matMap_one]
  right_inv v := by
    rw [← matMap_mul, ← conjMatrix_mul, mul_inv_cancel, conjMatrix_one, matMap_one]
  map_add' v w := map_add _ v w

/-- The cocycle defect of `liftOf i * liftOf j` lies in `π.ker`. -/
theorem coc_mem_ker (i j : ℤ) :
    liftOf π e Ls Lt i * liftOf π e Ls Lt j *
      (liftOf π e Ls Lt (dihedralProd i j))⁻¹ ∈ π.ker := by
  change π (liftOf π e Ls Lt i * liftOf π e Ls Lt j *
    (liftOf π e Ls Lt (dihedralProd i j))⁻¹) = 1
  rw [map_mul, map_mul, map_inv, proj_liftOf, proj_liftOf, proj_liftOf,
    dihedralOfInt_prod, mul_inv_cancel]

/-- Cocycle of `liftOf` in `Lattice`. -/
noncomputable def cocOf (i j : ℤ) : Lattice :=
  Multiplicative.toAdd (latticeEquiv π.ker e
    ⟨liftOf π e Ls Lt i * liftOf π e Ls Lt j * (liftOf π e Ls Lt (dihedralProd i j))⁻¹,
      coc_mem_ker π e Ls Lt i j⟩)

/-- Canonical `DihedralCoords G` built directly from the quotient map `π : G →* DihedralGroup 0`
and two normalized reflection lifts `Ls, Lt` (uniform across positive and negative traces). -/
noncomputable def ofReflectionLifts : DihedralCoords G where
  axis := axisOf π e Ls Lt
  tr := latticeHom π.ker e
  lift := liftOf π e Ls Lt
  lift_zero := rfl
  pos := posOf π e Ls Lt
  pos_apply _ _ := rfl
  action := actionOf π e Ls Lt
  act i v := mul_latticeHom π.ker e (liftOf π e Ls Lt i) v
  coc := cocOf π e Ls Lt
  lift_mul i j := by
    change liftOf π e Ls Lt i * liftOf π e Ls Lt j =
      ((latticeEquiv π.ker e).symm (Multiplicative.ofAdd (cocOf π e Ls Lt i j)) : G) *
        liftOf π e Ls Lt (dihedralProd i j)
    dsimp [cocOf]
    simp [mul_assoc]
  action_sign r := by
    ext v
    · change (matMap (QuantitativeCollision.conjMatrix π.ker e
          (liftOf π e Ls Lt (dihedralSign r))) v).1 = ((axisOf π e Ls Lt r).σ v).1
      rw [liftOf_sign]
      cases r
      · simp [genOf, axisOf, Lt.mat_eq]
      · simp [genOf, axisOf, Ls.mat_eq]
    · change (matMap (QuantitativeCollision.conjMatrix π.ker e
          (liftOf π e Ls Lt (dihedralSign r))) v).2 = ((axisOf π e Ls Lt r).σ v).2
      rw [liftOf_sign]
      cases r
      · simp [genOf, axisOf, Lt.mat_eq]
      · simp [genOf, axisOf, Ls.mat_eq]
  lift_sign_sq r := by
    rw [liftOf_sign]
    cases r
    · exact Lt.sq
    · exact Ls.sq
  lift_reduced := liftOf_reduced π e Ls Lt

end FromLifts

end DihedralCoords

end Flagship2
