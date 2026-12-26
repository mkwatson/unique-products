module

public import Order.UnitGen.CoxeterWord
public import Order.UnitGen.RealLaurentWidth
public import Mathlib.Algebra.MonoidAlgebra.Lift

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Universal Coxeter coordinates on `k[G]` and the tree peeling step

Constructs the free `LaurentPoly k n`-module decomposition of `MonoidAlgebra k G` for a universal
Coxeter extension `1 → ℤⁿ → G → UniversalCoxeter ι → 1` (`CoxeterExt`), and proves that every
left-scalar-invertible element of positive word length has a unique leading letter
(`exists_hasPeak`) and drops word length by one under a single left adjugate block
`B_i(σ_i f, -g)` (`peel_step`). The peeling relation is extracted from the top two length strata
of the left inverse `v * u = scalar d`, while clearing the scalar determinant across `v` preserves
two-sided scalar invertibility.
-/

@[expose] public section

namespace UnitGen

open Finset MonoidAlgebra

universe u

/-- Data of a group extension `1 → ℤⁿ → G → UniversalCoxeter ι → 1` with reflection lifts. -/
structure CoxeterExt (G : Type u) [Group G] (ι : Type*) (n : ℕ) where
  /-- Projection homomorphism onto `UniversalCoxeter ι`. -/
  π : G →* UniversalCoxeter ι
  /-- Identification of `π.ker` with `Multiplicative (Fin n → ℤ)`. -/
  e : π.ker ≃* Multiplicative (Fin n → ℤ)
  /-- Chosen lifts of the canonical involution generators. -/
  a : ι → G
  /-- Each lift projects to the corresponding canonical generator. -/
  ha : ∀ i, π (a i) = universalGen i

namespace CoxeterExt

variable {G : Type u} [Group G] {ι : Type*} {n : ℕ} (C : CoxeterExt G ι n)

/-! ### Lattice embedding, word lifts, and conjugation -/

/-- Lattice embedding `(Fin n → ℤ) → G` landing in `C.π.ker`. -/
def lat (v : Fin n → ℤ) : G := (C.e.symm (Multiplicative.ofAdd v)).1

@[simp]
theorem lat_zero : C.lat 0 = 1 := by change (C.e.symm 1).1 = 1; simp

theorem lat_add (u v : Fin n → ℤ) : C.lat (u + v) = C.lat u * C.lat v := by
  change (C.e.symm (Multiplicative.ofAdd (u + v))).1 =
    (C.e.symm (Multiplicative.ofAdd u)).1 * (C.e.symm (Multiplicative.ofAdd v)).1
  rw [ofAdd_add, map_mul]; rfl

theorem lat_neg (v : Fin n → ℤ) : C.lat (-v) = (C.lat v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← C.lat_add, neg_add_cancel, C.lat_zero])

@[simp]
theorem proj_lat (v : Fin n → ℤ) : C.π (C.lat v) = 1 := (C.e.symm (Multiplicative.ofAdd v)).2

theorem lat_injective : Function.Injective C.lat := fun _ _ h ↦
  Multiplicative.ofAdd.injective (C.e.symm.injective (Subtype.ext h))

/-- Additive conjugation automorphism `σ_g` on `Fin n → ℤ`. -/
def sigma (g : G) : (Fin n → ℤ) ≃+ (Fin n → ℤ) := conjAddEquiv C.π C.e g

/-- Translation vector of `C.a i ^ 2 ∈ C.π.ker`. -/
def sqVec (i : ι) : Fin n → ℤ :=
  squareVec C.π C.e (C.a i) (by rw [map_pow, C.ha i, universalGen_sq])

theorem lat_sqVec (i : ι) : C.lat (C.sqVec i) = C.a i * C.a i := by
  unfold lat sqVec squareVec; simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, sq]

theorem mul_lat (g : G) (v : Fin n → ℤ) : g * C.lat v = C.lat (C.sigma g v) * g := by
  unfold lat sigma conjAddEquiv
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, ofAdd_toAdd, MulEquiv.symm_apply_apply]; group

theorem sigma_mul (g h : G) (v : Fin n → ℤ) : C.sigma (g * h) v = C.sigma g (C.sigma h v) :=
  C.lat_injective (mul_right_cancel (b := g * h) (by
    calc C.lat (C.sigma (g * h) v) * (g * h) = g * (h * C.lat v) := by rw [← C.mul_lat, mul_assoc]
      _ = C.lat (C.sigma g (C.sigma h v)) * (g * h) := by
          rw [C.mul_lat, ← mul_assoc, C.mul_lat, mul_assoc]))

@[simp]
theorem sigma_one (v : Fin n → ℤ) : C.sigma 1 v = v :=
  C.lat_injective (by simpa using (C.mul_lat 1 v).symm)

theorem sigma_lat (u v : Fin n → ℤ) : C.sigma (C.lat u) v = v :=
  C.lat_injective (mul_right_cancel (b := C.lat u) (by
    rw [← C.mul_lat, ← C.lat_add, ← C.lat_add, add_comm]))

theorem sigma_gen_involutive (i : ι) (v : Fin n → ℤ) :
    C.sigma (C.a i) (C.sigma (C.a i) v) = v := by
  rw [← C.sigma_mul, ← C.lat_sqVec, C.sigma_lat]

section DecidableLift

variable [DecidableEq ι]

/-- Canonical section `UniversalCoxeter ι → G` multiplying the chosen lifts along the reduced
word. -/
def lift (w : UniversalCoxeter ι) : G := ((wordList w).map C.a).prod

@[simp] theorem lift_one : C.lift 1 = 1 := by simp [lift]
@[simp] theorem lift_gen (i : ι) : C.lift (universalGen i) = C.a i := by simp [lift]

@[simp]
theorem proj_lift (w : UniversalCoxeter ι) : C.π (C.lift w) = w := by
  unfold lift
  rw [map_list_prod, List.map_map, show C.π ∘ C.a = universalGen from funext C.ha]
  exact evalRed_redWordEquiv w

theorem lift_mul_of_wordLen_add {u v : UniversalCoxeter ι}
    (h : wordLen (u * v) = wordLen u + wordLen v) : C.lift (u * v) = C.lift u * C.lift v := by
  unfold lift; rw [wordList_mul_of_wordLen_add h, List.map_append, List.prod_append]

theorem lift_gen_mul_of_head_ne {i : ι} {w : UniversalCoxeter ι}
    (hhead : (wordList w).head? ≠ some i) : C.lift (universalGen i * w) = C.a i * C.lift w := by
  unfold lift; rw [wordList_gen_mul_of_head_ne hhead, List.map_cons, List.prod_cons]

theorem lift_gen_mul_of_head {i : ι} {w : UniversalCoxeter ι} {t : List ι}
    (hw : wordList w = i :: t) :
    C.a i * C.lift w = C.lat (C.sqVec i) * C.lift (universalGen i * w) := by
  unfold lift
  rw [hw, wordList_gen_mul_of_head hw, List.map_cons, List.prod_cons, ← mul_assoc, C.lat_sqVec]

theorem lift_mul_gen_of_last_ne {i : ι} {w : UniversalCoxeter ι}
    (hlast : (wordList w).getLast? ≠ some i) : C.lift (w * universalGen i) = C.lift w * C.a i := by
  unfold lift
  rw [wordList_mul_gen_of_last_ne hlast, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]

theorem lift_mul_gen_of_last {i : ι} {w : UniversalCoxeter ι} {p : List ι}
    (hw : wordList w = p ++ [i]) :
    C.lift w * C.a i = C.lift (w * universalGen i) * C.lat (C.sqVec i) := by
  unfold lift
  rw [hw, wordList_mul_gen_of_last hw, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, mul_assoc, C.lat_sqVec]

/-- The lattice coordinate `v ∈ ℤⁿ` of an element `g = C.lat v * C.lift (C.π g)`. -/
def coordV (g : G) : Fin n → ℤ :=
  Multiplicative.toAdd (C.e ⟨g * (C.lift (C.π g))⁻¹, by simp⟩)

theorem lat_coordV_mul_lift (g : G) : C.lat (C.coordV g) * C.lift (C.π g) = g := by
  unfold lat coordV; simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply]; group

/-- Cocycle translation vector `cocycle u v ∈ ℤⁿ` satisfying
`C.lift u * C.lift v = C.lat (C.cocycle u v) * C.lift (u * v)`. -/
def cocycle (u v : UniversalCoxeter ι) : Fin n → ℤ := C.coordV (C.lift u * C.lift v)

theorem lift_mul_lift (u v : UniversalCoxeter ι) :
    C.lift u * C.lift v = C.lat (C.cocycle u v) * C.lift (u * v) := by
  simpa [cocycle] using (C.lat_coordV_mul_lift (C.lift u * C.lift v)).symm

theorem cocycle_eq_zero_of_wordLen_add {u v : UniversalCoxeter ι}
    (h : wordLen (u * v) = wordLen u + wordLen v) : C.cocycle u v = 0 :=
  C.lat_injective (mul_right_cancel (b := C.lift (u * v))
    (by rw [← C.lift_mul_lift, C.lat_zero, one_mul, C.lift_mul_of_wordLen_add h]))

theorem coordV_lat_mul_lift (v : Fin n → ℤ) (w : UniversalCoxeter ι) :
    C.coordV (C.lat v * C.lift w) = v :=
  C.lat_injective (mul_right_cancel (b := C.lift w)
    (by simpa using C.lat_coordV_mul_lift (C.lat v * C.lift w)))

/-! ### Group ring `k[G]` as a left `k[ℤⁿ]`-module -/

section GroupRing

variable {k : Type*} [Field k]

/-- Embedding `k[ℤⁿ] →+* k[G]` induced by `C.lat`. -/
noncomputable def scalar (k : Type*) [Field k] : LaurentPoly k n →+* MonoidAlgebra k G :=
  (AddMonoidAlgebra.lift k (MonoidAlgebra k G) (Fin n → ℤ)
    { toFun := fun v ↦ MonoidAlgebra.of k G (C.lat (Multiplicative.toAdd v))
      map_one' := by change MonoidAlgebra.of k G (C.lat 0) = 1; rw [C.lat_zero, map_one]
      map_mul' := fun u v ↦ by simp [toAdd_mul, C.lat_add] }).toRingHom

omit [DecidableEq ι] in
@[simp]
theorem scalar_single (v : Fin n → ℤ) (r : k) :
    C.scalar k (AddMonoidAlgebra.single v r) = MonoidAlgebra.single (C.lat v) r := by
  unfold scalar
  change AddMonoidAlgebra.lift k (MonoidAlgebra k G) (Fin n → ℤ) _ (AddMonoidAlgebra.single v r) = _
  rw [AddMonoidAlgebra.lift_single]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  simp [toAdd_ofAdd, MonoidAlgebra.of_apply]

omit [DecidableEq ι] in
private theorem scalar_smul (r : k) (a : LaurentPoly k n) :
    C.scalar k (r • a) = r • C.scalar k a := by
  rw [← smul_one_mul r a, map_mul, ← smul_one_mul r (C.scalar k a)]
  congr 1
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one,
    C.scalar_single, C.lat_zero, MonoidAlgebra.one_def]
  simp

/-- Conjugation automorphism `twist g` on `k[ℤⁿ]` induced by `C.sigma g`. -/
noncomputable def twist (g : G) : LaurentPoly k n ≃+* LaurentPoly k n :=
  flipPoly (k := k) (C.sigma g)

omit [DecidableEq ι] in
theorem twist_mul (g h : G) (f : LaurentPoly k n) :
    C.twist (k := k) (g * h) f = C.twist g (C.twist h f) := by
  apply AddMonoidAlgebra.coeff_injective; ext v
  change (AddMonoidAlgebra.domCongr k k (C.sigma (g * h)) f).coeff v =
    (AddMonoidAlgebra.domCongr k k (C.sigma g) (AddMonoidAlgebra.domCongr k k (C.sigma h) f)).coeff v
  rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr]
  congr 1; apply (C.sigma (g * h)).injective
  rw [AddEquiv.apply_symm_apply, C.sigma_mul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

omit [DecidableEq ι] in
@[simp]
theorem twist_one (f : LaurentPoly k n) : C.twist (k := k) 1 f = f := by
  apply AddMonoidAlgebra.coeff_injective; ext v
  change (AddMonoidAlgebra.domCongr k k (C.sigma 1) f).coeff v = f.coeff v
  rw [AddMonoidAlgebra.coeff_domCongr]
  congr 1; apply (C.sigma 1).injective; rw [AddEquiv.apply_symm_apply, C.sigma_one]

omit [DecidableEq ι] in
theorem twist_gen_involutive (i : ι) (f : LaurentPoly k n) :
    C.twist (k := k) (C.a i) (C.twist (C.a i) f) = f :=
  flipPoly_involutive (C.sigma_gen_involutive i) f

omit [DecidableEq ι] in
theorem of_mul_scalar (g : G) (f : LaurentPoly k n) :
    MonoidAlgebra.of k G g * C.scalar k f = C.scalar k (C.twist g f) * MonoidAlgebra.of k G g := by
  induction f using AddMonoidAlgebra.induction_on with
  | of v =>
    change MonoidAlgebra.of k G g * C.scalar k (AddMonoidAlgebra.single v 1) =
      C.scalar k (C.twist g (AddMonoidAlgebra.single v 1)) * MonoidAlgebra.of k G g
    rw [show C.twist (k := k) g (AddMonoidAlgebra.single v 1) = AddMonoidAlgebra.single (C.sigma g v) 1 by
        simp [twist, flipPoly],
      C.scalar_single, C.scalar_single, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, C.mul_lat]
  | add f₁ f₂ h₁ h₂ => rw [map_add, mul_add, map_add, map_add, add_mul, h₁, h₂]
  | smul r f₁ h₁ =>
    have htw_sm : C.twist (k := k) g (r • f₁) = r • C.twist g f₁ :=
      AddMonoidAlgebra.coeff_injective (by ext v; simp [twist, flipPoly, AddMonoidAlgebra.coeff_domCongr])
    rw [C.scalar_smul, htw_sm, C.scalar_smul, mul_smul_comm, smul_mul_assoc, h₁]

/-- The `w`-piece `scalar f * of (lift w)` in `k[G]`. -/
noncomputable def piece (w : UniversalCoxeter ι) (f : LaurentPoly k n) : MonoidAlgebra k G :=
  C.scalar k f * MonoidAlgebra.of k G (C.lift w)

/-- The `w`-slice of `x ∈ k[G]` as a Laurent polynomial in `k[ℤⁿ]`. -/
noncomputable def slice (w : UniversalCoxeter ι) : MonoidAlgebra k G →+ LaurentPoly k n :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom (f := fun v : Fin n → ℤ ↦ C.lat v * C.lift w)
      (fun _ _ huv ↦ C.lat_injective (mul_right_cancel huv))).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

@[simp] theorem coeff_slice (w : UniversalCoxeter ι) (x : MonoidAlgebra k G) (v : Fin n → ℤ) :
    (C.slice w x).coeff v = x.coeff (C.lat v * C.lift w) := rfl
@[simp] theorem slice_zero (w : UniversalCoxeter ι) : C.slice (k := k) w 0 = 0 := (C.slice w).map_zero
@[simp] theorem slice_add (w : UniversalCoxeter ι) (x y : MonoidAlgebra k G) :
    C.slice w (x + y) = C.slice w x + C.slice w y := (C.slice w).map_add x y

theorem slice_scalar_mul (w : UniversalCoxeter ι) (f : LaurentPoly k n) (x : MonoidAlgebra k G) :
    C.slice w (C.scalar k f * x) = f * C.slice w x := by
  induction f using AddMonoidAlgebra.induction_on with
  | of u =>
    apply AddMonoidAlgebra.coeff_injective; ext v
    change (C.slice w (C.scalar k (AddMonoidAlgebra.single u 1) * x)).coeff v =
      (AddMonoidAlgebra.single u 1 * C.slice w x).coeff v
    rw [C.scalar_single, C.coeff_slice, MonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply,
      show (C.lat u)⁻¹ * (C.lat v * C.lift w) = C.lat (v - u) * C.lift w by
        rw [← C.lat_neg, ← mul_assoc, ← C.lat_add, neg_add_eq_sub], ← C.coeff_slice]
    simp [sub_eq_add_neg, add_comm]
  | add f₁ f₂ h₁ h₂ => rw [map_add, add_mul, C.slice_add, h₁, h₂, add_mul]
  | smul r f₁ h₁ =>
    have hslice_sm : ∀ z : MonoidAlgebra k G, C.slice w (r • z) = r • C.slice w z := fun z ↦
      AddMonoidAlgebra.coeff_injective (by ext v; simp [C.coeff_slice])
    rw [C.scalar_smul, smul_mul_assoc, hslice_sm, h₁, smul_mul_assoc]

theorem slice_of_lift (w w' : UniversalCoxeter ι) :
    C.slice (k := k) w' (MonoidAlgebra.of k G (C.lift w)) = if w = w' then 1 else 0 := by
  apply AddMonoidAlgebra.coeff_injective; ext v
  rw [C.coeff_slice, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
  by_cases hww : w = w'
  · subst hww
    simp only [↓reduceIte, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    by_cases hv : v = 0
    · subst hv; simp
    · have hne : C.lift w ≠ C.lat v * C.lift w := fun h ↦
        hv (C.lat_injective (C.lat_zero.trans (mul_right_cancel ((one_mul _).trans h)))).symm
      rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne hv]
  · simp only [hww, ↓reduceIte, AddMonoidAlgebra.coeff_zero]
    have hne : C.lift w ≠ C.lat v * C.lift w' := fun h ↦ hww (by simpa using congrArg C.π h)
    simp [Finsupp.single_eq_of_ne hne.symm]

@[simp]
theorem slice_piece (w w' : UniversalCoxeter ι) (f : LaurentPoly k n) :
    C.slice w' (C.piece w f) = if w = w' then f else 0 := by
  rw [piece, C.slice_scalar_mul, C.slice_of_lift]; split_ifs <;> simp

@[simp]
theorem slice_scalar (w : UniversalCoxeter ι) (f : LaurentPoly k n) :
    C.slice w (C.scalar k f) = if w = 1 then f else 0 := by
  rw [show C.scalar k f = C.piece 1 f by unfold piece; rw [C.lift_one, map_one, mul_one],
    C.slice_piece]
  by_cases hw : w = 1 <;> simp [hw, eq_comm]

theorem scalar_injective : Function.Injective (C.scalar k) := fun f g h ↦ by
  simpa using congrArg (C.slice 1) h

theorem scalar_ne_zero {f : LaurentPoly k n} (hf : f ≠ 0) : C.scalar k f ≠ 0 := fun h ↦
  hf (C.scalar_injective (h.trans (map_zero _).symm))

theorem ext_slice {x y : MonoidAlgebra k G} (h : ∀ w, C.slice w x = C.slice w y) : x = y := by
  apply MonoidAlgebra.coeff_injective; ext g
  rw [← C.lat_coordV_mul_lift g, ← C.coeff_slice, ← C.coeff_slice, h]

/-- Finite set of words in `UniversalCoxeter ι` appearing in `x ∈ k[G]`. -/
noncomputable def wordSupp (x : MonoidAlgebra k G) : Finset (UniversalCoxeter ι) :=
  x.coeff.support.image C.π

theorem mem_wordSupp_iff {x : MonoidAlgebra k G} {w : UniversalCoxeter ι} :
    w ∈ C.wordSupp x ↔ C.slice w x ≠ 0 := by
  simp only [wordSupp, Finset.mem_image, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ h0
    have := congrArg (fun f : LaurentPoly k n ↦ f.coeff (C.coordV g)) h0
    rw [C.coeff_slice, C.lat_coordV_mul_lift, AddMonoidAlgebra.coeff_zero] at this; exact hg this
  · intro hne
    obtain ⟨v, hv⟩ := support_nonempty_of_ne_zero hne
    exact ⟨C.lat v * C.lift w, by rw [← C.coeff_slice]; exact Finsupp.mem_support_iff.mp hv, by simp⟩

theorem slice_eq_zero_of_notMem_wordSupp {x : MonoidAlgebra k G} {w : UniversalCoxeter ι}
    (h : w ∉ C.wordSupp x) : C.slice w x = 0 :=
  by_contra fun hne ↦ h (C.mem_wordSupp_iff.mpr hne)

theorem wordSupp_nonempty_of_ne_zero {x : MonoidAlgebra k G} (hx : x ≠ 0) :
    (C.wordSupp x).Nonempty := by
  by_contra h0
  rw [Finset.not_nonempty_iff_eq_empty] at h0
  exact hx (C.ext_slice fun w ↦ by rw [C.slice_zero]; exact C.slice_eq_zero_of_notMem_wordSupp (by simp [h0]))

theorem sum_piece_slice (x : MonoidAlgebra k G) :
    ∑ w ∈ C.wordSupp x, C.piece w (C.slice w x) = x := by
  apply C.ext_slice; intro w'
  rw [map_sum]; simp only [C.slice_piece]
  rw [Finset.sum_ite_eq']
  by_cases hw : w' ∈ C.wordSupp x
  · rw [ite_eq_left hw]
  · rw [ite_eq_right hw, C.slice_eq_zero_of_notMem_wordSupp hw]

theorem piece_mul_piece (u v : UniversalCoxeter ι) (f g : LaurentPoly k n) :
    C.piece u f * C.piece v g =
      C.piece (u * v) (f * C.twist (C.lift u) g * AddMonoidAlgebra.single (C.cocycle u v) 1) := by
  unfold piece
  calc C.scalar k f * MonoidAlgebra.of k G (C.lift u) *
        (C.scalar k g * MonoidAlgebra.of k G (C.lift v))
      = C.scalar k (f * C.twist (C.lift u) g) * MonoidAlgebra.of k G (C.lift u * C.lift v) := by
          rw [mul_assoc, ← mul_assoc (MonoidAlgebra.of k G (C.lift u)), C.of_mul_scalar,
            ← mul_assoc (C.scalar k f), ← mul_assoc (C.scalar k f), ← map_mul (C.scalar k),
            mul_assoc, ← map_mul (MonoidAlgebra.of k G)]
    _ = C.scalar k (f * C.twist (C.lift u) g * AddMonoidAlgebra.single (C.cocycle u v) 1) *
          MonoidAlgebra.of k G (C.lift (u * v)) := by
          rw [C.lift_mul_lift, map_mul (MonoidAlgebra.of k G), MonoidAlgebra.of_apply,
            ← C.scalar_single, ← mul_assoc, ← map_mul]

/-- Slice formula for a product `x * y` in `k[G]`. -/
theorem slice_mul (W : UniversalCoxeter ι) (x y : MonoidAlgebra k G) :
    C.slice W (x * y) =
      ∑ u ∈ C.wordSupp x, ∑ v ∈ C.wordSupp y,
        if u * v = W then
          C.slice u x * C.twist (C.lift u) (C.slice v y) *
            AddMonoidAlgebra.single (C.cocycle u v) 1
        else 0 := by
  conv_lhs => rw [← C.sum_piece_slice x, ← C.sum_piece_slice y]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [C.piece_mul_piece, C.slice_piece]

/-- `k[ℤⁿ]`-linear projection restricting `x ∈ k[G]` to cosets in `S : Set (UniversalCoxeter ι)`. -/
noncomputable def restrict (S : Set (UniversalCoxeter ι)) [DecidablePred (· ∈ S)] :
    MonoidAlgebra k G →+ MonoidAlgebra k G where
  toFun x := ∑ w ∈ (C.wordSupp x).filter (· ∈ S), C.piece w (C.slice w x)
  map_zero' := by simp [wordSupp]
  map_add' x y := by
    have hslice_res : ∀ (w' : UniversalCoxeter ι) (z : MonoidAlgebra k G),
        C.slice w' (∑ w ∈ (C.wordSupp z).filter (· ∈ S), C.piece w (C.slice w z)) =
          if w' ∈ S then C.slice w' z else 0 := fun w' z ↦ by
      rw [map_sum]; simp only [C.slice_piece]; rw [Finset.sum_ite_eq']
      by_cases hS : w' ∈ S
      · by_cases hw : w' ∈ C.wordSupp z <;> simp [hS, hw, C.slice_eq_zero_of_notMem_wordSupp]
      · simp [hS]
    apply C.ext_slice; intro w'
    rw [C.slice_add, hslice_res, hslice_res, hslice_res]; split_ifs <;> simp

theorem slice_restrict (S : Set (UniversalCoxeter ι)) [DecidablePred (· ∈ S)]
    (w : UniversalCoxeter ι) (x : MonoidAlgebra k G) :
    C.slice w (C.restrict S x) = if w ∈ S then C.slice w x else 0 := by
  unfold restrict
  change C.slice w (∑ u ∈ (C.wordSupp x).filter (· ∈ S), C.piece u (C.slice u x)) = _
  rw [map_sum]; simp only [C.slice_piece]; rw [Finset.sum_ite_eq']
  by_cases hS : w ∈ S
  · by_cases hw : w ∈ C.wordSupp x <;> simp [hS, hw, C.slice_eq_zero_of_notMem_wordSupp]
  · simp [hS]

theorem restrict_scalar_mul (S : Set (UniversalCoxeter ι)) [DecidablePred (· ∈ S)]
    (f : LaurentPoly k n) (x : MonoidAlgebra k G) :
    C.restrict S (C.scalar k f * x) = C.scalar k f * C.restrict S x :=
  C.ext_slice fun w ↦ by
    rw [C.slice_restrict, C.slice_scalar_mul, C.slice_scalar_mul, C.slice_restrict]
    split_ifs <;> simp

theorem restrict_eq_self {S : Set (UniversalCoxeter ι)} [DecidablePred (· ∈ S)]
    {x : MonoidAlgebra k G} (h : ∀ w ∈ C.wordSupp x, w ∈ S) : C.restrict S x = x :=
  C.ext_slice fun w ↦ by
    rw [C.slice_restrict]
    by_cases hw : w ∈ C.wordSupp x
    · rw [ite_eq_left (h w hw)]
    · rw [C.slice_eq_zero_of_notMem_wordSupp hw]; split_ifs <;> rfl

theorem restrict_eq_zero {S : Set (UniversalCoxeter ι)} [DecidablePred (· ∈ S)]
    {x : MonoidAlgebra k G} (h : ∀ w ∈ C.wordSupp x, w ∉ S) : C.restrict S x = 0 :=
  C.ext_slice fun w ↦ by
    rw [C.slice_restrict, C.slice_zero]
    by_cases hw : w ∈ C.wordSupp x
    · rw [ite_eq_right (h w hw)]
    · rw [C.slice_eq_zero_of_notMem_wordSupp hw]; split_ifs <;> rfl

/-! ### Left adjugate blocks, scalar invertibility, and peeling -/

/-- Left reflection block `B_i(f, g) = scalar f + scalar g * of (a i)`. -/
noncomputable def block (i : ι) (f g : LaurentPoly k n) : MonoidAlgebra k G :=
  C.scalar k f + C.scalar k g * MonoidAlgebra.of k G (C.a i)

omit [DecidableEq ι] in
theorem blockDelta_adj (i : ι) (f g : LaurentPoly k n) :
    blockDelta (C.sigma (C.a i)) (C.sqVec i) (C.twist (C.a i) f) (-g) =
      blockDelta (C.sigma (C.a i)) (C.sqVec i) f g := by
  unfold blockDelta
  have h1 : flipPoly (k := k) (C.sigma (C.a i)) (C.twist (C.a i) f) = f := C.twist_gen_involutive i f
  have h2 : flipPoly (k := k) (C.sigma (C.a i)) (-g) = -flipPoly (C.sigma (C.a i)) g := map_neg _ g
  rw [h1, h2]
  change flipPoly (C.sigma (C.a i)) f * f - monomialY k (C.sqVec i) * -flipPoly (C.sigma (C.a i)) g * -g = _
  ring

omit [DecidableEq ι] in
/-- Adjugate block identity `B_i(f, g) * B_i(σ_i f, -g) = scalar (blockDelta σ_i y_i f g)`. -/
theorem block_mul_adj (i : ι) (f g : LaurentPoly k n) :
    C.block i f g * C.block i (C.twist (C.a i) f) (-g) =
      C.scalar k (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) := by
  unfold block blockDelta
  rw [add_mul, mul_add, mul_add]
  have h1 : C.scalar k f * C.scalar k (C.twist (C.a i) f) =
      C.scalar k (f * C.twist (C.a i) f) := (map_mul _ _ _).symm
  have h2 : C.scalar k f * (C.scalar k (-g) * MonoidAlgebra.of k G (C.a i)) =
      -(C.scalar k (f * g) * MonoidAlgebra.of k G (C.a i)) := by
    rw [← mul_assoc, ← map_mul, mul_neg, map_neg, neg_mul]
  have h3 : C.scalar k g * MonoidAlgebra.of k G (C.a i) * C.scalar k (C.twist (C.a i) f) =
      C.scalar k (f * g) * MonoidAlgebra.of k G (C.a i) := by
    rw [mul_assoc, C.of_mul_scalar, C.twist_gen_involutive, ← mul_assoc, ← map_mul, mul_comm g f]
  have h4 : C.scalar k g * MonoidAlgebra.of k G (C.a i) *
        (C.scalar k (-g) * MonoidAlgebra.of k G (C.a i)) =
      -(C.scalar k (monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g * g)) := by
    rw [mul_assoc, ← mul_assoc (MonoidAlgebra.of k G (C.a i)), C.of_mul_scalar,
      mul_assoc (C.scalar k _), ← (MonoidAlgebra.of k G).map_mul, ← C.lat_sqVec i,
      MonoidAlgebra.of_apply, ← C.scalar_single (C.sqVec i) (1 : k),
      show C.twist (k := k) (C.a i) (-g) = -flipPoly (C.sigma (C.a i)) g from map_neg _ g,
      ← mul_assoc, ← map_mul, ← map_mul,
      show g * -flipPoly (C.sigma (C.a i)) g * AddMonoidAlgebra.single (C.sqVec i) 1 =
        -(monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g * g) by unfold monomialY; ring,
      map_neg]
  rw [h1, h2, h3, h4, map_sub]
  change C.scalar k (f * flipPoly (C.sigma (C.a i)) f) +
      -(C.scalar k (f * g) * MonoidAlgebra.of k G (C.a i)) +
      (C.scalar k (f * g) * MonoidAlgebra.of k G (C.a i) +
        -(C.scalar k (monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g * g))) = _
  abel

private theorem slice_of_gen_mul (i : ι) (w : UniversalCoxeter ι) (u : MonoidAlgebra k G) :
    C.slice w (MonoidAlgebra.of k G (C.a i) * u) =
      C.twist (C.a i) (C.slice (universalGen i * w) u) *
        AddMonoidAlgebra.single (C.cocycle (universalGen i) (universalGen i * w)) 1 := by
  conv_lhs => rw [← C.sum_piece_slice u]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ x : UniversalCoxeter ι,
      C.slice w (MonoidAlgebra.of k G (C.a i) * C.piece x (C.slice x u)) =
        if x = universalGen i * w then
          C.twist (C.a i) (C.slice x u) * AddMonoidAlgebra.single (C.cocycle (universalGen i) x) 1
        else 0 := fun x ↦ by
    rw [show MonoidAlgebra.of k G (C.a i) = C.piece (universalGen i) 1 by simp [piece],
      C.piece_mul_piece, C.slice_piece, one_mul, C.lift_gen]
    have hiff : universalGen i * x = w ↔ x = universalGen i * w :=
      ⟨fun h ↦ by rw [← h, ← mul_assoc, universalGen_mul_self, one_mul],
       fun h ↦ by rw [h, ← mul_assoc, universalGen_mul_self, one_mul]⟩
    by_cases hx : x = universalGen i * w
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hmem : universalGen i * w ∈ C.wordSupp u
  · rw [ite_eq_left hmem]
  · rw [ite_eq_right hmem, C.slice_eq_zero_of_notMem_wordSupp hmem, map_zero, zero_mul]

/-- Slice of `block i p q * u` at a word `w` starting with `i`. -/
theorem slice_block_mul_of_head {i : ι} {w : UniversalCoxeter ι} {t : List ι}
    (hw : wordList w = i :: t) (p q : LaurentPoly k n) (u : MonoidAlgebra k G) :
    C.slice w (C.block i p q * u) =
      p * C.slice w u + q * C.twist (C.a i) (C.slice (universalGen i * w) u) := by
  unfold block
  rw [add_mul, C.slice_add, C.slice_scalar_mul, mul_assoc, C.slice_scalar_mul, C.slice_of_gen_mul]
  have hmul : universalGen i * (universalGen i * w) = w := by
    rw [← mul_assoc, universalGen_mul_self, one_mul]
  have hcoc : C.cocycle (universalGen i) (universalGen i * w) = 0 :=
    C.cocycle_eq_zero_of_wordLen_add (by
      rw [hmul, wordLen, hw, wordLen_gen, wordLen, wordList_gen_mul_of_head hw]; simp [Nat.add_comm])
  rw [hcoc, ← AddMonoidAlgebra.one_def, mul_one]

/-- Slice of `block i p q * u` at a word `w` NOT starting with `i`. -/
theorem slice_block_mul_of_head_ne {i : ι} {w : UniversalCoxeter ι}
    (hhead : (wordList w).head? ≠ some i) (p q : LaurentPoly k n) (u : MonoidAlgebra k G) :
    C.slice w (C.block i p q * u) =
      p * C.slice w u +
        q * monomialY k (C.sqVec i) * C.twist (C.a i) (C.slice (universalGen i * w) u) := by
  unfold block
  rw [add_mul, C.slice_add, C.slice_scalar_mul, mul_assoc, C.slice_scalar_mul, C.slice_of_gen_mul]
  have hmul : universalGen i * (universalGen i * w) = w := by
    rw [← mul_assoc, universalGen_mul_self, one_mul]
  have hcoc : C.cocycle (universalGen i) (universalGen i * w) = C.sqVec i :=
    C.lat_injective (mul_right_cancel (b := C.lift w) (by
      have h1 := C.lift_mul_lift (universalGen i) (universalGen i * w)
      rw [C.lift_gen, hmul] at h1
      have h2 := C.lift_gen_mul_of_head (i := i) (w := universalGen i * w)
        (t := wordList w) (wordList_gen_mul_of_head_ne hhead)
      rw [hmul] at h2; exact h1.symm.trans h2))
  rw [hcoc]; unfold monomialY; ring

/-- Left scalar-invertibility `v * u = scalar d` (`d ≠ 0`). -/
def HasLeftScalarInv (u : MonoidAlgebra k G) : Prop :=
  ∃ (v : MonoidAlgebra k G) (d : LaurentPoly k n), d ≠ 0 ∧ v * u = C.scalar k d

/-- Right scalar-invertibility `u * v = scalar d` (`d ≠ 0`). -/
def HasRightScalarInv (u : MonoidAlgebra k G) : Prop :=
  ∃ (v : MonoidAlgebra k G) (d : LaurentPoly k n), d ≠ 0 ∧ u * v = C.scalar k d

theorem HasLeftScalarInv.ne_zero {u : MonoidAlgebra k G} (h : C.HasLeftScalarInv u) : u ≠ 0 := by
  obtain ⟨_, d, hd, hvu⟩ := h; intro hu; rw [hu, mul_zero] at hvu; exact C.scalar_ne_zero hd hvu.symm

theorem HasRightScalarInv.ne_zero {u : MonoidAlgebra k G} (h : C.HasRightScalarInv u) : u ≠ 0 := by
  obtain ⟨_, d, hd, huv⟩ := h; intro hu; rw [hu, zero_mul] at huv; exact C.scalar_ne_zero hd huv.symm

/-- `IsSingleCoset u` means `u` is supported in at most one `π.ker`-coset. -/
def IsSingleCoset (u : MonoidAlgebra k G) : Prop :=
  ∃ w : UniversalCoxeter ι, ∀ w', w' ≠ w → C.slice w' u = 0

theorem eq_piece_of_isSingleCoset {u : MonoidAlgebra k G} {w : UniversalCoxeter ι}
    (h : ∀ w', w' ≠ w → C.slice w' u = 0) : u = C.piece w (C.slice w u) :=
  C.ext_slice fun w' ↦ by
    rw [C.slice_piece]
    by_cases hww : w = w'
    · subst hww; simp
    · rw [ite_eq_right hww, h w' (Ne.symm hww)]

theorem isSingleCoset_of_scalar_mul {u : MonoidAlgebra k G} {d : LaurentPoly k n} (hd : d ≠ 0)
    (h : C.IsSingleCoset (C.scalar k d * u)) : C.IsSingleCoset u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun w' hne ↦ (mul_eq_zero.mp (by simpa [C.slice_scalar_mul] using hw w' hne)).resolve_left hd⟩

theorem isSingleCoset_block_zero {u : MonoidAlgebra k G} (h : C.IsSingleCoset u)
    (i : ι) (g : LaurentPoly k n) : C.IsSingleCoset (C.block i 0 g * u) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨universalGen i * w, fun w' hne ↦ ?_⟩
  rw [show C.block i 0 g = C.piece (universalGen i) g by simp [block, piece],
    C.eq_piece_of_isSingleCoset hw, C.piece_mul_piece, C.slice_piece, ite_eq_right (Ne.symm hne)]

/-- `HasPeak u i m` asserts that the maximum word length of `u` is `m`, and (when `m > 0`)
every length-`m` word in `supp(u)` starts with `i`. -/
def HasPeak (u : MonoidAlgebra k G) (i : ι) (m : ℕ) : Prop :=
  (∃ w, wordLen w = m ∧ (m = 0 ∨ startsWith i w = true) ∧ C.slice w u ≠ 0) ∧
  (∀ w, C.slice w u ≠ 0 → wordLen w ≤ m ∧ (wordLen w = m → m = 0 ∨ startsWith i w = true))

/-- Clearing a scalar denominator `scalar Δ` across a finite-support element `v`:
produces `v'` and `D ≠ 0` such that `v' * scalar Δ = scalar D * v`. -/
theorem exists_clear_scalar_left (v : MonoidAlgebra k G) {Δ : LaurentPoly k n} (hΔ : Δ ≠ 0) :
    ∃ (v' : MonoidAlgebra k G) (D : LaurentPoly k n),
      D ≠ 0 ∧ v' * C.scalar k Δ = C.scalar k D * v := by
  classical
  let S := C.wordSupp v
  let t (w : UniversalCoxeter ι) : LaurentPoly k n := C.twist (C.lift w) Δ
  have ht_ne : ∀ w, t w ≠ 0 := fun w h0 ↦ hΔ ((C.twist _).injective (h0.trans (map_zero _).symm))
  let D : LaurentPoly k n := ∏ w ∈ S, t w
  let q (w : UniversalCoxeter ι) : LaurentPoly k n := ∏ x ∈ S.erase w, t x
  refine ⟨∑ w ∈ S, C.piece w (q w * C.slice w v), D, Finset.prod_ne_zero_iff.mpr fun w _ ↦ ht_ne w, ?_⟩
  conv_rhs => rw [← C.sum_piece_slice v]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  unfold piece
  rw [mul_assoc, C.of_mul_scalar, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  have hmul : q w * t w = D := by dsimp [q, D]; rw [mul_comm, Finset.mul_prod_erase S t hw]
  calc q w * C.slice w v * t w = (q w * t w) * C.slice w v := by ring
    _ = D * C.slice w v := by rw [hmul]

omit [DecidableEq ι] in
theorem hasRightScalarInv_scalar_mul {u : MonoidAlgebra k G} {f : LaurentPoly k n}
    (h : C.HasRightScalarInv u) (hf : f ≠ 0) : C.HasRightScalarInv (C.scalar k f * u) := by
  obtain ⟨v, d, hd, huv⟩ := h
  exact ⟨v, f * d, mul_ne_zero hf hd, by rw [mul_assoc, huv, map_mul]⟩

omit [DecidableEq ι] in
theorem hasRightScalarInv_block_mul {u : MonoidAlgebra k G} (i : ι) (f g : LaurentPoly k n)
    (h : C.HasRightScalarInv u) (hΔ : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0) :
    C.HasRightScalarInv (C.block i f g * u) := by
  obtain ⟨v, c, hc, he⟩ := h
  let b := C.twist (C.a i) c
  let d := c * b
  have hnb : b ≠ 0 := fun hz ↦ hc ((C.twist (C.a i)).injective (hz.trans (map_zero _).symm))
  have hfixed : C.twist (C.a i) d = d := by dsimp [d, b]; rw [map_mul, C.twist_gen_involutive, mul_comm]
  have hcomm : C.block i f g * C.scalar k d = C.scalar k d * C.block i f g := by
    unfold block
    rw [add_mul, mul_add, mul_assoc, C.of_mul_scalar, hfixed, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm f d, mul_comm g d]
  refine ⟨v * C.scalar k b * C.block i (C.twist (C.a i) f) (-g),
    d * blockDelta (C.sigma (C.a i)) (C.sqVec i) f g, mul_ne_zero (mul_ne_zero hc hnb) hΔ, ?_⟩
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ u, he, mul_assoc _ (C.scalar k c), ← map_mul]
  change C.block i f g * C.scalar k d * C.block i (C.twist (C.a i) f) (-g) = _
  rw [hcomm, mul_assoc, C.block_mul_adj, ← map_mul]

/-- If `v * u = scalar d` (`d ≠ 0`) and `u` has a nonzero slice at `w₀` of positive length, then
the maximum word length of `v` is strictly positive. -/
private theorem wordLen_max_pos_of_leftInv {v u : MonoidAlgebra k G} {d : LaurentPoly k n}
    (hvu : v * u = C.scalar k d) {w₀ w_v : UniversalCoxeter ι}
    (hw₀_ne : C.slice w₀ u ≠ 0) (hw₀_pos : 0 < wordLen w₀)
    (hw_v : w_v ∈ C.wordSupp v) (hmax_v : ∀ x ∈ C.wordSupp v, wordLen x ≤ wordLen w_v) :
    0 < wordLen w_v := by
  by_contra h0
  have hwv1 : w_v = 1 := eq_one_of_wordLen_eq_zero (by omega)
  have hsupp_eq : C.wordSupp v = {1} := by
    ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ eq_one_of_wordLen_eq_zero (by have := hmax_v x hx; omega), fun h ↦ h ▸ hwv1 ▸ hw_v⟩
  have hslice := congrArg (C.slice w₀) hvu
  rw [C.slice_scalar, ite_eq_right (fun h1 ↦ by rw [h1, wordLen_one] at hw₀_pos; omega),
    C.slice_mul, hsupp_eq, Finset.sum_singleton] at hslice
  have hterm : ∀ y ∈ C.wordSupp u,
      (if (1 : UniversalCoxeter ι) * y = w₀ then
        C.slice 1 v * C.twist (C.lift 1) (C.slice y u) * AddMonoidAlgebra.single (C.cocycle 1 y) 1
      else 0) = if y = w₀ then C.slice 1 v * C.slice w₀ u else 0 := fun y _ ↦ by
    rw [one_mul]
    by_cases hy : y = w₀
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left rfl, C.lift_one, C.twist_one,
        C.cocycle_eq_zero_of_wordLen_add (by simp), ← AddMonoidAlgebra.one_def, mul_one]
    · rw [ite_eq_right hy, ite_eq_right hy]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (C.mem_wordSupp_iff.mpr hw₀_ne)] at hslice
  exact mul_ne_zero (C.mem_wordSupp_iff.mp (hwv1 ▸ hw_v)) hw₀_ne hslice

/-- If `v * u = scalar d`, `w_v` has maximum length in `supp v` with last letter `j`, and `w` has
maximum length in `supp u` (`> 0`), then `w` must start with `j` (otherwise `w_v * w` is uniquely
realized in `v * u` and cannot cancel). -/
private theorem startsWith_last_of_leftInv {v u : MonoidAlgebra k G} {d : LaurentPoly k n}
    (hvu : v * u = C.scalar k d) {w_v w : UniversalCoxeter ι} {j : ι}
    (hw_v : w_v ∈ C.wordSupp v) (hmax_v : ∀ x ∈ C.wordSupp v, wordLen x ≤ wordLen w_v)
    (hlast : (wordList w_v).getLast? = some j)
    (hw : w ∈ C.wordSupp u) (hmax_u : ∀ y ∈ C.wordSupp u, wordLen y ≤ wordLen w)
    (hw_pos : 0 < wordLen w) : startsWith j w = true := by
  by_contra hnotj
  have hhead_ne : (wordList w).head? ≠ some j := fun hsome ↦ hnotj (by simp [startsWith, hsome])
  have hW_list : wordList (w_v * w) = wordList w_v ++ wordList w :=
    wordList_mul_of_last_ne_head fun x hx y hy hxy ↦ by
      subst hxy; rw [hlast] at hx; simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx; exact hhead_ne hy
  have hW_len : wordLen (w_v * w) = wordLen w_v + wordLen w := by
    rw [wordLen, hW_list, List.length_append, ← wordLen, ← wordLen]
  have hslice := congrArg (C.slice (w_v * w)) hvu
  rw [C.slice_scalar, ite_eq_right (fun h1 ↦ by rw [h1, wordLen_one] at hW_len; omega),
    C.slice_mul] at hslice
  have huniq : ∀ x ∈ C.wordSupp v, ∀ y ∈ C.wordSupp u, x * y = w_v * w → x = w_v ∧ y = w := by
    intro x hx y hy hxy
    have hlenx := hmax_v x hx; have hleny := hmax_u y hy
    have hle := wordLen_mul_le x y; rw [hxy, hW_len] at hle
    have hcat := wordList_mul_of_wordLen_add (by rw [hxy, hW_len]; omega : wordLen (x * y) = wordLen x + wordLen y)
    rw [hxy, hW_list] at hcat
    have hlists := List.append_inj hcat.symm (by change wordLen x = wordLen w_v; omega)
    exact ⟨wordList_injective hlists.1, wordList_injective hlists.2⟩
  have hsum_eq : ∑ x ∈ C.wordSupp v, ∑ y ∈ C.wordSupp u,
      (if x * y = w_v * w then
        C.slice x v * C.twist (C.lift x) (C.slice y u) * AddMonoidAlgebra.single (C.cocycle x y) 1
      else 0) =
      C.slice w_v v * C.twist (C.lift w_v) (C.slice w u) *
        AddMonoidAlgebra.single (C.cocycle w_v w) 1 := by
    rw [Finset.sum_eq_single w_v
      (fun x hx hxn ↦ Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦ hxn (huniq x hx y hy h).1)
      (fun hn ↦ (hn hw_v).elim)]
    rw [Finset.sum_eq_single w
      (fun y hy hyn ↦ ite_eq_right fun h ↦ hyn (huniq w_v hw_v y hy h).2)
      (fun hn ↦ (hn hw).elim)]
    simp
  rw [hsum_eq] at hslice
  have htw_ne : C.twist (k := k) (C.lift w_v) (C.slice w u) ≠ 0 := fun h0 ↦
    C.mem_wordSupp_iff.mp hw ((C.twist _).injective (h0.trans (map_zero _).symm))
  exact mul_ne_zero (mul_ne_zero (C.mem_wordSupp_iff.mp hw_v) htw_ne) (by simp) hslice

/-- Every left-scalar-invertible element `u ∈ k[G]` has a well-defined peak `(i, m)`. -/
theorem exists_hasPeak [Nonempty ι] {u : MonoidAlgebra k G} (hleft : C.HasLeftScalarInv u) :
    ∃ i m, C.HasPeak u i m := by
  classical
  obtain ⟨w₀, hw₀, hmax_u⟩ :=
    Finset.exists_max_image (C.wordSupp u) wordLen (C.wordSupp_nonempty_of_ne_zero hleft.ne_zero)
  cases hm : wordLen w₀ with
  | zero =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, 0, ⟨w₀, hm, .inl rfl, C.mem_wordSupp_iff.mp hw₀⟩, fun w hw ↦
      ⟨hm ▸ hmax_u w (C.mem_wordSupp_iff.mpr hw), fun _ ↦ .inl rfl⟩⟩
  | succ m' =>
    obtain ⟨v, d, hd, hvu⟩ := hleft
    have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0, zero_mul] at hvu; exact C.scalar_ne_zero hd hvu.symm
    obtain ⟨w_v, hw_v, hmax_v⟩ :=
      Finset.exists_max_image (C.wordSupp v) wordLen (C.wordSupp_nonempty_of_ne_zero hv_ne)
    have hnv_pos := C.wordLen_max_pos_of_leftInv hvu (C.mem_wordSupp_iff.mp hw₀) (by omega) hw_v hmax_v
    have hwv_ne_nil : wordList w_v ≠ [] := fun h0 ↦ by simp [wordLen, h0] at hnv_pos
    let i := (wordList w_v).getLast hwv_ne_nil
    have hlast : (wordList w_v).getLast? = some i := List.getLast?_eq_some_getLast hwv_ne_nil
    have hstarts : ∀ w ∈ C.wordSupp u, wordLen w = m' + 1 → startsWith i w = true := fun w hw hlenw ↦
      C.startsWith_last_of_leftInv hvu hw_v hmax_v hlast hw
        (fun y hy ↦ by have := hmax_u y hy; omega) (by omega)
    exact ⟨i, m' + 1, ⟨w₀, hm, .inr (hstarts w₀ hw₀ hm), C.mem_wordSupp_iff.mp hw₀⟩, fun w hw ↦
      ⟨hm ▸ hmax_u w (C.mem_wordSupp_iff.mpr hw), fun hlen ↦ .inr (hstarts w (C.mem_wordSupp_iff.mpr hw) hlen)⟩⟩

/-- **Tree peeling step**: given two-sided scalar-invertible `u` with peak `(i, m + 1)`, produces
`f, g ∈ k[ℤⁿ]` (`g ≠ 0`) such that `z = B_i(σ_i f, -g) * u` is two-sided scalar-invertible,
has `wordLen ≤ m` on its support, and has a nonzero slice at length `m` not starting with `i`. -/
theorem peel_step {u : MonoidAlgebra k G} {i : ι} {m : ℕ}
    {φ : (Fin n → ℤ) →+ ℝ} (hinv : ∀ v, φ (C.sigma (C.a i) v) = φ v)
    (hpar : ∀ v, φ (C.sqVec i) ≠ 2 * φ v)
    (hleft : C.HasLeftScalarInv u) (hright : C.HasRightScalarInv u)
    (hpeak : C.HasPeak u i (m + 1)) :
    ∃ f g : LaurentPoly k n, g ≠ 0 ∧
      let z := C.block i (C.twist (C.a i) f) (-g) * u
      C.HasLeftScalarInv z ∧ C.HasRightScalarInv z ∧
      (∀ w, C.slice w z ≠ 0 → wordLen w ≤ m) ∧
      (∃ w, wordLen w = m ∧ startsWith i w = false ∧ C.slice w z ≠ 0) := by
  classical
  obtain ⟨v, d, hd, hvu⟩ := hleft
  have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0, zero_mul] at hvu; exact C.scalar_ne_zero hd hvu.symm
  obtain ⟨w_v, hw_v, hmax_v⟩ :=
    Finset.exists_max_image (C.wordSupp v) wordLen (C.wordSupp_nonempty_of_ne_zero hv_ne)
  obtain ⟨w₀, hw₀_len, hw₀_start, hw₀_ne⟩ := hpeak.1
  have hw₀_i : startsWith i w₀ = true := hw₀_start.resolve_left (Nat.succ_ne_zero m)
  have hw_v_pos := C.wordLen_max_pos_of_leftInv hvu hw₀_ne (by omega) hw_v hmax_v
  have hw_v_ne_nil : wordList w_v ≠ [] := fun h0 ↦ by simp [wordLen, h0] at hw_v_pos
  let w_v_pref := (wordList w_v).dropLast
  let j_end := (wordList w_v).getLast hw_v_ne_nil
  have hw_v_eq : wordList w_v = w_v_pref ++ [j_end] := (List.dropLast_append_getLast hw_v_ne_nil).symm
  have hj_eq_i : j_end = i := by
    have hst := C.startsWith_last_of_leftInv hvu hw_v hmax_v
      (List.getLast?_eq_some_getLast hw_v_ne_nil) (C.mem_wordSupp_iff.mpr hw₀_ne)
      (fun y hy ↦ hw₀_len ▸ (hpeak.2 y (C.mem_wordSupp_iff.mp hy)).1) (by omega)
    have h1 : (wordList w₀).head? = some j_end := by simpa [startsWith] using hst
    have h2 : (wordList w₀).head? = some i := by simpa [startsWith] using hw₀_i
    exact Option.some.inj (h1.symm.trans h2)
  rw [hj_eq_i] at hw_v_eq
  let w_v' : UniversalCoxeter ι := w_v * universalGen i
  have hw_v'_list : wordList w_v' = w_v_pref := wordList_mul_gen_of_last hw_v_eq
  have hw_v'_len : wordLen w_v' + 1 = wordLen w_v := by
    have := congrArg List.length hw_v_eq; simp [wordLen, hw_v'_list] at this ⊢; omega
  have hw_v_eq_mul : w_v = w_v' * universalGen i := by
    dsimp [w_v']; rw [mul_assoc, universalGen_mul_self, mul_one]
  have hlift_wv : C.lift w_v = C.lift w_v' * C.a i := by
    rw [hw_v_eq_mul, C.lift_mul_of_wordLen_add (by rw [← hw_v_eq_mul, wordLen_gen, hw_v'_len]),
      C.lift_gen]
  let q : LaurentPoly k n := (C.twist (C.lift w_v')).symm (C.slice w_v v)
  let p : LaurentPoly k n := (C.twist (C.lift w_v')).symm (C.slice w_v' v)
  have hq_ne : q ≠ 0 := fun h0 ↦
    C.mem_wordSupp_iff.mp hw_v ((C.twist _).symm.injective (h0.trans (map_zero _).symm))
  -- Universal peeling relation for every word `w` of length `m` not starting with `i`.
  have hrel : ∀ w : UniversalCoxeter ι, wordLen w = m → (wordList w).head? ≠ some i →
      p * C.slice (universalGen i * w) u + q * C.twist (C.a i) (C.slice w u) = 0 := by
    intro w hlenw hheadw
    have hW_list : wordList (w_v * w) = wordList w_v ++ wordList w :=
      wordList_mul_of_last_ne_head fun x hx y hy hxy ↦ by
        subst hxy; rw [hw_v_eq, List.getLast?_concat] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx; subst hx; exact hheadw hy
    have hW_len : wordLen (w_v * w) = wordLen w_v + m := by
      rw [wordLen, hW_list, List.length_append, ← wordLen, ← wordLen, hlenw]
    have hslice := congrArg (C.slice (w_v * w)) hvu
    rw [C.slice_scalar, ite_eq_right (fun h1 ↦ by rw [h1, wordLen_one] at hW_len; omega),
      C.slice_mul] at hslice
    have hpair : ∀ x ∈ C.wordSupp v, ∀ y ∈ C.wordSupp u, x * y = w_v * w →
        (x = w_v ∧ y = w) ∨ (x = w_v' ∧ y = universalGen i * w) := by
      intro x hx y hy hxy
      have hlenx := hmax_v x hx; have hleny := (hpeak.2 y (C.mem_wordSupp_iff.mp hy)).1
      have hle := wordLen_mul_le x y; have hpar_xy := wordLen_mul_parity x y
      rw [hxy, hW_len] at hle hpar_xy
      have hcat := wordList_mul_of_wordLen_add (by rw [hxy, hW_len]; omega : wordLen (x * y) = wordLen x + wordLen y)
      rw [hxy, hW_list] at hcat
      by_cases hxn : wordLen x = wordLen w_v
      · have hlists := List.append_inj hcat.symm hxn
        exact .inl ⟨wordList_injective hlists.1, wordList_injective hlists.2⟩
      · rw [hw_v_eq, List.append_assoc] at hcat
        have hlists := List.append_inj hcat.symm (by rw [← hw_v'_list]; change wordLen x = wordLen w_v'; omega)
        exact .inr ⟨wordList_injective (hlists.1.trans hw_v'_list.symm),
          wordList_injective (hlists.2.trans (wordList_gen_mul_of_head_ne hheadw).symm)⟩
    have hcoc1 : C.cocycle w_v w = 0 := C.cocycle_eq_zero_of_wordLen_add (by rw [hW_len, hlenw])
    have hmul2 : w_v' * (universalGen i * w) = w_v * w := by rw [← mul_assoc, ← hw_v_eq_mul]
    have hcoc2 : C.cocycle w_v' (universalGen i * w) = 0 := by
      have hlen_iw : wordLen (universalGen i * w) = m + 1 := by
        rw [wordLen, wordList_gen_mul_of_head_ne hheadw, List.length_cons, ← wordLen, hlenw]
      exact C.cocycle_eq_zero_of_wordLen_add (by rw [hmul2, hW_len, hlen_iw]; omega)
    let F (x y : UniversalCoxeter ι) : LaurentPoly k n :=
      if x * y = w_v * w then
        C.slice x v * C.twist (C.lift x) (C.slice y u) * AddMonoidAlgebra.single (C.cocycle x y) 1
      else 0
    have hinner : ∀ (x₀ y₀ : UniversalCoxeter ι), x₀ * y₀ = w_v * w → C.cocycle x₀ y₀ = 0 →
        ∑ y ∈ C.wordSupp u, F x₀ y = C.slice x₀ v * C.twist (C.lift x₀) (C.slice y₀ u) := by
      intro x₀ y₀ hm hcoc
      have hterm : ∀ y ∈ C.wordSupp u,
          F x₀ y = if y = y₀ then C.slice x₀ v * C.twist (C.lift x₀) (C.slice y₀ u) else 0 := fun y _ ↦ by
        dsimp [F]
        by_cases hy : y = y₀
        · subst hy; rw [ite_eq_left hm, ite_eq_left rfl, hcoc, ← AddMonoidAlgebra.one_def, mul_one]
        · rw [ite_eq_right (fun h ↦ hy (mul_left_cancel (h.trans hm.symm))), ite_eq_right hy]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hy0 : y₀ ∈ C.wordSupp u
      · rw [ite_eq_left hy0]
      · rw [ite_eq_right hy0, C.slice_eq_zero_of_notMem_wordSupp hy0, map_zero, mul_zero]
    have hzero : ∀ x ∈ C.wordSupp v, x ≠ w_v → x ≠ w_v' → ∑ y ∈ C.wordSupp u, F x y = 0 :=
      fun x hx hx1 hx2 ↦ Finset.sum_eq_zero fun y hy ↦ by
        dsimp [F]; rw [ite_eq_right fun h ↦ by rcases hpair x hx y hy h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction]
    have hsum_collapse : ∑ x ∈ C.wordSupp v, ∑ y ∈ C.wordSupp u, F x y =
        C.slice w_v v * C.twist (C.lift w_v) (C.slice w u) +
        C.slice w_v' v * C.twist (C.lift w_v') (C.slice (universalGen i * w) u) := by
      by_cases hwv'_mem : w_v' ∈ C.wordSupp v
      · have hpair_sub : ({w_v, w_v'} : Finset (UniversalCoxeter ι)) ⊆ C.wordSupp v := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hpair_sub (fun x hx hnot ↦ hzero x hx
          (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))),
          Finset.sum_pair (fun h ↦ by have := congrArg wordLen h; omega),
          hinner w_v w rfl hcoc1, hinner w_v' (universalGen i * w) hmul2 hcoc2]
      · rw [Finset.sum_eq_single w_v
          (fun x hx hx1 ↦ hzero x hx hx1 (fun h ↦ hwv'_mem (h ▸ hx)))
          (fun h ↦ (h hw_v).elim), hinner w_v w rfl hcoc1,
          C.slice_eq_zero_of_notMem_wordSupp hwv'_mem, zero_mul, add_zero]
    change ∑ x ∈ C.wordSupp v, ∑ y ∈ C.wordSupp u, F x y = 0 at hslice
    rw [hsum_collapse] at hslice
    have happ := congrArg (C.twist (k := k) (C.lift w_v')).symm hslice
    rw [map_add, map_mul, map_mul, map_zero, RingEquiv.symm_apply_apply,
      hlift_wv, C.twist_mul, RingEquiv.symm_apply_apply] at happ
    rw [add_comm]; exact happ
  let f : LaurentPoly k n := C.twist (C.a i) p
  let g : LaurentPoly k n := -q
  have hg_ne : g ≠ 0 := neg_ne_zero.mpr hq_ne
  have hsf : C.twist (C.a i) f = p := C.twist_gen_involutive i p
  have hng : -g = q := neg_neg q
  have hΔ_ne : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0 :=
    (blockDelta_bound hinv hpar f hg_ne).1
  refine ⟨f, g, hg_ne, ?_, C.hasRightScalarInv_block_mul i _ _ hright (by rwa [C.blockDelta_adj]), ?_, ?_⟩
  · obtain ⟨v', D, hD, hv'⟩ := C.exists_clear_scalar_left v hΔ_ne
    refine ⟨v' * C.block i f g, D * d, mul_ne_zero hD hd, ?_⟩
    calc v' * C.block i f g * (C.block i (C.twist (C.a i) f) (-g) * u)
        = v' * C.scalar k (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) * u := by
            rw [mul_assoc, ← mul_assoc (C.block i f g), C.block_mul_adj, ← mul_assoc]
      _ = C.scalar k (D * d) := by rw [hv', mul_assoc, hvu, ← map_mul]
  · intro w hwz; by_contra hgt
    rw [hsf, hng] at hwz
    by_cases hhead : (wordList w).head? = some i
    · cases hwl : wordList w with
      | nil => simp [hwl] at hhead
      | cons x t =>
        have hxi : x = i := by simpa [hwl] using hhead
        subst x
        rw [C.slice_block_mul_of_head hwl] at hwz
        let w' := universalGen i * w
        have hw'_list : wordList w' = t := wordList_gen_mul_of_head hwl
        have hw'_head : (wordList w').head? ≠ some i := by
          rw [hw'_list]
          cases t with
          | nil => simp
          | cons y t' => simp [(List.isChain_cons_cons.mp (hwl ▸ wordList_isChain w)).1.symm]
        have hw'_len : wordLen w' + 1 = wordLen w := by rw [wordLen, hw'_list, wordLen, hwl, List.length_cons]
        have hmul_back : universalGen i * w' = w := by dsimp [w']; rw [← mul_assoc, universalGen_mul_self, one_mul]
        by_cases heq : wordLen w = m + 1
        · exact hwz (by simpa [hmul_back] using hrel w' (by omega) hw'_head)
        · have hu1 : C.slice w u = 0 := by by_contra hne; have := (hpeak.2 w hne).1; omega
          have hu2 : C.slice w' u = 0 := by
            by_contra hne; have hle := (hpeak.2 w' hne).1
            by_cases hlen' : wordLen w' = m + 1
            · exact hw'_head (by simpa [startsWith] using ((hpeak.2 w' hne).2 hlen').resolve_left (Nat.succ_ne_zero m))
            · omega
          rw [hu1, hu2, map_zero, mul_zero, mul_zero, add_zero] at hwz; exact hwz rfl
    · rw [C.slice_block_mul_of_head_ne hhead] at hwz
      have hu1 : C.slice w u = 0 := by
        by_contra hne; have hle := (hpeak.2 w hne).1
        exact hhead (by simpa [startsWith] using ((hpeak.2 w hne).2 (by omega)).resolve_left (Nat.succ_ne_zero m))
      have hu2 : C.slice (universalGen i * w) u = 0 := by
        by_contra hne; have hle := (hpeak.2 _ hne).1
        have : wordLen (universalGen i * w) = wordLen w + 1 := by
          rw [wordLen, wordList_gen_mul_of_head_ne hhead, List.length_cons, ← wordLen]
        omega
      rw [hu1, hu2, map_zero, mul_zero, mul_zero, add_zero] at hwz; exact hwz rfl
  · have hw₀_head : (wordList w₀).head? = some i := by simpa [startsWith] using hw₀_i
    cases hwl : wordList w₀ with
    | nil => simp [hwl] at hw₀_head
    | cons x t =>
      have hxi : x = i := by simpa [hwl] using hw₀_head
      subst x
      let w₁ := universalGen i * w₀
      have hw₁_list : wordList w₁ = t := wordList_gen_mul_of_head hwl
      have hw₁_len : wordLen w₁ = m := by
        rw [wordLen, hw₁_list]; rw [wordLen, hwl, List.length_cons] at hw₀_len; omega
      have hw₁_head : (wordList w₁).head? ≠ some i := by
        rw [hw₁_list]
        cases t with
        | nil => simp
        | cons y t' => simp [(List.isChain_cons_cons.mp (hwl ▸ wordList_isChain w₀)).1.symm]
      have hmul_back : universalGen i * w₁ = w₀ := by dsimp [w₁]; rw [← mul_assoc, universalGen_mul_self, one_mul]
      refine ⟨w₁, hw₁_len, by simp [startsWith, hw₁_head], ?_⟩
      rw [hsf, hng, C.slice_block_mul_of_head_ne hw₁_head, hmul_back]
      intro hz0
      have hrel1 := congrArg (C.twist (k := k) (C.a i)) (hrel w₁ hw₁_len hw₁_head)
      rw [hmul_back, map_add, map_mul, map_mul, map_zero, C.twist_gen_involutive] at hrel1
      have hsub : C.twist (C.a i) q * C.slice w₁ u = -(C.twist (C.a i) p * C.twist (C.a i) (C.slice w₀ u)) :=
        eq_neg_of_add_eq_zero_right hrel1
      have hΔ_eq : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g =
          C.twist (C.a i) p * p - monomialY k (C.sqVec i) * C.twist (C.a i) q * q := by
        unfold blockDelta
        change C.twist (C.a i) p * C.twist (C.a i) (C.twist (C.a i) p) -
            monomialY k (C.sqVec i) * C.twist (C.a i) (-q) * (-q) = _
        rw [C.twist_gen_involutive, map_neg]; ring
      have hprod0 : -(blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) * C.twist (C.a i) (C.slice w₀ u) = 0 := by
        have h0 : C.twist (C.a i) q *
            (p * C.slice w₁ u + q * monomialY k (C.sqVec i) * C.twist (C.a i) (C.slice w₀ u)) = 0 := by
          rw [hz0, mul_zero]
        rw [hΔ_eq]
        calc -(C.twist (C.a i) p * p - monomialY k (C.sqVec i) * C.twist (C.a i) q * q) *
              C.twist (C.a i) (C.slice w₀ u)
            = p * -(C.twist (C.a i) p * C.twist (C.a i) (C.slice w₀ u)) +
                monomialY k (C.sqVec i) * C.twist (C.a i) q * q * C.twist (C.a i) (C.slice w₀ u) := by ring
          _ = C.twist (C.a i) q *
                (p * C.slice w₁ u + q * monomialY k (C.sqVec i) * C.twist (C.a i) (C.slice w₀ u)) := by
              rw [← hsub]; ring
          _ = 0 := h0
      have htw_w0_ne : C.twist (k := k) (C.a i) (C.slice w₀ u) ≠ 0 := fun h0 ↦
        hw₀_ne ((C.twist _).injective (h0.trans (map_zero _).symm))
      exact mul_ne_zero (neg_ne_zero.mpr hΔ_ne) htw_w0_ne hprod0

/-- Any right-invertible element supported in a single `π.ker`-coset is a monomial. -/
theorem monomial_of_isSingleCoset {u v : MonoidAlgebra k G}
    (hs : C.IsSingleCoset u) (huv : u * v = 1) : ∃ g c, u = MonoidAlgebra.single g c := by
  obtain ⟨w, hw⟩ := hs
  have hu : u = C.piece w (C.slice w u) := C.eq_piece_of_isSingleCoset hw
  have hv_piece : C.slice 1 (u * v) = 1 := by
    rw [huv, ← map_one (C.scalar k), C.slice_scalar, ite_eq_left rfl]
  have hunit : IsUnit (C.slice w u) := by
    rw [hu, piece, mul_assoc, C.slice_scalar_mul] at hv_piece
    exact isUnit_of_dvd_one ⟨C.slice 1 (MonoidAlgebra.of k G (C.lift w) * v), hv_piece.symm⟩
  obtain ⟨x, c, hxc⟩ := single_of_isUnit hunit
  exact ⟨C.lat x * C.lift w, c, by
    rw [hu, piece, hxc, C.scalar_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]⟩

end GroupRing

end DecidableLift

end CoxeterExt

end UnitGen
