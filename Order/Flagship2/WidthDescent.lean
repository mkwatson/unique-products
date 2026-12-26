module

public import Collision
public import Order.Flagship2.DihedralPeel
public import Order.Flagship2.CutInvariant
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Width descent and trivial units for hyperbolic `D_∞`-affine groups

This file combines the Laurent width calculus (`Flagship2/LaurentWidth.lean`), the dihedral
peeling reduction (`Flagship2/DihedralPeel.lean`), and the module-theoretic cut invariants
(`Flagship2/CutInvariant.lean`) to prove that `R[G]` has only trivial units
(`Collision.HasTrivialUnits R G`) over every commutative integral domain `R` whenever the two
reflection axes are transverse.

## Main results

* `Flagship2.cut_width_gain`: the fundamental width-gain inequality
  `2 * w_{φ_r}(cut_{!r}(u)) + w_{φ_r}(Δ_r(f, g)) ≤ w_{φ_r}(cut_r(u)) + w_{φ_r}(cut_r(z)) +
  2 * w_{φ_r}(g)`.
* `Flagship2.meter_strict_growth`: inductive strict growth along the dihedral peeling sequence:
  every reversible element either lies in a single coset or satisfies `meter (!r) < meter r`.
* `Flagship2.hasTrivialUnits_of_reflectionLifts`: `Collision.HasTrivialUnits R G` over every
  commutative integral domain `R` when `Transverse Ls.axis Lt.axis`.
-/

@[expose] public section

namespace Flagship2

open Associates CutInvariant MonoidAlgebra

/-! ### UFD structure on `k[ℤ²]` and width of associates -/

section AssocWidth

private theorem laurentPolynomial_ufm {R : Type*} [CommRing R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid (LaurentPolynomial R) :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) _

/-- The two-variable Laurent polynomial ring `k[ℤ²]` over any field `k` is a UFD. -/
instance laurentPoly_ufm {k : Type*} [Field k] : UniqueFactorizationMonoid (LaurentPoly k) := by
  apply AddMonoidAlgebra.curryRingEquiv.toMulEquiv.symm.uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid (LaurentPolynomial k) := laurentPolynomial_ufm
  exact laurentPolynomial_ufm (R := LaurentPolynomial k)

variable {k : Type*} [Field k]

/-- Directional width of an associate class in `Associates (LaurentPoly k)`. -/
noncomputable def assocWidth (p : LinearForm) (x : Associates (LaurentPoly k)) : ℤ :=
  width p (Quot.out x)

/-- `assocWidth p (Associates.mk a) = width p a` for nonzero `a`. -/
theorem assocWidth_mk (p : LinearForm) {a : LaurentPoly k} (ha : a ≠ 0) :
    assocWidth p (Associates.mk a) = width p a :=
  width_of_associated p (mk_eq_mk_iff_associated.mp (quot_out (Associates.mk a))) ha

/-- `assocWidth` is additive on nonzero associates. -/
theorem assocWidth_mul (p : LinearForm) {x y : Associates (LaurentPoly k)} (hx : x ≠ 0)
    (hy : y ≠ 0) : assocWidth p (x * y) = assocWidth p x + assocWidth p y := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  rw [mk_ne_zero] at hx hy
  rw [mk_mul_mk, assocWidth_mk p (mul_ne_zero hx hy), assocWidth_mk p hx, assocWidth_mk p hy,
    width_mul p hx hy]

/-- `assocWidth` is monotone with respect to divisibility on nonzero associates. -/
theorem assocWidth_le_of_le (p : LinearForm) {x y : Associates (LaurentPoly k)}
    (h : x ≤ y) (hy : y ≠ 0) : assocWidth p x ≤ assocWidth p y := by
  apply width_le_of_dvd
  · rw [← mk_le_mk_iff_dvd, quot_out, quot_out]
    exact h
  · rw [← mk_ne_zero, quot_out]
    exact hy

/-- The unit associate `1` has width `0` in every direction. -/
@[simp]
theorem assocWidth_one (p : LinearForm) : assocWidth p (1 : Associates (LaurentPoly k)) = 0 := by
  rw [← mk_one, assocWidth_mk p one_ne_zero, width_eq_zero_of_isUnit p isUnit_one]

/-- Matching condition linking a `SemilinearTurn` over `k[ℤ²]` to a `ReflectionAxis`. -/
def TurnMatchesAxis {V : Type*} [AddCommGroup V] [Module (LaurentPoly k) V]
    (t : SemilinearTurn (LaurentPoly k) V) (ax : ReflectionAxis) : Prop :=
  (∀ f, t.σ f = ax.flip f) ∧ t.y = ax.monomialY k

/-- **Cut width gain inequality**: combining the balance equation with the two local margin
divisibilities yields the exact width gain for a block change `z = change T u r f g`. -/
theorem cut_width_gain {V : Type*} [AddCommGroup V] [Module (LaurentPoly k) V]
    (T : Bool → SemilinearTurn (LaurentPoly k) V) (u : V) (r : Bool) (a : ReflectionAxis)
    (hmatch : TurnMatchesAxis (T r) a) {f g : LaurentPoly k} (hg : g ≠ 0)
    (pu : Bounded T u) (pz : Bounded T (change T u r f g)) :
    2 * assocWidth a.φ (cut T u (!r)) + width a.φ (a.delta f g) ≤
      assocWidth a.φ (cut T u r) + assocWidth a.φ (cut T (change T u r f g) r) +
        2 * width a.φ g := by
  let z := change T u r f g
  let i := cutSize T u + cutSize T z
  have hiu : cutSize T u ≤ 2 * i := by unfold i; omega
  have hiz : cutSize T z ≤ 2 * i := by unfold i; omega
  have hde : turnDelta T r f g = a.delta f g := by
    simp only [turnDelta, offCoeff, hmatch.1, hmatch.2, ReflectionAxis.delta]
  have hd := (a.delta_bound f hg).1
  have hnz : turnDelta T r f g ≠ 0 := hde ▸ hd
  have hact_w : ∀ {x : Associates (LaurentPoly k)}, x ≠ 0 →
      assocWidth a.φ (act (T r).σ x) = assocWidth a.φ x := by
    intro x hx
    obtain ⟨b, rfl⟩ := mk_surjective x
    rw [mk_ne_zero] at hx
    rw [act_mk, hmatch.1, assocWidth_mk _ (a.flip_ne_zero hx), assocWidth_mk _ hx, a.width_flip hx]
  have hmeas : ∀ (v : V) (pv : Bounded T v), cutSize T v ≤ 2 * i →
      assocWidth a.φ (cut T v r) + assocWidth a.φ (edgeGcd0 T v r i) =
        assocWidth a.φ (cut T v (!r)) + assocWidth a.φ (edgeGcd1 T v r i) := fun v pv hlv ↦ by
    rw [← assocWidth_mul a.φ (cut_ne_zero T v r pv) (edgeGcd0_ne_zero T v r i pv),
      balance_eqn T v r i pv hlv,
      assocWidth_mul a.φ (cut_ne_zero T v (!r) pv)
        ((T r).act_ne_zero (edgeGcd1_ne_zero T v r i pv hlv)),
      hact_w (edgeGcd1_ne_zero T v r i pv hlv)]
  obtain ⟨hx, hy⟩ := margin_bounds T u r i f g hnz
  rw [hde] at hy
  have hc := assocWidth_le_of_le a.φ hx
    (mul_ne_zero (mk_ne_zero.mpr hg) (edgeGcd1_ne_zero T u r i pu hiu))
  have hd' := assocWidth_le_of_le a.φ hy
    (mul_ne_zero (mk_ne_zero.mpr hg) (edgeGcd1_ne_zero T z r i pz hiz))
  rw [assocWidth_mul a.φ (mk_ne_zero.mpr hg) (edgeGcd1_ne_zero T u r i pu hiu),
    assocWidth_mk _ hg] at hc
  rw [assocWidth_mul a.φ (mk_ne_zero.mpr hg) (edgeGcd1_ne_zero T z r i pz hiz),
    assocWidth_mul a.φ (mk_ne_zero.mpr hd) (edgeGcd0_ne_zero T u r i pu),
    assocWidth_mk _ hd, assocWidth_mk _ hg] at hd'
  have hmu := hmeas u pu hiu
  have hmz := hmeas z pz hiz
  unfold z at hmz hd'
  rw [cut_change_opposite T u r f g pu pz hnz] at hmz
  omega

/-- **Transverse reflection comparison on cuts**: since `cut T u r` is `σ_r`-fixed, any transverse
functional `b.φ` (`b.φ a.y ≠ 0`) dominates `a.φ` on `cut T u r`. -/
theorem cut_width_reflect_le {V : Type*} [AddCommGroup V] [Module (LaurentPoly k) V]
    (T : Bool → SemilinearTurn (LaurentPoly k) V) (u : V) (r : Bool) (a b : ReflectionAxis)
    (hmatch : TurnMatchesAxis (T r) a) (hcross : b.φ a.y ≠ 0) (p : Bounded T u) :
    assocWidth a.φ (cut T u r) ≤ assocWidth b.φ (cut T u r) := by
  have hfix := cut_fixed T u r p
  have hne := cut_ne_zero T u r p
  generalize cut T u r = x at hfix hne ⊢
  obtain ⟨c, rfl⟩ := mk_surjective x
  rw [mk_ne_zero] at hne
  rw [assocWidth_mk _ hne, assocWidth_mk _ hne]
  rw [act_mk, hmatch.1] at hfix
  exact a.width_le_of_associated_flip b.φ hcross hne (mk_eq_mk_iff_associated.mp hfix.symm)

end AssocWidth

/-! ### Instantiating `SemilinearTurn` on `k[G]` and strict meter growth -/

section GroupRingDescent

variable {G : Type*} [Group G] (D : DihedralCoords G) {k : Type*} [Field k]

/-- Type alias viewing `MonoidAlgebra k G` as a left module over `LaurentPoly k` via `D.scalar`. -/
abbrev DihedralSpace (_ : DihedralCoords G) (k : Type*) [Field k] := MonoidAlgebra k G

/-- Left `k[ℤ²]`-module structure on `DihedralSpace D k` via `D.scalar k`. -/
noncomputable instance dihedralSpaceModule : Module (LaurentPoly k) (DihedralSpace D k) :=
  Module.compHom (MonoidAlgebra k G) (D.scalar k).toRingHom

/-- The two semilinear turns on `DihedralSpace D k` given by left multiplication by the two
normalized reflection lifts. -/
noncomputable def turns (k : Type*) [Field k] (r : Bool) :
    SemilinearTurn (LaurentPoly k) (DihedralSpace D k) where
  σ := (D.twist (k := k) (dihedralSign r)).toRingEquiv
  σ_inv f := by
    change D.twist (dihedralSign r) (D.twist (dihedralSign r) f) = f
    unfold DihedralCoords.twist
    rw [D.action_sign]
    exact (D.axis r).flip_involutive f
  a := AddMonoidHom.mulLeft (MonoidAlgebra.of k G (D.lift (dihedralSign r)))
  map_smul c x := by
    change MonoidAlgebra.of k G _ * (D.scalar k c * x) =
      D.scalar k (D.twist (dihedralSign r) c) * (MonoidAlgebra.of k G _ * x)
    rw [← mul_assoc, D.of_lift_mul_scalar, mul_assoc]
  y := (D.axis r).monomialY k
  y_unit := (D.axis r).isUnit_monomialY
  a_sq x := by
    change MonoidAlgebra.of k G _ * (MonoidAlgebra.of k G _ * x) =
      D.scalar k ((D.axis r).monomialY k) * x
    rw [← mul_assoc, D.of_lift_sign_sq]

private theorem turns_match (r : Bool) : TurnMatchesAxis (turns D k r) (D.axis r) :=
  ⟨fun _ ↦ by change D.twist (dihedralSign r) _ = _; rw [DihedralCoords.twist, D.action_sign]; rfl,
    rfl⟩

private theorem block_mul_eq_change (u : DihedralSpace D k) (r : Bool) (f g : LaurentPoly k) :
    D.block r f g * u = change (turns D k) u r f g := by
  change (D.scalar k f + D.scalar k g * MonoidAlgebra.of k G (D.lift (dihedralSign r))) * u =
    D.scalar k f * u + D.scalar k g * (MonoidAlgebra.of k G (D.lift (dihedralSign r)) * u)
  rw [add_mul, mul_assoc]

private theorem turnDelta_eq_delta (r : Bool) (f g : LaurentPoly k) :
    turnDelta (turns D k) r f g = (D.axis r).delta f g := by
  simp only [turnDelta, offCoeff, (turns_match D r).1, (turns_match D r).2, ReflectionAxis.delta]

private noncomputable def readForm (v : DihedralSpace D k) :
    DihedralSpace D k →ₗ[LaurentPoly k] LaurentPoly k where
  toFun x := D.slice 0 (x * v)
  map_add' _ _ := by rw [add_mul, map_add]
  map_smul' c x := by
    change D.slice 0 (D.scalar k c * x * v) = c * D.slice 0 (x * v)
    rw [mul_assoc, D.slice_scalar_mul]

private theorem tip_eq_lift_mul (u : DihedralSpace D k) (r : Bool) (n : ℕ) :
    tip (turns D k) u r n = MonoidAlgebra.of k G (D.lift (dihedralEndpt r n)) * u := by
  induction n generalizing r with
  | zero =>
    rw [tip, show dihedralEndpt r 0 = 0 by simp [dihedralEndpt], D.lift_zero, map_one, one_mul]
  | succ n ih =>
    rw [tip, ih]
    change MonoidAlgebra.of k G (D.lift (dihedralSign r)) *
      (MonoidAlgebra.of k G (D.lift (dihedralEndpt (!r) n)) * u) = _
    rw [← mul_assoc, ← map_mul,
      D.lift_reduced _ _ (by cases r <;> simp [dihedralEndpt, dihedralSign]),
      show dihedralSign r - dihedralEndpt (!r) n = dihedralEndpt r (n + 1) by
        cases r <;> simp [dihedralSign, dihedralEndpt] <;> omega]

private theorem readForm_kills_branch {u v : DihedralSpace D k} {c : LaurentPoly k}
    (he : u * v = D.scalar k c) (r : Bool) (n : ℕ) :
    Kills (readForm D v) (branch (turns D k) u r n) := by
  induction n with
  | zero => simp [branch, ray, Kills]
  | succ n ih =>
    rw [branch, ray_succ_eq_append, List.map_append, kills_append]
    refine ⟨ih, ?_⟩
    rw [List.map_singleton, kills_cons]
    refine ⟨?_, by simp [Kills]⟩
    change D.slice 0 (tip (turns D k) u r (n + 1) * v) = 0
    have hne : dihedralEndpt r (n + 1) ≠ 0 := by
      cases r <;> simp [dihedralEndpt, dihedralSign] <;> omega
    rw [tip_eq_lift_mul, mul_assoc, he, D.of_lift_mul_scalar]
    change D.slice 0 (D.piece _ _) = 0
    rw [D.slice_piece, ite_eq_right hne]

/-- `HasRightScalarInv u` means `u * v = scalar c` for some `v ∈ k[G]` and nonzero `c ∈ k[ℤ²]`. -/
def HasRightScalarInv (u : DihedralSpace D k) : Prop :=
  ∃ (v : DihedralSpace D k) (c : LaurentPoly k), c ≠ 0 ∧ u * v = D.scalar k c

private theorem bounded_of_hasRightScalarInv {u : DihedralSpace D k}
    (h : HasRightScalarInv D u) : Bounded (turns D k) u := by
  obtain ⟨v, c, hc, he⟩ := h
  intro q
  refine ⟨Associates.mk c, mk_ne_zero.mpr hc, fun i ↦ ?_⟩
  have hz := le_colGcd_iff.mp (le_refl (originGcd (turns D k) u q i))
    (readForm D v) (readForm_kills_branch D he q i)
  change originGcd (turns D k) u q i ≤ Associates.mk (D.slice 0 (u * v)) at hz
  rw [he, D.slice_scalar, ite_eq_left rfl] at hz
  exact hz

private theorem cut_eq_one_of_divides {u v : DihedralSpace D k} {c : LaurentPoly k} (r : Bool)
    (hc : c ≠ 0) (he : u * v = D.scalar k c)
    (hleft : ∀ l : DihedralSpace D k →ₗ[LaurentPoly k] LaurentPoly k, c ∣ l u) :
    cut (turns D k) u r = 1 := by
  have hb : Bounded (turns D k) u := bounded_of_hasRightScalarInv D ⟨v, c, hc, he⟩
  have hconst (q : Bool) (i : ℕ) : originGcd (turns D k) u q i = Associates.mk c := by
    apply le_antisymm
    · have hz := le_colGcd_iff.mp (le_refl (originGcd (turns D k) u q i))
        (readForm D v) (readForm_kills_branch D he q i)
      change originGcd (turns D k) u q i ≤ Associates.mk (D.slice 0 (u * v)) at hz
      rw [he, D.slice_scalar, ite_eq_left rfl] at hz
      exact hz
    · exact le_colGcd_iff.mpr fun l _ ↦ mk_le_mk_iff_dvd.mpr (hleft l)
  exact cut_eq_one_of_uncoupled (turns D k) u r hb fun q i ↦ (hconst q i).trans (hconst q 0).symm

private theorem cut_eq_one_of_isUnit {u : DihedralSpace D k} (r : Bool) (hu : IsUnit u) :
    HasRightScalarInv D u ∧ cut (turns D k) u r = 1 := by
  obtain ⟨x, rfl⟩ := hu
  have heq : (x.val : DihedralSpace D k) * ↑x⁻¹ = D.scalar k 1 := by simp
  exact ⟨⟨_, _, one_ne_zero, heq⟩, cut_eq_one_of_divides D r one_ne_zero heq fun _ ↦ one_dvd _⟩

private theorem cut_eq_one_of_isSingleCoset {u : DihedralSpace D k} (r : Bool)
    (hs : D.IsSingleCoset u) (hne : u ≠ 0) : cut (turns D k) u r = 1 := by
  obtain ⟨i, hi⟩ := hs
  have hpiece : u = D.piece i (D.slice i u) := D.eq_piece_of_isSingleCoset hi
  have hslice_ne : D.slice i u ≠ 0 := by
    intro hz
    rw [hz, DihedralCoords.piece, map_zero, zero_mul] at hpiece
    exact hne hpiece
  apply cut_eq_one_of_divides D r (v := MonoidAlgebra.of k G (D.lift i)⁻¹) hslice_ne
  · conv_lhs => rw [hpiece, DihedralCoords.piece, mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      mul_one]
  · intro l
    conv_rhs => rw [hpiece]
    exact ⟨l (MonoidAlgebra.of k G (D.lift i)),
      l.map_smul (D.slice i u) (MonoidAlgebra.of k G (D.lift i))⟩

private theorem hasRightScalarInv_scalar_mul {u : DihedralSpace D k} {f : LaurentPoly k}
    (h : HasRightScalarInv D u) (hf : f ≠ 0) : HasRightScalarInv D (D.scalar k f * u) := by
  obtain ⟨v, c, hc, he⟩ := h
  exact ⟨v, f * c, mul_ne_zero hf hc, by rw [mul_assoc, he, map_mul]⟩

private theorem cut_scalar_mul {u : DihedralSpace D k} (r : Bool) {f : LaurentPoly k}
    (h : HasRightScalarInv D u) (hf : f ≠ 0) :
    cut (turns D k) (D.scalar k f * u) r = cut (turns D k) u r :=
  cut_eq_of_annEquiv (turns D k) u r (bounded_of_hasRightScalarInv D h)
    (bounded_of_hasRightScalarInv D (hasRightScalarInv_scalar_mul D h hf))
    fun _ ↦ annEquiv_ray_smul (turns D k) u (!r) _ f hf

private theorem hasRightScalarInv_block_mul {u : DihedralSpace D k} (r : Bool)
    (f g : LaurentPoly k) (h : HasRightScalarInv D u) (hnz : f ≠ 0 ∨ g ≠ 0) :
    HasRightScalarInv D (D.block r f g * u) := by
  obtain ⟨v, c, hc, he⟩ := h
  let b := (D.axis r).flip c
  let d := c * b
  have hnd : d ≠ 0 := mul_ne_zero hc ((D.axis r).flip_ne_zero hc)
  have hfixed : D.twist (dihedralSign r) d = d := by
    have ha : (turns D k r).σ c = b := (turns_match D r).1 c
    change (turns D k r).σ (c * b) = c * b
    rw [map_mul, ← ha, (turns D k r).σ_inv, mul_comm]
  have hcomm : D.block r f g * D.scalar k d = D.scalar k d * D.block r f g := by
    change (D.scalar k f + D.scalar k g * MonoidAlgebra.of k G (D.lift (dihedralSign r))) *
        D.scalar k d =
      D.scalar k d *
        (D.scalar k f + D.scalar k g * MonoidAlgebra.of k G (D.lift (dihedralSign r)))
    rw [add_mul, mul_add, mul_assoc, D.of_lift_mul_scalar, hfixed, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm f d, mul_comm g d]
  let y := D.block r ((D.axis r).flip f) (-g)
  refine ⟨v * D.scalar k b * y, d * (D.axis r).delta f g,
    mul_ne_zero hnd ((D.axis r).delta_ne_zero hnz), ?_⟩
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ u, he, mul_assoc _ (D.scalar k c), ← map_mul]
  change D.block r f g * D.scalar k d * y = _
  rw [hcomm, mul_assoc]
  exact (congrArg (fun z : DihedralSpace D k ↦ D.scalar k d * z) (D.block_mul_adj r f g)).trans
    (map_mul (D.scalar k) _ _).symm

/-- The directional width meter `w_{φ_r}(cut_r(u))` of `u` on side `r`. -/
noncomputable def meter (u : DihedralSpace D k) (r : Bool) : ℤ :=
  assocWidth (D.axis r).φ (cut (turns D k) u r)

private theorem meter_one_step (u : DihedralSpace D k) (r : Bool) {f g : LaurentPoly k}
    (hp : HasRightScalarInv D u) (hg : g ≠ 0) :
    meter D (D.block r f g * u) (!r) = meter D u (!r) ∧
    2 * assocWidth (D.axis r).φ (cut (turns D k) u (!r)) +
        width (D.axis r).φ ((D.axis r).delta f g) ≤
      meter D u r + meter D (D.block r f g * u) r + 2 * width (D.axis r).φ g := by
  have hb := bounded_of_hasRightScalarInv D hp
  have hc := bounded_of_hasRightScalarInv D (hasRightScalarInv_block_mul D r f g hp (.inr hg))
  have hnn := ((D.axis r).delta_bound f hg).1
  rw [block_mul_eq_change] at hc ⊢
  unfold meter
  rw [← turnDelta_eq_delta D] at hnn
  rw [cut_change_opposite (turns D k) u r f g hb hc hnn]
  exact ⟨rfl, cut_width_gain (turns D k) u r (D.axis r) (turns_match D r) hg hb hc⟩

private theorem meter_pos_of_singleCoset_le (u : DihedralSpace D k) (r : Bool) {f g : LaurentPoly k}
    (hp : HasRightScalarInv D u) (hs : D.IsSingleCoset u) (hne : u ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hle : width (D.axis r).φ g ≤ width (D.axis r).φ f) :
    0 < meter D (D.block r f g * u) r := by
  have hb := (meter_one_step D u r (f := f) hp hg).2
  have hq := ((D.axis r).delta_mixed hf hg).2.2.2 hle
  have ha : meter D u r = 0 := by
    rw [meter, cut_eq_one_of_isSingleCoset D r hs hne, assocWidth_one]
  rw [ha, cut_eq_one_of_isSingleCoset D (!r) hs hne, assocWidth_one] at hb
  omega

private theorem meter_pos_of_singleCoset (u : DihedralSpace D k) (r : Bool) {f g : LaurentPoly k}
    (hp : HasRightScalarInv D u) (hs : D.IsSingleCoset u) (hne : u ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) : 0 < meter D (D.block r f g * u) r := by
  rcases le_total (width (D.axis r).φ g) (width (D.axis r).φ f) with hle | hle
  · exact meter_pos_of_singleCoset_le D u r hp hs hne hf hg hle
  let z := D.block r 0 1 * u
  let y := (D.axis r).monomialY k
  have hyn : y ≠ 0 := (D.axis r).monomialY_ne_zero
  have hzy : D.block r (y * g) f * z = D.scalar k y * (D.block r f g * u) := by
    have hze : z = (turns D k r).a u := by unfold z; rw [block_mul_eq_change]; simp [change]
    rw [block_mul_eq_change, hze, block_mul_eq_change]
    change change (turns D k) ((turns D k r).a u) r (y * g) f =
      y • change (turns D k) u r f g
    rw [change, change, (turns D k r).a_sq, (turns_match D r).2, smul_add, mul_smul,
      smul_comm f y, add_comm]
  have hv := hasRightScalarInv_block_mul D r 0 1 hp (.inr one_ne_zero)
  have hnz : z ≠ 0 := by
    obtain ⟨x, c, hcn, he⟩ := hv
    intro hz
    change z * x = _ at he
    rw [hz, zero_mul] at he
    exact D.scalar_ne_zero hcn he.symm
  have hlt : width (D.axis r).φ f ≤ width (D.axis r).φ (y * g) := by
    rw [width_mul _ hyn hg]
    exact hle.trans (le_add_of_nonneg_left (width_nonneg _ hyn))
  have ha := meter_pos_of_singleCoset_le D z r hv (D.isSingleCoset_block_zero hs r 1) hnz
    (mul_ne_zero hyn hg) hf hlt
  rw [hzy, meter, cut_scalar_mul D r (hasRightScalarInv_block_mul D r f g hp (.inr hg)) hyn] at ha
  exact ha

/-- **Strict width-meter growth**: for transverse reflection axes, every two-sided-reversible
element `u` with peak `(r, m)` either lies in a single dihedral coset or satisfies the strict
asymmetry `meter D u (!r) < meter D u r`. -/
theorem meter_strict_growth (htrans : Transverse (D.axis true) (D.axis false))
    {u : DihedralSpace D k} {r : Bool} {m : ℕ}
    (hright : HasRightScalarInv D u) (hleft : D.HasLeftScalarInv u) (hpeak : D.HasPeak u r m) :
    D.IsSingleCoset u ∨ meter D u (!r) < meter D u r := by
  induction m generalizing u r with
  | zero =>
    refine .inl ⟨0, fun j hj ↦ ?_⟩
    have := hpeak.2 j hj
    omega
  | succ m ih =>
    obtain ⟨f, g, hg, hleftz, hpeakz⟩ := D.peel_step hleft hpeak
    let z := D.peel r f g u
    have hrightz : HasRightScalarInv D z :=
      hasRightScalarInv_block_mul D r _ _ hright (.inr (neg_ne_zero.mpr hg))
    have hd := ((D.axis r).delta_bound f hg).1
    have hsame_meter (b : Bool) : meter D (D.block r f g * z) b = meter D u b := by
      unfold z
      rw [D.block_mul_peel, meter, meter, cut_scalar_mul D b hright hd]
    obtain ⟨hsame, hbound⟩ := meter_one_step D z r (f := f) hrightz hg
    rw [hsame_meter] at hsame hbound
    rcases ih hrightz hleftz hpeakz with hsingle | hlt
    · by_cases hf0 : f = 0
      · left
        apply D.isSingleCoset_of_scalar_mul hd
        rw [← D.block_mul_peel u r f g, hf0]
        unfold z at hsingle
        rw [hf0] at hsingle
        exact D.isSingleCoset_block_zero hsingle r g
      · have hpos := meter_pos_of_singleCoset D z r hrightz hsingle hleftz.ne_zero hf0 hg
        rw [hsame_meter] at hpos
        right
        rw [hsame, meter, cut_eq_one_of_isSingleCoset D (!r) hsingle hleftz.ne_zero, assocWidth_one]
        exact hpos
    · right
      rw [Bool.not_not] at hlt
      have hcross : (D.axis r).φ (D.axis (!r)).y ≠ 0 := by
        cases r
        · exact htrans.right
        · exact htrans.left
      have hrefl : meter D z (!r) ≤ assocWidth (D.axis r).φ (cut (turns D k) z (!r)) :=
        cut_width_reflect_le (turns D k) z (!r) (D.axis (!r)) (D.axis r)
          (turns_match D (!r)) hcross (bounded_of_hasRightScalarInv D hrightz)
      have hdelta_le := ((D.axis r).delta_bound f hg).2
      omega

/-- Every unit in `k[G]` over a field `k` is a monomial when the reflection axes are transverse. -/
theorem monomial_of_unit_field (htrans : Transverse (D.axis true) (D.axis false))
    {x y : MonoidAlgebra k G} (hxy : x * y = 1) (hyx : y * x = 1) :
    ∃ g c, x = MonoidAlgebra.single g c := by
  have hu : IsUnit (x : DihedralSpace D k) := ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  have hleft : D.HasLeftScalarInv x := ⟨y, 1, one_ne_zero, by rw [map_one, hyx]⟩
  obtain ⟨r, m, hpeak⟩ := D.exists_hasPeak hleft.ne_zero
  obtain ⟨hright, hcut⟩ := cut_eq_one_of_isUnit D r hu
  have hsingle : D.IsSingleCoset x := by
    rcases meter_strict_growth D htrans hright hleft hpeak with hs | hlt
    · exact hs
    · rw [meter, meter, hcut, (cut_eq_one_of_isUnit D (!r) hu).2, assocWidth_one,
        assocWidth_one] at hlt
      exact (lt_irrefl _ hlt).elim
  exact D.monomial_of_isSingleCoset hsingle hxy

end GroupRingDescent

/-! ### Descent from `FractionRing R` to any commutative integral domain `R` -/

/-- Passing from an integral domain `R` to its fraction field `FractionRing R` preserves trivial
units in `MonoidAlgebra R G`. -/
theorem hasTrivialUnits_of_fractionRing {R G : Type*} [CommRing R] [IsDomain R] [Group G]
    (hfield : ∀ u v : MonoidAlgebra (FractionRing R) G, u * v = 1 → v * u = 1 →
      ∃ g c, u = MonoidAlgebra.single g c) :
    Collision.HasTrivialUnits R G := by
  intro u
  let x : MonoidAlgebra R G := u
  let y : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  have hxy : x * y = 1 := u.mul_inv
  have hyx : y * x = 1 := u.inv_mul
  let j := algebraMap R (FractionRing R)
  let F := mapRingHom G j
  obtain ⟨g, c, heq⟩ := hfield (F x) (F y) (by rw [← map_mul, hxy, map_one])
    (by rw [← map_mul, hyx, map_one])
  have hat_g (h : G) (hn : x.coeff h ≠ 0) : h = g := by
    by_contra hne
    have hc : (F x).coeff h = j (x.coeff h) := coeff_mapRingHom j x h
    rw [heq, coeff_single, Finsupp.single_eq_of_ne hne] at hc
    exact hn (IsFractionRing.injective R (FractionRing R) (hc.symm.trans (map_zero j).symm))
  have hxn : x ≠ 0 := u.ne_zero
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr
    (show x.coeff ≠ 0 from fun h ↦ hxn (coeff_injective (h.trans coeff_zero.symm)))
  have hap : a = g := hat_g a (Finsupp.mem_support_iff.mp ha)
  have hex : x = MonoidAlgebra.single a (x.coeff a) := by
    apply coeff_injective
    rw [coeff_single]
    ext h
    by_cases he : h = a
    · rw [he, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne he]
      by_contra hn
      exact he ((hat_g h hn).trans hap.symm)
  have hmul₁ : x.coeff a * y.coeff a⁻¹ = 1 := by
    have ht := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff 1) hxy
    rw [hex, coeff_single_mul_apply, mul_one, one_def, coeff_single,
      Finsupp.single_eq_same] at ht
    exact ht
  have hmul₂ : y.coeff a⁻¹ * x.coeff a = 1 := by
    rw [mul_comm]
    exact hmul₁
  exact ⟨a, Units.mk (x.coeff a) (y.coeff a⁻¹) hmul₁ hmul₂, hex⟩

/-- **Trivial-units theorem for hyperbolic `D_∞`-affine groups**: given transverse normalized
reflection lifts `Ls, Lt`, `MonoidAlgebra R G` has only trivial units over every commutative
integral domain `R`. -/
theorem hasTrivialUnits_of_reflectionLifts {G : Type*} [Group G] (π : G →* DihedralGroup 0)
    (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
    (Ls : ReflectionLift π e (DihedralGroup.sr 0))
    (Lt : ReflectionLift π e (DihedralGroup.sr 1))
    (htrans : Transverse Ls.axis Lt.axis)
    (R : Type*) [CommRing R] [IsDomain R] :
    Collision.HasTrivialUnits R G := by
  let D := DihedralCoords.ofReflectionLifts π e Ls Lt
  exact hasTrivialUnits_of_fractionRing fun _ _ huv hvu ↦
    monomial_of_unit_field D htrans huv hvu

end Flagship2
