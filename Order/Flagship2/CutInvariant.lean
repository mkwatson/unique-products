module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

import Mathlib.Tactic.LinearCombination

/-!
# Cut invariants for modules with two semilinear involutions over a UFD

This file develops the module-theoretic cut-determinant machinery over an arbitrary UFD `R` and
`R`-module `V` equipped with two `σ_r`-semilinear operators `a_r : V →+ V` satisfying
`a_r² = y_r • id` for units `y_r ∈ Rˣ`.

## Mathematical overview

1. **Flag volumes (`colGcd`, `flagVol`)**: for `v ∈ V` and a list `A` of vectors in `V`,
   `colGcd v A ∈ Associates R` is the gcd of `l(v)` over all `R`-linear forms `l : V →ₗ[R] R`
   annihilating `A`. The `2 × 2` determinant identity (`colGcd_exchange`) shows that the flag
   volume `flagVol A = ∏ᵢ colGcd aᵢ A_{>i}` is permutation-invariant (`flagVol_perm`).
2. **Relative index (`relIndex`)**: defined by `flagVol (A ++ B) = relIndex A B * flagVol A *
   flagVol B`. It is symmetric, depends only on the annihilator equivalence classes of `A` and
   `B`, and satisfies the single-vector exchange law (`relIndex_move`).
3. **Stabilizing rays and cuts (`cut`)**: starting from a bounded vector `u ∈ V`, the alternating
   rays from `u` in the `true` and `false` directions stabilize in `Associates R` by well-founded
   divisibility, defining the two canonical cut invariants `cut T u true` and `cut T u false` in
   `Associates R` with `cut T u r = act (T r).σ (cut T u r)`.
4. **Local margin bounds (`margin_bounds`, `balance_eqn`)**: under a block change
   `z = f • u + g • a_r(u)` with nonzero determinant `Δ_r(f, g)`, the opposite cut is unchanged
   (`cut_change_opposite`) and the middle-edge column gcds satisfy the balance equation
   `cut_r * a₀ = cut_{!r} * σ_r(a₁)` together with the two local divisibilities
   `a₀(z) ∣ g * a₁(u)` and `Δ_r(f, g) * a₀(u) ∣ g * a₁(z)`.

## Main results

* `Flagship2.CutInvariant.cut_fixed`: `cut T u r = act (T r).σ (cut T u r)`.
* `Flagship2.CutInvariant.cut_eq_one_of_uncoupled`: if later columns impose no extra divisibility
  at `u`, then `cut T u r = 1`.
* `Flagship2.CutInvariant.cut_change_opposite`: `cut T (change T u r f g) (!r) = cut T u (!r)`.
* `Flagship2.CutInvariant.balance_eqn` and `Flagship2.CutInvariant.margin_bounds`: the algebraic
  inequalities driving the width-gain step in `Order/Flagship2/WidthDescent.lean`.
-/

@[expose] public section

namespace Flagship2.CutInvariant

open Associates

/-! ### Content and stabilization in a UFD -/

section UFD

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- `Content z m` asserts that `m` is a gcd of the family `z : I → R`, tested against arbitrary
multiples `t * m`. -/
def Content {I : Type*} (z : I → R) (m : R) : Prop :=
  ∀ d t : R, d ∣ t * m ↔ ∀ i, d ∣ t * z i

/-- Every family of elements in a UFD has a finite sub-gcd serving as its content. -/
theorem exists_content {ι : Type*} (f : ι → R) : ∃ h : R, Content f h := by
  classical
  let _ : NormalizedGCDMonoid R := Classical.choice inferInstance
  let _ : WellFoundedLT (Associates R) := WfDvdMonoid.wellFoundedLT_associates
  let g (s : Finset ι) := Associates.mk (s.gcd f)
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range g) ⟨_, ∅, rfl⟩
  have hdiv (i : ι) : s.gcd f ∣ f i := by
    have hle : g (insert i s) ≤ g s :=
      mk_le_mk_iff_dvd.mpr (Finset.gcd_mono (Finset.subset_insert _ _))
    have heq := hle.eq_of_not_lt (hmin _ ⟨insert i s, rfl⟩)
    exact (mk_le_mk_iff_dvd.mp heq.ge).trans (Finset.gcd_dvd (Finset.mem_insert_self _ _))
  refine ⟨s.gcd f, fun d t ↦ ⟨fun hd i ↦ hd.trans (mul_dvd_mul_left _ (hdiv i)), ?_⟩⟩
  exact fun he ↦
    (Finset.dvd_gcd (s := s) (f := fun i ↦ t * f i) fun i _ ↦ he i).trans
      (Finset.gcd_mul_left' s f t).dvd

/-- Any monotone sequence in `Associates R` dividing a nonzero element stabilizes. -/
theorem associates_stabilize {b : Associates R} (f : ℕ → Associates R) (hmono : Monotone f)
    (hb : b ≠ 0) (hdvd : ∀ n, f n ∣ b) : ∃ n, ∀ i ≥ n, f i = f n := by
  choose p hp using hdvd
  let _ : WellFoundedLT (Associates R) := WfDvdMonoid.wellFoundedLT_associates
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range p) ⟨_, 0, rfl⟩
  refine ⟨n, fun i hi ↦ ?_⟩
  have hnn := mul_ne_zero_iff.mp ((hp n) ▸ hb : f n * p n ≠ 0)
  obtain ⟨x, hx⟩ : f n ∣ f i := hmono hi
  have hle : p i ≤ p n := by
    have hu := (hp n).symm.trans (hp i)
    rw [hx, mul_assoc] at hu
    exact show p i ∣ p n from (mul_left_cancel₀ hnn.1 hu).symm ▸ dvd_mul_left _ _
  have heq := hle.eq_of_not_lt (hmin _ ⟨i, rfl⟩)
  apply mul_right_cancel₀ hnn.2
  rw [← hp n, ← heq, ← hp i]

/-- Induced monoid action of a ring automorphism `σ : R ≃+* R` on `Associates R`. -/
noncomputable def act (σ : R ≃+* R) : Associates R →* Associates R where
  toFun a := Associates.mk (σ (Quot.out a))
  map_one' :=
    mk_eq_one.mpr ((mk_eq_one.mp (quot_out (1 : Associates R))).map σ)
  map_mul' a b := by
    rw [mk_mul_mk, ← map_mul]
    exact mk_eq_mk_iff_associated.mpr
      ((mk_eq_mk_iff_associated.mp (by simp [← mk_mul_mk, quot_out])).map σ)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- `act σ` commutes with `Associates.mk`. -/
@[simp]
theorem act_mk (σ : R ≃+* R) (a : R) : act σ (Associates.mk a) = Associates.mk (σ a) :=
  mk_eq_mk_iff_associated.mpr ((mk_eq_mk_iff_associated.mp (quot_out (Associates.mk a))).map σ)

end UFD

/-! ### Flag volumes and relative indices -/

section FlagIndex

variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V]

/-- `Kills l A` asserts that the `R`-linear functional `l : V →ₗ[R] R` vanishes on every vector
in the list `A`. -/
def Kills (l : V →ₗ[R] R) (A : List V) : Prop :=
  ∀ x ∈ A, l x = 0

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- A linear form kills `v :: A` if and only if it vanishes on `v` and kills `A`. -/
@[simp]
theorem kills_cons {l : V →ₗ[R] R} {v : V} {A : List V} :
    Kills l (v :: A) ↔ l v = 0 ∧ Kills l A := by
  simp [Kills]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- A linear form kills `A ++ B` if and only if it kills both `A` and `B`. -/
@[simp]
theorem kills_append {l : V →ₗ[R] R} {A B : List V} :
    Kills l (A ++ B) ↔ Kills l A ∧ Kills l B := by
  simp [Kills, or_imp, forall_and]

/-- Evaluation of `v` across all `R`-linear forms annihilating `A`. -/
def evalOnAnn (v : V) (A : List V) (l : { l : V →ₗ[R] R // Kills l A }) : R :=
  l.1 v

/-- Column gcd `colGcd v A ∈ Associates R`: gcd of `l(v)` over all `l : V →ₗ[R] R` killing `A`. -/
noncomputable def colGcd (v : V) (A : List V) : Associates R :=
  Associates.mk (Classical.choose (exists_content (evalOnAnn (R := R) v A)))

/-- Divisibility test for `mk t * colGcd v A`. -/
theorem mk_le_mul_colGcd_iff {v : V} {A : List V} {t q : R} :
    Associates.mk q ≤ Associates.mk t * colGcd v A ↔
      ∀ l : V →ₗ[R] R, Kills l A → q ∣ t * l v := by
  unfold colGcd
  rw [mk_mul_mk, mk_le_mk_iff_dvd, Classical.choose_spec (exists_content (evalOnAnn v A))]
  exact ⟨fun h l hz ↦ h ⟨l, hz⟩, fun h l ↦ h l.1 l.2⟩

/-- Divisibility test for `q ≤ colGcd v A`. -/
theorem le_colGcd_iff {v : V} {A : List V} {q : Associates R} :
    q ≤ colGcd v A ↔ ∀ l : V →ₗ[R] R, Kills l A → q ≤ Associates.mk (l v) := by
  obtain ⟨a, rfl⟩ := mk_surjective q
  simpa only [mk_one, one_mul, mk_le_mk_iff_dvd] using
    (mk_le_mul_colGcd_iff (t := (1 : R)) (q := a) (A := A) (v := v))

/-- Shrinking the annihilator subspace can only increase `colGcd`. -/
theorem colGcd_le_of_kills_imp {v : V} {A B : List V}
    (h : ∀ l : V →ₗ[R] R, Kills l B → Kills l A) : colGcd (R := R) v A ≤ colGcd v B :=
  le_colGcd_iff.mpr fun l hz ↦ le_colGcd_iff.mp le_rfl l (h l hz)

/-- Annihilator-equivalent lists yield equal column gcds. -/
theorem colGcd_congr {v : V} {A B : List V}
    (h : ∀ l : V →ₗ[R] R, Kills l B ↔ Kills l A) : colGcd (R := R) v A = colGcd v B :=
  le_antisymm (colGcd_le_of_kills_imp fun l ↦ (h l).mp)
    (colGcd_le_of_kills_imp fun l ↦ (h l).mpr)

/-- `2 × 2` determinant of two linear forms on `(v, w)`. -/
private def det2 (l m : V →ₗ[R] R) (v w : V) : R :=
  l v * m w - m v * l w

private theorem colGcd_mul_le_det2 {v w : V} {A : List V} (l m : V →ₗ[R] R)
    (hl : Kills l A) (hm : Kills m A) :
    colGcd v A * colGcd w (v :: A) ≤ Associates.mk (det2 l m v w) := by
  obtain ⟨a, ha⟩ := mk_surjective (colGcd (R := R) v A)
  obtain ⟨x, hx⟩ := mk_le_mk_iff_dvd.mp (ha.le.trans (le_colGcd_iff.mp le_rfl l hl))
  obtain ⟨y, hy⟩ := mk_le_mk_iff_dvd.mp (ha.le.trans (le_colGcd_iff.mp le_rfl m hm))
  let p := x • m - y • l
  have hp : Kills p (v :: A) := by
    rw [kills_cons]
    refine ⟨by simp [p, hx, hy]; ring, fun z hz ↦ by simp [p, hl z hz, hm z hz]⟩
  have he : det2 l m v w = a * p w := by simp [det2, p, hx, hy]; ring
  rw [he, ← mk_mul_mk, ha]
  exact mul_dvd_mul (dvd_refl _) (le_colGcd_iff.mp le_rfl p hp)

private theorem le_mul_colGcd_pair_of_det2 {v w : V} {A : List V} {z : Associates R} {t : R}
    (h : ∀ l m : V →ₗ[R] R, Kills l A → Kills m A → z ≤ Associates.mk (t * det2 l m v w)) :
    z ≤ Associates.mk t * (colGcd v A * colGcd w (v :: A)) := by
  obtain ⟨a, rfl⟩ := mk_surjective z
  obtain ⟨b, hb⟩ := mk_surjective (colGcd (R := R) w (v :: A))
  rw [← hb, mul_comm _ (Associates.mk b), ← mul_assoc, mk_mul_mk, mk_le_mul_colGcd_iff]
  intro l hl
  rw [mul_right_comm, ← mk_le_mk_iff_dvd, ← mk_mul_mk, hb, mk_le_mul_colGcd_iff]
  intro m hm
  have he := h l m hl (kills_cons.mp hm).2
  rw [mk_le_mk_iff_dvd, det2, (kills_cons.mp hm).1, zero_mul, sub_zero, ← mul_assoc] at he
  exact he

/-- Exchange symmetry `colGcd v A * colGcd w (v :: A) = colGcd w A * colGcd v (w :: A)`. -/
theorem colGcd_exchange {v w : V} {A : List V} :
    colGcd (R := R) v A * colGcd w (v :: A) = colGcd w A * colGcd v (w :: A) := by
  suffices ∀ x y : V, colGcd (R := R) x A * colGcd y (x :: A) ≤
      colGcd y A * colGcd x (y :: A) from le_antisymm (this v w) (this w v)
  intro x y
  rw [← one_mul (colGcd (R := R) y A * colGcd x (y :: A)), ← Associates.mk_one]
  apply le_mul_colGcd_pair_of_det2 (t := (1 : R))
  intro l m hl hm
  rw [one_mul, show det2 l m y x = det2 m l x y by unfold det2; ring]
  exact colGcd_mul_le_det2 m l hm hl

/-- Flag volume of a list of vectors in `V`. -/
noncomputable def flagVol : List V → Associates R
  | [] => 1
  | x :: A => colGcd x A * flagVol A

/-- The flag volume is invariant under permutations of the list. -/
theorem flagVol_perm {A B : List V} (p : A.Perm B) : flagVol (R := R) A = flagVol B := by
  induction p with
  | nil => rfl
  | @cons x a b h ih =>
    rw [flagVol, flagVol, ih,
      colGcd_congr (R := R) (v := x) (A := a) (B := b) fun l ↦ by simp [Kills, h.mem_iff]]
  | swap x y t =>
    rw [flagVol, flagVol, flagVol, flagVol, ← mul_assoc, ← mul_assoc, mul_comm (colGcd x _),
      colGcd_exchange, mul_comm (colGcd y (x :: t))]
  | trans _ _ e f => exact e.trans f

/-- Relative index `relIndex A B` satisfying `flagVol (A ++ B) = relIndex A B * flagVol A *
flagVol B`. -/
noncomputable def relIndex : List V → List V → Associates R
  | [], _ => 1
  | v :: A, B =>
    let h : colGcd (R := R) v A ∣ colGcd v (A ++ B) :=
      colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
    Classical.choose h * relIndex A B

/-- Defining factorization `flagVol (A ++ B) = relIndex A B * (flagVol A * flagVol B)`. -/
theorem flagVol_append {A B : List V} :
    flagVol (R := R) (A ++ B) = relIndex A B * (flagVol A * flagVol B) := by
  induction A with
  | nil => simp [flagVol, relIndex]
  | cons x t ih =>
    simp only [List.cons_append, flagVol, relIndex, ih]
    have h : colGcd (R := R) x t ∣ colGcd x (t ++ B) :=
      colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
    conv_lhs => rw [Classical.choose_spec h]
    ac_rfl

/-- Nonvanishing of `flagVol (A ++ B)` implies nonvanishing of `relIndex A B`, `flagVol A`, and
`flagVol B`. -/
theorem relIndex_factors_ne_zero {A B : List V} (h : flagVol (R := R) (A ++ B) ≠ 0) :
    relIndex (R := R) A B ≠ 0 ∧ flagVol (R := R) A ≠ 0 ∧ flagVol (R := R) B ≠ 0 := by
  rw [flagVol_append, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact h

/-- Symmetry of the relative index: `relIndex A B = relIndex B A`. -/
theorem relIndex_symm {A B : List V} (hn : flagVol (R := R) (A ++ B) ≠ 0) :
    relIndex (R := R) A B = relIndex B A := by
  have hp := flagVol_perm (R := R) (List.perm_append_comm (l₁ := A) (l₂ := B))
  rw [flagVol_append, flagVol_append, mul_comm (flagVol (R := R) B)] at hp
  exact mul_right_cancel₀
    (mul_ne_zero (relIndex_factors_ne_zero hn).2.1 (relIndex_factors_ne_zero hn).2.2) hp

/-- Two lists of vectors are annihilator-equivalent if the same linear forms kill both. -/
def AnnEquiv (R : Type*) [CommRing R] [Module R V] (A B : List V) : Prop :=
  ∀ l : V →ₗ[R] R, Kills l A ↔ Kills l B

/-- Right congruence of `relIndex` under annihilator equivalence. -/
theorem relIndex_congr_right {A B C : List V} (hn : flagVol (R := R) (A ++ B) ≠ 0)
    (he : AnnEquiv R B C) : relIndex (R := R) A B = relIndex A C := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    rw [List.cons_append, flagVol, mul_ne_zero_iff] at hn
    rw [relIndex, relIndex, ih hn.2]
    congr 1
    have hnn := (mul_ne_zero_iff.mp (show colGcd (R := R) x t * flagVol t ≠ 0 from
      (relIndex_factors_ne_zero (A := x :: t) (B := B)
        (by rw [List.cons_append, flagVol]; exact mul_ne_zero hn.1 hn.2)).2.1)).1
    apply mul_left_cancel₀ hnn
    have ha : colGcd (R := R) x t ∣ colGcd x (t ++ B) :=
      colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
    have hb : colGcd (R := R) x t ∣ colGcd x (t ++ C) :=
      colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
    rw [← Classical.choose_spec ha, ← Classical.choose_spec hb]
    exact colGcd_congr fun l ↦ by simp only [kills_append, he l]

/-- Two-sided congruence of `relIndex` under annihilator equivalence. -/
theorem relIndex_congr {A B A' B' : List V} (hn : flagVol (R := R) (A ++ B) ≠ 0)
    (hm : flagVol (R := R) (A' ++ B') ≠ 0) (hea : AnnEquiv R A A') (heb : AnnEquiv R B B') :
    relIndex (R := R) A B = relIndex A' B' := by
  have hp := relIndex_congr_right hn heb
  have hk : flagVol (R := R) (A ++ B') ≠ 0 := by
    rw [flagVol_append, ← hp]
    exact mul_ne_zero (relIndex_factors_ne_zero hn).1
      (mul_ne_zero (relIndex_factors_ne_zero hn).2.1 (relIndex_factors_ne_zero hm).2.2)
  have hl : flagVol (R := R) (B' ++ A) ≠ 0 := by
    rw [flagVol_perm List.perm_append_comm]
    exact hk
  exact hp.trans ((relIndex_symm hk).trans
    ((relIndex_congr_right hl hea).trans (relIndex_symm hm).symm))

/-- Moving a single vector `v` across the cut changes `relIndex` by the ratio of column gcds. -/
theorem relIndex_move {v : V} {A B : List V} (hn : flagVol (R := R) ((v :: A) ++ B) ≠ 0) :
    relIndex (R := R) (v :: A) B * colGcd v A = relIndex A (v :: B) * colGcd v B := by
  have hperm : ((v :: A) ++ B).Perm (A ++ v :: B) := List.perm_middle.symm
  have he := flagVol_perm (R := R) hperm
  rw [flagVol_append, flagVol_append, flagVol, flagVol] at he
  have hp := (relIndex_factors_ne_zero hn).2
  rw [flagVol, mul_ne_zero_iff] at hp
  apply mul_right_cancel₀ (mul_ne_zero hp.1.2 hp.2)
  convert he using 1 <;> ac_rfl

/-- Appending a vector whose column gcd does not change leaves `relIndex` unchanged. -/
theorem relIndex_extend {v : V} {A B : List V} (hn : flagVol (R := R) ((v :: A) ++ B) ≠ 0)
    (he : colGcd (R := R) v (A ++ B) = colGcd v A) :
    relIndex (R := R) (v :: A) B = relIndex A B := by
  apply mul_right_cancel₀
    (mul_ne_zero (relIndex_factors_ne_zero hn).2.1 (relIndex_factors_ne_zero hn).2.2)
  rw [← flagVol_append, List.cons_append, flagVol, flagVol_append, he, flagVol]
  ac_rfl

/-- `relIndex` is invariant under permutations of either list. -/
theorem relIndex_perm {A B A' B' : List V} (hn : flagVol (R := R) (A ++ B) ≠ 0)
    (ha : A.Perm A') (hb : B.Perm B') : relIndex (R := R) A B = relIndex A' B' :=
  relIndex_congr hn (by rw [← flagVol_perm (ha.append hb)]; exact hn)
    (fun l ↦ by simp [Kills, ha.mem_iff]) (fun l ↦ by simp [Kills, hb.mem_iff])

end FlagIndex

/-! ### Semilinear involutions, alternating rays, and cut invariants -/

/-- A `σ`-semilinear operator `a : V →+ V` whose square is scalar multiplication by a unit `y`. -/
structure SemilinearTurn (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  /-- Ring involution on `R`. -/
  σ : R ≃+* R
  /-- `σ` is an involution. -/
  σ_inv : ∀ x, σ (σ x) = x
  /-- Additive operator on `V`. -/
  a : V →+ V
  /-- Semilinearity `a(c • x) = σ(c) • a(x)`. -/
  map_smul : ∀ c x, a (c • x) = σ c • a x
  /-- Scalar `y ∈ Rˣ` with `a² = y • id`. -/
  y : R
  /-- `y` is a unit in `R`. -/
  y_unit : IsUnit y
  /-- Square identity `a(a x) = y • x`. -/
  a_sq : ∀ x, a (a x) = y • x

namespace SemilinearTurn

variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V] (T : SemilinearTurn R V)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- `act T.σ` is an involution on `Associates R`. -/
theorem act_involutive (x : Associates R) : act T.σ (act T.σ x) = x := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  rw [act_mk, act_mk, T.σ_inv]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- `act T.σ` preserves nonvanishing. -/
theorem act_ne_zero {x : Associates R} (hn : x ≠ 0) : act T.σ x ≠ 0 := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  simpa using hn

/-- Pullback of a linear form `l : V →ₗ[R] R` along `T.a`. -/
def pull (l : V →ₗ[R] R) : V →ₗ[R] R where
  toFun x := T.σ (l (T.a x))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [T.map_smul, T.σ_inv]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- A linear form `l` kills `A.map T.a` if and only if its pullback `T.pull l` kills `A`. -/
theorem kills_map_iff (l : V →ₗ[R] R) (A : List V) :
    Kills l (A.map T.a) ↔ Kills (T.pull l) A := by
  simp [Kills, pull]

/-- Shifting a column and its constraint list by `T.a` acts by `act T.σ` on `colGcd`. -/
theorem colGcd_map (v : V) (A : List V) :
    colGcd (R := R) (T.a v) (A.map T.a) = act T.σ (colGcd v A) := by
  apply le_antisymm
  · have h : act T.σ (colGcd (T.a v) (A.map T.a)) ≤ colGcd v A := by
      apply le_colGcd_iff.mpr
      intro l hl
      have hp : Kills (T.pull l) (A.map T.a) := by
        apply (T.kills_map_iff _ _).mpr
        intro x hx
        simp [pull, T.a_sq, hl x hx]
      have hle := le_colGcd_iff.mp (le_refl (colGcd (R := R) (T.a v) (A.map T.a))) (T.pull l) hp
      have hq := map_dvd (act T.σ) hle
      simpa [Associates.dvd_eq_le, pull, T.a_sq, T.σ_inv, ← mk_mul_mk,
        mk_eq_one.mpr T.y_unit] using hq
    have hp := map_dvd (act T.σ) h
    rwa [T.act_involutive] at hp
  · apply le_colGcd_iff.mpr
    intro l hl
    have hp := le_colGcd_iff.mp (le_refl (colGcd (R := R) v A)) (T.pull l)
      ((T.kills_map_iff _ _).mp hl)
    simpa [Associates.dvd_eq_le, pull, T.σ_inv] using map_dvd (act T.σ) hp

/-- Shifting a list by `T.a` acts by `act T.σ` on `flagVol`. -/
theorem flagVol_map (A : List V) : flagVol (R := R) (A.map T.a) = act T.σ (flagVol A) := by
  induction A with
  | nil => simp [flagVol]
  | cons x t ih => rw [List.map_cons, flagVol, flagVol, T.colGcd_map, ih, map_mul]

/-- Shifting both lists by `T.a` acts by `act T.σ` on `relIndex`. -/
theorem relIndex_map {A B : List V} (hn : flagVol (R := R) (A ++ B) ≠ 0) :
    relIndex (R := R) (A.map T.a) (B.map T.a) = act T.σ (relIndex A B) := by
  apply mul_right_cancel₀
    (mul_ne_zero (T.act_ne_zero (relIndex_factors_ne_zero hn).2.1)
      (T.act_ne_zero (relIndex_factors_ne_zero hn).2.2))
  rw [← map_mul, ← map_mul, ← flagVol_append, ← T.flagVol_map, List.map_append, flagVol_append,
    T.flagVol_map, T.flagVol_map, map_mul]

end SemilinearTurn

/-! ### Alternating rays, stabilization, and cut invariants -/

section Cuts

variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V]
  (T : Bool → SemilinearTurn R V) (u : V) (r : Bool) (n m : ℕ)

/-- Alternating ray of length `n` starting at `u` on side `r`. -/
def ray (r : Bool) : ℕ → List V
  | 0 => []
  | n + 1 => u :: (ray (!r) n).map (T r).a

/-- Branch obtained by applying `(T r).a` to the opposite ray of length `n`. -/
def branch : List V :=
  (ray T u (!r) n).map (T r).a

/-- Tip (outermost vector) of the alternating ray at step `n`. -/
def tip (r : Bool) : ℕ → V
  | 0 => u
  | n + 1 => (T r).a (tip (!r) n)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- Appending the outermost tip extends `ray T u r n` to `ray T u r (n + 1)`. -/
theorem ray_succ_eq_append : ray T u r (n + 1) = ray T u r n ++ [tip T u r n] := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [ray, ih, List.map_append, List.map_singleton, ray, tip, List.cons_append]

omit [UniqueFactorizationMonoid R] in
private theorem kills_map_twice (A : List V) (l : V →ₗ[R] R) :
    Kills l ((A.map (T r).a).map (T r).a) ↔ Kills l A := by
  have hy := (T r).y_unit.ne_zero
  simp [Kills, (T r).a_sq, hy]

/-- Frontier column gcd of `tip T u r n` modulo `ray T u r n ++ branch T u (!r) m`. -/
noncomputable def front : Associates R :=
  colGcd (R := R) (tip T u r n) (ray T u r n ++ branch T u (!r) m)

private theorem front_succ :
    front T u r (n + 1) m = act (T r).σ (front T u (!r) n (m + 1)) := by
  unfold front
  rw [tip, ← (T r).colGcd_map, List.map_append]
  apply colGcd_congr
  intro l
  simp only [branch, Bool.not_not, kills_map_twice, ray, kills_append, kills_cons]
  tauto

/-- Origin column gcd `colGcd u (branch T u r n)`. -/
noncomputable def originGcd : Associates R :=
  colGcd (R := R) u (branch T u r n)

private theorem originGcd_mono : Monotone (originGcd T u r) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold originGcd branch
  rw [ray_succ_eq_append, List.map_append]
  exact colGcd_le_of_kills_imp fun _ hl ↦ (kills_append.mp hl).1

/-- `Bounded T u` asserts that the increasing sequence `originGcd T u r i` divides a fixed
nonzero associate on both sides `r : Bool`. -/
def Bounded : Prop :=
  ∀ r : Bool, ∃ b : Associates R, b ≠ 0 ∧ ∀ i, originGcd T u r i ∣ b

private theorem front_stabilizes (p : Bounded T u) :
    ∃ N, ∀ r n m, N ≤ n → front T u r n m = front T u r n 0 := by
  have hbase (q : Bool) : ∃ N, ∀ i ≥ N, originGcd T u q i = originGcd T u q N := by
    obtain ⟨b, hbn, he⟩ := p q
    exact associates_stabilize _ (originGcd_mono T u q) hbn he
  obtain ⟨a, ha⟩ := hbase false
  obtain ⟨b, hb⟩ := hbase true
  have hfix (q : Bool) (i j : ℕ) (hl : max a b ≤ j) :
      front T u q i j = front T u q i (max a b) := by
    suffices ∀ z w, max a b ≤ z → max a b ≤ w → front T u q i z = front T u q i w from
      this j _ hl le_rfl
    induction i generalizing q with
    | zero =>
      intro z w hz hw
      change originGcd T u (!q) z = originGcd T u (!q) w
      cases q
      · exact (hb z (by omega)).trans (hb w (by omega)).symm
      · exact (ha z (by omega)).trans (ha w (by omega)).symm
    | succ i ih =>
      intro z w hz hw
      rw [front_succ, front_succ, ih (!q) (z + 1) (w + 1) (by omega) (by omega)]
  refine ⟨max a b, fun q i j hl ↦ ?_⟩
  suffices ∀ z w, max a b ≤ i + z → max a b ≤ i + w →
      front T u q i z = front T u q i w from this j 0 (by omega) (by omega)
  clear hl
  induction i generalizing q with
  | zero =>
    intro z w hz hw
    exact (hfix q 0 z (by omega)).trans (hfix q 0 w (by omega)).symm
  | succ i ih =>
    intro z w hz hw
    rw [front_succ, front_succ]
    exact congrArg _ (ih (!q) (z + 1) (w + 1) (by omega) (by omega))

private theorem front_ne_zero (p : Bounded T u) : front T u r n m ≠ 0 := by
  induction n generalizing r m with
  | zero =>
    obtain ⟨b, hbn, he⟩ := p (!r)
    exact ne_zero_of_dvd_ne_zero hbn (he m)
  | succ n ih =>
    rw [front_succ]
    exact (T r).act_ne_zero (ih _ _)

private theorem flagVol_ray_branch_ne_zero (p : Bounded T u) :
    flagVol (R := R) (ray T u r n ++ branch T u (!r) m) ≠ 0 := by
  have hray (q : Bool) (i : ℕ) : flagVol (R := R) (ray T u q i) ≠ 0 := by
    induction i generalizing q with
    | zero => exact one_ne_zero
    | succ i ih =>
      obtain ⟨b, hbn, he⟩ := p q
      rw [ray, flagVol, (T q).flagVol_map]
      exact mul_ne_zero (ne_zero_of_dvd_ne_zero hbn (he i)) ((T q).act_ne_zero (ih _))
  induction n with
  | zero =>
    rw [ray, List.nil_append, branch, (T (!r)).flagVol_map]
    exact (T (!r)).act_ne_zero (hray _ _)
  | succ n ih =>
    rw [ray_succ_eq_append, List.append_assoc, List.singleton_append,
      flagVol_perm List.perm_middle, flagVol]
    exact mul_ne_zero (front_ne_zero T u r n m p) ih

/-- Finite-truncation cut index `relIndex (ray (!r) n) (branch r m)`. -/
noncomputable def cutApprox : Associates R :=
  relIndex (R := R) (ray T u (!r) n) (branch T u r m)

private theorem flagVol_cut_ne_zero (p : Bounded T u) :
    flagVol (R := R) (ray T u (!r) n ++ branch T u r m) ≠ 0 := by
  simpa using flagVol_ray_branch_ne_zero T u (!r) n m p

private theorem cutApprox_reverse (p : Bounded T u) :
    cutApprox T u r n m = act (T r).σ (cutApprox T u r m n) := by
  unfold cutApprox
  rw [← (T r).relIndex_map (flagVol_cut_ne_zero T u r m n p),
    relIndex_symm (flagVol_cut_ne_zero T u r n m p)]
  exact relIndex_congr_right
    (by rw [flagVol_perm List.perm_append_comm]; exact flagVol_cut_ne_zero T u r n m p)
    fun l ↦ (kills_map_twice T r _ l).symm

/-- For every bounded `u`, the cut approximations `cutApprox T u r n m` stabilize. -/
theorem exists_cut_stable (p : Bounded T u) :
    ∃ N, ∀ r n m, N ≤ n → N ≤ m → cutApprox T u r n m = cutApprox T u r N N := by
  obtain ⟨N, hN⟩ := front_stabilizes T u p
  have hfixed (q : Bool) (x y : ℕ) (hx : N ≤ x) :
      cutApprox T u q x y = cutApprox T u q N y := by
    induction x, hx using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      refine Eq.trans ?_ ih
      have he := hN (!q) i y hi
      simp only [front, Bool.not_not, branch, ray, List.map_nil, List.append_nil] at he
      unfold cutApprox
      have hk := flagVol_cut_ne_zero T u q (i + 1) y p
      rw [ray_succ_eq_append] at hk ⊢
      have hz : (ray T u (!q) i ++ [tip T u (!q) i]).Perm
          (tip T u (!q) i :: ray T u (!q) i) := List.perm_append_comm
      rw [relIndex_perm hk hz (List.Perm.refl _)]
      exact relIndex_extend (by rw [← flagVol_perm (hz.append (List.Perm.refl _))]; exact hk) he
  refine ⟨N, fun q x y hx hy ↦ ?_⟩
  rw [hfixed q x y hx, cutApprox_reverse T u q N y p, hfixed q y N hy,
    ← cutApprox_reverse T u q N N p]

/-- Stabilization threshold for the cut approximations of `u`. -/
noncomputable def cutSize : ℕ :=
  letI := Classical.dec (Bounded T u)
  if p : Bounded T u then Classical.choose (exists_cut_stable T u p) else 0

/-- The stabilized cut invariant `cut T u r ∈ Associates R`. -/
noncomputable def cut : Associates R :=
  cutApprox T u r (cutSize T u) (cutSize T u)

/-- Above `cutSize T u`, `cutApprox` equals the stabilized `cut`. -/
theorem cutApprox_eq_cut (p : Bounded T u) (hx : cutSize T u ≤ n) (hy : cutSize T u ≤ m) :
    cutApprox T u r n m = cut T u r := by
  unfold cut cutSize at *
  simp only [dite_eq_left p] at *
  exact Classical.choose_spec (exists_cut_stable T u p) r n m hx hy

/-- Every bounded vector has nonzero cut invariant. -/
theorem cut_ne_zero (p : Bounded T u) : cut T u r ≠ 0 :=
  (relIndex_factors_ne_zero (flagVol_cut_ne_zero T u r _ _ p)).1

/-- The cut invariant `cut T u r` is fixed by the reflection `act (T r).σ`. -/
theorem cut_fixed (p : Bounded T u) : cut T u r = act (T r).σ (cut T u r) :=
  cutApprox_reverse T u r _ _ p

/-- **Uncoupled splitting**: if later columns impose no extra divisibility at the origin `u`,
then `cut T u r = 1`. -/
theorem cut_eq_one_of_uncoupled (p : Bounded T u)
    (hbase : ∀ q i, originGcd T u q i = originGcd T u q 0) : cut T u r = 1 := by
  have hst (q : Bool) (i j a : ℕ) : front T u q i j = front T u q i a := by
    induction i generalizing q j a with
    | zero => exact (hbase (!q) j).trans (hbase (!q) a).symm
    | succ i ih => rw [front_succ, front_succ, ih (!q) _ (a + 1)]
  have he (i j : ℕ) : cutApprox T u r i j = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      have hstep := hst (!r) i j 0
      simp only [front, Bool.not_not, branch, ray, List.map_nil, List.append_nil] at hstep
      unfold cutApprox
      have hk := flagVol_cut_ne_zero T u r (i + 1) j p
      rw [ray_succ_eq_append] at hk ⊢
      have hz : (ray T u (!r) i ++ [tip T u (!r) i]).Perm
          (tip T u (!r) i :: ray T u (!r) i) := List.perm_append_comm
      rw [relIndex_perm hk hz (List.Perm.refl _)]
      exact relIndex_extend
        (by rw [← flagVol_perm (hz.append (List.Perm.refl _))]; exact hk) hstep
  exact he _ _

/-! ### Block change, balance equation, and local margin bounds -/

omit [UniqueFactorizationMonoid R] in
/-- Scaling `u` by a nonzero scalar `c ∈ R` preserves annihilator equivalence of rays. -/
theorem annEquiv_ray_smul (c : R) (hc : c ≠ 0) :
    AnnEquiv R (ray T (c • u) r n) (ray T u r n) := by
  induction n generalizing c r with
  | zero => exact fun _ ↦ Iff.rfl
  | succ n ih =>
    intro l
    simp only [ray, kills_cons, (T r).kills_map_iff, map_smul, smul_eq_mul, mul_eq_zero, hc,
      false_or]
    exact and_congr_right fun _ ↦ ih (!r) c hc _

/-- Two bounded vectors with annihilator-equivalent even-length rays share the same cut. -/
theorem cut_eq_of_annEquiv {z : V} (pu : Bounded T u) (pz : Bounded T z)
    (he : ∀ i, AnnEquiv R (ray T z (!r) (2 * i)) (ray T u (!r) (2 * i))) :
    cut T z r = cut T u r := by
  let i := cutSize T u + cutSize T z
  have ha : cutSize T u ≤ 2 * i := by unfold i; omega
  have hb : cutSize T z ≤ 2 * i := by unfold i; omega
  rw [← cutApprox_eq_cut T z r _ _ pz hb hb, ← cutApprox_eq_cut T u r _ _ pu ha ha]
  apply relIndex_congr (flagVol_cut_ne_zero T z r _ _ pz)
    (flagVol_cut_ne_zero T u r _ _ pu) (he i)
  intro l
  rw [branch, branch, (T r).kills_map_iff, (T r).kills_map_iff]
  exact he i _

/-- Block linear combination `f • u + g • (T r).a u`. -/
def change (f g : R) : V :=
  f • u + g • (T r).a u

/-- Off-diagonal coefficient `y_r * σ_r(g)`. -/
def offCoeff (g : R) : R :=
  (T r).y * (T r).σ g

/-- Abstract block determinant `f * σ_r(f) - y_r * σ_r(g) * g`. -/
def turnDelta (f g : R) : R :=
  f * (T r).σ f - offCoeff T r g * g

omit [UniqueFactorizationMonoid R] [IsDomain R] in
private theorem a_change (f g : R) :
    (T r).a (change T u r f g) = offCoeff T r g • u + (T r).σ f • (T r).a u := by
  rw [change, map_add, (T r).map_smul, (T r).map_smul, (T r).a_sq, smul_smul, offCoeff,
    mul_comm, add_comm]

omit [UniqueFactorizationMonoid R] in
private theorem annEquiv_ray_change (f g : R) (hd : turnDelta T r f g ≠ 0) :
    AnnEquiv R (ray T (change T u r f g) r (2 * n)) (ray T u r (2 * n)) := by
  induction n with
  | zero => exact fun _ ↦ Iff.rfl
  | succ n ih =>
    intro l
    have hinter : ∀ a b : R,
        (f * a + g * b = 0 ∧ offCoeff T r g * a + (T r).σ f * b = 0) ↔ a = 0 ∧ b = 0 := by
      intro a b
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(mul_eq_zero.mp (show turnDelta T r f g * a = 0 by
            unfold turnDelta; linear_combination (T r).σ f * h1 - g * h2)).resolve_left hd,
          (mul_eq_zero.mp (show turnDelta T r f g * b = 0 by
            unfold turnDelta; linear_combination f * h2 - offCoeff T r g * h1)).resolve_left hd⟩
      · rintro ⟨rfl, rfl⟩
        simp
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [ray, List.map_cons, kills_cons, Bool.not_not, a_change, map_add, map_smul,
      smul_eq_mul, ← and_assoc]
    rw [show l (change T u r f g) = f * l u + g * l ((T r).a u) by simp [change], hinter,
      (T r).kills_map_iff, (T (!r)).kills_map_iff, (T r).kills_map_iff, (T (!r)).kills_map_iff, ih]

/-- **Opposite cut invariance**: a nonsingular block change on side `r` leaves the opposite cut
`cut T _ (!r)` unchanged. -/
theorem cut_change_opposite (f g : R) (pu : Bounded T u) (pz : Bounded T (change T u r f g))
    (hd : turnDelta T r f g ≠ 0) :
    cut T (change T u r f g) (!r) = cut T u (!r) := by
  apply cut_eq_of_annEquiv T u (!r) pu pz
  simp only [Bool.not_not]
  exact fun i ↦ annEquiv_ray_change T u r i f g hd

/-- Left constraint list `branch T u (!r) (2 * n)`. -/
def leftBranch : List V :=
  branch T u (!r) (2 * n)

/-- Right-shifted constraint list `(leftBranch T u r n).map (T r).a`. -/
def rightBranch : List V :=
  (leftBranch T u r n).map (T r).a

/-- Column gcd at the middle edge (even side). -/
noncomputable def edgeGcd0 : Associates R :=
  colGcd (R := R) u (leftBranch T u r n)

/-- Column gcd at the middle edge (odd side). -/
noncomputable def edgeGcd1 : Associates R :=
  colGcd (R := R) ((T r).a u) (u :: leftBranch T u r n)

/-- **Balance equation**: above `cutSize T u`, `cut_r * edgeGcd0 = cut_{!r} * σ_r(edgeGcd1)`. -/
theorem balance_eqn (p : Bounded T u) (hlarge : cutSize T u ≤ 2 * n) :
    cut T u r * edgeGcd0 T u r n = cut T u (!r) * act (T r).σ (edgeGcd1 T u r n) := by
  have hbal : cut T u r * colGcd (R := R) u (leftBranch T u r n) =
      cut T u (!r) * colGcd u ((T r).a u :: rightBranch T u r n) := by
    have ha : cutSize T u ≤ 2 * n + 1 := by omega
    have hb : cutSize T u ≤ 2 * n + 2 := by omega
    rw [← cutApprox_eq_cut T u r _ _ p ha ha, ← cutApprox_eq_cut T u (!r) _ _ p hb hlarge]
    unfold cutApprox
    rw [relIndex_symm (flagVol_cut_ne_zero T u (!r) _ _ p)]
    simp only [Bool.not_not, ray, branch, List.map_cons, leftBranch, rightBranch]
    exact relIndex_move (by
      simpa only [branch, ray, Bool.not_not, List.map_cons] using
        flagVol_cut_ne_zero T u r (2 * n + 1) (2 * n + 1) p)
  rw [edgeGcd0, edgeGcd1, hbal, ← (T r).colGcd_map, List.map_cons, (T r).a_sq]
  congr 1
  apply le_antisymm
  · apply le_colGcd_iff.mpr
    intro l hl
    have hq := le_colGcd_iff.mp (le_refl (colGcd (R := R) u ((T r).a u :: rightBranch T u r n)))
      l hl
    simpa [← mk_mul_mk, mk_eq_one.mpr (T r).y_unit] using hq
  · apply le_colGcd_iff.mpr
    intro l hl
    have hq := le_colGcd_iff.mp
      (le_refl (colGcd (R := R) ((T r).y • u) ((T r).a u :: rightBranch T u r n))) l hl
    simpa [rightBranch, ← mk_mul_mk, mk_eq_one.mpr (T r).y_unit] using hq

/-- `edgeGcd0` is nonzero for every bounded `u`. -/
theorem edgeGcd0_ne_zero (p : Bounded T u) : edgeGcd0 T u r n ≠ 0 := by
  obtain ⟨b, hbn, he⟩ := p (!r)
  exact ne_zero_of_dvd_ne_zero hbn (he (2 * n))

/-- `edgeGcd1` is nonzero above `cutSize T u`. -/
theorem edgeGcd1_ne_zero (p : Bounded T u) (hlarge : cutSize T u ≤ 2 * n) :
    edgeGcd1 T u r n ≠ 0 := by
  have hj := mul_ne_zero (cut_ne_zero T u r p) (edgeGcd0_ne_zero T u r n p)
  rw [balance_eqn T u r n p hlarge] at hj
  intro hz
  rw [hz, show (0 : Associates R) = Associates.mk (0 : R) from rfl, act_mk, map_zero, mk_zero,
    mul_zero] at hj
  exact hj rfl

/-- **Local margin divisibilities**: under a nonsingular block change `z = change T u r f g`,
`edgeGcd0(z) ∣ g * edgeGcd1(u)` and `Δ_r(f, g) * edgeGcd0(u) ∣ g * edgeGcd1(z)`. -/
theorem margin_bounds (f g : R) (hd : turnDelta T r f g ≠ 0) :
    edgeGcd0 T (change T u r f g) r n ≤ Associates.mk g * edgeGcd1 T u r n ∧
    Associates.mk (turnDelta T r f g) * edgeGcd0 T u r n ≤
      Associates.mk g * edgeGcd1 T (change T u r f g) r n := by
  have he : AnnEquiv R (leftBranch T (change T u r f g) r n) (leftBranch T u r n) := by
    intro l
    simp only [leftBranch, branch, Bool.not_not, (T (!r)).kills_map_iff,
      annEquiv_ray_change T u r n f g hd _]
  unfold edgeGcd0 edgeGcd1
  constructor
  · rw [colGcd_congr fun l ↦ (he l).symm]
    obtain ⟨q, hq⟩ := mk_surjective (colGcd (R := R) (change T u r f g) (leftBranch T u r n))
    rw [← hq, mk_le_mul_colGcd_iff]
    intro l hl
    obtain ⟨hz, hA⟩ := kills_cons.mp hl
    have hp := le_colGcd_iff.mp hq.le l hA
    simpa [change, hz, mk_le_mk_iff_dvd] using hp
  · rw [← colGcd_congr (A := change T u r f g :: leftBranch T u r n)
      (B := change T u r f g :: leftBranch T (change T u r f g) r n)
      fun l ↦ by simp only [kills_cons, he l]]
    obtain ⟨q, hq⟩ := mk_surjective
      (Associates.mk (turnDelta T r f g) * colGcd (R := R) u (leftBranch T u r n))
    rw [← hq, mk_le_mul_colGcd_iff]
    intro l hl
    obtain ⟨hz, hA⟩ := kills_cons.mp hl
    simp only [change, map_add, map_smul, smul_eq_mul] at hz
    have hdet : g * l ((T r).a (change T u r f g)) = -(turnDelta T r f g * l u) := by
      rw [a_change, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, turnDelta]
      linear_combination (T r).σ f * hz
    rw [hdet, dvd_neg, ← mk_le_mk_iff_dvd, hq, ← mk_mul_mk]
    exact mul_dvd_mul (dvd_refl _) (le_colGcd_iff.mp le_rfl l hA)

end Cuts

end Flagship2.CutInvariant
