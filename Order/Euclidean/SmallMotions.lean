module

public import Order.Euclidean.Crystallographic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.NormNum

/-! A quantitative Frobenius–Zassenhaus argument. -/

@[expose] public section
noncomputable section
open Set
namespace Bieberbach
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (x y z : V ≃ᵢ V)

def bracket (x y : V ≃ᵢ V) := x * y * (y * x)⁻¹

omit [InnerProductSpace ℝ V] in
lemma bracket_mul : bracket x y * (y * x) = x * y := mul_inv_cancel_right _ _

omit [InnerProductSpace ℝ V] in
lemma bracket_mem {G : Subgroup (V ≃ᵢ V)} (hx : x ∈ G) (hy : y ∈ G) : bracket x y ∈ G :=
  G.mul_mem (G.mul_mem hx hy) (G.inv_mem (G.mul_mem hy hx))

lemma turn_bracket : turn (bracket x y) ≤ 2 * turn x * turn y := by
  rw [bracket, turn_mul_inv, map_mul, map_mul]
  have h : op x * op y - op y * op x =
      (op x - 1) * (op y - 1) - (op y - 1) * (op x - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  unfold turn
  linarith

lemma turn_bracket_left : turn (bracket x y) ≤ 2 * turn y := by
  rw [bracket, turn_mul_inv, map_mul, map_mul]
  have h : op x * op y - op y * op x =
      op x * (op y - 1) - (op y - 1) * op x := by
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_sub_sub_cancel_right]
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [op_left, op_right, turn, two_mul]

/-- The translation coordinate of the commutator. The last term arises from changing
the base point from yx(0) back to 0. -/
lemma shift_bracket :
    bracket x y 0 = (op x (y 0) - y 0) - (op y (x 0) - x 0) -
      (op (bracket x y) ((y * x) 0) - (y * x) 0) := by
  have e := congrArg (fun g : V ≃ᵢ V => g 0) (bracket_mul x y)
  change (bracket x y * (y * x)) 0 = (x * y) 0 at e
  rw [shift_mul, shift_mul x y] at e
  rw [eq_sub_of_add_eq' e, shift_mul y x]
  abel

/-- Rescaling the displacement coordinate lets us handle arbitrary translations. -/
def size (R : ℝ) (g : V ≃ᵢ V) := R * turn g + ‖g 0‖

variable {R : ℝ}
lemma shift_le_size (hR : 0 ≤ R) : ‖x 0‖ ≤ size R x :=
  le_add_of_nonneg_left (mul_nonneg hR (turn_nonneg x))

lemma turn_le_of_size (hR : 0 < R) (hx : size R x ≤ R / 8) : turn x ≤ 1 / 8 := by
  apply le_of_mul_le_mul_left _ hR
  unfold size at hx
  linarith [norm_nonneg (x 0)]

/-- Contraction in the second argument, uniform in the first on the small ball. -/
lemma size_bracket (hR : 0 < R) (hx : size R x ≤ R / 8) (hy : size R y ≤ R / 8) :
    size R (bracket x y) ≤ size R y / 2 := by
  have ax := turn_le_of_size x hR hx
  have bx := (shift_le_size x hR.le).trans hx
  have by' := (shift_le_size y hR.le).trans hy
  have bc : ‖(y * x) 0‖ ≤ R / 4 := by
    rw [shift_mul]
    have e := norm_add_le (op y (x 0)) (y 0)
    rw [op_norm] at e
    linarith
  have ac : turn (bracket x y) ≤ turn y / 4 := by
    linarith [turn_bracket x y, mul_le_mul_of_nonneg_right ax (turn_nonneg y)]
  have bd : ‖bracket x y 0‖ ≤ (1 / 8) * ‖y 0‖ + turn y * (R / 8) + (turn y / 4) * (R / 4) := by
    rw [shift_bracket]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (turn_le x _).trans (mul_le_mul_of_nonneg_right ax (norm_nonneg _))
    · exact (turn_le y _).trans (mul_le_mul_of_nonneg_left bx (turn_nonneg _))
    · exact (turn_le _ _).trans (mul_le_mul ac bc (norm_nonneg _) (by linarith [turn_nonneg y]))
  unfold size
  linarith [mul_le_mul_of_nonneg_left ac hR.le, mul_nonneg hR.le (turn_nonneg y),
    norm_nonneg (y 0)]

/-- A cyclic group of orthogonal maps contained in the half-unit ball is trivial.
Squaring expands distance from the identity by a factor of at least 3 / 2 there. -/
lemma no_small_powers (h : ∀ n : ℕ, turn (z ^ n) ≤ 1 / 2) : turn z = 0 := by
  let f (n : ℕ) := turn (z ^ n)
  let C := ⨆ n, f n
  have hb : BddAbove (range f) := ⟨1 / 2, forall_mem_range.mpr h⟩
  have step (n : ℕ) : 3 * f n ≤ 2 * C := by
    let a := op (z ^ n) - 1
    have ha : ‖a‖ ≤ 1 / 2 := h n
    have iden : a + a = (op (z ^ (n + n)) - 1) - a * a := by
      unfold a
      rw [pow_add, map_mul]
      simp only [mul_sub, sub_mul, one_mul, mul_one]
      abel
    have he : ‖a + a‖ = 2 * ‖a‖ := by
      rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [iden] at he
    have hc : ‖op (z ^ (n + n)) - 1‖ ≤ C := le_ciSup hb (n + n)
    change 3 * ‖a‖ ≤ _
    linarith [norm_sub_le (op (z ^ (n + n)) - 1) (a * a), norm_mul_le a a,
      mul_le_mul_of_nonneg_right ha (norm_nonneg a)]
  have small : C ≤ 2 * C / 3 := ciSup_le fun n => by linarith [step n]
  have h1 : turn z ≤ C := by simpa [f] using (le_ciSup hb 1 : f 1 ≤ C)
  linarith [turn_nonneg z]

open scoped commutatorElement

omit [InnerProductSpace ℝ V] in
lemma bracket_eq : bracket x y = ⁅x, y⁆ := by
  simp only [bracket, commutatorElement_def, mul_inv_rev, mul_assoc]

lemma central_turn (hc : Commute x (bracket x y)) (hy : turn y ≤ 1 / 8) :
    turn (bracket x y) = 0 := by
  apply no_small_powers
  intro n
  rw [bracket_eq] at hc
  rw [bracket_eq, hc.commutatorElement_pow_left, ← bracket_eq]
  linarith [turn_bracket_left (x ^ n) y]

lemma fixed_of_commute (hc : Commute x z) (hz : op z = 1) : op x (z 0) = z 0 := by
  have e : (x * z) 0 = (z * x) 0 := congrArg (fun a : V ≃ᵢ V => a 0) hc.eq
  rw [shift_mul, shift_mul, hz, one_apply_eq_self, add_comm (x 0)] at e
  exact add_right_cancel e

lemma inner_fixed (v w : V) (hv : op x v = v) : inner ℝ (op x w - w) v = 0 := by
  rw [inner_sub_left]
  have e : inner ℝ (op x w) (op x v) = inner ℝ w v := (linear x).inner_map_map w v
  rw [hv] at e
  exact sub_eq_zero.mpr e

/-- A central commutator is a translation. It is fixed by both linear parts, but
its displacement is perpendicular to every common fixed vector. -/
lemma central_commute (hx : Commute x (bracket x y)) (hy : Commute y (bracket x y))
    (ht : turn y ≤ 1 / 8) : Commute x y := by
  have hc : op (bracket x y) = 1 := sub_eq_zero.mp (norm_eq_zero.mp (central_turn x y hx ht))
  have hz : bracket x y 0 = 0 := by
    have h := shift_bracket x y
    rw [hc, one_apply_eq_self, sub_self, sub_zero] at h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    conv_lhs => lhs; rw [h]
    rw [inner_sub_left, inner_fixed x _ _ (fixed_of_commute x _ hx hc),
      inner_fixed y _ _ (fixed_of_commute y _ hy hc), sub_zero]
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← bracket_eq]
  ext v
  rw [affine (bracket x y), hc, hz, add_zero]
  rfl

variable [FiniteDimensional ℝ V] (G : Subgroup (V ≃ᵢ V)) [DiscreteTopology G]

/-- A noncentral motion of least size would have a smaller, hence central,
commutator with every other motion in the ball. -/
lemma commute_ball (hR : 0 < R) (hx : x ∈ G) (hy : y ∈ G)
    (sx : size R x ≤ R / 8) (sy : size R y ≤ R / 8) : Commute x y := by
  let S := {a : V ≃ᵢ V | a ∈ G ∧ size R a ≤ R / 8}
  let T := {a | a ∈ S ∧ ∃ b ∈ S, ¬ Commute b a}
  have hfin : T.Finite := (finite_shifts G (R / 8)).subset fun a ha =>
    ⟨ha.1.1, (shift_le_size a hR.le).trans ha.1.2⟩
  by_contra h
  obtain ⟨a, ⟨ha, b, hb, hba⟩, hmin⟩ := Set.exists_min_image T (size R) hfin
    ⟨y, ⟨hy, sy⟩, x, ⟨hx, sx⟩, h⟩
  have apos : 0 < size R a := by
    have ha0 := shift_le_size a hR.le
    by_contra! hle
    have hz := norm_le_zero_iff.mp (ha0.trans hle)
    have ht : turn a = 0 := by
      unfold size at hle
      rw [hz, norm_zero, add_zero] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hR) (turn_nonneg a)
    have ea : a = 1 := by
      ext v
      rw [affine a, sub_eq_zero.mp (norm_eq_zero.mp ht : op a - 1 = 0), hz, add_zero]
      rfl
    exact hba (ea.symm ▸ Commute.one_right b)
  have smaller : size R (bracket b a) < size R a :=
    (size_bracket b a hR hb.2 ha.2).trans_lt (half_lt_self apos)
  have hc : bracket b a ∈ S := ⟨bracket_mem b a hb.1 ha.1, smaller.le.trans ha.2⟩
  have central (d) (hd : d ∈ S) : Commute d (bracket b a) := by
    by_contra nd
    exact smaller.not_ge (hmin _ ⟨hc, d, hd, nd⟩)
  exact hba (central_commute b a (central b hb) (central a ha) (turn_le_of_size a hR ha.2))

/-- By increasing the scale we remove the bound on displacement altogether. -/
theorem small_commute (hx : x ∈ G) (hy : y ∈ G)
    (tx : turn x ≤ 1 / 16) (ty : turn y ≤ 1 / 16) : Commute x y := by
  let R : ℝ := 16 * (‖x 0‖ + ‖y 0‖ + 1)
  have hR : 0 < R := by unfold R; linarith [norm_nonneg (x 0), norm_nonneg (y 0)]
  apply commute_ball x y G hR hx hy
  · unfold size
    have bx : ‖x 0‖ ≤ R / 16 := by unfold R; linarith [norm_nonneg (y 0)]
    linarith [mul_le_mul_of_nonneg_left tx hR.le]
  · unfold size
    have by' : ‖y 0‖ ≤ R / 16 := by unfold R; linarith [norm_nonneg (x 0)]
    linarith [mul_le_mul_of_nonneg_left ty hR.le]

end Bieberbach
