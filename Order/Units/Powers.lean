module

public import Order.Units.Roots
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace Inversion
open MonoidAlgebra
variable {G : Type*} [Group G] {g : G}

theorem InfinitePowers.pow (hg : InfinitePowers g) {k : ℕ} (hk : 0 < k) :
    InfinitePowers (g ^ k) := by
  intro i j h
  change (g ^ k) ^ i = (g ^ k) ^ j at h
  rw [← pow_mul, ← pow_mul] at h
  exact Nat.eq_of_mul_eq_mul_left hk (hg h)

theorem InfinitePowers.ne_inv (hg : InfinitePowers g) : g ≠ g⁻¹ := by
  intro h
  have q : g ^ 2 = g ^ 0 := by
    rw [pow_two, pow_zero]
    calc g * g = g * g⁻¹ := congrArg (g * ·) h
         _ = 1 := mul_inv_cancel g
  exact (by decide : (2 : ℕ) ≠ 0) (hg q)

variable (R : Type*) [Ring R]

theorem monoReg (a : G) : IsRegular (of R G a) :=
  ((Group.isUnit a).map (of R G)).isRegular

theorem cancel_shift {x : MonoidAlgebra R G} (f : G → ℕ → G)
    (inj : ∀ a, Function.Injective (f a))
    (hc : ∀ a n, x.coeff (f a n) = x.coeff a) : x = 0 := by
  ext a
  change x.coeff a = 0
  by_contra h
  apply Set.infinite_range_of_injective (inj a)
  apply x.coeff.support.finite_toSet.subset
  rintro _ ⟨n, rfl⟩
  exact Finsupp.mem_support_iff.mpr (by rwa [hc])

/-- Finite support makes the difference operator regular in *any* group.
This uses no hypothesis on the other group elements or on zero divisors. -/
theorem diffReg (hg : InfinitePowers g) : IsRegular (1 - of R G g) := by
  constructor
  · intro x y h
    have e : of R G g * (x - y) = x - y := by
      change (1 - of R G g) * x = (1 - of R G g) * y at h
      rw [← sub_eq_zero, ← mul_sub, sub_mul, one_mul, sub_eq_zero] at h
      exact h.symm
    apply sub_eq_zero.mp
    apply cancel_shift R (fun a n => g ^ n * a) (fun a i j q => hg (mul_right_cancel q))
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      have q := congrArg (fun p : MonoidAlgebra R G => p.coeff (g * (g ^ n * a))) e
      rw [pow_succ', mul_assoc]
      simpa only [of_apply, coeff_single_mul_mul, one_mul, ih] using q.symm
  · intro x y h
    have e : (x - y) * of R G g = x - y := by
      change x * (1 - of R G g) = y * (1 - of R G g) at h
      rw [← sub_eq_zero, ← sub_mul, mul_sub, mul_one, sub_eq_zero] at h
      exact h.symm
    apply sub_eq_zero.mp
    apply cancel_shift R (fun a n => a * g ^ n) (fun a i j q => hg (mul_left_cancel q))
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      have q := congrArg (fun p : MonoidAlgebra R G => p.coeff (a * g ^ n * g)) e
      rw [pow_succ, ← mul_assoc]
      simpa only [of_apply, coeff_mul_single_mul, mul_one, ih] using q.symm

theorem gapReg (hg : InfinitePowers g) : IsRegular (of R G g - of R G g⁻¹) := by
  have h := (diffReg R (hg.pow (show 0 < 2 by decide))).mul (monoReg R g⁻¹)
  rw [sub_mul, one_mul, ← map_mul, pow_two, mul_inv_cancel_right] at h
  rw [← neg_sub]
  constructor
  · intro p q he
    apply h.left
    simpa only [neg_mul, neg_inj] using he
  · intro p q he
    apply h.right
    simpa only [mul_neg, neg_inj] using he

section
variable {A : Type*} [Ring A] {a b c x y : A}

theorem commute_cancel (ha : IsRightRegular a) (h : Commute a c)
    (h' : Commute (b * a) c) : Commute b c := by
  apply ha
  dsimp only
  rw [mul_assoc, ← h.eq, ← mul_assoc, h'.eq, mul_assoc]

theorem commute_cancel_left (ha : IsLeftRegular a) (h : Commute a c)
    (h' : Commute (a * b) c) : Commute b c := by
  apply ha
  dsimp only
  rw [← mul_assoc, h'.eq, ← mul_assoc, ← h.eq, mul_assoc]

theorem split_unique (hr : IsRegular (x - y)) (he : Commute a x)
    (ho : SemiconjBy b x y) (hab : a = b) : a = 0 := by
  subst b
  apply hr.left.mul_left_eq_zero_iff.mp
  rw [sub_mul, ← he.eq, ho.eq, sub_self]

/-- Splitting inside a ring suffices. A grading of the ambient group is unnecessary. -/
def Split (x y a : A) : Prop :=
  ∃ e o, a = e + o ∧ Commute e x ∧ Commute e y ∧
    SemiconjBy o x y ∧ SemiconjBy o y x

theorem even (hx : Commute a x) (hy : Commute a y) : Split x y a :=
  ⟨a, 0, (add_zero _).symm, hx, hy, by simp [SemiconjBy], by simp [SemiconjBy]⟩

theorem odd (hx : SemiconjBy a x y) (hy : SemiconjBy a y x) : Split x y a :=
  ⟨0, a, (zero_add _).symm, by simp, by simp, hx, hy⟩

theorem Split.one (x y : A) : Split x y 1 := even (Commute.one_left _) (Commute.one_left _)

theorem Split.add (ha : Split x y a) (hb : Split x y b) : Split x y (a + b) := by
  obtain ⟨e, o, rfl, h1, h2, h3, h4⟩ := ha
  obtain ⟨f, p, rfl, i1, i2, i3, i4⟩ := hb
  exact ⟨e + f, o + p, by abel, h1.add_left i1, h2.add_left i2, h3.add_left i3, h4.add_left i4⟩

theorem Split.neg (ha : Split x y a) : Split x y (-a) := by
  obtain ⟨e, o, rfl, h1, h2, h3, h4⟩ := ha
  exact ⟨-e, -o, by abel, h1.neg_left, h2.neg_left, h3.neg_left, h4.neg_left⟩

theorem Split.sub (ha : Split x y a) (hb : Split x y b) : Split x y (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Split.mul (ha : Split x y a) (hb : Split x y b) : Split x y (a * b) := by
  obtain ⟨e, o, rfl, h1, h2, h3, h4⟩ := ha
  obtain ⟨f, p, rfl, i1, i2, i3, i4⟩ := hb
  refine ⟨e * f + o * p, e * p + o * f, by noncomm_ring, ?_, ?_, ?_, ?_⟩
  · exact (h1.mul_left i1).add_left (h4.mul_left i3)
  · exact (h2.mul_left i2).add_left (h3.mul_left i4)
  · exact ((show SemiconjBy e y y from h2).mul_left i3).add_left (h3.mul_left i1)
  · exact ((show SemiconjBy e x x from h1).mul_left i4).add_left (h4.mul_left i2)

theorem Split.pow (ha : Split x y a) (n : ℕ) : Split x y (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _ _
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Split.geom (ha : Split x y a) (n : ℕ) : Split x y (∑ i ∈ Finset.range n, a ^ i) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact even (by simp) (by simp)
  | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (ha.pow n)

theorem Split.scale (ha : Split x y a) (n : ℕ) : Split (x ^ n) (y ^ n) a := by
  obtain ⟨e, o, rfl, h1, h2, h3, h4⟩ := ha
  exact ⟨e, o, rfl, h1.pow_right n, h2.pow_right n, h3.pow_right n, h4.pow_right n⟩

theorem Split.symmPoly (ha : Split x y a) : Commute a (x + y) := by
  obtain ⟨e, o, rfl, h1, h2, h3, h4⟩ := ha
  refine (h1.add_right h2).add_left ?_
  unfold Commute
  simpa only [add_comm y x] using (h3.add_right h4)

end
end Inversion
