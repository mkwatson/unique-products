module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace Seifert

/-- Reducedness is unnecessary in the search. Reducing j/m can only relax c*m < r. -/
def Realizes (p q r a e c : ℕ) : Prop :=
  ∃ j m : ℕ, 0 < j ∧ j < m ∧ e * m < j * q ∧ j * p < (p - a) * m ∧ c * m < r

/-- The fractions a/p, e/q, c/r are in decreasing order. -/
structure Sorted (p q r a e c : ℕ) : Prop where
  ppos : 0 < p
  qpos : 0 < q
  rpos : 0 < r
  cpos : 0 < c
  aok : a < p
  ab : e * p ≤ a * q
  bc : c * q ≤ e * r

structure Bracket (p q r a e c u b v f : ℕ) : Prop where
  bf : 1 < b
  ff : 1 < f
  det : v * b = u * f + 1
  low : u * q ≤ e * b
  high : (p - a) * f ≤ v * p
  endpt : r ≤ c * (b + f)

variable {p q r a e c u b v f : ℕ}

theorem Bracket.coprime (T : Bracket p q r a e c u b v f)
    (i j : ℕ) (hi : i < b) (_hj : j < f) (eq : i * f = j * b) : i = 0 ∧ j = 0 := by
  have key : i * v * b = j * u * b + i := by
    calc
      i * v * b = i * (v * b) := Nat.mul_assoc ..
      _ = i * (u * f + 1) := by rw [T.det]
      _ = (i * f) * u + i := by rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
      _ = j * u * b + i := by rw [eq]; congr 1; ac_rfl
  have zi : i = 0 := by
    by_cases le : i * v ≤ j * u
    · have := Nat.mul_le_mul_right b le
      omega
    have l := Nat.mul_le_mul_right b (show j * u + 1 ≤ i * v by omega)
    rw [Nat.add_mul, Nat.one_mul] at l
    omega
  have bp := T.bf
  rw [zi, Nat.zero_mul] at eq
  exact ⟨zi, (Nat.mul_eq_zero.mp eq.symm).resolve_right (by omega)⟩

private lemma half {x y v w : ℕ} (h : x * w ≤ y * v) (vp : 0 < v)
    (low : y * 2 < w) : x * 2 < v := by
  have a := Nat.mul_le_mul_right 2 h
  have l := Nat.mul_lt_mul_of_pos_right low vp
  apply Nat.lt_of_mul_lt_mul_right (a := w)
  rw [show x * 2 * w = x * w * 2 by ac_rfl, show v * w = w * v by ac_rfl]
  rw [show y * v * 2 = y * 2 * v by ac_rfl] at a
  exact lt_of_le_of_lt a l

private theorem descend (S : Sorted p q r a e c) (nr : ¬ Realizes p q r a e c)
    (u b v f : ℕ) (ub : u < b) (vp : 0 < v) (vf : v < f)
    (det : v * b = u * f + 1) (lo : u * q ≤ e * b) (hi : (p - a) * f ≤ v * p) :
    ∃ u b v f, Bracket p q r a e c u b v f := by
  have d1 : v * (b + f) = (u + v) * f + 1 := by rw [Nat.mul_add, Nat.add_mul, det]; omega
  have d2 : (u + v) * b = u * (b + f) + 1 := by rw [Nat.add_mul, Nat.mul_add, det]; omega
  have cp := S.cpos
  by_cases stop : r ≤ c * (b + f)
  · by_cases l : 1 < b
    · exact ⟨_, _, _, _, l, by omega, det, lo, hi, stop⟩
    -- At 0 / 1 the upper numerator is 1. C ≤ B allows one last lower update.
    have uz : u = 0 := by omega
    have bo : b = 1 := by omega
    have vo : v = 1 := by simpa [uz, bo] using det
    have low : (u + v) * q ≤ e * (b + f) := by
      rw [uz, Nat.zero_add, vo, Nat.one_mul]
      apply Nat.le_of_mul_le_mul_right _ S.rpos
      calc
        q * r ≤ q * (c * (b + f)) := Nat.mul_le_mul_left _ stop
        _ = c * q * (b + f) := by ac_rfl
        _ ≤ e * r * (b + f) := Nat.mul_le_mul_right _ S.bc
        _ = e * (b + f) * r := by ac_rfl
    exact ⟨u + v, b + f, v, f, by omega, by omega, d1, low, hi,
      le_trans stop (Nat.mul_le_mul_left _ (by omega))⟩
  by_cases left : (u + v) * q ≤ e * (b + f)
  · exact descend S nr (u + v) (b + f) v f (by omega) vp vf d1 left hi
  have right : (p - a) * (b + f) ≤ (u + v) * p := by
    by_contra he
    exact nr ⟨u + v, b + f, by omega, by omega, by omega, by omega, by omega⟩
  exact descend S nr u b (u + v) (b + f) ub (by omega) (by omega) d2 lo right
termination_by r - c * (b + f)
decreasing_by
  all_goals
    apply Nat.sub_lt_sub_left (by omega)
    exact Nat.mul_lt_mul_of_pos_left (by omega) cp

theorem bracket (S : Sorted p q r a e c) (nr : ¬ Realizes p q r a e c) :
    ∃ u b v f, Bracket p q r a e c u b v f := by
  have hi : (p - a) * 2 ≤ p := by
    by_contra hx
    have e2 := half S.ab S.qpos (by omega)
    have c2 := half S.bc S.rpos e2
    exact nr ⟨1, 2, by decide, by decide, by simpa using e2,
      by simpa using (show p < (p - a) * 2 by omega), c2⟩
  exact descend S nr 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
    (by simp) (by simpa using hi)

end Seifert
