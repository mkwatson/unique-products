module

public import Order.Matching

@[expose] public section

namespace Odd
noncomputable section
open Finset

/-- A crystallographic extension in right coordinates. -/
structure Frame (H V C : Type) [AddCommGroup H] [AddCommGroup V] [AddCommGroup C] where
  /-- Action of the quotient on vectors. -/
  R : H → V →+ V
  rot : ∀ h k v, R (h + k) v = R h (R k v)
  id : ∀ v, R 0 v = v
  /-- Additive grading of the vector group. -/
  grade : V →+ C
  /-- Grade prescribed by a quotient element. -/
  mark : H → C
  advance : ∀ {a : H} {v : V}, grade v = mark a →
    ∀ s, grade (R s v) = mark (a + s) - mark s
  /-- Chosen lift of a quotient element to a vector of the prescribed grade. -/
  rep : H → V
  lift : ∀ h, grade (rep h) = mark h

variable {H V C : Type} [AddCommGroup H] [AddCommGroup V] [AddCommGroup C]
namespace Frame
variable (F : Frame H V C)

@[simp] theorem origin : F.mark 0 = 0 := by
  have h := F.advance (F.lift 0) 0
  rw [F.id, F.lift, zero_add, sub_self] at h
  exact h

theorem rotate_zero {v : V} (hv : F.grade v = 0) (s : H) : F.grade (F.R s v) = 0 := by
  simpa using F.advance (hv.trans F.origin.symm) s

theorem advance_neg {a : H} {v : V} (hv : F.grade v = -F.mark a) (s : H) :
    F.grade (F.R s v) = -(F.mark (a + s) - F.mark s) := by
  have h : F.grade (-v) = F.mark a := by rw [map_neg, hv, neg_neg]
  have e := F.advance h s
  rw [map_neg, map_neg] at e
  rw [← e, neg_neg]

/-- Build a frame when the action preserves the grading. -/
def invariant (R : H → V →+ V) (rot : ∀ h k v, R (h + k) v = R h (R k v))
    (id : ∀ v, R 0 v = v) (grade : V →+ C) (mark : H →+ C)
    (iso : ∀ h v, grade (R h v) = grade v) (rep : H → V)
    (lift : ∀ h, grade (rep h) = mark h) : Frame H V C :=
  ⟨R, rot, id, grade, mark, fun h s => by rw [iso, h, map_add, add_sub_cancel_right], rep, lift⟩

/-- A vector in the grade prescribed by its quotient coordinate. -/
structure Point (F : Frame H V C) where
  /-- Quotient coordinate. -/
  h : H
  /-- Vector coordinate. -/
  z : V
  ok : F.grade z = F.mark h

@[ext] theorem Point.ext {F : Frame H V C} {a b : F.Point}
    (e : a.h = b.h) (f : a.z = b.z) : a = b := by
  cases a; cases b; congr

instance : Group F.Point where
  one := ⟨0, 0, by simp⟩
  mul a b := ⟨a.h + b.h, F.R b.h a.z + b.z, by rw [map_add, F.advance a.ok, b.ok, sub_add_cancel]⟩
  inv a := ⟨-a.h, -F.R (-a.h) a.z, by rw [map_neg, F.advance a.ok, add_neg_cancel, F.origin,
      zero_sub, neg_neg]⟩
  mul_assoc a b c := by
    apply Point.ext (add_assoc ..)
    change F.R c.h (F.R b.h a.z + b.z) + c.z = F.R (b.h + c.h) a.z + (F.R c.h b.z + c.z)
    rw [map_add, ← F.rot, add_comm c.h, add_assoc]
  one_mul a := by
    apply Point.ext (zero_add _)
    change F.R a.h 0 + a.z = a.z
    simp
  mul_one a := by
    apply Point.ext (add_zero _)
    change F.R 0 a.z + 0 = a.z
    rw [F.id, add_zero]
  inv_mul_cancel a := by
    apply Point.ext (neg_add_cancel _)
    change F.R a.h (-F.R (-a.h) a.z) + a.z = 0
    rw [map_neg, ← F.rot, add_neg_cancel, F.id, neg_add_cancel]

@[simp] theorem mul_h (a b : F.Point) : (a * b).h = a.h + b.h := rfl
@[simp] theorem mul_z (a b : F.Point) : (a * b).z = F.R b.h a.z + b.z := rfl
@[simp] theorem one_h : (1 : F.Point).h = 0 := rfl
@[simp] theorem one_z : (1 : F.Point).z = 0 := rfl

end Frame

set_option genSizeOf false in
set_option genInjectivity false in
/-- A cycle of m+1 steps, with a translation attached to the start.
The change between successive starting translations is a positive
multiple of the vector x, rotated to the position of the step. -/
structure Rotor (F : Frame H V C) (m : ℕ) where
  /-- Step in the quotient. -/
  d : H
  ne : d ≠ 0
  period : (m + 1) • d = 0
  /-- Direction measured by the change in the base vector. -/
  x : V
  /-- Increment used in the partial sums. -/
  v : V
  /-- Vector whose displacement gives a positive multiple of the direction. -/
  base : V
  zero : F.grade x = 0
  base_zero : F.grade base = 0
  /-- One less than the displacement multiplier. -/
  scale : ℕ
  delta : base = F.R d base + (scale + 1) • x

/-- An index in one period of a rotor. -/
abbrev Slot (m : ℕ) := Fin (m + 1)

namespace Rotor
variable {F : Frame H V C} {m : ℕ} (D : Rotor F m)

/-- Quotient coordinate after stepping backwards `i` times. -/
def start (k : H) (i : Slot m) := k - i.val • D.d

/-- Sum of the rotated increments up to slot `i`. -/
def walk (k : H) (i : Slot m) : V :=
  ∑ j ∈ range i.val, F.R (k - (j + 1) • D.d) D.v

/-- The base vector rotated to the starting position of the slot. -/
def chip (k : H) (i : Slot m) : V := F.R (D.start k i) D.base

theorem start_add (k s : H) (i : Slot m) :
    D.start (k + s) i = D.start k i + s := by unfold start; abel

theorem walk_add (k s : H) (i : Slot m) :
    D.walk (k + s) i = F.R s (D.walk k i) := by
  rw [walk, walk, map_sum]
  apply sum_congr rfl
  intro j _
  rw [← F.rot, show k + s - (j + 1) • D.d = s + (k - (j + 1) • D.d) by abel]

theorem chip_add (k s : H) (i : Slot m) :
    D.chip (k + s) i = F.R s (D.chip k i) := by
  rw [chip, chip, D.start_add, ← F.rot, add_comm]

theorem chip_grade (k : H) (i : Slot m) : F.grade (D.chip k i) = 0 :=
  F.rotate_zero D.base_zero _

theorem walk_grade (k : H) (i : Slot m) (f : C →+ C)
    (step : ∀ s, F.grade (F.R s D.v) = f (F.mark (D.d + s) - F.mark s)) :
    F.grade (D.walk k i) = f (F.mark k - F.mark (D.start k i)) := by
  have aux (n : ℕ) : F.grade (∑ j ∈ range n, F.R (k - (j + 1) • D.d) D.v) =
      f (F.mark k - F.mark (k - n • D.d)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, map_add, ih, step, ← map_add,
        show D.d + (k - (n + 1) • D.d) = k - n • D.d by rw [succ_nsmul]; abel, sub_add_sub_cancel]
  exact aux i.val

theorem step (k : H) (i : Slot m) (lo : i.val < m) :
    ∃ j : Slot m, D.start (k + D.d) j = D.start k i ∧
      D.walk (k + D.d) j = D.walk k i + F.R k D.v ∧
      D.chip (k + D.d) j = D.chip k i := by
  let j : Slot m := ⟨i.val + 1, Nat.succ_lt_succ lo⟩
  have a : D.start (k + D.d) j = D.start k i := by
    simp only [start, j, succ_nsmul]; abel
  refine ⟨j, a, ?_, by rw [chip, a, chip]⟩
  simp only [walk, j, sum_range_succ', zero_add, one_smul, add_sub_cancel_right]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [succ_nsmul D.d (t + 1)]
  abel_nf

theorem back (k : H) (i : Slot m) (hi : i.val ≠ 0) :
    ∃ j : Slot m, D.start (k + D.d) i = D.start k j ∧
      D.walk (k + D.d) i = D.walk k j + F.R k D.v ∧
      D.chip (k + D.d) i = D.chip k j := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have lt : n < m := Nat.lt_of_succ_lt_succ (e ▸ i.isLt)
  let j : Slot m := ⟨n, Nat.lt_succ_of_lt lt⟩
  have a : D.start (k + D.d) i = D.start k j := by
    simp only [start, j, e, succ_nsmul]; abel
  refine ⟨j, a, ?_, by rw [chip, a, chip]⟩
  simp only [walk, e, j, sum_range_succ', zero_add, one_smul, add_sub_cancel_right]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [succ_nsmul D.d (t + 1)]
  abel_nf

theorem gap (k : H) : F.R k D.base = F.R (k + D.d) D.base + (D.scale + 1) • F.R k D.x := by
  simpa only [map_add, map_nsmul, F.rot] using congrArg (F.R k) D.delta

theorem end_step (k : H) (i : Slot m) (hi : ¬ i.val < m) :
    ∃ j : Slot m, D.chip k j = D.chip k i + (D.scale + 1) • F.R k D.x := by
  have a : i.val = m := (Nat.lt_succ_iff.mp i.isLt).antisymm (le_of_not_gt hi)
  have b : D.start k i = k + D.d := by
    rw [start, a, sub_eq_iff_eq_add, add_assoc, ← succ_nsmul', D.period, add_zero]
  exact ⟨0, by rw [chip, chip, b]; simpa [start] using D.gap k⟩

theorem end_back (k : H) (i : Slot m) (hi : ¬ i.val ≠ 0) :
    ∃ j : Slot m, D.chip (k + D.d) j = D.chip (k + D.d) i + (D.scale + 1) • F.R k D.x := by
  have pos : 0 < m := by
    by_contra! h
    exact D.ne (by simpa [Nat.eq_zero_of_le_zero h] using D.period)
  exact ⟨⟨1, Nat.succ_lt_succ pos⟩, by simpa [chip, start, not_not.mp hi] using D.gap k⟩

theorem amplify {L : V →+ ℤ} {k : H} {b : ℤ} (hb : 0 < b) (h : b ≤ 2 * L (F.R k D.x)) :
    b ≤ 2 * L ((D.scale + 1) • F.R k D.x) := by
  rw [map_nsmul, nsmul_eq_mul]
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by omega) (by simp)) (by decide))

end Rotor
end

end Odd
