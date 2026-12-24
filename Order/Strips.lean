module

public import Order.Rotation

@[expose] public section

namespace Odd
noncomputable section

variable {rlen : ℕ} {H V C : Type} [AddCommGroup H] [AddCommGroup V] [AddCommGroup C]
  {F : Frame H V C}

/-- A choice of one slot from each rotor. -/
abbrev CardIndex (m : ℕ) := Slot m × Slot m

/-- The part of a strip entry independent of the dilation. -/
def core (D E : Rotor F rlen) (k s : H) (a : CardIndex rlen) : V :=
  F.R (E.start s a.2) (F.rep (D.start k a.1 - E.start s a.2)) +
  D.walk k a.1 + E.walk s a.2

/-- Strip entry after adding the two rotated base vectors at scale `N`. -/
def W (D E : Rotor F rlen) (N : ℕ) (k s : H) (a : CardIndex rlen) : V :=
  core D E k s a + N • (D.chip k a.1 + E.chip s a.2)

theorem W_add (D E : Rotor F rlen) (N : ℕ) (k s h : H) (a : CardIndex rlen) :
    W D E N (k + h) (s + h) a = F.R h (W D E N k s a) := by
  simp only [W, core, Rotor.start_add, add_sub_add_right_eq_sub, Rotor.walk_add,
    Rotor.chip_add, map_add, map_nsmul, ← F.rot]
  rw [add_comm (E.start s a.2) h]

theorem W_grade (D E : Rotor F rlen) (hd : F.grade D.v = F.mark D.d)
    (he : F.grade E.v = -F.mark E.d) (N : ℕ) (k s : H) (a : CardIndex rlen) :
    F.grade (W D E N k s a) = F.mark k - F.mark s := by
  have d := D.walk_grade k a.1 (AddMonoidHom.id C) (F.advance hd)
  have e := E.walk_grade s a.2 (-(AddMonoidHom.id C)) (F.advance_neg he)
  simp only [AddMonoidHom.id_apply, AddMonoidHom.neg_apply] at d e
  simp only [W, core, map_add, map_nsmul, Rotor.chip_grade, F.advance (F.lift _),
    sub_add_cancel, d, e, add_zero, smul_zero]
  abel

/-- Bounds in units of the largest orbit score. -/
structure Control (D E : Rotor F rlen) where
  /-- Bound for a functional in terms of the two orbits. -/
  size : (V →+ ℤ) → ℤ
  pos : ∀ L, L ≠ 0 → 0 < size L
  peak : ∀ L, (∃ k, size L ≤ L (F.R k D.x)) ∨ (∃ s, size L ≤ L (F.R s E.x))
  bound : ∀ v, ∃ n : ℕ, ∀ L, L ≠ 0 → L v ≤ n * size L

namespace Control
variable {D E : Rotor F rlen} (c : Control D E)
include c in
theorem uniform {J : Type} [Finite J] (v : J → V) :
    ∃ n : ℕ, ∀ L : V →+ ℤ, L ≠ 0 → ∀ j, L (v j) ≤ n * c.size L := by
  classical
  let _ := Fintype.ofFinite J
  choose f hf using fun j => c.bound (v j)
  refine ⟨Finset.univ.sup f, fun L h j => (hf j L h).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (Finset.le_sup (f := f) (Finset.mem_univ j))) (c.pos L h).le

end Control

variable {D E : Rotor F rlen}

theorem gain {L : V →+ ℤ} {m : ℤ} {n : ℕ} {u v x y : V}
    (co : L (u - v) ≤ n * m) (hi : m ≤ 2 * L y) (_lo : 0 < m) :
    L (u + (2 * n + 2) • x) + m ≤ L (v + (2 * n + 2) • (x + y)) := by
  simp only [map_sub, map_add, map_nsmul, nsmul_eq_mul] at *
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℤ) n)]

theorem row_pair {L : V →+ ℤ} {m : ℤ} {n : ℕ}
    (co : ∀ k s i j, L (core D E k s i - core D E k s j) ≤ n * m)
    (lo : 0 < m) {k : H} (hi : m ≤ 2 * L (F.R k D.x)) (s : H) :
    Paired (W D E (2 * n + 2) k s) (W D E (2 * n + 2) (k + D.d) s) (F.R k D.v) L m := by
  constructor
  · rintro ⟨i, j⟩
    by_cases h : i.val < rlen
    · obtain ⟨t, a, b, f⟩ := D.step k i h
      exact .inl ⟨(t, j), by simp only [W, core, a, b, f]; abel⟩
    obtain ⟨t, f⟩ := D.end_step k i h
    refine .inr ⟨(t, j), ?_⟩
    simp only [W, f, add_right_comm (D.chip k i) ((D.scale + 1) • F.R k D.x)]
    exact gain (co _ _ _ _) (D.amplify lo hi) lo
  · rintro ⟨i, j⟩
    by_cases h : i.val ≠ 0
    · obtain ⟨t, a, b, f⟩ := D.back k i h
      exact .inl ⟨(t, j), by simp only [W, core, a, b, f]; abel⟩
    obtain ⟨t, f⟩ := D.end_back k i h
    refine .inr ⟨(t, j), ?_⟩
    simp only [W, f, add_right_comm (D.chip (k + D.d) i) ((D.scale + 1) • F.R k D.x)]
    exact gain (co _ _ _ _) (D.amplify lo hi) lo

theorem col_pair {L : V →+ ℤ} {m : ℤ} {n : ℕ}
    (co : ∀ k s i j, L (core D E k s i - core D E k s j) ≤ n * m)
    (lo : 0 < m) {s : H} (hi : m ≤ 2 * L (F.R s E.x)) (k : H) :
    Paired (W D E (2 * n + 2) k s) (W D E (2 * n + 2) k (s + E.d)) (F.R s E.v) L m := by
  constructor
  · rintro ⟨i, j⟩
    by_cases h : j.val < rlen
    · obtain ⟨t, a, b, f⟩ := E.step s j h
      exact .inl ⟨(i, t), by simp only [W, core, a, b, f]; abel⟩
    obtain ⟨t, f⟩ := E.end_step s j h
    refine .inr ⟨(i, t), ?_⟩
    simp only [W, f, ← add_assoc (D.chip k i)]
    exact gain (co _ _ _ _) (E.amplify lo hi) lo
  · rintro ⟨i, j⟩
    by_cases h : j.val ≠ 0
    · obtain ⟨t, a, b, f⟩ := E.back s j h
      exact .inl ⟨(i, t), by simp only [W, core, a, b, f]; abel⟩
    obtain ⟨t, f⟩ := E.end_back s j h
    refine .inr ⟨(i, t), ?_⟩
    simp only [W, f, ← add_assoc (D.chip k i)]
    exact gain (co _ _ _ _) (E.amplify lo hi) lo

end

end Odd
