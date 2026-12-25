module

public import Order.Sol.Rays

/-! Two rounds suffice for every horizontal covector. The second slope
depends on the first finite exit set. -/

@[expose] public section
noncomputable section

namespace Retreat
open scoped Pointwise
variable {G : Type*} [Group G]

theorem pick (u : ℝ) : ∃ i, |u| * sgn i = u := by
  rcases le_total 0 u with h|h
  · exact ⟨true, by simp [sgn, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sgn, abs_of_nonpos h]⟩

theorem against (u : ℝ) : ∃ i, |u| * sgn i = -u := by simpa only [abs_neg] using pick (-u)

namespace Coord
variable (D : Coord G)

def Down (u v w : ℝ) (g : G) :=
  u * D.x g + v * D.y g + w * D.z g ≤ -(|u| + |v| + |w|)

omit [Group G] in
theorem vertical {j : Bool} {w : ℝ} {g : G} (live : D.live ∨ w = 0)
    (sign : |w| * sgn j = -w) (large : D.live → 1 ≤ sgn j * D.z g) :
    w * D.z g ≤ -|w| := by
  rcases live with h|rfl
  · have l := mul_le_mul_of_nonneg_left (large h) (abs_nonneg w)
    rw [← mul_assoc, sign] at l
    linarith
  · simp

omit [Group G] in
theorem cheap {i j : Bool} {u v w R : ℝ} {g : G}
    (live : D.live ∨ w = 0) (sign : |w| * sgn j = -w) (dir : |v| * sgn i = v)
    (small : (R + 1) * |u| ≤ |v|) (bound : |D.x g| ≤ R) (h : D.Hit 1 (i, j) g) :
    D.Down u v w g := by
  have y : 4 ≤ -sgn i * D.y g := h.2.2.1
  have v' := mul_le_mul_of_nonneg_left y (abs_nonneg v)
  rw [← mul_assoc, mul_neg, dir] at v'
  have u' := le_abs_self (u * D.x g)
  rw [abs_mul] at u'
  have aux := mul_le_mul_of_nonneg_left bound (abs_nonneg u)
  unfold Down
  linarith [abs_nonneg v, D.vertical live sign h.2.2.2.2]

omit [Group G] in
theorem steep {i j : Bool} {u v w R : ℝ} {g : G}
    (live : D.live ∨ w = 0) (sign : |w| * sgn j = -w) (dir : |u| * sgn i = -u)
    (big : |v| ≤ (R + 1) * |u|) (h : D.Hit (R + 2) (i, j) g) :
    D.Down u v w g := by
  have x : (R + 2) * (1 + |D.y g|) ≤ sgn i * D.x g := h.2.2.2.1
  have u' := mul_le_mul_of_nonneg_left x (abs_nonneg u)
  rw [← mul_assoc _ (sgn i), dir] at u'
  have v' := le_abs_self (v * D.y g)
  rw [abs_mul] at v'
  unfold Down
  linarith [D.vertical live sign h.2.2.2.2, mul_le_mul_of_nonneg_right big (abs_nonneg (D.y g)),
    mul_nonneg (abs_nonneg u) (abs_nonneg (D.y g))]

def Side (S F : Set G) : Prop :=
  ∀ u v w, D.live ∨ w = 0 →
    Can S (fun g => g ∈ F ∧ 0 < D.t g ∧ D.Down u v w g)

theorem side {A : Half G} (e : D.EndData A) (am : Small G) (up : UniqueProds G)
    {S : Set G} (fs : S.Finite) (os : 1 ∈ S) :
    ∃ X F : Set G, X.Finite ∧ 1 ∈ X ∧ F.Finite ∧ D.Side (X * S) F := by
  obtain ⟨X, F, fx, ox, ff, first⟩ := D.hits e am up zero_lt_one S fs os
  obtain ⟨r, bound⟩ := (ff.image (fun g => |D.x g|)).exists_le
  let R := max 0 r
  have p : 0 < R + 2 := by have := le_max_left (0 : ℝ) r; unfold R; linarith
  obtain ⟨Y, E, fy, oy, fe, second⟩ := D.hits e am up p (X * S) (fx.mul fs)
    (by simpa using Set.mul_mem_mul ox os)
  refine ⟨Y * X, F ∪ E, fy.mul fx, by simpa using Set.mul_mem_mul oy ox, ff.union fe, ?_⟩
  rw [mul_assoc]
  intro u v w live
  obtain ⟨j, sign⟩ := against w
  rcases le_total ((R + 1)*|u|) |v| with small|big
  · obtain ⟨i, dir⟩ := pick v
    apply ((first (i, j)).prefix Y).weaken
    rintro g ⟨gf, h⟩
    exact ⟨.inl gf, h.1, D.cheap live sign dir small
      ((bound _ (Set.mem_image_of_mem _ gf)).trans (le_max_right _ _)) h⟩
  · obtain ⟨i, dir⟩ := against u
    exact (second (i, j)).weaken fun _ h =>
      ⟨.inr h.1, h.2.1, D.steep live sign dir big h.2⟩

def Both (S F : Set G) : Prop :=
  ∀ a u v w : ℝ, D.live ∨ w = 0 →
    Can S (fun g => g ∈ F ∧ a * D.t g ≤ 0 ∧ D.Down u v w g)

theorem both {A : Half G} (e : D.EndData A) (e' : D.flip.EndData A)
    (am : Small G) (up : UniqueProds G) :
    ∃ S F : Set G, S.Finite ∧ 1 ∈ S ∧ F.Finite ∧ D.Both S F := by
  obtain ⟨X, F, fx, ox, ff, first⟩ := D.side e am up (Set.finite_singleton (1 : G)) rfl
  rw [show X * ({1} : Set G) = X by simp] at first
  obtain ⟨Y, E, fy, oy, fe, second⟩ := D.flip.side e' am up fx ox
  refine ⟨Y * X, F ∪ E, fy.mul fx, by simpa using Set.mul_mem_mul oy ox, ff.union fe, ?_⟩
  intro a u v w live
  rcases le_total a 0 with n|p
  · exact ((first u v w live).prefix Y).weaken fun g h =>
      ⟨.inl h.1, mul_nonpos_of_nonpos_of_nonneg n h.2.1.le, h.2.2⟩
  · apply (second v u w live).weaken
    rintro g ⟨ge, gt, h⟩
    change 0 < - D.t g at gt
    refine ⟨.inr ge, mul_nonpos_of_nonneg_of_nonpos p (by linarith), ?_⟩
    simpa only [Down, flip, add_comm (v * D.y g), add_comm |v|] using h

end Coord
end Retreat
