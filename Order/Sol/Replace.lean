module

public import Order.Sol.Peel
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Order

/-! Finite replacements can be combined by multiplying sets on the left. -/

@[expose] public section

namespace Retreat
open scoped Pointwise
variable {G : Type*} [Group G] {S F : Set G}

/-- A finite patch about 1. Replacements either stay in it or use an allowed exit. -/
def Can (S : Set G) (P : G → Prop) : Prop :=
  ∃ C : Set G, C.Finite ∧ 1 ∈ C ∧
    ∀ s ∈ S, ∀ c ∈ C, ∃ a ∈ S, ∃ b, (b ∈ C ∨ P b) ∧ a ≠ s ∧ a * b = s * c

theorem Can.weaken {P Q : G → Prop} (h : Can S P) (sub : ∀ b, P b → Q b) :
    Can S Q := by
  obtain ⟨C, f, o, m⟩ := h
  refine ⟨C, f, o, fun s hs c hc => ?_⟩
  obtain ⟨a, ha, b, hb, ne, eq⟩ := m s hs c hc
  exact ⟨a, ha, b, hb.imp_right (sub b), ne, eq⟩

theorem Can.prefix {P : G → Prop} (h : Can S P) (X : Set G) : Can (X * S) P := by
  obtain ⟨C, f, o, m⟩ := h
  refine ⟨C, f, o, fun y hy c hc => ?_⟩
  obtain ⟨x, hx, s, hs, rfl⟩ := Set.mem_mul.mp hy
  obtain ⟨a, ha, b, hb, ne, eq⟩ := m s hs c hc
  exact ⟨x * a, Set.mul_mem_mul hx ha, b, hb, fun e => ne (mul_left_cancel e),
    by rw [mul_assoc, eq, mul_assoc]⟩

theorem finish (fin : S.Finite) (one : 1 ∈ S) {T : Set G} (ft : T.Finite)
    (nt : T.Nonempty) (h : ∀ b ∈ T, Can S (fun d => d * b ∈ T)) : ¬UniqueProds G := by
  classical
  unfold Can at h
  choose C fc oc act using h
  let B := ⋃ b, ⋃ hb : b ∈ T, (· * b) '' C b hb
  have fb : B.Finite := ft.biUnion' fun b hb => (fc b hb).image _
  have inside (b) (hb : b ∈ T) (c) (hc : c ∈ C b hb) : c * b ∈ B :=
    Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, c, hc, rfl⟩⟩
  have sub : T ⊆ B := fun b hb => by simpa using inside b hb 1 (oc b hb)
  obtain ⟨t, ht⟩ := nt
  intro up
  obtain ⟨s, hs, y, hy, un⟩ := up.uniqueMul_of_nonempty
    (show fin.toFinset.Nonempty from ⟨1, fin.mem_toFinset.mpr one⟩)
    (show fb.toFinset.Nonempty from ⟨t, fb.mem_toFinset.mpr (sub ht)⟩)
  obtain ⟨b, hy⟩ := Set.mem_iUnion.mp (fb.mem_toFinset.mp hy)
  obtain ⟨hb, c, hc, rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨a, ha, d, hd, ne, eq⟩ := act b hb s (fin.mem_toFinset.mp hs) c hc
  have m : d * b ∈ B := hd.elim (inside b hb d) (fun h' => sub h')
  exact ne (un (fin.mem_toFinset.mpr ha) (fb.mem_toFinset.mpr m)
    (by rw [← mul_assoc, eq, mul_assoc])).1

/-- Simultaneous control, with one bound on the possible exits. -/
def Supply {ι : Type*} (P : ι → G → Prop) :=
  ∀ S : Set G, S.Finite → 1 ∈ S →
    ∃ X F : Set G, X.Finite ∧ 1 ∈ X ∧ F.Finite ∧
      ∀ i, Can (X * S) (fun g => g ∈ F ∧ P i g)

theorem collect {ι : Type*} [Finite ι] {P : ι → G → Prop}
    (each : ∀ i : ι, ∀ S : Set G, S.Finite → 1 ∈ S →
      ∃ X F : Set G, X.Finite ∧ 1 ∈ X ∧ F.Finite ∧ Can (X * S) (fun g => g ∈ F ∧ P i g)) :
    Supply P := by
  classical
  intro S fs os
  let := Fintype.ofFinite ι
  suffices aux : ∀ A : Finset ι, ∃ X F : Set G, X.Finite ∧ 1 ∈ X ∧ F.Finite ∧
      ∀ i ∈ A, Can (X * S) (fun g => g ∈ F ∧ P i g) by
    obtain ⟨X, F, fx, ox, ff, h⟩ := aux Finset.univ
    exact ⟨X, F, fx, ox, ff, fun i => h i (Finset.mem_univ _)⟩
  intro A
  induction A using Finset.induction with
  | empty => exact ⟨{1}, ∅, Set.finite_singleton _, rfl, Set.finite_empty, by simp⟩
  | @insert i A _ ih =>
    obtain ⟨X, F, fx, ox, ff, h⟩ := ih
    obtain ⟨Y, E, fy, oy, fe, m⟩ := each i (X * S) (fx.mul fs)
      (by simpa using Set.mul_mem_mul ox os)
    refine ⟨Y * X, E ∪ F, fy.mul fx, by simpa using Set.mul_mem_mul oy ox, fe.union ff, ?_⟩
    rw [mul_assoc]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact m.weaken fun _ w => ⟨.inl w.1, w.2⟩
    · exact ((h j hj).prefix Y).weaken fun _ w => ⟨.inr w.1, w.2⟩

theorem Half.supply (D : Half G) (am : Small G) (up : UniqueProds G)
    {ι : Type*} [Finite ι] {P : ι → G → Prop}
    (move : ∀ i : ι, ∀ E : Set G, E.Finite → E ⊆ D.H → ∀ S : Set G, S.Finite →
      ∃ k : G, k ∉ S ∧ k⁻¹ ∉ S ∧ ∀ h ∈ E, P i (k * h) ∧ P i (k⁻¹ * h)) :
    Supply P := by
  apply collect
  intro i S fs os
  obtain ⟨C, fc, oc, swap⟩ := D.patch am up fs os
  let E := (S * C) ∩ (D.H : Set G)
  have fe : E.Finite := (fs.mul fc).subset Set.inter_subset_left
  obtain ⟨k, nk, ni, m⟩ := move i E fe Set.inter_subset_right S fs
  let X := ({1, k} : Set G)
  have one : (1 : G) ∈ X := by simp [X]
  have km : k ∈ X := by simp [X]
  refine ⟨X, ({k, k⁻¹} : Set G) * E, by simp [X], one,
    (by simp : ({k, k⁻¹} : Set G).Finite).mul fe, C, fc, oc, ?_⟩
  intro y hy c hc
  obtain ⟨x, hx, s, hs, rfl⟩ := Set.mem_mul.mp hy
  by_cases w : s * c ∈ D.H
  · have he : s * c ∈ E := ⟨Set.mul_mem_mul hs hc, w⟩
    rcases (show x = 1 ∨ x = k by simpa [X] using hx) with rfl | xk
    · refine ⟨k, by simpa using Set.mul_mem_mul km os, k⁻¹ * (s * c),
        .inr ⟨Set.mul_mem_mul (by simp) he, (m _ he).2⟩, ?_, by simp⟩
      intro e
      exact nk (by simpa [e] using hs)
    · subst x
      refine ⟨1, by simpa using Set.mul_mem_mul one os, k * (s * c),
        .inr ⟨Set.mul_mem_mul (by simp) he, (m _ he).1⟩, ?_, by simp [mul_assoc]⟩
      intro e
      apply ni
      rw [← (show s = k⁻¹ by simpa using congrArg (k⁻¹ * ·) e.symm)]
      exact hs
  obtain ⟨a, ha, b, hb, ne, eq⟩ := swap s hs c hc w
  exact ⟨x * a, Set.mul_mem_mul hx ha, b, .inl hb, fun e => ne (mul_left_cancel e),
    by rw [mul_assoc, eq, mul_assoc]⟩
end Retreat
