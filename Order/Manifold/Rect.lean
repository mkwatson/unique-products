module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-! Repeated products and finite translations along a closed walk. -/

@[expose] public section

namespace Geo
open Finset
open scoped Pointwise
variable {G U : Type*} [Group G] [AddCommGroup U]
noncomputable section
open scoped Classical

def Hit (A B : Finset G) (x : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a * b = x

def Twice (A B : Finset G) (x : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, a * b = x ∧ c * d = x ∧ a ≠ c

def Guard (A B : Finset G) (P : G → Prop) :=
  ∀ a ∈ A, ∀ b ∈ B, Twice A B (a * b) ∨ P (a * b)

variable {A B C D : Finset G} {x y l r : G}

theorem Twice.hit (p : Twice A B x) : Hit A B x := by
  obtain ⟨a, ha, b, hb, _, _, _, _, h, _⟩ := p
  exact ⟨a, ha, b, hb, h⟩

theorem Hit.wrap (p : Hit A B x) (hl : l ∈ C) (hr : r ∈ D) :
    Hit (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := p
  exact ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, by simp only [mul_assoc]⟩

theorem Twice.wrap (p : Twice A B x) (hl : l ∈ C) (hr : r ∈ D) :
    Twice (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl, h, ne⟩ := p
  refine ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, _, mul_mem_mul hl hc, _, mul_mem_mul hd hr,
    by simp only [mul_assoc], ?_, fun e => ne (mul_left_cancel e)⟩
  rw [← h]; simp only [mul_assoc]

theorem Twice.pre (p : Twice A B x) (hl : l ∈ C) : Twice (C * A) B (l * x) := by
  simpa using p.wrap hl (show (1 : G) ∈ (1 : Finset G) from mem_singleton_self _)

theorem cross (p : Hit A B x) (q : Hit A B y) (hl : l ∈ C) (hr : r ∈ D)
    {m n : G} (hm : m ∈ C) (hn : n ∈ D)
    (ne : ∀ a ∈ A, ∀ c ∈ A, l * a ≠ m * c) (e : l * x * r = m * y * n) :
    Twice (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := p
  obtain ⟨c, hc, d, hd, rfl⟩ := q
  refine ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, _, mul_mem_mul hm hc, _, mul_mem_mul hd hn,
    by simp only [mul_assoc], ?_, ne _ ha _ hc⟩
  rw [e]; simp only [mul_assoc]

theorem failure (a : A.Nonempty) (b : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, Twice A B (x * y)) : ¬ UniqueProds G := by
  intro up
  obtain ⟨x, hx, y, hy, u⟩ := up.uniqueMul_of_nonempty a b
  obtain ⟨_, ha, _, hb, _, hc, _, hd, e, f, n⟩ := h _ hx _ hy
  exact n ((u ha hb e).1.trans (u hc hd f).1.symm)

/-- A list of displacements summing to zero supplies a finite return path. -/
theorem steps (L : List U) (x : U) :
    ∃ P : Finset U, x ∈ P ∧ ∀ p ∈ P, p = x + L.sum ∨ ∃ d ∈ L, p + d ∈ P := by
  induction L generalizing x with
  | nil => exact ⟨{x}, by simp⟩
  | cons d L ih =>
    obtain ⟨P, hx, h⟩ := ih (x + d)
    refine ⟨insert x P, mem_insert_self .., ?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact .inr ⟨d, by simp, mem_insert_of_mem hx⟩
    rcases h _ hp with e | ⟨t, ht, hm⟩
    · exact .inl (by simpa [add_assoc] using e)
    exact .inr ⟨t, by simp [ht], mem_insert_of_mem hm⟩

def Cycle (R : U → Prop) (y : U) :=
  ∃ L : List U, L ≠ [] ∧ L.sum = 0 ∧ ∀ d ∈ L, R (y - d)

theorem pad (R : U → Prop) (Y : Finset U) (h : ∀ y ∈ Y, Cycle R y) :
    ∃ P : Finset U, P.Nonempty ∧ ∀ p ∈ P, ∀ y ∈ Y, ∃ q ∈ P, R (p + y - q) := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | @insert y Y _ ih =>
    obtain ⟨P, hp, hP⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    obtain ⟨L, hn, hs, hr⟩ := h y (mem_insert_self ..)
    obtain ⟨t, T, rfl⟩ := List.exists_cons_of_ne_nil hn
    obtain ⟨S, ht, hS⟩ := steps T t
    let Q := insert (0 : U) S
    have hq : (0 : U) ∈ Q := mem_insert_self ..
    have step (q : U) (hq' : q ∈ Q) : ∃ d ∈ t :: T, q + d ∈ Q := by
      have start : ∃ d ∈ t :: T, 0 + d ∈ Q :=
        ⟨t, by simp, by rw [zero_add]; exact mem_insert_of_mem ht⟩
      rcases mem_insert.mp hq' with rfl | hh
      · exact start
      rcases hS _ hh with he | ⟨d, hd, hq''⟩
      · rw [he, show t + T.sum = 0 from hs]; exact start
      exact ⟨d, by simp [hd], mem_insert_of_mem hq''⟩
    refine ⟨P + Q, hp.add (show Q.Nonempty from ⟨_, hq⟩), ?_⟩
    intro t ht z hz
    obtain ⟨p, hp', q, hq', rfl⟩ := mem_add.mp ht
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨d, hd, hd'⟩ := step q hq'
      exact ⟨_, add_mem_add hp' hd',
        by rw [show p + q + z - (p + (q + d)) = z - d by abel]; exact hr d hd⟩
    obtain ⟨p', hp'', e⟩ := hP p hp' z hz
    exact ⟨_, add_mem_add hp'' hq', by rw [show p + q + z - (p' + q) = p + z - p' by abel]; exact e⟩

structure Chart (U G : Type*) [AddCommGroup U] [Group G] where
  f : U → G
  plus : ∀ x y, f (x + y) = f x * f y

theorem Chart.zero (F : Chart U G) : F.f 0 = 1 := by
  apply mul_left_cancel (a := F.f 0)
  rw [← F.plus, add_zero, mul_one]

theorem padded (F : Chart U G) (Y : Finset U) (ha : A.Nonempty) (hb : B.Nonempty)
    (g : Guard A B (fun x => ∃ y ∈ Y, x = F.f y))
    (h : ∀ y ∈ Y, Cycle (fun z => Twice A B (F.f z)) y) : ¬ UniqueProds G := by
  obtain ⟨P, hp, hP⟩ := pad _ _ h
  apply failure ((hp.image F.f).mul ha) hb
  intro t ht b hB
  obtain ⟨w, hw, a, hA, rfl⟩ := mem_mul.mp ht
  obtain ⟨p, hm, rfl⟩ := mem_image.mp hw
  rw [mul_assoc]
  rcases g _ hA _ hB with d | ⟨y, hy, e⟩
  · exact d.pre (mem_image_of_mem _ hm)
  obtain ⟨q, hq, h'⟩ := hP p hm y hy
  rw [e, ← F.plus, show p + y = q + (p + y - q) by abel, F.plus]
  exact h'.pre (mem_image_of_mem _ hq)
end

end Geo
