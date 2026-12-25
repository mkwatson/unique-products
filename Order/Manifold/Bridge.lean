module

public import Order.Manifold.Cap

/-! Moving an endpoint of a multiplication table by a marked boundary value. -/

@[expose] public section

namespace Geo
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U]
  {F : Chart U G} {J : Subgroup G} {A B C D : Finset G}
  {R : U → Prop} {d z r : U} {n m : ℕ}

/-- A rectangle with two possible singleton outputs. Each allowed step
appears twice, as does its difference from the far endpoint. -/
structure Edge (F : Chart U G) (A B : Finset G) (d : U) (R : U → Prop) : Prop where
  low : Hit A B 1
  high : Hit A B (F.f d)
  guard : Guard A B (fun x => x = 1 ∨ x = F.f d)
  marks : ∀ r, R r → Twice A B (F.f r) ∧ Twice A B (F.f (d - r))

theorem Edge.step (e : Edge F A B d R) (hr : R r) :
    Edge F ({1, F.f r} * A) B (d + r) R := by
  have lo : (1 : G) ∈ ({1, F.f r} : Finset G) := by simp
  have hi : F.f r ∈ ({1, F.f r} : Finset G) := by simp
  obtain ⟨a, ha, b, hb, h⟩ := e.low
  obtain ⟨c, hc, t, ht, k⟩ := e.high
  refine ⟨⟨_, mul_mem_mul lo ha, _, hb, by rw [one_mul, h]⟩,
    ⟨_, mul_mem_mul hi hc, _, ht, by rw [mul_assoc, k, ← F.plus, add_comm]⟩, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨i, hi', x, hx, rfl⟩ := mem_mul.mp hu
    rw [mul_assoc]
    rcases e.guard x hx v hv with q | q | q
    · exact .inl (q.pre hi')
    · rw [q, mul_one]
      rcases mem_insert.mp hi' with h'|h'
      · exact .inr (.inl h')
      rw [mem_singleton.mp h']
      exact .inl (by simpa using (e.marks r hr).1.pre lo)
    rw [q]
    rcases mem_insert.mp hi' with h'|h'
    · rw [h', one_mul]
      exact .inl (by simpa only [← F.plus, add_sub_cancel] using (e.marks r hr).2.pre hi)
    exact .inr (.inr (by rw [mem_singleton.mp h', ← F.plus, add_comm]))
  intro y hy
  refine ⟨by simpa using (e.marks y hy).1.pre lo, ?_⟩
  simpa only [← F.plus, show r + (d - y) = d + r - y by abel] using (e.marks y hy).2.pre hi

theorem Edge.walk (e : Edge F A B d R) (L : List U) (ok : ∀ s ∈ L, R s) :
    ∃ A', Edge F A' B (d + L.sum) R := by
  induction L generalizing A d with
  | nil => exact ⟨A, by simpa using e⟩
  | cons v L ih =>
    simpa only [List.sum_cons, add_assoc] using
      ih (e.step (ok v (by simp))) (fun s hs => ok s (List.mem_cons_of_mem _ hs))

def powers (h : G) (n : ℕ) := (range (n + 1)).image fun i => h ^ i
lemma mem_powers (g : G) {i n : ℕ} (le : i ≤ n) : g ^ i ∈ powers g n :=
  mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le le))

theorem trim (f : Chart U G) (v : U) (a : Band J (f.f v) n A B)
    (hn : 0 < n) (inf : Function.Injective (fun i : ℕ => (f.f v) ^ i))
    (marks : ∀ s, R s → Twice A B (f.f s) ∧ Twice A B (f.f (n • v - s))) :
    Edge f (powers (f.f v) n * A) (B * powers (f.f v) n) ((n + n + n) • v) R := by
  let h := f.f v
  have l : (1 : G) ∈ powers h n := by simpa using mem_powers h (Nat.zero_le n)
  have t := mem_powers h (le_refl n)
  have hi := (a.hit n le_rfl).wrap t t
  have lo := (a.hit 0 (Nat.zero_le n)).wrap l l
  refine ⟨by simpa using lo, ?_, ?_, ?_⟩
  · rw [f.scale, pow_add, pow_add]
    exact hi
  · intro x hx y hy
    obtain ⟨p, hp, u, hu, rfl⟩ := mem_mul.mp hx
    obtain ⟨w, hw, q, hq, rfl⟩ := mem_mul.mp hy
    rw [← mul_assoc, mul_assoc p]
    rcases a.guard u hu w hw with rep | ⟨k, hk, e⟩
    · exact .inl (rep.wrap hp hq)
    obtain ⟨i, ii, rfl⟩ := mem_image.mp hp
    obtain ⟨j, jj, rfl⟩ := mem_image.mp hq
    replace ii := mem_range.mp ii
    replace jj := mem_range.mp jj
    rw [e, ← pow_add, ← pow_add]
    let a₁ := min n (i + k + j)
    let a₂ := i + k + j - (n + n)
    let b₁ := i + k + j - a₁ - a₂
    by_cases z : i + k + j = 0
    · exact .inr (.inl (by rw [z, pow_zero]))
    by_cases top : i + k + j = n + n + n
    · exact .inr (.inr (by rw [top, f.scale]))
    have l₁ := mem_powers h (show a₁ ≤ n by omega)
    have l₂ := mem_powers h (show a₂ ≤ n by omega)
    obtain ⟨p, hp, q, hq, u⟩ := a.hit b₁ (by omega)
    refine .inl ⟨_, mul_mem_mul l₁ hp, _, mul_mem_mul hq l₂,
      _, mul_mem_mul l₂ hp, _, mul_mem_mul hq l₁, ?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_assoc _ p q, u]
      unfold h
      rw [← pow_add, ← pow_add, show a₁ + b₁ + a₂ = i + k + j by omega]
    · rw [← mul_assoc, mul_assoc _ p q, u]
      unfold h
      rw [← pow_add, ← pow_add, show a₂ + b₁ + a₁ = i + k + j by omega]
    exact fun e' => (show a₁ ≠ a₂ by omega) (inf (mul_right_cancel e'))
  intro s hs
  refine ⟨by simpa using (marks s hs).1.wrap l l, ?_⟩
  have p := (marks s hs).2.wrap t t
  unfold h at p
  rw [← f.scale, ← f.plus, ← f.plus] at p
  rwa [show (n + n + n) • v - s = n • v + (n • v - s) + n • v by simp only [add_nsmul]; abel]
