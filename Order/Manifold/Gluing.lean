module

public import Order.Manifold.Bridge

/-! Surround the first table by a second one once its endpoints lie on the second fibre. -/

@[expose] public section

namespace Geo
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U]
  {F : Chart U G} {J : Subgroup G} {A B C D : Finset G}
  {R : U → Prop} {d z r : U} {n m : ℕ}

lemma through {x y : G} (h : Hit A B x) (q : Twice C D y)
    (c : ∀ a ∈ C, Commute a x) : Twice (C * A) (B * D) (x * y) := by
  obtain ⟨i, hi, j, hj, e⟩ := h
  obtain ⟨s, hs, t, ht, u, hu, v, hv, p, w, ne⟩ := q
  refine ⟨_, mul_mem_mul hs hi, _, mul_mem_mul hj ht,
          _, mul_mem_mul hu hi, _, mul_mem_mul hj hv, ?_, ?_, fun eq => ne (mul_right_cancel eq)⟩
  · rw [← mul_assoc, mul_assoc s, e, (c _ hs).eq, mul_assoc, p]
  rw [← mul_assoc, mul_assoc u, e, (c _ hu).eq, mul_assoc, w]

lemma centralLine {j N : ℕ} (p : 0 < N) (h : j ≤ N) (z r : U) :
    InQuad (j • z) r (-r) (N • z - r) (N • z + r) := by
  refine ⟨N - j, N - j, j, j, by omega, ?_⟩
  rw [add_assoc (_ + _), ← nsmul_add, ← nsmul_add,
    show j • z - r + (j • z - -r) = j • z + j • z by abel,
    show j • z - (N • z - r) + (j • z - (N • z + r)) = (j • z + j • z) - (N • z + N • z) by abel,
    nsmul_sub, ← add_sub_assoc, ← add_nsmul, Nat.sub_add_cancel h,
    ← nsmul_add, ← nsmul_add, ← mul_nsmul, ← mul_nsmul, Nat.mul_comm, sub_self]

/-- Interpose the inner rectangle between the two sides of the outer one.
Only the left end of the top factorization has a commutation requirement. -/
theorem bridge (e : Edge F A B (m • z) R) (hr : R r)
    (o : Band J (F.f z) n C D) (central : ∀ x ∈ J, Commute x (F.f z))
    (hn : 0 < n)
    (top : ∃ c ∈ C, ∃ b ∈ D, c * b = (F.f z) ^ n ∧ Commute c (F.f r))
    (lowMark : Twice C D (F.f (-r))) (highMark : Twice C D (F.f (n • z + r))) :
    ¬ UniqueProds G := by
  have far : Hit A B ((F.f z) ^ m) := by rw [← F.scale]; exact e.high
  have cn (c : G) (hc : c ∈ C) (k : ℕ) := (central _ (o.left _ hc)).pow_right k
  have g : Guard (C * A) (B * D) (fun x => ∃ y ∈ line z (m + n), x = F.f y) := by
    intro x hx y hy
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_mul.mp hx
    obtain ⟨j, hj, b, hb, rfl⟩ := mem_mul.mp hy
    rw [← mul_assoc, mul_assoc c]
    rcases e.guard i hi j hj with rep | eq
    · exact .inl (rep.wrap hc hb)
    obtain ⟨k, hk, f, u⟩ : ∃ k ≤ m, i * j = (F.f z) ^ k ∧ Hit A B ((F.f z) ^ k) := by
      rcases eq with q | q
      · exact ⟨0, Nat.zero_le _, by rw [pow_zero, q], by rw [pow_zero]; exact e.low⟩
      exact ⟨m, le_rfl, q.trans (F.scale z m), far⟩
    rw [f, (cn _ hc k).eq, mul_assoc]
    rcases o.guard c hc b hb with rep | ⟨l, hl, h⟩
    · exact .inl (through u rep (fun v hv => cn _ hv _))
    exact .inr ⟨_, mem_image_of_mem _ (mem_range.mpr (show k + l<m + n + 1 by omega)),
      by rw [F.scale, pow_add, h]⟩
  obtain ⟨a, ha, b, hb, _⟩ := e.low
  refine padded F _ ⟨_, mul_mem_mul o.one.1 ha⟩ ⟨_, mul_mem_mul hb o.one.2⟩ g ?_
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  replace hj := mem_range.mp hj
  refine (centralLine (show 0 < m + n by omega) (show j ≤ m + n by omega) z r).cycle ?_ ?_ ?_ ?_
  · simpa using (e.marks _ hr).1.wrap o.one.1 o.one.2
  · simpa using through e.low lowMark (fun _ _ => Commute.one_right _)
  · obtain ⟨c, hc, b, hb, u, v⟩ := top
    have q := (e.marks _ hr).2.wrap hc hb
    have co : Commute c (F.f (m • z - r)) := by
      rw [sub_eq_add_neg, F.plus, F.neg, F.scale]
      exact (cn _ hc m).mul_right v.inv_right
    rw [co.eq, mul_assoc, u, ← F.scale, ← F.plus] at q
    rwa [show (m + n) • z - r = m • z - r + n • z by rw [add_nsmul]; abel]
  have q := through far highMark (fun x hx => cn x hx _)
  rw [← F.scale, ← F.plus] at q
  rwa [add_nsmul, add_assoc]

theorem glue (e : Edge F A B d R) (hr : R r)
    (steps : List U) (ok : ∀ s ∈ steps, R s) (endpt : d + steps.sum = m • z)
    (o : Band J (F.f z) n C D) (central : ∀ x ∈ J, Commute x (F.f z))
    (hn : 0 < n)
    (top : ∃ c ∈ C, ∃ b ∈ D, c * b = (F.f z) ^ n ∧ Commute c (F.f r))
    (lowMark : Twice C D (F.f (-r))) (highMark : Twice C D (F.f (n • z + r))) :
    ¬ UniqueProds G := by
  obtain ⟨A', q⟩ := e.walk steps ok
  rw [endpt] at q
  exact bridge q hr o central hn top lowMark highMark
end

end Geo
