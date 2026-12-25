module

public import Order.Manifold.Gluing

/-! Full root intervals retain repetitions from every nonempty subword. -/

@[expose] public section

namespace Geo
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U] {h s : G} {J : Subgroup G}

lemma wideSlot (r : Root h s) (j : s ∈ J) :
    ∃ C, Band J h 2 C C ∧ h ∈ C ∧ s ∈ C ∧ h * s⁻¹ ∈ C ∧
      Twice C C s ∧ Twice C C (h ^ 2 * s⁻¹) := by
  obtain ⟨ne, d, rfl⟩ := r
  let p := d + 2
  let C := powers s p
  have ok {i : ℕ} (hi : i ≤ p) : s ^ i ∈ C := mem_powers s hi
  have h₀ : (1 : G) ∈ C := by simpa using ok (Nat.zero_le _)
  have h₁ : s ∈ C := by simpa using ok (show 1 ≤ p by omega)
  have h₂ : s ^ p ∈ C := ok le_rfl
  have h₃ : s ^ (d + 1) ∈ C := ok (by omega)
  have diff (i : ℕ) : s ^ i ≠ s ^ (i + 1) := by
    rw [pow_succ]
    exact fun q => ne (mul_left_cancel (q.symm.trans (mul_one _).symm))
  have rep (i k : ℕ) (a : i < p) (b : k < p) :
      Twice C C (s ^ (i + k + 1)) := by
    refine ⟨_, ok a.le, _, ok (Nat.succ_le_of_lt b), _, ok (Nat.succ_le_of_lt a), _, ok b.le,
      by rw [← pow_add, Nat.add_assoc], by rw [← pow_add,
        show i + 1 + k = i + k + 1 by omega], diff _⟩
  change ∃ C, Band J (s ^ p) 2 C C ∧ _
  refine ⟨C, ⟨?_, ⟨h₀, h₀⟩, ?_, ?_⟩, h₂, h₁, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact J.pow_mem j i
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact ⟨_, h₀, _, h₀, by simp⟩
    · exact ⟨_, h₂, _, h₀, by simp⟩
    exact ⟨_, h₂, _, h₂, (pow_two _).symm⟩
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    replace hi := mem_range.mp hi
    replace hk := mem_range.mp hk
    rw [← pow_add]
    by_cases z : i + k = 0
    · exact .inr ⟨0, by omega, by rw [z, pow_zero, pow_zero]⟩
    by_cases t : i + k = p + p
    · exact .inr ⟨2, by omega, by rw [t, pow_add, pow_two]⟩
    let l := min (p - 1) (i + k - 1)
    rw [show i + k = l + (i + k - 1 - l) + 1 by omega]
    exact .inl (rep _ _ (by omega) (by omega))
  · rwa [pow_succ s (d + 1), mul_inv_cancel_right]
  · simpa using rep 0 0 (by omega) (by omega)
  have u := rep (d + 1) (d + 1) (by omega) (by omega)
  rw [pow_two, ← pow_add, show d + 2 + (d + 2) = d + 1 + (d + 1) + 1 + 1 by omega,
    pow_succ, mul_inv_cancel_right]
  exact u

/-- The full intervals at every slot allow any nonempty subword. -/
theorem wide (central : ∀ x ∈ J, Commute x h) (w : List G)
    (good : PosWord h w) (ok : ∀ x ∈ w, x ∈ J) :
    ∃ A B, Band J h (w.length + w.length) A B ∧ h ^ w.length ∈ A ∧ h ^ w.length ∈ B ∧
      ∀ v : List G, v.Sublist w → v ≠ [] →
        Twice A B v.prod ∧ Twice A B (h ^ (w.length + w.length) * v.prod⁻¹) := by
  induction w with
  | nil =>
    refine ⟨{1}, {1}, ⟨?_, by simp, ?_, ?_⟩, by simp, by simp, ?_⟩
    · simp
    · intro k hk
      simp only [List.length_nil, Nat.add_zero] at hk
      exact ⟨1, by simp, 1, by simp, by simp [Nat.eq_zero_of_le_zero hk]⟩
    · intro a ha b hb
      exact .inr ⟨0, by simp, by simp [mem_singleton.mp ha, mem_singleton.mp hb]⟩
    intro v hv hn
    exact (hn (by simpa using hv)).elim
  | cons s w ih =>
    obtain ⟨C, c, t, f, g, m, l⟩ := wideSlot (good s (by simp)) (ok s (by simp))
    obtain ⟨A, B, a, p, q, ih⟩ := ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
      (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    let n := w.length + w.length
    rw [List.length_cons, show w.length + 1 + (w.length + 1) = 2 + n by omega]
    refine ⟨C * A, B * C, c.join a central, by rw [pow_succ']; exact mul_mem_mul t p,
      by rw [pow_succ]; exact mul_mem_mul q t, ?_⟩
    have mem (v : List G) (u : ∀ x ∈ v, x ∈ J) : v.prod ∈ J := by
      induction v with
      | nil => exact J.one_mem
      | cons x l ih =>
        exact J.mul_mem (u x (by simp)) (ih (fun y hy => u y (List.mem_cons_of_mem _ hy)))
    have move (v : List G) (hv : List.Sublist v w) :
        h * (h ^ n * v.prod⁻¹) * h = h ^ (2 + n) * v.prod⁻¹ := by
      have q := (central v.prod (mem v (fun x hx => ok x
        (List.mem_cons_of_mem _ (hv.subset hx))))).inv_left
      rw [mul_assoc, mul_assoc (h ^ n), q.eq, ← mul_assoc (h ^ n), ← pow_succ,
          ← mul_assoc h, ← pow_succ', show n + 1 + 1 = 2 + n by omega]
    intro v hv hn
    cases hv with
    | cons _ hv =>
      obtain ⟨e, b⟩ := ih v hv hn
      refine ⟨by simpa using e.wrap c.one.1 c.one.2, ?_⟩
      have u := b.wrap t t
      change Twice _ _ (h * (h ^ n * v.prod⁻¹) * h) at u
      rw [move v hv] at u
      exact u
    | @cons_cons v _ _ hv =>
      by_cases z : v = []
      · subst v
        have e := through (a.hit 0 (Nat.zero_le _)) m
          (fun x hx => (central _ (c.left _ hx)).pow_right _)
        have b := through (a.hit n le_rfl) l
          (fun x hx => (central _ (c.left _ hx)).pow_right _)
        refine ⟨by simpa using e, ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_comm n 2] at b
        simpa using b
      obtain ⟨e, b⟩ := ih v hv z
      refine ⟨by simpa using e.wrap f c.one.2, ?_⟩
      have u := b.wrap t g
      change Twice _ _ (h * (h ^ n * v.prod⁻¹) * (h * s⁻¹)) at u
      rw [← mul_assoc _ h s⁻¹, move v hv] at u
      simpa only [List.prod_cons, mul_inv_rev, mul_assoc] using u
end

end Geo
