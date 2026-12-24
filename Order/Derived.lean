module

public import Order.AffineCoordinates
public import Order.Orbit

@[expose] public section

namespace Odd.Affine
noncomputable section
open Finset
attribute [local instance] commutatorElement
variable {G : Type} [Group G]

theorem generated (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (N : Subgroup G) [N.Normal] (h : ⁅a, b⁆ ∈ N) : commutator G ≤ N := by
  let f := QuotientGroup.mk' N
  have ab : Commute (f a) (f b) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have e : f ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h
    simpa only [commutatorElement_def, map_mul, map_inv] using e
  rw [commutator_def, Subgroup.commutator_le]
  intro x hx y hy
  have all (u : G) : u ∈ Subgroup.closure ({a, b} : Set G) := by rw [gen]; trivial
  have com : Commute (f x) (f y) := by
    refine Subgroup.closure_induction₂ (p := fun x y _ _ => Commute (f x) (f y))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (all x) (all y)
    · intro s t hs ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact Commute.refl _
      · exact ab
      · exact ab.symm
      · exact Commute.refl _
    · intros; rw [map_one]; exact Commute.one_left _
    · intros; rw [map_one]; exact Commute.one_right _
    · intro _ _ _ _ _ _ u v; rw [map_mul]; exact u.mul_left v
    · intro _ _ _ _ _ _ u v; rw [map_mul]; exact u.mul_right v
    · intro _ _ _ _ u; rw [map_inv]; exact u.inv_left
    · intro _ _ _ _ u; rw [map_inv]; exact u.inv_right
  apply (QuotientGroup.eq_one_iff _).mp
  change f ⁅x, y⁆ = 1
  simpa only [commutatorElement_def, map_mul, map_inv] using
    commutatorElement_eq_one_iff_mul_comm.mpr com.eq

variable {V C : Type} [AddCommGroup V] [AddCommGroup C] [Fintype (H G)]
  {F : Frame (H G) V C} (e : G ≃* F.Point) (et : ∀ g, (e g).h = tag g)

include et
omit [Fintype (H G)] in
theorem translation_mul (x y : G) : (e (x * y)).z = F.R (tag y) (e x).z + (e y).z := by
  rw [map_mul, Frame.mul_z, et]

theorem zero_sum (a b : G) : ∑ s, F.R s (e ⁅a, b⁆).z = 0 := by
  let t (g : G) := ∑ s, F.R s (e g).z
  have mul (x y) : t (x * y) = t x + t y := by
    unfold t
    simp only [translation_mul e et, map_add, ← F.rot, sum_add_distrib]
    rw [show (∑ s, F.R (s + tag y) (e x).z) = ∑ s, F.R s (e x).z from
      Equiv.sum_comp (Equiv.addRight _) (fun s => F.R s (e x).z)]
  have z : t 1 = 0 := by simp [t]
  have inv (x) : t x⁻¹ = -t x := eq_neg_of_add_eq_zero_left (by rw [← mul, inv_mul_cancel, z])
  change t ⁅a, b⁆ = 0
  rw [commutatorElement_def, mul, mul, mul, inv, inv]; abel

theorem span_of_small (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (covers : ∀ v : V, ∃ g ∈ commutator G, (e g).z = Fintype.card (H G) • v)
    (M : (V →+ ℤ) → ℤ) (h : (e ⁅a, b⁆).z ∈ small F M) : ∀ v, v ∈ small F M := by
  let K := small F M
  have conj (g x : G) (hx : tag x = 0) :
      (e (g * x * g⁻¹)).z = F.R (tag g⁻¹) (e x).z := by
    have z := translation_mul e et g g⁻¹
    rw [mul_inv_cancel, map_one, Frame.one_z] at z
    rw [translation_mul e et, translation_mul e et, hx, F.id, map_add, add_right_comm, ← z,
        zero_add]
  let N : Subgroup G :=
    { carrier := {g | tag g = 0 ∧ (e g).z ∈ K}
      one_mem' := by simp
      mul_mem' := by
        rintro g k ⟨u, hg⟩ ⟨v, hk⟩
        exact ⟨by simp [u, v], by rw [translation_mul e et, v, F.id]; exact K.add_mem hg hk⟩
      inv_mem' := by
        rintro g ⟨u, hg⟩
        refine ⟨by simp [u], ?_⟩
        have z := translation_mul e et g⁻¹ g
        rw [inv_mul_cancel, map_one, Frame.one_z, u, F.id] at z
        rw [eq_neg_of_add_eq_zero_left z.symm]
        exact K.neg_mem hg }
  let _ : N.Normal := ⟨by
    intro x hx g
    exact ⟨by simp [show tag x = 0 from hx.1], by rw [conj g x hx.1]; exact small_rotate hx.2 _⟩⟩
  have mem : ⁅a, b⁆ ∈ N := ⟨by rw [commutatorElement_def]; simp, h⟩
  intro v
  obtain ⟨g, hg, eq⟩ := covers v
  have bound := (generated a b gen N mem hg).2
  rw [eq] at bound
  exact small_div Fintype.card_pos bound

omit et [Fintype (H G)] in
theorem paths (F : Frame (H G) V C) (a b : G)
    (gen : Subgroup.closure ({a, b} : Set G) = ⊤) (c : V) (M : (V →+ ℤ) → ℤ)
    (ha : c - F.R (tag a) c ∈ small F M) (hb : c - F.R (tag b) c ∈ small F M) :
    ∀ k, c - F.R k c ∈ small F M := by
  intro k
  obtain ⟨g, rfl⟩ := onto k
  have all : g ∈ Subgroup.closure ({a, b} : Set G) := by rw [gen]; trivial
  induction all using Subgroup.closure_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ha
    exact hb
  | one => simp [F.id]
  | mul x y _ _ u v =>
    simpa only [tag_mul, F.rot, map_sub, sub_add_sub_cancel] using
      (small F M).add_mem u (small_rotate v (tag x))
  | inv x _ u =>
    have z := (small F M).neg_mem (small_rotate u (-(tag x)))
    rwa [map_sub, ← F.rot, neg_add_cancel, F.id, neg_sub, ← tag_inv] at z

end

end Odd.Affine
