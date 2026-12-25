module

public import Order.Gardam.Width

/-! Determinant of the block at a glide. The two extreme degrees of the
two summands have opposite parity, even in characteristic two. -/

@[expose] public section

noncomputable section
namespace Cuts.Axis
variable {k : Type*} [Field k] (a : Axis) {f g : Poly k}

def delta (f g : Poly k) := f * a.flip f - a.Y k * a.flip g * g

theorem off_ne (hg : g ≠ 0) : a.Y k * a.flip g * g ≠ 0 :=
  mul_ne_zero (mul_ne_zero a.Y_ne (a.flip_ne hg)) hg

theorem off_width (hg : g ≠ 0) :
    width a.φ (a.Y k * a.flip g * g) = width a.φ g + width a.φ g := by
  rw [width_mul a.φ (mul_ne_zero a.Y_ne (a.flip_ne hg)) hg,
    width_mul a.φ a.Y_ne (a.flip_ne hg), a.width_flip hg]
  have h : width a.φ (a.Y k) = 0 := by
    rw [width,Y,top_single,top_single,AddMonoidHom.neg_apply,add_neg_cancel]
  rw [h, zero_add]

theorem mixed (hf : f ≠ 0) (hg : g ≠ 0) :
    a.delta f g ≠ 0 ∧ 0 < width a.φ (a.delta f g) ∧
    2 * width a.φ g ≤ width a.φ (a.delta f g) ∧
    (width a.φ g ≤ width a.φ f → 2 * width a.φ g < width a.φ (a.delta f g)) := by
  have h (p : Line) (hfix : ∀ x, p (a.σ x) = p x) (hp : p a.y = 1 ∨ p a.y = -1) :
      a.delta f g ≠ 0 ∧
      top p (a.delta f g) = max (2 * top p f) (p a.y + 2 * top p g) := by
    have e : top p (f*a.flip f) = 2 * top p f := by
      rw [top_mul p hf (a.flip_ne hf),a.top_flip _ hfix hf,two_mul]
    have q : top p (a.Y k * a.flip g * g) = p a.y + 2 * top p g := by
      rw [top_mul _ (mul_ne_zero a.Y_ne (a.flip_ne hg)) hg,
        top_mul _ a.Y_ne (a.flip_ne hg),a.top_flip _ hfix hg,Y,top_single]
      omega
    have n := top_sub p (mul_ne_zero hf (a.flip_ne hf)) (a.off_ne hg)
      (by rw [e,q]; omega)
    rw [e,q] at n
    exact n
  obtain ⟨nz,up⟩ := h _ a.fixed (.inl a.one)
  have dn := (h (-a.φ) (fun x => by simp [a.fixed]) (.inr (by simp [a.one]))).2
  have u := width_nn a.φ hf
  have v := width_nn a.φ hg
  refine ⟨nz,?_⟩
  unfold width at u v ⊢
  rw [up,dn,a.one,AddMonoidHom.neg_apply,a.one]
  omega

theorem bound (f : Poly k) (hg : g ≠ 0) :
    a.delta f g ≠ 0 ∧ width a.φ (a.Y k * a.flip g * g) ≤ width a.φ (a.delta f g) := by
  by_cases hf : f = 0
  · rw [hf,delta,zero_mul,zero_sub]
    exact ⟨neg_ne_zero.mpr (a.off_ne hg),
      width_dvd _ (dvd_neg.mpr (dvd_refl _)) (neg_ne_zero.mpr (a.off_ne hg))⟩
  have h := a.mixed hf hg
  rw [a.off_width hg, ← two_mul]
  exact ⟨h.1,h.2.2.1⟩

theorem nonsingular (h : f ≠ 0 ∨ g ≠ 0) : a.delta f g ≠ 0 := by
  by_cases hg : g = 0
  · have hf : f ≠ 0 := h.resolve_right (not_not.mpr hg)
    rw [hg,delta,mul_zero,sub_zero]
    exact mul_ne_zero hf (a.flip_ne hf)
  exact (a.bound f hg).1

end Cuts.Axis

structure Cuts.Transverse (a b : Cuts.Axis) : Prop where
  left : a.φ b.y ≠ 0
  right : b.φ a.y ≠ 0
