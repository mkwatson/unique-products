module

public import Order.Manifold.Roots

/-! The obstruction obtained by attaching a twisted interval bundle to a disk piece. -/

@[expose] public section

namespace Geo
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U] {F : Chart U G}

theorem Chart.scale (F : Chart U G) (z : U) (n : ℕ) : F.f (n • z) = (F.f z) ^ n := by
  induction n with
  | zero => simp [F.zero]
  | succ n ih => rw [succ_nsmul, F.plus, ih, pow_succ]

theorem Chart.neg (F : Chart U G) (z : U) : F.f (-z) = (F.f z)⁻¹ := by
  apply mul_left_cancel (a := F.f z)
  rw [← F.plus, add_neg_cancel, F.zero, mul_inv_cancel]

def line (z : U) (n : ℕ) := (range (n + 1)).image fun i => i • z

theorem cap (g : Glide F) (J : Subgroup G) (z r : U) (w : List G)
    (central : ∀ x ∈ J, Commute x (F.f z))
    (sep : ∀ i j : U, ∀ a ∈ J, ∀ c ∈ J, F.f i * a ≠ F.f j * g.b * c)
    (good : PosWord (F.f z) w) (ok : ∀ x ∈ w, x ∈ J) (hn : w ≠ []) (e : w.prod = F.f r)
    (quad : let n := w.length + w.length
            let Y := line z n
            let s := n • z - r
            ∀ y ∈ g.next Y, ∃ t ∈ Y,
             InQuad y (g.s t + r + g.w + (g.u + g.u)) (g.s t + r + g.w + (-g.u + -g.u))
                      (g.s t + s + g.w + (g.u + g.u)) (g.s t + s + g.w + (-g.u + -g.u))) :
    ¬ UniqueProds G := by
  obtain ⟨A, B, a, p, q⟩ := symmetricBand central w good ok hn
  let n := w.length + w.length
  have h : (line z n).Nonempty :=
    ⟨_, mem_image_of_mem _ (mem_range.mpr (show 0 < n + 1 by omega))⟩
  refine g.finish (A := A) (B := B) ?_ ?_ ?_ h r (n • z - r) ?_ ?_ quad
  · exact fun i j _ ha _ hc => sep i j _ (a.left _ ha) _ (a.left _ hc)
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [F.scale]
    exact a.hit _ (Nat.lt_succ_iff.mp (mem_range.mp hi))
  · intro x hx y hy
    rcases a.guard _ hx _ hy with d | ⟨k, hk, f⟩
    · exact .inl d
    exact .inr ⟨_, mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk)),
      by rw [F.scale, f]⟩
  · rwa [← e]
  rw [sub_eq_add_neg, F.plus, F.scale, F.neg, ← e]
  exact q
end

end Geo
