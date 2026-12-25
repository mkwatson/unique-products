module

public import Order.Manifold.Blocks

/-! Gluing two pieces with opposite boundary words. -/

@[expose] public section

namespace Geo
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U]

def Mark (F : Chart U G) (w : List G) (s : U) : Prop :=
  ∃ v : List G, v.Sublist w ∧ v ≠ [] ∧ v.prod = F.f s

/-- The first side supplies a word with several marked subwords. The
second side needs just one word with value opposite the distinguished mark. -/
theorem splice (F : Chart U G) (I J : Subgroup G) (v z r : U) (w u : List G)
    (cv : ∀ x ∈ I, Commute x (F.f v)) (cz : ∀ x ∈ J, Commute x (F.f z))
    (inf : Function.Injective (fun i : ℕ => (F.f v) ^ i))
    (a : PosWord (F.f v) w) (ai : ∀ x ∈ w, x ∈ I)
    (a₀ : w ≠ []) (ar : Mark F w r)
    (b : PosWord (F.f z) u) (bj : ∀ x ∈ u, x ∈ J)
    (b₀ : u ≠ []) (br : u.prod = F.f (-r))
    (L : List U) (ok : ∀ s ∈ L, Mark F w s)
    (m : ℕ) (eq : (6 * w.length) • v + L.sum = m • z) : ¬ UniqueProds G := by
  obtain ⟨A, B, ab, _, _, p⟩ := wide cv w a ai
  have aw := List.length_pos_of_ne_nil a₀
  have bu := List.length_pos_of_ne_nil b₀
  have e := trim (R := Mark F w) F v ab (by omega) inf (by
    intro s hs
    obtain ⟨l, sl, ne, h⟩ := hs
    obtain ⟨lo, hi⟩ := p l sl ne
    rw [h] at lo hi
    rw [sub_eq_add_neg, F.plus, F.scale, F.neg]
    exact ⟨lo, hi⟩)
  rw [show w.length + w.length + (w.length + w.length) + (w.length + w.length) =
      6 * w.length by omega] at e
  obtain ⟨C, D, cd, hc, hd, q⟩ := wide cz u b bj
  obtain ⟨lo, hi⟩ := q u (List.Sublist.refl _) b₀
  rw [br] at lo hi
  apply glue e ar L ok eq cd cz (by omega) _ lo
  · rw [F.plus, F.scale]
    rwa [F.neg, inv_inv] at hi
  refine ⟨_, hc, _, hd, (pow_add _ _ _).symm, ?_⟩
  apply Commute.pow_left
  show F.f z * F.f r = F.f r * F.f z
  rw [← F.plus, ← F.plus, add_comm]

/-- The unimodular family with opposite section coordinates and
a second fibre v + k • r. -/
theorem twoDisks (F : Chart U G) (I J : Subgroup G) (v r : U) (k : ℕ)
    (w u : List G) (cv : ∀ x ∈ I, Commute x (F.f v))
    (cz : ∀ x ∈ J, Commute x (F.f (v + k • r)))
    (inf : Function.Injective (fun i : ℕ => (F.f v) ^ i))
    (a : PosWord (F.f v) w) (ai : ∀ x ∈ w, x ∈ I)
    (a₀ : w ≠ []) (ar : w.prod = F.f r)
    (b : PosWord (F.f (v + k • r)) u) (bj : ∀ x ∈ u, x ∈ J)
    (b₀ : u ≠ []) (br : u.prod = F.f (-r)) : ¬ UniqueProds G := by
  have mark : Mark F w r := ⟨w, List.Sublist.refl _, a₀, ar⟩
  refine splice F I J v (v + k • r) r w u cv cz inf a ai a₀ mark b bj b₀ br
    (List.replicate (6 * w.length * k) r) ?_ (6 * w.length) ?_
  · intro s hs
    rw [(List.mem_replicate.mp hs).2]
    exact mark
  rw [List.sum_replicate, nsmul_add, ← mul_nsmul, Nat.mul_comm k (6 * w.length)]
end

end Geo
