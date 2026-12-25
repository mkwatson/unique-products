module

public import Order.Weeks.Checks

/-!

The signed table annihilates all cochains of the form f(a) + g(b) - h(ab).
No nonzero multiple of a coordinate is a coboundary. In particular a unique
product is impossible because its coordinate is itself a product cochain.
-/

@[expose] public section

namespace Weeks
open Classical

noncomputable def A := support rows left
noncomputable def B := support cols right

theorem rows_nodup : (rows.map left).Nodup := by
  apply List.Nodup.of_map (fun x => triple (ρ x))
  rw [List.map_map]
  simpa only [Function.comp_def, left, key_spec] using distinctA

theorem cols_nodup : (cols.map right).Nodup := by
  apply List.Nodup.of_map (fun x => triple (ρ x))
  rw [List.map_map]
  simpa only [Function.comp_def, right, key_spec] using distinctB

theorem cardA : A.card = 24 := by
  rw [A, support, List.toFinset_card_of_nodup rows_nodup, List.length_map, lengthA]

theorem cardB : B.card = 55 := by
  rw [B, support, List.toFinset_card_of_nodup cols_nodup, List.length_map, lengthB]

def ball (d : ℕ) : Set W := {x | ∃ w : Word, w.length ≤ d ∧ val w = x}

theorem location : (↑A : Set W) ⊆ ball 6 ∧ (↑B : Set W) ⊆ ball 6 := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ :=
      List.mem_map.mp (List.mem_toFinset.mp (show x ∈ support rows left from hx))
    exact ⟨i.1, of_decide_eq_true (List.all_eq_true.mp radiusA i hi), rfl⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_map.mp (List.mem_toFinset.mp (show x ∈ support cols right from hx))
    exact ⟨j.1, of_decide_eq_true (List.all_eq_true.mp radiusB j hj), rfl⟩

theorem decoded (p : Cell) (hp : p ∈ cells) :
    decode (target p) = left p.1 * right p.2 :=
  (cert_spec (x := p.1.1) (y := p.2.1) (z := (entry p).target) (p := (entry p).script)
    (List.all_eq_true.mp rewrites p hp)).symm

/-- Evaluation of the integral two-cycle on an arbitrary two-cochain. -/
noncomputable def pair (F : W → W → ℤ) : ℤ :=
  (cells.map fun p => weight p * F (left p.1) (right p.2)).sum

theorem cycle (f g h : W → ℤ) :
    pair (fun a b => f a + g b - h (a * b)) = 0 := by
  have hr : (cells.map fun p => weight p * f (left p.1)).sum = 0 :=
    annihilates rowSums (f ∘ decode)
  have hc : (cells.map fun p => weight p * g (right p.2)).sum = 0 :=
    (swap_sum rows cols (fun p => weight p * g (right p.2))).trans
      (annihilates colSums (g ∘ decode))
  have ht : (cells.map fun p => weight p * h (left p.1 * right p.2)).sum = 0 := by
    refine Eq.trans ?_ (annihilates fibreSums (h ∘ decode))
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply, decoded p hp]
  unfold pair
  rw [linear cells weight (fun p => f (left p.1)) (fun p => g (right p.2))
    (fun p => h (left p.1 * right p.2)), hr, hc, ht]
  rfl

/-- All coordinates have infinite order in the integral tagged collision quotient. -/
theorem detect (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) (m : ℤ)
    (f g h : W → ℤ) (eq : ∀ a ∈ A, ∀ b ∈ B,
      f a + g b - h (a * b) = if a = x ∧ b = y then m else 0) : m = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show x ∈ support rows left from hx))
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (show y ∈ support cols right from hy))
  let k : Cell → W × W := fun p => (left p.1, right p.2)
  have nd : (cells.map k).Nodup := by
    unfold cells k
    rw [product_map]
    exact rows_nodup.product cols_nodup
  have mem : (i, j) ∈ cells := List.mem_product.mpr ⟨hi, hj⟩
  have nz : weight (i, j) ≠ 0 := of_decide_eq_true (List.all_eq_true.mp positiveSupport _ mem)
  have scale (T : List ℤ) : T.sum * m = (T.map (fun t => t * m)).sum := by
    induction T with
    | nil => simp
    | cons t T ih => simp only [List.sum_cons, List.map_cons, add_mul, ih]
  have hz : weight (i, j) * m = 0 := by
    rw [← diagonal cells k weight nd (i, j) mem, scale]
    refine Eq.trans ?_ (cycle f g h)
    unfold pair
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    obtain ⟨ha, hb⟩ := List.mem_product.mp hp
    have h₁ : left p.1 ∈ A := List.mem_toFinset.mpr (List.mem_map_of_mem ha)
    have h₂ : right p.2 ∈ B := List.mem_toFinset.mpr (List.mem_map_of_mem hb)
    simp only [Function.comp_apply, eq _ h₁ _ h₂, k, Prod.mk.injEq]
    split <;> simp
  exact (mul_eq_zero.mp hz).resolve_left nz

theorem noUnique (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) : ¬ UniqueMul A B x y := by
  intro u
  have hh : (1 : ℤ) = 0 := by
    apply detect x hx y hy 1 (fun _ => 0) (fun _ => 0) (fun t => if t = x * y then - 1 else 0)
    intro a ha b hb
    by_cases ht : a * b = x * y
    · have e := u ha hb ht
      simp [e.1, e.2]
    · have hn : ¬(a = x ∧ b = y) := by rintro ⟨rfl, rfl⟩; exact ht rfl
      simp [ht, hn]
  exact one_ne_zero hh

theorem nonUP : ¬ UniqueProds W := by
  intro up
  have hA : A.Nonempty := Finset.card_pos.mp (by rw [cardA]; decide)
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [cardB]; decide)
  obtain ⟨x, hx, y, hy, u⟩ := up.uniqueMul_of_nonempty hA hB
  exact noUnique x hx y hy u

end Weeks
