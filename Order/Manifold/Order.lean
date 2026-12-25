module

public import Order.Manifold.Roots

/-! Under unique products, positive words in roots define a bi-invariant partial order. -/

@[expose] public section

namespace Geo
variable {G : Type*} [Group G] {h x y z a b : G}

def Center (h : G) := ∀ x, Commute x h
def Below (h x y : G) := ∃ w : List G, PosWord h w ∧ x * w.prod = y

namespace Below
theorem refl (h x : G) : Below h x x := ⟨[], by simp [PosWord]⟩
theorem of_eq (h : G) (e : x = y) : Below h x y := e ▸ refl ..
theorem trans (p : Below h x y) (q : Below h y z) : Below h x z := by
  obtain ⟨w, hw, rfl⟩ := p
  obtain ⟨v, hv, rfl⟩ := q
  refine ⟨w ++ v, ?_, by rw [List.prod_append, mul_assoc]⟩
  intro s hs
  exact (List.mem_append.mp hs).elim (hw s) (hv s)
theorem left (p : Below h x y) (a : G) : Below h (a * x) (a * y) := by
  obtain ⟨w, hw, rfl⟩ := p
  exact ⟨w, hw, mul_assoc ..⟩

theorem right (p : Below h x y) (ch : Center h) (a : G) : Below h (x * a) (y * a) := by
  obtain ⟨w, hw, rfl⟩ := p
  let f : G →* G := MulAut.conj a⁻¹ |>.toMonoidHom
  refine ⟨w.map f, ?_, ?_⟩
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
    obtain ⟨ne, i, e⟩ := hw z hz
    refine ⟨?_, i, ?_⟩
    · intro h1
      exact ne ((MulAut.conj a⁻¹).injective
        (h1.trans (map_one (MulAut.conj a⁻¹)).symm))
    rw [← map_pow, e]
    change a⁻¹ * h * (a⁻¹)⁻¹ = h
    rw [(ch _).eq, mul_inv_cancel_right]
  rw [← map_list_prod]
  change x * a * (a⁻¹ * w.prod * (a⁻¹)⁻¹) = x * w.prod * a
  group

theorem mul (p : Below h x y) (ch : Center h) (q : Below h a b) :
    Below h (x * a) (y * b) := (p.right ch a).trans (q.left y)

theorem pow (p : Below h x y) (ch : Center h) (n : ℕ) :
    Below h (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact refl ..
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ch p

theorem inv (p : Below h x y) (ch : Center h) : Below h y⁻¹ x⁻¹ := by
  simpa [mul_assoc] using (p.left x⁻¹).right ch y⁻¹

theorem anti (p : Below h x y) (q : Below h y x) (ch : Center h)
    (up : UniqueProds G) : x = y := by
  obtain ⟨w, hw, rfl⟩ := p
  obtain ⟨v, hv, e⟩ := q
  by_cases hn : w = []
  · simp [hn]
  have good : PosWord h (w ++ v) := by
    intro s hs
    exact (List.mem_append.mp hs).elim (hw s) (hv s)
  have eq : (w ++ v).prod = 1 := by
    rw [List.prod_append]
    exact mul_left_cancel (a := x) (by rw [← mul_assoc, e, mul_one])
  exact (closed ch _ good (by simp [hn]) eq up).elim

theorem of_root (r : Root h x) : Below h 1 x := ⟨[x], by simpa [PosWord]⟩

theorem nonempty (ch : Center h) (up : UniqueProds G) (w : List G)
    (good : PosWord h w) (hn : w ≠ []) : ¬ Below h w.prod 1 := by
  intro q
  have p : Below h 1 w.prod := ⟨w, good, one_mul _⟩
  exact closed ch _ good hn (q.anti p ch up) up

theorem exchange (p : Below h (y * x) (x * y)) (ch : Center h) (up : UniqueProds G)
    (m : ℕ) (cm : Commute y (x ^ (m + 1))) : y * x = x * y := by
  have hpow (n : ℕ) : Below h (y * x ^ n) (x ^ n * y) := by
    induction n with
    | zero => simp only [pow_zero, mul_one, one_mul]; exact refl ..
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, mul_assoc (x) (x ^ n)]
      exact (p.right ch (x ^ n)).trans (by rw [mul_assoc]; exact ih.left _)
  have eq := (p.right ch (x ^ m)).anti (by
    rw [mul_assoc x, mul_assoc y, ← pow_succ', cm.eq, pow_succ' x m, mul_assoc]
    exact (hpow m).left _) ch up
  exact mul_right_cancel eq

end Below

end Geo
