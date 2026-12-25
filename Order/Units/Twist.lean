module

public import Order.Units.Powers

@[expose] public section
noncomputable section

namespace Inversion
open MonoidAlgebra
variable {R G : Type*} [Ring R] [Group G]
local notation "ι" => of R G

/-- A monomial with the specified trace is forced, including its coefficient. -/
theorem rigidity [Nontrivial R] {t g : G} (ht : t ≠ t⁻¹)
    {r : R} {v : MonoidAlgebra R G} (uv : single g r * v = 1)
    (tr : single g r + v = ι t + ι t⁻¹) :
    single g r = ι t ∨ single g r = ι t⁻¹ := by
  classical
  have nz : r ≠ 0 := by
    rintro rfl
    simp at uv
  have atTrace (a : G) (ha : a = t ∨ a = t⁻¹) (h : g ≠ a) :
      g * a = 1 ∧ r = 1 := by
    have hv : v.coeff a = 1 := by
      have q := congrArg (fun x : MonoidAlgebra R G => x.coeff a) tr
      rcases ha with rfl | rfl <;> simpa [of_apply, h, ht, Ne.symm ht, Ne.symm h] using q
    have q := congrArg (fun x : MonoidAlgebra R G => x.coeff (g * a)) uv
    simp only [coeff_single_mul_mul, hv, mul_one, one_def, coeff_single,
      Finsupp.single_apply] at q
    split at q
    · exact ⟨by symm; assumption, q⟩
    · exact (nz q).elim
  by_cases e : g = t
  · have h := atTrace t⁻¹ (.inr rfl) (e ▸ ht)
    exact .inl (by rw [e, h.2, of_apply])
  · obtain ⟨h, q⟩ := atTrace t (.inl rfl) e
    exact .inr (by rw [eq_inv_of_mul_eq_one_left h, q, of_apply])

/-- A conjugate with cancelled denominator. Works in rings where a one-sided
inverse need not be a two-sided inverse. -/
theorem conjugate [Nontrivial R] {t : G} (ht : InfinitePowers t)
    {X Y H N : MonoidAlgebra R G}
    (xy : X * Y = N) (yx : Y * X = N) (hn : H * N = ι t - ι t⁻¹)
    (nh : N * H = ι t - ι t⁻¹) (s : Split (ι t) (ι t⁻¹) X)
    (pos : ¬Commute X (ι t)) (neg : ¬SemiconjBy X (ι t) (ι t⁻¹)) :
    TraceUnit R t := by
  have reg : IsRightRegular X := by
    have q := (gapReg R ht).right
    rw [← nh, ← xy] at q
    exact q.of_mul.of_mul
  obtain ⟨e, o, dec, he, hf, ho, hp⟩ := s
  let D := o * H * Y
  let u := ι t + D
  let v := ι t⁻¹ - D
  have key : D * X = X * ι t - ι t * X := by
    unfold D
    rw [mul_assoc _ Y, yx, mul_assoc, hn, dec, add_mul, mul_add, mul_sub, he.eq, hp.eq]
    abel
  have key' : D * X = ι t⁻¹ * X - X * ι t⁻¹ := by
    rw [key, dec, add_mul, add_mul, mul_add, mul_add, he.eq, hf.eq, ho.eq, hp.eq]
    abel
  have hu : u * X = X * ι t := by unfold u; rw [add_mul, key]; abel
  have hv : v * X = X * ι t⁻¹ := by unfold v; rw [sub_mul, key']; abel
  have uv : u * v = 1 := by
    apply reg
    change u * v * X = 1 * X
    rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, mul_one, one_mul]
  have vu : v * u = 1 := by
    apply reg
    change v * u * X = 1 * X
    rw [mul_assoc, hu, ← mul_assoc, hv, mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, mul_one, one_mul]
  have tr : u + v = ι t + ι t⁻¹ := by unfold u v; abel
  refine ⟨u, v, uv, vu, tr, ?_⟩
  intro g r h
  rw [h] at uv tr hu
  rcases rigidity ht.ne_inv uv tr with q | q
  · rw [q] at hu
    exact pos hu.symm
  · rw [q] at hu
    exact neg hu.symm

end Inversion
end
