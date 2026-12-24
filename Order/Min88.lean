module

public import Order.Carat

@[expose] public section

namespace Carat
open Fibres Odd Finset
noncomputable section

/-- The two lifted reflections together with the full translation lattice. -/
def gen : Set Gamma := insert (sectionOf a) (insert (sectionOf b) (Set.range tr))

/-- The two displayed generators and the full translation lattice
generate all the points in the residue model. -/
theorem generated : Subgroup.closure gen = ⊤ := by
  let K := Subgroup.closure gen
  have ma : sectionOf a ∈ K := Subgroup.subset_closure (by simp [gen])
  have mb : sectionOf b ∈ K := Subgroup.subset_closure (by simp [gen])
  have mat (v) : tr v ∈ K := Subgroup.subset_closure (by simp [gen])
  have lift (h : H) : ∃ y ∈ K, π y = h := by
    have mr : sectionOf a * sectionOf b ∈ K := K.mul_mem ma mb
    refine ⟨(sectionOf a * sectionOf b) ^ h.i.val * (if h.j then sectionOf a else 1),
      K.mul_mem (K.pow_mem mr _) (by split; exact ma; exact K.one_mem), ?_⟩
    rw [map_mul, map_pow, map_mul, apply_ite π, map_one]
    exact (by decide +kernel : ∀ h : H, (a * b) ^ h.i.val * (if h.j then a else 1) = h) h
  apply top_unique
  intro x _
  obtain ⟨y, hy, e⟩ := lift x.h
  have l : sectionOf x.h ∈ K := by
    change y.h = x.h at e
    rw [← e]
    exact (K.mul_mem_cancel_left (mat (coord y))).mp (by rw [normal]; exact hy)
  exact normal x ▸ K.mul_mem (mat (coord x)) l

theorem generators :
    (sectionOf a).z = ![0, 0, 2, 1, 0] ∧ (sectionOf b).z = ![2, 0, 0, 0, 2] ∧
    ∀ x : V, R a x = ![x 1, x 0, x 2, -x 3, -x 4] ∧
      R b x = ![x 0, -x 1, -x 2, -x 3, x 4] := by
  refine ⟨funext (by decide +kernel), funext (by decide +kernel), fun x => ⟨?_, ?_⟩⟩ <;>
    funext i <;> fin_cases i <;>
    norm_num [R, a, b, sign, src, Fin.sub_def, Fin.add_def]

/-- Select a reflecting generator by a Boolean index. -/
def reflect (u : Bool) := if u then b else a

/-- The test vector paired with the chosen reflection. -/
def rayVec (u : Bool) : V := if u then ![0, 0, 1, 0, 0] else ![1, 0, 0, 1, 1]

theorem max_ray (p : V) : ∃ t, size p ≤ dot p (C.ray reflect rayVec t) := by
  by_contra! low
  have e (u) (h) (x y z w t : ℤ)
      (val : ∀ i, (R (h : H)⁻¹ (rayVec u) - R (reflect u * h)⁻¹ (rayVec u)) i =
        ![x, y, z, w, t] i) :
      p 0 * x + p 1 * y + p 2 * z + p 3 * w + p 4 * t < size p := by
    have q := low (u, h)
    simp only [Chart.ray, turn, funext val, dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Fin.sum_univ_succ] at q
    simpa [add_assoc] using q
  have h0 := e false ⟨0, false⟩ 1 (-1) 0 2 2 (by decide +kernel)
  have h1 := e false ⟨0, true⟩ (-1) 1 0 (-2) (-2) (by decide +kernel)
  have h2 := e false ⟨1, false⟩ (-1) (-1) 0 2 (-2) (by decide +kernel)
  have h3 := e false ⟨1, true⟩ (-1) (-1) 0 (-2) 2 (by decide +kernel)
  have h4 := e false ⟨2, false⟩ (-1) 1 0 2 2 (by decide +kernel)
  have h5 := e false ⟨2, true⟩ 1 (-1) 0 (-2) (-2) (by decide +kernel)
  have h6 := e false ⟨3, false⟩ 1 1 0 2 (-2) (by decide +kernel)
  have h7 := e false ⟨3, true⟩ 1 1 0 (-2) 2 (by decide +kernel)
  have h8 := e true ⟨0, false⟩ 0 0 2 0 0 (by decide +kernel)
  have h9 := e true ⟨1, false⟩ 0 0 (-2) 0 0 (by decide +kernel)
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |p i|)
  have small : ∀ i : Fin 5, |p i| < size p := by
    intro j
    fin_cases j <;> norm_num <;> rw [abs_lt] <;> constructor <;> linarith only
      [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact (small i).ne hi.symm

theorem witness :
    ∃ X Y : Finset Gamma, X.Nonempty ∧ Y.Nonempty ∧ X.card ≤ 32 ∧
      ∀ x ∈ X, ∀ y ∈ Y, ¬UniqueMul X Y x y := by
  have t := C.witness reflect rayVec 1 (by decide +kernel) max_ray
  rwa [show Fintype.card H * (1 + 1) ^ Fintype.card Bool = 32 by decide +kernel] at t

theorem no_unique : ¬UniqueProds Gamma := by
  obtain ⟨_, _, u, v, _, bad⟩ := witness
  intro up
  obtain ⟨x, hx, y, hy, one⟩ := up.uniqueMul_of_nonempty u v
  exact bad x hx y hy one

end

end Carat
