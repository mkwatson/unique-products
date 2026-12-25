module

public import Order.Gardam.Peel

/-! Reversing one step of the factorization. The last lemma reduces the
unit theorem to confinement in one coset of the lattice. -/

@[expose] public section

noncomputable section
namespace Cuts
variable {k S : Type*} [Field k] [Ring S] (T : Table k S)

namespace Table
variable {T} {u : S} {r : Bool} {f g : Poly k}

theorem pure (thin : T.Thin u) (r : Bool) (g : Poly k) : T.Thin (T.block r 0 g * u) := by
  obtain ⟨i,h⟩ := thin
  refine ⟨sign r - i,?_⟩
  intro j hj
  by_contra ne
  have nil : T.cf u (sign r-j) = 0 := by
    by_contra n
    have := h _ n
    omega
  apply hj
  by_cases l : sign r*j ≤ 0
  · rw [(T.pair r 0 g u j l).1,nil]
    simp [Axis.flip]
  have le : sign r*(sign r-j) ≤ 0 := by cases r <;> simp [sign] at l ⊢ <;> omega
  have e := (T.pair r 0 g u _ le).2
  rw [sub_sub_cancel] at e
  rw [e,nil]
  simp [Axis.flip]

theorem rebuild (T : Table k S) (u : S) (r : Bool) (f g : Poly k) :
    T.block r f g * T.remove r f g u = T.scalar ((T.axis r).delta f g) * u := by
  rw [remove,←mul_assoc,T.adj]

theorem liftThin {d : Poly k} (hd : d ≠ 0) (h : T.Thin (T.scalar d * u)) : T.Thin u := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun j hj => hi _ ?_⟩
  unfold At
  rw [T.scalar_cf]
  exact mul_ne_zero hd hj
end Table

open AddMonoidAlgebra

theorem single_of_unit {f : Poly k} (hf : IsUnit f) :
    ∃ x c, f = AddMonoidAlgebra.single x c := by
  obtain ⟨x,hx⟩ := supp hf.ne_zero
  have q (p : Line) {y} (hy : y ∈ f.coeff.support) : p y = p x := by
    have a := spread p hy hx
    have b := spread p hx hy
    have c := width_unit p hf
    omega
  refine ⟨x,f.coeff x,?_⟩
  apply coeff_injective
  rw [coeff_single]
  ext y
  by_cases h : y = x
  · subst y
    simp
  rw [Finsupp.single_eq_of_ne h]
  apply Finsupp.notMem_support_iff.mp
  intro hy
  apply h
  exact Prod.ext (q (AddMonoidHom.fst ℤ ℤ) hy) (q (AddMonoidHom.snd ℤ ℤ) hy)

/-- The coordinate bijection is (v,i) ↦ v times the reduced lift at i.
For a single coset on the left the coefficient of the identity coset
is a multiple of its sole Laurent coefficient. -/
structure Lifts {G : Type*} [Group G] (M : Table k (MonoidAlgebra k G)) where
  pos : (L × ℤ) ≃ G
  coeff : ∀ u v i, (M.cf u i).coeff v = u.coeff (pos (v,i))
  origin : M.cf 1 0 = 1
  divides : ∀ u i, (∀ j, M.At u j → j = i) → ∀ v, M.cf u i ∣ M.cf (u*v) 0

theorem trivial {G : Type*} [Group G] {M : Table k (MonoidAlgebra k G)}
    (B : Lifts M) {u v : MonoidAlgebra k G} (sm : M.Thin u) (h : u*v = 1) :
    ∃ g c, u = MonoidAlgebra.single g c := by
  obtain ⟨i,q⟩ := sm
  have div := B.divides u i q v
  rw [h,B.origin] at div
  obtain ⟨x,c,e⟩ := single_of_unit (isUnit_of_dvd_one div)
  refine ⟨B.pos (x,i),c,?_⟩
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_single]
  ext z
  obtain ⟨⟨w,j⟩,rfl⟩ := B.pos.surjective z
  rw [← B.coeff]
  by_cases eq : j = i
  · subst j
    rw [e,coeff_single]
    by_cases ew : w = x
    · subst w; simp
    have sep : B.pos (w,i) ≠ B.pos (x,i) :=
      fun s => ew (congrArg Prod.fst (B.pos.injective s))
    rw [Finsupp.single_eq_of_ne ew,Finsupp.single_eq_of_ne sep]
  have nz : B.pos (w,j) ≠ B.pos (x,i) := fun s => eq (congrArg Prod.snd (B.pos.injective s))
  have z : M.cf u j = 0 := by
    by_contra n
    exact eq (q _ n)
  simp [z,Finsupp.single_eq_of_ne nz]

end Cuts
