module

public import Order.Gardam.Torsion
public import Order.Gardam.Words
public import Order.Gardam.Growth
public import Order.Gardam.Transfer

/-! The affine subgroup supplies every hypothesis of the unit theorem. -/

@[expose] public section

namespace Sol.Affine
open Cuts Equiv
noncomputable section

def Covered (g : Motion) := ∃ w, (model.code w).val = g

theorem Covered.shift {g : Motion} (h : Covered g) (v : L) : Covered (tr v * g) := by
  obtain ⟨⟨x,i⟩,rfl⟩ := h
  refine ⟨(v+x,i),?_⟩
  change (model.F.f (v+x) * model.lift i).val =
    (model.F.f v * (model.F.f x * model.lift i)).val
  rw [model.F.plus,mul_assoc]

theorem Covered.letter {g : Motion} (h : Covered g) (r : Bool) :
    Covered ((model.gen r).val * g) := by
  obtain ⟨⟨x,i⟩,rfl⟩ := h
  obtain ⟨v,e⟩ := model.append r i
  refine ⟨((side r).σ x+v,sign r-i),?_⟩
  change (model.F.f ((side r).σ x+v)*model.lift (sign r-i)).val =
    (model.gen r*(model.F.f x*model.lift i)).val
  rw [←mul_assoc,model.gen_act,mul_assoc,e,←mul_assoc,←model.F.plus]

theorem Covered.inverseLetter {g : Motion} (h : Covered g) (r : Bool) :
    Covered ((model.gen r).val⁻¹ * g) := by
  have he : (model.gen r)⁻¹ = model.F.f (-(side r).y) * model.gen r := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_assoc,model.square,←model.F.plus,neg_add_cancel,model.F.zero]
  rw [←Subgroup.coe_inv,he,Subgroup.coe_mul,mul_assoc]
  exact (h.letter r).shift _

theorem cover : Function.Surjective model.code := by
  have aux {g : Motion} (mem : g ∈ Γ) : Covered g := by
    apply Subgroup.closure_induction_left (p:=fun u _ => Covered u) _ _ _ mem
    · refine ⟨(0,0),?_⟩
      change (model.F.f 0 * model.lift 0).val = 1
      rw [model.F.zero,model.lift_zero,mul_one]
      rfl
    · intro x hx y _ hy
      rcases hx with (rfl|rfl)|⟨v,rfl⟩
      · exact hy.letter true
      · exact hy.letter false
      exact hy.shift _
    intro x hx y _ hy
    rcases hx with (rfl|rfl)|⟨v,rfl⟩
    · exact hy.inverseLetter true
    · exact hy.inverseLetter false
    have e : (tr v)⁻¹ = tr (-v) := by
      apply inv_eq_of_mul_eq_one_left
      apply Perm.ext
      intro x
      ext <;> simp [tr_apply]
    rw [e]
    exact hy.shift _
  intro x
  obtain ⟨w,eq⟩ := aux x.property
  exact ⟨w,Subtype.ext eq⟩

def coord : Coordinates Γ := model.coordinates cover

theorem separation {k : Type*} [Field k] :
    IsMulTorsionFree Γ ∧ ¬ UniqueProds Γ ∧
    ∀ u v : MonoidAlgebra k Γ, u * v = 1 → v * u = 1 →
      ∃ g c, u = MonoidAlgebra.single g c :=
  ⟨torsionFree, nonUP, fun _ _ h h' => coord.only_trivial axes h h'⟩

/-- This also excludes all subgroup constructions over a commutative domain. -/
theorem all_subgroups {H R : Type*} [Group H] [CommRing R] [IsDomain R]
    (i : H →* Γ) (inj : Function.Injective i) (x y : MonoidAlgebra R H)
    (h : x*y = 1) (h' : y*x = 1) :
    ∃ g c, IsUnit c ∧ x = MonoidAlgebra.single g c :=
  Cuts.descend i inj (separation (k:=FractionRing R)).2.2 x y h h'

theorem units {R : Type*} [CommRing R] [IsDomain R]
    (x y : MonoidAlgebra R Γ) (h : x*y = 1) (h' : y*x = 1) :
    ∃ g c, IsUnit c ∧ x = MonoidAlgebra.single g c :=
  all_subgroups (MonoidHom.id Γ) Function.injective_id x y h h'

end
end Sol.Affine
