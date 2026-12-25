module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Localization.FractionRing

/-! Descend from a field and an ambient group without losing any support. -/

@[expose] public section

namespace Cuts
open MonoidAlgebra

theorem descend {R G H : Type*} [CommRing R] [IsDomain R] [Group G] [Group H]
    (i : H →* G) (inj : Function.Injective i)
    (ambient : ∀ u v : MonoidAlgebra (FractionRing R) G, u*v = 1 → v*u = 1 →
      ∃ g c, u = single g c)
    (x y : MonoidAlgebra R H) (xy : x*y = 1) (yx : y*x = 1) :
    ∃ g c, IsUnit c ∧ x = single g c := by
  let j := algebraMap R (FractionRing R)
  let F := (mapDomainRingHom (FractionRing R) i).comp (mapRingHom H j)
  have coeffs (h : H) : (F x).coeff (i h) = j (x.coeff h) := by
    change Finsupp.mapDomain i (mapRingHom H j x).coeff (i h) = _
    rw [Finsupp.mapDomain_apply_of_injective inj,coeff_mapRingHom]
  obtain ⟨g,c,eq⟩ := ambient (F x) (F y) (by rw [←map_mul,xy,map_one])
    (by rw [←map_mul,yx,map_one])
  have at_g (h : H) (n : x.coeff h ≠ 0) : i h = g := by
    by_contra ne
    have e := coeffs h
    rw [eq,coeff_single,Finsupp.single_eq_of_ne ne] at e
    exact n (IsFractionRing.injective R (FractionRing R) (e.symm.trans (map_zero j).symm))
  have xn : x ≠ 0 := fun e => zero_ne_one (α:=MonoidAlgebra R H) (by rw [←xy,e,zero_mul])
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr
    (show x.coeff ≠ 0 from fun h => xn (coeff_injective (h.trans coeff_zero.symm)))
  have p := at_g a (Finsupp.mem_support_iff.mp ha)
  have ex : x = single a (x.coeff a) := by
    apply coeff_injective
    rw [coeff_single]
    ext h
    by_cases e : h = a
    · rw [e,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne e]
    by_contra n
    exact e (inj ((at_g _ n).trans p.symm))
  refine ⟨a,x.coeff a,isUnit_of_dvd_one ⟨y.coeff (a⁻¹*1),?_⟩,ex⟩
  have t := congrArg (fun z : MonoidAlgebra R H => z.coeff 1) xy.symm
  change (1 : MonoidAlgebra R H).coeff 1 = (x*y).coeff 1 at t
  rw [ex,coeff_single_mul_apply,one_def,coeff_single,Finsupp.single_eq_same] at t
  exact t
end Cuts
