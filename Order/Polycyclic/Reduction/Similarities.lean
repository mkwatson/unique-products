module
public import Order.Polycyclic.Reduction.Quotient
public import Order.Polycyclic.Reduction.Polar

/-! Lift the plane linearly, with equivariance required only modulo B. -/
@[expose] public section
namespace Poly.Grid
open Plane
variable {G P : Type} [Group G] {H N : Subgroup G} [N.Normal] [Fintype P]

theorem blocks [H.FiniteIndex] (pc : Polycyclic H) (cut : Cut H N) (idx : Persistent N)
    (D : Grid N P) : HasBlocks D := by
  intro B st pr
  obtain ⟨K,nk,fk,f,nf,c,nc,eq⟩ := D.plane st pc cut idx pr
  obtain ⟨s,hs⟩ := B.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.mkQ_surjective)
  let j := (s.comp (f.comp coord.toLinearEquiv.toLinearMap)).toContinuousLinearMap
  have val (z : R2) : B.mkQ (j z) = f (coord z) := LinearMap.congr_fun hs (f (coord z))
  have action (k : K) (z : R2) :
      D.act k (j z) - rate c k • j (Plane.turns c k z) ∈ B := by
    apply (Submodule.Quotient.eq B).mp
    change B.mkQ _ = B.mkQ _
    rw [← D.acts st,val,eq,polar,map_smul,map_smul,val]
  let b : Block D K B (Fin 2) := ⟨j,rate c,positive c,Plane.turns c,free c nc,action⟩
  have ex : ∃ z : ℂ, f z ≠ 0 := by
    by_contra! zero
    exact nf (LinearMap.ext zero)
  obtain ⟨z,hz⟩ := ex
  refine ⟨K,nk,fk,Fin 2,inferInstance,b,coord.symm z,fun h => hz ?_⟩
  have e : B.mkQ (j (coord.symm z)) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr h
  rwa [val,LinearIsometryEquiv.apply_symm_apply] at e

end Poly.Grid
