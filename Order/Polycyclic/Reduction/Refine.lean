module
public import Order.Polycyclic.Reduction.Cover

/-! Minimize a lower central term up to finite index, allowing the
finite-index group to vary. This preserves the index condition under
every further normal finite-index restriction. -/
@[expose] public section
namespace Poly
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type} [Group G]

def Persistent (N : Subgroup G) : Prop :=
  ∀ K : Subgroup G, K.Normal → K.FiniteIndex → (⁅K,N⁆).IsFiniteRelIndex N

theorem minimal_term (P : Subgroup G) [P.Normal] [P.FiniteIndex] (pc : Polycyclic P) :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ H ≤ P ∧ ∃ n : ℕ, 1 ≤ n ∧
      Persistent (H.lowerCentralSeries n) := by
  let Q (A : Subgroup P) := ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ K ≤ P ∧
    ∃ n : ℕ, 1 ≤ n ∧ K.lowerCentralSeries n = A.map P.subtype
  have test (K : Subgroup G) [K.Normal] [K.FiniteIndex] (le : K ≤ P) (n : ℕ) (pn : 1 ≤ n) :
      Q ((K.lowerCentralSeries n).subgroupOf P) :=
    ⟨K,inferInstance,inferInstance,le,n,pn,by
      rw [subgroupOf_map_subtype,inf_eq_left.mpr ((lowerCentralSeries_le_self _ _).trans le)]⟩
  obtain ⟨A,na,⟨H,nh,fh,sub,n,pn,eq⟩,min⟩ := pc.minimal Q
    ⟨_,inferInstance,test P le_rfl 1 le_rfl⟩
  refine ⟨H,nh,fh,sub,n,pn,fun K nk fk => ?_⟩
  let L := K ⊓ H
  let E := L.lowerCentralSeries (n+1)
  have lp : L ≤ P := inf_le_right.trans sub
  have e : (E.subgroupOf P).map P.subtype = E := by
    rw [subgroupOf_map_subtype,inf_eq_left.mpr ((lowerCentralSeries_le_self _ _).trans lp)]
  have sub' : E ≤ ⁅K,H.lowerCentralSeries n⁆ := by
    unfold E
    rw [lowerCentralSeries_succ,commutator_comm]
    exact commutator_mono inf_le_left (lowerCentralSeries_mono n inf_le_right)
  have inc : E.subgroupOf P ≤ A := by
    rw [← map_le_map_iff_of_injective P.subtype_injective,e,← eq]
    exact sub'.trans (commutator_le_right _ _)
  have fin := min _ inferInstance (test L lp (n+1) (Nat.succ_pos n)) inc
  rw [← relIndex_map_map_of_injective _ _ P.subtype_injective,e,← eq] at fin
  exact ⟨fun h => fin (relIndex_eq_zero_of_le_left sub' h)⟩

theorem refined_cut [IsMulTorsionFree G] (vp : VirtuallyPolycyclic G) :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ Polycyclic H ∧
      ∃ N : Subgroup G, ∃ _ : N.Normal, Cut H N ∧ Persistent N := by
  obtain ⟨P,np,fp,pc,der⟩ := derived_cover G vp
  obtain ⟨H,nh,fh,sub,n,pn,idx⟩ := minimal_term P pc
  let N := H.lowerCentralSeries n
  have le : N ≤ H := lowerCentralSeries_le_self _ _
  have pcH := pc.pull (inclusion sub) (inclusion_injective _)
  have pcN := pcH.pull (inclusion le) (inclusion_injective _)
  refine ⟨H,nh,fh,pcH,N,inferInstance,⟨le,idx H nh fh,?_,pcN.fg,?_⟩,idx⟩
  · have s : N ≤ P.lowerCentralSeries 1 :=
      (lowerCentralSeries_mono n sub).trans (P.lowerCentralSeries_antitone pn)
    rw [← top_subtype_lowerCentralSeries,top_lowerCentralSeries_one] at s
    have := Group.nilpotent_of_mulEquiv (equivMapOfInjective (commutator P) _ P.subtype_injective)
    exact nil_subgroup s
  · apply (isNilpotent_iff_lowerCentralSeries _).mpr
    refine ⟨n,?_⟩
    rw [← map_lowerCentralSeries,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

end Poly
