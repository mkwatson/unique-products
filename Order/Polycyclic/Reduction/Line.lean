module
public import Order.Polycyclic.Reduction.Scalar

/-! The virtual invariant line for polycyclic linear actions. -/
@[expose] public section
namespace Poly.Linear
open Subgroup
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Rep G V) {K : Subgroup G} {W : Submodule ℂ V}

def restrict (hw : Stable ρ K W) : Rep K W where
  toFun k := (ρ k.val).restrict (hw k.val k.property)
  map_one' := by ext v; exact identity ρ _
  map_mul' x y := by ext v; exact comp ρ _ _ _

theorem virtual_eigen [FiniteDimensional ℂ V] [Nontrivial V] (pc : Polycyclic G) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∃ v : V, v ≠ 0 ∧ ∃ χ : K →* ℂ,
      ∀ k : K, ρ k.val v = χ k • v := by
  obtain ⟨K,W,fk,nw,hw,m⟩ := minimal ρ (fun U => U.FiniteIndex) inferInstance
  have := Submodule.nontrivial_iff_ne_bot.mpr nw
  have str : Strong (restrict ρ hw) := by
    intro J fj U ne su
    have eq : U.map W.subtype = W := by
      apply m _ _ (index_inside K J) _ _ (Submodule.map_subtype_le _ _)
      · have := Submodule.nontrivial_iff_ne_bot.mpr ne
        obtain ⟨v,nv⟩ := exists_ne (0 : U)
        intro e
        have mem : v.val.val ∈ U.map W.subtype := ⟨_,v.property,rfl⟩
        rw [e,Submodule.mem_bot] at mem
        exact nv (Subtype.ext (Subtype.ext mem))
      · rintro _ ⟨k,hk,rfl⟩ _ ⟨v,hv,rfl⟩
        exact ⟨_,su _ hk _ hv,rfl⟩
    apply Submodule.eq_top_iff'.mpr
    intro v
    have h : v.val ∈ U.map W.subtype := by rw [eq]; exact v.property
    obtain ⟨w,hw,e⟩ := h
    exact (show w = v from Subtype.ext e) ▸ hw
  obtain ⟨v,nv⟩ := exists_ne (0 : W)
  have line (k : K) : ∃ c : ℂ, ρ k.val v.val = c • v.val := by
    obtain ⟨c,hc⟩ := strong_scalar (pc.pull K.subtype K.subtype_injective) str k
    exact ⟨c,congrArg Subtype.val (LinearMap.congr_fun hc v)⟩
  have ne : v.val ≠ 0 := fun e => nv (Subtype.ext e)
  exact ⟨K,fk,v.val,ne,character (ρ.comp K.subtype) ne line⟩

end Poly.Linear
