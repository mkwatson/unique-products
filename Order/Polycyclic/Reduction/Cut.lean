module
public import Order.Polycyclic.Reduction.Nil

/-! Given a polycyclic cover with nilpotent commutator, choose an actual
ambient lower-central term. Work directly in G, avoiding isomorphisms
between the abstract quotient of H and its image in G/N. -/
@[expose] public section
namespace Poly
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type} [Group G] {H N : Subgroup G}

theorem fixed_zero [N.Normal] (index : (⁅H,N⁆).IsFiniteRelIndex N)
    {V : Type} [AddCommGroup V] [IsAddTorsionFree V] (f : N → V)
    (add : ∀ x y, f (x*y) = f x + f y)
    (fix : ∀ h ∈ H, ∀ x, f (rotate N h x) = f x) (a : N) : f a = 0 := by
  let φ : N →* Multiplicative V := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a))
    (fun a b => congrArg Multiplicative.ofAdd (add a b))
  have sub : ⁅H,N⁆ ≤ φ.ker.map N.subtype := by
    apply commutator_le.mpr
    intro h hh x hx
    let b : N := ⟨x,hx⟩
    have e : φ (rotate N h b) = φ b := congrArg Multiplicative.ofAdd (fix _ hh _)
    refine ⟨rotate N h b * b⁻¹,?_,rfl⟩
    change φ (rotate N h b * b⁻¹) = 1
    rw [map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨n,pn,_,hn⟩ := exists_pow_mem_of_relIndex_ne_zero index.relIndex_ne_zero a.property
  obtain ⟨b,hb,e⟩ := sub hn.1
  have m : b = a ^ n := Subtype.ext e
  change φ b = 1 at hb
  rw [m,map_pow,pow_eq_one_iff_left pn.ne'] at hb
  exact Multiplicative.ofAdd.injective hb

structure Cut (H N : Subgroup G) [N.Normal] : Prop where
  le : N ≤ H
  index : (⁅H,N⁆).IsFiniteRelIndex N
  nil : Group.IsNilpotent N
  fg : Group.FG N
  quotient : Group.IsNilpotent (H.map (QuotientGroup.mk' N))

theorem choose_cut [H.Normal] (pc : Polycyclic H) (derived : Group.IsNilpotent (commutator H)) :
    ∃ N : Subgroup G, ∃ _ : N.Normal, Cut H N := by
  obtain ⟨n,pn,hn⟩ := pc.central_step
  let N := H.lowerCentralSeries n
  have le : N ≤ H := lowerCentralSeries_le_self _ _
  have e : N = ((⊤ : Subgroup H).lowerCentralSeries n).map H.subtype :=
    (top_subtype_lowerCentralSeries H n).symm
  have pcN : Polycyclic N := pc.pull (inclusion le) (inclusion_injective _)
  refine ⟨N,inferInstance,le,?_,?_,pcN.fg,?_⟩
  · rw [commutator_comm, ← lowerCentralSeries_succ]
    rw [isFiniteRelIndex_iff_relIndex_ne_zero,← top_subtype_lowerCentralSeries H (n+1),e,relIndex_map_map_of_injective _ _ H.subtype_injective]
    exact hn.relIndex_ne_zero
  · have sub : (⊤ : Subgroup H).lowerCentralSeries n ≤ commutator H :=
      (⊤ : Subgroup H).lowerCentralSeries_antitone pn
    have := nil_subgroup sub
    rw [e]
    exact Group.nilpotent_of_mulEquiv (equivMapOfInjective _ _ H.subtype_injective)
  · apply (isNilpotent_iff_lowerCentralSeries _).mpr
    refine ⟨n,?_⟩
    rw [← map_lowerCentralSeries,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

theorem Cut.base [N.Normal] [H.Normal] [H.FiniteIndex] [Group.FG H] [Finite (Abelianization G)]
    (cut : Cut H N) (track : NilTracking) : Base (QuotientGroup.mk' N) := by
  let π := QuotientGroup.mk' N
  have onto := QuotientGroup.mk'_surjective N
  rcases finite_or_infinite (G ⧸ N) with small | big
  · exact .inl small
  let L := H.map π
  have : L.Normal := Normal.map inferInstance π onto
  have : L.FiniteIndex := FiniteIndex.map_of_surjective H onto
  have : Group.FG L := by
    unfold L
    rw [← H.range_subtype,π.map_range]
    exact Group.fg_of_surjective (π.comp H.subtype).rangeRestrict_surjective
  have := finite_ab_image π onto
  have := cover_infinite L
  have : Group.IsNilpotent L := cut.quotient
  exact tracked_base L (track L) onto

/-- The two residual inputs are kept separate. The finite-index reduction
needs no prescribed choice of H, or even an infinite cyclic factor. -/
def DerivedCover : Prop :=
  ∀ (G : Type) [Group G] [IsMulTorsionFree G], VirtuallyPolycyclic G →
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ Polycyclic H ∧
      Group.IsNilpotent (commutator H)

end Poly
