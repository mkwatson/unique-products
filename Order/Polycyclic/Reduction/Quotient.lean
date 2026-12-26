module
public import Order.Polycyclic.Reduction.Fixed
public import Order.Polycyclic.Reduction.Plane

/-! The plane for a quotient of the horizontal space can be taken
with a nontrivial character on a normal finite-index subgroup. -/
@[expose] public section
noncomputable section
namespace Poly.Grid
open Subgroup
open scoped commutatorElement
variable {G P : Type} [Group G] {H N : Subgroup G} [N.Normal] [Fintype P]
  (D : Grid N P) {B : Submodule ℝ (Euclid P)} (st : D.Stable B)

def onQuotient (st : D.Stable B) : G →* Module.End ℝ (Euclid P ⧸ B) where
  toFun g := B.mapQ B (D.act g).toLinearMap (fun _ h => st _ _ h)
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := B.mkQ_surjective z
    exact congrArg B.mkQ (D.act_one v)
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := B.mkQ_surjective z
    exact congrArg B.mkQ (D.act_mul g h v)

include st in
theorem acts (g : G) (z : Euclid P) : D.onQuotient st g (B.mkQ z) = B.mkQ (D.act g z) := rfl

include st in
theorem plane [H.FiniteIndex] (pc : Polycyclic H) (cut : Cut H N)
    (idx : Persistent N) (pr : B ≠ ⊤) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ ∃ f : ℂ →ₗ[ℝ] (Euclid P ⧸ B), f ≠ 0 ∧
      ∃ c : K →* ℂ, c ≠ 1 ∧ ∀ k : K, ∀ z, D.onQuotient st k (f z) = f (c k * z) := by
  have nt : Nontrivial (Euclid P ⧸ B) := by
    by_contra! ss
    exact pr (Submodule.eq_top_iff'.mpr fun v =>
      (Submodule.Quotient.mk_eq_zero B).mp (Subsingleton.elim _ _))
  obtain ⟨J,fj,f,nf,χ,hχ⟩ := Plane.exists_plane ((D.onQuotient st).comp H.subtype) pc
  let K := (J.map H.subtype).normalCore
  have := index_inside H J
  have sub : K ≤ H := (normalCore_le _).trans (map_subtype_le _)
  let j : K →* J := (inclusion sub).codRestrict J (by
    intro k
    obtain ⟨a,ha,ea⟩ := (J.map H.subtype).normalCore_le k.property
    exact (show a = inclusion sub k from Subtype.ext ea) ▸ ha)
  let c := χ.comp j
  have eq (k : K) (z : ℂ) : D.onQuotient st k (f z) = f (c k * z) := hχ (j k) z
  refine ⟨K,inferInstance,inferInstance,f,nf,c,?_,eq⟩
  intro one
  obtain ⟨n,hn⟩ := (isNilpotent_iff_lowerCentralSeries _).mp cut.quotient
  rw [← map_lowerCentralSeries,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at hn
  apply nf
  ext1 z
  obtain ⟨w,hw⟩ := B.mkQ_surjective (f z)
  change f z = 0
  rw [← hw]
  apply (Submodule.Quotient.mk_eq_zero B).mpr
  refine D.no_fixed (idx K inferInstance inferInstance) ⟨n,(lowerCentralSeries_mono n sub).trans hn⟩
    B (fun k _ => st k) w ?_
  intro k hk
  apply (Submodule.Quotient.eq B).mp
  have e := eq ⟨k,hk⟩ z
  rw [one,MonoidHom.one_apply,one_mul,← hw] at e
  exact e

end Poly.Grid
