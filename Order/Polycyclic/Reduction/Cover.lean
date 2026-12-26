module
public import Order.Polycyclic.Reduction.Drop

/-! A finite-index subgroup with nilpotent commutator. -/
@[expose] public section
namespace Poly
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type} [Group G] {D E : Subgroup G}

/-- It suffices that some term of the lower central series falls into D. -/
def Stops (D : Subgroup G) : Prop :=
  ∃ K : Subgroup G, K.FiniteIndex ∧ ∀ C : Subgroup G, C ≤ ⁅K,K⁆ →
    ∀ i, C.lowerCentralSeries i ≤ D → Group.IsNilpotent C

theorem Stops.step (H : Subgroup G) [H.FiniteIndex] (le : ⁅⁅H,H⁆,D⁆ ≤ E)
    (good : Stops E) : Stops D := by
  obtain ⟨K,fk,hk⟩ := good
  refine ⟨H ⊓ K,inferInstance,fun C h i hi =>
    hk C (h.trans (commutator_mono inf_le_right inf_le_right)) (i+1) ?_⟩
  rw [lowerCentralSeries_succ,commutator_comm]
  exact (commutator_mono (h.trans (commutator_mono inf_le_left inf_le_left)) hi).trans le

theorem Polycyclic.stops (pc : Polycyclic G) : Stops (⊤ : Subgroup G) := by
  obtain ⟨n,hn⟩ := pc.solvable.solvable
  suffices all : ∀ j i : ℕ, i+j = n → ∀ D : Subgroup G, D.Normal →
      D ≤ derivedSeries G i → Stops D from all n 0 (by omega) ⊤ inferInstance le_rfl
  intro j
  induction j with
  | zero =>
    intro i eq D nd le
    rw [Nat.add_zero] at eq
    rw [eq,hn] at le
    exact ⟨⊤,inferInstance,fun C _ k hk =>
      isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique (hk.trans le))⟩
  | succ j ih =>
    intro i eq A na ha
    by_contra bad
    obtain ⟨D,nd,⟨le,no⟩,min⟩ := pc.minimal (fun U => U ≤ derivedSeries G i ∧ ¬ Stops U)
      ⟨A,na,ha,bad⟩
    have := (pc.pull D.subtype D.subtype_injective).fg
    rcases finite_or_infinite (Abelianization D) with small | big
    · obtain ⟨H,fh,inc⟩ := finite_drop D
      exact no (.step H inc (ih (i+1) (by omega) ⁅D,D⁆ inferInstance (commutator_mono le le)))
    obtain ⟨H,nh,fh,zero⟩ := infinite_drop D pc
    have sub := commutator_le_right ⁅H,H⁆ D
    exact min _ inferInstance ⟨sub.trans le,fun ok => no (.step H le_rfl ok)⟩ sub zero

theorem nil_inside {P : Subgroup G} (K : Subgroup P)
    (nil : Group.IsNilpotent (⁅K,K⁆ : Subgroup P)) (le : D ≤ K.map P.subtype) :
    Group.IsNilpotent (commutator D) := by
  have im : Group.IsNilpotent ((⁅K,K⁆ : Subgroup P).map P.subtype) :=
    Group.nilpotent_of_mulEquiv (equivMapOfInjective _ _ P.subtype_injective)
  rw [map_commutator] at im
  have der : Group.IsNilpotent (⁅D,D⁆ : Subgroup G) := nil_subgroup (commutator_mono le le)
  have e : (commutator D).map D.subtype = ⁅D,D⁆ := by
    rw [_root_.commutator,map_commutator,← MonoidHom.range_eq_map,D.range_subtype]
  rw [← e] at der
  exact Group.nilpotent_of_mulEquiv (equivMapOfInjective _ _ D.subtype_injective).symm

theorem derived_cover : DerivedCover := by
  intro G _ _ vp
  obtain ⟨P,fp,pc⟩ := vp
  obtain ⟨K,fk,good⟩ := pc.stops
  have := index_inside P K
  let H := (K.map P.subtype).normalCore
  have sub : H ≤ P := (normalCore_le _).trans (map_subtype_le _)
  exact ⟨H,inferInstance,inferInstance,pc.pull (inclusion sub) (inclusion_injective _),
    nil_inside K (good _ le_rfl 0 le_top) (normalCore_le _)⟩

end Poly
