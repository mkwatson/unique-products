module
public import Order.Polycyclic.Obstruction
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Cyclic series, passage to subgroups, and the finite-index step in the
lower central series. We only need eventual finite relative index, not a
numerical invariant of a cyclic series. -/

@[expose] public section
namespace Poly
open Subgroup

/-- A finite subnormal series with cyclic factors. Images in cyclic groups
are cyclic, so there is no surjectivity obligation on a step. -/
inductive Polycyclic : (G : Type) → [Group G] → Prop
  | trivial (G : Type) [Group G] [Subsingleton G] : Polycyclic G
  | step {G C : Type} [Group G] [Group C] [IsCyclic C] (f : G →* C)
      (smaller : Polycyclic f.ker) : Polycyclic G

def VirtuallyPolycyclic (G : Type) [Group G] : Prop :=
  ∃ P : Subgroup G, P.FiniteIndex ∧ Polycyclic P

variable {G K C : Type} [Group G] [Group K] [Group C]

theorem Polycyclic.pull (h : Polycyclic G) (i : K →* G) (hi : Function.Injective i) :
    Polycyclic K := by
  induction h generalizing K with
  | trivial =>
    have := hi.subsingleton
    exact .trivial K
  | step f _ ih =>
    refine .step (f.comp i) (ih ((i.comp (f.comp i).ker.subtype).codRestrict f.ker
      (fun a => a.property)) ?_)
    exact fun a b e => Subtype.ext (hi (congrArg Subtype.val e))

theorem Polycyclic.solvable (h : Polycyclic G) : Group.IsSolvable G := by
  induction h with
  | trivial => infer_instance
  | step f _ ih =>
    exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

theorem Polycyclic.fg (h : Polycyclic G) : Group.FG G := by
  induction h with
  | trivial => infer_instance
  | @step G C _ _ _ f _ ih =>
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := f.range)
    obtain ⟨a,ha⟩ := g.property
    obtain ⟨s,hs,fin⟩ := Group.fg_iff.mp ih
    let T := closure (insert a (f.ker.subtype '' s))
    have sub (b : f.ker) : (b : G) ∈ T := by
      have le : closure s ≤ T.comap f.ker.subtype :=
        (closure_le _).mpr fun x hx => subset_closure (.inr ⟨x,hx,rfl⟩)
      exact le (hs.symm ▸ mem_top b : b ∈ closure s)
    refine Group.fg_iff.mpr ⟨_, top_unique ?_, (fin.image f.ker.subtype).insert a⟩
    intro x _
    obtain ⟨j,hj⟩ := hg (f.rangeRestrict x)
    have e : g.val ^ j = f x := congrArg Subtype.val hj
    have k : x * (a ^ j)⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,ha,e,mul_inv_cancel]
    change x ∈ T
    simpa using T.mul_mem (sub ⟨_,k⟩) (T.zpow_mem (subset_closure (Set.mem_insert _ _)) j)

theorem VirtuallyPolycyclic.subgroup (h : VirtuallyPolycyclic G) (K : Subgroup G) :
    VirtuallyPolycyclic K := by
  obtain ⟨P,fp,hp⟩ := h
  refine ⟨P.comap K.subtype, inferInstance, hp.pull
    ((K.subtype.comp (P.comap K.subtype).subtype).codRestrict P (fun a => a.property)) ?_⟩
  exact fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : P => x.val) e))

theorem VirtuallyPolycyclic.normal (h : VirtuallyPolycyclic G) :
    ∃ P : Subgroup G, P.Normal ∧ P.FiniteIndex ∧ Polycyclic P := by
  obtain ⟨P,fp,hp⟩ := h
  exact ⟨P.normalCore, inferInstance, inferInstance, hp.pull (inclusion P.normalCore_le)
    (inclusion_injective _)⟩

theorem solvable_cover (P : Subgroup G) [P.Normal] [P.FiniteIndex] [Group.IsSolvable P] :
    VirtuallySolvable G := by
  refine ⟨G ⧸ P, inferInstance, inferInstance, QuotientGroup.mk' P,
    QuotientGroup.mk'_surjective P, ?_⟩
  rw [QuotientGroup.ker_mk']
  infer_instance

theorem VirtuallyPolycyclic.solvable (h : VirtuallyPolycyclic G) : VirtuallySolvable G := by
  obtain ⟨P,np,fp,hp⟩ := h.normal
  have := hp.solvable
  exact solvable_cover P

theorem cyclic_index [IsCyclic C] (D : Subgroup C) (ne : D ≠ ⊥) : D.FiniteIndex := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨a,ha,na⟩ := D.bot_or_exists_ne_one.resolve_left ne
  obtain ⟨j,rfl⟩ := hg a
  have j0 : j ≠ 0 := by intro e; simp [e] at na
  have : (zpowers (g ^ j)).FiniteIndex := by
    constructor
    rw [index_zpowers_zpow (top_unique fun x _ => hg x)]
    exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr j0))
  exact finiteIndex_of_le (zpowers_le.mpr ha)

/-- Multiplicative index step using the image and the intersection. -/
theorem index_step (f : G →* C) (B A : Subgroup G) [B.Normal] (le : B ≤ A)
    (im : (B.map f).relIndex (A.map f) ≠ 0)
    (ker : (B.comap f.ker.subtype).relIndex (A.comap f.ker.subtype) ≠ 0) :
    B.relIndex A ≠ 0 := by
  rw [relIndex_comap, map_comap_eq, range_subtype] at ker
  rw [← relIndex_comap, comap_map_eq] at im
  have sub : (B ⊔ f.ker) ⊓ A ≤ B ⊔ (A ⊓ f.ker) := by
    rintro x ⟨hx,ax⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp hx
    exact mul_mem_sup hy ⟨(A.mul_mem_cancel_left (le hy)).mp ax,hz⟩
  have big : B.relIndex (B ⊔ (A ⊓ f.ker)) ≠ 0 := by rw [relIndex_sup_left,inf_comm]; exact ker
  exact relIndex_ne_zero_trans (mt (relIndex_eq_zero_of_le_right sub) big)
    (by rw [inf_relIndex_right]; exact im)

/-- Descending normal series can have only finitely many steps of infinite index. -/
theorem Polycyclic.tail (h : Polycyclic G) (D : ℕ → Subgroup G)
    (anti : Antitone D) (norm : ∀ n, (D n).Normal) :
    ∃ n, ∀ i ≥ n, (D (i+1)).relIndex (D i) ≠ 0 := by
  induction h with
  | trivial => exact ⟨0, fun i _ => by simp [Subsingleton.elim (D (i+1)) (D i)]⟩
  | @step G C _ _ _ f _ ih =>
    obtain ⟨n,hn⟩ := ih (fun i => (D i).comap f.ker.subtype)
      (fun _ _ le => comap_mono (anti le)) (fun i => by infer_instance)
    have tail : ∃ m, ∀ i ≥ m, ((D (i+1)).map f).relIndex ((D i).map f) ≠ 0 := by
      by_cases ex : ∃ m, (D m).map f = ⊥
      · obtain ⟨m,hm⟩ := ex
        refine ⟨m,fun i hi => ?_⟩
        have e : (D i).map f = ⊥ := bot_unique ((map_mono (anti hi)).trans hm.le)
        simp [e]
      · exact ⟨0, fun i _ z => (cyclic_index _ (fun e => ex ⟨i+1,e⟩)).index_ne_zero
          (index_eq_zero_of_relIndex_eq_zero z)⟩
    obtain ⟨m,hm⟩ := tail
    exact ⟨max m n, fun i hi => index_step f _ _ (anti (Nat.le_succ _))
      (hm i (le_trans (le_max_left _ _) hi)) (hn i (le_trans (le_max_right _ _) hi))⟩

theorem Polycyclic.central_step (h : Polycyclic G) :
    ∃ n : ℕ, 1 ≤ n ∧ ((⊤ : Subgroup G).lowerCentralSeries (n+1)).IsFiniteRelIndex
        ((⊤ : Subgroup G).lowerCentralSeries n) := by
  obtain ⟨n,hn⟩ := h.tail _ (lowerCentralSeries_antitone ⊤) (fun _ => inferInstance)
  exact ⟨n+1,Nat.succ_pos _,⟨hn _ (Nat.le_succ n)⟩⟩

end Poly
