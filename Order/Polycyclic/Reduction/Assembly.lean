module
public import Order.Polycyclic.Reduction.Sectors
public import Order.Polycyclic.Reduction.Similarities
public import Order.Polycyclic.Reduction.Tracking

/-! The two stages of the original reduction and the unconditional conclusion. -/
@[expose] public section
namespace Poly
variable {G : Type} [Group G] {H N : Subgroup G}

theorem block_fibre [N.Normal] [Finite (Abelianization G)]
    {P : Type} [Fintype P] [Nonempty P] (D : Grid N P) (d : WordData N) (sh : Short d D.v)
    (blocks : HasBlocks D) : Fibre (QuotientGroup.mk' N) := by
  let β := QuotientGroup.mk' N
  intro E fe ne
  obtain ⟨I,fi,ni,repr⟩ := lifts N E fe ne
  let back (i : G) (q : G ⧸ N) := β i * q ∈ E
  let F := D.frame d sh (π := MonoidHom.id G) Function.surjective_id (I := I)
    (β := β) (back := back) repr
  exact ⟨{ L := N, V := Euclid P, H := d.geometry D.v sh, f := N.subtype,
           I := I, fin := fi, ne := ni, frame := F,
           sectors := fun i _ => from_blocks F rfl blocks i }⟩

theorem Cut.model [N.Normal] [H.Normal] [H.FiniteIndex] [Finite (Abelianization G)]
    [IsMulTorsionFree G] [Nontrivial G] (cut : Cut H N) (pc : Polycyclic H)
    (idx : Persistent N) : Model G := by
  have := pc.fg
  have := pc.solvable
  have := tf_infinite G
  rcases subsingleton_or_nontrivial N with sub | ne
  · have nil : Group.IsNilpotent H := by
      have e : N = ⊥ := (Subgroup.eq_bot_iff_forall N).mpr
        fun a ha => congrArg Subtype.val (Subsingleton.elim (⟨a,ha⟩ : N) 1)
      obtain ⟨n,hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries _).mp cut.quotient
      rw [← Subgroup.map_lowerCentralSeries,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk',e] at hn
      exact Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique hn)
    have := cover_infinite H
    exact tracked_model H (nil_tracking H)
  have := cut.nil
  have := cut.fg
  have := tf_infinite N
  obtain ⟨P,fp,np,D,d,sh⟩ := nil_tracking N
  exact ⟨solvable_cover H,G ⧸ N,inferInstance,QuotientGroup.mk' N,cut.base nil_tracking,
    block_fibre D d sh (D.blocks pc cut idx)⟩

/-- Every input of `Poly.equivalences` holds for torsion-free virtually polycyclic groups. -/
theorem VirtuallyPolycyclic.reduction [IsMulTorsionFree G] (h : VirtuallyPolycyclic G) :
    Reduction G := by
  intro K _ ne ab
  obtain ⟨H,nh,fh,pc,N,nn,cut,idx⟩ := refined_cut (h.subgroup K)
  exact cut.model pc idx

theorem up_local (h : VirtuallyPolycyclic G) (up : UniqueProds G) : Fibres.Local G := by
  have := up_tf up
  exact (equivalences h.reduction).1.mp up

/-- Local indicability in terms of epimorphisms onto the infinite cyclic group.
The torsion-free condition already follows from the unique product property. -/
theorem up_locally_indicable (h : VirtuallyPolycyclic G) (up : UniqueProds G)
    (K : Subgroup G) [Group.FG K] [Nontrivial K] :
    ∃ f : K →* Multiplicative ℤ, Function.Surjective f := by
  obtain ⟨g,mul,x,nx⟩ := Fibres.character (up_local h up K inferInstance inferInstance)
  let φ : K →* Multiplicative ℤ := MonoidHom.mk' (fun y => Multiplicative.ofAdd (g y))
    (fun a b => congrArg Multiplicative.ofAdd (mul a b))
  have nt : Nontrivial φ.range := ⟨φ.rangeRestrict x,1,
    fun eq => nx (Multiplicative.ofAdd.injective (congrArg Subtype.val eq))⟩
  let e := (intCyclicMulEquiv (G := φ.range)).symm
  exact ⟨e.toMonoidHom.comp φ.rangeRestrict,e.surjective.comp φ.rangeRestrict_surjective⟩

end Poly
