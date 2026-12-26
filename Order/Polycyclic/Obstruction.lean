module
public import Order.Polycyclic.Scaling
public import Order.Indicable

/-! Assemble the two nilpotent stages, then apply the result to subgroups.
The input is geometric data, with no assumption on the existence of a witness. -/

@[expose] public section
namespace Poly
open scoped Pointwise
open Set Fibres Retreat
variable {G Q M : Type} [Group G] [Group Q] [Group M]

/-- Geometry of a single stage. We give the metric, horizontal action,
and a flag of compact sets with turns or separated weights. -/
structure Stage (π : G →* M) (β : G →* Q) (back : M → Q → Prop) where
  L : Type
  V : Type
  [grp : Group L]
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  [nonzero : Nontrivial V]
  H : Geometry L V
  f : L →* M
  I : Set M
  fin : I.Finite
  ne : I.Nonempty
  frame : Poly.Frame H π f I β back
  sectors : ∀ i ∈ I, Layers (frame.Sector i) (Metric.sphere (0:V) 1)

/-- The base uses no preliminary returns. -/
def Base (β : G →* Q) :=
  Finite Q ∨ ∃ B : Stage β (1 : G →* G) (fun _ _ => True),
    let _ := B.grp
    Set.range B.f * B.I = Set.univ

/-- Above a bounded part of the base, the second stage works in G itself. -/
def Fibre (β : G →* Q) :=
  ∀ D : Set Q, D.Finite → D.Nonempty →
    Nonempty (Stage (MonoidHom.id G) β (fun i q => β i * q ∈ D))

theorem base_returns {β : G →* Q} (h : Base β) (am : Fol G) (up : UniqueProds G) :
    ∃ S : Set G, S.Finite ∧ 1 ∈ S ∧ ∃ D : Set Q, D.Finite ∧ D.Nonempty ∧
      ∀ q, Reach S (fun d => q * β d ∈ D) := by
  rcases h with small | ⟨B,all⟩
  · exact ⟨{1},finite_singleton _,rfl,univ,finite_univ,univ_nonempty,fun _ => .inl trivial⟩
  let _ := B.grp
  let _ := B.norm
  let _ := B.inner
  let _ := B.dim
  let _ := B.nonzero
  have fs := finite_singleton (1:G)
  have os : (1:G) ∈ ({1}:Set G) := rfl
  obtain ⟨T,ext,D,fd,nd,_,go⟩ := navigate am up fs os B.fin B.ne
    (fun _ _ _ => .inl trivial) (fun i hi => B.frame.sectors hi (B.sectors i hi))
  exact ⟨T,ext.finite fs,ext.one os,D,fd,nd,fun q => .inr (go q (by rw [all]; trivial))⟩

theorem obstruction {β : G →* Q} (am : Fol G) (base : Base β) (top : Fibre β) :
    ¬UniqueProds G := by
  intro up
  obtain ⟨S,fs,os,D,fd,nd,go⟩ := base_returns base am up
  obtain ⟨F⟩ := top D fd nd
  let _ := F.grp
  let _ := F.norm
  let _ := F.inner
  let _ := F.dim
  let _ := F.nonzero
  have ret (i : G) : Returned β (fun r q => β r * q ∈ D) i S :=
    fun q => (go (β i * q)).mono fun d hd => by simpa only [mul_assoc] using hd
  obtain ⟨U,ext,T,ft,nt,sub,act⟩ :=
    navigate am up fs os F.fin F.ne (fun i _ => ret i) (fun i hi => F.frame.sectors hi (F.sectors i hi))
  exact trapped (ext.finite fs) (ext.one os) ft nt (fun q h => act q (sub h)) up

theorem finite_fol (G : Type) [Group G] [Finite G] : Fol G := by
  classical
  let _ := Fintype.ofFinite G
  intro S r big
  refine ⟨Finset.univ,?_⟩
  have m : ((S * Finset.univ).card : ℝ) ≤ ((Finset.univ : Finset G).card : ℝ) :=
    by exact_mod_cast Finset.card_le_univ _
  exact m.trans_lt (lt_mul_of_one_lt_left (by simp; positivity) big)

/-- Finite extension of a solvable kernel. -/
def VirtuallySolvable (G : Type) [Group G] :=
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (φ : G →* P),
    Function.Surjective φ ∧ Group.IsSolvable φ.ker

theorem VirtuallySolvable.fol (h : VirtuallySolvable G) : Fol G := by
  obtain ⟨P,gp,fp,φ,onto,s⟩ := h
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G:=φ.ker)
  exact Retreat.extend φ onto (fol_derived n hn) (finite_fol _)

def Model (G : Type) [Group G] :=
  VirtuallySolvable G ∧ ∃ (Q : Type) (_ : Group Q) (β : G →* Q), Base β ∧ Fibre β

def Reduction (G : Type) [Group G] :=
  ∀ H : Subgroup G, Group.FG H → Nontrivial H → Finite (Abelianization H) → Model H

theorem Model.fails (m : Model G) : ¬UniqueProds G := by
  obtain ⟨vs,Q,gq,β,b,f⟩ := m
  exact obstruction vs.fol b f

theorem equivalences (red : Reduction G) :
    (UniqueProds G ↔ Local G) ∧ (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Left G) := by
  have h : UniqueProds G → Local G := by
    intro up H fg nt
    exact ⟨fun fin => (red H fg nt fin).fails
      (UniqueProds.of_injective_mulHom H.subtype.toMulHom Subtype.val_injective up)⟩
  exact ⟨⟨h,Local.up⟩,⟨fun u => diffuse_of_left (h u).left,Diffuse.up⟩,
    ⟨fun u => (h u).left,fun l => (diffuse_of_left l).up⟩⟩

end Poly
