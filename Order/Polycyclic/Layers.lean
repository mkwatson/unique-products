module
public import Order.Polycyclic.Tracking

/-! Finite covers of the successive annihilators. A ray has a fixed projected
move. The return in that projection is chosen before the parameter of the ray. -/

@[expose] public section
namespace Poly
open scoped Pointwise RealInnerProductSpace
open Set Retreat Filter Topology
variable {G Q M L V : Type} [Group G] [Group Q] [Group M] [Group L]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {S T : Set G} {I : Set M} {i : M}

theorem Reach.bound {P : G → Prop} (p : Reach S P) (f : S.Finite) :
    ∃ Z : Set G, Z.Finite ∧ Reach S (fun z => z ∈ Z ∧ P z) := by
  rcases p with h | h
  · exact ⟨{1},finite_singleton _,.inl ⟨rfl,h⟩⟩
  obtain ⟨Z,fz,go⟩ := Push.bound h f
  exact ⟨Z,fz,.inr go⟩

/-- Apply finitely many enlargements, carrying every earlier test along. -/
theorem extend_all {α : Type} (R : α → Set G → Prop) {A : Set α} (fa : A.Finite)
    (keep : ∀ a, ∀ {T U}, Extends T U → R a T → R a U)
    (each : ∀ a ∈ A, ∀ T, Extends S T → ∃ U, Extends T U ∧ R a U) :
    ∃ T, Extends S T ∧ ∀ a ∈ A, R a T := by
  classical
  suffices aux : ∀ b : Finset α, (b : Set α) ⊆ A →
      ∃ T, Extends S T ∧ ∀ a ∈ b, R a T by
    simpa using aux fa.toFinset (by simp)
  intro b
  induction b using Finset.induction_on with
  | empty => exact fun _ => ⟨S, .refl _, by simp⟩
  | @insert a b _ ih =>
    intro sub
    obtain ⟨T,st,rest⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
    obtain ⟨U,tu,top⟩ := each a (sub (Finset.mem_insert_self _ _)) T st
    refine ⟨U,st.trans tu,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact top
    exact keep x tu (rest _ h)

/-- A finite sequence of compact sets. On a new layer every compact subset
away from the previous layer is covered by finitely many pieces with property P. -/
inductive Layers {V : Type} [TopologicalSpace V] (P : Set V → Prop) : Set V → Prop
  | empty : Layers P ∅
  | next {B C : Set V} (earlier : Layers P B) (closed : IsCompact C)
      (cover : ∀ K, IsCompact K → K ⊆ C \ B →
        ∃ F : Set (Set V), F.Finite ∧ K ⊆ ⋃₀ F ∧ ∀ W ∈ F, P W) : Layers P C

/-- The actual increments differ by bounded vectors from n times a fixed
vector pointing strictly into every half-space of K. -/
def Ray (H : Geometry L V) (π : G →* M) (f : L →* M) (I : Set M) (i : M)
    (K : Set V) (d : ℕ → G) : Prop :=
  ∃ (w : V) (B : ℝ), (∀ u ∈ K, 0 < ⟪u,w⟫) ∧
    ∀ n : ℕ, ∃ a : L, ∃ j ∈ I, i * π (d n) = f a * j ∧ ‖H.v a - (n:ℝ) • w‖ ≤ B

variable {H : Geometry L V} {π : G →* M} {f : L →* M}
  {β : G →* Q} {back : M → Q → Prop}

theorem Ray.eventually {K : Set V} {d : ℕ → G} (r : Ray H π f I i K d)
    (ck : IsCompact K) (sk : K ⊆ Metric.sphere (0:V) 1) :
    ∀ᶠ n in atTop, ∀ u ∈ K, H.Win π f I i u (d n) := by
  obtain ⟨w,B,pos,est⟩ := r
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  have co : Continuous (fun u : V => ⟪u,w⟫) := continuous_id.inner continuous_const
  obtain ⟨x,hx,lo⟩ := ck.exists_isMinOn ne co.continuousOn
  obtain ⟨N,hn⟩ := exists_nat_gt (B / ⟪x,w⟫)
  filter_upwards [eventually_ge_atTop N] with n nbig
  intro u hu
  obtain ⟨a,j,hj,eq,bd⟩ := est n
  refine ⟨a,j,hj,eq,?_⟩
  have unit : ‖u‖ = 1 := by simpa using sk hu
  have small := (neg_le_abs _).trans (abs_real_inner_le_norm u (H.v a - (n:ℝ) • w))
  rw [unit,one_mul,inner_sub_right,real_inner_smul_right] at small
  have big : B < (n:ℝ) * ⟪u,w⟫ :=
    ((div_lt_iff₀ (pos x hx)).mp hn).trans_le
      (mul_le_mul (by exact_mod_cast nbig) (lo hu) (pos x hx).le (by positivity))
  linarith

/-- The data in (5) or (6)–(7), stated without reference to product tables.
'back i q' is the target for the previously constructed quotient motion. -/
def Piece (H : Geometry L V) (π : G →* M) (f : L →* M) (I : Set M)
    (β : G →* Q) (back : M → Q → Prop) (i : M) (K : Set V) : Prop :=
  IsCompact K ∧ K ⊆ Metric.sphere (0:V) 1 ∧
  ∃ U : Set G, (∀ S : Set G, S.Finite → Colourable S U) ∧
    ∀ E : Set G, E.Finite → E ⊆ U →
    ∃ (r : Q) (k : ℕ → G), (∀ J : Set G, J.Finite → ∀ᶠ n in atTop, k n ∉ J) ∧
      ∀ h ∈ E, ∀ z : G,
        (back i (β h * r * β z) → Ray H π f I i K (fun n => h * k n * z)) ∧
        (back i (β h * r⁻¹ * β z) → Ray H π f I i K (fun n => h * (k n)⁻¹ * z))

def Returned (β : G →* Q) (back : M → Q → Prop) (i : M) (S : Set G) :=
  ∀ q : Q, Reach S (fun z => back i (q * β z))

omit [Group M] in
theorem Returned.keep (h : Returned β back i S) (e : Extends S T) :
    Returned β back i T := fun q => (h q).keep e

theorem Piece.install {K : Set V} (data : Piece H π f I β back i K)
    (am : Fol G) (up : UniqueProds G) (fs : S.Finite) (os : 1 ∈ S)
    (ret : Returned β back i S) :
    ∃ T, Extends S T ∧ ∀ u ∈ K, Push T (H.Win π f I i u) := by
  classical
  obtain ⟨ck,sk,U,col,build⟩ := data
  obtain ⟨E,J,fe,eu,fj,add⟩ := prepare am up fs os (col S fs)
  obtain ⟨r,k,avoid,raw⟩ := build E fe eu
  choose Z fz rest using fun q => (ret q).bound fs
  have plus : ∀ᶠ n in atTop, ∀ h ∈ E, ∀ z ∈ Z (β h * r), back i (β h * r * β z) →
      ∀ u ∈ K, H.Win π f I i u (h * k n * z) := by
    apply fe.eventually_all.mpr
    intro h hh
    apply (fz _).eventually_all.mpr
    intro z _
    by_cases b : back i (β h * r * β z)
    · exact (((raw h hh z).1 b).eventually ck sk).mono fun _ good _ => good
    exact Eventually.of_forall fun _ bad => (b bad).elim
  have minus : ∀ᶠ n in atTop, ∀ h ∈ E, ∀ z ∈ Z (β h * r⁻¹), back i (β h * r⁻¹ * β z) →
      ∀ u ∈ K, H.Win π f I i u (h * (k n)⁻¹ * z) := by
    apply fe.eventually_all.mpr
    intro h hh
    apply (fz _).eventually_all.mpr
    intro z _
    by_cases b : back i (β h * r⁻¹ * β z)
    · exact (((raw h hh z).2 b).eventually ck sk).mono fun _ good _ => good
    exact Eventually.of_forall fun _ bad => (b bad).elim
  obtain ⟨n,free,p,m⟩ := ((avoid J fj).and (plus.and minus)).exists
  obtain ⟨T,e,choice⟩ := add (k n) free
  refine ⟨T,e,fun u hu => choice.bind (e.finite fs) ?_⟩
  rintro _ ⟨h,hh,rfl|rfl⟩
  · exact ((rest (β h * r)).keep e).mono fun z hz => p h hh z hz.1 hz.2 u hu
  exact ((rest (β h * r⁻¹)).keep e).mono fun z hz => m h hh z hz.1 hz.2 u hu

/-- Install a flag in the specified order. We only need the compact part of a
layer which remains uncovered by strict tests at earlier stages. -/
theorem install_layers {A : Set V} (data : Layers (Piece H π f I β back i) A)
    (am : Fol G) (up : UniqueProds G) (fs : S.Finite) (os : 1 ∈ S)
    (ret : Returned β back i S) :
    ∃ T, Extends S T ∧ ∀ u ∈ A, Push T (H.Win π f I i u) := by
  induction data with
  | empty => exact ⟨S,.refl _,by simp⟩
  | @next B C _ cc cover ih =>
    obtain ⟨T,eT,earlier⟩ := ih
    let O := {u | Push T (H.Win π f I i u)}
    have op : IsOpen O := H.win_open _ _ _ _ (eT.finite fs)
    have sub : C \ O ⊆ C \ B := fun u hu => ⟨hu.1,fun hb => hu.2 (earlier u hb)⟩
    obtain ⟨F,ff,covered,pieces⟩ := cover _ (cc.diff op) sub
    let R (K : Set V) (U : Set G) := ∀ u ∈ K, Push U (H.Win π f I i u)
    have keep : ∀ k, ∀ {U W}, Extends U W → R k U → R k W :=
      fun _ _ _ e p u hu => (p u hu).keep e
    obtain ⟨U,eU,done⟩ := extend_all (S:=T) R ff keep fun K hk W ext =>
      (pieces K hk).install am up ((eT.trans ext).finite fs)
        ((eT.trans ext).one os) (ret.keep (eT.trans ext))
    refine ⟨U,eT.trans eU,fun u hu => ?_⟩
    by_cases old : u ∈ O
    · exact Push.keep old eU
    obtain ⟨K,hk,h⟩ := Set.mem_sUnion.mp (covered ⟨hu,old⟩)
    exact done K hk u h

/-- Produce returns without any modelling assumption about index two, growth
of the acting matrices, or the dimension of the two groups. -/
theorem navigate [FiniteDimensional ℝ V] [Nontrivial V]
    (am : Fol G) (up : UniqueProds G) (fs : S.Finite) (os : 1 ∈ S)
    (fi : I.Finite) (ni : I.Nonempty)
    (ret : ∀ i ∈ I, Returned β back i S)
    (data : ∀ i ∈ I, Layers (Piece H π f I β back i) (Metric.sphere (0:V) 1)) :
    ∃ T, Extends S T ∧ ∃ D : Set M, D.Finite ∧ D.Nonempty ∧ D ⊆ Set.range f * I ∧
      ∀ q ∈ Set.range f * I, Push T (fun d => q * π d ∈ D) := by
  let R (i : M) (U : Set G) := ∀ u ∈ Metric.sphere (0:V) 1, Push U (H.Win π f I i u)
  have keep : ∀ i, ∀ {U W}, Extends U W → R i U → R i W :=
    fun _ _ _ e p u hu => (p u hu).keep e
  obtain ⟨T,e,menu⟩ := extend_all (S:=S) R fi keep fun i hi W ext =>
    install_layers (data i hi) am up (ext.finite fs) (ext.one os) ((ret i hi).keep ext)
  exact ⟨T,e,H.returns (π:=π) (f:=f) (e.finite fs) fi ni menu⟩

end Poly
