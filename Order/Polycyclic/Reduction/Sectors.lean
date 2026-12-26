module
public import Order.Polycyclic.Reduction.Block

/-! Turn and scaling sectors on arbitrary compact parts of the current
annihilator difference. The exponent identities hold for every n. -/
@[expose] public section
noncomputable section
namespace Poly
open Set Filter Topology
open scoped RealInnerProductSpace
variable {G P J Q : Type} [Group G] [Group Q] {H N : Subgroup G}
    [N.Normal] [Fintype P] [Fintype J] {D : Grid N P} {B : Submodule ℝ (Euclid P)}
    {I : Set G} {β : G →* Q} {back : G → Q → Prop}
    {Y : Geometry N (Euclid P)}
    (F : Frame Y (MonoidHom.id G) N.subtype I β back)
    (eq : F.A = D.act)

namespace Block
variable (b : Block D H B J)

theorem scale (stable : D.Stable B) (z : Euclid J) (fix : ∀ h, b.ρ h z = z)
    (t : H) (g : G) (n : ℕ) {u} (hu : u ∈ Ann B) :
    b.χ t ^ n * ⟪u,D.act g (b.j z)⟫ = ⟪u,D.act (g*t.val^n) (b.j z)⟫ := by
  rw [← Subgroup.coe_pow,b.test stable hu g (t^n),fix,map_pow]

theorem rectangle (i : G) {u : Euclid P} {z : Euclid J} (pos : 0 < ⟪u,D.act i (b.j z)⟫) :
    ∃ O ∈ 𝓝 u, ∃ W ∈ 𝓝 z, ∀ v ∈ O, ∀ w ∈ W, 0 < ⟪v,D.act i (b.j w)⟫ := by
  have op : IsOpen {p : Euclid P × Euclid J | 0 < ⟪p.1,D.act i (b.j p.2)⟫} :=
    isOpen_lt continuous_const (continuous_fst.inner
      ((D.act i).continuous.comp (b.j.continuous.comp continuous_snd)))
  obtain ⟨O,ho,W,hw,sub⟩ := mem_nhds_prod_iff.mp (op.mem_nhds (x := (u,z)) pos)
  exact ⟨O,ho,W,hw,fun v hv w hw' => sub (a := (v,w)) ⟨hv,hw'⟩⟩

variable [H.Normal] [H.FiniteIndex]

include eq in
theorem turn_sector (stable : D.Stable B) (i : G) {u : Euclid P}
    (p : H) (x : Euclid J)
    (plus : 0 < ⟪u,D.act i (b.j x)⟫) (minus : 0 < ⟪u,D.act i (b.j (b.ρ p⁻¹ (-x)))⟫) :
    ∃ O ∈ 𝓝 u, ∀ K : Set (Euclid P), IsCompact K → K.Nonempty → K ⊆ Ann B →
      K ⊆ O → F.Sector i K := by
  obtain ⟨O,ho,W,hw,gain⟩ := b.rectangle i plus
  obtain ⟨O',ho',W',hw',gain'⟩ := b.rectangle i minus
  obtain ⟨one,col⟩ := colour_turns b.ρ _ _ hw hw'
  refine ⟨_,inter_mem ho ho',fun K ck nk sk ok =>
    ⟨ck,fun _ h => (sk h).1,nk,_,one,col,.inl ⟨p,b.j x,?_,?_⟩⟩⟩
  · intro e
    simp [e] at plus
  rintro _ ⟨h,rfl,hx,hy⟩ v hv
  obtain ⟨vo,vo'⟩ := ok hv
  rw [eq]
  change 0 < ⟪v,D.act (i*h.val) (b.j x)⟫ ∧ 0 < ⟪v,D.act (i*h.val*p.val⁻¹) (-(b.j x))⟫
  rw [b.test stable (sk hv),← map_neg,← Subgroup.coe_inv,b.test stable (sk hv),
    b.test stable (sk hv)]
  exact ⟨mul_pos (b.pos _) (gain _ vo _ hx),
    mul_pos (b.pos _) (mul_pos (b.pos _) (gain' _ vo' _ hy))⟩

include eq in
theorem scale_sector [Finite (Abelianization G)] (stable : D.Stable B) (i : G)
    {u : Euclid P} (z : Euclid J) (nz : z ≠ 0) (fix : ∀ h, b.ρ h z = z)
    (pos : 0 < ⟪u,D.act i (b.j z)⟫) :
    ∃ O ∈ 𝓝 u, ∀ K : Set (Euclid P), IsCompact K → K.Nonempty → K ⊆ Ann B →
      K ⊆ O → F.Sector i K := by
  obtain ⟨t,p,gt⟩ := split_character b.χ b.pos (b.free z nz fix)
  let s := rotate H p⁻¹ t
  let φ := QuotientGroup.mk' H
  have op : IsOpen {v | 0 < ⟪v,D.act i (b.j z)⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  refine ⟨_,op.mem_nhds pos,fun K ck nk sk ok =>
    ⟨ck,fun _ h => (sk h).1,nk,{h | φ h = 1},map_one φ,fun S _ => colour_kernel φ S,
      .inr ⟨b.χ t,b.χ s,t,p,b.j z,D.act p (b.j z),D.act p⁻¹ (b.j z),b.pos _,gt,?_⟩⟩⟩
  intro h hh v hv
  have mem : h ∈ H := (QuotientGroup.eq_one_iff h).mp hh
  rw [eq]
  simp only [MonoidHom.id_apply]
  constructor
  · rw [show h = (⟨h,mem⟩ : H).val from rfl,b.test stable (sk hv),fix]
    exact mul_pos (b.pos _) (ok hv)
  intro n
  have e : s.val^n = p⁻¹ * t.val^n * p := by
    change (p⁻¹ * t.val * (p⁻¹)⁻¹)^n = _
    rw [conj_pow,inv_inv]
  constructor
  · rw [b.scale stable z fix t _ n (sk hv),← D.act_mul]
    congr 2
    group
  · rw [← D.act_mul,b.scale stable z fix s _ n (sk hv),e]
    congr 2
    group

include eq in
theorem local_sector [Finite (Abelianization G)] (stable : D.Stable B) (i : G)
    {u : Euclid P} (w : Euclid J) (hit : ⟪u,D.act i (b.j w)⟫ ≠ 0) :
    ∃ O ∈ 𝓝 u, ∀ K : Set (Euclid P), IsCompact K → K.Nonempty → K ⊆ Ann B →
      K ⊆ O → F.Sector i K := by
  let f := (innerSL ℝ u).comp ((D.act i).comp b.j)
  let z := (InnerProductSpace.toDual ℝ (Euclid J)).symm f
  have val (v : Euclid J) : ⟪z,v⟫ = ⟪u,D.act i (b.j v)⟫ :=
    InnerProductSpace.toDual_symm_apply
  have nz : z ≠ 0 := by
    intro e
    rw [← val,e,inner_zero_left] at hit
    exact hit rfl
  by_cases fix : ∀ h, b.ρ h z = z
  · apply b.scale_sector F eq stable i z nz fix
    rw [← val,real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)
  push Not at fix
  obtain ⟨p,hp⟩ := fix
  obtain ⟨a,c⟩ := turn_positive b.ρ p z hp
  exact b.turn_sector F eq stable i p (z - b.ρ p z) (by rwa [← val]) (by rwa [← val])

end Block

include eq in
theorem from_blocks [Finite (Abelianization G)]
    (blocks : HasBlocks D) (i : G) : Layers (F.Sector i) (Metric.sphere (0 : Euclid P) 1) := by
  have aux (B : Submodule ℝ (Euclid P)) (stable : D.Stable B) : Layers (F.Sector i) (Ann B) := by
    induction B using (IsNoetherian.wf (inferInstance : IsNoetherian ℝ (Euclid P))).induction with
    | ind B ih =>
      by_cases top : B = ⊤
      · have empty : Ann B = ∅ := by
          apply eq_empty_of_forall_notMem
          intro u hu
          have val := hu.2 u (by simp [top])
          have unit : ‖u‖ = 1 := by simpa using hu.1
          simp [unit] at val
        rw [empty]
        exact .empty
      obtain ⟨H,nh,fh,J,fj,b,v,out⟩ := blocks B stable top
      obtain ⟨C,gt,st,detect⟩ := b.more stable v out
      refine .next (ih C gt st) (ann_compact B) ?_
      intro K ck sk
      apply compact_pieces ck
      intro u hu
      obtain ⟨a,z,hit⟩ := detect u (sk hu) i
      obtain ⟨O,ho,test⟩ := a.local_sector F eq stable i z hit
      exact ⟨O,ho,fun W cw nw sw => test W cw nw (fun _ h => (sk (sw h)).1)⟩
  have bot : Ann (⊥ : Submodule ℝ (Euclid P)) = Metric.sphere (0 : Euclid P) 1 := by
    ext; simp [Ann]
  rw [← bot]
  exact aux ⊥ (by intro g v hv; simp at hv; simp [hv])

end Poly
