module
public import Order.Polycyclic.Reduction.Cut

/-! Colouring a finite prefix by cosets and finitely many directions of
an orthogonal action. The action need not have finite image. -/
@[expose] public section
noncomputable section
namespace Poly
open Set Filter Topology
open scoped RealInnerProductSpace
variable {G W : Type} [Group G] {H : Subgroup G} [H.Normal] [H.FiniteIndex]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Extend a colouring of H to one on all conjugates required by the prefix. -/
theorem colour_over {ι : Type} [Finite ι] (c : H → ι) (U : Set G)
    (same : ∀ a b : H, c a = c b → (a*b⁻¹ : H).val ∈ U) {S : Set G} (fs : S.Finite) :
    Colourable S U := by
  classical
  let q := QuotientGroup.mk' H
  choose r hr using QuotientGroup.mk'_surjective H
  have mem (g : G) : g * (r (q g))⁻¹ ∈ H := by
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,hr]
    exact mul_inv_cancel _
  let k (g : G) : H := ⟨_,mem g⟩
  let _ : Finite S := fs
  let ι' := S → (G ⧸ H) × ι
  refine ⟨ι',Fintype.ofFinite ι',fun g s => (q (s.val⁻¹*g),c (k (s.val⁻¹*g))),?_⟩
  intro s hs x y eq
  have e : (q (s⁻¹*x),c (k (s⁻¹*x))) = (q (s⁻¹*y),c (k (s⁻¹*y))) :=
    congrFun eq ⟨s,hs⟩
  have p := same _ _ (congrArg Prod.snd e)
  have t : q (s⁻¹*x) = q (s⁻¹*y) := congrArg Prod.fst e
  convert p using 1
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,k,t]
  group

variable (ρ : H →* (W ≃ₗᵢ[ℝ] W))

omit [H.Normal] [H.FiniteIndex] [FiniteDimensional ℝ W] in
theorem ortho_mul (a b : H) (w : W) : ρ (a*b) w = ρ a (ρ b w) := by
  rw [map_mul]; rfl

omit [H.Normal] [H.FiniteIndex] [FiniteDimensional ℝ W] in
theorem ortho_one (w : W) : ρ 1 w = w := by rw [map_one]; rfl

omit [H.Normal] [H.FiniteIndex] in
theorem colour_vector (w : W) {O : Set W} (ho : O ∈ 𝓝 w) :
    ∃ (ι : Type) (_ : Finite ι) (c : H → ι), ∀ a b, c a = c b → ρ (a*b⁻¹) w ∈ O := by
  obtain ⟨ε,pε,sub⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨B,_,fb,cover⟩ := (isCompact_sphere (0:W) ‖w‖).finite_cover_balls (half_pos pε)
  have key (a : H) : ∃ z : B, dist (ρ a⁻¹ w) (z : W) < ε / 2 := by
    have h : ρ a⁻¹ w ∈ Metric.sphere (0:W) ‖w‖ := by simp
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cover h)
    obtain ⟨hz,d⟩ := mem_iUnion.mp hz
    exact ⟨⟨z,hz⟩,d⟩
  choose c hc using key
  refine ⟨B,fb,c,fun a b e => sub ?_⟩
  have d := dist_triangle (ρ b⁻¹ w) (c a : W) (ρ a⁻¹ w)
  have eq : dist (ρ (a*b⁻¹) w) w = dist (ρ b⁻¹ w) (ρ a⁻¹ w) := by
    rw [← (ρ a).isometry.dist_eq (ρ b⁻¹ w) (ρ a⁻¹ w),← ortho_mul,← ortho_mul,
      mul_inv_cancel,ortho_one]
  have h := hc b
  rw [← e] at h
  rw [Metric.mem_ball,eq]
  rw [dist_comm (c a : W)] at d
  linarith [hc a]

def tinyTurns (x y : W) (O U : Set W) : Set G :=
  {g | ∃ h : H, h.val = g ∧ ρ h x ∈ O ∧ ρ h y ∈ U}

theorem colour_turns (x y : W) {O U : Set W} (ho : O ∈ 𝓝 x) (hu : U ∈ 𝓝 y) :
    1 ∈ tinyTurns ρ x y O U ∧ ∀ S : Set G, S.Finite → Colourable S (tinyTurns ρ x y O U) := by
  obtain ⟨ι,fi,c,hc⟩ := colour_vector ρ x ho
  obtain ⟨κ,fk,d,hd⟩ := colour_vector ρ y hu
  refine ⟨⟨1,rfl,by rw [ortho_one]; exact mem_of_mem_nhds ho,
    by rw [ortho_one]; exact mem_of_mem_nhds hu⟩,fun S fs => ?_⟩
  exact colour_over (fun a => (c a,d a)) (tinyTurns ρ x y O U) (fun a b e =>
    ⟨_,rfl,hc a b (congrArg Prod.fst e),hd a b (congrArg Prod.snd e)⟩) fs

omit [H.Normal] [H.FiniteIndex] [FiniteDimensional ℝ W] in
theorem turn_positive (p : H) (z : W) (move : ρ p z ≠ z) :
    0 < ⟪z,z - ρ p z⟫ ∧ 0 < ⟪z,ρ p⁻¹ (-(z - ρ p z))⟫ := by
  have pos : 0 < ‖z - ρ p z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (Ne.symm move)))
  rw [norm_sub_sq_real,(ρ p).norm_map] at pos
  have e : ⟪z,ρ p⁻¹ z⟫ = ⟪z,ρ p z⟫ := by
    rw [← (ρ p).inner_map_map z (ρ p⁻¹ z),← ortho_mul,mul_inv_cancel,ortho_one,real_inner_comm]
  rw [map_neg,map_sub,← ortho_mul,inv_mul_cancel,ortho_one,inner_neg_right,
    inner_sub_right,inner_sub_right,e,real_inner_self_eq_norm_sq]
  constructor <;> linarith

/-- The nonconstant positive character and one of its translates disagree. -/
theorem split_character [Finite (Abelianization G)] (χ : H →* ℝ) (pos : ∀ a, 0 < χ a)
    (nt : χ ≠ 1) : ∃ (t : H) (p : G), χ (rotate H p⁻¹ t) < χ t := by
  by_contra! bad
  have inv (g : G) (h : H) : χ (rotate H g h) = χ h := by
    apply le_antisymm
    · simpa [← rotate_mul,rotate_one] using bad (rotate H g h) g
    simpa using bad h g⁻¹
  apply nt
  ext h
  have h0 := invariant_zero (fun a => Real.log (χ a))
    (fun a b => by rw [map_mul, Real.log_mul (pos _).ne' (pos _).ne'])
    (fun g a => by rw [inv]) h
  exact Real.log_injOn_pos (pos h) (show (0:ℝ) < 1 by norm_num) (h0.trans Real.log_one.symm)

end Poly
