module
public import Order.Polycyclic.Displacement
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Separating positive characters. We take even powers in (8) to keep all
coefficients rational expressions in the two scale factors. -/

@[expose] public section
namespace Poly
open scoped RealInnerProductSpace
open Set Filter Topology
variable {G Q M L V : Type} [Group G] [Group Q] [Group M] [Group L]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : Geometry L V} {π : G →* M} {f : L →* M} {I : Set M}
  {β : G →* Q} {back : M → Q → Prop} {i : M} {K : Set V}

theorem separate {x y a c u v : ℝ} (py : 0 < y) (gt : y < x) (n : ℕ)
    (hu : x^(2*n) * u = c) (hv : y^(2*n) * v = a)
    (gain : 0 < a - (y/x)^n * c) : 0 < -(u - (y/x)^n*v) := by
  have px := py.trans gt
  let b := (y/x)^n
  have h : b^2 * x^(2*n) = y^(2*n) := by
    unfold b
    rw [div_pow,div_pow,mul_comm 2 n,pow_mul,pow_mul]
    exact div_mul_cancel₀ _ (by positivity)
  have p : 0 < b * x^(2*n) := by unfold b; positivity
  apply pos_of_mul_pos_right _ p.le
  calc
    0 < a - b*c := gain
    _ = b * x^(2*n) * -(u - b*v) := by rw [← hu,← hv,← h]; ring

/-- Uniformity in a compact set of covectors after fixing a perturbation vector. -/
theorem small_error {x y : ℝ} (py : 0 < y) (gt : y < x) (ck : IsCompact K)
    (sk : K ⊆ Metric.sphere (0:V) 1) (nk : K.Nonempty)
    (a c : V) (h : ∀ u ∈ K, 0 < ⟪u,a⟫) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ K, 0 < ⟪u,a⟫ - (y/x)^n * ⟪u,c⟫ := by
  have co : Continuous (fun u : V => ⟪u,a⟫) := continuous_id.inner continuous_const
  obtain ⟨w,hw,low⟩ := ck.exists_isMinOn nk co.continuousOn
  have px := py.trans gt
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos py px).le
    ((div_lt_one px).mpr gt)).mul_const ‖c‖
  rw [zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (h w hw))] with n tiny
  intro u hu
  have unit : ‖u‖ = 1 := by simpa using sk hu
  have le := (le_abs_self _).trans (abs_real_inner_le_norm u c)
  rw [unit,one_mul] at le
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left le (by positivity)).trans_lt
    (lt_of_lt_of_le tiny (low hu)))

/-- On each compact piece, either a fixed turn works, or two unequal positive
weights are visible. Only the tested pairings are specified, so arbitrary
components in earlier layers are allowed. -/
def Frame.Sector (F : Frame H π f I β back) (i : M) (K : Set V) : Prop :=
  IsCompact K ∧ K ⊆ Metric.sphere (0:V) 1 ∧ K.Nonempty ∧
  ∃ U : Set G, 1 ∈ U ∧ (∀ S : Set G, S.Finite → Colourable S U) ∧
  ((∃ (p : G) (w : V), w ≠ 0 ∧ ∀ h ∈ U, ∀ u ∈ K,
      0 < ⟪u,F.A (i * π h) w⟫ ∧ 0 < ⟪u,F.A (i * π h * (π p)⁻¹) (-w)⟫) ∨
   (∃ (x y : ℝ) (t p : G) (a b c : V), 0 < y ∧ y < x ∧
    ∀ h ∈ U, ∀ u ∈ K, 0 < ⟪u,F.A (i * π h) a⟫ ∧
      ∀ n : ℕ, let R := F.A (i * π h * (π (t^n * p))⁻¹)
               x^n * ⟪u,R a⟫ = ⟪u,F.A (i * π h) c⟫ ∧
               y^n * ⟪u,R b⟫ = ⟪u,F.A (i * π h) a⟫))

variable {F : Frame H π f I β back}

theorem Frame.Sector.directions (d : F.Sector i K) : F.Directions i K := by
  obtain ⟨ck,sk,nk,U,one,col,choice⟩ := d
  refine ⟨ck,sk,U,col,fun E fe sub => ?_⟩
  rcases choice with ⟨p,w,nw,pair⟩ | ⟨x,y,t,p,a,b,c,py,gt,scaled⟩
  · exact ⟨p,w,nw,fun h hh => pair h (sub hh)⟩
  let R := fun h => F.A (i * π h)
  have good (z : V) : ∀ᶠ n : ℕ in atTop, ∀ h ∈ insert 1 E, ∀ u ∈ K,
      0 < ⟪u,R h a⟫ - (y/x)^n * ⟪u,R h z⟫ := by
    apply (fe.insert 1).eventually_all.mpr
    intro h hh
    have hu := (Set.insert_subset one sub) hh
    exact small_error py gt ck sk nk _ _ fun u um => (scaled h hu u um).1
  obtain ⟨n,gb,gc⟩ := ((good b).and (good c)).exists
  let w := a - (y/x)^n • b
  have gain (h : G) (hh : h ∈ insert 1 E) (u : V) (hu : u ∈ K) : 0 < ⟪u,R h w⟫ := by
    unfold w
    rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right]
    exact gb h hh u hu
  refine ⟨t^(2*n)*p,w,?_,fun h hh u hu => ⟨gain _ (Set.mem_insert_of_mem _ hh) _ hu,?_⟩⟩
  · obtain ⟨u,hu⟩ := nk
    intro eq
    have pos := gain 1 (Set.mem_insert _ _) _ hu
    simp [eq] at pos
  · obtain ⟨ha,hb⟩ := (scaled h (sub hh) u hu).2 (2*n)
    unfold w
    rw [map_neg,map_sub,map_smul,inner_neg_right,inner_sub_right,real_inner_smul_right]
    exact separate py gt n ha hb (gc h (Set.mem_insert_of_mem _ hh) u hu)

theorem Frame.sectors (hi : i ∈ I) (l : Layers (F.Sector i) K) :
    Layers (Piece H π f I β back i) K := by
  apply F.layers hi
  induction l with
  | empty => exact .empty
  | next _ compact cover ih =>
    refine .next ih compact ?_
    intro A ca sa
    obtain ⟨D,fd,sub,sec⟩ := cover A ca sa
    exact ⟨D,fd,sub,fun W hw => (sec W hw).directions⟩

end Poly
