module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Tactic.Linarith

/-! Euclidean motions in the translation and orthogonal coordinates. -/

@[expose] public section
noncomputable section
open Set Metric
namespace Bieberbach
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The orthogonal part, obtained from Mazur–Ulam for the entire isometry group. -/
def linear : (V ≃ᵢ V) →* (V ≃ₗᵢ[ℝ] V) where
  toFun g := g.toRealLinearIsometryEquiv
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    change (g * h).toRealLinearIsometryEquiv x =
      g.toRealLinearIsometryEquiv (h.toRealLinearIsometryEquiv x)
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply (g * h),
        IsometryEquiv.toRealLinearIsometryEquiv_apply h, map_sub]
    simp

/-- The same linear part in the normed algebra of continuous endomorphisms. -/
def op : (V ≃ᵢ V) →* (V →L[ℝ] V) where
  toFun g := (linear g : V →L[ℝ] V)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable (g h : V ≃ᵢ V)

lemma op_apply (x : V) : op g x = g x - g 0 :=
  g.toRealLinearIsometryEquiv_apply x

lemma affine (x : V) : g x = op g x + g 0 := by rw [op_apply, sub_add_cancel]

lemma shift_mul : (g * h) 0 = op g (h 0) + g 0 :=
  affine g _

@[simp] lemma op_norm (v : V) : ‖op g v‖ = ‖v‖ := (linear g).norm_map v

lemma op_bound : ‖op g‖ ≤ 1 := (linear g).toLinearIsometry.norm_toContinuousLinearMap_le

@[simp] lemma op_left (f : V →L[ℝ] V) : ‖op g * f‖ = ‖f‖ :=
  ContinuousLinearMap.opNorm_linearIsometryEquiv_mul (linear g) f

@[simp] lemma op_right (f : V →L[ℝ] V) : ‖f * op g‖ = ‖f‖ :=
  ContinuousLinearMap.opNorm_mul_linearIsometryEquiv f (linear g)

omit [InnerProductSpace ℝ V] in
lemma shift_inv : ‖g⁻¹ 0‖ = ‖g 0‖ := by
  rw [← dist_zero_right, ← g.dist_eq, IsometryEquiv.apply_inv_self, dist_zero_left]

def turn (g : V ≃ᵢ V) : ℝ := ‖op g - 1‖

lemma turn_nonneg : 0 ≤ turn g := norm_nonneg _

lemma turn_eq_zero : turn g = 0 ↔ linear g = 1 := by
  rw [turn, norm_eq_zero, sub_eq_zero]
  constructor
  · intro e
    ext x
    exact DFunLike.congr_fun e x
  · intro e
    change (linear g : V →L[ℝ] V) = 1
    rw [e]
    rfl

lemma turn_le (x : V) : ‖op g x - x‖ ≤ turn g * ‖x‖ := (op g - 1).le_opNorm x

lemma turn_mul_inv : turn (g * h⁻¹) = ‖op g - op h‖ := by
  rw [turn, ← op_right h, sub_mul, one_mul, ← map_mul, inv_mul_cancel_right]

lemma turn_inv_mul : turn (g⁻¹ * h) = ‖op h - op g‖ := by
  rw [turn, ← op_left g, mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]

/-- The subspace metric from the standard product of translation and matrix coordinates. -/
def coords (g : V ≃ᵢ V) := (g 0, op g)

lemma coords_injective : Function.Injective (coords (V := V)) := by
  intro a b h
  obtain ⟨e, f⟩ := Prod.mk.inj h
  ext x
  rw [affine a, affine b, e, f]

scoped instance motionMetric : MetricSpace (V ≃ᵢ V) :=
  MetricSpace.induced coords coords_injective inferInstance

lemma dist_motion : dist g h = max (dist (g 0) (h 0)) ‖op g - op h‖ := by
  change max (dist (g 0) (h 0)) (dist (op g) (op h)) = _
  rw [dist_eq_norm (op g)]

lemma dist_inv_mul : dist (g⁻¹ * h) 1 = dist h g := by
  have he : ‖(g⁻¹ * h) 0‖ = dist (h 0) (g 0) := by
    rw [← dist_zero_right, ← g.dist_eq, IsometryEquiv.mul_apply,
      IsometryEquiv.apply_inv_self]
  rw [dist_motion, dist_motion h, map_one, show (1 : V ≃ᵢ V) 0 = 0 from rfl,
    dist_zero_right, he, ← turn_inv_mul]
  rfl

lemma continuous_coords : Continuous (coords (V := V)) :=
  (show Isometry (coords (V := V)) from fun _ _ => rfl).continuous

lemma continuous_shift : Continuous (fun a : V ≃ᵢ V => a 0) :=
  continuous_coords.fst

lemma continuous_op : Continuous (op (V := V)) := continuous_coords.snd

scoped instance motionMul : ContinuousMul (V ≃ᵢ V) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : (V ≃ᵢ V) × (V ≃ᵢ V) => ((p.1 * p.2) 0, op (p.1 * p.2)))
    simp only [shift_mul, map_mul]
    exact (((continuous_op.comp continuous_fst).clm_apply
      (continuous_shift.comp continuous_snd)).add (continuous_shift.comp continuous_fst)).prodMk
        ((continuous_op.comp continuous_fst).mul (continuous_op.comp continuous_snd))

scoped instance motionGroup : IsTopologicalGroup (V ≃ᵢ V) where
  continuous_inv := by
    apply Metric.continuous_iff.mpr
    intro b ε he
    have hc : Continuous (fun a : V ≃ᵢ V => a * b⁻¹) := continuous_id.mul continuous_const
    obtain ⟨δ, hd, hh⟩ := Metric.continuous_iff.mp hc b ε he
    refine ⟨δ, hd, fun a ha => ?_⟩
    have e := hh a ha
    change dist (a * b⁻¹) (b * b⁻¹) < ε at e
    change dist a⁻¹ b⁻¹ < ε
    rw [dist_comm, ← dist_inv_mul, inv_inv]
    rwa [mul_inv_cancel] at e

/-- Finite approximation with centres in the given family, even when it is not closed. -/
lemma finite_net {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E] (f : ι → E)
    {C : ℝ} (hb : ∀ i, ‖f i‖ ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset ι, ∀ i, ∃ j ∈ t, dist (f i) (f j) < ε := by
  have h : Bornology.IsBounded (range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, forall_mem_range.mpr hb⟩
  obtain ⟨t, ht⟩ := h.isCompact_closure.elim_finite_subcover (fun i => ball (f i) ε)
    (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_closure_iff.mp hx ε he
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨t, fun i => ?_⟩
  obtain ⟨j, hj, hij⟩ := mem_iUnion₂.mp (ht (subset_closure (mem_range_self i)))
  exact ⟨j, hj, Metric.mem_ball.mp hij⟩

end Bieberbach
