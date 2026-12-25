module

public import Order.Euclidean.Holonomy
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Identification of the kernel with the full translation lattice. -/

@[expose] public section
noncomputable section
open Set
namespace Bieberbach
variable {V : Type*} [NormedAddCommGroup V]

def translate (v : V) : V ≃ᵢ V := IsometryEquiv.addRight v

@[simp] lemma translate_apply (v w : V) : translate v w = w + v := rfl

@[simp] lemma translate_zero : translate (0 : V) = 1 := by ext; simp

lemma translate_add (v w : V) : translate (v + w) = translate v * translate w := by
  ext x
  rw [IsometryEquiv.mul_apply, translate_apply, translate_apply, translate_apply]
  abel

lemma translate_neg (v : V) : translate (-v) = (translate v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← translate_add, neg_add_cancel, translate_zero]

variable [InnerProductSpace ℝ V]

lemma op_translate (v : V) : op (translate v) = 1 := by
  ext x
  rw [op_apply, translate_apply, translate_apply, zero_add, add_sub_cancel_right]
  rfl

lemma linear_eq_one (g : V ≃ᵢ V) : linear g = 1 ↔ translate (g 0) = g := by
  rw [← turn_eq_zero, turn, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    ext x
    rw [translate_apply, affine g x, h]
    rfl
  · intro h
    exact h ▸ op_translate (g 0)

lemma translate_isometry : Isometry (translate (V := V)) := by
  apply isometry_iff_dist_eq.mpr
  intro v w
  rw [dist_motion, translate_apply, translate_apply, zero_add, zero_add,
    op_translate, op_translate, sub_self, norm_zero, max_eq_left dist_nonneg]

variable (G : Subgroup (V ≃ᵢ V))

/-- Exactly those vectors whose translations belong to the given subgroup. -/
def vectors : Submodule ℤ V :=
  AddSubgroup.toIntSubmodule {
    carrier := {v | translate v ∈ G}
    zero_mem' := by change translate (0 : V) ∈ G; rw [translate_zero]; exact G.one_mem
    add_mem' := by
      intro v w hv hw
      change translate (v + w) ∈ G
      rw [translate_add]
      exact G.mul_mem hv hw
    neg_mem' := by
      intro v hv
      change translate (-v) ∈ G
      rw [translate_neg]
      exact G.inv_mem hv }

omit [InnerProductSpace ℝ V] in
lemma mem_vectors (v : V) : v ∈ vectors G ↔ translate v ∈ G := Iff.rfl

/-- The subgroup of translations and its lattice of displacement vectors are isomorphic. -/
def translationEquiv : Multiplicative (vectors G) ≃* translations G where
  toFun v := ⟨⟨translate v.toAdd.val, v.toAdd.property⟩,
    (linear_eq_one (translate v.toAdd.val)).mpr (by simp)⟩
  invFun g := Multiplicative.ofAdd ⟨g.val.val 0, by
    rw [mem_vectors, (linear_eq_one _).mp ((mem_translations G _).mp g.property)]
    exact g.val.property⟩
  left_inv v := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact zero_add v.toAdd.val
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact (linear_eq_one _).mp ((mem_translations G _).mp g.property)
  map_mul' v w := by
    apply Subtype.ext
    apply Subtype.ext
    exact translate_add v.toAdd.val w.toAdd.val

variable [DiscreteTopology G]

instance discrete_vectors : DiscreteTopology (vectors G) :=
  DiscreteTopology.preimage_of_continuous_injective (G : Set (V ≃ᵢ V))
    translate_isometry.continuous translate_isometry.injective

variable [FiniteDimensional ℝ V]

theorem lattice (hG : Cobounded G) : IsZLattice ℝ (vectors G) := by
  let S := Submodule.span ℝ (vectors G : Set V)
  have : IsClosed (S : Set V) := S.closed_of_finiteDimensional
  have hz (g : V ≃ᵢ V) (hg : g ∈ G) (ht : turn g ≤ 1 / 16) : ‖S.mkQL (g 0)‖ ≤ 0 := by
    have hv : g 0 ∈ vectors G := (mem_vectors G _).mpr (by
      rw [(linear_eq_one g).mp (small_translation G hG g hg ht)]
      exact hg)
    have he : S.mkQL (g 0) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span hv)
    rw [he, norm_zero]
  constructor
  apply eq_top_iff.mpr
  intro v _
  exact (Submodule.Quotient.mk_eq_zero S).mp (vanish_on_net G hG S.mkQL hz v)

theorem first_of_cobounded (hG : Cobounded G) :
    (translations G).FiniteIndex ∧ IsZLattice ℝ (vectors G) ∧
    Module.finrank ℤ (vectors G) = Module.finrank ℝ V := by
  let hl := lattice G hG
  exact ⟨finite_index G hG, hl, ZLattice.rank ℝ (vectors G)⟩

/-- Bieberbach's first theorem, with torsion allowed. -/
theorem first [CompactSpace ((V ≃ᵢ V) ⧸ G)] :
    (translations G).FiniteIndex ∧ IsZLattice ℝ (vectors G) ∧
    Module.finrank ℤ (vectors G) = Module.finrank ℝ V :=
  first_of_cobounded G (covering_radius G)

end Bieberbach
