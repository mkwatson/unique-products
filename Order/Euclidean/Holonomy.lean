module

public import Order.Euclidean.SmallMotions
public import Mathlib.GroupTheory.Index

/-! Small rotations give a coarse net of orbit points. Commutativity makes each
small rotation trivial, giving a finite point group. -/

@[expose] public section
noncomputable section
open Set
namespace Bieberbach
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (G : Subgroup (V ≃ᵢ V))

def point : G →* (V ≃ₗᵢ[ℝ] V) := linear.comp G.subtype

def translations : Subgroup G := (point G).ker

lemma mem_translations (g : G) :
    g ∈ translations G ↔ linear g.val = 1 := Iff.rfl

variable [FiniteDimensional ℝ V]

lemma finite_turn_net :
    ∃ t : Finset G, ∀ g : G, ∃ k ∈ t, turn (g.val * k.val⁻¹) ≤ 1 / 16 := by
  obtain ⟨t, ht⟩ := finite_net (fun g : G => op g.val) (fun g => op_bound g.val)
    (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨t, fun g => ?_⟩
  obtain ⟨k, hk, h⟩ := ht g
  rw [dist_eq_norm] at h
  exact ⟨k, hk, by rw [turn_mul_inv]; exact h.le⟩

/-- Metric cocompactness of the orbit. -/
def Cobounded (G : Subgroup (V ≃ᵢ V)) : Prop :=
  ∃ R : ℝ, ∀ v : V, ∃ g ∈ G, dist (g 0) v ≤ R

/-- Turn g into a small motion by right multiplication by one of finitely many
corrections. This moves g(0) only a bounded distance. -/
lemma small_cover (hG : Cobounded G) :
    ∃ C : ℝ, ∀ v : V, ∃ g ∈ G, turn g ≤ 1 / 16 ∧ dist (g 0) v ≤ C := by
  obtain ⟨R, hR⟩ := hG
  obtain ⟨t, ht⟩ := finite_turn_net G
  obtain ⟨B, hB⟩ := (t.finite_toSet.image (fun g : G => ‖g.val 0‖)).bddAbove
  refine ⟨B + R, fun v => ?_⟩
  obtain ⟨a, ha, hav⟩ := hR v
  obtain ⟨k, hk, h⟩ := ht ⟨a, ha⟩
  refine ⟨a * k.val⁻¹, G.mul_mem ha (G.inv_mem k.property), h, ?_⟩
  apply (dist_triangle _ (a 0) _).trans
  rw [IsometryEquiv.mul_apply, a.dist_eq, dist_zero_right, shift_inv]
  exact add_le_add (hB (mem_image_of_mem _ hk)) hav

/-- A linear map bounded on a net must vanish, by homogeneity. -/
lemma vanish_on_net {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hG : Cobounded G) (f : V →L[ℝ] W) {D : ℝ}
    (hb : ∀ g ∈ G, turn g ≤ 1 / 16 → ‖f (g 0)‖ ≤ D) (v : V) : f v = 0 := by
  obtain ⟨C, hC⟩ := small_cover G hG
  have h (w : V) : ‖f w‖ ≤ ‖f‖ * C + D := by
    obtain ⟨g, hg, ht, hd⟩ := hC w
    rw [dist_comm, dist_eq_norm] at hd
    have e := f.le_opNorm_of_le hd
    rw [map_sub] at e
    exact (norm_le_norm_sub_add (f w) (f (g 0))).trans (add_le_add e (hb g hg ht))
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖f‖ * C + D) / ‖f v‖)
  have hh := h ((n : ℝ) • v)
  rw [map_smul, norm_smul, Real.norm_natCast] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ (norm_pos_iff.mpr ne)).mp hn)

variable [DiscreteTopology G]

/-- Small motions commute, so the displacement of x is bounded on their orbit. -/
theorem small_translation (hG : Cobounded G) (x : V ≃ᵢ V) (hx : x ∈ G)
    (tx : turn x ≤ 1 / 16) : linear x = 1 := by
  have h (y : V ≃ᵢ V) (hy : y ∈ G) (ty : turn y ≤ 1 / 16) :
      ‖(op x - 1) (y 0)‖ ≤ 2 * ‖x 0‖ := by
    have eq : (x * y) 0 = (y * x) 0 :=
      congrArg (fun a : V ≃ᵢ V => a 0) (small_commute x y G hx hy tx ty).eq
    rw [shift_mul, shift_mul] at eq
    change ‖op x (y 0) - y 0‖ ≤ _
    have e : op x (y 0) - y 0 = op y (x 0) - x 0 := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact eq
    rw [e]
    exact (norm_sub_le _ _).trans (by rw [op_norm, two_mul])
  have e : op x - 1 = 0 := ContinuousLinearMap.ext (vanish_on_net G hG _ h)
  exact (turn_eq_zero x).mp (norm_eq_zero.mpr e)

/-- Finiteness of the actual orthogonal image, with no bound on dimension. -/
theorem finite_point (hG : Cobounded G) : Finite (point G).range := by
  obtain ⟨t, ht⟩ := finite_turn_net G
  suffices h : ((point G).range : Set (V ≃ₗᵢ[ℝ] V)).Finite from h
  refine (t.finite_toSet.image (point G)).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk, hd⟩ := ht g
  have e := small_translation G hG _ (G.mul_mem g.property (G.inv_mem k.property)) hd
  rw [map_mul, map_inv] at e
  exact ⟨k, hk, (mul_inv_eq_one.mp e).symm⟩

theorem finite_index (hG : Cobounded G) : (translations G).FiniteIndex := by
  let := finite_point G hG
  exact Subgroup.finiteIndex_ker (point G)

end Bieberbach
