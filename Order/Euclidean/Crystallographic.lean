module

public import Order.Euclidean.EuclideanMotion

/-! The two metric consequences of the topological hypotheses. -/

@[expose] public section
noncomputable section
open Set Metric
namespace Bieberbach
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (G : Subgroup (V ≃ᵢ V))

/-- A discrete subgroup has a uniform separation, by left invariance of the metric. -/
lemma separated [DiscreteTopology G] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ G, ∀ b ∈ G, dist a b < ε → a = b := by
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({1} : Set G)) 1 rfl
  refine ⟨ε, he, fun a ha b hb h => ?_⟩
  let u : G := ⟨b⁻¹ * a, G.mul_mem (G.inv_mem hb) ha⟩
  have hu : u = 1 := hs (show u ∈ ball (1 : G) ε from by
    change dist (b⁻¹ * a) 1 < ε
    rwa [dist_inv_mul])
  exact (inv_mul_eq_one.mp (congrArg Subtype.val hu)).symm

/-- There are only finitely many group elements with bounded displacement of zero. -/
lemma finite_shifts [FiniteDimensional ℝ V] [DiscreteTopology G] (R : ℝ) :
    {g : V ≃ᵢ V | g ∈ G ∧ ‖g 0‖ ≤ R}.Finite := by
  classical
  obtain ⟨ε, he, hs⟩ := separated G
  let s := {g : V ≃ᵢ V | g ∈ G ∧ ‖g 0‖ ≤ R}
  have hb (g : s) : ‖coords g.val‖ ≤ max R 1 :=
    max_le_max g.property.2 (op_bound g.val)
  obtain ⟨t, ht⟩ := finite_net _ hb he
  refine (t.finite_toSet.image (fun i : s => i.val)).subset ?_
  intro a ha
  obtain ⟨b, hb', hab⟩ := ht ⟨a, ha⟩
  exact ⟨b, hb', (hs a ha.1 b.val b.property.1 hab).symm⟩

/-- Cocompactness stated as compactness of the space of left cosets in Isom(V). -/
lemma covering_radius [CompactSpace ((V ≃ᵢ V) ⧸ G)] :
    ∃ R : ℝ, ∀ x : V, ∃ g ∈ G, dist (g 0) x ≤ R := by
  let q : (V ≃ᵢ V) → ((V ≃ᵢ V) ⧸ G) := QuotientGroup.mk
  let U (r : ℝ) := q '' {a | ‖a 0‖ < r}
  have ho (r : ℝ) : IsOpen (U r) :=
    QuotientGroup.isOpenMap_coe _ (isOpen_lt continuous_shift.norm continuous_const)
  have hd : Directed (· ⊆ ·) U := by
    apply Monotone.directed_le
    intro r s hrs
    exact image_mono fun _ h => lt_of_lt_of_le h hrs
  have hc : univ ⊆ ⋃ r, U r := by
    intro y _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨‖a 0‖ + 1, a, lt_add_one ‖a 0‖, rfl⟩
  obtain ⟨R, hR⟩ := isCompact_univ.elim_directed_cover U ho hc hd
  refine ⟨R, fun x => ?_⟩
  let a := IsometryEquiv.addRight (-x)
  obtain ⟨b, hb, e⟩ := hR (mem_univ (q a))
  refine ⟨a⁻¹ * b, QuotientGroup.eq.mp e.symm, ?_⟩
  rw [← a.dist_eq, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self,
      show a x = 0 from add_neg_cancel x, dist_zero_right]
  exact le_of_lt hb

end Bieberbach
