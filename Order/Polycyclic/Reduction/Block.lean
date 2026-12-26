module
public import Order.Polycyclic.Reduction.Colours

/-! A real similarity action modulo a smaller subspace. No orthogonal
splitting of the ambient representation is required. -/
@[expose] public section
noncomputable section
namespace Poly
open Set Filter Topology
open scoped RealInnerProductSpace

variable {G P J : Type} [Group G] {N H : Subgroup G} [N.Normal] [Fintype P]

namespace Grid
variable (D : Grid N P)

omit [N.Normal] in
theorem determine (f g : Euclid P →L[ℝ] Euclid P) (h : ∀ a, f (D.v a) = g (D.v a))
    (v : Euclid P) : f v = g v := by
  classical
  suffices f.toLinearMap = g.toLinearMap from LinearMap.congr_fun this v
  apply (PiLp.basisFun 2 ℝ P).ext
  intro i
  obtain ⟨a,ha⟩ := D.onto (Pi.single (M := fun _ => ℤ) i 1)
  have e : D.v a = (PiLp.basisFun 2 ℝ P) i := by
    ext j
    by_cases ji : j = i <;> simp [Grid.v,ha,Pi.single_apply,ji]
  rw [← e]
  exact h a

theorem act_mul (g h : G) (v : Euclid P) :
    D.act (g*h) v = D.act g (D.act h v) := by
  apply D.determine (D.act (g*h)) ((D.act g).comp (D.act h)) _ v
  intro a
  rw [ContinuousLinearMap.comp_apply,D.act_v,D.act_v,D.act_v,rotate_mul]

theorem act_one (v : Euclid P) : D.act 1 v = v := by
  apply D.determine (D.act 1) (ContinuousLinearMap.id ℝ _) _ v
  intro a
  rw [D.act_v,rotate_one]
  rfl

def Stable (B : Submodule ℝ (Euclid P)) :=
  ∀ g : G, ∀ v ∈ B, D.act g v ∈ B

end Grid

/-- An irreducible nontrivial similarity block, specified by any linear
lift. Only the absence of a fixed vector is needed from irreducibility. -/
structure Block (D : Grid N P) (H : Subgroup G) (B : Submodule ℝ (Euclid P))
    (J : Type) [Fintype J] where
  j : Euclid J →L[ℝ] Euclid P
  χ : H →* ℝ
  pos : ∀ h, 0 < χ h
  ρ : H →* (Euclid J ≃ₗᵢ[ℝ] Euclid J)
  free : ∀ z : Euclid J, z ≠ 0 → (∀ h, ρ h z = z) → χ ≠ 1
  action : ∀ (h : H) z, D.act h (j z) - χ h • j (ρ h z) ∈ B

/-- The algebraic input. No geometry, coset choices or covectors occur here. -/
def HasBlocks (D : Grid N P) : Prop :=
  ∀ B : Submodule ℝ (Euclid P), D.Stable B → B ≠ ⊤ →
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∃ (J : Type) (_ : Fintype J) (b : Block D H B J) (z : Euclid J), b.j z ∉ B

def Ann (B : Submodule ℝ (Euclid P)) :=
  {u ∈ Metric.sphere (0 : Euclid P) 1 | ∀ v ∈ B, ⟪u,v⟫ = 0}

theorem ann_compact (B : Submodule ℝ (Euclid P)) : IsCompact (Ann B) := by
  have eq : Ann B = Metric.sphere (0 : Euclid P) 1 ∩
      ⋂ v ∈ B, {u : Euclid P | ⟪u,v⟫ = 0} := by ext; simp [Ann]
  rw [eq]
  exact (isCompact_sphere _ _).inter_right (isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.inner continuous_const) continuous_const)

namespace Block
variable {D : Grid N P} {B : Submodule ℝ (Euclid P)} [Fintype J]
  (b : Block D H B J)

def shift [H.Normal] (stable : D.Stable B) (x : G) : Block D H B J where
  j := (D.act x).comp b.j
  χ := b.χ.comp (MulAut.conjNormal x⁻¹).toMonoidHom
  pos := fun _ => b.pos _
  ρ := b.ρ.comp (MulAut.conjNormal x⁻¹).toMonoidHom
  free := by
    intro z nz hz bad
    apply b.free z nz
    · intro h
      obtain ⟨k,rfl⟩ := (MulAut.conjNormal (H := H) x⁻¹).surjective h
      exact hz k
    · ext h
      obtain ⟨k,rfl⟩ := (MulAut.conjNormal (H := H) x⁻¹).surjective h
      exact DFunLike.congr_fun bad k
  action := by
    intro h z
    let k : H := MulAut.conjNormal x⁻¹ h
    have e : x * k.val = h.val * x := by simp [k,mul_assoc]
    have hm := stable x _ (b.action k z)
    rw [map_sub,map_smul,← D.act_mul,e,D.act_mul] at hm
    exact hm

theorem test (stable : D.Stable B) {u} (hu : u ∈ Ann B) (g : G) (h : H) (z : Euclid J) :
    ⟪u,D.act (g*h.val) (b.j z)⟫ = b.χ h * ⟪u,D.act g (b.j (b.ρ h z))⟫ := by
  have e := hu.2 _ (stable g _ (b.action h z))
  rwa [map_sub,map_smul,inner_sub_right,real_inner_smul_right,sub_eq_zero,← D.act_mul] at e

theorem more [H.Normal] (stable : D.Stable B) (v : Euclid J) (outside : b.j v ∉ B) :
    ∃ C : Submodule ℝ (Euclid P), B < C ∧ D.Stable C ∧
    ∀ u ∈ Ann B \ Ann C, ∀ i : G,
      ∃ (a : Block D H B J) (w : Euclid J), ⟪u,D.act i (a.j w)⟫ ≠ 0 := by
  let S := Set.range fun p : G × Euclid J => D.act p.1 (b.j p.2)
  let C := Submodule.span ℝ ((B : Set (Euclid P)) ∪ S)
  have sub : B ≤ C := fun _ hx => Submodule.subset_span (.inl hx)
  have inc (x : G) (w : Euclid J) : D.act x (b.j w) ∈ C :=
    Submodule.subset_span (.inr ⟨(x,w),rfl⟩)
  refine ⟨C,lt_of_le_not_ge sub (fun le => outside (le (by simpa [D.act_one] using inc 1 v))),?_,?_⟩
  · intro g
    change C ≤ C.comap (D.act g).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ (h|⟨⟨x,w⟩,rfl⟩)
    · exact sub (stable _ _ h)
    exact show D.act g (D.act x (b.j w)) ∈ C by rw [← D.act_mul]; exact inc _ _
  · intro u hu i
    by_contra! no
    apply hu.2
    have ker : C ≤ LinearMap.ker (innerSL ℝ u).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ (h|⟨⟨x,w⟩,rfl⟩)
      · exact hu.1.2 _ h
      have e := no (b.shift stable (i⁻¹*x)) w
      change ⟪u,D.act i (D.act (i⁻¹*x) (b.j w))⟫ = 0 at e
      rw [← D.act_mul,mul_inv_cancel_left] at e
      exact e
    exact ⟨hu.1.1,fun _ hv => ker hv⟩

end Block
end Poly
