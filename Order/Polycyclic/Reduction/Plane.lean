module
public import Order.Polycyclic.Reduction.Line

/-! Complexify a finite-dimensional real representation by acting on
real-linear maps out of ℂ. A complex eigenvector then already is the
real plane map needed for the similarity argument. -/
@[expose] public section
noncomputable section
namespace Poly.Plane
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℝ V]

local instance : SMul ℂ (ℂ →ₗ[ℝ] V) :=
  ⟨fun c f => f.comp (LinearMap.mul ℝ ℂ c)⟩

theorem value (c : ℂ) (f : ℂ →ₗ[ℝ] V) (z : ℂ) : (c • f) z = f (c*z) := rfl

local instance : Module ℂ (ℂ →ₗ[ℝ] V) := Module.ofMinimalAxioms
  (fun _ _ _ => rfl)
  (fun c d f => by ext z; simp only [value,LinearMap.add_apply,add_mul,map_add])
  (fun c d f => by ext z; simp only [value,mul_comm c d,mul_assoc])
  (fun f => by ext z; simp only [value,one_mul])

local instance : IsScalarTower ℝ ℂ (ℂ →ₗ[ℝ] V) where
  smul_assoc r c f := by
    ext z
    rw [value,LinearMap.smul_apply,value,smul_mul_assoc,map_smul]

variable (a : G →* Module.End ℝ V)

def rep (a : G →* Module.End ℝ V) : Linear.Rep G (ℂ →ₗ[ℝ] V) where
  toFun g :=
    { toFun := fun f => (a g).comp f
      map_add' := fun f h => by ext z; exact map_add (a g) (f z) (h z)
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f z
    change a 1 (f z) = f z
    rw [map_one]; rfl
  map_mul' g h := by
    ext f z
    change a (g*h) (f z) = a g (a h (f z))
    rw [map_mul]; rfl

theorem exists_plane [FiniteDimensional ℝ V] [Nontrivial V] (pc : Polycyclic G) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∃ f : ℂ →ₗ[ℝ] V, f ≠ 0 ∧ ∃ χ : K →* ℂ,
      ∀ k : K, ∀ z, a k.val (f z) = f (χ k * z) := by
  have := Module.Finite.of_restrictScalars_finite ℝ ℂ (ℂ →ₗ[ℝ] V)
  obtain ⟨K,fk,f,nf,χ,e⟩ := Linear.virtual_eigen (rep a) pc
  exact ⟨K,fk,f,nf,χ,fun k z => LinearMap.congr_fun (e k) z⟩

end Poly.Plane
