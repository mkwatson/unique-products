module
public import Order.Polycyclic.Reduction.Orbit

/-! A finite-index version of the common eigenvector argument. -/
@[expose] public section
namespace Poly.Linear
open Set Subgroup
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

abbrev Rep (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] :=
  G →* Module.End ℂ V

variable (ρ : Rep G V)

theorem comp (g h : G) (v : V) : ρ (g*h) v = ρ g (ρ h v) := by rw [map_mul]; rfl
theorem identity (v : V) : ρ 1 v = v := by rw [map_one]; rfl

theorem injective (g : G) : Function.Injective (ρ g) := by
  intro v w e
  simpa only [← comp,inv_mul_cancel,identity] using congrArg (ρ g⁻¹) e

def Stable (H : Subgroup G) (W : Submodule ℂ V) :=
  ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W

def Strong : Prop := ∀ K : Subgroup G, K.FiniteIndex → ∀ W : Submodule ℂ V,
  W ≠ ⊥ → Stable ρ K W → W = ⊤

def Scalar (g : G) := ∃ c : ℂ, ρ g = c • (1 : Module.End ℂ V)

theorem character {v : V} (nv : v ≠ 0) (line : ∀ x, ∃ a : ℂ, ρ x v = a • v) :
    ∃ χ : G →* ℂ, ∀ x, ρ x v = χ x • v := by
  choose c hc using line
  refine ⟨⟨⟨c,?_⟩,?_⟩,hc⟩
  · apply smul_left_injective ℂ nv
    change c 1 • v = (1 : ℂ) • v
    rw [← hc,identity,one_smul]
  intro x y
  apply smul_left_injective ℂ nv
  change c (x*y) • v = (c x * c y) • v
  rw [← hc,comp,hc,map_smul,hc,mul_comm,mul_smul]

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem minimal (P : Subgroup G → Prop) (pt : P ⊤) :
    ∃ (H : Subgroup G) (W : Submodule ℂ V), P H ∧ W ≠ ⊥ ∧ Stable ρ H W ∧
    ∀ (K : Subgroup G) (U : Submodule ℂ V), P K → U ≠ ⊥ → Stable ρ K U → U ≤ W → U = W := by
  classical
  let good := fun n => ∃ (H : Subgroup G) (W : Submodule ℂ V), P H ∧ W ≠ ⊥ ∧ Stable ρ H W ∧
    Module.finrank ℂ W = n
  have ex : ∃ n, good n := ⟨_,⊤,⊤,pt,top_ne_bot,fun _ _ _ _ => Submodule.mem_top,rfl⟩
  obtain ⟨H,W,p,nw,h,e⟩ := Nat.find_spec ex
  refine ⟨H,W,p,nw,h,fun K U pk nu hu le => ?_⟩
  by_contra ne
  have small := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)
  rw [e] at small
  exact Nat.find_min ex small ⟨K,U,pk,nu,hu,rfl⟩

theorem commuting (co : ∀ x y, ρ x * ρ y = ρ y * ρ x) :
    ∃ (v : V), v ≠ 0 ∧ ∃ χ : G →* ℂ, ∀ x, ρ x v = χ x • v := by
  obtain ⟨_,W,rfl,nw,hw,m⟩ := minimal ρ (fun K => K = ⊤) rfl
  have := Submodule.nontrivial_iff_ne_bot.mpr nw
  obtain ⟨v,nv⟩ := exists_ne (0 : W)
  have ne : v.val ≠ 0 := fun e => nv (Subtype.ext e)
  refine ⟨v,ne,character ρ ne (fun x => ?_)⟩
  let f : Module.End ℂ W := (ρ x).restrict (hw x (mem_top _))
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  obtain ⟨a,ha⟩ := hc.exists_hasEigenvector
  let U := W ⊓ (ρ x).eigenspace c
  have au : a.val ∈ U := ⟨a.property,Module.End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val ha.apply_eq_smul)⟩
  have un : U ≠ ⊥ := by
    intro eq
    rw [eq] at au
    exact ha.2 (Subtype.ext (by simpa using au))
  have stable : Stable ρ ⊤ U := by
    intro g hg w h
    refine ⟨hw _ hg _ h.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
    have e : ρ x (ρ g w) = ρ g (ρ x w) := LinearMap.congr_fun (co x g) w
    rw [e,Module.End.mem_eigenspace_iff.mp h.2,map_smul]
  have uv : v.val ∈ U := by rw [m _ _ rfl un stable inf_le_left]; exact v.property
  exact ⟨c,Module.End.mem_eigenspace_iff.mp uv.2⟩

variable {ρ}

theorem central_scalar (strong : Strong ρ) (x : G) (K : Subgroup G) (fk : K.FiniteIndex)
    (key : ∀ k ∈ K, ρ (k*x*k⁻¹) = ρ x) : Scalar ρ x := by
  obtain ⟨c,hc⟩ := (ρ x).exists_eigenvalue
  have top : (ρ x).eigenspace c = ⊤ := by
    apply strong K fk _ hc
    intro k hk w hw
    have e : ρ x (ρ k w) = ρ k (ρ x w) := by
      calc
        _ = ρ (k*x*k⁻¹) (ρ k w) := by rw [key _ hk]
        _ = _ := by rw [← comp,inv_mul_cancel_right,comp]
    rw [Module.End.mem_eigenspace_iff,e,Module.End.mem_eigenspace_iff.mp hw,map_smul]
  refine ⟨c,?_⟩
  ext v
  exact Module.End.mem_eigenspace_iff.mp (show v ∈ (ρ x).eigenspace c by simp [top])

theorem normal_scalar (strong : Strong ρ) (D : Subgroup G) [D.Normal] [Group.FG D]
    (co : ∀ x y : D, ρ x * ρ y = ρ y * ρ x) : ∀ x ∈ D, Scalar ρ x := by
  obtain ⟨v,nv,χ,eig⟩ := commuting (ρ.comp D.subtype) co
  change ∀ x : D, ρ x.val v = χ x • v at eig
  have fin : (fixes χ).FiniteIndex := by
    apply fixes_index
    intro a
    apply (ρ a.val).finite_hasEigenvalue.subset
    rintro _ ⟨g,rfl⟩
    have eq : ρ a.val (ρ g v) = orbitMap χ g a • ρ g v := by
      rw [orbit_val,← map_smul,← eig,← comp,← comp]
      simp [rotate,mul_assoc]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr eq,
      fun h => nv (injective ρ g (h.trans (map_zero _).symm))⟩
  let U := ⨅ a : D, (ρ a.val).eigenspace (χ a)
  have mem (w : V) : w ∈ U ↔ ∀ a : D, ρ a.val w = χ a • w := by
    simp [U,Submodule.mem_iInf]
  have un : U ≠ ⊥ := fun e => nv (by simpa [e] using (mem v).mpr eig)
  have top : U = ⊤ := by
    apply strong _ fin _ un
    intro g hg w hw
    rw [mem] at hw ⊢
    intro a
    have h : χ (rotate D g⁻¹ a) = χ a := (fixes χ).inv_mem hg a
    rw [← h,← map_smul,← hw,← comp,← comp]
    simp [rotate,mul_assoc]
  intro x hx
  refine ⟨χ ⟨x,hx⟩,?_⟩
  ext w
  exact (mem w).mp (by simp [top]) ⟨x,hx⟩

end Poly.Linear
