module
public import Order.Polycyclic.Reduction.Eigen

/-! The scalar obstruction to commuting has finite order by the determinant. -/
@[expose] public section
namespace Poly.Linear
open Set Subgroup
open scoped Pointwise commutatorElement
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]
variable (ρ : Rep G V)

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem det_conj (a g : G) : LinearMap.det (ρ (g*a*g⁻¹)) = LinearMap.det (ρ a) := by
  rw [map_mul,map_mul,map_mul,map_mul,mul_comm (LinearMap.det (ρ g)),mul_assoc,
    ← map_mul,← map_mul ρ,mul_inv_cancel,map_one,map_one,mul_one]

theorem finite_scalars : {m : Module.End ℂ V |
    LinearMap.det m = 1 ∧ ∃ c : ℂ, m = c • (1 : Module.End ℂ V)}.Finite := by
  classical
  let s := Polynomial.nthRootsFinset (Module.finrank ℂ V) (1 : ℂ)
  apply (s.finite_toSet.image fun c => c • (1 : Module.End ℂ V)).subset
  rintro _ ⟨e,c,rfl⟩
  refine ⟨c,(Polynomial.mem_nthRootsFinset Module.finrank_pos 1).mpr ?_,rfl⟩
  simpa only [LinearMap.det_smul,map_one,mul_one] using e

theorem finite_mod_scalars {I : Type} (f : I → G) (d : ℂ)
    (same : ∀ i, LinearMap.det (ρ (f i)) = d)
    (C : Type) [Finite C] (c : I → C) (key : ∀ i j, c i = c j → Scalar ρ ((f i)⁻¹*f j)) :
    (range fun i => ρ (f i)).Finite := by
  choose r hr using (fun a : range c => a.property)
  apply ((finite_range fun a : range c => ρ (f (r a))).mul (finite_scalars (V := V))).subset
  rintro _ ⟨j,rfl⟩
  let a : range c := ⟨c j,j,rfl⟩
  let i := r a
  refine ⟨_,⟨a,rfl⟩,ρ ((f i)⁻¹*f j),⟨?_,key i j (hr a)⟩,?_⟩
  · rw [map_mul,map_mul,same j,← same i,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  · change ρ (f i) * ρ ((f i)⁻¹*f j) = _
    rw [← map_mul,mul_inv_cancel_left]

variable {ρ}

theorem scalar_step (pc : Polycyclic G) (strong : Strong ρ) (D : Subgroup G) [D.Normal]
    (small : ∀ x ∈ ⁅D,D⁆, Scalar ρ x) : ∀ x ∈ D, Scalar ρ x := by
  have fg (U : Subgroup G) : Group.FG U := (pc.pull U.subtype U.subtype_injective).fg
  have := fg D
  let F := fixes (ρ.comp D.subtype)
  let A := F ⊓ D
  have nf : F.Normal := fixes_normal ρ
  have na : A.Normal := inferInstance
  have fa : (A.subgroupOf D).FiniteIndex := by
    unfold A
    rw [finiteIndex_iff,← relIndex,inf_relIndex_right,relIndex,← finiteIndex_iff]
    apply fixes_inside
    intro a
    let f (g : D) := (g.val)⁻¹ * a.val * ((g.val)⁻¹)⁻¹
    apply finite_mod_scalars ρ f _ (fun g => det_conj ρ a.val _) Unit (fun _ => ())
    intro i j _
    have e (g : D) : a.val⁻¹*f g ∈ ⁅D,D⁆ := by
      rw [show a.val⁻¹*f g = ⁅a.val⁻¹,g.val⁻¹⁆ by simp [f,commutatorElement_def,mul_assoc]]
      exact commutator_mem_commutator (D.inv_mem a.property) (D.inv_mem g.property)
    apply small
    simpa [mul_assoc] using (⁅D,D⁆).mul_mem ((⁅D,D⁆).inv_mem (e i)) (e j)
  have := fg A
  have sa : ∀ x ∈ A, Scalar ρ x := by
    apply normal_scalar strong
    intro x y
    have e : ρ (x.val*y.val*x.val⁻¹) = ρ y.val := x.property.1 ⟨_,y.property.2⟩
    calc
      _ = ρ (x.val*y.val*x.val⁻¹) * ρ x.val := by rw [← map_mul,← map_mul,inv_mul_cancel_right]
      _ = _ := by rw [e]
  have fi : F.FiniteIndex := by
    apply fixes_index
    intro a
    let f (g : G) := rotate D g⁻¹ a
    apply finite_mod_scalars ρ (fun g => (f g).val) _ (fun g => det_conj ρ a.val _)
      (D ⧸ A.subgroupOf D) (fun g => (f g : D ⧸ A.subgroupOf D))
    intro i j e
    have h : (f i)⁻¹*f j ∈ A.subgroupOf D := QuotientGroup.eq.mp e
    exact sa _ h
  exact fun x hx => central_scalar strong x F fi (fun _ hk => hk ⟨_,hx⟩)

theorem strong_scalar (pc : Polycyclic G) (strong : Strong ρ) : ∀ x, Scalar ρ x := by
  obtain ⟨⟨n,e⟩⟩ := pc.solvable
  have step : ∀ i, (∀ x ∈ derivedSeries G i, Scalar ρ x) → ∀ x, Scalar ρ x := by
    intro i
    induction i with
    | zero => exact fun h x => h x (mem_top _)
    | succ i ih => exact fun h => ih (scalar_step pc strong _ h)
  apply step n
  rw [e]
  rintro x hx
  rw [mem_bot.mp hx]
  exact ⟨1,by simp⟩

end Poly.Linear
