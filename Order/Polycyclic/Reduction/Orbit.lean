module
public import Order.Polycyclic.Reduction.Nil

/-! Finite orbits of homomorphisms on finitely generated groups. -/
@[expose] public section
namespace Poly
open Set Subgroup
variable {G M A I : Type} [Group G] [Monoid M] {D : Subgroup G}

theorem colour_index (K : Subgroup G) (c : G → A) (fc : (range c).Finite)
    (key : ∀ x y, c x = c y → x⁻¹*y ∈ K) : K.FiniteIndex := by
  let _ : Finite (range c) := fc
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective (fun q : G ⧸ K => (⟨c q.out,q.out,rfl⟩ : range c))
  intro x y eq
  have e : (x.out : G ⧸ K) = y.out := QuotientGroup.eq.mpr
    (key _ _ (congrArg Subtype.val eq))
  simpa using e

theorem finite_homs [Group.FG G] (f : I → G →* M)
    (hf : ∀ g, (range fun i => f i g).Finite) : (range f).Finite := by
  have := Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G)
  obtain ⟨S,hs,fs⟩ := Monoid.fg_iff.mp this
  let _ : Finite S := fs
  let _ (x : S) : Finite (range fun i => f i x) := hf x
  choose r hr using (fun a : range f => a.property)
  let c (a : range f) (x : S) : range (fun i => f i x) :=
    ⟨a.val x,r a,DFunLike.congr_fun (hr a) x.val⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective c ?_)
  intro a b e
  apply Subtype.ext
  apply MonoidHom.eq_of_eqOn_denseM hs
  intro x hx
  exact congrArg Subtype.val (congrFun e ⟨x,hx⟩)

theorem index_inside (K : Subgroup G) [K.FiniteIndex] (U : Subgroup K) [U.FiniteIndex] :
    (U.map K.subtype).FiniteIndex := by
  rw [finiteIndex_iff,index_map_subtype]
  exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero

variable [D.Normal]

def orbitMap (f : D →* M) (g : G) : D →* M :=
  f.comp (MulAut.conjNormal g⁻¹).toMonoidHom

theorem orbit_val (f : D →* M) (g : G) (a : D) :
    orbitMap f g a = f (rotate D g⁻¹ a) := rfl

def fixes (f : D →* M) : Subgroup G where
  carrier := {g | ∀ a : D, f (rotate D g a) = f a}
  one_mem' := by intro a; rw [rotate_one]
  mul_mem' := by
    intro x y hx hy a
    rw [rotate_mul,hx,hy]
  inv_mem' := by
    intro x hx a
    simpa [← rotate_mul,rotate_one] using (hx (rotate D x⁻¹ a)).symm

theorem fixes_eq (f : D →* M) (x y : G) (eq : orbitMap f x = orbitMap f y) :
    x⁻¹*y ∈ fixes f := by
  intro a
  have e := DFunLike.congr_fun eq (rotate D y a)
  simpa only [orbit_val,← rotate_mul,inv_mul_cancel,rotate_one] using e

theorem fixes_index [Group.FG D] (f : D →* M)
    (fin : ∀ a, (range fun g => orbitMap f g a).Finite) : (fixes f).FiniteIndex :=
  colour_index _ _ (finite_homs _ fin) (fixes_eq f)

theorem fixes_inside [Group.FG D] (f : D →* M)
    (fin : ∀ a, (range fun g : D => orbitMap f g.val a).Finite) :
    ((fixes f).subgroupOf D).FiniteIndex :=
  colour_index _ _ (finite_homs (fun g : D => orbitMap f g.val) fin)
    (fun x y e => fixes_eq f x y e)

/-- Conjugations inducing the identity on the image of a normal subgroup. -/
theorem fixes_normal (f : G →* M) : (fixes (f.comp D.subtype)).Normal := by
  constructor
  intro x hx g a
  change f (g*x*g⁻¹*a.val*(g*x*g⁻¹)⁻¹) = f a.val
  have e : f (x*(g⁻¹*a.val*g)*x⁻¹) = f (g⁻¹*a.val*g) := by
    have e := hx (rotate D g⁻¹ a)
    simpa only [rotate,MonoidHom.comp_apply,Subgroup.subtype_apply,inv_inv] using e
  rw [show g*x*g⁻¹*a.val*(g*x*g⁻¹)⁻¹ = g*(x*(g⁻¹*a.val*g)*x⁻¹)*g⁻¹ by group,
    map_mul,map_mul,e,← map_mul,← map_mul]
  congr 1
  group

end Poly
