module
public import Order.Polycyclic.Reduction.Line
public import Order.Polycyclic.Reduction.Cut

/-! Linearize on the complex additive characters of a normal subgroup. -/
@[expose] public section
noncomputable section
namespace Poly
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type} [Group G]

def Chars (D : Type) [Group D] : Submodule ℂ (D → ℂ) where
  carrier := {f | ∀ a b, f (a*b) = f a + f b}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a b
    simp only [Pi.add_apply,hf a b,hg a b]
    abel
  smul_mem' := by
    intro c f hf a b
    simp only [Pi.smul_apply,hf a b,smul_add]

def Chars.hom (f : Chars G) : G →* Multiplicative ℂ :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (f.val a))
    (fun a b => congrArg Multiplicative.ofAdd (f.property a b))

theorem Chars.fd [Group.FG G] : FiniteDimensional ℂ (Chars G) := by
  have := Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G)
  obtain ⟨S,hs,fs⟩ := Monoid.fg_iff.mp this
  let _ : Finite S := fs
  let j : Chars G →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f a => f.val a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective j
  intro f g e
  have h : hom f = hom g := MonoidHom.eq_of_eqOn_denseM hs fun x hx =>
    congrArg Multiplicative.ofAdd (congrFun e ⟨x,hx⟩)
  exact Subtype.ext (funext fun a => Multiplicative.ofAdd.injective (DFunLike.congr_fun h a))

theorem Chars.nt [Group.FG G] [Infinite (Abelianization G)] : Nontrivial (Chars G) := by
  obtain ⟨f,h,x,nx⟩ := Fibres.character (G := G) inferInstance
  let a : Chars G := ⟨fun g => (f g : ℂ),by intro g k; simp [h]⟩
  refine ⟨a,0,fun e => nx ?_⟩
  have h : (f x : ℂ) = 0 := congrFun (congrArg Subtype.val e) x
  exact_mod_cast h

variable (D : Subgroup G) [D.Normal]

def Chars.act : Linear.Rep G (Chars D) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.val (rotate D g⁻¹ x), by
        intro a b
        exact (congrArg f.val (map_mul (MulAut.conjNormal g⁻¹) a b)).trans
          (f.property _ _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f.val (rotate D (1 : G)⁻¹ x) = f.val x
    rw [inv_one,rotate_one]
  map_mul' g h := by
    ext f x
    change f.val (rotate D (g*h)⁻¹ x) = f.val (rotate D h⁻¹ (rotate D g⁻¹ x))
    rw [mul_inv_rev,rotate_mul]

end Poly
