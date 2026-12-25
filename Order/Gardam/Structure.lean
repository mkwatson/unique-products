module

public import Order.Gardam.Separation
public import Mathlib.GroupTheory.Index

/-! An explicit extension with index two and the character obstruction. -/

@[expose] public section

noncomputable section
open Cuts

namespace Cuts.Coordinates
variable {G : Type*} [Group G] (D : Coordinates G)

def deg (g : G) := (D.pos.symm g).2

theorem deg_pair (v : L) (i : ℤ) :
    D.deg (D.tr (.ofAdd v) * D.lift i) = i := by
  rw [←D.repr,deg,Equiv.symm_apply_apply]

theorem deg_lift (i : ℤ) : D.deg (D.lift i) = i := by
  simpa using D.deg_pair 0 i

theorem deg_one : D.deg 1 = 0 := by simpa [D.zero] using D.deg_lift 0

theorem deg_mul (x y : G) : D.deg (x*y) = prod (D.deg x) (D.deg y) := by
  obtain ⟨⟨v,i⟩,rfl⟩ := D.pos.surjective x
  obtain ⟨⟨w,j⟩,rfl⟩ := D.pos.surjective y
  rw [D.repr,D.repr,D.deg_pair,D.deg_pair,←mul_assoc,
    mul_assoc _ (D.lift i),D.act,←mul_assoc,mul_assoc,D.mul,←mul_assoc,←map_mul,←map_mul]
  exact D.deg_pair _ _

def even : Subgroup G where
  carrier := {x | D.deg x % 2 = 0}
  one_mem' := by simp [D.deg_one]
  mul_mem' := by
    intro x y hx hy
    change D.deg x % 2 = 0 at hx
    change D.deg y % 2 = 0 at hy
    change D.deg (x*y) % 2 = 0
    rw [D.deg_mul,prod,ite_eq_left hx]
    omega
  inv_mem' := by
    intro x hx
    change D.deg x % 2 = 0 at hx
    change D.deg x⁻¹ % 2 = 0
    have e := D.deg_mul x x⁻¹
    rw [mul_inv_cancel,D.deg_one,prod,ite_eq_left hx] at e
    omega

theorem index : D.even.index = 2 := by
  refine Subgroup.index_eq_two_iff.mpr ⟨D.lift 1,?_⟩
  intro g
  change Xor (D.deg (g * D.lift 1) % 2 = 0) (D.deg g % 2 = 0)
  rw [D.deg_mul,D.deg_lift,prod]
  unfold Xor
  split <;> omega

def period : D.even →* Multiplicative ℤ where
  toFun x := .ofAdd (D.deg x / 2)
  map_one' := by change Multiplicative.ofAdd (D.deg 1 / 2) = 1; rw [D.deg_one]; rfl
  map_mul' x y := by
    have hx : D.deg x % 2 = 0 := x.property
    have hy : D.deg y % 2 = 0 := y.property
    change Multiplicative.ofAdd (D.deg (x.val * y.val) / 2) =
      Multiplicative.ofAdd (D.deg x / 2 + D.deg y / 2)
    rw [D.deg_mul,prod,ite_eq_left hx]
    congr 1
    omega

def torus : Multiplicative L →* D.even :=
  D.tr.codRestrict D.even fun v => by
    have e := D.deg_pair v.toAdd 0
    rw [D.zero,mul_one] at e
    change D.deg (D.tr v) = 0 at e
    change D.deg (D.tr v) % 2 = 0
    rw [e]
    rfl

theorem torus_inj : Function.Injective D.torus := by
  intro v w h
  have e : D.tr v = D.tr w := congrArg Subtype.val h
  have eq : D.pos (v.toAdd,0) = D.pos (w.toAdd,0) := by
    rw [D.repr,D.repr]
    exact congrArg (· * D.lift 0) e
  exact congrArg (fun p => Multiplicative.ofAdd p.1) (D.pos.injective eq)

theorem onto : Function.Surjective D.period := by
  intro z
  have mem : D.lift (2*z.toAdd) ∈ D.even := by
    change D.deg _ % 2 = 0
    rw [D.deg_lift]
    omega
  refine ⟨⟨_,mem⟩,?_⟩
  change Multiplicative.ofAdd (D.deg (D.lift (2*z.toAdd)) / 2) = z
  rw [D.deg_lift,show 2*z.toAdd/2 = z.toAdd by omega]
  rfl

theorem exactness : D.period.ker = D.torus.range := by
  ext x
  have hx : D.deg x % 2 = 0 := x.property
  change D.deg x / 2 = 0 ↔ ∃ w, D.torus w = x
  constructor
  · intro h
    obtain ⟨⟨w,i⟩,e⟩ := D.pos.surjective x.val
    rw [D.repr] at e
    have z := D.deg_pair w i
    rw [e] at z
    rw [show i = 0 by omega,D.zero,mul_one] at e
    exact ⟨.ofAdd w,Subtype.ext e⟩
  rintro ⟨w,rfl⟩
  have e := D.deg_pair w.toAdd 0
  rw [D.zero,mul_one] at e
  change D.deg (D.tr w) = 0 at e
  change D.deg (D.tr w) / 2 = 0
  rw [e]
  rfl

theorem series :
    D.even.index = 2 ∧ Function.Injective D.torus ∧ Function.Surjective D.period ∧
    D.period.ker = D.torus.range :=
  ⟨D.index,D.torus_inj,D.onto,D.exactness⟩
end Cuts.Coordinates

namespace Sol.Affine

theorem series : coord.even.index = 2 ∧ Function.Injective coord.torus ∧
    Function.Surjective coord.period ∧ coord.period.ker = coord.torus.range := coord.series

theorem character (f : Γ → ℤ) (plus : ∀ x y, f (x*y) = f x + f y) (g : Γ) : f g = 0 := by
  have zero : f 1 = 0 := by have h := plus 1 1; rw [one_mul] at h; omega
  let h : L →+ ℤ :=
    { toFun := fun x => f (model.F.f x)
      map_zero' := by rw [model.F.zero,zero]
      map_add' := fun x y => by rw [model.F.plus,plus] }
  have hA (x) : h (A x) = h x := by
    have e := congrArg f (model.actA x)
    rw [plus,plus] at e
    exact add_right_cancel (e.symm.trans (add_comm _ _))
  have hB (x) : h (B x) = h x := by
    have e := congrArg f (model.actB x)
    rw [plus,plus] at e
    exact add_right_cancel (e.symm.trans (add_comm _ _))
  have hy : h (0,1) = 0 := by
    have q := hA (0,1)
    rw [show A (0,1) = -(0,1) by decide,map_neg] at q
    omega
  have hx : h (1,0) = 0 := by
    have q := hB (1,0)
    rw [show B (1,0) = (3:ℤ) • (1,0) + (4:ℤ) • (0,1) by decide,
      map_add,map_zsmul,map_zsmul,hy,smul_eq_mul,smul_eq_mul] at q
    omega
  have null (v : L) : f (model.F.f v) = 0 := by
    change h v = 0
    have e : v = v.1 • ((1,0):L) + v.2 • ((0,1):L) := by ext <;> simp
    conv_lhs => rw [e,map_add,map_zsmul,map_zsmul,hx,hy]
    simp
  have gen (r) : f (model.gen r) = 0 := by
    have e := congrArg f (model.square r)
    rw [plus,null] at e
    omega
  have words (n r) : f (model.word n r) = 0 := by
    induction n generalizing r with
    | zero => exact zero
    | succ n ih => rw [Model.word,plus,gen,ih,add_zero]
  obtain ⟨⟨v,i⟩,rfl⟩ := cover g
  rw [Model.code,plus,null,Model.lift,words,add_zero]

theorem nonAbelian (H : Subgroup Γ) (finite : H.index ≠ 0) :
    ∃ x ∈ H, ∃ y ∈ H, x*y ≠ y*x := by
  obtain ⟨n,hn,_,a⟩ := Subgroup.exists_pow_mem_of_index_ne_zero finite (coord.lift 2)
  obtain ⟨m,hm,_,b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero finite (model.F.f start)
  refine ⟨_,a,_,b,?_⟩
  have times (k : ℕ) : model.F.f start ^ k = model.F.f (k • start) := by
    induction k with
    | zero => rw [pow_zero,zero_smul,model.F.zero]
    | succ k ih => rw [pow_succ,ih,succ_nsmul,model.F.plus]
  have deg (k : ℕ) : coord.deg (coord.lift 2 ^ k) = 2*k := by
    induction k with
    | zero => rw [pow_zero,coord.deg_one]; simp
    | succ k ih =>
      rw [pow_succ',coord.deg_mul,coord.deg_lift,ih,prod,ite_eq_left (by decide)]
      omega
  intro h
  obtain ⟨⟨v,i⟩,e⟩ := cover (coord.lift 2 ^ n)
  have eq := deg n
  rw [←e] at eq
  change coord.deg (coord.tr (.ofAdd v) * coord.lift i) = _ at eq
  rw [coord.deg_pair] at eq
  rw [←e,times,Model.code,mul_assoc,model.act_lift,←mul_assoc,(model.comm _ _).eq,
      mul_assoc] at h
  have fi := model.inj (mul_right_cancel h)
  rw [map_nsmul] at fi
  have z : turn i start = start := nsmul_right_injective hm.ne' fi
  have j : i = 0 := turn_injective (show turn i start = turn 0 start from z)
  omega

end Sol.Affine
