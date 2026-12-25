module

public import Order.Manifold.Torus
public import Order.Gardam.Norm

/-! Two explicit glides in the common torus coordinates. -/

@[expose] public section

namespace Sol
noncomputable section
open Cuts Geo Finset
open scoped Classical

def A (v : L) : L := (v.1,-v.2)
def B (v : L) : L := (3*v.1-2*v.2,4*v.1-3*v.2)

def s : Axis where
  y := (1,0)
  φ := { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
  σ := { toFun := A, invFun := A
         left_inv := fun x => by simp [A]
         right_inv := fun x => by simp [A]
         map_add' := fun x y => by ext <;> simp [A] ; ring }
  one := rfl
  fixed := fun x => rfl
  refl := fun x => by ext <;> simp [A] ; ring

def t : Axis where
  y := (1,1)
  φ := { toFun := fun v => 2*v.1-v.2
         map_zero' := by simp
         map_add' := fun x y => by simp; ring }
  σ := { toFun := B, invFun := B
         left_inv := fun x => by ext <;> simp [B] <;> ring
         right_inv := fun x => by ext <;> simp [B] <;> ring
         map_add' := fun x y => by ext <;> simp [B] <;> ring }
  one := by decide
  fixed := fun x => by simp [B]; ring
  refl := fun x => by ext <;> simp [B] <;> ring

theorem axes : Transverse s t := ⟨by decide,by decide⟩

variable {G : Type*} [Group G]

structure Model (G : Type*) [Group G] where
  F : Chart L G
  inj : Function.Injective F.f
  a : G
  b : G
  aa : a*a = F.f (1,0)
  bb : b*b = F.f (1,1)
  actA : ∀ v, a * F.f v = F.f (A v) * a
  actB : ∀ v, b * F.f v = F.f (B v) * b

namespace Model
variable (M : Model G)

def g : Glide M.F where
  b := M.a
  w := (1,0)
  u := (0,4)
  s := Sol.s.σ.toAddMonoidHom
  act := M.actA
  sq := M.aa
  fix := by decide
  flip := by decide

def h : Glide M.F where
  b := M.b
  w := (1,1)
  u := (4,8)
  s := Sol.t.σ.toAddMonoidHom
  act := M.actB
  sq := M.bb
  fix := by decide
  flip := by decide

theorem comm (i v : L) : Commute (M.F.f i) (M.F.f v) := by
  rw [Commute,SemiconjBy,← M.F.plus,← M.F.plus,add_comm]

theorem detect {x z : G} {v w : L} (xv : Commute x (M.F.f v))
    (zv : z * M.F.f v = M.F.f w * z) (vw : v ≠ w) : x ≠ z := by
  intro eq
  subst z
  exact vw (M.inj (mul_right_cancel (xv.eq.symm.trans zv)))

theorem sepA : M.g.Sep {1} := by
  intro i j a ha c hc
  rw [mem_singleton] at ha hc
  rw [ha,hc,mul_one,mul_one]
  apply M.detect (M.comm i (0,1)) (w:=A (0,1)) _ (by decide)
  rw [mul_assoc,show M.g.b = M.a from rfl,M.actA,←mul_assoc,(M.comm _ _).eq,mul_assoc]

theorem fixes {a : G} (ha : a ∈ M.g.L {0}) : Commute a (M.F.f (1,0)) := by
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp ha
  rcases mem_union.mp hu with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h
  · exact M.comm _ _
  exact (M.comm _ _).mul_left (show Commute M.a (M.F.f (1,0)) from M.actA (1,0))

theorem sepB : M.h.Sep (M.g.L {0}) := by
  intro i j a ha c hc
  apply M.detect ((M.comm i _).mul_left (M.fixes ha)) (w:=B (1,0)) _ (by decide)
  rw [mul_assoc,(M.fixes hc).eq,←mul_assoc, mul_assoc (M.F.f j),
    show M.h.b = M.b from rfl,M.actB,←mul_assoc,(M.comm _ _).eq]
  simp only [mul_assoc]

theorem quad (x y : ℤ) (hx : -8 ≤ x-2 ∧ x-2 ≤ 8)
    (hy : -8 ≤ y-2*x+3 ∧ y-2*x+3 ≤ 8) :
    InQuad (x,y) (10,25) (-6,-7) (10,9) (-6,-23) := by
  let p := (8+(x-2)).toNat
  let q := (8-(x-2)).toNat
  let r := (8+(y-2*x+3)).toNat
  let t := (8-(y-2*x+3)).toNat
  have hp : (p:ℤ) = 8+(x-2) := by dsimp [p]; omega
  have hq : (q:ℤ) = 8-(x-2) := by dsimp [q]; omega
  have hr : (r:ℤ) = 8+(y-2*x+3) := by dsimp [r]; omega
  have ht : (t:ℤ) = 8-(y-2*x+3) := by dsimp [t]; omega
  refine ⟨r*p,r*q,t*p,t*q,?_,?_⟩
  · have m : r*p+r*q+t*p+t*q = (r+t)*(p+q) := by ring
    rw [m]
    exact Nat.mul_pos (by omega) (by omega)
  ext <;> simp [hp,hq,hr,ht] <;> ring

theorem core {v : L} (hv : v ∈ M.g.core) :
    v.2 = 0 ∧ 0 ≤ v.1 ∧ v.1 ≤ 2 := by
  simp only [Glide.core,Glide.next,mem_biUnion,mem_singleton,exists_eq_left,map_zero,
    add_zero,zero_add,mem_insert] at hv
  rcases hv with rfl|rfl|rfl <;> simp [g]

include M in
theorem nonUP : ¬UniqueProds G := by
  apply M.g.semiBundle M.h M.sepA M.sepB
  intro v hv
  let _ : DecidableEq L := Classical.typeDecidableEq L
  change InQuad v (10,25) (-6,-7) (10,9) (-6,-23)
  obtain ⟨i,hi,k⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,l⟩ := mem_biUnion.mp k
  have z := M.core hi
  have w := M.core hj
  simp only [mem_insert,mem_singleton] at l
  change v = B i + j ∨ v = B i + j + (1,1) ∨ v = B i + j + ((1,1)+(1,1)) at l
  rcases l with rfl|rfl|rfl <;> apply quad <;> simp [B] <;> omega

end Model
end
end Sol
