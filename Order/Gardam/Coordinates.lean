module

public import Order.Gardam.Reduction
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! The hypotheses here concern only group elements. A reduced word is
labelled by its signed length. The sign records its first letter. -/

@[expose] public section

noncomputable section
namespace Cuts
open MonoidAlgebra
open scoped Classical
variable {G : Type*} [Group G]

structure Coordinates (G : Type*) [Group G] where
  axis : Bool → Axis
  tr : Multiplicative L →* G
  lift : ℤ → G
  zero : lift 0 = 1
  pos : (L × ℤ) ≃ G
  repr : ∀ v i, pos (v,i) = tr (.ofAdd v) * lift i
  action : ℤ → L ≃+ L
  act : ∀ i v, lift i * tr (.ofAdd v) = tr (.ofAdd (action i v)) * lift i
  coc : ℤ → ℤ → L
  mul : ∀ i j, lift i * lift j = tr (.ofAdd (coc i j)) * lift (prod i j)
  letter : ∀ r, action (sign r) = (axis r).σ
  sq : ∀ r, lift (sign r) * lift (sign r) = tr (.ofAdd (axis r).y)
  reduced : ∀ r i, sign r*i ≤ 0 → lift (sign r) * lift i = lift (sign r - i)

namespace Coordinates
variable (D : Coordinates G) {k : Type*} [Field k]
local notation "R" => MonoidAlgebra k G
local notation "ι" => of k G
local notation "τ" => Multiplicative.ofAdd

def scalar (k : Type*) [Field k] : Poly k →ₐ[k] MonoidAlgebra k G :=
  AddMonoidAlgebra.lift k (MonoidAlgebra k G) L ((of k G).comp D.tr)

def part (i : ℤ) : R →+ Poly k :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom
      (f:=fun v => D.pos (v,i)) (by
        intro v w h
        exact congrArg Prod.fst (D.pos.injective h))).comp coeffAddEquiv.toAddMonoidHom)

theorem read (u : R) (i : ℤ) (v : L) :
    (D.part i u).coeff v = u.coeff (D.pos (v,i)) := rfl

def piece (i : ℤ) (f : Poly k) := D.scalar k f * ι (D.lift i)

theorem scal_single (v : L) (c : k) :
    D.scalar k (AddMonoidAlgebra.single v c) = single (D.tr (τ v)) c := by
  rw [scalar,AddMonoidAlgebra.lift_single,MonoidHom.comp_apply,of_apply,smul_single,smul_eq_mul,mul_one]

theorem piece_single (i) (v : L) (c : k) :
    D.piece i (AddMonoidAlgebra.single v c) = single (D.pos (v,i)) c := by
  rw [piece,D.scal_single,of_apply,single_mul_single,mul_one,D.repr]

theorem piece_zero (f : Poly k) : D.piece 0 f = D.scalar k f := by
  rw [piece,D.zero,map_one,mul_one]

theorem slice (i j : ℤ) (f : Poly k) :
    D.part j (D.piece i f) = if i = j then f else 0 := by
  have add : ∀ x y : Poly k, D.piece i (x+y) = D.piece i x + D.piece i y := by
    intro x y
    rw [piece,piece,piece,map_add,add_mul]
  have aux (v : L) (c : k) :
      D.part j (D.piece i (AddMonoidAlgebra.single v c)) =
        if i = j then AddMonoidAlgebra.single v c else 0 := by
    rw [D.piece_single]
    apply AddMonoidAlgebra.coeff_injective
    ext z
    rw [D.read,coeff_single,Finsupp.single_apply]
    split
    · next h =>
      obtain ⟨e,rfl⟩ := Prod.mk.inj (D.pos.injective h)
      subst z
      simp
    · next h =>
      split
      · next e =>
        subst j
        have q : z ≠ v := by intro eq; subst z; exact h rfl
        rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne q]
      simp
  let l : Poly k →+ R := { toFun := D.piece i,
                            map_zero' := by simp [piece],
                            map_add' := add }
  change D.part j (l f) = _
  rw [← AddMonoidAlgebra.sum_coeff_single f,Finsupp.sum,map_sum,map_sum]
  by_cases h : i = j
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun v _ => (aux v _).trans (ite_eq_left h)
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun v _ => (aux v _).trans (ite_eq_right h)

theorem separate {u v : R} (h : ∀ i, D.part i u = D.part i v) : u = v := by
  apply coeff_injective
  ext x
  obtain ⟨⟨w,i⟩,rfl⟩ := D.pos.surjective x
  rw [← D.read,← D.read,h]

def indices (u : R) : Finset ℤ :=
  u.coeff.support.image fun x => (D.pos.symm x).2

theorem mem (u : R) (i : ℤ) : i ∈ D.indices u ↔ D.part i u ≠ 0 := by
  constructor
  · intro h
    obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp h
    obtain ⟨⟨v,j⟩,rfl⟩ := D.pos.surjective g
    simp at eq
    subst j
    intro z
    apply Finsupp.mem_support_iff.mp hg
    rw [←D.read,z]
    simp
  intro h
  obtain ⟨v,hv⟩ := supp h
  rw [Finsupp.mem_support_iff,D.read] at hv
  exact Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hv,by simp⟩

theorem decompose (u : R) :
    (∑ i ∈ D.indices u, D.piece i (D.part i u)) = u := by
  apply D.separate
  intro j
  rw [map_sum,Finset.sum_eq_single j]
  · simp [D.slice]
  · intro i _ h
    simp [D.slice,h]
  intro h
  have z := not_not.mp (mt (D.mem _ _).mpr h)
  simp [D.slice,z]

theorem scalar_part (f : Poly k) (u : R) (i : ℤ) :
    D.part i (D.scalar k f * u) = f * D.part i u := by
  have eq (j) (h : Poly k) : D.scalar k f * D.piece j h = D.piece j (f*h) := by
    rw [piece,piece,map_mul,mul_assoc]
  conv_lhs => rw [← D.decompose u, Finset.mul_sum,map_sum]
  rw [Finset.sum_eq_single i]
  · simp [eq,D.slice]
  · intro j _ h
    simp [eq,D.slice,h]
  intro h
  have z := not_not.mp (mt (D.mem _ _).mpr h)
  simp [eq,D.slice,z]

def twist (i : ℤ) : Poly k ≃ₐ[k] Poly k := AddMonoidAlgebra.domCongr k k (D.action i)

theorem transport (f : Poly k) (i : ℤ) :
    ι (D.lift i) * D.scalar k f = D.scalar k (D.twist i f) * ι (D.lift i) := by
  rw [← AddMonoidAlgebra.sum_coeff_single f,Finsupp.sum,map_sum,map_sum,map_sum,Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  simp [twist,D.scal_single,of_apply,single_mul_single,D.act]

theorem piece_mul (f g : Poly k) (i j : ℤ) :
    D.piece i f * D.piece j g =
      D.piece (prod i j) (f * D.twist i g * AddMonoidAlgebra.single (D.coc i j) 1) := by
  rw [piece,piece,piece,←mul_assoc,mul_assoc (D.scalar k f),D.transport, ←mul_assoc,
    mul_assoc,←map_mul (of k G),D.mul,map_mul (of k G),map_mul,map_mul,D.scal_single]
  simp only [of_apply,mul_assoc]

theorem clear (u : R) (f : Poly k) (n : f ≠ 0) :
    ∃ v g, g ≠ 0 ∧ v * D.scalar k f = D.scalar k g * u := by
  rw [←D.decompose u]
  generalize D.indices u = s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,g,hg,e⟩ := ih
    have h : D.piece i (D.part i u) * D.scalar k f =
        D.scalar k (D.twist i f) * D.piece i (D.part i u) := by
      rw [piece,mul_assoc,D.transport,←mul_assoc,←map_mul,mul_comm (D.part i u),map_mul,
        mul_assoc]
    refine ⟨D.scalar k g * D.piece i (D.part i u) + D.scalar k (D.twist i f)*v,
        g*D.twist i f,mul_ne_zero hg (by simpa using n),?_⟩
    rw [Finset.sum_insert hi,add_mul,mul_assoc,h,mul_assoc _ v,e,mul_add,map_mul]
    simp only [←mul_assoc,←map_mul,mul_comm (D.twist i f) g]

end Coordinates
end Cuts
