module

public import Order.Gardam.Split
public import Order.Gardam.Meter

@[expose] public section

noncomputable section
namespace Cuts.Coordinates
open Index Associates MonoidAlgebra
local notation "mk" => Associates.mk
variable {G : Type*} [Group G] (D : Coordinates G) {k : Type*} [Field k]
abbrev Space (_ : Coordinates G) (k : Type*) [Field k] := MonoidAlgebra k G

instance spaceModule : Module (Poly k) (Space D k) :=
  Module.compHom (MonoidAlgebra k G) (D.scalar k).toRingHom


theorem shiftSq (r : Bool) :
    (of k G) (D.lift (sign r)) * (of k G) (D.lift (sign r)) = D.scalar k ((D.axis r).Y k) := by
  rw [←map_mul,D.sq,Axis.Y,D.scal_single,of_apply]

def turns (k : Type*) [Field k] (r : Bool) : Turn (Poly k) (Space D k) where
  σ := (D.twist (k:=k) (sign r)).toRingEquiv
  inv := by
    intro f
    change D.twist (sign r) (D.twist (sign r) f) = f
    unfold twist
    rw [D.letter]
    have inv (v : L) : (D.axis r).σ ((D.axis r).σ v) = v := by
      have h := (D.axis r).refl ((D.axis r).σ v)
      rw [(D.axis r).fixed,←(D.axis r).refl v,add_comm ((D.axis r).σ v)] at h
      exact add_right_cancel h
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [AddMonoidAlgebra.coeff_domCongr,AddMonoidAlgebra.coeff_domCongr]
    rw [show (D.axis r).σ.symm ((D.axis r).σ.symm x) = x by
      apply (D.axis r).σ.injective
      apply (D.axis r).σ.injective
      simp [inv]]
  a := AddMonoidHom.mulLeft (of k G (D.lift (sign r)))
  rule c x := by
    change of k G _ * (D.scalar k c * x) = D.scalar k (D.twist (sign r) c) * (of k G _ * x)
    rw [←mul_assoc,D.transport,mul_assoc]
  y := (D.axis r).Y k
  yunit := by
    refine isUnit_of_dvd_one ⟨AddMonoidAlgebra.single (-(D.axis r).y) 1,?_⟩
    simp [Axis.Y,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  sq x := by
    change of k G _ * (of k G _ * x) = D.scalar k ((D.axis r).Y k) * x
    rw [←mul_assoc,D.shiftSq]

variable (u : (Space D k)) (r : Bool) (f g : (Poly k))
theorem matched : Match ((D.turns k) r) (D.axis r) := by
  refine ⟨fun x => ?_,rfl⟩
  change D.twist (sign r) x = _
  rw [twist,D.letter]
  rfl

theorem block_act : (D.table k).block r f g * u = change (D.turns k) u r f g := by
  change (D.scalar k f + D.scalar k g * (of k G) (D.lift (sign r))) * u =
    D.scalar k f * u + D.scalar k g * ((of k G) (D.lift (sign r)) * u)
  rw [add_mul,mul_assoc]

theorem delta_eq : delta (D.turns k) r f g = (D.axis r).delta f g := by
  simp only [delta,off,(D.matched (k:=k) r).1,(D.matched (k:=k) r).2,Axis.delta]

def readForm (v : (Space D k)) : (Space D k) →ₗ[(Poly k)] (Poly k) where
  toFun x := D.part 0 (x*v)
  map_add' x y := by rw [add_mul,map_add]
  map_smul' c x := by
    change D.part 0 (D.scalar k c * x * v) = c * D.part 0 (x*v)
    rw [mul_assoc,D.scalar_part]

theorem lift_tip (n : ℕ) :
    tip (D.turns k) u r n = (of k G) (D.lift (endpt r n)) * u := by
  induction n generalizing r with
  | zero => rw [tip,show endpt r 0 = 0 by simp [endpt],D.zero,map_one,one_mul]
  | succ n ih =>
    rw [tip,ih]
    change (of k G) (D.lift (sign r)) * ((of k G) (D.lift (endpt (!r) n)) * u) = _
    rw [←mul_assoc,←map_mul,D.reduced _ _ (by cases r <;> simp [endpt,sign]),
      show sign r - endpt (!r) n = endpt r (n+1) by cases r <;> simp [sign,endpt] <;> omega]

theorem hits {v : (Space D k)} {c : (Poly k)} (e : u*v = D.scalar k c) (n : ℕ) :
    kill (D.readForm v) (branch (D.turns k) u r n) := by
  induction n with
  | zero => simp [branch,ray,kill]
  | succ n ih =>
    rw [branch,snoc,List.map_append,kappend]
    refine ⟨ih,?_⟩
    rw [List.map_singleton,kcons]
    refine ⟨?_,by simp [kill]⟩
    change D.part 0 (tip (D.turns k) u r (n+1) * v) = 0
    have ne : endpt r (n+1) ≠ 0 := by cases r <;> simp [endpt,sign] <;> omega
    rw [D.lift_tip,mul_assoc,e,D.transport]
    change D.part 0 (D.piece _ _) = 0
    rw [D.slice,ite_eq_right ne]

def Reversible := ∃ v : (Space D k), ∃ c : (Poly k), c ≠ 0 ∧ u*v = D.scalar k c
theorem bounded (p : D.Reversible u) : Bounded (D.turns k) u := by
  obtain ⟨v,c,n,e⟩ := p
  intro q
  refine ⟨mk c,mk_ne_zero.mpr n,fun i => ?_⟩
  have z := test1.mp (le_refl (h (D.turns k) u q i)) (D.readForm v) (D.hits u q e i)
  change h (D.turns k) u q i ≤ mk (D.part 0 (u*v)) at z
  rw [e,D.part_scalar,ite_eq_left rfl] at z
  exact z

end Cuts.Coordinates
