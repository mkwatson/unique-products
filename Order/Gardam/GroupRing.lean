module

public import Order.Gardam.Coordinates
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
namespace Cuts.Coordinates
open MonoidAlgebra
open scoped Classical
variable {G : Type*} [Group G] (D : Coordinates G) {k : Type*} [Field k]
local notation "R" => MonoidAlgebra k G
local notation "ι" => of k G

theorem unique_term (u v : R) (i j : ℤ) (a : D.part i u ≠ 0) (b : D.part j v ≠ 0)
    (uniq : ∀ x y, D.part x u ≠ 0 → D.part y v ≠ 0 →
      prod x y = prod i j → x = i ∧ y = j) :
    D.part (prod i j) (u*v) ≠ 0 := by
  rw [←D.decompose u,←D.decompose v,Finset.sum_mul,map_sum,Finset.sum_eq_single_of_mem i
    ((D.mem u i).mpr a)]
  · rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem j ((D.mem v j).mpr b)]
    · rw [D.piece_mul,D.slice,ite_eq_left rfl]
      exact mul_ne_zero (mul_ne_zero a (by simpa using b)) (by simp)
    intro y hy ny
    have h : prod i y ≠ prod i j := fun e => ny (uniq i y a ((D.mem _ _).mp hy) e).2
    rw [D.piece_mul,D.slice,ite_eq_right h]
  intro x hx nx
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro y hy
  have h : prod x y ≠ prod i j :=
    fun e => nx (uniq x y ((D.mem _ _).mp hx) ((D.mem _ _).mp hy) e).1
  rw [D.piece_mul,D.slice,ite_eq_right h]

def block (r : Bool) (f g : Poly k) := D.scalar k f + D.piece (sign r) g

theorem adj (r : Bool) (f g : Poly k) :
    D.block r f g * D.block r ((D.axis r).flip f) (-g) =
    D.scalar k ((D.axis r).delta f g) := by
  have e (q : Poly k) : ι (D.lift (sign r)) * D.scalar k q =
      D.scalar k ((D.axis r).flip q) * ι (D.lift (sign r)) := by
    rw [D.transport,twist,D.letter]
    rfl
  have inv (v : L) : (D.axis r).σ ((D.axis r).σ v) = v := by
    have h := (D.axis r).refl ((D.axis r).σ v)
    rw [(D.axis r).fixed, ← (D.axis r).refl v,add_comm ((D.axis r).σ v)] at h
    exact add_right_cancel h
  have ef : (D.axis r).flip ((D.axis r).flip f) = f := by
    unfold Axis.flip
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [AddMonoidAlgebra.coeff_domCongr,AddMonoidAlgebra.coeff_domCongr]
    rw [show (D.axis r).σ.symm ((D.axis r).σ.symm x) = x by
      apply (D.axis r).σ.injective
      apply (D.axis r).σ.injective
      simp [inv]]
  have sq : ι (D.lift (sign r)) * ι (D.lift (sign r)) = D.scalar k ((D.axis r).Y k) := by
    rw [←map_mul,D.sq,Axis.Y,D.scal_single,of_apply]
  unfold block piece Axis.delta
  rw [map_neg,neg_mul,←sub_eq_add_neg,add_mul,mul_sub,mul_sub,mul_assoc,e,ef,
    mul_assoc _ _ (D.scalar k g * _),←mul_assoc (ι (D.lift (sign r))),e,
    mul_assoc _ (ι (D.lift (sign r))),sq]
  rw [←mul_assoc (D.scalar k g) (D.scalar k f),←map_mul (D.scalar k) g f,mul_comm g f]
  simp only [←mul_assoc,←map_mul,map_sub]
  rw [show g * (D.axis r).flip g * (D.axis r).Y k =
    (D.axis r).Y k * (D.axis r).flip g * g by ring]
  abel

theorem letter_part (u : R) (r : Bool) (i : ℤ) :
    D.part (sign r - i) (ι (D.lift (sign r)) * u) =
    D.part (sign r - i) (ι (D.lift (sign r)) * D.piece i (D.part i u)) := by
  conv_lhs => rw [← D.decompose u,Finset.mul_sum,map_sum]
  rw [Finset.sum_eq_single i]
  · intro j _ h
    have ne : prod (sign r) j ≠ sign r - i := by
      cases r <;> simp [prod,sign] <;> omega
    rw [show ι (D.lift (sign r)) = D.piece (sign r) (1:Poly k) by simp [piece],
      D.piece_mul,D.slice,ite_eq_right ne]
  intro h
  have z := not_not.mp (mt (D.mem _ _).mpr h)
  simp [piece,z]

theorem pair (r : Bool) (f g : Poly k) (u : R) (i : ℤ) (l : sign r*i ≤ 0) :
    D.part i (D.block r f g * u) =
      f * D.part i u + (D.axis r).Y k * g * (D.axis r).flip (D.part (sign r-i) u) ∧
    D.part (sign r-i) (D.block r f g * u) =
      f * D.part (sign r-i) u + g * (D.axis r).flip (D.part i u) := by
  have e (q : Poly k) : ι (D.lift (sign r)) * D.scalar k q =
      D.scalar k ((D.axis r).flip q) * ι (D.lift (sign r)) := by
    rw [D.transport,twist,D.letter]
    rfl
  have back := D.letter_part u r (sign r-i)
  rw [sub_sub_cancel] at back
  have turn (q : Poly k) : ι (D.lift (sign r)) * D.piece i q =
      D.piece (sign r-i) ((D.axis r).flip q) := by
    rw [piece,←mul_assoc,e,mul_assoc,←map_mul (of k G),D.reduced _ _ l]
    rfl
  have ret (q : Poly k) : ι (D.lift (sign r)) * D.piece (sign r-i) q =
      D.piece i ((D.axis r).flip q * (D.axis r).Y k) := by
    rw [piece,←mul_assoc,e,←D.reduced _ _ l,map_mul (of k G),
      mul_assoc,←mul_assoc (ι (D.lift (sign r))),←map_mul (of k G),D.sq,piece,map_mul,
      Axis.Y,D.scal_single,of_apply,mul_assoc]
  unfold block
  rw [piece,add_mul,mul_assoc]
  simp only [map_add,D.scalar_part]
  rw [back,ret,D.slice,ite_eq_left rfl,D.letter_part u r i,turn,D.slice,ite_eq_left rfl]
  exact ⟨by ring,rfl⟩

theorem part_scalar (f : Poly k) (i : ℤ) :
    D.part i (D.scalar k f) = if (0:ℤ) = i then f else 0 := by
  rw [← D.piece_zero,D.slice]

def table (k : Type*) [Field k] : Table k (MonoidAlgebra k G) where
  axis := D.axis
  cf u i := D.part i u
  finite u := ⟨(D.indices u).sup Int.natAbs,
    fun i hi => Finset.le_sup (f:=Int.natAbs) ((D.mem _ _).mpr hi)⟩
  nonempty u hu := by
    by_contra! h
    exact hu (D.separate fun i => by rw [h,map_zero])
  block := D.block
  scalar := D.scalar k
  scalar_mul := map_mul _
  scalar_one := map_one _
  scalar_ne f hf z := by
    have e := D.part_scalar f 0
    rw [z,map_zero,ite_eq_left rfl] at e
    exact hf e.symm
  scalar_zero_outside f i h := by rw [D.part_scalar,ite_eq_right (Ne.symm h)]
  unique := D.unique_term
  clear := D.clear
  adj := D.adj
  pair := D.pair
  scalar_cf := D.scalar_part

def lifts (k : Type*) [Field k] : Lifts (D.table k) where
  pos := D.pos
  coeff u v i := D.read u i v
  origin := by change D.part 0 1 = (1:Poly k); simpa using D.part_scalar (1:Poly k) 0
  divides u i h v := by
    change D.part i u ∣ D.part 0 (u*v)
    have e : u = D.piece i (D.part i u) := by
      apply D.separate
      intro j
      rw [D.slice]
      by_cases q : i = j
      · rw [q,ite_eq_left rfl]
      rw [ite_eq_right q]
      by_contra n
      exact q (h j n).symm
    conv_rhs => rw [e,piece,mul_assoc,D.scalar_part]
    exact dvd_mul_right _ _

end Cuts.Coordinates
