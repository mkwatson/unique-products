module
public import Order.Polycyclic.Reduction.Metric
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite alphabet with formal brackets. A weight-i letter costs t^i.
No choice of Hall basis, freeness or torsion hypotheses are needed. -/
@[expose] public section
namespace Poly.Words
open Set Real
open scoped commutatorElement
variable {G : Type} [Group G] {S E : Set G} {i j k n : ℕ} {x y : G} {t u v : ℝ}

inductive Atom (S : Set G) : ℕ → G → Prop
  | gen {x : G} : x ∈ S → Atom S 1 x
  | neg {x : G} : x ∈ S → Atom S 1 x⁻¹
  | br {i j : ℕ} {x y : G} : Atom S i x → Atom S j y → Atom S (i+j) ⁅x,y⁆

theorem Atom.pos (a : Atom S i x) : 0 < i := by
  induction a <;> omega

theorem Atom.inv (a : Atom S i x) : Atom S i x⁻¹ := by
  cases a with
  | gen h => exact .neg h
  | neg h => rw [inv_inv]; exact .gen h
  | br l r => rw [commutatorElement_inv,add_comm]; exact .br r l

theorem finite_atoms (f : S.Finite) (n : ℕ) :
    {x | ∃ i ≤ n, Atom S i x}.Finite := by
  induction n with
  | zero =>
    apply (finite_empty (α := G)).subset
    rintro x ⟨i,hi,h⟩
    exact (h.pos.not_ge hi).elim
  | succ n ih =>
    refine ((f.union (f.image Inv.inv)).union (ih.image2 (fun a b => ⁅a,b⁆) ih)).subset ?_
    rintro x ⟨i,hi,h⟩
    cases h with
    | gen m => exact .inl (.inl m)
    | neg m => exact .inl (.inr ⟨_,m,rfl⟩)
    | br l r =>
      have := l.pos
      have := r.pos
      exact .inr ⟨_,⟨_,by omega,l⟩,_,⟨_,by omega,r⟩,rfl⟩

/-- Tree height bounds the lower-central term, which suffices even without
the stronger weight-additivity theorem for the lower central series. -/
theorem Atom.deep (a : Atom S i x) (hi : 2^n ≤ i) :
    x ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n generalizing i x with
  | zero => exact Subgroup.mem_top _
  | succ n ih =>
    rw [pow_succ] at hi
    have p : 0 < (2:ℕ)^n := by positivity
    cases a with
    | gen | neg => omega
    | @br i j x y l r =>
      by_cases h : 2^n ≤ i
      · exact Subgroup.commutator_mem_commutator (ih l h) (Subgroup.mem_top _)
      rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (ih r (by omega))

/-- E restricts the letters of minimum weight k, to allow their collection
one at a time. Higher letters are unrestricted. -/
inductive Cost (S : Set G) (t : ℝ) (k : ℕ) (E : Set G) : G → ℝ → Prop
  | one : Cost S t k E 1 0
  | letter {i : ℕ} {x : G} : Atom S i x → k ≤ i → (i = k → x ∈ E) → Cost S t k E x (t^i)
  | mul {x y : G} {u v : ℝ} : Cost S t k E x u → Cost S t k E y v → Cost S t k E (x*y) (u+v)
  | inc {x : G} {u v : ℝ} : Cost S t k E x u → u ≤ v → Cost S t k E x v

abbrev W (S : Set G) (t : ℝ) (k : ℕ) := Cost S t k univ

theorem atom (a : Atom S i x) : W S t i x (t^i) := .letter a le_rfl (fun _ => trivial)

theorem Cost.nonneg (a : Cost S t k E x u) (pt : 0 ≤ t) : 0 ≤ u := by
  induction a with
  | one => exact le_rfl
  | letter => exact pow_nonneg pt _
  | mul _ _ ih jh => exact add_nonneg ih jh
  | inc _ le ih => exact ih.trans le

theorem Cost.down (a : Cost S t k E x u) (h : i ≤ k) : W S t i x u := by
  induction a with
  | one => exact .one
  | letter p le _ => exact .letter p (h.trans le) (fun _ => trivial)
  | mul _ _ l r => exact l.mul r
  | inc _ le ih => exact ih.inc le

theorem Cost.promote (a : Cost S t k ∅ x u) : W S t (k+1) x u := by
  induction a with
  | one => exact .one
  | letter p le m => exact .letter p (Nat.succ_le_of_lt (lt_of_le_of_ne le
      (fun e => m e.symm))) (fun _ => trivial)
  | mul _ _ l r => exact l.mul r
  | inc _ le ih => exact ih.inc le

theorem Cost.restrict {F : Set G} (a : Cost S t k E x u) (h : E ⊆ F) :
    Cost S t k F x u := by
  induction a with
  | one => exact .one
  | letter p le m => exact .letter p le (fun e => h (m e))
  | mul _ _ l r => exact l.mul r
  | inc _ le ih => exact ih.inc le

theorem Cost.inv (a : Cost S t k E x u) : W S t k x⁻¹ u := by
  induction a with
  | one => rw [inv_one]; exact .one
  | letter p le _ => exact .letter p.inv le (fun _ => trivial)
  | mul _ _ l r => rw [mul_inv_rev,add_comm]; exact r.mul l
  | inc _ le ih => exact ih.inc le

/-- Moving one letter across a product creates one new bracket per letter. -/
theorem by_atom (pt : 0 ≤ t) (a : Atom S i x) (b : Cost S t j E y v) :
    Cost S t j E (x*y*x⁻¹) (exp (t^i) * v) := by
  induction b with
  | one => simp only [mul_one,mul_inv_cancel,mul_zero]; exact .one
  | @letter l y h le m =>
    have hi := a.pos
    have br : Cost S t j E ⁅x,y⁆ (t^(i+l)) :=
      .letter (.br a h) (by omega) (by omega)
    rw [show x*y*x⁻¹ = ⁅x,y⁆*y by simp [commutatorElement_def]]
    apply (br.mul (.letter h le m)).inc
    rw [pow_add,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (pow_nonneg pt _)
  | @mul y z u v _ _ l r =>
    rw [show x*(y*z)*x⁻¹ = (x*y*x⁻¹)*(x*z*x⁻¹) by group,mul_add]
    exact l.mul r
  | inc _ le ih => exact ih.inc (mul_le_mul_of_nonneg_left le (exp_pos _).le)

theorem Cost.conj (a : Cost S t i univ x u) (pt : 0 ≤ t) (b : Cost S t j E y v) :
    Cost S t j E (x*y*x⁻¹) (exp u * v) := by
  induction a generalizing y v with
  | one => simpa using b
  | letter h _ _ => exact by_atom pt h b
  | @mul x z u w _ _ l r =>
    rw [show x*z*y*(x*z)⁻¹ = x*(z*y*z⁻¹)*x⁻¹ by group,exp_add,mul_assoc (exp u)]
    exact l (r b)
  | inc _ le ih => exact (ih b).inc (mul_le_mul_of_nonneg_right (exp_le_exp.mpr le) (b.nonneg pt))

theorem expn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ exp a - 1 := by linarith [add_one_le_exp a]

theorem comm_letter (pt : 0 ≤ t) (a : W S t i x u) (b : Atom S j y) :
    W S t (i+j) ⁅x,y⁆ ((exp u - 1)*t^j) := by
  induction a with
  | one => simp [commutatorElement_def]; exact .one
  | @letter l x h le _ =>
    apply (Cost.letter (t := t) (E := univ) (h.br b) (Nat.add_le_add_right le j) (fun _ => trivial)).inc
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (t^l)]) (pow_nonneg pt _)
  | mul a _ l r =>
    rw [commutatorElement_mul_left_eq_conj_mul]
    apply ((a.conj pt r).mul l).inc
    rw [exp_add]; exact le_of_eq (by ring)
  | inc _ le ih => exact ih.inc (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (exp_le_exp.mpr le) _) (pow_nonneg pt _))

theorem Cost.comm (a : Cost S t i univ x u) (pt : 0 ≤ t) (b : W S t j y v) :
    W S t (i+j) ⁅x,y⁆ ((exp u - 1)*(exp v - 1)) := by
  induction a with
  | one => simp [commutatorElement_def]; exact .one
  | @letter l x h le _ =>
    have val := (comm_letter pt b h).inv
    rw [commutatorElement_inv] at val
    exact (val.down (by omega)).inc (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (t^l)]) (expn (b.nonneg pt)))
  | mul a _ l r =>
    rw [commutatorElement_mul_left_eq_conj_mul]
    apply ((a.conj pt r).mul l).inc
    rw [exp_add]; exact le_of_eq (by ring)
  | inc _ le ih => exact ih.inc (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (exp_le_exp.mpr le) _) (expn (b.nonneg pt)))

end Poly.Words
