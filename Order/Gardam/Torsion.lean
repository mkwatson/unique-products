module

public import Order.Gardam.Affine
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Sol.Affine
open Cuts Equiv
noncomputable section

def Shape (g : Motion) : Prop :=
  ∃ m n p q e : ℤ,
    (∀ x : L, g x = (m*x.1 + n*x.2 + p, e*(2*n*x.1 + m*x.2) + q)) ∧
    (e = 1 ∨ e = -1) ∧ m*m - 2*n*n = 1 ∧
    (m - 1 - 2*q) % 4 = 0 ∧ (n - 2*q) % 4 = 0 ∧ (2*p - 1 + e) % 4 = 0

variable {g : Motion}

theorem Shape.shift (h : Shape g) (v : L) : Shape (tr v * g) := by
  obtain ⟨m,n,p,q,e,w,r,d,i,j,k⟩ := h
  refine ⟨m,n,p+2*v.1,q+2*v.2,e,?_,r,d,by omega,by omega,by omega⟩
  intro x
  ext <;> simp [tr_apply,w] <;> ring

theorem Shape.leftA (h : Shape g) : Shape (a * g) := by
  obtain ⟨m,n,p,q,e,w,r,d,i,j,k⟩ := h
  refine ⟨m,n,1+p,-q,-e,?_,by omega,d,by omega,by omega,by omega⟩
  intro x
  ext <;> simp [a_apply,w] <;> ring

theorem Shape.leftB (h : Shape g) : Shape (b * g) := by
  obtain ⟨m,n,p,q,e,w,r,d,i,j,k⟩ := h
  refine ⟨3*m-4*e*n,3*n-2*e*m,1+3*p-2*q,1+4*p-3*q,-e,?_,by omega,?_,?_,?_,?_⟩
  · intro x
    rcases r with rfl|rfl <;> ext <;> simp [b_apply,w] <;> ring
  · rcases r with rfl|rfl <;> nlinarith
  all_goals rcases r with rfl|rfl <;> ring_nf <;> omega

theorem shape (h : g ∈ Γ) : Shape g := by
  have ia : a⁻¹ = tr (-1,0) * a := by
    apply inv_eq_of_mul_eq_one_left
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply,a_apply]; ring
  have ib : b⁻¹ = tr (-1,-1) * b := by
    apply inv_eq_of_mul_eq_one_left
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply,b_apply] <;> ring
  have it (v : L) : (tr v)⁻¹ = tr (-v) := by
    apply inv_eq_of_mul_eq_one_left
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply]
  apply Subgroup.closure_induction_left (p:=fun u _ => Shape u) _ _ _ h
  · refine ⟨1,0,0,0,1,?_,by decide,by decide,by decide,by decide,by decide⟩
    intro x
    simp
  · intro x hx y _ hy
    rcases hx with (rfl|rfl)|⟨v,rfl⟩
    · exact hy.leftA
    · exact hy.leftB
    exact hy.shift _
  · intro x hx y _ hy
    rcases hx with (rfl|rfl)|⟨v,rfl⟩
    · rw [ia,mul_assoc]
      exact hy.leftA.shift _
    · rw [ib,mul_assoc]
      exact hy.leftB.shift _
    rw [it]
    exact hy.shift _

/-- A positive expanding rotation cannot be periodic. Its successive
first-coordinate differences satisfy a second-order recurrence. -/
def gap (g : Motion) (j : ℕ) : ℤ := ((g^j) (1,0)).1 - ((g^j) 0).1

theorem rotation {m n p q : ℤ} (w : ∀ x : L,
    g x = (m*x.1+n*x.2+p,2*n*x.1+m*x.2+q)) (d : m*m-2*n*n = 1)
    (gt : 1 < m) {k : ℕ} (hk : k ≠ 0) (h : g^k = 1) : False := by
  have recu (j : ℕ) : gap g (j+2) = 2*m*gap g (j+1) - gap g j := by
    unfold gap
    rw [pow_succ',pow_succ' g j]
    simp only [Perm.mul_apply,w]
    linear_combination (((g^j) 0).1 - ((g^j) (1,0)).1) * d
  have grow (j : ℕ) : 1 ≤ gap g j ∧ gap g j < gap g (j+1) := by
    induction j with
    | zero => simpa [gap,w] using gt
    | succ j ih =>
      rw [recu]
      constructor
      · omega
      nlinarith
  have h1 := grow (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
  have e : gap g k = 1 := by simp [gap,h]
  omega

theorem translation {p q : ℤ} (w : ∀ x : L, g x = (x.1+p,x.2+q))
    {k : ℕ} (hk : k ≠ 0) (h : g^k = 1) : p = 0 ∧ q = 0 := by
  have iter (i : ℕ) : (g^i) 0 = ((i:ℤ)*p,(i:ℤ)*q) := by
    induction i with
    | zero => simp; rfl
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply,w,ih]
      ext <;> simp <;> ring
  have e := iter k
  simpa [h,Prod.ext_iff,eq_comm,hk] using e

theorem noPeriod (hg : g ∈ Γ) {k : ℕ} (hk : k ≠ 0) (h : g^k = 1) : g = 1 := by
  obtain ⟨m,n,p,q,e,w,r,d,i,j,l⟩ := shape hg
  have hs : (g^2)^k = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,h,one_pow]
  rcases r with rfl|rfl
  · have le : m*m+2*n*n ≤ 1 := by
      by_contra! gt
      apply rotation (m:=m*m+2*n*n) (n:=2*m*n) (p:=m*p+n*q+p) (q:=2*n*p+m*q+q)
        _ _ gt hk hs
      · intro x
        ext <;> simp [pow_two,w] <;> ring
      · linear_combination (m*m-2*n*n+1) * d
    have z : n = 0 := by nlinarith
    subst n
    have r : m = 1 ∨ m = -1 := by
      have hh : (m-1)*(m+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with t|t <;> omega
    have hm : m = 1 := by omega
    subst m
    have v : ∀ x : L, g x = (x.1+p,x.2+q) := by intro x; simp [w]
    obtain ⟨rfl,rfl⟩ := translation v hk h
    exact Perm.ext fun x => by simp [v]
  · have v : ∀ x : L, (g^2) x = (x.1+(m*p+n*q+p),x.2+(-2*n*p-m*q+q)) := by
      intro x
      ext <;> simp [pow_two,w]
      · linear_combination x.1*d
      · linear_combination x.2*d
    have z := (translation v hk hs).1
    have hh : ((m+1)%4 * (p%4) + (n%4)*(q%4)) % 4 = 0 := by
      rw [Int.add_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod,
        show (m+1)*p+n*q = m*p+n*q+p by ring,z]
      rfl
    by_cases hq : q % 2 = 0
    · rw [show (m+1)%4 = 2 by omega,show n%4 = 0 by omega] at hh
      omega
    rw [show (m+1)%4 = 0 by omega,show n%4 = 2 by omega] at hh
    omega

theorem torsionFree : IsMulTorsionFree Γ := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hn hx
  apply hn
  apply Subtype.ext
  exact noPeriod x.property hx.orderOf_pos.ne' (congrArg Subtype.val (pow_orderOf_eq_one x))

end
end Sol.Affine
