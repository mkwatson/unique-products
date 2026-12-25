module

public import Order.Gardam.Flag

@[expose] public section

noncomputable section
namespace Cuts.Index
open Associates
local notation "mk" => Associates.mk
variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [AddCommGroup V] [Module R V]
local notation "D" => Associates R
local notation "F" => V →ₗ[R] R
variable {A B C : List V} {v w : V}
def rel : List V → List V → D
  | [], _ => 1
  | v::A, B =>
    let h : d (R:=R) v A ∣ d v (A++B) := reduce fun _ z => (kappend.mp z).1
    Classical.choose h * rel A B

theorem spec : vol (R:=R) (A++B) = rel A B * (vol A * vol B) := by
  induction A with
  | nil => simp [vol,rel]
  | cons x t ih =>
    simp only [List.cons_append,vol,rel,ih]
    have h : d (R:=R) x t ∣ d x (t++B) := reduce fun _ z => (kappend.mp z).1
    conv_lhs => rw [Classical.choose_spec h]
    ac_rfl

theorem factors : vol (R:=R) (A++B) ≠ 0 →
    rel (R:=R) A B ≠ 0 ∧ vol (R:=R) A ≠ 0 ∧ vol (R:=R) B ≠ 0 := by
  rw [spec,mul_ne_zero_iff,mul_ne_zero_iff]
  exact id

theorem symm (n : vol (R:=R) (A++B) ≠ 0) : rel (R:=R) A B = rel B A := by
  have p := perm (R:=R) (List.perm_append_comm (l₁:=A) (l₂:=B))
  rw [spec,spec,mul_comm (vol (R:=R) B)] at p
  exact mul_right_cancel₀ (mul_ne_zero (factors n).2.1 (factors n).2.2) p

def EquivList (R : Type*) [CommRing R] [Module R V] (A B : List V) :=
  ∀ l : V →ₗ[R] R, kill l A ↔ kill l B

theorem congR (n : vol (R:=R) (A++B) ≠ 0) (e : EquivList R B C) :
    rel (R:=R) A B = rel A C := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    rw [List.cons_append,vol,mul_ne_zero_iff] at n
    rw [rel,rel,ih n.2]
    congr 1
    have nn := (mul_ne_zero_iff.mp (show d (R:=R) x t * vol t ≠ 0 from
      (factors (A:=x::t) (B:=B) (by rw [List.cons_append,vol]; exact mul_ne_zero n.1 n.2)).2.1)).1
    apply mul_left_cancel₀ nn
    have a : d (R:=R) x t ∣ d x (t++B) := reduce fun _ z => (kappend.mp z).1
    have b : d (R:=R) x t ∣ d x (t++C) := reduce fun _ z => (kappend.mp z).1
    rw [←Classical.choose_spec a,←Classical.choose_spec b]
    exact dcongr fun l => by simp only [kappend,e l]

theorem congrRel {A' B' : List V} (n : vol (R:=R) (A++B) ≠ 0)
    (m : vol (R:=R) (A'++B') ≠ 0) (ea : EquivList R A A') (eb : EquivList R B B') :
    rel (R:=R) A B = rel A' B' := by
  have p := congR n eb
  have k : vol (R:=R) (A++B') ≠ 0 := by
    rw [spec,←p]
    exact mul_ne_zero (factors n).1 (mul_ne_zero (factors n).2.1 (factors m).2.2)
  have l : vol (R:=R) (B'++A) ≠ 0 := by
    rw [perm List.perm_append_comm]
    exact k
  exact p.trans ((symm k).trans ((congR l ea).trans (symm m).symm))

theorem move (n : vol (R:=R) ((v::A)++B) ≠ 0) :
    rel (R:=R) (v::A) B * d v A = rel A (v::B) * d v B := by
  have h : ((v::A)++B).Perm (A++v::B) := List.perm_middle.symm
  have e := perm (R:=R) h
  rw [spec,spec,vol,vol] at e
  have p := (factors n).2
  rw [vol,mul_ne_zero_iff] at p
  apply mul_right_cancel₀ (mul_ne_zero p.1.2 p.2)
  convert e using 1 <;> ac_rfl

theorem extend (n : vol (R:=R) ((v::A)++B) ≠ 0)
    (e : d (R:=R) v (A++B) = d v A) : rel (R:=R) (v::A) B = rel A B := by
  apply mul_right_cancel₀ (mul_ne_zero (factors n).2.1 (factors n).2.2)
  rw [←spec,List.cons_append,vol,spec,e,vol]
  ac_rfl

theorem relPerm {A' B' : List V} (n : vol (R:=R) (A++B) ≠ 0)
    (a : A.Perm A') (b : B.Perm B') : rel (R:=R) A B = rel A' B' := by
  exact congrRel n (by rw [←perm (a.append b)]; exact n)
    (fun l => by simp [kill,a.mem_iff]) (fun l => by simp [kill,b.mem_iff])
end Cuts.Index
