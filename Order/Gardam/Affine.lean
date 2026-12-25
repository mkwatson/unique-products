module

public import Order.Gardam.Example
public import Mathlib.GroupTheory.OrderOfElement

/-! The affine subgroup, on the doubled grid so its two glide shifts
are integral. Its generators include all even translations. -/

@[expose] public section

namespace Sol.Affine
open Cuts Equiv
noncomputable section

abbrev Motion := Perm L
def tr (v : L) : Motion := Equiv.addLeft (2 • v)
def a : Motion := s.σ.toEquiv.trans (Equiv.addLeft (1,0))
def b : Motion := t.σ.toEquiv.trans (Equiv.addLeft (1,1))
def generators : Set Motion := {a,b} ∪ Set.range tr
def Γ : Subgroup Motion := Subgroup.closure generators

theorem tr_apply (v x : L) : tr v x = (2*v.1 + x.1, 2*v.2 + x.2) := by
  ext <;> simp [tr]
theorem a_apply (x : L) : a x = (1+x.1,-x.2) := by
  simp [a,s,A]
theorem b_apply (x : L) : b x = (1+(3*x.1-2*x.2),1+(4*x.1-3*x.2)) := by
  rfl

def chart : Geo.Chart L Γ where
  f v := ⟨tr v, Subgroup.subset_closure (Or.inr ⟨v,rfl⟩)⟩
  plus v w := by
    apply Subtype.ext
    change tr (v+w) = tr v * tr w
    apply Perm.ext
    intro x
    simp [Perm.mul_apply,tr_apply]
    constructor <;> ring

def model : Model Γ where
  F := chart
  inj := by
    intro v w h
    have hv : tr v = tr w := congrArg Subtype.val h
    have e := congrArg (fun q : Motion => q 0) hv
    simp [tr_apply] at e
    ext <;> omega
  a := ⟨a,Subgroup.subset_closure (Or.inl (Or.inl rfl))⟩
  b := ⟨b,Subgroup.subset_closure (Or.inl (Or.inr rfl))⟩
  aa := by
    apply Subtype.ext
    change a * a = tr (1,0)
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply,a_apply] ; ring
  bb := by
    apply Subtype.ext
    change b * b = tr (1,1)
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply,b_apply] <;> ring
  actA := by
    intro v
    apply Subtype.ext
    change a * tr v = tr (A v) * a
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply,a_apply,A] <;> ring
  actB := by
    intro v
    apply Subtype.ext
    change b * tr v = tr (B v) * b
    apply Perm.ext
    intro x
    ext <;> simp [tr_apply,b_apply,B] <;> ring

theorem nonUP : ¬ UniqueProds Γ := model.nonUP
end
end Sol.Affine
