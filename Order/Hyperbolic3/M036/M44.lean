module
public import Order.Hyperbolic3.M036.Checker

/-!
# Explicit eight-element ravel in `π₁(m036(-3, 2))`

Exhibits an eight-element ravel in `Witness.M44.GroupOfFilling`, separates its
eight elements via an explicit homomorphism into `S₈`, and verifies all eight
midpoint relations by kernel-checked relator scripts, proving non-diffuseness
and non-left-orderability.
-/

@[expose] public section
open Proof Extreme Proof.L
set_option maxRecDepth 65536

namespace Witness.M44
def r : Word := [a,a,b,a,a,B,B,A,B,B]
def s : Word := [a,b,b,a,b,b,b,a,b,b,a,b,a,a,b]
abbrev GroupOfFilling := W r s
def p : Equiv.Perm (Fin 8) := perm [7, 2, 6, 5, 1, 0, 4, 3] [5, 4, 1, 7, 6, 3, 2, 0] (by decide +kernel) (by decide +kernel)
def q : Equiv.Perm (Fin 8) := perm [2, 5, 4, 1, 7, 6, 3, 0] [7, 3, 0, 6, 2, 1, 5, 4] (by decide +kernel) (by decide +kernel)
def act : Bool → Equiv.Perm (Fin (5+3)) := fun b => if b then q else p
def data : List Item := [
  ⟨[],[A],[a],[]⟩,
  ⟨[A],[A,B,A],[b],[]⟩,
  ⟨[a],[A,B,A],[a,a,b,a,a],[]⟩,
  ⟨[b],[],[b,b],[]⟩,
  ⟨[A,B,A],[],[A,B,A,A,B,A],[]⟩,
  ⟨[a,a,b,a,a],[A,B,A,A,B,A],[b],[(11, 5), (5, 129), (0, 5)]⟩,
  ⟨[b,b],[A],[a,a,b,a,a],[(0, 69)]⟩,
  ⟨[A,B,A,A,B,A],[a],[b,b],[(7, 197), (2, 64)]⟩]

private lemma hr_ok : ∀ i, ev act r i = i := by decide +kernel
private lemma hs_ok : ∀ i, ev act s i = i := by decide +kernel
private lemma hn_ok : ((words data).map (key act)).Nodup := by decide +kernel
private lemma ok0 : ok r s data ⟨[],[A],[a],[]⟩ = true := by decide +kernel
private lemma ok1 : ok r s data ⟨[A],[A,B,A],[b],[]⟩ = true := by decide +kernel
private lemma ok2 : ok r s data ⟨[a],[A,B,A],[a,a,b,a,a],[]⟩ = true := by decide +kernel
private lemma ok3 : ok r s data ⟨[b],[],[b,b],[]⟩ = true := by decide +kernel
private lemma ok4 : ok r s data ⟨[A,B,A],[],[A,B,A,A,B,A],[]⟩ = true := by decide +kernel
private lemma ok5 : ok r s data ⟨[a,a,b,a,a],[A,B,A,A,B,A],[b],[(11, 5), (5, 129), (0, 5)]⟩ = true := by decide +kernel
private lemma ok6 : ok r s data ⟨[b,b],[A],[a,a,b,a,a],[(0, 69)]⟩ = true := by decide +kernel
private lemma ok7 : ok r s data ⟨[A,B,A,A,B,A],[a],[b,b],[(7, 197), (2, 64)]⟩ = true := by decide +kernel

private lemma hc_ok : data.all (ok r s data) = true := by
  change (ok r s data ⟨[],[A],[a],[]⟩ &&
    (ok r s data ⟨[A],[A,B,A],[b],[]⟩ &&
    (ok r s data ⟨[a],[A,B,A],[a,a,b,a,a],[]⟩ &&
    (ok r s data ⟨[b],[],[b,b],[]⟩ &&
    (ok r s data ⟨[A,B,A],[],[A,B,A,A,B,A],[]⟩ &&
    (ok r s data ⟨[a,a,b,a,a],[A,B,A,A,B,A],[b],[(11, 5), (5, 129), (0, 5)]⟩ &&
    (ok r s data ⟨[b,b],[A],[a,a,b,a,a],[(0, 69)]⟩ &&
    (ok r s data ⟨[A,B,A,A,B,A],[a],[b,b],[(7, 197), (2, 64)]⟩ && true)))))))) = true
  rw [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7]
  rfl

theorem checked : Ravel (support r s data) ∧ (support r s data).card = 8 :=
  verified r s act data hr_ok hs_ok hn_ok (by decide +kernel) hc_ok
theorem result : ¬ Diffuse GroupOfFilling ∧ ¬ LO GroupOfFilling :=
  let h : ¬ Diffuse GroupOfFilling := fun h => h _ checked.1
  ⟨h,noOrder h⟩
end Witness.M44
