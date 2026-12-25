module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The conclusions concern the ambient group ring, even if the two generators
generate only a proper subgroup. The trace specifies more than invertibility. -/

@[expose] public section

namespace Inversion
open MonoidAlgebra

def InfinitePowers {G : Type*} [Group G] (g : G) : Prop :=
  Function.Injective (fun n : ℕ => g ^ n)

def TraceUnit (R : Type*) [Ring R] {G : Type*} [Group G] (t : G) : Prop :=
  ∃ u v : MonoidAlgebra R G, u * v = 1 ∧ v * u = 1 ∧
    u + v = single t 1 + single t⁻¹ 1 ∧ ∀ g r, u ≠ single g r

end Inversion

namespace Coincide
open Inversion

/-- One reversed translation and two distinct roots. -/
structure Roots (G : Type*) [Group G] where
  a : G
  c : G
  y : G
  z : G
  n : ℕ
  m : ℕ
  left : a ^ n = y
  right : (a * z) ^ n = y
  top : c ^ m = z
  flip : c * y = y⁻¹ * c
  yz : Commute y z
  longY : InfinitePowers y
  longZ : InfinitePowers z

end Coincide
