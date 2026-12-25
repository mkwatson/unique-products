module

public import Order.Classification
public import Order.Nil.Plates
public import Order.Nil.Double
public import Order.Nil.Engel
public import Order.Sol.Dihedral

/-! The reduction to these six families for Hirsch length at most four is
proved in the companion note. Each model gives a witness in the group itself. -/

@[expose] public section

namespace Retreat
open Fibres
variable {G : Type} [Group G]

/-- A finite quotient with abelian kernel, a nilpotent model, or a subgroup
with the affine law of a dihedral extension. -/
def Models (G : Type) [Group G] : Prop :=
  (∃ (P : Type) (_ : Group P) (_ : Finite P) (π : G →* P), IsMulCommutative π.ker) ∨
  (∃ n : ℕ, Nonempty (Nil.Chart 2 (2 + (n : ℤ)) G)) ∨
  (∃ n : ℕ, Nonempty (Nil.Chart 3 (2 + (n : ℤ)) G)) ∨
  Nonempty (Nil.Extension.Model G) ∨
  (∃ n : ℕ, Nonempty (Nil.Engel.Model n G)) ∨
  (∃ K : Subgroup G, Nonempty (Affine K))

theorem obstruction [Nontrivial G] [Finite (Abelianization G)] (h : Models G) :
    ¬UniqueProds G := by
  rcases h with ⟨P, gp, fp, π, ab⟩ | ⟨n, ⟨a⟩⟩ | ⟨n, ⟨a⟩⟩ | ⟨a⟩ | ⟨n, ⟨a⟩⟩ | ⟨K, ⟨a⟩⟩
  · exact Fibres.obstruction π
  · exact Nil.turn2 a
  · exact Nil.turn3 a
  · exact Nil.Extension.nonUP a.some
  · exact Nil.Engel.nonUP a
  · exact fun up => a.nonUP (UniqueProds.of_injective_mulHom
      K.subtype.toMulHom Subtype.val_injective up)

/-- The group-theoretic input needed for the implication from unique products. -/
def Reduction (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, Group.FG H → Nontrivial H → Finite (Abelianization H) → Models H

theorem equivalences (red : Reduction G) :
    (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Local G) := by
  have h : UniqueProds G ↔ Local G := by
    refine ⟨fun up H fg nt => ⟨fun fin => ?_⟩, Local.up⟩
    exact obstruction (red H fg nt fin)
      (UniqueProds.of_injective_mulHom H.subtype.toMulHom Subtype.val_injective up)
  exact ⟨(diffuse_iff h).symm, h⟩

end Retreat
