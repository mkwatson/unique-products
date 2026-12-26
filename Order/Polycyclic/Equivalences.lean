module

public import Order.Polycyclic.Reduction.Assembly

/-! For a virtually polycyclic group, unique products, local indicability, diffuseness and
left-orderability are equivalent. There is no torsion or finite generation hypothesis. -/

@[expose] public section

namespace Poly
open Fibres
variable {G : Type} [Group G]

/-- Unique products, local indicability, diffuseness and left-orderability agree for every
virtually polycyclic group. -/
theorem VirtuallyPolycyclic.equivalences (h : VirtuallyPolycyclic G) :
    (UniqueProds G ↔ Local G) ∧ (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Left G) :=
  ⟨⟨up_local h, Local.up⟩, ⟨fun u => diffuse_of_left (up_local h u).left, Diffuse.up⟩,
    ⟨fun u => (up_local h u).left, fun l => (diffuse_of_left l).up⟩⟩

end Poly
