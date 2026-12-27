module
public import Order.Hyperbolic3.M036.MovePoolData1A
public import Order.Hyperbolic3.M036.MovePoolData1B

/-!
# Generated data: trace-ring / F-bucket pool selector `MovePoolDef1` (scaling `α_1`)

Generated data module assembling the 48 `ClusterTree` tables for scaling index `1`.
-/

@[expose] public section
namespace M036.MovePoolDef1
open M036.MovePoolEngine M036.MovePoolData1A M036.MovePoolData1B

def pool : Fin 6 → Fin 8 → ClusterTree
  | ⟨0, _⟩, ⟨0, _⟩ => tree_0_0
  | ⟨0, _⟩, ⟨1, _⟩ => tree_0_1
  | ⟨0, _⟩, ⟨2, _⟩ => tree_0_2
  | ⟨0, _⟩, ⟨3, _⟩ => tree_0_3
  | ⟨0, _⟩, ⟨4, _⟩ => tree_0_4
  | ⟨0, _⟩, ⟨5, _⟩ => tree_0_5
  | ⟨0, _⟩, ⟨6, _⟩ => tree_0_6
  | ⟨0, _⟩, ⟨7, _⟩ => tree_0_7
  | ⟨1, _⟩, ⟨0, _⟩ => tree_1_0
  | ⟨1, _⟩, ⟨1, _⟩ => tree_1_1
  | ⟨1, _⟩, ⟨2, _⟩ => tree_1_2
  | ⟨1, _⟩, ⟨3, _⟩ => tree_1_3
  | ⟨1, _⟩, ⟨4, _⟩ => tree_1_4
  | ⟨1, _⟩, ⟨5, _⟩ => tree_1_5
  | ⟨1, _⟩, ⟨6, _⟩ => tree_1_6
  | ⟨1, _⟩, ⟨7, _⟩ => tree_1_7
  | ⟨2, _⟩, ⟨0, _⟩ => tree_2_0
  | ⟨2, _⟩, ⟨1, _⟩ => tree_2_1
  | ⟨2, _⟩, ⟨2, _⟩ => tree_2_2
  | ⟨2, _⟩, ⟨3, _⟩ => tree_2_3
  | ⟨2, _⟩, ⟨4, _⟩ => tree_2_4
  | ⟨2, _⟩, ⟨5, _⟩ => tree_2_5
  | ⟨2, _⟩, ⟨6, _⟩ => tree_2_6
  | ⟨2, _⟩, ⟨7, _⟩ => tree_2_7
  | ⟨3, _⟩, ⟨0, _⟩ => tree_3_0
  | ⟨3, _⟩, ⟨1, _⟩ => tree_3_1
  | ⟨3, _⟩, ⟨2, _⟩ => tree_3_2
  | ⟨3, _⟩, ⟨3, _⟩ => tree_3_3
  | ⟨3, _⟩, ⟨4, _⟩ => tree_3_4
  | ⟨3, _⟩, ⟨5, _⟩ => tree_3_5
  | ⟨3, _⟩, ⟨6, _⟩ => tree_3_6
  | ⟨3, _⟩, ⟨7, _⟩ => tree_3_7
  | ⟨4, _⟩, ⟨0, _⟩ => tree_4_0
  | ⟨4, _⟩, ⟨1, _⟩ => tree_4_1
  | ⟨4, _⟩, ⟨2, _⟩ => tree_4_2
  | ⟨4, _⟩, ⟨3, _⟩ => tree_4_3
  | ⟨4, _⟩, ⟨4, _⟩ => tree_4_4
  | ⟨4, _⟩, ⟨5, _⟩ => tree_4_5
  | ⟨4, _⟩, ⟨6, _⟩ => tree_4_6
  | ⟨4, _⟩, ⟨7, _⟩ => tree_4_7
  | ⟨5, _⟩, ⟨0, _⟩ => tree_5_0
  | ⟨5, _⟩, ⟨1, _⟩ => tree_5_1
  | ⟨5, _⟩, ⟨2, _⟩ => tree_5_2
  | ⟨5, _⟩, ⟨3, _⟩ => tree_5_3
  | ⟨5, _⟩, ⟨4, _⟩ => tree_5_4
  | ⟨5, _⟩, ⟨5, _⟩ => tree_5_5
  | ⟨5, _⟩, ⟨6, _⟩ => tree_5_6
  | ⟨5, _⟩, ⟨7, _⟩ => tree_5_7

end M036.MovePoolDef1
end
