module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard144_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard144_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨536870912,2684354560,3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2400,(.leaf0 1074004097)),(1056,(.branch1 1074003970 2112 (.leaf0
  1074004161))),(672,(.leaf0 1074004097) ),(2208,(.leaf0 1074003970)),(912,(.leaf0 2147745858)),(97,(.leaf0 1074004097)),(578,(.branch1 1074004034 912 (.leaf0 3238264899))),(1346,(.leaf0 2164523074)),(1016,(.branchN 1074004096 [(816,(.branch1 1074003970 1488 (.leaf0 1074004036))),(912,(.leaf0 3221487809))]))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074004032 [(816,(.leaf0 1074004096) ),(2400,(.leaf0 1074004097)),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.leaf0 1074004097)),(2208,(.leaf0 1074003970)),(912,(.leaf0 2147745858)),(97,(.leaf0 1074004097)),(578,(.branch1 2147745858 912 (.leaf0 3238264899))),(1346,(.leaf0 2164523074)),(1016,(.branch1 1074004034 912 (.branch1 1074004099 816 (.branch1 1074003970 1488 (.leaf0
  5368971333)) )))]))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0
  1074004096)),(2400,(.branch1 1074004097 912 (.leaf0 1074004161) )),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.branch1 1074004097 2162 (.leaf0 1074004161))),(2208,(.leaf0 1074003970)),(912,(.leaf0 2147745858)),(97,(.leaf0 1074004097)),(578,(.branch1 1074004034 912 (.leaf0 3238264899))),(1346,(.leaf0 2164523074)),(1016,(.branchN 1074003970 [(1488,(.branch1 1074004035 912 (.leaf0
  4312006788) )),(2256,(.leaf0 3238264963))]))]))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.leaf0 1074004097)),(2208,(.leaf0 1074003970)),(912,(.leaf0 2147745858) ),(1016,(.leaf0 1074003970))]))) (.leaf
  .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard144_3
