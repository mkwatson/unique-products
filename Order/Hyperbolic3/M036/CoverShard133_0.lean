module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard133_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard133_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,-3758096384,-1610612736,-5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096
  [(816,(.leaf0 1074004290)),(2256,(.leaf0 1074004288))])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0 1074270337) )]))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1
  1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004290)),(2256,(.branch1 1074004288 816 (.leaf0 1074004355)))]) ),(672,(.branch1 1074004227 2256 (.branch1 1074004288 2256 (.leaf0 1075319042))))]))),(1105,(.leaf0 1074004097))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by
  decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004290)),(2256,(.leaf0 1074004288) )])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0 1074270337))]))) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom)
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074004161))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004290) ),(2256,(.leaf0 1074004288))])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0 1074004097))])))))))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by
  decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074004161))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004290)),(2256,(.leaf0 1074004291))])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0
  1074004097) ),(1490,(.leaf0 1074004034))]))) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard133_0
