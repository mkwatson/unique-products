module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard18_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard18_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨3758096384,-1610612736,-5905580032,-1073741824,536870912,536870912,536870912,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004034 [(480,(.leaf0 1074004161)),(672,(.leaf0 1074004160))])),(1488,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0 1074003970))) ),(5816,(.leaf0 1074004096))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom))))) (.leaf
  .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004097 [(912,(.branchN 1074004161 [(1056,(.branch1 1074004224 816 (.leaf0 1074004288) )),(2592,(.leaf0 1074004224))])),(1105,(.leaf0 1074004035))])),(1488,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1
  1074004096 816 (.branch1 1074004160 1488 (.leaf0 1074004224)))),(5816,(.leaf0 1074004096))]) )) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004097 [(912,(.branch1 1074004161 1056 (.leaf0 1074004226))),(1105,(.leaf0 1074532419))])),(1488,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0
  1074003970)))),(5816,(.leaf0 1074004096))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.branch1 1074266241 912 (.leaf0 1074266114) )),(480,(.leaf0 1074003970)),(672,(.branch1 1074004034 912 (.branch1 1074004099 816 (.leaf0 1074004035)))),(720,(.branchN 1074004097 [(912,(.branch1 1074004161 1056 (.leaf0
  1074004224))),(2640,(.leaf0 1074528259)),(1105,(.leaf0 1074004035))])),(1488,(.branchN 1074004097 [(912,(.leaf0 1074536641)),(2640,(.leaf0 1074003971) )])),(2256,(.leaf0 1074004097)),(1441,(.branch1 1074003970 288 (.branch1 1074004160 672 (.leaf0 1074004226)))),(338,(.leaf0 1074004034)),(2642,(.branch1 1074004096 816 (.branchN 1074004160 [(672,(.leaf0 1074004036)),(1488,(.branch1 1074004225 2640
  (.leaf0 1074003973)))]))),(5816,(.branch1 1074004096 672 (.leaf0 1074004035) ))]))) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard18_2
