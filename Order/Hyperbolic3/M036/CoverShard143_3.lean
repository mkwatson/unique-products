module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard143_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard143_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,3758096384,-1610612736,5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(528,(.branch1 1074003970 2640 (.leaf0 1074004160)) ),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970
  [(816,(.leaf0 1074004101)),(2256,(.branch1 1074003973 816 (.leaf0 1074004166)))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 1074004034))])))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)
  ),(528,(.branch1 1074003970 2640 (.leaf0 1074004160))),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(816,(.leaf0 1074004101)),(2256,(.branch1 1074003973 816 (.leaf0 1074004166)))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 1074004034))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0
  1074004096) ),(528,(.branch1 1074003970 2640 (.leaf0 1074004160))),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(816,(.leaf0 1074004101)),(2256,(.branch1 1074003973 816 (.leaf0 1074004166)))])),(672,(.branch1 1074004164 2256 (.leaf0 1074003973)))]))),(1105,(.leaf0 1074004034))]) )) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split
  ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(528,(.branch1 1074003970 2640 (.leaf0 1074004160)) ),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(816,(.leaf0 1074004101)),(2256,(.branch1 1074003973 816 (.leaf0 1074004166)))])),(672,(.branch1 1074004164 2256 (.leaf0 1074003973)))]))),(1105,(.leaf0 1074004034)),(2841,(.leaf0
  1074266241))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard143_3
