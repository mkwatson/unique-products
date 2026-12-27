module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard105_5`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard105_5
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,3758096384,-536870912,5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(816,(.leaf0 1074004101)),(2256,(.leaf0 1074004165))])),(672,(.leaf0 1074004164))]) )),(1105,(.leaf0 2164523074))])))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split
  ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branch1 1074004096 480 (.branchN 1074004036 [(480,(.branchN 1074004160 [(192,(.branch1 1074004352 480 (.branchN 1074003974 [(816,(.branch1 1074004104 2256 (.leaf0 1074004545))),(2256,(.leaf0 1074004168))]))),(816,(.branch1 1074004356 2256 (.branchN 1074003970
  [(816,(.branch1 1074004104 2256 (.leaf0 1074004545)) ),(2256,(.leaf0 1074004296))])))])),(672,(.leaf0 1074004165))])))),(1105,(.leaf0 2164523074)),(1490,(.leaf0 1074004097))]))) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970) ),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(816,(.branch1 1074004101 2256 (.leaf0
  1074004353))),(2256,(.leaf0 1074004165))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 2164523074)),(1490,(.leaf0 1074004097))])))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))
  (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(1488,(.leaf0 1074004096)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004160 [(192,(.branchN 1074004288 [(480,(.branchN 1074004038 [(480,(.branch1 1074004295 672 (.leaf0
  1074004168))),(672,(.leaf0 1074004167))])),(672,(.leaf0 1074004166))])),(816,(.branchN 1074004292 [(816,(.leaf0 1074004166)),(2256,(.branchN 1074004036 [(480,(.branch1 1074004359 672 (.leaf0 1074004424) )),(672,(.leaf0 1074004167))]))]))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 2164523074)),(1490,(.leaf0 1074004097))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096) ),(528,(.branch1 1074003970 2640 (.leaf0 1074004035))),(1488,(.leaf0 1074004096)),(2256,(.branch1 1074004034 480 (.branch1 1074004096 480 (.branchN 1074004160 [(192,(.branch1 1074004288 480 (.branch1 1074004289 720 (.leaf0 1074003975)))),(816,(.branchN 1074004292 [(912,(.leaf0 6459490438)),(2256,(.branch1 1074004357 720 (.leaf0
  1074003975)))]))])) )),(1105,(.leaf0 2164523074)),(1490,(.branch1 1074003970 816 (.leaf0 1074004099))),(3026,(.leaf0 1074004097)),(3032,(.leaf0 1074266240))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard105_5
