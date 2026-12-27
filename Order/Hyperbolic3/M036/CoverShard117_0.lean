module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard117_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard117_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,-2684354560,-3221225472,-6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.branch1 1074003970 2592 (.leaf0
  1074004160))),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(1488,(.branch1 1074003970 2592 (.leaf0 1074004035)) ),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branch1 3238265089 480 (.branchN 3238265154 [(2256,(.leaf0 3238264902)),(1494,(.leaf0 3238265221))]))))),(1490,(.leaf0 1074004034)),(3026,(.leaf0 1074003970)),(3032,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 2147745858)),(2640,(.branch1 1074003970 2592 (.leaf0 1074004160))),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238265089 [(480,(.branchN 3238265154 [(2256,(.leaf0
  3238264902)),(1494,(.leaf0 3238265219))])),(672,(.leaf0 3238265155))]))) ),(1490,(.leaf0 1074004034)),(3026,(.branch1 1074003970 816 (.leaf0 1074003971))),(3032,(.leaf0 1074003970))]))))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by
  decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(1488,(.leaf0 1074003970)),(2256,(.branchN 1074004097 [(480,(.branchN
  3238264834 [(816,(.leaf0 4345561220)),(480,(.branchN 3238265089 [(480,(.branchN 3238264835 [(192,(.branch1 3238264838 480 (.branchN 3238265158 [(2592,(.leaf0 3238265160)),(912,(.branch1 3238265288 2256 (.leaf0 3238265161))),(626,(.leaf0 8606974466))])) ),(816,(.branch1 3238265094 2256 (.branchN 3238265159 [(2592,(.leaf0 3238265160)),(912,(.branch1 3238265096 2256 (.leaf0
  3238265161))),(626,(.leaf0 8606974466))])))])),(672,(.leaf0 3238265155))]))])),(672,(.leaf0 1074004160))]) ),(1490,(.branch1 1074004034 2256 (.leaf0 3221487683))),(3026,(.branch1 1074003970 816 (.leaf0 1074004099))),(3032,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branch1 3238265089 480 (.branchN 3238264835 [(192,(.leaf0 3238265158)),(816,(.branch1 3238265094 2256 (.leaf0 3238265159)) )]))))),(1490,(.leaf0 1074004096)),(3026,(.leaf0 1074003970)),(3032,(.leaf0 2147745794))]))) (.leaf .outsideGeom)) (.split ⟨1,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(1488,(.leaf0 1074003970)),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branch1 3238265089 480 (.branchN 3238264835 [(192,(.leaf0 3238265158) ),(816,(.branch1 3238265094 2256 (.leaf0 3238265159)))]))))),(1490,(.leaf0 1074004096)),(3026,(.branch1 1074003970 816 (.leaf0 1074004099))),(3032,(.leaf0
  1074003970))]))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(480,(.branch1 3238264835 816 (.leaf0 3238265028) )),(672,(.leaf0 1074004035))])),(1056,(.leaf0 1074004034)),(480,(.branch1 2164523136 2256 (.branch1 2164523074 2256 (.branch1 2164523137 480
  (.branchN 2164523010 [(192,(.leaf0 2164523334)),(816,(.branch1 2164523142 2256 (.leaf0 2164523335)))]))))),(672,(.leaf0 1074004034) ),(97,(.branch1 1074004034 720 (.leaf0 3238265024))),(289,(.leaf0 2164523137)),(578,(.branch1 1074004097 912 (.leaf0 1074532546))),(1346,(.leaf0 1074270337))]))))) (.leaf .outsideGeom))))))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard117_0
