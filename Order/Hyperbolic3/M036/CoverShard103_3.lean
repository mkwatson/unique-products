module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard103_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard103_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,-3758096384,-536870912,-5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.leaf0 1074004034))))) (.split ⟨1,by
  decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096) ),(2256,(.branch1 1074004034 1488 (.leaf0 1074003971))),(1105,(.leaf0 1074004097))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004034 1488 (.leaf0
  1074003971))),(1105,(.leaf0 1074004097))])))))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074266306 480 (.leaf0 1074266116) ))),(2256,(.leaf0
  1074004034)),(2982,(.leaf0 1074003970)),(721,(.branch1 1074270336 816 (.branch1 1074528385 480 (.branch1 1074528324 2256 (.branch1 1074528512 2256 (.leaf0 1074528454))))))])))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096) ),(2256,(.branchN 1074004096
  [(816,(.leaf0 1074004162)),(2256,(.branch1 1074004097 480 (.branch1 1074004160 816 (.leaf0 1074004292))))])),(1105,(.leaf0 1074004097))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074266305 480 (.branch1 1074266180 2256 (.branch1 1074266368 2256 (.leaf0 1074266246)))) )),(528,(.branch1 1074004096
  2256 (.leaf0 1074532354))),(2256,(.branchN 1074004096 [(816,(.leaf0 1074004162)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004160 [(2112,(.leaf0 1074004352)),(816,(.branch1 1074004356 2256 (.branch1 1075581376 816 (.leaf0 1075839490))))])),(672,(.branch1 1074004292 2256 (.branch1 1074004352 2256 (.leaf0 1074004291))) )])))])),(2982,(.leaf0
  1074003970)),(1105,(.branch1 1074004034 912 (.leaf0 3238264961))),(721,(.branch1 1074270336 816 (.branch1 1074528385 480 (.branch1 1074528324 2256 (.branch1 1074528512 2256 (.leaf0 1074528454))))))]) )))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard103_3
