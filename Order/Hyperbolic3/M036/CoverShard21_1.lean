module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard21_1`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard21_1
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,-3758096384,536870912,-5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074266306 480 (.leaf0 1074266116)) )),(2256,(.leaf0 1074004034)),(2982,(.leaf0 1074003970)),(721,(.branch1 1074270336 816 (.branch1 1074528385 480 (.branch1 1074528324 2256 (.branch1 1074528512 2256 (.leaf0 1074528454)))))),(2840,(.leaf0 1074004096))])))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.branch1 1074004096 576 (.leaf0 1074528449) )),(1104,(.branch1 1074266241 912 (.branchN 1074266305 [(480,(.branch1 1074266180 2256 (.branch1 1074266368 2256 (.branch1 1074266246 912 (.leaf0 7617380423))))),(672,(.leaf0 1074802944))]))),(2640,(.leaf0 1074003970)),(528,(.branch1 1074003970 816 (.branch1 1074004096 816 (.leaf0 1074004224)))
  ),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.branch1 1074004290 912 (.leaf0 6476267590))),(2160,(.leaf0 5402525765)),(2256,(.branchN 1074004034 [(912,(.leaf0 6476267590)),(1488,(.leaf0 1074003974)),(1494,(.leaf0 1074004102))]))])),(672,(.branch1 1074004227 2256 (.branchN 1074004288 [(816,(.leaf0 1074004355)),(2256,(.branch1 1074004352 816 (.branch1
  1074004419 2256 (.branch1 1074004480 816 (.leaf0 1074004546))) ))])))]))),(2982,(.leaf0 1074003970)),(1105,(.branch1 1074004034 912 (.branchN 3238264961 [(1056,(.leaf0 3239051332)),(912,(.leaf0 3238265089))]))),(721,(.branch1 1074004096 816 (.branchN 1074528385 [(480,(.branch1 1074528324 2256 (.branch1 1074528512 2256 (.branch1 1074528454 912 (.leaf0 7617642567)) ))),(672,(.leaf0
  1074798848))]))),(2930,(.branch1 2164523010 816 (.leaf0 2164523137))),(2840,(.branch1 1074004096 816 (.branch1 1074004160 2640 (.leaf0 1074004225)))),(2073,(.leaf0 1074004096))]) ))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074266305 480 (.branch1 1074266180 2256 (.branch1
  1074266368 2256 (.leaf0 1074266246)) )))),(2640,(.leaf0 1074003970)),(528,(.branch1 1074003970 816 (.leaf0 1074004096))),(2256,(.branch1 1074004034 1488 (.leaf0 1074536451))),(1105,(.branch1 1074004034 912 (.branch1 3238264961 912 (.branch1 3238265089 480 (.branch1 3238264901 2256 (.branch1 3238265154 912 (.branch1 3238265218 480 (.branch1 3238265216 2256 (.leaf0 3238264969))))
  ))))),(721,(.branch1 1074270337 480 (.branch1 1074270275 2256 (.branch1 1074270336 816 (.branch1 1075052736 2256 (.leaf0 1075052870)))))),(2930,(.branch1 2164523137 480 (.branch1 2164523010 816 (.branch1 2164523075 2256 (.branch1 2164523204 912 (.branch1 2164523332 480 (.branch1 2164523328 2256 (.branch1 2164523522 816 (.branch1 2164523586 2256 (.leaf0 2166886919))) ))))))),(2840,(.branch1
  1074003970 672 (.leaf0 1074004035)))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074532545 480 (.branch1 1074532420 2256 (.branch1 1074532608 2256 (.leaf0 1074532486) ))))),(2640,(.leaf0
  1074003970)),(528,(.branch1 1074003970 816 (.leaf0 1074004096))),(2256,(.leaf0 1074004034)),(1105,(.branch1 1074004034 912 (.branch1 3238264961 912 (.branch1 3238265089 480 (.branch1 3238264901 2256 (.branch1 3238265154 912 (.branch1 3238265159 2256 (.branchN 3238265218 [(816,(.leaf0 3240387141)),(480,(.branch1 3238265216 2256 (.leaf0 3238264970)))]) ))))))),(721,(.branch1 1074270337 480
  (.branch1 1074270275 2256 (.branch1 1074270336 816 (.branch1 1074270400 2256 (.leaf0 1074270534)))))),(2930,(.branch1 2164523010 816 (.branch1 2164523137 480 (.branch1 2164523076 2256 (.branch1 2164523267 912 (.branch1 2164523266 2256 (.branch1 2164523136 816 (.branchN 2164523331 [(816,(.leaf0 2166641220) ),(480,(.branch1 2164523328 2256 (.leaf0 2164523530)))])))))))),(2840,(.branch1 1074003970
  672 (.leaf0 1074004035)))]) )))))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard21_1
