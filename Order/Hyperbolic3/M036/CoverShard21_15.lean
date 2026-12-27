module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard21_15`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard21_15
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,-2684354560,1610612736,-5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074532546 480 (.leaf0
  4329312260)))),(2256,(.leaf0 2147745858)),(2982,(.leaf0 1074004096)),(721,(.branch1 1074270337 480 (.branch1 1074270336 816 (.branch1 1074270275 2256 (.branch1 1074270400 2256 (.leaf0 6442979590) ))))),(2162,(.leaf0 1074004034)),(2840,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1
  1074266241 912 (.leaf0 1074532546))),(2256,(.leaf0 2147745858)),(721,(.branch1 1074270336 816 (.branch1 1074270337 480 (.branch1 1074270276 2256 (.branch1 1074270464 2256 (.leaf0 6442979526) ))))),(2162,(.leaf0 2147745858)),(2840,(.leaf0 1074003970))]))) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf
  .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074532545 480 (.branch1 1074532420 2256 (.branch1 1074532674 480 (.branch1 1074532672 2256 (.leaf0 7516983750)) ))))),(2256,(.leaf0 2147745858)),(2982,(.leaf0 1074004096)),(721,(.branch1 1074270337 480 (.branch1 1074270336 816 (.branch1 1074270275 2256 (.branch1 1074270400 2256 (.leaf0
  6442979590)))))),(2162,(.leaf0 1074004034) ),(2840,(.branch1 1074004096 816 (.leaf0 1074004160)))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074532545 480 (.branch1 1074532420 2256 (.branch1 1074532674 480 (.leaf0 6476796224)) )))),(2256,(.leaf0 2147745858)),(2982,(.leaf0 1074004096)),(721,(.branch1 1074270337 480 (.branch1 1074270336 816 (.branch1 1074270275 2256 (.branch1 1074270400 2256 (.leaf0 6442979590)))))),(2162,(.leaf0
  1074004034)),(2840,(.branch1 1074004096 816 (.leaf0 1074004160) ))])))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074004097 912
  (.branchN 1074532545 [(480,(.branch1 1074532420 2256 (.branch1 1074532608 2256 (.leaf0 1074532422)))),(672,(.leaf0 1074802944))]) )),(2640,(.leaf0 1074003970)),(528,(.branch1 1074003970 816 (.leaf0 1074004096))),(2256,(.leaf0 1074004034)),(2982,(.leaf0 1074004096)),(1105,(.branch1 1074004034 912 (.branchN 3238264961 [(2592,(.leaf0 3238264900)),(480,(.branch1 3238265090 912 (.leaf0
  3239317825))),(912,(.branch1 3238265089 480 (.branch1 3238264901 2256 (.branchN 3238265216 [(816,(.leaf0 3239862725)),(2256,(.leaf0 3238264903))]) )))]))),(721,(.branchN 1074270337 [(480,(.branch1 1074270275 2256 (.branch1 1074270336 816 (.branch1 1074270400 2256 (.leaf0 1074270278))))),(672,(.leaf0 1074536642))])),(2162,(.branch1 1074004097 912 (.leaf0 1074532545)) ),(2930,(.branch1 2164523137
  480 (.branch1 2164523010 816 (.branch1 2164523075 2256 (.branchN 2164523328 [(816,(.leaf0 2165854595)),(2256,(.leaf0 2164523078))]))))),(2840,(.branch1 1074004096 816 (.branch1 1074004160 2640 (.leaf0 1074003972)))),(2073,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard21_15
