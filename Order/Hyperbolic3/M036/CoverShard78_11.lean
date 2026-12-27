module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard78_11`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard78_11
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,-2684354560,3221225472,-6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-536870912,-2684354560,3221225472,-7516192768,536870912,536870912,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,-2684354560,3221225472,-5368709120,268435456,536870912,1073741824,1073741824⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(864,(.leaf0 1074004097) ),(480,(.branch1 1074004034 2256 (.branch1 1074004160 2256 (.branch1 1074004224
  816 (.branch1 1074004290 2256 (.branch1 1074004036 2256 (.leaf0 1074004039))))))),(672,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2640,(.leaf0 1074003971)),(2256,(.branch1 1074532544 816 (.branch1 1074802947 912 (.leaf0 5420101765)))),(2982,(.leaf0 1074004160) ),(1105,(.branch1 1074536515 912 (.branch1 4312539329 480 (.branch1 4312539459 912 (.leaf0 4313338176))))),(2162,(.branch1
  1074004161 912 (.leaf0 1074802880)))])),(1440,(.branch1 1074270336 816 (.branchN 1074536577 [(480,(.leaf0 1074536644)),(672,(.leaf0 1074536704))]))),(2208,(.leaf0 1074004096) ),(97,(.leaf0 1074004034)),(146,(.leaf0 1074003970)),(633,(.leaf0 1074266114))]))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(480,(.branch1 2164523074 2256 (.branch1 2164523200 2256 (.leaf0 2164523076)))),(672,(.branchN 1074004096 [(2640,(.leaf0 1074003971)),(1105,(.branch1 1074536641 480 (.leaf0 4312539268))),(2162,(.leaf0 1074004099) )])),(97,(.leaf0 2147745858)),(146,(.leaf0 1074003970))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074003969 [(864,(.leaf0 2147745921)),(480,(.branch1 2164523074 2256 (.branch1 2164523200 2256 (.branch1 2164523264 816 (.branch1 2164523330 2256 (.branchN 2164523076 [(912,(.leaf0 7583563975)),(2256,(.leaf0 2164523079)),(1494,(.leaf0 2164523458))])) )))),(672,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2640,(.leaf0 1074003971)),(2256,(.branch1 1074532544 816 (.branch1 1074802947
  912 (.leaf0 5420101765)))),(1105,(.branch1 1074536641 480 (.branch1 4312539268 2256 (.branch1 4312539456 816 (.leaf0 4313338244)))) ),(2162,(.branch1 1074004161 912 (.leaf0 1074802880)))])),(1440,(.branchN 1074270337 [(480,(.branch1 3238531200 816 (.leaf0 3239059715))),(672,(.leaf0 1074536640))])),(2208,(.leaf0 1074004096)),(97,(.leaf0 1074004034)),(146,(.leaf0 1074003970))]))) (.split ⟨3,by
  decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(864,(.leaf0 2147745921) ),(480,(.branch1 2164523074 2256 (.branch1 2164523200 2256 (.branch1 2164523264 816 (.branch1 2164523330 2256 (.branch1 2164523076 2256 (.leaf0 2164523079))))))),(672,(.branchN 1074004096 [(2640,(.leaf0 1074003971)),(1105,(.leaf0
  1074536641))])),(146,(.leaf0 1074003970))]))))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(864,(.leaf0 1074270337) ),(480,(.branch1 1074004034 2256 (.branch1 1074004160 2256 (.leaf0 1074004036)))),(672,(.branchN
  1074004096 [(816,(.leaf0 1074004162)),(2640,(.leaf0 1074003971)),(1105,(.leaf0 1074536641))])),(2208,(.leaf0 1074004096)),(146,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(864,(.leaf0 1074270337) ),(480,(.branch1 1074004034 2256 (.branch1 1074004160 2256 (.leaf0 1074004036)))),(672,(.branchN 1074004096 [(816,(.leaf0
  1074004162)),(2640,(.leaf0 1074003971)),(1105,(.leaf0 1074536641))])),(2208,(.leaf0 1074004096)),(146,(.leaf0 1074003970))]))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branch1 2164523200 2256 (.branch1 2164523264 816 (.branch1 2164523330 2256
  (.branch1 2164523392 816 (.branch1 2164523076 2256 (.leaf0 2164523080) ))))))),(672,(.branchN 1074004096 [(816,(.leaf0 1074004162)),(2640,(.leaf0 1074003971)),(1105,(.leaf0 1074536641))])),(2208,(.leaf0 1074004096)),(146,(.leaf0 1074003970) )])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-268435456,-2684354560,3221225472,-5368709120,268435456,536870912,1073741824,1073741824⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branch1 2164523200 2256 (.branch1 2164523264 816 (.branch1 5402526018 2256 (.branchN 5402525954 [(192,(.branch1
  5402525767 912 (.leaf0 5402525896))),(816,(.branch1 5402525895 2256 (.branch1 5402525768 912 (.leaf0 5402525897))) )])))))),(672,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2640,(.leaf0 1074003971)),(2256,(.branch1 1074532544 816 (.branchN 1074802881 [(480,(.branch1 5386547461 2256 (.leaf0 5386547584))),(672,(.leaf0 1074803008))])) ),(1105,(.leaf0 1074536641))])),(1440,(.branch1 1074270336
  816 (.branch1 1074536642 912 (.branch1 1074536577 480 (.leaf0 5386281157))))),(2208,(.leaf0 1074004096)),(146,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branch1 2164523200 2256
  (.branch1 2164523264 816 (.branch1 5402526018 2256 (.branchN 5402525954 [(192,(.leaf0 5402525767) ),(816,(.branch1 5402525895 2256 (.leaf0 5402525768)))])))))),(672,(.branchN 1074004096 [(2640,(.leaf0 1074003971)),(1105,(.leaf0 1074536641))]))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branch1 2164523200
  2256 (.branch1 2164523264 816 (.branch1 5402526018 2256 (.branch1 5402526080 816 (.branch1 5402526148 2256 (.leaf0 5402525768) ))))))),(672,(.branchN 1074004096 [(2640,(.leaf0 1074003971)),(1105,(.leaf0 1074536641))])),(146,(.leaf0 1074003970))]))))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.leaf
  .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-536870912,-2684354560,3221225472,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)))

end M036.CoverShard78_11
