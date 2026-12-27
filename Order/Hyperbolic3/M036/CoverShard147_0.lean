module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard147_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard147_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1073741824,-1073741824,2147483648,-6442450944,1073741824,1073741824,2147483648,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2256,(.branchN 2164523200
  [(2112,(.leaf0 2164523265)),(816,(.branchN 4328784130 [(576,(.branch1 4328784069 816 (.leaf0 4328783878))),(2112,(.branch1 4328784069 480 (.leaf0 4328784134))),(816,(.leaf0 4328784194)),(2354,(.leaf0 4328784133))])),(2256,(.leaf0 2164523076) ),(1778,(.leaf0 2164523264))])),(721,(.leaf0 3221487683))])),(672,(.branchN 1074004034 [(816,(.branch1 1074004162 2592 (.branch1 1074004160 2592 (.branch1
  1074004037 672 (.leaf0 1075331457))))),(672,(.branch1 1074004160 2592 (.leaf0 1074004161))),(912,(.leaf0 3238264963)),(1488,(.leaf0 1074003971) ),(2256,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.branch1 1074004224 2592 (.branch1 1074004037 672 (.leaf0 1075327361))))])),(1778,(.leaf0 1074004035))])),(2208,(.leaf0 1074004096)),(1206,(.leaf0 1074270274)),(97,(.leaf0
  2147745858)),(914,(.leaf0 1074004097))]) ))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branchN 2164523200 [(816,(.branchN 4328784130 [(576,(.leaf0 4328783941)),(2112,(.branch1 4328784069 480 (.leaf0 4328784134))),(2354,(.leaf0 4328784192))])),(2256,(.leaf0 2164523076))]))),(672,(.branchN 1074004034
  [(816,(.branch1 1074004162 2592 (.branch1 1074004224 816 (.branch1 1074004160 2592 (.branch1 1074004038 672 (.leaf0 1075593669))) ))),(672,(.branch1 1074004160 2592 (.leaf0 1074004161))),(912,(.leaf0 3238264963)),(2640,(.leaf0 1074003971)),(1488,(.leaf0 1074003971)),(2256,(.branchN 1074004160 [(816,(.branchN 1074004161 [(480,(.leaf0 5385748613)),(672,(.branch1 1074004288 2592 (.branch1
  1074004038 672 (.leaf0 1075589572))))]) ),(2256,(.leaf0 1074004036))])),(721,(.leaf0 1074004099)),(1778,(.leaf0 1074004160)),(2546,(.leaf0 1074003971)),(1490,(.leaf0 1074004035))])),(2208,(.leaf0 1074004096)),(1206,(.leaf0 1074270274)),(97,(.leaf0 2147745858)),(146,(.leaf0 1074003970)),(914,(.leaf0 1074004097) )])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split
  ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branchN 2164523200 [(816,(.branch1 2164523266 2112 (.leaf0 2164523205))),(2256,(.leaf0 4295229508))]))),(672,(.branchN 1074004096 [(816,(.leaf0 1074004162)),(2592,(.branchN 1074004035 [(672,(.leaf0 1074004225)),(912,(.leaf0
  4312006788))]) ),(912,(.leaf0 3221487747)),(2640,(.leaf0 1074003971)),(2982,(.branch1 1074004162 2592 (.branch1 1074004160 2592 (.branch1 1074004037 672 (.leaf0 1074004353))))),(1105,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.branch1 1074004227 2592 (.branch1 1074004035 816 (.leaf0 1074003974))))])),(1399,(.branch1 1074004160 2592 (.branch1 1074004036 672 (.leaf0 1075069249)
  ))),(1394,(.leaf0 3238264963)),(2162,(.branchN 1074004160 [(816,(.leaf0 1074004227)),(912,(.leaf0 4295229572)),(2256,(.leaf0 4295229508))]))])),(2208,(.leaf0 1074004096)),(146,(.leaf0 1074003970)),(914,(.leaf0 1074004097))]) )) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf
  .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branch1 2164523200 816 (.branch1 2164523266 2112 (.leaf0 2165575685))))),(672,(.branchN 1074004034 [(816,(.branch1 1074004160 2592 (.leaf0
  1074004036) )),(912,(.leaf0 3238264963)),(2640,(.leaf0 1074003971)),(1488,(.leaf0 1074003971)),(2256,(.branch1 1074004160 816 (.branchN 1074004161 [(480,(.leaf0 5385748613)),(672,(.branch1 1074004288 2592 (.leaf0 1074004038)))]))),(2546,(.leaf0 1074003971))])),(2208,(.leaf0 1074004096) ),(146,(.leaf0 1074003970)),(914,(.leaf0 1074004097))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf
  .outsideGeom)))))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard147_0
