module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard17_15`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard17_15
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,1610612736,5905580032,-1073741824,536870912,536870912,536870912,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.leaf0
  1074004097)),(2592,(.branchN 1074004097 [(480,(.leaf0 1074003970)),(672,(.branch1 1074003971 672 (.branchN 1074003972 [(816,(.branchN 1074004225 [(2976,(.leaf0 1074004356)),(912,(.branch1 1074004355 2592 (.leaf0 1074004420)))])),(2256,(.branch1 1074004037 912 (.branch1 1074004230 2592 (.branchN 1074004225 [(2976,(.leaf0 1074004484) ),(912,(.branch1 1074004483 2592 (.leaf0
  1074004548)))]))))])))])),(144,(.leaf0 2164523074)),(434,(.leaf0 1074270336)),(1202,(.leaf0 1074004034))]) )) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom)
  (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074004035))),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(672,(.branch1 1074003972 672 (.branchN 1074004161 [(2976,(.leaf0 1074004357)),(912,(.branch1 1074004356 2592 (.leaf0 1074004421)) )]))),(912,(.leaf0 1074802946))]))),(144,(.leaf0 2164523074)),(434,(.leaf0
  1074270337)),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004096 816 (.leaf0 1074004160)))]) )) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074004035))),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branch1 1074003972 672 (.branchN 1074004161 [(2976,(.leaf0 1074004357)),(912,(.branch1
  1074004356 2592 (.leaf0 1074004421)))]))))),(144,(.leaf0 2164523074)),(434,(.leaf0 1074270336)),(1202,(.leaf0 1074004034) ),(1970,(.leaf0 1074004096))]))) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074794628))),(2256,(.leaf0
  1074004035))])),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(672,(.branchN 1074003972 [(816,(.leaf0 1074004101)),(672,(.branchN 1074004161 [(2208,(.leaf0 1074004352)),(2976,(.leaf0 1074004357)),(912,(.branchN 1074004356 [(816,(.leaf0 1074004103) ),(2592,(.leaf0 1075601861))]))]))])),(912,(.leaf0 1074802946))]))),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1
  1074532546 816 (.branch1 1074532608 816 (.branch1 1074532355 672 (.leaf0 1074532672)))) )),(434,(.branchN 1074270337 [(672,(.leaf0 1074270336)),(338,(.leaf0 1074270211))])),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branchN 1074004097 [(912,(.leaf0 1074532546)),(2832,(.leaf0 1074004096))]))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by
  decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard17_15
