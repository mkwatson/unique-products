module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard104_9`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard104_9
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2684354560,1610612736,5905580032,-1073741824,536870912,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-2684354560,1610612736,5905580032,-1610612736,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.leaf0 1074004097)),(2592,(.branchN 1074004097
  [(480,(.leaf0 1074003970)),(672,(.branch1 1074003971 672 (.branch1 1074003972 816 (.branchN 1074004225 [(2976,(.leaf0 1074004356)),(912,(.branch1 1074004355 2592 (.leaf0 1074004420)))]) )))])),(144,(.leaf0 2164523074)),(434,(.leaf0 1074270336)),(1202,(.leaf0 1074004034))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split
  ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2592 (.branchN 1074004097 [(480,(.leaf0 1074003970) ),(672,(.branch1 1074003971 672 (.branch1 1074003972 816 (.branchN 1074004100 [(816,(.leaf0 1074004355)),(2592,(.leaf0 1074004356))]))))]))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074536515))),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branch1 1074003972 672 (.branch1 1074003973 816 (.branchN 1074004289 [(2976,(.leaf0 1074004421)),(912,(.branch1 1074004420 2592 (.leaf0 1074004485)) )])))))),(434,(.leaf0 1074270274))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split
  ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074004035)) ),(2592,(.branchN 1074004097 [(480,(.leaf0 3221487747)),(2256,(.leaf0 1074532419))]))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-2952790016,1610612736,5905580032,-536870912,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 1488 (.branch1 1074536640 2592 (.leaf0 1074794628))) ),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(672,(.branch1 1074003972 672 (.branchN 1074003973 [(816,(.branchN 1074004289
  [(2976,(.leaf0 1074004421)),(912,(.branch1 1074004420 2592 (.leaf0 1074004485)))])),(2256,(.leaf0 1074004038))]))),(912,(.leaf0 1074802946))]))),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1 1074532546 816 (.leaf0 1074802881) ))),(434,(.branch1 1074270336 816 (.leaf0 1074536577))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004097 2832 (.leaf0
  1074004096)))]))) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074004035)) ),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(672,(.branch1 1074003972 672 (.branch1 1074003973 816 (.branchN 1074004289 [(2976,(.leaf0 1074004421)),(912,(.branch1 1074004420 2592 (.leaf0 1074004485)))])))),(912,(.leaf0
  1074802946))]))),(144,(.leaf0 2164523074)),(434,(.leaf0 1074270336)),(1202,(.branch1 1074004034 912 (.leaf0 3238264963) )),(1970,(.leaf0 1074004096))])))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 1488 (.branch1 1074004160 2592 (.leaf0 1074794628)))),(2592,(.branchN
  1074004097 [(480,(.leaf0 1074003970)),(672,(.branch1 1074003970 672 (.branchN 1074003971 [(816,(.leaf0 1074004101)),(672,(.branch1 1074004225 912 (.branch1 1074004355 816 (.leaf0 1074004103))) )]))),(912,(.leaf0 1074004162))])),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1 1074532546 816 (.leaf0 1074532545)))),(434,(.branch1 1074270337 672 (.leaf0
  1074270336))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963)) ),(1970,(.branchN 1074004097 [(912,(.leaf0 1074532546)),(2832,(.leaf0 1074004096))]))]))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074794628))),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672
  (.branchN 1074004097 [(672,(.branch1 1074003972 672 (.branch1 1074004161 912 (.leaf0 1074004356))) ),(912,(.leaf0 1074802946))]))),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1 1074532546 816 (.branch1 1074532608 816 (.leaf0 1074532356))))),(434,(.leaf0 1074270336)),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004096 337 (.leaf0 1074003971) ))])))
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074004035))),(2592,(.branch1 1074003970 672 (.branch1
  1074004097 672 (.branch1 1074003972 672 (.branch1 1074003973 816 (.branchN 1074004289 [(2976,(.leaf0 1074004421)),(912,(.branch1 1074004420 2592 (.leaf0 1074004485)) )])))))),(434,(.leaf0 1074270210)),(1970,(.leaf0 1074004096))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.leaf0 1074003970)),(2592,(.branch1 1074003970 672 (.leaf0 1074004097)))]) ))) (.split ⟨1,by decide⟩
  (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.leaf0 1074004097)),(2592,(.branchN 1074004097 [(480,(.leaf0 1074004099)),(912,(.leaf0 1074004162))])),(434,(.leaf0 1074270274)),(1970,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074004097 2256 (.leaf0 1074004035))),(2592,(.branch1 1074003970
  672 (.leaf0 1074004097)) )]))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074794628))),(2256,(.leaf0 1074004035))])),(2592,(.branchN 1074003970 [(480,(.leaf0 1074004035)),(672,(.branchN 1074004161 [(2976,(.branch1 1074004225 672 (.leaf0 1075068933))),(912,(.branchN 1074004097 [(672,(.branch1
  1074003973 672 (.leaf0 1074004229))),(912,(.leaf0 1075065154) )]))]))])),(144,(.leaf0 2164523074)),(912,(.leaf0 1074004034)),(337,(.leaf0 1074004096)),(439,(.leaf0 1074004096)),(434,(.leaf0 1074270336)),(1202,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(912,(.leaf0 3238264963))])),(1970,(.branch1 1074004096 337 (.branch1 1074004160 816 (.leaf0 1074003971) )))])))) (.split ⟨3,by decide⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,1610612736,5905580032,-536870912,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097 [(1488,(.branch1 1074004096 816 (.branch1 1074004160 2592 (.leaf0 1075056773)) )),(2256,(.leaf0 1074004035))])),(2592,(.branchN 1074004097
  [(480,(.leaf0 3221487747)),(912,(.leaf0 1074004162)),(2256,(.leaf0 1074004035))])),(439,(.leaf0 1074003970)),(1970,(.leaf0 2147745920))])))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-2684354560,1610612736,5905580032,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)))

end M036.CoverShard104_9
