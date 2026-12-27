module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness shard `CoverShard192`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard192
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨536870912,3758096384,3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨268435456,3758096384,2684354560,4831838208,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(96,(.leaf0 1074004097)),(2400,(.branch1 1074004097 912 (.leaf0 1074003970))),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branchN 1074270337 [(2160,(.leaf0 3238531139)),(2256,(.branch1 1074270336 816 (.branch1 1074798851 912 (.leaf0
  5386543173))))])),(672,(.branch1 1074004097 912 (.branchN 1074536576 [(816,(.branch1 1074536641 2256 (.leaf0 1074536581) )),(912,(.leaf0 1074536516))]))),(2208,(.leaf0 1074003970)),(912,(.leaf0 1074004034)),(97,(.branch1 1074004097 912 (.leaf0 1074536641))),(578,(.branch1 1074004034 912 (.branch1 3238264899 480 (.leaf0 3239055616)))),(1346,(.branch1 2164523074 480 (.leaf0 2165051584)
  )),(1016,(.branchN 1074004096 [(816,(.branch1 1074003970 1488 (.leaf0 1074004036))),(912,(.leaf0 1074004161))]))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2400,(.branch1 1074004097 912 (.leaf0 1074003970))),(288,(.leaf0 1074003970)),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161)) ),(480,(.branch1 1074270336 816 (.branchN 1074536577 [(2160,(.leaf0
  4312539204)),(2256,(.branch1 1074536644 912 (.leaf0 5386281029)))]))),(672,(.branch1 1074004097 912 (.branchN 1074536641 [(2160,(.leaf0 4312539204)),(2256,(.branch1 1074536580 912 (.leaf0 5386281029)))]))),(2208,(.leaf0 1074003970)),(912,(.leaf0 1074004034) ),(97,(.leaf0 1074004097)),(578,(.branchN 1074004034 [(816,(.leaf0 1074003971)),(912,(.branchN 3238264899 [(1056,(.branch1 3238264836 2112
  (.leaf0 3238265153))),(480,(.leaf0 3239055616))]))])),(1346,(.branch1 2164523074 480 (.leaf0 2165051584))),(1016,(.branchN 1074004034 [(480,(.leaf0 1074532419)),(912,(.branch1 1074004099 816 (.branch1 1074003970 1488 (.leaf0 1074004037)) ))]))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2400,(.branch1 1074266241 912 (.leaf0
  1074532354))),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branch1 1074270336 816 (.leaf0 1074536577))),(672,(.branch1 1074004097 912 (.leaf0 1074536641)) ),(2208,(.leaf0 1074003970)),(912,(.leaf0 1074004034)),(97,(.leaf0 1074004097)),(578,(.branch1 1074004034 912 (.branch1 3238264899 480 (.leaf0 3239055616)))),(1346,(.branch1 2164523074 480 (.leaf0 2165051584))),(1016,(.branch1
  1074003970 1488 (.leaf0 1074004035)))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.leaf0 1074004097) ),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branch1 1074270336
  816 (.branch1 1074536640 816 (.branch1 1074536577 2256 (.branch1 1074536645 816 (.branch1 1074536582 816 (.leaf0 1074536583))))))),(672,(.branch1 1074004097 912 (.leaf0 1074536642))),(97,(.branchN 1074004097 [(912,(.leaf0 1074536641)),(720,(.leaf0 1074532355) )])),(1730,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branch1 1074270336 816 (.branch1 1074536640 816 (.branch1 1074536577 2256 (.leaf0 1074536645))))),(672,(.leaf0 1074004097)),(97,(.leaf0 1074004097) )]))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨805306368,3758096384,2684354560,4831838208,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(96,(.leaf0 1074004097)),(1056,(.branch1 1074003970 2112 (.branch1 1074004161 1394 (.leaf0 4312006913)))),(480,(.branch1 1074270337 2256 (.branchN 1074270336 [(2544,(.branch1 1074270276 912 (.leaf0 5386014853))),(338,(.leaf0 4312273155))]))
  ),(672,(.branchN 1074004097 [(912,(.leaf0 1074536641)),(1394,(.leaf0 3238265025)),(2162,(.branch1 1074004096 816 (.leaf0 1074004227)))])),(912,(.leaf0 1074004034)),(97,(.branch1 1074004097 912 (.leaf0 1074536641)))]))) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branch1 1074270336 816 (.leaf0 1074536577)
  )),(672,(.branch1 1074004097 912 (.leaf0 1074536641))),(97,(.leaf0 1074004097))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.branch1 1074004097 2162 (.leaf0 1074536641))),(97,(.leaf0 1074004097))]))))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(1056,(.branch1
  1074003970 2112 (.leaf0 1074004161))),(672,(.leaf0 1074004097)),(912,(.leaf0 1074004034)),(97,(.leaf0 1074004097))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.leaf0 1074004097)),(2208,(.leaf0 1074003970))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.branch1
  1074004097 2112 (.leaf0 1074003971) )),(1056,(.branch1 1074004034 144 (.leaf0 1074004160))),(480,(.branchN 1074270336 [(816,(.branch1 1074536640 816 (.branch1 1074536577 2256 (.leaf0 1074536645)))),(1058,(.leaf0 1074270211))])),(672,(.branchN 1074004097 [(2112,(.leaf0 1074003971)),(912,(.leaf0 1074536642))])),(97,(.branch1 1074004097 912 (.leaf0 1074536642) ))]))) (.leaf .outsideGeom)) (.split
  ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨536870912,3758096384,2684354560,5905580032,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩
  (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨536870912,3758096384,3758096384,5368709120,536870912,536870912,536870912,1073741824⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branch1 1074270336 816 (.leaf0 1074536577))),(672,(.branch1 1074004097 912 (.leaf0 1074536641))),(578,(.branch1 1074004034 912 (.branch1 3238264899 480
  (.leaf0 3239055616)))),(1346,(.branch1 2164789314 480 (.leaf0 2165051584)) ),(1016,(.leaf0 1074004096))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.leaf0 1074004097))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2400,(.branch1 1074266241 912 (.leaf0 1074532354))),(1056,(.branch1 1074003970 2112 (.leaf0
  1074004161))),(480,(.branch1 1074270336 816 (.leaf0 1074536577)) ),(672,(.branch1 1074004097 912 (.leaf0 1074536641))),(2208,(.leaf0 1074003970)),(578,(.branch1 1074004034 912 (.branch1 3238264899 480 (.leaf0 3239055616)))),(1346,(.branch1 2164789314 480 (.leaf0 2165051584))),(1016,(.leaf0 1074004096))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN
  1074003970 [(2112,(.leaf0 1074528449)),(816,(.leaf0 3255042051) )])),(2592,(.leaf0 1074003970)),(672,(.leaf0 1074266241)),(2208,(.leaf0 1074003970)),(578,(.branch1 1074004034 912 (.leaf0 3238264899))),(1346,(.leaf0 2164789377))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034) )]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(672,(.leaf0 1074004097)),(2208,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨536870912,3758096384,3221225472,7516192768,536870912,536870912,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨536870912,3758096384,3221225472,5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨536870912,3758096384,2684354560,5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨536870912,3758096384,2684354560,4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4))

end M036.CoverShard192
