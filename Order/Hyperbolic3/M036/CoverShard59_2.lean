module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard59_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard59_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2684354560,-1610612736,-5905580032,-1073741824,536870912,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨2684354560,-1610612736,-5905580032,-1610612736,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom)
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074003970 [(192,(.leaf0
  3238264835)),(816,(.branch1 1074004097 912 (.branchN 1074003971 [(816,(.branch1 1074003973 2592 (.leaf0 6459490688))),(2592,(.leaf0 5419303232))]))),(193,(.leaf0 1074004161))])),(1488,(.branch1 1074004097 912 (.leaf0 1074004161)) ),(2256,(.leaf0 1074004097)),(1441,(.branch1 1074004034 672 (.leaf0 3255042240))),(1303,(.branch1 1074004096 816 (.leaf0 1074004160))),(2642,(.branchN 1074003970
  [(816,(.branch1 1074003971 2592 (.leaf0 4312006912))),(2592,(.leaf0 3255042240))])),(5816,(.leaf0 1074004096)),(5348,(.leaf0 1074003970)),(1887,(.leaf0 1074004034) )])))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004034 [(480,(.leaf0 1074004161)),(672,(.leaf0
  1074004160)),(2256,(.leaf0 1074004161))])),(1488,(.branch1 1074004097 912 (.leaf0 1074004161))),(2256,(.leaf0 1074004097)),(1441,(.branch1 1074003970 97 (.leaf0 1074004161) )),(1303,(.branch1 1074004096 816 (.branch1 1074003970 816 (.leaf0 1074003972)))),(2642,(.branchN 1074003970 [(816,(.branch1 1074003971 2592 (.leaf0 1074004224))),(2592,(.leaf0 1074004160))])),(5816,(.leaf0
  1074004096)),(5348,(.leaf0 1074003970)),(1887,(.leaf0 1074004034))]) ))))))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074004032 [(720,(.branchN 1074004034 [(480,(.leaf0 1074004161)),(672,(.branch1 1074004160 816 (.leaf0 1074004226))),(2208,(.leaf0 1074004162)),(2256,(.leaf0 1074004161))]) ),(1488,(.branch1 1074004097 912 (.leaf0 1074004161))),(2256,(.leaf0 1074004097)),(1441,(.branch1 1074003970 97 (.leaf0 1074004161))),(1303,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0
  1074004224)))),(2642,(.branchN 1074004096 [(816,(.branch1 1074004160 1488 (.leaf0 1074003970))),(1488,(.leaf0 1074004160))]) ),(5816,(.leaf0 1074004096)),(5348,(.leaf0 1074003970)),(1887,(.leaf0 1074004096))])))) (.leaf .outsideGeom))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨2684354560,-1610612736,-5905580032,-536870912,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branch1 1074004097 912 (.leaf0 1074004161))),(1488,(.leaf0 1074004097)),(1441,(.leaf0 2147745794) ),(2642,(.branch1 1074004096 816 (.leaf0
  1074004160))),(5816,(.leaf0 1074003970))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0
  1074004096)),(912,(.leaf0 1074004034) ),(720,(.branchN 1074004097 [(1056,(.leaf0 1074532545)),(2592,(.branch1 1074004160 912 (.leaf0 1074802756))),(912,(.branchN 1074004161 [(288,(.leaf0 1074003972)),(1056,(.branch1 1074004226 816 (.branch1 1074003973 816 (.leaf0 1074004288)))),(2592,(.leaf0 1074004224))]))])),(1488,(.branch1 1074004097 912 (.leaf0 1074536641)) ),(2256,(.leaf0
  1074004097)),(1441,(.branch1 1074003970 97 (.leaf0 1074004161))),(1303,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(912,(.leaf0 1074004035))])),(2642,(.branchN 1074004096 [(816,(.branch1 1074004160 1488 (.leaf0 1074003970))),(912,(.leaf0 1074004035)),(1488,(.branch1 1074003970 816 (.leaf0 1074004160)))]) ),(2066,(.branch1 1074270336 816 (.leaf0 1074536514))),(5816,(.leaf0
  1074004096)),(5348,(.leaf0 1074004096)),(1887,(.leaf0 1074004034))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branch1 1074004097 912 (.leaf0 1074004161))),(1488,(.branch1 1074004097 912 (.leaf0 1074536641))),(2256,(.leaf0 1074004097)),(1441,(.leaf0 1074003970) ),(2642,(.branch1 1074004096 816 (.leaf0 1074004160))),(5816,(.leaf0
  1074004096))]))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branch1 1074004097 912 (.leaf0 1074004161))),(1488,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.leaf0 1074004160))),(5816,(.leaf0 1074004096) )]))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branch1 1074004097 912 (.branch1
  1074004161 1056 (.leaf0 1074004226)))),(1488,(.branch1 1074004097 912 (.leaf0 1074536641))),(2256,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0 1074003970)))),(5816,(.leaf0 1074004096) )])))))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split
  ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004097 [(1056,(.leaf0 1074532545)),(2592,(.leaf0 1074004160)),(912,(.branchN 1074004161 [(1056,(.branch1 1074004224 816 (.leaf0 1074004288))),(2592,(.leaf0 1074004224))]))]) ),(1488,(.branch1 1074004097 912 (.leaf0 1074536641))),(2256,(.leaf0
  1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0 1074003970)))),(5816,(.leaf0 1074004096))])))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004097 [(912,(.branchN 1074004161 [(1056,(.branch1 1074004224 816
  (.leaf0 1074004288) )),(2592,(.leaf0 1074004224))])),(1105,(.leaf0 3238264899))])),(1488,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0 1074003970)))),(5816,(.leaf0 1074004096))]) ))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(720,(.branchN 1074004097 [(912,(.branch1 1074004161
  1056 (.leaf0 1074004224))),(1105,(.leaf0 3238793283))])),(1488,(.leaf0 1074004097)),(1441,(.leaf0 1074003970)),(2642,(.branch1 1074004096 816 (.branch1 1074004160 1488 (.leaf0 1074003970)))),(5816,(.leaf0 1074004096))]) ))))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0
  1074266114)),(480,(.leaf0 1074003970)),(672,(.branch1 1074004034 912 (.branch1 1074004099 816 (.leaf0 1074004035)))),(720,(.branch1 1074004097 912 (.branch1 1074004161 1056 (.leaf0 1074004224)))),(1488,(.branchN 1074004097 [(912,(.leaf0 1074536641)),(2640,(.leaf0 1074003971) )])),(2256,(.leaf0 1074004097)),(1441,(.branch1 1074003970 288 (.branch1 1074004160 672 (.leaf0
  1074004226)))),(338,(.leaf0 2147745858)),(2642,(.branch1 1074004096 816 (.branchN 1074004160 [(672,(.leaf0 1074004036)),(1488,(.branch1 1074004225 2640 (.leaf0 1074003973)))]))),(5816,(.branchN 1074004096 [(672,(.leaf0 1074004035) ),(1488,(.branch1 1074004162 2640 (.leaf0 1074003972)))])),(1491,(.branch1 1074004034 2256 (.leaf0 1074004161)))])))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard59_2
