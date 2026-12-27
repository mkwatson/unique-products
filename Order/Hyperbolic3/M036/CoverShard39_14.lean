module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard39_14`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard39_14
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,-1073741824,5368709120,3221225472,536870912,1073741824,1073741824,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-1610612736,5368709120,3221225472,536870912,536870912,1073741824,1073741824⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 1074004096) ),(1248,(.leaf0 1074004034)),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0 1074004034)),(2642,(.branch1 1074003970
  816 (.leaf0 1074003971))),(5816,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074003969) )) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074003969)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.leaf0 1074003969))) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074003969)))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 1074004096 816 (.leaf0 1074528450))),(672,(.branch1 1074266241 912 (.leaf0 1074266240))),(1488,(.branch1 1074004034 2640 (.leaf0 1074004160)))]) )) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 672 (.leaf0
  1074266241)))))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074003969))) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf
  .outsideGeom))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-536870912,4831838208,2684354560,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 1074004096) ),(1248,(.leaf0 1074004034)),(720,(.branch1 1074004034 912 (.leaf0 1074004035))),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0
  1074004034)),(2642,(.branch1 1074003970 816 (.leaf0 1074003971))),(5816,(.leaf0 1074003970))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 1074004034) ),(720,(.branch1 1074004034 912 (.leaf0
  1074004035))),(1488,(.branch1 1074004034 912 (.leaf0 3255042115))),(2256,(.leaf0 1074004034)),(1441,(.leaf0 1074266240)),(2642,(.branchN 1074004096 [(816,(.branch1 1074003970 816 (.branch1 1074004160 2592 (.leaf0 1074003973)))),(2592,(.leaf0 1074536451))])),(5816,(.branch1 1074004096 2592 (.leaf0 1074003971) ))])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf
  .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523136 816 (.leaf0 3255566530))),(672,(.branch1 1074266240 2592 (.leaf0 1074266241))),(720,(.branch1 1074004034 912 (.leaf0 3238264960) )),(1488,(.branch1
  1074004034 2640 (.leaf0 1074004160))),(2642,(.branch1 1074003970 816 (.branch1 1074003971 672 (.leaf0 1074790532)))),(5816,(.branch1 1074003970 672 (.branch1 1074528259 672 (.leaf0 1074528260))))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 2164523136)),(672,(.branch1 1074266241 912 (.leaf0 1074266240) )),(720,(.branch1 1074004034 912 (.leaf0 3238264960))),(1488,(.branch1
  1074004034 2640 (.leaf0 1074004160))),(2642,(.branch1 1074003970 816 (.leaf0 1074003971))),(5816,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 1074004096)),(1488,(.branch1 1074004034 2640 (.leaf0 1074004160) )),(2642,(.branch1 1074003970 816
  (.leaf0 1074003971))),(5816,(.leaf0 1074003970))]))) (.leaf .outsideGeom))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 2164523136)),(672,(.branch1 1074266240 2592 (.leaf0 1074266241))),(1488,(.branch1 1074004034 2640 (.leaf0 1074004160))),(1441,(.leaf0 1074004096) ),(2642,(.branch1 1074003970 816 (.leaf0 1074003971))),(5816,(.leaf0 1074003970))])))) (.split ⟨0,by decide⟩
  (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(672,(.leaf0 1074266241)),(1441,(.leaf0 1074004096)),(2642,(.branch1 1074003970 816 (.leaf0 1074003971))),(5816,(.leaf0 1074003970))])))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 2164523136) ),(672,(.branch1 1074266241 912 (.branch1 1074266306 816 (.leaf0
  1074266305)))),(720,(.branch1 1074004034 912 (.leaf0 1074004035))),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0 1074004034)),(1441,(.branch1 1074266240 288 (.leaf0 1074528449))),(2642,(.branch1 1074003970 816 (.branchN 1074003971 [(672,(.leaf0 1074790657) ),(1488,(.branch1 1074004096 1872 (.leaf0 1074004288))),(1441,(.leaf0
  1074798596))]))),(5816,(.branchN 1074003970 [(672,(.leaf0 1074528449)),(1441,(.leaf0 1074528259))]))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 2164523136)),(672,(.branch1 1074266241 912 (.leaf0 1074266305)) ),(720,(.branch1 1074004034 912 (.leaf0 1074004035))),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0
  1074004034)),(1441,(.branch1 1074266240 288 (.leaf0 1074528449))),(2642,(.branch1 1074003970 816 (.branchN 1074003971 [(672,(.leaf0 1074790657)),(1488,(.branch1 1074004096 1872 (.leaf0 1074004288)))]) )),(5816,(.branch1 1074003970 672 (.leaf0 1074528449)))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branch1 1074004034 912 (.leaf0
  3255042176))),(480,(.leaf0 2164523136)),(672,(.branch1 1074266241 912 (.branch1 1074266306 816 (.leaf0 1074266305)))),(720,(.branch1 1074004034 912 (.leaf0 1074004035)) ),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0 1074004034)),(1441,(.branch1 1074004096 288 (.leaf0 1074528449))),(2642,(.branch1 1074003970 816 (.branchN 1074003971
  [(672,(.leaf0 1074790657)),(1488,(.branch1 1074004096 1872 (.leaf0 1074004288))),(1441,(.leaf0 1074004224))])) ),(5816,(.branchN 1074003970 [(672,(.leaf0 1074528449)),(1441,(.leaf0 1074004160))]))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-536870912,4831838208,3758096384,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2642,(.branch1 1074003970 816 (.leaf0 1074003971)) ),(5816,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2642 (.leaf0 1074004096))))) (.split ⟨3,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(672,(.leaf0 1074266241)),(1441,(.leaf0 1074266240)),(2642,(.branch1 1074003970 816 (.leaf0 1074003971))),(5816,(.leaf0 1074003970))]))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(720,(.branch1 1074004034 912 (.leaf0 1074004035) )),(1488,(.branch1 1074004034 912 (.leaf0
  3255042115))),(2256,(.leaf0 1074004034)),(1441,(.leaf0 1074266240)),(2642,(.branch1 1074003970 816 (.branch1 1074004096 816 (.leaf0 1074003971)))),(5816,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(720,(.branch1 1074004096 816 (.leaf0 1074536514)) ),(1488,(.leaf0 1074004034)),(1441,(.leaf0 1074266240)),(2642,(.branch1 1074003970 816 (.branch1 1074004096 816
  (.leaf0 1074004224)))),(5816,(.leaf0 1074004096))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-536870912,5905580032,3221225472,536870912,536870912,536870912,1073741824⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))
  (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,5368709120,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,4831838208,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)))

end M036.CoverShard39_14
