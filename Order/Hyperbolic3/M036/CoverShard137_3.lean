module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard137_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard137_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,2684354560,3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,2415919104,3221225472,5368709120,268435456,268435456,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-939524096,2818572288,2415919104,4563402752,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970) ),(1488,(.branchN 1074004096 [(2400,(.branch1 3238789313 912 (.leaf0 3238789377))),(1056,(.branch1 1074004161 2256 (.leaf0 4345561220))),(2592,(.leaf0 1074003971)),(480,(.branch1 1074532544 816 (.branch1 1074532545 2256 (.branch1 1074532421 480 (.leaf0
  1074532736))))),(672,(.branch1 1074004161 912 (.leaf0 1074794755)))]) ),(2256,(.branch1 1074004034 480 (.leaf0 1074532544))),(1489,(.leaf0 2147745921)),(1490,(.branch1 1074003970 816 (.leaf0 1074003971))),(3026,(.branch1 1074004097 2256 (.branch1 1074536515 480 (.leaf0 1074536579)))),(3032,(.branch1 1074004097 912 (.branch1 1074536641 2256 (.branch1 1074802756 480 (.leaf0 1074802884)))) )])))
  (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-939524096,3087007744,2415919104,4563402752,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.leaf0 2147745858)),(2640,(.leaf0 1074004096)),(528,(.branchN 1074003970 [(2640,(.leaf0 1074004035)),(1488,(.leaf0 3221487683))])),(1488,(.branchN 1074004096 [(2400,(.branch1 3238265025 912 (.leaf0 3238265089))),(288,(.leaf0 1074004162) ),(1056,(.branch1 1074004161 2256 (.leaf0 4345561156))),(2592,(.leaf0
  1074003971)),(480,(.branch1 1074532544 816 (.branch1 1074532545 2256 (.branch1 1074532421 480 (.branch1 1074532736 816 (.leaf0 1075601861)))))),(672,(.branch1 1074004161 912 (.leaf0 1074794755))),(578,(.branch1 1074004160 816 (.leaf0 1074004226)) )])),(2256,(.branch1 1074004034 480 (.branch1 1074532544 816 (.leaf0 1074802946)))),(1489,(.branch1 1074004097 2256 (.branch1 1074004035 480 (.branch1
  1074794752 816 (.leaf0 1075069251))))),(1490,(.branch1 1074003970 816 (.branchN 1074003971 [(2640,(.leaf0 1074004036)),(1488,(.leaf0 4295229508))])) ),(3026,(.branch1 1074004097 2256 (.leaf0 1074536641))),(3032,(.branch1 1074004097 912 (.branch1 1074536641 2256 (.leaf0 1074802945)))),(3040,(.leaf0 1074003970))]))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(1104,(.leaf0 2147745920)),(528,(.branch1 1074003970 1488 (.leaf0 3221487683))),(1488,(.branchN 1074003970 [(1344,(.branch1 1074532544 816 (.branch1 1074802882 816 (.leaf0 1074802693)) )),(2112,(.branch1 1074004161 912 (.branch1 1074802946 816 (.leaf0 1074802693)))),(816,(.branchN 1074003971 [(816,(.branch1 1074003972 1488 (.leaf0 1074004229))),(1488,(.branch1 1074004036 912 (.leaf0
  5436080325))),(2256,(.branch1 1074003972 816 (.leaf0 5436080196)))])),(624,(.leaf0 3221487683) ),(2160,(.branch1 3238264963 1056 (.leaf0 4295229697))),(1104,(.branchN 1074004160 [(816,(.leaf0 1074004226)),(2592,(.leaf0 1074790657))])),(1488,(.leaf0 1074003971)),(2256,(.branch1 1074003971 816 (.leaf0 1074003972))),(337,(.leaf0 1074004162)),(1778,(.leaf0 1074528449)),(2546,(.branch1 1074004160 816
  (.leaf0 1074003971)) ),(2840,(.leaf0 1074003971))])),(2256,(.branch1 1074004034 480 (.branch1 1074532544 816 (.leaf0 1074802946)))),(1489,(.branch1 1074004097 2256 (.branch1 1074004035 480 (.branch1 1074794752 816 (.leaf0 1075069251))))),(1490,(.branch1 1074003970 816 (.branch1 1074003971 1488 (.leaf0 4295229508))) ),(3026,(.branch1 1074004097 2256 (.leaf0 1074536641))),(3032,(.branch1
  1074004097 912 (.branch1 1074536641 2256 (.leaf0 1074802945)))),(3040,(.leaf0 1074003970))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2400,(.leaf0 2164785281)),(288,(.branch1 1074003970 816 (.leaf0 1074003971))),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161) )),(480,(.branch1 1074270336 816 (.branch1 1074536642
  912 (.leaf0 4312539328)))),(672,(.leaf0 1074004097)),(97,(.branch1 1074004097 720 (.leaf0 1074532544))),(578,(.branch1 1074004034 912 (.branchN 3238264899 [(1056,(.branch1 3238264836 2112 (.leaf0 3238265153))),(480,(.leaf0 3239055616)),(97,(.leaf0 3238265089))]) )),(1346,(.branchN 2164523074 [(1056,(.leaf0 2164523139)),(480,(.leaf0 2165051584)),(97,(.leaf0 2164523201))])),(1016,(.branch1
  1074004096 816 (.leaf0 1074004160)))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2400,(.leaf0 2164785281)),(288,(.branch1 1074003970 816 (.leaf0 1074003971)) ),(1056,(.branch1 1074003970 2112 (.leaf0 1074004161))),(480,(.branch1 1074270336 816 (.leaf0 1074536577))),(672,(.leaf0 1074004097)),(97,(.branch1 1074004097
  720 (.leaf0 1074532544))),(578,(.branch1 1074004034 912 (.branchN 3238264899 [(1056,(.leaf0 3238264900)),(480,(.leaf0 3239055616)),(97,(.leaf0 3238265089))])) ),(1346,(.branchN 2164523074 [(1056,(.leaf0 2164523139)),(480,(.leaf0 2165051584)),(97,(.leaf0 2164523201))])),(1016,(.branch1 1074004096 816 (.leaf0 1074004160)))]))) (.leaf .outsideGeom)))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,2952790016,2415919104,4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.leaf0 2147745858)),(2640,(.leaf0 1074004096)),(528,(.branchN 1074003970 [(2640,(.leaf0 1074004035) ),(1488,(.leaf0 3221487683))])),(1488,(.branchN 1074003970 [(1344,(.branch1 1074532545 2256 (.branch1 1074532544 816 (.leaf0 1075065156)))),(2112,(.branch1 1074004161 912 (.branch1 1074802945 2256
  (.leaf0 1074802885)))),(816,(.branch1 1074003971 816 (.branch1 1074003972 2640 (.leaf0 1074004290)))),(2160,(.leaf0 3238264963) ),(1104,(.branchN 1074003971 [(2112,(.leaf0 1074004225)),(816,(.leaf0 1074003972))])),(2640,(.leaf0 1074004162)),(1488,(.leaf0 1074003971)),(2256,(.branch1 1074003971 816 (.leaf0 1074003972))),(337,(.leaf0 1074004162)),(1778,(.leaf0 1074004161)),(2546,(.leaf0
  1074003971)),(2840,(.leaf0 1074003971))]) ),(2256,(.branch1 1074004034 480 (.branch1 1074532544 816 (.leaf0 1074802946)))),(1489,(.branch1 2147745921 2256 (.branch1 2147745859 480 (.branch1 2148536576 816 (.leaf0 2148811075))))),(1303,(.leaf0 1074004096)),(1490,(.branch1 1074003970 816 (.branchN 1074003971 [(2640,(.leaf0 1074004036)),(1488,(.leaf0 4295229508))])) ),(3026,(.branchN 1074004097
  [(1104,(.leaf0 3221487744)),(2256,(.leaf0 1074536641))])),(3032,(.branch1 1074004097 912 (.branch1 1074536641 2256 (.leaf0 1074802945)))),(3040,(.leaf0 1074003970))])))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,2952790016,2415919104,5100273664,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,2952790016,2952790016,4831838208,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(288,(.branch1 1074003970 816 (.leaf0 1074003971) )),(1056,(.leaf0 1074003970)),(97,(.leaf0 1074004097)),(578,(.branch1 1074004034 912 (.branchN
  3238264899 [(1056,(.leaf0 3238264836)),(97,(.leaf0 3238265089))]))),(1346,(.branchN 2164523074 [(1056,(.leaf0 2164523139)),(97,(.leaf0 2164523201))])),(1016,(.leaf0 1074004096))]) ))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(288,(.branch1 1074003970 816 (.leaf0 1074003971))),(1056,(.leaf0 1074003970)),(97,(.leaf0 1074004097)),(578,(.branch1
  1074004034 912 (.branchN 3238264899 [(1056,(.leaf0 3238264836)),(97,(.leaf0 3238265089))]))),(1346,(.branchN 2164523074 [(1056,(.leaf0 2164523139)),(97,(.leaf0 2164523201))]) ),(1016,(.leaf0 1074004096))]))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(288,(.branch1 1074003970
  816 (.branch1 1074003971 1488 (.leaf0 4295229508)))),(1056,(.leaf0 1074003970)),(97,(.leaf0 1074004097)),(578,(.branch1 1074004034 912 (.branchN 3238264899 [(1056,(.leaf0 3238264836)),(97,(.leaf0 3238265089))]) )),(1346,(.branch1 2164789314 97 (.leaf0 2164789379)))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(288,(.branch1 1074003970 816 (.leaf0 1074003971))),(1056,(.branchN 1074003970 [(2112,(.leaf0 1074004161)),(816,(.leaf0 1074003971))]) ),(2592,(.leaf0 1074003970)),(480,(.branch1 1074270336 816 (.leaf0 1074536577))),(672,(.branch1 1074004097 912 (.leaf0 1074536642))),(97,(.branch1 1074004097 720 (.leaf0 1074532544))),(578,(.branch1
  1074004034 912 (.branchN 3238264961 [(912,(.branchN 3238265089 [(1488,(.leaf0 3238265155)),(2256,(.branch1 3238264901 480 (.leaf0 3239580032)))])),(1104,(.leaf0 4295229697) ),(2640,(.leaf0 3238265091)),(2256,(.branch1 3238264900 480 (.leaf0 3239317824)))]))),(1346,(.branchN 2164523137 [(1488,(.leaf0 2164523202)),(2256,(.branch1 2164523075 480 (.leaf0 2165313792)))])),(1016,(.branch1 1074004096
  816 (.branch1 1074004162 912 (.leaf0 4312006852))) ),(5012,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_6 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,2952790016,2684354560,5905580032,268435456,268435456,536870912,536870912⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem cov_0 : BoxCovered ⟨-805306368,2952790016,2684354560,5368709120,268435456,268435456,536870912,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-805306368,2952790016,2684354560,5368709120,268435456,268435456,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,2952790016,2684354560,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,2952790016,2415919104,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,2952790016,2415919104,4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-939524096,2952790016,2415919104,4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_6))

private theorem ok_7 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,2952790016,3758096384,5368709120,268435456,268435456,536870912,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_8 : checkBoxTree (checkCoverLeaf pools) ⟨-268435456,2684354560,3221225472,5368709120,268435456,536870912,1073741824,1073741824⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.leaf0 2147745858)),(2640,(.leaf0 1074004096)),(528,(.branchN 1074003970 [(2640,(.leaf0 1074004035) ),(1488,(.leaf0
  3221487683))])),(1488,(.branchN 1074003970 [(1344,(.leaf0 1074532483)),(2112,(.branch1 1074004161 912 (.branch1 1074802946 816 (.leaf0 1074802693)))),(816,(.branch1 1074003971 816 (.leaf0 1074003972))),(2160,(.leaf0 3238264963)),(1104,(.branch1 1074003971 2112 (.leaf0 1074004225))),(2256,(.leaf0 3255042051) ),(50,(.leaf0 1074004160)),(1778,(.leaf0 1074004161)),(2546,(.leaf0
  1074003971))])),(2256,(.branch1 1074004034 480 (.leaf0 1074532544))),(1489,(.branch1 2147745921 2256 (.branch1 2147745859 480 (.leaf0 2148536576)))),(1303,(.leaf0 1074004096)),(1490,(.branch1 1074003970 816 (.branchN 1074003971 [(2640,(.leaf0 1074004036)),(1488,(.leaf0 4295229508) )]))),(3026,(.branchN 1074004097 [(1104,(.leaf0 3221487744)),(2256,(.leaf0 1074536641))])),(3032,(.branch1
  1074004097 912 (.branch1 1074536641 2256 (.leaf0 1074802945)))),(1503,(.leaf0 1074004097)),(3040,(.leaf0 1074003970))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.leaf0 2147745858) ),(2640,(.leaf0 1074004096)),(528,(.branchN 1074003970 [(2640,(.leaf0 1074004035)),(1488,(.leaf0 3221487683))])),(1488,(.branchN 1074003970 [(2112,(.leaf0
  1074004161)),(816,(.leaf0 1074003971)),(1104,(.branch1 1074003971 2112 (.leaf0 1074004225))),(1778,(.leaf0 1074004161))])),(2256,(.branch1 1074004034 480 (.leaf0 1074532544)) ),(1489,(.branch1 2147745921 2256 (.branch1 2147745859 480 (.leaf0 2148536576)))),(1303,(.leaf0 1074003970)),(1490,(.branch1 1074003970 816 (.branchN 1074003971 [(2640,(.leaf0 1074004036)),(1488,(.leaf0
  4295229508))]))),(3026,(.branchN 1074004097 [(1104,(.leaf0 3221487744)),(2256,(.leaf0 1074536641))])),(3032,(.branch1 1074004097 912 (.branch1 1074536641 2256 (.leaf0 1074802945) ))),(2841,(.leaf0 1074004097)),(1503,(.leaf0 1074004097)),(3040,(.leaf0 1074003970))]))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf
  .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_9 : checkBoxTree (checkCoverLeaf pools) ⟨-536870912,2684354560,3221225472,7516192768,536870912,536870912,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-536870912,2684354560,3221225472,5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,2684354560,3221225472,5368709120,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-805306368,2952790016,3221225472,5368709120,268435456,268435456,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) cov_0 (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_7))) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_8)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_9))

end M036.CoverShard137_3
