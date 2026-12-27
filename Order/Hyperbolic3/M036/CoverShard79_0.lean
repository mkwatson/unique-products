module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard79_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard79_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-4026531840,-1610612736,4831838208,-1610612736,268435456,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-1879048192,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩
  (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 1074004034 1392 (.leaf0 3255042115))),(1200,(.leaf0 1074004034) ),(2736,(.branch1 1074004096 1970 (.leaf0 3222020163))),(918,(.leaf0 1074004096)),(919,(.leaf0 1074270337)),(2450,(.leaf0 1074004034)),(1449,(.leaf0 1074003970)),(2181,(.leaf0 1074003970))]))))) (.leaf
  .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 1074004034 1392 (.leaf0 3255042115)) ),(1200,(.leaf0 1074004034)),(2736,(.branch1 1074004096 1970 (.leaf0 3222020289))),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(1297,(.leaf0 1074004096)),(919,(.leaf0
  1074270337)),(2450,(.leaf0 1074004034)),(1449,(.branch1 1074003970 2496 (.leaf0 1074004099))),(2181,(.leaf0 1074003970)),(1408,(.leaf0 1074003970) )])))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 1074004034 1392 (.branch1 3255042115 1392 (.leaf0 4312006724)))),(1200,(.leaf0 1074004034)),(2736,(.branch1 1074004096 1970 (.leaf0 3222020163))),(3024,(.leaf0
  1074004096)),(918,(.leaf0 1074004096)),(673,(.leaf0 1074004034)),(1297,(.leaf0 1074004096)),(919,(.leaf0 1074270337) ),(2450,(.branch1 1074004034 1392 (.leaf0 3238264899))),(338,(.leaf0 2164523074)),(1449,(.leaf0 1074003970)),(2181,(.leaf0 1074004096))])))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-1342177280,4563402752,-1879048192,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1008,(.leaf0 1074004034) ),(1248,(.leaf0 1074004097)),(1440,(.leaf0 1074004034)),(337,(.branchN 1074003970 [(2496,(.leaf0
  1074003971)),(2736,(.leaf0 1074004096))])),(1399,(.leaf0 2164523074)),(1010,(.leaf0 1074004096)),(2990,(.leaf0 1074003970)),(633,(.leaf0 1074004096)),(5541,(.leaf0 1074004096))]))))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097) ),(2592,(.branchN 1074004034
  [(2592,(.branch1 1074003970 672 (.leaf0 1074004035))),(912,(.leaf0 1074004099))])),(144,(.branch1 1074004034 2112 (.leaf0 1074004161))),(336,(.leaf0 1074004097)),(337,(.branch1 1074003970 480 (.leaf0 1074004096))),(631,(.leaf0 2164523074)),(2025,(.leaf0 1074004096)),(1215,(.leaf0 1074004096) )])))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1008,(.branch1 1074004034 1248 (.leaf0
  1074003971))),(2544,(.branchN 1074004034 [(2544,(.branch1 1074003970 624 (.leaf0 1074004035))),(1392,(.leaf0 1074004099))])),(1248,(.leaf0 1074004097)),(1440,(.leaf0 1074004034)),(337,(.branch1 1074003970 2736 (.leaf0 1074004096))),(1399,(.leaf0 2164523074) ),(1010,(.leaf0 1074004096)),(633,(.leaf0 1074004096)),(5541,(.leaf0 1074004096))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-1342177280,4563402752,-1342177280,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1008,(.leaf0 1074004034) ),(1776,(.leaf0 1074004097)),(1248,(.branch1 1074004097 914
  (.leaf0 3221487747))),(337,(.leaf0 1074003970)),(1399,(.leaf0 2164523074)),(1010,(.leaf0 1074004096)),(434,(.branch1 1074270336 2496 (.branchN 1074270402 [(1392,(.leaf0 1074270276)),(1248,(.leaf0 1074270465))]))),(1202,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(337,(.leaf0 1074003971) )])),(633,(.branch1 1074004034 1392 (.leaf0 3255042179))),(5541,(.leaf0 1074003970))]))))) (.leaf
  .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branchN 1074003970 [(2736,(.branch1 1074004035 721 (.leaf0 1074794752))),(2928,(.leaf0 1074532546)),(2256,(.leaf0 1074004035)),(3024,(.leaf0 1074004160))]) ),(1200,(.leaf0 1074004034)),(2736,(.branchN 1074004096 [(2208,(.leaf0 1074003971)),(1970,(.leaf0
  3222020163))])),(2928,(.leaf0 2148012098)),(3024,(.leaf0 1074004096)),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(2454,(.branch1 2147745858 1392 (.branch1 3238264899 1248 (.branch1 3238264836 2736 (.leaf0 3238265155)))) ),(673,(.branch1 1074003970 720 (.leaf0 3255042241))),(1297,(.leaf0 1074004096)),(919,(.leaf0 1074270337)),(2450,(.branch1 1074004034 1392 (.leaf0
  3238264899))),(338,(.leaf0 2164523074)),(5865,(.branch1 2164523010 2496 (.branch1 2164523074 1248 (.leaf0 2164523140)))),(1449,(.branch1 1074004096 2496 (.leaf0 1074004160)) ),(2181,(.leaf0 1074003970)),(1408,(.leaf0 1074003970))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split
  ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1008,(.leaf0 1074004034)),(1776,(.leaf0 1074004097)),(1248,(.branch1 1074004097 914 (.leaf0 3221487747))),(1440,(.leaf0 1074004034) ),(337,(.branch1 1074003970 2736 (.leaf0 1074004096))),(1399,(.leaf0 2164523074)),(1010,(.leaf0 1074004096)),(434,(.branch1 1074270336 2496 (.leaf0 1074270400))),(1202,(.branch1
  1074004097 1392 (.leaf0 1074532480))),(633,(.branch1 1074003970 2496 (.leaf0 1074003971))),(5541,(.leaf0 1074004096))]) )) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branchN 1074003970 [(2736,(.leaf0 1074004035)),(2928,(.leaf0 1074532546)),(2256,(.leaf0 1074004035)),(3024,(.leaf0 1074004160))])),(1200,(.leaf0 1074004034)),(2736,(.leaf0 1074004096)),(2928,(.leaf0
  2148012098)),(3024,(.leaf0 1074004096)),(918,(.leaf0 1074004096)),(2454,(.branch1 2147745858 1392 (.branch1 3238264963 2496 (.leaf0 3238265091)) )),(673,(.leaf0 1074004034)),(1297,(.leaf0 1074004096)),(919,(.leaf0 1074270337)),(2450,(.branch1 1074004034 1392 (.leaf0 3238264899))),(338,(.leaf0 2164523074)),(5865,(.branch1 2164523074 1248 (.leaf0 2164523139))),(1449,(.branch1 1074004096 2496
  (.leaf0 1074004160))),(2181,(.leaf0 1074003970) )])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(144,(.leaf0 1074004034)),(337,(.leaf0 1074003970)),(631,(.leaf0 2164523074)),(1202,(.leaf0 1074004096)),(2025,(.leaf0 1074004096)),(1215,(.leaf0
  1074004096))]))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branch1 1074004034 912 (.branch1 3255042115 912 (.leaf0 4312006724) ))),(480,(.leaf0 1074004096)),(1248,(.leaf0 1074004034)),(2784,(.leaf0 1074004096)),(720,(.leaf0 1074270274)),(1488,(.leaf0 1074004096)),(1441,(.leaf0 1074004096)),(1447,(.leaf0 1074270337)),(338,(.branch1
  1074004034 912 (.leaf0 3238264899))),(1874,(.leaf0 2164523074) ),(5817,(.branch1 1074004096 816 (.leaf0 1074004160))),(927,(.leaf0 1074003970))])))))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-1342177280,5100273664,-1610612736,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-4026531840,-1342177280,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,-1342177280,4563402752,-1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)))

end M036.CoverShard79_0
