module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard97_5`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard97_5
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨4026531840,1610612736,-4831838208,1610612736,268435456,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨4026531840,1342177280,-5100273664,1610612736,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨4026531840,1342177280,-4563402752,1342177280,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(1056,(.leaf0 1074004034)),(144,(.leaf0 1074004097)),(337,(.leaf0 1074004096)),(631,(.leaf0 1074270337)),(1202,(.leaf0 1074003970)),(2025,(.branch1 1074004096 816 (.leaf0
  1074004160))),(1215,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(144,(.leaf0 1074004097) ),(337,(.leaf0 1074004096)),(631,(.leaf0 1074270337)),(1202,(.leaf0 1074003970)),(2025,(.branch1 1074004096 816 (.leaf0 1074004160))),(1215,(.leaf0 1074003970))])))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004096)),(480,(.branch1 1074003970 1872 (.leaf0 1074004160))),(1248,(.leaf0 1074004097) ),(2784,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(1447,(.leaf0 2164523074)),(338,(.leaf0 1074004097)),(5817,(.leaf0 1074004096)),(927,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by
  decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097)),(1776,(.leaf0 1074004034)),(1248,(.branch1 1074004034 914 (.leaf0 1074528450) )),(2790,(.leaf0 2147745920)),(337,(.leaf0 1074004096)),(1399,(.leaf0 1074270337)),(1010,(.leaf0 1074266114)),(434,(.branch1 2164523010 2496 (.branch1 2164523011 1248 (.leaf0 2164523076)))),(1202,(.branch1 1074004034 1392 (.branch1 3238264834 1248 (.leaf0
  3238264900)))),(633,(.branch1 1074004096 2496 (.leaf0 1074004160) )),(5541,(.leaf0 1074003970)),(9575,(.branch1 1074003970 2496 (.leaf0 1074003971)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2112,(.branch1 1074004097 1392 (.branch1 1074004161 1392 (.leaf0 1074794753)))),(1200,(.leaf0 1074004097)),(2736,(.leaf0 1074003970)),(2928,(.leaf0 2164785281)),(3024,(.leaf0 1074003970)
  ),(918,(.branch1 1074003970 2496 (.leaf0 1074003971))),(673,(.leaf0 1074004097)),(1297,(.leaf0 1074003970)),(919,(.leaf0 2164523074)),(2450,(.branch1 1074004097 1392 (.leaf0 1074532545))),(338,(.leaf0 1074270337)),(1449,(.branch1 1074003970 2496 (.leaf0 1074003971))),(2181,(.leaf0 1074004096)),(1408,(.leaf0 1074003970) )]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097)),(1776,(.leaf0 1074004034)),(1248,(.branch1 1074004034 914 (.leaf0 1074528450))),(337,(.leaf0 1074004096)),(1399,(.leaf0 1074270337)),(1010,(.leaf0 1074266114) ),(434,(.branch1 2164523010
  2496 (.leaf0 2164523011))),(1202,(.leaf0 1074003970)),(633,(.branch1 1074004096 2496 (.leaf0 1074004160))),(5541,(.leaf0 1074003970))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097)),(1248,(.leaf0 1074004034)),(1440,(.leaf0 1074004097)),(337,(.branchN 1074004096 [(2496,(.leaf0 1074004160)),(2736,(.leaf0 1074003970) )])),(1399,(.leaf0 1074270337)),(1010,(.leaf0
  1074266114)),(2990,(.leaf0 1074004096)),(633,(.branchN 1074004097 [(2544,(.leaf0 1074004096)),(1392,(.leaf0 1074536642))])),(5541,(.leaf0 1074003970)),(22439,(.leaf0 1074003970))])))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097) ),(1776,(.leaf0
  1074004034)),(1248,(.branch1 1074004034 914 (.leaf0 1074528450))),(2790,(.leaf0 2147745920)),(337,(.leaf0 1074004096)),(1399,(.leaf0 1074270337)),(1010,(.leaf0 1074266114)),(434,(.branchN 2164523074 [(1200,(.leaf0 2164523201)),(2736,(.leaf0 2164523011)),(914,(.leaf0 2165047363))])),(1202,(.branchN 1074003970 [(96,(.leaf0 3238264899) ),(1248,(.branch1 3221487683 1392 (.leaf0
  4312006724))),(337,(.leaf0 1074004160))])),(633,(.branch1 1074004096 2496 (.leaf0 1074004160))),(5541,(.leaf0 1074003970)),(155,(.leaf0 2164523074)),(9575,(.branch1 1074003970 2496 (.leaf0 1074003971)))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨4026531840,1342177280,-4563402752,1879048192,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2112,(.branch1 1074004097 1392 (.leaf0 1074536641))),(1200,(.leaf0 1074004097)),(2736,(.branchN 1074003970 [(2208,(.leaf0 1074004160)),(1970,(.leaf0 3238789187))])),(3024,(.leaf0
  1074003970)),(918,(.branch1 1074003970 2496 (.leaf0 1074003971))),(1297,(.leaf0 1074003970) ),(919,(.leaf0 2164523074)),(2450,(.leaf0 1074004097)),(1449,(.leaf0 1074004096)),(2181,(.leaf0 1074004096))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004097)),(480,(.branchN 1074003970 [(1872,(.leaf0 1074004160)),(2738,(.leaf0
  3255566403))])),(1248,(.leaf0 1074004097)),(2784,(.branch1 1074003970 816 (.leaf0 1074003971)) ),(1441,(.leaf0 1074003970)),(1447,(.leaf0 2164523074)),(5817,(.leaf0 1074004096))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004097)),(480,(.branchN 1074003970 [(1872,(.leaf0 1074004160)),(2738,(.leaf0 3238789187))])),(1248,(.leaf0 1074004097)),(2784,(.branch1 1074003970
  816 (.leaf0 1074003971))),(1441,(.leaf0 1074003970) ),(1447,(.leaf0 2164523074)),(5817,(.leaf0 1074004096))])))) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(1200,(.leaf0 1074004097)),(2736,(.branchN 1074003970 [(2208,(.leaf0 1074004160)),(1970,(.leaf0
  3238789187))])),(918,(.branch1 1074003970 2496 (.leaf0 1074003971)) ),(1297,(.leaf0 1074003970)),(919,(.leaf0 2164523074)),(2450,(.leaf0 1074004097)),(1449,(.leaf0 1074004096)),(2181,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨4026531840,1879048192,-4831838208,1610612736,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097) ),(1248,(.leaf0 1074004034)),(337,(.leaf0 1074004096)),(1399,(.leaf0 1074270337)),(633,(.leaf0 1074003970)),(5541,(.leaf0
  1074003970))]))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097)),(1248,(.leaf0 1074004034)),(1440,(.leaf0 1074004097)),(337,(.branch1 1074004096 2736 (.leaf0 1074003970) )),(1399,(.leaf0 1074270337)),(633,(.leaf0 1074003970)),(5541,(.leaf0 1074003970))])))
  (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1008,(.leaf0 1074004097)),(1248,(.leaf0 1074004034)),(1440,(.leaf0 1074004097)),(337,(.branch1 1074004096 2736 (.leaf0 1074003970) )),(1399,(.leaf0 1074270337)),(633,(.leaf0 1074003970)),(5541,(.leaf0 1074004096))]))) (.leaf
  .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨4026531840,1342177280,-4831838208,1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨4026531840,1342177280,-4563402752,1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))

end M036.CoverShard97_5
