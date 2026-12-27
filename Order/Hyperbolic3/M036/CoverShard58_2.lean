module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard58_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard58_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,-3221225472,1610612736,-3758096384,536870912,1073741824,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-3758096384,1610612736,-3758096384,536870912,536870912,536870912,536870912⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-2684354560,1342177280,-3758096384,536870912,536870912,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096)),(1392,(.leaf0 1074004034)),(1248,(.leaf0 1074004097)),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(2112,(.leaf0 1074003972)),(1200,(.branch1 1074004226 2496 (.leaf0
  1074004288))),(2736,(.leaf0 1074004224) )]))),(721,(.branch1 1074003970 673 (.leaf0 1074528449))),(1970,(.branch1 1074270336 2496 (.leaf0 1074536640))),(626,(.branchN 1074003970 [(2496,(.branchN 1074004096 [(2496,(.leaf0 1074004224)),(1392,(.leaf0 4328783940))])),(2736,(.branch1 1074004096 1392 (.leaf0 4328783940)))]) ),(344,(.leaf0 1074004096)),(5817,(.leaf0 1074004034))]))) (.leaf (.closed
  ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096)),(1392,(.leaf0 1074004034)),(1248,(.leaf0 1074004097)),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(1200,(.branch1 1074004226 2496 (.leaf0 1074004165))),(2736,(.leaf0 1074004224))]))),(2208,(.leaf0 1074266114) ),(721,(.branch1 1074003970 673 (.leaf0 1074528449))),(1970,(.branch1 1074270336 2496 (.leaf0
  1074536640))),(626,(.branchN 1074004096 [(2496,(.branch1 1074003970 2496 (.leaf0 1074003972))),(1392,(.leaf0 3255042115))])),(1394,(.leaf0 2147745858)),(344,(.leaf0 1074003970)),(1455,(.leaf0 1074004096))]) )))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0
  1074004096)),(1392,(.leaf0 1074004034)),(96,(.leaf0 1074004097)),(1248,(.branch1 1074004097 1392 (.leaf0 1074004161))),(1440,(.branchN 1074004097 [(1200,(.branch1 1074004162 2496 (.leaf0 1074003972))),(2736,(.branch1 1074004160 1392 (.leaf0 1074004036))),(1392,(.branchN 1074004161 [(1200,(.branch1 1074004226 2496 (.leaf0 1074004288) )),(2736,(.leaf0 1074004224))]))])),(337,(.branchN 1074004096
  [(2496,(.leaf0 1074004160)),(1392,(.leaf0 1074004035))])),(721,(.branch1 1074003970 673 (.leaf0 1074004161))),(1970,(.branch1 1074004096 2496 (.branch1 1074536514 1392 (.leaf0 1074536644))) ),(626,(.branchN 1074003970 [(2496,(.branchN 1074003971 [(2736,(.branch1 4312006660 2496 (.branch1 4312006912 1392 (.leaf0 6476267846)))),(624,(.leaf0 1074790656))])),(2736,(.branch1 1074004160 1392 (.leaf0
  4328783940)))])),(1394,(.leaf0 2147745858)),(344,(.branchN 1074003970 [(2736,(.leaf0 3238265024)),(624,(.leaf0 1074528448))]) ),(2990,(.leaf0 1074004096)),(339,(.leaf0 1074004034)),(5817,(.leaf0 1074004034))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(432,(.branch1 1074004097 1200 (.branch1 1074004034 2496 (.leaf0 1074004227)))),(1200,(.branchN 1074004034 [(2496,(.leaf0
  1074004162)),(1392,(.leaf0 3238264899)),(96,(.leaf0 1074004161)),(1248,(.leaf0 1074003971)),(1104,(.branch1 1074004161 1392 (.leaf0 1074004162) )),(720,(.leaf0 1074004161)),(2256,(.branchN 1074004160 [(2496,(.branch1 1074004226 1248 (.leaf0 1074003973))),(1392,(.leaf0 1074004036))])),(721,(.leaf0 3221487747)),(530,(.leaf0 1074004160))])),(2736,(.branchN 1074004096 [(2496,(.leaf0
  1074528448)),(1392,(.leaf0 1074004099))]) ),(624,(.leaf0 1074266240)),(918,(.branch1 1074004096 2496 (.branchN 1074003970 [(2736,(.leaf0 1074004164)),(624,(.leaf0 1074790656))]))),(481,(.leaf0 1074003970)),(1249,(.leaf0 2164523074)),(151,(.leaf0 1074270337)),(914,(.branchN 1074004097 [(1200,(.leaf0 1074532546)),(2736,(.branch1 1074004160 1392 (.leaf0 1074802946))),(1392,(.branch1 1074004161 1200
  (.leaf0 1074004226) ))])),(446,(.leaf0 1074004097)),(638,(.leaf0 2147745920)),(1257,(.leaf0 1074003970))])))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-2684354560,1879048192,-4026531840,536870912,536870912,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004097)),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(2112,(.leaf0 1074003972)),(1200,(.branch1 1074004226 2496 (.leaf0 1074004288)) ),(2736,(.leaf0 1074004224))]))),(2208,(.leaf0 1074003970)),(337,(.branch1
  1074004096 2496 (.leaf0 1074004160))),(721,(.branch1 1074004034 2256 (.leaf0 1074004160))),(1970,(.branch1 1074270336 2496 (.branch1 1074536514 1392 (.leaf0 1074536644)))),(626,(.branchN 1074003970 [(2496,(.branch1 1074004096 2496 (.leaf0 1074004224) )),(2736,(.leaf0 1074004096))])),(344,(.leaf0 1074004096)),(2990,(.leaf0 1074004096)),(5817,(.leaf0 1074004034)),(1455,(.leaf0 1074004096))])))
  (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096)),(1392,(.leaf0 1074004034)),(1248,(.leaf0 1074004097)),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(2112,(.leaf0 1074003972) ),(1200,(.branch1 1074004226 2496 (.branch1 1074004165 2496 (.branch1 1074004166 2736 (.branch1 7533232135 2496 (.branch1 7533232134 2736 (.leaf0 7533232704))))))),(2736,(.leaf0
  1074004224))]))),(2208,(.branch1 1074004097 1392 (.leaf0 1074536450))),(337,(.branchN 1074004096 [(2496,(.branch1 1074004160 631 (.leaf0 1074003972) )),(1392,(.leaf0 1074004035))])),(721,(.branch1 1074004034 2256 (.leaf0 3255042240))),(631,(.leaf0 1074004096)),(1970,(.branch1 1074270336 2496 (.branchN 1074536640 [(2496,(.leaf0 1074536704)),(1392,(.leaf0 1074536516))]))),(626,(.branchN 1074003970
  [(2496,(.branch1 1074003971 624 (.leaf0 1074004036)) ),(2736,(.branch1 3255042176 1392 (.leaf0 4328783940)))])),(344,(.leaf0 1074003970)),(2990,(.branch1 1074004096 631 (.leaf0 1074003971))),(5817,(.leaf0 1074004034)),(1455,(.leaf0 1074004096))]))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-2684354560,1879048192,-3489660928,268435456,536870912,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-2952790016,1879048192,-3489660928,268435456,268435456,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004097) ),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(1200,(.branch1 1074004226 2496 (.leaf0 1074004288))),(2736,(.leaf0 1074004224))]))),(721,(.branch1 1074004034 2256 (.leaf0
  3255042240))),(1970,(.branch1 1074270336 2496 (.leaf0 1074536514))),(626,(.branchN 1074004096 [(2496,(.leaf0 1074004160)),(1248,(.leaf0 1074003970))]) ),(344,(.leaf0 1074004096)),(5817,(.leaf0 1074004034))]))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(432,(.branch1 1074270274 1392 (.leaf0
  3238531201))),(1200,(.branchN 1074004034 [(720,(.leaf0 1074004161)),(2256,(.branch1 1074004160 2496 (.leaf0 1074004226)))])),(2736,(.branch1 1074004096 2496 (.leaf0 1074004160) )),(624,(.leaf0 1074004096)),(918,(.branchN 1074003970 [(2736,(.leaf0 1074004160)),(624,(.leaf0 1074004160))])),(151,(.leaf0 1074270336)),(914,(.branchN 1074004097 [(1200,(.leaf0 1074532546)),(1392,(.leaf0
  1074532545))]))])))))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004097) ),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(1200,(.branch1 1074004226 2496 (.leaf0 1074004288))),(2736,(.leaf0 1074004224))]))),(337,(.branch1 1074004096 2496 (.leaf0
  1074004160))),(721,(.branch1 1074004034 2256 (.leaf0 3255042240))),(1970,(.branch1 1074270336 2496 (.leaf0 1074270400))),(626,(.branchN 1074004096 [(2496,(.leaf0 1074004160) ),(1248,(.leaf0 1074003970))])),(344,(.leaf0 1074004096)),(2990,(.leaf0 1074004096)),(5817,(.leaf0 1074004034))]))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed
  ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004097)),(1440,(.branchN 1074004034 [(720,(.leaf0 1074004161)),(2256,(.leaf0 1074004160)),(2066,(.branch1 1074004035 1392 (.branch1 1074004036 1248 (.leaf0 1074004291) )))])),(337,(.branch1 1074004096 2496 (.leaf0 1074004160))),(721,(.branch1 1074004034 2256 (.leaf0 3255042240))),(1970,(.branch1 1074004096 2496 (.leaf0
  1074004160))),(626,(.branchN 1074004096 [(2496,(.leaf0 1074004160)),(1248,(.leaf0 1074003970))]) ),(344,(.leaf0 1074004096)),(2990,(.leaf0 1074004096)),(5817,(.leaf0 1074004034))]))))))) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-2415919104,1879048192,-3489660928,268435456,268435456,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(432,(.branch1 1074004097 1200 (.leaf0 1074004034))),(1200,(.branchN 1074004034 [(1248,(.leaf0 1074003971)),(720,(.leaf0 1074004161)),(2256,(.branchN 1074004160 [(2496,(.branch1 1074004226 1248 (.leaf0 1074003973))),(1392,(.leaf0 1074004036))]) )])),(2736,(.branchN 1074004096 [(2496,(.leaf0 1074004160)),(1392,(.leaf0
  1074004035)),(1248,(.leaf0 1074004161))])),(624,(.leaf0 1074004096)),(918,(.branchN 1074003970 [(2736,(.branchN 1074004096 [(2496,(.branch1 1074004160 2496 (.leaf0 1074004291))),(1392,(.leaf0 1074004225))])),(624,(.leaf0 1074004160)),(1874,(.leaf0 1074003971) )])),(481,(.branch1 1074003970 2736 (.leaf0 3255042051))),(151,(.leaf0 1074270337)),(146,(.leaf0 1074003970)),(914,(.branchN 1074004097
  [(1200,(.leaf0 1074532546)),(2736,(.branch1 1074004160 1392 (.leaf0 1074802756))),(1392,(.leaf0 1074004161))])),(1874,(.leaf0 1074004097)),(446,(.leaf0 1074004096) ),(291,(.leaf0 1074004097)),(1257,(.leaf0 1074003970))]))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004097)),(1440,(.branch1 1074004097 1392 (.branchN 1074004161 [(2112,(.leaf0
  1074003972)),(1200,(.branch1 1074004226 2496 (.leaf0 1074004288))),(2736,(.leaf0 1074004224))]))),(2208,(.leaf0 1074003970)),(337,(.branch1 1074004096 2496 (.leaf0 1074004160) )),(721,(.branch1 1074004034 2256 (.leaf0 3255042240))),(1970,(.branch1 1074270336 2496 (.branch1 1074270400 2496 (.leaf0 1074270464)))),(626,(.branchN 1074004096 [(2496,(.leaf0 1074004160)),(1248,(.leaf0
  1074003970))])),(344,(.leaf0 1074004096)),(2990,(.leaf0 1074004096)),(5817,(.leaf0 1074004034) ),(1455,(.leaf0 1074004096))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074003970)),(432,(.branch1 1074270337 1200 (.leaf0 1074270274))),(1200,(.branchN 1074004034 [(720,(.leaf0 1074004161)),(2256,(.branchN 1074004160 [(2496,(.leaf0 1074790658)),(1392,(.leaf0
  1074802756))]))])),(2736,(.branchN 1074004096 [(2496,(.leaf0 1074004160)),(1392,(.leaf0 1074004035) ),(1248,(.leaf0 1074004161))])),(624,(.leaf0 1074004096)),(918,(.branchN 1074003970 [(2736,(.branchN 1074004096 [(2496,(.leaf0 1074004227)),(1392,(.leaf0 1074004225))])),(624,(.leaf0 1074004160)),(914,(.leaf0 1074003971))])),(151,(.leaf0 1074270274)),(146,(.leaf0 1074004096)),(914,(.branchN
  1074004097 [(2736,(.leaf0 1074004160) ),(1392,(.leaf0 1074532545))])),(1874,(.leaf0 1074004097)),(291,(.leaf0 1074004097)),(1257,(.leaf0 1074003970))]))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-3758096384,-2684354560,1610612736,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-3758096384,-2684354560,1879048192,-3758096384,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (boxCovered_split_eq (bx := ⟨-3758096384,-2684354560,1879048192,-3489660928,536870912,536870912,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3) (boxCovered_split_eq (bx := ⟨-3489660928,-2684354560,1879048192,-3489660928,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5))))))

end M036.CoverShard58_2
