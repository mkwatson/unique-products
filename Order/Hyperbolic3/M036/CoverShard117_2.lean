module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard117_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard117_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-805306368,-2684354560,-1610612736,-5368709120,268435456,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,-2952790016,-1610612736,-5905580032,268435456,268435456,536870912,536870912⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,-2952790016,-1879048192,-4831838208,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 2147745858)),(2640,(.branch1 1074003970 2592 (.leaf0 1074004160))),(528,(.branch1 1074004096 2640 (.branch1 1074004161 672 (.leaf0 1074802691)))),(2256,(.branch1 1074004097 480 (.branchN 3238264834 [(480,(.branchN 3238264960 [(1344,(.leaf0 5385748801)),(816,(.branchN 3238265154
  [(480,(.leaf0 3238265221)),(2256,(.leaf0 3238264902))])),(2256,(.branch1 3238265155 480 (.leaf0 3238264838)) ),(1010,(.leaf0 3238265155)),(627,(.leaf0 5419303045))])),(1248,(.leaf0 4296020226)),(672,(.leaf0 3238265091))]))),(2982,(.leaf0 1074004096)),(1105,(.branch1 1074270337 672 (.leaf0 1074270400))),(1490,(.leaf0 1074004034)),(2258,(.leaf0 1074004097) ),(3026,(.branch1 1074003970 816
  (.branch1 1074003971 672 (.leaf0 1074004036)))),(3032,(.branchN 1074003970 [(2592,(.leaf0 1074004160)),(672,(.leaf0 1074004035))])),(544,(.leaf0 1074004096)),(3040,(.leaf0 1074004096))]))) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970) ),(528,(.branch1 1074004096 2640 (.leaf0
  1074003971))),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238265089 [(480,(.branch1 3238265154 2256 (.leaf0 3238264902))),(672,(.leaf0 3238265155)),(673,(.leaf0 3238265153))])))),(1105,(.leaf0 1074270337)),(1490,(.leaf0 1074004034)),(2258,(.leaf0 1074004097) ),(3026,(.leaf0 1074003970))]))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238265089 [(480,(.branchN 3238265154 [(2256,(.leaf0 3238264902)),(1494,(.leaf0 3238265221))])),(672,(.leaf0 3238265155))]) ))),(1105,(.leaf0 1074270337)),(1490,(.leaf0 1074004034)),(2258,(.leaf0
  2164523137)),(3026,(.branch1 1074003970 816 (.leaf0 1074003971))),(3032,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970) ),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238265089 [(480,(.branch1 3238265154 2256 (.leaf0
  3238264902))),(672,(.leaf0 3238265155))])))),(1105,(.leaf0 1074270337)),(1490,(.leaf0 1074004034)),(2258,(.leaf0 1074004097)),(3026,(.branch1 1074003970 816 (.leaf0 1074003971) )),(3032,(.leaf0 1074003970))])))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,-2952790016,-1342177280,-5100273664,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004290)),(2256,(.branchN 1074004291 [(816,(.leaf0
  1074004355)),(480,(.leaf0 1074003974))]) )])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0 1074004097))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074004161))),(2256,(.branch1 1074004097 480 (.branch1
  3238264834 480 (.branchN 3238264960 [(816,(.branch1 3238265154 2256 (.leaf0 3238264902) )),(2256,(.leaf0 3238265155))])))),(1105,(.leaf0 1074004097)),(1490,(.leaf0 1074004034)),(2258,(.leaf0 2164523137))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074003971)
  )),(2256,(.branch1 1074004097 480 (.branchN 3238264834 [(480,(.branchN 3238264960 [(816,(.leaf0 3238265154)),(2256,(.branch1 3238265155 816 (.leaf0 3238265219)))])),(672,(.leaf0 3238265091))]))),(1105,(.leaf0 1074004097)),(1490,(.leaf0 1074004034)),(2258,(.leaf0 2164523074))]) )))) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-939524096,-2952790016,-1342177280,-4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(528,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(912,(.leaf0 3221487683)),(1105,(.leaf0 1074004161))])),(2256,(.branchN 1074004097 [(480,(.branch1 1074003970 480 (.branchN 1074004225 [(480,(.branchN 1074004290 [(480,(.leaf0 1074004353)),(672,(.leaf0
  1074004357)),(2256,(.leaf0 1074004038))])),(672,(.branchN 1074004288 [(912,(.leaf0 6442713158) ),(2256,(.branch1 1074004352 816 (.leaf0 1074004418)))])),(1440,(.branch1 1074004288 816 (.leaf0 1074004354))),(673,(.branch1 1074003973 816 (.leaf0 6493044870))),(914,(.leaf0 5419303045)),(633,(.leaf0 5419302917))]))),(912,(.leaf0 1074004162) )])),(1105,(.leaf0 1074004097)),(1490,(.leaf0
  1074004034)),(2258,(.leaf0 2164523010)),(2073,(.leaf0 1074004096)),(2841,(.leaf0 2147745921))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2400,(.leaf0 1074270336)),(288,(.leaf0 1074003970)),(480,(.branchN 2164523136 [(912,(.leaf0 3221487809)),(2256,(.branch1 2164523074 2256 (.branchN 2164523010 [(192,(.branchN 2164523013 [(480,(.branchN 2164523137 [(480,(.branch1 2164523459 2256
  (.leaf0 2164523080)) ),(672,(.leaf0 2164523458)),(673,(.branch1 2164523015 816 (.leaf0 8623751496))),(914,(.leaf0 7550009671))])),(481,(.leaf0 6476267846)),(146,(.branch1 2164523014 816 (.leaf0 7550009671)))])),(48,(.leaf0 5368971333)),(816,(.branchN 2164523141 [(480,(.branch1 2164523014 816 (.leaf0 7550009607)) ),(672,(.leaf0 6476267782)),(2256,(.branchN 2164523137 [(480,(.branch1 2164523459
  2256 (.leaf0 2164523336))),(672,(.leaf0 2164523458)),(673,(.branch1 2164523015 816 (.leaf0 8623751432))),(914,(.leaf0 7550009607))]))]))])))]) ),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.branch1 2147745794 480 (.branch1 2147745795 816 (.leaf0 2147745796)))),(578,(.leaf0 1074003970))])))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-2952790016,-1342177280,-4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970) ),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238265089 [(480,(.branchN 3238265154 [(2256,(.leaf0 3238264902)),(1494,(.leaf0
  3238265219))])),(672,(.leaf0 3238265155))])))),(1105,(.leaf0 1074004097)),(1490,(.leaf0 1074004034)),(2258,(.leaf0 2164523010) )]))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074003971))),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238264835 [(192,(.branchN 3238264837
  [(480,(.branchN 3238264838 [(192,(.branch1 7516454983 912 (.branch1 8606974344 2256 (.branchN 8606974400 [(816,(.leaf0 8606974594)),(2256,(.leaf0 8606974595)),(627,(.leaf0 10788012362))])))),(816,(.branchN 3238265217 [(480,(.branchN 3238265346 [(672,(.leaf0 3238265416)),(2256,(.leaf0 3238265289) )])),(672,(.leaf0 3238265347)),(912,(.leaf0 3238265346))])),(1730,(.leaf0
  3238265280))])),(1248,(.leaf0 3238265218))])),(816,(.branchN 3238265093 [(912,(.leaf0 3238265218)),(2256,(.branchN 3238264902 [(912,(.branchN 3238265095 [(912,(.leaf0 8606974466)),(2256,(.leaf0 8590196808))]) ),(720,(.leaf0 3238265280))]))]))])))),(1105,(.leaf0 1074004097)),(1117,(.leaf0 1074004096)),(1490,(.leaf0 1074004034)),(2258,(.leaf0 2164523074)),(2841,(.leaf0 1074004097))]) )) (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.leaf0 1074003970)),(480,(.branchN 2164523136 [(912,(.leaf0 3221487683)),(2256,(.branch1 2164523074 2256 (.branchN 2164523137 [(480,(.branch1 2164523331 2256 (.leaf0 2164523078))),(672,(.leaf0 2164523330))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))]) ),(97,(.branch1 1074004034
  720 (.leaf0 3238265024)))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.leaf0 1074003970)),(480,(.branchN 2164523136 [(912,(.leaf0 2165055681)),(2256,(.branch1 2164523074 2256 (.branchN 2164523137 [(480,(.branch1 2164523331 2256 (.leaf0 2164523078))),(672,(.leaf0
  2164523330))])) )])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.branch1 1074003970 480 (.branch1 1074003971 816 (.leaf0 1074003972))))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2400,(.leaf0 1074270337)),(288,(.leaf0 1074003970)),(480,(.branchN 2164523136 [(912,(.leaf0 2164523075) ),(2256,(.branch1 2164523074
  2256 (.branchN 2164523010 [(192,(.branchN 2164523013 [(480,(.branchN 2164523077 [(912,(.branchN 2164523399 [(912,(.leaf0 2164523523)),(2256,(.leaf0 2164523080))])),(720,(.leaf0 2164523456))])),(1248,(.leaf0 2164523395))])),(816,(.branchN 2164523141 [(912,(.leaf0 2164523395)),(2256,(.branchN 2164523334 [(912,(.branchN 2164523143 [(912,(.leaf0 2164523523)),(2256,(.leaf0
  2164523080))])),(720,(.leaf0 2164523456) )]))]))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.branch1 1074004034 720 (.leaf0 3238265024))),(578,(.leaf0 1074004097) ),(1016,(.leaf0 1074004096))]))))) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨-805306368,-2415919104,-1610612736,-5368709120,268435456,268435456,536870912,1073741824⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523201)),(2256,(.branch1 2164523074 2256
  (.branchN 2164523010 [(192,(.branchN 2164523077 [(912,(.branch1 2164523142 2256 (.branch1 2164523079 720 (.leaf0 2164523520)))),(720,(.leaf0 2164523392) )])),(816,(.branchN 2164523141 [(480,(.leaf0 2164523014)),(2256,(.branchN 2164523334 [(912,(.branch1 2164523143 2256 (.branch1 2164523336 720 (.leaf0 2164523584)))),(720,(.leaf0 2164523456))]))]))])))])),(672,(.branchN 1074004034 [(816,(.leaf0
  1074004160) ),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.leaf0 2147745794))]))))) (.leaf .outsideGeom)))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-2952790016,-1610612736,-5368709120,268435456,268435456,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-805306368,-2952790016,-1610612736,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-805306368,-2952790016,-1342177280,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (boxCovered_split_eq (bx := ⟨-805306368,-2952790016,-1342177280,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4))))) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5))

end M036.CoverShard117_2
