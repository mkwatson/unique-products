module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard105_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard105_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,3758096384,-1610612736,5368709120,536870912,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-1879048192,3758096384,-1610612736,4831838208,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004036 [(480,(.leaf0 1074004101)),(672,(.leaf0 1074003973)),(673,(.leaf0 1074004288)),(914,(.leaf0 1074004290))])),(672,(.leaf0 1074004164))]))) )) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004036 [(480,(.branch1 1074004101 1488 (.leaf0 1074004294))),(672,(.leaf0 1074003973))])),(672,(.leaf0 1074004164))])))]))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2160,(.leaf0
  2164523074) ),(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004036 [(480,(.branchN 1074004037 [(1056,(.leaf0 1074004038)),(2592,(.branch1 1074003974 816 (.branch1 1074004295 2256 (.branchN 1074004101 [(912,(.branch1 1074004545 912 (.leaf0 1076367940))),(1488,(.leaf0 1074004297)),(1494,(.leaf0 1074004546)),(626,(.leaf0
  1076105353))])))),(912,(.branchN 1074004101 [(912,(.branch1 1074004417 912 (.leaf0 1075843524)) ),(1488,(.leaf0 1074004295)),(1494,(.leaf0 1074004418)),(626,(.leaf0 1075581063))]))])),(672,(.leaf0 1074003973)),(673,(.leaf0 1074004288))])),(672,(.leaf0 1074004164))])))]) )) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0
  1074003970)),(2256,(.branch1 1074004034 480 (.branch1 1074004096 480 (.branch1 1074004036 480 (.leaf0 1074004101)))))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004036 [(480,(.branchN 1074004101 [(1488,(.leaf0 1074004294)),(1494,(.leaf0
  1074003974))])),(672,(.leaf0 1074003973) )])),(672,(.leaf0 1074004164))])))]))) (.leaf .outsideGeom))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074004034 2736 (.branch1 1074004096 2736 (.branchN 1074004036 [(2736,(.leaf0 1074004101)),(624,(.leaf0
  1074003973)),(1441,(.leaf0 1074004288))])) )))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 2164523010)),(528,(.leaf0 1074003970)),(720,(.leaf0 2164523074)),(2256,(.branchN 1074004034 [(2736,(.branchN 1074004096 [(2736,(.branchN 1074004036 [(2736,(.branchN 1074004101 [(1392,(.branch1 1074004353 1392 (.leaf0
  1075581316))),(3024,(.leaf0 1074004294))])),(624,(.leaf0 1074003973) ),(1441,(.leaf0 1074004288))])),(624,(.leaf0 1074004164))])),(1392,(.branch1 3238264963 2736 (.leaf0 4345561156)))]))]))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-1342177280,3489660928,-1610612736,4831838208,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branchN 1074004096 [(480,(.branch1 1074004034 480 (.branchN 1074003970 [(1344,(.leaf0 1074004037)),(2112,(.leaf0 1074004229) ),(816,(.branchN 1074004101 [(480,(.leaf0 1074004038)),(672,(.leaf0 1074004230)),(1488,(.leaf0 1074004352))])),(624,(.leaf0
  1074004101)),(2256,(.branch1 1074003973 816 (.leaf0 1074004230))),(1010,(.leaf0 1074003973)),(627,(.leaf0 1074004290))]))),(672,(.leaf0 1074004099) )]))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(1344,(.leaf0 1074004037)),(2112,(.leaf0 1074004165)),(816,(.branchN 1074004101
  [(480,(.leaf0 1074004294)),(672,(.leaf0 1074004166))])),(624,(.leaf0 1074004037)),(2256,(.branchN 1074004165 [(816,(.leaf0 1074004166)),(480,(.leaf0 1074004352))]) ),(1010,(.leaf0 1074003973)),(627,(.leaf0 1074004290))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 2164523074))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2164523010)),(2160,(.leaf0
  2164523074)),(528,(.leaf0 1074003970)),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004036 [(480,(.branchN 1074004101 [(480,(.leaf0 1074004038) ),(672,(.branch1 1074004102 912 (.leaf0 1074004417))),(2976,(.leaf0 1074003974)),(912,(.branch1 1074004353 912 (.branch1 1075581377 2256 (.branch1 1075581316 816 (.leaf0 1075581385))))),(1488,(.leaf0
  1074004166)),(1494,(.branch1 1074004354 480 (.branch1 1075601862 2256 (.leaf0 1075601478)))),(529,(.leaf0 1074004102) ),(626,(.branch1 1075319168 816 (.branch1 1075319169 2256 (.branch1 1075319236 816 (.leaf0 1075319177)))))])),(672,(.branch1 1074003973 816 (.leaf0 1074004166))),(2208,(.leaf0 1074004165)),(481,(.leaf0 1074004290)),(673,(.branch1 1074004288 816 (.leaf0 1074004354))),(679,(.leaf0
  1074004289) ),(146,(.leaf0 1074004037)),(914,(.leaf0 1074004290))])),(672,(.leaf0 1074004164))])))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2164523010)),(2160,(.leaf0 2164523074)),(528,(.branch1 1074003970 1105 (.leaf0 3255042115))),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004036 [(480,(.branchN 1074004101 [(480,(.leaf0 1074004038)
  ),(672,(.leaf0 1074004294)),(2976,(.leaf0 1074004354)),(912,(.branch1 1075323265 912 (.leaf0 1075581316))),(1488,(.leaf0 1074004294)),(1494,(.branch1 1074004354 480 (.branch1 1075601862 2256 (.leaf0 1075601478)))),(529,(.leaf0 1074004102)),(626,(.branch1 1075319168 816 (.leaf0 1075319236)))]) ),(672,(.branch1 1074003973 816 (.leaf0 1074004166))),(2208,(.leaf0 1074004165)),(673,(.leaf0
  1074004288)),(146,(.leaf0 1074004037))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 2164523074))]))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-1342177280,4026531840,-1610612736,4831838208,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074004034 2736 (.branch1 1074004096 2736 (.branchN 1074004036 [(2736,(.leaf0 1074004101) ),(624,(.leaf0 1074003973))])))))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split
  ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074004097 [(720,(.leaf0 1074003973)),(530,(.leaf0 1074004037))])),(672,(.leaf0 1074004164))]) )))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969
  [(1248,(.leaf0 2164523010)),(528,(.leaf0 1074003970)),(720,(.leaf0 2164523074)),(2256,(.branch1 1074004034 2736 (.branchN 1074004096 [(2736,(.branchN 1074004036 [(2736,(.branchN 1074004101 [(1392,(.branch1 1074004353 1392 (.leaf0 1075581316))),(3024,(.leaf0 1074004294))])),(624,(.leaf0 1074003973) )])),(624,(.leaf0 1074004164))])))]))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 2164523010)),(528,(.leaf0 1074003970)),(720,(.leaf0 2164523074)),(2256,(.branch1 1074004034 2736 (.branchN 1074004096 [(2736,(.branchN 1074004036 [(2736,(.branchN 1074004101 [(1392,(.branch1 1074004353 1392 (.leaf0 1075581316)) ),(3024,(.leaf0 1074004294)),(2546,(.leaf0
  1075318918))])),(624,(.branch1 1074003973 2496 (.leaf0 1074004166))),(1062,(.leaf0 1074004165)),(1441,(.branch1 1074004288 2496 (.leaf0 1074004354))),(493,(.leaf0 1075052865)),(1874,(.leaf0 1074004290))])),(624,(.leaf0 1074004164) )])))]))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 1074003970)),(528,(.leaf0
  1074003970)),(720,(.leaf0 2164523074)),(2256,(.branch1 1074004034 2736 (.branchN 1074004096 [(2736,(.branchN 1074004036 [(2736,(.branchN 1074004101 [(1392,(.branch1 1074004353 1392 (.leaf0 1075581316))),(3024,(.leaf0 1074004294))])),(624,(.leaf0 1074003973) )])),(624,(.leaf0 1074004164))])))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-1610612736,3758096384,-1610612736,5905580032,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970) ),(2256,(.branch1 1074004034 480 (.branchN 1074004096 [(480,(.branchN 1074003970 [(816,(.leaf0 1074004101)),(2256,(.leaf0 1074003973))])),(672,(.leaf0 1074004164))]))),(1105,(.leaf0 2164523074))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,-1610612736,4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-1342177280,3758096384,-1610612736,4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))

end M036.CoverShard105_2
