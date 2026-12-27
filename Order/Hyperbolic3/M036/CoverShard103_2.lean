module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard103_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard103_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,-3758096384,-1610612736,-5368709120,536870912,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-1610612736,-3758096384,-1610612736,-5905580032,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004034 1488 (.leaf0 1074003971))),(1105,(.leaf0 1074004097))]))))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-1879048192,-3758096384,-1610612736,-4831838208,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf
  (.closed ⟨1,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004034 722 (.leaf0 1074004161) )))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074004032 2256 (.leaf0 1074004034))))) (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074004032 2256 (.leaf0 1074004034))))))))) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004034 [(720,(.leaf0 1074004288)),(530,(.leaf0 1074004289))]) ),(672,(.leaf0 1074004227))])))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0
  1074004034)),(2256,(.branch1 1074003970 480 (.branchN 1074004097 [(480,(.branchN 1074004034 [(720,(.branch1 1074004288 816 (.leaf0 1074004356))),(2642,(.leaf0 1074004292)),(530,(.leaf0 1074004289)),(5727,(.leaf0 1074004288))]) ),(1248,(.branch1 4312006724 2256 (.leaf0 5436080197)))])))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256
  (.branch1 1074004034 530 (.leaf0 1074004161))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.leaf0 1074004034)))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 1074004034)),(2256,(.branchN 1074003970 [(480,(.branchN 1074004097 [(480,(.branchN 1074004034 [(720,(.branch1 1074004288 816 (.leaf0
  1074004356))),(2642,(.leaf0 1074004292)),(530,(.leaf0 1074004289))])),(1248,(.branch1 4312006724 2256 (.branch1 5436080197 912 (.leaf0 5436080194))))])),(672,(.leaf0 1074004162))]) )])))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-1342177280,-4026531840,-1610612736,-4831838208,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 2736 (.branchN 1074003970 [(2736,(.branchN 1074004225 [(2736,(.leaf0 1074004290)),(624,(.leaf0 1074004288)),(1441,(.leaf0 1074004289)),(1874,(.leaf0
  1074004101))])),(624,(.leaf0 1074004227))])) ))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074270336)),(2160,(.leaf0 1074004097)),(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004225 [(480,(.branchN 1074004290 [(912,(.branch1 1074004038 912 (.leaf0 7533232390))),(1488,(.leaf0
  1074004357)),(626,(.branch1 6459490310 816 (.leaf0 6459490567)))])),(672,(.leaf0 1074004288) )])),(672,(.leaf0 1074004227))])))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004096)),(720,(.leaf0
  1074270337)),(2256,(.branchN 1074004097 [(1200,(.leaf0 3255042115)),(2736,(.branchN 1074003970 [(2736,(.branchN 1074004034 [(1392,(.branch1 1074004037 1392 (.leaf0 6459490565) )),(2928,(.leaf0 1074004288)),(722,(.leaf0 1074004289)),(1496,(.leaf0 5368971333))])),(624,(.leaf0 1074004227))]))]))])))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004096) ),(720,(.leaf0 1074270337)),(2256,(.branch1 1074004097 2736 (.branchN 1074003970 [(2736,(.branchN 1074004225 [(2736,(.branchN 1074004290 [(1392,(.branch1 1074004038 1392 (.leaf0 7533232390))),(2546,(.leaf0 6459490690))])),(624,(.branch1 1074004288 2496 (.leaf0 1074004355))),(1062,(.leaf0
  1074004291))])),(624,(.leaf0 1074004227))])) )]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004225 [(480,(.leaf0 1074004290)),(672,(.leaf0 1074004288))])),(672,(.leaf0 1074004227))]))))) (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 2736
  (.branchN 1074003970 [(2736,(.branchN 1074004225 [(2736,(.leaf0 1074004290)),(624,(.leaf0 1074004288))])),(624,(.leaf0 1074004227) )])))))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.leaf0 1074004096)),(528,(.leaf0 1074004096)),(720,(.leaf0 1074270337)),(2256,(.branch1 1074004097 2736 (.branchN 1074003970 [(2736,(.branchN 1074004034 [(1392,(.branch1 1074004037 1392 (.leaf0
  6459490565))),(2928,(.leaf0 1074004288)),(3024,(.branch1 1074003973 2496 (.leaf0 1074004102))),(2262,(.leaf0 1074004037) ),(2647,(.leaf0 1074004101)),(728,(.leaf0 5386797377)),(1496,(.leaf0 1074004291))])),(624,(.leaf0 1074004227))])))])))))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-1342177280,-3489660928,-1610612736,-4831838208,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(1344,(.leaf0 1074004289) ),(816,(.branch1 1074004290 480 (.leaf0 1074004353))),(2256,(.branchN 1074004288 [(816,(.leaf0
  1074004355)),(912,(.leaf0 1074004038))])),(627,(.leaf0 1074004101))])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0 1074270337))]) )) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(528,(.branch1 1074004096 1105 (.leaf0 1074536450))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004225 [(480,(.branch1 1074004290
  1488 (.leaf0 1074004357))),(672,(.branch1 1074004288 912 (.leaf0 1074004038))),(673,(.leaf0 1074004289)),(914,(.leaf0 1074004101))])),(672,(.leaf0 1074004227) )]))),(1105,(.leaf0 1074270337))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.leaf0 1074004034)))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256
  (.leaf0 1074004034))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(1344,(.leaf0 1074004289)),(816,(.branch1 1074004290 480 (.leaf0 1074004353)) ),(2256,(.branch1 1074004288 816 (.leaf0 1074004355))),(627,(.leaf0 1074004101))])),(672,(.leaf0
  1074004227))])))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(1344,(.leaf0 1074004289)),(816,(.branch1 1074004290 480 (.leaf0 1074004357)) ),(2256,(.branch1 1074004288 816 (.leaf0 1074004355))),(627,(.leaf0 1074004101))])),(672,(.leaf0 1074004227))]))),(1105,(.leaf0
  1074004097))]))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 480 (.branch1 1074004034 720 (.leaf0 1074004224))) ))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(2256,(.branch1 1074004097 480 (.branch1 1074004034 720 (.leaf0 1074004224))))])))) (.split ⟨1,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074004097)),(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004034 [(912,(.branch1 5402525765 912 (.leaf0 6459490565)) ),(720,(.leaf0 1074004288)),(1488,(.branch1 1074003973 816 (.leaf0 1074004102))),(1303,(.leaf0 1074004101)),(739,(.leaf0
  5368971584)),(2264,(.leaf0 1074004037))])),(672,(.leaf0 1074004227))])))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 1074004034)),(528,(.branch1 1074004096 1105 (.leaf0 1074003970))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004034 [(720,(.leaf0 1074004288)),(1488,(.branch1 1074003973 816 (.leaf0
  1074004102))),(1303,(.leaf0 1074004101)),(739,(.leaf0 5368971584)),(2264,(.leaf0 5368971333))])),(672,(.leaf0 1074004227))]) )),(1105,(.leaf0 1074004097))]))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,-1610612736,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-1342177280,-3758096384,-1610612736,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))))

end M036.CoverShard103_2
