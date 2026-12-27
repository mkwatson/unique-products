module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard73_5`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard73_5
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-805306368,-4026531840,805306368,-5100273664,268435456,268435456,268435456,268435456⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0
  1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074004097 912 (.branchN 1074004161 [(480,(.branch1 1074004224 2256 (.branch1 1074004036 2256 (.branchN 1074004354 [(816,(.leaf0 1074004420)),(480,(.branch1 1074003975 816 (.branchN 1074004360 [(816,(.leaf0 1074004548) ),(480,(.leaf0 1074003977))])))])))),(672,(.leaf0 1074004224)),(146,(.leaf0 1074004225))]))),(528,(.branchN 1074004096
  [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004160 816 (.branch1 1074003970 816 (.branchN 1074004165 [(480,(.branch1 1074004294 2256 (.branch1 1074004417 480 (.branch1 1074003974 816 (.leaf0 1074004425) )))),(672,(.leaf0 1074004352))]))))])),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004291)),(1392,(.leaf0 5386801474)),(2160,(.branch1
  1074004289 912 (.leaf0 1075319170)) ),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1 1074004357 480 (.branchN 1074004418 [(912,(.branch1 1074004041 912 (.branch1 10754458122 2256 (.branchN 10754457737 [(816,(.leaf0 10754458371)),(480,(.leaf0 10754457932))])))),(2640,(.leaf0 1074004297)),(1488,(.leaf0 1074004547))])))),(1344,(.leaf0 1074004353)),(816,(.branch1 1074004352 2256
  (.branch1 1074004416 816 (.branchN 1074003974 [(816,(.branchN 1074004487 [(912,(.branch1 1074004554 912 (.branch1 11828199819 2256 (.branchN 11828199562 [(816,(.leaf0 11828200259) ),(480,(.leaf0 11828199757))])))),(2640,(.leaf0 1074004298)),(1488,(.leaf0 1074004611))])),(480,(.leaf0 1074003977))])))),(480,(.leaf0 1074003974) )]))])),(672,(.branch1 1074004227 2256 (.branch1 1074004288 816 (.leaf0
  1075335555))))]))),(721,(.branchN 1074004097 [(480,(.branch1 1074004096 816 (.branch1 1074004160 2256 (.branch1 1074004035 2256 (.branchN 1074003973 [(480,(.branchN 1074004229 [(912,(.branch1 1074004040 912 (.branch1 9680715977 2256 (.branchN 9680716168 [(816,(.leaf0 9680716483)),(480,(.leaf0 9680715787))]))) ),(2640,(.leaf0 1074003976)),(1488,(.leaf0 1074004483))])),(672,(.branch1 1074004419
  2256 (.branch1 1074004480 816 (.leaf0 1076134467))))]))))),(672,(.leaf0 1074004160)),(146,(.leaf0 1074004161) )])),(2840,(.leaf0 1074003970)),(2073,(.leaf0 1074004096))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard73_5
