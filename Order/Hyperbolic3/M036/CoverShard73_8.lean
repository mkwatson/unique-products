module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard73_8`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard73_8
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-671088640,-3892314112,671088640,-4697620480,134217728,134217728,134217728,134217728⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074004097 912 (.branchN 1074004162 [(816,(.leaf0 1074004164)),(480,(.branch1 1074003972 816 (.branch1 1074004224 2256 (.branchN 1074003974 [(480,(.branchN 1074004036 [(1488,(.leaf0 1074004484)),(2256,(.branch1 1074004481 480 (.branchN 1074004485 [(816,(.leaf0
  1074004617)),(480,(.leaf0 1074003978))])))])),(672,(.leaf0 1074004420))]) ))),(672,(.leaf0 1074004224)),(97,(.leaf0 1074004225))]))),(528,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074003970 816 (.branch1 1074004160 816 (.branchN 1074003971 [(480,(.branchN 1074004164 [(480,(.branch1 1074004039 2256 (.branch1 1074004485 480 (.branch1 1074003975 816 (.branch1 1074004490 816
  (.leaf0 1074004681))))) ),(672,(.leaf0 1074004416)),(97,(.leaf0 1074004039))])),(672,(.leaf0 1074004352))]))))])),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004291)),(1392,(.branch1 5386801474 480 (.leaf0 5386801157))),(2160,(.branch1 1074004289 912 (.leaf0 1075319170) )),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1
  1074004354 480 (.branchN 1074004418 [(912,(.branch1 1074004041 912 (.branch1 10754457674 2256 (.branchN 10754458313 [(816,(.leaf0 10754458371)),(480,(.leaf0 10754457932))])))),(2640,(.leaf0 1074004297)),(1488,(.leaf0 1074004547)),(2256,(.leaf0 1074004041)),(1494,(.leaf0 1074004547))])) )),(1344,(.leaf0 1074004353)),(816,(.branch1 1074004352 2256 (.branch1 1074004416 816 (.branchN 1074003974
  [(816,(.branchN 1074004487 [(912,(.branch1 1074004554 912 (.branch1 11828199499 2256 (.branchN 11828199562 [(816,(.leaf0 11828200259)),(480,(.leaf0 11828199757))])))),(2640,(.leaf0 1074004298)),(1488,(.leaf0 1074004611)),(2256,(.leaf0 1074004554)),(1494,(.leaf0 1074004611))]) ),(480,(.leaf0 1074003977))])))),(480,(.leaf0 1074003974))]))])),(672,(.leaf0 1074004227))]))),(721,(.branch1 1074004096
  816 (.branchN 1074003970 [(816,(.branchN 1074004100 [(816,(.leaf0 1074004101)),(480,(.branch1 1074003973 816 (.branch1 1074004288 2256 (.branchN 1074003975 [(480,(.branchN 1074004037 [(1488,(.leaf0 1074004549) ),(2256,(.branch1 1074004545 480 (.branchN 1074004550 [(816,(.leaf0 1074004682)),(480,(.leaf0 1074003979))])))])),(672,(.leaf0 1074004485))])))),(672,(.leaf0 1074004288)),(97,(.leaf0
  1074004291))]) ),(480,(.branch1 1074003972 816 (.branchN 1074004224 [(816,(.leaf0 1074004352)),(2256,(.branchN 1074004102 [(480,(.branchN 1074004101 [(480,(.branch1 1074004296 2256 (.branch1 1074004547 480 (.branch1 1074003976 816 (.branch1 1074004555 816 (.leaf0 1074004746)))))),(672,(.leaf0 1074004480)),(97,(.leaf0 1074004040))])),(672,(.leaf0 1074004416))]))]) )),(1248,(.leaf0
  1074004036)),(672,(.leaf0 1074004224))]))),(1490,(.leaf0 1074004034)),(2840,(.leaf0 1074003970)),(2073,(.leaf0 1074004096))]))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard73_8
