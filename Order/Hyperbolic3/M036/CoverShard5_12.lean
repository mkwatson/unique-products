module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard5_12`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard5_12
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-134217728,3892314112,402653184,4697620480,134217728,134217728,134217728,134217728⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.leaf0 1074004097)),(864,(.branch1 1074266241 912 (.branchN 1074266305 [(2160,(.leaf0 4312268868)),(2256,(.branch1 1074266180 480 (.branch1 1074266369 912 (.branch1 1074266500 816 (.leaf0 1074266439)) ))),(721,(.leaf0 1074266368))]))),(1056,(.leaf0 1074004034)),(480,(.branchN 1074003970 [(816,(.branch1 1074004099 2256 (.leaf0
  1074003972))),(2256,(.branch1 1074004097 2256 (.branchN 1074003972 [(816,(.branch1 1074004101 816 (.leaf0 1074003974))),(1392,(.branch1 1075056960 816 (.branch1 1075056837 480 (.branchN 1075057028 [(816,(.branch1 1075056776 816 (.leaf0 1075056649)) ),(480,(.branchN 1075056645 [(1344,(.branch1 1075056713 912 (.branch1 10755510474 480 (.branch1 10755510603 2256 (.branchN 10755510667
  [(480,(.branch1 10755510349 912 (.branch1 10755510350 480 (.branch1 10755510351 912 (.branchN 10755511120 [(816,(.leaf0 10755511374)),(480,(.leaf0 10755511370))]))))),(672,(.leaf0 10755511108)),(912,(.leaf0 10755510477))])))) ),(816,(.branchN 1076121991 [(480,(.branch1 1076121674 912 (.branch1 1076121803 480 (.branch1 1076121932 2256 (.branch1 1076121676 912 (.branch1 1076122126 480 (.leaf0
  1076122560))))))),(672,(.leaf0 1076121930)),(912,(.leaf0 1076121802))]))]))])) )),(2160,(.branch1 1074004289 912 (.branchN 1075318853 [(480,(.branch1 1075318855 912 (.branch1 8608288968 480 (.branch1 8608289161 2256 (.branchN 8608289092 [(816,(.branch1 8608288907 816 (.leaf0 8608288780))),(480,(.branchN 8608289097 [(480,(.branch1 8608288844 912 (.branch1 8608288845 480 (.branch1 8608288846 912
  (.branchN 8608289551 [(816,(.leaf0 8608289805)),(480,(.leaf0 8608289800))]))))),(672,(.leaf0 8608289540)),(912,(.leaf0 8608288972))]) )]))))),(912,(.branch1 1075318983 480 (.branchN 1075319108 [(816,(.branch1 1075318921 816 (.leaf0 1075318794))),(480,(.branchN 1075319112 [(480,(.branch1 1075318858 912 (.branch1 1075318987 480 (.branch1 1075319180 2256 (.branch1 1075318860 912 (.branch1
  1075319374 480 (.leaf0 1075319744)))))) ),(672,(.leaf0 1075319178)),(912,(.leaf0 1075318986))]))])))]))),(2928,(.branch1 1074004037 912 (.branch1 6459490502 480 (.branchN 6459490625 [(1488,(.branch1 6459490440 816 (.leaf0 6459490313))),(2256,(.branch1 6459490817 912 (.branch1 6461592135 2256 (.branchN 6461592071 [(480,(.branch1 6461591627 912 (.branch1 6461591628 480 (.branch1 6461591629 912
  (.branchN 6461591886 [(816,(.leaf0 6461592524)),(480,(.leaf0 6461592518))]) )))),(672,(.leaf0 6461592264)),(912,(.leaf0 6461591755))]))))])))),(2256,(.branchN 1074004101 [(192,(.leaf0 1074004353) ),(816,(.branch1 1074004352 816 (.branch1 1074003974 2256 (.branch1 1074004360 816 (.branchN 1074004105 [(2160,(.leaf0 1074004298)),(2256,(.branchN 1074004362 [(912,(.leaf0 1074004491)),(2256,(.leaf0
  1074004681))]))]))))),(480,(.leaf0 1074004352))]))])) )])),(672,(.branch1 1074003970 1104 (.leaf0 1074004035))),(1440,(.leaf0 1074003970)),(97,(.branchN 1074004097 [(2160,(.leaf0 3238264899)),(912,(.leaf0 1074004161)),(1488,(.leaf0 1074004160)),(2256,(.branch1 1074528449 912 (.branch1 1074528322 912 (.branchN 1074528323 [(480,(.branchN 1074528513 [(2160,(.leaf0 7533756487)),(2256,(.branch1
  1074528705 912 (.branch1 1074528771 816 (.leaf0 1074528649)))),(721,(.leaf0 1074528704) )])),(912,(.leaf0 6460014662))]))))])),(146,(.leaf0 1074004096)),(824,(.leaf0 1074003970)),(291,(.branchN 1074004097 [(2160,(.leaf0 3238264899)),(2256,(.branch1 1074004096 816 (.branch1 1074790594 480 (.leaf0 1074790469))) ),(721,(.leaf0 1074004160))])),(585,(.leaf0 1074004034))]))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard5_12
