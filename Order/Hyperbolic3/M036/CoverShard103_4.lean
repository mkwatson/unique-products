module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard103_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard103_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1879048192,-3758096384,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-1879048192,-4026531840,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.leaf0 1074004162))),(2256,(.leaf0 1074004034)),(721,(.branch1 1074003970 2496 (.leaf0 1074004099)))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩
  (.branchN 1074004032 [(1248,(.branch1 1074004096 480 (.leaf0 1074004161))),(2976,(.branch1 1074004097 1392 (.leaf0 1074004162) )),(720,(.branch1 1074270337 1200 (.leaf0 3238793283))),(2256,(.branch1 1074004034 1392 (.branch1 1074004035 1392 (.branch1 4345561156 2256 (.branch1 5436080130 2736 (.leaf0 5436080515)))))),(721,(.branch1 1074003970 2496 (.leaf0 1074004099)))])))))) (.split ⟨3,by
  decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.branch1 1074004097 1776 (.leaf0 1074003971) )),(2976,(.leaf0 1074003970)),(720,(.leaf0 1074270210)),(2256,(.branch1 1074004034 1392 (.branch1 3255042179 2496 (.branch1 3255042115 1392 (.leaf0 5419303173))))),(721,(.branch1 1074003970 2496
  (.leaf0 1074004099)))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.branch1 1074004097 1776 (.branch1 1074003971 1776 (.leaf0 1074004225) ))),(2976,(.branch1 1074004034 1392 (.branch1 1074004097 1392 (.branchN 1074004226 [(2736,(.branch1 1074003973 2496 (.leaf0 6526599430))),(624,(.leaf0 1074004229))])))),(720,(.branch1 1074270210
  1776 (.leaf0 1074270339))),(2256,(.branch1 1074004034 1392 (.branch1 1074004035 1392 (.branch1 4345561156 2256 (.branch1 5436080133 2736 (.branch1 5436080515 1392 (.leaf0 5436080578)) ))))),(721,(.branch1 1074003970 2496 (.branch1 1074004096 2496 (.branchN 1074004099 [(2736,(.branch1 1074003973 2496 (.leaf0 6526599302))),(624,(.leaf0 1074004101))]))))]))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-1879048192,-3489660928,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074266241 912 (.branch1 1074266178 912 (.branchN 1074266306 [(816,(.leaf0 1074266309) ),(480,(.leaf0 1074266117))])))),(2256,(.leaf0 1074004034)),(2982,(.leaf0 1074003970)),(721,(.branch1 1074004096 816 (.branch1 1074528258 816 (.branchN 1074528388 [(816,(.leaf0
  1074528389)),(480,(.leaf0 1074528261))]))))]) )) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.leaf0 1074004162))),(2256,(.leaf0 1074004034)),(721,(.branch1 1074003970 2496 (.leaf0 1074004099)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.leaf0
  1074004162))),(2256,(.leaf0 2147745858)),(721,(.branch1 1074003970 2496 (.leaf0 1074004099)))]) ))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.branch1 1074004162 2736 (.leaf0 1074003972)))),(2256,(.leaf0 1074004034)),(721,(.branch1 1074003970 2496 (.branch1 1074004096 2496 (.branch1 1074004099 2736 (.leaf0 1074003973)))))])))
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074004034 912 (.branch1 1074004097 912 (.branchN 1074004226 [(816,(.leaf0 1074003973)),(480,(.leaf0 1074003973))]) ))),(2256,(.leaf0 1074004034)),(721,(.branch1 1074003970 816 (.branch1 1074004096 816 (.branchN 1074004099 [(816,(.leaf0 1074003973)),(480,(.leaf0 1074003973))]))))])))))) (.split ⟨3,by decide⟩ (.split ⟨0,by
  decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074004097 912 (.leaf0 1074004162)) ),(2256,(.leaf0 2147745858)),(721,(.branch1 1074003970 816 (.leaf0 1074004099))),(2840,(.leaf0 1074004096))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.branch1 1074004097 1056 (.branch1 1074003971 1056 (.leaf0
  1074003972)))),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074004034 912 (.branch1 1074004097 912 (.branchN 1074004226 [(816,(.leaf0 1074004229)),(480,(.branch1 1074003973 816 (.leaf0 1074004230)) ),(672,(.leaf0 1074004229))])))),(2256,(.branch1 1074004034 912 (.branch1 3255042115 912 (.branch1 4312006724 2256 (.branch1 5436080451 816 (.leaf0 5436080516)))))),(2982,(.leaf0
  1074003970)),(721,(.branch1 1074003970 816 (.branch1 1074004096 816 (.branchN 1074004099 [(816,(.leaf0 1074004101)),(480,(.branch1 1074003973 816 (.leaf0 1074004102) )),(672,(.leaf0 1074004101))])))),(2840,(.leaf0 1074004096))])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.leaf0
  1074004162))),(2256,(.leaf0 1074004034)),(721,(.branch1 1074003970 2496 (.leaf0 1074004099)) )]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.leaf0 1074004162))),(2256,(.leaf0 1074004034)),(721,(.branch1 1074003970 2496 (.leaf0 1074004099)))])))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2976,(.branch1 1074004097 1392 (.branch1 1074004162
  2736 (.leaf0 4328783876)))),(2256,(.leaf0 2147745858)),(721,(.branch1 1074003970 2496 (.branch1 1074004096 2496 (.branch1 1074004099 2736 (.leaf0 5419302917) ))))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(1248,(.branch1 1074004097 1776 (.leaf0 1074003971))),(2976,(.branch1 1074004034 1392 (.branch1 1074004097 1392 (.branchN 1074004226 [(2496,(.leaf0
  1074003973)),(2736,(.branch1 1074003973 2496 (.leaf0 6526599430))),(624,(.leaf0 1074004229)),(97,(.leaf0 1074004288))]) ))),(720,(.leaf0 1074270210)),(2256,(.branch1 1074004034 1392 (.branch1 3255042179 2496 (.branch1 3255042115 1392 (.leaf0 5385748741))))),(721,(.branch1 1074003970 2496 (.branch1 1074004096 2496 (.branchN 1074004099 [(2496,(.leaf0 1074003973)),(2736,(.branch1 1074003973 2496
  (.leaf0 6526599302))),(624,(.leaf0 1074004101)),(97,(.leaf0 1074004288) )])))),(2456,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1104,(.branch1 1074004034 912 (.branch1 1074004097 912 (.branchN 1074004226 [(816,(.leaf0 1074003973)),(480,(.branch1 1074003973 816 (.leaf0 6526599430))),(672,(.leaf0 1074004229)),(97,(.leaf0 1074004101))])) )),(2256,(.leaf0
  1074004034)),(721,(.branch1 1074003970 816 (.branch1 1074004096 816 (.branchN 1074004099 [(816,(.leaf0 1074003973)),(480,(.branch1 1074003973 816 (.leaf0 6526599302))),(672,(.leaf0 1074004101)),(97,(.leaf0 1074004229))])))),(2840,(.leaf0 1074003970))]) )))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard103_4
