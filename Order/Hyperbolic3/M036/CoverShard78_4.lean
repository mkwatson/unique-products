module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard78_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard78_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-805306368,-2415919104,536870912,-4831838208,268435456,268435456,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523264 [(816,(.leaf0 2164523331)),(2256,(.branchN 2164523075
  [(1488,(.leaf0 2164523397) ),(1303,(.leaf0 2164523394))]))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(1104,(.leaf0 1074003971)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074004099))])),(97,(.leaf0 2147745858) )])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0
  2164523075)),(2256,(.branch1 2164523074 2256 (.branch1 2164523075 1488 (.leaf0 2164523330))))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074004099))]) ),(97,(.leaf0 2147745858))]))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(1488,(.leaf0 2164523330)),(2256,(.branch1 2164523077 912 (.leaf0 6459490438)))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160) ),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.leaf0 2147745858))]))) (.leaf
  .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(1488,(.leaf0 2164523330)),(2256,(.branch1 2164523077 912 (.leaf0 6459490438)))]) ))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2256,(.branch1
  1074004161 672 (.leaf0 1074004224)))])),(97,(.leaf0 2147745858))]))) (.leaf .outsideGeom)))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2400,(.leaf0 1074270336) ),(480,(.branchN 2164523136 [(816,(.leaf0 2164523202)),(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256
  (.branchN 2164523075 [(912,(.leaf0 5419302981)),(1488,(.leaf0 2164523330)),(2256,(.branch1 2164523077 912 (.leaf0 6459490438)))])))])),(672,(.branchN 1074004034 [(2112,(.branch1 1074004161 1056 (.branch1 1074004100 2112 (.leaf0 1075056960))) ),(816,(.leaf0 1074004160)),(912,(.leaf0 3238264963)),(1104,(.leaf0 1074003971)),(2256,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.leaf0
  1074004224))])),(721,(.leaf0 1074004099)),(1778,(.branch1 1074004160 816 (.leaf0 1074004226))),(2546,(.leaf0 1074004162))])),(2208,(.leaf0 1074004096) ),(97,(.leaf0 2147745858))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136
  [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(1488,(.leaf0 2164523330)),(2256,(.branch1 2164523077 912 (.leaf0 6459490438)))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160) ),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074004099)),(1778,(.branch1 1074004160 816 (.leaf0 1074004226))),(2546,(.leaf0 1074004162))])),(97,(.leaf0
  2147745858))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard78_4
