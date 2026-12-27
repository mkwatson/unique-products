module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard117_5`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard117_5
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-805306368,-2415919104,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523201)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(720,(.leaf0 2164523328)),(1488,(.branch1 2164523013 816 (.leaf0 2164523270))),(1303,(.leaf0
  2164523269))])))]) ),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(1104,(.leaf0 1074004161)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074536579))])),(97,(.leaf0 2147745794))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(1488,(.leaf0
  2164523331)),(1303,(.leaf0 2164523269))]) ))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(1104,(.leaf0 1074004161)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074004099))])),(97,(.leaf0 2147745794))])))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2400,(.leaf0
  1074270336) ),(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523010 [(192,(.branchN 2164523077 [(912,(.branchN 2164523142 [(912,(.leaf0 2164523459)),(2256,(.leaf0 2164523079))])),(720,(.leaf0 2164523392))])),(816,(.branchN 2164523141 [(480,(.leaf0 2164523014)),(912,(.leaf0 2164523395)),(2256,(.branchN 2164523334 [(912,(.branchN 2164523143
  [(912,(.leaf0 2164523523)),(2256,(.leaf0 2164523336))])),(720,(.leaf0 2164523456) )]))])),(240,(.leaf0 2164523013)),(2402,(.leaf0 2164523269))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(1104,(.leaf0 1074004161)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))]) ),(97,(.leaf0 1074003970))])))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by
  decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(1488,(.leaf0 2164523331)),(1303,(.leaf0 2164523330))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160) ),(1104,(.leaf0
  1074003971)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074004099))])),(97,(.leaf0 2147745794))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523075 [(1488,(.leaf0 2164523331)),(1303,(.leaf0 2164523330))])
  ))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(1104,(.leaf0 1074003971)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224))),(721,(.leaf0 1074004099))])),(97,(.leaf0 2147745858))]))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN
  2164523136 [(912,(.leaf0 2164523075) ),(2256,(.branch1 2164523074 2256 (.branchN 2164523010 [(192,(.branch1 2164523077 912 (.branch1 2164523142 912 (.leaf0 2164523459)))),(816,(.branchN 2164523141 [(480,(.leaf0 2164523014)),(912,(.leaf0 2164523395)),(2256,(.branch1 2164523078 912 (.branch1 2164523143 912 (.leaf0 2164523523))))])),(240,(.leaf0 2164523013))])) )])),(672,(.branchN 1074004034
  [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.leaf0 2147745858))]))) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2256,(.branch1 2164523074 2256 (.branchN 2164523010 [(192,(.branch1 2164523077 912 (.branch1
  2164523142 912 (.leaf0 2164523459)) )),(816,(.branchN 2164523141 [(480,(.leaf0 2164523014)),(912,(.leaf0 2164523395)),(2256,(.branch1 2164523334 912 (.branch1 2164523143 912 (.leaf0 2164523523))))])),(240,(.leaf0 2164523013))])))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160) ),(2256,(.branch1 1074004161 672 (.leaf0 1074004224)))])),(97,(.leaf0 2147745858))]))) (.leaf .outsideGeom))))
  (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard117_5
