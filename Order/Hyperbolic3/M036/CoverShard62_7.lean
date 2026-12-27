module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard62_7`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard62_7
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2415919104,1610612736,-5368709120,3221225472,268435456,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(2592,(.branch1 1074004097 2592 (.branch1 1074004096 672 (.branch1 1074004161 912 (.branch1 1075065153 2592 (.leaf0 1075064835) ))))),(144,(.branch1 2147745858 912 (.leaf0 3255042177))),(1872,(.branch1 1074004096 816 (.branch1 1074004162 672 (.branch1 1074004225 2592 (.leaf0 1074004101))))),(2640,(.branch1 1074004097 2832 (.leaf0 1074004160)) ),(1399,(.branch1 1074004096 672 (.branch1
  1074004161 2592 (.leaf0 1074003972)))),(2738,(.leaf0 2164785218))])))) (.leaf .outsideGeom)))) (.leaf .outsideGeom)))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by
  decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.leaf0 1074003970) ),(144,(.branch1 2147745858 912 (.leaf0 3255042177))),(1872,(.branch1 1074004096 816 (.branch1 1074004160 672 (.branch1 1074004225 2592 (.leaf0 1074003973))))),(2640,(.branch1 1074004096 1488 (.leaf0 1074004035))),(1399,(.branch1 1074004096 672 (.branch1 1074004161
  2592 (.leaf0 1074003972)))),(1778,(.leaf0 1074003970) ),(2738,(.leaf0 2164785218))])))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.leaf0 2164523010)),(1872,(.branch1 1074004096 816 (.branch1 1074004162
  672 (.leaf0 1074004226)))),(2640,(.branch1 1074004096 1488 (.leaf0 1074004035)) ),(1399,(.branchN 1074004096 [(672,(.branch1 1074004161 2592 (.leaf0 4312006660))),(2208,(.leaf0 1074003971))])),(2738,(.leaf0 2164523074))]))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858)),(2592,(.leaf0 1074003970)),(144,(.branch1 2147745858 912 (.leaf0
  3255042177))),(1872,(.branch1 1074004096 816 (.branch1 1074004162 672 (.branch1 1074004225 2592 (.leaf0 1074004101)) ))),(2640,(.branch1 1074004097 2832 (.leaf0 1074004160))),(1399,(.branch1 1074004096 672 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(2738,(.branch1 2164523074 1248 (.leaf0 2164523201)))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0
  1074004034)),(2592,(.leaf0 1074003970) ),(144,(.branch1 2147745858 912 (.leaf0 3255042177))),(1872,(.branch1 1074004096 816 (.branch1 1074004162 672 (.branch1 1074004225 2592 (.leaf0 1074003973))))),(2640,(.branch1 1074004097 2832 (.leaf0 1074004160))),(1399,(.branch1 1074004096 672 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(1778,(.leaf0 1074003970) ),(2738,(.branch1 2164523074 1248
  (.leaf0 2164523201)))]))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.leaf0 1074003970)),(144,(.branch1 2147745858 912 (.leaf0 3255042177))),(1872,(.branchN 1074004096 [(816,(.branchN 1074004160 [(480,(.leaf0 1074802945)),(672,(.branch1 1074004225 2592 (.leaf0
  1074003973)) )])),(480,(.leaf0 1074004161)),(672,(.branch1 1074004160 816 (.branch1 1074004162 816 (.leaf0 1074004034))))])),(2640,(.branch1 1074004096 1488 (.leaf0 1074004035))),(1399,(.branchN 1074004096 [(480,(.leaf0 1074536642)),(672,(.branch1 1074004161 2592 (.leaf0 1074003972)))]) ),(1778,(.leaf0 1074003970)),(2738,(.branch1 2164523074 1248 (.leaf0 2164523201))),(5060,(.leaf0
  1074004096)),(339,(.leaf0 1074270210)),(2793,(.leaf0 1074004097))]))))))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard62_7
