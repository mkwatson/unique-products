module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard35_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard35_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2684354560,536870912,-5368709120,-3221225472,536870912,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(1056,(.branch1 2164523074 2256 (.leaf0 3255042241))),(2592,(.branchN 1074004034 [(480,(.leaf0 1074004096)),(672,(.branch1 1074004160 672 (.branch1 1074004224 816 (.branch1 1074004036 912 (.leaf0 1074004166))) )),(2256,(.leaf0 1074004161))]))])))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(1056,(.branch1 2164523074 2256 (.leaf0 2164523201))),(2592,(.branchN 1074004034 [(480,(.branch1 1074004096 529 (.leaf0 1074798849))),(672,(.branch1 1074004160 672 (.branch1 1074004224 816 (.branchN 1074004036 [(672,(.leaf0 6442713158)),(2976,(.leaf0 1074004230) ),(912,(.branch1 1074004166 2592 (.leaf0 1074004231)))])))),(2256,(.leaf0 1074004161))])),(434,(.leaf0 2164523010))])))))))) (.split
  ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 1074004034
  2256 (.leaf0 3255042241))),(2592,(.branchN 1074004034 [(480,(.leaf0 1074004096)),(672,(.branch1 1074004160 672 (.branch1 1074004224 816 (.branchN 1074004036 [(672,(.leaf0 1074004038)),(2976,(.leaf0 1074004230)),(912,(.branch1 1074004166 2592 (.leaf0 1074004231)))])))),(2256,(.leaf0 3238265025))]) )])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2592 (.branch1 1074004097 912 (.branch1 1074004096 672 (.branch1 1074004034 672 (.branch1 1074004288 672 (.branch1 1074004352 816 (.branch1 1074004162 816 (.leaf0 1074004296)))))))) ))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 1074004034 2256 (.leaf0
  3255042241))),(2592,(.branchN 1074004034 [(480,(.leaf0 1074004096)),(672,(.branch1 1074004160 672 (.branch1 1074004224 816 (.branchN 1074004036 [(672,(.leaf0 1074004038)),(2976,(.leaf0 1074004230)),(912,(.branch1 1074004166 2592 (.leaf0 1074004231)))])))),(2256,(.leaf0 3238265025))]) ),(434,(.leaf0 2164523137))])))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard35_2
