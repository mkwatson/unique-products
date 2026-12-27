module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard71_1`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard71_1
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2415919104,536870912,-5368709120,1073741824,268435456,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom)
  (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.leaf0 2164523074) ),(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(816,(.leaf0 1074004226)),(480,(.branch1 1074004227 2592 (.branchN
  1074004289 [(2592,(.branch1 1074004353 912 (.branchN 1074004417 [(2592,(.branchN 1074004097 [(2592,(.leaf0 1076101697)),(912,(.branch1 1074004547 912 (.leaf0 1074004609))),(2448,(.branch1 1074004544 816 (.branch1 1074004616 672 (.branch1 1074004672 816 (.leaf0 1074004742))))),(2796,(.branch1 1074004552 672 (.branch1 1074004608 816 (.leaf0 1074004680))))]) ),(144,(.leaf0
  1074004483)),(2448,(.leaf0 1074004486))]))),(912,(.leaf0 1074004355)),(2448,(.leaf0 1074004352))]))),(672,(.branchN 1074004097 [(2592,(.leaf0 1075052865)),(912,(.branch1 1074004291 912 (.leaf0 1074004353))),(2448,(.branch1 1074004288 816 (.branch1 1074004354 672 (.branch1 1074004416 816 (.leaf0 1074004482) )))),(2796,(.branch1 1074004290 672 (.branch1 1074004352 816 (.leaf0
  1074004418))))]))])))])))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2592 (.branch1 1074004096 672 (.branchN 1074004034 [(480,(.branch1 1074004227 2592 (.branchN 1074004097 [(2592,(.leaf0 1075315073) ),(912,(.leaf0 1074004355)),(2448,(.leaf0 1074004352))]))),(672,(.branchN 1074004097 [(2592,(.leaf0
  1075052865)),(912,(.leaf0 1074004291)),(2448,(.leaf0 1074004288))]))])))))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.leaf0 2164523074) ),(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(816,(.leaf0
  1074004226)),(480,(.branch1 1074004227 2592 (.branchN 1074004097 [(2592,(.leaf0 1075315073)),(912,(.leaf0 1074004355)),(2448,(.leaf0 1074004352))]))),(672,(.branchN 1074004097 [(2592,(.leaf0 1075052865)),(912,(.leaf0 1074004291)),(2448,(.leaf0 1074004288))]))])) )])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨2,by
  decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(480,(.branchN 1074004097 [(2592,(.branch1 1075052865 912 (.leaf0 1075052929))),(912,(.leaf0 1074004291)),(2448,(.leaf0 1074004288))])),(672,(.branchN 1074004097 [(2592,(.branch1 1075052865 912 (.leaf0 1075052929)
  )),(912,(.leaf0 1074004291)),(2448,(.leaf0 1074004288))]))]))),(144,(.leaf0 1074004097))])))))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.branchN 1074004096 [(672,(.branchN 1074004097
  [(2592,(.branch1 1074004225 912 (.branch1 1074004289 2592 (.branch1 1074004353 912 (.branch1 1074004418 816 (.branch1 1074004296 816 (.branch1 1074004104 912 (.leaf0 1074004611) ))))))),(912,(.leaf0 1074004227)),(2448,(.branch1 1074004224 912 (.leaf0 5368971333)))])),(912,(.leaf0 3221487683))]) ),(144,(.branch1 1074004097 2592 (.leaf0 1074004034))),(2448,(.leaf0 1074266240)),(1872,(.leaf0
  1074004096)),(1399,(.branch1 1074004096 672 (.branch1 1074004161 2592 (.branch1 1074004160 816 (.branch1 1074004097 912 (.branch1 1074004356 816 (.branch1 1074004167 816 (.branch1 1074003971 2592 (.branch1 1074004551 912 (.leaf0 1074004611)))))))) ))]))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard71_1
