module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard104_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard104_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2415919104,536870912,5368709120,-1073741824,268435456,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩
  (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523136 912 (.leaf0 3221487683))),(672,(.branch1 1074004034 2592 (.branch1 1074003970 672
  (.branch1 1074003972 816 (.branch1 1074003973 672 (.branch1 1074004096 2592 (.branchN 1074004097 [(2976,(.leaf0 1074004484)),(912,(.branch1 1074004482 2592 (.leaf0 1074004548)))])) ))))),(720,(.branchN 1074270337 [(480,(.branch1 3238531264 912 (.leaf0 4295495748))),(672,(.branch1 1074536451 672 (.branch1 1074536580 816 (.leaf0 1074536771))))])),(1488,(.branch1 1074004096 912 (.leaf0 3221487683))
  ),(1441,(.branch1 1074004097 672 (.leaf0 1074003971))),(1303,(.branch1 1074266241 912 (.leaf0 1074266306)))])))) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(912,(.leaf0 2164523075)),(2640,(.leaf0 2164523075))])),(672,(.branchN
  1074004097 [(2976,(.branch1 1074003970 672 (.leaf0 1074004164) )),(912,(.branchN 1074004162 [(816,(.leaf0 1074003972)),(2592,(.branch1 1074003970 672 (.leaf0 1074004229)))]))])),(720,(.branchN 1074004097 [(480,(.branch1 3238265024 912 (.leaf0 3238264900))),(672,(.branch1 1074536451 672 (.branch1 1074536452 816 (.branch1 1074536580 816 (.branch1 1074536835 2592 (.leaf0 1074536900))))
  ))])),(1488,(.branchN 1074004096 [(816,(.branch1 1074528450 2640 (.leaf0 1074528512))),(912,(.leaf0 3221487683)),(2640,(.leaf0 1074004035))])),(1441,(.branch1 1074004097 672 (.branchN 1074003971 [(480,(.branch1 1074004036 816 (.leaf0 1074004101))),(672,(.leaf0 1074004100))])) ),(1303,(.branch1 1074266114 672 (.branch1 1074266115 816 (.branch1 1074266243 2592 (.branch1 1075061057 672 (.branch1
  1075060742 672 (.branch1 1075060868 912 (.branch1 1075061254 672 (.branch1 1075060743 816 (.branch1 1075061056 816 (.branch1 1075061446 2592 (.leaf0 1075061511)))))))))))),(2642,(.leaf0 1074003970) )]))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523136 912 (.leaf0
  3221487683))),(672,(.branchN 1074266241 [(2976,(.leaf0 1074266114)),(912,(.branchN 1074266306 [(816,(.leaf0 1074266116)),(2592,(.leaf0 1074266114))]))])),(720,(.branch1 1074004034 912 (.branch1 1074004097 480 (.leaf0 4312006915))) ),(1488,(.branchN 1074004096 [(816,(.branch1 1074004162 2640 (.leaf0 1074004224))),(912,(.leaf0 3221487683))])),(1441,(.branch1 1074004097 672 (.branch1 1074004161 912
  (.branch1 1074004225 672 (.branch1 1075068931 672 (.leaf0 1075069062))))))]))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.leaf0 2164523136) ),(672,(.leaf0 1074266241)),(720,(.branchN 1074004097 [(480,(.branch1 3238264963 816 (.leaf0 4345561092))),(672,(.branch1 1074536451 672 (.leaf0 1074536706)))])),(1488,(.branchN 1074004096
  [(816,(.branch1 1074004162 2640 (.branch1 1074004224 816 (.leaf0 1074004290)))),(912,(.leaf0 3221487683))])),(1441,(.branch1 1074004097 672 (.leaf0 1074003971) )),(1303,(.branch1 1074003970 672 (.branch1 1074528259 816 (.branch1 1074528387 2592 (.branch1 1075061057 672 (.branch1 1075060742 672 (.branch1 1075061063 816 (.leaf0 1075061254))))))))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom)
  (.leaf .outsideGeom)))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard104_4
