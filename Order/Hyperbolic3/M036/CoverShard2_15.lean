module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard2_15`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard2_15
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,1610612736,5905580032,1073741824,536870912,536870912,536870912,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074004100)
  )),(2256,(.leaf0 1074004035))])),(2592,(.branchN 1074004097 [(480,(.leaf0 1074003970)),(672,(.branch1 1074003970 672 (.branchN 1074003971 [(816,(.leaf0 1074004101)),(672,(.branch1 1074004225 912 (.branch1 1074004355 816 (.leaf0 1074004103))))]))),(912,(.leaf0 1074004162)),(2256,(.leaf0 1074004035) )])),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1 1074004162 816 (.branch1
  1074003971 672 (.branch1 1074003972 672 (.branch1 1074004353 912 (.branch1 1074004420 912 (.branch1 1075868163 672 (.branch1 1075868102 816 (.branch1 1075868161 672 (.leaf0 1075868107)))))))))) ),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074004225 672 (.branch1 1074004162 2592 (.branch1 1074003972 672 (.branch1 1074003973 672 (.leaf0
  1074004360))))))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(337,(.leaf0 1074003971) )]))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0
  1074794628))),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672 (.branch1 1074004161 912 (.branch1 1074004097 912 (.leaf0 1075065154)))) ),(144,(.leaf0 2164523074)),(439,(.leaf0 1074004096)),(434,(.leaf0 1074270336)),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097 [(720,(.leaf0 1074532545)),(1488,(.branch1 1074004160 2592 (.leaf0 1074004100) )),(2256,(.leaf0 1074004035)),(2642,(.branch1 1074004161 912 (.leaf0 1074802819)))])),(2592,(.branch1 1074003970 672 (.branch1 1074528449 912 (.branch1 1074528385 912 (.leaf0
  1075065154))))),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1 1074004162 816 (.branch1 1074003971 672 (.branch1 1075052548 672 (.branch1 1075052929 912 (.branch1 1075052998 816 (.branch1 1075052996 912 (.leaf0 1076130369)) ))))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074004225 672 (.branch1 1074003973 672 (.leaf0
  1075314950))))])) ),(1202,(.branch1 1074004034 912 (.leaf0 3238264899))),(1970,(.branch1 1074004096 816 (.leaf0 1074004160)))]))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom)
  (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branchN 1074004097
  [(720,(.leaf0 1074532545)),(1488,(.branch1 1074004160 2592 (.leaf0 1074004100))),(2256,(.leaf0 1074004035)),(2642,(.branch1 1074004161 912 (.leaf0 1074802819)))])),(2592,(.branch1 1074003970 672 (.branch1 1074528449 912 (.branch1 1074528385 912 (.leaf0 1075065154)))) ),(144,(.leaf0 2164523074)),(439,(.branch1 1074004096 2592 (.branch1 1074004162 816 (.leaf0 1074802944)))),(434,(.branch1
  1074004096 816 (.leaf0 1074536640))),(1202,(.branch1 1074004034 912 (.leaf0 3238264899))),(1970,(.leaf0 1074004096))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard2_15
