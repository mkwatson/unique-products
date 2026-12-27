module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard105_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard105_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,3221225472,-3221225472,6442450944,536870912,1073741824,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-1610612736,2684354560,-3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180 [(480,(.leaf0 1074266245)),(672,(.leaf0 1074266309))])))))) (.leaf .outsideGeom)) (.split ⟨3,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180 [(480,(.leaf0 1074266245)),(672,(.leaf0 1074266309))])) )))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180 [(480,(.leaf0 1074266245)),(672,(.leaf0 1074266309))])))))))) (.leaf
  .outsideGeom))) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branch1 1074266114 816 (.leaf0 1074266245))) )))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1
  1074266240 480 (.branch1 1074266114 816 (.leaf0 1074266245))))))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branch1 1074266114 816 (.leaf0 1074266245)))) ))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180
  [(480,(.leaf0 1074266245)),(672,(.leaf0 1074266117))])))))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266114 [(1344,(.leaf0 1074266181)),(816,(.branch1 1074266245 480 (.leaf0 1074266182))),(2256,(.leaf0 1074266117))]) )))))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1
  1074266178 480 (.branch1 1074266240 480 (.branchN 1074266114 [(1344,(.leaf0 1074266181)),(816,(.branch1 1074266245 480 (.leaf0 1074266182))),(2256,(.leaf0 1074266117))])))))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180 [(480,(.leaf0 1074266245) ),(672,(.leaf0 1074266309))]))))))))) (.split ⟨1,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969
  2256 (.branch1 1074266114 816 (.leaf0 1074266243) )))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branch1 1074266241 720 (.leaf0 1074266117))))))) (.leaf
  .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branchN 1074266240 [(480,(.branch1 1074266178 480 (.branchN 1074266241 [(720,(.leaf0 1074266117) ),(529,(.leaf0 1074266432))]))),(672,(.leaf0 1074266243))])))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branchN 1074266240
  [(480,(.branch1 1074266178 480 (.branchN 1074266114 [(1344,(.leaf0 1074266181)),(816,(.branch1 1074266245 480 (.leaf0 1074266438))),(2256,(.leaf0 1074266117))])) ),(672,(.leaf0 1074266243))]))))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branchN 1074266240 [(480,(.branch1 1074266178 480 (.branchN 1074266114 [(1344,(.leaf0 1074266181)),(816,(.branch1
  1074266245 480 (.leaf0 1074266438))),(2256,(.leaf0 1074266117))]))),(672,(.leaf0 1074266243))])) )) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branchN 1074266240 [(480,(.branch1 1074266178 480 (.branchN 1074266114 [(1344,(.leaf0 1074266181)),(816,(.branch1 1074266245 480 (.leaf0 1074266438))),(2256,(.leaf0 1074266117))]))),(672,(.leaf0
  1074266243))])),(1105,(.leaf0 2164523074))]))))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-1610612736,3758096384,-3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩
  (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branch1 1074266241 720 (.leaf0 1074266117)))))))
  (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180 [(480,(.leaf0 1074266245)),(672,(.leaf0 1074266117)),(914,(.leaf0 1074266434))]) ))))) (.leaf
  .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266178 480 (.branch1 1074266240 480 (.branchN 1074266180 [(480,(.leaf0 1074266245)),(672,(.leaf0 1074266117)),(673,(.leaf0 1074266432)),(914,(.leaf0 1074266434))])))) )) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branchN 1074266240 [(480,(.branch1 1074266178 480 (.branchN 1074266241 [(720,(.leaf0 1074266117)),(530,(.leaf0 1074266433))]))),(672,(.leaf0 1074266243))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2256,(.branchN 1074266240 [(480,(.branch1 1074266178 480 (.branchN 1074266241 [(720,(.leaf0 1074266117)),(530,(.leaf0 1075052865))])
  )),(672,(.leaf0 1074266243))])),(1105,(.leaf0 2164523074))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branchN 1074266240 [(480,(.branch1 1074266178 480 (.branchN 1074266241 [(720,(.branch1 1074266117 816 (.leaf0 1074266374))),(2642,(.leaf0 1074266373)),(530,(.leaf0 1074266433))]))),(672,(.leaf0 1074266243) )])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074266178 480 (.branchN 1074266240 [(480,(.branchN 1074266241 [(720,(.leaf0 1074266117)),(1488,(.leaf0 1074266432)),(530,(.leaf0 1075052613))])),(672,(.leaf0 1074266308))]))),(1105,(.leaf0 2164523074))]) )))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))
  (.leaf .outsideGeom))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard105_0
