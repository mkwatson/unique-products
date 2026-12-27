module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard157_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard157_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,2684354560,-3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.leaf0 1074266241)))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branchN 1074266114
  [(816,(.leaf0 1074266243)),(2256,(.branch1 1074266178 480 (.branchN 1074266115 [(816,(.leaf0 1074266373)),(1202,(.leaf0 1074266432))])))])) )) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(2256,(.leaf0 1074266241)),(2982,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266241 530 (.leaf0 1074266179)) ))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(528,(.branch1
  1074003970 2640 (.leaf0 1074004096))),(2256,(.branch1 1074266241 1488 (.leaf0 3255304384))),(2982,(.leaf0 1074004096))])))) (.leaf .outsideGeom))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard157_0
