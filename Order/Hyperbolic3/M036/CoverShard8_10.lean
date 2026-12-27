module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard8_10`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard8_10
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨536870912,-3758096384,1610612736,-5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.leaf0 1074266241)),(672,(.branchN 1074003970 [(816,(.branchN 1074004097 [(2592,(.branchN 1074004034 [(1104,(.leaf0 1075052549)),(721,(.leaf0 5386801473)),(2840,(.branch1 1074004288 816 (.leaf0 1074004354)))])),(912,(.branchN 1074004034 [(1104,(.leaf0 1075052549)),(721,(.leaf0
  5386801473)),(2840,(.branch1 1074004288 816 (.leaf0 1074004354)))])),(2448,(.leaf0 1074003972) )])),(1056,(.leaf0 1074528449))])),(97,(.leaf0 1074004034)),(585,(.leaf0 1074266241))]))))) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom)))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2400,(.branch1 1074004096 816 (.leaf0 1074536640) )),(1056,(.leaf0 1074266241)),(480,(.branch1 2164523010 816 (.branch1 2164523074 2256 (.leaf0
  2164523267)))),(672,(.branch1 1074004034 912 (.branch1 3238264899 2256 (.leaf0 3238265090)))),(2208,(.leaf0 1074004096)),(97,(.leaf0 1074004034)),(1016,(.leaf0 1074004096))]) ))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2400,(.branch1 1074004096 816 (.leaf0 1074536514))),(1056,(.leaf0 1074266241)),(672,(.leaf0 1074004034)),(2208,(.leaf0
  1074004096)),(97,(.leaf0 1074004034)),(1016,(.leaf0 1074004096))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.leaf0 1074266241) ),(672,(.branch1 1074004034 2162 (.leaf0 3255042115))),(2208,(.leaf0
  1074004096)),(97,(.leaf0 1074004034))]))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard8_10
