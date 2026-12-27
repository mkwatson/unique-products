module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard116_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard116_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨4026531840,536870912,-4831838208,2684354560,268435456,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.branch1 1074004097 912 (.leaf0 1074536641) )),(480,(.leaf0 1074003970)),(1248,(.leaf0 1074004097)),(1488,(.leaf0 1074004096)),(1441,(.leaf0
  1074003970)),(338,(.leaf0 1074004097))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.branch1 1074004097 912 (.leaf0 1074536641))),(480,(.branchN 1074003970 [(2640,(.leaf0 1074004161)),(1778,(.leaf0 1074003971))]) ),(1248,(.leaf0 1074004097)),(1488,(.leaf0 1074004096)),(1441,(.leaf0 1074003970)),(338,(.leaf0 1074004097))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.branch1 1074004097 912 (.leaf0 1074536641)
  )),(480,(.branchN 1074004034 [(912,(.branchN 1074003970 [(1872,(.leaf0 1074004224)),(1399,(.leaf0 1074004224)),(2738,(.leaf0 4328783940))])),(1488,(.leaf0 1074004160))])),(1248,(.leaf0 1074004097)),(1488,(.leaf0 1074004096)),(1441,(.leaf0 1074003970)),(338,(.leaf0 1074004097)),(5817,(.leaf0 1074004096) )])))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004097)),(480,(.branchN 1074003970 [(1872,(.leaf0 1074004160)),(1399,(.leaf0 1074004160)),(2738,(.leaf0 3255566403))])),(1248,(.leaf0 1074004097)),(2784,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(5817,(.leaf0 1074004096))]) )) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard116_3
