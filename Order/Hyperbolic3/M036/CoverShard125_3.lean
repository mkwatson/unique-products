module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard125_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard125_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1610612736,3221225472,3221225472,6442450944,536870912,1073741824,1073741824,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 2147745858))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))
  (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))]) ))) (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(1056,(.leaf0 2147745858)),(672,(.leaf0 1074004097)),(2208,(.leaf0 1074003970)),(912,(.leaf0 2147745858))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0
  2147745858))]) )) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))]))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))))
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858) )]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858))]))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 1074004034))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034))]))) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032)))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(672,(.branch1 1074004096 816 (.leaf0 1074536577))),(2208,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.leaf
  .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 1074004034))]))) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032)))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032))) (.leaf .outsideGeom))) (.leaf
  .outsideGeom))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(96,(.leaf0 2164523010)),(1056,(.branch1 2147745858 144 (.leaf0 3238265024))),(672,(.branchN 1074004097
  [(1394,(.leaf0 3238265025) ),(2162,(.branch1 1074004096 816 (.leaf0 1074004227)))])),(912,(.leaf0 1074004034)),(97,(.leaf0 1074004097))]))) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032)))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 2147745858 144 (.leaf0 2147745984))),(672,(.branchN 1074004097 [(2112,(.leaf0 1074003971)),(2162,(.leaf0 1074536641))]) ),(97,(.leaf0
  1074004097))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1056,(.branch1 2147745858 144 (.leaf0 2147745984))),(672,(.leaf0 1074004097))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))
  (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032) )) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard125_3
