module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard116_9`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard116_9
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨3758096384,1610612736,-4831838208,3758096384,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branchN 1074004097 [(2112,(.leaf0 1074004035)),(2592,(.branch1 1074004161 912 (.branch1 1074004227
  816 (.branch1 1074003973 816 (.branch1 1074004102 2592 (.branch1 7533232134 2592 (.leaf0 7533232645))))))),(337,(.leaf0 1074004160))])),(2784,(.branch1 1074004097 912 (.branch1 1074004162 816 (.leaf0 1074003972)) )),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.branch1 1074004225 912 (.branch1 1074004290 2592 (.branch1 1074004353 912 (.branchN 1074003972 [(816,(.leaf0
  1074004168)),(2592,(.leaf0 1074003976))]))))))),(630,(.leaf0 1074004096)),(914,(.leaf0 1074004034))]) )) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard116_9
