module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard104_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard104_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2684354560,536870912,5368709120,-3221225472,536870912,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.branch1 1074003970 672 (.branch1 1074004097 672
  (.branchN 1074003972 [(480,(.leaf0 1074004037)),(672,(.leaf0 1074004101))])))),(144,(.leaf0 2164785218)),(337,(.leaf0 1074003970))])))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN
  1074003972 [(480,(.branch1 1074004037 816 (.leaf0 1074004352))),(672,(.branchN 1074004101 [(2592,(.leaf0 1074004352)),(480,(.leaf0 1074004102))]))])))),(144,(.branchN 1074004034 [(816,(.leaf0 1074004162)),(912,(.leaf0 3238264899))])),(912,(.leaf0 2147745858) ),(337,(.leaf0 1074003970)),(1202,(.leaf0 1074004096)),(1256,(.leaf0 1074004096)),(339,(.leaf0 2164523074)),(2025,(.leaf0 1074003970))])))
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN 1074003972 [(480,(.leaf0 1074004037)),(672,(.branch1 1074004101 480 (.leaf0 1074004102)))])) )),(144,(.leaf0 1074004034)),(337,(.leaf0 1074003970))]))) (.leaf .outsideGeom)))) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN 1074003972 [(480,(.branch1 1074004037 816 (.leaf0 1074004352))),(672,(.branchN 1074004101 [(2304,(.leaf0 1075318790)),(2592,(.leaf0 1074004352))]))]) ))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858)),(337,(.leaf0 1074003970)),(1202,(.leaf0 1074004096)),(1256,(.leaf0 1074003970))]))))
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(480,(.leaf0
  1074004100)),(672,(.branchN 1074003972 [(480,(.leaf0 1074004037)),(672,(.branch1 1074004101 1056 (.leaf0 6509822086)))]))]))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858)),(337,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN
  1074003972 [(480,(.leaf0 1074004165)),(672,(.branchN 1074004101 [(2304,(.leaf0 1075318790)),(2592,(.leaf0 1074004352))]))])))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858)),(337,(.leaf0 1074003970)),(1202,(.leaf0 1074004096)),(1970,(.leaf0 1074004097) )]))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0
  1074004096)),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.branch1 1074004100 2592 (.leaf0 1074004288))))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858)),(1202,(.leaf0 1074004096))]))) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) (.leaf
  .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard104_0
