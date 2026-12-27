module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard104_6`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard104_6
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2684354560,1610612736,5368709120,-3221225472,536870912,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branch1 1074003972 672 (.leaf0 1074004101))))),(912,(.leaf0 2147745858))])))) (.leaf .outsideGeom)) (.split
  ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034))]) ))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032)))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.leaf0 1074004100)))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.branch1 1074004100 2592 (.leaf0 1074004288)) ))),(144,(.leaf0
  2164523074)),(912,(.leaf0 2147745858)),(1202,(.leaf0 1074004096))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.leaf0 1074004100)))),(144,(.leaf0 2164523074))]))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(2592,(.branchN 1074004097 [(480,(.leaf0 1074004099) ),(672,(.branch1 1074003971 672 (.branch1 1074004100 2592 (.leaf0 1074004288))))])),(144,(.leaf0 2164523074)),(1202,(.leaf0 1074004034))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.branch1 1074003972 816 (.branch1 1074004100 2592 (.leaf0 1074004352))))) ),(144,(.leaf0
  2164523074)),(1202,(.leaf0 1074004034))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.leaf0 1074004100)))),(912,(.leaf0 1074004034))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(816,(.leaf0 1074004096) ),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.leaf0 1074004100)))),(144,(.leaf0 2164523074)),(912,(.leaf0 1074004034)),(1202,(.leaf0 1074004096))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2592 (.branch1 1074004097 672 (.branch1 1074003971 672 (.leaf0 1074004100)))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(816,(.leaf0 1074004096) ),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.branch1 1074003972 816 (.branch1 1074004100 2592 (.leaf0 1074004356)))))),(144,(.leaf0 2164523074)),(912,(.leaf0 1074004034)),(1202,(.leaf0 1074004096))]))))))) (.split ⟨1,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.leaf0 1074004100) ))),(144,(.leaf0 2164523074)),(1202,(.leaf0 1074004034))])))) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split
  ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074004097 672 (.branch1 1074003971 672 (.branch1 1074003972 816 (.branch1 1074004100 2592 (.leaf0 1074004356))) ))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858)),(1202,(.leaf0 1074004096))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858) )]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858)),(1202,(.leaf0 1074004096))])))) (.split ⟨3,by
  decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.branch1 1074004097 672 (.leaf0 1074003971))),(144,(.leaf0 2164523074)),(912,(.leaf0 2147745858) ),(1202,(.branch1 1074004096 2592 (.leaf0 1074532418)))])))))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard104_6
