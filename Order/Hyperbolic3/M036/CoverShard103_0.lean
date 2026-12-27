module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard103_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard103_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,-3221225472,-3221225472,-6442450944,536870912,1073741824,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-1610612736,-3758096384,-3221225472,-6442450944,536870912,536870912,1073741824,2147483648⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0
  1074004096)),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branch1 1074004161 480 (.leaf0 1074004290)))) )])))))))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032
  2256 (.branch1 1074004097 480 (.branch1 1074003970 480 (.branch1 1074004225 480 (.leaf0 1074004290)))))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 2147745921 480 (.branch1 2147745794 480 (.branchN 2147745920 [(1344,(.leaf0 2147746113) ),(816,(.branch1 2147746114
  480 (.leaf0 2147746177))),(2256,(.branch1 2147746112 816 (.leaf0 2147746179)))]))))))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 480 (.branch1 1074003970 480 (.branchN 1074004225 [(480,(.leaf0 1074004290)),(672,(.leaf0 1074004288)),(914,(.leaf0 1074004101))]) ))))))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(528,(.leaf0 1074004096) ),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004161
  [(480,(.leaf0 1074004290)),(672,(.leaf0 1074004292))]))))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(1344,(.leaf0 1074004289)),(816,(.branch1 1074004290 480 (.leaf0 1074004353))),(2256,(.branch1 1074004288 816 (.leaf0 1074004355)) )])),(672,(.leaf0
  1074004227))]))),(1105,(.leaf0 1074270337))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(528,(.leaf0 1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004225 [(480,(.branch1 1074004290 1488 (.leaf0 1074004355))),(672,(.leaf0 1074004288) ),(914,(.leaf0 1074004101))])),(672,(.leaf0
  1074004227))]))),(1105,(.leaf0 1074270337))])))))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-1610612736,-2684354560,-3221225472,-6442450944,536870912,536870912,1073741824,2147483648⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074004032)))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074003970 480 (.branch1 1074004097 480
  (.branchN 1074004096 [(816,(.leaf0 1074004290) ),(2256,(.leaf0 1074004288))])))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034))])))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032
  2256 (.branchN 1074003970 [(480,(.branch1 1074004097 480 (.branchN 1074004096 [(816,(.leaf0 1074004290) ),(2256,(.leaf0 1074004288))]))),(672,(.leaf0 1074536642))])))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004161 [(480,(.leaf0
  1074004290)),(672,(.leaf0 1074004292))]))) ))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004161 [(480,(.leaf0 1074004290)),(672,(.leaf0 1074004292))]))))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0
  1074004096)),(912,(.leaf0 1074004034)),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004034 [(720,(.leaf0 1074004288) ),(530,(.leaf0 5368971585))]))))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004161 [(480,(.leaf0
  1074004290)),(672,(.leaf0 1074004292)),(914,(.leaf0 1074004101))])) ))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2256,(.branch1 2147745794 480 (.branch1 2147745921 480 (.branch1 2147745985 480 (.leaf0 2147746114)))))])))) (.split ⟨3,by decide⟩ (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858) ),(2256,(.branch1 2147745794 480 (.branch1 2147745921 480 (.branch1 2147745858 720 (.leaf0 2147746112)))))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2256,(.branch1 2147745794 480 (.branch1 2147745921 480 (.branchN 2147745920 [(1344,(.branch1
  2147746112 2256 (.leaf0 2147746113))),(816,(.branch1 2147746114 480 (.leaf0 2147746177))),(2256,(.leaf0 2147746116) )]))))])))))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0
  2147745858)),(528,(.leaf0 1074004096)),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branch1 1074004161 480 (.leaf0 1074004290)) )))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 480 (.branch1 1074003970 480 (.branchN 1074004096
  [(816,(.leaf0 1074004290)),(2256,(.leaf0 1074004288))])))))) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096) ),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0 1074004161))),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004161 [(480,(.leaf0 1074004290)),(672,(.leaf0
  1074004292))]))))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2256 (.branch1 1074004097 480 (.branch1 1074003970 480 (.branchN 1074004225 [(480,(.leaf0 1074004290)),(672,(.leaf0 1074004291) )])))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0
  1074004096)),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004290)),(2256,(.leaf0 1074004288))])),(672,(.leaf0 1074004227))])) )]))) (.leaf .outsideGeom))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2640,(.leaf0 1074003970)),(528,(.branch1 1074004096 2640 (.leaf0
  1074004161))),(2256,(.branch1 1074003970 480 (.branch1 1074004097 480 (.branchN 1074004161 [(480,(.leaf0 1074004290)),(672,(.leaf0 1074004292)),(914,(.leaf0 5436080261))])) ))]))))))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(2256,(.branch1 2147745921 480 (.branch1 3238264834 480 (.branchN 3238265089 [(480,(.leaf0 3238265154)),(672,(.leaf0 3238265155))])) ))]))) (.leaf .outsideGeom)))) (.leaf .outsideGeom))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard103_0
