module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard34_10`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard34_10
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨3758096384,3221225472,-536870912,3758096384,536870912,1073741824,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.branch1 1074004096 3024 (.leaf0 1074003971))),(432,(.leaf0 2164523074)),(1200,(.branchN 1074004097 [(1248,(.branch1 1074004096 2496 (.branchN 1074004160 [(2736,(.branch1 1074004101 1248 (.leaf0 1074004294))),(1392,(.leaf0
  1074004165))]))),(337,(.leaf0 1074004160))]) ),(2736,(.branchN 1074004097 [(1392,(.branch1 1074004162 1248 (.leaf0 1074003972))),(720,(.leaf0 3221487747))])),(1392,(.branch1 1074004034 193 (.leaf0 3255042240))),(481,(.leaf0 1074003970)),(2306,(.leaf0 2147745920)),(146,(.leaf0 1074004034)),(914,(.branchN 1074004034 [(2496,(.leaf0 1074003971)),(1392,(.leaf0 3238264963))]) ),(681,(.leaf0
  2147745794))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074004032 [(1152,(.leaf0 1074003970)),(432,(.leaf0 1074004096)),(2400,(.leaf0 2164523074)),(2784,(.leaf0 2147745858)),(144,(.branchN 1074004097 [(672,(.leaf0 3238264899)),(2208,(.branch1 1074004096 432 (.branch1 1074004160 912 (.leaf0 1074004101))))])),(912,(.branchN 1074004097 [(2784,(.branch1 1074004162 2208 (.leaf0 1074003972)
  )),(672,(.leaf0 3238264899)),(528,(.branch1 3221487683 289 (.leaf0 4345561344)))])),(439,(.leaf0 1074003970)),(2354,(.leaf0 1074004096)),(482,(.leaf0 1074004034)),(1250,(.branchN 1074004034 [(432,(.leaf0 1074003971)),(2784,(.leaf0 3238264963))])),(5823,(.leaf0 2147745794) )])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf
  (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096)),(432,(.leaf0 2164523074)),(1200,(.branch1 1074004097 1248 (.leaf0 1074004160))),(2736,(.branchN 1074004097 [(1392,(.branch1 1074004161 1248 (.leaf0 1074004224))),(720,(.leaf0 3221487683))])),(1392,(.leaf0 1074004034) ),(481,(.leaf0 1074003970)),(2306,(.leaf0 2147745920)),(914,(.branchN 1074004034 [(2496,(.leaf0
  1074003971)),(1392,(.leaf0 3238264963))]))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096)),(432,(.leaf0 2164523074)),(1200,(.branch1 1074004097 1248 (.branch1 1074004160 2736 (.leaf0 1074794628)))),(2736,(.branchN 1074004097 [(1392,(.branch1 1074004162 1248 (.leaf0 1074003972) )),(720,(.leaf0 3221487683))])),(1392,(.leaf0 1074004034)),(481,(.leaf0
  1074004096)),(2306,(.leaf0 1074004096)),(146,(.leaf0 1074270274)),(914,(.branchN 1074004034 [(2496,(.leaf0 1074004160)),(1392,(.leaf0 3238264963))]))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branchN 1074004096 [(2496,(.branch1 1074004160
  2736 (.leaf0 1074004225) )),(1392,(.leaf0 1074004035))])),(1440,(.branch1 1074004097 720 (.leaf0 3221487683))),(720,(.leaf0 2147745858)),(337,(.branch1 1074004096 2736 (.leaf0 1074004161))),(721,(.branch1 1074004034 2496 (.leaf0 1074004162))),(578,(.leaf0 1074270210)),(1298,(.leaf0 2164523074) )]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074004032 [(1152,(.leaf0 1074003970)),(432,(.leaf0
  1074004096)),(2400,(.leaf0 2164523074)),(2784,(.leaf0 2147745858)),(144,(.branchN 1074004097 [(672,(.leaf0 3238264899)),(2208,(.branch1 1074004096 432 (.branch1 1074004160 912 (.leaf0 1074004101))))])),(912,(.branchN 1074004097 [(2784,(.branch1 1074004162 2208 (.leaf0 1074003972)) ),(672,(.leaf0 3238793283)),(528,(.leaf0 3221487747))])),(439,(.leaf0 1074003970)),(2354,(.leaf0
  1074004096)),(482,(.leaf0 1074004034)),(1250,(.branchN 1074004034 [(432,(.leaf0 1074003971)),(2784,(.leaf0 3238264963))]))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096) ),(1200,(.branch1 1074004097 1248 (.leaf0 1074004160))),(2736,(.branchN 1074004097
  [(1392,(.branch1 1074004161 1248 (.leaf0 1074004224))),(720,(.leaf0 3221487747))])),(1392,(.leaf0 1074004034)),(481,(.leaf0 1074003970))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074004032 [(2496,(.leaf0 1074004096)),(432,(.leaf0 2164523074)),(1200,(.branch1 1074004097 1248 (.leaf0 1074004160) )),(2736,(.branchN 1074004097 [(1392,(.branch1 1074004162 1248 (.leaf0 1074003972))),(720,(.leaf0
  3221487747))])),(1392,(.leaf0 1074004034)),(481,(.leaf0 1074004096)),(914,(.branch1 1074004034 2496 (.leaf0 1074004160)))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard34_10
