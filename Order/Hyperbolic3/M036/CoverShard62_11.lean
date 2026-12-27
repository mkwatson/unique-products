module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard62_11`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard62_11
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2952790016,1610612736,-4831838208,3758096384,268435456,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branchN 1074004097 [(2112,(.leaf0 1074004035)),(2592,(.branch1 1074004161 912
  (.branch1 1074004227 816 (.branch1 1074003973 816 (.branch1 1074004102 2592 (.branch1 7533232134 2592 (.leaf0 7533232645))))) )),(337,(.leaf0 1074004160))])),(2784,(.branch1 1074004096 672 (.branch1 1074003971 2592 (.branch1 1074004097 912 (.leaf0 1074004291))))),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.branch1 1074004225 912 (.branch1 1074004290 2592 (.branch1 1074004353 912
  (.branchN 1074003972 [(2304,(.leaf0 1074004480)),(816,(.leaf0 1074004168)),(2592,(.leaf0 1074003976))])) ))))),(630,(.branch1 1074004096 672 (.branch1 1074004160 816 (.leaf0 1074802881)))),(1441,(.branch1 1074004096 816 (.leaf0 1074536577))),(914,(.leaf0 1074004034))])))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branchN 1074004097 [(2112,(.leaf0 1074004035) ),(2592,(.branch1 1074004161 912 (.branch1 1074004227 816 (.branch1 1074003973 816 (.branch1 1074004102 2592 (.leaf0 7617118470)))))),(337,(.leaf0 1074004160)),(1778,(.leaf0 1074004160))])),(2784,(.branch1 1074004096 672 (.branch1 1074004097 912 (.leaf0 1074004227)))),(672,(.branch1 1074003970 2592 (.branch1
  1074004161 2592 (.branch1 1074004225 912 (.branch1 1074004289 2592 (.branchN 1074003972 [(2304,(.leaf0 7533232576) ),(816,(.leaf0 1074004167))])))))),(630,(.branch1 1074004096 672 (.branch1 1074004160 816 (.leaf0 1074802881)))),(1441,(.branch1 1074004096 816 (.leaf0 1074536577))),(914,(.leaf0 1074004034) ),(483,(.leaf0 1074004034))])))))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split
  ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074004032 [(480,(.branchN 1074004097 [(2112,(.leaf0 1074004035)),(2592,(.branch1 1074004161 912 (.branch1 1074004227 816 (.leaf0 1074004101) ))),(337,(.leaf0 1074004160))])),(2784,(.branch1 1074004096 672 (.branch1 1074004097 912 (.leaf0 1074004227)))),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(630,(.leaf0 1074004096)),(1441,(.leaf0 1074003970)
  ),(914,(.leaf0 1074004034)),(483,(.leaf0 1074004034))])))))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(2112,(.leaf0 1074004034)),(2592,(.leaf0 1074003970)),(144,(.leaf0 2147745920) ),(1872,(.branchN 1074004096 [(816,(.branch1 1074004160 672 (.branch1 1074004225 2592 (.leaf0 1074003973)))),(480,(.leaf0 1074004161))])),(2640,(.branch1 1074004096 1488 (.leaf0 1074004035))),(1399,(.branch1 1074004096 672 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(2738,(.leaf0 1074004034)),(2793,(.leaf0
  1074004097) )]))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branchN 1074004097 [(2112,(.leaf0 1074004035)),(2592,(.leaf0 1074003971)),(337,(.leaf0 1074004160))])),(2784,(.branch1 1074004096 672 (.branch1 1074004097 912 (.leaf0 1074004227)))),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.leaf0
  1074003972))) ),(630,(.leaf0 1074004096)),(1441,(.leaf0 1074004096)),(914,(.leaf0 1074004034)),(483,(.leaf0 1074004096))])))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branchN
  1074004097 [(2112,(.leaf0 1074004035)),(2592,(.branch1 1074004161 912 (.branch1 1074004227 816 (.leaf0 1074004101)) )),(337,(.leaf0 1074004160)),(1778,(.leaf0 1074004160))])),(2784,(.branch1 1074004096 672 (.branch1 1074004097 912 (.leaf0 1074004227)))),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(630,(.branch1 1074004096 672 (.branch1 1074004160 816 (.leaf0
  1074802881)) )),(1441,(.branch1 1074004096 816 (.leaf0 1074536577))),(914,(.leaf0 1074004034)),(483,(.leaf0 1074004034))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard62_11
