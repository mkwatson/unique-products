module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard7_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard7_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2952790016,-1610612736,4831838208,-3758096384,268435456,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.leaf0
  1074004096)),(144,(.branch1 1074266241 912 (.leaf0 1074536641))),(1872,(.branch1 1074003970 816 (.branchN 1074003971 [(480,(.leaf0 4345561156)),(672,(.branch1 1074004224 2592 (.branch1 1074004164 2592 (.leaf0 1074004352)) ))]))),(2640,(.branch1 1074003970 1488 (.leaf0 1074004161))),(1399,(.branchN 1074003970 [(480,(.leaf0 3255042179)),(672,(.branch1 1074004035 2592 (.leaf0
  1074004224)))])),(1778,(.leaf0 1074004096)),(2738,(.leaf0 1074004097)),(339,(.leaf0 2164523136) )]))))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(2592,(.leaf0 1074004096)),(144,(.leaf0 1074266241)),(1872,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074004224 2592 (.branch1 1074004164 2592 (.leaf0 1074004352))))) ),(2640,(.branch1 1074003970 1488 (.leaf0 1074004161))),(1399,(.branch1 1074003970 672 (.branch1 1074004160 2592 (.branch1 1074004035 2592 (.leaf0 1074004288))))),(1778,(.leaf0 1074004096)),(2738,(.leaf0
  1074004097))]))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.leaf0 1074004096) ),(144,(.leaf0 1074266241)),(1872,(.branchN 1074003970 [(816,(.branch1 1074003971 672 (.branch1 1074004036 2592 (.leaf0 1074004288)))),(480,(.leaf0 1074004035))])),(2640,(.branch1 1074003970 1488 (.leaf0
  1074004161))),(1399,(.branch1 1074003970 672 (.branch1 1074004035 2592 (.leaf0 1074004224)))),(1778,(.leaf0 1074004096) ),(2738,(.leaf0 1074004097)),(2793,(.leaf0 1074004097))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(144,(.branch1 1074266241 912 (.leaf0 1074536641)) ),(1872,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074004036 2592 (.leaf0 1074004288))))),(1399,(.branch1 1074003970 672 (.branch1 1074004035 2592 (.leaf0
  1074004224)))),(1778,(.leaf0 1074004096)),(2738,(.leaf0 1074004097))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by
  decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(144,(.branch1 1074266241 912 (.leaf0 1074536641))),(1872,(.branch1 1074003970 816 (.branchN 1074003971 [(480,(.leaf0 4345561156)),(672,(.branch1 1074004224
  2592 (.branch1 1074004164 2592 (.leaf0 1074004352))) )]))),(1399,(.branchN 1074003970 [(480,(.leaf0 3255042179)),(672,(.branch1 1074004160 2592 (.branch1 1074004035 2592 (.leaf0 1074004288))))])),(1778,(.leaf0 1074004096)),(2738,(.leaf0 1074004097)),(339,(.leaf0 2164523136))]))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096) ),(144,(.branch1
  1074266241 912 (.leaf0 1074536641))),(1872,(.branch1 1074003970 816 (.branchN 1074003971 [(480,(.leaf0 4345561156)),(672,(.branch1 1074004224 2592 (.branch1 1074004164 2592 (.leaf0 1074004352))))]))),(1399,(.branchN 1074003970 [(480,(.leaf0 3255042179)),(672,(.branch1 1074004160 2592 (.branch1 1074004035 2592 (.leaf0 1074004288))) )])),(1778,(.leaf0 1074004096)),(2738,(.leaf0
  1074004097)),(339,(.leaf0 2164523136))]))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816
  (.branch1 1074003972 672 (.branch1 1074004229 2592 (.leaf0 1074004354)) )))),(1399,(.branch1 1074003970 672 (.branch1 1074004035 2592 (.leaf0 1074004224)))),(2738,(.leaf0 2147745921))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard7_0
