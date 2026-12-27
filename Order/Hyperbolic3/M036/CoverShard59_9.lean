module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard59_9`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard59_9
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2415919104,-536870912,-5368709120,-1073741824,268435456,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074003969 [(1056,(.branchN 2164523074 [(2544,(.leaf0 2164523202)),(480,(.branch1 2164523011 816 (.leaf0 2164523204))),(672,(.branch1 2164523075 912 (.branch1 2164523011 2592 (.branch1 2164523328 672 (.leaf0 2164523078)) ))),(2256,(.leaf0 2164523201))])),(2592,(.branch1 1074004096 672 (.leaf0 1074004035))),(434,(.leaf0 2164523136))]))))) (.leaf .outsideGeom))))) (.split ⟨2,by decide⟩
  (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523074 [(2544,(.leaf0 2164523202) ),(480,(.branch1 2164523011 816 (.branch1 2164523012 2592 (.branch1 2164523328 672 (.leaf0
  2164523270))))),(672,(.branch1 2164523075 912 (.branch1 2164523011 2592 (.branch1 2164523328 672 (.leaf0 2164523078))))),(2256,(.leaf0 2164523201))])),(2592,(.branch1 1074004096 672 (.leaf0 1074004035)) ),(1872,(.leaf0 1074004034)),(1202,(.leaf0 1074004097))])))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 2164523074 2256 (.leaf0
  2164523201))),(2592,(.branchN 1074004096 [(672,(.leaf0 1074004035)),(912,(.leaf0 3221487683))])),(2448,(.leaf0 1074266240)),(1202,(.leaf0 1074004097))]) ))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523074
  [(2544,(.leaf0 2164523202)),(480,(.branch1 2164523011 816 (.branch1 2164523012 2592 (.branch1 2164523328 672 (.leaf0 2164523142))))),(672,(.branch1 2164523075 912 (.branch1 2164523011 2592 (.branch1 2164523328 672 (.leaf0 2164523142)))) ),(2256,(.leaf0 2165055681))])),(2592,(.branch1 1074004096 672 (.leaf0 1074004035))),(144,(.branch1 1074270337 1056 (.leaf0 3238531264))),(1872,(.leaf0
  1074004034)),(1202,(.branch1 1074266241 912 (.branch1 1074532545 1056 (.leaf0 4312535296))))])))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 2164523074 2256 (.leaf0 2165055681) )),(2592,(.branchN 1074004096 [(672,(.leaf0 1074004035)),(912,(.leaf0 3221487683))])),(144,(.branch1 1074270337 1056 (.leaf0 3238531264))),(2448,(.leaf0
  1074266240)),(1872,(.leaf0 1074004034)),(1202,(.branch1 1074266241 912 (.branch1 1074532545 1056 (.leaf0 4312535296))))]) ))))))))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split
  ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard59_9
