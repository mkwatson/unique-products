module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard130_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard130_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2684354560,-3758096384,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 2164523074 1248 (.leaf0 2164523011)
  )),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(2208,(.leaf0 1074004161)),(1970,(.branch1 1074536640 2496 (.branch1 1074802755 1392 (.leaf0 1074802949))))])),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(481,(.leaf0 1074266114)),(1874,(.leaf0 1074266114))]) )) (.leaf .outsideGeom))))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 2164523074 1248 (.leaf0 2164523011))),(2736,(.branchN 1074004034 [(2544,(.branch1 1074004160 2496 (.leaf0 1074004226))),(1392,(.branch1 3238264899 1248 (.leaf0 3238264836))),(1248,(.branch1 1074003971 2736 (.leaf0
  1074004036)) ),(337,(.leaf0 1074003971))])),(918,(.branch1 1074004096 2496 (.branch1 1074004034 1392 (.branch1 1074004160 721 (.leaf0 1075056709))))),(481,(.leaf0 1074266114)),(1874,(.leaf0 1074266114))]))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 1074004034 [(2112,(.leaf0 1074003971) ),(2592,(.branch1
  1074004035 912 (.branch1 1074003971 480 (.leaf0 5419302981)))),(912,(.leaf0 3238264899))])),(1248,(.leaf0 2164523074)),(2784,(.branch1 1074004096 816 (.branch1 1074004034 912 (.branch1 1074003970 480 (.leaf0 5402525765))))),(914,(.leaf0 1074003970))]) )))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 2164523074 1248 (.leaf0 2164523011))),(2736,(.branchN 1074004034
  [(1776,(.leaf0 1074004161)),(2544,(.branch1 1074004160 2496 (.leaf0 1074004224))),(1392,(.branch1 3238264899 1248 (.leaf0 3238264836))),(480,(.branch1 1074003971 2496 (.branch1 1074004162 2544 (.branch1 1074004097 1392 (.branch1 1074004229 1392 (.branch1 1074004161 1392 (.leaf0 1074003973))))) )),(1248,(.branch1 1074003971 2736 (.leaf0 1074004036))),(337,(.leaf0 1074003971)),(578,(.leaf0
  1074004035)),(1202,(.leaf0 1074004161))])),(918,(.branch1 1074004034 1392 (.branch1 1074004096 2496 (.branch1 1074003970 2736 (.branch1 5402525957 2256 (.leaf0 5402525765))))) ),(481,(.leaf0 1074266114)),(1874,(.leaf0 1074266114))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split
  ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 2164523074 1248 (.leaf0 2164523011))),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(528,(.leaf0 1074004160)),(721,(.leaf0 1074532419) )])),(1874,(.leaf0 1074266241))])))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 1074004034 1248 (.leaf0
  1074003971))),(2736,(.branch1 1074004097 1392 (.leaf0 1074004096)))])))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 2164523074 1248 (.leaf0 2164523011)) ),(2736,(.branchN 1074004097 [(1392,(.branchN 1074004096 [(1248,(.leaf0 1074790657)),(2976,(.branch1
  1074003972 2496 (.leaf0 1074004225))),(528,(.leaf0 1074004164)),(1296,(.leaf0 1074004164)),(721,(.leaf0 1074794564)),(2456,(.branch1 1074004224 2496 (.branch1 1074004036 1392 (.leaf0 1074003972))))])),(529,(.leaf0 3238789123))]) ),(1874,(.leaf0 1074266114))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1200,(.branch1 2164523074 1248 (.leaf0 2164523011))),(2736,(.branch1 1074004097
  1392 (.branch1 1074004096 721 (.leaf0 1074798660))))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 1074004097 912 (.branchN 1074004096 [(2112,(.leaf0 1074790657)),(2640,(.leaf0 1074004164) ),(721,(.leaf0 1074004036))]))),(1248,(.leaf0 2164523074)),(914,(.leaf0
  1074266114))]))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 1074004097 912 (.branchN 1074004096 [(2112,(.leaf0 1074790657)),(721,(.leaf0 1074004036))]))),(1248,(.branch1 2164523074 2112 (.leaf0 2164523011)) ),(914,(.leaf0 1074266241))])))))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard130_3
