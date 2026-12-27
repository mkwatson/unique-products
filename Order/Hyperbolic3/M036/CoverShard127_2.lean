module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard127_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard127_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-536870912,-3758096384,268435456,-2415919104,536870912,536870912,268435456,268435456⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(96,(.leaf0 2147745858)),(1056,(.leaf0 1074004096)),(144,(.branchN 1074004097 [(672,(.branch1 1074004096 1488 (.leaf0 1074004164))),(2448,(.leaf0 1074004160)),(337,(.leaf0 1074003971))])),(912,(.leaf0 2164523136))]))) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969
  [(96,(.leaf0 2147745858) ),(144,(.branchN 1074004097 [(672,(.branch1 1074004096 1488 (.leaf0 1074004164))),(2448,(.leaf0 1074004160)),(337,(.leaf0 1074003971))])),(912,(.leaf0 2164523136))])))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(864,(.leaf0 2164523136)),(144,(.leaf0 2164523074)),(912,(.branchN 1074004097 [(2784,(.branchN 1074004096
  [(2784,(.leaf0 4295229572)),(2256,(.leaf0 1074004164))]) ),(2448,(.leaf0 1074004160)),(1105,(.leaf0 1074003971))])),(2448,(.leaf0 1074266240)),(583,(.leaf0 1074266240))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(144,(.leaf0 2164523136)),(912,(.branchN 1074004097 [(2784,(.branchN 1074004096 [(2784,(.leaf0 4295229572)),(2256,(.leaf0 1074004164))])),(1105,(.leaf0 1074003971))])
  ),(2448,(.leaf0 1074266240))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(864,(.leaf0 2164523136)),(144,(.leaf0 2164523074)),(912,(.branchN 1074004097 [(2784,(.branchN 1074004096 [(2784,(.leaf0 4295229572)),(2256,(.leaf0 1074004164))])),(2448,(.leaf0 1074004160)),(1105,(.leaf0 1074003971))])),(2448,(.leaf0 1074266240)),(583,(.leaf0 1074266240) )]))) (.leaf
  (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(144,(.leaf0 2164523136)),(912,(.branchN 1074004097 [(2784,(.branchN 1074004096 [(2784,(.leaf0 4295229572)),(2256,(.leaf0 1074004164))])),(2448,(.leaf0 1074004160)),(1105,(.leaf0 1074003971))])),(2448,(.leaf0 1074266240))])))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(960,(.leaf0 2147745858)),(144,(.branch1
  2164523136 672 (.leaf0 2165047489) )),(912,(.branchN 1074004097 [(2784,(.branch1 1074004096 2256 (.leaf0 1074004164))),(912,(.leaf0 1074528449)),(2448,(.leaf0 1074004160))])),(1250,(.leaf0 1074266241))]))) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(960,(.leaf0 2147745858)),(864,(.leaf0 2164523136)),(144,(.leaf0 2164523074)),(912,(.branchN 2164523137
  [(2784,(.branchN 2164523136 [(2784,(.leaf0 4295229572) ),(2256,(.leaf0 2164523204))])),(2448,(.leaf0 2164523200))])),(2448,(.leaf0 1074266240)),(583,(.leaf0 1074266240))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(144,(.leaf0 2164523074)),(912,(.branchN 2164523137 [(2784,(.branchN 2164523136 [(2784,(.leaf0 4295229572)),(2256,(.leaf0 2164523204))])),(2448,(.leaf0 2164523200)
  ),(1105,(.leaf0 3238264835))])),(2448,(.leaf0 1074266240))])))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard127_2
