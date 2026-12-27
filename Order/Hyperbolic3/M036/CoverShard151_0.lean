module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard151_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard151_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨536870912,3758096384,-1610612736,2684354560,536870912,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨536870912,3758096384,-1879048192,2684354560,536870912,536870912,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523074 1776 (.leaf0 2164523200))),(720,(.leaf0 2164523136)),(2256,(.leaf0 1074266241)),(721,(.branch1 2164523136 2112 (.leaf0 2165047363)))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 1074004034 1056 (.leaf0
  1074004160))),(528,(.branchN 2164523136 [(1056,(.leaf0 2164523202)),(2784,(.leaf0 2165055555))]) ),(2256,(.branch1 1074266241 2784 (.branch1 1074266306 432 (.leaf0 1074266305)))),(721,(.branch1 1074266240 336 (.branch1 1074528259 2256 (.leaf0 1074790532))))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523074 1776 (.leaf0
  2164523200))),(1440,(.branch1 2147745858 1392 (.leaf0 3238264960))),(720,(.leaf0 2164523136) ),(2256,(.leaf0 1074266241)),(721,(.branch1 2164523136 2112 (.branch1 2165047490 2736 (.branch1 2165047489 1392 (.leaf0 2165580099)))))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 1074004034 1056 (.leaf0 1074004160))),(2976,(.branch1 2147745858 2784 (.branch1 3238264960 432
  (.branch1 3238265091 432 (.leaf0 3238265155)))) ),(528,(.branch1 2164523136 2784 (.leaf0 2165055555))),(2256,(.branch1 1074266241 2784 (.branch1 1074266306 432 (.leaf0 1074266305)))),(721,(.branchN 1074266241 [(2256,(.branch1 1074536576 336 (.leaf0 1074790596))),(3024,(.leaf0 1074266115))]))]))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969
  [(1248,(.branch1 2164523074 1776 (.leaf0 2164523200)) ),(2976,(.branch1 1074004096 1776 (.branch1 1074004034 2496 (.leaf0 1074003972)))),(720,(.branch1 2164523074 0 (.leaf0 2165055682))),(2256,(.branch1 1074266241 1392 (.branch1 1074266306 2496 (.leaf0 1074266305)))),(721,(.branch1 2164523136 2112 (.leaf0 2165047363)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1
  1074004034 1776 (.branch1 1074004160 1776 (.leaf0 1074004226) ))),(2976,(.branch1 1074004096 1776 (.leaf0 1074004035))),(720,(.branchN 2164523136 [(1776,(.leaf0 2164523202)),(1392,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 1392 (.branch1 1074266306 2496 (.branch1 1074266305 1392 (.leaf0 1075065156))))),(721,(.branchN 1074004096 [(2496,(.leaf0 1074536642) ),(2112,(.leaf0
  1074528323))]))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523074 1776 (.branch1 2164523200 1776 (.leaf0 2164523266)))),(2976,(.branch1 1074004096 1776 (.leaf0 1074004035))),(720,(.leaf0 2164523136)),(2256,(.leaf0 1074266241)),(721,(.branchN 2164523136 [(2496,(.leaf0 2165055682)),(2112,(.leaf0 2165047363) )]))]))) (.leaf (.closed ⟨1,by
  decide⟩ (.branchN 1074003969 [(1248,(.branch1 1074004034 1776 (.branch1 1074004160 1776 (.leaf0 1074004036)))),(1440,(.branch1 2147745858 1392 (.leaf0 3238264899))),(2976,(.branch1 1074004096 1776 (.leaf0 1074004035))),(720,(.branchN 2164523136 [(1776,(.leaf0 2164523202)),(1392,(.leaf0 2165055555))]) ),(2256,(.branch1 1074266241 1392 (.branch1 1074266306 2496 (.leaf0
  1074266305)))),(721,(.branchN 1074004096 [(2496,(.leaf0 1074536640)),(2112,(.leaf0 1074528323))]))])))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨536870912,3758096384,-1342177280,2684354560,536870912,536870912,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 2164523074 1056 (.branch1 2164523200 1056 (.leaf0 2164523266)))),(528,(.branchN 2164523136 [(1056,(.branch1 2164523202 432 (.leaf0 2164523140)) ),(2784,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 2784 (.branch1 1074266306 432 (.branch1 1074266305 2784
  (.leaf0 1075065156))))),(721,(.branch1 2164523136 336 (.branch1 2165047490 912 (.branch1 2165047299 2256 (.leaf0 2165571651)))))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 1074004034 1056 (.branch1 1074004160 1056 (.leaf0 1074004226) ))),(2976,(.branch1 2147745858 2784 (.branch1 3238264961 528 (.leaf0 3238265091)))),(528,(.branchN 2164523136 [(1056,(.branch1
  2164523202 432 (.branch1 2164523140 2208 (.leaf0 2164523013)))),(2784,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 2784 (.branch1 1074266306 432 (.branch1 1074266305 2784 (.leaf0 1075065156)) ))),(721,(.branch1 1074004096 336 (.branch1 1074528259 2256 (.leaf0 1074790532))))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 2164523074 1056
  (.branch1 2164523200 1056 (.leaf0 2164523266)))),(2976,(.branch1 2147745858 2784 (.branch1 3238264961 528 (.leaf0 3238265091))) ),(528,(.branchN 2164523136 [(1056,(.branch1 2164523202 432 (.leaf0 2164523140))),(2784,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 2784 (.branch1 1074266306 432 (.leaf0 1074266305)))),(721,(.branch1 2164523136 336 (.leaf0 2165047363)))]))) (.leaf (.closed ⟨2,by
  decide⟩ (.branchN 1074003969 [(672,(.leaf0 2147745858)),(2208,(.branchN 1074004034 [(1056,(.branch1 1074004160 1056 (.leaf0 1074004226) )),(2784,(.leaf0 3255042115))])),(2976,(.branch1 2147745858 2784 (.branch1 3238264961 528 (.leaf0 4312006915)))),(528,(.branchN 2164523136 [(1056,(.branch1 2164523202 432 (.leaf0 2164523140))),(2784,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 2784
  (.branch1 1074266306 432 (.leaf0 1074266305)) )),(721,(.branch1 1074004096 336 (.branch1 1074528450 912 (.leaf0 1074528323))))]))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523074 1776 (.branch1 2164523200 1776 (.leaf0 2164523266)))),(2976,(.branch1 1074004096 1776 (.branch1 1074536514 2496 (.leaf0
  1074536452)))),(720,(.branchN 2164523136 [(1776,(.branch1 2164523202 2496 (.leaf0 2164523140) )),(1392,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 1392 (.branch1 1074266306 2496 (.branch1 1074266305 1392 (.leaf0 1074266436))))),(721,(.branch1 2164523136 2112 (.leaf0 2165047363)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 1074004034 1776 (.branch1 1074004160
  1776 (.leaf0 1074004226)) )),(1440,(.branch1 2147745858 1392 (.leaf0 3238264899))),(2976,(.branch1 1074004096 1776 (.leaf0 1074536515))),(720,(.branchN 2164523136 [(1776,(.branch1 2164523202 2496 (.leaf0 2164523266))),(1392,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 1392 (.branch1 1074266306 2496 (.branch1 1074266305 1392 (.leaf0 1074266436))) )),(721,(.branchN 1074004096 [(2496,(.leaf0
  1074004162)),(2112,(.leaf0 1074528323))]))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523074 1776 (.branch1 2164523200 1776 (.leaf0 2164523266)))),(1440,(.branch1 2147745858 1392 (.leaf0 3238264899))),(2976,(.branch1 1074004097 1392 (.leaf0 1074004096)) ),(720,(.branchN 2164523136 [(1776,(.branch1 2164523202 2496 (.leaf0
  2164523140))),(1392,(.leaf0 2165055555))])),(2256,(.branchN 1074266241 [(1392,(.branchN 1074266306 [(2496,(.branch1 4329046209 1392 (.leaf0 4329046340))),(2736,(.leaf0 1074802944))])),(1296,(.leaf0 1074266304))])),(721,(.branch1 2164523136 2112 (.leaf0 2165047363)) )]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 1074004034 1056 (.branch1 1074004160 1056 (.leaf0
  1074004036)))),(2976,(.branch1 2147745858 2784 (.branch1 3238264961 528 (.leaf0 4312006915)))),(528,(.branchN 2164523136 [(1056,(.leaf0 2164523075)),(2784,(.leaf0 2165055555))])),(2256,(.branch1 1074266241 2784 (.branch1 1074266306 432 (.branch1 1074266305 2784 (.leaf0 1075065156)) ))),(2934,(.branch1 1074004096 1056 (.leaf0 1074536515))),(721,(.branchN 1074004096 [(432,(.leaf0
  1074004160)),(336,(.leaf0 1074528323))]))])))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard151_0
