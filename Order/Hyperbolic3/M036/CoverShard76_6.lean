module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard76_6`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard76_6
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1610612736,-2684354560,-536870912,-3758096384,536870912,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨1342177280,-2684354560,-536870912,-3758096384,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(96,(.branch1 1074004034 2112 (.leaf0 3255042240))),(288,(.branch1 1074004096 816 (.branch1 1074003970 672 (.leaf0 1074790596)))),(1056,(.branch1 1074004096 2112 (.branch1 1074004035 2112 (.leaf0 1074004224)))),(480,(.branch1 2164523010 816 (.branch1 2164523139 912 (.branch1
  2164523011 816 (.leaf0 2164523269)) ))),(672,(.branchN 1074266178 [(2112,(.leaf0 1074266304)),(816,(.leaf0 1074266304))])),(97,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(720,(.leaf0 3238265024))]))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(48,(.branch1 1074004096 2496 (.branch1 1074528258 624 (.leaf0 1074790596))) ),(816,(.branch1 1074004034 1248 (.leaf0
  3255042240))),(1776,(.branch1 1074004096 1248 (.branch1 1074004035 1248 (.leaf0 1074004100)))),(2736,(.branchN 2164523010 [(0,(.leaf0 2164523075)),(2496,(.branchN 2164523139 [(1392,(.branch1 2164523011 2496 (.leaf0 2164523269))),(2256,(.leaf0 2164523076))]))])),(624,(.branchN 1074266114 [(2496,(.branch1 1074266178 2496 (.leaf0 1074266368) )),(1776,(.branch1 1074266178 1248 (.leaf0
  1074266308)))])),(97,(.branch1 1074004034 2928 (.leaf0 3238265024)))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(96,(.branch1 1074004034 2112 (.leaf0 3255042240))),(288,(.branch1 1074004096 816 (.branch1 1074003970 672 (.leaf0 1074790596))) ),(1056,(.branch1 1074004096 2112 (.branch1 1074004035 2112 (.leaf0 1074004100)))),(480,(.branch1 2164523010 816
  (.branch1 2164523011 816 (.branch1 2164523139 912 (.leaf0 2164523332))))),(672,(.branchN 1074266178 [(2112,(.branch1 1074266304 2112 (.branch1 1074266368 816 (.leaf0 1074266436)))),(816,(.leaf0 1074266304))]) ),(97,(.branchN 1074004034 [(912,(.leaf0 3255042179)),(720,(.leaf0 3238265024))]))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(816,(.branch1 1074004096 1392 (.leaf0
  3221487809))),(1776,(.branch1 1074266241 1008 (.leaf0 3238526979))),(2736,(.branch1 2164523010 2496 (.branch1 2164523139 1392 (.branch1 2164523011 2496 (.leaf0 2164523269)))) ),(624,(.branchN 1074266240 [(1296,(.branch1 1074266114 2496 (.branch1 1074266308 1392 (.branch1 1074266433 624 (.leaf0 1074266496))))),(1105,(.branch1 1074266305 624 (.leaf0 1074266368)))])),(97,(.branch1 1074004034 2928
  (.leaf0 3238265024)))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branch1 1074004096 816 (.branch1 1074003970 672 (.leaf0 1074790596)) )),(1056,(.branchN 1074004096 [(2112,(.branch1 1074004035 2112 (.leaf0 1074004100))),(816,(.leaf0 1074536640))])),(2592,(.leaf0 1074004096)),(480,(.branch1 2164523010 816 (.branch1 2164523139 912
  (.leaf0 2164523011)))),(672,(.branchN 1074266178 [(2112,(.branch1 1074266304 2112 (.leaf0 1074266368))),(816,(.leaf0 1074266304) )])),(97,(.branch1 1074004034 720 (.leaf0 3238265024)))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branch1 1074004096 816 (.branch1 1074003970 672 (.leaf0 1074790596)))),(1056,(.branch1 1074004096 2112
  (.branch1 1074004035 2112 (.leaf0 1074004100)))),(480,(.branch1 2164523010 816 (.branch1 2164523139 912 (.branch1 2164523011 816 (.leaf0 2164523269) )))),(672,(.branchN 1074266178 [(2112,(.branch1 1074266304 2112 (.leaf0 1074266368))),(816,(.leaf0 1074266304))])),(97,(.branch1 1074004034 720 (.leaf0 3238264835)))]))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074003969 [(1056,(.branch1 1074266240 2112 (.leaf0 1074266179) )),(480,(.branch1 2164523010 816 (.branch1 2164523139 912 (.leaf0 2164523011)))),(672,(.branchN 1074266178 [(2112,(.leaf0 1074266243)),(816,(.leaf0 3255304384))])),(97,(.branch1 1074004034 720 (.leaf0 3238264835)))]))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨1879048192,-2684354560,-536870912,-3758096384,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(48,(.branch1 1074004096 2496 (.leaf0 1074004160)) ),(816,(.branch1 1074004034 1248 (.leaf0 3255042240))),(1776,(.branch1 1074004096 1248 (.branch1 1074004035 1248 (.leaf0 1074004224)))),(2736,(.branch1 2164523010 2496 (.branch1 2164523139 1392 (.leaf0
  2164523011)))),(624,(.branchN 1074266178 [(2496,(.leaf0 1074266304)),(1248,(.leaf0 1074266304))])),(97,(.branchN 1074004034 [(1392,(.leaf0 3255042115) ),(2928,(.leaf0 3238264835))]))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(816,(.branch1 1074004034 1248 (.leaf0 3255042240))),(1776,(.branch1 1074004096 1248 (.branch1 1074004035 1248 (.leaf0 1074004100)))),(2736,(.leaf0
  2164523010)),(624,(.leaf0 1074266178)),(97,(.branchN 1074004034 [(1392,(.leaf0 3255042179)),(2928,(.leaf0 3238265024) )]))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(816,(.branch1 1074003970 2496 (.leaf0 3255042114))),(1776,(.branch1 1074266240 1248 (.branch1 1074266179 1248 (.leaf0 1074266244)))),(2736,(.branch1 2164523010 2496 (.branch1 2164523011 2496
  (.branch1 2164523139 1392 (.leaf0 2164523332))))),(624,(.branchN 1074266178 [(2496,(.leaf0 1074266304) ),(1248,(.leaf0 1074266243))])),(97,(.branchN 1074004034 [(1392,(.leaf0 3255042179)),(2928,(.leaf0 3238264835))]))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(816,(.branch1 1074003970 2496 (.leaf0 3255042114))),(1776,(.branch1 1074266240 1248 (.leaf0 1074266179))),(2736,(.branch1
  2164523010 2496 (.branch1 2164523139 1392 (.leaf0 2164523011)) )),(624,(.branch1 1074266240 1296 (.leaf0 1074266115))),(97,(.branch1 1074004034 2928 (.leaf0 3238264835)))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branch1 1074004034 912 (.branch1 1074004096 816 (.branch1 1074004227 912 (.leaf0 5385748741))))),(1056,(.branch1
  1074004096 2112 (.leaf0 1074004035)) ),(480,(.branch1 2164523010 816 (.branch1 2164523139 912 (.leaf0 2164523011)))),(672,(.branch1 1074266178 816 (.leaf0 3255304384))),(97,(.branch1 1074004034 720 (.leaf0 3238264835)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(48,(.branch1 1074004034 1392 (.leaf0 1074004096))),(1776,(.branch1 1074004096 1248 (.leaf0 1074004035)) ),(2736,(.leaf0
  2164523010)),(624,(.leaf0 1074266178)),(97,(.branch1 1074004034 2928 (.leaf0 3238265024)))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 1074004096 2112 (.leaf0 1074004035))),(480,(.branch1 2164523010 816 (.branch1 2164523139 912 (.leaf0 2164523011)))),(672,(.branchN 1074266178 [(2112,(.leaf0 1074266179)),(816,(.leaf0 3255304384)
  )])),(97,(.branch1 1074004034 720 (.leaf0 3238264835)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1776,(.branch1 1074266240 1248 (.leaf0 1074266179))),(2736,(.leaf0 2164523010)),(624,(.leaf0 1074266178)),(97,(.branch1 1074004034 2928 (.leaf0 3238264835)))])))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard76_6
