module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard59_8`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard59_8
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2684354560,-536870912,-5368709120,-3221225472,536870912,536870912,1073741824,1073741824⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split
  ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.leaf0 1074003970)),(1056,(.branchN 2164523136 [(816,(.branch1 2164523200 1488 (.leaf0 2165309698))),(528,(.leaf0 2165047299)),(1488,(.leaf0 2164523200)),(1490,(.branch1 2164523200 816 (.leaf0 2165309633)))])),(2592,(.branch1 1074004096 1488 (.leaf0 1074528448))),(1350,(.branch1 1074003970 2592 (.leaf0 3238265024)
  )),(439,(.leaf0 1074003970)),(434,(.leaf0 1074004096)),(1970,(.leaf0 1074266114)),(2552,(.leaf0 1074266114))]))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523136 [(816,(.branch1 2164523202 1488 (.leaf0 2165309698))),(672,(.branch1 3255042240 816 (.leaf0 3255042306))),(1488,(.leaf0 2164523202) ),(1490,(.leaf0
  2164523201))])),(2592,(.branchN 1074004096 [(672,(.branch1 1074004035 912 (.leaf0 1074004100))),(1488,(.leaf0 1074528448))])),(439,(.leaf0 1074003970)),(434,(.leaf0 2164523136))])))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523136
  [(816,(.leaf0 2164523200) ),(528,(.leaf0 2165047299)),(1488,(.leaf0 2164523202)),(1490,(.branch1 2164523200 816 (.branch1 2165309698 1488 (.leaf0 2165309445))))])),(2592,(.leaf0 1074004096)),(439,(.leaf0 1074003970)),(434,(.leaf0 2164523136))]))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523136
  [(816,(.branch1 2164523200 1488 (.leaf0 2165309698) )),(2160,(.leaf0 3238793409)),(528,(.leaf0 2165047299)),(1488,(.branch1 2164523200 816 (.leaf0 2164523264))),(2256,(.branch1 2164523201 912 (.leaf0 2165313793))),(1303,(.leaf0 2164523200)),(1490,(.leaf0 2164523011))])),(2592,(.branch1 1074004096 1488 (.leaf0 1074528448)) ),(144,(.leaf0 1074270337)),(1350,(.branch1 1074003970 2592 (.leaf0
  3238265024))),(439,(.leaf0 1074003970)),(434,(.leaf0 1074004096)),(1202,(.branch1 1074004097 912 (.leaf0 1074532545))),(1970,(.leaf0 1074266114)),(2552,(.leaf0 1074266114))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523136 [(816,(.leaf0 2164523200)),(528,(.leaf0 2165047299) ),(1488,(.leaf0 2164523200)),(1490,(.leaf0 2164523011))])),(2592,(.leaf0
  1074004096)),(439,(.leaf0 1074003970)),(434,(.leaf0 1074004096))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523136 [(816,(.leaf0 2164523202)),(672,(.branch1 3255042240 816 (.leaf0 3255042306))),(1488,(.leaf0 2164523200)),(1490,(.leaf0 2164523011) )])),(2592,(.branch1 1074004096 672 (.branch1 1074004035 912 (.leaf0 1074004100)))),(439,(.leaf0
  1074003970)),(434,(.leaf0 2164523136))]))))))))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523074
  [(1488,(.branch1 2164523011 2592 (.leaf0 4312006914) )),(2256,(.leaf0 2164523201)),(1490,(.leaf0 3238265026))])),(2592,(.branchN 1074004034 [(480,(.leaf0 1074004096)),(912,(.leaf0 3238264963)),(2256,(.leaf0 1074004161))])),(439,(.leaf0 1074003970)),(434,(.leaf0 2164523136))])))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split
  ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branchN 2164523074 [(1488,(.branch1 2164523011 2592 (.leaf0 4312006914) )),(2256,(.leaf0 2164523201)),(1490,(.leaf0 3238265026))])),(2592,(.branch1 1074004096 672 (.branch1 1074004035 912 (.branchN 1074004100 [(912,(.leaf0 5436080197)),(1296,(.branch1 1074004288 816 (.leaf0 1074003973)))])))),(439,(.leaf0
  1074003970)),(434,(.leaf0 2164523136) )]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 2164523074 2256 (.leaf0 2164523201))),(2592,(.branchN 1074004034 [(480,(.leaf0 1074004096)),(672,(.branch1 1074004160 672 (.branch1 1074004036 912 (.leaf0 1074004165)))),(912,(.leaf0 3238264963)),(2256,(.leaf0 1074004161))])),(434,(.leaf0 2164523136))]) )))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard59_8
