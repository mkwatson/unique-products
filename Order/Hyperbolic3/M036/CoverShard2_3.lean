module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard2_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard2_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-4026531840,805306368,5100273664,536870912,268435456,268435456,268435456,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,805306368,5100273664,268435456,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097) ),(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0
  1074004100))),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672 (.branchN 1074004161 [(2976,(.leaf0 1074004224)),(912,(.branch1 1074004226 912 (.branch1 1075069250 672 (.branch1 1075069249 672 (.leaf0 1075069191)))))]))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201) )),(439,(.branch1 1074004096 2592 (.branch1 1074003971 672 (.branch1 1074004162 816 (.branch1 1074004225 912
  (.branch1 1074003973 672 (.branch1 1074004359 816 (.branch1 1074004355 912 (.leaf0 1076126280))))))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1074004100 672 (.branch1 1074004227 672 (.branch1 1074003975 672 (.leaf0 1074004232)) ))))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branchN 1074004096
  [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004162)),(337,(.leaf0 1074003971))]))]) ))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074004100))),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672 (.branch1 1074528449 912 (.branch1
  1074528514 912 (.branch1 1075069250 672 (.branch1 1075069249 672 (.leaf0 1075069191)))))) ),(144,(.branch1 2164523074 2112 (.leaf0 2164523011))),(439,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074790656 2592 (.branch1 1074790657 912 (.branch1 1074790788 816 (.branch1 1074790789 912 (.leaf0 1075864071)))))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0
  1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1075052865 912 (.branch1 1075052930 816 (.leaf0 1075052807)) )))]))),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0 3238264836)))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004162)),(337,(.leaf0 1074003971))]))]) )))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split
  ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074004100))),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672 (.branchN 1074004161 [(2976,(.leaf0 1074004224)),(912,(.branch1 1074004226 912 (.branch1 1075069250 672 (.branch1 1075069249 672 (.leaf0
  1075069191)))) )]))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201))),(439,(.leaf0 1074003970)),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1074004100 672 (.branch1 1074004227 672 (.branch1 1074003975 672 (.leaf0 1074004232))))))]) )),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branchN 1074004096
  [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004162)),(337,(.leaf0 1074003971))]))])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074004100)) ),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672
  (.branch1 1074004161 912 (.branch1 1074004226 912 (.branch1 1075069250 672 (.branch1 1075069249 672 (.leaf0 1075069191))))))),(144,(.branch1 2164523074 2112 (.leaf0 2164523011))),(439,(.leaf0 1074003970)),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224) ),(2592,(.branch1 1074003972 672 (.branch1 1074004289 912 (.branch1 1074004354 816 (.leaf0
  1074004231)))))]))),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0 3238264836)))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004162)),(337,(.leaf0 1074003971) )]))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,805306368,5100273664,805306368,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(720,(.leaf0 1074532546)),(1488,(.branch1 1074004160 2592 (.leaf0 1074004100))),(2256,(.leaf0 1074004035) ),(2642,(.leaf0
  1074004160))])),(2592,(.branch1 1074003970 672 (.branch1 1074528449 912 (.branch1 1074528514 912 (.branch1 1075069250 672 (.branch1 1075069249 672 (.leaf0 1075069191))))))),(144,(.branch1 2164523074 2112 (.leaf0 2164523011))),(439,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074790656 2592 (.branch1 1074790657 912 (.branch1 1074790788 816 (.branch1 1074790789 912 (.leaf0
  1075864071)) )))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1075052865 912 (.branch1 1075052930 816 (.leaf0 1075052807))))),(337,(.leaf0 1074004100))]) )),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0 3238264836)))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.leaf0
  1074004162)),(337,(.leaf0 1074003971))]))])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(2544,(.branch1 1074004160 816 (.leaf0 1074004224) )),(720,(.leaf0 1074532546)),(1488,(.branch1 1074004035 912 (.leaf0 4345561156))),(2256,(.leaf0
  3255042115)),(2642,(.branch1 1074004161 912 (.leaf0 1074802946)))])),(2592,(.leaf0 1074003970)),(144,(.branch1 2164523074 2112 (.leaf0 2164523011))),(439,(.branch1 1074003970 816 (.leaf0 1074003971) )),(434,(.branch1 1074004096 816 (.branch1 1074004160 2592 (.leaf0 1074003972)))),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0 3238264836)))),(1970,(.branch1 1074004096 2592
  (.leaf0 1074003971)))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097) ),(1056,(.branchN 1074004097 [(720,(.leaf0 1074532546)),(1488,(.branch1 1074004160 2592 (.leaf0
  1074004100))),(2256,(.leaf0 1074004035)),(2642,(.leaf0 1074004160))])),(2592,(.branch1 1074003970 672 (.branch1 1074528449 912 (.branch1 1074528514 912 (.leaf0 1075069249))))),(144,(.branch1 2164523074 2112 (.leaf0 2164523011)) ),(439,(.leaf0 1074003970)),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1075052865 912 (.leaf0
  1075052803))))]))),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0 3238264836)))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004162) ),(337,(.leaf0 1074003971))]))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard2_3
