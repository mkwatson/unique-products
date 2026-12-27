module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard2_1`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard2_1
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-4026531840,268435456,5100273664,536870912,268435456,268435456,268435456,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-4160749568,268435456,5100273664,268435456,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-3892314112,134217728,5100273664,268435456,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branch1 1074004097 1488 (.branch1 1074004160 2592 (.leaf0 1074004100)))),(2592,(.branch1 1074003970 672 (.branch1 1074004161 912 (.branch1 1074004226 912 (.branch1 1075069250 672 (.branch1 1075069125 912 (.leaf0 1075068999))))) )),(144,(.branch1 1074004034 2112
  (.leaf0 1074003971))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1 1074003971 672 (.branch1 1074004160 816 (.branch1 1074004162 816 (.branch1 1074004225 912 (.branch1 1074004419 912 (.branch1 1075868163 672 (.branch1 1075867912 912 (.leaf0 1075867722)))))))) )),(434,(.branch1 1074004096 816 (.branchN 1074003970 [(816,(.branchN 1074004160 [(2112,(.leaf0
  1074004291)),(816,(.leaf0 1074004288)),(2592,(.leaf0 1074004288)),(337,(.leaf0 1074004101))])),(480,(.branch1 1074004036 912 (.leaf0 1074004229))),(1248,(.branch1 1074003972 816 (.branch1 1074004164 2112 (.leaf0 1074004355)))),(672,(.branch1 1074004224 2592 (.branch1 1074004100 816 (.branch1 1074004101 672 (.branch1 1074004227 912 (.branch1 1074004485 912 (.branch1 1076134469 672 (.branch1
  1076134153 912 (.leaf0 1076133963) ))))))))]))),(1202,(.branch1 1074004034 912 (.branch1 1074004035 2112 (.leaf0 1074003972))) ),(1970,(.branch1 1074004097 912 (.branchN 1074004096 [(2112,(.leaf0 1074004225)),(816,(.leaf0 1074004224)),(2592,(.leaf0 1074004224)),(337,(.leaf0 1074004164))]))),(1256,(.leaf0 1074003970))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074003971) )])),(480,(.leaf0 1074004096)),(672,(.branch1 1074266241 912 (.branch1 1074266240 2592 (.branch1 1074266308 912 (.leaf0 1075065026))))),(720,(.branch1 1074004034 912 (.leaf0 1074004035))),(1488,(.branch1 1074004034 2640 (.leaf0
  1074004160))),(1441,(.branch1 1074004096 288 (.leaf0 1074528323)) ),(338,(.branch1 1074004097 912 (.branchN 1074003970 [(816,(.branch1 1074004164 1488 (.leaf0 1074004288))),(672,(.leaf0 1074802692))]))),(1874,(.leaf0 1074004034)),(2642,(.branch1 1074003970 816 (.branchN 1074003971 [(480,(.leaf0 1074004224)),(672,(.leaf0 1074790657)),(1488,(.leaf0 1074003972)),(1441,(.leaf0 1074004224))]))
  ),(5816,(.branch1 1074004034 912 (.branchN 1074003970 [(480,(.leaf0 1074004100)),(672,(.leaf0 1074790657)),(1488,(.leaf0 1074003972)),(1441,(.leaf0 1074004224))])))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3892314112,402653184,5100273664,268435456,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097) ),(1056,(.branchN 1074004097 [(1488,(.branch1 1074004160 2592 (.leaf0 1074004100))),(2256,(.leaf0 1074004035))])),(2592,(.branchN 1074004097 [(480,(.leaf0 1074003970)),(672,(.branch1
  1074003970 672 (.branch1 1074004225 912 (.branch1 1074004291 816 (.leaf0 1074003974))))),(912,(.leaf0 1074004162))])),(144,(.branch1 2164523074 2112 (.leaf0 2164523011) )),(439,(.branch1 1074004096 2592 (.branch1 1074003971 672 (.branch1 1074004162 816 (.branch1 1074004225 912 (.branch1 1074004355 912 (.branch1 1075601859 672 (.branch1 1075601861 672 (.branch1 1075601801 816 (.leaf0
  1075601866)))))))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(2112,(.leaf0 1074004225)),(816,(.leaf0 1074004224) ),(2592,(.branch1 1074003972 672 (.branch1 1074004100 672 (.branch1 1074004289 912 (.branch1 1074004420 912 (.leaf0 1075867912))))))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004097 912 (.branchN 1074004096 [(2112,(.leaf0
  1074004225)),(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1074004164 672 (.branch1 1074004289 912 (.branch1 1074004420 912 (.leaf0 1075867912) )))))])))])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(1488,(.branch1
  1074004160 2592 (.leaf0 1074004100)) ),(2256,(.leaf0 1074004035))])),(2592,(.branch1 1074003970 672 (.branch1 1074528449 912 (.branch1 1074528514 912 (.branch1 1075069250 672 (.branch1 1075069249 672 (.leaf0 1075069191))))))),(144,(.branch1 2164523074 2112 (.leaf0 2164523011))),(439,(.branch1 1074004096 2592 (.branch1 1074003971 672 (.branch1 1074790594 816 (.branch1 1074790657 912 (.branch1
  1074790787 912 (.branch1 1075601859 672 (.branch1 1075601861 672 (.branch1 1075601801 816 (.leaf0 1075601866)) )))))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1075052865 912 (.branch1 1075052932 912 (.leaf0 1075601671)))) ),(337,(.leaf0 1074004100))]))),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0
  3238264836)))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.branch1 1074003971 672 (.branch1 1074790657 912 (.branch1 1074790723 912 (.leaf0 1075335366))))),(337,(.leaf0 1074003971) )])),(1256,(.leaf0 1074003970))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-4160749568,268435456,5100273664,805306368,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨-3892314112,134217728,5100273664,805306368,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branch1 1074004096 816 (.leaf0 1074004160))),(480,(.leaf0 1074004096) ),(672,(.branch1 1074266241 912 (.branch1 1074266240 2592 (.branch1 1074266308 912 (.leaf0 1075065026))))),(720,(.branch1 1074004034 912
  (.leaf0 1074004035))),(1488,(.branch1 1074004034 2640 (.leaf0 1074004160))),(1441,(.branch1 1074004096 288 (.leaf0 1074528323))),(338,(.branch1 1074004097 912 (.branchN 1074532354 [(816,(.leaf0 1074532548)),(672,(.leaf0 1074802884) )]))),(1874,(.leaf0 1074270274)),(2642,(.branch1 1074003970 816 (.branchN 1074003971 [(480,(.leaf0 1074004224)),(672,(.leaf0 1074790657)),(1488,(.leaf0
  1074003972)),(1441,(.leaf0 1074004224))]))),(5816,(.branch1 1074004034 912 (.branchN 1074003970 [(480,(.leaf0 1074004100)),(672,(.leaf0 1074790657)),(1488,(.leaf0 1074003972) ),(1441,(.leaf0 1074004224))])))])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branch1 1074004096 816 (.leaf0 1074004160))),(480,(.leaf0
  1074004096)),(672,(.branch1 1074266241 912 (.branch1 1074266240 2592 (.branch1 1074266308 912 (.leaf0 1075065026)))) ),(720,(.branch1 1074004034 912 (.leaf0 1074004035))),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0 1074004034)),(1441,(.branch1 1074004096 288 (.leaf0 1074528323))),(338,(.branch1 1074004097 912 (.branch1 1074532546 816 (.leaf0
  1074532548)))),(1874,(.leaf0 1074270274) ),(2642,(.branch1 1074003970 816 (.branchN 1074003971 [(480,(.leaf0 1074004224)),(672,(.leaf0 1074790657)),(1488,(.leaf0 1074003972)),(1441,(.leaf0 1074004224))]))),(5816,(.branch1 1074004034 912 (.branchN 1074003970 [(480,(.leaf0 1074004100)),(672,(.leaf0 1074790657)),(1488,(.leaf0 1074004100)),(1441,(.leaf0 1074004224))])) )]))))) (.split ⟨3,by decide⟩
  (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨-3892314112,402653184,5100273664,805306368,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branchN 1074004097 [(720,(.leaf0 1074532546)),(1488,(.branch1 1074004160 2592 (.leaf0 1074004100))),(2256,(.leaf0 1074004035)),(2642,(.leaf0 1074004160))]) ),(2592,(.branch1
  1074003970 672 (.branch1 1074528449 912 (.branch1 1074528514 912 (.branch1 1075069250 672 (.branch1 1075069125 912 (.leaf0 1075068999))))))),(144,(.branch1 2164523074 2112 (.leaf0 2164523011))),(439,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074790656 2592 (.branch1 1074790657 912 (.branch1 1074790788 816 (.branch1 1074790789 912 (.leaf0 1075864071)))) )))),(434,(.branch1
  1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1075052865 912 (.branch1 1075052932 912 (.leaf0 1075601671))))),(337,(.leaf0 1074004100))]))),(1202,(.branch1 1074004034 912 (.branch1 3238264899 2112 (.leaf0 3238264836) ))),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.branch1 1074003971 672 (.branch1 1074790657 912 (.branch1
  1074790723 912 (.leaf0 1075335366))))),(337,(.leaf0 1074003971))])),(1256,(.leaf0 1074003970))])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branch1 1074004096 816 (.leaf0 1074004160) )),(480,(.leaf0 1074004096)),(672,(.branch1 1074266241 912 (.branch1 1074266306 816 (.leaf0 1074266116)))),(720,(.branchN 1074004097 [(2544,(.leaf0
  1074004099)),(480,(.branch1 1074004099 816 (.branchN 1074004160 [(816,(.branch1 1074004288 2592 (.leaf0 1074003974))),(2592,(.leaf0 1074004291))]))),(672,(.branch1 1074004160 2592 (.branch1 1074003972 672 (.branch1 1075052866 2592 (.leaf0 1075052614) )))),(2256,(.leaf0 1074004035))])),(1488,(.branchN 1074004034 [(912,(.leaf0 3255042115)),(2640,(.leaf0 1074004160))])),(2256,(.leaf0
  1074004034)),(1441,(.branch1 1074004096 288 (.leaf0 1074528323))),(338,(.branch1 1074004097 912 (.branch1 1074532546 816 (.leaf0 1074532548) ))),(1874,(.leaf0 1074270274)),(2642,(.branchN 1074003970 [(816,(.branchN 1074003971 [(480,(.leaf0 1074004224)),(672,(.leaf0 1074790657)),(1488,(.leaf0 1074003972)),(1441,(.leaf0 1074004224))])),(480,(.leaf0 1074004035)),(672,(.branch1 1074528259 816
  (.branch1 1074528449 912 (.branch1 1074528448 2592 (.branch1 1074528582 912 (.branch1 1075597766 672 (.branch1 1075597764 672 (.leaf0 1075597641))) )))))])),(5816,(.branchN 1074003970 [(480,(.leaf0 1074004099)),(672,(.leaf0 1074528449)),(1488,(.leaf0 1074004099)),(1441,(.leaf0 1074004160))]))]))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,268435456,5100273664,268435456,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-3892314112,268435456,5100273664,268435456,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))) (boxCovered_split_eq (bx := ⟨-4026531840,268435456,5100273664,805306368,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3) (boxCovered_split_eq (bx := ⟨-3892314112,268435456,5100273664,805306368,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5))))

end M036.CoverShard2_1
