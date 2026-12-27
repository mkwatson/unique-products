module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard64_6`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard64_6
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨805306368,4026531840,-268435456,5100273664,268435456,268435456,268435456,268435456⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨671088640,3892314112,-402653184,5100273664,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.branch1 1074004097 2112 (.leaf0 1074003971))),(864,(.branch1 1074004097 912 (.branchN 1074532418 [(480,(.branch1 1074532420 912 (.branchN 1074532609 [(2160,(.leaf0 6460018758)),(2256,(.branchN 1074532548 [(2160,(.leaf0 1074532423)),(2256,(.branch1 1074532805 480 (.branch1 1074532360 2256 (.branch1 1074532424 480
  (.branchN 1074532928 [(480,(.branchN 1074532426 [(2592,(.branch1 1074532364 816 (.branch1 1074532621 2256 (.branch1 1074532366 816 (.leaf0 1074532623))) )),(912,(.branchN 1074532488 [(480,(.branchN 1074532358 [(816,(.leaf0 1074533006)),(2160,(.leaf0 1074532430)),(2256,(.branchN 1074533006 [(192,(.branch1 1074532367 816 (.branch1 1074532815 480 (.branch1 1074533317 480 (.branch1 1074533504 816
  (.branch1 1074533322 912 (.leaf0 1074533640))))))),(816,(.branch1 1074533312 816 (.branch1 1074532559 2256 (.branch1 1074532369 816 (.branch1 1074533320 2256 (.branch1 1074533581 912 (.leaf0 1074533640))) )))),(480,(.leaf0 1074533317))]))])),(1248,(.leaf0 1077187396))]))])),(672,(.branch1 1074533003 2256 (.leaf0 1074532364)))]) ))))]))]))),(912,(.leaf0 1074532420))]))),(1056,(.leaf0
  1074004034)),(480,(.branchN 1074003970 [(816,(.branch1 1074004099 2256 (.leaf0 1074003972)) ),(2256,(.branch1 1074004097 2256 (.branchN 1074003972 [(816,(.leaf0 1074004101)),(1392,(.leaf0 5386801349)),(2160,(.branch1 1074004037 912 (.leaf0 6459490502))),(2256,(.branchN 1074004101 [(192,(.branch1 1074003974 816 (.branchN 1074004166 [(2544,(.leaf0 1074004486)),(480,(.branchN 1074004353
  [(912,(.leaf0 1074004552)),(1488,(.leaf0 1074004105))]))]))),(816,(.branch1 1074004352 816 (.branchN 1074003974 [(2640,(.leaf0 1074004480)),(2256,(.branch1 1074003976 816 (.branchN 1074004356 [(816,(.leaf0 1074004106) ),(2160,(.leaf0 1074004614)),(2256,(.branchN 1074004609 [(912,(.leaf0 1074004678)),(1488,(.leaf0 1074004107))]))])))]))),(480,(.leaf0 1074004352))]))])) )])),(672,(.branchN
  1074003970 [(2640,(.leaf0 1074004160)),(2256,(.branch1 1074003971 816 (.leaf0 4345561155)))])),(1440,(.leaf0 1074003970)),(97,(.branch1 1074004034 912 (.branchN 1074004097 [(2160,(.leaf0 4312797252)),(912,(.leaf0 1074004226)),(1488,(.leaf0 1074004227)),(2256,(.branch1 1074004225 912 (.branchN 1075056708 [(480,(.branchN 1075057026 [(2160,(.leaf0 1075056711)),(2256,(.branchN 1075056962
  [(2160,(.leaf0 1075056712)),(2256,(.branch1 1075057155 480 (.branch1 1075056649 2256 (.branch1 1075056713 480 (.branchN 1075057280 [(480,(.branchN 1075056715 [(2592,(.branch1 1075056653 816 (.branch1 1075057038 2256 (.branch1 1075056655 816 (.leaf0 1075057360) )))),(912,(.branchN 1075056644 [(816,(.leaf0 1075057358)),(2160,(.leaf0 1075056718)),(2256,(.branchN 1075057358 [(192,(.branch1
  1075056655 816 (.branch1 1075057167 480 (.branch1 1075057603 480 (.branch1 1075057792 816 (.branchN 1075057601 [(912,(.leaf0 1075057929)),(1488,(.leaf0 1075057364))]))))) ),(816,(.branch1 1075057600 816 (.branch1 1075056975 2256 (.branch1 1075056657 816 (.branch1 1075057609 2256 (.branchN 1075057857 [(912,(.leaf0 1075057929)),(1488,(.leaf0 1075057044))])))))),(480,(.leaf0
  1075057603))]))]))])),(672,(.branch1 1075057036 2256 (.leaf0 1075056653) ))])))))]))])),(912,(.leaf0 6460543046))])))])) ),(146,(.leaf0 1074004096)),(824,(.leaf0 1074003970)),(291,(.leaf0 1074270274))]))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨671088640,3892314112,-134217728,5100273664,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.branch1 1074003970 816 (.leaf0 1074004099))),(864,(.branch1 1074004097 912 (.branchN 1074532418 [(480,(.branch1 1074532484 912 (.branchN 1074532609 [(2160,(.leaf0 6510350406)),(2256,(.branchN 1074532548 [(2160,(.leaf0 1074532423)),(2256,(.branch1 1074532805 480 (.branch1
  1074532360 2256 (.branch1 1074532424 480 (.branchN 1074532928 [(480,(.branch1 1074532810 912 (.leaf0 1074533128))),(672,(.leaf0 1074533003) )])))))]))]))),(912,(.leaf0 1074532420))]))),(1056,(.leaf0 1074004034)),(480,(.branchN 1074003970 [(816,(.leaf0 1074004099) ),(2256,(.branch1 1074004097 2256 (.branchN 1074003972 [(816,(.leaf0 1074004101)),(1392,(.leaf0 5386801349)),(2160,(.branch1
  1074004037 912 (.leaf0 6459490502))),(2256,(.branchN 1074004101 [(192,(.branch1 1074004353 912 (.leaf0 1075601857))),(816,(.branch1 1074004352 816 (.branch1 1074003974 2256 (.branch1 1074003976 816 (.branchN 1074004356 [(816,(.leaf0 1074004106)),(2160,(.leaf0 1076376198)),(2256,(.branch1 1074004609 912 (.leaf0 1076667078)))])) ))),(480,(.leaf0 1074004352))]))])))])),(672,(.leaf0
  1074003970)),(97,(.branch1 1074004034 912 (.branchN 1074004097 [(2160,(.leaf0 4329574468)),(912,(.leaf0 1074004226)),(1488,(.leaf0 1074004227)),(2256,(.branch1 1074004225 912 (.branchN 1075056708 [(480,(.branchN 1075056962 [(2160,(.leaf0 1075056711) ),(2256,(.branch1 1075057091 480 (.branch1 1075056648 2256 (.branch1 1075056712 480 (.branchN 1075057216 [(480,(.branch1 1075057098 912 (.leaf0
  1075057416))),(672,(.leaf0 1075057291))])))))])),(912,(.leaf0 6477320262))])))]) )),(146,(.leaf0 1074004096)),(291,(.leaf0 1074270274))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.branch1 2164523010 816 (.leaf0 2164523139))),(864,(.branch1 1074004097 912 (.branchN 1074532418 [(480,(.branch1 1074532484 912 (.branchN 5386277121
  [(2160,(.leaf0 6510350406)),(2256,(.branchN 5386277060 [(2160,(.leaf0 5386276935)),(2256,(.branch1 5386277317 480 (.branch1 5386276872 2256 (.branch1 5386276936 480 (.branch1 5386276938 912 (.branchN 5386277440 [(480,(.branch1 5386277322 912 (.leaf0 5386277704))),(672,(.leaf0 5386277516) )]))))))]))]))),(912,(.leaf0 1074532420))]))),(480,(.branchN 1074003970 [(816,(.leaf0 1074004099)
  ),(2256,(.branch1 1074004097 2256 (.branchN 1074003972 [(816,(.leaf0 1074004101)),(2160,(.leaf0 1074004037)),(2256,(.branchN 1074004101 [(192,(.branch1 1074004353 912 (.leaf0 1075601857))),(816,(.branch1 1074004352 816 (.branch1 1074003974 2256 (.branch1 1074003976 816 (.branchN 1074004420 [(480,(.branchN 1074004356 [(816,(.leaf0 1074004107)),(2160,(.leaf0 1076638283)),(2256,(.branch1 1074004679
  912 (.leaf0 1076933382)))])),(1248,(.branch1 1074004615 2256 (.branch1 1074004679 912 (.branchN 1074004740 [(816,(.leaf0 1074004109)),(2256,(.leaf0 1074004801))]) )))]))))),(480,(.leaf0 1074004352))]))])))])),(672,(.leaf0 1074003970) ),(97,(.branch1 1074004034 912 (.branchN 3238264961 [(2160,(.leaf0 4329574468)),(912,(.leaf0 3238265090)),(1488,(.leaf0 3238265091)),(2256,(.branch1 3238265089 912
  (.branchN 3239317572 [(480,(.branchN 3239317826 [(2160,(.leaf0 3239317575)),(2256,(.branch1 3239317955 480 (.branch1 3239317512 2256 (.branch1 3239317576 480 (.branch1 3239317578 912 (.branch1 3239317962 912 (.leaf0 3239318280)))))))])),(912,(.leaf0 6477320262) )])))]))),(146,(.leaf0 1074004096)),(291,(.leaf0 1074270274))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨671088640,4160749568,-268435456,5100273664,134217728,134217728,268435456,268435456⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨939524096,4026531840,-268435456,5100273664,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(96,(.leaf0 2164523010)
  ),(864,(.branch1 1074004097 912 (.branch1 1074532418 480 (.branch1 1074532484 912 (.branch1 5386277060 2256 (.branch1 5386277121 2256 (.branch1 5386277253 480 (.branch1 5386276872 2256 (.branch1 5386276936 480 (.branch1 5386277002 912 (.branch1 5386277000 480 (.branchN 5386277440 [(480,(.branchN 5386277125 [(192,(.leaf0 5386277772)),(816,(.branch1 5386277768 2256 (.leaf0
  5386277836)))])),(672,(.leaf0 5386277517))]))))))) ))))),(480,(.branchN 1074003970 [(816,(.leaf0 1074004099)),(2256,(.branch1 1074004097 2256 (.branchN 1074003972 [(816,(.leaf0 1074004101)),(2160,(.leaf0 1074004037)),(2256,(.branchN 1074003973 [(1344,(.branch1 1074004038 912 (.branch1 7533232455 480 (.leaf0 7533232200)))),(2112,(.leaf0 1074003974)),(816,(.branch1 1074003974 2256 (.branch1
  1074003975 816 (.branchN 1074004101 [(192,(.branch1 1074004545 912 (.leaf0 1076400774) )),(816,(.branch1 1074004544 816 (.branchN 1074004612 [(480,(.branchN 1074004548 [(816,(.leaf0 1074004108)),(2160,(.leaf0 1076900364)),(2256,(.branch1 1074004746 912 (.leaf0 1077199686)))])),(1248,(.branch1 1074004682 2256 (.branch1 1074004737 912 (.branchN 1074004812 [(816,(.leaf0 1074004110)),(2256,(.leaf0
  1074004874))]))))]) )),(480,(.leaf0 1074004551))]))))]))])))])),(672,(.leaf0 1074003970)),(97,(.branch1 1074004034 912 (.branchN 3238264961 [(2160,(.leaf0 4329574468)),(2256,(.branch1 3238265089 912 (.branch1 3239317826 2256 (.branch1 3239317572 480 (.branch1 3239317891 480 (.branch1 3239317512 2256 (.branch1 3239317576 480 (.branch1 3239317770 912 (.branchN 3239317955 [(192,(.leaf0 3239318282)
  ),(816,(.branch1 3239318280 2256 (.leaf0 3239318346)))])))))))))])) ),(146,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨671088640,4026531840,-268435456,5100273664,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨671088640,3892314112,-268435456,5100273664,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))

end M036.CoverShard64_6
