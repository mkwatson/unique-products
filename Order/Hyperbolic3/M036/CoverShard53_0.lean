module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard53_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard53_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1610612736,2684354560,536870912,2684354560,536870912,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨1610612736,2684354560,268435456,2415919104,536870912,536870912,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 2164523010)),(1296,(.leaf0 1074266240)),(720,(.branchN 2164523074 [(480,(.leaf0 2164523011)),(961,(.leaf0 2164523075)),(2,(.leaf0 2164523139))])),(2256,(.branch1 2164785154 2496 (.leaf0 3255304195))),(3024,(.leaf0 1074266114)),(721,(.branch1 2164523137 2256 (.leaf0 2165055681)))]) ))
  (.split ⟨2,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 2164523010 672 (.leaf0 3221487810))),(528,(.branchN 2164523010 [(816,(.leaf0 2164523201)),(432,(.branch1 3255042179 2784 (.branchN 3255042051 [(432,(.leaf0 3255042053)),(528,(.leaf0 3255042245))]))),(672,(.leaf0 2164523202))])),(2256,(.branchN 1074266114 [(432,(.leaf0 3255304195)),(2256,(.branch1 3255304195
  432 (.branch1 3255304196 2256 (.branch1 5386010945 2784 (.branch1 5386011010 432 (.leaf0 5386010631)) ))))])),(721,(.branch1 2164523137 2256 (.leaf0 2165055681)))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.leaf0 2164523010)),(528,(.branch1 2164523010 432 (.branch1 3255042179 2784 (.branchN 3255042051 [(432,(.leaf0 3255042053)),(528,(.leaf0 3255042245))])) )),(2256,(.branchN
  1074266178 [(432,(.leaf0 3255304195)),(912,(.branch1 1074266114 2256 (.branch1 4329046020 432 (.branch1 4329046021 2256 (.branch1 6459752644 912 (.branch1 6459752902 432 (.branch1 6459752966 912 (.branch1 6459753028 432 (.leaf0 6459753090)))))))))])),(721,(.branch1 2164523137 2256 (.leaf0 2165055681) ))]))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969
  [(2208,(.branch1 2164523010 672 (.leaf0 3221487810))),(528,(.branchN 2164523010 [(816,(.leaf0 2164523201)),(432,(.branch1 3255042051 528 (.leaf0 3255042116)))])),(2256,(.leaf0 2164785154)),(721,(.branch1 2164523137 2256 (.leaf0 2165055491)))]) )) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.branch1 1074003970 672 (.leaf0 3221487810))),(528,(.branchN 2164523010 [(816,(.leaf0
  2164523201)),(432,(.branch1 3255042051 528 (.leaf0 3255042116)))])),(2256,(.branch1 1074266114 2256 (.branch1 3255304195 432 (.branch1 3255304196 2256 (.branch1 5386010690 912 (.branchN 5386011011 [(912,(.branchN 5386010945 [(2784,(.branch1 5386011138 912 (.leaf0 5386011203))),(720,(.leaf0 5386011139))])),(1250,(.leaf0 5386011075))]) ))))),(721,(.branch1 2164523137 2256 (.leaf0
  2165055491)))]))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨1610612736,2684354560,268435456,2952790016,536870912,536870912,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523010 96 (.leaf0 3221487810))),(2976,(.branch1 1074004096 1392 (.leaf0 3221487747))),(1296,(.leaf0 1074266240) ),(720,(.leaf0 2164523074)),(2256,(.branch1 2164523010 2496 (.leaf0 3255042051))),(3024,(.leaf0 1074266114)),(721,(.branch1 2164523137 2256 (.leaf0 2164523201)))])))
  (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523010 96 (.leaf0 3221487810))),(1440,(.branch1 2147745921 720 (.leaf0 3238264898))),(528,(.branch1 1074003970 2256 (.leaf0 3238264960) )),(720,(.branchN 2164523074 [(0,(.branch1 2164523011 2496 (.branch1 4328784065 720 (.leaf0 5436080448)))),(2304,(.leaf0 2164523075)),(193,(.branch1 3255042051 720
  (.leaf0 3255042116)))])),(2256,(.branchN 1074004034 [(2496,(.branch1 3255042051 337 (.leaf0 3255828738))),(2112,(.leaf0 1074003970)),(2736,(.branchN 1074003970 [(2496,(.leaf0 4328784068) ),(2256,(.branch1 4328783876 2496 (.branch1 4328783877 2256 (.branchN 6459490310 [(2496,(.branchN 6459490439 [(1392,(.branchN 6459490818 [(2496,(.leaf0 9764602057)),(2736,(.leaf0 6459490884))])),(1296,(.leaf0
  6459490820)),(3024,(.leaf0 6459490816))])),(720,(.leaf0 7516455111)),(290,(.leaf0 6459490758)),(1250,(.leaf0 6459490311))]))) )]))])),(721,(.branch1 2164523137 2256 (.branch1 2164523201 1392 (.leaf0 2164523265))))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 2164523010)),(528,(.branch1 1074003970 2256 (.leaf0 3238264960))),(720,(.branchN 2164523074 [(0,(.branch1
  2164523011 2496 (.branch1 4328784065 720 (.leaf0 5436080448))) ),(2304,(.leaf0 2164523075)),(193,(.branch1 3255042051 720 (.leaf0 3255042116)))])),(2256,(.branchN 1074004034 [(2496,(.leaf0 3255042051)),(2736,(.branchN 1074003970 [(720,(.leaf0 4295229572)),(2256,(.branch1 4328783876 2496 (.branch1 4328783877 2256 (.branchN 6459490500 [(2496,(.leaf0 6459490758)),(2736,(.leaf0 6459490758))]))))])
  )])),(721,(.branch1 2164523137 2256 (.leaf0 2164523201)))]))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.branch1 2164523010 96 (.leaf0 3221487810))),(1296,(.leaf0 1074266240)),(720,(.leaf0 2164523074)),(2256,(.branch1 2164523010 2496 (.leaf0 3255042051))),(721,(.branch1 2164523137 2256 (.leaf0 2164523011)) )]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN
  1074003969 [(1248,(.branch1 1074003970 96 (.leaf0 3221487810))),(1440,(.branch1 2147745921 720 (.leaf0 3238264898))),(528,(.branch1 1074004096 2496 (.branch1 1074528322 1392 (.leaf0 1074528258)))),(720,(.branchN 2164523074 [(0,(.branch1 2164523011 2496 (.branch1 4328784065 720 (.leaf0 5436080448)))),(2304,(.leaf0 3238264899) ),(193,(.branch1 3255042051 720 (.leaf0
  3255042116)))])),(2256,(.branchN 1074004034 [(2496,(.leaf0 3255042240)),(2736,(.branch1 1074003970 2256 (.branch1 1074003972 2496 (.branch1 1074003973 2256 (.branchN 6459490500 [(2496,(.leaf0 6459490758)),(2736,(.branchN 6459490752 [(2496,(.branch1 6459490822 2736 (.branch1 6459490884 2496 (.leaf0 6459490946)))),(2736,(.leaf0 6459490820))])),(914,(.leaf0 6459490756))]) ))))])),(721,(.branch1
  2164523137 2256 (.branch1 2164523075 2736 (.branch1 2164523201 1392 (.leaf0 2164523329)))))]))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨1610612736,2684354560,805306368,2684354560,536870912,536870912,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(720,(.branch1 2164523010 2496 (.branch1 2164523011 720 (.leaf0 2164523076))) ),(2256,(.leaf0 2164785154)),(721,(.leaf0 2164523137))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.leaf0 2164523010)),(528,(.branch1 2164523010 432 (.branchN 3255042051 [(432,(.leaf0
  3255042052)),(528,(.leaf0 3255042116))]))),(2256,(.branchN 1074266178 [(432,(.leaf0 3255304195)),(912,(.branchN 1074266114 [(2256,(.branch1 4329046020 432 (.branch1 4329046021 2256 (.branch1 6459752644 912 (.leaf0 6459752902))) )),(5816,(.leaf0 1074266368))]))])),(721,(.leaf0 2164523137))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0
  2164523010)),(720,(.branch1 2164523010 2496 (.leaf0 3255042051))),(2256,(.leaf0 2164785154))]))) (.leaf (.closed ⟨2,by decide⟩ (.branchN 1074003969 [(2208,(.leaf0 1074003970) ),(528,(.branch1 2164523010 432 (.branch1 3255042051 528 (.leaf0 3255042116)))),(2256,(.branch1 1074266114 2256 (.branch1 3255304195 432 (.branch1 3255304258 912 (.branch1 3255304515 912 (.branch1 3255304196 2256 (.leaf0
  7533494663))))))),(721,(.leaf0 2164523137))]))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2976,(.branch1 1074004096 1392 (.leaf0 3221487747) )),(1296,(.leaf0 1074004096)),(720,(.leaf0 2164523074)),(2256,(.branch1 2164523010 2496 (.leaf0 3255042051))),(3024,(.leaf0 1074266114)),(721,(.leaf0 2164523074))]))) (.leaf (.closed ⟨1,by decide⟩
  (.branchN 1074003969 [(1248,(.leaf0 2164523010)),(528,(.branch1 1074004096 2496 (.branch1 1074528322 1392 (.branch1 1074528258 3024 (.leaf0 1075052864))) )),(720,(.branchN 2164523074 [(0,(.branch1 2164523201 720 (.leaf0 2164523264))),(2304,(.leaf0 2164523075)),(193,(.branch1 3255042050 2496 (.branch1 3255042115 1392 (.branch1 3255042051 720 (.leaf0 3255042310)))))])),(2256,(.branchN 1074004034
  [(2496,(.leaf0 3255042051)),(2736,(.branchN 1074003970 [(720,(.leaf0 4295229572)),(2256,(.branch1 4328783876 2496 (.branch1 4328784068 2736 (.branch1 4328783877 2256 (.leaf0 7533232519) )))),(1393,(.leaf0 1074004225))]))])),(3024,(.leaf0 2148007938)),(721,(.branchN 2164523137 [(2256,(.leaf0 2164523201)),(1490,(.leaf0 2164523011))]))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨1,by decide⟩
  (.branchN 1074003969 [(1248,(.leaf0 2164523010) ),(720,(.branch1 2164523010 2496 (.leaf0 3255042051))),(2256,(.leaf0 2164523010)),(721,(.branch1 2164523137 2256 (.leaf0 2164523201)))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(1248,(.leaf0 1074003970)),(528,(.branch1 1074004096 2496 (.branch1 1074528322 1392 (.branch1 1074528258 2256 (.leaf0 5386272965))))),(720,(.branch1 2164523010
  2496 (.branchN 3255042051 [(2496,(.leaf0 3255042052) ),(720,(.leaf0 3255042116))]))),(2256,(.branchN 1074004034 [(2496,(.leaf0 3255042051)),(2736,(.branch1 1074003970 2256 (.branch1 1074003972 2496 (.branch1 1074004164 2736 (.branch1 1074003973 2256 (.leaf0 7533232519))))))])),(337,(.leaf0 1074266114)),(721,(.branch1 2164523137 2256 (.leaf0 2164523201) ))])))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1610612736,2684354560,268435456,2684354560,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))

end M036.CoverShard53_0
