module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard97_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard97_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨3758096384,1610612736,-5905580032,1073741824,536870912,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨3489660928,1342177280,-6174015488,536870912,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨3489660928,1342177280,-5637144576,268435456,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(480,(.branch1 1074004227 2592 (.leaf0 1074004289))),(672,(.branchN 1074004035 [(672,(.leaf0 1074004037)),(2208,(.leaf0
  1074004290)),(2976,(.branchN 1074003973 [(2304,(.leaf0 1074004038)),(816,(.branch1 1074003974 816 (.branch1 1074003975 2592 (.branch1 1074003976 816 (.branch1 1074004486 912 (.branch1 1074004615 912 (.branch1 1074004673 2592 (.branch1 1074004737 912 (.branch1 1074004803 2592 (.leaf0 1074004870)) )))))))),(193,(.leaf0 1074004354))])),(912,(.branchN 1074004037 [(912,(.branchN 1074004229
  [(816,(.leaf0 1074004418)),(2592,(.branchN 1074003975 [(2304,(.leaf0 1074004040)),(816,(.branch1 1074003976 816 (.branch1 1074003977 2592 (.branch1 1074003978 816 (.branch1 1074004616 912 (.branch1 1074004745 912 (.branch1 1074004801 2592 (.branch1 1074004865 912 (.branch1 1074004931 2592 (.leaf0 1074005000) ))))))))),(193,(.leaf0 1074004482))])),(912,(.branch1 1074004419 2592 (.leaf0
  1074004481)) )])),(1488,(.leaf0 1074004354))]))]))]))),(144,(.branch1 1074004097 2112 (.leaf0 1074004035))),(337,(.leaf0 1074004096)),(631,(.leaf0 1074270337)),(1202,(.leaf0 1074003970)),(2025,(.leaf0 1074003970) ),(682,(.leaf0 1074266114))])))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))
  (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨3489660928,1342177280,-5637144576,805306368,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(480,(.leaf0 1074004227)),(672,(.branchN 1074004097 [(2592,(.branch1 1074004289 912 (.leaf0
  1074004355) )),(912,(.branch1 1074004290 816 (.branch1 1074003974 816 (.leaf0 1074004291)))),(2448,(.branch1 1074003973 816 (.branch1 1074003974 2592 (.branch1 7617118528 816 (.branch1 7617118727 672 (.branch1 7617118535 816 (.branchN 7617118789 [(816,(.leaf0 11928863426)),(672,(.leaf0 7617118919))])))))) ),(2796,(.branch1 1074004037 912 (.branch1 1074003973 2592 (.branch1 7600341319 672
  (.branch1 7600340999 816 (.branch1 7600341321 912 (.branchN 7600341510 [(816,(.leaf0 7600341698)),(672,(.leaf0 7600341703))])))))))]))]))),(144,(.leaf0 1074004097) ),(1202,(.leaf0 1074003970)),(2025,(.leaf0 1074003970))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(480,(.leaf0 1074004227)),(672,(.branchN 1074004097 [(2592,(.branchN
  1074004291 [(672,(.leaf0 1074004038)),(912,(.leaf0 1074004355))])),(912,(.branch1 1074004290 816 (.branch1 1074003974 816 (.leaf0 1074004291)))),(2448,(.branch1 1074003973 816 (.branch1 1074003974 2592 (.branch1 7617118535 816 (.branch1 7617118727 672 (.branchN 7617118789 [(816,(.leaf0 10855121538)),(672,(.leaf0 7617118855) )])))))),(2796,(.branch1 1074004037 912 (.branch1 1074003973 2592
  (.branch1 7600341319 672 (.branch1 7600340999 816 (.branch1 7600341321 912 (.branchN 7600341510 [(816,(.leaf0 7600341698)),(672,(.leaf0 7600341703))]))))) ))]))]))),(144,(.leaf0 1074004097)),(337,(.leaf0 1074004096)),(1202,(.leaf0 1074003970)),(2025,(.leaf0 1074003970))])))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf
  (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2592,(.branch1 1074004096 672 (.branchN 1074004034 [(480,(.branch1 1074794755 2592 (.leaf0 1074794817) )),(672,(.branchN 1074004097 [(2592,(.branchN 1074004289 [(912,(.branch1 1074004355 2592 (.branch1 1074004417 912 (.branch1 1074004483 2592 (.branch1 1074004545 2592 (.branch1 1074004609 912 (.branchN 1074004291 [(2976,(.leaf0
  1074004492)),(912,(.branch1 1074004556 2592 (.leaf0 1074004493)))]))))))),(2640,(.leaf0 1075315077))]) ),(912,(.branch1 1074004290 816 (.branch1 1074003974 816 (.leaf0 1074004291)))),(2448,(.branch1 1074003973 816 (.branch1 1074003974 2592 (.branch1 7617118535 816 (.branch1 7617118727 672 (.branch1 7617118789 816 (.leaf0 10855121538))))))),(2796,(.branch1 1074004037 912 (.branch1 1074003973 2592
  (.branch1 7600341319 672 (.branch1 7600341510 816 (.leaf0 7600341570))) )))]))]))),(144,(.branch1 1074004097 2592 (.branch1 1074004161 912 (.branch1 1074004160 672 (.branch1 1074003973 2592 (.branchN 1074004096 [(816,(.branch1 1074004229 2592 (.branch1 1074004487 2592 (.branch1 1074004034 912 (.branch1 1074004551 912 (.branch1 1074004170 672 (.branch1 1074004428 912 (.leaf0 1074004493)))))))
  ),(480,(.leaf0 1075577283))])))))),(1872,(.branch1 1074004096 816 (.branch1 1074004160 672 (.branch1 1074004225 2592 (.branch1 1074003972 2592 (.branch1 1074004100 2592 (.branch1 1074004419 2592 (.branchN 1074004040 [(480,(.branch1 1076105796 2592 (.leaf0 1076105857))),(672,(.branchN 1074004162 [(672,(.branchN 1074004224 [(816,(.branch1 1074004481 912 (.branchN 1074004676 [(2976,(.leaf0
  1074004109)),(912,(.branch1 1074004429 2592 (.leaf0 1074004110)))]) )),(480,(.leaf0 1076626120))])),(912,(.leaf0 1074004490))]))]))))))) ),(1399,(.branch1 1074004096 672 (.branch1 1074004097 912 (.branch1 1074004161 2592 (.branch1 1074003971 2592 (.branch1 1074004227 2592 (.branch1 1074004417 2592 (.branchN 1074004037 [(480,(.branch1 1076105795 2592 (.branchN 1076105408 [(816,(.leaf0
  1076105857)),(480,(.leaf0 1076626117))]))),(672,(.branch1 1074004481 912 (.branchN 1074004160 [(816,(.branchN 1074004675 [(2976,(.leaf0 1074004236)),(912,(.branch1 1074004428 2592 (.leaf0 1074004237)))])),(480,(.leaf0 1076626117))])))]) ))))))),(1202,(.leaf0 1074003970)),(2025,(.leaf0 1074003970))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom)
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨3489660928,1879048192,-5905580032,536870912,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨4026531840,1610612736,-5905580032,536870912,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨3758096384,1610612736,-5905580032,1610612736,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074266241)),(480,(.branchN
  1074270274 [(912,(.branchN 1074270336 [(816,(.branchN 1074270337 [(2112,(.leaf0 1074270277)),(2592,(.branch1 1074270528 672 (.leaf0 1074270529))),(1872,(.leaf0 1074270528) ),(2640,(.leaf0 1074270532)),(337,(.branch1 1074270213 816 (.leaf0 1075323014))),(2216,(.branch1 1074270277 912 (.leaf0 1074270341)))])),(2256,(.branchN 1074270339 [(816,(.branchN 1074270337 [(2112,(.leaf0
  1074270278)),(2592,(.branch1 1074270592 672 (.leaf0 1074270593))),(1872,(.leaf0 1074270592)),(337,(.branch1 1074270214 816 (.leaf0 1075585159)) ),(2216,(.branch1 1074270278 912 (.leaf0 1074270342)))])),(2256,(.branch1 1074270341 816 (.leaf0 1074270214))),(50,(.leaf0 1074270532))]))])),(1488,(.leaf0 1074270400))])),(2784,(.leaf0 1074004097)),(672,(.branchN 1074004097 [(2592,(.branch1 1074003970
  2592 (.branchN 1074004225 [(2592,(.branchN 1074004289 [(912,(.branch1 1074004354 2592 (.branch1 1074004417 912 (.branchN 1074004290 [(2976,(.branch1 1074004489 816 (.leaf0 1074004362) )),(912,(.branch1 1074004041 912 (.branchN 1074004482 [(2592,(.branch1 1074004673 2592 (.branchN 1074004681 [(816,(.leaf0 1077175107)),(2592,(.branch1 1074004493 816 (.leaf0 1074004558)))]))),(2448,(.leaf0
  1076650693))])))]))) ),(2640,(.leaf0 1075315073))])),(912,(.branch1 1074004291 816 (.branch1 1074003974 816 (.leaf0 1074004290)))),(2448,(.branch1 1074003973 816 (.branch1 1074004288 816 (.leaf0 1074004419)))),(2796,(.branch1 1074004037 912 (.leaf0 1074004291)))])) ),(912,(.branch1 1074532546 2592 (.leaf0 1074532609)))])),(1488,(.leaf0 1074004096)),(630,(.branch1 1074003970 816 (.branchN
  1074003971 [(2592,(.branch1 1074004224 672 (.branch1 1074003972 816 (.branch1 1074004230 912 (.leaf0 1074004421))))),(1399,(.leaf0 1074004224))]))),(1441,(.branch1 1074004096 816 (.branchN 1074003970 [(1056,(.leaf0 1074004036) ),(2592,(.branch1 1074003972 816 (.branch1 1074004224 672 (.branchN 1074003973 [(2592,(.branch1 1074003975 816 (.branch1 1074004424 912 (.leaf0
  1074004546)))),(1399,(.leaf0 1074004416))]))))]))),(914,(.leaf0 1074004034)),(2450,(.leaf0 1074004097)),(5817,(.leaf0 1074004096) ),(2661,(.branchN 1074003970 [(2592,(.branch1 1074004160 672 (.branch1 1074004099 672 (.leaf0 1074004288)))),(1399,(.leaf0 1074004160))]))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by
  decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,1610612736,-5905580032,536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,1610612736,-5905580032,536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,1342177280,-5905580032,536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨3489660928,1342177280,-5637144576,536870912,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5))

end M036.CoverShard97_0
