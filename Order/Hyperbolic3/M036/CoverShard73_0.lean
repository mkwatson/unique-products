module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard73_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard73_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-805306368,-4026531840,268435456,-5100273664,268435456,268435456,268435456,268435456⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-939524096,-4026531840,268435456,-5100273664,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0
  1074270337)),(1104,(.branch1 1074266241 912 (.branchN 1074266305 [(480,(.branch1 1074266368 2256 (.branch1 1074266180 2256 (.branchN 1074266306 [(816,(.leaf0 1074266311)),(480,(.branch1 1074266119 816 (.branch1 1074266504 816 (.leaf0 1074266692))) )])))),(672,(.leaf0 1074266368))]))),(528,(.branch1 1074003970 816 (.branchN 1074004096 [(816,(.leaf0 1074004224)),(2256,(.branch1 1074004224 816
  (.branchN 1075052803 [(480,(.branch1 6494093510 2256 (.branch1 6494093318 816 (.leaf0 6494093768)))),(672,(.leaf0 1075052742))]) ))]))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004291)),(1392,(.branch1 5385748485 816 (.leaf0 5385748802))),(2160,(.branch1 1074004037 912 (.branch1 6459490437 816 (.leaf0 6459490758)))),(2256,(.branchN
  1074004288 [(2112,(.branch1 1074004352 816 (.branch1 1074004419 2256 (.branch1 1074004480 816 (.leaf0 1074004549))) )),(816,(.branch1 1074004352 2256 (.branch1 1074004416 816 (.branchN 1075839495 [(912,(.branch1 1075839049 912 (.branch1 10756293002 2256 (.branch1 10756292745 816 (.leaf0 10756293386))))),(1488,(.leaf0 1075839555))])))),(337,(.branch1 1074004355 2256 (.branch1 1074004416 816
  (.leaf0 1074004482))) )]))])),(672,(.leaf0 1074004227))]))),(721,(.branchN 1074004097 [(480,(.branch1 1074004096 816 (.branch1 1074790592 2256 (.branch1 1074790467 2256 (.branchN 1074790405 [(480,(.branchN 1074790661 [(912,(.branch1 1074790472 912 (.branch1 9681502409 2256 (.branch1 9681502600 816 (.leaf0 9681502921))))),(1488,(.leaf0 1074790915))])),(672,(.leaf0 1074790851) )]))))),(672,(.leaf0
  1074004160))])),(2840,(.leaf0 1074004096)),(2073,(.leaf0 1074004096))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-4160749568,268435456,-5100273664,134217728,134217728,268435456,268435456⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-3892314112,134217728,-5100273664,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074266241 912 (.branchN 1074266305 [(480,(.branch1 1074266368 2256 (.branch1 1074266180 2256 (.branchN 1074266117 [(480,(.branchN 1074266306 [(816,(.leaf0 1074266312)),(480,(.branch1 1074266120 816 (.branch1 1074266633 912 (.branchN
  1074266505 [(816,(.branch1 1074266821 912 (.branch1 1074266188 912 (.leaf0 13975945924)))),(480,(.leaf0 1074266763))]))))])),(672,(.leaf0 1074266564) )])))),(672,(.leaf0 1074266368))]))),(528,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074003970 816 (.branch1 1074004160 816 (.branchN 1075052740 [(480,(.branch1 1075052806 2256 (.branch1 1075052993 480 (.branch1 1075052550 816
  (.branch1 1075052745 816 (.branch1 1075053001 816 (.leaf0 1075053256))))) )),(672,(.leaf0 1075052928))]))))])),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.branch1 1074004290 912 (.branch1 1074004038 912 (.leaf0 7533232451)))),(1392,(.branch1 5385748485 816 (.branch1 5385748802 480 (.leaf0 5385748934))) ),(2160,(.branch1 1074004037 912 (.branch1
  6459490374 2256 (.branchN 6459490757 [(816,(.leaf0 6459490819)),(480,(.leaf0 6459490312))])))),(2928,(.leaf0 1074004289)),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1 1075577218 480 (.branchN 1075577283 [(816,(.leaf0 1075577408)),(2160,(.branch1 1075577413 480 (.leaf0 1075577479))),(2256,(.branchN 1075577285 [(912,(.branch1 1075576906 912 (.branch1 11829772811 2256
  (.branchN 11829772426 [(816,(.leaf0 11829773123)),(480,(.leaf0 11829772621))]) ))),(2640,(.leaf0 1075577162)),(1488,(.leaf0 1075577475))]))])))),(816,(.branch1 1074003974 816 (.branch1 1074004352 2256 (.branch1 1074004480 816 (.branchN 1076101699 [(816,(.leaf0 1076101760)),(2160,(.branch1 1076101762 480 (.leaf0 1076101825))),(2256,(.branchN 1076101704 [(912,(.branch1 1076101195 912 (.branch1
  12904038796 2256 (.branchN 12904038539 [(816,(.leaf0 12904039299) ),(480,(.leaf0 12904038734))])))),(2640,(.leaf0 1076101451)),(1488,(.leaf0 1076101827))]))]))))),(480,(.leaf0 1074003974) )]))])),(672,(.leaf0 1074004227))]))),(721,(.branchN 1074004097 [(480,(.branch1 1074004096 816 (.branch1 1074790592 2256 (.branch1 1074790467 2256 (.branchN 1074790405 [(480,(.branchN 1074790659 [(816,(.leaf0
  1074790912)),(2160,(.branch1 1074790917 480 (.leaf0 1074790977))),(2256,(.branchN 1074790661 [(912,(.branch1 1074790473 912 (.branch1 10755244234 2256 (.branch1 10755244233 912 (.branchN 10755244425 [(816,(.leaf0 10755244867)),(480,(.leaf0 10755244813))])) ))),(2640,(.leaf0 1074790409)),(1488,(.leaf0 1074790979))]))])),(672,(.leaf0 1074790851))]))))),(672,(.leaf0 1074004160) )])),(2840,(.leaf0
  1074004096)),(2073,(.leaf0 1074004096))])))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-3892314112,402653184,-5100273664,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074004097 912 (.branchN 1074004161 [(480,(.branch1 1074004224 2256 (.branch1 1074004036 2256 (.branchN 1074003973 [(480,(.branchN 1074004354 [(816,(.leaf0 1074004484)),(480,(.branch1 1074003976 816 (.branchN 1074004361 [(816,(.leaf0
  1074004612)),(480,(.leaf0 1074003978))])) )])),(672,(.branch1 1074004420 2256 (.leaf0 1074004480)))])))),(672,(.leaf0 1074004224)),(146,(.leaf0 1074004225))]))),(528,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004160 816 (.branch1 1074003970 816 (.branchN 1074004165 [(480,(.branch1 1074004038 2256 (.branch1 1074004420 480 (.branch1 1074003974 816 (.branch1 1074004425 816
  (.leaf0 1074004616) ))))),(672,(.leaf0 1074004352))]))))])),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004291)),(1392,(.branch1 5386801157 816 (.leaf0 5386801474)) ),(2160,(.branch1 1074004037 912 (.branch1 6459490374 2256 (.branch1 6459490625 912 (.leaf0 6461329927))))),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1
  1074004357 480 (.branchN 1074004418 [(912,(.branch1 1074004041 912 (.branch1 10754458122 2256 (.branchN 10754457737 [(816,(.leaf0 10754458371)),(480,(.leaf0 10754457932))])))),(2640,(.leaf0 1074004297)),(1488,(.leaf0 1074004547))]) ))),(816,(.branch1 1074003974 816 (.branch1 1074004352 2256 (.branch1 1074004480 816 (.branchN 1074004546 [(912,(.branch1 1074004426 912 (.branch1 11828199819 2256
  (.branchN 11828199562 [(816,(.leaf0 11828200259)),(480,(.leaf0 11828199757))])))),(2640,(.leaf0 1074004298)),(1488,(.leaf0 1074004611))]))) )),(480,(.leaf0 1074003974))]))])),(672,(.branch1 1074004227 2256 (.leaf0 1074004288)))]))),(721,(.branchN 1074004097 [(480,(.branch1 1074004096 816 (.branch1 1074004160 2256 (.branch1 1074004035 2256 (.branchN 1074003973 [(480,(.branchN 1074004229
  [(912,(.branch1 1074004040 912 (.branch1 9680715977 2256 (.branchN 9680716168 [(816,(.leaf0 9680716483)),(480,(.leaf0 9680715787))])) )),(2640,(.leaf0 1074003976)),(1488,(.leaf0 1074004483))])),(672,(.branch1 1074004419 2256 (.leaf0 1074004480)))]))))),(672,(.leaf0 1074004160)),(146,(.leaf0 1074004161) )])),(2840,(.leaf0 1074003970)),(2073,(.leaf0 1074004096))])))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-671088640,-4026531840,268435456,-5100273664,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-671088640,-3892314112,268435456,-5100273664,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))))

end M036.CoverShard73_0
