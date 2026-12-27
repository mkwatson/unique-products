module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard17_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard17_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-4026531840,268435456,5100273664,-536870912,268435456,268435456,268435456,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,268435456,5100273664,-805306368,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097) ),(1056,(.leaf0 1074004097)),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(480,(.branch1 1074004164 2592 (.leaf0
  1074004037))),(672,(.branchN 1074004161 [(2976,(.branch1 1074004288 288 (.leaf0 1074004038))),(912,(.branchN 1074004289 [(912,(.branchN 1074004290 [(2592,(.leaf0 1074004039)),(912,(.branchN 1074004167 [(2592,(.leaf0 1074004296)),(912,(.leaf0 1074004040))]))])),(2264,(.leaf0 1074004294))]) )]))]))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201))),(337,(.leaf0 1074003970)),(434,(.branch1
  1074270336 816 (.leaf0 1074270400))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004097 912 (.leaf0 1074532480)) )])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branch1 1074004097 1488 (.leaf0 1074004160))),(2592,(.branch1 1074003970
  672 (.branchN 1074004097 [(480,(.branch1 1074004164 2592 (.leaf0 1074004037))),(672,(.branchN 1074004161 [(2976,(.leaf0 1074004288)),(912,(.branch1 1074004289 912 (.branchN 1074004290 [(2592,(.leaf0 1074004039)),(912,(.branch1 1074004167 912 (.leaf0 1074004040)) )])))]))]))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1
  1074532546 816 (.branch1 1074532355 672 (.branch1 1074532548 672 (.branch1 1074532358 816 (.branch1 1074532614 816 (.leaf0 1074532864)))) )))),(434,(.branch1 1074270336 816 (.branchN 1074270400 [(816,(.leaf0 1074270464)),(2592,(.leaf0 1074270464))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004097 912 (.branchN 1074532480 [(816,(.leaf0 1074532608)),(2592,(.leaf0
  1074532608))]) )),(1256,(.leaf0 1074003970))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.leaf0 1074004097)),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN 1074004161
  [(2976,(.branch1 1074004288 288 (.leaf0 1074004038))),(912,(.branchN 1074004292 [(816,(.leaf0 1074004102)),(2592,(.branch1 1074004352 288 (.leaf0 1074004295) ))]))])))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201))),(337,(.leaf0 1074003970)),(434,(.branch1 1074270336 816 (.leaf0 1074270400))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963)) ),(1970,(.branch1 1074004097 912 (.leaf0
  1074532480)))])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branch1 1074004097 1488 (.leaf0 1074004160))),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN 1074004161 [(2976,(.leaf0 1074004288)),(912,(.branchN 1074004292 [(816,(.leaf0
  1074004102)),(2592,(.leaf0 1074004352))]) )])))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1 1074532546 816 (.branch1 1074532355 672 (.branch1 1074532548 672 (.branch1 1074532358 816 (.branch1 1074532614 816 (.leaf0 1074532864)))))) )),(434,(.branch1 1074270336 816 (.branchN 1074270400 [(816,(.leaf0
  1074270464)),(2592,(.leaf0 1074270464))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004097 912 (.branchN 1074532480 [(816,(.leaf0 1074532608)),(2592,(.leaf0 1074532608))])))]) )))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-4160749568,268435456,5100273664,-268435456,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3892314112,134217728,5100273664,-268435456,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branch1 1074004097 1488 (.leaf0 1074004160))),(2592,(.branch1 1074003970 672 (.branchN 1074004161 [(2976,(.leaf0 1074004224)),(912,(.branch1 1074004225 912 (.branchN 1074004097 [(480,(.leaf0 1074004166)),(672,(.branchN 1074004226 [(2592,(.leaf0
  1075593287)),(912,(.branch1 1074004167 912 (.leaf0 1074004040)))]) )])))]))),(144,(.branch1 1074004034 2112 (.leaf0 1074004161))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1 1074532546 816 (.branch1 1074532355 672 (.branch1 1074532548 672 (.branch1 1074532358 816 (.branch1 1074532422 2592 (.leaf0 1074532871))))) ))),(434,(.branch1 1074270336 816 (.branchN 1074270400
  [(816,(.leaf0 1074270464)),(2592,(.leaf0 1074270464))]))),(1202,(.branch1 1074004034 912 (.leaf0 1074004099))),(1970,(.branch1 1074004097 912 (.branchN 1074532480 [(816,(.leaf0 1074532608)),(2592,(.leaf0 1074532608))])) ),(1256,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branch1 1074004097 1488 (.branch1 1074004160 2592 (.leaf0
  1074004100)))),(2592,(.branch1 1074003970 672 (.branchN 1074004161 [(2976,(.leaf0 1074004224)),(912,(.branch1 1074004225 912 (.branch1 1075069250 672 (.branchN 1075069186 [(2592,(.leaf0 1075593287)),(912,(.branch1 1075069127 912 (.leaf0 1075069000)))])) ))]))),(144,(.branch1 1074004034 2112 (.leaf0 1074003971))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1 1074003971 672
  (.branch1 1074004160 816 (.branch1 1074004162 816 (.branch1 1074003974 672 (.branch1 1074004229 912 (.branch1 1074004487 816 (.branch1 1074004483 912 (.leaf0 1076396681)))))) )))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(2112,(.leaf0 1074004225)),(816,(.leaf0 1074004224)),(2592,(.leaf0 1074004224))]))),(1202,(.branch1 1074004034 912 (.leaf0 1074004099))),(1970,(.branch1 1074004097
  912 (.branchN 1074004096 [(2112,(.leaf0 1074004225)),(816,(.leaf0 1074004224) ),(2592,(.leaf0 1074004224))]))),(1256,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-3892314112,402653184,5100273664,-268435456,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(1056,(.branch1 1074004097 1488 (.leaf0 1074004160)) ),(2592,(.branch1 1074003970 672 (.branch1 1074004097 672 (.branchN 1074004161 [(2976,(.leaf0 1074004288)),(912,(.branch1 1074004289
  912 (.branch1 1074004292 2592 (.leaf0 1075597760))))])))),(144,(.branch1 2164523074 2112 (.leaf0 2164523201))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1 1074532546 816 (.branch1 1074532355 672 (.branch1 1074532548 672 (.branch1 1074532673 912 (.branch1 1074532806 816 (.branch1 1074532422 2592 (.leaf0 1074532936)) ))))))),(434,(.branch1 1074270336 816 (.branchN 1074270400
  [(816,(.leaf0 1074270464)),(2592,(.leaf0 1074270464))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963)) ),(1970,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004160)),(337,(.leaf0 1074003971))]))])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0
  1074004097)),(1056,(.branch1 1074004097 1488 (.branch1 1074004160 2592 (.leaf0 1074004100)))),(2592,(.branchN 1074004097 [(480,(.leaf0 1074003970) ),(672,(.branch1 1074003970 672 (.branchN 1074004225 [(2976,(.leaf0 1074004288)),(912,(.branch1 1074004289 912 (.branch1 1075335491 2592 (.leaf0 1075597760))))]))),(912,(.leaf0 1074004162))])),(144,(.branch1 2164523074 2112 (.leaf0
  2164523201))),(337,(.leaf0 1074003970)),(439,(.branch1 1074004096 2592 (.branch1 1074003971 672 (.branch1 1074004162 816 (.branch1 1074004225 912 (.branch1 1074003973 672 (.branch1 1074004359 816 (.branch1 1074004355 912 (.leaf0 1076126280) )))))))),(434,(.branch1 1074004096 816 (.branchN 1074004160 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1074004100 672 (.branch1
  1074004227 672 (.branchN 1074004291 [(2976,(.leaf0 1075851776)),(912,(.leaf0 1074004224))])) )))]))),(1202,(.branch1 1074004034 912 (.leaf0 3238264963))),(1970,(.branch1 1074004097 912 (.branchN 1074004096 [(816,(.leaf0 1074004224)),(2592,(.branch1 1074003972 672 (.branch1 1074004164 672 (.branch1 1074004225 672 (.branch1 1074004226 672 (.branch1 1074003976 672 (.leaf0 1074004233)))))
  ))])))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-4026531840,268435456,5100273664,-268435456,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-3892314112,268435456,5100273664,-268435456,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))))

end M036.CoverShard17_4
