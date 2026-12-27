module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard19_5`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard19_5
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2415919104,-1610612736,3758096384,-3758096384,268435456,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-1879048192,3489660928,-4026531840,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(1872,(.branch1 1074004097 912 (.leaf0 1074532545)) ),(1399,(.branch1 1074003970 672 (.leaf0 1074004035))),(1778,(.leaf0 1074004096)),(2738,(.leaf0 1074270337)),(2162,(.leaf0 2147745858)),(639,(.leaf0 1074004096))]))) (.leaf
  .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 1074004034 [(336,(.leaf0 3238264899)),(337,(.leaf0 1074003971)),(1778,(.leaf0 1074004160))]) ),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074794752)),(912,(.branch1 4312006788 2640 (.leaf0 4312006979)))])),(2640,(.branch1 1074003971 1488 (.leaf0 1074004161)))])),(630,(.leaf0
  1074003970)),(1441,(.leaf0 1074004096)),(146,(.leaf0 1074004034)),(914,(.branch1 1074004097 2400 (.leaf0 1074532355)) ),(1976,(.leaf0 1074270336))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 1074004034 [(337,(.leaf0 1074003971)),(1778,(.leaf0 1074004160))])),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0
  1074794752)),(912,(.branch1 4312006788 2640 (.leaf0 4312006979)))])),(2640,(.branch1 1074003971 1488 (.leaf0 1074004161)) )])),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(146,(.leaf0 1074004034)),(914,(.branchN 1074004097 [(2400,(.leaf0 1074532355)),(1016,(.leaf0 1074536579))])),(1976,(.leaf0 1074270337)),(357,(.leaf0 1074003970)),(1408,(.leaf0 1074004097))]))))) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(336,(.leaf0 3238264899) ),(337,(.branch1 2164523200 816 (.leaf0 4328784130))),(1778,(.leaf0 2164523202))])),(672,(.branchN 1074004034 [(2592,(.leaf0 1074532544)),(912,(.leaf0 3238264963)),(2640,(.leaf0 3221487683)),(337,(.leaf0
  1074003971))])),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(146,(.leaf0 2147745858) ),(914,(.branch1 1074004097 2400 (.leaf0 1074532355))),(1976,(.leaf0 1074270337))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(480,(.branch1 2164523074 337 (.leaf0 3255042240))),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074794752)),(912,(.branch1 4312006788 2640 (.leaf0 4312006979)) )])),(2640,(.branch1 1074003971 1488 (.leaf0 1074004161)))])),(630,(.leaf0 1074003970)),(146,(.leaf0 1074004034)),(914,(.branch1 1074004097 2400 (.leaf0 1074532544))),(1976,(.leaf0 1074270274))]))) (.leaf
  .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-1879048192,3489660928,-3489660928,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034) ),(480,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(912,(.leaf0 3238264899)),(336,(.leaf0 3238264899)),(2640,(.leaf0 3255042115)),(337,(.branch1 1074004160 816 (.leaf0 1074004226))),(1778,(.branch1 1074003971 816 (.leaf0 4328783939)))])),(1248,(.leaf0
  2164523074)),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.branch1 4312006788 2640 (.leaf0 4312006979) ))])),(2640,(.branch1 1074004161 480 (.leaf0 1074004225)))])),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(146,(.leaf0 1074004034)),(914,(.branch1 1074004097 2400 (.leaf0 1074003971))),(1976,(.leaf0 1074004097))]) )) (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 3238264899)),(337,(.branchN 2164523200 [(816,(.leaf0 4328784130)),(912,(.leaf0 2164523076))])),(1778,(.branch1 2164523011 816 (.leaf0 2164523075)))])),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.branch1 4312006788 2640 (.leaf0 4312006979)))])
  ),(2640,(.branch1 1074004161 480 (.leaf0 4312006788)))])),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(146,(.leaf0 2147745858)),(914,(.leaf0 1074004097))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 3238264899)),(337,(.branch1 3255042240 816 (.leaf0 3255042306)) ),(1778,(.branch1
  2164523011 816 (.leaf0 4345561155)))])),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.branch1 4312006788 2640 (.leaf0 4312006979)))])),(2640,(.leaf0 1074004161))])),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(146,(.leaf0 1074004097) ),(914,(.branch1 1074004097 2400 (.leaf0 1074004160))),(1976,(.leaf0 1074004096))]))) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 3238264899)),(337,(.branch1 2164523200 816 (.leaf0 2164523266))),(1778,(.branch1 2164523011 816 (.leaf0 2164523202)))]) ),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.branch1 4312006788 2640
  (.leaf0 4312006979)))])),(2640,(.leaf0 1074004161))])),(1441,(.leaf0 1074003970)),(146,(.leaf0 1074004097)),(914,(.leaf0 1074004097))])))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-1879048192,4026531840,-3758096384,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034) ),(480,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(336,(.leaf0 3238264899)),(2640,(.leaf0 3255042115)),(337,(.branch1 1074004160 816 (.leaf0 1074004226))),(1778,(.leaf0 1074004160))])),(672,(.branchN
  1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.leaf0 4312006788))])),(2640,(.leaf0 1074004161))]) ),(630,(.branch1 1074003970 480 (.leaf0 3238264960))),(1441,(.leaf0 1074003970)),(146,(.leaf0 1074004097)),(914,(.branch1 1074004097 2400 (.leaf0 1074003971))),(1976,(.leaf0 1074004097))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034)),(480,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(2640,(.leaf0 3255042115) ),(337,(.leaf0 1074003971)),(1778,(.leaf0 1074004162))])),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.leaf0 4345561220))])),(2640,(.leaf0 1074004161))])),(630,(.leaf0 1074003970)),(1441,(.leaf0
  1074003970)),(146,(.leaf0 1074004097)),(914,(.branch1 1074004097 2400 (.leaf0 1074532355) )),(1976,(.leaf0 1074270337))]))) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 2147745858)),(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0
  3238264899)),(2640,(.leaf0 3255042115)),(337,(.branch1 2164523200 816 (.leaf0 4328784130))),(1778,(.leaf0 2164523202) )])),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.leaf0 4312006788))])),(2640,(.leaf0 1074004161))])),(630,(.branch1 1074003970 480 (.leaf0 3238264960))),(1441,(.leaf0 1074003970)),(146,(.leaf0 2147745921)),(914,(.leaf0 1074004097))])
  )) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(337,(.leaf0 3255042051)),(1778,(.leaf0 2164523202))])),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0
  1074004224)),(912,(.leaf0 4312006788))])),(2640,(.leaf0 1074004161))]) ),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(146,(.leaf0 1074004097)),(914,(.leaf0 1074004097))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-1342177280,3758096384,-3758096384,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 2164523075)),(337,(.branchN 2164523200 [(816,(.leaf0 4328784130) ),(912,(.leaf0 2164523265))])),(1778,(.branch1 2164523202 480 (.leaf0 2164523265)))])),(672,(.branchN 1074004034 [(2112,(.leaf0
  1074004161)),(816,(.leaf0 1074004160)),(2592,(.branchN 1074004160 [(816,(.leaf0 1074802944)),(1056,(.leaf0 1074790657))])),(912,(.leaf0 3238264963)),(2640,(.leaf0 3221487683) ),(337,(.leaf0 1074003971))])),(2208,(.leaf0 1074004096)),(630,(.branchN 1074003970 [(480,(.leaf0 3238264899)),(672,(.branch1 1074004099 816 (.branch1 1074004227 2592 (.branch1 1075069249 672 (.branch1 1075069252 672
  (.branch1 1075069248 816 (.leaf0 1075069447))))))),(2208,(.leaf0 1074004160))]) ),(1441,(.branch1 1074003970 816 (.leaf0 1074004099))),(146,(.leaf0 2147745858)),(914,(.leaf0 1074004097))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2415919104,-1879048192,3758096384,-3758096384,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2415919104,-1879048192,3489660928,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))

end M036.CoverShard19_5
