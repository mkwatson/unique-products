module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard7_5`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard7_5
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2415919104,-1610612736,5368709120,-3221225472,268435456,536870912,1073741824,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-1879048192,5368709120,-3221225472,268435456,268435456,1073741824,1073741824⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034)),(480,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(2592,(.branch1 1074004035 912 (.branch1 1074004164 816 (.leaf0
  1075065154)))),(2640,(.leaf0 3255042115)),(337,(.leaf0 1074003971)),(1778,(.leaf0 1074004162))])),(2784,(.branch1 1074003970 672 (.branch1 1074004034 912 (.leaf0 1074004164) ))),(672,(.branchN 1074004096 [(2592,(.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.leaf0 4312006788))])),(2640,(.leaf0 1074004161))])),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074004096)),(146,(.leaf0
  1074004097)),(914,(.leaf0 1074004097)),(483,(.leaf0 1074003970) )]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(337,(.leaf0 1074003971)),(1778,(.leaf0 1074003971))])),(672,(.branch1 1074004096 2592 (.branchN 1074004035 [(2592,(.leaf0 1074004224)),(912,(.leaf0
  4345561220))]))),(630,(.branch1 1074003970 672 (.branch1 1074004099 816 (.leaf0 4345561155)) )),(1441,(.branch1 1074003970 816 (.leaf0 3255042114))),(914,(.leaf0 1074004097))]))) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 1074004034 [(2112,(.leaf0
  1074004161)),(2592,(.branch1 1074004035 912 (.branch1 1074004164 816 (.leaf0 1074004290))) ),(336,(.leaf0 3238264899)),(337,(.branch1 1074004160 816 (.branch1 1074003971 672 (.branch1 1074003973 816 (.branch1 6476267842 2592 (.branch1 6476267911 912 (.leaf0 6476267848))))))),(1778,(.branch1 1074003971 816 (.branch1 4328784064 2592 (.leaf0 4328784133))))])),(2784,(.branch1 1074003970 672
  (.branch1 1074004034 912 (.leaf0 1074004164) ))),(672,(.branch1 1074004096 2592 (.branchN 1074004035 [(2592,(.branchN 1074004036 [(912,(.branch1 1074004101 2592 (.branchN 1074004224 [(2304,(.leaf0 1075580935)),(816,(.branch1 1074004421 816 (.leaf0 1075839427))),(1056,(.leaf0 7533232263)),(2592,(.leaf0 1074004416))]))),(2640,(.leaf0 1074004037))])),(912,(.leaf0 4312006788) )]))),(630,(.branch1
  1074003970 480 (.leaf0 3238264960))),(1441,(.leaf0 1074004096)),(914,(.leaf0 1074004097)),(2450,(.leaf0 2164523074)),(483,(.leaf0 1074004097))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 3238264899)),(337,(.branch1 2164523200 816 (.leaf0 4328784130) )),(1778,(.leaf0 2164523202))])),(672,(.branchN 1074004096
  [(2592,(.branchN 1074004035 [(2592,(.branchN 1074004224 [(2304,(.leaf0 1075056645)),(816,(.branch1 1074004288 816 (.leaf0 1075315011))),(1056,(.leaf0 5385748613)),(2592,(.leaf0 1074004288))])),(912,(.leaf0 4312006788))])),(2448,(.leaf0 1074003971) )])),(630,(.branch1 1074004096 816 (.branch1 1074003970 672 (.branch1 1074003972 816 (.leaf0 5436080196))))),(1441,(.branch1 1074003970 816 (.branch1
  3255042179 912 (.leaf0 3255042305)))),(914,(.leaf0 1074004097)),(2450,(.leaf0 2164523074))])))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201) ),(337,(.leaf0 3255042051)),(1778,(.leaf0 2164523202))])),(672,(.branch1 1074004096 2592 (.branch1 1074004035 2592 (.branchN 1074004224 [(2304,(.leaf0
  1075056960)),(2592,(.leaf0 1074004288))])))),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074003970)),(914,(.leaf0 1074004097))]) )) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN
  1074004034 [(2112,(.leaf0 1074004161)),(337,(.leaf0 1074003971)),(1778,(.leaf0 1074003971))])),(672,(.branch1 1074004096 2592 (.branch1 1074004035 2592 (.branch1 1074004036 912 (.branch1 1074004101 2592 (.branchN 1074004224 [(2304,(.leaf0 1075580935)),(816,(.leaf0 1074004419)),(2592,(.leaf0 1074004416))]) ))))),(630,(.leaf0 1074003970)),(1441,(.leaf0 1074004096)),(914,(.leaf0 1074004097))]))))
  (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-1342177280,5368709120,-3221225472,268435456,268435456,1073741824,1073741824⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201) ),(336,(.leaf0
  2164523075)),(337,(.branch1 2164523200 816 (.leaf0 4328784130))),(1778,(.leaf0 2164523202))])),(672,(.branch1 1074004096 2592 (.branchN 1074004035 [(2592,(.branchN 1074004224 [(2304,(.leaf0 1075056645)),(816,(.branch1 1074004288 816 (.leaf0 1075315011))),(1056,(.leaf0 1074004101)),(2592,(.leaf0 1074004288))])),(912,(.leaf0 1074004100) ),(2448,(.leaf0 1074003972))]))),(630,(.branch1 1074003970
  480 (.leaf0 3238264960))),(1441,(.leaf0 1074004096)),(914,(.leaf0 1074004097))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1))

end M036.CoverShard7_5
