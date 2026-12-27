module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard130_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard130_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,-3221225472,5368709120,-1073741824,536870912,1073741824,1073741824,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-3758096384,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-2684354560,4831838208,-1610612736,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(1200,(.branch1 1074004034 1248
  (.leaf0 1074003971))),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449) ),(2208,(.leaf0 1074003971)),(1970,(.branch1 1074536640 2496 (.branch1 1074802755 1392 (.leaf0 1074802949))))])),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(481,(.leaf0 1074266114)),(1874,(.leaf0 1074266241))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split
  ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(1200,(.leaf0 1074004034)),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(2208,(.leaf0
  1074003971)),(1296,(.branch1 1074003971 3024 (.branch1 1074004226 1296 (.leaf0 1074004037)))),(1970,(.branch1 1074532544 2496 (.branch1 1074532419 1392 (.branch1 1074532613 2496 (.leaf0 1074532741)))))]) ),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(1874,(.leaf0 1074266241))]))))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034)),(480,(.branchN 1074004096 [(2112,(.leaf0 1074004161)),(1872,(.leaf0 1074003971)),(1778,(.leaf0 1074004160)),(2738,(.branch1 3222016067 912 (.branch1 3222016192 816 (.branch1 3222016132 2112 (.leaf0 3222016387)) )))])),(1248,(.leaf0 1074004034)),(2784,(.branch1 1074003970 480 (.leaf0
  1074004035))),(1441,(.leaf0 1074003970)),(914,(.leaf0 1074004097))]))) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034)),(480,(.branchN 1074004096 [(2112,(.leaf0 1074004161)),(1872,(.leaf0 1074003971) ),(2738,(.branch1 3222016192 816 (.branch1 3222016067 912 (.branch1 3222016193 1248 (.leaf0 3222016070)))))])),(1248,(.leaf0
  1074004034)),(2784,(.branch1 1074003970 480 (.leaf0 3255042115))),(914,(.leaf0 1074004097))]))) (.leaf .outsideGeom)))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034) ),(1200,(.leaf0 1074004034)),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(2208,(.leaf0 1074003971)),(1296,(.branch1 1074003971 3024 (.branch1 1074004226 1296 (.leaf0
  1074004037)))),(1970,(.branch1 1074532544 2496 (.branch1 1074532419 1392 (.branch1 1074532545 1200 (.leaf0 1074532422))))),(626,(.leaf0 1074004160))]) ),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(1297,(.leaf0 1074004096)),(1874,(.leaf0 1074266241)),(1449,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨0,by decide⟩ (.split ⟨1,by
  decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 1074004034 1392 (.leaf0 3255042115) )),(1200,(.leaf0 1074004034)),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(2208,(.leaf0 1074003971)),(1296,(.branch1 1074003971 3024 (.leaf0
  1074004035))),(1970,(.branch1 3222020288 2496 (.branch1 3222286403 1392 (.leaf0 3222286597))))])),(918,(.branch1 1074004096 2496 (.leaf0 1074004160)) ),(919,(.branch1 2148012160 2496 (.leaf0 2148278338))),(2450,(.leaf0 1074004034)),(1874,(.leaf0 1074266241)),(1449,(.leaf0 1074003970)),(2181,(.leaf0 1074003970)),(1408,(.leaf0 1074003970))]))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split
  ⟨2,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(1200,(.leaf0 1074004034)),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449) ),(2208,(.leaf0 1074003971)),(1296,(.branch1 1074003971 3024 (.branch1 1074004226 1296 (.leaf0 1074004037)))),(1970,(.branch1 1074536640 2496 (.branch1 1074802755 1392 (.branch1 1074802821 1248 (.leaf0
  1074803075)))))])),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(1874,(.leaf0 1074266241) )]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(1200,(.leaf0 1074004034)),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(2208,(.leaf0 1074003971)),(1296,(.branch1 1074003971 3024
  (.branch1 1074004226 1296 (.leaf0 1074004037)))),(1970,(.branch1 1074536640 2496 (.branch1 1074536515 1392 (.branch1 1074536709 2496 (.leaf0 1074536644)) ))),(626,(.leaf0 1074004160))])),(918,(.branch1 1074003970 2736 (.leaf0 1074004035))),(1297,(.leaf0 1074004096)),(1874,(.leaf0 1074266241)),(1449,(.leaf0 1074003970))])))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-2684354560,4831838208,-536870912,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(1200,(.branch1 1074004034 1248 (.leaf0 1074003971))),(2736,(.branch1 1074004096
  1248 (.leaf0 1074528449))),(1874,(.leaf0 1074266241))]))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 1074004034 1392 (.leaf0 3255042115))),(1200,(.branch1 1074004034 1248 (.leaf0 1074003971)) ),(2736,(.branch1 1074004096 528 (.leaf0 1074004160))),(2450,(.leaf0 1074004034))]))))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 1074004034 1392 (.leaf0 3255042115))),(1200,(.branch1 1074004034 1248 (.leaf0 1074003971))),(2736,(.branchN 1074004096 [(1248,(.leaf0 1074528449)),(2208,(.leaf0 1074003971)),(1296,(.leaf0 1074004035) ),(1970,(.branch1 1074536640 2496 (.branch1 1074802755 1392 (.branch1 1074802949 2496 (.leaf0
  1074803072))))),(626,(.leaf0 1074004160))])),(3024,(.leaf0 1074003970)),(918,(.branch1 1074004096 2496 (.leaf0 1074004160))),(481,(.leaf0 1074266114)),(1297,(.leaf0 1074004096)),(919,(.branch1 1074270274 1392 (.leaf0 3238531200) )),(2450,(.leaf0 1074004034)),(1874,(.leaf0 1074266241)),(1449,(.leaf0 1074003970)),(2181,(.leaf0 1074003970))]))) (.leaf (.closed ⟨1,by decide⟩ (.branchN 1074003969
  [(2112,(.branch1 1074004034 1392 (.leaf0 3255042115))),(1200,(.branch1 1074004034 1248 (.leaf0 1074003971))),(2736,(.branchN 1074004097 [(624,(.leaf0 1074528448)),(1392,(.leaf0 1074004096) ),(3024,(.leaf0 1074003971))])),(3024,(.leaf0 1074003970)),(481,(.leaf0 1074266114)),(2450,(.leaf0 1074004034))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩
  (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.branch1 1074004034 912 (.leaf0 3255042115) )),(480,(.branch1 1074004096 1778 (.leaf0 1074004160))),(1248,(.branch1 1074004034 2112 (.leaf0
  1074003971))),(1488,(.leaf0 1074003970)),(1441,(.leaf0 1074004096)),(338,(.leaf0 1074004034))])))))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-2684354560,5905580032,-1073741824,536870912,536870912,536870912,1073741824⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-3758096384,-2684354560,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-2684354560,4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)))

end M036.CoverShard130_2
