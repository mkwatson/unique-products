module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard74_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard74_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨2415919104,1610612736,-3758096384,2684354560,268435456,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨2415919104,1342177280,-4026531840,2684354560,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858)),(2592,(.leaf0 1074003970)),(144,(.leaf0 2147745920) ),(1872,(.branch1 1074004096 912 (.leaf0 3222011971))),(2640,(.branch1 1074266241 2832 (.leaf0 1074266304))),(1399,(.branchN 1074004096
  [(672,(.branch1 1074004161 2592 (.leaf0 1074003972))),(2208,(.leaf0 1074528259))])),(2738,(.branch1 2164785218 1248 (.leaf0 2164785345)))]))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858) ),(2592,(.branchN 1074004097 [(2592,(.branch1 1074004161 912 (.branch1 1074802945 2592 (.branch1 1074802816 672 (.branchN 1074802691 [(2304,(.leaf0 7534030855)),(816,(.branch1
  1074802951 816 (.leaf0 1074802823))),(1056,(.leaf0 1075585223))]))))),(912,(.branch1 1074536642 816 (.leaf0 1074536452)))])),(144,(.branch1 1074004096 816 (.branch1 1074536577 2592 (.branch1 1074536642 912 (.leaf0 1074536709) )))),(2448,(.leaf0 1074266240)),(1872,(.branchN 1074004096 [(816,(.branch1 1074004162 672 (.branch1 1074004225 2592 (.branch1 1074004224 816 (.branch1 1075331461 672
  (.branch1 1075331520 672 (.leaf0 1075331460))))))),(912,(.leaf0 3222011971))]) ),(2640,(.branch1 1074266241 2832 (.leaf0 1074266304))),(1399,(.branch1 1074004096 672 (.branch1 1074004161 2592 (.branch1 1074004160 816 (.branch1 1075064835 2592 (.branch1 1075064965 912 (.branchN 1075065284 [(816,(.branch1 1075065032 816 (.leaf0 1075065224))),(1056,(.leaf0 1075864067))]))))))),(2738,(.branch1
  2164785281 912 (.branch1 2164785345 2112 (.leaf0 2164785284) )))])))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858)),(2592,(.branch1 1074004097 2592 (.branch1 1074528449 912 (.branch1 1074802945 2592 (.leaf0
  1074802690))))),(144,(.branch1 1074004034 912 (.leaf0 3255042177)) ),(1872,(.branchN 1074004096 [(816,(.branch1 1074004162 672 (.leaf0 1074004224))),(912,(.leaf0 3221487683))])),(2640,(.branch1 1074004097 2832 (.leaf0 1074004035))),(1399,(.branch1 1074004096 672 (.branch1 1074004160 816 (.branch1 1074802881 2592 (.leaf0 1074802693))))),(2738,(.branch1 2164523074 1248 (.leaf0 2164523201)) )])))
  (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858)),(2592,(.branch1 1074004097 2592 (.branch1 1074004096 672 (.branch1 1074004161 912 (.branch1 1075065153 2592 (.leaf0 1075064838)))))),(144,(.branch1 2147745858 912 (.leaf0 3255042177)) ),(1872,(.branchN
  1074004096 [(816,(.branch1 1074004162 672 (.leaf0 1074004224))),(912,(.leaf0 3221487683))])),(2640,(.branch1 1074004097 2832 (.leaf0 1074004035))),(1399,(.branch1 1074004096 672 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(2738,(.branch1 2164523074 1248 (.leaf0 2164523139)))]) )))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨2415919104,1342177280,-3489660928,2684354560,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.branchN 1074004097 [(2592,(.branch1 1074528449 912 (.branch1 1074802945 2592 (.branch1 1074802816 672 (.branch1 1074802691 1056 (.leaf0 1074803141)))))),(912,(.branch1 1074536642 816 (.leaf0 1074536452)))])),(144,(.branch1 1074004096 816 (.branch1 1074536642 912 (.leaf0 1074536577)))
  ),(1872,(.branchN 1074004096 [(816,(.branch1 1074528450 672 (.leaf0 1074528512))),(912,(.branch1 1074528449 912 (.leaf0 1074528513)))])),(2640,(.branch1 1074266241 2832 (.leaf0 1074266304))),(1399,(.branch1 1074266241 912 (.branchN 1074266240 [(672,(.branch1 1074266369 2592 (.branch1 1074266368 816 (.leaf0 1075331269)))),(2208,(.leaf0 1074790657))]) )),(2738,(.branch1 2164785281 912 (.branch1
  2164785345 2112 (.leaf0 2164785284))))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858)),(2592,(.leaf0 1074003970)),(144,(.leaf0 2147745920)),(1872,(.branch1 1074004096 912 (.leaf0 3221487683))),(2640,(.branch1 1074004097 2832 (.leaf0 1074004160) )),(1399,(.branchN 1074004096 [(672,(.branch1
  1074004160 816 (.leaf0 1074802946))),(2208,(.leaf0 1074528259))])),(2738,(.branch1 2164523074 1248 (.leaf0 2164523139)))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 2147745858)),(2592,(.branch1 1074003970 2304 (.leaf0 3238264835))),(144,(.branch1 1074004096 816 (.branch1 1074536642 912 (.leaf0 1074536577) ))),(1872,(.branchN 1074004096 [(816,(.branch1 1074004162 672
  (.leaf0 1074004224))),(912,(.leaf0 3221487683))])),(2640,(.branch1 1074004097 2832 (.leaf0 1074004160))),(1399,(.branch1 1074004096 672 (.branch1 1074004160 816 (.branch1 1074802881 2592 (.leaf0 1074802693)))) ),(2738,(.branch1 2164523074 1248 (.leaf0 2164523139)))]))))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨2415919104,1879048192,-3758096384,2684354560,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.branch1 1074003970 2304 (.leaf0 3238264835))),(144,(.branch1 1074004034 912 (.leaf0 3255042177))),(336,(.leaf0 1074004097)),(1872,(.branchN 1074004096 [(816,(.branch1 1074004162 672 (.branch1 1074004225 2592 (.leaf0 1074004101))) ),(912,(.leaf0
  3222011971))])),(2640,(.branch1 1074266241 2832 (.leaf0 1074266304))),(1399,(.branch1 1074004097 912 (.branchN 1074004096 [(672,(.branch1 1074004225 2592 (.branch1 1074004165 1056 (.leaf0 1075323269)))),(2208,(.leaf0 1074003972))]))),(2738,(.branch1 2164785281 912 (.branch1 2164785345 2112 (.leaf0 2164785284)) ))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0
  1074004034)),(2592,(.branch1 1074003970 2304 (.leaf0 3238264835))),(144,(.branch1 1074004034 912 (.leaf0 3255042177))),(1872,(.branchN 1074004096 [(816,(.branch1 1074004162 672 (.branch1 1074004225 2592 (.branch1 1074004224 816 (.leaf0 1075331077))))),(912,(.leaf0 3221487683) )])),(2640,(.branchN 1074004097 [(2832,(.branch1 1074004160 816 (.leaf0 1074004227))),(5912,(.leaf0
  1074004099))])),(1399,(.branchN 1074004096 [(672,(.branch1 1074004161 2592 (.branch1 1074004160 816 (.leaf0 1075064836)))),(2208,(.branch1 1074004097 912 (.branchN 1074003971 [(2592,(.leaf0 5385748485)),(2640,(.leaf0 1074004101))])) ),(2936,(.leaf0 1074004160))])),(2738,(.branch1 2164523074 1248 (.leaf0 2164523075)))])))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(2112,(.leaf0 1074004034)),(2592,(.branch1 1074003970 2304 (.leaf0 3238264835))),(144,(.leaf0 1074004096)),(336,(.leaf0 1074004097)),(1872,(.branchN 1074004096 [(816,(.branch1 1074528450 672 (.leaf0 1074528512)) ),(912,(.leaf0 3222011971))])),(2640,(.branch1 1074266241 2832 (.leaf0 1074266304))),(1399,(.branchN 1074266240 [(672,(.branch1 1074266305 2592 (.branch1 1074266304 816 (.leaf0
  1075064836)))),(2208,(.leaf0 1074528449))])),(2738,(.branch1 2164785281 912 (.branch1 2164785345 2112 (.leaf0 2164785284))) )]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.leaf0 1074003970)),(144,(.leaf0 1074004096)),(336,(.branch1 1074004034 912 (.branch1 3238264961 1490 (.leaf0 3238264964)))),(1872,(.branchN 1074004096 [(816,(.branch1 1074004162 672
  (.leaf0 1074004224))),(912,(.leaf0 3221487683))])),(2640,(.branch1 1074004096 1488 (.leaf0 1074004035) )),(1399,(.branchN 1074004096 [(672,(.branch1 1074004161 2592 (.leaf0 1074003972))),(2208,(.leaf0 1074528449))])),(2738,(.branch1 2164523137 912 (.branchN 2164523201 [(2112,(.leaf0 2164523140)),(2592,(.leaf0 2164523266))])))]))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2415919104,1342177280,-3758096384,2684354560,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))

end M036.CoverShard74_2
