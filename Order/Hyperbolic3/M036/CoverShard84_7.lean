module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard84_7`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard84_7
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2415919104,-536870912,5368709120,-1073741824,268435456,536870912,1073741824,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-805306368,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523137 912 (.branchN 2164523010
  [(816,(.branchN 2164523136 [(2592,(.leaf0 2164523013) ),(2448,(.leaf0 2164523330)),(2640,(.leaf0 2164523269))])),(2256,(.branchN 2164523266 [(192,(.branch1 2165576001 480 (.leaf0 2165575749))),(816,(.leaf0 2164523328))]))]))),(672,(.branch1 1074004034 2592 (.branchN 1074004096 [(2592,(.branchN 1074004097 [(2976,(.branch1 1074004288 816 (.leaf0 1074004354))),(912,(.branch1 1074004289 912
  (.branchN 1074004290 [(816,(.branchN 1074004167 [(2112,(.leaf0 1074004481) ),(816,(.branch1 1074004480 816 (.branch1 1076101698 2592 (.branch1 1076400776 672 (.branch1 1076400768 816 (.branch1 1076400651 816 (.branch1 1076400781 672 (.branch1 1076400644 672 (.leaf0 1076401095))))))))),(2592,(.leaf0 1074004040))])),(2592,(.branch1 1074004416 816 (.leaf0 1074004482)) ),(2256,(.leaf0
  1074004039))]))),(348,(.leaf0 1074004290)),(1410,(.branch1 1074004037 912 (.branch1 1074004288 2592 (.leaf0 1074004289))))])),(2448,(.leaf0 1074004164))]))),(1441,(.leaf0 1074004096) )]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-805306368,4831838208,-536870912,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523137 912 (.branchN 2164523010 [(816,(.branchN 2164523136 [(2592,(.leaf0 2164523330)),(2640,(.leaf0 2164523205)),(1394,(.leaf0 2165580097)),(2162,(.branch1 2164523269 912
  (.leaf0 2164523142) ))])),(2256,(.branchN 2164523136 [(2592,(.leaf0 2164523330)),(1394,(.leaf0 2165580097)),(2162,(.branch1 2164523077 912 (.leaf0 2164523142)))]))]))),(672,(.branch1 1074004034 2592 (.branchN 1074004096 [(2592,(.branchN 1074004097 [(2976,(.branch1 1074004288 816 (.leaf0 1075335554))),(912,(.branch1 1074004289 912 (.branchN 1074004290 [(816,(.branchN 1074004359 [(816,(.branch1
  1074003976 672 (.branch1 1074003977 816 (.branch1 1074004170 672 (.branchN 1074004299 [(816,(.leaf0 1074003980) ),(2592,(.leaf0 1074004736))]))))),(1488,(.leaf0 1074004482)),(2256,(.leaf0 1074004040))])),(2592,(.branch1 1074004416 816 (.leaf0 1075868162))),(1488,(.leaf0 1074004167)),(2256,(.leaf0 1074004039) )]))),(348,(.leaf0 1074004290)),(1410,(.branch1 1074004037 912 (.leaf0
  1074004289))),(632,(.leaf0 5368971333))])),(2448,(.leaf0 1074003972))]))),(1441,(.leaf0 1074004096))]) )) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(2640,(.leaf0 2164523137)),(2162,(.leaf0 2164523201))])),(672,(.branchN 1074004034 [(1056,(.leaf0 1074536641)),(2592,(.branchN 1074004096 [(2592,(.branchN 1074004097
  [(912,(.branch1 1074004289 912 (.branchN 1074004290 [(816,(.branch1 1074004359 816 (.branch1 1074003976 672 (.branch1 1074003977 816 (.branchN 1074004170 [(672,(.branch1 1074004299 816 (.leaf0 1074004364))),(912,(.leaf0 1076634305))])))) ),(2256,(.leaf0 1074004295))]))),(1410,(.branch1 1075052864 2592 (.branch1 1075052928 816 (.branch1 1075052613 912 (.leaf0 1075052871))))),(632,(.leaf0
  5368971333))])),(2448,(.leaf0 1074003972))]))]) ),(1441,(.leaf0 1074004096))]))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split
  ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523136 2640 (.leaf0 2164523075))),(672,(.branchN 1074004034 [(1056,(.leaf0 1074536641) ),(2592,(.branchN 1074004096 [(2592,(.branchN 1074004097 [(912,(.branch1 1074004290 816 (.branch1 1074004289 912 (.leaf0 1074004422)))),(1410,(.leaf0 1075052865))])),(2448,(.leaf0 1074003972))]))])),(1441,(.leaf0
  1074004096))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523137 [(912,(.branchN 2164523202 [(192,(.branch1 2164523140 912 (.leaf0 5385748613) )),(816,(.branchN 2164523136 [(912,(.leaf0 2164523077)),(2162,(.leaf0
  2164523329))]))])),(1488,(.leaf0 2164523011))])),(672,(.branchN 1074266178 [(816,(.leaf0 1074266304)),(1056,(.leaf0 1074536641)),(2592,(.branchN 1074266240 [(2592,(.branchN 1074266241 [(912,(.branch1 1074266433 912 (.branchN 1074266434 [(816,(.branch1 1074266503 816 (.branch1 1074266120 672 (.branch1 1074266121 816 (.branchN 1074266436 [(816,(.leaf0 1074266123)),(912,(.leaf0 1074266699))])
  )))),(2256,(.leaf0 1074266439))]))),(1410,(.branch1 1075052864 2592 (.leaf0 1075052865))),(632,(.leaf0 1074266181))])),(2448,(.leaf0 1074266116))]) )])),(1488,(.leaf0 1074003970)),(1441,(.leaf0 1074004096))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523137 [(912,(.branch1
  2164523202 816 (.branchN 2164523136 [(912,(.leaf0 2164523077)),(2162,(.branch1 2164523328 816 (.leaf0 6477578626)))]))),(1488,(.leaf0 2164523011) )])),(672,(.branchN 1074266178 [(816,(.leaf0 1074266304)),(1056,(.leaf0 1074536641)),(2592,(.branchN 1074266240 [(2592,(.branchN 1074266241 [(912,(.branch1 1074266434 816 (.branch1 1074266310 912 (.leaf0 1075585473)))),(1410,(.leaf0
  1075052865)),(632,(.leaf0 1074266181))])),(2448,(.leaf0 1074266116))]))]) ),(1488,(.leaf0 1074003970)),(1441,(.leaf0 1074004096))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-805306368,5905580032,-1073741824,268435456,268435456,536870912,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-2415919104,-268435456,5368709120,-1073741824,268435456,268435456,1073741824,1073741824⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2415919104,-805306368,5368709120,-1073741824,268435456,268435456,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2415919104,-805306368,4831838208,-1073741824,268435456,268435456,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))

end M036.CoverShard84_7
