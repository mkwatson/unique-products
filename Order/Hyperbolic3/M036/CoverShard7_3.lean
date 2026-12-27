module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard7_3`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard7_3
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2952790016,-1342177280,5100273664,-2684354560,268435456,268435456,268435456,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-2952790016,-1342177280,5100273664,-2952790016,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-3087007744,-1476395008,4966055936,-2550136832,134217728,134217728,134217728,134217728⟩
  (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(480,(.branch1 1074004164 2592 (.branchN 1074004037 [(2592,(.leaf0 6442713158)),(912,(.leaf0 1074004166))]))),(672,(.branchN 1074004034 [(2592,(.branchN 1074004288 [(2304,(.leaf0 1075319168)),(816,(.branch1 1074004352 816 (.leaf0
  1074004354))),(1056,(.leaf0 1074004166))])),(912,(.leaf0 1074004165) ),(2448,(.leaf0 1074003973))]))]))),(144,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(2592,(.branch1 1074004097 912 (.branch1 1074004227 672 (.branch1 1074004288 2592 (.branch1 1074003974 672 (.branch1 1074004226 816 (.leaf0 1074004296)))))))]) ),(1872,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074004224
  2592 (.branch1 1074004036 2592 (.branchN 1074004101 [(672,(.branchN 1074003972 [(816,(.branchN 1074004354 [(816,(.leaf0 1074004548)),(1056,(.leaf0 1074004233))])),(480,(.leaf0 8590196936)),(481,(.leaf0 1075839489))])),(912,(.leaf0 1074004231))]))))) ),(2640,(.leaf0 1074004034)),(337,(.branch1 1074004096 816 (.branchN 1074004160 [(2592,(.branch1 1074003972 672 (.branchN 1074004100 [(672,(.branchN
  1074004225 [(480,(.branch1 1074004359 2592 (.leaf0 1074004040))),(672,(.branchN 1074004039 [(2592,(.branchN 1074004036 [(2592,(.leaf0 1074004361)),(2448,(.leaf0 1076117513))])),(912,(.branch1 1074004360 2592 (.leaf0 1074004041)))]))])),(912,(.leaf0 1075323267))]) )),(1399,(.leaf0 1074004224))]))),(1399,(.branch1 1074003970 672 (.branch1 1074004160 2592 (.branch1 1074004034 912 (.branch1
  1074004035 2592 (.branchN 1074003971 [(816,(.branchN 1074004357 [(816,(.leaf0 1074004483)),(1056,(.leaf0 1074004168))])),(480,(.leaf0 7516454983)),(481,(.leaf0 1075577281))]))) ))),(2738,(.branch1 1074004034 912 (.branch1 1074004035 2112 (.leaf0 1074004225)))),(2216,(.branch1 1074003970 672 (.branch1 1074004160 2592 (.branch1 1074004097 912 (.branch1 1074004291 816 (.branchN 1074004292
  [(672,(.branchN 1074004036 [(2592,(.leaf0 1074004424)),(2448,(.leaf0 1074003976))])),(912,(.leaf0 1075597761))]))) )))]))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3087007744,-1476395008,4966055936,-2281701376,134217728,134217728,134217728,134217728⟩
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034)),(480,(.branchN 2164523137 [(672,(.leaf0 2165047489)),(912,(.branchN 2164523010 [(816,(.branchN 2164523074 [(2112,(.leaf0 2164523329)),(2592,(.branch1 2164523013 672 (.branch1 2164523392 2592 (.branch1 2164523077 912 (.leaf0 2164523400)))) ),(2640,(.leaf0 2164523269)),(337,(.branch1 2164523328 816 (.branch1 6476267906
  2592 (.branch1 6476267527 672 (.branch1 6476268032 2592 (.branch1 6476267591 912 (.leaf0 6476268042))))))),(1778,(.leaf0 2164523329)),(2216,(.leaf0 2164523013))])),(480,(.leaf0 4295229508)),(2256,(.branchN 2164523264 [(2304,(.branch1 2165576000 816 (.branch1 6477598725 816 (.leaf0 6477599047) ))),(2112,(.leaf0 2164523329)),(816,(.branch1 5402526016 816 (.branch1 5402526082 2592 (.branch1
  5404123520 2592 (.branch1 5404123144 672 (.branch1 5404123584 816 (.branch1 5404123464 672 (.leaf0 5404123783)))))))),(1056,(.branch1 2164523269 816 (.leaf0 2164523392)) ),(1154,(.branch1 2165588229 480 (.leaf0 6460555526)))]))]))])),(2784,(.branch1 1074004034 912 (.branch1 1074003970 672 (.leaf0 4312006915)))),(672,(.branch1 1074004096 2592 (.branchN 1074004034 [(2592,(.branchN 1074004035
  [(2592,(.branchN 1074004037 [(912,(.branch1 1074004102 2592 (.branch1 1074004039 912 (.branchN 1074004232 [(816,(.branch1 1074004550 816 (.leaf0 1074004547))),(1056,(.leaf0 1074004105))]) ))),(2640,(.leaf0 1074004038)),(5912,(.leaf0 1075315077))])),(912,(.leaf0 1074004101)),(2448,(.leaf0 1074003973))])),(912,(.branch1 4312006788 2592 (.branch1 4312006725 912 (.leaf0 4312006790)))),(2640,(.leaf0
  4295229508) )]))),(630,(.branch1 1074004096 816 (.branchN 1074003970 [(816,(.leaf0 1074003972)),(672,(.branch1 1074003972 816 (.branch1 1074004224 2592 (.branchN 1074004102 [(672,(.branchN 1074004160 [(2592,(.branch1 1074004485 672 (.branch1 1074004297 2592 (.branch1 1074003977 672 (.branch1 1074003979 816 (.branch1 1074004619 816 (.leaf0 1074004809))))))),(1399,(.leaf0
  1074004485))])),(912,(.leaf0 1074004421) )]))))]))),(1441,(.branch1 1074003970 816 (.branchN 1074004096 [(1056,(.leaf0 1074004227)),(2592,(.branch1 1074004224 816 (.branch1 1074003972 672 (.branchN 1074004288 [(2592,(.branch1 1074004419 672 (.branch1 1074004040 2592 (.branch1 1074003976 672 (.branch1 1074003978 816 (.branch1 1074004554 816 (.leaf0 1074004744)))))) ),(1399,(.leaf0
  1074004419))]))))]))),(914,(.leaf0 1074004097)),(2450,(.leaf0 1074004034)),(2661,(.leaf0 1074003970))]))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-3087007744,-1476395008,5234491392,-2415919104,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨-3087007744,-1207959552,5100273664,-2415919104,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.branch1 1074003970 672 (.branchN 1074004097 [(480,(.branch1 4312006852 2592 (.branch1 4312006725 912 (.leaf0
  4312006854)))),(672,(.branchN 1074004034 [(2592,(.branchN 1074004037 [(912,(.branch1 1074004166 2592 (.branch1 1074004039 912 (.branchN 1074004104 [(816,(.branch1 1074004550 816 (.leaf0 1074004546))),(1056,(.leaf0 1074004169))])))),(2640,(.leaf0 1074004038) ),(5912,(.leaf0 1075315077))])),(912,(.leaf0 1074004165)),(2448,(.branch1 1074004288 816 (.branch1 1074004352 2592 (.leaf0
  1075601861)))),(2796,(.leaf0 1074004101))]))]))),(144,(.branchN 1074004034 [(2112,(.leaf0 1074004161)),(2592,(.branch1 1074004035 912 (.branch1 1074004097 912 (.branchN 1074004291 [(480,(.leaf0 6494367814) ),(672,(.branch1 1074004352 2592 (.branch1 1074003975 672 (.branch1 1074004353 912 (.leaf0 1076113991)))))])))),(912,(.leaf0 3238264899))])),(1872,(.branch1 1074003970 816 (.branchN 1074003971
  [(480,(.leaf0 4345561156)),(672,(.branch1 1074004224 2592 (.branch1 1074004164 2592 (.branchN 1074004353 [(480,(.branch1 7533232391 2592 (.branch1 7533232200 912 (.leaf0 7533232393)) )),(672,(.branchN 1074004099 [(672,(.branchN 1074004354 [(2112,(.branch1 1074003977 481 (.leaf0 1076363905))),(816,(.branch1 1074004548 816 (.leaf0 1074004549))),(1056,(.leaf0 1074004233))])),(912,(.branch1
  1074004483 672 (.branch1 1074004545 912 (.branch1 1074004613 672 (.leaf0 1074004673)))))]) )]))))]))),(2640,(.leaf0 1074004034)),(337,(.branch1 1074004096 816 (.branchN 1074004160 [(2592,(.branch1 1074003972 672 (.branchN 1074004100 [(672,(.leaf0 1074004355)),(912,(.leaf0 1075323265))]))),(1399,(.leaf0 1074004226))]) )),(1399,(.branchN 1074003970 [(480,(.leaf0 3255042115)),(672,(.branch1
  1074004160 2592 (.branch1 1074004034 912 (.branch1 1074004035 2592 (.branchN 1074004353 [(480,(.branch1 7533232327 2592 (.branch1 7533232200 912 (.leaf0 7533232329)))),(672,(.branchN 1074004357 [(2112,(.branch1 1074003971 481 (.leaf0 1076101697))),(816,(.branch1 1074004483 816 (.leaf0 1074004484))),(1056,(.leaf0 1074004168))]))]) ))))])),(2738,(.branch1 1074004034 912 (.branch1 3238264899 2112
  (.leaf0 3238265089)))),(2216,(.branch1 1074004097 912 (.branch1 1074003970 672 (.branch1 1074004164 816 (.branch1 1074004224 2592 (.branch1 1074004100 2592 (.branchN 1074004166 [(672,(.leaf0 1074004485)),(912,(.leaf0 1075851777))]))) )))),(339,(.leaf0 2164523074)),(2025,(.leaf0 1074004096))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨-2818572288,-1342177280,5100273664,-2415919104,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-2952790016,-1342177280,5100273664,-2415919104,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3087007744,-1342177280,5100273664,-2415919104,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3087007744,-1476395008,5100273664,-2415919104,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3087007744,-1476395008,4966055936,-2415919104,134217728,134217728,134217728,268435456⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5)))

end M036.CoverShard7_3
