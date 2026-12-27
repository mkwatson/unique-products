module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard79_6`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard79_6
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,-1610612736,5905580032,-1073741824,536870912,536870912,536870912,1073741824⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-3758096384,-1610612736,5905580032,-1610612736,536870912,536870912,536870912,536870912⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split
  ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2544,(.leaf0 1074004034) ),(480,(.branchN 2164523137 [(912,(.branchN 2164523010 [(816,(.branchN 2164523136 [(816,(.branch1 5402526018 2592 (.leaf0 5402525830))),(2592,(.leaf0 2164523328)),(1872,(.branch1 2164523013 816 (.leaf0
  2164523334))),(1399,(.branch1 2164523013 672 (.branch1 2164523394 2592 (.leaf0 2164523143)))),(2738,(.leaf0 5370028353))])),(2256,(.branchN 2164523074 [(2112,(.leaf0 2164523329)),(2592,(.branch1 2164523013 672 (.leaf0 2164523141) )),(1872,(.leaf0 2164523205)),(1778,(.leaf0 2164523330))]))])),(1488,(.leaf0 2164523011))])),(2784,(.leaf0 1074004096)),(672,(.branchN 1074004034 [(2592,(.branch1
  1074004096 2592 (.branchN 1074004036 [(2592,(.branch1 1074004037 912 (.branch1 1074004102 2592 (.branch1 1074004039 912 (.branchN 1074004101 [(2976,(.leaf0 1074004552)),(912,(.branch1 1074004551 912 (.branchN 1074004548 [(2592,(.leaf0 1074004682)),(912,(.leaf0 1074004107))]) ))]))))),(912,(.leaf0 1074004101)),(2448,(.branch1 1074004288 816 (.branch1 1074003973 816 (.leaf0
  1074004167)))),(2796,(.leaf0 1074004165))])) ),(912,(.branch1 3238264963 2592 (.leaf0 3238264900)))])),(1488,(.leaf0 1074004096)),(1441,(.leaf0 1074004096)),(2450,(.leaf0 1074004034)),(5817,(.leaf0 1074003970))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-1610612736,5905580032,-536870912,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-1879048192,5905580032,-536870912,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-1342177280,5637144576,-805306368,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN
  2164523137 [(912,(.branchN 2164523010 [(816,(.branchN 2164523074 [(2112,(.leaf0 2164523329)),(2592,(.branch1 2164523141 912 (.leaf0 2164523013))),(1872,(.leaf0 2164523205)),(1778,(.leaf0 2164523330))]) ),(2256,(.branchN 2164523074 [(2112,(.leaf0 2164523329)),(2592,(.branch1 2164523141 912 (.leaf0 2164523013))),(1872,(.leaf0 2164523205)),(1778,(.leaf0 2164523330))]))])),(1488,(.leaf0
  2164523011))])),(2784,(.leaf0 1074004096)),(672,(.branchN 1074004034 [(2592,(.branch1 1074004096 2592 (.branchN 1074004036 [(2592,(.branch1 1074004037 912 (.branch1 1074004102 2592 (.branch1 1074004039 912 (.branchN 1074004101 [(2976,(.leaf0 1074004552)),(912,(.branch1 1074004545 912 (.branchN 1074004548 [(2592,(.leaf0 1074004680) ),(912,(.leaf0 1074004107))])))]))))),(912,(.leaf0
  1074004101)),(2448,(.branch1 1074004288 816 (.branch1 1074003973 816 (.leaf0 1074004167)))),(2796,(.leaf0 1074004165) )]))),(912,(.branch1 3238264963 2592 (.leaf0 3238264900)))])),(1488,(.leaf0 1074004096)),(1441,(.leaf0 1074004096)),(2450,(.leaf0 1074004034)),(5817,(.leaf0 1074003970))]))) (.leaf .outsideGeom)))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074003969 [(2544,(.leaf0 1074004034) ),(480,(.branchN 2164523137 [(912,(.branchN 2164523010 [(816,(.branchN 2164523136 [(816,(.branch1 5402526018 2592 (.leaf0 5402525830))),(2592,(.leaf0 2165580096)),(1872,(.branch1 2164523205 816 (.leaf0 2164523329))),(1399,(.branch1 2164523330 2592 (.leaf0 2164523142))),(2738,(.leaf0 5370028353))])),(2160,(.leaf0 2164523265)),(2256,(.branchN 2164523202
  [(192,(.branch1 2164523077 912 (.leaf0 6459490438)) ),(816,(.branchN 2164523136 [(816,(.branch1 6476267906 2592 (.leaf0 6476267655))),(2592,(.leaf0 2165842304)),(1872,(.branch1 2164523206 816 (.leaf0 2164523393))),(1399,(.branch1 2164523394 2592 (.leaf0 2164523143))),(2738,(.leaf0 6444032385))])),(2256,(.leaf0 2165580096)),(193,(.leaf0 2164523205)),(50,(.branch1 2164523330 2592 (.leaf0
  2164523142) ))]))])),(1488,(.leaf0 2164523011))])),(2784,(.leaf0 1074004096)),(672,(.branch1 1074004096 2592 (.branchN 1074004034 [(2592,(.branchN 1074004035 [(2592,(.branch1 1074004037 912 (.branch1 1074004102 2592 (.branch1 1074004039 912 (.branchN 1074004101 [(2976,(.leaf0 1074004544)),(912,(.branch1 1074004545 912 (.branch1 1074004547 2592 (.leaf0 1076662976))))])) ))),(2448,(.branch1
  1074003973 816 (.leaf0 1074003974))),(2796,(.leaf0 1074003973))])),(912,(.branch1 4312006788 2592 (.leaf0 4312006725)))]))),(1488,(.leaf0 1074003970)),(1441,(.leaf0 1074004096) ),(2450,(.leaf0 1074004034)),(5817,(.leaf0 1074003970))]))))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-1342177280,5637144576,-268435456,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 1074004096 816 (.branch1 1074004160 2592 (.leaf0 1074004100)))),(672,(.branch1 1074004097 912 (.branch1 1074004096 2592 (.leaf0 1074004164))) ),(1488,(.leaf0 1074003970)),(1441,(.leaf0
  1074004096))])))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523137 [(912,(.branchN 2165055490 [(816,(.branchN 2165055616 [(816,(.branch1 5403058498 2592 (.leaf0 5403058310))),(1872,(.leaf0 2165055685)),(1399,(.branch1 2165055810 2592 (.leaf0
  2165055622))),(2738,(.leaf0 5370028353))]) ),(2160,(.leaf0 2165055745)),(2256,(.branchN 2165055682 [(192,(.branch1 2165055557 912 (.leaf0 6460022918))),(816,(.branchN 2165055616 [(816,(.branch1 6476800386 2592 (.leaf0 6476800135))),(1872,(.leaf0 2165055686)),(1399,(.branch1 2165055874 2592 (.leaf0 2165055623))),(2738,(.leaf0 6444032385))])),(193,(.leaf0 2165055685)),(50,(.branch1 2165055810 2592
  (.leaf0 2165055622) ))]))])),(1488,(.leaf0 2164523011))])),(672,(.branch1 1074004096 2592 (.branchN 1074004034 [(2592,(.branchN 1074004097 [(912,(.leaf0 1074004291)),(1410,(.branch1 1074004288 2592 (.branch1 1074004357 672 (.branch1 1074004037 912 (.leaf0 1074004289))))),(1400,(.leaf0 5370024005))]) ),(912,(.branch1 4312006788 2592 (.leaf0 4312006725)))]))),(1488,(.leaf0
  1074003970)),(1441,(.leaf0 1074004096)),(2450,(.leaf0 1074004034)),(5817,(.leaf0 1074003970))])))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523136 816 (.branch1 3255042242 2592 (.leaf0 3255042180) ))),(672,(.branchN 1074004097 [(912,(.branch1 1074004096 2592 (.leaf0
  1074004164))),(1410,(.leaf0 1074528449))])),(1488,(.leaf0 1074003970)),(1441,(.leaf0 1074004096))]))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-1342177280,6174015488,-536870912,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,5905580032,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-3489660928,-1610612736,5905580032,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (boxCovered_split_eq (bx := ⟨-3489660928,-1342177280,5905580032,-536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3489660928,-1342177280,5637144576,-536870912,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5)))))

end M036.CoverShard79_6
