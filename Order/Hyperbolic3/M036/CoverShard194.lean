module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness shard `CoverShard194`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard194
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,3758096384,-3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-536870912,3758096384,-3758096384,5368709120,536870912,536870912,536870912,1073741824⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.leaf0 1074266241)))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.leaf0 1074266241)))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2256,(.leaf0
  1074266241)),(1105,(.leaf0 1074004034))]))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.leaf0 1074266241)))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 2147745858 912 (.leaf0 3238264963) )),(2256,(.leaf0 1074266241)),(2982,(.leaf0
  1074004034)),(721,(.branch1 2164523136 816 (.leaf0 3255574722))),(2840,(.leaf0 1074003970))])))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.leaf0 1074266241)))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 2147745858 912 (.branch1 3238264963 480 (.leaf0 3239059712)) )),(2256,(.leaf0
  1074266241)),(2982,(.leaf0 1074004034)),(721,(.branch1 2164523136 816 (.branch1 3255042050 816 (.branch1 3255042242 480 (.leaf0 3256103232))))),(2840,(.leaf0 1074003970))])))) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(2256,(.leaf0 1074266241)),(1105,(.leaf0 1074004034) )]))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom))))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-536870912,3758096384,-2684354560,5368709120,536870912,536870912,536870912,1073741824⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266241 530 (.leaf0 1074266305))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(2256,(.branch1 1074266241 530 (.leaf0 1074528449)) ),(1105,(.leaf0 1074004034))])))) (.split ⟨3,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.branch1 1074266241 530 (.leaf0 1074266305))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2256,(.leaf0 1074266241)),(1105,(.leaf0 1074004034))]))) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(528,(.leaf0 1074003970)),(2256,(.branch1 1074266241 1488
  (.leaf0 1074266304)) ),(1105,(.leaf0 1074004034))])))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 2256 (.leaf0 1074266241)))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1
  1074003969 2256 (.leaf0 1074266241)))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 2147745858 912 (.branch1 3255042179 480 (.leaf0 3255042304))) ),(2256,(.leaf0 1074266241)),(721,(.branch1 1074003970 816 (.branch1 3255042176 816 (.branch1 3255042306 480 (.leaf0 3255042368)))))])))) (.leaf .outsideGeom))) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 1074004034 912 (.branch1 3238264961 912 (.branch1 3238264899 480 (.branch1 3238265153 2256 (.branch1 3238264837 2256 (.leaf0 3239838146)))) ))),(2256,(.leaf0 1074266241)),(2982,(.leaf0 1074003970)),(721,(.branch1 2164523136 816 (.branch1 2164523010 816 (.branch1 2164523074 480 (.branch1 2164523329 2256
  (.branch1 2164523013 2256 (.leaf0 2166096324))))))),(2840,(.leaf0 1074003970))]) )) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 1074004034 912 (.branch1 3238264961 912 (.branch1 3238264899 480
  (.branch1 3238264837 2256 (.leaf0 3239575938)))))),(528,(.leaf0 1074003970)),(2256,(.branch1 1074266241 1488 (.leaf0 1074266304)) ),(2982,(.leaf0 1074004096)),(721,(.branch1 2164523136 816 (.branch1 2164523010 816 (.branch1 2164523074 480 (.branch1 2164523013 2256 (.leaf0 2165834116)))))),(2840,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1
  1074004034 912 (.branchN 3238264899 [(480,(.branch1 3238265089 2256 (.branch1 3238264836 2256 (.leaf0 3239575938)))),(672,(.leaf0 4345561092) )]))),(2640,(.leaf0 1074004096)),(528,(.branch1 1074004096 816 (.branch1 1074003970 816 (.leaf0 1074003972)))),(2256,(.branch1 1074266241 1488 (.leaf0 1074266304))),(2982,(.leaf0 1074003970)),(1105,(.branch1 1074004097 912 (.branch1 1074532418 912 (.leaf0
  1074532420))) ),(721,(.branchN 2164523074 [(480,(.branch1 2164523010 816 (.branch1 2164523201 2256 (.branch1 2164523011 2256 (.leaf0 2165834116))))),(672,(.leaf0 3255042051))])),(2930,(.branch1 1074270336 816 (.leaf0 1074270274))),(2840,(.leaf0 1074003970)),(2073,(.leaf0 1074003970))]))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 2147745921 912 (.branch1 2147745858 912 (.branchN 2147745924 [(816,(.leaf0 2147746116) ),(480,(.leaf0 2147746112))])))),(2256,(.leaf0 1074266241)),(721,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branchN 4295229634
  [(816,(.leaf0 4295229762)),(480,(.leaf0 4295229760))]))))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branchN 1074004100 [(816,(.leaf0 1074004292) ),(480,(.branch1 1074004288 816 (.leaf0 1075335556))),(672,(.leaf0 1074004292))])))),(2256,(.leaf0 1074266241)),(2982,(.leaf0
  1074004096)),(721,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branchN 1074004162 [(816,(.leaf0 1074004290)),(480,(.branch1 1074004288 816 (.leaf0 1075335554))),(672,(.leaf0 1074004290) )])))),(2840,(.leaf0 1074003970))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split
  ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-536870912,3758096384,-3221225472,7516192768,536870912,536870912,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-536870912,3758096384,-3221225472,5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2))

end M036.CoverShard194
