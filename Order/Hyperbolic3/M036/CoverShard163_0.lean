module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard163_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard163_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨536870912,-2684354560,-3221225472,-6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨536870912,-2684354560,-3221225472,-7516192768,536870912,536870912,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨268435456,-2952790016,-3758096384,-5368709120,268435456,268435456,536870912,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨268435456,-2952790016,-2684354560,-5905580032,268435456,268435456,536870912,536870912⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨268435456,-2952790016,-2952790016,-4831838208,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨268435456,-2952790016,-2415919104,-5100273664,268435456,268435456,268435456,268435456⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨134217728,-2952790016,-2415919104,-4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096)),(1488,(.leaf0 1074003970)),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branch1 3238265089 480 (.branchN 3238264837 [(192,(.leaf0 3238265158)),(816,(.branch1 3238265094 2256
  (.leaf0 3238265159) ))]))))),(1490,(.branch1 1074004096 816 (.leaf0 1074004162))),(3026,(.branch1 1074003970 816 (.leaf0 1074004099))),(3032,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0 1074004096) ),(1488,(.branch1 1074003970 1056 (.branch1 3238264899 2256 (.leaf0 4345561346)))),(2256,(.branch1 1074004097
  480 (.branchN 3238264834 [(816,(.leaf0 4345561220)),(480,(.branch1 3238265089 480 (.branchN 3238264835 [(192,(.leaf0 3238265158)),(816,(.branch1 3238265094 2256 (.leaf0 3238265159)))])))]))),(1489,(.branch1 2164523074 2256 (.branch1 3255042241 480 (.branch1 3255042179 912 (.branch1 3255042117 912 (.leaf0 3255042118) ))))),(1490,(.branch1 1074004096 816 (.leaf0 1074004162))),(3026,(.branch1
  1074003970 816 (.leaf0 1074004099))),(3032,(.branch1 1074003970 480 (.leaf0 3255042114)))]))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(480,(.branch1 3238264835 816 (.branch1 3238264899 2256 (.branch1 3238265153 480 (.branch1 3238265025 480
  (.branch1 3238265028 480 (.leaf0 3238264840) )))))),(672,(.leaf0 1074004035))])),(1056,(.leaf0 1074004034)),(480,(.branchN 2164523137 [(480,(.branch1 2164523074 2256 (.branchN 2164523136 [(1488,(.leaf0 5402525957)),(2256,(.branchN 2164523011 [(192,(.leaf0 2164523206)),(816,(.branchN 2164523142 [(912,(.leaf0 2166100421)),(2256,(.leaf0 2164523207) )]))]))]))),(912,(.leaf0
  2165051585))])),(672,(.leaf0 1074004034)),(97,(.branch1 1074004034 720 (.leaf0 3238265024))),(289,(.leaf0 2164523137)),(578,(.branch1 1074004097 912 (.leaf0 1074532546)) ),(1346,(.leaf0 1074270337))]))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_6 : checkBoxTree (checkCoverLeaf pools) ⟨402653184,-2952790016,-2415919104,-4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(480,(.branch1 3238264835 816 (.branch1 3238264899 2256 (.branch1 3238265153 480 (.branch1 3238265025 480 (.branch1 3238265028 480 (.branch1 3238264840 480 (.branch1 3238264841 816 (.leaf0 3238264968)))))))) ),(672,(.leaf0
  1074004035))])),(1056,(.branch1 1074004034 912 (.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0 3238265156))))),(480,(.branch1 2164523137 480 (.branch1 2164523074 2256 (.branchN 2164523010 [(192,(.leaf0 2164523205)),(816,(.branch1 2164523141 2256 (.leaf0 2164523206)))]))) ),(672,(.leaf0 1074004034)),(97,(.branchN 1074004034 [(720,(.branch1 3238264899 2256 (.branch1 3238264834 480
  (.branch1 3238265153 480 (.leaf0 6459490690))))),(1441,(.branch1 1074004160 816 (.leaf0 1074802946)))])),(289,(.branch1 2164523137 480 (.branch1 2165047298 816 (.branch1 2165047492 912 (.branch1 2165583875 816 (.leaf0 2165584006)))) )),(578,(.branchN 1074004097 [(480,(.branch1 3238789313 912 (.branch1 3238789187 2256 (.branch1 3238789378 816 (.branch1 3238789446 480 (.branch1 7533756423 816
  (.branch1 7533756678 480 (.branch1 7533756422 480 (.branch1 7533757057 480 (.branch1 7533757058 2256 (.leaf0 7533757132))))))))))),(912,(.leaf0 1074532545) )])),(1346,(.leaf0 1074270337))])))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN
  1074003970 [(480,(.branch1 3238264835 816 (.branch1 3238264899 2256 (.branch1 3238265153 480 (.branch1 3238265025 480 (.branch1 3238264963 816 (.branch1 3238265347 2256 (.branch1 3238265408 816 (.branch1 3238264838 816 (.leaf0 3238265035))))))) ))),(672,(.leaf0 1074004035))])),(1056,(.branch1 1074004034 912 (.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0
  3238265156))))),(480,(.branchN 2164523010 [(192,(.leaf0 2164523075)),(816,(.branch1 2164523074 2256 (.branch1 2164523011 816 (.branch1 2164523139 2256 (.leaf0 2164523078))) ))])),(672,(.leaf0 1074004034)),(97,(.branch1 1074004034 720 (.leaf0 3238265024))),(578,(.branch1 1074004097 912 (.leaf0 1074532546))),(1346,(.leaf0 1074270337))])))) (.leaf .outsideGeom))) (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074003969 [(288,(.branchN 1074003970 [(480,(.branch1 3238264835 816 (.branch1 3238264899 2256 (.branch1 3238265153 480 (.branch1 3238265025 480 (.branchN 3238264838 [(192,(.leaf0 3238265288)),(816,(.branch1 3238265032 2256 (.leaf0 3238265289) ))])))))),(672,(.leaf0 1074004035))])),(1056,(.branch1 1074004034 912 (.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0 3238265153))))
  ),(480,(.branchN 2164523010 [(192,(.leaf0 2164523075)),(816,(.branch1 2164523074 2256 (.branchN 2164523139 [(912,(.leaf0 2165576001)),(2256,(.leaf0 2164523077))])))])),(672,(.leaf0 1074004034)),(97,(.branch1 1074004034 720 (.leaf0 3238265024))),(289,(.leaf0 2164523137)),(578,(.branch1 1074004097 912 (.leaf0 1074532545)) ),(1346,(.leaf0 1074270337))]))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem cov_0 : BoxCovered ⟨268435456,-2952790016,-3221225472,-5368709120,268435456,268435456,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨268435456,-2952790016,-3221225472,-5368709120,268435456,268435456,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨268435456,-2952790016,-2684354560,-5368709120,268435456,268435456,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (boxCovered_split_eq (bx := ⟨268435456,-2952790016,-2684354560,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3) (boxCovered_split_eq (bx := ⟨268435456,-2952790016,-2415919104,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4) (boxCovered_split_eq (bx := ⟨268435456,-2952790016,-2415919104,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_6))))))

private theorem ok_7 : checkBoxTree (checkCoverLeaf pools) ⟨268435456,-2415919104,-3221225472,-5368709120,268435456,268435456,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_8 : checkBoxTree (checkCoverLeaf pools) ⟨805306368,-2952790016,-3758096384,-5368709120,268435456,268435456,536870912,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_9 : checkBoxTree (checkCoverLeaf pools) ⟨805306368,-2952790016,-2684354560,-5905580032,268435456,268435456,536870912,536870912⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_10 : checkBoxTree (checkCoverLeaf pools) ⟨805306368,-2952790016,-2952790016,-4831838208,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(2592,(.leaf0 1074004160)),(480,(.branch1 3238265025 480 (.branch1 3238264836 816 (.leaf0 3238265029)) )),(672,(.branch1 1074004035 912 (.leaf0
  4312006852)))])),(1056,(.branchN 1074004034 [(912,(.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0 3238265153)))),(2256,(.leaf0 3221487809))])),(2592,(.leaf0 1074004096)),(480,(.branch1 2164523137 480 (.branch1 2164523010 816 (.leaf0 2164523140)) )),(672,(.leaf0 1074004034)),(97,(.branch1 1074003970 480 (.branchN 1074004161 [(480,(.leaf0 4312006914)),(672,(.leaf0
  4328784128))]))),(289,(.branch1 2164523074 2256 (.branch1 2164523137 480 (.branch1 2165309444 816 (.leaf0 2165309573))))),(578,(.branchN 1074004097 [(480,(.branch1 3238264899 2256 (.branch1 3238265025 912 (.branch1 3238265154 816 (.branch1 3238265094 480 (.branch1 7533232135 816 (.branch1 7533232454 480 (.branch1 7533232134 480 (.branch1 7533232769 480 (.branch1 7533232131 816 (.leaf0
  7533232780)) ))))))))),(672,(.leaf0 1074004035)),(912,(.leaf0 1074532545))])),(1346,(.leaf0 1074270337) )]))))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(528,(.leaf0
  1074004096)),(1488,(.branchN 1074003970 [(1056,(.branch1 1074004035 2256 (.leaf0 1074004226))),(2592,(.leaf0 1074004160))])),(2256,(.branch1 1074004097 480 (.branch1 3238264835 816 (.branch1 3238264834 816 (.leaf0 3238264965)) ))),(1489,(.branch1 1074004034 2256 (.branch1 1074004161 480 (.branch1 4312006660 816 (.branch1 4312006787 912 (.branch1 4312007041 480 (.branch1 4312007045 816 (.branch1
  4312006856 480 (.branch1 4312006791 2256 (.leaf0 4312007301)))))))))),(1490,(.branch1 1074004096 816 (.leaf0 1074004162) )),(3026,(.branch1 1074270274 912 (.leaf0 3238531139))),(3032,(.branch1 1074004034 912 (.branchN 1074004035 [(912,(.leaf0 4312006724)),(2256,(.branch1 1074004225 480 (.branch1 5385748485 816 (.leaf0 5385748614))))])))])))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf
  .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(2592,(.leaf0 1074004160) ),(480,(.branch1 3238265025 480 (.leaf0 4312006660))),(672,(.branch1 1074004035 912 (.leaf0 4312006852)))])),(1056,(.branchN 1074004034 [(912,(.branch1 3238264899 2256 (.leaf0 3238265089))),(2256,(.leaf0 3221487809))])),(2592,(.leaf0 1074004096)),(480,(.leaf0
  2164523010)),(672,(.leaf0 1074004034) ),(97,(.branch1 1074003970 480 (.branch1 1074004161 480 (.leaf0 4312006660)))),(289,(.branch1 2164523074 2256 (.branch1 2164523201 480 (.branch1 4312006660 816 (.leaf0 4312006789))))),(578,(.branchN 1074004097 [(480,(.branch1 3238264835 816 (.branch1 3238264899 2256 (.branch1 3238265025 912 (.branch1 3238265220 816 (.leaf0 3238264839))))) ),(672,(.leaf0
  1074004035)),(912,(.leaf0 1074532545))])),(1346,(.leaf0 1074270337))]))))) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_11 : checkBoxTree (checkCoverLeaf pools) ⟨805306368,-2952790016,-2415919104,-5100273664,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_12 : checkBoxTree (checkCoverLeaf pools) ⟨671088640,-2952790016,-2415919104,-4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(2592,(.leaf0 1074004160)),(480,(.branch1 3238265025 480 (.branch1 3238264900 2256 (.branchN 3238264836 [(192,(.leaf0 3238265094)),(816,(.branch1 3238265030 2256 (.leaf0 3238265095)) )])))),(672,(.branch1 1074004035 912 (.leaf0 4312006852)))])),(1056,(.branch1 1074004034 912
  (.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0 3238265153))))),(2592,(.leaf0 1074004096)),(480,(.branchN 2164523010 [(192,(.branch1 2164523011 480 (.branch1 2164523137 480 (.leaf0 2164523331) ))),(816,(.branch1 2164523074 2256 (.branchN 2164523139 [(912,(.leaf0 2165576001)),(2256,(.branch1 2164523137 480 (.leaf0 2164523397)))])))])),(672,(.leaf0 1074004034)),(97,(.branch1 1074003970
  480 (.branchN 1074004161 [(480,(.leaf0 4312006914)),(672,(.leaf0 4328784128))]) )),(289,(.branch1 2164523074 2256 (.branch1 2164523137 480 (.branch1 2165309444 816 (.leaf0 2165309573))))),(578,(.branchN 1074004097 [(480,(.branch1 3238264899 2256 (.branch1 3238265025 912 (.branch1 3238265154 816 (.branch1 3238265094 480 (.branch1 7533232135 816 (.branch1 7533232454 480 (.branch1 7533232134 480
  (.branch1 7533232769 480 (.branch1 7533232770 2256 (.leaf0 7533232844))))))) )))),(672,(.leaf0 1074004035)),(912,(.leaf0 1074532545))])),(1346,(.leaf0 1074270337))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(480,(.branch1 3238265025 480 (.branch1 3238264900 2256 (.branchN 3238264836 [(192,(.leaf0 3238265094)),(816,(.branch1 3238265030 2256 (.leaf0
  3238265095)))]) ))),(672,(.branch1 1074004035 912 (.leaf0 4312006852)))])),(1056,(.branch1 1074004034 912 (.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0 3238265153))))),(480,(.branchN 2164523010 [(192,(.branch1 2164523011 480 (.branch1 2164523137 480 (.leaf0 2164523331))) ),(816,(.branch1 2164523074 2256 (.branchN 2164523139 [(912,(.leaf0 2165576001)),(2256,(.branch1 2164523137 480
  (.leaf0 2164523397)))])))])),(672,(.leaf0 1074004034)),(97,(.branchN 1074003970 [(480,(.branchN 1074004161 [(480,(.leaf0 4312006914)),(672,(.leaf0 4328784128))])),(481,(.leaf0 1074004035)),(146,(.leaf0 3238265026) )])),(289,(.branch1 2164523137 480 (.branch1 2165047298 816 (.branch1 2165047492 912 (.branch1 2165583875 816 (.leaf0 2165584006)))))),(578,(.branchN 1074004097 [(480,(.branch1
  3238789313 912 (.branch1 3238789123 816 (.branch1 3238789187 2256 (.branch1 3238789381 816 (.branch1 3238789127 480 (.leaf0 3238789637)))))) ),(912,(.leaf0 1074532545))])),(1346,(.leaf0 1074270337))])))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_13 : checkBoxTree (checkCoverLeaf pools) ⟨939524096,-2952790016,-2415919104,-4563402752,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(2592,(.leaf0 1074004160)),(480,(.branch1 3238265025 480 (.branch1 4312006660 816 (.leaf0 4312006853)))),(672,(.branch1 1074004035 912 (.leaf0 4312006852)))]) ),(1056,(.branchN 1074004034 [(912,(.branch1 3238264899 2256 (.leaf0 3238265089))),(2256,(.leaf0
  3221487809))])),(2592,(.leaf0 1074004096)),(480,(.branchN 2164523010 [(192,(.leaf0 2164523137)),(816,(.branch1 2164523074 2256 (.branchN 2164523139 [(912,(.leaf0 2165576001)),(2256,(.leaf0 2164523137))])))])),(672,(.leaf0 1074004034) ),(97,(.branchN 1074003970 [(480,(.branchN 1074004161 [(480,(.leaf0 4312006914)),(672,(.leaf0 4328784128))])),(481,(.leaf0 1074004160)),(146,(.leaf0
  3238265026))])),(289,(.branchN 2164523137 [(480,(.branch1 3238789123 816 (.branch1 3238789252 912 (.leaf0 3239317825)))),(912,(.leaf0 2165051585))])),(1363,(.leaf0 1074004096) ),(578,(.branchN 1074004097 [(480,(.branch1 3238264899 2256 (.branch1 3238265025 912 (.branchN 3238264835 [(192,(.leaf0 3238265030)),(816,(.branch1 3238265158 816 (.branch1 3238265095 480 (.branch1 3238264839 480 (.branch1
  3238265414 2256 (.leaf0 3238265409))))))])))),(672,(.leaf0 1074004035)),(912,(.leaf0 1074532545))]) ),(1346,(.leaf0 1074270337)),(299,(.branch1 2164523137 912 (.branch1 2164523010 816 (.leaf0 2164523204))))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(2592,(.leaf0 1074004160)),(480,(.branch1 3238264899 2256 (.branch1 3238265089 480 (.branch1 5385748673 480
  (.branchN 5385748486 [(192,(.leaf0 5385748871)),(816,(.branch1 5385748679 2256 (.leaf0 5385748872)))]))) )),(672,(.branch1 1074004035 912 (.leaf0 4312006852)))])),(1056,(.branchN 1074004034 [(912,(.branch1 3238264899 2256 (.leaf0 3238265089))),(2256,(.leaf0 3221487809))])),(2592,(.leaf0 1074004096)),(480,(.branchN 2164523010 [(192,(.leaf0 2164523075)),(816,(.branch1 2164523074 2256 (.branchN
  2164523139 [(912,(.leaf0 2165576001)),(2256,(.leaf0 2164523077) )])))])),(672,(.leaf0 1074004034)),(97,(.branchN 1074004034 [(720,(.branch1 3238264899 2256 (.branchN 3238264835 [(192,(.leaf0 3238264901)),(816,(.branchN 3238265029 [(912,(.leaf0 3238265218)),(2256,(.leaf0 3238265216))]))]))),(1441,(.branch1 1074004160 816 (.leaf0 1074802946)) )])),(289,(.branch1 2164523137 480 (.branch1 3238789123
  816 (.leaf0 3238789252)))),(578,(.branchN 1074004097 [(480,(.branch1 3238789123 816 (.branch1 3238789313 912 (.branch1 3238789379 2256 (.branch1 3238789444 816 (.branch1 3238789447 480 (.leaf0 3238789636))))))),(912,(.leaf0 1074532545))]) ),(1346,(.leaf0 1074270337))])))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf
  .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(288,(.branchN 1074003970 [(2592,(.leaf0 1074004160)),(480,(.branch1 3238265025 480 (.leaf0 4312006788))),(672,(.branch1 3221487683 912 (.leaf0 4312006852)))])),(1056,(.branch1 2147745858 912 (.branch1 3238264963 2112 (.branch1 3238264899 2256 (.leaf0 3238265153) )))),(2592,(.leaf0 1074004096)),(480,(.leaf0
  2164523010)),(672,(.leaf0 1074004034)),(97,(.branch1 1074003970 480 (.branch1 1074004161 480 (.leaf0 4312006660)))),(578,(.branch1 1074004097 912 (.leaf0 1074532545))),(1346,(.leaf0 1074270337) )]))))))) = true := by
  decide +kernel

private theorem cov_1 : BoxCovered ⟨805306368,-2952790016,-3221225472,-5368709120,268435456,268435456,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨805306368,-2952790016,-3221225472,-5368709120,268435456,268435456,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_8) (boxCovered_split_eq (bx := ⟨805306368,-2952790016,-2684354560,-5368709120,268435456,268435456,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_9) (boxCovered_split_eq (bx := ⟨805306368,-2952790016,-2684354560,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_10) (boxCovered_split_eq (bx := ⟨805306368,-2952790016,-2415919104,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_11) (boxCovered_split_eq (bx := ⟨805306368,-2952790016,-2415919104,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_12) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_13))))))

private theorem ok_14 : checkBoxTree (checkCoverLeaf pools) ⟨805306368,-2415919104,-3221225472,-5368709120,268435456,268435456,1073741824,1073741824⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨536870912,-2684354560,-3221225472,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-2684354560,-3221225472,-5368709120,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_7)) (boxCovered_split_eq (bx := ⟨805306368,-2684354560,-3221225472,-5368709120,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_1 (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_14))))

end M036.CoverShard163_0
