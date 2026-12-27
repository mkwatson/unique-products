module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard27_9`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard27_9
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-3758096384,-536870912,3758096384,-3758096384,536870912,536870912,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-4026531840,-536870912,3758096384,-3758096384,268435456,536870912,536870912,536870912⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.leaf0 1074270336)),(336,(.leaf0 1074003970)),(337,(.branch1 1074004096 816 (.branch1 1074003970 816 (.leaf0 1074003972)))),(2738,(.leaf0 1074004034)),(2216,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032
  [(2112,(.leaf0 1074004097) ),(2592,(.leaf0 1074004096)),(336,(.leaf0 1074003970)),(337,(.branch1 1074004096 816 (.leaf0 1074003970))),(2738,(.leaf0 1074004034))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(337,(.leaf0 1074003970) )]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(816,(.leaf0 1074004096)),(2592,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(337,(.leaf0 1074003970))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0
  1074004097)),(2592,(.branch1 1074004096 1056 (.leaf0 1074528449))),(144,(.branch1 1074266241 912 (.leaf0 1074536514) )),(336,(.leaf0 1074003970)),(337,(.branch1 1074003970 480 (.leaf0 1074004096)))])))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-805306368,3489660928,-3758096384,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(336,(.leaf0 1074003970)),(1872,(.branch1 1074003970 816 (.branch1 1074004099 672 (.leaf0 1074004100)))),(1399,(.branch1 1074004034 912 (.branch1 1074003970 672 (.leaf0 1074004036)) )),(2738,(.leaf0 2147745858))]))) (.leaf (.closed ⟨0,by decide⟩
  (.branch1 1074004032 2592 (.leaf0 1074270336))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(336,(.leaf0 1074003970)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branch1 1074003972 672 (.branch1 1074004288 2592 (.branch1 1074004037 2592 (.leaf0 1075581378))))) )),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912
  (.branch1 1074003970 672 (.branch1 1074004288 2592 (.branch1 1074004037 2592 (.leaf0 1075581380))))))),(2738,(.leaf0 2147745858))]))) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(1872,(.branch1 1074003970 816 (.leaf0 1074004099)) ),(1399,(.branch1 1074004097 912 (.leaf0 1074004162))),(2738,(.leaf0 2148012098))]))) (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(336,(.leaf0 1074004097)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branch1 1074004100 672 (.leaf0 1074004229))))),(1399,(.branch1 1074004034 912 (.branch1 1074004097 912 (.branch1 1074004226 672 (.leaf0 1074004037)) ))),(2738,(.leaf0 2148012098))])))))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0
  1074004097)),(816,(.leaf0 1074004096)),(2592,(.leaf0 1074004096)),(912,(.leaf0 1074004034)),(336,(.leaf0 1074003970)),(1872,(.branchN 1074004096 [(816,(.branch1 1074003970 816 (.branchN 1074003972 [(480,(.leaf0 1074004165)),(672,(.branch1 1074004288 2592 (.branchN 1074004229 [(2112,(.leaf0 1074004419)),(816,(.leaf0 1074004416) ),(2592,(.leaf0 1074004418))])))]))),(912,(.leaf0
  1074004035))])),(337,(.branchN 1074004096 [(816,(.branchN 1074003970 [(816,(.branch1 1074003972 672 (.branch1 1074003973 816 (.branch1 1074004288 2592 (.branch1 1074004103 672 (.branchN 1074004037 [(816,(.leaf0 1074004544)),(2592,(.leaf0 1074004546))]))) ))),(2256,(.leaf0 1074004226))])),(912,(.leaf0 1074004161))])),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branchN 1074003970
  [(480,(.leaf0 1074004101)),(672,(.branch1 1074004288 2592 (.branchN 1074004037 [(2112,(.leaf0 1074004417)),(816,(.leaf0 1074004416)),(2592,(.leaf0 1074004420))])) )])))),(2738,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(912,(.branch1 3238264899 2112 (.leaf0 3238265089)))])),(2216,(.branch1 1074004097 912 (.branch1 1074003970 672 (.branch1 1074003972 816 (.branch1 1074004224 2592 (.branch1
  1074004166 672 (.branchN 1074004036 [(816,(.leaf0 1074004480)),(2592,(.leaf0 1074004480))]))) )))),(2793,(.leaf0 1074004097))])))) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-805306368,4026531840,-3758096384,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(336,(.leaf0 1074004097))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(336,(.leaf0 1074004097)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branch1
  1074003972 672 (.branch1 1074004229 2592 (.leaf0 1075319170) ))))),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branch1 1074003970 672 (.branch1 1074004037 2592 (.leaf0 1075319172)))))),(2738,(.leaf0 2148012098))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336) ),(336,(.leaf0 1074004097)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816
  (.branch1 1074003972 672 (.branch1 1074004229 2592 (.leaf0 1075319170)))))),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branch1 1074003970 672 (.branch1 1074004037 2592 (.leaf0 1075319172)))))),(2738,(.leaf0 2148012098) )]))))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.leaf0
  1074004096)),(336,(.leaf0 1074003970)),(1872,(.branch1 1074003970 816 (.branch1 1074003971 672 (.branch1 1074004224 2592 (.branch1 1074004036 2592 (.leaf0 1074004354)))))),(337,(.branch1 1074004096 816 (.branch1 1074003970 816 (.leaf0 1074003972))) ),(1399,(.branch1 1074003970 672 (.branch1 1074004160 2592 (.branch1 1074004035 2592 (.leaf0 1074004288))))),(2738,(.leaf0
  2147745858)),(2216,(.branch1 1074003970 672 (.leaf0 1074003971)))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(336,(.leaf0 1074003970)),(337,(.branch1 1074003970 480 (.leaf0 1074004096)) )])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(2592,(.leaf0 1074004096)),(336,(.leaf0
  1074003970)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branchN 1074003972 [(480,(.leaf0 5436080325)),(672,(.branch1 1074004288 2592 (.branch1 1074004229 2592 (.leaf0 1074004418))))])))),(337,(.branch1 1074004096 816 (.branch1 1074003970 816 (.leaf0 1074003972) ))),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branchN 1074003970 [(480,(.leaf0
  5402525829)),(672,(.branch1 1074004288 2592 (.branch1 1074004037 2592 (.leaf0 1074004420))))])))),(2738,(.branch1 2147745858 912 (.branch1 3238264899 2112 (.leaf0 3238265089))) ),(2216,(.branch1 1074003970 672 (.leaf0 1074003971)))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(336,(.leaf0 1074003970)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816
  (.branchN 1074003972 [(480,(.leaf0 5436080325)),(672,(.branch1 1074004288 2592 (.branch1 1074004229 2592 (.leaf0 1074004418))))]))) ),(337,(.branch1 1074004096 816 (.branch1 1074003970 816 (.leaf0 1074003972)))),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branchN 1074003970 [(480,(.leaf0 5402525829)),(672,(.branch1 1074004288 2592 (.branch1 1074004037 2592 (.leaf0
  1074004420))))])))),(2738,(.leaf0 2147745858)),(2216,(.leaf0 1074003970) )])))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-3489660928,-268435456,3758096384,-3758096384,268435456,268435456,536870912,536870912⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(337,(.leaf0 1074003970))]))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2592 (.leaf0 1074270336)))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2592 (.leaf0 1074270336)))))) (.split ⟨0,by decide⟩ (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004097)),(816,(.leaf0 1074004096)),(2592,(.leaf0 1074004096)),(912,(.leaf0 1074004034) ),(337,(.leaf0 1074003970))]))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.leaf0 1074004096)),(912,(.leaf0 2147745858)),(337,(.leaf0 1074003970))]))) (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(337,(.leaf0 1074003970))])))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(816,(.leaf0 1074004096)),(2592,(.leaf0 1074004096) ),(912,(.leaf0 2147745858)),(337,(.leaf0 1074003970))])))))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2592 (.leaf0 1074270336)))) (.split ⟨1,by
  decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074270336)),(1872,(.branch1 1074003970 816 (.branch1 1074004099 672 (.leaf0 1074004036)))),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branch1 1074004162 672 (.leaf0 1074004037))) ))]))) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 2592 (.leaf0 1074270336)))))) (.split ⟨0,by decide⟩ (.leaf (.closed
  ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(336,(.leaf0 1074003970)),(337,(.branch1 1074003970 480 (.leaf0 1074004096)))]))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0 1074004096)),(336,(.leaf0 1074003970)),(1872,(.branch1 1074004096 816 (.branch1 1074003970 816 (.branchN 1074003972 [(480,(.leaf0 5436080325) ),(672,(.branch1
  1074004288 2592 (.branch1 1074004229 2592 (.leaf0 1074004418))))])))),(337,(.branch1 1074004096 816 (.leaf0 1074003970))),(1399,(.branch1 1074004097 912 (.branch1 1074004034 912 (.branchN 1074003970 [(480,(.leaf0 5402525829)),(672,(.branch1 1074004288 2592 (.branch1 1074004037 2592 (.leaf0 1074004420))) )]))))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2592,(.leaf0
  1074004096)),(337,(.leaf0 1074003970))]))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-3489660928,-536870912,3758096384,-3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3489660928,-805306368,3758096384,-3758096384,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)))

end M036.CoverShard27_9
