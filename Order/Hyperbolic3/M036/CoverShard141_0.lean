module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard141_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard141_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨536870912,2684354560,-3221225472,6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branchN 2147745858 [(816,(.leaf0
  2147745795)),(912,(.branch1 3238264963 480 (.branch1 3238264836 2256 (.leaf0 3239313730))))])),(2640,(.leaf0 1074004096)),(528,(.branch1 1074004096 816 (.leaf0 1074003970) )),(2256,(.leaf0 1074266241)),(2982,(.leaf0 1074003970)),(721,(.branch1 2164523074 480 (.branch1 2164523010 816 (.branch1 2164523201 2256 (.branch1 2164523011 2256 (.leaf0 2165834116)))))),(2162,(.leaf0
  1074266241)),(2840,(.leaf0 1074003970))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074003969 [(1104,(.branch1 2147745858 912 (.branch1 3238264963 480 (.leaf0 3239059588)))),(2640,(.leaf0 1074004096)),(2256,(.leaf0 1074266241)),(2982,(.leaf0 1074003970)),(721,(.branch1 2164523074 480 (.branch1 2164523010 816 (.branch1 2164523201 2256 (.branch1 2164523011 2256 (.leaf0 2165834116))))) ),(2162,(.leaf0 1074266241)),(2840,(.branch1 1074003970 816 (.branch1 1074003971 2640 (.leaf0
  1074004224))))]))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1104,(.branch1 2147745858 912 (.branch1 3238264963 480 (.leaf0 3239059588)))),(2640,(.leaf0 1074004096)),(2256,(.leaf0 1074266241)),(2982,(.leaf0 1074003970) ),(721,(.branch1 2164523074 480 (.branch1 2164523010 816 (.branch1 2164523201 2256 (.branch1 2164523011 2256 (.leaf0
  2165834116)))))),(2162,(.leaf0 1074266241)),(2840,(.branch1 1074003970 816 (.branchN 1074003971 [(2640,(.leaf0 1074004224)),(2256,(.leaf0 4312793092))])))]))))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.branch1 2164523074 1056 (.leaf0 2164523200) )),(1104,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(912,(.branch1 3238264963 480
  (.branch1 3238264836 2256 (.leaf0 3239313730))))])),(2640,(.leaf0 1074004096)),(528,(.branch1 1074004096 816 (.leaf0 1074003970))),(2256,(.leaf0 1074266241)),(2982,(.leaf0 1074003970)),(1105,(.branch1 1074004097 912 (.branchN 1074536641 [(2256,(.branch1 1074536516 480 (.branchN 1074536580 [(816,(.leaf0 6510354816) ),(480,(.branch1 1074536452 2256 (.leaf0 1074536647)))]))),(721,(.leaf0
  4312539268))]))),(721,(.branch1 2164523074 480 (.branch1 2164523201 2256 (.branch1 2164523010 816 (.branch1 2164523011 2256 (.leaf0 2165834113))))) ),(2162,(.branch1 1074266178 912 (.branch1 3238527105 2256 (.leaf0 3238526980)))),(2930,(.branchN 1074270337 [(2256,(.branch1 1074270336 816 (.branch1 1074798659 480 (.branchN 1074798851 [(816,(.leaf0 6493839744)),(480,(.branch1 1074798595 2256
  (.leaf0 1074798727)))])))),(721,(.leaf0 3238531139))])),(2840,(.branch1 1074003970 816 (.branchN 1074003971 [(2640,(.leaf0 1074004224) ),(2256,(.leaf0 1074790404))])))]))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard141_0
