module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard25_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard25_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1610612736,2684354560,-1610612736,5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.leaf0 1074004034)),(480,(.branch1
  1074004097 2256 (.branch1 1074003971 2256 (.leaf0 1074004225) ))),(672,(.branchN 1074003970 [(816,(.leaf0 1074003971)),(2640,(.leaf0 1074004160)),(2256,(.branch1 1074003971 816 (.branch1 1074004164 912 (.leaf0 1075065153)))),(1105,(.leaf0 1074004035)),(2162,(.leaf0 1074004161))])),(1440,(.branchN 1074004034 [(480,(.branch1 1074004161 2256 (.branch1 1074003970 816 (.branch1 1074003972 2256
  (.leaf0 1074004357)) ))),(672,(.leaf0 1074003971))])),(2208,(.leaf0 1074003970)),(97,(.leaf0 1074004097)),(146,(.leaf0 1074004096))])))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.leaf0 1074004034)),(2400,(.leaf0 1074003970)),(480,(.branch1 1074004097 2256 (.branch1 1074003971 2256 (.branch1 1074003972 816 (.branch1 1074004101 2256
  (.leaf0 6459490561) ))))),(672,(.branchN 1074003970 [(2112,(.leaf0 1074003971)),(816,(.leaf0 1074003971)),(2640,(.leaf0 1074004160)),(2256,(.branch1 1074003971 816 (.branch1 1074004164 912 (.leaf0 1075065153)))),(1105,(.leaf0 1074004035)),(2162,(.leaf0 1074004161) )])),(1440,(.branch1 1074003970 816 (.branchN 1074004034 [(480,(.branch1 1074004225 2256 (.branch1 1074003973 2256 (.leaf0
  1074004355)))),(672,(.leaf0 1074003972))]))),(2208,(.leaf0 1074003970)),(97,(.leaf0 1074004097)),(146,(.leaf0 1074004096))]))) (.leaf .outsideGeom))))) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩
  (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.leaf0 2164523074)),(480,(.leaf0 1074004097)),(672,(.branchN 1074003970 [(816,(.leaf0 1074003971)),(2640,(.leaf0 1074004160)),(2256,(.branch1 3238264835 816 (.branch1 3238265025 912 (.leaf0 3239326017)))),(1105,(.leaf0 3238264899))])),(1440,(.branchN 2164523074 [(480,(.leaf0
  2164523201)),(672,(.leaf0 2164523011) )])),(2208,(.leaf0 1074003970)),(146,(.leaf0 1074004096)),(633,(.leaf0 1074004096))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.leaf0
  1074004034)),(480,(.branch1 1074004097 2256 (.branch1 1074003971 2256 (.leaf0 1074004225)) )),(672,(.branchN 1074003970 [(816,(.leaf0 1074003971)),(2640,(.leaf0 1074004160)),(2256,(.branch1 3238264835 816 (.branch1 3238265025 912 (.leaf0 3239326017)))),(1105,(.leaf0 1074004035))])),(1440,(.branch1 2164523010 816 (.branchN 2164523074 [(480,(.leaf0 2164523267)),(672,(.leaf0 2164523012))]))
  ),(2208,(.leaf0 1074003970)),(146,(.leaf0 1074004096)),(633,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.leaf0 1074004034)),(480,(.branch1 1074004097 2256 (.branch1 1074003971 2256 (.leaf0 1074004225)))),(672,(.branchN 1074003970 [(2640,(.leaf0 1074004160)),(2256,(.branch1 3238264835 816 (.branch1 3238264899 480
  (.branch1 3238265153 2256 (.leaf0 3238265028)) ))),(1105,(.leaf0 1074004035))])),(1440,(.branch1 2164523074 480 (.branch1 2164523201 2256 (.branch1 2164523010 816 (.branch1 2164523012 2256 (.leaf0 2164523397)))))),(146,(.leaf0 1074004096))]))) (.leaf .outsideGeom)))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.leaf0 2164523074) ),(480,(.branch1 1074004097
  2256 (.branch1 1074003971 2256 (.leaf0 1074004225)))),(672,(.branchN 1074003970 [(816,(.leaf0 1074003971)),(2640,(.leaf0 1074004160)),(2256,(.branch1 3238264835 816 (.branch1 3238265028 912 (.leaf0 3239326017)))),(1105,(.leaf0 3238264899))])),(1440,(.branchN 2164523074 [(480,(.branch1 2164523010 816 (.branch1 2164523201 2256 (.branch1 2164523013 2256 (.leaf0 2164523396)) ))),(672,(.leaf0
  2164523011))])),(2208,(.leaf0 1074003970)),(146,(.branch1 1074004096 2642 (.leaf0 3221487683))),(633,(.leaf0 1074004096))]))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard25_4
