module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard11_1`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard11_1
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨536870912,-3758096384,-1610612736,-5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970)),(528,(.branch1
  1074004096 2640 (.leaf0 1074004161))),(1488,(.leaf0 1074003970)),(2256,(.branch1 1074004097 480 (.branch1 3238264834 480 (.branchN 3238264835 [(192,(.leaf0 3238264901)),(816,(.branch1 3238264837 816 (.branch1 3238264966 480 (.branchN 3238265093 [(912,(.leaf0 3238265350)),(2256,(.leaf0 8674082888))])) ))])))),(1490,(.branch1 1074004096 816 (.leaf0 1074004162))),(3026,(.branch1 1074004034 2256
  (.leaf0 3255042050))),(3032,(.branch1 1074004034 912 (.leaf0 1074004035))),(3040,(.leaf0 1074004096))]) )) (.leaf .outsideGeom)))))))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩
  (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2640,(.leaf0 1074003970) ),(528,(.branch1 1074004096 2640 (.leaf0
  1074004161))),(1488,(.branch1 1074003970 1056 (.branch1 1074004035 2256 (.leaf0 1074802945)))),(2256,(.branch1 1074004097 480 (.branchN 3238264835 [(192,(.leaf0 3238264900)),(816,(.branch1 3238264836 816 (.branch1 3238264965 480 (.branchN 3238264964 [(816,(.branch1 3238265283 816 (.leaf0 3238265350))),(2256,(.leaf0 3238265283))]))) )]))),(1105,(.leaf0 1074270337)),(1489,(.branch1 1074004034 2256
  (.branch1 1074004161 480 (.branch1 4312006785 912 (.branch1 4312006787 912 (.branch1 4312006979 480 (.branchN 4312007110 [(912,(.leaf0 4312006728)),(2256,(.leaf0 4312006792))]))))))),(1490,(.branch1 1074004096 816 (.leaf0 1074004162) )),(2258,(.leaf0 1074004097)),(3026,(.branch1 1074003970 816 (.branchN 1074004034 [(912,(.leaf0 1074004036)),(2256,(.branch1 1074004225 480 (.branch1 5385748739 480
  (.branch1 5385748484 480 (.leaf0 5385748676)))))]))),(3032,(.branch1 1074004034 912 (.branchN 1074004035 [(912,(.leaf0 1074004036)),(2256,(.branch1 1074004225 480 (.branch1 5385748738 480 (.branch1 5385748484 480 (.leaf0 5385748548)) )))]))),(1503,(.leaf0 1074004034)),(3040,(.leaf0 1074004096))]))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split
  ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard11_1
