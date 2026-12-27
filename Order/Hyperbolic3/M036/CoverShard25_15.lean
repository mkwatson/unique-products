module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard25_15`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard25_15
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1610612736,3758096384,-536870912,5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.branch1 1074004097 912 (.branch1 1074532545 2256 (.branch1 1074532610 480 (.leaf0 1074532485))))),(480,(.branch1
  1074004097 2256 (.branch1 1074003971 2256 (.branch1 1074003972 816 (.branch1 1074004101 2256 (.branch1 6459490310 816 (.leaf0 6459490567)))) ))),(672,(.branchN 1074003970 [(2640,(.leaf0 1074004160)),(2256,(.branch1 1074003971 816 (.branch1 1074004164 912 (.leaf0 1075065153)))),(1105,(.leaf0 1074004035)),(2162,(.leaf0 1074004161))])),(1440,(.branch1 1074004034 480 (.branch1 1074004161 2256
  (.branch1 1074003970 816 (.leaf0 1074004165))) )),(97,(.branch1 1074004034 912 (.leaf0 3255042179))),(146,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branch1 1074004097 2256 (.branch1 1074003971 2256 (.branch1 1074003972 816
  (.branch1 1074004101 2256 (.branch1 6459490310 816 (.branchN 6459490567 [(912,(.leaf0 6461342211)),(2256,(.leaf0 6459490817))])) ))))),(672,(.branchN 1074003970 [(2640,(.leaf0 1074004160)),(2256,(.branch1 1074003971 816 (.branch1 1074004035 480 (.leaf0 1074004292)))),(1105,(.leaf0 1074004035)),(2162,(.leaf0 1074004161))])),(1440,(.branch1 1074003970 816 (.branch1 1074004099 912 (.leaf0
  1074004225) ))),(97,(.leaf0 1074004097)),(146,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by
  decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(864,(.branch1 1074004097 912 (.branch1 1074532418 480 (.branch1 1074532484 912 (.leaf0 5386277060) )))),(2400,(.leaf0 1074003970)),(480,(.branch1 1074004097 2256 (.branch1 1074003971 2256 (.branch1 1074003972 816 (.branch1 1074004101 2256 (.branch1 6459490310 816 (.branchN 6459490436
  [(192,(.leaf0 8606974465)),(816,(.branch1 6459490819 2256 (.leaf0 6459490881))),(480,(.leaf0 6459490822))])))) ))),(672,(.branchN 1074004096 [(816,(.branchN 1074003970 [(2112,(.leaf0 1074003972)),(2640,(.leaf0 1074004224)),(2256,(.branch1 1074003972 816 (.branch1 1074004292 480 (.branch1 1074004353 2256 (.branch1 1074004357 2256 (.leaf0 1074003976)))))),(1105,(.branch1 1074004225 912 (.branch1
  1075056708 480 (.branch1 1075056902 912 (.branch1 7534285185 2256 (.leaf0 7534285064))) ))),(2162,(.leaf0 1074004036))])),(480,(.leaf0 1074532544))])),(1440,(.branch1 1074003970 816 (.branch1 1074004099 912 (.leaf0 1074004225)))),(97,(.branch1 1074004034 912 (.branch1 3238264961 2256 (.branch1 3238265089 912 (.leaf0 3239317826))) )),(146,(.leaf0 1074004096)),(824,(.leaf0 1074003970))]))) (.leaf
  .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branch1 1074004097 2256 (.branch1 1074003971 2256 (.branch1 1074003972 816 (.branch1 1074004101 2256 (.branch1 6459490310 816 (.branchN 6459490436 [(192,(.leaf0 8606974465)),(816,(.branch1 6459490819 2256 (.leaf0 6459490881)))])))
  )))),(672,(.branchN 1074003970 [(2640,(.leaf0 1074004160)),(2256,(.branch1 1074003971 816 (.branch1 1074004035 480 (.leaf0 1074004292)))),(1105,(.leaf0 1074004035))])),(1440,(.leaf0 1074003970)),(146,(.leaf0 1074004096))]) )) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf
  .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard25_15
