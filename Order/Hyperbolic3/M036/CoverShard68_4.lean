module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard68_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard68_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1610612736,3758096384,536870912,5905580032,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))
  (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096) ),(528,(.branch1 1074003970 2640 (.leaf0 1074004035))),(1488,(.leaf0 1074004096)),(2256,(.branch1 1074004034 480 (.branch1 1074004096 480 (.branchN 1074004160 [(192,(.branch1 1074004288 480 (.branch1 1074004289 720 (.leaf0
  1075581319)))),(816,(.branchN 1074004292 [(912,(.leaf0 6459490438)),(2256,(.branch1 1074004357 720 (.leaf0 1075581255)))]))])) )),(1105,(.leaf0 2164523074)),(1490,(.branch1 1074003970 816 (.leaf0 1074004099))),(3026,(.leaf0 1074004097)),(3032,(.leaf0 1074266240))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0
  1074004096)),(528,(.branch1 1074003970 2640 (.leaf0 1074004035))),(1488,(.leaf0 1074004096) ),(2256,(.branch1 1074004034 480 (.branch1 1074532480 480 (.branchN 1074532544 [(192,(.branch1 1074532672 480 (.branch1 1075335489 720 (.leaf0 1075581319)))),(816,(.branchN 1074532676 [(912,(.leaf0 6460018822)),(2256,(.branch1 1075335553 720 (.leaf0 1075581255)))]))])))),(1490,(.branch1 1074003970 816
  (.leaf0 1074004099)) ),(3026,(.branch1 1074004097 2256 (.leaf0 1074536576))),(3032,(.branch1 1074266241 912 (.leaf0 1074266305))),(3040,(.leaf0 1074266114))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by
  decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096) ),(528,(.branch1 1074003970 2640 (.leaf0 1074004035))),(1488,(.leaf0 1074004096)),(2256,(.branch1 1074004034 480
  (.branch1 1074532480 480 (.branchN 1074532544 [(192,(.leaf0 1074532673)),(816,(.branch1 1074532672 816 (.branch1 1074532676 2256 (.leaf0 1075597765))))])))),(1490,(.branch1 1074003970 816 (.leaf0 1074004099)) ),(3026,(.branch1 1074004097 2256 (.leaf0 1074536576))),(3032,(.branch1 1074266241 912 (.leaf0 1074266305)))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split
  ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2640,(.leaf0 1074004096)),(528,(.branch1 1074003970 2640 (.leaf0 1074004035))),(1488,(.branch1 1074004096 1056 (.branch1 1074536641 2256 (.leaf0 4346359940) ))),(2256,(.branchN 1074004096 [(816,(.leaf0 1074004162)),(480,(.branch1 1074004034 480 (.branchN 1074794752 [(192,(.leaf0
  1074794817)),(816,(.branch1 1074794816 816 (.branch1 1074794819 2256 (.leaf0 1075597766))))]))),(672,(.leaf0 1074004034))])),(1489,(.branch1 1074270337 2256 (.branch1 1074536515 480 (.branch1 1074536642 912 (.branch1 1074536769 2256 (.leaf0 1075335554) ))))),(1490,(.branch1 1074003970 816 (.leaf0 1074004099))),(3026,(.branchN 1074004097 [(2256,(.leaf0 1074536641)),(1105,(.leaf0
  3238789248))])),(3032,(.branch1 1074266241 912 (.branch1 1074266305 2256 (.leaf0 1074802945))) )]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard68_4
