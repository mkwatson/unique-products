module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard116_4`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard116_4
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨3758096384,536870912,-4831838208,3758096384,536870912,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 480 (.branchN 1074004097 [(2112,(.leaf0
  3255042051)),(1056,(.leaf0 1074004035)),(2592,(.leaf0 1074004160))]) )))) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branch1 1074004034 912 (.branchN 1074004097 [(2112,(.leaf0 4328783940)),(1056,(.leaf0 1074004036)),(2592,(.branch1 1074004226 912 (.branch1 1074004224 672 (.leaf0 1074004294)))),(337,(.leaf0 1074004227))]))),(672,(.branch1
  1074003970 2592 (.branch1 1074004161 2592 (.branch1 1074004225 912 (.branch1 1074004289 2592 (.branch1 1074004226 912 (.leaf0 1074004167)) ))))),(914,(.leaf0 2147745858))]))))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 480 (.branch1 1074004034 912 (.branchN 1074003970 [(1778,(.branch1 1074004224 816 (.leaf0 1074004291))),(2546,(.leaf0 1074004100))]))) )) (.split
  ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074004032 480 (.branch1 1074004034 912 (.branchN 1074003970 [(1399,(.leaf0 1074004224)),(1778,(.leaf0 1074003972))])))))))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(480,(.branchN 1074004097 [(2112,(.leaf0 1074004035) ),(1056,(.leaf0 1074004160)),(2592,(.branch1 1074004161 912 (.branch1 1074004160 672 (.branch1 1074003973 2592 (.branch1 1074004229 2592 (.branch1 1074004417 2592 (.branch1 1074004481 912 (.branch1 1074004418 2592 (.leaf0 1074004234))))))))),(337,(.leaf0
  1074004160)),(1778,(.leaf0 1074004160))]) ),(2784,(.branch1 1074004096 672 (.branch1 1074003971 2592 (.branch1 1074004097 912 (.branch1 1074004290 816 (.leaf0 1074004230)))))),(672,(.branchN 1074003970 [(2592,(.branch1 1074004161 2592 (.branch1 1074004225 912 (.branchN 1074004290 [(2400,(.leaf0 1075331457)),(2592,(.branchN 1074004226 [(672,(.leaf0 1074004231)),(2976,(.branch1 1074003975 816
  (.leaf0 1074004296))),(912,(.branch1 1074004167 2592 (.branch1 1074003976 816 (.leaf0 1074004425))) )])),(1016,(.leaf0 1075335556))])))),(2448,(.leaf0 1074004160))])),(1488,(.leaf0 1074004096)),(630,(.branch1 1074004096 672 (.branch1 1074004160 816 (.branch1 1074802690 816 (.leaf0 1074802885)))) ),(2934,(.leaf0 1074004097)),(1441,(.branch1 1074004096 816 (.branchN 1074536450 [(2592,(.branch1
  1074536452 816 (.leaf0 1074536581))),(2448,(.leaf0 1074798848))]))),(914,(.leaf0 1074004034))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard116_4
