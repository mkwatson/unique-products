module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard147_2`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard147_2
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1073741824,-1073741824,6442450944,-4294967296,1073741824,1073741824,2147483648,4294967296⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074003969 [(480,(.branch1 2164523074 2112 (.leaf0 2164523201) )),(672,(.branch1 1074004096 2592 (.branch1 1074004035 2592 (.branch1 1074004036 912 (.branchN 1074004224 [(816,(.leaf0 1074004355)),(2592,(.branch1 1074004352 816 (.leaf0 1074004418)))]))))),(914,(.leaf0 1074004097))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩
  (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.branch1 2164523011 480 (.leaf0 4312006724) )),(2354,(.leaf0 3238265024))])),(672,(.branch1 1074004096 2592 (.branch1 1074004035 2592 (.branch1 1074004036 912 (.branchN 1074004101 [(2592,(.branchN 1074004100 [(2976,(.leaf0 1074004416)),(912,(.branch1 1074004419 2592 (.leaf0 1074004480)))])),(2552,(.leaf0
  1074003974))])))) ),(914,(.leaf0 1074266241))]))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by
  decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2112 (.leaf0 2164523011)) ),(672,(.branch1 1074004096 2592 (.branch1 1074004035 2592 (.branch1 1074004036 912 (.branch1 1074004100 912 (.leaf0 1074004355))))))]))) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2112 (.leaf0
  2164523011))),(672,(.branchN 1074004096 [(2592,(.branch1 1074004035 2592 (.branch1 1074004100 912 (.branch1 1074004291 816 (.leaf0 1074004230)))) ),(2448,(.leaf0 1074003971))]))]))) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2112 (.leaf0 2164523011))),(672,(.branchN 1074004096 [(2592,(.branch1 1074004035 2592
  (.branch1 1074004036 912 (.branch1 1074004100 912 (.leaf0 1074004355))))),(2448,(.leaf0 1074003971))]) )]))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(576,(.leaf0 2164523202)),(2112,(.branch1 2164523137 912 (.branch1 2164523011 480 (.leaf0 2164523077)))),(2354,(.leaf0 2164523075))])),(672,(.branchN 1074266240
  [(2592,(.branchN 1074266179 [(816,(.leaf0 1074266368)),(1056,(.branch1 1074798849 672 (.leaf0 1075052865))),(2592,(.branch1 1074266244 912 (.branch1 1074266433 912 (.branch1 1074266435 816 (.leaf0 1074266503) )))),(1350,(.branch1 1074790658 2592 (.leaf0 1074790657)))])),(2448,(.leaf0 1074266115))]))]))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074003969 [(480,(.branch1 2164523074 2112 (.leaf0 2164523011))),(672,(.branch1 1074266240 2592 (.branchN 1074266179 [(1056,(.branch1 1074798849 672 (.leaf0 1075052548) )),(2592,(.branch1 1074266180 912 (.branch1 1074266244 912 (.leaf0 1074266499))))])))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom))
  (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard147_2
