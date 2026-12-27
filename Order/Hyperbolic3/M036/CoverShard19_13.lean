module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard19_13`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard19_13
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-2415919104,-536870912,3758096384,-2684354560,268435456,536870912,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 2164523075)),(337,(.branchN 2164523011 [(480,(.leaf0 2164523076)),(672,(.leaf0 2164523266))])),(721,(.leaf0 2164523075)),(1778,(.leaf0 2164523202))])),(672,(.branchN
  1074004034 [(816,(.leaf0 1074004160)),(2592,(.branchN 1074004160 [(816,(.leaf0 1074004224)),(1056,(.leaf0 1074004225) )])),(912,(.leaf0 3238264963))])),(1441,(.branch1 1074004096 1056 (.leaf0 1074004099))),(146,(.leaf0 2147745921)),(914,(.leaf0 1074004097))]))) (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0
  2164523201)),(336,(.leaf0 2164523075)),(337,(.branch1 2164523011 480 (.leaf0 2164523076)) ),(721,(.leaf0 2164523075)),(1778,(.leaf0 2164523202))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2592,(.leaf0 1074004160))])),(1441,(.leaf0 1074004096)),(146,(.leaf0 2147745921))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969
  [(480,(.branchN 2164523010 [(816,(.branchN 2164523074 [(576,(.leaf0 2165309698) ),(2112,(.branchN 2164523265 [(480,(.branch1 2164523328 816 (.leaf0 6477578626))),(672,(.leaf0 2165571906))])),(336,(.leaf0 2164523076)),(337,(.branch1 2164523012 480 (.leaf0 2164523205))),(721,(.leaf0 2164523076)),(2354,(.leaf0 2164523264)),(1778,(.branch1 2164523266 480 (.leaf0 2164523205))),(5864,(.leaf0
  2164523012) )])),(480,(.leaf0 2164523075)),(2256,(.leaf0 2164523202)),(49,(.leaf0 2164523011))])),(672,(.branchN 1074004034 [(2112,(.leaf0 1074003971)),(816,(.branch1 1074004160 912 (.leaf0 1074004100))),(2592,(.branchN 1074004096 [(2592,(.branchN 1074004160 [(816,(.leaf0 1074004290)),(1056,(.branch1 1074004289 912 (.branch1 1074004353 672 (.leaf0 1075601861))) ),(2592,(.branch1 1074004288 912
  (.leaf0 1074004102))),(289,(.leaf0 1074004101)),(1154,(.branch1 1075065152 816 (.leaf0 1075065158)))])),(912,(.leaf0 1074004100)),(2448,(.branch1 1074004164 672 (.branch1 1074003973 672 (.branch1 1074003974 816 (.branch1 1074003975 672 (.branch1 1074004166 2592 (.branch1 1074004544 912 (.leaf0 1074004490))))) )))]))])),(2208,(.leaf0 1074266240)),(630,(.branch1 1074004096 816 (.leaf0
  1074528258))),(1441,(.branch1 1074004096 2448 (.leaf0 1074528258)))])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201) ),(336,(.leaf0 2164523075)),(337,(.branch1 2164523011 480 (.leaf0 2164523076))),(1778,(.leaf0
  2164523202))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2592,(.branchN 1074004096 [(2592,(.branchN 1074004160 [(816,(.leaf0 1074004288)),(1056,(.branch1 1074004165 816 (.leaf0 1074004352))),(2592,(.leaf0 1074004288)),(289,(.leaf0 1074004101)),(1154,(.leaf0 1075065154) )])),(2448,(.leaf0 1074004164))]))])),(1441,(.leaf0 1074004096))]))) (.leaf .outsideGeom)) (.split ⟨2,by decide⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523074 [(2112,(.leaf0 2164523201)),(336,(.leaf0 2164523075)),(337,(.branch1 2164523011 480 (.leaf0 2164523076)) ),(1778,(.leaf0 2164523202))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2592,(.branchN 1074004096 [(2592,(.branchN 1074004160
  [(816,(.leaf0 1074004288)),(1056,(.branch1 1074004165 816 (.leaf0 1074004352))),(2592,(.leaf0 1074004288)),(289,(.leaf0 1074004101)),(1154,(.leaf0 1075065153))])),(2448,(.leaf0 1074004164))]) )])),(1441,(.leaf0 1074004096))]))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf
  .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard19_13
