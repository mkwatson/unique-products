module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard21_14`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard21_14
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1342177280,-2415919104,536870912,-4831838208,268435456,268435456,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 1074004096 [(816,(.leaf0 1074004162)),(2256,(.leaf0 3221487683))])),(672,(.branchN 1074004096 [(2982,(.leaf0
  1074004160)),(1105,(.branch1 1074004035 912 (.leaf0 4312006788) )),(1399,(.leaf0 1074004160)),(2162,(.leaf0 1074004099)),(2930,(.leaf0 3238264963))])),(97,(.leaf0 2147745858)),(146,(.leaf0 1074003970)),(914,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf
  .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(816,(.leaf0 2164523202)),(912,(.leaf0 3221487683)),(2256,(.leaf0 2164523075))])),(672,(.branchN 1074004097 [(2592,(.leaf0 3221487747)),(672,(.leaf0
  1074004160)),(912,(.branchN 1074004096 [(2640,(.leaf0 1074003972)),(2982,(.leaf0 1074004224)),(1105,(.branchN 1074004036 [(816,(.leaf0 1074003973)),(912,(.leaf0 5385748613) )])),(1399,(.leaf0 1074004224)),(2162,(.leaf0 1074004100)),(2930,(.leaf0 4312801412)),(6020,(.leaf0 1074003972))]))])),(97,(.leaf0 2147745858)),(146,(.leaf0 1074003970)),(914,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(816,(.leaf0 3255042242) ),(912,(.leaf0 2164523075)),(2256,(.leaf0 2164523075))])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(912,(.leaf0 3238264963)),(1488,(.leaf0 1074003971)),(2256,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.leaf0 1074004224))])),(721,(.leaf0 1074004099)),(1778,(.leaf0 1074004160)),(2546,(.leaf0
  1074004162) )])),(97,(.leaf0 2147745858)),(914,(.leaf0 1074003970))])))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(816,(.leaf0 3255042242)),(912,(.leaf0 3221487683)),(2256,(.branch1 2164523074 2256 (.branchN 2164523264 [(816,(.leaf0 5402526019)),(2256,(.branchN 2164523075 [(1488,(.leaf0 2164523397)),(1303,(.leaf0 6476267906))]))]))
  )])),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(2160,(.leaf0 1074536641)),(912,(.leaf0 3238264963)),(1104,(.leaf0 1074003971)),(2256,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.leaf0 1074004224)),(912,(.leaf0 1074798849))])),(721,(.leaf0 1074004099)),(1778,(.branch1 1074004160 816 (.leaf0 1074004226)) ),(2546,(.leaf0 1074004162))])),(97,(.leaf0 2147745858)),(914,(.leaf0
  1074003970))]))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branchN 2164523200 [(816,(.branch1 2164523266 2112
  (.leaf0 5402525893)) ),(2256,(.branch1 2164523076 1488 (.leaf0 2164523013)))]))),(672,(.branchN 1074004096 [(2640,(.leaf0 1074003971)),(2982,(.leaf0 1074004160)),(1105,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.leaf0 1074004224))])),(1399,(.leaf0 1074004160)),(2162,(.branch1 1074004099 672 (.leaf0 1074004227)) )])),(97,(.leaf0 2147745858)),(146,(.leaf0 1074003970)),(914,(.leaf0
  1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branch1 2164523074 2256 (.branchN 2164523200 [(816,(.branch1 4328784130 2112 (.leaf0 4328783877))),(2256,(.leaf0 2164523076))]))),(672,(.branchN 1074004034 [(816,(.leaf0 1074004160)),(912,(.leaf0 3238264963) ),(1488,(.leaf0 1074003971)),(2256,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.leaf0
  1074004224))])),(721,(.leaf0 1074004099)),(1778,(.leaf0 1074004160)),(2546,(.leaf0 1074004162))])),(2208,(.leaf0 1074004096)),(97,(.leaf0 2147745858)),(914,(.leaf0 1074003970))]) ))) (.split ⟨1,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(480,(.branchN 2164523136 [(816,(.leaf0 3255042242)),(912,(.leaf0 3221487683)),(2640,(.leaf0 2164523201)),(2256,(.branch1 2164523074 2256
  (.branchN 2164523075 [(912,(.leaf0 5419302981)),(1488,(.leaf0 2164523013))])))])),(672,(.branchN 1074004096 [(2640,(.leaf0 1074003971)),(2982,(.leaf0 1074004160)),(1105,(.branchN 1074004161 [(480,(.leaf0 4312006788)),(672,(.leaf0 1074004224) )])),(1399,(.leaf0 1074004160)),(1394,(.leaf0 3238264963)),(2162,(.branchN 1074004161 [(672,(.leaf0 1074004224)),(912,(.branchN 1074004099 [(672,(.leaf0
  1074004291)),(912,(.leaf0 5385748613))]))]))])),(97,(.leaf0 2147745858)),(146,(.leaf0 1074003970)),(914,(.leaf0 1074003970) )]))) (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard21_14
