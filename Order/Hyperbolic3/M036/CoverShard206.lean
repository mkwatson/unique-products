module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness shard `CoverShard206`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard206
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨1073741824,-1073741824,4294967296,-4294967296,1073741824,1073741824,4294967296,4294967296⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) shardBox
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩
  (.branchN 1074003969 [(1056,(.branchN 1074004096 [(2112,(.leaf0 1074004035)),(816,(.leaf0 1074536640))])),(2592,(.leaf0 1074004096)),(480,(.branch1 2164523010 816 (.leaf0 2164523011))),(672,(.leaf0 1074004034) )])))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 480 (.leaf0 2164523010))))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by
  decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074003969)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.leaf0 1074003969))))))) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by
  decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(1056,(.branch1 1074266240 2112 (.leaf0 1074266179) )),(480,(.branch1 2164523010 816 (.leaf0 2164523011))),(672,(.leaf0 1074266178))]))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by
  decide⟩ (.branch1 1074003969 480 (.leaf0 2164523010)))) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨1,by decide⟩ (.branch1 1074003969 2736 (.leaf0 2164523010) ))) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.leaf
  .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branch1 1074003969 480 (.leaf0 2164523010)))) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by
  decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .anchorOutside))) (.leaf .outsideGeom))))) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf
  .anchorOutside) (.leaf .outsideGeom))))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.leaf .outsideGeom))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩
  (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.leaf .outsideGeom)))) (.leaf
  .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf
  .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))))) (.leaf .outsideGeom)))))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.leaf .outsideGeom)) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .outsideGeom))) (.leaf
  .outsideGeom))) (.split ⟨1,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .anchorOutside)) (.leaf .outsideGeom))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.leaf
  .outsideGeom)))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .anchorOutside))) (.leaf .outsideGeom)))
  (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.leaf .outsideGeom)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf
  .anchorOutside) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.leaf .outsideGeom))) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.leaf .outsideGeom))))) (.leaf
  .outsideGeom)))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.leaf
  .outsideGeom)) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom)))) (.leaf .outsideGeom)) (.leaf .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered shardBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard206
