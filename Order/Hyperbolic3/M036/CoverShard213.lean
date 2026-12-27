module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness shard `CoverShard213`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard213
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,-1073741824,7516192768,-2147483648,536870912,1073741824,1073741824,2147483648⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) shardBox
  (.split ⟨1,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf
  .outsideGeom))))) = true := by
  decide +kernel

public theorem covered : BoxCovered shardBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard213
