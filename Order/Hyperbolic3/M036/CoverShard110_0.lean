module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard110_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard110_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1073741824,3221225472,536870912,536870912,1073741824,1073741824,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by
  decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩
  (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf
  .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by
  decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩
  (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))
  (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard110_0
