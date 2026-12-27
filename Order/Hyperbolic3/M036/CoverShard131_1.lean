module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard131_1`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard131_1
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨1073741824,3221225472,-536870912,536870912,1073741824,1073741824,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf
  .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf
  .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf
  .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf
  .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf
  .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(576,(.branchN 2164523074
  [(768,(.branchN 2164523010 [(2352,(.branch1 2164523204 672 (.leaf0 2164523329)) ),(433,(.leaf0 2164523266))])),(48,(.leaf0 2164523201))])),(2016,(.branchN 2164785154 [(2352,(.branchN 3255304323 [(1824,(.leaf0 3255304448)),(672,(.branchN 3255304258 [(2352,(.leaf0 3255304512)),(2544,(.leaf0 3255304515))]))])),(625,(.leaf0 3238526979))]))]) ))) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.leaf
  (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(576,(.branchN 2164523010 [(2352,(.branch1 2164523139 672 (.branchN 2164523011 [(2352,(.branch1 2164523269 672 (.leaf0 2164523393))),(432,(.leaf0 2164523205))]))),(433,(.leaf0 2164523202))])),(2016,(.branchN 2164785154 [(2352,(.branch1 3255304323 672 (.branchN 3255304258 [(2352,(.leaf0 3255304512)),(2544,(.leaf0 3255304515))])) ),(625,(.leaf0
  3238526979))]))])))))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))))))) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard131_1
