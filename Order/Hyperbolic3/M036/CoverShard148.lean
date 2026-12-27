module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard148_0
public import Order.Hyperbolic3.M036.CoverShard148_1

/-!
# Generated data: covering witness shard `CoverShard148`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard148
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨536870912,2684354560,1073741824,3221225472,536870912,536870912,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard148_0.covered M036.CoverShard148_1.covered)

end M036.CoverShard148
