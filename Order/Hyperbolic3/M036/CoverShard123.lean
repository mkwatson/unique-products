module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard123_0
public import Order.Hyperbolic3.M036.CoverShard123_1
public import Order.Hyperbolic3.M036.CoverShard123_2

/-!
# Generated data: covering witness shard `CoverShard123`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard123
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,-1073741824,2684354560,-1073741824,536870912,1073741824,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1073741824,2684354560,-1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard123_0.covered M036.CoverShard123_1.covered) M036.CoverShard123_2.covered)

end M036.CoverShard123
