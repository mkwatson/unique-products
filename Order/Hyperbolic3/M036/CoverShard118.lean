module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard118_0
public import Order.Hyperbolic3.M036.CoverShard118_1
public import Order.Hyperbolic3.M036.CoverShard118_2

/-!
# Generated data: covering witness shard `CoverShard118`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard118
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨1073741824,-3221225472,-3221225472,-1073741824,1073741824,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard118_0.covered (boxCovered_split_eq (bx := ⟨1610612736,-3221225472,-3221225472,-1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard118_1.covered M036.CoverShard118_2.covered))

end M036.CoverShard118
