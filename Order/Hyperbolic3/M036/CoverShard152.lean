module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard152_0
public import Order.Hyperbolic3.M036.CoverShard152_1
public import Order.Hyperbolic3.M036.CoverShard152_2

/-!
# Generated data: covering witness shard `CoverShard152`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard152
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,2147483648,536870912,1073741824,1073741824,2147483648,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard152_0.covered (boxCovered_split_eq (bx := ⟨-3221225472,2147483648,536870912,1610612736,1073741824,2147483648,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard152_1.covered M036.CoverShard152_2.covered))

end M036.CoverShard152
