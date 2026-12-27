module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard146_0
public import Order.Hyperbolic3.M036.CoverShard146_1

/-!
# Generated data: covering witness shard `CoverShard146`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard146
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,2147483648,1073741824,-2147483648,1073741824,2147483648,1073741824,2147483648⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard146_0.covered M036.CoverShard146_1.covered)

end M036.CoverShard146
