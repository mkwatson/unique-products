module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard157_0
public import Order.Hyperbolic3.M036.CoverShard157_1
public import Order.Hyperbolic3.M036.CoverShard157_2
public import Order.Hyperbolic3.M036.CoverShard157_3

/-!
# Generated data: covering witness shard `CoverShard157`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard157
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,2684354560,-2147483648,6442450944,536870912,536870912,2147483648,2147483648⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard157_0.covered (boxCovered_split_eq (bx := ⟨-536870912,2684354560,-1073741824,6442450944,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-536870912,2684354560,-1073741824,5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard157_1.covered M036.CoverShard157_2.covered) M036.CoverShard157_3.covered))

end M036.CoverShard157
