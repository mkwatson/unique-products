module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard102_0
public import Order.Hyperbolic3.M036.CoverShard102_1
public import Order.Hyperbolic3.M036.CoverShard102_2
public import Order.Hyperbolic3.M036.CoverShard102_3
public import Order.Hyperbolic3.M036.CoverShard102_4

/-!
# Generated data: covering witness shard `CoverShard102`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard102
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,-2684354560,1073741824,-3221225472,536870912,536870912,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-536870912,-2684354560,536870912,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-536870912,-2684354560,536870912,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard102_0.covered M036.CoverShard102_1.covered) M036.CoverShard102_2.covered) (boxCovered_split_eq (bx := ⟨-536870912,-2684354560,1610612736,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard102_3.covered M036.CoverShard102_4.covered))

end M036.CoverShard102
