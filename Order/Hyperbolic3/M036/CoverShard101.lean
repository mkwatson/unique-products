module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard101_0
public import Order.Hyperbolic3.M036.CoverShard101_1
public import Order.Hyperbolic3.M036.CoverShard101_2
public import Order.Hyperbolic3.M036.CoverShard101_3

/-!
# Generated data: covering witness shard `CoverShard101`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard101
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨1073741824,3221225472,-3221225472,2147483648,1073741824,1073741824,1073741824,2147483648⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard101_0.covered (boxCovered_split_eq (bx := ⟨1073741824,3221225472,-3221225472,3221225472,1073741824,1073741824,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard101_1.covered (boxCovered_split_eq (bx := ⟨1610612736,3221225472,-3221225472,3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard101_2.covered M036.CoverShard101_3.covered)))

end M036.CoverShard101
