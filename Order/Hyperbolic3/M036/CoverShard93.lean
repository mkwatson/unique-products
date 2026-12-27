module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard93_0
public import Order.Hyperbolic3.M036.CoverShard93_1
public import Order.Hyperbolic3.M036.CoverShard93_2
public import Order.Hyperbolic3.M036.CoverShard93_3
public import Order.Hyperbolic3.M036.CoverShard93_4

/-!
# Generated data: covering witness shard `CoverShard93`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard93
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,-2147483648,1073741824,-1073741824,1073741824,2147483648,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard93_0.covered (boxCovered_split_eq (bx := ⟨-3221225472,-2147483648,1610612736,-1073741824,1073741824,2147483648,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard93_1.covered (boxCovered_split_eq (bx := ⟨-3221225472,-1073741824,1610612736,-1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-1073741824,1610612736,-1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard93_2.covered M036.CoverShard93_3.covered) M036.CoverShard93_4.covered)))

end M036.CoverShard93
