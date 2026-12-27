module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard10_0
public import Order.Hyperbolic3.M036.CoverShard10_1
public import Order.Hyperbolic3.M036.CoverShard10_2
public import Order.Hyperbolic3.M036.CoverShard10_3
public import Order.Hyperbolic3.M036.CoverShard10_4
public import Order.Hyperbolic3.M036.CoverShard10_5
public import Order.Hyperbolic3.M036.CoverShard10_6
public import Order.Hyperbolic3.M036.CoverShard10_7
public import Order.Hyperbolic3.M036.CoverShard10_8
public import Order.Hyperbolic3.M036.CoverShard10_9
public import Order.Hyperbolic3.M036.CoverShard10_10

/-!
# Generated data: covering witness shard `CoverShard10`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard10
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1610612736,-3221225472,1073741824,-3221225472,536870912,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,536870912,-3221225472,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,536870912,-3758096384,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,536870912,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,268435456,-3758096384,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard10_0.covered M036.CoverShard10_1.covered) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,805306368,-3758096384,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard10_2.covered M036.CoverShard10_3.covered)) M036.CoverShard10_4.covered) M036.CoverShard10_5.covered) (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,1610612736,-3221225472,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,1610612736,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,1610612736,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard10_6.covered (boxCovered_split_eq (bx := ⟨-1342177280,-3758096384,1610612736,-3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard10_7.covered M036.CoverShard10_8.covered)) M036.CoverShard10_9.covered) M036.CoverShard10_10.covered))

end M036.CoverShard10
