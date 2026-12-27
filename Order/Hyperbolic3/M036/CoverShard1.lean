module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard1_0
public import Order.Hyperbolic3.M036.CoverShard1_1
public import Order.Hyperbolic3.M036.CoverShard1_2
public import Order.Hyperbolic3.M036.CoverShard1_3
public import Order.Hyperbolic3.M036.CoverShard1_4
public import Order.Hyperbolic3.M036.CoverShard1_5
public import Order.Hyperbolic3.M036.CoverShard1_6
public import Order.Hyperbolic3.M036.CoverShard1_7
public import Order.Hyperbolic3.M036.CoverShard1_8
public import Order.Hyperbolic3.M036.CoverShard1_9
public import Order.Hyperbolic3.M036.CoverShard1_10
public import Order.Hyperbolic3.M036.CoverShard1_11
public import Order.Hyperbolic3.M036.CoverShard1_12

/-!
# Generated data: covering witness shard `CoverShard1`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard1
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,2147483648,1610612736,1073741824,1073741824,2147483648,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,1073741824,1610612736,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,1073741824,1610612736,536870912,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,1610612736,536870912,536870912,1073741824,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard1_0.covered (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,1879048192,536870912,536870912,1073741824,268435456,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard1_1.covered M036.CoverShard1_2.covered)) M036.CoverShard1_3.covered) (boxCovered_split_eq (bx := ⟨-3221225472,1073741824,1610612736,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,1610612736,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard1_4.covered (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,1610612736,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard1_5.covered M036.CoverShard1_6.covered)) M036.CoverShard1_7.covered)) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,1610612736,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,1610612736,536870912,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard1_8.covered M036.CoverShard1_9.covered) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,1610612736,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard1_10.covered (boxCovered_split_eq (bx := ⟨-2684354560,3221225472,1610612736,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard1_11.covered M036.CoverShard1_12.covered))))

end M036.CoverShard1
