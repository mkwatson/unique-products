module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard12_0
public import Order.Hyperbolic3.M036.CoverShard12_1
public import Order.Hyperbolic3.M036.CoverShard12_2
public import Order.Hyperbolic3.M036.CoverShard12_3
public import Order.Hyperbolic3.M036.CoverShard12_4
public import Order.Hyperbolic3.M036.CoverShard12_5
public import Order.Hyperbolic3.M036.CoverShard12_6
public import Order.Hyperbolic3.M036.CoverShard12_7
public import Order.Hyperbolic3.M036.CoverShard12_8
public import Order.Hyperbolic3.M036.CoverShard12_9
public import Order.Hyperbolic3.M036.CoverShard12_10

/-!
# Generated data: covering witness shard `CoverShard12`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard12
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨1073741824,-3221225472,-3221225472,-3221225472,1073741824,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨536870912,-3221225472,-3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard12_0.covered (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-2684354560,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard12_1.covered M036.CoverShard12_2.covered)) M036.CoverShard12_3.covered) (boxCovered_split_eq (bx := ⟨1610612736,-3221225472,-3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1610612736,-3758096384,-3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard12_4.covered (boxCovered_split_eq (bx := ⟨1610612736,-3758096384,-2684354560,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1610612736,-3758096384,-2684354560,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard12_5.covered M036.CoverShard12_6.covered) M036.CoverShard12_7.covered)) (boxCovered_split_eq (bx := ⟨1610612736,-2684354560,-3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1610612736,-2684354560,-3758096384,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard12_8.covered M036.CoverShard12_9.covered) M036.CoverShard12_10.covered)))

end M036.CoverShard12
