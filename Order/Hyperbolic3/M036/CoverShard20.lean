module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard20_0
public import Order.Hyperbolic3.M036.CoverShard20_1
public import Order.Hyperbolic3.M036.CoverShard20_2
public import Order.Hyperbolic3.M036.CoverShard20_3
public import Order.Hyperbolic3.M036.CoverShard20_4
public import Order.Hyperbolic3.M036.CoverShard20_5
public import Order.Hyperbolic3.M036.CoverShard20_6
public import Order.Hyperbolic3.M036.CoverShard20_7
public import Order.Hyperbolic3.M036.CoverShard20_8
public import Order.Hyperbolic3.M036.CoverShard20_9
public import Order.Hyperbolic3.M036.CoverShard20_10

/-!
# Generated data: covering witness shard `CoverShard20`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard20
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,-3221225472,3221225472,-3221225472,1073741824,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-3221225472,3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard20_0.covered M036.CoverShard20_1.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-3221225472,3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-3758096384,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard20_2.covered M036.CoverShard20_3.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-2684354560,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-2684354560,2684354560,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-2684354560,2684354560,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard20_4.covered M036.CoverShard20_5.covered) M036.CoverShard20_6.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-2684354560,3758096384,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-2684354560,3758096384,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard20_7.covered M036.CoverShard20_8.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-2684354560,3758096384,-2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard20_9.covered M036.CoverShard20_10.covered)))))

end M036.CoverShard20
