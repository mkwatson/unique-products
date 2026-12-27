module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard26_0
public import Order.Hyperbolic3.M036.CoverShard26_1
public import Order.Hyperbolic3.M036.CoverShard26_2
public import Order.Hyperbolic3.M036.CoverShard26_3
public import Order.Hyperbolic3.M036.CoverShard26_4
public import Order.Hyperbolic3.M036.CoverShard26_5
public import Order.Hyperbolic3.M036.CoverShard26_6
public import Order.Hyperbolic3.M036.CoverShard26_7
public import Order.Hyperbolic3.M036.CoverShard26_8

/-!
# Generated data: covering witness shard `CoverShard26`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard26
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1610612736,3221225472,3221225472,3221225472,536870912,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,3221225472,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,2684354560,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard26_0.covered (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,2684354560,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard26_1.covered M036.CoverShard26_2.covered)) (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,3758096384,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard26_3.covered M036.CoverShard26_4.covered)) (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,3221225472,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,2684354560,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard26_5.covered (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,2684354560,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard26_6.covered M036.CoverShard26_7.covered)) M036.CoverShard26_8.covered))

end M036.CoverShard26
