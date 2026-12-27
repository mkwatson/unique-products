module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard23_0
public import Order.Hyperbolic3.M036.CoverShard23_1
public import Order.Hyperbolic3.M036.CoverShard23_2
public import Order.Hyperbolic3.M036.CoverShard23_3
public import Order.Hyperbolic3.M036.CoverShard23_4
public import Order.Hyperbolic3.M036.CoverShard23_5
public import Order.Hyperbolic3.M036.CoverShard23_6
public import Order.Hyperbolic3.M036.CoverShard23_7
public import Order.Hyperbolic3.M036.CoverShard23_8
public import Order.Hyperbolic3.M036.CoverShard23_9
public import Order.Hyperbolic3.M036.CoverShard23_10

/-!
# Generated data: covering witness shard `CoverShard23`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard23
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,3221225472,3221225472,1073741824,1073741824,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,2684354560,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,2684354560,536870912,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard23_0.covered (boxCovered_split_eq (bx := ⟨-2684354560,3221225472,2684354560,536870912,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard23_1.covered M036.CoverShard23_2.covered)) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,2684354560,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard23_3.covered (boxCovered_split_eq (bx := ⟨-2684354560,3221225472,2684354560,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard23_4.covered M036.CoverShard23_5.covered))) (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,3758096384,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard23_6.covered (boxCovered_split_eq (bx := ⟨-3221225472,3221225472,3758096384,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard23_7.covered (boxCovered_split_eq (bx := ⟨-2684354560,3221225472,3758096384,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,2684354560,3758096384,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard23_8.covered M036.CoverShard23_9.covered) M036.CoverShard23_10.covered))))

end M036.CoverShard23
