module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard40_0
public import Order.Hyperbolic3.M036.CoverShard40_1
public import Order.Hyperbolic3.M036.CoverShard40_2
public import Order.Hyperbolic3.M036.CoverShard40_3
public import Order.Hyperbolic3.M036.CoverShard40_4
public import Order.Hyperbolic3.M036.CoverShard40_5
public import Order.Hyperbolic3.M036.CoverShard40_6
public import Order.Hyperbolic3.M036.CoverShard40_7
public import Order.Hyperbolic3.M036.CoverShard40_8

/-!
# Generated data: covering witness shard `CoverShard40`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard40
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1610612736,3221225472,536870912,3221225472,536870912,1073741824,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3221225472,536870912,2684354560,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,536870912,2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,268435456,2684354560,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard40_0.covered M036.CoverShard40_1.covered) M036.CoverShard40_2.covered) (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,536870912,2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard40_3.covered M036.CoverShard40_4.covered)) (boxCovered_split_eq (bx := ⟨-1610612736,3221225472,536870912,3758096384,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard40_5.covered (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,536870912,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,268435456,3758096384,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard40_6.covered M036.CoverShard40_7.covered) M036.CoverShard40_8.covered)))

end M036.CoverShard40
