module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard30_0
public import Order.Hyperbolic3.M036.CoverShard30_1
public import Order.Hyperbolic3.M036.CoverShard30_2
public import Order.Hyperbolic3.M036.CoverShard30_3
public import Order.Hyperbolic3.M036.CoverShard30_4
public import Order.Hyperbolic3.M036.CoverShard30_5
public import Order.Hyperbolic3.M036.CoverShard30_6
public import Order.Hyperbolic3.M036.CoverShard30_7
public import Order.Hyperbolic3.M036.CoverShard30_8
public import Order.Hyperbolic3.M036.CoverShard30_9
public import Order.Hyperbolic3.M036.CoverShard30_10

/-!
# Generated data: covering witness shard `CoverShard30`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard30
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,-1073741824,3758096384,-1073741824,536870912,1073741824,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,3758096384,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,3758096384,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard30_0.covered (boxCovered_split_eq (bx := ⟨-3489660928,-1610612736,3758096384,-1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard30_1.covered M036.CoverShard30_2.covered)) M036.CoverShard30_3.covered) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,3758096384,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,3758096384,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,-536870912,3758096384,-1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard30_4.covered M036.CoverShard30_5.covered) (boxCovered_split_eq (bx := ⟨-3489660928,-536870912,3758096384,-1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard30_6.covered M036.CoverShard30_7.covered)) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,3758096384,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,-536870912,3758096384,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard30_8.covered M036.CoverShard30_9.covered) M036.CoverShard30_10.covered)))

end M036.CoverShard30
