module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard22_0
public import Order.Hyperbolic3.M036.CoverShard22_1
public import Order.Hyperbolic3.M036.CoverShard22_2
public import Order.Hyperbolic3.M036.CoverShard22_3
public import Order.Hyperbolic3.M036.CoverShard22_4
public import Order.Hyperbolic3.M036.CoverShard22_5
public import Order.Hyperbolic3.M036.CoverShard22_6
public import Order.Hyperbolic3.M036.CoverShard22_7
public import Order.Hyperbolic3.M036.CoverShard22_8
public import Order.Hyperbolic3.M036.CoverShard22_9
public import Order.Hyperbolic3.M036.CoverShard22_10
public import Order.Hyperbolic3.M036.CoverShard22_11

/-!
# Generated data: covering witness shard `CoverShard22`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard22
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,1073741824,3221225472,-1073741824,536870912,1073741824,1073741824,1073741824⟩

private theorem cov_0 : BoxCovered ⟨-3758096384,1073741824,3758096384,-1073741824,536870912,1073741824,536870912,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,3758096384,-1073741824,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,536870912,3758096384,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,536870912,3758096384,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard22_3.covered M036.CoverShard22_4.covered) (boxCovered_split_eq (bx := ⟨-3758096384,536870912,3758096384,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,536870912,3758096384,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard22_5.covered (boxCovered_split_eq (bx := ⟨-4026531840,536870912,4026531840,-536870912,268435456,536870912,268435456,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard22_6.covered M036.CoverShard22_7.covered)) M036.CoverShard22_8.covered)) (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,3758096384,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard22_9.covered (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,3758096384,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard22_10.covered M036.CoverShard22_11.covered)))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,2684354560,-1073741824,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard22_0.covered (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,2684354560,-536870912,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard22_1.covered M036.CoverShard22_2.covered)) cov_0)

end M036.CoverShard22
