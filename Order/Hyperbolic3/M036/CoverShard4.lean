module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard4_0
public import Order.Hyperbolic3.M036.CoverShard4_1
public import Order.Hyperbolic3.M036.CoverShard4_2
public import Order.Hyperbolic3.M036.CoverShard4_3
public import Order.Hyperbolic3.M036.CoverShard4_4
public import Order.Hyperbolic3.M036.CoverShard4_5
public import Order.Hyperbolic3.M036.CoverShard4_6
public import Order.Hyperbolic3.M036.CoverShard4_7
public import Order.Hyperbolic3.M036.CoverShard4_8
public import Order.Hyperbolic3.M036.CoverShard4_9
public import Order.Hyperbolic3.M036.CoverShard4_10
public import Order.Hyperbolic3.M036.CoverShard4_11
public import Order.Hyperbolic3.M036.CoverShard4_12

/-!
# Generated data: covering witness shard `CoverShard4`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard4
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨1610612736,3221225472,-1073741824,3221225472,536870912,1073741824,1073741824,1073741824⟩

private theorem cov_0 : BoxCovered ⟨1610612736,3221225472,-536870912,3758096384,536870912,1073741824,536870912,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨1610612736,3221225472,-536870912,3758096384,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard4_5.covered (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-536870912,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-805306368,3758096384,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard4_6.covered (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-805306368,4026531840,536870912,536870912,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard4_7.covered M036.CoverShard4_8.covered)) (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-268435456,3758096384,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard4_9.covered (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-268435456,4026531840,536870912,536870912,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1342177280,3758096384,-268435456,4026531840,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard4_10.covered M036.CoverShard4_11.covered) M036.CoverShard4_12.covered))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1610612736,3221225472,-1610612736,3221225472,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard4_0.covered (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-1610612736,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard4_1.covered (boxCovered_split_eq (bx := ⟨1610612736,3758096384,-1610612736,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard4_2.covered M036.CoverShard4_3.covered))) (boxCovered_split_eq (bx := ⟨1610612736,3221225472,-536870912,3221225472,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard4_4.covered cov_0))

end M036.CoverShard4
