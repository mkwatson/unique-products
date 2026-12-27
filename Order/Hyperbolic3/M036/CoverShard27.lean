module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard27_0
public import Order.Hyperbolic3.M036.CoverShard27_1
public import Order.Hyperbolic3.M036.CoverShard27_2
public import Order.Hyperbolic3.M036.CoverShard27_3
public import Order.Hyperbolic3.M036.CoverShard27_4
public import Order.Hyperbolic3.M036.CoverShard27_5
public import Order.Hyperbolic3.M036.CoverShard27_6
public import Order.Hyperbolic3.M036.CoverShard27_7
public import Order.Hyperbolic3.M036.CoverShard27_8
public import Order.Hyperbolic3.M036.CoverShard27_9
public import Order.Hyperbolic3.M036.CoverShard27_10

/-!
# Generated data: covering witness shard `CoverShard27`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard27
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,-1073741824,3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩

private theorem cov_0 : BoxCovered ⟨-3758096384,-1610612736,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,2684354560,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard27_0.covered (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,2684354560,-2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard27_1.covered M036.CoverShard27_2.covered)) (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,3758096384,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard27_3.covered (boxCovered_split_eq (bx := ⟨-3758096384,-1610612736,3758096384,-2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard27_4.covered (boxCovered_split_eq (bx := ⟨-3489660928,-1610612736,3758096384,-2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard27_5.covered (boxCovered_split_eq (bx := ⟨-3489660928,-1342177280,3758096384,-2684354560,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard27_6.covered M036.CoverShard27_7.covered)))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard27_8.covered (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,3758096384,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard27_9.covered M036.CoverShard27_10.covered)))

end M036.CoverShard27
