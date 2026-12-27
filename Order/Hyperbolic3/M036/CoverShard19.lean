module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard19_0
public import Order.Hyperbolic3.M036.CoverShard19_1
public import Order.Hyperbolic3.M036.CoverShard19_2
public import Order.Hyperbolic3.M036.CoverShard19_3
public import Order.Hyperbolic3.M036.CoverShard19_4
public import Order.Hyperbolic3.M036.CoverShard19_5
public import Order.Hyperbolic3.M036.CoverShard19_6
public import Order.Hyperbolic3.M036.CoverShard19_7
public import Order.Hyperbolic3.M036.CoverShard19_8
public import Order.Hyperbolic3.M036.CoverShard19_9
public import Order.Hyperbolic3.M036.CoverShard19_10
public import Order.Hyperbolic3.M036.CoverShard19_11
public import Order.Hyperbolic3.M036.CoverShard19_12
public import Order.Hyperbolic3.M036.CoverShard19_13

/-!
# Generated data: covering witness shard `CoverShard19`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard19
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-2684354560,-1073741824,3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩

private theorem cov_0 : BoxCovered ⟨-2684354560,-1610612736,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,2684354560,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,2684354560,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard19_0.covered M036.CoverShard19_1.covered) M036.CoverShard19_2.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,3758096384,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,3758096384,-3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1610612736,3758096384,-3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard19_3.covered M036.CoverShard19_4.covered) M036.CoverShard19_5.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,3758096384,-2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1610612736,3758096384,-2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard19_6.covered (boxCovered_split_eq (bx := ⟨-2952790016,-1342177280,3758096384,-2684354560,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard19_7.covered M036.CoverShard19_8.covered)) M036.CoverShard19_9.covered)))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨-2684354560,-536870912,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard19_10.covered (boxCovered_split_eq (bx := ⟨-2684354560,-536870912,3758096384,-3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard19_11.covered (boxCovered_split_eq (bx := ⟨-2684354560,-536870912,3758096384,-2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard19_12.covered M036.CoverShard19_13.covered))))

end M036.CoverShard19
