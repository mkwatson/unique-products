module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard105_0
public import Order.Hyperbolic3.M036.CoverShard105_1
public import Order.Hyperbolic3.M036.CoverShard105_2
public import Order.Hyperbolic3.M036.CoverShard105_3
public import Order.Hyperbolic3.M036.CoverShard105_4
public import Order.Hyperbolic3.M036.CoverShard105_5
public import Order.Hyperbolic3.M036.CoverShard105_6

/-!
# Generated data: covering witness shard `CoverShard105`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard105
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1610612736,3221225472,-2147483648,6442450944,536870912,1073741824,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-1610612736,3221225472,-1073741824,6442450944,536870912,1073741824,1073741824,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨-1610612736,3221225472,-1073741824,6442450944,536870912,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3221225472,-1073741824,5368709120,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard105_1.covered (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,-1073741824,5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard105_2.covered (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,-536870912,5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3758096384,-536870912,4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard105_3.covered M036.CoverShard105_4.covered) M036.CoverShard105_5.covered))) M036.CoverShard105_6.covered)

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard105_0.covered cov_0)

end M036.CoverShard105
