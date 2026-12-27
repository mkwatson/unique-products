module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard39_0
public import Order.Hyperbolic3.M036.CoverShard39_1
public import Order.Hyperbolic3.M036.CoverShard39_2
public import Order.Hyperbolic3.M036.CoverShard39_3
public import Order.Hyperbolic3.M036.CoverShard39_4
public import Order.Hyperbolic3.M036.CoverShard39_5
public import Order.Hyperbolic3.M036.CoverShard39_6
public import Order.Hyperbolic3.M036.CoverShard39_7
public import Order.Hyperbolic3.M036.CoverShard39_8
public import Order.Hyperbolic3.M036.CoverShard39_9
public import Order.Hyperbolic3.M036.CoverShard39_10
public import Order.Hyperbolic3.M036.CoverShard39_11
public import Order.Hyperbolic3.M036.CoverShard39_12
public import Order.Hyperbolic3.M036.CoverShard39_13
public import Order.Hyperbolic3.M036.CoverShard39_14
public import Order.Hyperbolic3.M036.CoverShard39_15
public import Order.Hyperbolic3.M036.CoverShard39_16
public import Order.Hyperbolic3.M036.CoverShard39_17
public import Order.Hyperbolic3.M036.CoverShard39_18

/-!
# Generated data: covering witness shard `CoverShard39`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard39
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-2147483648,-2147483648,4294967296,4294967296,2147483648,2147483648,4294967296,4294967296⟩

private theorem cov_0 : BoxCovered ⟨-3221225472,-2147483648,3221225472,2147483648,1073741824,2147483648,1073741824,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨-3221225472,-2147483648,3221225472,2147483648,1073741824,2147483648,1073741824,2147483648⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard39_1.covered (boxCovered_split_eq (bx := ⟨-3221225472,-1073741824,3221225472,2147483648,1073741824,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-1073741824,3221225472,1073741824,1073741824,1073741824,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1073741824,3221225472,1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard39_2.covered (boxCovered_split_eq (bx := ⟨-3758096384,-1073741824,3758096384,1073741824,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard39_3.covered M036.CoverShard39_4.covered)) M036.CoverShard39_5.covered) M036.CoverShard39_6.covered))

private theorem cov_1 : BoxCovered ⟨-3758096384,-1073741824,5368709120,2147483648,536870912,1073741824,1073741824,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨-3758096384,-1073741824,5368709120,2147483648,536870912,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1073741824,5368709120,1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard39_9.covered (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,5368709120,1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,4831838208,1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,4831838208,536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard39_10.covered M036.CoverShard39_11.covered) M036.CoverShard39_12.covered) M036.CoverShard39_13.covered)) M036.CoverShard39_14.covered)

private theorem cov_2 : BoxCovered ⟨-3221225472,-2147483648,4294967296,4294967296,1073741824,2147483648,4294967296,4294967296⟩ :=
  (boxCovered_split_eq (bx := ⟨-3221225472,-2147483648,4294967296,4294967296,1073741824,2147483648,4294967296,4294967296⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-2147483648,2147483648,4294967296,1073741824,2147483648,2147483648,4294967296⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-2147483648,2147483648,2147483648,1073741824,2147483648,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard39_0.covered cov_0) M036.CoverShard39_7.covered) (boxCovered_split_eq (bx := ⟨-3221225472,-2147483648,6442450944,4294967296,1073741824,2147483648,2147483648,4294967296⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard39_8.covered (boxCovered_split_eq (bx := ⟨-3221225472,-1073741824,6442450944,4294967296,1073741824,1073741824,2147483648,4294967296⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-1073741824,6442450944,2147483648,1073741824,1073741824,2147483648,2147483648⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-1073741824,6442450944,2147483648,536870912,1073741824,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) cov_1 M036.CoverShard39_15.covered) M036.CoverShard39_16.covered) M036.CoverShard39_17.covered)))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨0, by decide⟩) (by decide +kernel) cov_2 M036.CoverShard39_18.covered)

end M036.CoverShard39
