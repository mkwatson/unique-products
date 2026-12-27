module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard17_0
public import Order.Hyperbolic3.M036.CoverShard17_1
public import Order.Hyperbolic3.M036.CoverShard17_2
public import Order.Hyperbolic3.M036.CoverShard17_3
public import Order.Hyperbolic3.M036.CoverShard17_4
public import Order.Hyperbolic3.M036.CoverShard17_5
public import Order.Hyperbolic3.M036.CoverShard17_6
public import Order.Hyperbolic3.M036.CoverShard17_7
public import Order.Hyperbolic3.M036.CoverShard17_8
public import Order.Hyperbolic3.M036.CoverShard17_9
public import Order.Hyperbolic3.M036.CoverShard17_10
public import Order.Hyperbolic3.M036.CoverShard17_11
public import Order.Hyperbolic3.M036.CoverShard17_12
public import Order.Hyperbolic3.M036.CoverShard17_13
public import Order.Hyperbolic3.M036.CoverShard17_14
public import Order.Hyperbolic3.M036.CoverShard17_15
public import Order.Hyperbolic3.M036.CoverShard17_16

/-!
# Generated data: covering witness shard `CoverShard17`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard17
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,1073741824,6442450944,-2147483648,536870912,1073741824,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-3758096384,536870912,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-3758096384,536870912,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,536870912,4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,536870912,4831838208,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard17_1.covered M036.CoverShard17_2.covered) (boxCovered_split_eq (bx := ⟨-3758096384,536870912,4831838208,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,536870912,4831838208,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,268435456,4831838208,-536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard17_3.covered M036.CoverShard17_4.covered) M036.CoverShard17_5.covered) (boxCovered_split_eq (bx := ⟨-3489660928,536870912,4831838208,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3489660928,268435456,4831838208,-536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard17_6.covered M036.CoverShard17_7.covered) (boxCovered_split_eq (bx := ⟨-3489660928,805306368,4831838208,-536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard17_8.covered M036.CoverShard17_9.covered)))) M036.CoverShard17_10.covered)

private theorem cov_1 : BoxCovered ⟨-3758096384,1073741824,5368709120,-1073741824,536870912,1073741824,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,5368709120,-1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard17_11.covered (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,4831838208,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard17_12.covered (boxCovered_split_eq (bx := ⟨-3489660928,1610612736,4831838208,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard17_13.covered M036.CoverShard17_14.covered))) M036.CoverShard17_15.covered))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,5368709120,-2147483648,536870912,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard17_0.covered cov_1) M036.CoverShard17_16.covered)

end M036.CoverShard17
