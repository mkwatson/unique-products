module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard7_0
public import Order.Hyperbolic3.M036.CoverShard7_1
public import Order.Hyperbolic3.M036.CoverShard7_2
public import Order.Hyperbolic3.M036.CoverShard7_3
public import Order.Hyperbolic3.M036.CoverShard7_4
public import Order.Hyperbolic3.M036.CoverShard7_5
public import Order.Hyperbolic3.M036.CoverShard7_6
public import Order.Hyperbolic3.M036.CoverShard7_7
public import Order.Hyperbolic3.M036.CoverShard7_8
public import Order.Hyperbolic3.M036.CoverShard7_9
public import Order.Hyperbolic3.M036.CoverShard7_10
public import Order.Hyperbolic3.M036.CoverShard7_11
public import Order.Hyperbolic3.M036.CoverShard7_12
public import Order.Hyperbolic3.M036.CoverShard7_13
public import Order.Hyperbolic3.M036.CoverShard7_14
public import Order.Hyperbolic3.M036.CoverShard7_15
public import Order.Hyperbolic3.M036.CoverShard7_16

/-!
# Generated data: covering witness shard `CoverShard7`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard7
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-2684354560,-1610612736,6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-2684354560,-1610612736,5368709120,-3221225472,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,5368709120,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1610612736,5368709120,-3221225472,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1610612736,4831838208,-3221225472,268435456,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard7_0.covered (boxCovered_split_eq (bx := ⟨-2952790016,-1610612736,4831838208,-2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard7_1.covered (boxCovered_split_eq (bx := ⟨-2952790016,-1342177280,4831838208,-2684354560,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard7_2.covered M036.CoverShard7_3.covered))) M036.CoverShard7_4.covered) M036.CoverShard7_5.covered)

private theorem cov_1 : BoxCovered ⟨-2684354560,-1610612736,4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,4831838208,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1610612736,4831838208,-1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1879048192,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard7_6.covered M036.CoverShard7_7.covered) (boxCovered_split_eq (bx := ⟨-2952790016,-1342177280,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-1342177280,4563402752,-1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard7_8.covered M036.CoverShard7_9.covered) (boxCovered_split_eq (bx := ⟨-2952790016,-1342177280,5100273664,-1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard7_10.covered M036.CoverShard7_11.covered))) M036.CoverShard7_12.covered) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,4831838208,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard7_13.covered M036.CoverShard7_14.covered))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,5368709120,-2147483648,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨-2684354560,-1610612736,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) cov_1 M036.CoverShard7_15.covered)) M036.CoverShard7_16.covered)

end M036.CoverShard7
