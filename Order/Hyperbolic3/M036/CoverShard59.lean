module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard59_0
public import Order.Hyperbolic3.M036.CoverShard59_1
public import Order.Hyperbolic3.M036.CoverShard59_2
public import Order.Hyperbolic3.M036.CoverShard59_3
public import Order.Hyperbolic3.M036.CoverShard59_4
public import Order.Hyperbolic3.M036.CoverShard59_5
public import Order.Hyperbolic3.M036.CoverShard59_6
public import Order.Hyperbolic3.M036.CoverShard59_7
public import Order.Hyperbolic3.M036.CoverShard59_8
public import Order.Hyperbolic3.M036.CoverShard59_9
public import Order.Hyperbolic3.M036.CoverShard59_10
public import Order.Hyperbolic3.M036.CoverShard59_11
public import Order.Hyperbolic3.M036.CoverShard59_12

/-!
# Generated data: covering witness shard `CoverShard59`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard59
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨2684354560,-1073741824,-6442450944,-2147483648,536870912,1073741824,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨2684354560,-1610612736,-6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨2684354560,-1610612736,-6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard59_0.covered (boxCovered_split_eq (bx := ⟨2684354560,-1610612736,-5368709120,-2147483648,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard59_1.covered (boxCovered_split_eq (bx := ⟨2684354560,-1610612736,-5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard59_2.covered (boxCovered_split_eq (bx := ⟨2684354560,-1610612736,-4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,-1610612736,-4831838208,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard59_3.covered M036.CoverShard59_4.covered) (boxCovered_split_eq (bx := ⟨2684354560,-1610612736,-4831838208,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard59_5.covered M036.CoverShard59_6.covered)))))

private theorem cov_1 : BoxCovered ⟨2684354560,-536870912,-6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨2684354560,-536870912,-6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard59_7.covered (boxCovered_split_eq (bx := ⟨2684354560,-536870912,-5368709120,-2147483648,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard59_8.covered (boxCovered_split_eq (bx := ⟨2684354560,-536870912,-5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard59_9.covered (boxCovered_split_eq (bx := ⟨2952790016,-536870912,-5368709120,-1073741824,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard59_10.covered (boxCovered_split_eq (bx := ⟨2952790016,-536870912,-4831838208,-1073741824,268435456,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard59_11.covered M036.CoverShard59_12.covered)))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 cov_1)

end M036.CoverShard59
