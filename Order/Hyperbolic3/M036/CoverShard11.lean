module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard11_0
public import Order.Hyperbolic3.M036.CoverShard11_1
public import Order.Hyperbolic3.M036.CoverShard11_2
public import Order.Hyperbolic3.M036.CoverShard11_3
public import Order.Hyperbolic3.M036.CoverShard11_4
public import Order.Hyperbolic3.M036.CoverShard11_5
public import Order.Hyperbolic3.M036.CoverShard11_6
public import Order.Hyperbolic3.M036.CoverShard11_7
public import Order.Hyperbolic3.M036.CoverShard11_8
public import Order.Hyperbolic3.M036.CoverShard11_9
public import Order.Hyperbolic3.M036.CoverShard11_10
public import Order.Hyperbolic3.M036.CoverShard11_11
public import Order.Hyperbolic3.M036.CoverShard11_12
public import Order.Hyperbolic3.M036.CoverShard11_13
public import Order.Hyperbolic3.M036.CoverShard11_14
public import Order.Hyperbolic3.M036.CoverShard11_15

/-!
# Generated data: covering witness shard `CoverShard11`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard11
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨536870912,-3758096384,-1073741824,-6442450944,536870912,536870912,1073741824,2147483648⟩

private theorem cov_0 : BoxCovered ⟨536870912,-3758096384,-536870912,-4831838208,536870912,536870912,536870912,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-536870912,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-3758096384,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard11_8.covered (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard11_9.covered (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard11_10.covered M036.CoverShard11_11.covered))) (boxCovered_split_eq (bx := ⟨268435456,-3489660928,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard11_12.covered M036.CoverShard11_13.covered)) (boxCovered_split_eq (bx := ⟨805306368,-3758096384,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard11_14.covered M036.CoverShard11_15.covered))

private theorem cov_1 : BoxCovered ⟨536870912,-3758096384,-1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-1610612736,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard11_1.covered (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-1610612736,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-3758096384,-1610612736,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard11_2.covered (boxCovered_split_eq (bx := ⟨268435456,-3489660928,-1610612736,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard11_3.covered M036.CoverShard11_4.covered)) (boxCovered_split_eq (bx := ⟨805306368,-3758096384,-1610612736,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard11_5.covered M036.CoverShard11_6.covered))) (boxCovered_split_eq (bx := ⟨536870912,-3758096384,-536870912,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard11_7.covered cov_0))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard11_0.covered cov_1)

end M036.CoverShard11
