module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard15_0
public import Order.Hyperbolic3.M036.CoverShard15_1
public import Order.Hyperbolic3.M036.CoverShard15_2
public import Order.Hyperbolic3.M036.CoverShard15_3
public import Order.Hyperbolic3.M036.CoverShard15_4
public import Order.Hyperbolic3.M036.CoverShard15_5
public import Order.Hyperbolic3.M036.CoverShard15_6
public import Order.Hyperbolic3.M036.CoverShard15_7
public import Order.Hyperbolic3.M036.CoverShard15_8
public import Order.Hyperbolic3.M036.CoverShard15_9
public import Order.Hyperbolic3.M036.CoverShard15_10
public import Order.Hyperbolic3.M036.CoverShard15_11
public import Order.Hyperbolic3.M036.CoverShard15_12

/-!
# Generated data: covering witness shard `CoverShard15`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard15
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3758096384,536870912,-5368709120,1073741824,536870912,536870912,1073741824,1073741824⟩

private theorem cov_0 : BoxCovered ⟨3758096384,536870912,-4831838208,1073741824,536870912,536870912,536870912,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,536870912,-4831838208,536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,268435456,-4831838208,536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard15_1.covered M036.CoverShard15_2.covered) M036.CoverShard15_3.covered) (boxCovered_split_eq (bx := ⟨4026531840,536870912,-4831838208,536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard15_4.covered M036.CoverShard15_5.covered)) (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,536870912,-4831838208,1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,268435456,-4831838208,1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard15_6.covered M036.CoverShard15_7.covered) (boxCovered_split_eq (bx := ⟨3489660928,805306368,-4831838208,1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,805306368,-5100273664,1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard15_8.covered M036.CoverShard15_9.covered) (boxCovered_split_eq (bx := ⟨3489660928,805306368,-4563402752,1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard15_10.covered M036.CoverShard15_11.covered))) M036.CoverShard15_12.covered))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard15_0.covered cov_0)

end M036.CoverShard15
