module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard6_0
public import Order.Hyperbolic3.M036.CoverShard6_1
public import Order.Hyperbolic3.M036.CoverShard6_2
public import Order.Hyperbolic3.M036.CoverShard6_3
public import Order.Hyperbolic3.M036.CoverShard6_4
public import Order.Hyperbolic3.M036.CoverShard6_5
public import Order.Hyperbolic3.M036.CoverShard6_6
public import Order.Hyperbolic3.M036.CoverShard6_7
public import Order.Hyperbolic3.M036.CoverShard6_8
public import Order.Hyperbolic3.M036.CoverShard6_9
public import Order.Hyperbolic3.M036.CoverShard6_10
public import Order.Hyperbolic3.M036.CoverShard6_11
public import Order.Hyperbolic3.M036.CoverShard6_12

/-!
# Generated data: covering witness shard `CoverShard6`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard6
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,-536870912,4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,4831838208,-1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard6_0.covered (boxCovered_split_eq (bx := ⟨-3489660928,-536870912,4831838208,-1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3489660928,-805306368,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3489660928,-805306368,4563402752,-1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard6_1.covered M036.CoverShard6_2.covered) (boxCovered_split_eq (bx := ⟨-3489660928,-805306368,5100273664,-1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard6_3.covered M036.CoverShard6_4.covered)) (boxCovered_split_eq (bx := ⟨-3489660928,-268435456,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard6_5.covered M036.CoverShard6_6.covered))) (boxCovered_split_eq (bx := ⟨-3758096384,-536870912,4831838208,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-4026531840,-536870912,4831838208,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard6_7.covered M036.CoverShard6_8.covered) (boxCovered_split_eq (bx := ⟨-3489660928,-536870912,4831838208,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3489660928,-805306368,4831838208,-536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard6_9.covered M036.CoverShard6_10.covered) (boxCovered_split_eq (bx := ⟨-3489660928,-268435456,4831838208,-536870912,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard6_11.covered M036.CoverShard6_12.covered))))

end M036.CoverShard6
