module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard16_0
public import Order.Hyperbolic3.M036.CoverShard16_1
public import Order.Hyperbolic3.M036.CoverShard16_2
public import Order.Hyperbolic3.M036.CoverShard16_3
public import Order.Hyperbolic3.M036.CoverShard16_4
public import Order.Hyperbolic3.M036.CoverShard16_5
public import Order.Hyperbolic3.M036.CoverShard16_6
public import Order.Hyperbolic3.M036.CoverShard16_7
public import Order.Hyperbolic3.M036.CoverShard16_8
public import Order.Hyperbolic3.M036.CoverShard16_9
public import Order.Hyperbolic3.M036.CoverShard16_10
public import Order.Hyperbolic3.M036.CoverShard16_11
public import Order.Hyperbolic3.M036.CoverShard16_12

/-!
# Generated data: covering witness shard `CoverShard16`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard16
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨536870912,-3758096384,-536870912,-3758096384,536870912,536870912,536870912,536870912⟩

private theorem cov_0 : BoxCovered ⟨268435456,-3758096384,-536870912,-3758096384,268435456,536870912,536870912,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨268435456,-3758096384,-536870912,-3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-536870912,-3758096384,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-805306368,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-805306368,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard16_0.covered M036.CoverShard16_1.covered) M036.CoverShard16_2.covered) (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-268435456,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,-4026531840,-268435456,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨134217728,-4026531840,-268435456,-4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard16_3.covered M036.CoverShard16_4.covered) M036.CoverShard16_5.covered) M036.CoverShard16_6.covered)) (boxCovered_split_eq (bx := ⟨268435456,-3489660928,-536870912,-3758096384,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard16_7.covered M036.CoverShard16_8.covered))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨0, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨805306368,-3758096384,-536870912,-3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨805306368,-3758096384,-805306368,-3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard16_9.covered M036.CoverShard16_10.covered) (boxCovered_split_eq (bx := ⟨805306368,-3758096384,-268435456,-3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard16_11.covered M036.CoverShard16_12.covered)))

end M036.CoverShard16
