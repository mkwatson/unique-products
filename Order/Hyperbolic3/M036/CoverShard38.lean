module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard38_0
public import Order.Hyperbolic3.M036.CoverShard38_1
public import Order.Hyperbolic3.M036.CoverShard38_2
public import Order.Hyperbolic3.M036.CoverShard38_3
public import Order.Hyperbolic3.M036.CoverShard38_4
public import Order.Hyperbolic3.M036.CoverShard38_5
public import Order.Hyperbolic3.M036.CoverShard38_6
public import Order.Hyperbolic3.M036.CoverShard38_7
public import Order.Hyperbolic3.M036.CoverShard38_8
public import Order.Hyperbolic3.M036.CoverShard38_9

/-!
# Generated data: covering witness shard `CoverShard38`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard38
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-805306368,-3758096384,-536870912,-3758096384,268435456,536870912,536870912,536870912⟩

private theorem cov_0 : BoxCovered ⟨-805306368,-3758096384,-268435456,-3758096384,268435456,536870912,268435456,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨-805306368,-3758096384,-268435456,-3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3758096384,-268435456,-4026531840,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,-268435456,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard38_2.covered (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,-134217728,-4026531840,268435456,268435456,134217728,268435456⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,-134217728,-4160749568,268435456,268435456,134217728,134217728⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard38_3.covered M036.CoverShard38_4.covered) M036.CoverShard38_5.covered)) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,-268435456,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard38_6.covered M036.CoverShard38_7.covered)) (boxCovered_split_eq (bx := ⟨-805306368,-3758096384,-268435456,-3489660928,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard38_8.covered M036.CoverShard38_9.covered))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3758096384,-805306368,-3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard38_0.covered M036.CoverShard38_1.covered) cov_0)

end M036.CoverShard38
