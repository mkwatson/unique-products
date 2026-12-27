module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard9_0
public import Order.Hyperbolic3.M036.CoverShard9_1
public import Order.Hyperbolic3.M036.CoverShard9_2
public import Order.Hyperbolic3.M036.CoverShard9_3
public import Order.Hyperbolic3.M036.CoverShard9_4
public import Order.Hyperbolic3.M036.CoverShard9_5
public import Order.Hyperbolic3.M036.CoverShard9_6
public import Order.Hyperbolic3.M036.CoverShard9_7
public import Order.Hyperbolic3.M036.CoverShard9_8
public import Order.Hyperbolic3.M036.CoverShard9_9
public import Order.Hyperbolic3.M036.CoverShard9_10
public import Order.Hyperbolic3.M036.CoverShard9_11

/-!
# Generated data: covering witness shard `CoverShard9`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard9
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨536870912,3758096384,-536870912,3221225472,536870912,536870912,536870912,1073741824⟩

private theorem cov_0 : BoxCovered ⟨536870912,3758096384,-536870912,3758096384,536870912,536870912,536870912,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨536870912,3758096384,-536870912,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,3758096384,-536870912,3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,3489660928,-536870912,3758096384,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard9_1.covered M036.CoverShard9_2.covered) (boxCovered_split_eq (bx := ⟨268435456,4026531840,-536870912,3758096384,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard9_3.covered (boxCovered_split_eq (bx := ⟨268435456,4026531840,-268435456,3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard9_4.covered (boxCovered_split_eq (bx := ⟨268435456,4026531840,-268435456,4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard9_5.covered M036.CoverShard9_6.covered)))) (boxCovered_split_eq (bx := ⟨805306368,3758096384,-536870912,3758096384,268435456,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨805306368,3758096384,-805306368,3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard9_7.covered M036.CoverShard9_8.covered) (boxCovered_split_eq (bx := ⟨805306368,3758096384,-268435456,3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard9_9.covered (boxCovered_split_eq (bx := ⟨805306368,3758096384,-268435456,4026531840,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard9_10.covered M036.CoverShard9_11.covered))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard9_0.covered cov_0)

end M036.CoverShard9
