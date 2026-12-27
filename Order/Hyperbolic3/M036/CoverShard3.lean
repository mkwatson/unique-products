module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard3_0
public import Order.Hyperbolic3.M036.CoverShard3_1
public import Order.Hyperbolic3.M036.CoverShard3_2
public import Order.Hyperbolic3.M036.CoverShard3_3
public import Order.Hyperbolic3.M036.CoverShard3_4
public import Order.Hyperbolic3.M036.CoverShard3_5
public import Order.Hyperbolic3.M036.CoverShard3_6
public import Order.Hyperbolic3.M036.CoverShard3_7
public import Order.Hyperbolic3.M036.CoverShard3_8
public import Order.Hyperbolic3.M036.CoverShard3_9
public import Order.Hyperbolic3.M036.CoverShard3_10
public import Order.Hyperbolic3.M036.CoverShard3_11
public import Order.Hyperbolic3.M036.CoverShard3_12
public import Order.Hyperbolic3.M036.CoverShard3_13
public import Order.Hyperbolic3.M036.CoverShard3_14
public import Order.Hyperbolic3.M036.CoverShard3_15

/-!
# Generated data: covering witness shard `CoverShard3`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard3
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,3758096384,-536870912,5368709120,536870912,536870912,536870912,1073741824⟩

private theorem cov_0 : BoxCovered ⟨-536870912,3758096384,-536870912,4831838208,536870912,536870912,536870912,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨-536870912,3758096384,-536870912,4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,3758096384,-536870912,4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,3489660928,-536870912,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard3_0.covered M036.CoverShard3_1.covered) (boxCovered_split_eq (bx := ⟨-805306368,4026531840,-536870912,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard3_2.covered M036.CoverShard3_3.covered)) (boxCovered_split_eq (bx := ⟨-268435456,3758096384,-536870912,4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,3489660928,-536870912,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,3489660928,-805306368,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard3_4.covered M036.CoverShard3_5.covered) (boxCovered_split_eq (bx := ⟨-268435456,3489660928,-268435456,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard3_6.covered (boxCovered_split_eq (bx := ⟨-268435456,3489660928,-268435456,5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard3_7.covered M036.CoverShard3_8.covered))) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,-536870912,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,-805306368,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,-805306368,4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard3_9.covered M036.CoverShard3_10.covered) M036.CoverShard3_11.covered) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,-268435456,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,-268435456,4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard3_12.covered M036.CoverShard3_13.covered) M036.CoverShard3_14.covered))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) cov_0 M036.CoverShard3_15.covered)

end M036.CoverShard3
