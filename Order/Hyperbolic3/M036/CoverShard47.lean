module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard47_0
public import Order.Hyperbolic3.M036.CoverShard47_1
public import Order.Hyperbolic3.M036.CoverShard47_2
public import Order.Hyperbolic3.M036.CoverShard47_3
public import Order.Hyperbolic3.M036.CoverShard47_4
public import Order.Hyperbolic3.M036.CoverShard47_5
public import Order.Hyperbolic3.M036.CoverShard47_6
public import Order.Hyperbolic3.M036.CoverShard47_7
public import Order.Hyperbolic3.M036.CoverShard47_8
public import Order.Hyperbolic3.M036.CoverShard47_9

/-!
# Generated data: covering witness shard `CoverShard47`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard47
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-805306368,-3758096384,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard47_0.covered (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,-268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard47_1.covered (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,-268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard47_2.covered M036.CoverShard47_3.covered))) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,-805306368,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard47_4.covered M036.CoverShard47_5.covered) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,-268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard47_6.covered (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,-268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard47_7.covered (boxCovered_split_eq (bx := ⟨-671088640,-3489660928,-268435456,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard47_8.covered M036.CoverShard47_9.covered)))))

end M036.CoverShard47
