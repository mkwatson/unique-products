module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard29_0
public import Order.Hyperbolic3.M036.CoverShard29_1
public import Order.Hyperbolic3.M036.CoverShard29_2
public import Order.Hyperbolic3.M036.CoverShard29_3
public import Order.Hyperbolic3.M036.CoverShard29_4
public import Order.Hyperbolic3.M036.CoverShard29_5
public import Order.Hyperbolic3.M036.CoverShard29_6
public import Order.Hyperbolic3.M036.CoverShard29_7
public import Order.Hyperbolic3.M036.CoverShard29_8
public import Order.Hyperbolic3.M036.CoverShard29_9
public import Order.Hyperbolic3.M036.CoverShard29_10

/-!
# Generated data: covering witness shard `CoverShard29`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard29
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,-3758096384,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard29_0.covered (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,-268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard29_1.covered (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,-268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard29_2.covered M036.CoverShard29_3.covered))) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-805306368,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard29_4.covered M036.CoverShard29_5.covered) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-268435456,-5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard29_6.covered M036.CoverShard29_7.covered) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-3489660928,-268435456,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard29_8.covered M036.CoverShard29_9.covered) M036.CoverShard29_10.covered))))

end M036.CoverShard29
