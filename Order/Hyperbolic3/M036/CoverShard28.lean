module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard28_0
public import Order.Hyperbolic3.M036.CoverShard28_1
public import Order.Hyperbolic3.M036.CoverShard28_2
public import Order.Hyperbolic3.M036.CoverShard28_3
public import Order.Hyperbolic3.M036.CoverShard28_4
public import Order.Hyperbolic3.M036.CoverShard28_5
public import Order.Hyperbolic3.M036.CoverShard28_6
public import Order.Hyperbolic3.M036.CoverShard28_7
public import Order.Hyperbolic3.M036.CoverShard28_8
public import Order.Hyperbolic3.M036.CoverShard28_9
public import Order.Hyperbolic3.M036.CoverShard28_10
public import Order.Hyperbolic3.M036.CoverShard28_11
public import Order.Hyperbolic3.M036.CoverShard28_12

/-!
# Generated data: covering witness shard `CoverShard28`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard28
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨268435456,3758096384,-536870912,4831838208,268435456,536870912,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,3489660928,-536870912,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,3489660928,-805306368,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard28_0.covered M036.CoverShard28_1.covered) (boxCovered_split_eq (bx := ⟨268435456,3489660928,-268435456,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,3489660928,-268435456,4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard28_2.covered M036.CoverShard28_3.covered) (boxCovered_split_eq (bx := ⟨268435456,3489660928,-268435456,5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard28_4.covered M036.CoverShard28_5.covered))) (boxCovered_split_eq (bx := ⟨268435456,4026531840,-536870912,4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,-805306368,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,-805306368,4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard28_6.covered M036.CoverShard28_7.covered) M036.CoverShard28_8.covered) (boxCovered_split_eq (bx := ⟨268435456,4026531840,-268435456,4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,-268435456,4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard28_9.covered (boxCovered_split_eq (bx := ⟨402653184,4026531840,-268435456,4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard28_10.covered M036.CoverShard28_11.covered)) M036.CoverShard28_12.covered)))

end M036.CoverShard28
