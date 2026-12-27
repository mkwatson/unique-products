module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard91_0
public import Order.Hyperbolic3.M036.CoverShard91_1
public import Order.Hyperbolic3.M036.CoverShard91_2
public import Order.Hyperbolic3.M036.CoverShard91_3
public import Order.Hyperbolic3.M036.CoverShard91_4
public import Order.Hyperbolic3.M036.CoverShard91_5

/-!
# Generated data: covering witness shard `CoverShard91`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard91
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,-3489660928,-536870912,-3758096384,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-805306368,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard91_0.covered M036.CoverShard91_1.covered) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-268435456,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,-268435456,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-3489660928,-268435456,-4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard91_2.covered M036.CoverShard91_3.covered) M036.CoverShard91_4.covered) M036.CoverShard91_5.covered))

end M036.CoverShard91
