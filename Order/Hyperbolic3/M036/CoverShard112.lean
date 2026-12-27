module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard112_0
public import Order.Hyperbolic3.M036.CoverShard112_1
public import Order.Hyperbolic3.M036.CoverShard112_2

/-!
# Generated data: covering witness shard `CoverShard112`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard112
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,3489660928,536870912,3758096384,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,3489660928,268435456,3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard112_0.covered M036.CoverShard112_1.covered) M036.CoverShard112_2.covered)

end M036.CoverShard112
