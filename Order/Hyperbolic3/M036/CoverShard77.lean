module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard77_0
public import Order.Hyperbolic3.M036.CoverShard77_1
public import Order.Hyperbolic3.M036.CoverShard77_2
public import Order.Hyperbolic3.M036.CoverShard77_3
public import Order.Hyperbolic3.M036.CoverShard77_4

/-!
# Generated data: covering witness shard `CoverShard77`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard77
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,3758096384,536870912,2684354560,536870912,536870912,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-536870912,3758096384,268435456,2684354560,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard77_0.covered (boxCovered_split_eq (bx := ⟨-536870912,3758096384,268435456,2952790016,536870912,536870912,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard77_1.covered M036.CoverShard77_2.covered)) (boxCovered_split_eq (bx := ⟨-536870912,3758096384,805306368,2684354560,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard77_3.covered M036.CoverShard77_4.covered))

end M036.CoverShard77
