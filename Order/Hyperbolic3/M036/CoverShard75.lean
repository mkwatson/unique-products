module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard75_0
public import Order.Hyperbolic3.M036.CoverShard75_1
public import Order.Hyperbolic3.M036.CoverShard75_2
public import Order.Hyperbolic3.M036.CoverShard75_3
public import Order.Hyperbolic3.M036.CoverShard75_4
public import Order.Hyperbolic3.M036.CoverShard75_5
public import Order.Hyperbolic3.M036.CoverShard75_6

/-!
# Generated data: covering witness shard `CoverShard75`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard75
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-805306368,3758096384,536870912,3758096384,268435456,536870912,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,3758096384,268435456,3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,3758096384,268435456,3489660928,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard75_0.covered M036.CoverShard75_1.covered) (boxCovered_split_eq (bx := ⟨-805306368,3758096384,268435456,4026531840,268435456,536870912,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard75_2.covered M036.CoverShard75_3.covered)) (boxCovered_split_eq (bx := ⟨-805306368,3758096384,805306368,3758096384,268435456,536870912,268435456,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard75_4.covered (boxCovered_split_eq (bx := ⟨-805306368,4026531840,805306368,3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard75_5.covered M036.CoverShard75_6.covered)))

end M036.CoverShard75
