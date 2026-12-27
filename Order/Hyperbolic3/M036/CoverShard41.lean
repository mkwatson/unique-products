module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard41_0
public import Order.Hyperbolic3.M036.CoverShard41_1
public import Order.Hyperbolic3.M036.CoverShard41_2
public import Order.Hyperbolic3.M036.CoverShard41_3
public import Order.Hyperbolic3.M036.CoverShard41_4
public import Order.Hyperbolic3.M036.CoverShard41_5
public import Order.Hyperbolic3.M036.CoverShard41_6
public import Order.Hyperbolic3.M036.CoverShard41_7
public import Order.Hyperbolic3.M036.CoverShard41_8

/-!
# Generated data: covering witness shard `CoverShard41`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard41
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,-4026531840,536870912,-3758096384,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,268435456,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,268435456,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-4026531840,268435456,-4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard41_0.covered (boxCovered_split_eq (bx := ⟨-402653184,-4026531840,402653184,-4026531840,134217728,268435456,134217728,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard41_1.covered M036.CoverShard41_2.covered)) M036.CoverShard41_3.covered) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,268435456,-3489660928,268435456,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard41_4.covered M036.CoverShard41_5.covered)) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,805306368,-3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,805306368,-4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard41_6.covered M036.CoverShard41_7.covered) M036.CoverShard41_8.covered))

end M036.CoverShard41
