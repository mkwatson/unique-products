module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard86_0
public import Order.Hyperbolic3.M036.CoverShard86_1
public import Order.Hyperbolic3.M036.CoverShard86_2
public import Order.Hyperbolic3.M036.CoverShard86_3
public import Order.Hyperbolic3.M036.CoverShard86_4
public import Order.Hyperbolic3.M036.CoverShard86_5
public import Order.Hyperbolic3.M036.CoverShard86_6

/-!
# Generated data: covering witness shard `CoverShard86`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard86
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,4026531840,805306368,3758096384,268435456,268435456,268435456,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,805306368,3489660928,268435456,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard86_0.covered M036.CoverShard86_1.covered) (boxCovered_split_eq (bx := ⟨-268435456,4026531840,805306368,4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard86_2.covered (boxCovered_split_eq (bx := ⟨-134217728,4026531840,805306368,4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-134217728,3892314112,805306368,4026531840,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-134217728,3892314112,671088640,4026531840,134217728,134217728,134217728,268435456⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard86_3.covered M036.CoverShard86_4.covered) M036.CoverShard86_5.covered) M036.CoverShard86_6.covered)))

end M036.CoverShard86
