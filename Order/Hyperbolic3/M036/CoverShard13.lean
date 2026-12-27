module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard13_0
public import Order.Hyperbolic3.M036.CoverShard13_1
public import Order.Hyperbolic3.M036.CoverShard13_2
public import Order.Hyperbolic3.M036.CoverShard13_3
public import Order.Hyperbolic3.M036.CoverShard13_4
public import Order.Hyperbolic3.M036.CoverShard13_5
public import Order.Hyperbolic3.M036.CoverShard13_6
public import Order.Hyperbolic3.M036.CoverShard13_7
public import Order.Hyperbolic3.M036.CoverShard13_8
public import Order.Hyperbolic3.M036.CoverShard13_9
public import Order.Hyperbolic3.M036.CoverShard13_10

/-!
# Generated data: covering witness shard `CoverShard13`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard13
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨268435456,4026531840,536870912,3758096384,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,268435456,3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,268435456,3489660928,268435456,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard13_0.covered M036.CoverShard13_1.covered) (boxCovered_split_eq (bx := ⟨268435456,4026531840,268435456,4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard13_2.covered (boxCovered_split_eq (bx := ⟨402653184,4026531840,268435456,4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard13_3.covered M036.CoverShard13_4.covered))) (boxCovered_split_eq (bx := ⟨268435456,4026531840,805306368,3758096384,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,805306368,3489660928,268435456,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨268435456,4026531840,671088640,3489660928,268435456,268435456,134217728,268435456⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard13_5.covered M036.CoverShard13_6.covered) M036.CoverShard13_7.covered) (boxCovered_split_eq (bx := ⟨268435456,4026531840,805306368,4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨134217728,4026531840,805306368,4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard13_8.covered M036.CoverShard13_9.covered) M036.CoverShard13_10.covered)))

end M036.CoverShard13
