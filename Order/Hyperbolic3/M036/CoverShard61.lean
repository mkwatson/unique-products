module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard61_0
public import Order.Hyperbolic3.M036.CoverShard61_1
public import Order.Hyperbolic3.M036.CoverShard61_2
public import Order.Hyperbolic3.M036.CoverShard61_3
public import Order.Hyperbolic3.M036.CoverShard61_4
public import Order.Hyperbolic3.M036.CoverShard61_5
public import Order.Hyperbolic3.M036.CoverShard61_6
public import Order.Hyperbolic3.M036.CoverShard61_7

/-!
# Generated data: covering witness shard `CoverShard61`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard61
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,4026531840,268435456,3758096384,268435456,268435456,268435456,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard61_0.covered (boxCovered_split_eq (bx := ⟨-268435456,4026531840,268435456,4026531840,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,4026531840,268435456,4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard61_1.covered (boxCovered_split_eq (bx := ⟨-402653184,4026531840,402653184,4026531840,134217728,268435456,134217728,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard61_2.covered M036.CoverShard61_3.covered)) (boxCovered_split_eq (bx := ⟨-134217728,4026531840,268435456,4026531840,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-134217728,3892314112,268435456,4026531840,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard61_4.covered (boxCovered_split_eq (bx := ⟨-134217728,3892314112,402653184,4026531840,134217728,134217728,134217728,268435456⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard61_5.covered M036.CoverShard61_6.covered)) M036.CoverShard61_7.covered)))

end M036.CoverShard61
