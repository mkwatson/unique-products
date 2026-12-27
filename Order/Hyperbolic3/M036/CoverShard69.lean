module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard69_0
public import Order.Hyperbolic3.M036.CoverShard69_1
public import Order.Hyperbolic3.M036.CoverShard69_2
public import Order.Hyperbolic3.M036.CoverShard69_3
public import Order.Hyperbolic3.M036.CoverShard69_4
public import Order.Hyperbolic3.M036.CoverShard69_5
public import Order.Hyperbolic3.M036.CoverShard69_6

/-!
# Generated data: covering witness shard `CoverShard69`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard69
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,-4026531840,536870912,-4831838208,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard69_0.covered (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-4026531840,268435456,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard69_1.covered M036.CoverShard69_2.covered) M036.CoverShard69_3.covered)) (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,805306368,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard69_4.covered (boxCovered_split_eq (bx := ⟨-268435456,-4026531840,805306368,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard69_5.covered M036.CoverShard69_6.covered)))

end M036.CoverShard69
