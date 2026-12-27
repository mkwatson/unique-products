module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard73_0
public import Order.Hyperbolic3.M036.CoverShard73_1
public import Order.Hyperbolic3.M036.CoverShard73_2
public import Order.Hyperbolic3.M036.CoverShard73_3
public import Order.Hyperbolic3.M036.CoverShard73_4
public import Order.Hyperbolic3.M036.CoverShard73_5
public import Order.Hyperbolic3.M036.CoverShard73_6
public import Order.Hyperbolic3.M036.CoverShard73_7
public import Order.Hyperbolic3.M036.CoverShard73_8
public import Order.Hyperbolic3.M036.CoverShard73_9
public import Order.Hyperbolic3.M036.CoverShard73_10

/-!
# Generated data: covering witness shard `CoverShard73`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard73
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-805306368,-4026531840,536870912,-4831838208,268435456,268435456,536870912,536870912⟩

private theorem cov_0 : BoxCovered ⟨-805306368,-4026531840,805306368,-4831838208,268435456,268435456,268435456,536870912⟩ :=
  (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,805306368,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard73_5.covered (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,805306368,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard73_6.covered (boxCovered_split_eq (bx := ⟨-671088640,-4026531840,805306368,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard73_7.covered (boxCovered_split_eq (bx := ⟨-671088640,-3892314112,805306368,-4563402752,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-671088640,-3892314112,671088640,-4563402752,134217728,134217728,134217728,268435456⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard73_8.covered M036.CoverShard73_9.covered) M036.CoverShard73_10.covered))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard73_0.covered (boxCovered_split_eq (bx := ⟨-805306368,-4026531840,268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard73_1.covered (boxCovered_split_eq (bx := ⟨-671088640,-4026531840,268435456,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard73_2.covered (boxCovered_split_eq (bx := ⟨-671088640,-3892314112,268435456,-4563402752,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard73_3.covered M036.CoverShard73_4.covered)))) cov_0)

end M036.CoverShard73
