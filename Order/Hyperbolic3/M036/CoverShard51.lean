module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard51_0
public import Order.Hyperbolic3.M036.CoverShard51_1
public import Order.Hyperbolic3.M036.CoverShard51_2
public import Order.Hyperbolic3.M036.CoverShard51_3
public import Order.Hyperbolic3.M036.CoverShard51_4
public import Order.Hyperbolic3.M036.CoverShard51_5
public import Order.Hyperbolic3.M036.CoverShard51_6
public import Order.Hyperbolic3.M036.CoverShard51_7
public import Order.Hyperbolic3.M036.CoverShard51_8
public import Order.Hyperbolic3.M036.CoverShard51_9

/-!
# Generated data: covering witness shard `CoverShard51`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard51
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-805306368,-3489660928,536870912,-4831838208,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,268435456,-5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard51_0.covered M036.CoverShard51_1.covered) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard51_2.covered (boxCovered_split_eq (bx := ⟨-671088640,-3489660928,268435456,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-671088640,-3623878656,268435456,-4563402752,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard51_3.covered M036.CoverShard51_4.covered) M036.CoverShard51_5.covered))) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,805306368,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,805306368,-5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard51_6.covered M036.CoverShard51_7.covered) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,805306368,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard51_8.covered M036.CoverShard51_9.covered)))

end M036.CoverShard51
