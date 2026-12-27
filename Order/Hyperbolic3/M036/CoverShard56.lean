module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard56_0
public import Order.Hyperbolic3.M036.CoverShard56_1
public import Order.Hyperbolic3.M036.CoverShard56_2
public import Order.Hyperbolic3.M036.CoverShard56_3
public import Order.Hyperbolic3.M036.CoverShard56_4
public import Order.Hyperbolic3.M036.CoverShard56_5
public import Order.Hyperbolic3.M036.CoverShard56_6
public import Order.Hyperbolic3.M036.CoverShard56_7
public import Order.Hyperbolic3.M036.CoverShard56_8
public import Order.Hyperbolic3.M036.CoverShard56_9

/-!
# Generated data: covering witness shard `CoverShard56`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard56
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-268435456,-3489660928,536870912,-4831838208,268435456,268435456,536870912,536870912⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,268435456,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,268435456,-5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-3489660928,268435456,-5100273664,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard56_0.covered M036.CoverShard56_1.covered) M036.CoverShard56_2.covered) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,268435456,-4563402752,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-3489660928,268435456,-4563402752,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-402653184,-3623878656,268435456,-4563402752,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard56_3.covered M036.CoverShard56_4.covered) M036.CoverShard56_5.covered) M036.CoverShard56_6.covered)) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,805306368,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,805306368,-5100273664,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard56_7.covered M036.CoverShard56_8.covered) M036.CoverShard56_9.covered))

end M036.CoverShard56
