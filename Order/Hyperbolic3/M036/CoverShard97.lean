module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard97_0
public import Order.Hyperbolic3.M036.CoverShard97_1
public import Order.Hyperbolic3.M036.CoverShard97_2
public import Order.Hyperbolic3.M036.CoverShard97_3
public import Order.Hyperbolic3.M036.CoverShard97_4
public import Order.Hyperbolic3.M036.CoverShard97_5

/-!
# Generated data: covering witness shard `CoverShard97`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard97
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3758096384,1610612736,-5368709120,1073741824,536870912,536870912,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard97_0.covered (boxCovered_split_eq (bx := ⟨3758096384,1610612736,-4831838208,1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard97_1.covered (boxCovered_split_eq (bx := ⟨3758096384,1610612736,-4831838208,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,1610612736,-4831838208,1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,1342177280,-4831838208,1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard97_2.covered M036.CoverShard97_3.covered) M036.CoverShard97_4.covered) M036.CoverShard97_5.covered)))

end M036.CoverShard97
