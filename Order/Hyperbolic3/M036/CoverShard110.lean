module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard110_0
public import Order.Hyperbolic3.M036.CoverShard110_1
public import Order.Hyperbolic3.M036.CoverShard110_2
public import Order.Hyperbolic3.M036.CoverShard110_3
public import Order.Hyperbolic3.M036.CoverShard110_4
public import Order.Hyperbolic3.M036.CoverShard110_5

/-!
# Generated data: covering witness shard `CoverShard110`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard110
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨1073741824,3221225472,1073741824,1073741824,1073741824,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨1073741824,3221225472,536870912,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard110_0.covered (boxCovered_split_eq (bx := ⟨1073741824,3221225472,536870912,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard110_1.covered M036.CoverShard110_2.covered)) (boxCovered_split_eq (bx := ⟨1073741824,3221225472,1610612736,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard110_3.covered (boxCovered_split_eq (bx := ⟨1073741824,3221225472,1610612736,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard110_4.covered M036.CoverShard110_5.covered)))

end M036.CoverShard110
