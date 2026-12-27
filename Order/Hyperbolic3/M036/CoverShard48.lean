module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard48_0
public import Order.Hyperbolic3.M036.CoverShard48_1
public import Order.Hyperbolic3.M036.CoverShard48_2
public import Order.Hyperbolic3.M036.CoverShard48_3
public import Order.Hyperbolic3.M036.CoverShard48_4
public import Order.Hyperbolic3.M036.CoverShard48_5
public import Order.Hyperbolic3.M036.CoverShard48_6
public import Order.Hyperbolic3.M036.CoverShard48_7

/-!
# Generated data: covering witness shard `CoverShard48`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard48
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1073741824,3221225472,1610612736,1073741824,1073741824,1073741824,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1073741824,3221225472,1610612736,536870912,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard48_0.covered M036.CoverShard48_1.covered) (boxCovered_split_eq (bx := ⟨-1073741824,3221225472,1610612736,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,3221225472,1610612736,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,2684354560,1610612736,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard48_2.covered M036.CoverShard48_3.covered) M036.CoverShard48_4.covered) (boxCovered_split_eq (bx := ⟨-536870912,3221225472,1610612736,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard48_5.covered (boxCovered_split_eq (bx := ⟨-536870912,3758096384,1610612736,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard48_6.covered M036.CoverShard48_7.covered))))

end M036.CoverShard48
