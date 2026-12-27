module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard58_0
public import Order.Hyperbolic3.M036.CoverShard58_1
public import Order.Hyperbolic3.M036.CoverShard58_2
public import Order.Hyperbolic3.M036.CoverShard58_3
public import Order.Hyperbolic3.M036.CoverShard58_4
public import Order.Hyperbolic3.M036.CoverShard58_5
public import Order.Hyperbolic3.M036.CoverShard58_6
public import Order.Hyperbolic3.M036.CoverShard58_7

/-!
# Generated data: covering witness shard `CoverShard58`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard58
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,-3221225472,1073741824,-3221225472,1073741824,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,536870912,-3221225472,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard58_0.covered M036.CoverShard58_1.covered) (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,1610612736,-3221225472,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,1610612736,-3758096384,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard58_2.covered (boxCovered_split_eq (bx := ⟨-2684354560,-3221225472,1610612736,-3758096384,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard58_3.covered M036.CoverShard58_4.covered)) (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,1610612736,-2684354560,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard58_5.covered (boxCovered_split_eq (bx := ⟨-2684354560,-3221225472,1610612736,-2684354560,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard58_6.covered M036.CoverShard58_7.covered))))

end M036.CoverShard58
