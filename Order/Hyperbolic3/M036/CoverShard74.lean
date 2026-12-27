module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard74_0
public import Order.Hyperbolic3.M036.CoverShard74_1
public import Order.Hyperbolic3.M036.CoverShard74_2
public import Order.Hyperbolic3.M036.CoverShard74_3
public import Order.Hyperbolic3.M036.CoverShard74_4
public import Order.Hyperbolic3.M036.CoverShard74_5
public import Order.Hyperbolic3.M036.CoverShard74_6

/-!
# Generated data: covering witness shard `CoverShard74`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard74
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨2684354560,1073741824,-3221225472,3221225472,536870912,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,536870912,-3221225472,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard74_0.covered M036.CoverShard74_1.covered) (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-3221225472,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-3758096384,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-3758096384,2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard74_2.covered (boxCovered_split_eq (bx := ⟨2952790016,1610612736,-3758096384,2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard74_3.covered M036.CoverShard74_4.covered)) M036.CoverShard74_5.covered) M036.CoverShard74_6.covered))

end M036.CoverShard74
