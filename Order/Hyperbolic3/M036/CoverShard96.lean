module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard96_0
public import Order.Hyperbolic3.M036.CoverShard96_1
public import Order.Hyperbolic3.M036.CoverShard96_2
public import Order.Hyperbolic3.M036.CoverShard96_3

/-!
# Generated data: covering witness shard `CoverShard96`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard96
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-2684354560,1073741824,3221225472,1073741824,536870912,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard96_0.covered (boxCovered_split_eq (bx := ⟨-2684354560,1610612736,3221225472,1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,1610612736,2684354560,1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard96_1.covered M036.CoverShard96_2.covered) M036.CoverShard96_3.covered))

end M036.CoverShard96
