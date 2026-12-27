module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard65_0
public import Order.Hyperbolic3.M036.CoverShard65_1
public import Order.Hyperbolic3.M036.CoverShard65_2
public import Order.Hyperbolic3.M036.CoverShard65_3
public import Order.Hyperbolic3.M036.CoverShard65_4
public import Order.Hyperbolic3.M036.CoverShard65_5
public import Order.Hyperbolic3.M036.CoverShard65_6

/-!
# Generated data: covering witness shard `CoverShard65`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard65
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1073741824,-3221225472,3221225472,-2147483648,1073741824,1073741824,1073741824,2147483648⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1073741824,-3221225472,3221225472,-3221225472,1073741824,1073741824,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,3221225472,-3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard65_0.covered M036.CoverShard65_1.covered) (boxCovered_split_eq (bx := ⟨-1610612736,-2684354560,3221225472,-3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard65_2.covered M036.CoverShard65_3.covered)) M036.CoverShard65_4.covered) (boxCovered_split_eq (bx := ⟨-1073741824,-3221225472,3221225472,-1073741824,1073741824,1073741824,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard65_5.covered M036.CoverShard65_6.covered))

end M036.CoverShard65
