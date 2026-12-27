module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard24_0
public import Order.Hyperbolic3.M036.CoverShard24_1
public import Order.Hyperbolic3.M036.CoverShard24_2
public import Order.Hyperbolic3.M036.CoverShard24_3
public import Order.Hyperbolic3.M036.CoverShard24_4
public import Order.Hyperbolic3.M036.CoverShard24_5
public import Order.Hyperbolic3.M036.CoverShard24_6
public import Order.Hyperbolic3.M036.CoverShard24_7
public import Order.Hyperbolic3.M036.CoverShard24_8
public import Order.Hyperbolic3.M036.CoverShard24_9
public import Order.Hyperbolic3.M036.CoverShard24_10

/-!
# Generated data: covering witness shard `CoverShard24`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard24
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3221225472,2147483648,-1073741824,1073741824,1073741824,2147483648,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,2147483648,-1610612736,1073741824,1073741824,2147483648,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-1610612736,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-1610612736,536870912,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard24_0.covered (boxCovered_split_eq (bx := ⟨3758096384,1073741824,-1610612736,536870912,536870912,1073741824,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard24_1.covered M036.CoverShard24_2.covered)) (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-1610612736,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard24_3.covered M036.CoverShard24_4.covered)) (boxCovered_split_eq (bx := ⟨3221225472,3221225472,-1610612736,1073741824,1073741824,1073741824,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard24_5.covered M036.CoverShard24_6.covered)) (boxCovered_split_eq (bx := ⟨3221225472,2147483648,-536870912,1073741824,1073741824,2147483648,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard24_7.covered (boxCovered_split_eq (bx := ⟨3221225472,2147483648,-536870912,1610612736,1073741824,2147483648,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard24_8.covered (boxCovered_split_eq (bx := ⟨3221225472,3221225472,-536870912,1610612736,1073741824,1073741824,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard24_9.covered M036.CoverShard24_10.covered))))

end M036.CoverShard24
