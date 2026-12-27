module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard31_0
public import Order.Hyperbolic3.M036.CoverShard31_1
public import Order.Hyperbolic3.M036.CoverShard31_2
public import Order.Hyperbolic3.M036.CoverShard31_3
public import Order.Hyperbolic3.M036.CoverShard31_4
public import Order.Hyperbolic3.M036.CoverShard31_5
public import Order.Hyperbolic3.M036.CoverShard31_6
public import Order.Hyperbolic3.M036.CoverShard31_7
public import Order.Hyperbolic3.M036.CoverShard31_8
public import Order.Hyperbolic3.M036.CoverShard31_9

/-!
# Generated data: covering witness shard `CoverShard31`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard31
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3221225472,3221225472,-3221225472,3221225472,1073741824,1073741824,1073741824,1073741824⟩

private theorem cov_0 : BoxCovered ⟨2684354560,3221225472,-3221225472,3221225472,536870912,1073741824,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨2684354560,3221225472,-3221225472,3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,2684354560,-3221225472,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,2684354560,-3758096384,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,2684354560,-3758096384,2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard31_0.covered (boxCovered_split_eq (bx := ⟨2952790016,2684354560,-3758096384,2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard31_1.covered M036.CoverShard31_2.covered)) M036.CoverShard31_3.covered) (boxCovered_split_eq (bx := ⟨2684354560,2684354560,-2684354560,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard31_4.covered (boxCovered_split_eq (bx := ⟨2684354560,2684354560,-2684354560,3758096384,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard31_5.covered M036.CoverShard31_6.covered))) M036.CoverShard31_7.covered)

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨0, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨3758096384,3221225472,-3221225472,3221225472,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard31_8.covered M036.CoverShard31_9.covered))

end M036.CoverShard31
