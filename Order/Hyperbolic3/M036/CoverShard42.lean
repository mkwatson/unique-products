module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard42_0
public import Order.Hyperbolic3.M036.CoverShard42_1
public import Order.Hyperbolic3.M036.CoverShard42_2
public import Order.Hyperbolic3.M036.CoverShard42_3
public import Order.Hyperbolic3.M036.CoverShard42_4
public import Order.Hyperbolic3.M036.CoverShard42_5
public import Order.Hyperbolic3.M036.CoverShard42_6
public import Order.Hyperbolic3.M036.CoverShard42_7
public import Order.Hyperbolic3.M036.CoverShard42_8

/-!
# Generated data: covering witness shard `CoverShard42`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard42
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3221225472,2147483648,-2147483648,-4294967296,1073741824,2147483648,2147483648,4294967296⟩

private theorem cov_0 : BoxCovered ⟨3221225472,1073741824,-3221225472,-2147483648,1073741824,1073741824,1073741824,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-3221225472,-2147483648,1073741824,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard42_1.covered (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-3221225472,-1073741824,1073741824,1073741824,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard42_2.covered (boxCovered_split_eq (bx := ⟨3758096384,1073741824,-3221225472,-1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,1073741824,-3758096384,-1073741824,536870912,1073741824,536870912,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,536870912,-3758096384,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard42_3.covered M036.CoverShard42_4.covered) M036.CoverShard42_5.covered) M036.CoverShard42_6.covered)))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard42_0.covered (boxCovered_split_eq (bx := ⟨3221225472,2147483648,-2147483648,-2147483648,1073741824,2147483648,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,2147483648,-3221225472,-2147483648,1073741824,2147483648,1073741824,2147483648⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 M036.CoverShard42_7.covered) M036.CoverShard42_8.covered))

end M036.CoverShard42
