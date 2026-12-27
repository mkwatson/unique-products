module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard103_0
public import Order.Hyperbolic3.M036.CoverShard103_1
public import Order.Hyperbolic3.M036.CoverShard103_2
public import Order.Hyperbolic3.M036.CoverShard103_3
public import Order.Hyperbolic3.M036.CoverShard103_4
public import Order.Hyperbolic3.M036.CoverShard103_5
public import Order.Hyperbolic3.M036.CoverShard103_6
public import Order.Hyperbolic3.M036.CoverShard103_7

/-!
# Generated data: covering witness shard `CoverShard103`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard103
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1610612736,-3221225472,-2147483648,-6442450944,536870912,1073741824,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-1610612736,-3221225472,-1073741824,-5368709120,536870912,1073741824,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,-1073741824,-5368709120,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,-1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard103_2.covered (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,-536870912,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard103_3.covered (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,-536870912,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard103_4.covered (boxCovered_split_eq (bx := ⟨-1342177280,-3758096384,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard103_5.covered M036.CoverShard103_6.covered)))) M036.CoverShard103_7.covered)

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard103_0.covered (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,-1073741824,-6442450944,536870912,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard103_1.covered cov_0))

end M036.CoverShard103
