module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard62_0
public import Order.Hyperbolic3.M036.CoverShard62_1
public import Order.Hyperbolic3.M036.CoverShard62_2
public import Order.Hyperbolic3.M036.CoverShard62_3
public import Order.Hyperbolic3.M036.CoverShard62_4
public import Order.Hyperbolic3.M036.CoverShard62_5
public import Order.Hyperbolic3.M036.CoverShard62_6
public import Order.Hyperbolic3.M036.CoverShard62_7
public import Order.Hyperbolic3.M036.CoverShard62_8
public import Order.Hyperbolic3.M036.CoverShard62_9
public import Order.Hyperbolic3.M036.CoverShard62_10
public import Order.Hyperbolic3.M036.CoverShard62_11

/-!
# Generated data: covering witness shard `CoverShard62`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard62
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨2684354560,1610612736,-6442450944,2147483648,536870912,536870912,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨2684354560,1610612736,-5368709120,1073741824,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-5368709120,1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard62_1.covered (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-4831838208,1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard62_2.covered (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-4831838208,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard62_3.covered (boxCovered_split_eq (bx := ⟨2952790016,1610612736,-4831838208,1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2952790016,1342177280,-4831838208,1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard62_4.covered M036.CoverShard62_5.covered) M036.CoverShard62_6.covered))))

private theorem cov_1 : BoxCovered ⟨2684354560,1610612736,-5368709120,2147483648,536870912,536870912,1073741824,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-5368709120,2147483648,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨2684354560,1610612736,-5368709120,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard62_7.covered (boxCovered_split_eq (bx := ⟨2952790016,1610612736,-5368709120,3221225472,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard62_8.covered (boxCovered_split_eq (bx := ⟨2952790016,1610612736,-4831838208,3221225472,268435456,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2952790016,1610612736,-4831838208,2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard62_9.covered M036.CoverShard62_10.covered) M036.CoverShard62_11.covered))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard62_0.covered cov_1)

end M036.CoverShard62
