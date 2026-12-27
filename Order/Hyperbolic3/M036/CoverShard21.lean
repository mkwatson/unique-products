module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard21_0
public import Order.Hyperbolic3.M036.CoverShard21_1
public import Order.Hyperbolic3.M036.CoverShard21_2
public import Order.Hyperbolic3.M036.CoverShard21_3
public import Order.Hyperbolic3.M036.CoverShard21_4
public import Order.Hyperbolic3.M036.CoverShard21_5
public import Order.Hyperbolic3.M036.CoverShard21_6
public import Order.Hyperbolic3.M036.CoverShard21_7
public import Order.Hyperbolic3.M036.CoverShard21_8
public import Order.Hyperbolic3.M036.CoverShard21_9
public import Order.Hyperbolic3.M036.CoverShard21_10
public import Order.Hyperbolic3.M036.CoverShard21_11
public import Order.Hyperbolic3.M036.CoverShard21_12
public import Order.Hyperbolic3.M036.CoverShard21_13
public import Order.Hyperbolic3.M036.CoverShard21_14
public import Order.Hyperbolic3.M036.CoverShard21_15
public import Order.Hyperbolic3.M036.CoverShard21_16
public import Order.Hyperbolic3.M036.CoverShard21_17

/-!
# Generated data: covering witness shard `CoverShard21`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard21
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-1610612736,-3221225472,1073741824,-6442450944,536870912,1073741824,1073741824,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-1610612736,-3758096384,1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,536870912,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard21_1.covered (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,536870912,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard21_2.covered (boxCovered_split_eq (bx := ⟨-1342177280,-3758096384,536870912,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard21_3.covered (boxCovered_split_eq (bx := ⟨-1342177280,-3489660928,536870912,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard21_4.covered M036.CoverShard21_5.covered)))) (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,1610612736,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard21_6.covered (boxCovered_split_eq (bx := ⟨-1610612736,-3758096384,1610612736,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard21_7.covered (boxCovered_split_eq (bx := ⟨-1342177280,-3758096384,1610612736,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard21_8.covered (boxCovered_split_eq (bx := ⟨-1342177280,-3489660928,1610612736,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard21_9.covered M036.CoverShard21_10.covered)))))

private theorem cov_1 : BoxCovered ⟨-1610612736,-3221225472,1073741824,-5368709120,536870912,1073741824,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-1610612736,-3221225472,1073741824,-5368709120,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_0 (boxCovered_split_eq (bx := ⟨-1610612736,-2684354560,1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-1610612736,-2684354560,536870912,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard21_11.covered (boxCovered_split_eq (bx := ⟨-1610612736,-2684354560,536870912,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard21_12.covered (boxCovered_split_eq (bx := ⟨-1342177280,-2684354560,536870912,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard21_13.covered M036.CoverShard21_14.covered))) (boxCovered_split_eq (bx := ⟨-1610612736,-2684354560,1610612736,-5368709120,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard21_15.covered (boxCovered_split_eq (bx := ⟨-1610612736,-2684354560,1610612736,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard21_16.covered M036.CoverShard21_17.covered))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard21_0.covered cov_1)

end M036.CoverShard21
