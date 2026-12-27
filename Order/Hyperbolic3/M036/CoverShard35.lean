module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard35_0
public import Order.Hyperbolic3.M036.CoverShard35_1
public import Order.Hyperbolic3.M036.CoverShard35_2
public import Order.Hyperbolic3.M036.CoverShard35_3
public import Order.Hyperbolic3.M036.CoverShard35_4
public import Order.Hyperbolic3.M036.CoverShard35_5
public import Order.Hyperbolic3.M036.CoverShard35_6
public import Order.Hyperbolic3.M036.CoverShard35_7
public import Order.Hyperbolic3.M036.CoverShard35_8
public import Order.Hyperbolic3.M036.CoverShard35_9
public import Order.Hyperbolic3.M036.CoverShard35_10
public import Order.Hyperbolic3.M036.CoverShard35_11
public import Order.Hyperbolic3.M036.CoverShard35_12
public import Order.Hyperbolic3.M036.CoverShard35_13

/-!
# Generated data: covering witness shard `CoverShard35`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard35
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3221225472,2147483648,-6442450944,-4294967296,1073741824,2147483648,2147483648,4294967296⟩

private theorem cov_0 : BoxCovered ⟨3758096384,1073741824,-5368709120,-1073741824,536870912,1073741824,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨3758096384,1073741824,-5368709120,-1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,536870912,-5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard35_7.covered (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,-1073741824,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard35_8.covered (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,-536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard35_9.covered (boxCovered_split_eq (bx := ⟨4026531840,536870912,-4831838208,-536870912,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard35_10.covered M036.CoverShard35_11.covered)))) M036.CoverShard35_12.covered)

private theorem cov_1 : BoxCovered ⟨3221225472,1073741824,-6442450944,-4294967296,1073741824,1073741824,2147483648,4294967296⟩ :=
  (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-6442450944,-4294967296,1073741824,1073741824,2147483648,4294967296⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard35_0.covered (boxCovered_split_eq (bx := ⟨3221225472,1073741824,-6442450944,-2147483648,1073741824,1073741824,2147483648,2147483648⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,1073741824,-6442450944,-2147483648,536870912,1073741824,2147483648,2147483648⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨2684354560,536870912,-6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard35_1.covered (boxCovered_split_eq (bx := ⟨2684354560,536870912,-5368709120,-2147483648,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard35_2.covered M036.CoverShard35_3.covered)) M036.CoverShard35_4.covered) (boxCovered_split_eq (bx := ⟨3758096384,1073741824,-6442450944,-2147483648,536870912,1073741824,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard35_5.covered (boxCovered_split_eq (bx := ⟨3758096384,1073741824,-5368709120,-2147483648,536870912,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard35_6.covered cov_0))))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) cov_1 M036.CoverShard35_13.covered)

end M036.CoverShard35
