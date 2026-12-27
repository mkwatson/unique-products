module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard116_0
public import Order.Hyperbolic3.M036.CoverShard116_1
public import Order.Hyperbolic3.M036.CoverShard116_2
public import Order.Hyperbolic3.M036.CoverShard116_3
public import Order.Hyperbolic3.M036.CoverShard116_4
public import Order.Hyperbolic3.M036.CoverShard116_5
public import Order.Hyperbolic3.M036.CoverShard116_6
public import Order.Hyperbolic3.M036.CoverShard116_7
public import Order.Hyperbolic3.M036.CoverShard116_8
public import Order.Hyperbolic3.M036.CoverShard116_9

/-!
# Generated data: covering witness shard `CoverShard116`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard116
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3758096384,1073741824,-5368709120,3221225472,536870912,1073741824,1073741824,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,536870912,-5368709120,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard116_0.covered (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,536870912,-4831838208,2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,536870912,-4831838208,2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard116_1.covered M036.CoverShard116_2.covered) M036.CoverShard116_3.covered) M036.CoverShard116_4.covered)) (boxCovered_split_eq (bx := ⟨3758096384,1610612736,-5368709120,3221225472,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard116_5.covered (boxCovered_split_eq (bx := ⟨3758096384,1610612736,-4831838208,3221225472,536870912,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3758096384,1610612736,-4831838208,2684354560,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,1610612736,-4831838208,2684354560,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard116_6.covered M036.CoverShard116_7.covered) M036.CoverShard116_8.covered) M036.CoverShard116_9.covered)))

end M036.CoverShard116
