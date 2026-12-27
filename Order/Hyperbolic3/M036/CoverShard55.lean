module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard55_0
public import Order.Hyperbolic3.M036.CoverShard55_1
public import Order.Hyperbolic3.M036.CoverShard55_2
public import Order.Hyperbolic3.M036.CoverShard55_3
public import Order.Hyperbolic3.M036.CoverShard55_4
public import Order.Hyperbolic3.M036.CoverShard55_5
public import Order.Hyperbolic3.M036.CoverShard55_6
public import Order.Hyperbolic3.M036.CoverShard55_7
public import Order.Hyperbolic3.M036.CoverShard55_8

/-!
# Generated data: covering witness shard `CoverShard55`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard55
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3758096384,1073741824,2684354560,1073741824,536870912,1073741824,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,2684354560,536870912,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard55_0.covered (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,2684354560,536870912,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,2415919104,536870912,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard55_1.covered M036.CoverShard55_2.covered) M036.CoverShard55_3.covered)) (boxCovered_split_eq (bx := ⟨-3758096384,1073741824,2684354560,1610612736,536870912,1073741824,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard55_4.covered (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,2684354560,1610612736,536870912,536870912,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,2415919104,1610612736,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard55_5.covered M036.CoverShard55_6.covered) (boxCovered_split_eq (bx := ⟨-3758096384,1610612736,2952790016,1610612736,536870912,536870912,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard55_7.covered M036.CoverShard55_8.covered))))

end M036.CoverShard55
