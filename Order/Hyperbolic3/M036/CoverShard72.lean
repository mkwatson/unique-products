module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard72_0
public import Order.Hyperbolic3.M036.CoverShard72_1
public import Order.Hyperbolic3.M036.CoverShard72_2
public import Order.Hyperbolic3.M036.CoverShard72_3
public import Order.Hyperbolic3.M036.CoverShard72_4
public import Order.Hyperbolic3.M036.CoverShard72_5
public import Order.Hyperbolic3.M036.CoverShard72_6
public import Order.Hyperbolic3.M036.CoverShard72_7
public import Order.Hyperbolic3.M036.CoverShard72_8

/-!
# Generated data: covering witness shard `CoverShard72`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard72
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,-3758096384,1610612736,-5368709120,536870912,536870912,536870912,1073741824⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard72_0.covered (boxCovered_split_eq (bx := ⟨-536870912,-3758096384,1610612736,-4831838208,536870912,536870912,536870912,536870912⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3758096384,1610612736,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard72_1.covered (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,1610612736,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-3489660928,1342177280,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard72_2.covered M036.CoverShard72_3.covered) M036.CoverShard72_4.covered)) (boxCovered_split_eq (bx := ⟨-268435456,-3758096384,1610612736,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard72_5.covered (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,1610612736,-4831838208,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-268435456,-3489660928,1342177280,-4831838208,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard72_6.covered M036.CoverShard72_7.covered) M036.CoverShard72_8.covered))))

end M036.CoverShard72
