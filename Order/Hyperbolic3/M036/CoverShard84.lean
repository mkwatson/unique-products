module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard84_0
public import Order.Hyperbolic3.M036.CoverShard84_1
public import Order.Hyperbolic3.M036.CoverShard84_2
public import Order.Hyperbolic3.M036.CoverShard84_3
public import Order.Hyperbolic3.M036.CoverShard84_4
public import Order.Hyperbolic3.M036.CoverShard84_5
public import Order.Hyperbolic3.M036.CoverShard84_6
public import Order.Hyperbolic3.M036.CoverShard84_7
public import Order.Hyperbolic3.M036.CoverShard84_8

/-!
# Generated data: covering witness shard `CoverShard84`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard84
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-2684354560,-536870912,6442450944,-2147483648,536870912,536870912,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-2952790016,-536870912,5368709120,-1073741824,268435456,536870912,1073741824,1073741824⟩ :=
  (boxCovered_split_eq (bx := ⟨-2952790016,-536870912,5368709120,-1073741824,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-536870912,4831838208,-1073741824,268435456,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-536870912,4831838208,-1610612736,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-805306368,4831838208,-1610612736,268435456,268435456,536870912,536870912⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2952790016,-805306368,4563402752,-1610612736,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard84_1.covered M036.CoverShard84_2.covered) M036.CoverShard84_3.covered) M036.CoverShard84_4.covered) M036.CoverShard84_5.covered) M036.CoverShard84_6.covered)

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-2684354560,-536870912,5368709120,-2147483648,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard84_0.covered (boxCovered_split_eq (bx := ⟨-2684354560,-536870912,5368709120,-1073741824,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) cov_0 M036.CoverShard84_7.covered)) M036.CoverShard84_8.covered)

end M036.CoverShard84
