module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard117_0
public import Order.Hyperbolic3.M036.CoverShard117_1
public import Order.Hyperbolic3.M036.CoverShard117_2
public import Order.Hyperbolic3.M036.CoverShard117_3
public import Order.Hyperbolic3.M036.CoverShard117_4
public import Order.Hyperbolic3.M036.CoverShard117_5
public import Order.Hyperbolic3.M036.CoverShard117_6

/-!
# Generated data: covering witness shard `CoverShard117`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard117
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-536870912,-2684354560,-2147483648,-6442450944,536870912,536870912,2147483648,2147483648⟩

private theorem cov_0 : BoxCovered ⟨-536870912,-2684354560,-1073741824,-6442450944,536870912,536870912,1073741824,2147483648⟩ :=
  (boxCovered_split_eq (bx := ⟨-536870912,-2684354560,-1073741824,-6442450944,536870912,536870912,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard117_1.covered (boxCovered_split_eq (bx := ⟨-536870912,-2684354560,-1073741824,-5368709120,536870912,536870912,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-805306368,-2684354560,-1073741824,-5368709120,268435456,536870912,1073741824,1073741824⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard117_2.covered (boxCovered_split_eq (bx := ⟨-805306368,-2684354560,-536870912,-5368709120,268435456,536870912,536870912,1073741824⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard117_3.covered (boxCovered_split_eq (bx := ⟨-805306368,-2684354560,-536870912,-4831838208,268435456,536870912,536870912,536870912⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard117_4.covered M036.CoverShard117_5.covered))) M036.CoverShard117_6.covered))

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) M036.CoverShard117_0.covered cov_0)

end M036.CoverShard117
