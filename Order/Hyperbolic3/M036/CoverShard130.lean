module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard130_0
public import Order.Hyperbolic3.M036.CoverShard130_1
public import Order.Hyperbolic3.M036.CoverShard130_2
public import Order.Hyperbolic3.M036.CoverShard130_3
public import Order.Hyperbolic3.M036.CoverShard130_4
public import Order.Hyperbolic3.M036.CoverShard130_5

/-!
# Generated data: covering witness shard `CoverShard130`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard130
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨-3221225472,-3221225472,6442450944,-4294967296,1073741824,1073741824,2147483648,4294967296⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard130_0.covered (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,6442450944,-2147483648,1073741824,1073741824,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,5368709120,-2147483648,1073741824,1073741824,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard130_1.covered (boxCovered_split_eq (bx := ⟨-3221225472,-3221225472,5368709120,-1073741824,1073741824,1073741824,1073741824,1073741824⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) M036.CoverShard130_2.covered (boxCovered_split_eq (bx := ⟨-2684354560,-3221225472,5368709120,-1073741824,536870912,1073741824,1073741824,1073741824⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) M036.CoverShard130_3.covered M036.CoverShard130_4.covered))) M036.CoverShard130_5.covered))

end M036.CoverShard130
