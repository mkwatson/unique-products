module
public import Order.Hyperbolic3.M036.MovePoolAll
public import Order.Hyperbolic3.M036.CoverShard132_0
public import Order.Hyperbolic3.M036.CoverShard132_1
public import Order.Hyperbolic3.M036.CoverShard132_2
public import Order.Hyperbolic3.M036.CoverShard132_3
public import Order.Hyperbolic3.M036.CoverShard132_4

/-!
# Generated data: covering witness shard `CoverShard132`

Generated data module certifying `CoverPrune.BoxCovered` on a top-level box of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` and `boxCovered_split_eq`.
-/

namespace M036.CoverShard132
open M036.CoverGeom M036.CoverPrune M036.MovePoolAll

@[expose] public def shardBox : Box4 := ⟨3221225472,2147483648,4294967296,4294967296,1073741824,2147483648,4294967296,4294967296⟩

public theorem covered : BoxCovered shardBox :=
  (boxCovered_split_eq (bx := shardBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,2147483648,2147483648,4294967296,1073741824,2147483648,2147483648,4294967296⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,2147483648,2147483648,2147483648,1073741824,2147483648,2147483648,2147483648⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3221225472,2147483648,1073741824,2147483648,1073741824,2147483648,1073741824,2147483648⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) M036.CoverShard132_0.covered M036.CoverShard132_1.covered) M036.CoverShard132_2.covered) M036.CoverShard132_3.covered) M036.CoverShard132_4.covered)

end M036.CoverShard132
