module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard90_0`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard90_0
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-1073741824,3221225472,536870912,536870912,1073741824,1073741824,536870912,536870912⟩

private theorem shard_ok : checkBoxTree (checkCoverLeaf pools) subBox
  (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by
  decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩
  (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branchN 2164523137 [(2640,(.leaf0 2164523201)),(528,(.leaf0 2165051584))])),(720,(.branch1 2164785280 672 (.branch1 2164785283 2016 (.branch1 2164785284 672 (.branch1 2164785285 2016 (.leaf0 2164785350)))))),(1488,(.branch1 1074266240 144 (.leaf0
  1074266179)) )]))))) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branch1 2164523137 528 (.leaf0 2165051459))),(720,(.branch1 2164785280 672 (.leaf0 2164785345))),(1488,(.branch1 1074266240 144 (.branch1 1074266241 672 (.branch1 1074266371 1488 (.leaf0 1074266433)))))]) )))))) (.split ⟨3,by
  decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branchN 2164523137 [(912,(.leaf0 2164523202)),(1872,(.leaf0 3238264899))])),(720,(.branchN 2164785280 [(2016,(.leaf0 3221749827)),(672,(.leaf0 2164785345))])),(1488,(.branch1 1074266240 144 (.branch1 1074266241 672 (.branch1 1074266371 1488 (.branch1 1074266179
  1488 (.leaf0 1074266497))))) )])))) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branchN 2164523074 [(2352,(.branch1 2164523202 2544 (.leaf0 2164523264))),(433,(.leaf0 2164523200))])),(720,(.branchN 2164785280 [(2016,(.leaf0 2164785219)),(672,(.branch1 2164785283 2016
  (.branch1 2164785284 672 (.branch1 2164785285 2016 (.branchN 2164785350 [(144,(.leaf0 2164785223)),(720,(.branch1 2164785600 2016 (.leaf0 2164785224)))]) ))))])),(1488,(.branch1 1074266240 144 (.branch1 1074266241 672 (.branch1 1074266371 1488 (.branch1 1074266243 144 (.leaf0 1074266438))))))]))) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branchN 2164523074 [(2352,(.branch1
  2164523202 2544 (.branch1 2164523264 2352 (.leaf0 2165571906)) )),(433,(.branch1 2164523200 2352 (.leaf0 2165309698))),(1730,(.leaf0 2165047299)),(2402,(.leaf0 2164523075))])),(720,(.branchN 2164785280 [(2016,(.leaf0 3221749827)),(672,(.branch1 2164785283 2016 (.branch1 2164785220 672 (.branch1 2164785285 2016 (.branchN 2164785350 [(144,(.leaf0 2164785223)),(720,(.branch1 2164785600 2016 (.leaf0
  8590458952)))])) )))])),(1488,(.branch1 1074266240 144 (.branch1 1074266179 1488 (.leaf0 1074266369))))])))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .anchorOutside) (.split ⟨3,by decide⟩ (.leaf .anchorOutside) (.split ⟨0,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branchN 2164523074 [(2352,(.leaf0 2164523202)
  ),(2402,(.leaf0 2164523075))])),(720,(.branch1 2164785280 672 (.branch1 2164785283 2016 (.branch1 2164785284 672 (.branch1 2164785285 2016 (.branchN 2164785473 [(2640,(.leaf0 2164785159)),(720,(.leaf0 2164785600))])))))),(1488,(.branch1 1074266240 144 (.leaf0 1074266179)))]) ))))))) (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩
  (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf
  .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside)))) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf
  .anchorOutside) (.leaf .anchorOutside)) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf (.closed ⟨3,by decide⟩ (.branchN 1074003969 [(1296,(.branch1 2164523137 720 (.leaf0 2165055680))),(720,(.branch1 2164785280 672 (.branch1 2164785283 2016 (.branch1 2164785345 720 (.leaf0 2164785472)))
  )),(1488,(.branch1 1074266240 144 (.branch1 1074266179 144 (.leaf0 1074266368))))])))) (.split ⟨1,by decide⟩ (.leaf .anchorOutside) (.leaf .anchorOutside))))))))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) shard_ok

end M036.CoverShard90_0
