module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard116_7`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard116_7
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨3489660928,1879048192,-4831838208,2684354560,268435456,268435456,536870912,536870912⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨3489660928,1879048192,-5100273664,2684354560,268435456,268435456,268435456,536870912⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨3355443200,1744830464,-4697620480,2415919104,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.branch1 1074004096 672 (.branchN 1074004097 [(2592,(.branch1 1074004225 912 (.branch1 1074004291 2592 (.branch1 1074004353 912 (.leaf0 1074004418)) ))),(912,(.leaf0 1074004227))]))),(144,(.branch1 1074004034 912 (.branch1 1074004097 2592 (.leaf0
  1074004227)))),(336,(.leaf0 1074004097)),(1872,(.branch1 1074004096 816 (.branch1 1074004160 672 (.branch1 1074003972 2592 (.branch1 1074004225 2592 (.branch1 1074004224 816 (.leaf0 1074004102))) )))),(2640,(.leaf0 1074004097)),(337,(.branch1 1074003970 816 (.branchN 1074004096 [(816,(.branch1 1074004224 672 (.branch1 1074003973 2592 (.branch1 1074004290 816 (.branchN 1074004354 [(672,(.branch1
  1074004356 2592 (.branch1 1074004552 672 (.leaf0 10737680458)))),(912,(.leaf0 8623751368))])))) ),(1488,(.leaf0 1074003972)),(2256,(.branch1 1074790659 912 (.leaf0 1074790723)))]))),(1399,(.branch1 1074004096 672 (.branch1 1074003971 2592 (.branch1 1074004161 2592 (.branch1 1074004097 912 (.branch1 1074004160 816 (.leaf0 1074004357))))))),(2738,(.branch1 1074266241 912 (.branch1 1074266305 2112
  (.leaf0 1074266180) ))),(2216,(.branch1 1074004096 672 (.branch1 1074003971 2592 (.branch1 1074004034 912 (.branch1 1074004165 816 (.branchN 1074004229 [(672,(.branch1 1074004225 2592 (.branch1 1074004487 672 (.leaf0 9663938633)))),(912,(.leaf0 7600341063))])))))),(2984,(.leaf0 1074004034) ),(2025,(.leaf0 1074003970))]))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨3355443200,1744830464,-4429185024,2415919104,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.branch1 1074004097 2592 (.branch1 1074004096 672 (.branch1 1074004161 912 (.branch1 1075065156 2592 (.leaf0 1075064835)))))),(144,(.branch1 1074004096 816 (.branch1 1074536642 912 (.branch1 1074536577 2592 (.leaf0 1074536645)) ))),(336,(.leaf0 1074004097)),(1872,(.branch1 1074004096 816
  (.branch1 1074004160 672 (.branch1 1074003972 2592 (.branch1 1074004225 2592 (.leaf0 1074004102)))))),(2640,(.leaf0 1074004097)),(337,(.branch1 1074003970 816 (.branchN 1074004096 [(816,(.branch1 1074004224 672 (.branch1 1074003973 2592 (.branch1 1074004290 816 (.branchN 1074004354 [(672,(.branch1 1074004356 2592 (.branch1 1074004552 672 (.leaf0 10737680970))) ),(912,(.leaf0
  1074004168))]))))),(672,(.branch1 1074004224 816 (.leaf0 1075052864))),(1488,(.leaf0 1074003972)),(2256,(.branch1 1074790657 912 (.leaf0 1074790723)))])) ),(1399,(.branch1 1074004097 912 (.branch1 1074004096 672 (.branch1 1074003972 2592 (.branch1 1074004225 2592 (.leaf0 1074004166)))))),(1778,(.branch1 1074004096 816 (.leaf0 1074528448))),(2738,(.branch1 1074266241 912 (.branch1 1074266305 2112
  (.leaf0 1074266180)))),(2216,(.branch1 1074004096 672 (.branch1 1074003971 2592 (.branch1 1074004034 912 (.branch1 1074004165 816 (.branchN 1074004229 [(672,(.branch1 1074004225 2592 (.branch1 1074004487 672 (.leaf0 9663939081)) )),(912,(.leaf0 1074004039))])))))),(2984,(.branch1 1074004034 1248 (.leaf0 1074004161))),(2025,(.leaf0 1074003970))]))) (.leaf (.closed ⟨0,by decide⟩ (.branchN
  1074004032 [(2544,(.leaf0 1074004097) ),(480,(.branchN 1074004034 [(672,(.leaf0 1074004035)),(2976,(.branch1 1074003971 816 (.branch1 1074004160 672 (.branch1 1074004101 2592 (.branchN 1074004161 [(2592,(.leaf0 1074004417)),(912,(.leaf0 1075589573))]))))),(912,(.branchN 1074004096 [(816,(.branchN 1074004097 [(2112,(.leaf0 1074004037)),(2592,(.branchN 1074004292 [(2592,(.branch1 1074004353 912
  (.branch1 1074004417 2112 (.leaf0 1074004360)))),(912,(.branch1 1074004357 816 (.leaf0 1074003975) ))])),(144,(.branch1 1074004288 816 (.branch1 1074004357 912 (.branch1 1074004289 2112 (.leaf0 1074004360))))),(912,(.leaf0 1074004289)),(336,(.leaf0 1074004289)),(2640,(.leaf0 1074004292)),(337,(.branch1 1074003973 816 (.branchN 1074004288 [(816,(.leaf0 1074004416)),(672,(.branch1 1074004421 816
  (.branch1 1074003975 2592 (.branch1 1074004549 672 (.leaf0 1074004490)) )))]))),(1778,(.branch1 1074004288 816 (.branch1 1074003973 2592 (.branch1 1074003975 816 (.leaf0 1074004357))))),(2216,(.leaf0 1074004288))])),(480,(.leaf0 1074004225)),(2256,(.branchN 1074003972 [(2304,(.leaf0 5385748800) ),(816,(.leaf0 1074003973)),(1154,(.leaf0 1074004292))])),(49,(.leaf0 1074004224)),(1058,(.leaf0
  1074004224))])),(529,(.branch1 3221487683 912 (.leaf0 4312006724))),(1255,(.leaf0 1074003971))])),(1248,(.leaf0 1074004097)),(2784,(.branchN 1074004096 [(480,(.leaf0 1074004161) ),(672,(.branch1 1074003971 2592 (.branchN 1074004225 [(2592,(.branch1 1074004289 912 (.branch1 1075335555 2592 (.leaf0 1075335173)))),(912,(.leaf0 1075069251))])))])),(672,(.branch1 1074003970 2592 (.branchN 1074004161
  [(2592,(.branch1 1074004225 912 (.branch1 1075069250 2592 (.leaf0 1075068932)))),(912,(.leaf0 1074802946))]) )),(630,(.branch1 1074003970 816 (.branch1 1074003971 2592 (.branch1 1074004224 672 (.branch1 1074004100 672 (.leaf0 1074004352)))))),(1441,(.branch1 1074004096 816 (.branch1 1074003970 2592 (.branch1 1074003972 816 (.leaf0 1074003973))))),(914,(.leaf0 1074004034)),(483,(.leaf0
  1074004034) ),(2661,(.leaf0 1074004096)),(1114,(.branch1 1074004034 912 (.leaf0 1074004097)))])))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨3355443200,2013265920,-4563402752,2415919104,134217728,134217728,268435456,268435456⟩
  (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom)) (.split ⟨3,by decide⟩ (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074003969 [(2112,(.leaf0 1074004034)),(2592,(.branch1 1074004097 2592 (.leaf0 1074003970))),(144,(.branchN 1074004034 [(2400,(.leaf0 1074004160)),(912,(.leaf0 1074004097))]) ),(336,(.leaf0 1074004097)),(1872,(.branch1 1074004096 816 (.branch1
  1074004160 672 (.branch1 1074003972 2592 (.branch1 1074004225 2592 (.leaf0 1074004102)))))),(337,(.branch1 1074003970 816 (.branchN 1074004096 [(816,(.branchN 1074004224 [(480,(.leaf0 1074004291)),(672,(.branch1 1074003973 2592 (.branchN 1074004354 [(672,(.branch1 1074004353 2592 (.leaf0 1074003976))),(912,(.leaf0 1074004039))])) )])),(480,(.leaf0 1074004227)),(672,(.branch1 1074004224 816
  (.leaf0 1075052864))),(2256,(.branch1 1074790657 912 (.branch1 1074790723 2112 (.leaf0 1074790662))))]))),(1399,(.branch1 1074004096 672 (.branch1 1074003971 2592 (.branch1 1074004097 912 (.branch1 1074004161 2592 (.leaf0 1074004294))) ))),(1778,(.branch1 1074004096 816 (.leaf0 1074528448))),(2738,(.branch1 1074266241 912 (.branch1 1074266305 2112 (.leaf0 1074266180)))),(2216,(.branchN
  1074004096 [(480,(.leaf0 1074004162)),(672,(.branch1 1074003971 2592 (.branch1 1074004034 912 (.branchN 1074004229 [(672,(.branch1 1074004225 2592 (.leaf0 1074003975))),(912,(.leaf0 1074004038))]) )))])),(2984,(.branch1 1074004034 1248 (.leaf0 1074004161))),(2025,(.leaf0 1074003970))]))) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by
  decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004096)),(480,(.branchN 1074004034 [(672,(.leaf0 1074004035)),(2976,(.branch1 1074003971 816 (.branch1 1074004160 672 (.branch1 1074004161 2592 (.leaf0 1074003974)) ))),(912,(.branchN 1074004096 [(816,(.branchN 1074004097 [(2112,(.leaf0 1074004037)),(2592,(.leaf0 1074003973)),(144,(.branch1 1074004288 816 (.branch1 1075315077 912 (.leaf0
  1075314759)))),(912,(.leaf0 1074004289)),(336,(.leaf0 1074004289)),(2640,(.leaf0 1074004288)),(337,(.branch1 1074003973 816 (.branch1 1074004288 672 (.branch1 1074004416 816 (.leaf0 1074004420)) ))),(1778,(.branch1 1074004288 816 (.leaf0 1074004289)))])),(480,(.leaf0 1074004225)),(2256,(.leaf0 1074003972)),(49,(.leaf0 1074004224)),(1058,(.leaf0 1074004224))])),(529,(.branch1 3221487808 816
  (.leaf0 3222286403)) )])),(1248,(.leaf0 1074004097)),(2784,(.branchN 1074004096 [(480,(.leaf0 1074004161)),(672,(.branch1 1074003971 2592 (.branch1 1074004225 2592 (.leaf0 1074003973))))])),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.leaf0 1074003972)))),(1441,(.leaf0 1074003970)),(914,(.leaf0 1074004034) ),(1114,(.branch1 2147745858 912 (.leaf0 2147745921)))])))) (.leaf
  .outsideGeom)) (.leaf .outsideGeom)))) = true := by
  decide +kernel

private theorem ok_4 : checkBoxTree (checkCoverLeaf pools) ⟨3623878656,1879048192,-4563402752,2415919104,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004097)),(480,(.branchN 1074004096 [(816,(.branchN 1074004034 [(672,(.leaf0 1074004036)),(912,(.branchN 1074003970 [(2112,(.leaf0
  1074004037)),(816,(.branch1 1074003973 2592 (.branch1 1074004353 2592 (.branch1 1074004419 912 (.branch1 1075868165 2592 (.leaf0 1075867655)) )))),(2592,(.branch1 1074004288 672 (.branch1 1074004289 2592 (.branch1 1074004419 912 (.branch1 1075868166 2592 (.leaf0 1075867655)))))),(1872,(.leaf0 1074004288)),(1399,(.leaf0 1074004037)),(2738,(.branch1 5386797377 912 (.branch1 5386797061 816
  (.branch1 5386797442 2112 (.leaf0 5386797384)) )))])),(529,(.leaf0 4295229508))])),(480,(.leaf0 1074004161)),(2256,(.branchN 1074003971 [(2304,(.leaf0 4312006912)),(1154,(.leaf0 1074004227))]))])),(1248,(.leaf0 1074004097)),(2784,(.branch1 1074003970 816 (.leaf0 1074003971) )),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.branch1 1074004225 912 (.branch1 1075069250 2592 (.leaf0
  1075068932)))))),(1441,(.leaf0 1074003970)),(914,(.leaf0 1074004034)),(5817,(.leaf0 1074004096))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) = true := by
  decide +kernel

private theorem ok_5 : checkBoxTree (checkCoverLeaf pools) ⟨3489660928,1879048192,-4563402752,2952790016,268435456,268435456,268435456,268435456⟩
  (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.split ⟨3,by decide⟩ (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2544,(.leaf0 1074004097)),(480,(.branchN 1074004096 [(816,(.branchN 1074004034 [(672,(.leaf0 1074004036)),(2976,(.leaf0 1074003972)),(912,(.branchN
  1074004097 [(2112,(.leaf0 1074004037)),(2592,(.branch1 1074004289 912 (.branch1 1074004357 816 (.leaf0 1074004103)))),(912,(.leaf0 1074004289)),(336,(.leaf0 1075056961)),(2640,(.leaf0 1074004291)),(337,(.branch1 1074003973 816 (.branch1 1074004288 672 (.branch1 1074004421 816 (.leaf0 1074004419)) ))),(1778,(.branch1 1074004288 816 (.leaf0 1074004294)))])),(529,(.leaf0 4295229508)),(1255,(.leaf0
  1074003972))])),(480,(.leaf0 1074004161)),(2256,(.branchN 1074003971 [(2304,(.leaf0 4312006660)),(816,(.leaf0 1074003972))]) ),(49,(.leaf0 1074004160)),(1058,(.leaf0 1074004160))])),(1248,(.leaf0 1074004097)),(2784,(.branch1 1074004097 912 (.branchN 1074004096 [(480,(.leaf0 1074798849)),(672,(.leaf0 1074004164))]))),(672,(.branch1 1074003970 2592 (.branch1 1074004161 2592 (.leaf0
  1074003972)))),(1441,(.leaf0 1074003970) ),(914,(.leaf0 1074004034))])))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) (.leaf .outsideGeom))) (.leaf .outsideGeom)) (.leaf .outsideGeom)) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨3489660928,1879048192,-4563402752,2684354560,268435456,268435456,268435456,536870912⟩) (ax := ⟨3, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3489660928,1879048192,-4563402752,2415919104,268435456,268435456,268435456,268435456⟩) (ax := ⟨0, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3355443200,1879048192,-4563402752,2415919104,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (boxCovered_split_eq (bx := ⟨3355443200,1744830464,-4563402752,2415919104,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_4)) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_5)))

end M036.CoverShard116_7
