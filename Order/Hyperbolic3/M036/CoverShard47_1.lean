module
public import Order.Hyperbolic3.M036.MovePoolAll

/-!
# Generated data: covering witness leaf shard `CoverShard47_1`

Generated data module certifying `CoverPrune.BoxCovered` on sub-boxes of
`HalfRegion` via `CoverVerifier.checkCoverLeaf` (`decide +kernel`).
-/

namespace M036.CoverShard47_1
open M036.CoverGeom M036.CoverPrune M036.CoverVerifier M036.MovePoolAll

@[expose] public def subBox : Box4 := ⟨-805306368,-4026531840,-268435456,-5100273664,268435456,268435456,268435456,268435456⟩

private theorem ok_0 : checkBoxTree (checkCoverLeaf pools) ⟨-939524096,-4026531840,-268435456,-5100273664,134217728,268435456,268435456,268435456⟩
  (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.leaf .outsideGeom) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf .outsideGeom) (.leaf .outsideGeom))))) (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.split ⟨2,by decide⟩ (.leaf
  .outsideGeom) (.leaf .outsideGeom))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074266241 912 (.branch1 1074266306 480 (.branch1 1074266116 816 (.branch1 1074266309 816 (.branch1 1074266310 480 (.branch1 7533494279 816 (.branch1 7533494528 2256 (.branch1 7533494409 912
  (.branch1 7533494794 912 (.branch1 11828462027 2256 (.branch1 11828461899 2256 (.branch1 11828462405 816 (.leaf0 11828462475))))))) ))))))),(528,(.branch1 1074004096 2256 (.branch1 1074003970 816 (.branch1 1074004160 816 (.branch1 1075052740 480 (.leaf0 6510870534)))))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.branch1 1074004290 912 (.branch1
  1074004038 912 (.leaf0 7533232455) ))),(1392,(.branch1 5385748485 816 (.branch1 5385748614 816 (.leaf0 5385748933)))),(2160,(.branch1 1074004037 912 (.branch1 6459490437 816 (.leaf0 6459490758)))),(2256,(.branchN 1074004288 [(2112,(.branch1 1074004352 816 (.branch1 1074004419 2256 (.branch1 1074004480 816 (.leaf0 1074004546)))) ),(816,(.branch1 1074004352 2256 (.branch1 1074004416 816 (.branch1
  1075839495 912 (.branch1 1075839049 912 (.branch1 10756293002 2256 (.branch1 10756292745 816 (.leaf0 10756293386)))))))),(337,(.branch1 1074004355 2256 (.branch1 1074004416 816 (.leaf0 1074004482)))),(2162,(.leaf0 1074004294))]) )])),(672,(.leaf0 1074004227))]))),(721,(.branch1 1074004096 816 (.branch1 1074528385 480 (.branch1 1074528512 2256 (.branch1 1074528324 2256 (.branch1 1074528453 912
  (.branch1 1074528327 912 (.branch1 8607498504 2256 (.branch1 8607498631 816 (.leaf0 8607498888)))))))) ))])))))))) = true := by
  decide +kernel

private theorem ok_1 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-4160749568,-268435456,-5100273664,134217728,134217728,268435456,268435456⟩
  (.leaf .outsideGeom) = true := by
  decide +kernel

private theorem ok_2 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-3892314112,-402653184,-5100273664,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.split ⟨0,by decide⟩ (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074266241 912 (.branch1 1074266306 480 (.branch1 1074266116 816 (.branch1 1074266309 816 (.branch1 1074266310 480 (.branch1 7533494279 816 (.branch1 7533494528 2256
  (.branch1 7533494409 912 (.branch1 7533494602 912 (.branch1 11828462027 2256 (.branch1 11828461899 2256 (.branch1 11828462401 480 (.branch1 11828462405 816 (.leaf0 11828462542))))) )))))))))),(528,(.branch1 1074004096 2256 (.branch1 1074003970 816 (.branch1 1074004160 816 (.branch1 1075052740 480 (.leaf0 6510870534))) ))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN
  1074004096 [(816,(.branch1 1074004290 912 (.branch1 1074004038 912 (.leaf0 7533232455)))),(1392,(.branch1 5385748485 816 (.branch1 5385748614 816 (.leaf0 5385748933)))),(2160,(.branch1 1074004037 912 (.branch1 6459490437 816 (.leaf0 6459490758)))),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1 1075577285 912 (.branch1 1075576904 912 (.branch1 9682288969 816 (.branch1
  9682289289 2256 (.branch1 9682288776 816 (.leaf0 9682289411) ))))))),(816,(.branch1 1074004352 2256 (.branch1 1074004416 816 (.branch1 1075839490 912 (.branch1 1075839049 912 (.branch1 10756293002 2256 (.branch1 10756292745 816 (.leaf0 10756293379)))))) )),(480,(.leaf0 1074003974))]))])),(672,(.leaf0 1074004227))]))),(721,(.branch1 1074004096 816 (.branch1 1074528385 480 (.branch1 1074528512
  2256 (.branch1 1074528324 2256 (.branch1 1074528453 912 (.branch1 1074528327 912 (.branch1 8607498504 2256 (.branch1 8607498631 816 (.leaf0 8607498884))))) )))))])))) (.split ⟨1,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337)),(1104,(.branch1 1074266241 912 (.branch1 1074266306 480 (.branch1 1074266116 816
  (.branch1 1074266309 816 (.branch1 1074266310 480 (.branch1 1074266119 816 (.branch1 1074266560 2256 (.branch1 1074266305 480 (.branch1 1074266634 2256 (.branch1 1074266250 2256 (.leaf0 1074266885)))) )))))))),(528,(.branch1 1074004096 2256 (.branch1 1074004160 816 (.branch1 1074790402 816 (.branch1 1074790597 480 (.branch1 1074790662 2256 (.branch1 1074790848 2256 (.branch1 1074790403 480
  (.branch1 1074790406 816 (.leaf0 1074790858))))) ))))),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.branch1 1074004291 816 (.leaf0 1074004352))),(1392,(.branch1 5385748485 816 (.branch1 5385748869 2256 (.branch1 5385748807 480 (.branchN 5385748998 [(480,(.leaf0 5385748489)),(912,(.leaf0 5385749058))])))) ),(2160,(.branch1 1074004037 912 (.branch1
  6459490374 2256 (.branchN 6459490757 [(816,(.leaf0 6459490819)),(480,(.leaf0 6459490312))])))),(2928,(.leaf0 1074004289)),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1 1075577283 2256 (.branch1 1075577344 2256 (.branch1 1075577286 912 (.leaf0 1075577354)))))),(816,(.branch1 1074003974 816 (.branch1 1074004355 2256 (.branch1 1074004480 816 (.branch1 1076101699 2256 (.branch1
  1076101760 2256 (.branch1 1076101766 2256 (.branch1 1076101708 912 (.leaf0 1076101773) )))))))),(480,(.leaf0 1074003974))]))])),(672,(.leaf0 1074004227))]) )),(721,(.branch1 1074004096 816 (.branch1 1074528385 480 (.branch1 1074528512 2256 (.branch1 1074528452 2256 (.branch1 1074528324 2256 (.branch1 1074528640 2256 (.branchN 1074528264 [(480,(.branchN 1074528768 [(1344,(.branch1 1074528897 912
  (.branch1 1074528968 480 (.branchN 1074528456 [(912,(.branch1 1074528653 480 (.leaf0 15251276302))),(2640,(.leaf0 1074528781))])))),(816,(.branchN 1074528453 [(912,(.branch1 1074528651 480 (.leaf0 13070238220))),(2640,(.leaf0 1074528779))]))]) ),(672,(.leaf0 1076109892))]))))))))])))))) = true := by
  decide +kernel

private theorem ok_3 : checkBoxTree (checkCoverLeaf pools) ⟨-671088640,-3892314112,-134217728,-5100273664,134217728,134217728,134217728,268435456⟩
  (.split ⟨3,by decide⟩ (.leaf .outsideGeom) (.leaf (.closed ⟨0,by decide⟩ (.branchN 1074004032 [(2112,(.leaf0 1074004096)),(2160,(.leaf0 1074270337) ),(1104,(.branch1 1074266241 912 (.branchN 1074266305 [(480,(.branch1 1074266368 2256 (.branch1 1074266180 2256 (.branchN 1074266117 [(480,(.branchN 1074266306 [(816,(.leaf0 1074266312)),(480,(.branch1 1074266120 816 (.branch1 1074266505 816
  (.branch1 1074266757 912 (.branch1 1074266187 912 (.leaf0 12902204036))))))])),(672,(.leaf0 1075589572))])))),(672,(.leaf0 1074266368) )]))),(528,(.branchN 1074004096 [(816,(.leaf0 1074004160)),(2256,(.branch1 1074004160 816 (.branch1 1074790402 816 (.branchN 1074790597 [(480,(.branch1 1074790470 2256 (.branch1 1074790852 480 (.branch1 1074790406 816 (.branch1 1074790601 816 (.branch1 1074790857
  816 (.branch1 1074791110 816 (.leaf0 1074791168)))))))),(672,(.leaf0 1074790784))]) )))])),(2256,(.branch1 1074004097 480 (.branchN 1074003970 [(480,(.branchN 1074004096 [(816,(.branch1 1074004290 912 (.branch1 1074004038 912 (.leaf0 7533232451)))),(1392,(.branch1 5385748485 816 (.branch1 5385748869 2256 (.branch1 5385748807 480 (.branchN 5385748998 [(480,(.leaf0 5387846209)),(912,(.leaf0
  5385749058))])))) ),(2160,(.branch1 1074004037 912 (.branch1 6459490374 2256 (.branchN 6459490757 [(816,(.leaf0 6459490819)),(480,(.leaf0 6459490312))])))),(2928,(.leaf0 1074004289)),(2256,(.branchN 1074004291 [(192,(.branch1 1074004352 816 (.branch1 1075577218 480 (.branchN 1075577282 [(912,(.branch1 1075576905 912 (.branch1 10756030986 2256 (.branchN 10756030601 [(816,(.leaf0
  10756031235)),(480,(.leaf0 10756030796))])))),(2640,(.leaf0 1075577161) )])))),(816,(.branch1 1074003974 816 (.branch1 1074004355 2256 (.branch1 1074004480 816 (.branchN 1076101698 [(912,(.branch1 1076101578 912 (.branch1 11830296971 2256 (.branchN 11830296714 [(816,(.leaf0 11830297411)),(480,(.leaf0 11830296909))])))),(2640,(.leaf0 1076101450))]))) )),(480,(.leaf0
  1074003974))]))])),(672,(.leaf0 1074004227))]))),(721,(.branch1 1074004096 816 (.branchN 1074528385 [(480,(.branch1 1074528512 2256 (.branch1 1074528324 2256 (.branchN 1074528261 [(480,(.branchN 1074528453 [(912,(.branch1 1074528328 912 (.branch1 9681240329 2256 (.branch1 9681240328 912 (.branchN 9681240456 [(816,(.leaf0 9681240836)),(480,(.leaf0 9681240780))]))) )),(2640,(.leaf0
  1074528264))])),(672,(.leaf0 1075585476))])))),(672,(.leaf0 1074528512))]))),(2840,(.leaf0 1074004096)),(2073,(.leaf0 1074004096) )])))) = true := by
  decide +kernel

public theorem covered : BoxCovered subBox :=
  (boxCovered_split_eq (bx := subBox) (ax := ⟨0, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_0) (boxCovered_split_eq (bx := ⟨-671088640,-4026531840,-268435456,-5100273664,134217728,268435456,268435456,268435456⟩) (ax := ⟨1, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_1) (boxCovered_split_eq (bx := ⟨-671088640,-3892314112,-268435456,-5100273664,134217728,134217728,268435456,268435456⟩) (ax := ⟨2, by decide⟩) (by decide +kernel) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_2) (checkBoxTree_sound (checkCoverLeaf_sound certifiedPools) ok_3))))

end M036.CoverShard47_1
